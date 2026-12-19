/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Commitment.Scheme
public import CslibFrontier.Crypto.Game.CloseTo
public import CslibFrontier.Crypto.Protocols.AnonymousToken.Conservation
public import CslibFrontier.Crypto.Protocols.Signature.RandomOracle
public import CslibFrontier.Crypto.Protocols.UOV.Games
public import CslibFrontier.Languages.Probabilistic.RandomOracle.Programming
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Handler
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.SampledParameter
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.DensityBounds
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.GameHop.ROReprogram
import CslibFrontier.Tactic.GameHop.UntilBad
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Classical ROM EUF-CMA for deterministic and salted hash-and-sign trapdoor signatures

This module formalizes finite classical random-oracle-model (ROM) existential unforgeability under
adaptive chosen-message attack (EUF-CMA) for **deterministic unsalted** and **salted**
hash-and-sign trapdoor-preimage signature schemes, together with their composition with
extracted-model single-issuer VOLE-ACT credit conservation
(`Cslib.Crypto.AnonymousToken.Conservation`).

## Scope and model boundaries

* **Finite classical ROM, query-bounded reductions.** All adversaries are finite classical
  `ProbOracleComp` or `ROMSignature.Forger` programs with explicit signing-query budget `q_S` and
  hash-query budget `q_H`. Every reduction is an explicit program with a proved query bound; no
  Turing-machine / PPT runtime certificate is claimed (tracked in #7068). No quantum random-oracle
  (QROM) bound is proved here: `[KosugeXagawa2022]` (Theorem 1 and Appendix B.2 Proposition 3)
  motivates the salted variant in the QROM, while the salted theorems proved here are finite
  classical-ROM reductions **after** `[KosugeXagawa2022]` (Theorem 1, classical-ROM specialization
  on p. 18, and Section 2.3, Figure 4 / Definition 7 on p. 10), with explicit deviations: no retry
  (`Option Preimage` failure retained so `q'_sign = q_sign`, omitting retry failure slack),
  classical ROM queries (`(q_H + 1) * INV` rather than QROM `(2 q_qro + 1)^2 * INV`), and explicit
  salt-collision slack `(q_S * q_H + q_S.choose 2) / |Salt|`.
* **Abstract trapdoor preimage systems (`TrapdoorPreimageSystem`).** A system bundles key
  generation, public evaluation `eval : PK → Preimage → Target`, a total finite preimage sampler
  `invert : SK → Target → ProbComp (Option Preimage)` retaining explicit failure (`none`) without
  conditioning, and a secret-free simulated preimage sampler `samplePreimage : PK → ProbComp
  Preimage`. `idealUOVSystem` instantiates this interface with `UOV.idealKeyGen` and uniform
  preimage sampling so that `(idealUOVSystem F v o derive).toRawScheme = UOV.idealRawScheme derive`
  (`idealUOVSystem_toRawScheme`). Concrete round-3 UOV signing and vinegar-retry bounds remain
  tracked in #4987.
* **Programmable ROM `Tag`, starting after vinegar derandomization.** `detScheme` models
  deterministic unsalted hash-and-sign (`Σ_Tag` of [VOLEACT2026], Protocol Specification / Tag)
  after per-target derandomization: key generation draws `invTable ← PMF.pi (eval ∘ invert sk)` and
  stores that full `Target → Option Preimage` table in `sk` (replacing it by a PRF or PRG seed is
  outside this model), so repeated signatures on the same target return the same preimage while
  distinct targets are inverted independently, and `Tag` is modeled as a lazy uniform random
  oracle rather than concrete `Keccak-p[800, 12]`. `saltedScheme` models salted hash-and-sign
  (`SignCoins := Salt × (Target → Option Preimage)`), drawing a fresh uniform salt and independent
  preimage on every signing call.
* **Concrete game bounds.** Preimage resistance (`INV`) reuses `Signature.targetExperiment` on
  `sys.toRawScheme` with uniform targets. Preimage simulatability (`PS`) compares
  `psExperimentReal` (sampling uniform `y` and `x ← invert sk y`) against `psExperimentSim`
  (sampling `s ← samplePreimage pk` and returning `(eval pk s, some s)`), adapted from Figure 4 of
  `[KosugeXagawa2022]` with explicit failure retained. All bounds are concrete inequalities relating
  explicit games; no new asymptotic hardness-assumption `Prop` is introduced.

## Main definitions

* `TrapdoorPreimageSystem`, `TrapdoorPreimageSystem.check`, `TrapdoorPreimageSystem.toRawScheme`,
  `idealUOVSystem`: abstract trapdoor-preimage signature core and ideal UOV instantiation.
* `TrapdoorPreimageSystem.sampleRealPair`, `TrapdoorPreimageSystem.sampleSimPair`,
  `PSDistinguisher`, `psExperimentReal`, `psExperimentSim`: preimage simulatability (`PS`)
  experiments after `[KosugeXagawa2022]`, Figure 4.
* `detScheme`, `saltedScheme`: deterministic unsalted and salted hash-and-sign
  `ROMSignature.Scheme` constructions.
* `detPSDistinguisher`, `detPSOneDistinguisher`, `detInverter`: explicit multi-query `PS`,
  single-query `PS`, and `INV` reductions for `detScheme`.
* `saltedPSDistinguisher`, `saltedInverter`: explicit `q_S`-query `PS` and `INV` reductions for
  `saltedScheme`.
* `ROMExtractedAdversary`, `ROMExtractedCallBounded`, `romExtractedConservationExperiment`,
  `romTargetForger`, `detCommitmentBindingReduction`, `saltedCommitmentBindingReduction`:
  lazy-ROM extracted VOLE-ACT credit-conservation game at `tag = Prod.mk` (original to this
  library) and its explicit target-forgery and commitment-binding reductions.

## Main results

* `idealUOVSystem_toRawScheme`: equality between `(idealUOVSystem F v o derive).toRawScheme` and
  `UOV.idealRawScheme derive`.
* `detScheme_correct`, `saltedScheme_correct`: completeness of both ROM schemes when `invert`
  succeeds with valid preimages.
* `detPSDistinguisher_queryBound`, `detPSOneDistinguisher_queryBound`,
  `saltedPSDistinguisher_queryBound`, `romTargetForger_callBounded`: exact query budgets for the
  `PS` and credit-conservation reductions.
* `saltedRomWorldEufCma_succProbability_le`, `eufCmaGame_saltedScheme_succProbability_le`: classical
  ROM EUF-CMA bounds for salted hash-and-sign after `[KosugeXagawa2022]` Theorem 1 (without
  retry), with `(q_H + 1)` `INV` loss, `q_S`-query `PS` advantage, and
  `(q_S * q_H + q_S.choose 2) / |Salt|` salt-collision slack.
* `detRomWorldEufCma_succProbability_le`, `eufCmaGame_detScheme_succProbability_le`: classical ROM
  EUF-CMA bounds for deterministic unsalted hash-and-sign (original to this library, adapting the
  `(q_H + 1)` programming argument) with `(q_H + 1)` loss on `INV + PS_1`, `(q_S + q_H)`-query
  `PS` advantage, and `(q_S + q_H).choose 2 / |Target|` target birthday slack.
* `romExtractedConservationExperiment_succProbability_le`,
  `romExtractedConservationExperiment_detScheme_succProbability_le`,
  `romExtractedConservationExperiment_saltedScheme_succProbability_le`: original end-to-end
  extracted+ROM credit-conservation bounds composing the lazy-ROM EUF-CMA bounds with keyless
  commitment binding at `tag = Prod.mk`.

## References

* [W. Beullens et al., *UOV: Unbalanced Oil and Vinegar, Algorithm Specifications and Supporting
  Documentation*, v3.0, Appendix A, Definition 2, p. 49][UOV2026].
* [*VOLE-ACT*][VOLEACT2026], Protocol Specification / Parameters / Tag and Spending.
* [Baum et al., *PoMFRIT*, USENIX prepublication, Definition 3.1][PoMFRIT2026].
* [H. Kosuge and K. Xagawa, *Probabilistic Hash-and-Sign with Retry in the Quantum Random Oracle
  Model*, ePrint 2022/1359, Figure 4, Theorem 1, and Proposition 3][KosugeXagawa2022].
-/

public section

namespace Cslib.Crypto.UOV.HashAndSign

open Probability OracleComp Protocols
open scoped ENNReal NNReal

/-! ### Trapdoor preimage systems and preimage simulatability (`PS`) -/

section System

variable {PK SK Target Preimage : Type}

/-- An abstract finite trapdoor-preimage relation with explicit inversion failure and a secret-free
simulated preimage distribution. -/
structure TrapdoorPreimageSystem (PK SK Target Preimage : Type) where
  /-- Key-pair generator. -/
  keyGen : ProbComp (PK × SK)
  /-- Public forward map `P : Preimage → Target`. -/
  eval : PK → Preimage → Target
  /-- Trapdoor preimage sampler, returning `none` on failure without conditioning it away. -/
  invert : SK → Target → ProbComp (Option Preimage)
  /-- Secret-free simulated preimage sampler used in preimage simulatability (`PS`). -/
  samplePreimage : PK → ProbComp Preimage

/-- Check a candidate optional preimage against `target`: `none` rejects, `some s` checks
`eval pk s = target`. -/
@[expose] def TrapdoorPreimageSystem.check [DecidableEq Target]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (pk : PK) (target : Target) :
    Option Preimage → Bool
  | none => false
  | some s => decide (sys.eval pk s = target)

/-- Package a trapdoor-preimage system as a raw target `Signature.Scheme`, reusing
`Signature.targetExperiment` for preimage resistance (`INV`). -/
@[expose] def TrapdoorPreimageSystem.toRawScheme [DecidableEq Target]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) :
    Signature.Scheme PK SK Target (Option Preimage) where
  keyGen := sys.keyGen
  sign := sys.invert
  verify := sys.check

/-- A system is inverting-correct when `invert` never fails and every returned preimage maps back
to the requested target on all supported key pairs. -/
@[expose] def TrapdoorPreimageSystem.InvertCorrect
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) : Prop :=
  ∀ keys ∈ (ProbComp.eval sys.keyGen).support, ∀ y opt,
    opt ∈ (ProbComp.eval (sys.invert keys.2 y)).support →
      ∃ s, opt = some s ∧ sys.eval keys.1 s = y

/-- Ideal UOV instantiation of `TrapdoorPreimageSystem`: uses `UOV.idealKeyGen`, the public
multivariate quadratic map, the caller's finite preimage derivation program, and uniform preimage
sampling on `Fin (v + o) → F`. Its `.toRawScheme` equals `UOV.idealRawScheme`
(`idealUOVSystem_toRawScheme`). -/
@[expose] noncomputable def idealUOVSystem (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (v o : ℕ)
    (derivePreimage : IdealKeyMaterial F v o → (Fin o → F) →
      ProbComp (Option (Fin (v + o) → F))) :
    TrapdoorPreimageSystem (MultivariateQuadraticMap F (Fin (v + o)) (Fin o))
      (IdealKeyMaterial F v o) (Fin o → F) (Fin (v + o) → F) where
  keyGen := idealKeyGen F v o
  eval P s := P s
  invert := derivePreimage
  samplePreimage _ := ProbComp.uniform (Fin (v + o) → F)

/-- `(idealUOVSystem F v o derive).toRawScheme` agrees with `UOV.idealRawScheme derive`. -/
theorem idealUOVSystem_toRawScheme (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (v o : ℕ)
    (derivePreimage : IdealKeyMaterial F v o → (Fin o → F) →
      ProbComp (Option (Fin (v + o) → F))) :
    (idealUOVSystem F v o derivePreimage).toRawScheme = UOV.idealRawScheme derivePreimage := by
  simp only [TrapdoorPreimageSystem.toRawScheme, idealUOVSystem, UOV.idealRawScheme]
  congr 1
  funext P y sig
  cases sig <;> rfl

/-- Real preimage-simulatability sample: draw a uniform target `y` and invert it with `sk`. -/
@[expose] noncomputable def TrapdoorPreimageSystem.sampleRealPair [Fintype Target] [Nonempty Target]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (sk : SK) :
    ProbComp (Target × Option Preimage) := do
  let y ← ProbComp.uniform Target
  let x ← sys.invert sk y
  return (y, x)

/-- Simulated preimage-simulatability sample: draw `s ← samplePreimage pk` and return
`(eval pk s, some s)`. -/
@[expose] def TrapdoorPreimageSystem.sampleSimPair
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (pk : PK) :
    ProbComp (Target × Option Preimage) := do
  let s ← sys.samplePreimage pk
  return (sys.eval pk s, some s)

/-- The first marginal of `sampleRealPair` is the exact uniform distribution on `Target`. -/
theorem TrapdoorPreimageSystem.eval_sampleRealPair_map_fst [Fintype Target] [Nonempty Target]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (sk : SK) :
    (ProbComp.eval (sys.sampleRealPair sk)).map Prod.fst = PMF.uniformOfFintype Target := by
  simp [sampleRealPair, ProbComp.eval_bind, ProbComp.eval_uniform, ← PMF.bind_pure_comp]

/-- An adaptive distinguisher in the preimage-simulatability (`PS`) game (after
`[KosugeXagawa2022]`, Section 2.3, Figure 4 and Definition 7, adapted to retain `Option Preimage`
failure without retry): given `pk`, it queries a sampling oracle returning `(y, x)` pairs and
outputs a bit. -/
abbrev PSDistinguisher (PK Target Preimage : Type) :=
  PK → ProbOracleComp (fun _ : Unit => Target × Option Preimage) Bool

/-- Real `PS` experiment (`b = 0`): oracle calls return `(y, invert sk y)` for uniform `y`. -/
@[expose] noncomputable def psExperimentReal [Fintype Target] [Nonempty Target]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage)
    (D : PSDistinguisher PK Target Preimage) : Experiment := do
  let keys ← sys.keyGen
  (D keys.1).run fun _ => sys.sampleRealPair keys.2

/-- Simulated `PS` experiment (`b = 1`): oracle calls return `(eval pk s, some s)` for
`s ← samplePreimage pk`. -/
@[expose] def psExperimentSim
    (sys : TrapdoorPreimageSystem PK SK Target Preimage)
    (D : PSDistinguisher PK Target Preimage) : Experiment := do
  let keys ← sys.keyGen
  (D keys.1).run fun _ => sys.sampleSimPair keys.1

end System

/-! ### Deterministic unsalted and salted ROM hash-and-sign schemes -/

section Schemes

variable {PK SK M Target Preimage Salt : Type}

/-- Call budget for a probabilistic ROM forger (`ProbOracleComp`): at most `q_S` signing queries
and at most `q_H` direct hash queries on every execution path. -/
@[expose] def ProbForgerCallBounded {Sig Query Digest : Type}
    (forger : PK → ProbOracleComp (ROMSignature.ForgerSpec M Query Sig Digest) (M × Sig))
    (q_S q_H : ℕ) : Prop :=
  ∀ pk,
    IsCostBounded (Sum.elim (fun _ => 0) ROMSignature.signingCost) (forger pk) q_S ∧
      IsCostBounded (Sum.elim (fun _ => 0) ROMSignature.hashCost) (forger pk) q_H

/-- Lifting a deterministic `ROMSignature.Forger` with `CallBounded q_S q_H` preserves both
signing and hash budgets as a `ProbOracleComp` forger. -/
theorem probForgerCallBounded_liftOracleForger {Sig Query Digest : Type}
    {A : ROMSignature.Forger PK M Sig Query Digest} {q_S q_H : ℕ}
    (hA : A.CallBounded q_S q_H) (coins : A.Coins) :
    ProbForgerCallBounded (fun pk => ROMSignature.liftOracleForger (A.forge pk coins)) q_S q_H := by
  intro pk
  refine ⟨?_, ?_⟩
  · exact (hA pk coins).1.interpret fun q =>
      OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) ROMSignature.signingCost)
        (Sum.inr q)
  · exact (hA pk coins).2.interpret fun q =>
      OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) ROMSignature.hashCost)
        (Sum.inr q)

/-- The EUF-CMA acceptance predicate for `ROMSignature.worldGame`: the signature verifies and the
forged message was never submitted to the signing oracle. -/
@[expose] def eufCmaAccept [DecidableEq M] {Sig : Type}
    (verified : Bool) (msig : M × Sig) (pairs : List (M × Sig)) : Bool :=
  verified && !(pairs.map Prod.fst).contains msig.1

/-- With message freshness as the acceptance test, the signing handler can record just messages.
Verification still uses the forger's final hash cache. -/
private theorem eval_world_eufCmaAccept {Sig Query Digest : Type}
    [DecidableEq M] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    (scheme : ROMSignature.Scheme PK SK M Sig Query Digest) (pk : PK) (sk : SK)
    (forger : ProbOracleComp (ROMSignature.ForgerSpec M Query Sig Digest) (M × Sig)) :
    (ROMSignature.world scheme sk).eval (ROMSignature.worldRealize scheme pk forger eufCmaAccept) =
      (ProbOracleComp.runWith (ROMSignature.handler scheme sk) forger ([], [])).bind
        fun ((m, sig), (cache, signed)) =>
          ((interpret (ROMSignature.oracle Digest) (scheme.verify pk m sig)).run cache).map
            fun (ok, _) => ok && !signed.contains m := by
  rw [ROMSignature.eval_world_worldRealize, ← ROMSignature.runWith_world_runLoggedForger,
    PMF.bind_map]
  rfl

/-- **Deterministic unsalted hash-and-sign scheme (`Σ_Tag`)** in the classical ROM, after
per-target derandomization: `keyGen` draws `invTable ← PMF.pi (eval ∘ invert sk)` and stores the
full `Target → Option Preimage` table in `sk` (replacing it by a PRF or seed is outside this model),
`sign` hashes `m` and returns `invTable (H m)`, and `verify` checks `sys.check pk (H m) sig`. -/
@[expose] noncomputable def detScheme [DecidableEq Target] [Fintype Target] [Finite Preimage]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) :
    ROMSignature.Scheme PK (SK × (Target → Option Preimage)) M (Option Preimage) M Target where
  keyGen := do
    let keys ← ProbComp.eval sys.keyGen
    let invTable ← PMF.pi fun y => ProbComp.eval (sys.invert keys.2 y)
    return (keys.1, (keys.2, invTable))
  SignCoins := Unit
  signCoins _ _ := PMF.pure ()
  sign sk m _ := do
    let y ← OracleComp.query m
    return sk.2 y
  verify pk m sig := do
    let y ← OracleComp.query m
    return sys.check pk y sig

/-- **Salted hash-and-sign scheme** in the classical ROM: `signCoins` draws a fresh uniform salt
and independent preimage table per signing call, `sign` hashes `(m, r)` and returns `(r, f y)`,
and `verify` hashes `(m, r)` and checks `sys.check pk y sig`. -/
@[expose] noncomputable def saltedScheme [DecidableEq Target] [Fintype Target] [Finite Preimage]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (Salt : Type)
    [Fintype Salt] [Nonempty Salt] :
    ROMSignature.Scheme PK SK M (Salt × Option Preimage) (M × Salt) Target where
  keyGen := ProbComp.eval sys.keyGen
  SignCoins := Salt × (Target → Option Preimage)
  signCoins sk _ := do
    let r ← PMF.uniformOfFintype Salt
    let f ← PMF.pi fun y => ProbComp.eval (sys.invert sk y)
    return (r, f)
  sign _ m coins := do
    let y ← OracleComp.query (m, coins.1)
    return (coins.1, coins.2 y)
  verify pk m sig := do
    let y ← OracleComp.query (m, sig.1)
    return sys.check pk y sig.2

private theorem check_of_oracle_sign_verify {Query : Type}
    [DecidableEq Query] [DecidableEq Target] [Fintype Target] [Nonempty Target]
    {sys : TrapdoorPreimageSystem PK SK Target Preimage} (hcorr : sys.InvertCorrect)
    {keys : PK × SK} (hkeys : keys ∈ (ProbComp.eval sys.keyGen).support)
    {q : Query} {cache cache₁ cache₂ : List (Query × Target)} {y y' : Target}
    {f : Target → Option Preimage}
    (hf : ∀ t, f t ∈ (ProbComp.eval (sys.invert keys.2 t)).support)
    (hy : (y, cache₁) ∈ ((ROMSignature.oracle Target q).run cache).support)
    (hy' : (y', cache₂) ∈ ((ROMSignature.oracle Target q).run cache₁).support) :
    sys.check keys.1 y' (f y) = true := by
  dsimp only [ROMSignature.oracle, StateT.run] at hy
  rw [ROMSignature.run_oracle_of_lookup_eq_some
      (RandomOracle.mem_support_memoize_lookup _ _ hy).1,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at hy'
  obtain ⟨rfl, rfl⟩ := hy'
  obtain ⟨s, hs, heval⟩ := hcorr keys hkeys y' (f y') (hf y')
  simp [TrapdoorPreimageSystem.check, hs, heval]

/-- Completeness of `detScheme`: when `sys.InvertCorrect`, every signature produced by `detScheme`
verifies under the same random-oracle cache. -/
theorem detScheme_correct [DecidableEq M] [DecidableEq Target] [Fintype Target] [Nonempty Target]
    [Finite Preimage] {sys : TrapdoorPreimageSystem PK SK Target Preimage}
    (hcorr : sys.InvertCorrect) :
    (detScheme (M := M) sys).Correct := by
  intro keys hkeys m _ _ cache signed hsigned verified hverified
  supp_cases hkeys [detScheme] with ⟨⟨pk, sk⟩, hks, invTable, htable, rfl⟩
  supp_cases hsigned [detScheme, interp_norm, ROMSignature.oracle] with ⟨⟨y, cache₁⟩, hy, rfl⟩
  supp_cases hverified [detScheme, interp_norm] with ⟨⟨y', cache₂⟩, hy', rfl⟩
  exact check_of_oracle_sign_verify hcorr hks ((PMF.mem_support_pi_iff _ _).mp htable) hy hy'

/-- Completeness of `saltedScheme`: when `sys.InvertCorrect`, every signature produced by
`saltedScheme` verifies under the same random-oracle cache. -/
theorem saltedScheme_correct [DecidableEq M] [DecidableEq Target] [Fintype Target]
    [Nonempty Target] [Finite Preimage] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    {sys : TrapdoorPreimageSystem PK SK Target Preimage} (hcorr : sys.InvertCorrect) :
    (saltedScheme (M := M) sys Salt).Correct := by
  intro keys hkeys m coins hcoins cache signed hsigned verified hverified
  dsimp only [saltedScheme] at coins hcoins
  replace hcoins := (PMF.mem_support_iff _ coins).mpr hcoins
  supp_cases hcoins with ⟨r, f, hf, rfl⟩
  supp_cases hsigned [saltedScheme, interp_norm, ROMSignature.oracle] with ⟨⟨y, cache₁⟩, hy, rfl⟩
  supp_cases hverified [saltedScheme, interp_norm] with ⟨⟨y', cache₂⟩, hy', rfl⟩
  exact check_of_oracle_sign_verify hcorr hkeys ((PMF.mem_support_pi_iff _ _).mp hf) hy hy'

end Schemes

/-! ### Shared Bellare–Rogaway guessing and lazy-target-embedding helpers -/

section GuessingHelper

/-- Pair the final verification result with the hash-query index that supplied its digest, or the
next index if none was recorded. A cache miss draws a fresh digest. -/
private noncomputable def checkWithHashIndex {Target : Type} [Fintype Target] [Nonempty Target]
    (accept : Target → Bool) (q_H hCount : ℕ) (hit : Option (Target × Option ℕ)) :
    PMF (Bool × Fin (q_H + 1)) :=
  match hit with
  | some (y, idxOpt) => PMF.pure (accept y, Fin.ofNat (q_H + 1) (idxOpt.getD hCount))
  | none => (PMF.uniformOfFintype Target).map fun y => (accept y, Fin.ofNat (q_H + 1) hCount)

/-- Check that a candidate forgery verifies on an unsigned message and hits the guessed direct-hash
index `jStar`. -/
private noncomputable def stateHitCheck {M Query Target Preimage Payload : Type}
    [DecidableEq M] [DecidableEq Query] [Fintype Target] [Nonempty Target]
    (check : Target → Option Preimage → Bool) (q_H : ℕ) (jStar : Fin (q_H + 1))
    (mStar : M) (qStar : Query) (sigStar : Option Preimage)
    (cache : List (Query × (Target × Payload × Option ℕ)))
    (signed : List M) (hCount : ℕ) : PMF Bool :=
  (checkWithHashIndex (fun y => check y sigStar && !signed.contains mStar) q_H hCount
    ((cache.lookup qStar).map fun (y, _, idxOpt) => (y, idxOpt))).map
      fun p => p.1 && decide (p.2 = jStar)

private theorem stateHitCheck_le {M Query Target Preimage Payload : Type}
    [DecidableEq M] [DecidableEq Query] [Fintype Target] [Nonempty Target]
    (check : Target → Option Preimage → Bool) {q_H : ℕ} (jStar : Fin (q_H + 1))
    (mStar : M) (qStar : Query) (sigStar : Option Preimage)
    (cache : List (Query × (Target × Payload × Option ℕ)))
    (signed : List M) (hCount : ℕ) (rhs : ℝ≥0∞)
    (hcount_le : hCount ≤ q_H)
    (hsign : ∀ y p, (qStar, (y, p, none)) ∈ cache → mStar ∈ signed)
    (hlt : ∀ y p k, (qStar, (y, p, some k)) ∈ cache → k < hCount)
    (hsome : ∀ y p, (qStar, (y, p, some jStar.val)) ∈ cache →
      mStar ∉ signed → check y sigStar = true → 1 ≤ rhs)
    (hnone : hCount = jStar.val →
      ((PMF.uniformOfFintype Target).map fun y => check y sigStar) true ≤ rhs) :
    stateHitCheck check q_H jStar mStar qStar sigStar cache signed hCount true ≤ rhs := by
  dsimp only [stateHitCheck]
  cases hlu : cache.lookup qStar with
  | some ypk =>
    rcases ypk with ⟨y, p, idxOpt⟩
    have hmem := List.mem_of_lookup_eq_some hlu
    simp only [Option.map_some, checkWithHashIndex, pmf_norm]
    by_cases hwin : ((check y sigStar && !signed.contains mStar) &&
        decide (Fin.ofNat (q_H + 1) (idxOpt.getD hCount) = jStar)) = true
    · simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not, decide_eq_true_eq] at hwin
      obtain ⟨⟨hchk, hnot_s⟩, hidx_eq⟩ := hwin
      cases idxOpt with
      | none => exact absurd (hsign y p hmem) hnot_s
      | some k =>
        have hk_lt : k < q_H + 1 := Nat.lt_succ_of_le ((hlt y p k hmem).le.trans hcount_le)
        obtain rfl : k = jStar.val := by
          simpa [Fin.val_ofNat, Nat.mod_eq_of_lt hk_lt] using congrArg Fin.val hidx_eq
        simpa [hchk, hnot_s, hidx_eq] using hsome y p hmem hnot_s hchk
    · rw [Bool.eq_false_iff.mpr hwin]
      simp
  | none =>
    simp only [Option.map_none, checkWithHashIndex, PMF.map_comp, Function.comp_def]
    by_cases hidx_eq : Fin.ofNat (q_H + 1) hCount = jStar
    · have hcnt_eq : hCount = jStar.val := by
        simpa [Fin.val_ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hcount_le)] using
          congrArg Fin.val hidx_eq
      simp only [hidx_eq, decide_true, Bool.and_true]
      exact (PMF.map_true_mono _ fun y _ h => (Bool.and_eq_true_iff.mp h).1).trans
        (hnone hcnt_eq)
    · simp only [decide_eq_false hidx_eq, Bool.and_false, PMF.map_apply, Bool.true_eq_false,
        ↓reduceIte, tsum_zero]
      exact zero_le

private theorem cache_cons_indexed {M Query Target Payload : Type}
    {keyMsg : Query → M}
    {cache : List (Query × (Target × Payload × Option ℕ))} {signed : List M} {hCount : ℕ}
    (q : Query) (y : Target) (p : Payload)
    (hsign : ∀ q' y' p', (q', (y', p', none)) ∈ cache → keyMsg q' ∈ signed)
    (hlt : ∀ q' y' p' k, (q', (y', p', some k)) ∈ cache → k < hCount) :
    (∀ q' y' p', (q', (y', p', none)) ∈ (q, (y, p, some hCount)) :: cache → keyMsg q' ∈ signed) ∧
    (∀ q' y' p' k, (q', (y', p', some k)) ∈ (q, (y, p, some hCount)) :: cache →
      k < hCount + 1) := by
  refine ⟨?_, ?_⟩
  · rintro q' y' p' (_ | ⟨_, htl⟩)
    exact hsign q' y' p' htl
  · rintro q' y' p' k (_ | ⟨_, htl⟩)
    · omega
    · exact Nat.lt_succ_of_lt (hlt q' y' p' k htl)

private theorem cache_cons_unindexed {M Query Target Payload : Type}
    {keyMsg : Query → M}
    {cache : List (Query × (Target × Payload × Option ℕ))} {signed : List M}
    (q : Query) (y : Target) (p : Payload)
    (hsign : ∀ q' y' p', (q', (y', p', none)) ∈ cache → keyMsg q' ∈ signed) :
    ∀ q' y' p', (q', (y', p', none)) ∈ (q, (y, p, none)) :: cache →
      keyMsg q' ∈ keyMsg q :: signed := by
  rintro q' y' p' (_ | ⟨_, htl⟩)
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (hsign q' y' p' htl)

section EmbedTrack

variable {M Query Sig Target Payload : Type}

/-- Shared tracked state for lazy-vs-upfront single-target embedding at fresh direct-hash index
`jStar` (instantiated for both `saltedScheme` and `detScheme`). -/
private structure EmbedTrackState (M Query Target Payload : Type) where
  cache : List (Query × (Target × Payload × Option ℕ))
  signed : List M
  hCount : ℕ
  yAtJ : Option Target

private noncomputable def embedRelate (μStar : PMF Target)
    (st : EmbedTrackState M Query Target Payload) :
    PMF (EmbedTrackState M Query Target Payload × Target) :=
  match st.yAtJ with
  | some y => PMF.pure (st, y)
  | none => μStar.map (st, ·)

private theorem embedRelate_proj_state {α : Type}
    (dist : PMF (α × EmbedTrackState M Query Target Payload)) (μ : PMF Target) :
    (dist.bind (fun (out, st) => (embedRelate μ st).map (out, ·))).map
      (fun (out, (st, _)) => (out, (st.cache, st.signed, st.hCount))) =
    dist.map (fun (out, st) => (out, (st.cache, st.signed, st.hCount))) := by
  rw [PMF.map_bind]
  refine (PMF.bind_congr_on_support _ _ _ fun ⟨out, st⟩ _ => ?_).trans
    (PMF.bind_pure_comp _ _).symm
  cases hyj : st.yAtJ with
  | some y => simp [embedRelate, hyj, PMF.pure_map]
  | none =>
    simp only [embedRelate, hyj, PMF.map_comp, Function.comp_def]
    exact PMF.map_const _ _

/-- Invariant of `embedTrackHandler`: `yAtJ` is `none` while `hCount ≤ jStar`, every `none`-tagged
cache entry has `keyMsg q ∈ signed`, every `some k`-tagged entry has `k < hCount`, and any
`some jStar`-tagged entry matches `yAtJ`. -/
private def EmbedTrackInv (keyMsg : Query → M) (jStar : ℕ)
    (st : EmbedTrackState M Query Target Payload) : Prop :=
  (st.hCount ≤ jStar → st.yAtJ = none) ∧
  (∀ q y p, (q, (y, p, none)) ∈ st.cache → keyMsg q ∈ st.signed) ∧
  (∀ q y p k, (q, (y, p, some k)) ∈ st.cache → k < st.hCount) ∧
  (∀ q y p, (q, (y, p, some jStar)) ∈ st.cache → st.yAtJ = some y)

private def SignStepPreserves (keyMsg : Query → M)
    (signStep : M → List (Query × (Target × Payload × Option ℕ)) → List M →
      PMF (Sig × List (Query × (Target × Payload × Option ℕ)) × List M)) : Prop :=
  ∀ m cache signed sig cache' signed',
    (sig, cache', signed') ∈ (signStep m cache signed).support →
      ((∀ q y p, (q, (y, p, none)) ∈ cache → keyMsg q ∈ signed) →
        ∀ q y p, (q, (y, p, none)) ∈ cache' → keyMsg q ∈ signed') ∧
      (∀ q y p k, (q, (y, p, some k)) ∈ cache' → (q, (y, p, some k)) ∈ cache)

section Handlers

variable [DecidableEq Query]
  (signStep : M → List (Query × (Target × Payload × Option ℕ)) → List M →
    PMF (Sig × List (Query × (Target × Payload × Option ℕ)) × List M))
  (embedPayload : Payload) (otherHash : PMF (Target × Payload))

private noncomputable def embedTrackHandler (jStar : ℕ) (μStar : PMF Target) :
    (q : M ⊕ Query) →
      StateT (EmbedTrackState M Query Target Payload) PMF
        (ROMSignature.ForgerSpec M Query Sig Target q)
  | .inl m => fun st =>
      (signStep m st.cache st.signed).map fun (sig, cache', signed') =>
        (sig, { st with cache := cache', signed := signed' })
  | .inr q => fun st =>
      match st.cache.lookup q with
      | some (y, _, _) => PMF.pure (y, st)
      | none =>
        if st.hCount = jStar then
          μStar.map fun y =>
            (y, { st with
              cache := (q, (y, embedPayload, some st.hCount)) :: st.cache
              hCount := st.hCount + 1
              yAtJ := some y })
        else
          otherHash.map fun (y, p) =>
            (y, { st with
              cache := (q, (y, p, some st.hCount)) :: st.cache
              hCount := st.hCount + 1 })

private noncomputable def embedUpfrontHandler (jStar : ℕ) (q : M ⊕ Query)
    (stY : EmbedTrackState M Query Target Payload × Target) :
    PMF (ROMSignature.ForgerSpec M Query Sig Target q ×
      (EmbedTrackState M Query Target Payload × Target)) :=
  (embedTrackHandler signStep embedPayload otherHash jStar (PMF.pure stY.2) q stY.1).map
    fun (a, st') => (a, (st', stY.2))

private theorem embedTrackInv_step (keyMsg : Query → M)
    (hsignStep : SignStepPreserves keyMsg signStep) (jStar : ℕ) (μStar : PMF Target) :
    ∀ q (st : EmbedTrackState M Query Target Payload), EmbedTrackInv keyMsg jStar st →
      ∀ a st',
        (a, st') ∈ (embedTrackHandler signStep embedPayload otherHash jStar μStar q st).support →
          EmbedTrackInv keyMsg jStar st' := by
  rintro (m | hq) st ⟨hnone, hsign, hlt, hyj⟩ a st' hstep <;>
    dsimp only [embedTrackHandler] at hstep
  · supp_cases hstep with ⟨⟨sig, cache', signed'⟩, hsupp, rfl, rfl⟩
    obtain ⟨hsign', hsome⟩ := hsignStep m st.cache st.signed sig cache' signed' hsupp
    exact ⟨hnone, hsign' hsign,
      fun q y p k hm => hlt q y p k (hsome q y p k hm),
      fun q y p hm => hyj q y p (hsome q y p jStar hm)⟩
  · cases hlu : st.cache.lookup hq with
    | some _ =>
      supp_cases hstep [hlu]
      exact ⟨hnone, hsign, hlt, hyj⟩
    | none =>
      supp_cases hstep [hlu] with ⟨heq, y, -, rfl, rfl⟩ | ⟨heq, yp, -, rfl, rfl⟩
      · obtain ⟨hsign', hlt'⟩ := cache_cons_indexed hq y embedPayload hsign hlt
        refine ⟨fun hle => by dsimp only at hle; omega, hsign', hlt', fun q' y' p' hm => ?_⟩
        rcases hm with _ | ⟨_, htl⟩
        · rfl
        · have := hlt q' y' p' jStar htl
          omega
      · obtain ⟨hsign', hlt'⟩ := cache_cons_indexed hq yp.1 yp.2 hsign hlt
        refine ⟨fun hle => hnone (Nat.le_of_succ_le hle), hsign', hlt', fun q' y' p' hm => ?_⟩
        rcases hm with _ | ⟨_, htl⟩
        · exact absurd rfl heq
        · exact hyj q' y' p' htl

private theorem embedTrack_sim_embedUpfront {α : Type} (keyMsg : Query → M)
    (hsignStep : SignStepPreserves keyMsg signStep) (jStar : ℕ) (μStar : PMF Target)
    (prog : ProbOracleComp (ROMSignature.ForgerSpec M Query Sig Target) α) :
    (ProbOracleComp.runWith
      (embedTrackHandler signStep embedPayload otherHash jStar μStar) prog
      ⟨[], [], 0, none⟩).bind
      (fun (out, st) => (embedRelate μStar st).map (out, ·)) =
    μStar.bind fun yStar =>
      ProbOracleComp.runWith
        (embedUpfrontHandler signStep embedPayload otherHash jStar) prog
        (⟨[], [], 0, none⟩, yStar) := by
  have hsim := ProbOracleComp.runWith_simulation_of_invariant
    (embedTrackHandler signStep embedPayload otherHash jStar μStar)
    (embedUpfrontHandler signStep embedPayload otherHash jStar)
    (embedRelate μStar) (EmbedTrackInv keyMsg jStar)
    (embedTrackInv_step signStep embedPayload otherHash keyMsg hsignStep jStar μStar)
    (fun q st hinv => by
      rcases q with m | hq
      · cases hyj : st.yAtJ <;>
          simp only [embedRelate, hyj, embedUpfrontHandler, embedTrackHandler,
            PMF.map, Function.comp_def, pmf_norm]
        exact PMF.bind_comm _ _ _
      · cases hlu : st.cache.lookup hq with
        | some _ =>
          cases hyj : st.yAtJ <;>
            simp only [embedRelate, hyj, embedUpfrontHandler, embedTrackHandler, hlu,
              PMF.map, Function.comp_def, pmf_norm]
        | none =>
          by_cases heq : st.hCount = jStar
          · simp only [embedRelate, hinv.1 heq.le, embedUpfrontHandler, embedTrackHandler,
              hlu, heq, ↓reduceIte, PMF.map, Function.comp_def, pmf_norm]
          · cases hyj : st.yAtJ <;>
              simp only [embedRelate, hyj, embedUpfrontHandler, embedTrackHandler,
                hlu, heq, ↓reduceIte, PMF.map, Function.comp_def, pmf_norm]
            exact PMF.bind_comm _ _ _)
    prog ⟨[], [], 0, none⟩ (by simp [EmbedTrackInv])
  simpa only [embedRelate, PMF.bind_map, Function.comp_def] using hsim

private theorem embedUpfrontHandler_yStar_step (jStar : ℕ) (yStar : Target)
    (q : M ⊕ Query) (s : EmbedTrackState M Query Target Payload × Target) (hyS : s.2 = yStar)
    (a : ROMSignature.ForgerSpec M Query Sig Target q)
    (s' : EmbedTrackState M Query Target Payload × Target)
    (hstep : (a, s') ∈
      (embedUpfrontHandler signStep embedPayload otherHash jStar q s).support) :
    s'.2 = yStar := by
  supp_cases hstep [embedUpfrontHandler]
  exact hyS

/-- Projecting `embedUpfrontHandler` (dropping `yStar`) onto a `ProbComp` stateful handler `invH`
matches `ProbComp.eval ((prog.runState invH).run (proj init))`. -/
private theorem embedUpfront_map_state_eq_runState {σ α : Type} (jStar : ℕ) (yStar : Target)
    (invH : (q : M ⊕ Query) → StateT σ ProbComp (ROMSignature.ForgerSpec M Query Sig Target q))
    (proj : EmbedTrackState M Query Target Payload → σ)
    (hstep : ∀ q (st : EmbedTrackState M Query Target Payload),
      (embedTrackHandler signStep embedPayload otherHash jStar (PMF.pure yStar) q st).map
        (fun (a, st') => (a, proj st')) =
      ProbComp.eval (invH q (proj st)))
    (prog : ProbOracleComp (ROMSignature.ForgerSpec M Query Sig Target) α) :
    (ProbOracleComp.runWith
      (embedUpfrontHandler signStep embedPayload otherHash jStar) prog
      (⟨[], [], 0, none⟩, yStar)).map (fun (out, (st, _)) => (out, proj st)) =
    ProbComp.eval ((prog.runState invH).run (proj ⟨[], [], 0, none⟩)) := by
  rw [ProbOracleComp.eval_runState]
  refine ProbOracleComp.runWith_map_state_of_invariant
    (embedUpfrontHandler signStep embedPayload otherHash jStar)
    (fun q s => ProbComp.eval (invH q s))
    (fun (st, _) => proj st) (fun (_, yS) => yS = yStar)
    (embedUpfrontHandler_yStar_step signStep embedPayload otherHash jStar yStar)
    (fun q ⟨st, _⟩ hyS => ?_) prog (⟨[], [], 0, none⟩, yStar) rfl
  subst hyS
  simpa only [embedUpfrontHandler, PMF.map_comp, Function.comp_def] using hstep q st

private noncomputable def embedViewHandler (jStar : ℕ) (μStar : PMF Target)
    (q : M ⊕ Query) (st : List (Query × (Target × Payload × Option ℕ)) × List M × ℕ) :
    PMF (ROMSignature.ForgerSpec M Query Sig Target q ×
      (List (Query × (Target × Payload × Option ℕ)) × List M × ℕ)) :=
  (embedTrackHandler signStep embedPayload otherHash jStar μStar q ⟨st.1, st.2.1, st.2.2, none⟩).map
    fun (a, st') => (a, (st'.cache, st'.signed, st'.hCount))

private theorem embedTrackHandler_step_map_view (jStar : ℕ) (μStar : PMF Target)
    (q : M ⊕ Query) (st : EmbedTrackState M Query Target Payload) :
    (embedTrackHandler signStep embedPayload otherHash jStar μStar q st).map
      (fun (a, st') => (a, (st'.cache, st'.signed, st'.hCount))) =
    embedViewHandler signStep embedPayload otherHash jStar μStar q
      (st.cache, st.signed, st.hCount) := by
  rcases q with m | hq
  · simp [embedTrackHandler, embedViewHandler, pmf_norm]
  · dsimp only [embedTrackHandler, embedViewHandler]
    cases st.cache.lookup hq with
    | some _ => simp [pmf_norm]
    | none => by_cases hcnt : st.hCount = jStar <;> simp [hcnt, pmf_norm]

private theorem embedTrackHandler_step_map_view_indep (μ : PMF Target) (j : ℕ)
    (q : M ⊕ Query) (st : EmbedTrackState M Query Target Payload) :
    (embedTrackHandler signStep embedPayload (μ.map (·, embedPayload)) j μ q st).map
      (fun (a, st') => (a, (st'.cache, st'.signed, st'.hCount))) =
    embedViewHandler signStep embedPayload (μ.map (·, embedPayload)) 0 μ q
      (st.cache, st.signed, st.hCount) := by
  rcases q with m | hq
  · simp [embedTrackHandler, embedViewHandler, pmf_norm]
  · dsimp only [embedTrackHandler, embedViewHandler]
    cases st.cache.lookup hq with
    | some _ => simp [pmf_norm]
    | none => split_ifs <;> simp [pmf_norm]

/-- Shared target-embedding inequality for both `saltedScheme` and `detScheme`: guessing `jStar`
and checking `stateHitCheck` under `embedTrackHandler` with uniform embedded target is bounded by
the target-inversion probability of any `ProbComp` stateful inverter handler `invH` to which
`embedTrackHandler` projects. -/
private theorem embedTrack_uniform_guess_le_targetInv {PK SK Preimage σ : Type}
    [DecidableEq M] [DecidableEq Target] [Fintype Target] [Nonempty Target]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (pk : PK) {q_H : ℕ}
    (prog : ProbOracleComp (ROMSignature.ForgerSpec M Query Sig Target) (M × Sig))
    (hhash : IsCostBounded (Sum.elim (fun _ => 0) ROMSignature.hashCost) prog q_H)
    (keyMsg : Query → M) (forgeryQuery : M → Sig → Query) (sigPreimage : Sig → Option Preimage)
    (hkeyMsg : ∀ m sig, keyMsg (forgeryQuery m sig) = m)
    (hsignStep : SignStepPreserves keyMsg signStep)
    (invH : ℕ → Target → (q : M ⊕ Query) →
      StateT σ ProbComp (ROMSignature.ForgerSpec M Query Sig Target q))
    (proj : EmbedTrackState M Query Target Payload → σ)
    (hstep : ∀ jStar yStar q st,
      (embedTrackHandler signStep embedPayload otherHash jStar (PMF.pure yStar) q st).map
        (fun (a, st') => (a, proj st')) =
      ProbComp.eval (invH jStar yStar q (proj st))) :
    ((PMF.uniformOfFintype (Fin (q_H + 1))).bind fun jStar =>
      (ProbOracleComp.runWith
        (embedTrackHandler signStep embedPayload otherHash jStar.val (PMF.uniformOfFintype Target))
        prog ⟨[], [], 0, none⟩).bind
      fun ((mStar, sig), st) =>
        stateHitCheck (sys.check pk) q_H jStar mStar (forgeryQuery mStar sig) (sigPreimage sig)
          st.cache st.signed st.hCount) true ≤
    ((PMF.uniformOfFintype Target).bind fun yStar =>
      (PMF.uniformOfFintype (Fin (q_H + 1))).bind fun jStar =>
        (ProbComp.eval ((prog.runState (invH jStar.val yStar)).run
          (proj ⟨[], [], 0, none⟩))).bind fun (out, _) =>
            PMF.pure (sys.check pk yStar (sigPreimage out.2))) true := by
  rw [PMF.bind_comm (PMF.uniformOfFintype Target)]
  refine PMF.bind_apply_mono_on_support _ _ fun jStar _ => ?_
  have hinv (yStar : Target) :
      (ProbOracleComp.runWith
        (embedUpfrontHandler signStep embedPayload otherHash jStar.val) prog
        (⟨[], [], 0, none⟩, yStar)).map (fun (out, _) => sigPreimage out.2) =
      (ProbComp.eval ((prog.runState (invH jStar.val yStar)).run
        (proj ⟨[], [], 0, none⟩))).map fun (out, _) => sigPreimage out.2 := by
    simpa only [PMF.map_comp, Function.comp_def] using
      congrArg (PMF.map fun (out, _) => sigPreimage out.2)
        (embedUpfront_map_state_eq_runState signStep embedPayload otherHash jStar.val yStar
          (invH jStar.val yStar) proj (hstep jStar.val yStar) prog)
  have hrhs := ProbOracleComp.runWith_map_of_sampled_parameter prog
    (embedUpfrontHandler signStep embedPayload otherHash jStar.val) ⟨[], [], 0, none⟩
    (fun out : M × Sig => sigPreimage out.2) (sys.check pk)
    (embedTrack_sim_embedUpfront signStep embedPayload otherHash keyMsg hsignStep jStar.val
      (PMF.uniformOfFintype Target) prog)
    hinv (embedUpfrontHandler_yStar_step signStep embedPayload otherHash jStar.val)
  conv at hrhs =>
    lhs
    simp only [PMF.map, Function.comp_def, pmf_norm]
  rw [hrhs]
  refine PMF.bind_apply_mono_on_support _ _ fun ⟨⟨mStar, sig⟩, st⟩ hmem => ?_
  have hcount_le : st.hCount ≤ q_H := by
    simpa using ProbOracleComp.IsCostBounded.measure_runWith_le hhash _ EmbedTrackState.hCount
      (fun q s a s' hx => by
        rcases q with m | hq <;> dsimp only [embedTrackHandler, ROMSignature.hashCost] at hx ⊢
        · supp_cases hx
          exact le_rfl
        · cases hlu : s.cache.lookup hq <;> supp_cases hx [hlu] <;> simp) hmem
  obtain ⟨hnone, hsign, hlt, hyj⟩ :=
    ProbOracleComp.runWith_invariant _ (EmbedTrackInv keyMsg jStar.val)
      (embedTrackInv_step signStep embedPayload otherHash keyMsg hsignStep jStar.val
        (PMF.uniformOfFintype Target))
      prog ⟨[], [], 0, none⟩ (by simp [EmbedTrackInv]) (mStar, sig) st hmem
  refine stateHitCheck_le (sys.check pk) jStar mStar (forgeryQuery mStar sig) (sigPreimage sig)
    st.cache st.signed st.hCount
    (((embedRelate (PMF.uniformOfFintype Target) st).map
      fun p => sys.check pk p.2 (sigPreimage sig)) true)
    hcount_le
    (fun y p hm => hkeyMsg mStar sig ▸ hsign _ y p hm) (hlt _)
    (fun y p hm _ hchk => by
      rw [embedRelate, hyj _ y p hm]
      simp [hchk])
    (fun hcnt => by
      rw [embedRelate, hnone hcnt.le]
      simp [pmf_norm])

end Handlers

end EmbedTrack

/-- Shared Bellare–Rogaway guessing identity: if `track j` has visible state independent of `j`
and projects to `baseH`, then verifying against `baseH` equals `(q_H + 1)` times guessing
`jStar ← Fin (q_H + 1)` and checking `stateHitCheck` on `track jStar`. -/
private theorem runWith_uniform_guess_stateHitCheck
    {M Query Sig Target Preimage Payload BaseVal S : Type}
    [DecidableEq M] [DecidableEq Query] [Fintype Target] [Nonempty Target]
    (check : Target → Option Preimage → Bool)
    (forgeryQuery : M → Sig → Query) (sigPreimage : Sig → Option Preimage)
    (baseTarget : BaseVal → Target) (projVal : Target × Payload × Option ℕ → BaseVal)
    (hprojTarget : ∀ v, baseTarget (projVal v) = v.1)
    {q_H : ℕ}
    (prog : ProbOracleComp (ROMSignature.ForgerSpec M Query Sig Target) (M × Sig))
    (baseH : (q : M ⊕ Query) →
      StateT (List (Query × BaseVal) × List M) PMF (ROMSignature.ForgerSpec M Query Sig Target q))
    (track : ℕ → (q : M ⊕ Query) →
      StateT S PMF (ROMSignature.ForgerSpec M Query Sig Target q))
    (init : S)
    (view : S → List (Query × (Target × Payload × Option ℕ)) × List M × ℕ)
    (oracle : (q : M ⊕ Query) →
      StateT (List (Query × (Target × Payload × Option ℕ)) × List M × ℕ) PMF
        (ROMSignature.ForgerSpec M Query Sig Target q))
    (hinit : (view init).1 = [] ∧ (view init).2.1 = [])
    (hstep_indep : ∀ (j : Fin (q_H + 1)) q st,
      (track j.val q st).map (fun (a, t) => (a, view t)) = oracle q (view st))
    (hproj_base : ∀ q st,
      (track 0 q st).map (fun (a, t) =>
        (a, ((view t).1.map fun e => (e.1, projVal e.2), (view t).2.1))) =
      baseH q ((view st).1.map fun e => (e.1, projVal e.2), (view st).2.1))
    (postBase : (M × Sig) × (List (Query × BaseVal) × List M) → PMF Bool)
    (hpost : ∀ mStar sig cache signed,
      postBase ((mStar, sig), (cache, signed)) =
        (match cache.lookup (forgeryQuery mStar sig) with
        | some v => PMF.pure (baseTarget v)
        | none => PMF.uniformOfFintype Target).map fun y =>
          check y (sigPreimage sig) && !signed.contains mStar) :
    ((ProbOracleComp.runWith baseH prog ([], [])).bind postBase) true =
    (q_H + 1 : ℝ≥0∞) *
      ((PMF.uniformOfFintype (Fin (q_H + 1))).bind fun jStar =>
        (ProbOracleComp.runWith (track jStar.val) prog init).bind fun ((mStar, sig), st) =>
          stateHitCheck check q_H jStar mStar (forgeryQuery mStar sig) (sigPreimage sig)
            (view st).1 (view st).2.1 (view st).2.2) true := by
  let postTrack : (M × Sig) ×
      (List (Query × (Target × Payload × Option ℕ)) × List M × ℕ) → PMF (Bool × Fin (q_H + 1)) :=
    fun ((mStar, sig), (cache, signed, hCount)) =>
      checkWithHashIndex (fun y => check y (sigPreimage sig) && !signed.contains mStar)
        q_H hCount
        ((cache.lookup (forgeryQuery mStar sig)).map fun (y, _, idxOpt) => (y, idxOpt))
  have hguess := ProbOracleComp.runWith_map_state_uniform_guess (0 : Fin (q_H + 1))
    (fun j => track j.val) view oracle prog init postTrack hstep_indep
  simp only [Fintype.card_fin, Fin.val_zero, Nat.cast_add_one] at hguess
  have hproj := ProbOracleComp.runWith_map_state (track 0) baseH
    (fun st => ((view st).1.map fun e => (e.1, projVal e.2), (view st).2.1)) hproj_base prog init
  rw [hinit.1, hinit.2, List.map_nil] at hproj
  have hmatch :
      (ProbOracleComp.runWith baseH prog ([], [])).bind postBase =
      (((ProbOracleComp.runWith (track 0) prog init).map
        fun p => (p.1, view p.2)).bind postTrack).map Prod.fst := by
    rw [← hproj]
    simp only [postTrack, checkWithHashIndex, pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨mStar, sig⟩, st⟩ _ => ?_
    rw [hpost, List.lookup_map_snd (f := projVal)]
    cases (view st).1.lookup (forgeryQuery mStar sig) with
    | some v => simp only [Option.map_some, hprojTarget, pmf_norm]
    | none => simp only [Option.map_none, pmf_norm]
  rw [hmatch, hguess]
  congr 2
  refine PMF.bind_congr_on_support _ _ _ fun jStar _ => ?_
  simp only [postTrack, stateHitCheck, pmf_norm]

end GuessingHelper

/-! ### Classical ROM EUF-CMA for salted hash-and-sign -/

section SaltedReduction

variable {PK SK M Target Preimage : Type}

/-- Stateful handler of `saltedPSDistinguisher`: signing draws a uniform salt, queries the `PS`
oracle once for `(y, x)`, and overwrites `((m, r), y)` in the cache; hashing lazily draws uniform
targets. -/
@[expose] noncomputable def saltedPSHandler {Salt : Type} [DecidableEq M] [DecidableEq Salt]
    [Fintype Salt] [Nonempty Salt] [Fintype Target] [Nonempty Target] :
    (q : M ⊕ (M × Salt)) →
      StateT (List ((M × Salt) × Target) × List M)
        (ProbOracleComp (fun _ : Unit => Target × Option Preimage))
        (ROMSignature.ForgerSpec M (M × Salt) (Salt × Option Preimage) Target q)
  | .inl m => fun (cache, signed) => do
      let r ← ProbOracleComp.sample (ProbComp.uniform Salt)
      let yx ← ProbOracleComp.query ()
      return ((r, yx.2), (((m, r), yx.1) :: cache, m :: signed))
  | .inr q => fun (cache, signed) =>
      match cache.lookup q with
      | some y => pure (y, (cache, signed))
      | none => do
          let y ← ProbOracleComp.sample (ProbComp.uniform Target)
          return (y, ((q, y) :: cache, signed))

/-- Explicit `q_S`-query preimage-simulatability (`PS`) distinguisher for `saltedScheme`: runs
`forger` against `saltedPSHandler`, verifies the output against the resulting cache (drawing a
fresh uniform target if unqueried), and accepts iff the forgery verifies on an unsigned message. -/
@[expose] noncomputable def saltedPSDistinguisher [DecidableEq M]
    [DecidableEq Target] [Fintype Target] [Nonempty Target]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (Salt : Type)
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    (forger : PK → ProbOracleComp
      (ROMSignature.ForgerSpec M (M × Salt) (Salt × Option Preimage) Target)
      (M × (Salt × Option Preimage))) :
    PSDistinguisher PK Target Preimage := fun pk => do
  let ((mStar, (rStar, sigStar)), (cache, signed)) ← (OracleComp.interpret
    (OracleComp.sumHandler
      (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
      (saltedPSHandler (M := M) (Salt := Salt) (Target := Target) (Preimage := Preimage)))
    (forger pk)).run ([], [])
  let yStar ←
    match cache.lookup (mStar, rStar) with
    | some y => pure y
    | none => ProbOracleComp.sample (ProbComp.uniform Target)
  return sys.check pk yStar sigStar && !signed.contains mStar

/-- `saltedPSDistinguisher` makes at most `q_S` queries to the `PS` oracle whenever `forger` makes
at most `q_S` signing queries (independent of `q_H`). -/
theorem saltedPSDistinguisher_queryBound {Salt : Type} [DecidableEq M] [DecidableEq Salt]
    [DecidableEq Target] [Fintype Salt] [Nonempty Salt] [Fintype Target] [Nonempty Target]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage)
    (forger : PK → ProbOracleComp
      (ROMSignature.ForgerSpec M (M × Salt) (Salt × Option Preimage) Target)
      (M × (Salt × Option Preimage)))
    {q_S q_H : ℕ} (hforger : ProbForgerCallBounded forger q_S q_H) (pk : PK) :
    (saltedPSDistinguisher sys Salt forger pk).IsQueryBounded q_S := by
  dsimp only [saltedPSDistinguisher]
  refine (ProbOracleComp.IsCostBounded.run_interpret (fun q st => ?_) (hforger pk).1
    ([], [])).bind_zero_right fun ⟨⟨mStar, rStar, sigStar⟩, cache, signed⟩ => ?_
  · rcases q with m | hq <;> simp only [ROMSignature.signingCost, StateT.run, saltedPSHandler]
    · exact ProbOracleComp.isCostBounded_sample_bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query ()).bind_pure
    · cases st.1.lookup hq with
      | some _ => exact .pure _ 0
      | none => exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0
  · dsimp only
    cases cache.lookup (mStar, rStar) with
    | some y => exact (OracleComp.IsCostBounded.pure y 0).bind_pure
    | none => exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0

/-- Stateful handler of `saltedInverter`: signing simulates `(y, x) ← sampleSimPair pk` and
overwrites the cache without advancing `hCount`; the `jStar`-th fresh direct hash query embeds
the challenge target `yStar`. -/
@[expose] noncomputable def saltedInvHandler {Salt : Type} [DecidableEq M] [DecidableEq Salt]
    [Fintype Salt] [Nonempty Salt] [Fintype Target] [Nonempty Target]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (pk : PK)
    (jStar : ℕ) (yStar : Target) :
    (q : M ⊕ (M × Salt)) →
      StateT (List ((M × Salt) × Target) × ℕ) ProbComp
        (ROMSignature.ForgerSpec M (M × Salt) (Salt × Option Preimage) Target q)
  | .inl m => fun (cache, hCount) => do
      let r ← ProbComp.uniform Salt
      let yx ← sys.sampleSimPair pk
      return ((r, yx.2), (((m, r), yx.1) :: cache, hCount))
  | .inr q => fun (cache, hCount) =>
      match cache.lookup q with
      | some y => pure (y, (cache, hCount))
      | none => do
          let y ← if hCount = jStar then pure yStar else ProbComp.uniform Target
          return (y, ((q, y) :: cache, hCount + 1))

/-- Explicit preimage inverter (`INV` reduction) for `saltedScheme`: guesses the forgery's fresh
direct-hash (or unqueried verification) index `jStar ← Fin (q_H + 1)`, embeds the challenge target
`yStar` there, simulates all signing queries via `sampleSimPair pk`, and outputs the candidate
preimage. -/
@[expose] noncomputable def saltedInverter [DecidableEq M]
    [Fintype Target] [Nonempty Target]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (Salt : Type)
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] (q_H : ℕ)
    (forger : PK → ProbOracleComp
      (ROMSignature.ForgerSpec M (M × Salt) (Salt × Option Preimage) Target)
      (M × (Salt × Option Preimage)))
    (pk : PK) (yStar : Target) : ProbComp (Option Preimage) := do
  let jStar ← ProbComp.unifFin q_H
  let ((_, (_, sigStar)), _) ←
    ((forger pk).runState (saltedInvHandler sys pk jStar.val yStar)).run ([], 0)
  return sigStar

/-! #### Proof of classical ROM EUF-CMA for `saltedScheme` -/

private noncomputable def saltedSamplePre {Salt : Type} [Fintype Target] [Finite Preimage]
    [Fintype Salt] [Nonempty Salt]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (sk : SK) (_ : M) :
    PMF (Salt × (Target → Option Preimage)) := do
  let r ← PMF.uniformOfFintype Salt
  let f ← PMF.pi fun y => ProbComp.eval (sys.invert sk y)
  return (r, f)

private theorem saltedSamplePre_minEnt {Salt : Type} [Fintype Target]
    [Finite Preimage] [Fintype Salt] [Nonempty Salt]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (sk : SK) (m : M) (q : M × Salt) :
    ((saltedSamplePre sys sk m).map (fun coins => (m, coins.1))) q ≤
      (Fintype.card Salt : ℝ≥0∞)⁻¹ := by
  have hmap : (saltedSamplePre sys sk m).map (fun coins => (m, coins.1)) =
      (PMF.uniformOfFintype Salt).map ((m, ·) ∘ id) := by
    simp [saltedSamplePre, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      ← PMF.bind_pure_comp, Function.comp_def]
  rw [hmap]
  exact RandomOracle.map_comp_apply_le_of_injective (fun _ _ h => (Prod.mk.inj h).2)
    (fun r => by simpa only [PMF.map_id] using (PMF.uniformOfFintype_apply r).le) q

/-- Exact game-0 representation of `ROMSignature.worldGame (saltedScheme sys Salt)` via
`RandomOracle.lazyProgramHandler`. -/
private theorem saltedWorldEufCma_eq_lazyProgram {Salt : Type} [DecidableEq M] [DecidableEq Salt]
    [DecidableEq Target] [Fintype Target] [Nonempty Target] [Finite Preimage]
    [Fintype Salt] [Nonempty Salt]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage)
    (forger : PK → ProbOracleComp
      (ROMSignature.ForgerSpec M (M × Salt) (Salt × Option Preimage) Target)
      (M × (Salt × Option Preimage))) :
    ROMSignature.worldGame (saltedScheme sys Salt) forger eufCmaAccept =
      (ProbComp.eval sys.keyGen).bind fun keys =>
        (ProbOracleComp.runWith
          (RandomOracle.lazyProgramHandler
            (PMF.uniformOfFintype Target) (fun _ : M => true)
            (fun _ h => absurd h (by decide))
            (saltedSamplePre sys keys.2) (fun m coins => (m, coins.1))
            (fun m coins y log => ((coins.1, coins.2 y), m :: log)))
          (forger keys.1) ([], [])).bind fun ((mStar, (rStar, sigStar)), (cache, signed)) =>
            ((ROMSignature.oracle Target (mStar, rStar)).run cache).map fun (yStar, _) =>
              sys.check keys.1 yStar sigStar && !signed.contains mStar := by
  unfold ROMSignature.worldGame
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ _ => ?_
  rw [eval_world_eufCmaAccept]
  congr 1
  · congr 1
    funext q ⟨cache, signed⟩
    cases q <;> simp only [ROMSignature.handler, saltedScheme, RandomOracle.lazyProgramHandler,
      saltedSamplePre, ROMSignature.oracle, interp_norm, pmf_norm, ↓reduceDIte] <;> rfl
  · funext ⟨⟨mStar, rStar, sigStar⟩, cache, signed⟩
    simp only [saltedScheme, interp_norm, pmf_norm, PMF.map]

/-- Game 1 (overwrite programming) coincides exactly with `psExperimentReal` on
`saltedPSDistinguisher`. -/
private theorem saltedOverwrite_eq_psExperimentReal {Salt : Type} [DecidableEq M] [DecidableEq Salt]
    [DecidableEq Target] [Fintype Target] [Nonempty Target] [Finite Preimage]
    [Fintype Salt] [Nonempty Salt]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage)
    (forger : PK → ProbOracleComp
      (ROMSignature.ForgerSpec M (M × Salt) (Salt × Option Preimage) Target)
      (M × (Salt × Option Preimage))) :
    (ProbComp.eval sys.keyGen).bind (fun keys =>
      (ProbOracleComp.runWith
        (RandomOracle.overwriteProgramHandler
          (PMF.uniformOfFintype Target) (fun _ : M => true)
          (fun _ h => absurd h (by decide))
          (saltedSamplePre sys keys.2) (fun m coins => (m, coins.1))
          (fun m coins y log => ((coins.1, coins.2 y), m :: log)))
        (forger keys.1) ([], [])).bind fun ((mStar, (rStar, sigStar)), (cache, signed)) =>
          ((ROMSignature.oracle Target (mStar, rStar)).run cache).map fun (yStar, _) =>
            sys.check keys.1 yStar sigStar && !signed.contains mStar) =
      ProbComp.eval (psExperimentReal sys (saltedPSDistinguisher sys Salt forger)) := by
  simp only [psExperimentReal, saltedPSDistinguisher, runWith_norm, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ _ => ?_
  have hrun :
      ProbOracleComp.runWith
        (RandomOracle.overwriteProgramHandler
          (PMF.uniformOfFintype Target) (fun _ : M => true)
          (fun _ h => absurd h (by decide))
          (saltedSamplePre sys sk) (fun m coins => (m, coins.1))
          (fun m coins y log => ((coins.1, coins.2 y), m :: log)))
        (forger pk) ([], []) =
      ProbOracleComp.runWith
        (fun q state => OracleComp.evalWith
          (OracleComp.sumHandler ProbComp.unifOracle fun _ =>
            ProbComp.eval (sys.sampleRealPair sk))
          ((saltedPSHandler (M := M) (Salt := Salt) (Target := Target)
            (Preimage := Preimage) q).run state))
        (forger pk) ([], []) := by
    congr 1; funext q ⟨cache, signed⟩
    rcases q with m | hq
    · simp only [RandomOracle.overwriteProgramHandler, saltedSamplePre, saltedPSHandler,
        TrapdoorPreimageSystem.sampleRealPair, ↓reduceDIte, StateT.run, runWith_norm, pmf_norm,
        ProbComp.eval_uniform]
      pmf_swap with r y
      rw [← PMF.pi_map_eval (fun t => ProbComp.eval (sys.invert sk t)) y, PMF.bind_map]; rfl
    · simp only [RandomOracle.overwriteProgramHandler, saltedPSHandler, memoize, StateT.run]
      cases cache.lookup hq <;> simp only [runWith_norm, pmf_norm, ProbComp.eval_uniform]
  rw [hrun]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨mStar, rStar, sigStar⟩, cache, signed⟩ _ => ?_
  cases hlu : cache.lookup (mStar, rStar) with
  | some y =>
    rw [ROMSignature.run_oracle_of_lookup_eq_some hlu]
    simp only [runWith_norm, pmf_norm]
  | none =>
    rw [ROMSignature.run_oracle_of_lookup_eq_none hlu]
    simp only [runWith_norm, pmf_norm, ProbComp.eval_uniform]

private noncomputable def saltedSignStep {Salt : Type} [Fintype Salt] [Nonempty Salt]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (pk : PK)
    (m : M) (cache : List ((M × Salt) × (Target × Unit × Option ℕ))) (signed : List M) :
    PMF ((Salt × Option Preimage) × List ((M × Salt) × (Target × Unit × Option ℕ)) × List M) := do
  let r ← PMF.uniformOfFintype Salt
  let yx ← ProbComp.eval (sys.sampleSimPair pk)
  return ((r, yx.2), ((m, r), (yx.1, (), none)) :: cache, m :: signed)

private theorem saltedSignStep_preserves {Salt : Type} [Fintype Salt] [Nonempty Salt]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (pk : PK) :
    SignStepPreserves (M := M) (Query := M × Salt) (Target := Target) (Payload := Unit)
      Prod.fst (saltedSignStep sys pk) := by
  intro m cache signed sig cache' signed' hsupp
  supp_cases hsupp [saltedSignStep] with ⟨r, yx, -, rfl, rfl, rfl⟩
  refine ⟨fun hsign => cache_cons_unindexed (keyMsg := Prod.fst) (m, r) yx.1 () hsign,
    fun q y p k hm => ?_⟩
  rcases hm with _ | ⟨_, htl⟩
  exact htl

/-- Key-fixed `G2` (simulated `PS` signing) is bounded by `(q_H + 1)` times the success of
`saltedInverter` on `Signature.targetExperiment`. -/
private theorem saltedSim_le_mul_targetExperiment {Salt : Type} [DecidableEq M] [DecidableEq Salt]
    [DecidableEq Target] [Fintype Salt] [Nonempty Salt] [Fintype Target] [Nonempty Target]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage)
    (forger : PK → ProbOracleComp
      (ROMSignature.ForgerSpec M (M × Salt) (Salt × Option Preimage) Target)
      (M × (Salt × Option Preimage)))
    {q_S q_H : ℕ} (hforger : ProbForgerCallBounded forger q_S q_H) :
    Experiment.succProbability (psExperimentSim sys (saltedPSDistinguisher sys Salt forger)) ≤
      (q_H + 1 : ℝ≥0) *
        Experiment.succProbability (Signature.targetExperiment sys.toRawScheme
          (fun _ => ProbComp.uniform Target) (saltedInverter sys Salt q_H forger)) := by
  rw [Experiment.succProbability, Game.succProbability_le_iff_apply_true_le]
  simp only [psExperimentSim, Signature.targetExperiment, TrapdoorPreimageSystem.toRawScheme,
    Experiment.succProbability, Game.coe_succProbability_ennreal, ENNReal.coe_mul,
    ENNReal.coe_add, ENNReal.coe_natCast, ENNReal.coe_one, ProbComp.eval_bind]
  refine PMF.bind_apply_le_mul_bind_apply _ fun ⟨pk, _⟩ => ?_
  conv_lhs => simp only [saltedPSDistinguisher, runWith_norm, pmf_norm]
  conv_rhs => simp only [saltedInverter, pmf_norm, ProbComp.eval_uniform, ProbComp.eval_unifFin]
  rw [runWith_uniform_guess_stateHitCheck (q_H := q_H) (sys.check pk) (fun m s => (m, s.1)) Prod.snd
      id (fun v => v.1) (fun _ => rfl) (forger pk) _
      (fun j => embedTrackHandler (saltedSignStep (M := M) (Salt := Salt) sys pk) ()
        ((PMF.uniformOfFintype Target).map (·, ())) j (PMF.uniformOfFintype Target))
      ⟨[], [], 0, none⟩ (fun st => (st.cache, st.signed, st.hCount))
      (embedViewHandler (saltedSignStep (M := M) (Salt := Salt) sys pk) ()
        ((PMF.uniformOfFintype Target).map (·, ())) 0 (PMF.uniformOfFintype Target))
      ⟨rfl, rfl⟩
      (fun j => embedTrackHandler_step_map_view_indep
        (saltedSignStep (M := M) (Salt := Salt) sys pk) () (PMF.uniformOfFintype Target) j.val)
      (fun q st => by
        rcases q with m | hq
        · simp only [embedTrackHandler, saltedSignStep, saltedPSHandler, StateT.run,
            runWith_norm, pmf_norm, ProbComp.eval_uniform]
          exact PMF.bind_congr_on_support _ _ _ fun _ _ => (PMF.bind_pure_comp _ _).symm
        · dsimp only [embedTrackHandler, saltedPSHandler, StateT.run]
          rw [List.lookup_map_snd (f := Prod.fst)]
          cases st.cache.lookup hq with
          | some _ => simp only [Option.map_some, runWith_norm, pmf_norm]
          | none =>
            by_cases h0 : st.hCount = 0 <;>
              simp only [Option.map_none, h0, ↓reduceIte, runWith_norm, pmf_norm,
                ProbComp.eval_uniform] <;>
              exact (PMF.bind_pure_comp _ _).symm)
      _ (fun mStar sig cache signed => by
        cases cache.lookup (mStar, sig.1) <;> simp [runWith_norm, pmf_norm, ProbComp.eval_uniform])]
  refine mul_le_mul_of_nonneg_left
    (embedTrack_uniform_guess_le_targetInv (saltedSignStep (M := M) (Salt := Salt) sys pk) ()
      ((PMF.uniformOfFintype Target).map (·, ())) sys pk (forger pk) (hforger pk).2
      Prod.fst (fun m s => (m, s.1)) Prod.snd (fun _ _ => rfl) (saltedSignStep_preserves sys pk)
      (saltedInvHandler sys pk) (fun st => (st.cache.map fun e => (e.1, e.2.1), st.hCount))
      fun jStar yStar q st => by
        rcases q with m | hq
        · simp only [embedTrackHandler, saltedSignStep, saltedInvHandler, pmf_norm,
            ProbComp.eval_uniform]
          exact PMF.bind_congr_on_support _ _ _ fun _ _ => (PMF.bind_pure_comp _ _).symm
        · dsimp only [embedTrackHandler, saltedInvHandler]
          rw [List.lookup_map_snd (f := Prod.fst)]
          cases st.cache.lookup hq with
          | some _ => simp only [Option.map_some, pmf_norm]
          | none =>
            by_cases heq : st.hCount = jStar
            · simp only [Option.map_none, heq, ↓reduceIte, pmf_norm, List.map_cons]
            · simp only [Option.map_none, heq, ↓reduceIte, pmf_norm, ProbComp.eval_uniform,
                List.map_cons]
              exact (PMF.bind_pure_comp _ _).symm)
    zero_le

/-- **Classical ROM EUF-CMA reduction for salted hash-and-sign (`ProbOracleComp` form)**,
after `[KosugeXagawa2022]`, Theorem 1 (classical-ROM specialization, p. 18) and Figure 4, adapted
for finite classical adversaries with explicit `Option Preimage` failure (no retry, so `q'_sign =
q_sign`) and concrete salt-collision slack: for any probabilistic ROM forger making at most `q_S`
signing queries and `q_H` direct hash queries,
`Pr[EUF-CMA] ≤ (q_H + 1) * Pr[INV(saltedInverter)] + Adv^PS(saltedPSDistinguisher) +`
`(q_S * q_H + q_S.choose 2) / |Salt|`.
Every reduction is an explicit finite program with query bounds (no runtime certificate claimed;
tracked in #7068). -/
theorem saltedRomWorldEufCma_succProbability_le {Salt : Type} [DecidableEq M] [DecidableEq Salt]
    [DecidableEq Target] [Fintype Salt] [Nonempty Salt] [Fintype Target] [Nonempty Target]
    [Finite Preimage]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage)
    (forger : PK → ProbOracleComp
      (ROMSignature.ForgerSpec M (M × Salt) (Salt × Option Preimage) Target)
      (M × (Salt × Option Preimage)))
    {q_S q_H : ℕ} (hforger : ProbForgerCallBounded forger q_S q_H) :
    Game.succProbability
        (ROMSignature.worldGame (saltedScheme sys Salt) forger eufCmaAccept) ≤
      (q_H + 1 : ℝ≥0) *
        Experiment.succProbability
          (Signature.targetExperiment sys.toRawScheme (fun _ => ProbComp.uniform Target)
            (saltedInverter sys Salt q_H forger)) +
      Experiment.advantage
        (psExperimentReal sys (saltedPSDistinguisher sys Salt forger))
        (psExperimentSim sys (saltedPSDistinguisher sys Salt forger)) +
      ((q_S * q_H + q_S.choose 2 : ℕ) : ℝ≥0) * (Fintype.card Salt : ℝ≥0)⁻¹ := by
  have h01 :
      Game.advantage
        (ROMSignature.worldGame (saltedScheme sys Salt) forger eufCmaAccept)
        (ProbComp.eval (psExperimentReal sys (saltedPSDistinguisher sys Salt forger))) ≤
      ((q_S * q_H + q_S.choose 2 : ℕ) : ℝ≥0) * (Fintype.card Salt : ℝ≥0)⁻¹ := by
    rw [saltedWorldEufCma_eq_lazyProgram, ← saltedOverwrite_eq_psExperimentReal]
    peel_binds keys
    have hcard_ne : (Fintype.card Salt : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    ro_reprogram using [
      (hforger keys.1).1.of_le fun q => by rcases q with _ | _ | _ <;> rfl,
      (hforger keys.1).2.of_le fun q => by rcases q with _ | _ | _ <;> rfl]
    intro m _ q
    simpa only [ENNReal.coe_inv hcard_ne, ENNReal.coe_natCast] using
      saltedSamplePre_minEnt sys keys.2 m q
  game_trans
    [ProbComp.eval (psExperimentReal sys (saltedPSDistinguisher sys Salt forger)),
     ProbComp.eval (psExperimentSim sys (saltedPSDistinguisher sys Salt forger))]
    using [h01, le_rfl, saltedSim_le_mul_targetExperiment sys forger hforger]

/-- Lift a `ROMSignature.Forger` whose coin distribution is realized by `coinSampler : ProbComp`
into a `ProbOracleComp` forger. -/
@[expose] def liftForger {PK M Sig Query Digest : Type}
    (A : ROMSignature.Forger PK M Sig Query Digest) (coinSampler : ProbComp A.Coins)
    (pk : PK) : ProbOracleComp (ROMSignature.ForgerSpec M Query Sig Digest) (M × Sig) := do
  let coins ← ProbOracleComp.sample coinSampler
  ROMSignature.liftOracleForger (A.forge pk coins)

/-- `liftForger` preserves both signing and hash call budgets. -/
theorem probForgerCallBounded_liftForger {PK M Sig Query Digest : Type}
    {A : ROMSignature.Forger PK M Sig Query Digest} (coinSampler : ProbComp A.Coins)
    {q_S q_H : ℕ} (hA : A.CallBounded q_S q_H) :
    ProbForgerCallBounded (liftForger A coinSampler) q_S q_H := by
  intro pk
  refine ⟨?_, ?_⟩
  · simpa only [liftForger, zero_add] using
      (ProbOracleComp.isCostBounded_sample ROMSignature.signingCost coinSampler).bind
        fun coins => (probForgerCallBounded_liftOracleForger hA coins pk).1
  · simpa only [liftForger, zero_add] using
      (ProbOracleComp.isCostBounded_sample ROMSignature.hashCost coinSampler).bind
        fun coins => (probForgerCallBounded_liftOracleForger hA coins pk).2

/-- When `A.coins = ProbComp.eval coinSampler`, `ROMSignature.eufCmaGame scheme A` equals
`ROMSignature.worldGame scheme (liftForger A coinSampler) eufCmaAccept`. -/
theorem eufCmaGame_eq_worldGame_liftForger {PK SK M Sig Query Digest : Type}
    [DecidableEq M] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    (scheme : ROMSignature.Scheme PK SK M Sig Query Digest)
    (A : ROMSignature.Forger PK M Sig Query Digest) (coinSampler : ProbComp A.Coins)
    (hcoins : A.coins = ProbComp.eval coinSampler) :
    ROMSignature.eufCmaGame scheme A =
      ROMSignature.worldGame scheme (liftForger A coinSampler) eufCmaAccept := by
  rw [ROMSignature.eufCmaGame_eq_worldGame, hcoins]
  unfold ROMSignature.worldGame
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ _ => ?_
  simp only [eval_world_eufCmaAccept, liftForger, runWith_norm, pmf_norm]
  exact PMF.bind_congr_on_support _ _ _ fun s _ => eval_world_eufCmaAccept ..

/-- **Classical ROM EUF-CMA reduction for salted hash-and-sign (`ROMSignature.eufCmaGame` form)**,
after `[KosugeXagawa2022]`, Theorem 1 (classical-ROM specialization, p. 18), without retry.
Applies to `ROMSignature.Forger` adversaries whose coin distribution `A.coins` is realized by a
finite `ProbComp A.Coins` sampler (`hcoins : A.coins = ProbComp.eval coinSampler`). -/
theorem eufCmaGame_saltedScheme_succProbability_le {Salt : Type} [DecidableEq M] [DecidableEq Salt]
    [DecidableEq Target] [Fintype Salt] [Nonempty Salt] [Fintype Target] [Nonempty Target]
    [Finite Preimage]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage)
    (A : ROMSignature.Forger PK M (Salt × Option Preimage) (M × Salt) Target)
    (coinSampler : ProbComp A.Coins) (hcoins : A.coins = ProbComp.eval coinSampler)
    {q_S q_H : ℕ} (hA : A.CallBounded q_S q_H) :
    Game.succProbability (ROMSignature.eufCmaGame (saltedScheme sys Salt) A) ≤
      (q_H + 1 : ℝ≥0) *
        Experiment.succProbability
          (Signature.targetExperiment sys.toRawScheme (fun _ => ProbComp.uniform Target)
            (saltedInverter sys Salt q_H (liftForger A coinSampler))) +
      Experiment.advantage
        (psExperimentReal sys (saltedPSDistinguisher sys Salt (liftForger A coinSampler)))
        (psExperimentSim sys (saltedPSDistinguisher sys Salt (liftForger A coinSampler))) +
      ((q_S * q_H + q_S.choose 2 : ℕ) : ℝ≥0) * (Fintype.card Salt : ℝ≥0)⁻¹ := by
  rw [eufCmaGame_eq_worldGame_liftForger (saltedScheme sys Salt) A coinSampler hcoins]
  exact saltedRomWorldEufCma_succProbability_le sys (liftForger A coinSampler)
    (probForgerCallBounded_liftForger coinSampler hA)

end SaltedReduction

/-! ### Classical ROM EUF-CMA for deterministic unsalted hash-and-sign -/

section DetReduction

variable {PK SK M Target Preimage : Type}

/-- Any `ProbForgerCallBounded forger q_S q_H` makes at most `q_S + q_H` total external queries. -/
theorem ProbForgerCallBounded.isQueryBounded {Sig Query Digest : Type}
    {forger : PK → ProbOracleComp (ROMSignature.ForgerSpec M Query Sig Digest) (M × Sig)}
    {q_S q_H : ℕ} (hforger : ProbForgerCallBounded forger q_S q_H) (pk : PK) :
    (forger pk).IsQueryBounded (q_S + q_H) :=
  ((hforger pk).1.add (hforger pk).2).of_le fun q => by rcases q with _ | (_ | _) <;> rfl

/-- Stateful `PS`-oracle handler simulating `detScheme` for `detPSDistinguisher`. Every fresh
message `m` (whether queried via `Sign` or `H`) draws one `(y, x)` pair from the `PS` oracle and
caches `(m, (y, x))` for consistent replay across both oracles. -/
@[expose] def detPSHandler [DecidableEq M] :
    (q : M ⊕ M) →
      StateT (List (M × (Target × Option Preimage)) × List M)
        (ProbOracleComp (fun _ : Unit => Target × Option Preimage))
        (ROMSignature.ForgerSpec M M (Option Preimage) Target q)
  | .inl m => fun (cache, signed) =>
    match cache.lookup m with
    | some (_, x) => pure (x, (cache, m :: signed))
    | none => do
        let yx ← ProbOracleComp.query ()
        pure (yx.2, ((m, yx) :: cache, m :: signed))
  | .inr m => fun (cache, signed) =>
    match cache.lookup m with
    | some (y, _) => pure (y, (cache, signed))
    | none => do
        let yx ← ProbOracleComp.query ()
        pure (yx.1, ((m, yx) :: cache, signed))

/-- Multi-query `PS` distinguisher (`D_ps`) for deterministic unsalted hash-and-sign: runs the
forger using `detPSHandler` (at most `q_S + q_H` `PS` queries) and returns whether the forgery
verifies on an unsigned message. -/
@[expose] noncomputable def detPSDistinguisher [DecidableEq M] [DecidableEq Target]
    [Fintype Target] [Nonempty Target]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage)
    (forger : PK → ProbOracleComp
      (ROMSignature.ForgerSpec M M (Option Preimage) Target) (M × Option Preimage)) :
    PSDistinguisher PK Target Preimage := fun pk => do
  let ((mStar, sigStar), (cache, signed)) ←
    (OracleComp.interpret
      (OracleComp.sumHandler
        (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
        (detPSHandler (M := M) (Target := Target) (Preimage := Preimage)))
      (forger pk)).run ([], [])
  let yStar ←
    match cache.lookup mStar with
    | some (y, _) => pure y
    | none => ProbOracleComp.sample (ProbComp.uniform Target)
  return sys.check pk yStar sigStar && !signed.contains mStar

/-- `detPSDistinguisher` makes at most `q_S + q_H` queries to the `PS` oracle. -/
theorem detPSDistinguisher_queryBound [DecidableEq M] [DecidableEq Target]
    [Fintype Target] [Nonempty Target]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage)
    (forger : PK → ProbOracleComp
      (ROMSignature.ForgerSpec M M (Option Preimage) Target) (M × Option Preimage))
    {q_S q_H : ℕ} (hforger : ProbForgerCallBounded forger q_S q_H) (pk : PK) :
    (detPSDistinguisher sys forger pk).IsQueryBounded (q_S + q_H) := by
  dsimp only [detPSDistinguisher]
  refine (ProbOracleComp.IsCostBounded.run_interpret (fun q st => ?_)
    (hforger.isQueryBounded pk) ([], [])).bind_zero_right
    fun ⟨⟨mStar, sigStar⟩, cache, signed⟩ => ?_
  · rcases q with m | m <;> dsimp only [detPSHandler, StateT.run] <;>
      cases st.1.lookup m with
      | some _ => exact .pure _ 1
      | none => exact (ProbOracleComp.IsQueryBounded.query ()).bind_pure
  · dsimp only
    cases cache.lookup mStar with
    | some yx => exact (OracleComp.IsCostBounded.pure yx.1 0).bind_pure
    | none => exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0

/-- Stateful handler for `detPSOneDistinguisher`: embeds a pre-drawn target `yStar` at the
`jStar`-th fresh direct hash query (storing `none` as its preimage slot so a later `Sign` on that
message returns `none`), while answering all other fresh queries with `sys.sampleSimPair pk`. -/
@[expose] def detPSOneSimHandler [DecidableEq M]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (pk : PK) (jStar : ℕ) (yStar : Target)
    (q : M ⊕ M)
    (st : List (M × (Target × Option (Option Preimage) × Option ℕ)) × List M × ℕ) :
    ProbComp ((ROMSignature.ForgerSpec M M (Option Preimage) Target q) ×
      (List (M × (Target × Option (Option Preimage) × Option ℕ)) × List M × ℕ)) :=
  let (cache, signed, hCount) := st
  match q with
  | .inl m =>
    match cache.lookup m with
    | some (_, some x, _) => pure (x, (cache, m :: signed, hCount))
    | some (_, none, _) => pure (none, (cache, m :: signed, hCount))
    | none => do
        let yx ← sys.sampleSimPair pk
        pure (yx.2, ((m, (yx.1, some yx.2, none)) :: cache, m :: signed, hCount))
  | .inr m =>
    match cache.lookup m with
    | some (y, _, _) => pure (y, (cache, signed, hCount))
    | none =>
        if hCount = jStar then
          pure (yStar, ((m, (yStar, none, some hCount)) :: cache, signed, hCount + 1))
        else do
          let yx ← sys.sampleSimPair pk
          pure (yx.1, ((m, (yx.1, some yx.2, some hCount)) :: cache, signed, hCount + 1))

/-- 1-query `PS` distinguisher (`D_ps,1`) for deterministic unsalted hash-and-sign: queries the
`PS` oracle once upfront, uses only its target component `yStar`, guesses `jStar ← Fin (q_H + 1)`,
embeds `yStar` at the `jStar`-th fresh direct hash query (returning `none` if `Sign` is later
called on that message), and outputs whether the forgery succeeds at index `jStar`. -/
@[expose] noncomputable def detPSOneDistinguisher [DecidableEq M] [DecidableEq Target]
    [Fintype Target] [Nonempty Target]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (q_H : ℕ)
    (forger : PK → ProbOracleComp
      (ROMSignature.ForgerSpec M M (Option Preimage) Target) (M × Option Preimage)) :
    PSDistinguisher PK Target Preimage := fun pk => do
  let yxStar ← ProbOracleComp.query ()
  let jStar ← ProbOracleComp.sample (ProbComp.uniform (Fin (q_H + 1)))
  let ((mStar, sigStar), (cache, signed, hCount)) ←
    ProbOracleComp.sample (((forger pk).runState
      (detPSOneSimHandler sys pk jStar.val yxStar.1)).run ([], [], 0))
  match cache.lookup mStar with
  | some (y, _, idxOpt) =>
    return (sys.check pk y sigStar && !signed.contains mStar) &&
      decide (Fin.ofNat (q_H + 1) (idxOpt.getD hCount) = jStar)
  | none =>
    let y ← ProbOracleComp.sample (ProbComp.uniform Target)
    return (sys.check pk y sigStar && !signed.contains mStar) &&
      decide (Fin.ofNat (q_H + 1) hCount = jStar)

/-- `detPSOneDistinguisher` makes at most `1` query to the `PS` oracle. -/
theorem detPSOneDistinguisher_queryBound [DecidableEq M] [DecidableEq Target]
    [Fintype Target] [Nonempty Target]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (q_H : ℕ)
    (forger : PK → ProbOracleComp
      (ROMSignature.ForgerSpec M M (Option Preimage) Target) (M × Option Preimage)) (pk : PK) :
    (detPSOneDistinguisher sys q_H forger pk).IsQueryBounded 1 := by
  dsimp only [detPSOneDistinguisher]
  refine ProbOracleComp.isCostBounded_query_bind fun _ =>
    ProbOracleComp.isCostBounded_sample_bind fun _ =>
      ProbOracleComp.isCostBounded_sample_bind fun ⟨⟨mStar, _⟩, cache, _, _⟩ => ?_
  cases cache.lookup mStar with
  | some _ => exact .pure _ 0
  | none => exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0

/-- Stateful inverter handler for deterministic unsalted hash-and-sign: embeds the challenge
target `yStar` at the `jStar`-th fresh direct hash query (returning `none` if `Sign` is later
called on that message), and simulates all other fresh queries with `sys.sampleSimPair pk`. -/
@[expose] def detInvHandler [DecidableEq M]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (pk : PK) (jStar : ℕ) (yStar : Target)
    (q : M ⊕ M) (st : List (M × (Target × Option (Option Preimage))) × ℕ) :
    ProbComp ((ROMSignature.ForgerSpec M M (Option Preimage) Target q) ×
      (List (M × (Target × Option (Option Preimage))) × ℕ)) :=
  let (cache, hCount) := st
  match q with
  | .inl m =>
    match cache.lookup m with
    | some (_, some x) => pure (x, (cache, hCount))
    | some (_, none) => pure (none, (cache, hCount))
    | none => do
        let yx ← sys.sampleSimPair pk
        pure (yx.2, ((m, (yx.1, some yx.2)) :: cache, hCount))
  | .inr m =>
    match cache.lookup m with
    | some (y, _) => pure (y, (cache, hCount))
    | none =>
        if hCount = jStar then
          pure (yStar, ((m, (yStar, none)) :: cache, hCount + 1))
        else do
          let yx ← sys.sampleSimPair pk
          pure (yx.1, ((m, (yx.1, some yx.2)) :: cache, hCount + 1))

/-- Explicit target inverter (`B_inv`) for deterministic unsalted hash-and-sign: guesses
`jStar ← Fin (q_H + 1)`, embeds `yStar` at the `jStar`-th fresh direct hash query, and outputs the
forger's candidate preimage `sigStar`. -/
@[expose] noncomputable def detInverter [DecidableEq M]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (q_H : ℕ)
    (forger : PK → ProbOracleComp
      (ROMSignature.ForgerSpec M M (Option Preimage) Target) (M × Option Preimage))
    (pk : PK) (yStar : Target) : ProbComp (Option Preimage) := do
  let jStar ← ProbComp.unifFin q_H
  let ((_, sigStar), _) ←
    ((forger pk).runState (detInvHandler sys pk jStar.val yStar)).run ([], 0)
  return sigStar

private def detReply :
    (q : M ⊕ M) → Target → Option Preimage →
      ROMSignature.ForgerSpec M M (Option Preimage) Target q
  | .inl _, _, x => x
  | .inr _, y, _ => y

/-- Intermediate `ProbOracleComp` over the inversion table `Target → Option Preimage` used in
Hop 0→1 to switch `invTable ← PMF.pi (eval ∘ invert sk)` from eager to lazy via
`RandomOracle.interpret_prob_eq_memoize`. -/
private noncomputable def detEagerHandler [DecidableEq M] [Fintype Target] [Nonempty Target] :
    (q : M ⊕ M) →
      StateT (List (M × (Target × Option Preimage)) × List M)
        (ProbOracleComp (fun _ : Target => Option Preimage))
        (ROMSignature.ForgerSpec M M (Option Preimage) Target q) :=
  fun q (cache, signed) =>
    let m := q.elim id id
    let signed' := q.elim (· :: signed) (fun _ => signed)
    match cache.lookup m with
    | some (y, x) => pure (detReply q y x, (cache, signed'))
    | none => do
        let y ← ProbOracleComp.sample (ProbComp.uniform Target)
        let x ← ProbOracleComp.query y
        pure (detReply q y x, ((m, (y, x)) :: cache, signed'))

private noncomputable def detEagerProg [DecidableEq M] [DecidableEq Target]
    [Fintype Target] [Nonempty Target]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (pk : PK)
    (forger : PK → ProbOracleComp
      (ROMSignature.ForgerSpec M M (Option Preimage) Target) (M × Option Preimage)) :
    ProbOracleComp (fun _ : Target => Option Preimage) Bool := do
  let ((mStar, sigStar), (cache, signed)) ←
    (OracleComp.interpret
      (OracleComp.sumHandler
        (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
        (detEagerHandler (M := M) (Target := Target) (Preimage := Preimage)))
      (forger pk)).run ([], [])
  let yStar ←
    match cache.lookup mStar with
    | some (y, _) => pure y
    | none => ProbOracleComp.sample (ProbComp.uniform Target)
  return sys.check pk yStar sigStar && !signed.contains mStar

/-- Flagged inversion step for Hop 0→1: when `reuse = true`, reuses `invCache.lookup y` on a target
collision (matching lazy memoization); when `reuse = false`, always draws a fresh `invert sk y`
(matching `sampleRealPair sk`), raising the bad flag on target collisions in both cases. -/
private noncomputable def detInvStep [DecidableEq M] [DecidableEq Target]
    [Fintype Target] [Nonempty Target]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (sk : SK) (reuse : Bool)
    (q : M ⊕ M)
    (st : List (M × (Target × Option Preimage)) × List M × List (Target × Option Preimage)) :
    PMF (ROMSignature.ForgerSpec M M (Option Preimage) Target q ×
      ((List (M × (Target × Option Preimage)) × List M × List (Target × Option Preimage)) ×
        Bool)) :=
  let (cache, signed, invCache) := st
  let m := q.elim id id
  let signed' := q.elim (· :: signed) (fun _ => signed)
  match cache.lookup m with
  | some (y, x) => PMF.pure (detReply q y x, ((cache, signed', invCache), false))
  | none =>
    (PMF.uniformOfFintype Target).bind fun y =>
      match reuse, invCache.lookup y with
      | true, some x =>
        PMF.pure (detReply q y x, (((m, (y, x)) :: cache, signed', invCache), true))
      | _, hit =>
        (ProbComp.eval (sys.invert sk y)).map fun x =>
          (detReply q y x, (((m, (y, x)) :: cache, signed', (y, x) :: invCache), hit.isSome))

/-- Hop 0→1 for `detScheme`: replacing the shared eager `invTable` with independent
`sampleRealPair sk` draws per fresh message (`psExperimentReal sys (detPSDistinguisher ...)`)
has distinguishing advantage at most `(q_S + q_H).choose 2 / |Target|` (target birthday slack). -/
private theorem detWorld_advantage_detPSReal_le [DecidableEq M] [DecidableEq Target]
    [Fintype Target] [Nonempty Target] [Finite Preimage]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage)
    (forger : PK → ProbOracleComp
      (ROMSignature.ForgerSpec M M (Option Preimage) Target) (M × Option Preimage))
    {q_S q_H : ℕ} (hforger : ProbForgerCallBounded forger q_S q_H) :
    Game.advantage
      (ROMSignature.worldGame (detScheme sys) forger eufCmaAccept)
      (ProbComp.eval (psExperimentReal sys (detPSDistinguisher sys forger))) ≤
      ((q_S + q_H).choose 2 : ℝ≥0) * (Fintype.card Target : ℝ≥0)⁻¹ := by
  unfold ROMSignature.worldGame psExperimentReal
  have hkg : (detScheme (M := M) sys).keyGen =
      (ProbComp.eval sys.keyGen).bind fun keys =>
        (PMF.pi fun y => ProbComp.eval (sys.invert keys.2 y)).bind fun invTable =>
          PMF.pure (keys.1, (keys.2, invTable)) := rfl
  rw [hkg]
  simp only [pmf_norm]
  refine Game.advantage_bind_le_of_support (ProbComp.eval sys.keyGen) _ _ fun ⟨pk, sk⟩ _ => ?_
  have heager (invTable : Target → Option Preimage) :
      Interactive.World.eval (ROMSignature.world (detScheme sys) (sk, invTable))
        (ROMSignature.worldRealize (detScheme sys) pk (forger pk) eufCmaAccept) =
      OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun y => PMF.pure (invTable y))
        (detEagerProg sys pk forger) := by
    rw [eval_world_eufCmaAccept, ← OracleComp.evalWith_eq_interpret]
    let eagerH : (q : M ⊕ M) → StateT (List (M × (Target × Option Preimage)) × List M) PMF
        (ROMSignature.ForgerSpec M M (Option Preimage) Target q) :=
      fun q (cache, signed) =>
        let m := q.elim id id
        let signed' := q.elim (· :: signed) (fun _ => signed)
        match cache.lookup m with
        | some (y, x) => PMF.pure (detReply q y x, (cache, signed'))
        | none =>
          (PMF.uniformOfFintype Target).map fun y =>
            (detReply q y (invTable y), ((m, (y, invTable y)) :: cache, signed'))
    have hleft :
        (fun q state => OracleComp.evalWith
          (OracleComp.sumHandler ProbComp.unifOracle fun y => PMF.pure (invTable y))
          ((detEagerHandler (M := M) (Target := Target) (Preimage := Preimage) q).run state)) =
        eagerH := by
      funext q ⟨cache, signed⟩
      dsimp only [detEagerHandler, eagerH, StateT.run]
      cases cache.lookup (q.elim id id) <;>
        simp only [runWith_norm, pmf_norm, ProbComp.eval_uniform]
      exact (PMF.bind_pure_comp _ _).symm
    have hproj_world := ProbOracleComp.runWith_map_state_of_invariant eagerH
      (ROMSignature.handler (detScheme sys) (sk, invTable))
      (fun st => (st.1.map fun e => (e.1, e.2.1), st.2))
      (fun st => ∀ m y x, (m, (y, x)) ∈ st.1 → x = invTable y)
      (fun q ⟨cache, signed⟩ hinv a ⟨cache', signed'⟩ hstep => by
        dsimp only [eagerH] at hstep
        cases hlu : cache.lookup (q.elim id id) with
        | some _ =>
          supp_cases hstep [hlu]
          exact hinv
        | none =>
          supp_cases hstep [hlu]
          rintro m' y' x' (_ | ⟨_, htl⟩)
          · rfl
          · exact hinv m' y' x' htl)
      (fun q ⟨cache, signed⟩ hinv => by
        rcases q with m | m <;>
          simp only [eagerH, detReply, ROMSignature.handler, detScheme, interp_norm, pmf_norm] <;>
          simp only [ROMSignature.oracle, StateT.run, memoize,
            List.lookup_map_snd (f := Prod.fst)] <;>
          cases hlu : cache.lookup m with
          | some yx =>
            simp [hlu, hinv m yx.1 yx.2 (List.mem_of_lookup_eq_some hlu), pmf_norm, PMF.map]
          | none => simp [hlu, pmf_norm, PMF.map])
      (forger pk) ([], []) (by simp)
    simp only [detEagerProg, runWith_norm, pmf_norm]
    simp only [List.map_nil] at hproj_world
    rw [hleft, ← hproj_world, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨mStar, sigStar⟩, cache, signed⟩ _ => ?_
    simp only [Function.comp_def, detScheme, interp_norm, pmf_norm]
    simp only [ROMSignature.oracle, StateT.run, memoize, List.lookup_map_snd (f := Prod.fst)]
    cases cache.lookup mStar <;> simp [runWith_norm, pmf_norm, ProbComp.eval_uniform, PMF.map]
  rw [(PMF.bind_congr_on_support _ _ _ fun invTable _ => heager invTable).trans
    (RandomOracle.interpret_prob_eq_memoize _ (detEagerProg sys pk forger))]
  let post : (M × Option Preimage) ×
      ((List (M × (Target × Option Preimage)) × List M × List (Target × Option Preimage)) × Bool) →
      PMF Bool :=
    fun ((mStar, sigStar), ((cache, signed, _), _)) =>
      match cache.lookup mStar with
      | some (y, _) => PMF.pure (sys.check pk y sigStar && !signed.contains mStar)
      | none =>
        (PMF.uniformOfFintype Target).map fun y =>
          sys.check pk y sigStar && !signed.contains mStar
  have hlazy_eq :
      (ProbOracleComp.runWith (memoize fun y => ProbComp.eval (sys.invert sk y))
        (detEagerProg sys pk forger) []).map Prod.fst =
      (ProbOracleComp.runWith (OracleComp.withBadFlag (detInvStep sys sk true)) (forger pk)
        (([], [], []), false)).bind post := by
    let lazyH (q : M ⊕ M) st := (detInvStep sys sk true q st).map fun (a, s, _) => (a, s)
    have hdrop := ProbOracleComp.runWith_withBadFlag_map_fst (detInvStep sys sk true) lazyH
      (fun _ _ => rfl) (forger pk) ([], [], []) false
    have hreassoc := ProbOracleComp.runWith_run_interpret_map detEagerHandler
      (memoize fun y => ProbComp.eval (sys.invert sk y)) lazyH
      (fun (cache, signed, _) => (cache, signed)) (fun st => st.2.2)
      (prog := forger pk) (s₁ := ([], [], [])) (fun q ⟨cache, signed, invCache⟩ => by
        dsimp only [detEagerHandler, lazyH, detInvStep, StateT.run]
        cases cache.lookup (q.elim id id) with
        | some _ => simp only [runWith_norm, pmf_norm]
        | none =>
          simp only [runWith_norm, pmf_norm, ProbComp.eval_uniform, memoize]
          refine PMF.bind_congr_on_support _ _ _ fun y _ => ?_
          cases invCache.lookup y <;> simp only [pmf_norm]
          exact PMF.bind_pure_comp _ _)
    unfold detEagerProg
    rw [ProbOracleComp.runWith_bind, hreassoc, PMF.map_bind, PMF.bind_map, ← hdrop, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨mStar, sigStar⟩, ⟨⟨cache, signed, _⟩, _⟩⟩ _ => ?_
    dsimp only [post, Function.comp_def, Prod.map]
    cases hlu : cache.lookup mStar <;> simp [hlu, runWith_norm, pmf_norm, ProbComp.eval_uniform]
  have hfresh_eq :
      ProbComp.eval ((detPSDistinguisher sys forger pk).run fun _ => sys.sampleRealPair sk) =
      (ProbOracleComp.runWith (OracleComp.withBadFlag (detInvStep sys sk false)) (forger pk)
        (([], [], []), false)).bind post := by
    simp only [detPSDistinguisher, runWith_norm, pmf_norm]
    have hdrop_fresh := ProbOracleComp.runWith_map_state
      (OracleComp.withBadFlag (detInvStep (M := M) sys sk false))
      (fun q state => OracleComp.evalWith
        (OracleComp.sumHandler ProbComp.unifOracle fun _ => ProbComp.eval (sys.sampleRealPair sk))
        ((detPSHandler (M := M) (Target := Target) (Preimage := Preimage) q).run state))
      (fun (((cache, signed, _), _) :
          (List (M × (Target × Option Preimage)) × List M ×
            List (Target × Option Preimage)) × Bool) => (cache, signed))
      (fun q ⟨⟨cache, signed, invCache⟩, b⟩ => by
        rcases q with m | m <;>
          dsimp only [OracleComp.withBadFlag, detInvStep, detReply, detPSHandler, StateT.run,
            Sum.elim, id] <;>
          cases cache.lookup m with
          | some _ => simp only [runWith_norm, pmf_norm]
          | none =>
            simp only [TrapdoorPreimageSystem.sampleRealPair, runWith_norm, pmf_norm,
              ProbComp.eval_uniform]
            exact PMF.bind_congr_on_support _ _ _ fun _ _ => (PMF.bind_pure_comp _ _).symm)
      (forger pk) (([], [], []), false)
    rw [← hdrop_fresh, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨mStar, sigStar⟩, ⟨⟨cache, signed, _⟩, _⟩⟩ _ => ?_
    dsimp only [post, Function.comp_def]
    cases cache.lookup mStar <;> simp [runWith_norm, pmf_norm, ProbComp.eval_uniform, PMF.map]
  rw [hlazy_eq, hfresh_eq]
  have hiub : ProbOracleComp.IdenticalUntilBad
      (OracleComp.withBadFlag (detInvStep (M := M) sys sk true))
      (OracleComp.withBadFlag (detInvStep (M := M) sys sk false))
      OracleComp.FlagBad := by
    refine ProbOracleComp.identicalUntilBad_withBadFlag _ _
      fun q ⟨cache, signed, invCache⟩ a s' => ?_
    dsimp only [detInvStep]
    cases cache.lookup (q.elim id id) with
    | some _ => rfl
    | none =>
      simp only [PMF.bind_apply]
      refine tsum_congr fun y => congrArg (_ * ·) ?_
      cases invCache.lookup y <;> simp [PMF.pure_apply, PMF.map_apply]
  have hbad := ProbOracleComp.toOuterMeasure_bad_choose_two_le
    (handler := OracleComp.withBadFlag (detInvStep sys sk false))
    (bad := OracleComp.FlagBad) (size := fun ((_, _, invCache), _) => invCache.length)
    (δ := (Fintype.card Target : ℝ≥0∞)⁻¹)
    (hstep := by
      rintro q ⟨⟨cache, signed, invCache⟩, b⟩ hb
      obtain rfl := Bool.eq_false_iff.mpr hb
      rw [OracleComp.withBadFlag_false]
      dsimp only [detInvStep]
      cases cache.lookup (q.elim id id) with
      | some _ => simp [PMF.toOuterMeasure_pure_apply, OracleComp.FlagBad]
      | none =>
        refine (le_of_eq ?_).trans
          (PMF.toOuterMeasure_lookup_isSome_le (PMF.uniformOfFintype Target) id
            (fun k => by simp [PMF.uniformOfFintype_apply]) invCache)
        rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
        refine tsum_congr fun y => ?_
        rw [PMF.toOuterMeasure_map_apply]
        by_cases hy : (invCache.lookup y).isSome = true <;>
          simp [OracleComp.FlagBad, hy, Set.indicator, PMF.toOuterMeasure_apply, PMF.tsum_coe])
    (hgrow := by
      rintro q ⟨⟨cache, signed, invCache⟩, b⟩ hb x hx _
      obtain rfl := Bool.eq_false_iff.mpr hb
      rw [OracleComp.withBadFlag_false] at hx
      dsimp only [detInvStep] at hx
      cases hlu : cache.lookup (q.elim id id) <;>
      · supp_cases hx [hlu]
        simp)
    (hforger.isQueryBounded pk) (s := (([], [], []), false)) (by simp [OracleComp.FlagBad])
  have hcard_ne : (Fintype.card Target : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  until_bad using hiub.symm
  simpa only [List.length_nil, mul_zero, zero_add, ENNReal.coe_mul, ENNReal.coe_natCast,
    ENNReal.coe_inv hcard_ne] using hbad

/-- Tracked state for the Bellare–Rogaway guess and zero-loss abort hop (`G2 → G3`) in
`detScheme`. -/
private abbrev DetTrackState (M Target Preimage : Type) :=
  List (M × (Target × Option Preimage × Option ℕ)) × List M × ℕ

private def detTrackBad {M Target Preimage : Type} (jStar : ℕ)
    (st : DetTrackState M Target Preimage) : Prop :=
  ∃ m y x, (m, (y, x, some jStar)) ∈ st.1 ∧ m ∈ st.2.1

private noncomputable def detTrackHandler [DecidableEq M]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (pk : PK) (abortAt : Option ℕ)
    (q : M ⊕ M) (st : DetTrackState M Target Preimage) :
    PMF (ROMSignature.ForgerSpec M M (Option Preimage) Target q ×
      DetTrackState M Target Preimage) :=
  let (cache, signed, hCount) := st
  match q with
  | .inl m =>
    match cache.lookup m with
    | some (_, x, idxOpt) =>
      PMF.pure (if abortAt.isSome && (idxOpt == abortAt) then none else x,
        (cache, m :: signed, hCount))
    | none =>
      (ProbComp.eval (sys.sampleSimPair pk)).map fun yx =>
        (yx.2, ((m, (yx.1, yx.2, none)) :: cache, m :: signed, hCount))
  | .inr m =>
    match cache.lookup m with
    | some (y, _, _) => PMF.pure (y, (cache, signed, hCount))
    | none =>
      (ProbComp.eval (sys.sampleSimPair pk)).map fun yx =>
        (yx.1, ((m, (yx.1, yx.2, some hCount)) :: cache, signed, hCount + 1))

private def DetTrackInv {M Target Preimage : Type} (jStar : ℕ)
    (st : DetTrackState M Target Preimage) : Prop :=
  (∀ m y x, (m, (y, x, none)) ∈ st.1 → m ∈ st.2.1) ∧
  (∀ m y x k, (m, (y, x, some k)) ∈ st.1 → k < st.2.2) ∧
  (∀ m₁ y₁ x₁ m₂ y₂ x₂, (m₁, (y₁, x₁, some jStar)) ∈ st.1 →
    (m₂, (y₂, x₂, some jStar)) ∈ st.1 → m₁ = m₂)

private theorem detTrackInv_step [DecidableEq M]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (pk : PK) (jStar : ℕ) :
    ∀ q (st : DetTrackState M Target Preimage), DetTrackInv jStar st →
      ∀ a st', (a, st') ∈ (detTrackHandler sys pk none q st).support →
        DetTrackInv jStar st' := by
  rintro (m | m) ⟨cache, signed, hCount⟩ ⟨hsign, hlt, huniq⟩ a st' hstep <;>
    dsimp only [detTrackHandler] at hstep
  · cases hlu : cache.lookup m with
    | some _ =>
      supp_cases hstep [hlu]
      exact ⟨fun m' y' x' hm' => List.mem_cons_of_mem _ (hsign m' y' x' hm'), hlt, huniq⟩
    | none =>
      supp_cases hstep [hlu] with ⟨yx, -, rfl, rfl⟩
      refine ⟨cache_cons_unindexed (keyMsg := id) m yx.1 yx.2 hsign, ?_, ?_⟩
      · rintro m' y' x' k (_ | ⟨_, htl⟩)
        exact hlt m' y' x' k htl
      · rintro m₁ y₁ x₁ m₂ y₂ x₂ (_ | ⟨_, htl₁⟩) (_ | ⟨_, htl₂⟩)
        exact huniq m₁ y₁ x₁ m₂ y₂ x₂ htl₁ htl₂
  · cases hlu : cache.lookup m with
    | some _ =>
      supp_cases hstep [hlu]
      exact ⟨hsign, hlt, huniq⟩
    | none =>
      supp_cases hstep [hlu] with ⟨yx, -, rfl, rfl⟩
      obtain ⟨hsign', hlt'⟩ := cache_cons_indexed (keyMsg := id) m yx.1 yx.2 hsign hlt
      refine ⟨hsign', hlt', ?_⟩
      rintro m₁ y₁ x₁ m₂ y₂ x₂ (_ | ⟨_, htl₁⟩) (_ | ⟨_, htl₂⟩)
      · rfl
      · exact absurd (hlt _ _ _ _ htl₂) (Nat.lt_irrefl _)
      · exact absurd (hlt _ _ _ _ htl₁) (Nat.lt_irrefl _)
      · exact huniq m₁ y₁ x₁ m₂ y₂ x₂ htl₁ htl₂

private theorem detTrack_identicalUntilBad_detAbort [DecidableEq M]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (pk : PK) (jStar : ℕ) :
    ProbOracleComp.IdenticalUntilBad
      (detTrackHandler (M := M) sys pk none)
      (detTrackHandler (M := M) sys pk (some jStar))
      (detTrackBad jStar) := by
  have habsorb : ∀ (abortAt : Option ℕ) q (st : DetTrackState M Target Preimage),
      detTrackBad jStar st →
      ∀ x ∈ (detTrackHandler sys pk abortAt q st).support, detTrackBad jStar x.2 := by
    rintro abortAt (m | m) ⟨cache, signed, hCount⟩ ⟨m₀, y₀, x₀, hm₀, hs₀⟩ x hx <;>
      dsimp only [detTrackHandler] at hx <;>
      cases hlu : cache.lookup m <;> supp_cases hx [hlu]
    · exact ⟨m₀, y₀, x₀, List.mem_cons_of_mem _ hm₀, List.mem_cons_of_mem _ hs₀⟩
    · exact ⟨m₀, y₀, x₀, hm₀, List.mem_cons_of_mem _ hs₀⟩
    · exact ⟨m₀, y₀, x₀, List.mem_cons_of_mem _ hm₀, hs₀⟩
    · exact ⟨m₀, y₀, x₀, hm₀, hs₀⟩
  refine OracleComp.IdenticalUntilBad.probOracleComp
    { agree := by
        rintro (m | m) ⟨cache, signed, hCount⟩ _ a st' hst'
        · dsimp only [detTrackHandler]
          cases hlu : cache.lookup m with
          | none => rfl
          | some yxk =>
            rcases yxk with ⟨y, x, idxOpt⟩
            by_cases hidx : idxOpt = some jStar
            · subst hidx
              simp only [Option.isSome_none, Option.isSome_some, beq_self_eq_true, Bool.and_true,
                Bool.false_and, ↓reduceIte, Bool.false_eq_true, PMF.pure_apply]
              have hne : ∀ b, (a, st') ≠ (b, (cache, m :: signed, hCount)) := by
                rintro b ⟨⟩
                exact hst' ⟨m, y, x, List.mem_of_lookup_eq_some hlu, List.mem_cons_self⟩
              simp [hne]
            · simp [beq_false_of_ne hidx]
        · rfl
      absorb_first := habsorb none
      absorb_second := habsorb (some jStar) }

private noncomputable def detOneSignStep [DecidableEq M]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (pk : PK)
    (m : M) (cache : List (M × (Target × Option (Option Preimage) × Option ℕ)))
    (signed : List M) :
    PMF (Option Preimage ×
      List (M × (Target × Option (Option Preimage) × Option ℕ)) × List M) :=
  match cache.lookup m with
  | some (_, some x, _) => PMF.pure (x, cache, m :: signed)
  | some (_, none, _) => PMF.pure (none, cache, m :: signed)
  | none =>
    (ProbComp.eval (sys.sampleSimPair pk)).map fun yx =>
      (yx.2, (m, (yx.1, some yx.2, none)) :: cache, m :: signed)

private noncomputable def detOneOtherHash
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (pk : PK) :
    PMF (Target × Option (Option Preimage)) :=
  (ProbComp.eval (sys.sampleSimPair pk)).map fun yx => (yx.1, some yx.2)

private theorem detOneSignStep_preserves [DecidableEq M]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (pk : PK) :
    SignStepPreserves (M := M) (Query := M) (Target := Target) (Payload := Option (Option Preimage))
      id (detOneSignStep sys pk) := by
  intro m cache signed sig cache' signed' hsupp
  dsimp only [detOneSignStep] at hsupp
  cases hlu : cache.lookup m with
  | some yxk =>
    rcases yxk with ⟨y, xOpt, idxOpt⟩
    cases xOpt <;>
    · supp_cases hsupp [hlu]
      exact ⟨fun hsign q y' p hm => List.mem_cons_of_mem _ (hsign q y' p hm), fun _ _ _ _ h => h⟩
  | none =>
    supp_cases hsupp [hlu] with ⟨yx, -, rfl, rfl, rfl⟩
    refine ⟨fun hsign => cache_cons_unindexed (keyMsg := id) m yx.1 (some yx.2) hsign,
      fun q y' p k hm => ?_⟩
    rcases hm with _ | ⟨_, htl⟩
    exact htl

/-- Unified projection from `embedTrackHandler` on `detOneSignStep` to `detPSOneSimHandler`,
reused at both `μStar = (sampleSimPair pk).map Prod.fst` (Hop 2→3) and `μStar = uniform Target`
(Hop 3→4). -/
private theorem detOneTrack_map_eq_bind_detPSOneSim [DecidableEq M]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (pk : PK) (jStar : ℕ)
    (μStar : PMF Target)
    (forger : PK → ProbOracleComp
      (ROMSignature.ForgerSpec M M (Option Preimage) Target) (M × Option Preimage)) :
    (ProbOracleComp.runWith
      (embedTrackHandler (detOneSignStep sys pk) none (detOneOtherHash sys pk) jStar μStar)
      (forger pk) ⟨[], [], 0, none⟩).map
      (fun (out, st) => (out, (st.cache, st.signed, st.hCount))) =
    μStar.bind fun yStar =>
      ProbComp.eval (((forger pk).runState
        (detPSOneSimHandler sys pk jStar yStar)).run ([], [], 0)) := by
  have hsim := congrArg (PMF.map fun (out, (st, _)) => (out, (st.cache, st.signed, st.hCount)))
    (embedTrack_sim_embedUpfront (detOneSignStep sys pk) none (detOneOtherHash sys pk)
      id (detOneSignStep_preserves sys pk) jStar μStar (forger pk))
  rw [embedRelate_proj_state, PMF.map_bind] at hsim
  rw [hsim]
  refine PMF.bind_congr_on_support _ _ _ fun yStar _ => ?_
  refine embedUpfront_map_state_eq_runState (detOneSignStep sys pk) none (detOneOtherHash sys pk)
    jStar yStar (detPSOneSimHandler sys pk jStar yStar)
    (fun st => (st.cache, st.signed, st.hCount)) (fun q st => ?_) (forger pk)
  rcases q with m | m <;>
    dsimp only [embedTrackHandler, detOneSignStep, detOneOtherHash, detPSOneSimHandler]
  · cases st.cache.lookup m with
    | some yxk =>
      rcases yxk with ⟨_, xOpt, _⟩
      cases xOpt <;> simp only [pmf_norm]
    | none =>
      simp only [pmf_norm]
      exact (PMF.bind_pure_comp _ _).symm
  · cases st.cache.lookup m with
    | some _ => simp only [pmf_norm]
    | none =>
      by_cases heq : st.hCount = jStar
      · simp only [heq, ↓reduceIte, pmf_norm]
      · simp only [heq, ↓reduceIte, pmf_norm]
        exact (PMF.bind_pure_comp _ _).symm

private theorem eval_detPSOneDistinguisher [DecidableEq M] [DecidableEq Target]
    [Fintype Target] [Nonempty Target]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (q_H : ℕ)
    (forger : PK → ProbOracleComp
      (ROMSignature.ForgerSpec M M (Option Preimage) Target) (M × Option Preimage))
    (pk : PK) (pairComp : ProbComp (Target × Option Preimage)) :
    ProbComp.eval ((detPSOneDistinguisher sys q_H forger pk).run fun _ => pairComp) =
    (PMF.uniformOfFintype (Fin (q_H + 1))).bind fun jStar =>
      ((ProbComp.eval pairComp).map Prod.fst).bind fun yStar =>
        (ProbComp.eval (((forger pk).runState
          (detPSOneSimHandler sys pk jStar.val yStar)).run ([], [], 0))).bind
          fun ((mStar, sigStar), (cache, signed, hCount)) =>
            stateHitCheck (sys.check pk) q_H jStar mStar mStar sigStar cache signed hCount := by
  simp only [detPSOneDistinguisher, runWith_norm, pmf_norm, ProbComp.eval_uniform]
  pmf_swap with jStar yxStar res
  rcases res with ⟨⟨mStar, sigStar⟩, cache, signed, hCount⟩
  dsimp only [stateHitCheck, checkWithHashIndex]
  cases cache.lookup mStar with
  | some _ => simp only [Option.map_some, runWith_norm, pmf_norm]
  | none =>
    simp only [Option.map_none, runWith_norm, pmf_norm, ProbComp.eval_uniform]
    exact (PMF.bind_pure_comp _ _).symm

/-- Hop 2→3 for `detScheme`: Bellare–Rogaway guessing over `Fin (q_H + 1)` fresh direct-hash
indices + zero-loss abort on `Sign(m_{jStar})` bounds `G2` (`psExperimentSim` on
`detPSDistinguisher`) by `(q_H + 1)` times `psExperimentSim` on 1-query `detPSOneDistinguisher`. -/
private theorem detSim_le_mul_detPSOneSim [DecidableEq M] [DecidableEq Target]
    [Fintype Target] [Nonempty Target]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage)
    (forger : PK → ProbOracleComp
      (ROMSignature.ForgerSpec M M (Option Preimage) Target) (M × Option Preimage))
    {q_S q_H : ℕ} (hforger : ProbForgerCallBounded forger q_S q_H) :
    Experiment.succProbability (psExperimentSim sys (detPSDistinguisher sys forger)) ≤
      (q_H + 1 : ℝ≥0) *
        Experiment.succProbability
          (psExperimentSim sys (detPSOneDistinguisher sys q_H forger)) := by
  rw [Experiment.succProbability, Game.succProbability_le_iff_apply_true_le]
  simp only [psExperimentSim, Experiment.succProbability, Game.coe_succProbability_ennreal,
    ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_natCast, ENNReal.coe_one, ProbComp.eval_bind]
  refine PMF.bind_apply_le_mul_bind_apply _ fun ⟨pk, _⟩ => ?_
  rw [eval_detPSOneDistinguisher]
  simp only [detPSDistinguisher, runWith_norm, pmf_norm]
  rw [runWith_uniform_guess_stateHitCheck (q_H := q_H) (sys.check pk) (fun m _ => m) (fun x => x)
      Prod.fst (fun v : Target × Option Preimage × Option ℕ => (v.1, v.2.1)) (fun _ => rfl)
      (forger pk) _ (fun _ => detTrackHandler sys pk none) ([], [], 0) id
      (detTrackHandler sys pk none) ⟨rfl, rfl⟩ (fun _ _ _ => PMF.map_id _)
      (fun q ⟨cache, signed, hCount⟩ => by
        rcases q with m | m <;> dsimp only [detTrackHandler, detPSHandler, StateT.run, id] <;>
          rw [List.lookup_map_snd
            (f := fun v : Target × Option Preimage × Option ℕ => (v.1, v.2.1))] <;>
          cases cache.lookup m <;> simp [runWith_norm, pmf_norm, PMF.map])
      _ (fun mStar sig cache signed => by
        cases cache.lookup mStar <;> simp [runWith_norm, pmf_norm, ProbComp.eval_uniform])]
  refine mul_le_mul_of_nonneg_left (PMF.bind_apply_mono_on_support _ _ fun jStar _ => ?_) zero_le
  let winCheck : (M × Option Preimage) × DetTrackState M Target Preimage → PMF Bool :=
    fun ((mStar, sigStar), (cache, signed, hCount)) =>
      stateHitCheck (sys.check pk) q_H jStar mStar mStar sigStar cache signed hCount
  refine le_trans (b := ((ProbOracleComp.runWith (detTrackHandler sys pk (some jStar.val))
      (forger pk) ([], [], 0)).bind winCheck) true) ?_ (le_of_eq ?_)
  · rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_le_tsum fun ⟨⟨mStar, sigStar⟩, cache, signed, hCount⟩ => ?_
    by_cases hmem : ((mStar, sigStar), (cache, signed, hCount)) ∈
        (ProbOracleComp.runWith (detTrackHandler sys pk none) (forger pk) ([], [], 0)).support
    · by_cases hbad : detTrackBad jStar.val (cache, signed, hCount)
      · obtain ⟨m₀, y₀, x₀, hm₀, hs₀⟩ := hbad
        have hcount_le : hCount ≤ q_H := by
          simpa using ProbOracleComp.IsCostBounded.measure_runWith_le (hforger pk).2 _
            (fun st => st.2.2)
            (fun q ⟨c, s, h⟩ a s' hx => by
              rcases q with m | m <;>
                dsimp only [detTrackHandler, ROMSignature.hashCost] at hx ⊢ <;>
                cases hlu : c.lookup m <;> supp_cases hx [hlu] <;> simp) hmem
        obtain ⟨hsign, hlt, huniq⟩ := ProbOracleComp.runWith_invariant _
          (DetTrackInv jStar.val) (detTrackInv_step sys pk jStar.val) (forger pk)
          ([], [], 0) (by simp [DetTrackInv]) (mStar, sigStar) (cache, signed, hCount) hmem
        simp [nonpos_iff_eq_zero.mp (stateHitCheck_le (sys.check pk) jStar mStar mStar sigStar
          cache signed hCount 0 hcount_le (hsign mStar) (hlt mStar)
          (fun y x hm hns _ => absurd (huniq mStar y x m₀ y₀ x₀ hm hm₀ ▸ hs₀) hns)
          (fun heq => absurd (heq ▸ hlt m₀ y₀ x₀ jStar.val hm₀) (Nat.lt_irrefl _)))]
      · rw [(detTrack_identicalUntilBad_detAbort sys pk jStar.val).run_apply (forger pk)
          ([], [], 0) (mStar, sigStar) (cache, signed, hCount) hbad]
        exact le_rfl
    · simp [(PMF.apply_eq_zero_iff _ _).mpr hmem]
  · let μSim : PMF Target := (ProbComp.eval (sys.sampleSimPair pk)).map Prod.fst
    let eraseVal (v : Target × Option Preimage × Option ℕ) :
        Target × Option (Option Preimage) × Option ℕ :=
      (v.1, if v.2.2 = some jStar.val then none else some v.2.1, v.2.2)
    let erase (st : DetTrackState M Target Preimage) :=
      (st.1.map fun e => (e.1, eraseVal e.2), st.2.1, st.2.2)
    have herase := ProbOracleComp.runWith_map_state (detTrackHandler sys pk (some jStar.val))
      (embedViewHandler (detOneSignStep sys pk) none (detOneOtherHash sys pk) jStar.val μSim)
      erase (fun q ⟨cache, signed, hCount⟩ => by
        rcases q with m | m <;>
          dsimp only [detTrackHandler, embedViewHandler, embedTrackHandler, detOneSignStep,
            detOneOtherHash, erase] <;>
          rw [List.lookup_map_snd (f := eraseVal)]
        · cases cache.lookup m with
          | some yxk => by_cases hidx : yxk.2.2 = some jStar.val <;> simp [eraseVal, hidx, pmf_norm]
          | none => simp [eraseVal, pmf_norm]
        · cases cache.lookup m with
          | some _ => simp [eraseVal, pmf_norm]
          | none => by_cases hcnt : hCount = jStar.val <;> simp [eraseVal, hcnt, μSim, pmf_norm])
      (forger pk) ([], [], 0)
    simp only [erase, List.map_nil] at herase
    have hstep2 := (ProbOracleComp.runWith_map_state _ _
      (fun st : EmbedTrackState M M Target (Option (Option Preimage)) =>
        (st.cache, st.signed, st.hCount))
      (embedTrackHandler_step_map_view (detOneSignStep sys pk) none (detOneOtherHash sys pk)
        jStar.val μSim)
      (forger pk) ⟨[], [], 0, none⟩).symm.trans
      (detOneTrack_map_eq_bind_detPSOneSim sys pk jStar.val μSim forger)
    simp only [μSim, PMF.bind_map, Function.comp_def] at hstep2
    rw [← PMF.bind_bind, ← hstep2, ← herase, PMF.bind_map]
    congr 1
    refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨mStar, sigStar⟩, cache, signed, hCount⟩ _ => ?_
    dsimp only [winCheck, stateHitCheck, erase, Function.comp_def]
    rw [List.lookup_map_snd (f := eraseVal)]
    cases cache.lookup mStar <;> rfl

/-- Hop 3→4 for `detScheme`: `psExperimentReal` on 1-query `detPSOneDistinguisher` is bounded by
`Signature.targetExperiment` on `detInverter`. -/
private theorem detPSOneReal_le_targetExperiment [DecidableEq M] [DecidableEq Target]
    [Fintype Target] [Nonempty Target]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage)
    (forger : PK → ProbOracleComp
      (ROMSignature.ForgerSpec M M (Option Preimage) Target) (M × Option Preimage))
    {q_S q_H : ℕ} (hforger : ProbForgerCallBounded forger q_S q_H) :
    Experiment.succProbability (psExperimentReal sys (detPSOneDistinguisher sys q_H forger)) ≤
      Experiment.succProbability (Signature.targetExperiment sys.toRawScheme
        (fun _ => ProbComp.uniform Target) (detInverter sys q_H forger)) := by
  refine Game.succProbability_mono ?_
  unfold psExperimentReal Signature.targetExperiment
  dsimp only [TrapdoorPreimageSystem.toRawScheme]
  rw [ProbComp.eval_bind, ProbComp.eval_bind]
  refine PMF.bind_apply_mono_on_support _ _ fun ⟨pk, sk⟩ _ => ?_
  rw [eval_detPSOneDistinguisher, sys.eval_sampleRealPair_map_fst sk]
  conv_lhs =>
    rw [PMF.bind_congr_on_support _ _ _ fun jStar _ => by
      rw [← PMF.bind_bind, ← detOneTrack_map_eq_bind_detPSOneSim, PMF.bind_map]]
  conv_rhs => simp only [detInverter, pmf_norm, ProbComp.eval_uniform, ProbComp.eval_unifFin]
  refine embedTrack_uniform_guess_le_targetInv (detOneSignStep sys pk) none
    (detOneOtherHash sys pk) sys pk (forger pk) (hforger pk).2 id (fun m _ => m) id
    (fun _ _ => rfl) (detOneSignStep_preserves sys pk) (detInvHandler sys pk)
    (fun st => (st.cache.map fun e => (e.1, (e.2.1, e.2.2.1)), st.hCount))
    fun jStar yStar q st => by
      rcases q with m | m <;>
        dsimp only [embedTrackHandler, detOneSignStep, detOneOtherHash, detInvHandler] <;>
        rw [List.lookup_map_snd (f := fun v : Target × Option (Option Preimage) × Option ℕ =>
          (v.1, v.2.1))]
      · rcases st.cache.lookup m with _ | ⟨_, xOpt, _⟩
        · simp only [Option.map_none, pmf_norm]
          exact (PMF.bind_pure_comp _ _).symm
        · cases xOpt <;> simp only [Option.map_some, pmf_norm]
      · cases st.cache.lookup m with
        | some _ => simp only [Option.map_some, pmf_norm]
        | none =>
          by_cases heq : st.hCount = jStar
          · simp only [Option.map_none, heq, ↓reduceIte, pmf_norm, List.map_cons]
          · simp only [Option.map_none, heq, ↓reduceIte, pmf_norm, List.map_cons]
            exact (PMF.bind_pure_comp _ _).symm

/-- **Classical ROM EUF-CMA reduction for deterministic unsalted hash-and-sign
(`ProbOracleComp` form)**, original to this library (adapting the `(q_H + 1)` programming
argument after `[KosugeXagawa2022]` to unsalted `detScheme`): for any probabilistic ROM forger
making at most `q_S` signing queries and `q_H` direct hash queries,
`Pr[EUF-CMA] ≤ (q_H + 1) * (Pr[INV(detInverter)] + Adv^PS(detPSOneDistinguisher)) +`
`Adv^PS(detPSDistinguisher) + (q_S + q_H).choose 2 / |Target|`.
Every reduction is an explicit finite program with proved query bounds (`detPSDistinguisher`
makes at most `q_S + q_H` `PS` queries, `detPSOneDistinguisher` makes at most `1` `PS` query;
no runtime certificate claimed, tracked in #7068). -/
theorem detRomWorldEufCma_succProbability_le [DecidableEq M] [DecidableEq Target]
    [Fintype Target] [Nonempty Target] [Finite Preimage]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage)
    (forger : PK → ProbOracleComp
      (ROMSignature.ForgerSpec M M (Option Preimage) Target) (M × Option Preimage))
    {q_S q_H : ℕ} (hforger : ProbForgerCallBounded forger q_S q_H) :
    Game.succProbability
        (ROMSignature.worldGame (detScheme sys) forger eufCmaAccept) ≤
      (q_H + 1 : ℝ≥0) *
        (Experiment.succProbability
          (Signature.targetExperiment sys.toRawScheme (fun _ => ProbComp.uniform Target)
            (detInverter sys q_H forger)) +
        Experiment.advantage
          (psExperimentReal sys (detPSOneDistinguisher sys q_H forger))
          (psExperimentSim sys (detPSOneDistinguisher sys q_H forger))) +
      Experiment.advantage
        (psExperimentReal sys (detPSDistinguisher sys forger))
        (psExperimentSim sys (detPSDistinguisher sys forger)) +
      ((q_S + q_H).choose 2 : ℝ≥0) * (Fintype.card Target : ℝ≥0)⁻¹ := by
  have h24 :
      Experiment.succProbability (psExperimentSim sys (detPSDistinguisher sys forger)) ≤
        (q_H + 1 : ℝ≥0) *
          (Experiment.succProbability
            (Signature.targetExperiment sys.toRawScheme (fun _ => ProbComp.uniform Target)
              (detInverter sys q_H forger)) +
          Experiment.advantage
            (psExperimentReal sys (detPSOneDistinguisher sys q_H forger))
            (psExperimentSim sys (detPSOneDistinguisher sys q_H forger))) := by
    have h3 :
        Experiment.succProbability (psExperimentSim sys (detPSOneDistinguisher sys q_H forger)) ≤
          Experiment.succProbability (psExperimentReal sys (detPSOneDistinguisher sys q_H forger)) +
          Experiment.advantage
            (psExperimentReal sys (detPSOneDistinguisher sys q_H forger))
            (psExperimentSim sys (detPSOneDistinguisher sys q_H forger)) := by
      game_trans using le_rfl
    exact (detSim_le_mul_detPSOneSim sys forger hforger).trans
      (mul_le_mul_of_nonneg_left
        (h3.trans (add_le_add (detPSOneReal_le_targetExperiment sys forger hforger) le_rfl))
        zero_le)
  game_trans
    [ProbComp.eval (psExperimentReal sys (detPSDistinguisher sys forger)),
     ProbComp.eval (psExperimentSim sys (detPSDistinguisher sys forger))]
    using [detWorld_advantage_detPSReal_le sys forger hforger, le_rfl, h24]

/-- **Classical ROM EUF-CMA reduction for deterministic unsalted hash-and-sign
(`ROMSignature.eufCmaGame` form)**, original to this library. Applies to `ROMSignature.Forger`
adversaries whose coin distribution `A.coins` is realized by a finite `ProbComp A.Coins` sampler
(`hcoins : A.coins = ProbComp.eval coinSampler`). -/
theorem eufCmaGame_detScheme_succProbability_le [DecidableEq M] [DecidableEq Target]
    [Fintype Target] [Nonempty Target] [Finite Preimage]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage)
    (A : ROMSignature.Forger PK M (Option Preimage) M Target)
    (coinSampler : ProbComp A.Coins) (hcoins : A.coins = ProbComp.eval coinSampler)
    {q_S q_H : ℕ} (hA : A.CallBounded q_S q_H) :
    Game.succProbability (ROMSignature.eufCmaGame (detScheme sys) A) ≤
      (q_H + 1 : ℝ≥0) *
        (Experiment.succProbability
          (Signature.targetExperiment sys.toRawScheme (fun _ => ProbComp.uniform Target)
            (detInverter sys q_H (liftForger A coinSampler))) +
        Experiment.advantage
          (psExperimentReal sys (detPSOneDistinguisher sys q_H (liftForger A coinSampler)))
          (psExperimentSim sys (detPSOneDistinguisher sys q_H (liftForger A coinSampler)))) +
      Experiment.advantage
        (psExperimentReal sys (detPSDistinguisher sys (liftForger A coinSampler)))
        (psExperimentSim sys (detPSDistinguisher sys (liftForger A coinSampler))) +
      ((q_S + q_H).choose 2 : ℝ≥0) * (Fintype.card Target : ℝ≥0)⁻¹ := by
  rw [eufCmaGame_eq_worldGame_liftForger (detScheme sys) A coinSampler hcoins]
  exact detRomWorldEufCma_succProbability_le sys (liftForger A coinSampler)
    (probForgerCallBounded_liftForger coinSampler hA)

end DetReduction

/-! ### Extracted-model VOLE-ACT credit conservation in the lazy ROM -/

section ROMConservation

variable {Nullifier Context Opening Commitment PK SK Sig Query Digest : Type}

/-- An adaptive adversary in the extracted single-issuer VOLE-ACT credit-conservation game in the
lazy random-oracle model: given the issuer's public key `pk`, it queries the extracted issuer
oracle (`Request → Option Sig`) and the random oracle (`Query → Digest`), and outputs the target
context `ctx*` it claims is overspent. -/
abbrev ROMExtractedAdversary
    (Nullifier Context Opening Commitment PK Sig Query Digest : Type) :=
  PK → ProbOracleComp
    ((fun _ : AnonymousToken.Conservation.Request Nullifier Context Opening Commitment Sig =>
      Option Sig) ⊕ₒ (fun _ : Query => Digest))
    Context

/-- Cost function counting issuer requests (`.inl`) of a `ROMExtractedAdversary`. -/
@[expose] def romRequestCost
    {Nullifier Context Opening Commitment Sig Query : Type} :
    AnonymousToken.Conservation.Request Nullifier Context Opening Commitment Sig ⊕ Query → ℕ
  | .inl _ => 1
  | .inr _ => 0

/-- Cost function counting direct random-oracle queries (`.inr`) of a `ROMExtractedAdversary`. -/
@[expose] def romDirectHashCost
    {Nullifier Context Opening Commitment Sig Query : Type} :
    AnonymousToken.Conservation.Request Nullifier Context Opening Commitment Sig ⊕ Query → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- Separate issuer-request (`q_R`) and direct random-oracle (`q_H`) call budgets for a
`ROMExtractedAdversary`. -/
@[expose] def ROMExtractedCallBounded
    (A : ROMExtractedAdversary Nullifier Context Opening Commitment PK Sig Query Digest)
    (q_R q_H : ℕ) : Prop :=
  ∀ pk,
    IsCostBounded (Sum.elim (fun _ => 0) romRequestCost) (A pk) q_R ∧
    IsCostBounded (Sum.elim (fun _ => 0) romDirectHashCost) (A pk) q_H

/-- Lazy-ROM extracted single-issuer VOLE-ACT handler at `tag = Prod.mk`:
- On an issuance request, checks `com nf ctx T r = c`; if valid, signs `(c, 0)` using the shared
  lazy random oracle and appends the request to the accepted log.
- On a spend request, checks `(V2)` change commitment opening, `(V3)` natural-number balance
  `t + x = t' + d`, nullifier freshness, and `(V1)` `scheme.verify` against the shared lazy random
  oracle; if all hold, signs `(c', x')` and appends the request to the accepted log.
- On a direct random-oracle query, answers via `ROMSignature.oracle Digest`. -/
@[expose] noncomputable def romExtractedIssuerHandler
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (scheme : ROMSignature.Scheme PK SK (Commitment × ℕ) Sig Query Digest)
    (keys : PK × SK) :
    (q : AnonymousToken.Conservation.Request Nullifier Context Opening Commitment Sig ⊕ Query) →
      StateT
        (List (Query × Digest) ×
          List (AnonymousToken.Conservation.Request Nullifier Context Opening Commitment Sig))
        PMF
        (((fun _ : AnonymousToken.Conservation.Request Nullifier Context Opening Commitment Sig =>
          Option Sig) ⊕ₒ (fun _ : Query => Digest)) q)
  | .inl (.issue ir) => fun (cache, accepted) =>
      if decide (com ir.nullifier ir.ctx ir.amount ir.opening = ir.commitment) then do
        let coins ← scheme.signCoins keys.2 (ir.commitment, 0)
        let (sig, cache') ← (interpret (ROMSignature.oracle Digest)
          (scheme.sign keys.2 (ir.commitment, 0) coins)).run cache
        return (some sig, (cache', accepted ++ [.issue ir]))
      else
        return (none, (cache, accepted))
  | .inl (.spend sr) => fun (cache, accepted) =>
      if decide (com sr.newNullifier sr.ctx sr.newCredit sr.newOpening = sr.changeCommitment) &&
          decide (sr.oldCredit + sr.oldRefund = sr.newCredit + sr.debit) &&
          !AnonymousToken.Conservation.hasSpentNullifier accepted sr.ctx sr.nullifier then do
        let (ok, cache₁) ← (interpret (ROMSignature.oracle Digest)
          (scheme.verify keys.1
            (AnonymousToken.Credit.target com Prod.mk sr.inputNote sr.oldOpening)
            sr.signature)).run cache
        if ok then do
          let coins ← scheme.signCoins keys.2 (sr.changeCommitment, sr.refund)
          let (sig, cache₂) ← (interpret (ROMSignature.oracle Digest)
            (scheme.sign keys.2 (sr.changeCommitment, sr.refund) coins)).run cache₁
          return (some sig, (cache₂, accepted ++ [.spend sr]))
        else
          return (none, (cache₁, accepted))
      else
        return (none, (cache, accepted))
  | .inr x => fun (cache, accepted) => do
      let (d, cache') ← (ROMSignature.oracle Digest x).run cache
      return (d, (cache', accepted))

/-- Execute `A` in the lazy-ROM extracted VOLE-ACT credit-conservation game at `tag = Prod.mk`,
returning the target context, final RO cache, and oldest-first list of accepted requests. -/
@[expose] noncomputable def runROMExtractedConservation
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (scheme : ROMSignature.Scheme PK SK (Commitment × ℕ) Sig Query Digest)
    (A : ROMExtractedAdversary Nullifier Context Opening Commitment PK Sig Query Digest) :
    PMF (Context × List (Query × Digest) ×
      List (AnonymousToken.Conservation.Request Nullifier Context Opening Commitment Sig)) := do
  let keys ← scheme.keyGen
  ProbOracleComp.runWith (romExtractedIssuerHandler com scheme keys) (A keys.1) ([], [])

/-- Extracted-model single-issuer VOLE-ACT credit-conservation experiment in the lazy classical
ROM at `tag = Prod.mk`, original to this library: the adversary wins if, in its chosen context
`targetCtx`, total accepted spend debits strictly exceed total accepted issued credit plus granted
refunds. As in `AnonymousToken.Conservation`, VOLEitH witness extraction error and `(V4)` range
checks are outside this extracted-model game. -/
@[expose] noncomputable def romExtractedConservationExperiment
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (scheme : ROMSignature.Scheme PK SK (Commitment × ℕ) Sig Query Digest)
    (A : ROMExtractedAdversary Nullifier Context Opening Commitment PK Sig Query Digest) :
    PMF Bool :=
  (runROMExtractedConservation com scheme A).map fun (targetCtx, _, accepted) =>
    decide (AnonymousToken.Conservation.issuedAmount accepted targetCtx +
      AnonymousToken.Conservation.grantedRefund accepted targetCtx <
      AnonymousToken.Conservation.spentDebit accepted targetCtx)

/-- Stateful handler used by `romTargetForger`: simulates the lazy-ROM extracted issuer using an
external `ROMSignature.ForgerSpec (Commitment × ℕ) Query Sig Digest` oracle, forwarding `(V1)`
verification hash calls and direct hash queries to `.inr` and accepted `(c, x)` signing calls to
`.inl`. -/
@[expose] def romTargetForgerHandler
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (scheme : ROMSignature.Scheme PK SK (Commitment × ℕ) Sig Query Digest) (pk : PK) :
    (q : AnonymousToken.Conservation.Request Nullifier Context Opening Commitment Sig ⊕ Query) →
      StateT
        (List (AnonymousToken.Conservation.Request Nullifier Context Opening Commitment Sig))
        (ProbOracleComp (ROMSignature.ForgerSpec (Commitment × ℕ) Query Sig Digest))
        (((fun _ : AnonymousToken.Conservation.Request Nullifier Context Opening Commitment Sig =>
          Option Sig) ⊕ₒ (fun _ : Query => Digest)) q)
  | .inl (.issue ir) => fun accepted =>
      if decide (com ir.nullifier ir.ctx ir.amount ir.opening = ir.commitment) then do
        let sig ← ProbOracleComp.query
          (spec := ROMSignature.ForgerSpec (Commitment × ℕ) Query Sig Digest)
          (.inl (ir.commitment, 0))
        return (some sig, accepted ++ [.issue ir])
      else
        return (none, accepted)
  | .inl (.spend sr) => fun accepted =>
      if decide (com sr.newNullifier sr.ctx sr.newCredit sr.newOpening = sr.changeCommitment) &&
          decide (sr.oldCredit + sr.oldRefund = sr.newCredit + sr.debit) &&
          !AnonymousToken.Conservation.hasSpentNullifier accepted sr.ctx sr.nullifier then do
        let ok ← interpret
          (fun x => ProbOracleComp.query
            (spec := ROMSignature.ForgerSpec (Commitment × ℕ) Query Sig Digest) (.inr x))
          (scheme.verify pk
            (AnonymousToken.Credit.target com Prod.mk sr.inputNote sr.oldOpening) sr.signature)
        if ok then do
          let sig ← ProbOracleComp.query
            (spec := ROMSignature.ForgerSpec (Commitment × ℕ) Query Sig Digest)
            (.inl (sr.changeCommitment, sr.refund))
          return (some sig, accepted ++ [.spend sr])
        else
          return (none, accepted)
      else
        return (none, accepted)
  | .inr x => fun accepted => do
      let d ← ProbOracleComp.query
        (spec := ROMSignature.ForgerSpec (Commitment × ℕ) Query Sig Digest) (.inr x)
      return (d, accepted)

/-- Explicit target-forgery reduction from `ROMExtractedAdversary` to a `ProbOracleComp` forger
against `ROMSignature.worldGame scheme _ eufCmaAccept` on messages `Commitment × ℕ`. -/
@[expose] def romTargetForger
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [Inhabited Commitment] [Inhabited Sig]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (scheme : ROMSignature.Scheme PK SK (Commitment × ℕ) Sig Query Digest)
    (A : ROMExtractedAdversary Nullifier Context Opening Commitment PK Sig Query Digest) :
    PK → ProbOracleComp (ROMSignature.ForgerSpec (Commitment × ℕ) Query Sig Digest)
      ((Commitment × ℕ) × Sig) := fun pk => do
  let (_, accepted) ← (interpret
    (sumHandler
      (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
      (romTargetForgerHandler com scheme pk))
    (A pk)).run []
  match AnonymousToken.Conservation.findNoteForgery accepted with
  | some tok =>
      return (AnonymousToken.Credit.target com Prod.mk tok.payload.message tok.payload.opening,
        tok.signature)
  | none => return ((default, 0), default)

private theorem isCostBounded_interpret_verify_signingCost
    (prog : OracleComp (fun _ : Query => Digest) Bool) :
    IsCostBounded
      (Sum.elim (fun _ => 0)
        (ROMSignature.signingCost (M := Commitment × ℕ) (Query := Query)))
      (interpret
        (fun x => ProbOracleComp.query
          (spec := ROMSignature.ForgerSpec (Commitment × ℕ) Query Sig Digest) (.inr x))
        prog)
      0 := by
  induction prog with
  | pure b => exact IsCostBounded.pure b 0
  | liftBind x k ih =>
    exact IsCostBounded.liftBind_iff.mpr ⟨by simp [ROMSignature.signingCost], fun d => ih d⟩

private theorem isCostBounded_interpret_verify_hashCost
    {vQ : ℕ} (prog : OracleComp (fun _ : Query => Digest) Bool)
    (hprog : prog.IsQueryBounded vQ) :
    IsCostBounded
      (Sum.elim (fun _ => 0)
        (ROMSignature.hashCost (M := Commitment × ℕ) (Query := Query)))
      (interpret
        (fun x => ProbOracleComp.query
          (spec := ROMSignature.ForgerSpec (Commitment × ℕ) Query Sig Digest) (.inr x))
        prog)
      vQ := by
  refine hprog.interpret fun x => ?_
  exact OracleComp.IsCostBounded.query
    (cost := Sum.elim (fun _ => 0) (ROMSignature.hashCost (M := Commitment × ℕ) (Query := Query)))
    (Sum.inr (.inr x))

/-- Query bound for `romTargetForger`: if `A` makes at most `q_R` issuer requests and `q_H` direct
random-oracle queries, and `scheme.verify` makes at most `vQ` random-oracle queries per call, then
`romTargetForger` makes at most `q_R` signing calls and `q_H + q_R * vQ` random-oracle calls. -/
theorem romTargetForger_callBounded
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [Inhabited Commitment] [Inhabited Sig]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (scheme : ROMSignature.Scheme PK SK (Commitment × ℕ) Sig Query Digest)
    (A : ROMExtractedAdversary Nullifier Context Opening Commitment PK Sig Query Digest)
    {q_R q_H vQ : ℕ}
    (hA : ROMExtractedCallBounded A q_R q_H)
    (hver : ∀ pk m sig, (scheme.verify pk m sig).IsQueryBounded vQ) :
    ProbForgerCallBounded (romTargetForger com scheme A) q_R (q_H + q_R * vQ) := by
  intro pk
  refine ⟨?_, ?_⟩
  · refine (ProbOracleComp.IsCostBounded.run_interpret (fun q accepted => ?_) (hA pk).1
      []).bind_zero_right fun ⟨_, accepted⟩ => by
      dsimp only; cases AnonymousToken.Conservation.findNoteForgery accepted <;> exact .pure _ 0
    rcases q with (ir | sr) | x <;>
      simp only [StateT.run, romTargetForgerHandler, romRequestCost]
    · split_ifs
      · exact (ProbOracleComp.isCostBounded_query _ _).bind_pure
      · exact .pure _ 1
    · split_ifs
      · refine (isCostBounded_interpret_verify_signingCost _).bind_zero_left fun ok => ?_
        split_ifs
        · exact (ProbOracleComp.isCostBounded_query _ _).bind_pure
        · exact .pure _ 1
      · exact .pure _ 1
    · exact (ProbOracleComp.isCostBounded_query _ _).bind_pure
  · have hcomb :
        IsCostBounded
          (Sum.elim (fun _ => 0) (fun q => romDirectHashCost q + romRequestCost q * vQ))
          (A pk) (q_H + q_R * vQ) :=
      ((hA pk).2.add ((hA pk).1.mul_of_le (c := vQ) fun _ => le_rfl)).of_le fun q => by
        cases q <;> simp
    refine (ProbOracleComp.IsCostBounded.run_interpret (fun q accepted => ?_) hcomb
      []).bind_zero_right fun ⟨_, accepted⟩ => by
      dsimp only; cases AnonymousToken.Conservation.findNoteForgery accepted <;> exact .pure _ 0
    rcases q with (ir | sr) | x <;>
      simp only [StateT.run, romTargetForgerHandler, romDirectHashCost, romRequestCost,
        zero_add, one_mul, zero_mul, add_zero]
    · split_ifs
      · exact (ProbOracleComp.isCostBounded_query _ _).bind_pure.mono
          (by simp [ROMSignature.hashCost])
      · exact .pure _ vQ
    · split_ifs
      · refine (isCostBounded_interpret_verify_hashCost
          (Commitment := Commitment) (Sig := Sig) _
          (hver pk (AnonymousToken.Credit.target com Prod.mk sr.inputNote sr.oldOpening)
            sr.signature)).bind_zero_right fun ok => ?_
        split_ifs
        · exact (ProbOracleComp.isCostBounded_query _ _).bind_pure
        · exact .pure _ 0
      · exact .pure _ vQ
    · exact (ProbOracleComp.isCostBounded_query _ _).bind_pure

/-- Extract a commitment-binding collision over `(nullifier, context, credit)` from an accepted
VOLE-ACT transcript `accepted` when the first uncertified spend shares its `(c, x)` target with an
accepted request; returns a trivial non-collision otherwise. -/
@[expose] def romFindBindingCollision
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [Inhabited Nullifier] [Inhabited Context] [Inhabited Opening]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (accepted :
      List (AnonymousToken.Conservation.Request Nullifier Context Opening Commitment Sig)) :
    Crypto.Commitment.BindingCollision (Nullifier × Context × ℕ) Commitment Opening :=
  AnonymousToken.Conservation.noteBindingCollisionOrTrivial com
    ((AnonymousToken.Conservation.findNoteForgery accepted).bind fun tok =>
      let tgt := AnonymousToken.Credit.target com Prod.mk tok.payload.message tok.payload.opening
      (accepted.find? fun r => decide (r.signedMessage Prod.mk = tgt)).map
        fun r => ⟨tok.payload, r.outputPayload⟩)

/-- Generic ROM commitment-binding experiment induced by `runROMExtractedConservation` against a
keyless commitment scheme `CS`. -/
@[expose] noncomputable def romBindingExperiment
    {K : Type} [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Inhabited Nullifier] [Inhabited Context] [Inhabited Opening]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (CS : Crypto.Commitment.Scheme K (Nullifier × Context × ℕ) Commitment Opening)
    (scheme : ROMSignature.Scheme PK SK (Commitment × ℕ) Sig Query Digest)
    (A : ROMExtractedAdversary Nullifier Context Opening Commitment PK Sig Query Digest) :
    PMF Bool := do
  let k ← ProbComp.eval CS.keyGen
  let (_, _, accepted) ← runROMExtractedConservation com scheme A
  return CS.isBindingCollision k (romFindBindingCollision com accepted)

private def ROMAcceptedInv
    [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (scheme : ROMSignature.Scheme PK SK (Commitment × ℕ) Sig Query Digest) (pk : PK)
    (st : List (Query × Digest) ×
      List (AnonymousToken.Conservation.Request Nullifier Context Opening Commitment Sig)) :
    Prop :=
  let (cache, accepted) := st
  (∀ r ∈ accepted, match r with
    | .issue ir => com ir.nullifier ir.ctx ir.amount ir.opening = ir.commitment
    | .spend sr =>
      com sr.newNullifier sr.ctx sr.newCredit sr.newOpening = sr.changeCommitment ∧
      sr.oldCredit + sr.oldRefund = sr.newCredit + sr.debit ∧
      (interpret (ROMSignature.oracle Digest)
        (scheme.verify pk
          (AnonymousToken.Credit.target com Prod.mk sr.inputNote sr.oldOpening)
          sr.signature)).run cache = PMF.pure (true, cache)) ∧
  ((AnonymousToken.Conservation.spends accepted).map fun s => (s.ctx, s.nullifier)).Nodup

private theorem romAcceptedInv_replay
    [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    {com : Nullifier → Context → ℕ → Opening → Commitment}
    {scheme : ROMSignature.Scheme PK SK (Commitment × ℕ) Sig Query Digest} {pk : PK}
    {c c' : List (Query × Digest)}
    {accepted : List (AnonymousToken.Conservation.Request Nullifier Context Opening Commitment Sig)}
    (hinv : ROMAcceptedInv com scheme pk (c, accepted))
    (hext : ∀ q d, c.lookup q = some d → c'.lookup q = some d) :
    ROMAcceptedInv com scheme pk (c', accepted) := by
  refine ⟨fun r hr => ?_, hinv.2⟩
  have h := hinv.1 r hr
  cases r with
  | issue ir => exact h
  | spend sr =>
    obtain ⟨hcom, hbal, hrep⟩ := h
    refine ⟨hcom, hbal, ?_⟩
    have hsupp : (true, c) ∈ ((interpret (ROMSignature.oracle Digest)
        (scheme.verify pk
          (AnonymousToken.Credit.target com Prod.mk sr.inputNote sr.oldOpening)
          sr.signature)).run c).support := by
      rw [hrep]
      simp
    exact (RandomOracle.mem_support_run_memoize_lookup _ _ hsupp).2.2.2 c' hext

private theorem spends_append
    (xs ys : List (AnonymousToken.Conservation.Request Nullifier Context Opening Commitment Sig)) :
    AnonymousToken.Conservation.spends (xs ++ ys) =
      AnonymousToken.Conservation.spends xs ++ AnonymousToken.Conservation.spends ys := by
  simp [AnonymousToken.Conservation.spends, List.filterMap_append]

private theorem spend_mem_of_mem_spends
    {accepted : List (AnonymousToken.Conservation.Request Nullifier Context Opening Commitment Sig)}
    {s : AnonymousToken.Conservation.SpendRequest Nullifier Context Opening Commitment Sig}
    (hs : s ∈ AnonymousToken.Conservation.spends accepted) :
    AnonymousToken.Conservation.Request.spend s ∈ accepted := by
  simp only [AnonymousToken.Conservation.spends, List.mem_filterMap] at hs
  obtain ⟨r, hr, hsome⟩ := hs
  cases r with
  | issue _ => simp at hsome
  | spend sr =>
    cases hsome
    exact hr

private theorem romExtractedIssuerHandler_invariant
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (scheme : ROMSignature.Scheme PK SK (Commitment × ℕ) Sig Query Digest) (keys : PK × SK)
    (A : ROMExtractedAdversary Nullifier Context Opening Commitment PK Sig Query Digest)
    {ctx : Context} {cache : List (Query × Digest)}
    {accepted : List (AnonymousToken.Conservation.Request Nullifier Context Opening Commitment Sig)}
    (hsupp : (ctx, (cache, accepted)) ∈
      (ProbOracleComp.runWith (romExtractedIssuerHandler com scheme keys) (A keys.1)
        ([], [])).support) :
    ROMAcceptedInv com scheme keys.1 (cache, accepted) := by
  refine ProbOracleComp.runWith_invariant (romExtractedIssuerHandler com scheme keys)
    (ROMAcceptedInv com scheme keys.1) ?_ (A keys.1) ([], [])
    ⟨by simp, by simp [AnonymousToken.Conservation.spends]⟩ ctx (cache, accepted) hsupp
  rintro ((ir | sr) | x) ⟨c, acc⟩ hinv a ⟨c', acc'⟩ hstep
  · supp_cases hstep [romExtractedIssuerHandler] with
      ⟨hcom, coins, -, ⟨sig, c₁⟩, hsign, rfl, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩
    · have hprev := romAcceptedInv_replay hinv
        (RandomOracle.mem_support_run_memoize_lookup _ _ hsign).1
      refine ⟨fun r hr => ?_, ?_⟩
      · rcases List.mem_append.mp hr with hr | hr
        · exact hprev.1 r hr
        · obtain rfl := List.mem_singleton.mp hr; exact of_decide_eq_true hcom
      · rw [spends_append]; simpa [AnonymousToken.Conservation.spends] using hprev.2
    · exact hinv
  · supp_cases hstep [romExtractedIssuerHandler] with
      ⟨hpre, ⟨ok, c₁⟩, hver, hcont⟩ | ⟨-, -, rfl, rfl⟩
    · have hext₁ := (RandomOracle.mem_support_run_memoize_lookup _ _ hver).1
      rcases hcont with ⟨rfl, coins, -, ⟨sig, c₂⟩, hsign, rfl, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩
      · have hext₂ := (RandomOracle.mem_support_run_memoize_lookup _ _ hsign).1
        have hprev := romAcceptedInv_replay hinv fun q' d' hq' => hext₂ q' d' (hext₁ q' d' hq')
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hpre
        obtain ⟨⟨hcom, hbal⟩, hfresh⟩ := hpre
        refine ⟨fun r hr => ?_, ?_⟩
        · rcases List.mem_append.mp hr with hr | hr
          · exact hprev.1 r hr
          · obtain rfl := List.mem_singleton.mp hr
            exact ⟨hcom, hbal,
              (RandomOracle.mem_support_run_memoize_lookup _ _ hver).2.2.2 c' hext₂⟩
        · rw [spends_append, List.map_append]
          change ((AnonymousToken.Conservation.spends acc).map (fun s => (s.ctx, s.nullifier)) ++
            [(sr.ctx, sr.nullifier)]).Nodup
          rw [List.nodup_append]
          refine ⟨hprev.2, List.nodup_singleton _, fun p hp₁ p' hp₂ heq => ?_⟩
          obtain rfl := List.mem_singleton.mp hp₂; subst heq
          obtain ⟨s, hs, hsp⟩ := List.mem_map.mp hp₁
          have hhas : AnonymousToken.Conservation.hasSpentNullifier acc sr.ctx sr.nullifier =
              true := by
            simp only [AnonymousToken.Conservation.hasSpentNullifier, List.any_eq_true]
            exact ⟨.spend s, spend_mem_of_mem_spends hs, decide_eq_true (Prod.mk.inj hsp)⟩
          rw [hhas] at hfresh; cases hfresh
      · exact romAcceptedInv_replay hinv hext₁
    · exact hinv
  · supp_cases hstep [romExtractedIssuerHandler, ROMSignature.oracle] with
      ⟨⟨d, c₁⟩, h₁, rfl, rfl, rfl⟩
    exact romAcceptedInv_replay hinv (RandomOracle.mem_support_memoize_lookup _ _ h₁).2.1

private theorem rom_worldGame_targetForger_eq
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Inhabited Commitment] [Inhabited Sig]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (scheme : ROMSignature.Scheme PK SK (Commitment × ℕ) Sig Query Digest)
    (A : ROMExtractedAdversary Nullifier Context Opening Commitment PK Sig Query Digest)
    (pk : PK) (sk : SK) :
    Interactive.World.eval (ROMSignature.world scheme sk)
      (ROMSignature.worldRealize scheme pk (romTargetForger com scheme A pk) eufCmaAccept) =
    (ProbOracleComp.runWith (romExtractedIssuerHandler com scheme (pk, sk)) (A pk) ([], [])).bind
      fun (_, cache, accepted) =>
        let msig : (Commitment × ℕ) × Sig :=
          match AnonymousToken.Conservation.findNoteForgery accepted with
          | some tok =>
              (AnonymousToken.Credit.target com Prod.mk tok.payload.message tok.payload.opening,
                tok.signature)
          | none => ((default, 0), default)
        ((interpret (ROMSignature.oracle Digest) (scheme.verify pk msig.1 msig.2)).run cache).map
          fun (ok, _) =>
            ok && !(accepted.map (fun r => r.signedMessage Prod.mk)).contains msig.1 := by
  rw [eval_world_eufCmaAccept]
  -- The issuer appends accepted requests and the signing handler prepends their messages.
  let signed (acc : List (AnonymousToken.Conservation.Request Nullifier Context Opening
      Commitment Sig)) := (acc.map (fun r => r.signedMessage Prod.mk)).reverse
  have hver (prog : OracleComp (fun _ : Query => Digest) Bool) (cache : List (Query × Digest))
      (msgs : List (Commitment × ℕ)) :
      ProbOracleComp.runWith (ROMSignature.handler scheme sk)
        (interpret (fun x => ProbOracleComp.query
          (spec := ROMSignature.ForgerSpec (Commitment × ℕ) Query Sig Digest) (.inr x)) prog)
        (cache, msgs) = ((interpret (ROMSignature.oracle Digest) prog).run cache).map
          (fun (ok, c) => (ok, (c, msgs))) := by
    rw [ProbOracleComp.runWith_interpret, OracleComp.runWith_eq_run_interpret]
    symm
    refine OracleComp.run_interpret_map_state _ _ (·, msgs) (fun x c => ?_) prog cache
    simp [ProbOracleComp.runWith_query, ROMSignature.handler, PMF.map, Function.comp_def]
  have hrun := ProbOracleComp.runWith_run_interpret_map (romTargetForgerHandler com scheme pk)
    (ROMSignature.handler scheme sk) (romExtractedIssuerHandler com scheme (pk, sk))
    Prod.snd (fun (c, acc) => (c, signed acc)) (prog := A pk) (s₁ := ([], [])) (by
      rintro ((ir | sr) | q) ⟨cache, acc⟩
      · dsimp only [romTargetForgerHandler, romExtractedIssuerHandler, StateT.run]
        split_ifs <;> simp [runWith_norm, pmf_norm, ROMSignature.handler, signed,
          AnonymousToken.Conservation.Request.signedMessage, PMF.map, StateT.run]
      · dsimp only [romTargetForgerHandler, romExtractedIssuerHandler, StateT.run]
        split_ifs
        · rw [ProbOracleComp.runWith_bind, hver]
          simp only [pmf_norm]
          refine PMF.bind_congr_on_support _ _ _ fun ⟨ok, c⟩ _ => ?_
          cases ok <;> simp [runWith_norm, pmf_norm, ROMSignature.handler, signed,
            AnonymousToken.Conservation.Request.signedMessage, PMF.map, StateT.run]
        · simp [runWith_norm, pmf_norm]
      · simp [romTargetForgerHandler, romExtractedIssuerHandler, runWith_norm, pmf_norm,
          ROMSignature.handler, StateT.run, PMF.map])
  change ProbOracleComp.runWith _ _ ([], []) = _ at hrun
  rw [romTargetForger, ProbOracleComp.runWith_bind, hrun]
  simp only [pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨ctx, cache, acc⟩ _ => ?_
  cases AnonymousToken.Conservation.findNoteForgery acc <;>
    simp [runWith_norm, pmf_norm, signed, List.contains_eq_mem]

/-- **Generic lazy-ROM extracted credit-conservation reduction** at `tag = Prod.mk`, original to
this library: for any ROM signature scheme
`scheme : ROMSignature.Scheme PK SK (Commitment × ℕ) Sig Query Digest`, any keyless commitment
scheme `CS` whose verifier checks `com nf ctx t o = c` under every key, and any
`ROMExtractedAdversary A`, overspending in `romExtractedConservationExperiment` is bounded by the
ROM EUF-CMA success of `romTargetForger com scheme A` plus the commitment-binding probability
`romBindingExperiment com CS scheme A`. -/
theorem romExtractedConservationExperiment_succProbability_le
    {K : Type} [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Inhabited Nullifier] [Inhabited Context] [Inhabited Opening] [Inhabited Commitment]
    [Inhabited Sig]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (CS : Crypto.Commitment.Scheme K (Nullifier × Context × ℕ) Commitment Opening)
    (hverify : ∀ k nf ctx t c o, CS.verify k (nf, ctx, t) c o = decide (com nf ctx t o = c))
    (scheme : ROMSignature.Scheme PK SK (Commitment × ℕ) Sig Query Digest)
    (A : ROMExtractedAdversary Nullifier Context Opening Commitment PK Sig Query Digest) :
    Game.succProbability (romExtractedConservationExperiment com scheme A) ≤
      Game.succProbability
        (ROMSignature.worldGame scheme (romTargetForger com scheme A) eufCmaAccept) +
      Game.succProbability (romBindingExperiment com CS scheme A) := by
  rw [← PMF.bind_const (ProbComp.eval CS.keyGen) (romExtractedConservationExperiment com scheme A),
    ← PMF.bind_const (ProbComp.eval CS.keyGen)
      (ROMSignature.worldGame scheme (romTargetForger com scheme A) eufCmaAccept)]
  simp only [romExtractedConservationExperiment, runROMExtractedConservation,
    ROMSignature.worldGame, romBindingExperiment, pmf_norm]
  refine Game.succProbability_bind_le_add_on_support (ProbComp.eval CS.keyGen) fun k _ =>
    Game.succProbability_bind_le_add_on_support scheme.keyGen fun ⟨pk, sk⟩ _ => ?_
  rw [rom_worldGame_targetForger_eq]
  refine Game.succProbability_bind_le_add_on_support _ fun ⟨ctx, cache, accepted⟩ hsupp => ?_
  by_cases hwin :
      decide (AnonymousToken.Conservation.issuedAmount accepted ctx +
        AnonymousToken.Conservation.grantedRefund accepted ctx <
        AnonymousToken.Conservation.spentDebit accepted ctx) = true
  · dsimp only [Function.comp_def]
    simp only [hwin]
    have hinv := romExtractedIssuerHandler_invariant com scheme (pk, sk) A hsupp
    have hbal : ∀ s ∈ AnonymousToken.Conservation.spends accepted,
        s.oldCredit + s.oldRefund = s.newCredit + s.debit :=
      fun s hs => (hinv.1 (.spend s) (spend_mem_of_mem_spends hs)).2.1
    cases hfn : AnonymousToken.Conservation.findNoteForgery accepted with
    | none =>
      exfalso
      have hcert := (AnonymousToken.Conservation.findNoteForgery_eq_none_iff accepted).mp hfn
      exact (Nat.not_le.mpr (of_decide_eq_true hwin))
        (AnonymousToken.Conservation.spentDebit_le_of_certified accepted hbal hinv.2 hcert ctx)
    | some tok =>
      obtain ⟨s, hs, rfl, hnotmem⟩ := AnonymousToken.Conservation.findNoteForgery_eq_some hfn
      let tgt := AnonymousToken.Credit.target com Prod.mk s.inputNote s.oldOpening
      by_cases hmem_tgt : (accepted.map (fun r => r.signedMessage Prod.mk)).contains tgt
      · obtain ⟨r₀, hr₀, hr₀_eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp hmem_tgt)
        have hfind_isSome :
            (accepted.find? fun r' => decide (r'.signedMessage Prod.mk = tgt)).isSome = true :=
          List.find?_isSome.mpr ⟨r₀, hr₀, decide_eq_true hr₀_eq⟩
        obtain ⟨r, hr_find⟩ := Option.isSome_iff_exists.mp hfind_isSome
        have hr_mem := List.mem_of_find?_eq_some hr_find
        have hr_eq : r.signedMessage Prod.mk = tgt :=
          of_decide_eq_true (List.find?_eq_some_iff_append.mp hr_find).1
        have hr_tgt :
            AnonymousToken.Credit.target com Prod.mk r.outputPayload.message
              r.outputPayload.opening = r.signedMessage Prod.mk := by
          have hloc := hinv.1 r hr_mem
          cases r <;> simp only [AnonymousToken.Credit.target,
            AnonymousToken.Conservation.Request.outputPayload,
            AnonymousToken.Conservation.Request.signedMessage, hloc]
        have hbw :
            AnonymousToken.checkBindingWitness (AnonymousToken.Credit.target com Prod.mk)
              ⟨s.inputPayload, r.outputPayload⟩ = true := by
          simp only [AnonymousToken.checkBindingWitness, decide_eq_true_eq]
          exact ⟨fun heq => hnotmem (List.mem_map.mpr ⟨r, hr_mem, heq.symm⟩),
            (hr_tgt.trans hr_eq).symm⟩
        have ⟨_, hne, hcom_eq⟩ :=
          (AnonymousToken.Conservation.checkBindingWitness_prod_mk_iff com
            ⟨s.inputPayload, r.outputPayload⟩).mp hbw
        have hcoll : CS.isBindingCollision k (romFindBindingCollision com accepted) = true := by
          dsimp only [tgt] at hr_find
          simp only [romFindBindingCollision, hfn, Option.bind_some, hr_find, Option.map_some,
            AnonymousToken.Conservation.noteBindingCollisionOrTrivial,
            AnonymousToken.Conservation.noteBindingCollision,
            AnonymousToken.Conservation.SpendRequest.inputPayload,
            Crypto.Commitment.Scheme.isBindingCollision, Bool.and_eq_true, decide_eq_true_eq,
            hverify]
          exact ⟨⟨hne, trivial⟩, hcom_eq.symm⟩
        rw [hcoll]
        exact le_add_self
      · obtain ⟨_, _, hrep⟩ := hinv.1 (.spend s) (spend_mem_of_mem_spends hs)
        dsimp only [AnonymousToken.Conservation.SpendRequest.inputPayload] at hrep ⊢
        rw [hrep, PMF.pure_map, Bool.eq_false_iff.mpr hmem_tgt, Bool.not_false, Bool.and_self]
        exact le_self_add
  · simp [Game.succProbability, Bool.eq_false_iff.mpr hwin]

/-! ### Concrete `ProbComp` commitment-binding reductions and end-to-end UOV conservation -/

/-- Verification of `detScheme` makes at most `1` random-oracle query. -/
theorem detScheme_verify_isQueryBounded
    {Target Preimage : Type} [DecidableEq Target] [Fintype Target]
    [Finite Preimage]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage)
    (pk : PK) (m : Commitment × ℕ) (sig : Option Preimage) :
    ((detScheme (M := Commitment × ℕ) sys).verify pk m sig).IsQueryBounded 1 := by
  dsimp only [detScheme]
  exact OracleComp.IsCostBounded.liftBind_iff.mpr
    ⟨le_rfl, fun _ => OracleComp.IsCostBounded.pure _ 0⟩

/-- Verification of `saltedScheme` makes at most `1` random-oracle query. -/
theorem saltedScheme_verify_isQueryBounded
    {Salt Target Preimage : Type} [DecidableEq Target]
    [Fintype Salt] [Nonempty Salt] [Fintype Target] [Finite Preimage]
    (sys : TrapdoorPreimageSystem PK SK Target Preimage)
    (pk : PK) (m : Commitment × ℕ) (sig : Salt × Option Preimage) :
    ((saltedScheme (M := Commitment × ℕ) sys Salt).verify pk m sig).IsQueryBounded 1 := by
  dsimp only [saltedScheme]
  exact OracleComp.IsCostBounded.liftBind_iff.mpr
    ⟨le_rfl, fun _ => OracleComp.IsCostBounded.pure _ 0⟩

/-- Lazy uniform target-oracle step returning the cached digest for `q` or sampling a fresh
uniform `Target` and prepending `(q, y)` to `cache`. -/
@[expose] noncomputable def lookupOrSampleTarget {Q Target : Type}
    [DecidableEq Q] [Fintype Target] [Nonempty Target]
    (q : Q) (cache : List (Q × Target)) : ProbComp (Target × List (Q × Target)) :=
  match cache.lookup q with
  | some y => pure (y, cache)
  | none => do
      let y ← ProbComp.uniform Target
      return (y, (q, y) :: cache)

/-- Evaluating `lookupOrSampleTarget q cache` matches running `ROMSignature.oracle Target q` on
`cache`. -/
theorem eval_lookupOrSampleTarget {Q Target : Type}
    [DecidableEq Q] [Fintype Target] [Nonempty Target]
    (q : Q) (cache : List (Q × Target)) :
    ProbComp.eval (lookupOrSampleTarget q cache) =
      (ROMSignature.oracle Target q).run cache := by
  dsimp only [lookupOrSampleTarget]
  cases hlu : cache.lookup q with
  | some y =>
    rw [ROMSignature.run_oracle_of_lookup_eq_some hlu, ProbComp.eval_pure]
  | none =>
    rw [ROMSignature.run_oracle_of_lookup_eq_none hlu, ProbComp.eval_bind]
    simp [ProbComp.eval_uniform, ProbComp.eval_pure]

/-- Stateful handler for `detCommitmentBindingReduction`: simulates `romExtractedIssuerHandler` for
`detScheme sys` by sampling uniform RO digests lazily and querying an external
`Target → Option Preimage` inversion oracle. -/
@[expose] noncomputable def detBindingProgHandler
    {Target Preimage : Type}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [DecidableEq Target] [Fintype Target] [Nonempty Target]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (pk : PK) :
    (q : AnonymousToken.Conservation.Request Nullifier Context Opening Commitment
        (Option Preimage) ⊕ (Commitment × ℕ)) →
      StateT
        (List ((Commitment × ℕ) × Target) ×
          List (AnonymousToken.Conservation.Request Nullifier Context Opening Commitment
            (Option Preimage)))
        (ProbOracleComp (fun _ : Target => Option Preimage))
        (((fun _ : AnonymousToken.Conservation.Request Nullifier Context Opening Commitment
            (Option Preimage) => Option (Option Preimage)) ⊕ₒ
          (fun _ : Commitment × ℕ => Target)) q)
  | .inl (.issue ir) => fun (cache, accepted) =>
      if decide (com ir.nullifier ir.ctx ir.amount ir.opening = ir.commitment) then do
        let (y, cache') ← ProbOracleComp.sample (lookupOrSampleTarget (ir.commitment, 0) cache)
        let sig ← ProbOracleComp.query (spec := fun _ : Target => Option Preimage) y
        return (some sig, (cache', accepted ++ [.issue ir]))
      else
        return (none, (cache, accepted))
  | .inl (.spend sr) => fun (cache, accepted) =>
      if decide (com sr.newNullifier sr.ctx sr.newCredit sr.newOpening = sr.changeCommitment) &&
          decide (sr.oldCredit + sr.oldRefund = sr.newCredit + sr.debit) &&
          !AnonymousToken.Conservation.hasSpentNullifier accepted sr.ctx sr.nullifier then do
        let tgt := AnonymousToken.Credit.target com Prod.mk sr.inputNote sr.oldOpening
        let (y₁, cache₁) ← ProbOracleComp.sample (lookupOrSampleTarget tgt cache)
        if sys.check pk y₁ sr.signature then do
          let (y₂, cache₂) ←
            ProbOracleComp.sample (lookupOrSampleTarget (sr.changeCommitment, sr.refund) cache₁)
          let sig ← ProbOracleComp.query (spec := fun _ : Target => Option Preimage) y₂
          return (some sig, (cache₂, accepted ++ [.spend sr]))
        else
          return (none, (cache₁, accepted))
      else
        return (none, (cache, accepted))
  | .inr m => fun (cache, accepted) => do
      let (y, cache') ← ProbOracleComp.sample (lookupOrSampleTarget m cache)
      return (y, (cache', accepted))

/-- Oracle program used by `detCommitmentBindingReduction` to simulate `runROMExtractedConservation`
for `detScheme sys` with a `Target → Option Preimage` oracle. -/
@[expose] noncomputable def detBindingProg
    {Target Preimage : Type}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [DecidableEq Target] [Fintype Target] [Nonempty Target]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (pk : PK)
    (A : ROMExtractedAdversary Nullifier Context Opening Commitment PK (Option Preimage)
      (Commitment × ℕ) Target) :
    ProbOracleComp (fun _ : Target => Option Preimage)
      (List (AnonymousToken.Conservation.Request Nullifier Context Opening Commitment
        (Option Preimage))) := do
  let (_, _, accepted) ← (interpret
    (sumHandler
      (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
      (detBindingProgHandler com sys pk))
    (A pk)).run ([], [])
  return accepted

/-- Explicit `ProbComp` commitment-binding reduction for `detScheme sys`: simulates the lazy-ROM
extracted issuer with a lazy memoization table for `sys.invert sk` (matching upfront `PMF.pi`
derandomization identically) and returns `romFindBindingCollision com accepted`. -/
@[expose] noncomputable def detCommitmentBindingReduction
    {K Target Preimage : Type}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [DecidableEq Target] [Fintype Target] [Nonempty Target]
    [Inhabited Nullifier] [Inhabited Context] [Inhabited Opening]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (sys : TrapdoorPreimageSystem PK SK Target Preimage)
    (A : ROMExtractedAdversary Nullifier Context Opening Commitment PK (Option Preimage)
      (Commitment × ℕ) Target) :
    K → ProbComp
      (Crypto.Commitment.BindingCollision (Nullifier × Context × ℕ) Commitment Opening) :=
  fun _ => do
    let (pk, sk) ← sys.keyGen
    let (accepted, _) ← ((detBindingProg com sys pk A).runState
      (fun (y : Target) (invCache : List (Target × Option Preimage)) =>
        match invCache.lookup y with
        | some x => pure (x, invCache)
        | none => do
            let x ← sys.invert sk y
            return (x, (y, x) :: invCache))).run []
    return romFindBindingCollision com accepted

private theorem romBindingExperiment_eq_of_collision_map
    {K : Type} [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Inhabited Nullifier] [Inhabited Context] [Inhabited Opening]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (CS : Crypto.Commitment.Scheme K (Nullifier × Context × ℕ) Commitment Opening)
    (scheme : ROMSignature.Scheme PK SK (Commitment × ℕ) Sig Query Digest)
    (A : ROMExtractedAdversary Nullifier Context Opening Commitment PK Sig Query Digest)
    (red : K → ProbComp
      (Crypto.Commitment.BindingCollision (Nullifier × Context × ℕ) Commitment Opening))
    (hcoll : ∀ k ∈ (ProbComp.eval CS.keyGen).support,
      (runROMExtractedConservation com scheme A).map
          (fun (_, _, acc) => romFindBindingCollision com acc) =
        ProbComp.eval (red k)) :
    romBindingExperiment com CS scheme A = ProbComp.eval (CS.bindingExperiment red) := by
  simp only [romBindingExperiment, Crypto.Commitment.Scheme.bindingExperiment, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  rw [← hcoll k hk, PMF.bind_map]
  rfl

/-- Exact law equality between `romBindingExperiment` for `detScheme sys` and
`CS.bindingExperiment (detCommitmentBindingReduction com sys A)`. -/
theorem romBindingExperiment_detScheme_eq
    {K Target Preimage : Type}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [DecidableEq Target] [Fintype Target] [Nonempty Target] [Finite Preimage]
    [Inhabited Nullifier] [Inhabited Context] [Inhabited Opening]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (CS : Crypto.Commitment.Scheme K (Nullifier × Context × ℕ) Commitment Opening)
    (sys : TrapdoorPreimageSystem PK SK Target Preimage)
    (A : ROMExtractedAdversary Nullifier Context Opening Commitment PK (Option Preimage)
      (Commitment × ℕ) Target) :
    romBindingExperiment com CS (detScheme (M := Commitment × ℕ) sys) A =
      ProbComp.eval (CS.bindingExperiment (detCommitmentBindingReduction com sys A)) := by
  refine romBindingExperiment_eq_of_collision_map com CS (detScheme sys) A _ fun _ _ => ?_
  have hkg : (detScheme (M := Commitment × ℕ) sys).keyGen =
      (ProbComp.eval sys.keyGen).bind fun (pk, sk) =>
        (PMF.pi fun y => ProbComp.eval (sys.invert sk y)).map fun invTable =>
          (pk, (sk, invTable)) := rfl
  simp only [runROMExtractedConservation, detCommitmentBindingReduction, hkg, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ _ => ?_
  have heager (invTable : Target → Option Preimage) :
      (ProbOracleComp.runWith
        (romExtractedIssuerHandler com (detScheme sys) (pk, (sk, invTable))) (A pk) ([], [])).map
        (fun (_, _, accepted) => accepted) =
      OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun y => PMF.pure (invTable y))
        (detBindingProg com sys pk A) := by
    rw [← OracleComp.evalWith_eq_interpret]
    simp only [detBindingProg, runWith_norm, pmf_norm]
    congr 2
    funext q ⟨cache, accepted⟩
    rcases q with req | m
    · rcases req with ir | sr <;>
        dsimp only [detBindingProgHandler, romExtractedIssuerHandler] <;>
        simp only [detScheme, interp_norm] <;>
        dsimp only [StateT.run]
      · split_ifs
        · simp only [runWith_norm, pmf_norm, eval_lookupOrSampleTarget]
          rfl
        · simp only [runWith_norm, pmf_norm]
      · split_ifs
        · simp only [runWith_norm, pmf_norm, eval_lookupOrSampleTarget]
          refine PMF.bind_congr_on_support _ _ _ fun ⟨y₁, c₁⟩ _ => ?_
          split_ifs
          · simp only [runWith_norm, pmf_norm, eval_lookupOrSampleTarget]
            rfl
          · simp only [runWith_norm, pmf_norm]
        · simp only [runWith_norm, pmf_norm]
    · simp only [detBindingProgHandler, romExtractedIssuerHandler, StateT.run,
        runWith_norm, pmf_norm, eval_lookupOrSampleTarget]
  have h2 := congrArg (PMF.map (romFindBindingCollision com))
    ((PMF.bind_congr_on_support _ _ _ fun invTable _ => heager invTable).trans
      (RandomOracle.interpret_prob_eq_memoize
        (fun y => ProbComp.eval (sys.invert sk y)) (detBindingProg com sys pk A)))
  simp only [PMF.map, pmf_norm] at h2 ⊢
  rw [h2, ProbOracleComp.eval_runState]
  congr 2
  funext y invCache
  cases hlu : invCache.lookup y with
  | some _ => simp [memoize_of_some _ _ _ _ hlu, pmf_norm]
  | none => simp only [memoize_of_none _ _ _ hlu, pmf_norm]

/-- Stateful `ProbComp` handler for `saltedCommitmentBindingReduction`: simulates
`romExtractedIssuerHandler` for `saltedScheme sys Salt` directly in `ProbComp`. -/
@[expose] noncomputable def saltedBindingHandler
    {Salt Target Preimage : Type}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [DecidableEq Salt] [DecidableEq Target]
    [Fintype Salt] [Nonempty Salt] [Fintype Target] [Nonempty Target]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (sys : TrapdoorPreimageSystem PK SK Target Preimage) (keys : PK × SK) :
    (q : AnonymousToken.Conservation.Request Nullifier Context Opening Commitment
        (Salt × Option Preimage) ⊕ ((Commitment × ℕ) × Salt)) →
      StateT
        (List (((Commitment × ℕ) × Salt) × Target) ×
          List (AnonymousToken.Conservation.Request Nullifier Context Opening Commitment
            (Salt × Option Preimage)))
        ProbComp
        (((fun _ : AnonymousToken.Conservation.Request Nullifier Context Opening Commitment
            (Salt × Option Preimage) => Option (Salt × Option Preimage)) ⊕ₒ
          (fun _ : (Commitment × ℕ) × Salt => Target)) q)
  | .inl (.issue ir) => fun (cache, accepted) =>
      if decide (com ir.nullifier ir.ctx ir.amount ir.opening = ir.commitment) then do
        let s ← ProbComp.uniform Salt
        let (y, cache') ← lookupOrSampleTarget ((ir.commitment, 0), s) cache
        let xOpt ← sys.invert keys.2 y
        return (some (s, xOpt), (cache', accepted ++ [.issue ir]))
      else
        return (none, (cache, accepted))
  | .inl (.spend sr) => fun (cache, accepted) =>
      if decide (com sr.newNullifier sr.ctx sr.newCredit sr.newOpening = sr.changeCommitment) &&
          decide (sr.oldCredit + sr.oldRefund = sr.newCredit + sr.debit) &&
          !AnonymousToken.Conservation.hasSpentNullifier accepted sr.ctx sr.nullifier then do
        let tgt := AnonymousToken.Credit.target com Prod.mk sr.inputNote sr.oldOpening
        let (y₁, cache₁) ← lookupOrSampleTarget (tgt, sr.signature.1) cache
        if sys.check keys.1 y₁ sr.signature.2 then do
          let s ← ProbComp.uniform Salt
          let (y₂, cache₂) ← lookupOrSampleTarget ((sr.changeCommitment, sr.refund), s) cache₁
          let xOpt ← sys.invert keys.2 y₂
          return (some (s, xOpt), (cache₂, accepted ++ [.spend sr]))
        else
          return (none, (cache₁, accepted))
      else
        return (none, (cache, accepted))
  | .inr ms => fun (cache, accepted) => do
      let (y, cache') ← lookupOrSampleTarget ms cache
      return (y, (cache', accepted))

/-- Explicit `ProbComp` commitment-binding reduction for `saltedScheme sys Salt`: simulates the
lazy-ROM extracted issuer directly in `ProbComp` and returns `romFindBindingCollision com accepted`.
-/
@[expose] noncomputable def saltedCommitmentBindingReduction
    {K Salt Target Preimage : Type}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [DecidableEq Salt] [DecidableEq Target]
    [Fintype Salt] [Nonempty Salt] [Fintype Target] [Nonempty Target]
    [Inhabited Nullifier] [Inhabited Context] [Inhabited Opening]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (sys : TrapdoorPreimageSystem PK SK Target Preimage)
    (A : ROMExtractedAdversary Nullifier Context Opening Commitment PK
      (Salt × Option Preimage) ((Commitment × ℕ) × Salt) Target) :
    K → ProbComp
      (Crypto.Commitment.BindingCollision (Nullifier × Context × ℕ) Commitment Opening) :=
  fun _ => do
    let keys ← sys.keyGen
    let (_, _, accepted) ← ((A keys.1).runState (saltedBindingHandler com sys keys)).run ([], [])
    return romFindBindingCollision com accepted

/-- Exact law equality between `romBindingExperiment` for `saltedScheme sys Salt` and
`CS.bindingExperiment (saltedCommitmentBindingReduction com sys A)`. -/
theorem romBindingExperiment_saltedScheme_eq
    {K Salt Target Preimage : Type}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [DecidableEq Salt] [DecidableEq Target]
    [Fintype Salt] [Nonempty Salt] [Fintype Target] [Nonempty Target] [Finite Preimage]
    [Inhabited Nullifier] [Inhabited Context] [Inhabited Opening]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (CS : Crypto.Commitment.Scheme K (Nullifier × Context × ℕ) Commitment Opening)
    (sys : TrapdoorPreimageSystem PK SK Target Preimage)
    (A : ROMExtractedAdversary Nullifier Context Opening Commitment PK
      (Salt × Option Preimage) ((Commitment × ℕ) × Salt) Target) :
    romBindingExperiment com CS (saltedScheme (M := Commitment × ℕ) sys Salt) A =
      ProbComp.eval
        (CS.bindingExperiment (saltedCommitmentBindingReduction (Salt := Salt) com sys A)) := by
  refine romBindingExperiment_eq_of_collision_map com CS (saltedScheme sys Salt) A _ fun _ _ => ?_
  simp only [runROMExtractedConservation, saltedCommitmentBindingReduction, saltedScheme,
    ProbOracleComp.eval_runState, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ _ => ?_
  congr 2
  funext q ⟨cache, accepted⟩
  have hsign_eq (m : Commitment × ℕ) (c : List (((Commitment × ℕ) × Salt) × Target))
      (req : AnonymousToken.Conservation.Request Nullifier Context Opening Commitment
        (Salt × Option Preimage)) :
      ((PMF.uniformOfFintype Salt).bind fun s =>
        (PMF.pi fun y => ProbComp.eval (sys.invert sk y)).bind fun f =>
          ((ROMSignature.oracle Target (m, s)).run c).bind fun x =>
            PMF.pure (some (s, f x.1), x.2, accepted ++ [req])) =
      (PMF.uniformOfFintype Salt).bind fun s =>
        ((ROMSignature.oracle Target (m, s)).run c).bind fun x =>
          (ProbComp.eval (sys.invert sk x.1)).bind fun xOpt =>
            PMF.pure (some (s, xOpt), x.2, accepted ++ [req]) := by
    pmf_swap with s x
    rw [← PMF.pi_map_eval (fun y => ProbComp.eval (sys.invert sk y)) x.1, PMF.bind_map]
    rfl
  rcases q with (ir | sr) | ms <;>
    dsimp only [romExtractedIssuerHandler, saltedBindingHandler]
  · split_ifs
    · simp only [interp_norm, StateT.run_bind, StateT.run_pure, pmf_norm,
        ProbComp.eval_uniform, eval_lookupOrSampleTarget]
      exact hsign_eq (ir.commitment, 0) cache (.issue ir)
    · simp only [pmf_norm]
  · split_ifs
    · simp only [interp_norm, StateT.run_bind, StateT.run_pure, pmf_norm,
        eval_lookupOrSampleTarget]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨y₁, c₁⟩ _ => ?_
      split_ifs
      · simp only [pmf_norm, ProbComp.eval_uniform, eval_lookupOrSampleTarget]
        exact hsign_eq (sr.changeCommitment, sr.refund) c₁ (.spend sr)
      · simp only [pmf_norm]
    · simp only [pmf_norm]
  · simp only [pmf_norm, eval_lookupOrSampleTarget]

/-- **End-to-end extracted+ROM credit conservation for deterministic unsalted hash-and-sign
(`detScheme sys`)**, original to this library: combines
`romExtractedConservationExperiment_succProbability_le` with `detRomWorldEufCma_succProbability_le`
and `detCommitmentBindingReduction` for any `TrapdoorPreimageSystem` (including `idealUOVSystem`)
and keyless commitment scheme `CS`, substituting `q_S ↦ q_R` and `q_H ↦ q_H + q_R` to obtain loss
`(q_H + q_R + 1)` on `INV + PS_1`, `(q_H + 2 * q_R)`-query `PS` advantage,
`(q_R + (q_H + q_R)).choose 2 / |Target|` birthday slack, and `CS` binding error. -/
theorem romExtractedConservationExperiment_detScheme_succProbability_le
    {K Target Preimage : Type}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [DecidableEq Target] [Fintype Target] [Nonempty Target] [Finite Preimage]
    [Inhabited Nullifier] [Inhabited Context] [Inhabited Opening] [Inhabited Commitment]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (CS : Crypto.Commitment.Scheme K (Nullifier × Context × ℕ) Commitment Opening)
    (hverify : ∀ k nf ctx t c o, CS.verify k (nf, ctx, t) c o = decide (com nf ctx t o = c))
    (sys : TrapdoorPreimageSystem PK SK Target Preimage)
    (A : ROMExtractedAdversary Nullifier Context Opening Commitment PK (Option Preimage)
      (Commitment × ℕ) Target)
    {q_R q_H : ℕ} (hA : ROMExtractedCallBounded A q_R q_H) :
    Game.succProbability (romExtractedConservationExperiment com (detScheme sys) A) ≤
      (q_H + q_R + 1 : ℝ≥0) *
        (Experiment.succProbability
          (Signature.targetExperiment sys.toRawScheme (fun _ => ProbComp.uniform Target)
            (detInverter sys (q_H + q_R) (romTargetForger com (detScheme sys) A))) +
        Experiment.advantage
          (psExperimentReal sys
            (detPSOneDistinguisher sys (q_H + q_R) (romTargetForger com (detScheme sys) A)))
          (psExperimentSim sys
            (detPSOneDistinguisher sys (q_H + q_R) (romTargetForger com (detScheme sys) A)))) +
      Experiment.advantage
        (psExperimentReal sys (detPSDistinguisher sys (romTargetForger com (detScheme sys) A)))
        (psExperimentSim sys (detPSDistinguisher sys (romTargetForger com (detScheme sys) A))) +
      ((q_R + (q_H + q_R)).choose 2 : ℝ≥0) * (Fintype.card Target : ℝ≥0)⁻¹ +
      Experiment.succProbability
        (CS.bindingExperiment (detCommitmentBindingReduction com sys A)) := by
  have hcb : ProbForgerCallBounded (romTargetForger com (detScheme sys) A) q_R (q_H + q_R) := by
    simpa [mul_one] using
      romTargetForger_callBounded com (detScheme sys) A hA (detScheme_verify_isQueryBounded sys)
  have hcons := romExtractedConservationExperiment_succProbability_le com CS hverify
    (detScheme sys) A
  have heuf := detRomWorldEufCma_succProbability_le sys (romTargetForger com (detScheme sys) A) hcb
  push_cast at heuf
  rw [romBindingExperiment_detScheme_eq com CS sys A] at hcons
  exact hcons.trans (add_le_add heuf le_rfl)

/-- **End-to-end extracted+ROM credit conservation for salted hash-and-sign
(`saltedScheme sys Salt`)**, original to this library: combines
`romExtractedConservationExperiment_succProbability_le` with
`saltedRomWorldEufCma_succProbability_le` and `saltedCommitmentBindingReduction` for any
`TrapdoorPreimageSystem` (including `idealUOVSystem`) and keyless commitment scheme `CS`,
substituting `q_S ↦ q_R` and `q_H ↦ q_H + q_R` to obtain `(q_H + q_R + 1)` `INV` loss, `q_R`-query
`PS` advantage, `(q_R * (q_H + q_R) + q_R.choose 2) / |Salt|` salt-collision slack, and `CS`
binding error. -/
theorem romExtractedConservationExperiment_saltedScheme_succProbability_le
    {K Salt Target Preimage : Type}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    [DecidableEq Salt] [DecidableEq Target]
    [Fintype Salt] [Inhabited Salt]
    [Fintype Target] [Nonempty Target] [Finite Preimage]
    [Inhabited Nullifier] [Inhabited Context] [Inhabited Opening] [Inhabited Commitment]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (CS : Crypto.Commitment.Scheme K (Nullifier × Context × ℕ) Commitment Opening)
    (hverify : ∀ k nf ctx t c o, CS.verify k (nf, ctx, t) c o = decide (com nf ctx t o = c))
    (sys : TrapdoorPreimageSystem PK SK Target Preimage)
    (A : ROMExtractedAdversary Nullifier Context Opening Commitment PK
      (Salt × Option Preimage) ((Commitment × ℕ) × Salt) Target)
    {q_R q_H : ℕ} (hA : ROMExtractedCallBounded A q_R q_H) :
    Game.succProbability
        (romExtractedConservationExperiment com (saltedScheme sys Salt) A) ≤
      (q_H + q_R + 1 : ℝ≥0) *
        Experiment.succProbability
          (Signature.targetExperiment sys.toRawScheme (fun _ => ProbComp.uniform Target)
            (saltedInverter (Salt := Salt) sys (q_H + q_R)
              (romTargetForger com (saltedScheme sys Salt) A))) +
      Experiment.advantage
        (psExperimentReal sys
          (saltedPSDistinguisher (Salt := Salt) sys
            (romTargetForger com (saltedScheme sys Salt) A)))
        (psExperimentSim sys
          (saltedPSDistinguisher (Salt := Salt) sys
            (romTargetForger com (saltedScheme sys Salt) A))) +
      ((q_R * (q_H + q_R) + q_R.choose 2 : ℕ) : ℝ≥0) * (Fintype.card Salt : ℝ≥0)⁻¹ +
      Experiment.succProbability
        (CS.bindingExperiment (saltedCommitmentBindingReduction (Salt := Salt) com sys A)) := by
  have hcb :
      ProbForgerCallBounded
        (romTargetForger com (saltedScheme sys Salt) A) q_R (q_H + q_R) := by
    simpa [mul_one] using
      romTargetForger_callBounded com (saltedScheme sys Salt) A hA
        (saltedScheme_verify_isQueryBounded (Salt := Salt) sys)
  have hcons := romExtractedConservationExperiment_succProbability_le com CS hverify
    (saltedScheme sys Salt) A
  have heuf := saltedRomWorldEufCma_succProbability_le (Salt := Salt) sys
    (romTargetForger com (saltedScheme sys Salt) A) hcb
  rw [Nat.cast_add (m := q_H) (n := q_R)] at heuf
  rw [romBindingExperiment_saltedScheme_eq (Salt := Salt) com CS sys A] at hcons
  exact hcons.trans (add_le_add heuf le_rfl)

end ROMConservation

end Cslib.Crypto.UOV.HashAndSign


