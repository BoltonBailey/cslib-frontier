/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Signature.RandomOracle
public import CslibFrontier.Crypto.Protocols.UOV.Games
public import CslibFrontier.Probability.Product
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Trapdoor preimage systems and classical ROM hash-and-sign schemes

Defines the abstract trapdoor-preimage signature interface (`TrapdoorPreimageSystem`), its ideal
UOV instantiation (`idealUOVSystem`), preimage simulatability (`PS`) experiments after
`[KosugeXagawa2022]` (Figure 4), the deterministic unsalted (`detScheme`) and salted
(`saltedScheme`) classical-ROM hash-and-sign schemes, call-bounded probabilistic forger lifting,
and the lazy uniform target-oracle helper (`lookupOrSampleTarget`).

## Main definitions

* `TrapdoorPreimageSystem`, `TrapdoorPreimageSystem.check`, `TrapdoorPreimageSystem.toRawScheme`,
  `TrapdoorPreimageSystem.InvertCorrect`, `idealUOVSystem`: abstract trapdoor-preimage signature
  core and ideal UOV instantiation.
* `TrapdoorPreimageSystem.sampleRealPair`, `TrapdoorPreimageSystem.sampleSimPair`,
  `PSDistinguisher`, `psExperimentReal`, `psExperimentSim`: preimage simulatability (`PS`)
  experiments after `[KosugeXagawa2022]`, Figure 4.
* `ProbForgerCallBounded`, `eufCmaAccept`, `detScheme`, `saltedScheme`, `liftForger`,
  `lookupOrSampleTarget`: deterministic unsalted and salted hash-and-sign `ROMSignature.Scheme`
  constructions, forger lifting, and lazy uniform target sampling.

## Main results

* `idealUOVSystem_toRawScheme`: equality between `(idealUOVSystem F v o derive).toRawScheme` and
  `UOV.idealRawScheme derive`.
* `detScheme_correct`, `saltedScheme_correct`: completeness of both ROM schemes when `invert`
  succeeds with valid preimages.
* `probForgerCallBounded_liftOracleForger`, `probForgerCallBounded_liftForger`,
  `eufCmaGame_eq_worldGame_liftForger`, `eval_world_eufCmaAccept`, `eval_lookupOrSampleTarget`:
  forger lifting, world-game acceptance normalization, and lazy target-oracle evaluation.

## References

* [W. Beullens et al., *UOV: Unbalanced Oil and Vinegar, Algorithm Specifications and Supporting
  Documentation*, v3.0, Appendix A, Definition 2, p. 49][UOV2026].
* [*VOLE-ACT*][VOLEACT2026], Protocol Specification / Parameters / Tag and Spending.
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
    ProbForgerCallBounded (fun pk => ROMSignature.liftOracleForger (A.forge pk coins)) q_S q_H :=
  fun pk =>
    ⟨(hA pk coins).1.interpret fun q =>
        OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) ROMSignature.signingCost)
          (Sum.inr q),
      (hA pk coins).2.interpret fun q =>
        OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) ROMSignature.hashCost)
          (Sum.inr q)⟩

/-- Any `ProbForgerCallBounded forger q_S q_H` makes at most `q_S + q_H` total external queries. -/
theorem ProbForgerCallBounded.isQueryBounded {Sig Query Digest : Type}
    {forger : PK → ProbOracleComp (ROMSignature.ForgerSpec M Query Sig Digest) (M × Sig)}
    {q_S q_H : ℕ} (hforger : ProbForgerCallBounded forger q_S q_H) (pk : PK) :
    (forger pk).IsQueryBounded (q_S + q_H) :=
  ((hforger pk).1.add (hforger pk).2).of_le fun q => by rcases q with _ | (_ | _) <;> rfl

/-- The EUF-CMA acceptance predicate for `ROMSignature.worldGame`: the signature verifies and the
forged message was never submitted to the signing oracle. -/
@[expose] def eufCmaAccept [DecidableEq M] {Sig : Type}
    (verified : Bool) (msig : M × Sig) (pairs : List (M × Sig)) : Bool :=
  verified && !(pairs.map Prod.fst).contains msig.1

/-- With message freshness as the acceptance test, the signing handler can record just messages.
Verification still uses the forger's final hash cache. -/
theorem eval_world_eufCmaAccept {Sig Query Digest : Type}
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
    ProbForgerCallBounded (liftForger A coinSampler) q_S q_H := fun pk =>
  ⟨by simpa only [liftForger, zero_add] using
      (ProbOracleComp.isCostBounded_sample ROMSignature.signingCost coinSampler).bind
        fun coins => (probForgerCallBounded_liftOracleForger hA coins pk).1,
   by simpa only [liftForger, zero_add] using
      (ProbOracleComp.isCostBounded_sample ROMSignature.hashCost coinSampler).bind
        fun coins => (probForgerCallBounded_liftOracleForger hA coins pk).2⟩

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
  | some y => rw [ROMSignature.run_oracle_of_lookup_eq_some hlu, ProbComp.eval_pure]
  | none =>
    rw [ROMSignature.run_oracle_of_lookup_eq_none hlu, ProbComp.eval_bind]
    simp [ProbComp.eval_uniform, ProbComp.eval_pure]

end Schemes

end Cslib.Crypto.UOV.HashAndSign
