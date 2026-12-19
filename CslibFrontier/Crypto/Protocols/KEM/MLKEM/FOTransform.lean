/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SIS.MLKEM.Security
public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.Security
public import CslibFrontier.Crypto.Protocols.KEM.MLKEM
public import CslibFrontier.Crypto.Protocols.KEM.MLKEM.Failure
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.NotBot.Challenge
import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.NotBot.Fallback
import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.NotBot.Lazy
import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.NotBot.Pushforward
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Languages.Probabilistic.RandomOracle.Programming
import CslibFrontier.Languages.Probabilistic.RandomOracle.Represented
import CslibFrontier.Languages.Probabilistic.Simulation.Log
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.Product.Reindex
import CslibFrontier.Probability.Product.Split
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete ROM IND-CCA2 Advantage Bounds for `MLKEMTransform`

This module proves concrete per-instance classical-ROM IND-CCA2 advantage-bound lemmas for
`Cslib.Crypto.Protocols.MLKEMTransform` (where `(K, r) = G(m, H(pk))` and implicit rejection uses a
separate random oracle `J(z, c)`), bridging `MLKEMTransform` to `FujisakiOkamoto.NotBot` and
combining with `CslibFrontier.Crypto.Computational.SIS.MLKEM.Security` (`cpaAdvantage_le`) and
`CslibFrontier.Crypto.Protocols.KEM.MLKEM.Failure` (`mlkem_kpke_deltaCorrect_le`).

## Model boundary and scope

All three theorems below are **concrete per-instance advantage-bound lemmas** (not asymptotic
security theorems): there is no running-time bound on `mlkemToFoAdversary` or the composed
Module-LWE reductions (`mlkemToFoAdversary` is `noncomputable` and pre-samples full `M × Hk` and
`Z × CT` tables inside its `Coins` type; the certified polynomial-time word-level reduction
`mlkemToFoWordAdversary` (`isOraclePPT_mlkemToFoWordAdversary`) lives in
`CslibFrontier.Crypto.Protocols.KEM.MLKEM.FunctionOracle`, and the asymptotic theorem
`mlkem_rom_indcca2_of_indCPA` linking it to `mlkemToFoAdversary` lives in
`CslibFrontier.Crypto.Protocols.KEM.MLKEM.Security`).

* **ROM model**: single-challenge classical random-oracle model with independent random oracles
  `(G, J)`, query bounds `(qG, qJ)` on `(G, J)`, unbounded challenge-punctured decapsulation
  queries, and an arbitrary fixed public-key hash `H : PK → Hk`.
* **Advantage normalization**: `mlkemIndCcaRomAdvantage` uses `Experiment.advantage`, the two-world
  distinguishing distance `|Pr[b = false] - Pr[b = true]|`, which is twice the hidden-bit advantage
  `|Pr[b' = b] - 1/2|`.
* **Idealized K-PKE instantiation (`mlkem_concrete_indcca2_le`)**: instantiates `MLKEMTransform` on
  `toExplicitCoinPKE P` rather than full wire-level FIPS 203 ML-KEM — inheriting full uniform
  matrix `A` in place of `ρ`/`XOF`, fair-coin CBD in place of `PRF`, `G` returning `Coins P`
  directly instead of a 32-byte seed, and coefficient-form keys/ciphertexts without
  `ByteEncode`/§7 input-validation checks (open gaps tracked in #5293 and #5204).

## Implementation notes

* **Eager/lazy bridge**: `eval_mlkemRoIndCcaGame_eq_eager` rewrites the lazy cache-based game
  `mlkemRoIndCcaGame` to the full-table eager game `mlkemEagerIndCcaGame` via
  `RandomOracle.eval_run_interpret_eq_complete_bind`.
* **Fallback decoupling (Hop 1)**: `mlkem_advantage_eagerIndCcaGame_eagerFbGame_le` replaces
  implicit-rejection answers `J(dk.seed, c)` with an independent fallback table `Jfb : CT → K`
  using `OracleComp.IdenticalUntilBad` and seed-query logging (`mlkemLogZ`), losing at most
  `qJ * pSeed` per world.
* **Reduction to `FO-notbot` (Hop 2)**: `mlkem_eagerFbGame_eq_fo_eagerFbGame` identifies
  `mlkemEagerFbGame` identically with `FujisakiOkamoto.Scheme.eagerFbGame` played by
  `mlkemToFoAdversary`, gluing the `H(pk)` slice of `G` from `FO-notbot`'s `(G_fo, H_fo)` tables
  via `mlkemGlueG`.

## Main definitions

* `Cslib.Crypto.MLKEM.MLKEMROQuery`, `Cslib.Crypto.MLKEM.MLKEMROResp`: query interface
  `(G, J, decaps)` with challenge puncturing at `cStar`.
* `Cslib.Crypto.MLKEM.MLKEMROAdversary`, `Cslib.Crypto.MLKEM.MLKEMRandomizedROAdversary`,
  `Cslib.Crypto.MLKEM.MLKEMROQueryBounds`,
  `Cslib.Crypto.MLKEM.MLKEMRandomizedROAdversary.QueryBounds`: ROM IND-CCA2 adversaries and
  separate `(qG, qJ)` query budgets.
* `Cslib.Crypto.MLKEM.mlkemRoHandler`, `Cslib.Crypto.MLKEM.mlkemRoIndCcaGame`,
  `Cslib.Crypto.MLKEM.mlkemIndCcaRomAdvantage`: lazy executable ROM IND-CCA2 game and two-world
  advantage for `MLKEMTransform`.
* `Cslib.Crypto.MLKEM.mlkemToFoHandler`, `Cslib.Crypto.MLKEM.mlkemToFoAdversary`: typed
  noncomputable reduction simulating `MLKEMTransform` against `FO-notbot`.

## Main results

* `Cslib.Crypto.MLKEM.mlkemTransform_indCcaRomAdvantage_le`: concrete per-instance classical-ROM
  IND-CCA2 advantage bound for `MLKEMTransform` from two-stage IND-CPA (`Scheme.romCpaReduction`)
  and `pke.DeltaCorrect δ`.
* `Cslib.Crypto.MLKEM.mlkemTransform_indCcaRomAdvantage_le_fo`: one-hop concrete advantage reduction
  from `MLKEMTransform` to `FO-notbot` (`Scheme.indCcaRomAdvantage`).
* `Cslib.Crypto.MLKEM.mlkem_concrete_indcca2_le`: concrete per-instance classical-ROM advantage
  bound for `MLKEMTransform` instantiated on idealized K-PKE `toExplicitCoinPKE P` from Module-LWE
  (`cpaAdvantage_le`) and analytic CBD Hoeffding failure (`mlkem_kpke_deltaCorrect_le`).

## References

* [NIST FIPS 203, *Module-Lattice-Based Key-Encapsulation Mechanism Standard*][NISTFIPS203], §6
  (Algorithms 16–18) and §7 (Algorithms 19–21), specifying the ML-KEM transform (no security proof).
* [D. Hofheinz, K. Hövelmanns, E. Kiltz, *A Modular Analysis of the Fujisaki–Okamoto
  Transformation*][HofheinzHoevelmannsKiltz2017] (IACR ePrint 2017/604, full version dated
  2 November 2021), §3.1 Theorem 3.2 and §3.2.2 Theorem 3.4 / Figure 12 (`FO-notbot`).
* [R. Avanzi et al., *CRYSTALS-Kyber Algorithm Specifications And Supporting Documentation
  (version 3.02)*][AvanziEtAl2021], §4.3.1 Theorem 1 and §4.4 eq. (6) (two-hop Module-LWE IND-CPA
  argument behind `cpaAdvantage_le`).
* The `MLKEMTransform`-to-`FO-notbot` reduction (`mlkemToFoAdversary`,
  `mlkemTransform_indCcaRomAdvantage_le`, `mlkemTransform_indCcaRomAdvantage_le_fo`) is original to
  this module, and `mlkem_kpke_deltaCorrect_le` is an original analytic Hoeffding bound.
-/

public section

open Cslib Cslib.Crypto Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.FujisakiOkamoto
open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal NNReal

namespace Cslib.Crypto.MLKEM

/-- Oracle queries for the ROM IND-CCA2 experiment of `MLKEMTransform`: key/coin derivation
`G(m, H(pk))`, implicit rejection `J(z, c)`, and punctured decapsulation. -/
inductive MLKEMROQuery (M Hk Z CT : Type) where
  /-- Key and coin derivation query `G(m, H(pk))`. -/
  | G (x : M × Hk)
  /-- Implicit-rejection key query `J(z, c)`. -/
  | J (x : Z × CT)
  /-- Challenge-punctured decapsulation query `decaps(c)`. -/
  | decaps (c : CT)

/-- Response type family for `MLKEMROQuery`. -/
abbrev MLKEMROResp {M Hk Z CT : Type} (R K : Type) : MLKEMROQuery M Hk Z CT → Type
  | .G _ => K × R
  | .J _ => K
  | .decaps _ => Option K

/-- Oracle dispatcher for `MLKEMROQuery` with challenge puncturing at `cStar`. -/
private def MLKEMROQuery.dispatch {CT : Type} [DecidableEq CT] {m : Type → Type} [Monad m]
    {M Hk Z R K : Type} (G : M × Hk → m (K × R)) (J : Z × CT → m K)
    (decaps : CT → m (Option K)) (cStar : CT) :
    (q : MLKEMROQuery M Hk Z CT) → m (MLKEMROResp R K q)
  | .G x => G x
  | .J x => J x
  | .decaps c => if c = cStar then pure none else decaps c

/-- Deterministic oracle adversary in the `MLKEMTransform` ROM IND-CCA2 game. -/
abbrev MLKEMROAdversary (PK M R Hk Z CT K : Type) : Type :=
  KEM.Challenge PK CT K →
    OracleComp (MLKEMROResp (M := M) (Hk := Hk) (Z := Z) (CT := CT) R K) Bool

/-- Randomized oracle adversary in the `MLKEMTransform` ROM IND-CCA2 game. -/
structure MLKEMRandomizedROAdversary (PK M R Hk Z CT K : Type) where
  /-- Internal coin type of the adversary. -/
  Coins : Type
  /-- Distribution from which the adversary's coins are sampled. -/
  coins : ProbComp Coins
  /-- Oracle adversary parameterized by its sampled random coins. -/
  run : Coins → MLKEMROAdversary PK M R Hk Z CT K

/-- Lazy caches for `G` and `J` in the `MLKEMTransform` ROM IND-CCA2 game. -/
structure MLKEMROCache (M R Hk Z CT K : Type) where
  /-- Association list caching random-oracle outputs of `G`. -/
  gCache : List ((M × Hk) × (K × R)) := []
  /-- Association list caching random-oracle outputs of `J`. -/
  jCache : List ((Z × CT) × K) := []

/-- Random-oracle interface `(G, J)` for `MLKEMTransform`. -/
abbrev MLKEMROSpec (M R Hk Z CT K : Type) :=
  (fun _ : M × Hk => K × R) ⊕ₒ (fun _ : Z × CT => K)

section

variable {PK SK M R Hk Z CT K : Type}

/-- Play a two-world game by sampling the adversary's coins first. -/
@[expose] def MLKEMRandomizedROAdversary.play
    (A : MLKEMRandomizedROAdversary PK M R Hk Z CT K)
    (game : MLKEMROAdversary PK M R Hk Z CT K → Bool → ProbComp Bool) (b : Bool) :
    ProbComp Bool := do
  let ω ← A.coins
  game (A.run ω) b

/-- Query bounds `(qG, qJ)` on `G` and `J` calls (decapsulation calls are unbounded). -/
structure MLKEMROQueryBounds (A : MLKEMROAdversary PK M R Hk Z CT K) (qG qJ : ℕ) : Prop where
  /-- Every challenge execution makes at most `qG` queries to `G`. -/
  boundG : ∀ ch,
    OracleComp.IsCostBounded
      (fun (q : MLKEMROQuery M Hk Z CT) => match q with | .G _ => 1 | _ => 0) (A ch) qG
  /-- Every challenge execution makes at most `qJ` queries to `J`. -/
  boundJ : ∀ ch,
    OracleComp.IsCostBounded
      (fun (q : MLKEMROQuery M Hk Z CT) => match q with | .J _ => 1 | _ => 0) (A ch) qJ

/-- Coin-uniform query bounds `(qG, qJ)` for a randomized adversary. -/
@[expose] def MLKEMRandomizedROAdversary.QueryBounds
    (A : MLKEMRandomizedROAdversary PK M R Hk Z CT K) (qG qJ : ℕ) : Prop :=
  ∀ ω, MLKEMROQueryBounds (A.run ω) qG qJ

/-- Monadic implicit-rejection decapsulation program making oracle calls to `(G, J)`. -/
@[expose] def mlkemDecapsM [DecidableEq CT]
    (pke : ExplicitCoinPKE PK SK M R CT) (dk : MLKEMTransform.DecapsKey PK SK Hk Z) (c : CT) :
    OracleComp (MLKEMROSpec M R Hk Z CT K) (Option K) :=
  match pke.dec dk.sk c with
  | none => some <$> OracleComp.query (spec := MLKEMROSpec M R Hk Z CT K) (.inr (dk.seed, c))
  | some m' => do
    let derived ← OracleComp.query (spec := MLKEMROSpec M R Hk Z CT K) (.inl (m', dk.pkHash))
    if pke.encDet dk.pk m' derived.2 = c then return some derived.1
    else some <$> OracleComp.query (spec := MLKEMROSpec M R Hk Z CT K) (.inr (dk.seed, c))

/-- Stateful lazy random-oracle and challenge-punctured decapsulation handler for
`mlkemRoIndCcaGame`. -/
@[expose] def mlkemRoHandler [DecidableEq M] [DecidableEq Hk] [DecidableEq Z] [DecidableEq CT]
    (pke : ExplicitCoinPKE PK SK M R CT) (sampleKey : ProbComp K)
    (dk : MLKEMTransform.DecapsKey PK SK Hk Z) (cStar : CT) (q : MLKEMROQuery M Hk Z CT) :
    StateT (MLKEMROCache M R Hk Z CT K) ProbComp (MLKEMROResp R K q) :=
  let gOracle : M × Hk → StateT (MLKEMROCache M R Hk Z CT K) ProbComp (K × R) := fun x st => do
    let (kr, g') ← (Cslib.memoize (fun _ =>
      Prod.mk <$> sampleKey <*> pke.sampleCoins) x).run st.gCache
    return (kr, { st with gCache := g' })
  let jOracle : Z × CT → StateT (MLKEMROCache M R Hk Z CT K) ProbComp K := fun x st => do
    let (k, j') ← (Cslib.memoize (fun _ => sampleKey) x).run st.jCache
    return (k, { st with jCache := j' })
  match q with
  | .G x => gOracle x
  | .J x => jOracle x
  | .decaps c =>
    if c = cStar then pure none
    else OracleComp.interpret (OracleComp.sumHandler gOracle jOracle) (mlkemDecapsM pke dk c)

/-- Lazy executable single-challenge classical-ROM IND-CCA2 game for `MLKEMTransform`: calls
`MLKEMTransform.keyGenWith`, programs `(K*, r*) = G(m*, H(pk))`, and answers decapsulation via
`mlkemDecapsM` with challenge puncturing at `cStar`. -/
@[expose] def mlkemRoIndCcaGame [DecidableEq M] [DecidableEq Hk] [DecidableEq Z] [DecidableEq CT]
    (pke : ExplicitCoinPKE PK SK M R CT) (sampleMsg : ProbComp M) (sampleSeed : ProbComp Z)
    (sampleKey : ProbComp K) (H : PK → Hk) (A : MLKEMROAdversary PK M R Hk Z CT K) (b : Bool) :
    ProbComp Bool := do
  let (pk, dk) ← MLKEMTransform.keyGenWith pke sampleSeed H
  let mStar ← sampleMsg
  let rStar ← pke.sampleCoins
  let kReal ← sampleKey
  let kRand ← sampleKey
  let cStar := pke.encDet pk mStar rStar
  let st₀ : MLKEMROCache M R Hk Z CT K :=
    { gCache := [((mStar, H pk), (kReal, rStar))], jCache := [] }
  let (guess, _) ←
    (OracleComp.interpret (mlkemRoHandler pke sampleKey dk cStar) (A ⟨pk, cStar,
      if b then kRand else kReal⟩)).run st₀
  return guess

/-- Two-world classical-ROM IND-CCA2 distinguishing advantage (`Experiment.advantage`, twice the
hidden-bit advantage `|Pr[b' = b] - 1/2|`) for `MLKEMTransform`. -/
@[expose] noncomputable def mlkemIndCcaRomAdvantage
    [DecidableEq M] [DecidableEq Hk] [DecidableEq Z] [DecidableEq CT]
    (pke : ExplicitCoinPKE PK SK M R CT) (sampleMsg : ProbComp M) (sampleSeed : ProbComp Z)
    (sampleKey : ProbComp K) (H : PK → Hk) (A : MLKEMRandomizedROAdversary PK M R Hk Z CT K) :
    ℝ≥0 :=
  Experiment.advantage
    (A.play (mlkemRoIndCcaGame pke sampleMsg sampleSeed sampleKey H) false)
    (A.play (mlkemRoIndCcaGame pke sampleMsg sampleSeed sampleKey H) true)

/-! #### Eager/lazy equivalence for `mlkemRoIndCcaGame` -/

private noncomputable def mlkemGTable [Fintype M] [Fintype Hk] [Finite R] [Finite K]
    (pke : ExplicitCoinPKE PK SK M R CT) (sampleKey : ProbComp K) :
    PMF (M × Hk → K × R) :=
  pi fun _ => ProbComp.eval (Prod.mk <$> sampleKey <*> pke.sampleCoins)

private noncomputable def mlkemJTable [Fintype Z] [Fintype CT] [Finite K]
    (sampleKey : ProbComp K) : PMF (Z × CT → K) :=
  pi fun _ => ProbComp.eval sampleKey

private def mlkemHashG [DecidableEq M] [DecidableEq Hk]
    (sampleKey : ProbComp K) (sampleCoins : ProbComp R) (x : M × Hk) :
    StateT (MLKEMROCache M R Hk Z CT K) ProbComp (K × R) :=
  RandomOracle.zoomStateT MLKEMROCache.gCache (fun st c => { st with gCache := c })
    (memoize (fun _ => Prod.mk <$> sampleKey <*> sampleCoins) x)

private def mlkemHashJ [DecidableEq Z] [DecidableEq CT]
    (sampleKey : ProbComp K) (x : Z × CT) :
    StateT (MLKEMROCache M R Hk Z CT K) ProbComp K :=
  RandomOracle.zoomStateT MLKEMROCache.jCache (fun st c => { st with jCache := c })
    (memoize (fun _ => sampleKey) x)

private noncomputable def mlkemEagerHandler [DecidableEq CT]
    (pke : ExplicitCoinPKE PK SK M R CT) (G : M × Hk → K × R) (J : Z × CT → K)
    (dk : MLKEMTransform.DecapsKey PK SK Hk Z) (cStar : CT) (q : MLKEMROQuery M Hk Z CT) :
    PMF (MLKEMROResp R K q) :=
  MLKEMROQuery.dispatch (PMF.pure ∘ G) (PMF.pure ∘ J)
    (fun c => PMF.pure (some (MLKEMTransform.decapsWith pke G J dk c))) cStar q

private noncomputable def mlkemEagerIndCcaGame
    [Fintype M] [Fintype Hk] [Fintype Z] [Fintype CT] [Finite R] [Finite K] [DecidableEq CT]
    (pke : ExplicitCoinPKE PK SK M R CT) (sampleMsg : ProbComp M) (sampleSeed : ProbComp Z)
    (sampleKey : ProbComp K) (H : PK → Hk) (A : MLKEMROAdversary PK M R Hk Z CT K) (b : Bool) :
    Game := do
  let (pk, dk) ← ProbComp.eval (MLKEMTransform.keyGenWith pke sampleSeed H)
  let G ← mlkemGTable pke sampleKey
  let J ← mlkemJTable sampleKey
  let (cStar, kReal) ← ProbComp.eval (MLKEMTransform.encapsWith pke sampleMsg G H pk)
  let kRand ← ProbComp.eval sampleKey
  OracleComp.interpret (mlkemEagerHandler pke G J dk cStar)
    (A ⟨pk, cStar, if b then kRand else kReal⟩)

private theorem interpret_mlkemDecapsM [DecidableEq CT]
    {n : Type → Type} [Monad n] [LawfulMonad n]
    (oracle : (q : (M × Hk) ⊕ (Z × CT)) → n (MLKEMROSpec M R Hk Z CT K q))
    (pke : ExplicitCoinPKE PK SK M R CT) (dk : MLKEMTransform.DecapsKey PK SK Hk Z) (c : CT) :
    OracleComp.interpret oracle (mlkemDecapsM pke dk c) =
      (match pke.dec dk.sk c with
      | none => some <$> oracle (.inr (dk.seed, c))
      | some m' => do
        let derived ← oracle (.inl (m', dk.pkHash))
        if pke.encDet dk.pk m' derived.2 = c then return some derived.1
        else some <$> oracle (.inr (dk.seed, c))) := by
  unfold mlkemDecapsM
  cases pke.dec dk.sk c
  · simp
  · simp only [OracleComp.interpret_bind, OracleComp.interpret_query]
    exact congrArg _ (funext fun _ => by split_ifs <;> simp)

private theorem mlkemDecapsM_eager_eq [DecidableEq CT]
    (pke : ExplicitCoinPKE PK SK M R CT) (G : M × Hk → K × R) (J : Z × CT → K)
    (dk : MLKEMTransform.DecapsKey PK SK Hk Z) (c : CT) :
    OracleComp.interpret (OracleComp.sumHandler (fun x => PMF.pure (G x))
        (fun x => PMF.pure (J x))) (mlkemDecapsM pke dk c) =
      _root_.PMF.pure (some (MLKEMTransform.decapsWith pke G J dk c)) := by
  rw [interpret_mlkemDecapsM]
  simp only [MLKEMTransform.decapsWith, decT_eq, encT, monad_pure_eq_pure, monad_bind_eq_bind]
  cases hdec : pke.dec dk.sk c with
  | none => simp [Functor.map]
  | some m' =>
    simp only [_root_.PMF.pure_bind]
    split_ifs with henc <;> simp [Functor.map, henc]

private abbrev mlkemRoTables [DecidableEq M] [DecidableEq Hk] [DecidableEq Z] [DecidableEq CT]
    (st : MLKEMROCache M R Hk Z CT K) :
    RandomOracle.Cache (MLKEMROSpec M R Hk Z CT K) :=
  RandomOracle.Cache.sum (RandomOracle.ofList st.gCache) (RandomOracle.ofList st.jCache)

private theorem eval_mlkemHash_map_tables
    [DecidableEq M] [DecidableEq Hk] [DecidableEq Z] [DecidableEq CT]
    (sampleKey : ProbComp K) (sampleCoins : ProbComp R)
    (q : (M × Hk) ⊕ (Z × CT)) (st : MLKEMROCache M R Hk Z CT K) :
    (ProbComp.eval (OracleComp.sumHandler (mlkemHashG sampleKey sampleCoins)
        (mlkemHashJ sampleKey) q st)).map (fun z => (z.1, mlkemRoTables z.2)) =
      RandomOracle.answer (OracleComp.sumHandler
        (fun _ => ProbComp.eval (Prod.mk <$> sampleKey <*> sampleCoins))
        (fun _ => ProbComp.eval sampleKey)) q (mlkemRoTables st) := by
  rcases q with x | x
  · rw [mlkemRoTables, RandomOracle.answer_sum_inl]
    exact RandomOracle.eval_zoom_memoize_map MLKEMROCache.gCache
      (fun st c => { st with gCache := c }) (Prod.mk <$> sampleKey <*> sampleCoins) x st
      (fun kr => kr) mlkemRoTables
      (fun c => RandomOracle.Cache.sum c (RandomOracle.ofList st.jCache)) (fun _ => rfl)
  · rw [mlkemRoTables, RandomOracle.answer_sum_inr]
    exact RandomOracle.eval_zoom_memoize_map MLKEMROCache.jCache
      (fun st c => { st with jCache := c }) sampleKey x st (fun k => k) mlkemRoTables
      (fun c => RandomOracle.Cache.sum (RandomOracle.ofList st.gCache) c) (fun _ => rfl)

private theorem eval_mlkemRoHandler_run_eq
    [Fintype M] [Fintype Hk] [Fintype Z] [Fintype CT] [Finite R] [Finite K]
    [DecidableEq M] [DecidableEq Hk] [DecidableEq Z] [DecidableEq CT]
    (pke : ExplicitCoinPKE PK SK M R CT) (sampleKey : ProbComp K) (H : PK → Hk)
    (A : MLKEMROAdversary PK M R Hk Z CT K) (b : Bool)
    (dk : MLKEMTransform.DecapsKey PK SK Hk Z) (cStar : CT)
    (mStar : M) (rStar : R) (kReal kRand : K) :
    (ProbComp.eval ((OracleComp.interpret (mlkemRoHandler pke sampleKey dk cStar)
      (A ⟨dk.pk, cStar, if b then kRand else kReal⟩)).run
      { gCache := [((mStar, H dk.pk), (kReal, rStar))], jCache := [] })).map Prod.fst =
    (pi (Function.update
      (fun _ : M × Hk => ProbComp.eval (Prod.mk <$> sampleKey <*> pke.sampleCoins))
      (mStar, H dk.pk) (_root_.PMF.pure (kReal, rStar)))).bind fun G =>
      (pi (fun _ : Z × CT => ProbComp.eval sampleKey)).bind fun J =>
        OracleComp.interpret (mlkemEagerHandler pke G J dk cStar)
          (A ⟨dk.pk, cStar, if b then kRand else kReal⟩) := by
  let dG : M × Hk → PMF (K × R) :=
    fun _ => ProbComp.eval (Prod.mk <$> sampleKey <*> pke.sampleCoins)
  let dJ : Z × CT → PMF K := fun _ => ProbComp.eval sampleKey
  let prog : (q : MLKEMROQuery M Hk Z CT) → OracleComp (MLKEMROSpec M R Hk Z CT K)
      (MLKEMROResp R K q)
    | .G x => OracleComp.query (spec := MLKEMROSpec M R Hk Z CT K) (.inl x)
    | .J x => OracleComp.query (spec := MLKEMROSpec M R Hk Z CT K) (.inr x)
    | .decaps c => if c = cStar then pure none else mlkemDecapsM pke dk c
  -- Factor `mlkemRoHandler` through `prog` and the sum of the two lazy `(G, J)` cache handlers.
  have hcomp : OracleComp.interpret (mlkemRoHandler pke sampleKey dk cStar)
        (A ⟨dk.pk, cStar, if b then kRand else kReal⟩) =
      OracleComp.interpret
        (OracleComp.sumHandler (mlkemHashG sampleKey pke.sampleCoins) (mlkemHashJ sampleKey))
        (OracleComp.interpret prog (A ⟨dk.pk, cStar, if b then kRand else kReal⟩)) := by
    conv_rhs => rw [OracleComp.interpret_interpret]
    congr 1
    funext q
    cases q with
    | G x | J x => exact (OracleComp.interpret_query _ _).symm
    | decaps c =>
      by_cases hc : c = cStar
      · simp [mlkemRoHandler, prog, hc]
      · simp only [mlkemRoHandler, prog, hc, ↓reduceIte]
        rfl
  -- Switch from lazy memoization to completion of the initial `(G, J)` cache tables.
  rw [hcomp, RandomOracle.eval_run_interpret_eq_complete_bind _ _ mlkemRoTables
      (eval_mlkemHash_map_tables sampleKey pke.sampleCoins),
    ← RandomOracle.complete_ofList_singleton (distribution := dG) (mStar, H dk.pk) (kReal, rStar),
    ← RandomOracle.complete_empty (distribution := dJ), ← RandomOracle.ofList_nil,
    ← RandomOracle.bind_complete_sum]
  congr 1 with t : 1
  -- Match the completed table lookup with `mlkemEagerHandler` on each query constructor.
  have hsplit : (fun q => _root_.PMF.pure (t q)) = OracleComp.sumHandler
      (fun x => _root_.PMF.pure (t (.inl x))) (fun x => _root_.PMF.pure (t (.inr x))) := by
    funext q
    cases q <;> rfl
  rw [hsplit]
  conv_lhs => rw [OracleComp.interpret_interpret]
  congr 1
  funext q
  cases q with
  | G x | J x => exact OracleComp.interpret_query _ _
  | decaps c =>
    by_cases hc : c = cStar
    · simp [prog, hc, mlkemEagerHandler, MLKEMROQuery.dispatch]
    · simp only [prog, hc, ↓reduceIte, mlkemEagerHandler, MLKEMROQuery.dispatch]
      exact mlkemDecapsM_eager_eq pke _ _ dk c

private theorem eval_mlkemRoIndCcaGame_eq_eager
    [Fintype M] [Fintype Hk] [Fintype Z] [Fintype CT] [Finite R] [Finite K]
    [DecidableEq M] [DecidableEq Hk] [DecidableEq Z] [DecidableEq CT]
    (pke : ExplicitCoinPKE PK SK M R CT) (sampleMsg : ProbComp M) (sampleSeed : ProbComp Z)
    (sampleKey : ProbComp K) (H : PK → Hk) (A : MLKEMROAdversary PK M R Hk Z CT K) (b : Bool) :
    ProbComp.eval (mlkemRoIndCcaGame pke sampleMsg sampleSeed sampleKey H A b) =
      mlkemEagerIndCcaGame pke sampleMsg sampleSeed sampleKey H A b := by
  let dG : M × Hk → PMF (K × R) :=
    fun _ => ProbComp.eval (Prod.mk <$> sampleKey <*> pke.sampleCoins)
  let dJ : Z × CT → PMF K := fun _ => ProbComp.eval sampleKey
  dsimp only [mlkemRoIndCcaGame, mlkemEagerIndCcaGame, MLKEMTransform.keyGenWith,
    MLKEMTransform.encapsWith]
  simp only [pmf_norm]
  peel_binds ks z
  pmf_hoist (ProbComp.eval sampleMsg)
  peel_binds mStar
  have hprod : ProbComp.eval (Prod.mk <$> sampleKey <*> pke.sampleCoins) =
      (ProbComp.eval sampleKey).bind fun k => (ProbComp.eval pke.sampleCoins).map (k, ·) := by
    simp [Seq.seq, ProbComp.eval_bind, ProbComp.eval_map, _root_.PMF.map]
  -- Replace the lazy game execution with the programmed-point eager completion.
  have hstep (rStar : R) (kReal kRand : K) :=
    eval_mlkemRoHandler_run_eq pke sampleKey H A b ⟨ks.2, ks.1, H ks.1, z⟩
      (pke.encDet ks.1 mStar rStar) mStar rStar kReal kRand
  simp only [_root_.PMF.map, Function.comp_def] at hstep
  simp only [hstep]
  dsimp only [mlkemGTable, mlkemJTable]
  -- Fold the programmed `(mStar, H pk)` entry back into the full product table `pi dG`.
  rw [← bind_pi_update dG (mStar, H ks.1) fun kr G =>
    (pi dJ).bind fun J => (ProbComp.eval sampleKey).bind fun kRand =>
      OracleComp.interpret (mlkemEagerHandler pke G J ⟨ks.2, ks.1, H ks.1, z⟩
        (pke.encDet ks.1 mStar kr.2))
        (A ⟨ks.1, pke.encDet ks.1 mStar kr.2, if b then kRand else kr.1⟩)]
  conv_rhs =>
    enter [1]
    dsimp only [dG]
    rw [hprod]
  conv_rhs =>
    rw [_root_.PMF.bind_bind]
    simp only [_root_.PMF.bind_map, Function.comp_def]
    rw [_root_.PMF.bind_comm]
  peel_binds rStar kReal
  pmf_hoist (pi (Function.update dG (mStar, H ks.1) (_root_.PMF.pure (kReal, rStar))))
  peel_binds G
  pmf_hoist (pi dJ)

/-! #### Hop 1: Decoupling `J(dk.seed, c)` to an independent fallback table `Jfb : CT → K` -/

private noncomputable def mlkemEagerFbHandler [DecidableEq CT]
    (pke : ExplicitCoinPKE PK SK M R CT) (G : M × Hk → K × R) (J : Z × CT → K) (Jfb : CT → K)
    (pk : PK) (sk : SK) (h : Hk) (cStar : CT) (q : MLKEMROQuery M Hk Z CT) :
    PMF (MLKEMROResp R K q) :=
  MLKEMROQuery.dispatch (PMF.pure ∘ G) (PMF.pure ∘ J)
    (fun c => PMF.pure (some (match decT pke (fun m => (G (m, h)).2) pk sk c with
      | some m' => (G (m', h)).1
      | none => Jfb c)))
    cStar q

private noncomputable def mlkemEagerFbGame
    [Fintype M] [Fintype Hk] [Fintype Z] [Fintype CT] [Finite R] [Finite K] [DecidableEq CT]
    (pke : ExplicitCoinPKE PK SK M R CT) (sampleMsg : ProbComp M) (sampleKey : ProbComp K)
    (H : PK → Hk) (A : MLKEMROAdversary PK M R Hk Z CT K) (b : Bool) : Game := do
  let (pk, sk) ← ProbComp.eval pke.keyGen
  let G ← mlkemGTable pke sampleKey
  let J ← mlkemJTable sampleKey
  let Jfb ← pi fun _ : CT => ProbComp.eval sampleKey
  let mStar ← ProbComp.eval sampleMsg
  let cStar := pke.encDet pk mStar (G (mStar, H pk)).2
  let kReal := (G (mStar, H pk)).1
  let kRand ← ProbComp.eval sampleKey
  OracleComp.interpret (mlkemEagerFbHandler pke G J Jfb pk sk (H pk) cStar)
    (A ⟨pk, cStar, if b then kRand else kReal⟩)

private def mlkemLogZ : MLKEMROQuery M Hk Z CT → List Z → List Z
  | .J x, l => x.1 :: l
  | .G _, l => l
  | .decaps _, l => l

private noncomputable def mlkemElig [DecidableEq CT]
    (pke : ExplicitCoinPKE PK SK M R CT) (H : PK → Hk) (pk : PK) (sk : SK)
    (G : M × Hk → K × R) (m : M) (ct : CT) : Bool :=
  haveI := Classical.decEq (Option M)
  decide (ct ≠ pke.encDet pk m (G (m, H pk)).2 ∧
    decT pke (fun m => (G (m, H pk)).2) pk sk ct = none)

private def mlkemFbTable [DecidableEq Z] (elig : CT → Bool) (z : Z)
    (J : Z × CT → K) (Jfb : CT → K) : Z × CT → K :=
  fun x => if x.1 = z ∧ elig x.2 then Jfb x.2 else J x

open Classical in
private theorem mlkem_identUntilBad_log [DecidableEq CT]
    (pke : ExplicitCoinPKE PK SK M R CT) (H : PK → Hk)
    (pk : PK) (sk : SK) (z : Z) (G : M × Hk → K × R) (J : Z × CT → K) (Jfb : CT → K)
    (m : M) :
    OracleComp.IdenticalUntilBad
      (fun q st =>
        (mlkemEagerHandler pke G (mlkemFbTable (mlkemElig pke H pk sk G m) z J Jfb)
          ⟨sk, pk, H pk, z⟩ (pke.encDet pk m (G (m, H pk)).2) q).map (·, mlkemLogZ q st))
      (fun q st =>
        (mlkemEagerFbHandler pke G J Jfb pk sk (H pk)
          (pke.encDet pk m (G (m, H pk)).2) q).map (·, mlkemLogZ q st))
      (fun st => z ∈ st) := by
  set c := pke.encDet pk m (G (m, H pk)).2
  set J' := mlkemFbTable (mlkemElig pke H pk sk G m) z J Jfb
  refine ⟨?_, ?_, ?_⟩
  · intro q st _ a st' hst'
    by_cases hbad : ∃ x, q = .J x ∧ x.1 = z
    · -- A `J` query with seed `z` always sets the bad event `z ∈ st'`.
      obtain ⟨x, rfl, hx⟩ := hbad
      have hz (μ : PMF K) :
          (μ.map (·, mlkemLogZ (MLKEMROQuery.J (M := M) (Hk := Hk) x) st)) (a, st') = 0 :=
        (_root_.PMF.apply_eq_zero_iff _ _).mpr fun hmem =>
          hst' (Eq.mpr (congrArg (z ∈ ·) (snd_eq_of_mem_support_map_pair hmem))
            (by simp [mlkemLogZ, hx]))
      exact (hz _).trans (hz _).symm
    · -- For every query not querying `J(z, ·)`, both handlers agree identically.
      have heqH : mlkemEagerHandler pke G J' ⟨sk, pk, H pk, z⟩ c q =
          mlkemEagerFbHandler pke G J Jfb pk sk (H pk) c q := by
        cases q with
        | G _ => rfl
        | J x =>
          have hne : x.1 ≠ z := fun h => hbad ⟨x, rfl, h⟩
          simp [mlkemEagerHandler, mlkemEagerFbHandler, MLKEMROQuery.dispatch, J', mlkemFbTable,
            hne]
        | decaps ct =>
          simp only [mlkemEagerHandler, mlkemEagerFbHandler, MLKEMROQuery.dispatch,
            MLKEMTransform.decapsWith]
          by_cases hct : ct = c
          · simp [hct]
          · cases hdec : decT pke (fun m => (G (m, H pk)).2) pk sk ct <;>
              simp [hct, hdec, J', mlkemFbTable, mlkemElig, c]
      rw [heqH]
  all_goals
    intro q st hst ⟨_, st'⟩ hx
    rw [snd_eq_of_mem_support_map_pair hx]
    cases q <;> simp [mlkemLogZ, hst]

private noncomputable def mlkemExpect
    [Fintype M] [Fintype Hk] [Fintype Z] [Fintype CT] [Finite R] [Finite K]
    (pke : ExplicitCoinPKE PK SK M R CT) (sampleMsg : ProbComp M) (sampleSeed : ProbComp Z)
    (sampleKey : ProbComp K)
    (F : PK → SK → Z → (M × Hk → K × R) → (Z × CT → K) → (CT → K) → M → K → PMF Bool) :
    PMF Bool :=
  (ProbComp.eval pke.keyGen).bind fun ks =>
  (ProbComp.eval sampleSeed).bind fun z =>
  (mlkemGTable pke sampleKey).bind fun G =>
  (mlkemJTable sampleKey).bind fun J =>
  (pi fun _ : CT => ProbComp.eval sampleKey).bind fun Jfb =>
  (ProbComp.eval sampleMsg).bind fun m =>
  (ProbComp.eval sampleKey).bind fun kRand => F ks.1 ks.2 z G J Jfb m kRand

private theorem closeTo_mlkemExpect
    [Fintype M] [Fintype Hk] [Fintype Z] [Fintype CT] [Finite R] [Finite K]
    (pke : ExplicitCoinPKE PK SK M R CT) (sampleMsg : ProbComp M) (sampleSeed : ProbComp Z)
    (sampleKey : ProbComp K)
    (F₁ F₂ F₃ : PK → SK → Z → (M × Hk → K × R) → (Z × CT → K) → (CT → K) → M → K → PMF Bool)
    (h : ∀ pk sk z G J Jfb m kRand,
      CloseTo (F₁ pk sk z G J Jfb m kRand) (F₂ pk sk z G J Jfb m kRand)
        (F₃ pk sk z G J Jfb m kRand true)) :
    CloseTo (mlkemExpect pke sampleMsg sampleSeed sampleKey F₁)
      (mlkemExpect pke sampleMsg sampleSeed sampleKey F₂)
      (mlkemExpect pke sampleMsg sampleSeed sampleKey F₃ true) := by
  simp only [mlkemExpect]
  iterate 7
    rw [_root_.PMF.bind_apply]
    refine CloseTo.bind_right_tsum _ fun _ _ => ?_
  exact h _ _ _ _ _ _ _ _

private theorem mlkemExpect_hitSeed_le
    [Fintype M] [Fintype Hk] [Fintype Z] [Fintype CT] [Finite R] [Finite K]
    [DecidableEq Z] [DecidableEq CT]
    (pke : ExplicitCoinPKE PK SK M R CT) (sampleMsg : ProbComp M) (sampleSeed : ProbComp Z)
    (sampleKey : ProbComp K) (H : PK → Hk) (A : MLKEMROAdversary PK M R Hk Z CT K)
    {qG qJ : ℕ} (hq : MLKEMROQueryBounds A qG qJ) {pSeed : ℝ≥0}
    (hp : ∀ z, ProbComp.eval sampleSeed z ≤ pSeed) (b : Bool) :
    mlkemExpect pke sampleMsg sampleSeed sampleKey (fun pk sk z G J Jfb m kRand =>
      ((OracleComp.interpret (m := StateT (List Z) PMF)
        (fun q st => (mlkemEagerFbHandler pke G J Jfb pk sk (H pk)
          (pke.encDet pk m (G (m, H pk)).2) q).map (·, mlkemLogZ q st))
        (A ⟨pk, pke.encDet pk m (G (m, H pk)).2, if b then kRand else (G (m, H pk)).1⟩)).run
        []).map fun x => decide (z ∈ x.2)) true ≤ qJ * pSeed := by
  refine bind_apply_le_on_support _ fun _ _ => ?_
  iterate 5
    rw [_root_.PMF.bind_comm (ProbComp.eval sampleSeed)]
    refine bind_apply_le_on_support _ fun _ _ => ?_
  dsimp only [_root_.PMF.map]
  rw [_root_.PMF.bind_comm (ProbComp.eval sampleSeed)]
  refine bind_apply_le_on_support _ fun x hx => ?_
  have hlen : x.2.length ≤ qJ := by
    simpa using (hq.boundJ _).measure_le _ List.length (fun q st _ st' hmem => by
      have hst' : st' = mlkemLogZ q st := snd_eq_of_mem_support_map_pair hmem
      cases q <;> simp [hst', mlkemLogZ]) hx
  have hμ : ∀ z, ((ProbComp.eval sampleSeed).map id) z ≤ pSeed := fun z => by
    simpa only [_root_.PMF.map_id] using hp z
  calc ((ProbComp.eval sampleSeed).map fun z => decide (z ∈ x.2)) true
      ≤ (ProbComp.eval sampleSeed).toOuterMeasure {a | ∃ e ∈ x.2.map (·, ()), e.1 = id a} :=
        map_apply_le_toOuterMeasure _ _ _ fun a _ ha => by simpa using ha
    _ ≤ (x.2.map (·, ())).length * pSeed := RandomOracle.toOuterMeasure_exists_mem_fst_eq_le hμ _
    _ ≤ qJ * pSeed := by
        rw [List.length_map]
        gcongr

private theorem mlkem_advantage_eagerIndCcaGame_eagerFbGame_le
    [Fintype M] [Fintype Hk] [Fintype Z] [Fintype CT] [Finite R] [Finite K]
    [DecidableEq CT]
    (pke : ExplicitCoinPKE PK SK M R CT) (sampleMsg : ProbComp M) (sampleSeed : ProbComp Z)
    (sampleKey : ProbComp K) (H : PK → Hk) (A : MLKEMROAdversary PK M R Hk Z CT K)
    {qG qJ : ℕ} (hq : MLKEMROQueryBounds A qG qJ) {pSeed : ℝ≥0}
    (hp : ∀ z, ProbComp.eval sampleSeed z ≤ pSeed) (b : Bool) :
    (Game.advantage (mlkemEagerIndCcaGame pke sampleMsg sampleSeed sampleKey H A b)
        (mlkemEagerFbGame pke sampleMsg sampleKey H A b) : ℝ) ≤ qJ * (pSeed : ℝ) := by
  classical
  -- Express both games as expectations over the shared `(pk, sk, z, G, J, Jfb, m, kRand)` draws.
  have heqFb : mlkemEagerFbGame pke sampleMsg sampleKey H A b =
      mlkemExpect pke sampleMsg sampleSeed sampleKey (fun pk sk _ G J Jfb m kRand =>
        let c := pke.encDet pk m (G (m, H pk)).2
        OracleComp.interpret (mlkemEagerFbHandler pke G J Jfb pk sk (H pk) c)
          (A ⟨pk, c, if b then kRand else (G (m, H pk)).1⟩)) := by
    simp only [mlkemEagerFbGame, mlkemExpect]
    peel_binds ks
    exact (_root_.PMF.bind_const (ProbComp.eval sampleSeed) _).symm
  have heqReal : mlkemEagerIndCcaGame pke sampleMsg sampleSeed sampleKey H A b =
      mlkemExpect pke sampleMsg sampleSeed sampleKey (fun pk sk z G J Jfb m kRand =>
        let c := pke.encDet pk m (G (m, H pk)).2
        OracleComp.interpret
          (mlkemEagerHandler pke G (mlkemFbTable (mlkemElig pke H pk sk G m) z J Jfb)
            ⟨sk, pk, H pk, z⟩ c)
          (A ⟨pk, c, if b then kRand else (G (m, H pk)).1⟩)) := by
    dsimp only [mlkemEagerIndCcaGame, mlkemExpect, MLKEMTransform.keyGenWith,
      MLKEMTransform.encapsWith, mlkemGTable, mlkemJTable]
    simp only [pmf_norm]
    peel_binds ks z G
    pmf_hoist (ProbComp.eval sampleMsg)
    peel_binds m
    conv_lhs =>
      rw [pi_eq_bind_map_resample_injOn (ProbComp.eval sampleKey)
        (fun x : Z × CT => x.1 = z ∧ mlkemElig pke H ks.1 ks.2 G m x.2) Prod.snd
        (fun ⟨_, _⟩ h₁ ⟨_, _⟩ h₂ hc => by simp_all), _root_.PMF.bind_bind]
    peel_binds J
    rw [_root_.PMF.bind_map]
    peel_binds Jfb
    rfl
  -- Apply the identical-until-bad bound pointwise and average against `mlkemExpect_hitSeed_le`.
  rw [heqReal, heqFb]
  have hclose := Game.closeTo_iff_coe_advantage_le.mp <|
    (closeTo_mlkemExpect pke sampleMsg sampleSeed sampleKey _ _ _
      fun pk sk z G J Jfb m kRand => by
        set c := pke.encDet pk m (G (m, H pk)).2
        set prog := A ⟨pk, c, if b then kRand else (G (m, H pk)).1⟩
        have h := mlkem_identUntilBad_log pke H pk sk z G J Jfb m
        have hc := (h.closeTo_run prog []).map Prod.fst
        rw [OracleComp.map_fst_run_interpret_log, OracleComp.map_fst_run_interpret_log,
          h.bad_eq] at hc
        exact hc.mono (le_of_eq (map_decide_apply_true _ _).symm)).mono
      (mlkemExpect_hitSeed_le pke sampleMsg sampleSeed sampleKey H A hq hp b)
  ennreal_to_real at hclose
  exact hclose

/-! #### Hop 2: Exact reduction from `mlkemEagerFbGame` to `FO-notbot`'s `eagerFbGame` -/

/-- Typed oracle handler mapping `MLKEMROQuery` calls into `FO-notbot` `ROQuery` calls. -/
@[expose] def mlkemToFoHandler [DecidableEq Hk]
    (encDet : PK → M → R → CT) (H : PK → Hk) (gAux : M × Hk → K × R) (jTbl : Z × CT → K)
    (pk : PK) : (q : MLKEMROQuery M Hk Z CT) →
    OracleComp (ROResp (M := M) (CT := CT) R K) (MLKEMROResp R K q)
  | .G (m, h) =>
    if h = H pk then do
      let r ← OracleComp.query (ROQuery.G m)
      let k ← OracleComp.query (ROQuery.H (false, m, encDet pk m r))
      return (k, r)
    else pure (gAux (m, h))
  | .J x => pure (jTbl x)
  | .decaps c => OracleComp.query (ROQuery.decaps c)

/-- Typed noncomputable reduction adversary simulating `MLKEMROAdversary` against `FO-notbot` by
pre-sampling full auxiliary `(M × Hk)` and `(Z × CT)` tables in `Coins`. -/
@[expose] noncomputable def mlkemToFoAdversary
    [Fintype M] [Fintype Hk] [Fintype Z] [Fintype CT] [DecidableEq Hk]
    (encDet : PK → M → R → CT) (sampleCoins : ProbComp R) (sampleKey : ProbComp K)
    (H : PK → Hk) (A : MLKEMRandomizedROAdversary PK M R Hk Z CT K) :
    RandomizedROAdversary PK M R CT K where
  Coins := (Fin (Fintype.card (M × Hk)) → K × R) × (Fin (Fintype.card (Z × CT)) → K) × A.Coins
  coins := do
    let gAux ← OracleComp.replicateFin (Fintype.card (M × Hk))
      (Prod.mk <$> sampleKey <*> sampleCoins)
    let jTbl ← OracleComp.replicateFin (Fintype.card (Z × CT)) sampleKey
    let ω ← A.coins
    return (gAux, jTbl, ω)
  run := fun (gAux, jTbl, ω) ch =>
    OracleComp.interpret
      (mlkemToFoHandler encDet H (fun x => gAux (Fintype.equivFin (M × Hk) x))
        (fun x => jTbl (Fintype.equivFin (Z × CT) x)) ch.pk)
      (A.run ω ch)

private theorem mlkemToFoAdversary_queryBounds
    [Fintype M] [Fintype Hk] [Fintype Z] [Fintype CT] [DecidableEq Hk]
    (encDet : PK → M → R → CT) (sampleCoins : ProbComp R) (sampleKey : ProbComp K)
    (H : PK → Hk) (A : MLKEMRandomizedROAdversary PK M R Hk Z CT K) {qG qJ : ℕ}
    (hq : A.QueryBounds qG qJ) :
    (mlkemToFoAdversary encDet sampleCoins sampleKey H A).QueryBounds qG qG := by
  intro ⟨gAux, jTbl, ω⟩ ch
  have hq_cost (cost : ROQuery M CT → ℕ)
      (hstep : ∀ m, OracleComp.IsCostBounded cost (do
        let r ← OracleComp.query (spec := ROResp (M := M) (CT := CT) R K) (ROQuery.G m)
        let k ← OracleComp.query (spec := ROResp (M := M) (CT := CT) R K)
          (ROQuery.H (false, m, encDet ch.pk m r))
        return (k, r)) 1)
      (hdec : ∀ c, cost (ROQuery.decaps c) = 0) :
      OracleComp.IsCostBounded cost (OracleComp.interpret
        (mlkemToFoHandler encDet H (fun x => gAux (Fintype.equivFin (M × Hk) x))
          (fun x => jTbl (Fintype.equivFin (Z × CT) x)) ch.pk) (A.run ω ch)) qG := by
    refine OracleComp.IsCostBounded.interpret (fun q => ?_) ((hq ω).boundG ch)
    cases q with
    | G x =>
      rcases x with ⟨m, h⟩
      dsimp only [mlkemToFoHandler]
      split_ifs
      · exact hstep m
      · exact OracleComp.IsCostBounded.pure _ _
    | J _ => exact OracleComp.IsCostBounded.pure _ _
    | decaps c => exact (OracleComp.IsCostBounded.query (ROQuery.decaps c)).mono (by simp [hdec c])
  refine ⟨hq_cost _ (fun m => ?_) (fun _ => rfl), hq_cost _ (fun m => ?_) (fun _ => rfl)⟩ <;>
  · exact ((OracleComp.IsCostBounded.query (ROQuery.G m)).bind fun r =>
      (OracleComp.IsCostBounded.query (ROQuery.H (false, m, encDet ch.pk m r))).bind fun k =>
        OracleComp.IsCostBounded.pure (k, r) 0).mono (by simp)

private noncomputable def mlkemGlueG [DecidableEq Hk]
    (encDet : PK → M → R → CT) (H : PK → Hk) (pk : PK)
    (G_fo : M → R) (H_fo : Bool × M × CT → K) (gAux : M × Hk → K × R) : M × Hk → K × R
  | (m, h) => if h = H pk then (H_fo (false, m, encDet pk m (G_fo m)), G_fo m) else gAux (m, h)

private theorem mlkemGlueG_law
    [Fintype M] [Fintype Hk] [Fintype CT] [Finite R] [Finite K] [DecidableEq Hk]
    (S : Scheme PK SK M R CT K) (H : PK → Hk) (pk : PK) :
    (S.coinTable.bind fun G_fo => (S.keyTable (Bool × M × CT)).bind fun H_fo =>
      (pi fun _ : M × Hk => ProbComp.eval (Prod.mk <$> S.sampleKey <*> S.pke.sampleCoins)).map
        (mlkemGlueG S.pke.encDet H pk G_fo H_fo)) =
      pi fun _ : M × Hk => ProbComp.eval (Prod.mk <$> S.sampleKey <*> S.pke.sampleCoins) := by
  classical
  let μ := ProbComp.eval (Prod.mk <$> S.sampleKey <*> S.pke.sampleCoins)
  let P : M × Hk → Prop := fun x => x.2 = H pk
  let eM : M ≃ {x : M × Hk // P x} :=
    { toFun := fun m => ⟨(m, H pk), rfl⟩
      invFun := fun x => x.val.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨_, _⟩, hh⟩ => Subtype.ext (Prod.ext rfl hh.symm) }
  -- Show the `H pk` slice `(m ↦ (H_fo (false, m, Enc(pk, m; G_fo m)), G_fo m))` has law `pi μ`.
  have hM : (S.coinTable.bind fun G_fo => (S.keyTable (Bool × M × CT)).map fun H_fo =>
        fun m : M => (H_fo (false, m, S.pke.encDet pk m (G_fo m)), G_fo m)) =
      pi fun _ : M => μ := by
    have hsplit : (pi fun _ : M => μ) = S.coinTable.bind fun G_fo =>
        (pi fun _ : M => ProbComp.eval S.sampleKey).map fun K_fo m => (K_fo m, G_fo m) := by
      have hp := congrArg (_root_.PMF.map fun (gk : (M → R) × (M → K)) m => (gk.2 m, gk.1 m))
        (pi_bind_pair (fun _ : M => ProbComp.eval S.pke.sampleCoins)
          (fun _ (_ : R) => ProbComp.eval S.sampleKey))
      rw [_root_.PMF.map_bind] at hp
      simp only [_root_.PMF.map_comp, Function.comp_def] at hp
      dsimp only [Scheme.coinTable]
      rw [← hp, ← pi_map (f := fun _ (ab : R × K) => (ab.2, ab.1))]
      congr 1 with m : 1
      simp only [μ, Seq.seq, ProbComp.eval_bind, ProbComp.eval_map, pmf_norm, _root_.PMF.map,
        Function.comp_def]
      pmf_swap
    rw [hsplit]
    congr 1 with G_fo : 1
    have hinj : Function.Injective (fun m : M => (false, m, S.pke.encDet pk m (G_fo m))) :=
      fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).1
    rw [← pi_map_comp_injective (fun _ : Bool × M × CT => ProbComp.eval S.sampleKey) hinj,
      _root_.PMF.map_comp]
    rfl
  -- Combine the `H pk` slice with the complementary `gAux` entries via `piEquivPiSubtypeProd`.
  have hslice := congrArg (_root_.PMF.map fun f (x : {x : M × Hk // P x}) => f (eM.symm x)) hM
  rw [pi_map_comp_equiv _ eM.symm] at hslice
  conv_rhs =>
    rw [pi_eq_bind_map_piEquivPiSubtypeProd_symm P (fun _ : M × Hk => μ),
      ← hslice, ← pi_map_restrict (fun x => ¬P x) (fun _ => μ)]
  simp only [pmf_norm, Function.comp_def]
  congr 1 with G_fo : 1

private theorem mlkemToFoHandler_interpret_eq [DecidableEq Hk] [DecidableEq CT]
    (pke : ExplicitCoinPKE PK SK M R CT) (H : PK → Hk) (pk : PK) (sk : SK)
    (G_fo : M → R) (H_fo : Bool × M × CT → K) (Hfb : CT → K)
    (gAux : M × Hk → K × R) (jTbl : Z × CT → K) (mStar : M) :
    ∀ q : MLKEMROQuery M Hk Z CT,
      OracleComp.interpret (ROQuery.dispatch (PMF.pure ∘ G_fo) (PMF.pure ∘ H_fo)
          (fun c => PMF.pure (some (match decT pke G_fo pk sk c with
            | some m' => H_fo (false, m', c) | none => Hfb c)))
          (pke.encDet pk mStar (G_fo mStar)))
        (mlkemToFoHandler pke.encDet H gAux jTbl pk q) =
      mlkemEagerFbHandler pke (mlkemGlueG pke.encDet H pk G_fo H_fo gAux) jTbl Hfb pk sk
        (H pk) (pke.encDet pk mStar (G_fo mStar)) q
  | .G (m, h) => by
    dsimp only [mlkemToFoHandler]
    split_ifs with hh <;>
      simp [mlkemEagerFbHandler, MLKEMROQuery.dispatch, mlkemGlueG, hh]
  | .J x => by simp [mlkemToFoHandler, mlkemEagerFbHandler, MLKEMROQuery.dispatch]
  | .decaps c => by
    simp only [mlkemToFoHandler, mlkemEagerFbHandler, MLKEMROQuery.dispatch]
    by_cases hc : c = pke.encDet pk mStar (G_fo mStar)
    · simp [hc, ROQuery.dispatch]
    · simp only [hc, ↓reduceIte, OracleComp.interpret_query, ROQuery.dispatch]
      have hg2 : (fun m => (mlkemGlueG pke.encDet H pk G_fo H_fo gAux (m, H pk)).2) = G_fo := by
        funext m
        simp [mlkemGlueG]
      rw [hg2]
      cases hdec : decT pke G_fo pk sk c with
      | none => simp
      | some m' =>
        have henc : pke.encDet pk m' (G_fo m') = c := encT_of_decT_eq_some hdec
        simp [mlkemGlueG, henc]

private theorem mlkem_eagerFbGame_eq_fo_eagerFbGame
    [Fintype M] [Fintype Hk] [Fintype Z] [Fintype CT] [Finite R] [Finite K]
    [DecidableEq Hk] [DecidableEq CT]
    (S : Scheme PK SK M R CT K) (H : PK → Hk)
    (A : MLKEMRandomizedROAdversary PK M R Hk Z CT K) (b : Bool) :
    (ProbComp.eval A.coins).bind
        (fun ω => mlkemEagerFbGame S.pke S.sampleMsg S.sampleKey H (A.run ω) b) =
      (ProbComp.eval (mlkemToFoAdversary S.pke.encDet S.pke.sampleCoins S.sampleKey H A).coins).bind
        fun ω' => S.eagerFbGame
          ((mlkemToFoAdversary S.pke.encDet S.pke.sampleCoins S.sampleKey H A).run ω') b := by
  have hg : (ProbComp.eval (OracleComp.replicateFin (Fintype.card (M × Hk))
        (Prod.mk <$> S.sampleKey <*> S.pke.sampleCoins))).map
      (fun f x => f (Fintype.equivFin (M × Hk) x)) = mlkemGTable S.pke S.sampleKey := by
    rw [ProbComp.eval_replicateFin]
    exact pi_map_comp_equiv _ (Fintype.equivFin (M × Hk))
  have hj : (ProbComp.eval (OracleComp.replicateFin (Fintype.card (Z × CT)) S.sampleKey)).map
      (fun f x => f (Fintype.equivFin (Z × CT) x)) = mlkemJTable S.sampleKey := by
    rw [ProbComp.eval_replicateFin]
    exact pi_map_comp_equiv _ (Fintype.equivFin (Z × CT))
  -- Unfold both games and peel off the adversary coins and key-generation draws.
  simp only [mlkemToFoAdversary, pmf_norm]
  pmf_hoist (ProbComp.eval A.coins)
  peel_binds ω
  simp only [mlkemEagerFbGame, Scheme.eagerFbGame, Scheme.keyGenNotBot,
    Scheme.encapsNotBot, Scheme.encapsBot, encT, pmf_norm]
  unfold Scheme.eagerFbHandler
  dsimp only
  pmf_hoist (ProbComp.eval S.pke.keyGen)
  peel_binds ks
  simp_rw [_root_.PMF.bind_const]
  -- Rewrite the `G` table using `mlkemGlueG_law`, then reindex the auxiliary tables `gAux`, `jTbl`.
  dsimp only [mlkemGTable, mlkemJTable] at *
  rw [← mlkemGlueG_law S H ks.1]
  simp only [Scheme.coinTable, Scheme.keyTable, pmf_norm, Function.comp_def]
  simp_rw [← hg, ← hj, _root_.PMF.bind_map, Function.comp_def]
  pmf_hoist (ProbComp.eval (OracleComp.replicateFin (Fintype.card (M × Hk))
    (Prod.mk <$> S.sampleKey <*> S.pke.sampleCoins)))
  peel_binds gAux
  pmf_hoist (ProbComp.eval (OracleComp.replicateFin (Fintype.card (Z × CT)) S.sampleKey))
  peel_binds jTbl G_fo H_fo Jfb mStar kRand
  -- Identify the composed `FO-notbot` handler with `mlkemEagerFbHandler` query by query.
  simp only [mlkemGlueG, ↓reduceIte]
  rw [OracleComp.interpret_interpret]
  exact congrArg (OracleComp.interpret · _) (funext fun q =>
    (mlkemToFoHandler_interpret_eq S.pke H ks.1 ks.2 G_fo H_fo Jfb _ _ mStar q).symm)

/-! #### Shared averaging helper and concrete advantage bounds -/

private theorem advantage_bind_le_of_pointwise {Ω : Type} (μ : PMF Ω)
    (G₁ G₂ : Ω → Bool → Game) {ε : ℝ≥0}
    (h : ∀ ω b, (Game.advantage (G₁ ω b) (G₂ ω b) : ℝ) ≤ ε) :
    (Game.advantage (μ.bind (G₁ · false)) (μ.bind (G₁ · true)) : ℝ) ≤
      (Game.advantage (μ.bind (G₂ · false)) (μ.bind (G₂ · true)) : ℝ) + 2 * (ε : ℝ) := by
  have htri := Game.advantage_four_le (fun b => μ.bind (G₁ · b)) (fun b => μ.bind (G₂ · b))
    (Game.advantage_bind_le μ (G₁ · false) (G₂ · false) (fun ω => h ω false))
    (le_refl _)
    (Game.advantage_bind_le μ (G₁ · true) (G₂ · true) (fun ω => h ω true))
  linarith

/-- **Concrete per-instance classical-ROM IND-CCA2 advantage bound for `MLKEMTransform`**
(original reduction through `FO-notbot`, `[HofheinzHoevelmannsKiltz2017]` §3.2.2 Theorem 3.4):
bounds `mlkemIndCcaRomAdvantage` (two-world `Experiment.advantage`) by twice the two-stage IND-CPA
advantage of `S.romCpaReduction (mlkemToFoAdversary ...)`, the `J(z, c)` seed-guessing term
`2 * qJ * pSeed`, the `G` guessing term `4 * qG / |M|`, and the `δ`-correctness error
`2 * (2 * qG + 1) * δ`. Non-asymptotic (no running-time bound; `mlkemToFoAdversary` is
`noncomputable`). -/
theorem mlkemTransform_indCcaRomAdvantage_le
    [Fintype M] [Nonempty M] [Fintype Hk] [Fintype Z] [Finite R] [Fintype CT] [Finite K]
    [DecidableEq M] [DecidableEq Hk] [DecidableEq Z] [DecidableEq CT]
    (pke : ExplicitCoinPKE PK SK M R CT) (sampleMsg : ProbComp M) (sampleSeed : ProbComp Z)
    (sampleKey : ProbComp K) (H : PK → Hk) (A : MLKEMRandomizedROAdversary PK M R Hk Z CT K)
    {qG qJ : ℕ} (hq : A.QueryBounds qG qJ)
    (hmsg : ProbComp.eval sampleMsg = PMF.uniformOfFintype M)
    {pSeed : ℝ≥0} (hseed : ∀ z, ProbComp.eval sampleSeed z ≤ pSeed)
    {δ : ℝ} (hδ : pke.DeltaCorrect δ) :
    (mlkemIndCcaRomAdvantage pke sampleMsg sampleSeed sampleKey H A : ℝ) ≤
      2 * (Experiment.advantage
          (pke.toPKE.cpaExperiment (fun _ _ _ => true)
            ((⟨pke, sampleMsg, sampleKey⟩ : Scheme PK SK M R CT K).romCpaReduction
              (mlkemToFoAdversary pke.encDet pke.sampleCoins sampleKey H A)) false)
          (pke.toPKE.cpaExperiment (fun _ _ _ => true)
            ((⟨pke, sampleMsg, sampleKey⟩ : Scheme PK SK M R CT K).romCpaReduction
              (mlkemToFoAdversary pke.encDet pke.sampleCoins sampleKey H A)) true) : ℝ) +
        2 * (qJ : ℝ) * (pSeed : ℝ) + 4 * (qG : ℝ) / Fintype.card M +
        2 * ((2 * qG + 1 : ℕ) : ℝ) * δ := by
  let S : Scheme PK SK M R CT K := ⟨pke, sampleMsg, sampleKey⟩
  let B := mlkemToFoAdversary pke.encDet pke.sampleCoins sampleKey H A
  have hB : B.QueryBounds qG qG :=
    mlkemToFoAdversary_queryBounds pke.encDet pke.sampleCoins sampleKey H A hq
  -- Hop 1: decouple `J(dk.seed, c)` to the independent fallback table `mlkemEagerFbGame`.
  have hAdv1 : (mlkemIndCcaRomAdvantage pke sampleMsg sampleSeed sampleKey H A : ℝ) ≤
      (Game.advantage
        ((ProbComp.eval A.coins).bind fun ω =>
          mlkemEagerFbGame pke sampleMsg sampleKey H (A.run ω) false)
        ((ProbComp.eval A.coins).bind fun ω =>
          mlkemEagerFbGame pke sampleMsg sampleKey H (A.run ω) true) : ℝ) +
        2 * (qJ : ℝ) * (pSeed : ℝ) := by
    have h := advantage_bind_le_of_pointwise (ProbComp.eval A.coins)
      (fun ω b => ProbComp.eval (mlkemRoIndCcaGame pke sampleMsg sampleSeed sampleKey H
        (A.run ω) b))
      (fun ω b => mlkemEagerFbGame pke sampleMsg sampleKey H (A.run ω) b)
      (ε := qJ * pSeed) fun ω b => by
        rw [eval_mlkemRoIndCcaGame_eq_eager]
        simpa using mlkem_advantage_eagerIndCcaGame_eagerFbGame_le pke sampleMsg sampleSeed
          sampleKey H (A.run ω) (hq ω) hseed b
    dsimp only [mlkemIndCcaRomAdvantage, Experiment.advantage, MLKEMRandomizedROAdversary.play]
    simp only [ProbComp.eval_bind]
    simpa [mul_assoc] using h
  -- Hop 2: transfer to `FO-notbot`'s coupled game and apply the `δ`-correctness & OW-CPA bounds.
  have hCpl (b : Bool) : (ProbComp.eval B.coins).bind (fun ω' => S.eagerFbGame (B.run ω') b) =
      ProbComp.eval (B.play S.coupledGame b) := by
    simp only [RandomizedROAdversary.play, ProbComp.eval_bind]
    congr 1 with ω' : 1
    rw [← S.eagerCoupledGame_eq_eagerFbGame, ← S.eval_coupledGame_eq_eagerCoupledGame]
  have hδ0 : 0 ≤ δ := ENNReal.toReal_nonneg.trans hδ
  have hmix := B.advantage_play_le S.coupledGame (S.simFilterOwExperiment fun _ _ _ => true)
    (by positivity : 0 ≤ 2 * ((qG + qG + 1 : ℕ) : ℝ) * δ) fun ω' =>
      (S.advantage_coupledGame_le (B.run ω') (hB ω') hδ).trans_eq (by ring)
  have how := S.succProbability_simFilterOwExperiment_le (fun _ _ _ => true) B hB hmsg
  rw [mlkem_eagerFbGame_eq_fo_eagerFbGame S H A false,
    mlkem_eagerFbGame_eq_fo_eagerFbGame S H A true, hCpl false, hCpl true] at hAdv1
  change _ ≤ (Experiment.advantage (B.play S.coupledGame false) (B.play S.coupledGame true) : ℝ) +
    2 * (qJ : ℝ) * (pSeed : ℝ) at hAdv1
  have heq : 2 * (((qG : ℝ) + qG) / Fintype.card M) = 4 * qG / Fintype.card M := by ring
  have heq2 : ((qG + qG + 1 : ℕ) : ℝ) = ((2 * qG + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  dsimp only [S, B, Scheme.romCpaReduction] at how hmix hAdv1 ⊢
  rw [heq2] at hmix
  linarith [heq]

/-- **One-hop concrete classical-ROM advantage reduction from `MLKEMTransform` to `FO-notbot`**
(original reduction; uses `Scheme.advantage_eagerIndCcaGame_eagerFbGame_le` from
`[HofheinzHoevelmannsKiltz2017]` §3.2.2 Figure 13): bounds `mlkemIndCcaRomAdvantage` directly by
`Scheme.indCcaRomAdvantage` of the noncomputable reduction `mlkemToFoAdversary` plus the
seed-guessing term `2 * qJ * pSeed` and message-guessing term `2 * qG * pMsg`. -/
theorem mlkemTransform_indCcaRomAdvantage_le_fo
    [Fintype M] [Fintype Hk] [Fintype Z] [Finite R] [Fintype CT] [Finite K]
    [DecidableEq M] [DecidableEq Hk] [DecidableEq Z] [DecidableEq CT]
    (pke : ExplicitCoinPKE PK SK M R CT) (sampleMsg : ProbComp M) (sampleSeed : ProbComp Z)
    (sampleKey : ProbComp K) (H : PK → Hk) (A : MLKEMRandomizedROAdversary PK M R Hk Z CT K)
    {qG qJ : ℕ} (hq : A.QueryBounds qG qJ) {pMsg : ℝ≥0}
    (hmsg : ∀ m, ProbComp.eval sampleMsg m ≤ pMsg) {pSeed : ℝ≥0}
    (hseed : ∀ z, ProbComp.eval sampleSeed z ≤ pSeed) :
    (mlkemIndCcaRomAdvantage pke sampleMsg sampleSeed sampleKey H A : ℝ) ≤
      ((⟨pke, sampleMsg, sampleKey⟩ : Scheme PK SK M R CT K).indCcaRomAdvantage
        (mlkemToFoAdversary pke.encDet pke.sampleCoins sampleKey H A) : ℝ) +
        2 * (qJ : ℝ) * (pSeed : ℝ) + 2 * (qG : ℝ) * (pMsg : ℝ) := by
  let S : Scheme PK SK M R CT K := ⟨pke, sampleMsg, sampleKey⟩
  let B := mlkemToFoAdversary pke.encDet pke.sampleCoins sampleKey H A
  have hB : B.QueryBounds qG qG :=
    mlkemToFoAdversary_queryBounds pke.encDet pke.sampleCoins sampleKey H A hq
  -- Bound the hop from `mlkemRoIndCcaGame` to `mlkemEagerFbGame` and then to `S.roIndCcaGame`.
  have h1 := advantage_bind_le_of_pointwise (ProbComp.eval A.coins)
    (fun ω b => ProbComp.eval (mlkemRoIndCcaGame pke sampleMsg sampleSeed sampleKey H
      (A.run ω) b))
    (fun ω b => mlkemEagerFbGame pke sampleMsg sampleKey H (A.run ω) b)
    (ε := qJ * pSeed) fun ω b => by
      rw [eval_mlkemRoIndCcaGame_eq_eager]
      simpa using mlkem_advantage_eagerIndCcaGame_eagerFbGame_le pke sampleMsg sampleSeed
        sampleKey H (A.run ω) (hq ω) hseed b
  have h2 := advantage_bind_le_of_pointwise (ProbComp.eval B.coins)
    (fun ω' b => S.eagerFbGame (B.run ω') b)
    (fun ω' b => ProbComp.eval (S.roIndCcaGame (B.run ω') b))
    (ε := qG * pMsg) fun ω' b => by
      rw [Game.advantage_comm, S.eval_roIndCcaGame_eq_eagerIndCcaGame]
      simpa using S.advantage_eagerIndCcaGame_eagerFbGame_le (B.run ω') (hB ω') hmsg b
  rw [mlkem_eagerFbGame_eq_fo_eagerFbGame S H A false,
    mlkem_eagerFbGame_eq_fo_eagerFbGame S H A true] at h1
  unfold mlkemIndCcaRomAdvantage Scheme.indCcaRomAdvantage Experiment.advantage
    MLKEMRandomizedROAdversary.play RandomizedROAdversary.play
  simp only [ProbComp.eval_bind, NNReal.coe_mul, NNReal.coe_natCast] at h1 h2 ⊢
  linarith

end

/-- **Concrete per-instance classical-ROM IND-CCA2 advantage bound for `MLKEMTransform` on the
idealized K-PKE `toExplicitCoinPKE P`**: combines `mlkemTransform_indCcaRomAdvantage_le`, two-hop
Module-LWE K-PKE IND-CPA (`cpaAdvantage_le`, `[AvanziEtAl2021]` §4.3.1 Theorem 1 / §4.4 eq. (6)),
and the original analytic Hoeffding K-PKE failure bound (`mlkem_kpke_deltaCorrect_le`).
Non-asymptotic (no running-time bound) and applies to the idealized K-PKE `toExplicitCoinPKE P`
(full uniform matrix `A`, fair-coin CBD, `G` returning `Coins P` directly, coefficient form without
`ByteEncode`/§7 input checks; open gaps tracked in #5293 and #5204). -/
theorem mlkem_concrete_indcca2_le (P : Params) [NeZero P.q]
    (H : PublicKey P → Fin 256 → Bool)
    (A : MLKEMRandomizedROAdversary (PublicKey P) (Fin P.n → Bool) (Coins P)
      (Fin 256 → Bool) (Fin 256 → Bool) (Ciphertext P) (Fin 256 → Bool))
    {qG qJ : ℕ} (hq : A.QueryBounds qG qJ)
    {B : ℕ} {B₁ B₂ : ℝ} (hB : 4 * B + 2 < P.q)
    (hsum : B₁ + B₂ + P.η₂ + roundDiv P.q (2 ^ (P.dv + 1)) ≤ B)
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) :
    let pke := toExplicitCoinPKE P
    let S : Scheme (PublicKey P) (SecretKey P) (Fin P.n → Bool) (Coins P)
      (Ciphertext P) (Fin 256 → Bool) :=
      ⟨pke, ProbComp.uniform (Fin P.n → Bool), ProbComp.uniform (Fin 256 → Bool)⟩
    let cred := S.romCpaReduction (mlkemToFoAdversary pke.encDet pke.sampleCoins
      (ProbComp.uniform (Fin 256 → Bool)) H A)
    (mlkemIndCcaRomAdvantage pke (ProbComp.uniform (Fin P.n → Bool))
        (ProbComp.uniform (Fin 256 → Bool)) (ProbComp.uniform (Fin 256 → Bool)) H A : ℝ) ≤
      2 * ((ModuleLWE.advantage (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
          (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁)) (mlweKeyReduction P cred false) : ℝ) +
        ModuleLWE.advantage (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
          (ProbComp.eval (sampleVecCBD (P.k + 1) P.n P.q P.η₂)) (mlweReduction P cred false) +
        ModuleLWE.advantage (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
          (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁)) (mlweKeyReduction P cred true) +
        ModuleLWE.advantage (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
          (ProbComp.eval (sampleVecCBD (P.k + 1) P.n P.q P.η₂)) (mlweReduction P cred true)) +
        2 * (qJ : ℝ) / 2 ^ 256 + 4 * (qG : ℝ) / 2 ^ P.n +
        2 * ((2 * qG + 1 : ℕ) : ℝ) * mlkemDeltaBound P B₁ B₂ := by
  intro pke S cred
  have hcpa := NNReal.coe_le_coe.mpr (cpaAdvantage_le P cred)
  have hseed : ∀ z : Fin 256 → Bool,
      ProbComp.eval (ProbComp.uniform (Fin 256 → Bool)) z ≤ ((2 : ℝ≥0) ^ 256)⁻¹ := by
    intro z
    rw [ProbComp.eval_uniform, PMF.uniformOfFintype_apply]
    norm_num
  have hm := mlkemTransform_indCcaRomAdvantage_le pke (ProbComp.uniform (Fin P.n → Bool))
    (ProbComp.uniform (Fin 256 → Bool)) (ProbComp.uniform (Fin 256 → Bool)) H A hq
    (ProbComp.eval_uniform _) hseed (mlkem_kpke_deltaCorrect_le P hB hsum hB₁ hB₂)
  have hcard : (Fintype.card (Fin P.n → Bool) : ℝ) = 2 ^ P.n := by
    simp [Fintype.card_pi, Fintype.card_bool]
  have hdiv : 2 * (qJ : ℝ) * ((((2 : ℝ≥0) ^ 256)⁻¹ : ℝ≥0) : ℝ) = 2 * (qJ : ℝ) / 2 ^ 256 := by
    simp [div_eq_mul_inv]
  rw [hcard, hdiv] at hm
  cast_linarith [hcpa, hm]

end Cslib.Crypto.MLKEM
