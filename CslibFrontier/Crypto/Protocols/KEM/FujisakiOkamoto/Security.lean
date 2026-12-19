/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.KEM
public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto
public import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Foundations.Control.Monad.StateT
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Languages.Probabilistic.RandomOracle.Represented
import CslibFrontier.Languages.Probabilistic.Simulation
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# ROM IND-CCA Games, Eager/Lazy Equivalence, and CPA Reduction for HHK17 `FO-notbot`

This module formalizes the Random Oracle Model (ROM) IND-CCA security experiments, eager/lazy
equivalence, keyless oracle simulator, and IND-CPA reduction hit-probability bounds for the
implicit-rejection Fujisaki–Okamoto transform `FO-notbot` (`Scheme.keyGenNotBot`,
`Scheme.encapsNotBot`, `Scheme.decapsNotBot`) from
`CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto`
([HofheinzHoevelmannsKiltz2017], IACR ePrint 2017/604 full version dated 2 November 2021, §2.1,
§2.1 Def. 2.2 / Fig. 4, §3.1 Fig. 5, and §3.2.2 Fig. 12).

## Source map and model notes

Section and figure locators follow `CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto` and refer to
the full version of [HofheinzHoevelmannsKiltz2017] served by IACR ePrint 2017/604, dated
**2 November 2021**:

* **§2.1** and **§2.1, Definition 2.2 / Figure 4**: `ExplicitCoinPKE` and its two-stage IND-CPA
  advantage via `Experiment.advantage` over the shared experiment `Cslib.Crypto.PKE.cpaExperiment`
  of `ExplicitCoinPKE.toPKE` (twice HHK17's `|Pr[b' = b] - 1/2|`).
* **§3.1, Figure 5**: derandomization and mandatory re-encryption check `T[PKE, G]` (`encT`,
  `decT`).
* **§3.2.2, Figure 12**: implicit-rejection KEM `FO-notbot = U-notbot ∘ T` (`ImplicitSK`,
  `Scheme.keyGenNotBot`, `Scheme.encapsNotBot`, `Scheme.decapsNotBot`), with the same key oracle
  for both `H(m, c)` and the implicit-rejection key `H(fallback, c)`, and
  arbitrary `Scheme` samplers `sampleCoins`, `sampleMsg`, `sampleKey`.

In addition to the `ExplicitCoinPKE` and `Scheme` modeling choices documented in
`CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto`, this module makes two ROM-specific modeling
choices:

* **Adversaries with explicit coins (`RandomizedROAdversary`)**: an adversary draws its coins
  `ω ← A.coins` once and then runs the deterministic oracle program
  `A.run ω : KEM.Challenge PK CT K → OracleComp (ROResp R K) Bool` (`ROAdversary`). The game hops
  are proved for deterministic programs; `RandomizedROAdversary.advantage_play_le` averages them
  over the coins. Query bounds hold for every coin value.
* **Standard KEM IND-CCA experiment (`Scheme.roIndCcaGame`, `Scheme.eagerIndCcaGame`, not
  separately located in the source map above)**: the real-or-random key experiment draws the
  random challenge key via `kRand ← S.sampleKey` (rather than a uniform draw on `K`), leaves
  decapsulation queries unbounded and uncounted in `ROQueryBounds`, and requires
  `[Fintype M] [Finite R] [Fintype CT] [Finite K]` on `eagerIndCcaGame` to sample the eager
  random-oracle tables `Scheme.coinTable` and `Scheme.keyTable`.

On top of those definitions, this module formalizes:

1. **Executable lazy and eager ROM IND-CCA games for `FO-notbot`** (`Scheme.roIndCcaGame`,
   `Scheme.indCcaRomAdvantage`, `Scheme.eagerIndCcaGame`) over the oracle interface
   `ROQuery M CT` (`G`, `H`, and punctured decapsulation rejecting `c = cStar` with `none`),
   together with exact eager/lazy equivalence (`Scheme.eval_roIndCcaGame_eq_eagerIndCcaGame`,
   `Scheme.indCcaRomAdvantage_eq_eager`). Both games are instances of one ROM IND-CCA experiment
   `Scheme.romIndCcaExperiment`, parameterized by the key generator and the decapsulation oracle
   (written as a program against the random oracles), whose eager/lazy equivalence
   `Scheme.eval_romIndCcaExperiment_eq_eager` follows from the generic represented-cache law
   `RandomOracle.eval_run_interpret_eq_complete_bind`. The `@[simp]` bridges
   `Scheme.romIndCcaExperiment_notBot` and `Scheme.eagerRomIndCcaExperiment_notBot` identify the
   `FO-notbot` instance with `roIndCcaGame` and `eagerIndCcaGame`; the `FO^⊥` instance is in
   `CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.Bot`.
2. **Keyless ROM simulator and IND-CPA reduction** (`Scheme.simHandler`,
   `Scheme.romCpaReduction`, `Scheme.simFilterOwExperiment`). Neither is a verbatim construction
   from [HofheinzHoevelmannsKiltz2017]; they combine the `T` and `U-notbot` proofs.
   `simHandler` is adapted from the `G`/`H` simulations in two proofs of the full version: the
   proof of Theorem 3.2 (§3.1, IND-CPA security of the PKE implies OW-PCVA security of
   `T[PKE, G]`), which answers `G` lazily, and the proof of Theorem 3.4 (§3.2.2, IND-CCA security
   of `U-notbot`), which answers decapsulation queries and the matching `H` queries from a
   ciphertext-indexed table. Here `simHandler` answers `H(false, m, c)` via a lazy table `H_q(c)`
   whenever the §3.1 Fig. 5 re-encryption check `Enc(pk, m; G(m)) = c` holds, and answers
   punctured decapsulation queries `c ≠ cStar` from `H_q(c)` without using `sk` (its consistency
   with `roHandler` / `eagerIndCcaGame` is proved in the `NotBot` modules). `romCpaReduction A` is
   one two-stage IND-CPA adversary: its first stage draws both challenge messages
   `m₀, m₁ ← S.sampleMsg`, as `D₁` of Fig. 8 (proof of Theorem 3.2) does, and its second stage
   draws the coins of `A`, runs `A` against `simHandler` on the challenge and outputs whether `m₁`
   was queried to `G`. With challenge bit `true` this is the one-wayness experiment
   `simFilterOwExperiment` (`Scheme.eval_cpaExperiment_romFilterCpaReduction_true`); with bit
   `false` the target `m₁` is independent of the challenge, so the reduction outputs `true` with
   probability at most `(qG + qH) / |M|`
   (`Scheme.succProbability_romFilterCpaReduction_false_le`). Together they give
   `Scheme.succProbability_simFilterOwExperiment_le`. The IND-CCA bound for `FO-notbot` is
   `Scheme.indCcaRomAdvantage_le` in `CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.NotBot`.

## Main definitions

* `Cslib.Crypto.Protocols.FujisakiOkamoto.ROQuery`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.ROResp`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.ROAdversary`: query/response family and deterministic
  oracle adversary for the ROM IND-CCA experiment with random oracles `G`, `H` and decapsulation
  oracle.
* `Cslib.Crypto.Protocols.FujisakiOkamoto.RandomizedROAdversary`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.RandomizedROAdversary.play`: an adversary with explicit
  coins, and a game played with its coins drawn first.
* `Cslib.Crypto.Protocols.FujisakiOkamoto.ROQuery.dispatch`: the oracle interface in any monad.
  Every lazy, eager and simulated handler of the FO games and proof hybrids is this dispatcher
  applied to its own `G`, `H` and decapsulation implementations.
* `Cslib.Crypto.Protocols.FujisakiOkamoto.ROQueryBounds`: query-count bounds `(qG, qH)` on
  `G` and `H` expressed via `Cslib.OracleComp.IsCostBounded`.
* `Cslib.Crypto.Protocols.FujisakiOkamoto.ROCache`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.Scheme.roHandler`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.Scheme.roIndCcaGame`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.Scheme.indCcaRomAdvantage`:
  lazy-cached executable ROM IND-CCA game and advantage for `FO-notbot`.
* `Cslib.Crypto.Protocols.FujisakiOkamoto.Scheme.eagerIndCcaGame`: eager random-oracle
  IND-CCA game defined directly from `Scheme.keyGenNotBot`, `Scheme.encapsNotBot`, and
  `Scheme.decapsNotBot`.
* `Cslib.Crypto.Protocols.FujisakiOkamoto.ROSpec`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.romProgram`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.Scheme.romIndCcaExperiment`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.Scheme.eagerRomIndCcaExperiment`: the random-oracle
  signature `G ⊕ₒ H`, the IND-CCA oracle interface as a program against it, and the lazy and
  eager ROM IND-CCA experiments for any key generator and decapsulation program.
* `Cslib.Crypto.Protocols.FujisakiOkamoto.Scheme.notBotDecaps`: the `FO-notbot` decapsulation
  program, the instance of `romIndCcaExperiment` that gives `roIndCcaGame`.
* `Cslib.Crypto.Protocols.FujisakiOkamoto.SimState`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.Scheme.simHandler`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.Scheme.simFilterHit`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.Scheme.romCpaReduction`: keyless ROM simulator, its run
  on a challenge, and the two-stage IND-CPA reduction.
* `Cslib.Crypto.Protocols.FujisakiOkamoto.Scheme.simFilterOwExperiment`: the one-wayness
  experiment of the challenge hop.

## Main results

* `Cslib.Crypto.Protocols.FujisakiOkamoto.Scheme.eval_romIndCcaExperiment_eq_eager`: the lazy
  ROM IND-CCA experiment has the same output distribution as its eager form, for every key
  generator and decapsulation program.
* `Cslib.Crypto.Protocols.FujisakiOkamoto.Scheme.romIndCcaExperiment_notBot`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.Scheme.eagerRomIndCcaExperiment_notBot`: the
  `FO-notbot` instance of the experiment is `roIndCcaGame`, and its eager form is
  `eagerIndCcaGame`.
* `Cslib.Crypto.Protocols.FujisakiOkamoto.Scheme.eval_roIndCcaGame_eq_eagerIndCcaGame`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.Scheme.indCcaRomAdvantage_eq_eager`:
  the lazy executable game `roIndCcaGame` has the same output distribution and advantage as
  `eagerIndCcaGame`.
* `Cslib.Crypto.Protocols.FujisakiOkamoto.RandomizedROAdversary.advantage_play_le`: a per-coin
  bound averages over the adversary's coins.
* `Cslib.Crypto.Protocols.FujisakiOkamoto.Scheme.eval_cpaExperiment_romFilterCpaReduction_true`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.Scheme.succProbability_romFilterCpaReduction_false_le`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.Scheme.succProbability_simFilterOwExperiment_le`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.Scheme.indCcaAdvantage_le_of_simFilter`: the two
  sides of the reduction's IND-CPA experiment, the bound
  `Pr[OW] ≤ Adv^{IND-CPA}(romFilterCpaReduction d A) + (qG + qH) / |M|`, and the shared final
  assembly for `FO-notbot` and `FO^⊥`.
* `Cslib.Crypto.Protocols.FujisakiOkamoto.Scheme.mem_support_simHashG`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.Scheme.simHashG_support`: support characterizations of
  lazy `G` transitions on `SimState`.

## References

* [D. Hofheinz, K. Hövelmanns, E. Kiltz, *A Modular Analysis of the Fujisaki–Okamoto
  Transformation*][HofheinzHoevelmannsKiltz2017] (IACR ePrint 2017/604, full version dated
  2 November 2021).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.FujisakiOkamoto

open Probability
open Probability.PMF
open scoped ENNReal NNReal

variable {PK SK M R CT K : Type}

/-! ### Section 1: ROM Queries, Executable IND-CCA Game, Simulator, and CPA Reduction -/

/-- Oracle query sum type for the ROM IND-CCA game of `FO-notbot`: random oracle `G : M → R`,
random oracle `H : Bool × M × CT → K` (its `false` slice is the scheme’s shared key oracle;
the typed adversary can also query an independent auxiliary slice),
and the decapsulation oracle `Decaps : CT → Option K`. -/
inductive ROQuery (M CT : Type) where
  /-- Query the coin-derivation random oracle `G : M → R`. -/
  | G (m : M)
  /-- Query the key-derivation random oracle `H : Bool × M × CT → K`. -/
  | H (x : Bool × M × CT)
  /-- Query the decapsulation oracle `Decaps : CT → Option K`. -/
  | decaps (c : CT)

/-- Response type family for `ROQuery M CT`. -/
abbrev ROResp (R K : Type) : ROQuery M CT → Type
  | .G _ => R
  | .H _ => K
  | .decaps _ => Option K

/-- The oracle interface of the FO IND-CCA games, in any monad: `G` and `H` queries go to the
given random-oracle implementations, decapsulation of the challenge `cStar` is refused with
`none`, and any other ciphertext is answered by `decaps`. Every lazy, eager and simulated handler
of the games and proof hybrids is this dispatcher applied to its own `G`, `H` and `decaps`. -/
@[simp] def ROQuery.dispatch [DecidableEq CT] {m : Type → Type} [Monad m] (G : M → m R)
    (H : Bool × M × CT → m K) (decaps : CT → m (Option K)) (cStar : CT) :
    (q : ROQuery M CT) → m (ROResp R K q)
  | .G msg => G msg
  | .H x => H x
  | .decaps c => if c = cStar then pure none else decaps c

/-- A deterministic IND-CCA oracle adversary in the Random Oracle Model receives the challenge
`⟨pk, c*, k*⟩` and interacts with `G`, `H`, and the decapsulation oracle before outputting a
Boolean guess. A randomized adversary is a coin draw followed by one of these
(`RandomizedROAdversary`). -/
abbrev ROAdversary (PK M R CT K : Type) : Type :=
  KEM.Challenge PK CT K → OracleComp (ROResp (M := M) (CT := CT) R K) Bool

/-- Query cost counting calls to `G`. -/
@[simp] def ROQuery.gCost : ROQuery M CT → ℕ
  | .G _ => 1
  | .H _ => 0
  | .decaps _ => 0

/-- Query cost counting calls to `H`. -/
@[simp] def ROQuery.hCost : ROQuery M CT → ℕ
  | .G _ => 0
  | .H _ => 1
  | .decaps _ => 0

/-- Query cost counting combined calls to `G` and `H`. -/
@[simp] def ROQuery.ghCost : ROQuery M CT → ℕ
  | .G _ => 1
  | .H _ => 1
  | .decaps _ => 0

/-- Query cost counting calls to the decapsulation oracle. -/
@[simp] def ROQuery.dCost : ROQuery M CT → ℕ
  | .G _ => 0
  | .H _ => 0
  | .decaps _ => 1

/-- An `ROAdversary` satisfies query bounds `(qG, qH)` if on every challenge `ch` its execution
makes at most `qG` queries to `G` and at most `qH` queries to `H`. -/
def ROQueryBounds (A : ROAdversary PK M R CT K) (qG qH : ℕ) : Prop :=
  ∀ ch : KEM.Challenge PK CT K,
    OracleComp.IsCostBounded ROQuery.gCost (A ch) qG ∧
    OracleComp.IsCostBounded ROQuery.hCost (A ch) qH

/-- Bounds `(qG, qH)` on `G` and `H` queries bound their combined count by `qG + qH`. -/
theorem ROQueryBounds.ghCost {A : ROAdversary PK M R CT K} {qG qH : ℕ} (hq : ROQueryBounds A qG qH)
    (ch : KEM.Challenge PK CT K) : OracleComp.IsCostBounded ROQuery.ghCost (A ch) (qG + qH) := by
  convert OracleComp.IsCostBounded.add (hq ch).1 (hq ch).2 using 1
  funext q; cases q <;> rfl

/-- An `ROAdversary` satisfies full query bounds `(qG, qH, qD)` if on every challenge `ch` its
execution makes at most `qG` queries to `G`, `qH` queries to `H`, and `qD` queries to `decaps`. -/
def ROFullQueryBounds (A : ROAdversary PK M R CT K) (qG qH qD : ℕ) : Prop :=
  ROQueryBounds A qG qH ∧
  ∀ ch : KEM.Challenge PK CT K, OracleComp.IsCostBounded ROQuery.dCost (A ch) qD

/-- A randomized ROM IND-CCA adversary with explicit coins: it draws its coins `ω ← coins` once,
before it receives the challenge, and then runs the deterministic oracle adversary `run ω`. This
is the explicit-coin adversary model of `Cslib.Crypto.Protocols.ROMSignature.Forger`; a
deterministic adversary is the case of a single coin value (`ofDeterministic`). -/
structure RandomizedROAdversary (PK M R CT K : Type) where
  /-- The adversary's coins. -/
  Coins : Type
  /-- Draw the adversary's coins. -/
  coins : ProbComp Coins
  /-- The deterministic adversary run with fixed coins. -/
  run : Coins → ROAdversary PK M R CT K

namespace RandomizedROAdversary

/-- A deterministic adversary, as a randomized adversary with a single coin value. -/
def ofDeterministic (A : ROAdversary PK M R CT K) : RandomizedROAdversary PK M R CT K where
  Coins := Unit
  coins := pure ()
  run _ := A

/-- Play a game for deterministic adversaries: draw the coins `ω` and play the game with
`A.run ω`. -/
def play (A : RandomizedROAdversary PK M R CT K)
    (game : ROAdversary PK M R CT K → Bool → ProbComp Bool) (b : Bool) : ProbComp Bool := do
  let ω ← A.coins
  game (A.run ω) b

@[simp] theorem play_ofDeterministic (A : ROAdversary PK M R CT K)
    (game : ROAdversary PK M R CT K → Bool → ProbComp Bool) (b : Bool) :
    (ofDeterministic A).play game b = game A b :=
  rfl

/-- Every coin value obeys the query bounds `(qG, qH)` on `G` and `H`. -/
def QueryBounds (A : RandomizedROAdversary PK M R CT K) (qG qH : ℕ) : Prop :=
  ∀ ω, ROQueryBounds (A.run ω) qG qH

/-- Every coin value obeys the query bounds `(qG, qH, qD)` on `G`, `H` and decapsulation. -/
def FullQueryBounds (A : RandomizedROAdversary PK M R CT K) (qG qH qD : ℕ) : Prop :=
  ∀ ω, ROFullQueryBounds (A.run ω) qG qH qD

/-- **Averaging over the adversary's coins.** If, for every coin value `ω`, the advantage of
`A.run ω` in `game` is at most `e + 2 · Pr[ow (A.run ω)]`, then the advantage of `A` is at most
`e + 2 · Pr[ow (A.run ω)]` with `ω ← A.coins` drawn inside the experiment. -/
theorem advantage_play_le (A : RandomizedROAdversary PK M R CT K)
    (game : ROAdversary PK M R CT K → Bool → ProbComp Bool)
    (ow : ROAdversary PK M R CT K → Experiment) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ ω, (Experiment.advantage (game (A.run ω) false) (game (A.run ω) true) : ℝ) ≤
      e + 2 * Pr[ow (A.run ω)]) :
    (Experiment.advantage (A.play game false) (A.play game true) : ℝ) ≤
      e + 2 * Pr[A.coins >>= fun ω => ow (A.run ω)] := by
  have hstep : (Experiment.advantage (A.play game false) (A.play game true) : ℝ≥0∞) ≤
      ENNReal.ofReal e + 2 * ProbComp.eval (A.coins >>= fun ω => ow (A.run ω)) true := by
    simp only [play, Experiment.advantage, ProbComp.eval_bind, PMF.bind_apply]
    refine Game.coe_advantage_bind_le_affine_tsum _ _ _ fun ω _ => ?_
    calc (Experiment.advantage (game (A.run ω) false) (game (A.run ω) true) : ℝ≥0∞)
        = ENNReal.ofReal (Experiment.advantage (game (A.run ω) false)
            (game (A.run ω) true) : ℝ) := ENNReal.ofReal_coe_nnreal.symm
      _ ≤ ENNReal.ofReal (e + 2 * Pr[ow (A.run ω)]) := ENNReal.ofReal_le_ofReal (h ω)
      _ = ENNReal.ofReal e + 2 * ProbComp.eval (ow (A.run ω)) true := by
          rw [ENNReal.ofReal_add he (by positivity), ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ENNReal.ofReal_ofNat]
  ennreal_to_real using hstep

end RandomizedROAdversary

/-- Association-list caches for the lazy random oracles `G : M → R` and
`H : Bool × M × CT → K` in the executable ROM IND-CCA game. -/
structure ROCache (M R CT K : Type) where
  /-- Cached query-response pairs for `G : M → R`. -/
  gCache : List (M × R) := []
  /-- Cached query-response pairs for `H : Bool × M × CT → K`. -/
  hCache : List ((Bool × M × CT) × K) := []

/-- Association-list caches for the keyless ROM simulator `Scheme.simHandler`, extending
`ROCache` (`gCache` for
`G : M → R` and `hCache` for unprogrammed queries to `H : Bool × M × CT → K`) with `hqCache` for
the ciphertext-indexed key table `H_q : CT → K`. -/
structure SimState (M R CT K : Type) extends ROCache M R CT K where
  /-- Cached query-response pairs for the ciphertext-key table `H_q : CT → K`. -/
  hqCache : List (CT × K) := []

section LazyOracles

variable [DecidableEq M] [DecidableEq CT]

/-- Lazy evaluation of `G : M → R` inside `ROCache` via `memoize`. -/
def roHashG (sampleCoins : ProbComp R) (m : M) : StateT (ROCache M R CT K) ProbComp R :=
  RandomOracle.zoomStateT ROCache.gCache (fun st c => { st with gCache := c })
    (memoize (fun _ => sampleCoins) m)

/-- Lazy evaluation of `H : Bool × M × CT → K` inside `ROCache` via `memoize`. -/
def roHashH (sampleKey : ProbComp K) (x : Bool × M × CT) :
      StateT (ROCache M R CT K) ProbComp K :=
  RandomOracle.zoomStateT ROCache.hCache (fun st c => { st with hCache := c })
    (memoize (fun _ => sampleKey) x)

/-- Lazy evaluation of `G : M → R` on the inherited `gCache` of `SimState` via `memoize`. -/
def simHashG (sampleCoins : ProbComp R) (m : M) : StateT (SimState M R CT K) ProbComp R :=
  RandomOracle.zoomStateT (fun st => st.gCache) (fun st c => { st with gCache := c })
    (memoize (fun _ => sampleCoins) m)

/-- Lazy evaluation of unprogrammed `H : Bool × M × CT → K` queries on the inherited `hCache` of
`SimState` via `memoize`. -/
def simHashHRaw (sampleKey : ProbComp K) (x : Bool × M × CT) :
    StateT (SimState M R CT K) ProbComp K :=
  RandomOracle.zoomStateT (fun st => st.hCache) (fun st c => { st with hCache := c })
    (memoize (fun _ => sampleKey) x)

/-- Lazy evaluation of the ciphertext-key table `H_q : CT → K` inside `SimState` via
`memoize`. -/
def simHashHq (sampleKey : ProbComp K) (c : CT) : StateT (SimState M R CT K) ProbComp K :=
  RandomOracle.zoomStateT SimState.hqCache (fun st c' => { st with hqCache := c' })
    (memoize (fun _ => sampleKey) c)

/-- Filtered decapsulation branch of the lazy `SimState` handlers: answer `some (Hq c)` when the
filter `d` accepts `c` on the current `G` cache, and `none` otherwise. -/
def filterDecaps (Hq : CT → StateT (SimState M R CT K) ProbComp K)
    (d : List (M × R) → CT → Bool) (c : CT) : StateT (SimState M R CT K) ProbComp (Option K) :=
  fun st =>
    cond (d st.gCache c)
      ((do
        let k ← Hq c
        return some k) st)
      ((return none : StateT (SimState M R CT K) ProbComp (Option K)) st)

end LazyOracles

/-- The random oracles `G : M → R` and `H : Bool × M × CT → K` as one interface. -/
abbrev ROSpec (M R CT K : Type) := (fun _ : M => R) ⊕ₒ (fun _ : Bool × M × CT => K)

/-- Each query of a ROM IND-CCA game as a program over the random oracles: `G` and `H` are
forwarded, decapsulation of `cStar` is refused, and any other ciphertext runs `decaps`. -/
def romProgram [DecidableEq CT] (decaps : CT → OracleComp (ROSpec M R CT K) (Option K))
    (cStar : CT) :
    (q : ROQuery M CT) → OracleComp (ROSpec M R CT K) (ROResp R K q) :=
  ROQuery.dispatch (fun m => OracleComp.query (spec := ROSpec M R CT K) (Sum.inl m))
    (fun x => OracleComp.query (spec := ROSpec M R CT K) (Sum.inr x)) decaps cStar

namespace Scheme

variable [DecidableEq M] [DecidableEq CT]

/-- Stateful oracle handler for the real ROM IND-CCA game of `FO-notbot`. Queries to the
challenge ciphertext `cStar` are rejected with `none`; other decapsulation queries run the scheme's
decapsulation `decapsNotBotM` against the lazy random oracles `G` and `H`. -/
def roHandler (S : Scheme PK SK M R CT K) (dk : ImplicitSK PK SK M) (cStar : CT)
    (q : ROQuery M CT) : StateT (ROCache M R CT K) ProbComp (ROResp R K q) :=
  ROQuery.dispatch (roHashG S.pke.sampleCoins) (roHashH S.sampleKey)
    (fun c => some <$> S.decapsNotBotM (roHashG S.pke.sampleCoins)
      (fun mc => roHashH S.sampleKey (false, mc)) dk c)
    cStar q

/-- The executable ROM IND-CCA security game for `FO-notbot` with bit `b : Bool` (standard KEM
IND-CCA experiment, not separately located in the source map above). When `b = false`, the
adversary receives the real encapsulated key `kReal = H(false, m*, c*)`; when `b = true`, it
receives an independent key `kRand ← S.sampleKey`. Decapsulation queries are punctured at `cStar`
and otherwise unbounded. -/
def roIndCcaGame (S : Scheme PK SK M R CT K)
    (A : ROAdversary PK M R CT K) (b : Bool) : ProbComp Bool := do
  let (pk, dk) ← S.keyGenNotBot
  let mStar ← S.sampleMsg
  let rStar ← S.pke.sampleCoins
  let cStar := S.pke.encDet pk mStar rStar
  let kReal ← S.sampleKey
  let kRand ← S.sampleKey
  let kStar := if b then kRand else kReal
  let st₀ : ROCache M R CT K :=
    { gCache := [(mStar, rStar)], hCache := [((false, mStar, cStar), kReal)] }
  let (guess, _) ←
    (OracleComp.interpret (S.roHandler dk cStar) (A ⟨pk, cStar, kStar⟩)).run st₀
  return guess

/-- The ROM IND-CCA advantage of a randomized adversary `A` against `FO-notbot`: the adversary
draws its coins and plays `roIndCcaGame`. -/
noncomputable def indCcaRomAdvantage (S : Scheme PK SK M R CT K)
    (A : RandomizedROAdversary PK M R CT K) : ℝ≥0 :=
  Experiment.advantage (A.play S.roIndCcaGame false) (A.play S.roIndCcaGame true)

omit [DecidableEq M] [DecidableEq CT] in
/-- The eager random oracle `G : M → R`: an independent coin `S.pke.sampleCoins` at every
message. -/
noncomputable def coinTable [Fintype M] [Finite R] (S : Scheme PK SK M R CT K) : PMF (M → R) :=
  pi fun _ => ProbComp.eval S.pke.sampleCoins

omit [DecidableEq M] [DecidableEq CT] in
/-- An eager random oracle `X → K` into the key space: an independent key `S.sampleKey` at every
point. The FO games draw `H ← S.keyTable (Bool × M × CT)` and their ciphertext-indexed key tables
`S.keyTable CT` from it. -/
noncomputable def keyTable [Finite K] (S : Scheme PK SK M R CT K) (X : Type) [Fintype X] :
    PMF (X → K) :=
  pi fun _ => ProbComp.eval S.sampleKey

/-- Stateless handler for `S.eagerIndCcaGame`: `G` and `H` are complete functions and
decapsulation of `c ≠ cStar` uses the shared key oracle `fun mc => H (false, mc)`. -/
noncomputable def eagerHandler (S : Scheme PK SK M R CT K) (G : M → R) (H : Bool × M × CT → K)
    (dk : ImplicitSK PK SK M) (cStar : CT) (q : ROQuery M CT) : PMF (ROResp R K q) :=
  ROQuery.dispatch (PMF.pure ∘ G) (PMF.pure ∘ H)
    (fun c => PMF.pure (some (S.decapsNotBot G (fun mc => H (false, mc)) dk c))) cStar q

/-- The eager random-oracle IND-CCA game for `FO-notbot` (standard KEM IND-CCA experiment, not
separately located in the source map above), defined directly from `S.keyGenNotBot`,
`S.encapsNotBot`, and `S.decapsNotBot` over eager random oracles `G ← S.coinTable` and
`H ← S.keyTable (Bool × M × CT)` and `kRand ← S.sampleKey`. -/
noncomputable def eagerIndCcaGame [Fintype M] [Finite R] [Fintype CT] [Finite K]
    (S : Scheme PK SK M R CT K) (A : ROAdversary PK M R CT K) (b : Bool) : Game := do
  let (pk, dk) ← ProbComp.eval S.keyGenNotBot
  let G ← S.coinTable
  let H ← S.keyTable (Bool × M × CT)
  let (cStar, kReal) ← ProbComp.eval (S.encapsNotBot G (fun mc => H (false, mc)) pk)
  let kRand ← ProbComp.eval S.sampleKey
  let kStar := if b then kRand else kReal
  OracleComp.interpret (S.eagerHandler G H dk cStar) (A ⟨pk, cStar, kStar⟩)

/-- Simulated `H` oracle of `simHandler`: on key-derivation queries `(false, m, c)`, checks whether
`S.pke.encDet pk m (G(m)) = c` and if so returns `H_q(c)`. This is designed so that decapsulation
queries can be answered from `H_q(c)` without the secret key `sk`; its consistency with the real
game is proved in the `NotBot` modules. The `H_q` table is adapted from the proof of the §3.2.2
IND-CCA theorem for `U-notbot` in [HofheinzHoevelmannsKiltz2017] (IACR ePrint 2017/604, full version
dated 2 November 2021), with that proof's plaintext check replaced by the re-encryption check of `T`
and the auxiliary slice answered from the raw table. -/
def simHashH (S : Scheme PK SK M R CT K) (pk : PK)
    (x : Bool × M × CT) : StateT (SimState M R CT K) ProbComp K :=
  match x with
  | (false, m, c) => do
    let r ← simHashG S.pke.sampleCoins m
    if S.pke.encDet pk m r = c then
      simHashHq S.sampleKey c
    else
      simHashHRaw S.sampleKey (false, m, c)
  | (true, m, c) =>
    simHashHRaw S.sampleKey (true, m, c)

/-- Common `ROQuery` dispatcher for lazy `SimState` handlers parameterized by an `H` handler `hH`
and a decapsulation filter `d : List (M × R) → CT → Bool`. -/
def simFilterDispatch (S : Scheme PK SK M R CT K)
    (hH : Bool × M × CT → StateT (SimState M R CT K) ProbComp K)
    (d : List (M × R) → CT → Bool) (cStar : CT) (q : ROQuery M CT) :
    StateT (SimState M R CT K) ProbComp (ROResp R K q) :=
  ROQuery.dispatch (simHashG S.pke.sampleCoins) hH (filterDecaps (simHashHq S.sampleKey) d) cStar q

/-- Keyless ROM simulator parameterized by a decapsulation acceptance filter
`d : List (M × R) → CT → Bool` on the cached `G`-queries `gCache`. On `c ≠ cStar`, decapsulation
returns `some (H_q(c))` when `d st.gCache c = true` and `none` otherwise. Taking
`d = fun _ _ => true` recovers `simHandler` for `FO-notbot`, while filtering by whether `c` is a
cached re-encryption gives the simulator for `FO^⊥`. -/
def simFilterHandler (S : Scheme PK SK M R CT K) (d : List (M × R) → CT → Bool)
    (pk : PK) (cStar : CT) (q : ROQuery M CT) :
    StateT (SimState M R CT K) ProbComp (ROResp R K q) :=
  S.simFilterDispatch (S.simHashH pk) d cStar q

/-- Stateful oracle handler for a keyless ROM simulator of the `FO-notbot` IND-CCA
game, designed to answer decapsulation queries for `c ≠ cStar` directly from `H_q(c)` without using
`sk` (consistency with the real game is proved in the `NotBot` modules). It is not a verbatim
construction from [HofheinzHoevelmannsKiltz2017] (IACR ePrint 2017/604, full version dated
2 November 2021): it is adapted from the lazy `G` simulation in the proof of the §3.1 theorem for
`T` (IND-CPA implies OW-PCVA) and the `H`/decapsulation simulation in the proof of the §3.2.2
IND-CCA theorem for `U-notbot`, combined for `FO-notbot`. -/
def simHandler (S : Scheme PK SK M R CT K) (pk : PK) (cStar : CT) (q : ROQuery M CT) :
    StateT (SimState M R CT K) ProbComp (ROResp R K q) :=
  S.simFilterHandler (fun _ _ => true) pk cStar q

/-- The simulator run inside the IND-CPA reduction: given the public key `pk`, a target message `m`
and a challenge ciphertext `cStar`, draw a challenge key `kStar ← S.sampleKey`, run the
deterministic adversary `A ⟨pk, cStar, kStar⟩` against `S.simFilterHandler (d pk) pk cStar` from
empty caches, and output whether `m` was queried to `G`. -/
def simFilterHit (S : Scheme PK SK M R CT K) (d : PK → List (M × R) → CT → Bool)
    (A : ROAdversary PK M R CT K) (pk : PK) (m : M) (cStar : CT) : ProbComp Bool := do
  let kStar ← S.sampleKey
  let (_, st) ←
    (OracleComp.interpret (S.simFilterHandler (d pk) pk cStar) (A ⟨pk, cStar, kStar⟩)).run {}
  return (st.gCache.lookup m).isSome

/-- **The IND-CPA reduction** of the FO proofs, for the keyless simulator with decapsulation
filter `d`, as one two-stage IND-CPA adversary. The first stage receives `pk`, draws the challenge
messages `m₀, m₁ ← S.sampleMsg` itself and keeps `(pk, m₁)`. The second stage receives the
challenge `cStar`, draws the coins `ω` of `A`, runs `A.run ω` against the simulator
(`simFilterHit`) and outputs whether `m₁` was queried to `G`.

The first stage is `D₁` of the IND-CPA adversary `D = (D₁, D₂)` in the proof of Theorem 3.2 of
[HofheinzHoevelmannsKiltz2017] (§3.1, IND-CPA security of the PKE implies OW-PCVA security of
`T[PKE, G]`; IACR ePrint 2017/604, full version dated 2 November 2021, Fig. 8), which draws
`(m₀, m₁)` uniformly. There are two differences. `D₂` compares the `G`-queries on `m₀` and `m₁`
and breaks ties with a coin, whereas this second stage checks `m₁` only. The wrapped adversary is
an IND-CCA adversary against the KEM, whose decapsulation queries are simulated as in the proof of
Theorem 3.4 (§3.2.2), rather than an OW-PCVA adversary against `T[PKE, G]`. -/
def romFilterCpaReduction (S : Scheme PK SK M R CT K) (d : PK → List (M × R) → CT → Bool)
    (A : RandomizedROAdversary PK M R CT K) : TwoStage PK (MessagePair M) CT Bool (PK × M) where
  choose pk := do
    let m₀ ← S.sampleMsg
    let m₁ ← S.sampleMsg
    return (⟨m₀, m₁⟩, (pk, m₁))
  guess := fun (pk, m₁) cStar => do
    let ω ← A.coins
    S.simFilterHit d (A.run ω) pk m₁ cStar

/-- **The IND-CPA reduction for `FO-notbot`**: `romFilterCpaReduction` with the unfiltered
simulator `simHandler`. -/
def romCpaReduction (S : Scheme PK SK M R CT K) (A : RandomizedROAdversary PK M R CT K) :
    TwoStage PK (MessagePair M) CT Bool (PK × M) :=
  S.romFilterCpaReduction (fun _ _ _ => true) A

/-! ### Section 2: One ROM IND-CCA Experiment and Eager/Lazy Equivalence

The ROM IND-CCA games of `FO-notbot` and `FO^⊥` differ only in their key generation and in the
decapsulation they run against the random oracles `G` and `H`. `romIndCcaExperiment` takes both as
parameters, with decapsulation a program over the joined interface `ROSpec` of `G` and `H`.
`roIndCcaGame` and `eagerIndCcaGame` are its `FO-notbot` instances
(`romIndCcaExperiment_notBot`, `eagerRomIndCcaExperiment_notBot`), and
`CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.Bot` gives the `FO^⊥` instances. Every query
of the experiment is the oracle program `romProgram`, so
`RandomOracle.eval_run_interpret_eq_complete_bind` replaces both caches by complete tables in one
step, and `RandomOracle.bind_complete_sum` splits the completed table into `G` and `H`
(`eval_romIndCcaExperiment_eq_eager`). -/

/-- The lazy handler of a ROM IND-CCA game: `romProgram` against the lazy oracles `roHashG` and
`roHashH`. -/
abbrev romHandler (S : Scheme PK SK M R CT K)
    (decaps : CT → OracleComp (ROSpec M R CT K) (Option K)) (cStar : CT) (q : ROQuery M CT) :
    StateT (ROCache M R CT K) ProbComp (ROResp R K q) :=
  OracleComp.interpret (OracleComp.sumHandler (roHashG S.pke.sampleCoins) (roHashH S.sampleKey))
    (romProgram decaps cStar q)

omit [DecidableEq M] in
/-- The eager handler of a ROM IND-CCA game: `romProgram` against complete tables `G` and `H`. -/
noncomputable abbrev romEagerHandler (G : M → R) (H : Bool × M × CT → K)
    (decaps : CT → OracleComp (ROSpec M R CT K) (Option K)) (cStar : CT) (q : ROQuery M CT) :
    PMF (ROResp R K q) :=
  OracleComp.interpret (OracleComp.sumHandler (fun m => PMF.pure (G m)) (fun x => PMF.pure (H x)))
    (romProgram decaps cStar q)

/-- **The ROM IND-CCA experiment** of an FO-style KEM with key generation `keyGen` and
decapsulation `decaps pk dk`, a program over the random oracles, for challenge bit `b`. The
challenge encrypts `m* ← sampleMsg` under coins `r* ← sampleCoins`, which are programmed as
`G(m*)`; the real key `kReal ← sampleKey` is programmed as `H(false, m*, c*)`. The adversary
receives `kReal` when `b = false` and an independent `kRand ← sampleKey` when `b = true`, and
interacts with the lazy oracles through `romHandler`. -/
def romIndCcaExperiment {DK : Type} (S : Scheme PK SK M R CT K) (keyGen : ProbComp (PK × DK))
    (decaps : PK → DK → CT → OracleComp (ROSpec M R CT K) (Option K))
    (A : ROAdversary PK M R CT K) (b : Bool) : ProbComp Bool := do
  let (pk, dk) ← keyGen
  let mStar ← S.sampleMsg
  let rStar ← S.pke.sampleCoins
  let cStar := S.pke.encDet pk mStar rStar
  let kReal ← S.sampleKey
  let kRand ← S.sampleKey
  let kStar := if b then kRand else kReal
  let st₀ : ROCache M R CT K :=
    { gCache := [(mStar, rStar)], hCache := [((false, mStar, cStar), kReal)] }
  let (guess, _) ←
    (OracleComp.interpret (S.romHandler (decaps pk dk) cStar) (A ⟨pk, cStar, kStar⟩)).run st₀
  return guess

/-- The eager ROM IND-CCA experiment: `romIndCcaExperiment` with eager random oracles
`G ← S.coinTable` and `H ← S.keyTable (Bool × M × CT)` and the challenge `S.encapsBot G H pk`. -/
noncomputable def eagerRomIndCcaExperiment [Fintype M] [Finite R] [Fintype CT] [Finite K]
    {DK : Type} (S : Scheme PK SK M R CT K) (keyGen : ProbComp (PK × DK))
    (decaps : PK → DK → CT → OracleComp (ROSpec M R CT K) (Option K))
    (A : ROAdversary PK M R CT K) (b : Bool) : Game := do
  let (pk, dk) ← ProbComp.eval keyGen
  let G ← S.coinTable
  let H ← S.keyTable (Bool × M × CT)
  let (cStar, kReal) ← ProbComp.eval (S.encapsBot G (fun mc => H (false, mc)) pk)
  let kRand ← ProbComp.eval S.sampleKey
  let kStar := if b then kRand else kReal
  OracleComp.interpret (romEagerHandler G H (decaps pk dk) cStar) (A ⟨pk, cStar, kStar⟩)

omit [DecidableEq M] in
/-- A dispatcher whose random oracles are the calls of `oracle` and whose decapsulation interprets
`decaps` against `oracle` is `oracle` interpreting `romProgram`. -/
theorem dispatch_eq_interpret_romProgram {n : Type → Type} [Monad n] [LawfulMonad n]
    (oracle : (q : M ⊕ (Bool × M × CT)) → n (ROSpec M R CT K q))
    (decaps : CT → OracleComp (ROSpec M R CT K) (Option K)) (cStar : CT) (q : ROQuery M CT) :
    ROQuery.dispatch (fun m => oracle (.inl m)) (fun x => oracle (.inr x))
        (fun c => OracleComp.interpret oracle (decaps c)) cStar q =
      OracleComp.interpret oracle (romProgram decaps cStar q) := by
  cases q with
  | G _ | H _ => exact (OracleComp.interpret_query _ _).symm
  | decaps c => by_cases hc : c = cStar <;> simp [romProgram, hc]

omit [DecidableEq M] in
/-- Interpreting `decTM` against oracle calls runs it against the interpreted calls. -/
private theorem interpret_decTM {ι : Type} {spec : OracleSpec ι} {n : Type → Type}
    [Monad n] [LawfulMonad n] (oracle : (q : ι) → n (spec q))
    (P : ExplicitCoinPKE PK SK M R CT) (G : M → OracleComp spec R) (pk : PK) (sk : SK) (c : CT) :
    OracleComp.interpret oracle (decTM P G pk sk c) =
      decTM P (fun m => OracleComp.interpret oracle (G m)) pk sk c := by
  dsimp only [decTM]
  cases P.dec sk c <;> simp

omit [DecidableEq M] in
/-- Interpreting `decapsNotBotM` against oracle calls runs it against the interpreted calls. -/
theorem interpret_decapsNotBotM {ι : Type} {spec : OracleSpec ι} {n : Type → Type}
    [Monad n] [LawfulMonad n] (oracle : (q : ι) → n (spec q)) (S : Scheme PK SK M R CT K)
    (G : M → OracleComp spec R) (H : M × CT → OracleComp spec K)
    (dk : ImplicitSK PK SK M) (c : CT) :
    OracleComp.interpret oracle (S.decapsNotBotM G H dk c) =
      S.decapsNotBotM (fun m => OracleComp.interpret oracle (G m))
        (fun x => OracleComp.interpret oracle (H x)) dk c := by
  simp only [decapsNotBotM, OracleComp.interpret_bind, interpret_decTM]
  exact bind_congr fun m' => by cases m' <;> rfl

omit [DecidableEq M] in
/-- Interpreting `decapsBotM` against oracle calls runs it against the interpreted calls. -/
theorem interpret_decapsBotM {ι : Type} {spec : OracleSpec ι} {n : Type → Type}
    [Monad n] [LawfulMonad n] (oracle : (q : ι) → n (spec q)) (S : Scheme PK SK M R CT K)
    (G : M → OracleComp spec R) (H : M × CT → OracleComp spec K) (pk : PK) (sk : SK)
    (c : CT) :
    OracleComp.interpret oracle (S.decapsBotM G H pk sk c) =
      S.decapsBotM (fun m => OracleComp.interpret oracle (G m))
        (fun x => OracleComp.interpret oracle (H x)) pk sk c := by
  simp only [decapsBotM, OracleComp.interpret_bind, interpret_decTM]
  exact bind_congr fun m' => by cases m' <;> simp

/-- The joined cache represented by the two list caches of an `ROCache`. -/
private abbrev roTables (st : ROCache M R CT K) : RandomOracle.Cache (ROSpec M R CT K) :=
  RandomOracle.Cache.sum (RandomOracle.ofList st.gCache) (RandomOracle.ofList st.hCache)

/-- Each lazy oracle call, read on the joined cache, is a lazy call of the joined oracle. -/
private theorem eval_roHash_map_roTables (S : Scheme PK SK M R CT K)
    (q : M ⊕ (Bool × M × CT)) (st : ROCache M R CT K) :
    (ProbComp.eval (OracleComp.sumHandler (roHashG S.pke.sampleCoins) (roHashH S.sampleKey) q
        st)).map (fun z => (z.1, roTables z.2)) =
      RandomOracle.answer (OracleComp.sumHandler (fun _ => ProbComp.eval S.pke.sampleCoins)
        (fun _ => ProbComp.eval S.sampleKey)) q (roTables st) := by
  rcases q with m | x
  · rw [roTables, RandomOracle.answer_sum_inl]
    exact RandomOracle.eval_zoom_memoize_map ROCache.gCache (fun st c => { st with gCache := c })
      S.pke.sampleCoins m st (fun r => r) roTables
      (fun c => RandomOracle.Cache.sum c (RandomOracle.ofList st.hCache)) (fun _ => rfl)
  · rw [roTables, RandomOracle.answer_sum_inr]
    exact RandomOracle.eval_zoom_memoize_map ROCache.hCache (fun st c => { st with hCache := c })
      S.sampleKey x st (fun k => k) roTables
      (fun c => RandomOracle.Cache.sum (RandomOracle.ofList st.gCache) c) (fun _ => rfl)

/-- Running a program under `romHandler` has the law of completing both caches into tables `G` and
`H` and running it under `romEagerHandler`. -/
private theorem eval_run_romHandler_eq_eager [Fintype M] [Finite R] [Fintype CT] [Finite K]
    (S : Scheme PK SK M R CT K) (decaps : CT → OracleComp (ROSpec M R CT K) (Option K))
    (cStar : CT) {α : Type} (prog : OracleComp (ROResp (M := M) (CT := CT) R K) α)
    (st : ROCache M R CT K) :
    (ProbComp.eval ((OracleComp.interpret (S.romHandler decaps cStar) prog).run st)).map
        Prod.fst =
      (RandomOracle.complete (fun _ => ProbComp.eval S.pke.sampleCoins)
          (RandomOracle.ofList st.gCache)).bind fun G =>
        (RandomOracle.complete (fun _ => ProbComp.eval S.sampleKey)
            (RandomOracle.ofList st.hCache)).bind fun H =>
          OracleComp.interpret (romEagerHandler G H decaps cStar) prog := by
  simp only [← OracleComp.interpret_interpret]
  rw [RandomOracle.eval_run_interpret_eq_complete_bind
      (OracleComp.sumHandler (fun _ => ProbComp.eval S.pke.sampleCoins)
        (fun _ => ProbComp.eval S.sampleKey))
      (OracleComp.sumHandler (roHashG S.pke.sampleCoins) (roHashH S.sampleKey)) roTables
      S.eval_roHash_map_roTables,
    ← RandomOracle.bind_complete_sum]
  congr 1 with T : 1
  exact congrArg (OracleComp.interpret · _) (funext fun q => by cases q <;> rfl)

/-- **Eager/lazy equivalence for the ROM IND-CCA experiment**: for every key generation and
decapsulation program, the lazy experiment has the output distribution of the eager one. -/
theorem eval_romIndCcaExperiment_eq_eager [Fintype M] [Finite R] [Fintype CT] [Finite K]
    {DK : Type} (S : Scheme PK SK M R CT K) (keyGen : ProbComp (PK × DK))
    (decaps : PK → DK → CT → OracleComp (ROSpec M R CT K) (Option K))
    (A : ROAdversary PK M R CT K) (b : Bool) :
    ProbComp.eval (S.romIndCcaExperiment keyGen decaps A b) =
      S.eagerRomIndCcaExperiment keyGen decaps A b := by
  let dG : M → PMF R := fun _ => ProbComp.eval S.pke.sampleCoins
  let dH : Bool × M × CT → PMF K := fun _ => ProbComp.eval S.sampleKey
  dsimp only [romIndCcaExperiment]
  simp only [eagerRomIndCcaExperiment, coinTable, keyTable, encapsBot, encT, pmf_norm]
  congr 1; funext ⟨pk, dk⟩
  have hstep (mStar : M) (rStar : R) (kReal kRand : K) :
      (ProbComp.eval ((OracleComp.interpret
        (S.romHandler (decaps pk dk) (S.pke.encDet pk mStar rStar))
        (A ⟨pk, S.pke.encDet pk mStar rStar, if b then kRand else kReal⟩)).run
        { gCache := [(mStar, rStar)],
          hCache := [((false, mStar, S.pke.encDet pk mStar rStar), kReal)] })).bind
          (fun x => PMF.pure x.fst) =
      (pi (Function.update dG mStar (PMF.pure rStar))).bind fun G =>
        (pi (Function.update dH (false, mStar, S.pke.encDet pk mStar rStar)
            (PMF.pure kReal))).bind fun H =>
          OracleComp.interpret
            (romEagerHandler G H (decaps pk dk) (S.pke.encDet pk mStar rStar))
            (A ⟨pk, S.pke.encDet pk mStar rStar, if b then kRand else kReal⟩) := by
    change (ProbComp.eval _).map Prod.fst = _
    rw [eval_run_romHandler_eq_eager, RandomOracle.complete_ofList_singleton,
      RandomOracle.complete_ofList_singleton]
  simp only [hstep]
  pmf_hoist (ProbComp.eval S.sampleMsg)
  congr 1 with mStar : 1
  rw [← bind_pi_update dG mStar fun rStar G =>
    (pi dH).bind fun H => (ProbComp.eval S.sampleKey).bind fun kRand =>
      OracleComp.interpret (romEagerHandler G H (decaps pk dk) (S.pke.encDet pk mStar rStar))
        (A ⟨pk, S.pke.encDet pk mStar rStar,
          if b then kRand else H (false, mStar, S.pke.encDet pk mStar rStar)⟩)]
  congr 1 with rStar : 1
  pmf_hoist (pi (Function.update dG mStar (PMF.pure rStar)))
  congr 1 with G : 1
  rw [← bind_pi_update dH (false, mStar, S.pke.encDet pk mStar rStar) fun kReal H =>
    (ProbComp.eval S.sampleKey).bind fun kRand =>
      OracleComp.interpret (romEagerHandler G H (decaps pk dk) (S.pke.encDet pk mStar rStar))
        (A ⟨pk, S.pke.encDet pk mStar rStar, if b then kRand else kReal⟩)]
  congr 1 with kReal : 1
  exact PMF.bind_comm _ _ _

/-! #### The `FO-notbot` instance -/

omit [DecidableEq M] in
/-- `FO-notbot` decapsulation `decapsNotBotM` as a program over the random oracles. -/
def notBotDecaps (S : Scheme PK SK M R CT K) (dk : ImplicitSK PK SK M) (c : CT) :
    OracleComp (ROSpec M R CT K) (Option K) :=
  some <$> S.decapsNotBotM (fun m => OracleComp.query (spec := ROSpec M R CT K) (Sum.inl m))
    (fun x => OracleComp.query (spec := ROSpec M R CT K) (Sum.inr (false, x))) dk c

/-- `roHandler` is the lazy handler of `romProgram` with `FO-notbot` decapsulation. -/
theorem roHandler_eq_romHandler (S : Scheme PK SK M R CT K) (dk : ImplicitSK PK SK M)
    (cStar : CT) : S.roHandler dk cStar = S.romHandler (S.notBotDecaps dk) cStar :=
  funext fun q => Eq.trans (by simp only [roHandler, notBotDecaps, interp_norm,
    interpret_decapsNotBotM]) (dispatch_eq_interpret_romProgram _ _ cStar q)

omit [DecidableEq M] in
/-- `eagerHandler` is the eager handler of `romProgram` with `FO-notbot` decapsulation. -/
theorem eagerHandler_eq_romEagerHandler (S : Scheme PK SK M R CT K) (G : M → R)
    (H : Bool × M × CT → K) (dk : ImplicitSK PK SK M) (cStar : CT) :
    S.eagerHandler G H dk cStar = romEagerHandler G H (S.notBotDecaps dk) cStar := by
  funext q
  refine Eq.trans ?_ (dispatch_eq_interpret_romProgram _ _ cStar q)
  simp only [eagerHandler, notBotDecaps, interp_norm, interpret_decapsNotBotM]
  congr 1 with c : 1
  change _ = some <$> S.decapsNotBotM (m := PMF) (pure ∘ G) (pure ∘ fun mc => H (false, mc)) dk c
  rw [decapsNotBotM_pure, map_pure]; rfl

/-- `roIndCcaGame` is the ROM IND-CCA experiment of `FO-notbot`. -/
@[simp] theorem romIndCcaExperiment_notBot (S : Scheme PK SK M R CT K)
    (A : ROAdversary PK M R CT K) (b : Bool) :
    S.romIndCcaExperiment S.keyGenNotBot (fun _ dk => S.notBotDecaps dk) A b =
      S.roIndCcaGame A b := by
  simp only [romIndCcaExperiment, roIndCcaGame, roHandler_eq_romHandler]

omit [DecidableEq M] in
/-- `eagerIndCcaGame` is the eager ROM IND-CCA experiment of `FO-notbot`. -/
@[simp] theorem eagerRomIndCcaExperiment_notBot [Fintype M] [Finite R] [Fintype CT] [Finite K]
    (S : Scheme PK SK M R CT K) (A : ROAdversary PK M R CT K) (b : Bool) :
    S.eagerRomIndCcaExperiment S.keyGenNotBot (fun _ dk => S.notBotDecaps dk) A b =
      S.eagerIndCcaGame A b := by
  simp only [eagerRomIndCcaExperiment, eagerIndCcaGame, encapsNotBot,
    eagerHandler_eq_romEagerHandler]

/-- **Eager/lazy equivalence for the `FO-notbot` ROM IND-CCA game**: evaluating the executable
lazy-cached game `S.roIndCcaGame A b` yields the exact same output distribution as the eager
random-oracle game `S.eagerIndCcaGame A b`. -/
theorem eval_roIndCcaGame_eq_eagerIndCcaGame [Fintype M] [Finite R] [Fintype CT] [Finite K]
    (S : Scheme PK SK M R CT K) (A : ROAdversary PK M R CT K) (b : Bool) :
    ProbComp.eval (S.roIndCcaGame A b) = S.eagerIndCcaGame A b := by
  simpa using S.eval_romIndCcaExperiment_eq_eager S.keyGenNotBot (fun _ dk => S.notBotDecaps dk) A b

/-- The ROM IND-CCA advantage of a deterministic adversary `A` against `FO-notbot` equals the
distinguishing advantage between `S.eagerIndCcaGame A false` and `S.eagerIndCcaGame A true`. -/
theorem indCcaRomAdvantage_eq_eager [Fintype M] [Finite R] [Fintype CT] [Finite K]
    (S : Scheme PK SK M R CT K) (A : ROAdversary PK M R CT K) :
    S.indCcaRomAdvantage (.ofDeterministic A) =
      Game.advantage (S.eagerIndCcaGame A false) (S.eagerIndCcaGame A true) := by
  simp only [indCcaRomAdvantage, Experiment.advantage, RandomizedROAdversary.play_ofDeterministic,
    eval_roIndCcaGame_eq_eagerIndCcaGame]

/-! ### Section 3: The One-Wayness Experiment and the IND-CPA Reduction -/

omit [DecidableEq CT] in
/-- Forward support implication for `simHashG`: either a cache hit leaving `st` unchanged, or a
fresh supported coin prepended to `gCache`. -/
theorem mem_support_simHashG {sampleCoins : ProbComp R} {m : M} {st : SimState M R CT K}
    {z : R × SimState M R CT K} (hz : z ∈ (ProbComp.eval (simHashG sampleCoins m st)).support) :
    (st.gCache.lookup m = some z.1 ∧ z.2 = st) ∨
    (st.gCache.lookup m = none ∧ z.1 ∈ (ProbComp.eval sampleCoins).support ∧
      z.2 = { st with gCache := (m, z.1) :: st.gCache }) := by
  supp_cases hz [simHashG, RandomOracle.eval_zoomStateT_memoize] with ⟨⟨r, c'⟩, hc', rfl⟩
  rcases (RandomOracle.mem_support_memoize_iff _ _ _ _).mp hc' with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · left; dsimp only at h1 h2 ⊢; subst h2; exact ⟨h1, rfl⟩
  · right; dsimp only at h1 h2 h3 ⊢; subst h3; exact ⟨h1, h2, rfl⟩

omit [DecidableEq CT] in
/-- A supported transition of `simHashG` records its answer, keeps old `gCache` entries, and leaves
`hqCache` unchanged. -/
theorem simHashG_support {sampleCoins : ProbComp R} {m : M} {st : SimState M R CT K}
    {z : R × SimState M R CT K} (hz : z ∈ (ProbComp.eval (simHashG sampleCoins m st)).support) :
    (m, z.1) ∈ z.2.gCache ∧ st.gCache ⊆ z.2.gCache ∧ z.2.hqCache = st.hqCache := by
  rcases mem_support_simHashG hz with ⟨hl, hst⟩ | ⟨-, -, hst⟩
  · obtain ⟨l₁, l₂, hlist, -⟩ := List.lookup_eq_some_iff.mp hl
    exact ⟨by simp [hst, hlist], by simp [hst], by simp [hst]⟩
  · exact ⟨by simp [hst], by simp [hst], by simp [hst]⟩

omit [DecidableEq CT] in
/-- A supported transition of `simHashG` adds at most one entry to `gCache`. -/
theorem simHashG_gCache_length_le (sampleCoins : ProbComp R) (m : M)
    (st : SimState M R CT K) (z : R × SimState M R CT K)
    (hz : z ∈ (ProbComp.eval (simHashG sampleCoins m st)).support) :
    z.snd.gCache.length ≤ st.gCache.length + 1 := by
  rcases mem_support_simHashG hz with ⟨-, hst⟩ | ⟨-, -, hst⟩ <;> simp [hst]

/-- A supported transition of `simHashHRaw` preserves `gCache`. -/
theorem simHashHRaw_gCache_eq (sampleKey : ProbComp K) (x : Bool × M × CT)
    (st : SimState M R CT K) (z : K × SimState M R CT K)
    (hz : z ∈ (ProbComp.eval (simHashHRaw sampleKey x st)).support) :
    z.snd.gCache = st.gCache := by
  supp_cases hz [simHashHRaw, RandomOracle.eval_zoomStateT_memoize] with ⟨_, -, rfl⟩
  rfl

omit [DecidableEq M] in
/-- A supported transition of `simHashHq` preserves `gCache`. -/
theorem simHashHq_gCache_eq (sampleKey : ProbComp K) (c : CT)
    (st : SimState M R CT K) (z : K × SimState M R CT K)
    (hz : z ∈ (ProbComp.eval (simHashHq sampleKey c st)).support) :
    z.snd.gCache = st.gCache := by
  supp_cases hz [simHashHq, RandomOracle.eval_zoomStateT_memoize] with ⟨_, -, rfl⟩
  rfl

/-- Each query `q` to `S.simFilterHandler d pk cStar` increases `gCache.length` by at most
`ROQuery.ghCost q`. -/
theorem simFilterHandler_gCache_length_le (S : Scheme PK SK M R CT K)
    (d : List (M × R) → CT → Bool) (pk : PK) (cStar : CT)
    (q : ROQuery M CT) (st : SimState M R CT K) (res : ROResp R K q) (st' : SimState M R CT K)
    (hmem : (res, st') ∈ (ProbComp.eval (S.simFilterHandler d pk cStar q st)).support) :
    st'.gCache.length ≤ st.gCache.length + q.ghCost := by
  rcases q with m | ⟨false | true, m, c⟩ | c <;>
    dsimp only [simFilterHandler, simFilterDispatch, simHashH, ROQuery.ghCost, ROQuery.dispatch]
      at hmem ⊢
  · exact simHashG_gCache_length_le S.pke.sampleCoins m st (res, st') hmem
  · supp_cases hmem [StateT.bind_apply] with ⟨⟨r, z_st⟩, hz, hmem₂⟩
    have hst : st'.gCache = z_st.gCache := by
      split_ifs at hmem₂
      exacts [simHashHq_gCache_eq S.sampleKey c z_st (res, st') hmem₂,
        simHashHRaw_gCache_eq S.sampleKey (false, m, c) z_st (res, st') hmem₂]
    exact hst ▸ simHashG_gCache_length_le S.pke.sampleCoins m st (r, z_st) hz
  · rw [simHashHRaw_gCache_eq S.sampleKey (true, m, c) st (res, st') hmem]
    exact Nat.le_add_right _ 1
  · by_cases hc : c = cStar
    · supp_cases hmem [hc, StateT.pure_apply]; exact le_rfl
    · cases hd : d st.gCache c
      · supp_cases hmem [hc, filterDecaps, hd, Bool.cond_false, StateT.pure_apply]; exact le_rfl
      · supp_cases hmem [hc, filterDecaps, hd, Bool.cond_true, StateT.bind_apply, StateT.pure_apply]
          with ⟨z, hz, ⟨-, rfl⟩⟩
        rw [simHashHq_gCache_eq S.sampleKey c st z hz]; omega

/-- Each query `q` to `S.simHandler pk cStar` increases `gCache.length` by at most
`ROQuery.ghCost q`. -/
theorem simHandler_gCache_length_le (S : Scheme PK SK M R CT K) (pk : PK) (cStar : CT)
    (q : ROQuery M CT) (st : SimState M R CT K) (res : ROResp R K q) (st' : SimState M R CT K)
    (hmem : (res, st') ∈ (ProbComp.eval (S.simHandler pk cStar q st)).support) :
    st'.gCache.length ≤ st.gCache.length + q.ghCost :=
  S.simFilterHandler_gCache_length_le (fun _ _ => true) pk cStar q st res st' hmem

/-- **The one-wayness experiment of the challenge hop**: draw a key pair and a message
`m ← S.sampleMsg`, encrypt `m` with fresh coins, and run the simulator of `simFilterHit` on the
encryption. The experiment outputs whether the simulator queried `G` at `m`. -/
def simFilterOwExperiment (S : Scheme PK SK M R CT K) (d : PK → List (M × R) → CT → Bool)
    (A : ROAdversary PK M R CT K) : Experiment := do
  let (pk, _) ← S.pke.keyGen
  let m ← S.sampleMsg
  let cStar ← S.pke.encrypt pk m
  S.simFilterHit d A pk m cStar

/-- With challenge bit `true`, the IND-CPA experiment of `romFilterCpaReduction d A` encrypts the
message that the reduction looks for, and the other message is never used: the experiment is the
one-wayness experiment of `A.run ω` for coins `ω ← A.coins`. -/
theorem eval_cpaExperiment_romFilterCpaReduction_true (S : Scheme PK SK M R CT K)
    (d : PK → List (M × R) → CT → Bool) (A : RandomizedROAdversary PK M R CT K) :
    ProbComp.eval
        (S.pke.toPKE.cpaExperiment (fun _ _ _ => true) (S.romFilterCpaReduction d A) true) =
      ProbComp.eval (A.coins >>= fun ω => S.simFilterOwExperiment d (A.run ω)) := by
  simp only [PKE.cpaExperiment, eval_lrExperiment, romFilterCpaReduction, ExplicitCoinPKE.toPKE,
    simFilterOwExperiment, MessagePair.select_true, ↓reduceIte, PMF.bind_const, pmf_norm]
  pmf_swap

/-- With challenge bit `false`, the IND-CPA experiment of `romFilterCpaReduction d A` encrypts
`m₀`, and the reduction looks for an independent uniform message `m₁`. The simulator caches at most
`qG + qH` messages, so the reduction outputs `true` with probability at most `(qG + qH) / |M|`. -/
theorem succProbability_romFilterCpaReduction_false_le [Fintype M] [Nonempty M]
    (S : Scheme PK SK M R CT K) (d : PK → List (M × R) → CT → Bool)
    (A : RandomizedROAdversary PK M R CT K) {qG qH : ℕ} (hq : A.QueryBounds qG qH)
    (hmsg : ProbComp.eval S.sampleMsg = PMF.uniformOfFintype M) :
    Pr[S.pke.toPKE.cpaExperiment (fun _ _ _ => true) (S.romFilterCpaReduction d A) false] ≤
      ((qG : ℝ) + qH) / Fintype.card M := by
  simp only [PKE.cpaExperiment, eval_lrExperiment, romFilterCpaReduction, ExplicitCoinPKE.toPKE,
    MessagePair.select_false, ↓reduceIte, pmf_norm]
  pmf_hoist (occ := 2) (ProbComp.eval S.sampleMsg)
  let runDist : PMF (Bool × SimState M R CT K) :=
    (ProbComp.eval S.pke.keyGen).bind fun keys =>
    (ProbComp.eval S.sampleMsg).bind fun m₀ =>
    (ProbComp.eval (S.pke.encrypt keys.1 m₀)).bind fun cStar =>
    (ProbComp.eval A.coins).bind fun ω =>
    (ProbComp.eval S.sampleKey).bind fun kStar =>
      (OracleComp.interpret (m := StateT (SimState M R CT K) PMF)
        (fun q st => ProbComp.eval (S.simFilterHandler (d keys.1) keys.1 cStar q st))
        (A.run ω ⟨keys.1, cStar, kStar⟩)).run {}
  have heq (m₁ : M) : ((ProbComp.eval S.pke.keyGen).bind fun keys =>
      (ProbComp.eval S.sampleMsg).bind fun m₀ =>
      (ProbComp.eval (S.pke.encrypt keys.1 m₀)).bind fun cStar =>
      (ProbComp.eval A.coins).bind fun ω =>
        ProbComp.eval (S.simFilterHit d (A.run ω) keys.1 m₁ cStar)) =
      runDist.map fun x => (x.2.gCache.lookup m₁).isSome := by
    simp only [runDist, simFilterHit, ProbComp.eval_bind, ProbComp.eval_pure,
      OracleComp.map_run_interpret ProbComp.isMonadHom_eval, PMF.map_bind]
    rfl
  have hcard (x) (hx : x ∈ runDist.support) :
      (Finset.univ.filter fun m => (x.2.gCache.lookup m).isSome = true).card ≤ qG + qH := by
    supp_cases hx [runDist] with ⟨keys, -, m₀, -, cStar, -, ω, -, kStar, -, hrun⟩
    have hlen := ((hq ω).ghCost ⟨keys.1, cStar, kStar⟩).measure_le
      (fun q st => ProbComp.eval (S.simFilterHandler (d keys.1) keys.1 cStar q st))
      (fun st : SimState M R CT K => st.gCache.length)
      (S.simFilterHandler_gCache_length_le (d keys.1) keys.1 cStar) hrun
    exact (RandomOracle.card_filter_lookup_isSome_le x.2.gCache).trans (by simpa using hlen)
  nth_rewrite 1 [hmsg]
  rw [PMF.bind_apply, tsum_fintype]
  ennreal_to_real
  simp only [heq, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    inv_mul_eq_div, ← Finset.sum_div, ← Nat.cast_add]
  gcongr
  exact sum_toReal_indicator_le runDist (fun x m => (x.2.gCache.lookup m).isSome) (qG + qH) hcard

/-- **One-wayness from IND-CPA** (the step `Pr[QUERY] ≤ …` of the proof of Theorem 3.2 of
[HofheinzHoevelmannsKiltz2017], for the two-world advantage): for uniform messages and an adversary
whose every coin value makes at most `qG` queries to `G` and `qH` queries to `H`, the averaged
one-wayness experiment is bounded by the two-stage IND-CPA advantage of the single reduction
`romFilterCpaReduction d A`:
`Pr[OW] ≤ Adv^{IND-CPA}(romFilterCpaReduction d A) + (qG + qH) / |M|`. -/
theorem succProbability_simFilterOwExperiment_le [Fintype M] [Nonempty M]
    (S : Scheme PK SK M R CT K) (d : PK → List (M × R) → CT → Bool)
    (A : RandomizedROAdversary PK M R CT K) {qG qH : ℕ}
    (hq : A.QueryBounds qG qH) (hmsg : ProbComp.eval S.sampleMsg = PMF.uniformOfFintype M) :
    Pr[A.coins >>= fun ω => S.simFilterOwExperiment d (A.run ω)] ≤
      (Experiment.advantage
          (S.pke.toPKE.cpaExperiment (fun _ _ _ => true) (S.romFilterCpaReduction d A) false)
          (S.pke.toPKE.cpaExperiment (fun _ _ _ => true) (S.romFilterCpaReduction d A) true) : ℝ) +
        ((qG : ℝ) + qH) / Fintype.card M := by
  rw [← eval_cpaExperiment_romFilterCpaReduction_true (S := S) d A, Experiment.advantage,
    Game.advantage_comm]
  exact sub_le_iff_le_add.mp (Game.sub_le_coe_advantage_of_le le_rfl
    (S.succProbability_romFilterCpaReduction_false_le d A hq hmsg))

/-- **Final FO IND-CCA assembly from per-coin game hops and one-wayness**: if for each coin value
`ω`, `game (A.run ω) b` is within `e₁` of `mid (A.run ω) b` for both bits `b`, and the challenge
hop on `mid` is bounded by `e₂ + 2 · Pr[simFilterOwExperiment d (A.run ω)]`, then averaging over
`A.coins` and applying `succProbability_simFilterOwExperiment_le` yields the IND-CCA bound in terms
of the two-stage CPA advantage of `romFilterCpaReduction d A`. -/
theorem indCcaAdvantage_le_of_simFilter [Fintype M] [Nonempty M]
    (S : Scheme PK SK M R CT K) (game : ROAdversary PK M R CT K → Bool → ProbComp Bool)
    (mid : ROAdversary PK M R CT K → Bool → Game) (d : PK → List (M × R) → CT → Bool)
    (A : RandomizedROAdversary PK M R CT K) {qG qH : ℕ} (hq : A.QueryBounds qG qH)
    (hmsg : ProbComp.eval S.sampleMsg = PMF.uniformOfFintype M) {e₁ e₂ : ℝ}
    (hside : ∀ ω b, (Game.advantage (ProbComp.eval (game (A.run ω) b)) (mid (A.run ω) b) : ℝ) ≤ e₁)
    (hmid : ∀ ω, (Game.advantage (mid (A.run ω) false) (mid (A.run ω) true) : ℝ) ≤
      e₂ + 2 * Pr[S.simFilterOwExperiment d (A.run ω)])
    (he : 0 ≤ 2 * e₁ + e₂) :
    (Experiment.advantage (A.play game false) (A.play game true) : ℝ) ≤
      2 * (Experiment.advantage
          (S.pke.toPKE.cpaExperiment (fun _ _ _ => true) (S.romFilterCpaReduction d A) false)
          (S.pke.toPKE.cpaExperiment (fun _ _ _ => true) (S.romFilterCpaReduction d A) true) : ℝ) +
        2 * ((qG : ℝ) + qH) / Fintype.card M + (2 * e₁ + e₂) := by
  have hcoin (ω : A.Coins) :
      (Experiment.advantage (game (A.run ω) false) (game (A.run ω) true) : ℝ) ≤
        (2 * e₁ + e₂) + 2 * Pr[S.simFilterOwExperiment d (A.run ω)] :=
    (Game.advantage_four_le (fun b => ProbComp.eval (game (A.run ω) b)) (mid (A.run ω))
      (hside ω false) (hmid ω) (hside ω true)).trans_eq (by ring)
  have hmix := A.advantage_play_le game (S.simFilterOwExperiment d) he hcoin
  have how := S.succProbability_simFilterOwExperiment_le d A hq hmsg
  linarith [mul_div_assoc (2 : ℝ) ((qG : ℝ) + qH) (Fintype.card M)]

end Scheme

end Cslib.Crypto.Protocols.FujisakiOkamoto
