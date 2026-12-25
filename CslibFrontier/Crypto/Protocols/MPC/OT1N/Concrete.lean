/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.DPi
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.Composition.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.GMW.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.OT1N
public import CslibFrontier.Crypto.Protocols.MPC.RabinOT.ToOT
public import CslibFrontier.Languages.Probabilistic.Rational
import CslibFrontier.Computability.Probabilistic.Sampling.BitString
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.Exp
import CslibFrontier.Crypto.Protocols.MPC.WorldPerturbation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible

/-!
# Concrete Security, Perturbations, and Separations for 1-out-of-$N$ Oblivious Transfer

This module develops resource-indexed `Game.IndistinguishableWithin` bounds, Rabin-OT-hybrid
and setup-averaged plain-model fair-coin DDH-OT compilations, and tightness/necessity separations
for the Brassard–Crépeau–Robert 1-out-of-`(k + 2)` OT reduction `bcrOT1NProtocol k M`
(`CslibFrontier/Crypto/Protocols/MPC/OT1N.lean`):

1. **Oracle-world perturbation and statistical `otSpec` compilation (`M` any finite additive
   abelian group `[AddCommGroup (M n)] [Fintype (M n)]`):**
   * `bcrOT1N_worldPerturbation_indistinguishableWithin`: substituting any world `W n` within
     per-call `CloseTo` statistical distance `δ n` of `otWorld (M n)` yields concrete
     semi-honest advantage at most `(k n + 1) * δ n` against `ot1NFunctionality (k n + 2) (M n)`
     for every static coalition `I`.
   * `bcrOT1NCompose_indistinguishableWithin_of_statistical`: composing `bcrOT1NProtocol` with any
     statistically `ε n`-secure single-transfer protocol `Sub n` for coalition `I` yields
     advantage at most `(k n + 1) * ε n` over arbitrary `{Resource, Within}`.
2. **Rabin-OT-hybrid instantiation (`M = Bool`, `rabinOTWorld`):**
   * `bcrOT1NRabinOTProtocol`, `bcrOT1NRabinOTSim`, `oracleRounds_bcrOT1NRabinOTSchedule`,
     `bcrOT1NRabinOT_indistinguishableWithin`, and `negligible_bcrOT1NRabinOT_advantage`:
     replacing each `otSpec Bool` call with `crepeauOTProtocol r` compiles 1-out-of-`(k + 2)` bit
     OT to `3 * r * (k + 1)` Rabin-OT calls in the ideal memoryless Rabin-OT-hybrid model
     `rabinOTWorld` with advantage at most `(k + 1) * (2 * exp (-r / 6))` (trivial `≥ 2` at
     `r = 0`), negligible in `r`.
3. **Setup-averaged plain-model Fair-Coin DDH-OT compilation (`M = Bool`, `noOracleWorld`):**
   * `bcrOT1NDDHProbProtocol` and `bcrOT1NDDHProbSim`: composes `bcrOT1NProtocol k Bool` with
     `bitOTOfGroupOT (F.generator d)` and `F.ddhOTProbProtocol nSec d` down to `noOracleWorld`.
   * `bcrOT1NDDHProb_of_ddhControlWithin`: concrete finite-control transfer from
     `F.WithinDDHControl` (`εDDH`) to `WithinOT1NDDHControl` with error upper bound
     `bcrOT1NDDHConcreteBound I k εDDH nSec (samplePrepareControlProfile ...)`, matching exact
     `0` at `I = ∅` and `I = Finset.univ`, `(k + 1) * (2 / 2 ^ nSec)` at `I = {0}`, and
     `(k + 1) * εDDH + (k + 1) * (14 / 2 ^ nSec)` at `I = {1}`.
   * `bcrOT1NDDHProb_sender_indistinguishableWithin`, `negligible_bcrOT1NDDHProb_sender`, and
     `bcrOT1NDDHProb_trivialCoalition_indistinguishableWithin`: unconditional `{0}` statistical
     and `{∅, Finset.univ}` `0`-error bounds without `DDH`.
   * `bcrOT1NDDHProb_negligible_of_ddh` and `bcrOT1NDDHProb_negligible_of_ddhControlWithin`:
     step-level asymptotic `setupSemiHonestAdvantage` bounds for fixed `k` under `F.DDH setup` and
     negligible finite-control `DDH`.
4. **Tightness and necessity separations:**
   * `bcrZeroMaskOT1NProtocol` and `not_bcrZeroMaskOT1N_indistinguishableWithin`: dropping the
     sender's random masks (`k + 1 ≥ 1` masks, `k + 2` OT rounds, `N = k + 3` messages) leaks
     `m 1` on `idx = 0` for any `[AddCommGroup M] [Nontrivial M]`, giving advantage `≥ 1 / 2`
     against every simulator family.
   * `advantage_bcrOT1N_bitOTOfGroupOT_zero_eq_one` and
     `not_bcrOT1N_bitOTOfGroupOT_zero_indistinguishableWithin`: using zero generator `(0 : G)`
     gives exact advantage `1` against every coalition and every simulator family.
   * `otBiasedWorld`, `closeTo_otWorld_otBiasedWorld`, `advantage_bcrOT1N_otBiasedWorld_eq`, and
     `not_bcrOT1N_otBiasedWorld_indistinguishableWithin_of_lt`: an `otWorld Bool` perturbation of
     upper-bound `CloseTo` distance `Real.toNNReal δ` (`δ : ℚ`, arbitrary in
     `closeTo_otWorld_otBiasedWorld`, `δ ≤ 1` in the advantage equality) yields exact advantage
     `Real.toNNReal δ`, matching the `(k + 1) * δ` perturbation bound tightly at `k = 0` and
     providing a `δ` lower bound for all `k` (without claiming tightness of `k + 1` for `k ≥ 1`).

## Scope and modeling boundaries

* All four sections quantify over unrestricted `noncomputable` `ProbComp` coalition simulators
  (`bcrOT1NSim`, `crepeauOTSim`, `bcrOT1NDDHProbSim`), with **no** `IsPPTOn` efficiency witness for
  simulators. Section 4 refutations universally quantify over all `CoalitionSimulator`s /
  `ℕ → CoalitionSimulator` sequences, which strengthens those separations.
* Section 3 proves step-level concrete and asymptotic `setupSemiHonestAdvantage` bounds for a
  **fixed** `k : ℕ`, a deterministic `ComputableInPolyTime` input family `x`, and an arbitrary
  (not necessarily efficiently samplable) `setup : ℕ → PMF F.Desc` — not uniform
  `ProtocolFamily.SemiHonestSecure` or `SemiHonestWithin` (tracked under `#1212`, `#5293`, and
  `#11047`). Existential glue constants `(kGlue, sGlue, c, dGlue)` are independent of
  `(setup, εDDH, nSec, B, D)` and round `j` and quantified ahead of `(setup, εDDH, hDDH)`, though
  non-uniform in `k` (via `ComputableInPolyTime.of_finite`) and dependent on `(F, k, I, x)`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.bcrOT1NRabinOTProtocol`,
  `Cslib.Crypto.Protocols.MPC.bcrOT1NRabinOTSim`
* `Cslib.Crypto.Protocols.MPC.bcrOT1NInEnc`, `Cslib.Crypto.Protocols.MPC.bcrOT1NCoinsEnc`,
  `Cslib.Crypto.Protocols.MPC.bcrOT1NOutEnc`, `Cslib.Crypto.Protocols.MPC.bcrOT1NOuterMsgEnc`
* `Cslib.Crypto.Protocols.MPC.bcrOT1NDDHProbProtocol`,
  `Cslib.Crypto.Protocols.MPC.bcrOT1NDDHProbSim`,
  `Cslib.Crypto.Protocols.MPC.bcrOT1NDDHConcreteBound`,
  `Cslib.Crypto.Protocols.MPC.WithinOT1NDDHControl`
* `Cslib.Crypto.Protocols.MPC.bcrZeroMaskOT1NProtocol`,
  `Cslib.Crypto.Protocols.MPC.bcrZeroMaskTestDist`
* `Cslib.Crypto.Protocols.MPC.bcrZeroGenInput`, `Cslib.Crypto.Protocols.MPC.bcrOutBitDist`
* `Cslib.Crypto.Protocols.MPC.otBiasedWorld`

## Main results

* `Cslib.Crypto.Protocols.MPC.bcrOT1N_worldPerturbation_indistinguishableWithin`
* `Cslib.Crypto.Protocols.MPC.bcrOT1NCompose_indistinguishableWithin_of_statistical`
* `Cslib.Crypto.Protocols.MPC.oracleRounds_bcrOT1NRabinOTSchedule`,
  `Cslib.Crypto.Protocols.MPC.bcrOT1NRabinOT_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.negligible_bcrOT1NRabinOT_advantage`
* `Cslib.Crypto.Protocols.MPC.bcrOT1NDDHProb_of_ddhControlWithin`,
  `Cslib.Crypto.Protocols.MPC.bcrOT1NDDHProb_sender_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.negligible_bcrOT1NDDHProb_sender`,
  `Cslib.Crypto.Protocols.MPC.bcrOT1NDDHProb_trivialCoalition_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.bcrOT1NDDHProb_negligible_of_ddh`,
  `Cslib.Crypto.Protocols.MPC.bcrOT1NDDHProb_negligible_of_ddhControlWithin`
* `Cslib.Crypto.Protocols.MPC.not_bcrZeroMaskOT1N_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.advantage_bcrOT1N_bitOTOfGroupOT_zero_eq_one`,
  `Cslib.Crypto.Protocols.MPC.not_bcrOT1N_bitOTOfGroupOT_zero_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.closeTo_otWorld_otBiasedWorld`,
  `Cslib.Crypto.Protocols.MPC.advantage_bcrOT1N_otBiasedWorld_eq`,
  `Cslib.Crypto.Protocols.MPC.not_bcrOT1N_otBiasedWorld_indistinguishableWithin_of_lt`

## References

Background references; no theorem here is presented as a cited result:

* [G. Brassard, C. Crépeau, and J.-M. Robert, *All-or-nothing disclosure of
  secrets*][BrassardCrepeauRobert1987], CRYPTO '86, LNCS 263, 1987.
* [C. Crépeau, *Equivalence Between Two Flavours of Oblivious Transfers*][Crepeau1988], CRYPTO '87,
  LNCS 293, Springer, 1988, pp. 350–354 (Rabin-OT-to-`otSpec Bool` background for Section 2).
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Cambridge University Press, 2004 (semi-honest sequential composition paradigm).
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Section 3.11 (Attack Game 3.3 and Definition 3.4, p. 82, for computational indistinguishability),
  Attack Game 10.6 / Definition 10.8 (pp. 410–411, for `DDH`), and Section 23.5.7 (for the
  fair-coin DDH oblivious transfer in `DDHOT.Family` and `DDHOT.Simulators`).
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib Cslib.Crypto Cslib.Probability Cslib.ProbComp
open _root_.Cslib.Crypto.Protocols.MPC.Composition
open Turing.MultiTapeTM Probability.ControlTime
open scoped ENNReal NNReal

/-! ### 1. Oracle-world perturbation and statistical `otSpec` compilation -/

/-- **Oracle-world perturbation bound for `bcrOT1NProtocol`**: any world `W n` within `δ n`
statistical distance per OT call induces semi-honest advantage at most `(k n + 1) * δ n`. -/
theorem bcrOT1N_worldPerturbation_indistinguishableWithin {Resource : Type*} (k : ℕ → ℕ)
    (M : ℕ → Type) [∀ n, AddCommGroup (M n)] [∀ n, Fintype (M n)]
    (W : (n : ℕ) → MultiOracleWorld (otSpec (M n))) (δ : ℕ → ℝ≥0)
    (hclose : ∀ n op q, CloseTo (ProbComp.eval (otWorld (M n) op q))
      (ProbComp.eval (W n op q)) (δ n : ℝ≥0∞))
    (I : Finset (Fin 2)) (x : (n : ℕ) → (i : Fin 2) → (ot1NSpec (k n + 2) (M n)).Query () i)
    (Within : ℕ → Resource →
      ((n : ℕ) →
        ((i : I) → PartyView ((ot1NSpec (k n + 2) (M n)).Query ()) (BCRCoins (k n) (M n))
          (seqBatchOTSchedule (k n + 1) (M n)) i) ×
        ((i : Fin 2) → (ot1NSpec (k n + 2) (M n)).Answer () i) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun n => ot1NFunctionality (k n + 2) (M n)) (fun _ => I)
        (fun n => bcrOT1NSim (k n) (M n) I) x)
      (composeOuterRealGame (fun n => bcrOT1NProtocol (k n) (M n)) W (fun _ => I) x)
      Within (fun n _ => ((k n + 1 : ℕ) : ℝ≥0) * δ n) := by
  intro n _ D _
  rw [composeOuterIdealGame, composeOuterRealGame]
  change semiHonestAdvantage (bcrOT1NProtocol (k n) (M n)) (W n)
    (ot1NFunctionality (k n + 2) (M n)) I (bcrOT1NSim (k n) (M n) I) (x n) (D n) ≤ _
  have h0 : semiHonestAdvantage (bcrOT1NProtocol (k n) (M n)) (otWorld (M n))
      (ot1NFunctionality (k n + 2) (M n)) I (bcrOT1NSim (k n) (M n) I) (x n) (D n) = 0 :=
    (perfectSemiHonestPrivate_bcrOT1N (k n) (M n)).semiHonestAdvantage_eq_zero I (x n) (D n)
  have hle := semiHonestAdvantage_le_add_mul_of_oracleCloseTo (bcrOT1NProtocol (k n) (M n))
    (otWorld (M n)) (W n) (ot1NFunctionality (k n + 2) (M n)) I (bcrOT1NSim (k n) (M n) I)
    (x n) (D n) (hclose n)
  rw [h0, zero_add, oracleRounds_seqBatchOTSchedule] at hle
  exact hle

/-- **Statistical single-transfer substitution for `bcrOT1NProtocol`**: when every test against
`Sub n` for coalition `I` has semi-honest advantage at most `ε n`, substituting `Sub n` yields
`Game.IndistinguishableWithin` advantage at most `(k n + 1) * ε n`. -/
theorem bcrOT1NCompose_indistinguishableWithin_of_statistical {Resource : Type*}
    {spec₂ : ℕ → MultiOracleSpec} {sc₂ : (n : ℕ) → Schedule 2 (spec₂ n)}
    {Coins₂ : (n : ℕ) → Fin 2 → Type} (k : ℕ → ℕ) (M : ℕ → Type) [∀ n, AddCommGroup (M n)]
    [∀ n, Fintype (M n)] (W₂ : (n : ℕ) → MultiOracleWorld (spec₂ n))
    (Sub : (n : ℕ) → Protocol 2 (spec₂ n) (sc₂ n) (OTIn (M n)) (Coins₂ n) (OTOut (M n)))
    (S₂ : (n : ℕ) → (J : Finset (Fin 2)) →
      CoalitionSimulator (sc₂ n) (OTIn (M n)) (Coins₂ n) (OTOut (M n)) J)
    (I : Finset (Fin 2)) (x : (n : ℕ) → (i : Fin 2) → (ot1NSpec (k n + 2) (M n)).Query () i)
    (ε : ℕ → ℝ≥0)
    (hε : ∀ n q d,
      semiHonestAdvantage (Sub n) (W₂ n) (otFunctionality (M n)) I (S₂ n I) q d ≤ ε n)
    (Within : ℕ → Resource →
      ((n : ℕ) →
        ((i : I) → PartyView ((ot1NSpec (k n + 2) (M n)).Query ())
          (Schedule.ComposedCoins (fun _ => Coins₂ n) (BCRCoins (k n) (M n))
            (seqBatchOTSchedule (k n + 1) (M n)))
          (Schedule.compose (fun _ => sc₂ n) (seqBatchOTSchedule (k n + 1) (M n))) i) ×
        ((i : Fin 2) → (ot1NSpec (k n + 2) (M n)).Answer () i) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (composeIdealGame (fun n => bcrOT1NProtocol (k n) (M n))
        (fun n => ot1NFunctionality (k n + 2) (M n)) (fun _ => I)
        (fun n => bcrOT1NSim (k n) (M n)) (fun n _ => S₂ n) x)
      (composeRealGame (fun n => bcrOT1NProtocol (k n) (M n)) W₂ (fun n _ => Sub n)
        (fun _ => I) x)
      Within (fun n _ => ((k n + 1 : ℕ) : ℝ≥0) * ε n) := by
  intro n _ D _
  rw [composeIdealGame, composeRealGame]
  change semiHonestAdvantage ((bcrOT1NProtocol (k n) (M n)).compose fun _ => Sub n) (W₂ n)
    (ot1NFunctionality (k n + 2) (M n)) I
    (composeSim (bcrOT1NProtocol (k n) (M n)) (bcrOT1NSim (k n) (M n) I) fun _ => S₂ n)
    (x n) (D n) ≤ _
  have hle := semiHonestAdvantage_compose_le_replacementBound (bcrOT1NProtocol (k n) (M n))
    (otWorld (M n)) (W₂ n) (ot1NFunctionality (k n + 2) (M n)) I (bcrOT1NSim (k n) (M n) I)
    (fun _ => Sub n) (fun _ => S₂ n) (x n) (D n)
  have h0 : semiHonestAdvantage (bcrOT1NProtocol (k n) (M n)) (otWorld (M n))
      (ot1NFunctionality (k n + 2) (M n)) I (bcrOT1NSim (k n) (M n) I) (x n)
      (composeDistinguisher (bcrOT1NProtocol (k n) (M n)) (fun _ => S₂ n) I (x n) (D n)) = 0 :=
    (perfectSemiHonestPrivate_bcrOT1N (k n) (M n)).semiHonestAdvantage_eq_zero I (x n) _
  rw [h0, ENNReal.coe_zero, zero_add] at hle
  have hrep :
      (∑' c₁, ProbComp.eval (OracleComp.pi (bcrOT1NProtocol (k n) (M n)).sampleCoins) c₁ *
        replacementBound (otWorld (M n)) (W₂ n) (fun _ => Sub n) (fun _ => S₂ n) I
          (bcrOT1NProtocol (k n) (M n)).steps (fun i => (x n i, c₁ i))
          (fun res => D n (fun i : I =>
            ⟨x n i.val, (c₁ i.val, (res.1 i).1), (res.1 i).2⟩, res.2))) ≤
      ((k n + 1 : ℕ) : ℝ≥0∞) * (ε n : ℝ≥0∞) :=
    PMF.tsum_mul_le_of_forall_le _ fun c₁ =>
      replacementBound_seqOTSteps_le (W₂ n) (Sub n) (S₂ n) I (ε n : ℝ≥0∞)
        (fun q d => ENNReal.coe_le_coe.mpr (hε n q d)) (k n + 1) bcrQuery bcrOutput
        (fun i => (x n i, c₁ i)) _
  exact ENNReal.coe_le_coe.mp
    (hle.trans (by simpa [ENNReal.coe_mul, ENNReal.coe_natCast] using hrep))

/-! ### 2. Rabin-OT-hybrid instantiation (`M = Bool`, `rabinOTWorld`) -/

/-- 1-out-of-`(k + 2)` bit OT compiled to `rabinOTWorld` via `crepeauOTProtocol r`. -/
@[expose] noncomputable def bcrOT1NRabinOTProtocol (k r : ℕ) :=
  (bcrOT1NProtocol k Bool).compose fun _ => crepeauOTProtocol r

/-- Composed coalition simulator for `bcrOT1NRabinOTProtocol k r`. -/
@[expose] noncomputable def bcrOT1NRabinOTSim (k r : ℕ) (I : Finset (Fin 2)) :=
  composeSim (bcrOT1NProtocol k Bool) (bcrOT1NSim k Bool I) fun _ => crepeauOTSim r

/-- `bcrOT1NRabinOTProtocol k r` makes `3 * r * (k + 1)` Rabin-OT oracle calls. -/
theorem oracleRounds_bcrOT1NRabinOTSchedule (k r : ℕ) :
    (Schedule.compose (fun _ => crepeauOTSchedule r) (seqBatchOTSchedule (k + 1) Bool)).oracleRounds
      = 3 * r * (k + 1) := by
  rw [Schedule.oracleRounds_compose_const _ _ (3 * r)
      (fun _ => oracleRounds_crepeauOTSchedule r),
    oracleRounds_seqBatchOTSchedule]

/-- Concrete statistical `Game.IndistinguishableWithin` bound for `bcrOT1NRabinOTProtocol` in the
ideal Rabin-OT-hybrid model `rabinOTWorld`: `(k n + 1) * (2 * exp (-r n / 6))` over arbitrary
`{Resource, Within}` (at `r n = 0` the bound is `≥ 2` and holds trivially). -/
theorem bcrOT1NRabinOT_indistinguishableWithin {Resource : Type*} (k r : ℕ → ℕ)
    (I : Finset (Fin 2))
    (x : (n : ℕ) → (i : Fin 2) → (ot1NSpec (k n + 2) Bool).Query () i)
    (Within : ℕ → Resource →
      ((n : ℕ) →
        ((i : I) → PartyView ((ot1NSpec (k n + 2) Bool).Query ())
          (Schedule.ComposedCoins (fun _ => CrepeauCoins (r n)) (BCRCoins (k n) Bool)
            (seqBatchOTSchedule (k n + 1) Bool))
          (Schedule.compose (fun _ => crepeauOTSchedule (r n))
            (seqBatchOTSchedule (k n + 1) Bool)) i) ×
        ((i : Fin 2) → (ot1NSpec (k n + 2) Bool).Answer () i) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun n => ot1NFunctionality (k n + 2) Bool) (fun _ => I)
        (fun n => bcrOT1NRabinOTSim (k n) (r n) I) x)
      (composeOuterRealGame (fun n => bcrOT1NRabinOTProtocol (k n) (r n))
        (fun _ => rabinOTWorld) (fun _ => I) x)
      Within
      (fun n _ => ((k n + 1 : ℕ) : ℝ≥0) * Real.toNNReal (2 * Real.exp (-(r n : ℝ) / 6))) := by
  refine bcrOT1NCompose_indistinguishableWithin_of_statistical k (fun _ => Bool)
    (fun _ => rabinOTWorld) (fun n => crepeauOTProtocol (r n)) (fun n => crepeauOTSim (r n)) I x
    (fun n => Real.toNNReal (2 * Real.exp (-(r n : ℝ) / 6))) (fun n q d => ?_) Within
  exact NNReal.coe_le_coe.mp <|
    (semiHonestAdvantage_crepeauOT_le (r n) I q d).trans_eq
      (Real.coe_toNNReal _ (by positivity)).symm

/-- Asymptotic statistical negligibility in `r` for `bcrOT1NRabinOTProtocol k r` in `rabinOTWorld`,
for fixed `k` and arbitrary input and distinguisher families `x` and `D`. -/
theorem negligible_bcrOT1NRabinOT_advantage (k : ℕ) (I : Finset (Fin 2))
    (x : ℕ → (i : Fin 2) → (ot1NSpec (k + 2) Bool).Query () i)
    (D : (r : ℕ) →
      ((i : I) → PartyView ((ot1NSpec (k + 2) Bool).Query ())
        (Schedule.ComposedCoins (fun _ => CrepeauCoins r) (BCRCoins k Bool)
          (seqBatchOTSchedule (k + 1) Bool))
        (Schedule.compose (fun _ => crepeauOTSchedule r) (seqBatchOTSchedule (k + 1) Bool)) i) ×
      ((i : Fin 2) → (ot1NSpec (k + 2) Bool).Answer () i) → ProbComp Bool) :
    Negligible fun r =>
      semiHonestAdvantage (bcrOT1NRabinOTProtocol k r) rabinOTWorld (ot1NFunctionality (k + 2) Bool)
        I (bcrOT1NRabinOTSim k r I) (x r) (D r) := by
  have hle : ∀ r,
      semiHonestAdvantage (bcrOT1NRabinOTProtocol k r) rabinOTWorld
        (ot1NFunctionality (k + 2) Bool) I (bcrOT1NRabinOTSim k r I) (x r) (D r) ≤
      Real.toNNReal ((2 * ((k + 1 : ℕ) : ℝ)) * Real.exp (-(r : ℝ) / 6)) := fun r => by
    have hg := bcrOT1NRabinOT_indistinguishableWithin (fun _ => k) (fun m => m) I x
      (fun _ (_ : Unit) _ => True) r () D trivial
    dsimp only [composeOuterIdealGame, composeOuterRealGame] at hg
    change semiHonestAdvantage _ _ _ _ _ _ _ ≤ _ at hg
    refine hg.trans_eq ?_
    rw [← NNReal.coe_inj, NNReal.coe_mul, NNReal.coe_natCast,
      Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
    ring
  have hbound : Negligible fun r : ℕ =>
      Real.toNNReal ((2 * ((k + 1 : ℕ) : ℝ)) * Real.exp (-(r : ℝ) / 6)) :=
    negligible_toNNReal_mul_exp_neg_div _ (by norm_num : (0 : ℝ) < 6)
  negligible using hle

/-! ### 3. Plain-model Fair-Coin DDH-OT compilation (`M = Bool`, `noOracleWorld`) -/

/-- Canonical word encodings for inputs of `bcrOT1NProtocol k Bool`: raw unframed
`encBitString (k + 2)` (`k + 2` bits) at sender party `0` and unary `encFinEnum (Fin (k + 2))`
(`encUnary idx.val`) at receiver party `1`. -/
@[expose] def bcrOT1NInEnc (k : ℕ) :
    (i : Fin 2) → (ot1NSpec (k + 2) Bool).Query () i ↪ List Bool :=
  Fin.cases (motive := fun i => (ot1NSpec (k + 2) Bool).Query () i ↪ List Bool)
    (encBitString (k + 2)) (fun _ => encFinEnum (Fin (k + 2)))

/-- Canonical word encodings for private coins of `bcrOT1NProtocol k Bool`: raw unframed
`encBitString k` (`k` bits) at sender party `0` and `encUnit` at receiver party `1`. -/
@[expose] def bcrOT1NCoinsEnc (k : ℕ) : (i : Fin 2) → BCRCoins k Bool i ↪ List Bool :=
  Fin.cases (motive := fun i => BCRCoins k Bool i ↪ List Bool)
    (encBitString k) (fun _ => encUnit)

/-- Canonical word encodings for outputs of `bcrOT1NProtocol k Bool`: `encUnit` at sender party `0`
and `encBool` at receiver party `1`. -/
@[expose] def bcrOT1NOutEnc (k : ℕ) :
    (i : Fin 2) → (ot1NSpec (k + 2) Bool).Answer () i ↪ List Bool :=
  Fin.cases (motive := fun i => (ot1NSpec (k + 2) Bool).Answer () i ↪ List Bool)
    encUnit (fun _ => encBool)

/-- Canonical empty outer-message encodings for `seqBatchOTSchedule (k + 1) Bool`. -/
@[expose] def bcrOT1NOuterMsgEnc (k : ℕ) :
    (seqBatchOTSchedule (k + 1) Bool).OuterMessageEncodings :=
  Schedule.OuterMessageEncodings.ofReplicateOracle (spec := otSpec Bool) ()
    (Function.Embedding.refl (Fin 2)) (k + 1)

private theorem isPPTOn_bcrSampleCoins (k : ℕ) (i : Fin 2) :
    IsPPTOn encUnit (bcrOT1NCoinsEnc k i) (fun _ => (bcrOT1NProtocol k Bool).sampleCoins i) := by
  fin_cases i
  · exact isPPTOn_iff_encoded.mpr (ComputableInPolyTime.const k).uniformBitString
  · exact (ComputableInPolyTime.const ()).isPPTOn

private theorem finite_bcrState (k : ℕ) (i : Fin 2) :
    Finite ((ot1NSpec (k + 2) Bool).Query () i × BCRCoins k Bool i) := by
  rcases i with ⟨_ | _ | i, hi⟩
  · exact inferInstanceAs (Finite ((Fin (k + 2) → Bool) × (Fin k → Bool)))
  · exact inferInstanceAs (Finite (Fin (k + 2) × Unit))
  · omega

/-- Plain-model fair-coin DDH compilation of `bcrOT1NProtocol k Bool` over `PrimeOrderGroupFamily`
`F`. -/
@[expose] noncomputable def bcrOT1NDDHProbProtocol (F : PrimeOrderGroupFamily) (nSec : ℕ)
    (d : F.Desc) (k : ℕ) :=
  ((bcrOT1NProtocol k Bool).compose fun _ => bitOTOfGroupOT (F.generator d)).compose fun _ =>
    F.ddhOTProbProtocol nSec d

/-- Composed all-coalition simulator for `bcrOT1NDDHProbProtocol F nSec d k`. -/
@[expose] noncomputable def bcrOT1NDDHProbSim (F : PrimeOrderGroupFamily) (nSec : ℕ)
    (d : F.Desc) (k : ℕ) (I : Finset (Fin 2)) :=
  composeSim ((bcrOT1NProtocol k Bool).compose fun _ => bitOTOfGroupOT (F.generator d))
    (composeSim (bcrOT1NProtocol k Bool) (bcrOT1NSim k Bool I)
      fun _ => bitOTOfGroupOTSim (F.generator d))
    fun _ => F.ddhOTProbSimAll nSec d

/-- Coalition-dependent concrete error upper-bound surface for `bcrOT1NDDHProbProtocol` (exact `0`
at `∅` and `Finset.univ`, upper bound otherwise). -/
@[expose] noncomputable def bcrOT1NDDHConcreteBound (I : Finset (Fin 2)) (k : ℕ)
    (εDDH : ℕ → ControlProfile → ℝ≥0) (nSec : ℕ) (B : ControlProfile) : ℝ≥0 :=
  if I = {1} then
    ((k + 1 : ℕ) : ℝ≥0) * εDDH nSec B + ((k + 1 : ℕ) : ℝ≥0) * (14 / 2 ^ nSec)
  else if I = {0} then
    ((k + 1 : ℕ) : ℝ≥0) * (2 / 2 ^ nSec)
  else
    0

private theorem allReflOracleRounds_seqBatchOTSchedule (k : ℕ) (M : Type) :
    AllReflOracleRounds (seqBatchOTSchedule k M) :=
  allReflOracleRounds_replicate_refl (spec := otSpec M) k () (Function.Embedding.refl (Fin 2))
    fun _ => rfl

private theorem receiverOracleRounds_seqBatchOTSchedule_one (k : ℕ) :
    (receiverOracleRounds ({1} : Finset (Fin 2)) (seqBatchOTSchedule k Bool)).card = k := by
  have h := receiverOracleRounds_of_allReflOracleRounds
    (allReflOracleRounds_seqBatchOTSchedule k Bool) ({1} : Finset (Fin 2))
  simp [h, oracleRounds_seqBatchOTSchedule]

private theorem senderOracleRounds_seqBatchOTSchedule_one (k : ℕ) :
    senderOracleRounds ({1} : Finset (Fin 2)) (seqBatchOTSchedule k Bool) = ∅ := by
  have h := senderOracleRounds_of_allReflOracleRounds
    (allReflOracleRounds_seqBatchOTSchedule k Bool) ({1} : Finset (Fin 2))
  have hne : ({1} : Finset (Fin 2)) ≠ {0} := by decide
  simp [h, hne]

/-- Finite-control adversary predicate for `bcrOT1NDDHProbProtocol` (`WithinGMWControl`). -/
abbrev WithinOT1NDDHControl (F : PrimeOrderGroupFamily) (k : ℕ) (I : Finset (Fin 2)) :=
  WithinGMWControl F (bcrOT1NInEnc k) (bcrOT1NCoinsEnc k) (bcrOT1NOutEnc k)
    (bcrOT1NOuterMsgEnc k) I

private theorem bcrOT1N_bitOT_ideal_eq_real (F : PrimeOrderGroupFamily) (k : ℕ)
    (I : Finset (Fin 2)) (d : F.Desc) (x : (i : Fin 2) → (ot1NSpec (k + 2) Bool).Query () i) :
    (idealJoint (ot1NFunctionality (k + 2) Bool) I
      (composeSim (bcrOT1NProtocol k Bool) (bcrOT1NSim k Bool I)
        fun _ => bitOTOfGroupOTSim (F.generator d)) x).eval =
      ((bcrOT1NProtocol k Bool).compose fun _ => bitOTOfGroupOT (F.generator d)).realJoint
        (otWorld (F.Carrier d)) I x :=
  (perfectSemiHonestPrivate_bcrOT1N k Bool).compose
    (fun _ => perfectSemiHonestPrivate_bitOTOfGroupOT (F.generator_ne_zero d)) I x

private theorem bcrOT1NDDHProb_nonReceiver_le (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (nSec k : ℕ) {I : Finset (Fin 2)} (h1 : I ≠ {1})
    (x : ℕ → F.Desc → (i : Fin 2) → (ot1NSpec (k + 2) Bool).Query () i)
    (D : ℕ → (d : F.Desc) →
      ((i : I) → PartyView ((ot1NSpec (k + 2) Bool).Query ())
        (Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
          (Schedule.ComposedCoins (fun _ _ => Unit) (BCRCoins k Bool)
            (seqBatchOTSchedule (k + 1) Bool))
          (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d))
            (seqBatchOTSchedule (k + 1) Bool)))
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
          (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d))
            (seqBatchOTSchedule (k + 1) Bool))) i) ×
      ((i : Fin 2) → (ot1NSpec (k + 2) Bool).Answer () i) → ProbComp Bool) :
    setupSemiHonestAdvantage (setup nSec) (fun d => bcrOT1NDDHProbProtocol F nSec d k)
      (fun _ => noOracleWorld) (fun _ => ot1NFunctionality (k + 2) Bool) I
      (fun d => bcrOT1NDDHProbSim F nSec d k I) (x nSec) (D nSec) ≤
      if I = {0} then ((k + 1 : ℕ) : ℝ≥0) * (2 / 2 ^ nSec) else 0 := by
  have hbound := advantage_bind_compose_ddhOTProb_refl_le F setup nSec (k + 1)
    (fun d => (bcrOT1NProtocol k Bool).compose fun _ => bitOTOfGroupOT (F.generator d))
    (fun _ => ot1NFunctionality (k + 2) Bool) I
    (fun d => composeSim (bcrOT1NProtocol k Bool) (bcrOT1NSim k Bool I)
      fun _ => bitOTOfGroupOTSim (F.generator d))
    x (fun d _ => bcrOT1N_bitOT_ideal_eq_real F k I d (x nSec d))
    (fun d => by
      rw [Schedule.oracleRounds_compose_const _ _ 1 fun _ => oracleRounds_seqBatchOTSchedule 1 _,
        oracleRounds_seqBatchOTSchedule, one_mul])
    (fun d => allReflOracleRounds_compose (allReflOracleRounds_seqBatchOTSchedule (k + 1) Bool)
      fun _ => allReflOracleRounds_seqBatchOTSchedule 1 (F.Carrier d)) D
  simp only [h1, ↓reduceIte] at hbound
  exact hbound

/-- Fixed-`k`, deterministic-input, uncertified-`ProbComp`-simulator static semi-honest step toward
`#1212`, `#5293`, and `#11047` (falling short of `ProtocolFamily.SemiHonestWithin`, which remains
open): yields `(setup, εDDH)`-independent reduction constants `(kGlue, sGlue, c, dGlue)` (depending
opaquely on `(F, k, I, x)` via `otBoolStepsPolyTime_of_finite`) lifting any `F.WithinDDHControl`
bound `εDDH` to `WithinOT1NDDHControl F k I` across all four static coalitions
`I ∈ {∅, {0}, {1}, Finset.univ}` with uncertified `noncomputable` simulator `bcrOT1NDDHProbSim` and
zero constructed-reduction premises. -/
theorem bcrOT1NDDHProb_of_ddhControlWithin {F : PrimeOrderGroupFamily}
    (k : ℕ) (I : Finset (Fin 2))
    {x : ℕ → F.Desc → (i : Fin 2) → (ot1NSpec (k + 2) Bool).Query () i}
    (hx : ComputableInPolyTime (fun p : ℕ × F.Desc => x p.1 p.2)
      (encProd encUnary F.encDesc) (encDPi (bcrOT1NInEnc k))) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ {setup : ℕ → PMF F.Desc} {εDDH : ℕ → ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
          F.WithinDDHControl εDDH →
        Game.IndistinguishableWithin
          (gmwSetupIdealGame setup I (fun nSec d => bcrOT1NDDHProbSim F nSec d k I)
            (fun _ => ot1NFunctionality (k + 2) Bool) x)
          (gmwSetupRealGame setup (fun nSec d => bcrOT1NDDHProbProtocol F nSec d k)
            (fun _ => noOracleWorld) I x)
          (WithinOT1NDDHControl F k I)
          (fun nSec B => bcrOT1NDDHConcreteBound I k εDDH nSec
            (samplePrepareControlProfile kGlue sGlue c dGlue B)) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, hbase⟩ :=
    gmwDDHOTProb_compose_of_ddhControlWithin (bcrOT1NProtocol k Bool) (bcrOT1NInEnc k)
      (bcrOT1NCoinsEnc k) (bcrOT1NOutEnc k) (bcrOT1NOuterMsgEnc k)
      (isPPTOn_bcrSampleCoins k)
      (otBoolStepsPolyTime_of_finite _ (bcrOT1NOutEnc k) (bcrOT1NOuterMsgEnc k)
        _ (finite_bcrState k) (finiteMessages_seqBatchOTSchedule (k + 1) Bool))
      (ot1NFunctionality (k + 2) Bool) I
      (fun d => composeSim (bcrOT1NProtocol k Bool) (bcrOT1NSim k Bool I)
        fun _ => bitOTOfGroupOTSim (F.generator d))
      hx (fun nSec d => bcrOT1N_bitOT_ideal_eq_real F k I d (x nSec d))
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd, fun {setup} {εDDH} hDDH nSec B D hD => ?_⟩
  by_cases h1 : I = {1}
  · subst h1
    simpa [bcrOT1NDDHConcreteBound, bcrOT1NDDHProbProtocol, bcrOT1NDDHProbSim,
      receiverOracleRounds_seqBatchOTSchedule_one, senderOracleRounds_seqBatchOTSchedule_one,
      mul_div_assoc] using hbase hDDH nSec B D hD
  · change setupSemiHonestAdvantage (setup nSec) (fun d => bcrOT1NDDHProbProtocol F nSec d k)
      (fun _ => noOracleWorld) (fun _ => ot1NFunctionality (k + 2) Bool) I
      (fun d => bcrOT1NDDHProbSim F nSec d k I) (x nSec) (D nSec) ≤ _
    simpa [bcrOT1NDDHConcreteBound, h1] using bcrOT1NDDHProb_nonReceiver_le F setup nSec k h1 x
      D

/-- **Unconditional corrupted-sender statistical security (`{0}`)** for
`bcrOT1NDDHProbProtocol`: advantage at most `(k + 1) * (2 / 2 ^ nSec)` against arbitrary
unbounded distinguishers (`Resource`, `Within`), with no `DDH` assumption. -/
theorem bcrOT1NDDHProb_sender_indistinguishableWithin {Resource : Type*}
    (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) (k : ℕ)
    (x : ℕ → F.Desc → (i : Fin 2) → (ot1NSpec (k + 2) Bool).Query () i)
    (Within : ℕ → Resource →
      (ℕ → (d : F.Desc) →
        ((i : ({0} : Finset (Fin 2))) → PartyView ((ot1NSpec (k + 2) Bool).Query ())
          (Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
            (Schedule.ComposedCoins (fun _ _ => Unit) (BCRCoins k Bool)
              (seqBatchOTSchedule (k + 1) Bool))
            (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d))
              (seqBatchOTSchedule (k + 1) Bool)))
          (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
            (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d))
              (seqBatchOTSchedule (k + 1) Bool))) i) ×
        ((i : Fin 2) → (ot1NSpec (k + 2) Bool).Answer () i) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (gmwSetupIdealGame setup {0} (fun nSec d => bcrOT1NDDHProbSim F nSec d k {0})
        (fun _ => ot1NFunctionality (k + 2) Bool) x)
      (gmwSetupRealGame setup (fun nSec d => bcrOT1NDDHProbProtocol F nSec d k)
        (fun _ => noOracleWorld) {0} x)
      Within (fun nSec _ => ((k + 1 : ℕ) : ℝ≥0) * (2 / 2 ^ nSec)) := fun nSec _ D _ =>
  (bcrOT1NDDHProb_nonReceiver_le F setup nSec k (by decide) x D).trans_eq (by simp)

/-- Asymptotic `{0}` statistical negligibility of `bcrOT1NDDHProbProtocol` in `nSec`. -/
theorem negligible_bcrOT1NDDHProb_sender (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (k : ℕ) (x : ℕ → F.Desc → (i : Fin 2) → (ot1NSpec (k + 2) Bool).Query () i)
    (D : (nSec : ℕ) → (d : F.Desc) →
      ((i : ({0} : Finset (Fin 2))) → PartyView ((ot1NSpec (k + 2) Bool).Query ())
        (Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
          (Schedule.ComposedCoins (fun _ _ => Unit) (BCRCoins k Bool)
            (seqBatchOTSchedule (k + 1) Bool))
          (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d))
            (seqBatchOTSchedule (k + 1) Bool)))
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
          (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d))
            (seqBatchOTSchedule (k + 1) Bool))) i) ×
      ((i : Fin 2) → (ot1NSpec (k + 2) Bool).Answer () i) → ProbComp Bool) :
    Negligible fun nSec =>
      setupSemiHonestAdvantage (setup nSec) (fun d => bcrOT1NDDHProbProtocol F nSec d k)
        (fun _ => noOracleWorld) (fun _ => ot1NFunctionality (k + 2) Bool) {0}
        (fun d => bcrOT1NDDHProbSim F nSec d k {0}) (x nSec) (D nSec) := by
  have hle : ∀ nSec,
      setupSemiHonestAdvantage (setup nSec) (fun d => bcrOT1NDDHProbProtocol F nSec d k)
        (fun _ => noOracleWorld) (fun _ => ot1NFunctionality (k + 2) Bool) {0}
        (fun d => bcrOT1NDDHProbSim F nSec d k {0}) (x nSec) (D nSec) ≤
      ((k + 1 : ℕ) : ℝ≥0) * (2 / 2 ^ nSec) :=
    fun nSec => bcrOT1NDDHProb_sender_indistinguishableWithin F setup k x
      (fun _ (_ : Unit) _ => True) nSec () D trivial
  negligible using hle

/-- **Unconditional `0`-error privacy at `I = ∅` and `I = Finset.univ`** for
`bcrOT1NDDHProbProtocol` over arbitrary distinguishers (`Resource`, `Within`), with no `DDH`
assumption. -/
theorem bcrOT1NDDHProb_trivialCoalition_indistinguishableWithin {Resource : Type*}
    (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) (k : ℕ) {I : Finset (Fin 2)}
    (hI : I = ∅ ∨ I = Finset.univ)
    (x : ℕ → F.Desc → (i : Fin 2) → (ot1NSpec (k + 2) Bool).Query () i)
    (Within : ℕ → Resource →
      (ℕ → (d : F.Desc) →
        ((i : I) → PartyView ((ot1NSpec (k + 2) Bool).Query ())
          (Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
            (Schedule.ComposedCoins (fun _ _ => Unit) (BCRCoins k Bool)
              (seqBatchOTSchedule (k + 1) Bool))
            (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d))
              (seqBatchOTSchedule (k + 1) Bool)))
          (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
            (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d))
              (seqBatchOTSchedule (k + 1) Bool))) i) ×
        ((i : Fin 2) → (ot1NSpec (k + 2) Bool).Answer () i) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (gmwSetupIdealGame setup I (fun nSec d => bcrOT1NDDHProbSim F nSec d k I)
        (fun _ => ot1NFunctionality (k + 2) Bool) x)
      (gmwSetupRealGame setup (fun nSec d => bcrOT1NDDHProbProtocol F nSec d k)
        (fun _ => noOracleWorld) I x)
      Within (fun _ _ => 0) := fun nSec _ D _ => by
  rcases hI with rfl | rfl <;>
    exact (bcrOT1NDDHProb_nonReceiver_le F setup nSec k (by decide) x D).trans_eq
      (by split_ifs with h <;> [exact absurd h (by decide); rfl])

/-- **Step-level asymptotic `setupSemiHonestAdvantage` bound under `F.DDH setup`**: for fixed `k`,
deterministic `ComputableInPolyTime` input family `x`, arbitrary `setup : ℕ → PMF F.Desc`,
uncertified `bcrOT1NDDHProbSim` (no `IsPPTOn` simulator certificate; not
`ProtocolFamily.SemiHonestSecure`; tracked under `#1212`, `#5293`, `#11047`), and any uniform
strict-PPT distinguisher on `encDDHOTComposedGuessInput`, `bcrOT1NDDHProbProtocol` has
`Negligible` setup-averaged semi-honest advantage for every static coalition `I`. -/
theorem bcrOT1NDDHProb_negligible_of_ddh {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hDDH : F.DDH setup) (k : ℕ) (I : Finset (Fin 2))
    {x : ℕ → F.Desc → (i : Fin 2) → (ot1NSpec (k + 2) Bool).Query () i}
    (hx : ComputableInPolyTime (fun p : ℕ × F.Desc => x p.1 p.2)
      (encProd encUnary F.encDesc) (encDPi (bcrOT1NInEnc k)))
    {D : ℕ → (d : F.Desc) →
      ((i : I) → PartyView ((ot1NSpec (k + 2) Bool).Query ())
        (Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
          (Schedule.ComposedCoins (fun _ _ => Unit) (BCRCoins k Bool)
            (seqBatchOTSchedule (k + 1) Bool))
          (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d))
            (seqBatchOTSchedule (k + 1) Bool)))
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
          (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d))
            (seqBatchOTSchedule (k + 1) Bool))) i) ×
      ((i : Fin 2) → (ot1NSpec (k + 2) Bool).Answer () i) → ProbComp Bool}
    (hD : IsPPTOn
      (encDDHOTComposedGuessInput (fun _ => bcrOT1NInEnc k)
        (fun _ => encUnitComposedCoins (sc₀ := seqBatchOTSchedule (k + 1) Bool)
          (bcrOT1NCoinsEnc k))
        (fun _ => bcrOT1NOutEnc k)
        (fun d => Schedule.OuterMessageEncodings.compose
          (sc₂ := fun _ => seqBatchOTSchedule 1 (F.Carrier d)) (fun _ => ())
          (seqBatchOTSchedule (k + 1) Bool) (bcrOT1NOuterMsgEnc k)) I)
      encBool fun y => D y.secParam y.desc (y.views, y.outputs)) :
    Negligible fun nSec =>
      setupSemiHonestAdvantage (setup nSec) (fun d => bcrOT1NDDHProbProtocol F nSec d k)
        (fun _ => noOracleWorld) (fun _ => ot1NFunctionality (k + 2) Bool) I
        (fun d => bcrOT1NDDHProbSim F nSec d k I) (x nSec) (D nSec) :=
  DDH.negligible_setupSemiHonestAdvantage_compose_bitOT_ddhOTProb hDDH
    (bcrOT1NProtocol k Bool) (bcrOT1NInEnc k) (bcrOT1NCoinsEnc k) (bcrOT1NOutEnc k)
    (bcrOT1NOuterMsgEnc k) (isPPTOn_bcrSampleCoins k)
    (otBoolStepsPolyTime_of_finite _ (bcrOT1NOutEnc k) (bcrOT1NOuterMsgEnc k)
      _ (finite_bcrState k) (finiteMessages_seqBatchOTSchedule (k + 1) Bool))
    (ot1NFunctionality (k + 2) Bool) I
    (fun d => composeSim (bcrOT1NProtocol k Bool) (bcrOT1NSim k Bool I)
      fun _ => bitOTOfGroupOTSim (F.generator d))
    hx (fun nSec d => bcrOT1N_bitOT_ideal_eq_real F k I d (x nSec d)) hD

/-- Recover step-level asymptotic security of `bcrOT1NDDHProbProtocol` from concrete
`WithinDDHControl` bounds that are negligible on every polynomial step schedule, via
`F.ddh_of_controlWithin` and `bcrOT1NDDHProb_negligible_of_ddh`. -/
theorem bcrOT1NDDHProb_negligible_of_ddhControlWithin {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {εDDH : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      F.WithinDDHControl εDDH)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => εDDH n b)
    (k : ℕ) (I : Finset (Fin 2))
    {x : ℕ → F.Desc → (i : Fin 2) → (ot1NSpec (k + 2) Bool).Query () i}
    (hx : ComputableInPolyTime (fun p : ℕ × F.Desc => x p.1 p.2)
      (encProd encUnary F.encDesc) (encDPi (bcrOT1NInEnc k)))
    {D : ℕ → (d : F.Desc) →
      ((i : I) → PartyView ((ot1NSpec (k + 2) Bool).Query ())
        (Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
          (Schedule.ComposedCoins (fun _ _ => Unit) (BCRCoins k Bool)
            (seqBatchOTSchedule (k + 1) Bool))
          (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d))
            (seqBatchOTSchedule (k + 1) Bool)))
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
          (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d))
            (seqBatchOTSchedule (k + 1) Bool))) i) ×
      ((i : Fin 2) → (ot1NSpec (k + 2) Bool).Answer () i) → ProbComp Bool}
    (hD : IsPPTOn
      (encDDHOTComposedGuessInput (fun _ => bcrOT1NInEnc k)
        (fun _ => encUnitComposedCoins (sc₀ := seqBatchOTSchedule (k + 1) Bool)
          (bcrOT1NCoinsEnc k))
        (fun _ => bcrOT1NOutEnc k)
        (fun d => Schedule.OuterMessageEncodings.compose
          (sc₂ := fun _ => seqBatchOTSchedule 1 (F.Carrier d)) (fun _ => ())
          (seqBatchOTSchedule (k + 1) Bool) (bcrOT1NOuterMsgEnc k)) I)
      encBool fun y => D y.secParam y.desc (y.views, y.outputs)) :
    Negligible fun nSec =>
      setupSemiHonestAdvantage (setup nSec) (fun d => bcrOT1NDDHProbProtocol F nSec d k)
        (fun _ => noOracleWorld) (fun _ => ot1NFunctionality (k + 2) Bool) I
        (fun d => bcrOT1NDDHProbSim F nSec d k I) (x nSec) (D nSec) :=
  bcrOT1NDDHProb_negligible_of_ddh (F.ddh_of_controlWithin hDDH hneg) k I hx hD

/-! ### 4. Tightness and necessity separations -/

/-- Zero-randomness variant of `bcrOT1NProtocol k M`: the sender uses deterministic `0` masks
instead of uniform `Fin k → M`. -/
@[expose] def bcrZeroMaskOT1NProtocol (k : ℕ) (M : Type) [AddCommGroup M] :
    Protocol 2 (otSpec M) (seqBatchOTSchedule (k + 1) M) ((ot1NSpec (k + 2) M).Query ())
      (BCRCoins k M) ((ot1NSpec (k + 2) M).Answer ()) where
  sampleCoins i := pure (Fin.cases (motive := BCRCoins k M) (fun _ => (0 : M)) (fun _ => ()) i)
  steps := seqOTSteps (k + 1) bcrQuery bcrOutput

/-- Distinguisher against `{1}` reading the receiver's second OT answer (`round 1`) and testing
whether it equals `0`. -/
@[expose] def bcrZeroMaskTestDist (k : ℕ) (M : Type) [DecidableEq M] [Zero M] :
    ((i : ({1} : Finset (Fin 2))) →
      PartyView ((ot1NSpec (k + 3) M).Query ()) (BCRCoins (k + 1) M)
        (seqBatchOTSchedule (k + 2) M) i) ×
    ((i : Fin 2) → (ot1NSpec (k + 3) M).Answer () i) → ProbComp Bool :=
  fun ⟨views, _⟩ =>
    let v1 : PartyView ((ot1NSpec (k + 3) M).Query ()) (BCRCoins (k + 1) M)
        (seqBatchOTSchedule (k + 2) M) 1 := views ⟨1, by decide⟩
    let ⟨_r0, r1, _rest⟩ := v1.received
    pure (decide ((show M from r1 1 rfl) = 0))

private def bcrZeroMaskInput {k : ℕ} {M : Type} [Zero M] (v : M) :
    (i : Fin 2) → (ot1NSpec (k + 3) M).Query () i :=
  Fin.cases (motive := (ot1NSpec (k + 3) M).Query ())
    (fun j : Fin (k + 3) => if j.val = 1 then v else 0) (fun _ => (0 : Fin (k + 3)))

private theorem realJoint_bcrZeroMaskTestDist {k : ℕ} {M : Type} [AddCommGroup M]
    [DecidableEq M] (v : M) :
    ((bcrZeroMaskOT1NProtocol (k + 1) M).realJoint (otWorld M) {1}
      (bcrZeroMaskInput v)).bind (fun r => ProbComp.eval (bcrZeroMaskTestDist k M r)) =
      PMF.pure (decide (v = 0)) := by
  let c0 : (i : Fin 2) → BCRCoins (k + 1) M i :=
    Fin.cases (motive := BCRCoins (k + 1) M) (fun _ => (0 : M)) (fun _ => ())
  let x := bcrZeroMaskInput (k := k) v
  rw [Protocol.realJoint, Protocol.evalWith_eq]
  have hpi : ProbComp.eval (OracleComp.pi (bcrZeroMaskOT1NProtocol (k + 1) M).sampleCoins) =
      PMF.pure c0 := by
    dsimp only [bcrZeroMaskOT1NProtocol]
    exact ProbComp.eval_pi_pure c0
  have hsteps : (bcrZeroMaskOT1NProtocol (k + 1) M).steps =
      seqOTSteps (k + 2) bcrQuery bcrOutput := rfl
  rw [hpi, PMF.pure_bind, hsteps, evalWith_seqOTSteps, PMF.pure_map, PMF.pure_map, PMF.pure_bind]
  have hround : otOutputs (fun s => bcrQuery (k := k + 1) 1 s (x s, c0 s)) 1 = v := by
    have hx1 : x 1 = (0 : Fin (k + 3)) := rfl
    have hx0 : x 0 = fun j : Fin (k + 3) => if j.val = 1 then v else 0 := rfl
    have hc0 : c0 0 = fun _ : Fin (k + 1) => (0 : M) := rfl
    change (if bcrReceiverQuery 1 (x 1) then (bcrSenderQuery 1 (x 0) (c0 0)).2
      else (bcrSenderQuery 1 (x 0) (c0 0)).1) = v
    rw [hx1, hx0, hc0]
    simp [bcrReceiverQuery, bcrSenderQuery, bcrPrefixMask]
  change ProbComp.eval (pure (decide ((show M from otOutputs (fun s =>
      bcrQuery (k := k + 1) 1 s (x s, c0 s)) 1) = 0))) =
    PMF.pure (decide (v = 0))
  rw [ProbComp.eval_pure]
  exact congrArg (fun b : M => PMF.pure (decide (b = 0))) hround

/-- **Essentiality of fresh sender randomness (`bcrZeroMaskOT1NProtocol`)**: for `k + 1 ≥ 1` sender
masks (`k + 2` OT rounds, `N = k + 3` messages) and any `[AddCommGroup M] [Nontrivial M]`,
dropping the sender's random masks allows a single `bcrZeroMaskTestDist` test against `{1}` to
distinguish `0` from `c ≠ 0` at `idx = 0`, breaking ideal simulation against every simulator
sequence `S` and every error `< 1 / 2`. -/
theorem not_bcrZeroMaskOT1N_indistinguishableWithin {Resource : Type*} (k : ℕ) (M : Type)
    [AddCommGroup M] [Nontrivial M] [DecidableEq M]
    (Within : ℕ → Resource →
      ((n : ℕ) →
        ((i : ({1} : Finset (Fin 2))) →
          PartyView ((ot1NSpec (k + 3) M).Query ()) (BCRCoins (k + 1) M)
            (seqBatchOTSchedule (k + 2) M) i) ×
        ((i : Fin 2) → (ot1NSpec (k + 3) M).Answer () i) → ProbComp Bool) → Prop)
    {ε : ℕ → Resource → ℝ≥0} {n₀ : ℕ} {r₀ : Resource}
    (hadm : Within n₀ r₀ (fun _ => bcrZeroMaskTestDist k M)) (hε : ε n₀ r₀ < 1 / 2) :
    ¬ ∃ (S : ℕ → CoalitionSimulator (seqBatchOTSchedule (k + 2) M)
        ((ot1NSpec (k + 3) M).Query ()) (BCRCoins (k + 1) M) ((ot1NSpec (k + 3) M).Answer ())
        {1}),
      ∀ x, Game.IndistinguishableWithin
        (composeOuterIdealGame (fun _ => ot1NFunctionality (k + 3) M) (fun _ => {1}) S
          (fun _ => x))
        (composeOuterRealGame (fun _ => bcrZeroMaskOT1NProtocol (k + 1) M) (fun _ => otWorld M)
          (fun _ => {1}) (fun _ => x))
        Within ε := by
  obtain ⟨c, hc⟩ := exists_ne (0 : M)
  rintro ⟨S, hS⟩
  let D : ℕ → _ → ProbComp Bool := fun _ => bcrZeroMaskTestDist k M
  have hideal :
      idealJoint (ot1NFunctionality (k + 3) M) {1} (S n₀) (bcrZeroMaskInput (k := k) (0 : M)) =
        idealJoint (ot1NFunctionality (k + 3) M) {1} (S n₀) (bcrZeroMaskInput (k := k) c) := by
    have hrest : ({1} : Finset (Fin 2)).restrict (bcrZeroMaskInput (k := k) (0 : M)) =
        ({1} : Finset (Fin 2)).restrict (bcrZeroMaskInput (k := k) c) := by
      funext i
      rcases i with ⟨i, hi⟩
      obtain rfl := Finset.mem_singleton.mp hi
      rfl
    have hout : ot1NFunctionality (k + 3) M (bcrZeroMaskInput (k := k) (0 : M)) =
        ot1NFunctionality (k + 3) M (bcrZeroMaskInput (k := k) c) := by
      refine congrArg pure (funext fun i => ?_)
      fin_cases i
      · rfl
      · change (0 : M) = 0
        rfl
    dsimp only [idealJoint]
    rw [hrest, hout]
  refine Game.IndistinguishableWithin.not_of_agreeing_ideal_lt n₀ r₀ D hadm ?_ ?_
    ⟨hS (bcrZeroMaskInput (0 : M)), hS (bcrZeroMaskInput c)⟩
  · dsimp only [composeOuterIdealGame, D]
    rw [hideal]
  · dsimp only [composeOuterRealGame, D]
    rw [realJoint_bcrZeroMaskTestDist (0 : M), realJoint_bcrZeroMaskTestDist c,
      Game.advantage_pure_of_ne (by simp [hc])]
    have hlt : ε n₀ r₀ + ε n₀ r₀ < 1 := (add_lt_add hε hε).trans_eq (add_halves 1)
    simpa [two_mul] using hlt

/-- Constant test input `(m := fun _ => false, idx := 0)` for wrong-generator and biased-OT
separations. -/
@[expose] def bcrZeroGenInput (k : ℕ) : (i : Fin 2) → (ot1NSpec (k + 2) Bool).Query () i :=
  Fin.cases (motive := (ot1NSpec (k + 2) Bool).Query ())
    (fun _ => false) (fun _ => (0 : Fin (k + 2)))

/-- Output-inspecting distinguisher returning receiver output bit `r.2 1`. -/
@[expose] def bcrOutBitDist {spec : MultiOracleSpec} {sc : Schedule 2 spec}
    {Coins : Fin 2 → Type} (k : ℕ) (I : Finset (Fin 2)) :
    ((i : I) → PartyView ((ot1NSpec (k + 2) Bool).Query ()) Coins sc i) ×
    ((i : Fin 2) → (ot1NSpec (k + 2) Bool).Answer () i) → ProbComp Bool :=
  fun r => pure (r.2 1)

private def bitOTZeroIdealWorld : MultiOracleWorld (otSpec Bool) :=
  fun _ _ => pure (Fin.cases (motive := OTOut Bool) () fun _ => true)

private noncomputable def bitOTZeroIdealSim (G : Type) [Zero G] (J : Finset (Fin 2)) :
    CoalitionSimulator (seqBatchOTSchedule 1 G) (OTIn Bool) (fun _ => Unit) (OTOut Bool) J :=
  fun qI _ => pure fun i =>
    ⟨qI i, (), seqOTReceived 1 i.val fun _ =>
      Fin.cases (motive := OTOut G) () (fun _ => (0 : G)) i.val⟩

private theorem realJoint_bitOTOfGroupOT_zero_eq_idealJoint {G : Type} [Zero G] [DecidableEq G]
    (J : Finset (Fin 2)) (q : (i : Fin 2) → OTIn Bool i) :
    (bitOTOfGroupOT (0 : G)).realJoint (otWorld G) J q =
      ProbComp.eval (idealJoint (bitOTZeroIdealWorld ()) J (bitOTZeroIdealSim G J) q) := by
  rw [Protocol.realJoint, evalWith_bitOTOfGroupOT_zero (G := G) q, PMF.pure_map, eval_idealJoint]
  simp only [bitOTZeroIdealWorld, bitOTZeroIdealSim, ProbComp.eval_pure, PMF.pure_bind,
    PMF.pure_map, Prod.map]
  rfl

private theorem outputAt_seqOTSteps_zeroGen {k : ℕ} {State Out : Fin 2 → Type}
    (P : State 1 → Prop)
    (query : Fin k → (s : Fin 2) → State s → OTIn Bool s)
    (output : (s : Fin 2) → State s → (Fin k → OTOut Bool s) → Out s) (c : Out 1)
    (hc : ∀ st ans, P st → output 1 st ans = c) {st : State 1} (hst : P st)
    (rec : (seqBatchOTSchedule k Bool).Received 1) :
    (seqOTSteps k query output).outputAt 1 st rec = c := by
  induction k generalizing State with
  | zero => exact hc st _ hst
  | succ k ih =>
    rcases rec with ⟨a₀, rest⟩
    rw [seqOTSteps, Steps.outputAt]
    let State' : Fin 2 → Type := fun i =>
      State i × ((s : Fin 2) → Function.Embedding.refl (Fin 2) s = i → OTOut Bool s)
    exact @ih State' (fun st' => P st'.1) (fun j s st' => query j.succ s st'.1)
      (fun s st' ans => output s st'.1 (Fin.cons (st'.2 s rfl) ans))
      (fun st' ans h => hc st'.1 _ h) (st, a₀) hst rest

private theorem bcrReceiverOutput_zero {k : ℕ} (ans : Fin (k + 1) → Bool) :
    bcrReceiverOutput (M := Bool) (0 : Fin (k + 2)) ans = ans 0 := by
  have h00 : (∑ u : Fin k with u.val <
      (⟨min (0 : Fin (k + 2)).val k, by omega⟩ : Fin (k + 1)).val, ans u.castSucc) = (0 : Bool) :=
    Finset.sum_eq_zero fun u hu => False.elim (Nat.not_lt_zero u.val (Finset.mem_filter.mp hu).2)
  dsimp only [bcrReceiverOutput]
  rw [h00, sub_zero]
  rfl

private abbrev bcrOutBit {k : ℕ} (y : (i : Fin 2) → (ot1NSpec (k + 2) Bool).Answer () i) :
    Bool :=
  y 1

private theorem bind_bcrOutBitDist {spec : MultiOracleSpec} {sc : Schedule 2 spec}
    {Coins : Fin 2 → Type} (k : ℕ) (I : Finset (Fin 2))
    (p : PMF (((i : I) → PartyView ((ot1NSpec (k + 2) Bool).Query ()) Coins sc i) ×
      ((i : Fin 2) → (ot1NSpec (k + 2) Bool).Answer () i))) :
    p.bind (fun r => ProbComp.eval (bcrOutBitDist k I r)) = p.map (fun r => bcrOutBit r.2) := by
  change p.bind (fun r => PMF.pure (bcrOutBit r.2)) = p.map (fun r => bcrOutBit r.2)
  exact PMF.bind_pure_comp _ p

private theorem realJoint_bcrOT1N_zeroGen_map_snd (W : MultiOracleWorld (otSpec Bool))
    (μ : PMF Bool)
    (hW : ∀ q : (s : Fin 2) → OTIn Bool s, otOutputs q 1 = false →
      (ProbComp.eval (W () q)).map (fun ans => ans 1) = μ)
    (k : ℕ) (I : Finset (Fin 2)) :
    ((bcrOT1NProtocol k Bool).realJoint W I (bcrZeroGenInput k)).map
      (fun r => bcrOutBit r.2) = μ := by
  rw [Protocol.realJoint, Protocol.evalWith_eq, PMF.map_bind, PMF.map_bind]
  trans ((ProbComp.eval (OracleComp.pi (bcrOT1NProtocol k Bool).sampleCoins)).bind fun _ => μ)
  · refine congrArg _ (funext fun c₁ => ?_)
    rw [PMF.map_comp, PMF.map_comp]
    dsimp only [bcrOT1NProtocol, Function.comp_def, Prod.map]
    rw [seqOTSteps, Steps.evalWith_oracle, PMF.map_bind]
    have hq0 : otOutputs (fun s => bcrQuery (k := k) 0 s (bcrZeroGenInput k s, c₁ s)) 1 =
        false := by
      have hx1 : bcrZeroGenInput k 1 = (0 : Fin (k + 2)) := rfl
      have hx0 : bcrZeroGenInput k 0 = fun _ : Fin (k + 2) => false := rfl
      have hpm : bcrPrefixMask (c₁ 0) 0 = (0 : Bool) :=
        Finset.sum_eq_zero fun u hu => by simp at hu
      change (if bcrReceiverQuery 0 (bcrZeroGenInput k 1) then
          (bcrSenderQuery 0 (bcrZeroGenInput k 0) (c₁ 0)).2
        else (bcrSenderQuery 0 (bcrZeroGenInput k 0) (c₁ 0)).1) = false
      rw [hx1, hx0]
      simp [bcrReceiverQuery, bcrSenderQuery, hpm]
    rw [← hW _ hq0, ← PMF.bind_pure_comp]
    refine congrArg _ (funext fun ans0 => ?_)
    rw [PMF.map_comp]
    refine (congrArg (PMF.map · _) (funext fun recTail => ?_)).trans (PMF.map_const _ (ans0 1))
    dsimp only [Function.comp_def, Protocol.outputOfView, Function.const]
    let State' : Fin 2 → Type := fun i =>
      ((ot1NSpec (k + 2) Bool).Query () i × BCRCoins k Bool i) ×
        ((s : Fin 2) → Function.Embedding.refl (Fin 2) s = i → OTOut Bool s)
    refine outputAt_seqOTSteps_zeroGen (State := State')
      (fun st' : State' 1 => st'.1.1 = (0 : Fin (k + 2)) ∧ st'.2 1 rfl = ans0 1)
      (fun j s st' => bcrQuery j.succ s st'.1)
      (fun s st' ans => bcrOutput s st'.1 (Fin.cons (st'.2 s rfl) ans)) (ans0 1)
      (fun st' ans ⟨hq, hans0⟩ => by
        change bcrReceiverOutput (M := Bool) st'.1.1 (Fin.cons (st'.2 1 rfl) ans) = ans0 1
        rw [hq, bcrReceiverOutput_zero]
        exact (Fin.cons_zero _ _).trans hans0)
      ⟨rfl, rfl⟩ (recTail 1)
  · exact PMF.bind_const _ _

private theorem idealJoint_bcrZeroGen_false {spec : MultiOracleSpec} {sc : Schedule 2 spec}
    {Coins : Fin 2 → Type} (k : ℕ) (I : Finset (Fin 2))
    (S : CoalitionSimulator sc ((ot1NSpec (k + 2) Bool).Query ()) Coins
      ((ot1NSpec (k + 2) Bool).Answer ()) I) :
    ProbComp.eval (idealJoint (ot1NFunctionality (k + 2) Bool) I S (bcrZeroGenInput k) >>=
      bcrOutBitDist k I) = PMF.pure false := by
  rw [ProbComp.eval_bind, eval_idealJoint]
  simp only [ot1NFunctionality, Functionality.ofDeterministic, ot1NAnswer, bcrZeroGenInput,
    bcrOutBitDist, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_map, Function.comp_def,
    PMF.bind_const]
  rfl

/-- **Necessity of nonzero group generator (`g = 0` break)**: replacing `F.generator d ≠ 0` by
`(0 : G)` breaks `(bcrOT1NProtocol k Bool).compose fun _ => bitOTOfGroupOT (0 : G)` via the
receiver's output bit (joint-game correctness) with exact semi-honest advantage `1` against every
coalition `I` and every simulator `S`. -/
theorem advantage_bcrOT1N_bitOTOfGroupOT_zero_eq_one {G : Type} [Zero G] [DecidableEq G] (k : ℕ)
    (I : Finset (Fin 2))
    (S : CoalitionSimulator
      (Schedule.compose (fun _ => seqBatchOTSchedule 1 G) (seqBatchOTSchedule (k + 1) Bool))
      ((ot1NSpec (k + 2) Bool).Query ())
      (Schedule.ComposedCoins (fun _ _ => Unit) (BCRCoins k Bool)
        (seqBatchOTSchedule (k + 1) Bool))
      ((ot1NSpec (k + 2) Bool).Answer ()) I) :
    semiHonestAdvantage ((bcrOT1NProtocol k Bool).compose fun _ => bitOTOfGroupOT (0 : G))
      (otWorld G) (ot1NFunctionality (k + 2) Bool) I S (bcrZeroGenInput k)
      (bcrOutBitDist k I) = 1 := by
  have hreal :
      (((bcrOT1NProtocol k Bool).compose fun _ => bitOTOfGroupOT (0 : G)).realJoint (otWorld G)
        I (bcrZeroGenInput k)).bind (fun r => ProbComp.eval (bcrOutBitDist k I r)) =
      PMF.pure true := by
    rw [bind_bcrOutBitDist, Protocol.realJoint_compose_eq_kernelRun]
    have hsub :
        (fun (_ : Unit) (J : Finset (Fin 2)) (q : (s : Fin 2) → OTIn Bool s) =>
          (bitOTOfGroupOT (0 : G)).realJoint (otWorld G) J q) =
        fun (_ : Unit) (J : Finset (Fin 2)) (q : (s : Fin 2) → OTIn Bool s) =>
          ProbComp.eval (idealJoint (bitOTZeroIdealWorld ()) J (bitOTZeroIdealSim G J) q) := by
      funext _ J q
      exact realJoint_bitOTOfGroupOT_zero_eq_idealJoint J q
    rw [hsub, ← Protocol.realJoint_bind_expandSimSteps_eq_kernelRun, PMF.map_bind]
    trans (((bcrOT1NProtocol k Bool).realJoint bitOTZeroIdealWorld I (bcrZeroGenInput k)).map
        (fun r => bcrOutBit r.2))
    · rw [← PMF.bind_pure_comp]
      refine congrArg _ (funext fun ⟨v₁, y⟩ => ?_)
      rw [PMF.map_comp]
      exact PMF.map_const _ _
    · exact realJoint_bcrOT1N_zeroGen_map_snd bitOTZeroIdealWorld (PMF.pure true) (fun _ _ => by
        simp only [bitOTZeroIdealWorld, ProbComp.eval_pure, PMF.pure_map]
        rfl) k I
  rw [semiHonestAdvantage, idealJoint_bcrZeroGen_false k I S, hreal]
  exact Game.advantage_pure_of_ne Bool.false_ne_true

/-- Concrete refutation of `Game.IndistinguishableWithin` below `1` for
`(bcrOT1NProtocol k Bool).compose fun _ => bitOTOfGroupOT (0 : G)` against every simulator
sequence `S`. -/
theorem not_bcrOT1N_bitOTOfGroupOT_zero_indistinguishableWithin {Resource : Type*} {G : Type}
    [Zero G] [DecidableEq G] (k : ℕ) (I : Finset (Fin 2))
    (Within : ℕ → Resource →
      ((n : ℕ) →
        ((i : I) → PartyView ((ot1NSpec (k + 2) Bool).Query ())
          (Schedule.ComposedCoins (fun _ _ => Unit) (BCRCoins k Bool)
            (seqBatchOTSchedule (k + 1) Bool))
          (Schedule.compose (fun _ => seqBatchOTSchedule 1 G) (seqBatchOTSchedule (k + 1) Bool))
          i) ×
        ((i : Fin 2) → (ot1NSpec (k + 2) Bool).Answer () i) → ProbComp Bool) → Prop)
    {ε : ℕ → Resource → ℝ≥0} {n₀ : ℕ} {r₀ : Resource}
    (hadm : Within n₀ r₀ (fun _ => bcrOutBitDist k I)) (hε : ε n₀ r₀ < 1) :
    ¬ ∃ (S : ℕ → CoalitionSimulator
        (Schedule.compose (fun _ => seqBatchOTSchedule 1 G) (seqBatchOTSchedule (k + 1) Bool))
        ((ot1NSpec (k + 2) Bool).Query ())
        (Schedule.ComposedCoins (fun _ _ => Unit) (BCRCoins k Bool)
          (seqBatchOTSchedule (k + 1) Bool))
        ((ot1NSpec (k + 2) Bool).Answer ()) I),
      Game.IndistinguishableWithin
        (composeOuterIdealGame (fun _ => ot1NFunctionality (k + 2) Bool) (fun _ => I) S
          (fun _ => bcrZeroGenInput k))
        (composeOuterRealGame (fun _ => (bcrOT1NProtocol k Bool).compose fun _ => bitOTOfGroupOT 0)
          (fun _ => otWorld G) (fun _ => I) (fun _ => bcrZeroGenInput k))
        Within ε := by
  rintro ⟨S, hS⟩
  refine Game.IndistinguishableWithin.not_of_lt n₀ r₀ (fun _ => bcrOutBitDist k I) hadm ?_ hS
  dsimp only [composeOuterIdealGame, composeOuterRealGame]
  change ε n₀ r₀ < semiHonestAdvantage _ _ _ _ _ _ _
  rwa [advantage_bcrOT1N_bitOTOfGroupOT_zero_eq_one]

/-- Biased `otSpec Bool` world flipping the receiver's output bit with clamped rational probability
`δ` (`ProbComp.bernoulliRat δ`). -/
@[expose] def otBiasedWorld (δ : ℚ) : MultiOracleWorld (otSpec Bool) :=
  fun _ q => do
    let flip ← ProbComp.bernoulliRat δ
    return Fin.cases (motive := OTOut Bool) () fun _ => (otOutputs q 1) ^^ flip

/-- `otBiasedWorld δ` is within upper-bound `CloseTo` statistical distance `Real.toNNReal δ` of
`otWorld Bool` for every `δ : ℚ` (zero at `δ ≤ 0`, and bounded by `1 ≤ δ` for `1 < δ`). -/
theorem closeTo_otWorld_otBiasedWorld {δ : ℚ} :
    ∀ op q, CloseTo (ProbComp.eval (otWorld Bool op q))
      (ProbComp.eval (otBiasedWorld δ op q)) (Real.toNNReal δ : ℝ≥0∞) := by
  intro op q
  obtain rfl := PUnit.ext op ()
  dsimp only [otWorld, otFunctionality, Functionality.ofDeterministic, otBiasedWorld]
  rw [ProbComp.eval_pure, ProbComp.eval_bind]
  simp_rw [ProbComp.eval_pure]
  change CloseTo (PMF.pure (otOutputs q))
    ((ProbComp.eval (ProbComp.bernoulliRat δ)).bind
      (PMF.pure ∘ fun flip =>
        Fin.cases (motive := OTOut Bool) () fun _ => (otOutputs q 1) ^^ flip))
    (Real.toNNReal δ)
  rw [PMF.bind_pure_comp]
  refine CloseTo.symm ?_
  rw [closeTo_pure_iff, PMF.toOuterMeasure_map_apply]
  have hsub :
      ((fun flip : Bool =>
          Fin.cases (motive := OTOut Bool) () fun _ => (otOutputs q 1) ^^ flip) ⁻¹'
        {otOutputs q}ᶜ) ⊆ {true} := by
    intro flip hmem
    cases flip
    · exfalso
      apply hmem
      funext i
      fin_cases i
      · rfl
      · exact Bool.xor_false _
    · rfl
  refine ((ProbComp.eval (ProbComp.bernoulliRat δ)).toOuterMeasure.mono hsub).trans ?_
  change (ProbComp.eval (ProbComp.bernoulliRat δ)).toOuterMeasure {true} ≤
    (Real.toNNReal δ : ℝ≥0∞)
  rw [PMF.toOuterMeasure_apply_singleton, ← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
    ProbComp.toReal_eval_bernoulliRat_true]
  by_cases h0 : (0 : ℝ) ≤ δ
  · exact ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans_eq (max_eq_left h0))
  · simp [max_eq_right (le_of_not_ge h0)]

/-- **Sharpness of `bcrOT1N_worldPerturbation_indistinguishableWithin` at `k = 0`**: in
`otBiasedWorld δ` (`δ ≤ 1`), `bcrOT1NProtocol k Bool` has exact distinguishing advantage
`Real.toNNReal δ` on `bcrZeroGenInput k` and `bcrOutBitDist k I` against every coalition `I` and
simulator `S` (`0` for `δ ≤ 0`), matching the `(k + 1) * δ` perturbation bound tightly at `k = 0`
and giving a `δ` lower bound for all `k` (without claiming tightness of `k + 1` for `k ≥ 1`). -/
theorem advantage_bcrOT1N_otBiasedWorld_eq (k : ℕ) (I : Finset (Fin 2))
    (S : CoalitionSimulator (seqBatchOTSchedule (k + 1) Bool) ((ot1NSpec (k + 2) Bool).Query ())
      (BCRCoins k Bool) ((ot1NSpec (k + 2) Bool).Answer ()) I)
    {δ : ℚ} (h1 : δ ≤ 1) :
    semiHonestAdvantage (bcrOT1NProtocol k Bool) (otBiasedWorld δ)
      (ot1NFunctionality (k + 2) Bool) I S (bcrZeroGenInput k) (bcrOutBitDist k I) =
      Real.toNNReal δ := by
  have hreal :
      ((bcrOT1NProtocol k Bool).realJoint (otBiasedWorld δ) I (bcrZeroGenInput k)).bind
        (fun r => ProbComp.eval (bcrOutBitDist k I r)) =
        ProbComp.eval (ProbComp.bernoulliRat δ) := by
    rw [bind_bcrOutBitDist]
    exact realJoint_bcrOT1N_zeroGen_map_snd (otBiasedWorld δ)
      (ProbComp.eval (ProbComp.bernoulliRat δ)) (fun q hq1 => by
        dsimp only [otBiasedWorld]
        rw [ProbComp.eval_bind, PMF.map_bind]
        simp only [ProbComp.eval_pure, PMF.pure_map]
        refine (congrArg (ProbComp.eval (ProbComp.bernoulliRat δ)).bind (funext fun a => ?_)).trans
          (PMF.bind_pure _)
        change PMF.pure ((otOutputs q 1 : Bool) ^^ a) = PMF.pure a
        rw [show (otOutputs q 1 : Bool) = false from hq1, Bool.false_xor]) k I
  rw [semiHonestAdvantage, idealJoint_bcrZeroGen_false k I S, hreal, Game.advantage_pure_false_left,
    ← NNReal.coe_inj, Game.coe_succProbability, Real.coe_toNNReal',
    ProbComp.toReal_eval_bernoulliRat_true,
    min_eq_left (max_le (by exact_mod_cast h1) zero_le_one)]

/-- Concrete lower-bound refutation for all `k`: in `otBiasedWorld δ` (`δ ≤ 1`), no simulator
sequence `S` achieves advantage strictly below `Real.toNNReal δ`. -/
theorem not_bcrOT1N_otBiasedWorld_indistinguishableWithin_of_lt {Resource : Type*} (k : ℕ)
    (I : Finset (Fin 2)) {δ : ℚ} (h1 : δ ≤ 1)
    (Within : ℕ → Resource →
      ((n : ℕ) →
        ((i : I) → PartyView ((ot1NSpec (k + 2) Bool).Query ()) (BCRCoins k Bool)
          (seqBatchOTSchedule (k + 1) Bool) i) ×
        ((i : Fin 2) → (ot1NSpec (k + 2) Bool).Answer () i) → ProbComp Bool) → Prop)
    {ε : ℕ → Resource → ℝ≥0} {n₀ : ℕ} {r₀ : Resource}
    (hadm : Within n₀ r₀ (fun _ => bcrOutBitDist k I)) (hε : ε n₀ r₀ < Real.toNNReal δ) :
    ¬ ∃ (S : ℕ → CoalitionSimulator (seqBatchOTSchedule (k + 1) Bool)
        ((ot1NSpec (k + 2) Bool).Query ()) (BCRCoins k Bool)
        ((ot1NSpec (k + 2) Bool).Answer ()) I),
      Game.IndistinguishableWithin
        (composeOuterIdealGame (fun _ => ot1NFunctionality (k + 2) Bool) (fun _ => I) S
          (fun _ => bcrZeroGenInput k))
        (composeOuterRealGame (fun _ => bcrOT1NProtocol k Bool) (fun _ => otBiasedWorld δ)
          (fun _ => I) (fun _ => bcrZeroGenInput k))
        Within ε := by
  rintro ⟨S, hS⟩
  refine Game.IndistinguishableWithin.not_of_lt n₀ r₀ (fun _ => bcrOutBitDist k I) hadm ?_ hS
  dsimp only [composeOuterIdealGame, composeOuterRealGame]
  change ε n₀ r₀ < semiHonestAdvantage _ _ _ _ _ _ _
  rwa [advantage_bcrOT1N_otBiasedWorld_eq k I (S n₀) h1]

end Cslib.Crypto.Protocols.MPC
