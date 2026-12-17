/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.GMW.RabinOT
public import CslibFrontier.Crypto.Protocols.MPC.Malicious.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.MaliciousGMW.ActiveSeparation
public import CslibFrontier.Crypto.Protocols.MPC.RabinOT.Concrete

import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Negligible.Exp
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.GameHop

/-!
# Concrete Security, Imperfect-Hybrid Composition, and Primitive Separations for `MaliciousGMW`

This module equips the idealized `(F_CT, F_Com, F_ZK^Ω)`-hybrid GMW compiler
(`CslibFrontier.Crypto.Protocols.MPC.MaliciousGMW`) with quantitative error propagation under
perturbed hybrid components, full-circuit statistical malicious security over Crépeau's Rabin OT,
and exact separations isolating `F_ZK^Ω` and pre-coin-toss input commitment (`F_Com` before
`F_CT`):

1. **Imperfect-hybrid perturbation bounds (`closeTo_execSteps_of_oracle`,
   `closeTo_realHybridExec_of_sampleCoins_and_oracle`,
   `idealHybrid_perturbed_statisticallyMaliciousSecure`):** replacing each party's Phase-2 `F_CT`
   coin sampler by an `ε_ct i`-`CloseTo` sampler and replacing the oracle world `W₁` by a
   `δ`-`CloseTo` world `W₂` adds at most `(∑ i, ε_ct i) + sc.oracleRounds * δ` to active
   malicious-with-abort distinguishing error.
2. **Full-circuit malicious GMW over statistical Rabin OT (`gmwRabinOTProtocol`,
   `gmwRabinOTRandomizedProtocol`, `biasedRationalRabinOTWorld`):** converts uniform `≤ ε`
   semi-honest advantage (`closeTo_idealJoint_of_forall_semiHonestAdvantage_le`) into `CloseTo`
   distance for deterministic and randomized Boolean circuits in `rabinOTWorld` with up to `m`
   corruptions. For deterministic circuits it also bounds the error in
   `biasedRationalRabinOTWorld a b` and lifts the unbiased bound to
   `Game.IndistinguishableWithin`.
3. **Individual necessity of `F_ZK^Ω` and pre-coin-toss `F_Com` (`realHybridExecNoZK`,
   `realHybridExecNoCom`):** complements `uncompiled_twoPartyAnd_advantage_eq_one` and
   `noCT_breaks_twoPartyMul` (`ActiveSeparation.lean`) by proving:
   * `noZK_breaks_twoPartyAnd`: keeping `F_Com` and `F_CT` ideal while omitting only `F_ZK^Ω` gives
     exact `Game.advantage = 1` on `twoPartyAndProtocol` against every `AbortSimulator`.
   * `noComBeforeCT_breaks_twoPartyMul`: keeping `F_CT` and `F_ZK^Ω` ideal while choosing inputs
     after `F_CT` reveals `r_C` gives `Game.advantage ≥ 1 / 2` on `twoPartyMulProtocol` against
     every `AbortSimulator`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.MaliciousGMW.ActiveAdversary.withSampleCoins`: re-types an active
  adversary across a `sampleCoins` replacement with identical `steps`.
* `Cslib.Crypto.Protocols.MPC.MaliciousGMW.gmwRabinOTError`: concrete statistical malicious
  error bound `oracleRounds * Real.toNNReal (2 * Real.exp (-k / 6))` for `gmwRabinOTProtocol`.
* `Cslib.Crypto.Protocols.MPC.MaliciousGMW.realHybridExecNoZK`,
  `Cslib.Crypto.Protocols.MPC.MaliciousGMW.otFlipNoZKAdversary`: `F_ZK^Ω`-omitted hybrid execution
  (preserving `F_Com` and `F_CT`) and active OT-flipping adversary.
* `Cslib.Crypto.Protocols.MPC.MaliciousGMW.ActiveAdversaryNoCom`,
  `Cslib.Crypto.Protocols.MPC.MaliciousGMW.realHybridExecNoCom`,
  `Cslib.Crypto.Protocols.MPC.MaliciousGMW.coinAdaptiveMulAdversary`,
  `Cslib.Crypto.Protocols.MPC.MaliciousGMW.mulNoComInput`,
  `Cslib.Crypto.Protocols.MPC.MaliciousGMW.mulNoComDistinguisher`: post-coin-toss input-choice
  hybrid model (`F_CT` + `F_ZK^Ω` without prior `F_Com`) and coin-correlated attack on
  `twoPartyMulProtocol`.

## Main results

* `Cslib.Crypto.Protocols.MPC.MaliciousGMW.closeTo_execSteps_of_oracle`,
  `Cslib.Crypto.Protocols.MPC.MaliciousGMW.closeTo_realHybridExec_of_sampleCoins_and_oracle`,
  `Cslib.Crypto.Protocols.MPC.MaliciousGMW.idealHybrid_perturbed_statisticallyMaliciousSecure`:
  active execution and `(F_CT, W)` perturbation bounds for `realHybridExec`.
* `Cslib.Crypto.Protocols.MPC.MaliciousGMW.closeTo_idealJoint_of_forall_semiHonestAdvantage_le`:
  variational lift from unbounded semi-honest distinguishing advantage to `CloseTo`.
* `Cslib.Crypto.Protocols.MPC.MaliciousGMW.idealHybrid_gmwRabinOT_maliciousSecure`,
  `Cslib.Crypto.Protocols.MPC.MaliciousGMW.idealHybrid_gmwRabinOT_biased_maliciousSecure`,
  `Cslib.Crypto.Protocols.MPC.MaliciousGMW.idealHybrid_gmwRabinOTRandomized_maliciousSecure`,
  `Cslib.Crypto.Protocols.MPC.MaliciousGMW.gmwRabinOT_malicious_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.MaliciousGMW.gmwRabinOT_malicious_negligible`,
  `Cslib.Crypto.Protocols.MPC.MaliciousGMW.gmwRabinOT_error_lt_one_of_gt_log`:
  statistical malicious-with-abort security in `rabinOTWorld` for both circuit classes, plus
  biased-channel security and a concrete distinguishing bound for deterministic circuits.
  For a fixed circuit with positive OT round count, the unbiased error bound is negligible in
  `k` and below one when `6 * Real.log (2 * oracleRounds) < k`.
* `Cslib.Crypto.Protocols.MPC.MaliciousGMW.idealHybrid_twoPartyAnd_maliciousSecure`,
  `Cslib.Crypto.Protocols.MPC.MaliciousGMW.realHybridExecNoZK_eq`,
  `Cslib.Crypto.Protocols.MPC.MaliciousGMW.realHybridExecNoCom_eq`,
  `Cslib.Crypto.Protocols.MPC.MaliciousGMW.noZK_breaks_twoPartyAnd`,
  `Cslib.Crypto.Protocols.MPC.MaliciousGMW.noComBeforeCT_breaks_twoPartyMul`: positive
  `twoPartyAndProtocol` malicious security, unfolding equations for the ablated execution
  models, and necessity separations for `F_ZK^Ω` (`= 1`) and pre-coin-toss `F_Com` (`≥ 1 / 2`).

## Scope

* Both protocols use the `(F_CT, F_Com, F_ZK^Ω)` hybrid with the stated Rabin-OT channel,
  unrestricted `noncomputable` simulators and fixed Boolean circuits (`#1212`, `#5293`).
  For `gmwRabinOTRandomizedProtocol`, proper coalitions reduce to
  `semiHonestAdvantage_gmwRabinOTRandomized_le`. At full corruption (`I = Finset.univ`), the
  simulator receives all inputs and runs the real execution to reproduce the adversary's
  output. There are no honest outputs to match.
* `idealHybrid_perturbed_statisticallyMaliciousSecure` models an independent, non-adaptive
  per-party Phase-2 coin sampler perturbation (`OracleComp.pi sampleCoins'`).
-/

public section

namespace Cslib.Crypto.Protocols.MPC.MaliciousGMW

open Cslib Cslib.Circuits Cslib.ProbComp Cslib.Crypto Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.Malicious Cslib.Probability
open scoped ENNReal NNReal

/-! ### 1. Hybrid World and Coin-Tossing Perturbation Bounds -/

/-- Shifting `MultiOracleWorld` from `W₁` to `W₂` by at most `δ` in `CloseTo` distance per
oracle invocation perturbs `execSteps verify steps W` by at most `sc.oracleRounds * δ` for any
verification predicate `verify`. -/
theorem closeTo_execSteps_of_oracle {m : ℕ} {spec : MultiOracleSpec}
    {In Coins Extra State Out : Fin m → Type} {sc : Schedule m spec}
    {C : Finset (Fin m)} {AdvOut StA : Type}
    (verify : StepVerify In Coins Extra) (steps : Steps State Out sc)
    (W₁ W₂ : MultiOracleWorld spec) (δ : ℝ≥0∞)
    (hW : ∀ op q, CloseTo (ProbComp.eval (W₁ op q)) (ProbComp.eval (W₂ op q)) δ)
    (comX : (i : Fin m) → In i) (comR : (i : Fin m) → Coins i)
    (recon : (i : Fin m) → In i → Coins i → State i)
    (strat : ActiveStrategy Extra C AdvOut sc StA) (stA : StA) :
    CloseTo (execSteps verify steps W₁ comX comR recon strat stA)
      (execSteps verify steps W₂ comX comR recon strat stA)
      ((sc.oracleRounds : ℝ≥0∞) * δ) := by
  induction steps generalizing StA with
  | done _ =>
    cases strat with
    | done finish => simp [execSteps_done, Schedule.oracleRounds]
  | message send next ih =>
    cases strat with
    | message act onAbort recvA nextStrat =>
      rw [execSteps_message, execSteps_message, Schedule.oracleRounds]
      peel_binds actOut
      rcases actOut with ⟨cont, cand, stMid⟩
      dsimp only
      split_ifs with hcond
      · peel_binds stNext
        exact (ih _ nextStrat stNext).mono (by simp)
      · exact (CloseTo.refl _).mono bot_le
  | oracle query next ih =>
    cases strat with
    | oracle act onAbort recvA nextStrat =>
      rw [execSteps_oracle, execSteps_oracle, Schedule.oracleRounds]
      peel_binds actOut
      rcases actOut with ⟨cont, cand, stMid⟩
      dsimp only
      split_ifs with hall
      · rename_i sc' _ _
        refine ((hW _ _).bind (δ := (sc'.oracleRounds : ℝ≥0∞) * δ) fun _ _ => ?_).mono ?_
        · peel_binds stNext
          exact ih _ nextStrat stNext
        · push_cast
          rw [add_mul, one_mul, add_comm]
      · exact (CloseTo.refl _).mono bot_le

/-- Re-wrap an `ActiveAdversary` after replacing a protocol's `sampleCoins` field while preserving
its `steps` schedule. -/
@[expose] def ActiveAdversary.withSampleCoins {m : ℕ} {spec : MultiOracleSpec}
    {sc : Schedule m spec} {In Coins Out : Fin m → Type}
    {proto : Protocol m spec sc In Coins Out}
    (sampleCoins' : (i : Fin m) → ProbComp (Coins i))
    {C : Finset (Fin m)} {AdvOut : Type} (A : ActiveAdversary proto C AdvOut) :
    ActiveAdversary { proto with sampleCoins := sampleCoins' } C AdvOut where
  State1 := A.State1
  State2 := A.State2
  phase1Commit := A.phase1Commit
  onAbort1 := A.onAbort1
  phase2CoinToss := A.phase2CoinToss
  onAbort2 := A.onAbort2
  phase3 := A.phase3

/-- Replacing `proto.sampleCoins` by `sampleCoins'` (`ε_ct i`-close per party) and `W₁` by
`W₂` (`δ`-close per oracle query) perturbs `realHybridExec` by at most
`(∑ i, ε_ct i) + sc.oracleRounds * δ`. -/
theorem closeTo_realHybridExec_of_sampleCoins_and_oracle {m : ℕ} {spec : MultiOracleSpec}
    {sc : Schedule m spec} {In Coins Out : Fin m → Type}
    (proto : Protocol m spec sc In Coins Out)
    (sampleCoins' : (i : Fin m) → ProbComp (Coins i))
    (W₁ W₂ : MultiOracleWorld spec) (ε_ct : Fin m → ℝ≥0∞) (δ : ℝ≥0∞)
    (hct : ∀ i, CloseTo (ProbComp.eval (sampleCoins' i)) (ProbComp.eval (proto.sampleCoins i))
      (ε_ct i))
    (hW : ∀ op q, CloseTo (ProbComp.eval (W₁ op q)) (ProbComp.eval (W₂ op q)) δ)
    (C : Finset (Fin m)) {AdvOut : Type} (A : ActiveAdversary proto C AdvOut)
    (x : (i : Fin m) → In i) :
    CloseTo (realHybridExec { proto with sampleCoins := sampleCoins' } W₁ C
        (A.withSampleCoins sampleCoins') x)
      (realHybridExec proto W₂ C A x)
      ((∑ i : Fin m, ε_ct i) + (sc.oracleRounds : ℝ≥0∞) * δ) := by
  have hpi : CloseTo (ProbComp.eval (OracleComp.pi sampleCoins'))
      (ProbComp.eval (OracleComp.pi proto.sampleCoins)) (∑ i : Fin m, ε_ct i) := by
    rw [ProbComp.eval_pi_eq_piFin, ProbComp.eval_pi_eq_piFin]
    exact CloseTo.piFin_sum hct
  rw [realHybridExec_eq, realHybridExec_eq]
  dsimp only [ActiveAdversary.withSampleCoins]
  peel_binds commitOut
  rcases commitOut with ⟨comC, st1⟩
  dsimp only
  split_ifs with hcom
  · refine hpi.bind fun comR _ => ?_
    peel_binds ctOut
    rcases ctOut with ⟨ok2, st2⟩
    dsimp only
    split_ifs with hok2
    · exact closeTo_execSteps_of_oracle (verifyHybrid In Coins) proto.steps W₁ W₂ δ hW _ _ _ _ _
    · exact (CloseTo.refl _).mono bot_le
  · exact (CloseTo.refl _).mono bot_le

/-- Combined statistical malicious-with-abort security under perturbed `F_CT` coin sampling
(`∑ i, ε_ct i`), oracle-world approximation (`sc.oracleRounds * δ`), and statistical semi-honest
privacy (`ε_sh` in `W_ideal`). -/
theorem idealHybrid_perturbed_statisticallyMaliciousSecure {m : ℕ} {spec : MultiOracleSpec}
    {sc : Schedule m spec} {In Coins Out : Fin m → Type} {k : ℕ}
    (proto : Protocol m spec sc In Coins Out)
    (sampleCoins' : (i : Fin m) → ProbComp (Coins i))
    (W_real W_ideal : MultiOracleWorld spec) (f : Functionality m In Out)
    (fOpt : OptFunctionality (Fin m) In Out) (hfOpt : OptAgreesOnSome fOpt f)
    (S_sh : (I : Finset (Fin m)) → CoalitionSimulator sc In Coins Out I)
    {ε_sh δ : ℝ≥0∞} {ε_ct : Fin m → ℝ≥0∞}
    (hsh : StatisticallySemiHonestPrivateLe k proto W_ideal f S_sh ε_sh)
    (hct : ∀ i, CloseTo (ProbComp.eval (sampleCoins' i)) (ProbComp.eval (proto.sampleCoins i))
      (ε_ct i))
    (hW : ∀ op q, CloseTo (ProbComp.eval (W_real op q)) (ProbComp.eval (W_ideal op q)) δ) :
    StatisticallyMaliciousSecure .withAbort k
      (ε_sh + (∑ i : Fin m, ε_ct i) + (sc.oracleRounds : ℝ≥0∞) * δ)
      (idealHybridRealModel { proto with sampleCoins := sampleCoins' } W_real) fOpt := by
  intro C hC ⟨AdvOut, A⟩
  let A₀ : ActiveAdversary proto C AdvOut :=
    ⟨A.State1, A.State2, A.phase1Commit, A.onAbort1, A.phase2CoinToss, A.onAbort2, A.phase3⟩
  refine ⟨gmwMaliciousSim proto (S_sh C) A₀, fun x => ?_⟩
  have hpert := closeTo_realHybridExec_of_sampleCoins_and_oracle proto sampleCoins' W_real W_ideal
    ε_ct δ hct hW C A₀ x
  have hid := idealHybrid_malicious_secure_stat_at proto W_ideal f fOpt hfOpt (S_sh C) (hsh C hC)
    A₀ x
  exact (hpert.trans hid).mono (le_of_eq (by ac_rfl))

/-! ### 2. Variational Bridge and Full-Circuit Malicious GMW over Rabin OT -/

/-- Any protocol whose unbounded semi-honest distinguishing advantage against `S` is at most
`ε : ℝ≥0` for all `ProbComp Bool` distinguishers satisfies `CloseTo` at distance `(ε : ℝ≥0∞)`. -/
theorem closeTo_idealJoint_of_forall_semiHonestAdvantage_le {m : ℕ} {spec : MultiOracleSpec}
    {sc : Schedule m spec} {In Coins Out : Fin m → Type}
    (proto : Protocol m spec sc In Coins Out) (W : MultiOracleWorld spec)
    (f : Functionality m In Out) (I : Finset (Fin m))
    (S : CoalitionSimulator sc In Coins Out I) (x : (i : Fin m) → In i) {ε : ℝ≥0}
    (hadv : ∀ D : ((i : I) → PartyView In Coins sc i) × ((i : Fin m) → Out i) → ProbComp Bool,
      semiHonestAdvantage proto W f I S x D ≤ ε) :
    CloseTo (ProbComp.eval (idealJoint f I S x)) (proto.realJoint W I x) (ε : ℝ≥0∞) := by
  classical
  refine Game.closeTo_of_advantage_decide_le fun E => ?_
  have h := hadv fun r => pure (decide (r ∈ E))
  rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
  simpa only [semiHonestAdvantage, ProbComp.eval_bind, ProbComp.eval_pure, Function.comp_def]
    using h

/-- Concrete fixed-circuit statistical error bound
`(gmwOT12Schedule m n out C).oracleRounds * Real.toNNReal (2 * Real.exp (-(k : ℝ) / 6))`
for `gmwRabinOTProtocol` in `rabinOTWorld`. -/
@[expose] noncomputable def gmwRabinOTError (m n out k : ℕ)
    (C : Circuit Boolean.signature (m * n) (m * out)) : ℝ≥0 :=
  ((gmwOT12Schedule m n out C).oracleRounds : ℝ≥0) *
    Real.toNNReal (2 * Real.exp (-(k : ℝ) / 6))

private theorem gmwRabinOT_semiHonest_closeTo (m n out k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * out)) (I : Finset (Fin m))
    (x : (i : Fin m) → BitString n) :
    CloseTo
      (ProbComp.eval (idealJoint (Functionality.ofDeterministic (circuitFunctionality m n out C))
        I (gmwRabinOTSim m n out k C I) x))
      ((gmwRabinOTProtocol m n out k C).realJoint rabinOTWorld I x)
      ((gmwRabinOTError m n out k C : ℝ≥0) : ℝ≥0∞) := by
  refine closeTo_idealJoint_of_forall_semiHonestAdvantage_le _ _ _ _ _ _ fun D => ?_
  refine NNReal.coe_le_coe.mp ?_
  have h := semiHonestAdvantage_gmwRabinOT_le m n out k C I x D
  simpa only [gmwRabinOTError, NNReal.coe_mul, NNReal.coe_natCast,
    Real.coe_toNNReal _ (by positivity : 0 ≤ 2 * Real.exp (-(k : ℝ) / 6))] using h

/-- **Deterministic GMW over Crépeau's `3 * k`-Rabin-OT in `(F_CT, F_Com, F_ZK^Ω, rabinOTWorld)`:**
for every deterministic Boolean circuit `C`, security parameter `k`, and coalition up to `m`
parties, `(gmwRabinOTProtocol m n out k C)` achieves statistical malicious-with-abort security
with error `oracleRounds * Real.toNNReal (2 * Real.exp (-k / 6))` (`#1212`, `#5293`). -/
theorem idealHybrid_gmwRabinOT_maliciousSecure (m n out k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * out))
    (defaultIn : (i : Fin m) → BitString n) :
    StatisticallyMaliciousSecure .withAbort m
      ((gmwRabinOTError m n out k C : ℝ≥0) : ℝ≥0∞)
      (idealHybridRealModel (gmwRabinOTProtocol m n out k C) rabinOTWorld)
      (OptFunctionality.ofTotalFunctionality defaultIn
        (Functionality.ofDeterministic (circuitFunctionality m n out C))) :=
  idealHybrid_statisticallyMaliciousSecure (gmwRabinOTProtocol m n out k C) rabinOTWorld
    (Functionality.ofDeterministic (circuitFunctionality m n out C)) _
    (optAgreesOnSome_ofTotalFunctionality _ _) (gmwRabinOTSim m n out k C)
    fun I _ x => gmwRabinOT_semiHonest_closeTo m n out k C I x

/-- **Deterministic GMW over a `biasedRationalRabinOTWorld a b` channel:** composes the
`oracleRounds * (2 * exp (-k / 6))` Crépeau OT error with `3 * k * oracleRounds` biased Rabin-OT
channel hops (`|((min a b : ℕ) : ℝ) / b - 1 / 2|`). -/
theorem idealHybrid_gmwRabinOT_biased_maliciousSecure (m n out k a b : ℕ)
    [NeZero m] [NeZero b] (C : Circuit Boolean.signature (m * n) (m * out))
    (defaultIn : (i : Fin m) → BitString n) :
    StatisticallyMaliciousSecure .withAbort m
      (((gmwRabinOTError m n out k C : ℝ≥0) : ℝ≥0∞) +
        ((3 * k * (gmwOT12Schedule m n out C).oracleRounds : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal |((min a b : ℕ) : ℝ) / b - 1 / 2|)
      (idealHybridRealModel (gmwRabinOTProtocol m n out k C) (biasedRationalRabinOTWorld a b))
      (OptFunctionality.ofTotalFunctionality defaultIn
        (Functionality.ofDeterministic (circuitFunctionality m n out C))) := by
  have hpert := idealHybrid_perturbed_statisticallyMaliciousSecure (k := m)
    (gmwRabinOTProtocol m n out k C) (gmwRabinOTProtocol m n out k C).sampleCoins
    (biasedRationalRabinOTWorld a b) rabinOTWorld
    (Functionality.ofDeterministic (circuitFunctionality m n out C))
    (OptFunctionality.ofTotalFunctionality defaultIn
      (Functionality.ofDeterministic (circuitFunctionality m n out C)))
    (optAgreesOnSome_ofTotalFunctionality _ _) (gmwRabinOTSim m n out k C)
    (fun I _ x => gmwRabinOT_semiHonest_closeTo m n out k C I x) (fun _ => CloseTo.refl _)
    fun op q => by
      obtain rfl := PUnit.ext op ()
      exact (closeTo_rabinOTWorld_biasedRational a b q).symm
  simpa [gmwRabinOTProtocol, gmwRabinOTSchedule, oracleRounds_gmwRabinOTSchedule] using hpert

/-- **Randomized GMW over Crépeau's `3 * k`-Rabin-OT in `(F_CT, F_Com, F_ZK^Ω, rabinOTWorld)`:**
for every randomized Boolean circuit `C`, security parameter `k`, and coalition up to `m` parties,
`gmwRabinOTRandomizedProtocol m coins n out k C` achieves statistical malicious-with-abort security
with error `oracleRounds * Real.toNNReal (2 * Real.exp (-k / 6))` (`#1212`, `#5293`). Proper
coalitions `I ≠ Finset.univ` reduce to `semiHonestAdvantage_gmwRabinOTRandomized_le`, while
`I = Finset.univ` has empty `ExecutionOutcome.honestOut` and simulates `realHybridExec` directly
with zero error. -/
theorem idealHybrid_gmwRabinOTRandomized_maliciousSecure
    (m coins n out k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n + coins) (m * out))
    (defaultIn : (i : Fin m) → BitString n) :
    StatisticallyMaliciousSecure .withAbort m
      ((gmwRabinOTError m (n + coins) out k (C.comp (xorPreludeCircuit m n coins)) : ℝ≥0) : ℝ≥0∞)
      (idealHybridRealModel (gmwRabinOTRandomizedProtocol m coins n out k C) rabinOTWorld)
      (OptFunctionality.ofTotalFunctionality defaultIn
        (randomizedCircuitFunctionality m coins n out C)) := by
  intro I _ ⟨AdvOut, A⟩
  by_cases huniv : I = Finset.univ
  · let S : AbortSimulator (Fin m) (fun _ => BitString n) (fun _ => BitString out) I AdvOut :=
      { State := (i : Fin m) → BitString n
        chooseInput := fun xI =>
          PMF.pure (fun _ => none, fun i => xI ⟨i, huniv ▸ Finset.mem_univ i⟩)
        decideDelivery := fun x' _ =>
          (realHybridExec (gmwRabinOTRandomizedProtocol m coins n out k C)
            rabinOTWorld I A x').map fun o => (fun _ _ => false, o.advOut) }
    refine ⟨S, fun x => ?_⟩
    have hid : idealWithAbort
        (OptFunctionality.ofTotalFunctionality defaultIn
          (randomizedCircuitFunctionality m coins n out C)) I S x =
        realHybridExec (gmwRabinOTRandomizedProtocol m coins n out k C) rabinOTWorld I A x := by
      dsimp only [idealWithAbort, S]
      rw [PMF.pure_bind]
      dsimp only
      have hmap : ∀ y : (i : Fin m) → BitString out,
          ((realHybridExec (gmwRabinOTRandomizedProtocol m coins n out k C)
              rabinOTWorld I A x).map fun o => (fun _ _ => false, o.advOut)).map
            (fun p => ⟨fun i hi =>
              if I.Nonempty then
                if p.1 i hi then some (y i) else none
              else some (y i), p.2⟩) =
            realHybridExec (gmwRabinOTRandomizedProtocol m coins n out k C) rabinOTWorld I A x := by
        intro y
        have hcomp :
            (fun p : ((i : Fin m) → i ∉ I → Bool) × AdvOut =>
              (⟨fun i hi =>
                if I.Nonempty then
                  if p.1 i hi then some (y i) else none
                else some (y i), p.2⟩ :
                ExecutionOutcome (Fin m) (fun _ => BitString out) I AdvOut)) ∘
              (fun o : ExecutionOutcome (Fin m) (fun _ => BitString out) I AdvOut =>
                ((fun _ _ => false), o.advOut)) = id :=
          funext fun o => ExecutionOutcome.ext
            (funext fun i => funext fun hi => (hi (huniv ▸ Finset.mem_univ i)).elim) rfl
        rw [PMF.map_comp, hcomp, PMF.map_id]
      simp_rw [hmap]
      exact PMF.bind_const _ _
    dsimp only [idealExec, idealHybridRealModel]
    rw [hid]
    exact (CloseTo.refl _).mono bot_le
  · refine ⟨gmwMaliciousSim (gmwRabinOTRandomizedProtocol m coins n out k C)
      (gmwRabinOTRandomizedSim m coins n out k C I) A, fun x => ?_⟩
    refine idealHybrid_malicious_secure_stat_at
      (gmwRabinOTRandomizedProtocol m coins n out k C) rabinOTWorld
      (randomizedCircuitFunctionality m coins n out C) _
      (optAgreesOnSome_ofTotalFunctionality _ _)
      (gmwRabinOTRandomizedSim m coins n out k C I) (fun x' => ?_) A x
    refine closeTo_idealJoint_of_forall_semiHonestAdvantage_le _ _ _ _ _ _ fun D => ?_
    refine NNReal.coe_le_coe.mp ?_
    have h := semiHonestAdvantage_gmwRabinOTRandomized_le m coins n out k C I huniv x' D
    simpa only [gmwRabinOTError, NNReal.coe_mul, NNReal.coe_natCast,
      Real.coe_toNNReal _ (by positivity : 0 ≤ 2 * Real.exp (-(k : ℝ) / 6))] using h

/-- Concrete `Game.IndistinguishableWithin` lift for deterministic `gmwRabinOTProtocol` in
`idealHybridRealModel ... rabinOTWorld` over arbitrary `{Resource, Within}` (`#1212`, `#5293`). -/
theorem gmwRabinOT_malicious_indistinguishableWithin (m n out : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * out))
    (defaultIn : (i : Fin m) → BitString n) (C_corrupt : Finset (Fin m))
    (A : (k : ℕ) → (idealHybridRealModel (gmwRabinOTProtocol m n out k C) rabinOTWorld).Adv
      C_corrupt) :
    ∃ S : (k : ℕ) → AbortSimulator (Fin m) (fun _ => BitString n) (fun _ => BitString out)
        C_corrupt ((idealHybridRealModel (gmwRabinOTProtocol m n out k C) rabinOTWorld).AdvOut
          (A k)),
      ∀ (x : (i : Fin m) → BitString n) {Resource : Type*}
        (Within : ℕ → Resource → ((k : ℕ) → ExecutionOutcome (Fin m) (fun _ => BitString out)
          C_corrupt ((idealHybridRealModel (gmwRabinOTProtocol m n out k C)
            rabinOTWorld).AdvOut (A k)) → Game) → Prop),
        Game.IndistinguishableWithin
          (maliciousRealGame (fun k => idealHybridRealModel (gmwRabinOTProtocol m n out k C)
            rabinOTWorld) C_corrupt A x)
          (maliciousIdealGame .withAbort (OptFunctionality.ofTotalFunctionality defaultIn
            (Functionality.ofDeterministic (circuitFunctionality m n out C))) C_corrupt
            (fun k => (idealHybridRealModel (gmwRabinOTProtocol m n out k C)
              rabinOTWorld).AdvOut (A k)) S x)
          Within (fun k _ => gmwRabinOTError m n out k C) :=
  StatisticallyMaliciousSecure.indistinguishableWithin
    (fun k => idealHybrid_gmwRabinOT_maliciousSecure m n out k C defaultIn)
    (C_corrupt.card_le_univ.trans_eq (Fintype.card_fin m)) A

/-- Fixed-circuit negligibility in `k` of the concrete `gmwRabinOTError` bound (`#1212`, `#5293`).
-/
theorem gmwRabinOT_malicious_negligible (m n out : ℕ)
    (C : Circuit Boolean.signature (m * n) (m * out)) :
    Negligible (fun k => gmwRabinOTError m n out k C) := by
  refine negligible_of_coe_le (negligible_toNNReal_mul_exp_neg_div
    (((gmwOT12Schedule m n out C).oracleRounds : ℝ) * 2) (a := 6) (by norm_num)) fun k => ?_
  simp only [gmwRabinOTError, NNReal.coe_mul, NNReal.coe_natCast,
    Real.coe_toNNReal _ (by positivity : 0 ≤ 2 * Real.exp (-(k : ℝ) / 6))]
  exact le_of_eq (by ring)

/-- Explicit non-vacuous `< 1` regime for `gmwRabinOTError`: whenever the circuit uses
`0 < oracleRounds` and `6 * Real.log (2 * oracleRounds) < k`, the malicious error bound is
strictly less than `1`. -/
theorem gmwRabinOT_error_lt_one_of_gt_log (m n out k : ℕ)
    (C : Circuit Boolean.signature (m * n) (m * out))
    (hpos : 0 < (gmwOT12Schedule m n out C).oracleRounds)
    (hk : 6 * Real.log (2 * ((gmwOT12Schedule m n out C).oracleRounds : ℝ)) < (k : ℝ)) :
    (gmwRabinOTError m n out k C : ℝ) < 1 := by
  have hr : (0 : ℝ) < (gmwOT12Schedule m n out C).oracleRounds := Nat.cast_pos.mpr hpos
  have hlog : Real.log (2 * ((gmwOT12Schedule m n out C).oracleRounds : ℝ)) < (k : ℝ) / 6 := by
    linarith
  have hexp := (Real.log_lt_iff_lt_exp (by positivity)).mp hlog
  have hinv : Real.exp (-(k : ℝ) / 6) < (2 * ((gmwOT12Schedule m n out C).oracleRounds : ℝ))⁻¹ := by
    rw [show -(k : ℝ) / 6 = -((k : ℝ) / 6) by ring, Real.exp_neg]
    exact inv_strictAnti₀ (by positivity) hexp
  have hmul : ((gmwOT12Schedule m n out C).oracleRounds : ℝ) * (2 * Real.exp (-(k : ℝ) / 6)) <
      1 := by
    have hlt := mul_lt_mul_of_pos_left hinv (by positivity : 0 < 2 *
      ((gmwOT12Schedule m n out C).oracleRounds : ℝ))
    have h1 : 2 * ((gmwOT12Schedule m n out C).oracleRounds : ℝ) *
        (2 * ((gmwOT12Schedule m n out C).oracleRounds : ℝ))⁻¹ = 1 :=
      mul_inv_cancel₀ (by positivity)
    linarith [hlt, h1]
  simpa only [gmwRabinOTError, NNReal.coe_mul, NNReal.coe_natCast,
    Real.coe_toNNReal _ (by positivity : 0 ≤ 2 * Real.exp (-(k : ℝ) / 6))] using hmul

/-! ### 3. Separating Individual Hybrid Primitives (`F_ZK^Ω` and Pre-Coin-Toss `F_Com`) -/

/-- Positive idealized `(F_CT, F_Com, F_ZK^Ω)`-hybrid malicious-with-abort security of
`twoPartyAndProtocol` in `ot14World` against every static coalition `C : Finset (Fin 2)`
(counterpart to `uncompiled_twoPartyAnd_advantage_eq_one` and `noZK_breaks_twoPartyAnd`). -/
theorem idealHybrid_twoPartyAnd_maliciousSecure :
    PerfectMaliciousSecure .withAbort 2 (idealHybridRealModel twoPartyAndProtocol ot14World)
      twoPartyAndOptFunctionality :=
  idealHybrid_perfectMaliciousSecure twoPartyAndProtocol ot14World twoPartyAndFunctionality _
    (optAgreesOnSome_ofTotalFunctionality _ _) twoPartyAndSim
    fun I _ => perfectSemiHonestPrivate_twoPartyAnd I

/-- Hybrid execution that enforces `F_Com` and `F_CT` identically to `realHybridExec`, omitting
only Phase-3 `F_ZK^Ω` verification (using a vacuous verifier). -/
noncomputable def realHybridExecNoZK {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (W : MultiOracleWorld spec) (C : Finset (Fin m)) {AdvOut : Type}
    (A : ActiveAdversary proto C AdvOut) (x : (i : Fin m) → In i) :
    PMF (ExecutionOutcome (Fin m) Out C AdvOut) :=
  (A.phase1Commit (C.restrict x)).bind fun ⟨comC, st1⟩ =>
    if hcom : ∀ i : C, (comC i).isSome then
      let x'C : (i : C) → In i.val := fun i => (comC i).get (hcom i)
      (ProbComp.eval (OracleComp.pi proto.sampleCoins)).bind fun comR =>
        (A.phase2CoinToss st1 (fun i => comR i.val)).bind fun ⟨ok2, st2⟩ =>
          if allCorruptTrue C ok2 then
            execSteps (fun _ {_ _} _ _ _ _ _ _ => true) proto.steps W (patchInput C x x'C) comR
              (fun _ xi ri => (xi, ri)) A.phase3 st2
          else
            (A.onAbort2 st2).map fun a => ⟨fun _ _ => none, a⟩
    else
      (A.onAbort1 st1).map fun a => ⟨fun _ _ => none, a⟩

/-- Unfolding equation for `realHybridExecNoZK` matching `HybridModel.realHybridExec_eq`. -/
theorem realHybridExecNoZK_eq {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (W : MultiOracleWorld spec) (C : Finset (Fin m)) {AdvOut : Type}
    (A : ActiveAdversary proto C AdvOut) (x : (i : Fin m) → In i) :
    realHybridExecNoZK proto W C A x =
      (A.phase1Commit (C.restrict x)).bind fun ⟨comC, st1⟩ =>
        if hcom : ∀ i : C, (comC i).isSome then
          let x'C : (i : C) → In i.val := fun i => (comC i).get (hcom i)
          (ProbComp.eval (OracleComp.pi proto.sampleCoins)).bind fun comR =>
            (A.phase2CoinToss st1 (fun i => comR i.val)).bind fun ⟨ok2, st2⟩ =>
              if allCorruptTrue C ok2 then
                execSteps (fun _ {_ _} _ _ _ _ _ _ => true) proto.steps W (patchInput C x x'C)
                  comR (fun _ xi ri => (xi, ri)) A.phase3 st2
              else
                (A.onAbort2 st2).map fun a => ⟨fun _ _ => none, a⟩
        else
          (A.onAbort1 st1).map fun a => ⟨fun _ _ => none, a⟩ := by
  rfl

private def otFlipNoZKQuery (c₀ : Bool) (s : Fin (ot14Spec.arity ()))
    (hs : Function.Embedding.refl (Fin 2) s ∈ ({0} : Finset (Fin 2))) :
    Option (ot14Spec.Query () s × (Bool × Fin.cases Bool (fun _ => Unit)
      (Function.Embedding.refl (Fin 2) s))) :=
  Fin.cases
    (fun _ =>
      let q0 : ot14Spec.Query () 0 := fun idx =>
        !(twoPartyMulResidual (fin4ToBoolPair idx) (false, false) c₀)
      some (q0, (false, c₀)))
    (fun j hj => absurd hj (by
      fin_cases j
      decide)) s hs

/-- Active adversary against `twoPartyAndProtocol` at `C = {0}` that commits `false` honestly in
`F_Com` and accepts `F_CT`, then flips its `ot14Spec` query when `F_ZK^Ω` is omitted. -/
noncomputable def otFlipNoZKAdversary :
    ActiveAdversary twoPartyAndProtocol ({0} : Finset (Fin 2)) Unit where
  State1 := Unit
  State2 := Bool
  phase1Commit _ := PMF.pure (fun _ => some false, ())
  onAbort1 _ := PMF.pure ()
  phase2CoinToss _ rC := PMF.pure (fun _ => true, rC ⟨0, by decide⟩)
  onAbort2 _ := PMF.pure ()
  phase3 :=
    .oracle
      (fun c₀ => PMF.pure (fun _ => true, fun s hs => otFlipNoZKQuery c₀ s hs, c₀))
      (fun _ => PMF.pure ())
      (fun c₀ _ => PMF.pure c₀)
      (.message
        (fun c₀ => PMF.pure (fun _ => true, fun _ => some (c₀, (false, c₀)), c₀))
        (fun _ => PMF.pure ())
        (fun c₀ _ => PMF.pure c₀)
        (.message
          (fun c₀ => PMF.pure (fun _ => true, fun h => absurd h.1 (by decide), c₀))
          (fun _ => PMF.pure ())
          (fun c₀ _ => PMF.pure c₀)
          (.done fun _ => PMF.pure (fun _ => true, ()))))

private theorem noZK_otFlip_eval :
    (realHybridExecNoZK twoPartyAndProtocol ot14World ({0} : Finset (Fin 2))
        otFlipNoZKAdversary andAttackInput).bind andAttackDistinguisher = PMF.pure true := by
  dsimp only [realHybridExecNoZK]
  have h_phase1 :
      otFlipNoZKAdversary.phase1Commit (({0} : Finset (Fin 2)).restrict andAttackInput) =
        PMF.pure (α := ((i : ({0} : Finset (Fin 2))) → Option Bool) ×
            otFlipNoZKAdversary.State1)
          (fun _ => some false, ()) :=
    rfl
  rw [h_phase1, PMF.pure_bind]
  dsimp only
  split_ifs with hcom
  · have hsample : ProbComp.eval (OracleComp.pi twoPartyAndProtocol.sampleCoins) =
        (PMF.uniformOfFintype Bool).map twoPartyMulCoins := eval_pi_twoPartyMulCoins
    rw [hsample, PMF.bind_map, PMF.bind_bind]
    refine (PMF.bind_congr_on_support _ _ _ fun c₀ _ => ?_).trans (PMF.bind_const _ _)
    dsimp only [Function.comp_def]
    have h_phase2 :
        otFlipNoZKAdversary.phase2CoinToss () (fun i => twoPartyMulCoins c₀ i.val) =
          PMF.pure (α := ((i : ({0} : Finset (Fin 2))) → Bool) × otFlipNoZKAdversary.State2)
            (fun _ => true, c₀) :=
      rfl
    rw [h_phase2, PMF.pure_bind]
    dsimp only [otFlipNoZKAdversary, twoPartyAndProtocol]
    rw [ite_eq_left (by simp [allCorruptTrue_eq_true_iff]), execSteps_oracle, PMF.pure_bind]
    dsimp only
    split_ifs with hall
    · have hq : (fun s => (resolveGuard (Function.Embedding.refl (Fin 2) s ∈ ({0} : Finset (Fin 2)))
          (twoPartyAndQuery s (patchInput ({0} : Finset (Fin 2)) andAttackInput
            (fun i => (Option.some false).get (hcom i)) ((Function.Embedding.refl (Fin 2)) s),
            twoPartyMulCoins c₀ ((Function.Embedding.refl (Fin 2)) s)))
          (otFlipNoZKQuery c₀ s) (fun _ _ => true)).get (hall.2 s)) =
          Fin.cases
            (fun idx => !(twoPartyMulResidual (fin4ToBoolPair idx) (false, false) c₀))
            (fun _ => boolPairToFin4 (false, false)) := by
        funext s
        fin_cases s <;> rfl
      rw [hq]
      have h01 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) ∧
          (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by
        decide
      simp only [ot14World, ProbComp.eval_pure, PMF.pure_bind, execSteps_message, execSteps_done,
        PMF.pure_map, resolveGuard, allCorruptTrue_eq_true_iff, h01, false_and, not_false_eq_true,
        implies_true, and_true, Option.isSome_some, Option.get_some, ↓reduceDIte, ↓reduceIte]
      simp only [andAttackDistinguisher, ot14Answer, twoPartyAndOutput,
        twoPartyMulResidual, Round.deliverMessage, Round.deliverOracle, boolPairToFin4,
        fin4ToBoolPair]
      cases c₀ <;> rfl
    · exfalso
      refine hall ⟨by simp [allCorruptTrue_eq_true_iff], fun s => ?_⟩
      fin_cases s <;> rfl
  · exfalso
    exact hcom fun _ => rfl

/-- **Necessity of `F_ZK^Ω` alone (`advantage = 1`)**: even when `F_Com` and `F_CT` remain ideal,
omitting `F_ZK^Ω` allows `otFlipNoZKAdversary` to break `twoPartyAndProtocol` with exact
distinguishing advantage `1` against every `AbortSimulator`. -/
theorem noZK_breaks_twoPartyAnd
    (S : AbortSimulator (Fin 2) (fun _ => Bool) (fun _ => Bool) ({0} : Finset (Fin 2)) Unit) :
    Game.advantage
      ((realHybridExecNoZK twoPartyAndProtocol ot14World ({0} : Finset (Fin 2))
        otFlipNoZKAdversary andAttackInput).bind andAttackDistinguisher)
      ((idealWithAbort twoPartyAndOptFunctionality ({0} : Finset (Fin 2)) S andAttackInput).bind
        andAttackDistinguisher) = 1 := by
  rw [noZK_otFlip_eval, ideal_twoPartyAnd_andAttackDistinguisher_eq_pure_false S]
  exact Game.advantage_pure_of_ne (by decide)

/-- Active adversary in the `(F_CT, F_ZK^Ω)`-hybrid variant where `F_CT` runs before input
commitment (`F_Com`), allowing the coalition to pick `(comC, ok2)` after observing `r_C` while
still enforcing `F_ZK^Ω` on `(x'_C, r_C)` throughout Phase 3. -/
structure ActiveAdversaryNoCom {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (C : Finset (Fin m)) (AdvOut : Type) where
  /-- State carried into Phase 3 after `F_CT` and adaptive input commitment. -/
  State : Type
  /-- Choose effective inputs `Option (In i)` and continuation flags after receiving `F_CT`
  coins `r_C`. -/
  chooseAfterCT : ((i : C) → In i.val) → ((i : C) → Coins i.val) →
    PMF (((i : C) → Option (In i.val)) × ((i : C) → Bool) × State)
  /-- Finalizer if any corrupted party refuses input commitment or aborts after `F_CT`. -/
  onAbort : State → PMF AdvOut
  /-- Phase 3: `F_ZK^Ω`-enforced interactive strategy relative to chosen `x'_C` and `r_C`. -/
  phase3 : ActiveStrategy (fun i => In i × Coins i) C AdvOut sc State

/-- Hybrid execution where `F_CT` precedes input commitment (`F_Com`) while `F_ZK^Ω` remains
enforced in Phase 3. -/
noncomputable def realHybridExecNoCom {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (W : MultiOracleWorld spec) (C : Finset (Fin m)) {AdvOut : Type}
    (A : ActiveAdversaryNoCom proto C AdvOut) (x : (i : Fin m) → In i) :
    PMF (ExecutionOutcome (Fin m) Out C AdvOut) :=
  (ProbComp.eval (OracleComp.pi proto.sampleCoins)).bind fun comR =>
    (A.chooseAfterCT (C.restrict x) (fun i => comR i.val)).bind fun ⟨comC, ok2, st⟩ =>
      if h : (∀ i : C, (comC i).isSome) ∧ allCorruptTrue C ok2 = true then
        let x'C : (i : C) → In i.val := fun i => (comC i).get (h.1 i)
        execSteps (verifyHybrid In Coins) proto.steps W (patchInput C x x'C) comR
          (fun _ xi ri => (xi, ri)) A.phase3 st
      else
        (A.onAbort st).map fun a => ⟨fun _ _ => none, a⟩

/-- Unfolding equation for `realHybridExecNoCom` matching `HybridModel.realHybridExec_eq`. -/
theorem realHybridExecNoCom_eq {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (W : MultiOracleWorld spec) (C : Finset (Fin m)) {AdvOut : Type}
    (A : ActiveAdversaryNoCom proto C AdvOut) (x : (i : Fin m) → In i) :
    realHybridExecNoCom proto W C A x =
      (ProbComp.eval (OracleComp.pi proto.sampleCoins)).bind fun comR =>
        (A.chooseAfterCT (C.restrict x) (fun i => comR i.val)).bind fun ⟨comC, ok2, st⟩ =>
          if h : (∀ i : C, (comC i).isSome) ∧ allCorruptTrue C ok2 = true then
            let x'C : (i : C) → In i.val := fun i => (comC i).get (h.1 i)
            execSteps (verifyHybrid In Coins) proto.steps W (patchInput C x x'C) comR
              (fun _ xi ri => (xi, ri)) A.phase3 st
          else
            (A.onAbort st).map fun a => ⟨fun _ _ => none, a⟩ := by
  rfl

/-- Concrete input `(true, true)` for the `F_Com`-after-`F_CT` attack on `twoPartyMulProtocol`. -/
@[expose] def mulNoComInput : Fin 2 → Bool × Bool := fun _ => (true, true)

/-- Distinguisher checking whether honest party `1` outputs `some true`. -/
@[expose] noncomputable def mulNoComDistinguisher :
    ExecutionOutcome (Fin 2) (fun _ => Bool) ({0} : Finset (Fin 2)) Unit → Game :=
  fun o => PMF.pure (decide (o.honestOut 1 (by decide) = some true))

/-- Adaptive coin-correlated adversary against `realHybridExecNoCom twoPartyMulProtocol` at
`C = {0}`: after seeing `c₀` from `F_CT`, picks `x'₀(c₀) := if c₀ then (true, true) else
(false, false)` so party `1` always outputs `true`, while passing every `F_ZK^Ω` check. -/
noncomputable def coinAdaptiveMulAdversary :
    ActiveAdversaryNoCom twoPartyMulProtocol ({0} : Finset (Fin 2)) Unit where
  State := (i : ({0} : Finset (Fin 2))) →
    (Bool × Bool) × Fin.cases Bool (fun _ => Unit) i.val ×
      ((Bool × Bool) × Fin.cases Bool (fun _ => Unit) i.val)
  chooseAfterCT _ rC :=
    let c₀ : Bool := rC ⟨0, by decide⟩
    let x'0 : Bool × Bool := if c₀ then (true, true) else (false, false)
    let x'C : (i : ({0} : Finset (Fin 2))) → Bool × Bool := fun _ => x'0
    PMF.pure (fun i => some (x'C i), fun _ => true, fun i => (x'C i, rC i, (x'C i, rC i)))
  onAbort _ := PMF.pure ()
  phase3 := honestRoundStrategy twoPartyMulProtocol.steps ({0} : Finset (Fin 2))

/-- **Necessity of `F_Com` before `F_CT` (`advantage ≥ 1 / 2`)**: even when both `F_CT` and
`F_ZK^Ω` are enforced, letting corrupted parties choose effective inputs after observing `F_CT`
coins breaks `twoPartyMulProtocol` with distinguishing advantage at least `1 / 2` against every
`AbortSimulator`. -/
theorem noComBeforeCT_breaks_twoPartyMul
    (S : AbortSimulator (Fin 2) (fun _ => Bool × Bool) (fun _ => Bool)
      ({0} : Finset (Fin 2)) Unit) :
    (1 / 2 : ℝ≥0) ≤
      Game.advantage
        ((realHybridExecNoCom twoPartyMulProtocol ot14World ({0} : Finset (Fin 2))
          coinAdaptiveMulAdversary mulNoComInput).bind mulNoComDistinguisher)
        ((idealWithAbort twoPartyMulOptFunctionality ({0} : Finset (Fin 2)) S mulNoComInput).bind
          mulNoComDistinguisher) := by
  have hreal : (realHybridExecNoCom twoPartyMulProtocol ot14World ({0} : Finset (Fin 2))
      coinAdaptiveMulAdversary mulNoComInput).bind mulNoComDistinguisher = PMF.pure true := by
    dsimp only [realHybridExecNoCom]
    rw [show ProbComp.eval (OracleComp.pi twoPartyMulProtocol.sampleCoins) =
      (PMF.uniformOfFintype Bool).map twoPartyMulCoins from eval_pi_twoPartyMulCoins,
      PMF.bind_map, PMF.bind_bind]
    refine (PMF.bind_congr_on_support _ _ _ fun c₀ _ => ?_).trans (PMF.bind_const _ _)
    dsimp only [Function.comp_def]
    let x'0 : Bool × Bool := if c₀ then (true, true) else (false, false)
    let st0 : coinAdaptiveMulAdversary.State :=
      fun i => (x'0, twoPartyMulCoins c₀ i.val, (x'0, twoPartyMulCoins c₀ i.val))
    have h_choose :
        coinAdaptiveMulAdversary.chooseAfterCT (({0} : Finset (Fin 2)).restrict mulNoComInput)
            (fun i => twoPartyMulCoins c₀ i.val) =
          PMF.pure (fun _ => some x'0, fun _ => true, st0) :=
      rfl
    rw [h_choose, PMF.pure_bind]
    dsimp only [st0, coinAdaptiveMulAdversary]
    rw [dite_eq_left ⟨fun _ => rfl, by simp [allCorruptTrue_eq_true_iff]⟩]
    simp only [Option.get_some]
    have hst :
        (fun i : ({0} : Finset (Fin 2)) =>
          (x'0, twoPartyMulCoins c₀ i.val, (x'0, twoPartyMulCoins c₀ i.val))) =
        fun i : ({0} : Finset (Fin 2)) =>
          (patchInput ({0} : Finset (Fin 2)) mulNoComInput (fun _ => x'0) i.val,
            twoPartyMulCoins c₀ i.val,
            (patchInput ({0} : Finset (Fin 2)) mulNoComInput (fun _ => x'0) i.val,
              twoPartyMulCoins c₀ i.val)) :=
      funext fun i => by simp only [patchInput_mem _ _ _ i.prop]
    rw [hst, realSteps_honestRoundStrategy]
    simp only [pmf_norm, twoPartyMulProtocol, twoPartyMulCoins, twoPartyMulQuery,
      twoPartyMulOutput, ot14World, twoPartyMulResidual, boolPairToFin4, fin4ToBoolPair,
      Steps.evalWith_oracle, Steps.evalWith_done, Steps.outputAt, mulNoComDistinguisher, x'0]
    cases c₀ <;> rfl
  exact twoPartyMul_half_le_advantage_of_eval_true mulNoComInput true hreal S

end Cslib.Crypto.Protocols.MPC.MaliciousGMW
