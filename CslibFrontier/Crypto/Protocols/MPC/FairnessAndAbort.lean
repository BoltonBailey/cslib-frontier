/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.FairnessAndAbort.Hierarchy
public import CslibFrontier.Crypto.Protocols.MPC.FairnessAndAbort.CleveBridge
public import CslibFrontier.Crypto.Protocols.MPC.FairnessAndAbort.SPDZBridge
public import CslibFrontier.Crypto.Protocols.MPC.MaliciousGMW.Concrete

import CslibFrontier.Tactic.SuppCases

/-!
# Malicious-MPC Fairness, Identifiable Abort, SPDZ, Cleve, and Hybrid GMW Bridge

This module unifies four components built on `Cslib.Crypto.Protocols.MPC.Malicious` and
`Cslib.Probability.CloseTo` (with all public error bounds in `ℝ≥0` and probabilities in `ℝ`):

1. **Output-delivery hierarchy, public-transcript blame upgrade, and separations**
   (`CslibFrontier.Crypto.Protocols.MPC.FairnessAndAbort.Hierarchy`):
   * Extends `MPC.Malicious` with `DetectableDelivery`, `IdentifiableAbort`, `UnanimousAbort`,
     zero-loss promotion `withAbort_toUnanimousAbort_of_all_isUnanimous`, the zero-oracle
     `PublicBlameAuditLayer.upgrade_identifiableAbort` composition theorem, and four concrete
     reverse separations.
2. **Cleve non-aborting fairness-impossibility bridge & original `F_Com`-hybrid coin flip**
   (`CslibFrontier.Crypto.Protocols.MPC.FairnessAndAbort.CleveBridge`):
   * Sharp `1 * ε` two-party and multiparty dishonest-majority (`k ≥ ⌈m / 2⌉`) impossibility of
     non-aborting fairness (`StatisticallyMaliciousSecure .fair`) and GOD
     (`StatisticallyMaliciousSecure .delivery`) ([Cleve1986]).
   * Original `F_Com`-hybrid commit-and-reveal coin flip achieving exact
     `IdentifiableAbort (m - 1) 0` via `PublicBlameAuditLayer.upgrade_identifiableAbort`.
3. **Intermediate static-shift single-batch SPDZ step & standalone per-party MAC opening gadget**
   (`CslibFrontier.Crypto.Protocols.MPC.FairnessAndAbort.SPDZBridge`):
   * Intermediate step (`#5293`) packaging `SPDZCircuit.Active.spdzStaticShiftSingleBatchReal` into
     `UnanimousAbort (m - 1) ((2 : ℝ≥0) / q)` (not the full active SPDZ theorem of
     [DamgardPastroSmartZakarias2012], Fig. 1 or [DamgardKellerLarraiaPastroSchollSmart2013],
     Fig. 10).
   * Original standalone trusted-dealer per-party MAC output-opening gadget with a realizable
     `(v, t)` rushing opening adversary and purely public blame check achieving
     `IdentifiableAbort k ((1 : ℝ≥0) / q)` (not an arithmetic-circuit MPC protocol).
4. **Intermediate idealized `(F_CT, F_Com, F_ZK^Ω)`-hybrid / Rabin-OT Malicious GMW unanimous-abort
   bridge** (this module, `#1212`, `#5293`):
   * Proves every supported outcome of `MaliciousGMW.realHybridExec` satisfies `o.IsUnanimous`
     (`realHybridExec_isUnanimous`) and promotes `MaliciousGMW.idealHybridRealModel` to
     `UnanimousAbort`
     (`idealHybridMaliciousGMW_unanimousAbort`, `idealHybridGmwRabinOT_unanimousAbort`). As
     documented in `CslibFrontier/Crypto/Protocols/MPC/MaliciousGMW/HybridModel.lean` and
     `CslibFrontier/Crypto/Protocols/MPC/MaliciousGMW/Concrete.lean`, this is an **intermediate
     step** in the idealized `(F_CT, F_Com, F_ZK^Ω)`-hybrid model rather than full UC
     `F_OT → fAuthGMW` compilation (`#1212`).
   * Synthesizes these components in the original library theorem `dishonestMajority_mpc_landscape`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.FairnessAndAbort

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.Malicious Cslib.Crypto.Protocols.MPC.CleveLowerBound
open Cslib.Crypto.Protocols.MPC.SPDZ Cslib.Probability
open scoped NNReal

/-! ### 1. Intermediate Step: Idealized `(F_CT, F_Com, F_ZK^Ω)`-Hybrid GMW Unanimous Abort -/

section MaliciousGMWUnanimousBridge

private theorem execSteps_isUnanimous {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Extra State Out : Fin m → Type} {C : Finset (Fin m)} {AdvOut StA : Type}
    (verify : MaliciousGMW.StepVerify In Coins Extra) (steps : Steps State Out sc)
    (W : MultiOracleWorld spec) (comX : (i : Fin m) → In i) (comR : (i : Fin m) → Coins i)
    (recon : (i : Fin m) → In i → Coins i → State i)
    (strat : MaliciousGMW.ActiveStrategy Extra C AdvOut sc StA) (stA : StA)
    {o : ExecutionOutcome (Fin m) Out C AdvOut}
    (ho : o ∈ (MaliciousGMW.execSteps verify steps W comX comR recon strat stA).support) :
    o.IsUnanimous := by
  induction steps generalizing StA with
  | done output =>
    cases strat with
    | done finish =>
      supp_cases ho [MaliciousGMW.execSteps_done] with ⟨⟨finOk, a⟩, -, rfl⟩
      by_cases hok : MaliciousGMW.allCorruptTrue C finOk = true
      · exact Or.inl fun _ _ => by simp [hok]
      · exact Or.inr fun _ _ => by simp [hok]
  | message send next ih =>
    cases strat with
    | message act onAbort recvA nextStrat =>
      supp_cases ho [MaliciousGMW.execSteps_message] with ⟨⟨cont, cand, stMid⟩, -, ho⟩
      rcases ho with ⟨_, stNext, -, ho⟩ | ⟨_, _, -, rfl⟩
      · exact ih _ nextStrat stNext ho
      · exact Or.inr fun _ _ => rfl
  | oracle query next ih =>
    cases strat with
    | oracle act onAbort recvA nextStrat =>
      supp_cases ho [MaliciousGMW.execSteps_oracle] with ⟨⟨cont, cand, stMid⟩, -, ho⟩
      rcases ho with ⟨_, _, -, stNext, -, ho⟩ | ⟨_, _, -, rfl⟩
      · exact ih _ nextStrat stNext ho
      · exact Or.inr fun _ _ => rfl

/-- Every supported execution outcome of `(F_CT, F_Com, F_ZK^Ω)`-hybrid
`MaliciousGMW.realHybridExec` is unanimously delivered or unanimously aborted (`o.IsUnanimous`). -/
theorem realHybridExec_isUnanimous {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (W : MultiOracleWorld spec) (C : Finset (Fin m)) {AdvOut : Type}
    (A : MaliciousGMW.ActiveAdversary proto C AdvOut) (x : (i : Fin m) → In i)
    {o : ExecutionOutcome (Fin m) Out C AdvOut}
    (ho : o ∈ (MaliciousGMW.realHybridExec proto W C A x).support) :
    o.IsUnanimous := by
  supp_cases ho [MaliciousGMW.realHybridExec_eq] with ⟨⟨comC, st1⟩, -, ho⟩
  rcases ho with ⟨_, comR, -, ⟨_, st2⟩, -, ⟨_, ho⟩ | ⟨_, _, -, rfl⟩⟩ | ⟨_, _, -, rfl⟩
  · exact execSteps_isUnanimous _ proto.steps W _ comR _ A.phase3 st2 ho
  · exact Or.inr fun _ _ => rfl
  · exact Or.inr fun _ _ => rfl

/-- **Intermediate step (`#1212`, `#5293`)**: promotes any `t`-threshold `ε`-statistically
semi-honest private protocol compiled via the idealized `(F_CT, F_Com, F_ZK^Ω)`-hybrid
`MaliciousGMW.idealHybridRealModel` to `UnanimousAbort t ε` with exact error `ε : ℝ≥0`. This is an
intermediate step in the idealized hybrid model of
`CslibFrontier/Crypto/Protocols/MPC/MaliciousGMW/HybridModel.lean`, not full OT-hybrid malicious
GMW compilation. -/
theorem idealHybridMaliciousGMW_unanimousAbort {m : ℕ} {spec : MultiOracleSpec}
    {sc : Schedule m spec} {In Coins Out : Fin m → Type}
    (proto : Protocol m spec sc In Coins Out) (W : MultiOracleWorld spec)
    (f : MPC.Functionality m In Out)
    (S : (I : Finset (Fin m)) → CoalitionSimulator sc In Coins Out I)
    (defaultIn : ∀ i, In i) {t : ℕ} {ε : ℝ≥0}
    (hsh : ∀ (I : Finset (Fin m)), I.card ≤ t → ∀ (x : (i : Fin m) → In i),
      CloseTo (ProbComp.eval (idealJoint f I (S I) x)) (proto.realJoint W I x) ε) :
    UnanimousAbort t ε
      (MaliciousGMW.idealHybridRealModel proto W)
      (OptFunctionality.ofTotalFunctionality defaultIn f) :=
  withAbort_toUnanimousAbort_of_all_isUnanimous
    (MaliciousGMW.idealHybrid_statisticallyMaliciousSecure proto W f
      (OptFunctionality.ofTotalFunctionality defaultIn f)
      (optAgreesOnSome_ofTotalFunctionality defaultIn f) S hsh)
    fun _ A x _ ho => realHybridExec_isUnanimous proto W _ A.2 x ho

/-- **Intermediate step (`#1212`, `#5293`)**: exact (`0`-error) `UnanimousAbort` specialization of
`idealHybridMaliciousGMW_unanimousAbort` from `PerfectSemiHonestPrivateLe`. -/
theorem idealHybridMaliciousGMW_perfect_unanimousAbort {m : ℕ} {spec : MultiOracleSpec}
    {sc : Schedule m spec} {In Coins Out : Fin m → Type}
    (proto : Protocol m spec sc In Coins Out) (W : MultiOracleWorld spec)
    (f : MPC.Functionality m In Out)
    (S : (I : Finset (Fin m)) → CoalitionSimulator sc In Coins Out I)
    (defaultIn : ∀ i, In i) {t : ℕ}
    (hsh : PerfectSemiHonestPrivateLe t proto W f S) :
    UnanimousAbort t 0
      (MaliciousGMW.idealHybridRealModel proto W)
      (OptFunctionality.ofTotalFunctionality defaultIn f) :=
  idealHybridMaliciousGMW_unanimousAbort proto W f S defaultIn fun I hI x => by
    rw [hsh I hI x]
    exact CloseTo.refl _

/-- **Intermediate step (`#1212`, `#5293`)**: promotes Crépeau's `3 * k`-Rabin-OT GMW protocol
compiled in the idealized `(F_RabinOT, F_CT, F_Com, F_ZK^Ω)`-hybrid model
(`MaliciousGMW.idealHybrid_gmwRabinOT_maliciousSecure`) to `UnanimousAbort m
(gmwRabinOTError m n out k C)` for any deterministic Boolean circuit `C`. Full UC `F_OT → fAuthGMW`
compilation remains tracked separately under `#1212`. -/
theorem idealHybridGmwRabinOT_unanimousAbort (m n out k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * out))
    (defaultIn : (i : Fin m) → BitString n) :
    UnanimousAbort m (MaliciousGMW.gmwRabinOTError m n out k C)
      (MaliciousGMW.idealHybridRealModel (gmwRabinOTProtocol m n out k C) rabinOTWorld)
      (OptFunctionality.ofTotalFunctionality defaultIn
        (Functionality.ofDeterministic (circuitFunctionality m n out C))) :=
  withAbort_toUnanimousAbort_of_all_isUnanimous
    (MaliciousGMW.idealHybrid_gmwRabinOT_maliciousSecure m n out k C defaultIn)
    fun _ A x _ ho =>
      realHybridExec_isUnanimous (gmwRabinOTProtocol m n out k C) rabinOTWorld _ A.2 x ho

end MaliciousGMWUnanimousBridge

/-! ### 2. Original Library Synthesis: Dishonest-Majority MPC Landscape -/

/-- **Original Library Synthesis — Dishonest-Majority MPC Landscape**: for `m ≥ 2` parties and any
dishonest-majority corruption threshold `k` with `(m + 1) / 2 ≤ k ≤ m - 1`, collects:
1. (*Cleve barrier — sharp `1 * ε` non-aborting fairness & GOD impossibility*, [Cleve1986]) No
   `sc.length`-message plain point-to-point coin-flipping protocol with agreement `agree` achieves
   `StatisticallyMaliciousSecure .fair k ε` (nor `.delivery`) on `multipartyRepFailStopRealModel`
   for `ε < (agree - 1 / 2) / (2 * sc.length + 1)`.
2. (*Intermediate static-shift single-batch SPDZ unanimous abort*, `#5293`) Over any prime field
   `ZMod q`, `spdzStaticShiftSingleBatchRealModel C owner` achieves
   `UnanimousAbort k ((2 : ℝ≥0) / q)` for any arithmetic circuit `C`.
3. (*Original standalone per-party MAC output-opening gadget*) Over any prime field `ZMod q`,
   `perPartyMacOpeningRealModel fOut` (with realizable `(v, t)` rushing adversary and purely public
   `publicPerPartyMacBlame`) achieves `IdentifiableAbort k ((1 : ℝ≥0) / q)`.
4. (*Original `F_Com`-hybrid coin-flip identifiable abort*) `(fComPublicBlameLayer m).upgrade`
   achieves exact `IdentifiableAbort k 0` (contrasting with the Cleve fairness barrier).
5. (*Intermediate idealized `(F_RabinOT, F_CT, F_Com, F_ZK^Ω)`-hybrid Malicious GMW*, `#1212`,
   `#5293`) For any deterministic Boolean circuit `Cbool`, Crépeau's `3 * secParam`-Rabin-OT GMW
   compiler achieves `UnanimousAbort k (gmwRabinOTError m wIn wOut secParam Cbool)`. -/
theorem dishonestMajority_mpc_landscape {m q inCount outCount wIn wOut secParam : ℕ} (hm : 2 ≤ m)
    [NeZero m] [Fact (Nat.Prime q)] {k : ℕ} (hkLo : (m + 1) / 2 ≤ k) (hkHi : k ≤ m - 1)
    {sc : Schedule m noOracleSpec} {Coins : Fin m → Type}
    (proto : Protocol m noOracleSpec sc (fun _ => Unit) Coins (fun _ => Bool))
    (qMsg : QuitMsgs sc)
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (owner : Fin inCount → Fin m)
    {In : Fin m → Type} (fOut : (∀ i : Fin m, Option (In i)) → Fin outCount → ZMod q)
    (Cbool : Circuit Boolean.signature (m * wIn) (m * wOut))
    (defaultIn : (i : Fin m) → BitString wIn) :
    (∀ ε : ℝ≥0, (ε : ℝ) < (multipartyAgreeProb hm proto - 1 / 2) / (2 * sc.length + 1 : ℝ) →
        ¬ StatisticallyMaliciousSecure .fair k ε (multipartyRepFailStopRealModel hm proto qMsg)
            (coinFlipFunctionality m) ∧
        ¬ StatisticallyMaliciousSecure .delivery k ε (multipartyRepFailStopRealModel hm proto qMsg)
            (coinFlipFunctionality m)) ∧
      UnanimousAbort k ((2 : ℝ≥0) / q)
        (spdzStaticShiftSingleBatchRealModel C owner) (spdzCircuitFunctionality C owner) ∧
      IdentifiableAbort k ((1 : ℝ≥0) / q)
        (perPartyMacOpeningRealModel (q := q) fOut)
        (OptFunctionality.ofDeterministic fun x _ => fOut x) ∧
      IdentifiableAbort k 0 (fComPublicBlameLayer m).upgrade (coinFlipFunctionality m) ∧
      UnanimousAbort k (MaliciousGMW.gmwRabinOTError m wIn wOut secParam Cbool)
        (MaliciousGMW.idealHybridRealModel (gmwRabinOTProtocol m wIn wOut secParam Cbool)
          rabinOTWorld)
        (OptFunctionality.ofTotalFunctionality defaultIn
          (Functionality.ofDeterministic (circuitFunctionality m wIn wOut Cbool))) := by
  have hkm : k ≤ m := Nat.le_trans hkHi (Nat.sub_le m 1)
  exact ⟨fun ε hε =>
      ⟨cleve_multiparty_dishonestMajority_nonAbortingFair_impossibility hm proto qMsg hkLo hε,
        cleve_multiparty_dishonestMajority_god_impossibility hm proto qMsg hkLo hε⟩,
    (spdzStaticShiftSingleBatch_unanimousAbort C owner).mono hkHi le_rfl,
    perPartyMacOpeningGadget_identifiableAbort k fOut,
    (fComCoinFlip_identifiableAbort m).mono hkHi le_rfl,
    (idealHybridGmwRabinOT_unanimousAbort m wIn wOut secParam Cbool defaultIn).mono hkm le_rfl⟩

end Cslib.Crypto.Protocols.MPC.FairnessAndAbort
