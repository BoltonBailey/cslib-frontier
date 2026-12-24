/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.Unified
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.RealUnified
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete UC Security Bounds for Verifiable `2HashDH` VOPRF (Adapting RFC 9497 Mode `0x01`)

This module provides **original local-model concrete security bounds** (no cited theorem is
claimed) instantiating `CslibFrontier.Crypto.Protocols.UC.ConcreteCalls`
(`Game.IndistinguishableWithin`, `Game.SuccWithin`, and `ucWithinCalls`) for the verifiable
`2HashDH` + Fiat–Shamir Chaum–Pedersen DLEQ VOPRF protocol `voprfReal`
(`CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.Protocol`) against the key-committed
ideal functionality `fvoprf` (`CslibFrontier.Crypto.Protocols.UC.Functionality.VOPRF`) with unified
simulator `voprfSim` (`CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.Sim`), building on
`CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.RealUnified`:

1. **Concrete until-bad reductions (`voprfBadGame`, `voprfBadDummyGame`):** lifts
   `advantage_voprf_le_bad` to `Game.IndistinguishableWithin`, black-box `compSim` compilation
   (`voprfSim` budget `5`, compiled budget `ucCompSimBound 5 (qA κ)`), and single-session
   `UC.compose` substitution (budget `6`), discharging `C = {0, 1}` with exact `0` error.
2. **Corrupted-server Fiat–Shamir DLEQ soundness (`0 ∈ C`, ZERO DH hardness assumptions):**
   * Single-query algebraic bound (`prob_isForgingChal_le`): for every transcript `tr`, a fresh
     uniform challenge `cz : ZMod (F.order d)` hits `IsForgingChal F d tr cz` with probability at
     most `(F.order d)⁻¹` (from `isForgingChal_subsingleton` / `SigmaProtocol.chaumPedersen`).
   * Full adaptive UC security bound (`advantage_voprf_corruptServer_le`,
     `voprf_corruptServer_indistinguishableWithin`,
     `voprf_corruptServer_dummy_indistinguishableWithin`,
     `voprf_corruptServer_ucWithinCalls_dummy_indistinguishableWithin`): for **any**
     corrupted-server set `(0 : Fin 2) ∈ C` (covering both malicious-server obliviousness +
     verifiability `C = {0}` and `C = {0, 1}`) and any environment/adversary making at most `qChal`
     challenge-bearing queries (`deliverToClient` or `hashChal`), real-vs-ideal UC distinguishing
     advantage is at most `(qChal : ℝ≥0) / (M κ : ℝ≥0)` whenever every group on
     `(gen κ).eval.support` has order at least `M κ > 0`, with **zero computational hardness
     assumptions** (information-theoretic in the programmable ROM).
3. **Standalone algebraic DLEQ commitment-collision bound:**
   `prob_zkCollision_le` bounds the single-proof collision probability of
   `dleqCommitTranscript F d pk a b r` against any finite set `S : Finset DLEQTranscript` of
   already-queried transcripts by `(S.card : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹`. (With write-once
   `registerKey` in `fvoprf`, the honest-server simulator `voprfSim` samples its own secret key and
   runs the real Chaum–Pedersen prover without programming `H_chal`, so `advantage_voprf_le_bad`
   incurs zero ZK-programming collision loss.)

## Model and scope

* **Call-bounded, pull-based, static-corruption, programmable-RO UC port model.** As in
  `UC.ConcreteCalls` and `CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.Concrete`, all
  participants have unbounded local computation.
  The corrupted-server verifiability + obliviousness bound (`0 ∈ C`) is genuinely
  information-theoretic in this programmable-RO model (bounded solely by `qChal / M κ`). For honest
  server (`C ∈ {∅, {1}}`), `advantage_voprf_le_bad` isolates the remaining honest-server bad event
  (DH `H₂` / one-more DH queries; DLEQ proofs are simulated faithfully under the simulator's
  registered honest key without `H_chal` programming); computational PPT DH reductions for
  honest-server `2HashDH` remain tracked in `#17987` (Milestones 2 and 5) and `#5293`.
* **Implicit setup/channels, fixed two-party scope, and RFC 9497 mode `0x01` deviations
  (see `CslibFrontier/Crypto/Protocols/UC/Constructions/UCVOPRF/Protocol.lean`).**
  `voprfHybrid` operates in the `fro`-hybrid model with implicit trusted group setup `gen κ` (not
  `fcrs`), shared non-equivocating write-once `pubKey` (not `freg`), implicit authenticated,
  single-in-flight, no-replay point-to-point channels when the sender is honest (baked into
  `allowVDeliverToServer` and `allowVDeliverToClient` rather than `fauth`; under `0 ∈ C` the
  server-to-client channel is unauthenticated because `authOk = true`), fixed `Fin 2`
  single-client/single-pending-slot scope (no concurrent honest and corrupted clients sharing a
  server), and `serverEval` permitted prior to `publishPK`. Material deviations from RFC 9497 mode
  `0x01`: unbatched single-element DLEQ without `ComputeComposites` or domain-separation tags
  (DSTs), `hashOut` omitting `desc`/context, and failed DLEQ verification silently dropping while
  preserving `clientPending` instead of aborting with `VerifyError` (under `0 ∈ C`, allowing
  retries strengthens a corrupted server and each `deliverToClient` attempt is counted by
  `voprfChalCost`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.VOPRF.voprfBadGame`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfBadDummyGame`: concrete `FlagBad` security games.
* `Cslib.Crypto.Protocols.UC.VOPRF.voprfChalCost`: query cost counting `deliverToClient` and
  `hashChal` queries.

## Main results

* `Cslib.Crypto.Protocols.UC.VOPRF.voprf_indistinguishableWithin_of_bad_succWithin`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprf_dummy_indistinguishableWithin_of_badDummy`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprf_compSim_indistinguishableWithin_of_badDummy`,
  `Cslib.Crypto.Protocols.UC.VOPRF.compose_voprf_dummy_indistinguishableWithin_of_badDummy`:
  concrete until-bad `Game.IndistinguishableWithin`, `compSim`, and `UC.compose` reductions.
* `Cslib.Crypto.Protocols.UC.VOPRF.voprf_bothCorrupt_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprf_bothCorrupt_dummy_indistinguishableWithin`: exact
  `0`-error simulation for `C = {0, 1}`.
* `Cslib.Crypto.Protocols.UC.VOPRF.prob_isForgingChal_le`: exact `≤ 1 / q` single-query DLEQ
  soundness bound.
* `Cslib.Crypto.Protocols.UC.VOPRF.voprfBadGame_corruptServer_succWithin`,
  `Cslib.Crypto.Protocols.UC.VOPRF.advantage_voprf_corruptServer_le`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprf_corruptServer_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprf_corruptServer_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprf_corruptServer_ucWithinCalls_dummy_indistinguishableWithin`:
  concrete `≤ qChal / M κ` corrupted-server (`0 ∈ C`) UC security bounds with zero DH assumptions.
* `Cslib.Crypto.Protocols.UC.VOPRF.dleqCommitTranscript_injective`,
  `Cslib.Crypto.Protocols.UC.VOPRF.prob_zkCollision_le`: prover commitment injectivity and exact
  `≤ |S| / q` per-proof DLEQ ZK programming collision bound.

## References

* [S. Jarecki, A. Kiayias, H. Krawczyk, *Round-Optimal Password-Protected Secret Sharing and
  T-PAKE in the Password-Only Model*][JareckiKiayiasKrawczyk2014] (locator not verified):
  verifiable `2HashDH` VOPRF background.
* [D. Chaum, T. P. Pedersen, *Wallet Databases with Observers*][ChaumPedersen1992] (locator not
  verified): DLEQ proof background.
* [A. Fiat, A. Shamir, *How to Prove Yourself: Practical Solutions to Identification and Signature
  Problems*][FiatShamir1986] (locator not verified): Fiat–Shamir transform background.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Theorem 4.7 (Difference Lemma, `IdenticalUntilBad`, printed p. 136 / PDF p. 152), Section 11.6.3
  (printed pp. 454-456 / PDF pp. 470-472), Section 19.5.2 (The Chaum-Pedersen protocol for
  DH-triples, printed pp. 777-778 / PDF pp. 791-792), and Section 20.3.3 (The Fiat-Shamir
  transform, printed pp. 833-834 / PDF pp. 847-848; non-interactive zero knowledge and
  Chaum-Pedersen instantiation in Sections 20.3.5-20.3.6, printed pp. 834-838 / PDF pp. 848-852).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC security framework.
* [A. Davidson, A. Faz-Hernandez, N. Sullivan, C. A. Wood, *Oblivious Pseudorandom Functions
  (OPRFs) Using Prime-Order Groups*][DavidsonFazHernandezSullivanWood2023], IRTF RFC 9497, December
  2023, Sections 2.2.1-2.2.2 (DLEQ `GenerateProof` and `VerifyProof`), Section 3.1
  (`modeVOPRF = 0x01`), and Section 3.3.2 (VOPRF Protocol): protocol background.
-/

public section

namespace Cslib.Crypto.Protocols.UC.VOPRF

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.OPRF Probability
open scoped ENNReal NNReal

/-! ### Concrete bad-event games and until-bad `Game.IndistinguishableWithin` reductions -/

/-- Concrete `FlagBad` game underlying `advantage_voprf_le_bad` for an adversary `A` and concrete
UC test `test`. -/
@[expose] noncomputable def voprfBadGame (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    (test : UCTest 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR) (κ : ℕ) : Game :=
  (gen κ).eval.bind fun d =>
    (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun k =>
      (ProbOracleComp.runWith
          (OracleComp.withBadFlag (voprfUnifiedStep F outBits κ test.corrupted d k false))
          (absorbAdversary test.corrupted A test.env κ test.aux)
          (voprfInitUnifiedState F d, false)).map
        fun (_, (_, bad)) => bad

/-- Concrete `FlagBad` game for the dummy adversary, running `test.env κ test.aux` directly. -/
@[expose] noncomputable def voprfBadDummyGame (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) :
    UCTest 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
        (RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
        (RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)) → ℕ → Game :=
  voprfBadGame F gen outBits (dummyAdversary 2 _ _)

/-- Concrete until-bad reduction for arbitrary adversary `A` and arbitrary resource predicate
`Within`: bounding `voprfBadGame` yields `Game.IndistinguishableWithin` across all corruption sets
`C ⊆ Fin 2` (discharging `C = {0, 1}` automatically with `0` error). -/
theorem voprf_indistinguishableWithin_of_bad_succWithin (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type} {Resource : Type*}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    {Within : ℕ → Resource →
      UCTest 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hbad : Game.SuccWithin (voprfBadGame F gen outBits A)
      (fun κ r test => ¬ ((0 : Fin 2) ∈ test.corrupted ∧ (1 : Fin 2) ∈ test.corrupted) ∧
        Within κ r test) ε) :
    Game.IndistinguishableWithin
      (ucGame (voprfReal F gen outBits) A)
      (ucGame (fvoprf gen outBits).toProtocol
        (compSim (voprfSim F outBits) A))
      Within ε := by
  intro κ r test hw
  by_cases h01 : (0 : Fin 2) ∈ test.corrupted ∧ (1 : Fin 2) ∈ test.corrupted
  · change advantage (voprfReal F gen outBits) (fvoprf gen outBits).toProtocol
        A (compSim (voprfSim F outBits) A) test.corrupted test.env κ test.aux ≤ ε κ r
    rw [advantage, Game.advantage,
      eval_exec_voprf_of_bothCorrupt F gen outBits A h01.1 h01.2, nnDist_self]
    exact zero_le
  · exact (advantage_voprf_le_bad F gen outBits A test.corrupted test.env κ test.aux).trans
      (hbad κ r test ⟨h01, hw⟩)

/-- Dummy-adversary concrete until-bad reduction against `voprfSim` (eliminating `compSim` via
`advantage_compSim_dummy`). -/
theorem voprf_dummy_indistinguishableWithin_of_badDummy (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {Resource : Type*}
    {Within : ℕ → Resource →
      UCTest 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
        (RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
        (RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hbad : Game.SuccWithin (voprfBadDummyGame F gen outBits)
      (fun κ r test => ¬ ((0 : Fin 2) ∈ test.corrupted ∧ (1 : Fin 2) ∈ test.corrupted) ∧
        Within κ r test) ε) :
    Game.IndistinguishableWithin
      (ucDummyGame (voprfReal F gen outBits))
      (ucGame (fvoprf gen outBits).toProtocol (voprfSim F outBits))
      Within ε := by
  intro κ r test hw
  have hcomp := voprf_indistinguishableWithin_of_bad_succWithin F gen outBits
    (dummyAdversary 2 _ _) hbad κ r test hw
  change advantage (voprfReal F gen outBits) (fvoprf gen outBits).toProtocol
      (dummyAdversary 2 _ _) (compSim (voprfSim F outBits) (dummyAdversary 2 _ _))
      test.corrupted test.env κ test.aux ≤ ε κ r at hcomp
  rwa [advantage_compSim_dummy] at hcomp

/-- Exact `0`-error simulation whenever both parties are corrupted (`0 ∈ C ∧ 1 ∈ C`), for any
adversary `A` and any resource predicate `Within`. -/
theorem voprf_bothCorrupt_indistinguishableWithin (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type} {Resource : Type*}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    (Within : ℕ → Resource →
      UCTest 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR → Prop) :
    Game.IndistinguishableWithin
      (ucGame (voprfReal F gen outBits) A)
      (ucGame (fvoprf gen outBits).toProtocol
        (compSim (voprfSim F outBits) A))
      (fun κ r test => (0 : Fin 2) ∈ test.corrupted ∧ (1 : Fin 2) ∈ test.corrupted ∧
        Within κ r test)
      (fun _ _ => 0) :=
  fun κ _ test hw => by
    change advantage (voprfReal F gen outBits) (fvoprf gen outBits).toProtocol A
      (compSim (voprfSim F outBits) A) test.corrupted test.env κ test.aux ≤ 0
    rw [advantage, Game.advantage,
      eval_exec_voprf_of_bothCorrupt F gen outBits A hw.1 hw.2.1, nnDist_self]

/-- Dummy-adversary exact `0`-error simulation whenever both parties are corrupted. -/
theorem voprf_bothCorrupt_dummy_indistinguishableWithin (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {Resource : Type*}
    (Within : ℕ → Resource →
      UCTest 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
        (RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
        (RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)) → Prop) :
    Game.IndistinguishableWithin
      (ucDummyGame (voprfReal F gen outBits))
      (ucGame (fvoprf gen outBits).toProtocol (voprfSim F outBits))
      (fun κ r test => (0 : Fin 2) ∈ test.corrupted ∧ (1 : Fin 2) ∈ test.corrupted ∧
        Within κ r test)
      (fun _ _ => 0) :=
  fun κ r test hw => by
    have hcomp := voprf_bothCorrupt_indistinguishableWithin F gen outBits
      (dummyAdversary 2 _ _) Within κ r test hw
    change advantage (voprfReal F gen outBits) (fvoprf gen outBits).toProtocol
        (dummyAdversary 2 _ _) (compSim (voprfSim F outBits) (dummyAdversary 2 _ _))
        test.corrupted test.env κ test.aux ≤ 0 at hcomp
    rwa [advantage_compSim_dummy] at hcomp

/-- Black-box until-bad `compSim` compilation (`voprfSim` budget `5`, compiled budget
`ucCompSimBound 5 (qA κ)`). -/
theorem voprf_compSim_indistinguishableWithin_of_badDummy (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    {Resource ResourceD : Type*}
    {Within : ℕ → Resource →
      UCTest 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR → Prop}
    {WithinD : ℕ → ResourceD →
      UCTest 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
        (RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
        (RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)) → Prop}
    {mapRes : ℕ → Resource → ResourceD} {ε : ℕ → ResourceD → ℝ≥0}
    (hbad : Game.SuccWithin (voprfBadDummyGame F gen outBits)
      (fun κ r' test => ¬ ((0 : Fin 2) ∈ test.corrupted ∧ (1 : Fin 2) ∈ test.corrupted) ∧
        WithinD κ r' test) ε)
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    {qA : ℕ → ℕ} (hA : ∀ κ C, (A κ C).IsBounded (qA κ))
    (hmap : ∀ κ r test, ¬ ((0 : Fin 2) ∈ test.corrupted ∧ (1 : Fin 2) ∈ test.corrupted) →
      Within κ r test → WithinD κ (mapRes κ r)
        ⟨test.corrupted, absorbAdversary test.corrupted A test.env, test.aux⟩) :
    (∀ κ C, ((compSim (voprfSim F outBits) A) κ C).IsBounded (ucCompSimBound 5 (qA κ))) ∧
      Game.IndistinguishableWithin
        (ucGame (voprfReal F gen outBits) A)
        (ucGame (fvoprf gen outBits).toProtocol
          (compSim (voprfSim F outBits) A))
        Within (fun κ r => ε κ (mapRes κ r)) := by
  refine ⟨fun κ C => (hA κ C).comp (by
      simpa only [Polynomial.eval_C] using voprfSim_polyBounded F outBits κ C), ?_⟩
  refine compSim_indistinguishableWithin_of_transfer
    (WithinSub := fun κ r' test =>
      ((0 : Fin 2) ∈ test.corrupted ∧ (1 : Fin 2) ∈ test.corrupted) ∨ WithinD κ r' test)
    (mapRes := mapRes) A
    (fun κ r test hw => by
      by_cases h01 : (0 : Fin 2) ∈ test.corrupted ∧ (1 : Fin 2) ∈ test.corrupted
      · exact Or.inl h01
      · exact Or.inr (hmap κ r test h01 hw))
    (fun κ r' test hsub => by
      rcases hsub with ⟨h0, h1⟩ | hD
      · exact (voprf_bothCorrupt_dummy_indistinguishableWithin F gen outBits
          (fun _ _ _ => True) κ r' test ⟨h0, h1, trivial⟩).trans zero_le
      · exact voprf_dummy_indistinguishableWithin_of_badDummy F gen outBits hbad κ r' test hD)

/-- Single-session `UC.compose` substitution for `voprfReal` inside any hybrid protocol `ρ`,
yielding `hybridSim (voprfSim F outBits)` of call budget `6`. -/
theorem compose_voprf_dummy_indistinguishableWithin_of_badDummy
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ)
    {In Out NetQ NetR : Type} {Resource ResourceD : Type*}
    {Within : ℕ → Resource →
      UCTest 2 In Out
        (RoutedNetQ 2 In (NetQ ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F)))
        (RoutedNetR Out
          (NetR ⊕ RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F))) → Prop}
    {WithinD : ℕ → ResourceD →
      UCTest 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
        (RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
        (RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)) → Prop}
    {mapRes : ℕ → Resource → ResourceD} {ε : ℕ → ResourceD → ℝ≥0}
    (ρ : HybridProtocol 2 In Out NetQ NetR VOPRFInput (VOPRFOutput F.Desc (List Bool)))
    (hbad : Game.SuccWithin (voprfBadDummyGame F gen outBits)
      (fun κ r' test => ¬ ((0 : Fin 2) ∈ test.corrupted ∧ (1 : Fin 2) ∈ test.corrupted) ∧
        WithinD κ r' test) ε)
    (hmap : ∀ κ r test, ¬ ((0 : Fin 2) ∈ test.corrupted ∧ (1 : Fin 2) ∈ test.corrupted) →
      Within κ r test → WithinD κ (mapRes κ r)
        ⟨test.corrupted, absorbHybrid test.corrupted ρ test.env, test.aux⟩) :
    (∀ κ C,
        ((hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
          (voprfSim F outBits)) κ C).IsBounded 6) ∧
      Game.IndistinguishableWithin
        (ucDummyGame (UC.compose ρ (voprfReal F gen outBits)))
        (ucGame (UC.compose ρ (fvoprf gen outBits).toProtocol)
          (hybridSim (voprfSim F outBits)))
        Within (fun κ r => ε κ (mapRes κ r)) := by
  refine ⟨fun κ C => hybridSim_isBounded_at
      (by simpa only [Polynomial.eval_C] using voprfSim_polyBounded F outBits κ C), ?_⟩
  refine compose_dummy_indistinguishableWithin_of_transfer
    (WithinSub := fun κ r' test =>
      ((0 : Fin 2) ∈ test.corrupted ∧ (1 : Fin 2) ∈ test.corrupted) ∨ WithinD κ r' test)
    (mapRes := mapRes)
    (fun κ r test hw => by
      by_cases h01 : (0 : Fin 2) ∈ test.corrupted ∧ (1 : Fin 2) ∈ test.corrupted
      · exact Or.inl h01
      · exact Or.inr (hmap κ r test h01 hw))
    (fun κ r' test hsub => by
      rcases hsub with ⟨h0, h1⟩ | hD
      · exact (voprf_bothCorrupt_dummy_indistinguishableWithin F gen outBits
          (fun _ _ _ => True) κ r' test ⟨h0, h1, trivial⟩).trans zero_le
      · exact voprf_dummy_indistinguishableWithin_of_badDummy F gen outBits hbad κ r' test hD)

/-! ### Single-query algebraic DLEQ soundness and ZK programming collision bounds -/

/-- Sum-form single-query DLEQ soundness bound: for every transcript `tr`, the probability mass of
uniform challenges `cz : ZMod (F.order d)` satisfying `IsForgingChal F d tr cz` is at most
`(F.order d)⁻¹`. -/
private theorem tsum_uniform_isForgingChal_le (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (tr : DLEQTranscript) [DecidablePred (IsForgingChal F d tr)] :
    (∑' cz : ZMod (F.order d), (PMF.uniformOfFintype (ZMod (F.order d))) cz *
        (if IsForgingChal F d tr cz then (1 : ℝ≥0∞) else 0)) ≤
      (F.order d : ℝ≥0∞)⁻¹ := by
  by_cases h : ∃ c₀ : ZMod (F.order d), IsForgingChal F d tr c₀
  · obtain ⟨c₀, hc₀⟩ := h
    have hsing : ∀ cz, cz ≠ c₀ →
        (PMF.uniformOfFintype (ZMod (F.order d))) cz *
          (if IsForgingChal F d tr cz then (1 : ℝ≥0∞) else 0) = 0 := fun cz hne => by
      have hnf : ¬ IsForgingChal F d tr cz := fun hf =>
        hne (isForgingChal_subsingleton F d tr hf hc₀)
      simp [hnf]
    rw [tsum_eq_single c₀ hsing]
    simp [hc₀, PMF.uniformOfFintype_apply, ZMod.card]
  · push Not at h
    simp [h]

/-- **Single-query Fiat–Shamir Chaum–Pedersen DLEQ soundness (`≤ 1 / q`):** for every fixed
transcript `tr`, a uniform random-oracle challenge `cz : ZMod (F.order d)` makes `tr` a forging
transcript with probability at most `(F.order d)⁻¹`. -/
theorem prob_isForgingChal_le (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (tr : DLEQTranscript) :
    (PMF.uniformOfFintype (ZMod (F.order d))).toOuterMeasure {c | IsForgingChal F d tr c} ≤
      (F.order d : ℝ≥0∞)⁻¹ := by
  classical
  rw [PMF.toOuterMeasure_apply]
  refine le_of_eq_of_le (tsum_congr fun cz => ?_) (tsum_uniform_isForgingChal_le F d tr)
  by_cases hf : IsForgingChal F d tr cz <;> simp [Set.indicator, hf]

/-- Injectivity of the prover commitment transcript `r ↦ dleqCommitTranscript F d pk a b r`. -/
theorem dleqCommitTranscript_injective (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (pk a b : List Bool) : Function.Injective (dleqCommitTranscript F d pk a b) := by
  intro r₁ r₂ h
  have hG : F.encode d (r₁ • F.generator d) = F.encode d (r₂ • F.generator d) :=
    congrArg DLEQTranscript.commitG h
  exact F.smul_generator_injective d (F.encode_injective d hG)

/-- **Per-proof honest-server DLEQ ZK programming collision bound (`≤ |S| / q`):** when the
honest server draws a fresh uniform nonce `r : ZMod (F.order d)`, the probability that its
commitment transcript `dleqCommitTranscript F d pk a b r` collides with a finite set `S` of
already-queried transcripts is at most `(S.card : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹`. -/
theorem prob_zkCollision_le (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (pk a b : List Bool) (S : Finset DLEQTranscript) :
    (PMF.uniformOfFintype (ZMod (F.order d))).toOuterMeasure
        {r | dleqCommitTranscript F d pk a b r ∈ S} ≤
      (S.card : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹ := by
  classical
  let T : Finset (ZMod (F.order d)) :=
    Finset.univ.filter fun r => dleqCommitTranscript F d pk a b r ∈ S
  have hcard : T.card ≤ S.card :=
    Finset.card_le_card_of_injOn (dleqCommitTranscript F d pk a b)
      (fun r hr => (Finset.mem_filter.mp hr).2)
      (fun r₁ _ r₂ _ h => dleqCommitTranscript_injective F d pk a b h)
  rw [PMF.toOuterMeasure_apply, tsum_fintype]
  have hsum : (∑ r : ZMod (F.order d),
        ({r | dleqCommitTranscript F d pk a b r ∈ S} : Set _).indicator
          (PMF.uniformOfFintype (ZMod (F.order d))) r) =
      (T.card : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹ := by
    have hpt : ∀ r : ZMod (F.order d),
        ({r | dleqCommitTranscript F d pk a b r ∈ S} : Set _).indicator
          (PMF.uniformOfFintype (ZMod (F.order d))) r =
        if r ∈ T then (F.order d : ℝ≥0∞)⁻¹ else 0 := fun r => by
      by_cases hm : dleqCommitTranscript F d pk a b r ∈ S <;>
        simp [T, Set.indicator, hm, PMF.uniformOfFintype_apply, ZMod.card]
    simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) zero_le

/-! ### Adaptive corrupted-server Fiat–Shamir DLEQ soundness bound (`0 ∈ C`, `≤ qChal / M κ`) -/

/-- Query cost assigning `1` to every challenge-bearing query (`deliverToClient` or `hashChal`,
whether via a corrupted party or the RO backdoor) and `0` to all other execution queries. -/
@[expose] def voprfChalCost (F : DecodablePrimeOrderGroupFamily) :
    (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F) → ℕ
  | .inr (.inr (.inl (.deliverToClient _))) => 1
  | .inr (.inr (.inr (.inl (_, .hashChal _ _)))) => 1
  | .inr (.inr (.inr (.inr (.hashChal _ _)))) => 1
  | _ => 0

/-- Safety invariant maintained while `bad = false` under corrupted server (`0 ∈ C ∧ 1 ∉ C`):
any committed public key is a valid group element word and no cached `H_chal` entry holds a
forging challenge. -/
private def CorruptServerSafe (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (s : VOPRFUnifiedState F d) : Prop :=
  (∀ pk, s.committedKey = some pk → F.isElem (d, pk) = true) ∧
  (∀ tr cz, s.hChal tr = some cz → ¬ IsForgingChal F d tr cz)

private theorem corruptServerSafe_init (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) :
    CorruptServerSafe F d (voprfInitUnifiedState F d) :=
  ⟨fun _ h => by simp [voprfInitUnifiedState] at h,
   fun _ _ h => by simp [voprfInitUnifiedState] at h⟩

private theorem runWith_withBadFlag_false_eq_zero {ι : Type} {spec : ι → Type} {σ α : Type}
    (h : (q : ι) → σ → PMF (spec q × σ × Bool))
    (hfalse : ∀ q s a s' b, (a, (s', b)) ∈ (h q s).support → b = false)
    (P : ProbOracleComp spec α) (s : σ) :
    ((ProbOracleComp.runWith (OracleComp.withBadFlag h) P (s, false)).map
        fun (_, (_, bad)) => bad) true = 0 := by
  induction P generalizing s with
  | pure a => simp [ProbOracleComp.runWith_pure, PMF.pure_map]
  | liftBind q cont ih =>
    rcases q with len | q₀
    · change ((ProbOracleComp.runWith (OracleComp.withBadFlag h)
          (OracleComp.query (.inl len) >>= cont) (s, false)).map fun (_, (_, bad)) => bad) true = 0
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_eq_run_interpret,
        OracleComp.run_interpret_query, OracleComp.sumHandler_inl, StateT.lift, PMF.map_bind]
      simp only [pmf_norm, PMF.bind_apply]
      exact tsum_eq_zero_iff.mpr fun x => by rw [ih x s, mul_zero]
    · change ((ProbOracleComp.runWith (OracleComp.withBadFlag h)
          (ProbOracleComp.query q₀ >>= cont) (s, false)).map fun (_, (_, bad)) => bad) true = 0
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, OracleComp.withBadFlag_false,
        PMF.map_bind, PMF.bind_apply]
      refine tsum_eq_zero_iff.mpr fun ⟨a, s', b'⟩ => ?_
      by_cases hp : (a, (s', b')) ∈ (h q₀ s).support
      · rw [hfalse q₀ s a s' b' hp, ih a s', mul_zero]
      · rw [PMF.mem_support_iff, not_not] at hp
        rw [hp, zero_mul]

private theorem voprfBad_bothCorrupt_eq_zero (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∈ C)
    (d : F.Desc) (k : (ZMod (F.order d))ˣ) {α : Type} (P : ProbOracleComp (VOPRFExecSpec F) α)
    (s : VOPRFUnifiedState F d) :
    ((ProbOracleComp.runWith (OracleComp.withBadFlag (voprfUnifiedStep F outBits κ C d k false))
        P (s, false)).map fun (_, (_, bad)) => bad) true = 0 := by
  refine runWith_withBadFlag_false_eq_zero _ (fun q st a st' b hm => ?_) P s
  have hro : ∀ roQ v st₁ b₁,
      (v, (st₁, b₁)) ∈ (voprfUnifiedROStep F outBits κ C d k false roQ st).support →
      b₁ = false := fun roQ v st₁ b₁ hrm => by
    cases roQ with
    | hashGroup d' x =>
      by_cases hd : (F.encDesc d' == F.encDesc d) = true <;>
        · supp_cases hrm [voprfUnifiedROStep, hd]
          rfl
    | hashChal d' tr =>
      by_cases hd : (F.encDesc d' == F.encDesc d) = true
      · cases htr : st.hChal tr <;>
          · supp_cases hrm [voprfUnifiedROStep, hd, stepVHChalFlagged, htr, h1]
            simp
      · supp_cases hrm [voprfUnifiedROStep, hd]
        rfl
    | hashOut x u =>
      cases h2 : st.h2 (x, u) <;>
        · supp_cases hrm [voprfUnifiedROStep, h2, h0, h1]
          rfl
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
  · by_cases hi : i ∈ C
    · supp_cases hm [voprfUnifiedStep, hi]
      rfl
    · fin_cases i
      · exact absurd h0 hi
      · exact absurd h1 hi
  · supp_cases hm [voprfUnifiedStep]
    rfl
  · cases netQ with
    | readParams | readBlinded | readResponse =>
      supp_cases hm [voprfUnifiedStep]
      rfl
    | publishPK =>
      supp_cases hm [voprfUnifiedStep, h0]
      rfl
    | registerPK pk =>
      supp_cases hm [voprfUnifiedStep]
      all_goals rfl
    | deliverToServer a =>
      cases hpk : st.committedKey <;>
        · supp_cases hm [voprfUnifiedStep, hpk, allowVDeliverToServer, h0]
          rfl
    | deliverToClient resp =>
      cases hpk : st.committedKey <;> cases hp : st.pending <;>
        · supp_cases hm [voprfUnifiedStep, hpk, hp, allowVDeliverToClient, h1]
          rfl
  · by_cases hi : i ∈ C
    · simp only [voprfUnifiedStep, hi, ↓reduceIte, PMF.mem_support_map_iff] at hm
      rcases hm with ⟨⟨v, st₁, b₁⟩, hrm, hEq⟩
      have hb : b₁ = b := congrArg (fun p => p.2.2) hEq
      exact hb ▸ hro roQ v st₁ b₁ hrm
    · supp_cases hm [voprfUnifiedStep, hi]
      rfl
  · simp only [voprfUnifiedStep, PMF.mem_support_map_iff] at hm
    rcases hm with ⟨⟨v, st₁, b₁⟩, hrm, hEq⟩
    have hb : b₁ = b := congrArg (fun p => p.2.2) hEq
    exact hb ▸ hro roQ v st₁ b₁ hrm

private theorem voprfBad_step_safe_le (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : (ZMod (F.order d))ˣ) {α : Type}
    (q₀ : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
    (cont : VOPRFExecSpec F q₀ → ProbOracleComp (VOPRFExecSpec F) α)
    {m : ℕ} (s : VOPRFUnifiedState F d)
    (hsafe : ∀ p ∈ (voprfUnifiedStep F outBits κ C d k false q₀ s).support,
      p.2.2 = false ∧ CorruptServerSafe F d p.2.1)
    (ih : ∀ a s', CorruptServerSafe F d s' →
      ((ProbOracleComp.runWith (OracleComp.withBadFlag (voprfUnifiedStep F outBits κ C d k false))
        (cont a) (s', false)).map fun (_, (_, bad)) => bad) true ≤
        (m : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹) :
    ((ProbOracleComp.runWith (OracleComp.withBadFlag (voprfUnifiedStep F outBits κ C d k false))
      (ProbOracleComp.query q₀ >>= cont) (s, false)).map fun (_, (_, bad)) => bad) true ≤
      ((m + voprfChalCost F q₀ : ℕ) : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹ := by
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, OracleComp.withBadFlag_false,
    PMF.map_bind, PMF.bind_apply]
  refine (tsum_le_tsum (g := fun p =>
      voprfUnifiedStep F outBits κ C d k false q₀ s p * ((m : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹))
      fun p => ?_).trans ?_
  · rcases p with ⟨a, st', b'⟩
    dsimp only
    by_cases hp : (a, (st', b')) ∈ (voprfUnifiedStep F outBits κ C d k false q₀ s).support
    · obtain ⟨hbf, hps⟩ := hsafe (a, (st', b')) hp
      dsimp only at hbf hps
      rw [hbf]
      exact mul_le_mul_of_nonneg_left (ih a st' hps) (zero_le : (0 : ℝ≥0∞) ≤ _)
    · rw [PMF.mem_support_iff, not_not] at hp
      simp [hp]
  · rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right m _))
      (zero_le : (0 : ℝ≥0∞) ≤ _)

private theorem stepVHChalFlagged_corruptServer_le (F : DecodablePrimeOrderGroupFamily)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C) (d : F.Desc)
    (tr : DLEQTranscript) {s : VOPRFUnifiedState F d} (hs : CorruptServerSafe F d s) {m : ℕ}
    (g : (ZMod (F.order d) × (DLEQTranscript → Option (ZMod (F.order d)))) × Bool → PMF Bool)
    (hg0 : ∀ cz hc', ¬ IsForgingChal F d tr cz →
      CorruptServerSafe F d { s with hChal := hc' } →
      g ((cz, hc'), false) true ≤ (m : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹) :
    ((stepVHChalFlagged F C d tr s.hChal).bind g) true ≤
      ((m + 1 : ℕ) : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹ := by
  classical
  cases htr : s.hChal tr with
  | some cz =>
    simp only [stepVHChalFlagged, htr, PMF.pure_bind]
    exact (hg0 cz s.hChal (hs.2 tr cz htr) hs).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ m)) zero_le)
  | none =>
    simp only [stepVHChalFlagged, htr, h0, h1, not_false_eq_true, true_and, PMF.bind_map,
      Function.comp_def, PMF.bind_apply]
    refine (tsum_le_tsum fun cz => mul_le_mul_of_nonneg_left (?_ :
      g ((cz, Function.update s.hChal tr (some cz)), decide (IsForgingChal F d tr cz)) true ≤
        (if IsForgingChal F d tr cz then (1 : ℝ≥0∞) else 0) +
        (m : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹) zero_le).trans ?_
    · by_cases hfg : IsForgingChal F d tr cz
      · simp only [hfg, decide_true, ↓reduceIte]
        exact (PMF.coe_le_one _ _).trans le_self_add
      · simp only [hfg, decide_false, ↓reduceIte, zero_add]
        have hs' : CorruptServerSafe F d
            { s with hChal := Function.update s.hChal tr (some cz) } := by
          refine ⟨hs.1, fun tr' cz' h' => ?_⟩
          dsimp only at h'
          by_cases hteq : tr' = tr
          · subst hteq
            simp only [Function.update_self, Option.some.injEq] at h'
            subst h'
            exact hfg
          · rw [Function.update_of_ne hteq] at h'
            exact hs.2 tr' cz' h'
        exact hg0 cz _ hfg hs'
    · simp only [mul_add, Summable.tsum_add CompleteLattice.summable CompleteLattice.summable,
        ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      refine (add_le_add (tsum_uniform_isForgingChal_le F d tr) le_rfl).trans_eq ?_
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

private theorem voprfBad_corruptServer_step_ro_le (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    (d : F.Desc) (k : (ZMod (F.order d))ˣ) (roQ : VOPRFROQuery F) {α : Type}
    {q₀ : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F)}
    {s : VOPRFUnifiedState F d}
    (wrap : VOPRFROValue → VOPRFExecSpec F q₀)
    (hq : voprfUnifiedStep F outBits κ C d k false q₀ s =
      (voprfUnifiedROStep F outBits κ C d k false roQ s).map fun (v, sb) => (wrap v, sb))
    (hcost : ∀ d' tr, roQ = .hashChal d' tr → 1 ≤ voprfChalCost F q₀)
    (cont : VOPRFExecSpec F q₀ → ProbOracleComp (VOPRFExecSpec F) α)
    {m : ℕ} (hs : CorruptServerSafe F d s)
    (ih : ∀ a s', CorruptServerSafe F d s' →
      ((ProbOracleComp.runWith (OracleComp.withBadFlag (voprfUnifiedStep F outBits κ C d k false))
        (cont a) (s', false)).map fun (_, (_, bad)) => bad) true ≤
        (m : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹) :
    ((ProbOracleComp.runWith (OracleComp.withBadFlag (voprfUnifiedStep F outBits κ C d k false))
      (ProbOracleComp.query q₀ >>= cont) (s, false)).map fun (_, (_, bad)) => bad) true ≤
      ((m + voprfChalCost F q₀ : ℕ) : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹ := by
  cases roQ with
  | hashChal d' tr =>
    by_cases hdd : (F.encDesc d' == F.encDesc d) = true
    · rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, OracleComp.withBadFlag_false,
        hq, PMF.map_bind, PMF.bind_map, voprfUnifiedROStep]
      simp only [hdd, ↓reduceIte, PMF.bind_map, Function.comp_def]
      refine (stepVHChalFlagged_corruptServer_le F h0 h1 d tr hs _
        (fun _ _ _ hs' => ih _ _ hs')).trans ?_
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.add_le_add_left (hcost d' tr rfl) m)) zero_le
    · refine voprfBad_step_safe_le F outBits κ C d k q₀ cont s (fun p hp => ?_) ih
      rw [hq] at hp
      supp_cases hp [voprfUnifiedROStep, hdd]
      exact ⟨rfl, hs⟩
  | hashGroup d' x =>
    refine voprfBad_step_safe_le F outBits κ C d k q₀ cont s (fun p hp => ?_) ih
    rw [hq] at hp
    by_cases hd : (F.encDesc d' == F.encDesc d) = true <;>
      · supp_cases hp [voprfUnifiedROStep, hd]
        exact ⟨rfl, hs⟩
  | hashOut x u =>
    refine voprfBad_step_safe_le F outBits κ C d k q₀ cont s (fun p hp => ?_) ih
    rw [hq] at hp
    cases h2 : s.h2 (x, u) with
    | some _ =>
      supp_cases hp [voprfUnifiedROStep, h2]
      exact ⟨rfl, hs⟩
    | none =>
      by_cases he : F.isElem (d, u) = true <;>
        · supp_cases hp [voprfUnifiedROStep, h2, h0, h1, he]
          exact ⟨rfl, hs⟩

private theorem voprfBad_corruptServer_step_deliverClient_le (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    (d : F.Desc) (k : (ZMod (F.order d))ˣ) (resp : VOPRFServerResp) {α : Type}
    (cont : VOPRFExecSpec F (.inr (.inr (.inl (.deliverToClient resp)))) →
      ProbOracleComp (VOPRFExecSpec F) α)
    {m : ℕ} (s : VOPRFUnifiedState F d) (hs : CorruptServerSafe F d s)
    (ih : ∀ a s', CorruptServerSafe F d s' →
      ((ProbOracleComp.runWith (OracleComp.withBadFlag (voprfUnifiedStep F outBits κ C d k false))
        (cont a) (s', false)).map fun (_, (_, bad)) => bad) true ≤
        (m : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹) :
    ((ProbOracleComp.runWith (OracleComp.withBadFlag (voprfUnifiedStep F outBits κ C d k false))
      (ProbOracleComp.query (.inr (.inr (.inl (.deliverToClient resp)))) >>= cont) (s, false)).map
        fun (_, (_, bad)) => bad) true ≤
      ((m + 1 : ℕ) : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹ := by
  cases hpk : s.committedKey with
  | none =>
    refine voprfBad_step_safe_le F outBits κ C d k _ cont s (fun p hp => ?_) ih
    supp_cases hp [voprfUnifiedStep, hpk]; exact ⟨rfl, hs⟩
  | some pk =>
    cases hp : s.pending with
    | none =>
      refine voprfBad_step_safe_le F outBits κ C d k _ cont s (fun p hm => ?_) ih
      supp_cases hm [voprfUnifiedStep, hpk, hp]; exact ⟨rfl, hs⟩
    | some pr =>
      rcases pr with ⟨inp, rSim⟩
      by_cases hallow : allowVDeliverToClient F C d s.resp resp = true
      · have hpkElem : F.isElem (d, pk) = true := hs.1 pk hpk
        have hbElem : F.isElem (d, resp.evalElem) = true := by
          simp only [allowVDeliverToClient, Bool.and_eq_true, and_assoc] at hallow
          rcases hallow with ⟨-, -, hfb, -⟩
          exact hfb
        rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, OracleComp.withBadFlag_false,
          voprfUnifiedStep]
        simp only [hpk, hp, hallow, h0, Bool.false_eq_true, ↓reduceIte, PMF.map_bind,
          PMF.bind_bind]
        refine stepVHChalFlagged_corruptServer_le F h0 h1 d _ hs _ fun cz hc' hnf hs' => ?_
        by_cases hch : (cz.val == resp.proof.chal) = true
        · have hueq : unblindWord F d (.ofUnit rSim) resp.evalElem = pk := by
            by_contra hne
            exact hnf (isForgingChal_of_unblind_ne F d hpkElem rSim hbElem
              (beq_iff_eq.mp hch) hne)
          simp only [hch, hueq, beq_self_eq_true, ↓reduceIte, PMF.bind_map, Function.comp_def,
            PMF.bind_apply]
          refine Probability.PMF.tsum_mul_le_of_forall_le _ fun q => ?_
          exact ih _ _ ⟨fun pk' hpk' => by cases hpk'; exact hpkElem, hs'.2⟩
        · simp only [hch, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind]
          exact ih _ _ ⟨fun pk' hpk' => by cases hpk'; exact hpkElem, hs'.2⟩
      · refine voprfBad_step_safe_le F outBits κ C d k _ cont s (fun p hm => ?_) ih
        supp_cases hm [voprfUnifiedStep, hpk, hp, hallow]
        exact ⟨rfl, hs⟩

private theorem voprfBad_corruptServer_le (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (d : F.Desc) (k : (ZMod (F.order d))ˣ)
    {α : Type} {P : ProbOracleComp (VOPRFExecSpec F) α} {qChal : ℕ}
    (hcost : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (voprfChalCost F)) P qChal)
    (s : VOPRFUnifiedState F d) (hs : CorruptServerSafe F d s) :
    ((ProbOracleComp.runWith (OracleComp.withBadFlag (voprfUnifiedStep F outBits κ C d k false))
      P (s, false)).map fun (_, (_, bad)) => bad) true ≤
      (qChal : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹ := by
  by_cases h1 : (1 : Fin 2) ∈ C
  · rw [voprfBad_bothCorrupt_eq_zero F outBits κ h0 h1 d k P s]
    exact zero_le
  · induction hcost generalizing s with
    | pure a n =>
      simp [ProbOracleComp.runWith_pure, PMF.pure_map]
    | liftBind q cont m _ ih =>
      rcases q with len | q₀
      · simp only [Sum.elim_inl, add_zero]
        change ((ProbOracleComp.runWith
            (OracleComp.withBadFlag (voprfUnifiedStep F outBits κ C d k false))
            (OracleComp.query (.inl len) >>= cont) (s, false)).map fun (_, (_, bad)) => bad) true ≤
          _
        rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_eq_run_interpret,
          OracleComp.run_interpret_query, OracleComp.sumHandler_inl, StateT.lift, PMF.map_bind]
        simp only [pmf_norm, PMF.bind_apply]
        exact Probability.PMF.tsum_mul_le_of_forall_le _ fun x => ih x s hs
      · dsimp only [probOracleSpec] at cont ih
        simp only [Sum.elim_inr]
        change ((ProbOracleComp.runWith
            (OracleComp.withBadFlag (voprfUnifiedStep F outBits κ C d k false))
            (ProbOracleComp.query q₀ >>= cont) (s, false)).map fun (_, (_, bad)) => bad) true ≤ _
        rcases q₀ with ⟨i, x⟩ | (⟨i, x⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
        · refine voprfBad_step_safe_le F outBits κ C d k _ cont s (fun p hm => ?_) ih
          by_cases hi : i ∈ C
          · supp_cases hm [voprfUnifiedStep, hi]
            exact ⟨rfl, hs⟩
          · fin_cases i
            · exact absurd h0 hi
            · cases x with
              | params | poll | serverEval _ | allow =>
                supp_cases hm [voprfUnifiedStep, hi]
                exact ⟨rfl, hs⟩
              | eval inp =>
                cases hp : s.pending <;>
                  · supp_cases hm [voprfUnifiedStep, hi, hp]
                    exact ⟨rfl, hs⟩
        · refine voprfBad_step_safe_le F outBits κ C d k _ cont s (fun p hm => ?_) ih
          supp_cases hm [voprfUnifiedStep]
          exact ⟨rfl, hs⟩
        · cases netQ with
          | deliverToClient resp =>
            exact voprfBad_corruptServer_step_deliverClient_le F outBits κ h0 h1 d k resp cont s
              hs ih
          | readParams | readBlinded | readResponse =>
            refine voprfBad_step_safe_le F outBits κ C d k _ cont s (fun p hm => ?_) ih
            supp_cases hm [voprfUnifiedStep]
            exact ⟨rfl, hs⟩
          | publishPK =>
            refine voprfBad_step_safe_le F outBits κ C d k _ cont s (fun p hm => ?_) ih
            supp_cases hm [voprfUnifiedStep, h0]
            exact ⟨rfl, hs⟩
          | registerPK pk =>
            refine voprfBad_step_safe_le F outBits κ C d k _ cont s (fun p hm => ?_) ih
            by_cases hc : (0 : Fin 2) ∈ C ∧ s.committedKey.isNone ∧ F.isElem (d, pk) = true ∧
                pk ≠ F.encode d 0
            · obtain ⟨h0', hnone, helem, hne⟩ := hc
              supp_cases hm [voprfUnifiedStep, h0', hnone, helem, hne, ne_eq, not_false_eq_true]
              exact ⟨rfl, fun pk' hpk' => Option.some.inj hpk' ▸ helem, hs.2⟩
            · supp_cases hm [voprfUnifiedStep, hc]
              exact ⟨rfl, hs⟩
          | deliverToServer a =>
            refine voprfBad_step_safe_le F outBits κ C d k _ cont s (fun p hm => ?_) ih
            cases hpk : s.committedKey <;>
              · supp_cases hm [voprfUnifiedStep, hpk, allowVDeliverToServer, h0]
                exact ⟨rfl, hs⟩
        · by_cases hi : i ∈ C
          · exact voprfBad_corruptServer_step_ro_le F outBits κ h0 h1 d k roQ
              (q₀ := .inr (.inr (.inr (.inl (i, roQ))))) (fun v => .inr (.inr (.inl (some v))))
              (by simp [voprfUnifiedStep, hi])
              (by rintro d' tr rfl; simp [voprfChalCost]) cont hs ih
          · refine voprfBad_step_safe_le F outBits κ C d k _ cont s (fun p hm => ?_) ih
            supp_cases hm [voprfUnifiedStep, hi]
            exact ⟨rfl, hs⟩
        · exact voprfBad_corruptServer_step_ro_le F outBits κ h0 h1 d k roQ
            (q₀ := .inr (.inr (.inr (.inr roQ)))) (fun v => .inr (.inr (.inr v)))
            (by simp [voprfUnifiedStep])
            (by rintro d' tr rfl; simp [voprfChalCost]) cont hs ih

private theorem voprfBadGame_corruptServer_le (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    (test : UCTest 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR)
    (κ : ℕ) {M qChal : ℕ} (h0 : (0 : Fin 2) ∈ test.corrupted) (hM : 0 < M)
    (hgen : ∀ d ∈ (gen κ).eval.support, M ≤ F.order d)
    (hcost : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (voprfChalCost F))
      (absorbAdversary test.corrupted A test.env κ test.aux) qChal) :
    (voprfBadGame F gen outBits A test κ).succProbability ≤ (qChal : ℝ≥0) / (M : ℝ≥0) := by
  have hbound : voprfBadGame F gen outBits A test κ true ≤
      (((qChal : ℝ≥0) / (M : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (Nat.cast_ne_zero.mpr hM.ne'), ENNReal.coe_natCast,
      ENNReal.coe_natCast, div_eq_mul_inv]
    refine Probability.PMF.bind_apply_le_on_support (gen κ).eval fun d hd => ?_
    refine Probability.PMF.bind_apply_le_on_support _ fun k _ => ?_
    refine (voprfBad_corruptServer_le F outBits κ h0 d k hcost _
      (corruptServerSafe_init F d)).trans ?_
    exact mul_le_mul_of_nonneg_left (ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (hgen d hd))) zero_le
  simpa [Game.succProbability] using ENNReal.toNNReal_mono ENNReal.coe_ne_top hbound

/-- **Concrete corrupted-server `FlagBad` bound (`0 ∈ C`, `≤ qChal / M κ`):** when server `0` is
corrupted, `absorbAdversary` makes at most `qChal` challenge-bearing queries (`deliverToClient` or
`hashChal`), and every group on `(gen κ).eval.support` has order at least `M κ > 0`, `voprfBadGame`
fires with probability at most `(qChal : ℝ≥0) / (M κ : ℝ≥0)` with zero DH hardness assumptions. -/
theorem voprfBadGame_corruptServer_succWithin (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    {M : ℕ → ℕ} (hM : ∀ κ, 0 < M κ) (hgen : ∀ κ, ∀ d ∈ (gen κ).eval.support, M κ ≤ F.order d) :
    Game.SuccWithin (voprfBadGame F gen outBits A)
      (fun κ qChal test => (0 : Fin 2) ∈ test.corrupted ∧
        OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (voprfChalCost F))
          (absorbAdversary test.corrupted A test.env κ test.aux) qChal)
      (fun κ qChal => (qChal : ℝ≥0) / (M κ : ℝ≥0)) :=
  fun κ _ test ⟨h0, hcost⟩ =>
    voprfBadGame_corruptServer_le F gen outBits A test κ h0 (hM κ) (hgen κ) hcost

/-- **Concrete corrupted-server UC security (`0 ∈ C`, `≤ qChal / M`, zero DH assumptions):** for
any corrupted-server set `(0 : Fin 2) ∈ C` (covering malicious-server obliviousness + verifiability
`C = {0}` and `C = {0, 1}`), any adversary `A`, and any environment `Z` such that
`absorbAdversary C A Z κ z` makes at most `qChal` challenge-bearing queries, the UC distinguishing
advantage between `voprfReal` and `(fvoprf, compSim voprfSim A)` is at most
`(qChal : ℝ≥0) / (M : ℝ≥0)` whenever every group on `(gen κ).eval.support` has order at least
`M > 0`. -/
theorem advantage_voprf_corruptServer_le (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C)
    (Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {M qChal : ℕ} (hM : 0 < M)
    (hgen : ∀ d ∈ (gen κ).eval.support, M ≤ F.order d)
    (hcost : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (voprfChalCost F))
      (absorbAdversary C A Z κ z) qChal) :
    advantage (voprfReal F gen outBits) (fvoprf gen outBits).toProtocol A
      (compSim (voprfSim F outBits) A) C Z κ z ≤ (qChal : ℝ≥0) / (M : ℝ≥0) :=
  (advantage_voprf_le_bad F gen outBits A C Z κ z).trans
    (voprfBadGame_corruptServer_le F gen outBits A ⟨C, Z, z⟩ κ h0 hM hgen hcost)

/-- **Concrete corrupted-server `Game.IndistinguishableWithin` (`0 ∈ C`, `≤ qChal / M κ`):**
information-theoretic UC security against any corrupted server (`C = {0}` or `C = {0, 1}`) and any
adversary `A`. -/
theorem voprf_corruptServer_indistinguishableWithin (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    {M : ℕ → ℕ} (hM : ∀ κ, 0 < M κ) (hgen : ∀ κ, ∀ d ∈ (gen κ).eval.support, M κ ≤ F.order d) :
    Game.IndistinguishableWithin
      (ucGame (voprfReal F gen outBits) A)
      (ucGame (fvoprf gen outBits).toProtocol (compSim (voprfSim F outBits) A))
      (fun κ qChal test => (0 : Fin 2) ∈ test.corrupted ∧
        OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (voprfChalCost F))
          (absorbAdversary test.corrupted A test.env κ test.aux) qChal)
      (fun κ qChal => (qChal : ℝ≥0) / (M κ : ℝ≥0)) :=
  voprf_indistinguishableWithin_of_bad_succWithin F gen outBits A fun κ qChal test ⟨_, hw⟩ =>
    voprfBadGame_corruptServer_succWithin F gen outBits A hM hgen κ qChal test hw

/-- **Dummy-adversary corrupted-server UC security (`0 ∈ C`, `≤ qChal / M κ`).** -/
theorem voprf_corruptServer_dummy_indistinguishableWithin (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ)
    {M : ℕ → ℕ} (hM : ∀ κ, 0 < M κ) (hgen : ∀ κ, ∀ d ∈ (gen κ).eval.support, M κ ≤ F.order d) :
    Game.IndistinguishableWithin
      (ucDummyGame (voprfReal F gen outBits))
      (ucGame (fvoprf gen outBits).toProtocol (voprfSim F outBits))
      (fun κ qChal test => (0 : Fin 2) ∈ test.corrupted ∧
        OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (voprfChalCost F))
          (test.env κ test.aux) qChal)
      (fun κ qChal => (qChal : ℝ≥0) / (M κ : ℝ≥0)) := by
  refine voprf_dummy_indistinguishableWithin_of_badDummy F gen outBits fun κ qChal test ⟨_, hw⟩ =>
    voprfBadGame_corruptServer_succWithin F gen outBits (dummyAdversary 2 _ _) hM hgen κ qChal
      test ?_
  simpa only [absorbAdversary_dummy] using hw

/-- **Corrupted-server dummy UC security under `ucWithinCalls` (`0 ∈ C`, `≤ qZ / M κ`):** any
`qZ`-query environment under `C = {0}` or `C = {0, 1}` distinguishes `voprfReal` from
`(fvoprf, voprfSim)` with advantage at most `(qZ : ℝ≥0) / (M κ : ℝ≥0)`, with zero computational
hardness assumptions. -/
theorem voprf_corruptServer_ucWithinCalls_dummy_indistinguishableWithin
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ)
    {M : ℕ → ℕ} (hM : ∀ κ, 0 < M κ) (hgen : ∀ κ, ∀ d ∈ (gen κ).eval.support, M κ ≤ F.order d) :
    Game.IndistinguishableWithin
      (ucDummyGame (voprfReal F gen outBits))
      (ucGame (fvoprf gen outBits).toProtocol (voprfSim F outBits))
      (fun κ qZ test => (0 : Fin 2) ∈ test.corrupted ∧ ucWithinCalls κ qZ test)
      (fun κ qZ => (qZ : ℝ≥0) / (M κ : ℝ≥0)) := by
  refine (voprf_corruptServer_dummy_indistinguishableWithin F gen outBits hM hgen).of_within
    (fun _ qZ => qZ) fun κ qZ test ⟨h0, hZ⟩ => ⟨h0, ?_⟩
  refine hZ.of_le fun q => ?_
  rcases q with _ | (⟨_, _⟩ | (⟨_, _⟩ | (netQ | (⟨_, roQ⟩ | roQ)))) <;> try exact Nat.zero_le 1
  · cases netQ <;> simp [voprfChalCost]
  · cases roQ <;> simp [voprfChalCost]
  · cases roQ <;> simp [voprfChalCost]

end Cslib.Crypto.Protocols.UC.VOPRF

end
