/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.RealUnified
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Security Bounds for Hashed-DH (`2HashDH`) UC OPRF

This module provides **original local-model concrete bounds and intermediate until-bad steps** (no
cited theorem is claimed) instantiating `CslibFrontier.Crypto.Protocols.UC.ConcreteCalls`
(`Game.IndistinguishableWithin` under arbitrary `Within` predicates, as well as
`WithinPreServerDeliver` with `ucWithinCalls`) for the Hashed-DH (`2HashDH`) UC OPRF protocol
`oprfReal` (`CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.Protocol`) against `foprf`
(`CslibFrontier.Crypto.Protocols.UC.Functionality.OPRF`) with candidate unified simulator `oprfSim`
(`CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.Sim`), building on `UCOPRF.RealUnified`:

1. **Concrete until-bad reductions (`oprfBadGame`, `oprfBadDummyGame`):** lifts
   `advantage_oprf_le_bad` to `Game.IndistinguishableWithin` across arbitrary static corruption sets
   `C ⊆ Fin 2` (with `(0 : Fin 2) ∈ C` discharged unconditionally), black-box compilation via
   `oprf_compSim_indistinguishableWithin_of_badDummy` (`oprfSim` call budget `6`, compiled budget
   `ucCompSimBound 6 (qA κ)`), and single-session `UC.compose` substitution via
   `compose_oprf_dummy_indistinguishableWithin_of_badDummy` (budget `7`) over caller-supplied
   resource predicates `(Within, WithinD, mapRes)`.
2. **Corrupted-server `0`-error simulation (`0 ∈ C`):** lifts `eval_exec_oprf_of_serverCorrupt` to
   unconditional `0`-error concrete `Game.IndistinguishableWithin` security for `C = {0}` (honest
   client obliviousness) and `C = {0, 1}`, including `compSim` and `UC.compose` variants.
3. **Honest-server pre-response statistical bound (`C = ∅`, `qH2 / M` and `qZ / M`):** before
   any `.deliverToServer` query exposes `k • a` under `C = ∅`, an adversary/environment making at
   most `qH2` backdoor `H₂` queries triggers `FlagBad` with probability at most
   `(qH2 : ℝ≥0) / (M κ : ℝ≥0)` whenever every group on `(gen κ).eval.support` has order at least
   `M κ > 0` (`oprfBadGame_preDeliver_succWithin`, and `(qZ : ℝ≥0) / M κ` under `ucWithinCalls`).
4. **Sharpness at `qH2 = 1` (`oprfGuessOnceTest`):** an explicit `2`-query (`1` `.readParams` +
   `1` `H₂`) test achieves exact bad-event probability `(M : ℝ≥0)⁻¹` on fixed-order setups
   (and at least `(M : ℝ≥0)⁻¹` when `F.order d ≤ M`), exceeding any threshold strictly below
   `(M : ℝ≥0)⁻¹` (combinable with `Game.SuccWithin.not_of_lt`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.OPRF.oprfBadGame`,
  `Cslib.Crypto.Protocols.UC.OPRF.oprfBadDummyGame`: concrete `FlagBad` security games for general
  and dummy adversaries.
* `Cslib.Crypto.Protocols.UC.OPRF.IsPreServerDeliverQuery`,
  `Cslib.Crypto.Protocols.UC.OPRF.oprfHashOutCost`,
  `Cslib.Crypto.Protocols.UC.OPRF.WithinPreServerDeliver`: pre-`.deliverToServer` query predicate,
  `H₂` query cost function, and universe-polymorphic resource-predicate modifier.
* `Cslib.Crypto.Protocols.UC.OPRF.oprfGuessOnceTest`: explicit `2`-query honest-world test
  witnessing exact `1 / order` sharpness on `oprfBadDummyGame`.

## Main results

* `Cslib.Crypto.Protocols.UC.OPRF.oprf_indistinguishableWithin_of_bad_succWithin`,
  `Cslib.Crypto.Protocols.UC.OPRF.oprf_dummy_indistinguishableWithin_of_badDummy`,
  `Cslib.Crypto.Protocols.UC.OPRF.oprf_compSim_indistinguishableWithin_of_badDummy`,
  `Cslib.Crypto.Protocols.UC.OPRF.compose_oprf_dummy_indistinguishableWithin_of_badDummy`:
  concrete until-bad `Game.IndistinguishableWithin`, `compSim`, and `UC.compose` reductions.
* `Cslib.Crypto.Protocols.UC.OPRF.oprf_serverCorrupt_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.OPRF.oprf_serverCorrupt_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.OPRF.compose_oprf_serverCorrupt_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.OPRF.oprfBadGame_eq_pure_false_of_serverCorrupt`: unconditional
  `0`-error corrupted-server (`0 ∈ C`) simulation and `PMF.pure false` bad-event collapse.
* `Cslib.Crypto.Protocols.UC.OPRF.oprfBadGame_preDeliver_succWithin`,
  `Cslib.Crypto.Protocols.UC.OPRF.oprf_preDeliver_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.OPRF.oprf_preDeliver_ucWithinCalls_dummy_indistinguishableWithin`:
  unconditional pre-`.deliverToServer` `qH2 / M κ` and `qZ / M κ` statistical bounds.
* `Cslib.Crypto.Protocols.UC.OPRF.oprfGuessOnceTest_ucWithinCalls`,
  `Cslib.Crypto.Protocols.UC.OPRF.oprfGuessOnceTest_withinPreServerDeliver`,
  `Cslib.Crypto.Protocols.UC.OPRF.succProbability_oprfBadDummyGame_guessOnce_ge`,
  `Cslib.Crypto.Protocols.UC.OPRF.succProbability_oprfBadDummyGame_guessOnce_eq`: exact
  `(M : ℝ≥0)⁻¹` sharpness at `qH2 = 1`.

## Model and scope

* **Statistical, call-bounded port model.** As in `UC.ConcreteCalls` and `UCOPRF.RealUnified`, all
  participants have unbounded local computation. Consequently, unrestricted `ucWithinCalls`
  (`UC.EmulatesDummyWithin` / `UC.RealizesWithin` / `UC.Realizes`) collapses statistically once
  `.deliverToServer` is allowed (an `8`-query unbounded environment can solve discrete log locally
  and trigger `FlagBad` with probability `1`), so statistical until-bad transfers are stated here
  over general resource predicates `(Within, WithinD, mapRes)` rather than unqualified
  `ucWithinCalls`. Computational polynomial-time execution and the full honest-server Gap-CDH /
  OMDH reductions after `.deliverToServer` remain open in `#8377`, `#5293`, and `#11047`.

## References

* [S. Jarecki, A. Kiayias, H. Krawczyk, *Round-Optimal Password-Protected Secret Sharing and
  T-PAKE in the Password-Only Model*][JareckiKiayiasKrawczyk2014] (locator not verified):
  background for the Hashed-DH (`2HashDH`) OPRF construction (original local-model concrete
  bounds and intermediate until-bad steps; no cited theorem is claimed).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Theorem 4.7 and Section 11.6.3, pp. 454–456 (`OPRF1`): background for the until-bad difference
  framework and `OPRF1` protocol (original local-model concrete bounds and intermediate until-bad
  steps; no cited theorem is claimed).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: background for static-corruption
  UC execution (no cited theorem is claimed).
-/

public section

namespace Cslib.Crypto.Protocols.UC.OPRF

open Cslib.Crypto Cslib.Crypto.Protocols.UC Probability
open scoped ENNReal NNReal

/-! ### Concrete bad-event game and all-corruption `Game.IndistinguishableWithin` reductions -/

/-- Concrete `FlagBad` game underlying `advantage_oprf_le_bad` for an adversary `A` and concrete
UC test `test`. -/
@[expose] noncomputable def oprfBadGame (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F)
      AdvQ AdvR)
    (test : UCTest 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR) (κ : ℕ) : Game :=
  (gen κ).eval.bind fun d =>
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun k =>
      (ProbOracleComp.runWith
          (OracleComp.withBadFlag (unifiedStep F outBits κ test.corrupted d k false))
          (absorbAdversary test.corrupted A test.env κ test.aux) ({}, false)).map
        fun (_, (_, bad)) => bad

/-- Concrete `FlagBad` game for the dummy adversary, running `test.env κ test.aux` directly. -/
@[expose] noncomputable def oprfBadDummyGame (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) :
    UCTest 2 OPRFInput (OPRFOutput F.Desc)
        (RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
        (RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F)) → ℕ → Game :=
  oprfBadGame F gen outBits (dummyAdversary 2 _ _)

/-- Unfolding `absorbAdversary_dummy` in `oprfBadDummyGame`. -/
private theorem oprfBadDummyGame_eq (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (outBits : ℕ → ℕ)
    (test : UCTest 2 OPRFInput (OPRFOutput F.Desc)
      (RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
      (RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F))) (κ : ℕ) :
    oprfBadDummyGame F gen outBits test κ =
      (gen κ).eval.bind fun d =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun k =>
          (ProbOracleComp.runWith
              (OracleComp.withBadFlag (unifiedStep F outBits κ test.corrupted d k false))
              (test.env κ test.aux) ({}, false)).map
            fun (_, (_, bad)) => bad := by
  simp only [oprfBadDummyGame, oprfBadGame, absorbAdversary_dummy]

/-- Concrete until-bad reduction for arbitrary adversary `A` and arbitrary resource predicate
`Within`: bounding `oprfBadGame` on honest-server tests (`(0 : Fin 2) ∉ test.corrupted`) yields
`Game.IndistinguishableWithin` across all four corruption sets (discharging `0 ∈ C` automatically
via `eval_exec_oprf_of_serverCorrupt`). -/
theorem oprf_indistinguishableWithin_of_bad_succWithin (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type} {Resource : Type*}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F)
      AdvQ AdvR)
    {Within : ℕ → Resource → UCTest 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hbad : Game.SuccWithin (oprfBadGame F gen outBits A)
      (fun κ r test => (0 : Fin 2) ∉ test.corrupted ∧ Within κ r test) ε) :
    Game.IndistinguishableWithin
      (ucGame (oprfReal F gen outBits) A)
      (ucGame (foprf gen outBits).toProtocol (compSim (oprfSim F outBits) A))
      Within ε := by
  intro κ r test hw
  by_cases h0 : (0 : Fin 2) ∈ test.corrupted
  · change advantage (oprfReal F gen outBits) (foprf gen outBits).toProtocol
        A (compSim (oprfSim F outBits) A) test.corrupted test.env κ test.aux ≤ ε κ r
    rw [advantage, Game.advantage, eval_exec_oprf_of_serverCorrupt F gen outBits A h0, nnDist_self]
    exact zero_le
  · exact (advantage_oprf_le_bad F gen outBits A test.corrupted test.env κ test.aux).trans
      (hbad κ r test ⟨h0, hw⟩)

/-- Dummy-adversary concrete until-bad reduction against `oprfSim` (eliminating `compSim` via
`advantage_compSim_dummy`). -/
theorem oprf_dummy_indistinguishableWithin_of_badDummy (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {Resource : Type*}
    {Within : ℕ → Resource →
      UCTest 2 OPRFInput (OPRFOutput F.Desc)
        (RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
        (RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F)) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hbad : Game.SuccWithin (oprfBadDummyGame F gen outBits)
      (fun κ r test => (0 : Fin 2) ∉ test.corrupted ∧ Within κ r test) ε) :
    Game.IndistinguishableWithin
      (ucDummyGame (oprfReal F gen outBits))
      (ucGame (foprf gen outBits).toProtocol (oprfSim F outBits))
      Within ε := by
  intro κ r test hw
  have hcomp := oprf_indistinguishableWithin_of_bad_succWithin F gen outBits
    (dummyAdversary 2 _ _) hbad κ r test hw
  change advantage (oprfReal F gen outBits) (foprf gen outBits).toProtocol
      (dummyAdversary 2 _ _) (compSim (oprfSim F outBits) (dummyAdversary 2 _ _))
      test.corrupted test.env κ test.aux ≤ ε κ r at hcomp
  rwa [advantage_compSim_dummy] at hcomp

/-! ### Corrupted-server (`0 ∈ C`) exact `0`-error simulation -/

/-- When the server is corrupted (`0 ∈ C`, covering `C = {0}` obliviousness and `C = {0, 1}`),
`oprfReal` matches `(foprf, compSim oprfSim A)` with exact `0` error across every adversary `A` and
every resource predicate `Within`. -/
theorem oprf_serverCorrupt_indistinguishableWithin (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type} {Resource : Type*}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F)
      AdvQ AdvR)
    (Within : ℕ → Resource → UCTest 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR → Prop) :
    Game.IndistinguishableWithin
      (ucGame (oprfReal F gen outBits) A)
      (ucGame (foprf gen outBits).toProtocol (compSim (oprfSim F outBits) A))
      (fun κ r test => (0 : Fin 2) ∈ test.corrupted ∧ Within κ r test)
      (fun _ _ => 0) :=
  fun κ _ test hw => by
    change advantage (oprfReal F gen outBits) (foprf gen outBits).toProtocol A
      (compSim (oprfSim F outBits) A) test.corrupted test.env κ test.aux ≤ 0
    rw [advantage, Game.advantage,
      eval_exec_oprf_of_serverCorrupt F gen outBits A hw.1, nnDist_self]

/-- Dummy-adversary `0`-error simulation whenever `(0 : Fin 2) ∈ test.corrupted`. -/
theorem oprf_serverCorrupt_dummy_indistinguishableWithin (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {Resource : Type*}
    (Within : ℕ → Resource →
      UCTest 2 OPRFInput (OPRFOutput F.Desc)
        (RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
        (RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F)) → Prop) :
    Game.IndistinguishableWithin
      (ucDummyGame (oprfReal F gen outBits))
      (ucGame (foprf gen outBits).toProtocol (oprfSim F outBits))
      (fun κ r test => (0 : Fin 2) ∈ test.corrupted ∧ Within κ r test)
      (fun _ _ => 0) :=
  fun κ r test hw => by
    have hcomp := oprf_serverCorrupt_indistinguishableWithin F gen outBits
      (dummyAdversary 2 _ _) Within κ r test hw
    change advantage (oprfReal F gen outBits) (foprf gen outBits).toProtocol
        (dummyAdversary 2 _ _) (compSim (oprfSim F outBits) (dummyAdversary 2 _ _))
        test.corrupted test.env κ test.aux ≤ 0 at hcomp
    rwa [advantage_compSim_dummy] at hcomp

/-- Single-session `UC.compose` with `oprfReal` achieves exact `0` error whenever the server is
corrupted (`(0 : Fin 2) ∈ test.corrupted`), with no hybrid call-budget assumption. -/
theorem compose_oprf_serverCorrupt_dummy_indistinguishableWithin
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ)
    {In Out NetQ NetR : Type} {Resource : Type*}
    (ρ : HybridProtocol 2 In Out NetQ NetR OPRFInput (OPRFOutput F.Desc))
    (Within : ℕ → Resource →
      UCTest 2 In Out
        (RoutedNetQ 2 In (NetQ ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)))
        (RoutedNetR Out (NetR ⊕ RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F))) → Prop) :
    Game.IndistinguishableWithin
      (ucDummyGame (UC.compose ρ (oprfReal F gen outBits)))
      (ucGame (UC.compose ρ (foprf gen outBits).toProtocol) (hybridSim (oprfSim F outBits)))
      (fun κ r test => (0 : Fin 2) ∈ test.corrupted ∧ Within κ r test)
      (fun _ _ => 0) :=
  compose_dummy_indistinguishableWithin_of_transfer (mapRes := fun _ r => r)
    (fun _ _ _ hw => ⟨hw.1, trivial⟩)
    (oprf_serverCorrupt_dummy_indistinguishableWithin F gen outBits (fun _ _ _ => True))

/-- Black-box until-bad compilation over caller-supplied resource predicates `Within` and `WithinD`:
if `absorbAdversary test.corrupted A test.env` maps `(0 ∉ C, Within κ r test)` into
`WithinD κ (mapRes κ r)` and `oprfSim` triggers `oprfBadDummyGame` with probability at most `ε`
under `WithinD`, then any `qA`-bounded adversary `A` admits `compSim (oprfSim F outBits) A` of call
budget `ucCompSimBound 6 (qA κ)` with error `fun κ r => ε κ (mapRes κ r)` (discharging `0 ∈ C`
unconditionally with `0` error). -/
theorem oprf_compSim_indistinguishableWithin_of_badDummy (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    {Resource ResourceD : Type*}
    {Within : ℕ → Resource → UCTest 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR → Prop}
    {WithinD : ℕ → ResourceD →
      UCTest 2 OPRFInput (OPRFOutput F.Desc)
        (RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
        (RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F)) → Prop}
    {mapRes : ℕ → Resource → ResourceD} {ε : ℕ → ResourceD → ℝ≥0}
    (hbad : Game.SuccWithin (oprfBadDummyGame F gen outBits)
      (fun κ r' test => (0 : Fin 2) ∉ test.corrupted ∧ WithinD κ r' test) ε)
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F)
      AdvQ AdvR)
    {qA : ℕ → ℕ} (hA : ∀ κ C, (A κ C).IsBounded (qA κ))
    (hmap : ∀ κ r test, (0 : Fin 2) ∉ test.corrupted → Within κ r test →
      WithinD κ (mapRes κ r)
        ⟨test.corrupted, absorbAdversary test.corrupted A test.env, test.aux⟩) :
    (∀ κ C, ((compSim (oprfSim F outBits) A) κ C).IsBounded (ucCompSimBound 6 (qA κ))) ∧
      Game.IndistinguishableWithin
        (ucGame (oprfReal F gen outBits) A)
        (ucGame (foprf gen outBits).toProtocol (compSim (oprfSim F outBits) A))
        Within (fun κ r => ε κ (mapRes κ r)) := by
  refine ⟨fun κ C => (hA κ C).comp (by
      simpa only [Polynomial.eval_C] using oprfSim_polyBounded F outBits κ C),
    compSim_indistinguishableWithin_of_transfer
      (WithinSub := fun κ r' test => (0 : Fin 2) ∈ test.corrupted ∨ WithinD κ r' test)
      (mapRes := mapRes) A
      (fun κ r test hw => if h0 : (0 : Fin 2) ∈ test.corrupted then Or.inl h0
        else Or.inr (hmap κ r test h0 hw))
      (fun κ r' test hsub => hsub.elim
        (fun h0 => (oprf_serverCorrupt_dummy_indistinguishableWithin F gen outBits
          (fun _ _ _ => True) κ r' test ⟨h0, trivial⟩).trans zero_le)
        (oprf_dummy_indistinguishableWithin_of_badDummy F gen outBits hbad κ r' test))⟩

/-- Single-session `UC.compose` substitution for `oprfReal` inside any hybrid protocol `ρ` over
caller-supplied resource predicates `Within` and `WithinD`, yielding `hybridSim (oprfSim F outBits)`
of call budget `7` and error `fun κ r => ε κ (mapRes κ r)` (discharging `0 ∈ C` unconditionally
with `0` error). -/
theorem compose_oprf_dummy_indistinguishableWithin_of_badDummy
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ)
    {In Out NetQ NetR : Type} {Resource ResourceD : Type*}
    {Within : ℕ → Resource →
      UCTest 2 In Out
        (RoutedNetQ 2 In (NetQ ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)))
        (RoutedNetR Out (NetR ⊕ RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F))) → Prop}
    {WithinD : ℕ → ResourceD →
      UCTest 2 OPRFInput (OPRFOutput F.Desc)
        (RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
        (RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F)) → Prop}
    {mapRes : ℕ → Resource → ResourceD} {ε : ℕ → ResourceD → ℝ≥0}
    (ρ : HybridProtocol 2 In Out NetQ NetR OPRFInput (OPRFOutput F.Desc))
    (hbad : Game.SuccWithin (oprfBadDummyGame F gen outBits)
      (fun κ r' test => (0 : Fin 2) ∉ test.corrupted ∧ WithinD κ r' test) ε)
    (hmap : ∀ κ r test, (0 : Fin 2) ∉ test.corrupted → Within κ r test →
      WithinD κ (mapRes κ r)
        ⟨test.corrupted, absorbHybrid test.corrupted ρ test.env, test.aux⟩) :
    (∀ κ C,
        ((hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
          (oprfSim F outBits)) κ C).IsBounded 7) ∧
      Game.IndistinguishableWithin
        (ucDummyGame (UC.compose ρ (oprfReal F gen outBits)))
        (ucGame (UC.compose ρ (foprf gen outBits).toProtocol) (hybridSim (oprfSim F outBits)))
        Within (fun κ r => ε κ (mapRes κ r)) := by
  refine ⟨fun κ C => hybridSim_isBounded_at
      (by simpa only [Polynomial.eval_C] using oprfSim_polyBounded F outBits κ C),
    compose_dummy_indistinguishableWithin_of_transfer
      (WithinSub := fun κ r' test => (0 : Fin 2) ∈ test.corrupted ∨ WithinD κ r' test)
      (mapRes := mapRes)
      (fun κ r test hw => if h0 : (0 : Fin 2) ∈ test.corrupted then Or.inl h0
        else Or.inr (hmap κ r test h0 hw))
      (fun κ r' test hsub => hsub.elim
        (fun h0 => (oprf_serverCorrupt_dummy_indistinguishableWithin F gen outBits
          (fun _ _ _ => True) κ r' test ⟨h0, trivial⟩).trans zero_le)
        (oprf_dummy_indistinguishableWithin_of_badDummy F gen outBits hbad κ r' test))⟩

/-! ### Exact `0` bad probability under corrupted server and pre-delivery `C = ∅` bound -/

private theorem unifiedROStep_bad_false_of_serverCorrupt (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (d : F.Desc)
    (k : ZMod (F.order d)) (roQ : OPRFROQuery F) (s : UnifiedState F d)
    {v : OPRFROValue} {s₁ : UnifiedState F d} {b₁ : Bool}
    (hroMem : (v, (s₁, b₁)) ∈ (unifiedROStep F outBits κ C d k false roQ s).support) :
    b₁ = false := by
  cases roQ with
  | hashGroup d' x => supp_cases hroMem [unifiedROStep] <;> rfl
  | hashOut x u =>
    simp only [unifiedROStep] at hroMem
    cases h2 : s.h2 (x, u) with
    | some _ =>
      supp_cases hroMem [h2]
      rfl
    | none =>
      simp only [h2, h0, not_true_eq_false, ↓reduceIte] at hroMem
      split_ifs at hroMem <;> supp_cases hroMem <;> rfl

private theorem unifiedStep_bad_false_of_serverCorrupt (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (d : F.Desc)
    (k : ZMod (F.order d))
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
    (s : UnifiedState F d) {r : OPRFExecSpec F q} {s' : UnifiedState F d} {b : Bool}
    (hmem : (r, (s', b)) ∈ (unifiedStep F outBits κ C d k false q s).support) : b = false := by
  rcases q with ⟨i, x⟩ | (⟨_, _⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
  · dsimp only [unifiedStep] at hmem
    by_cases hi : i ∈ C
    · supp_cases hmem [hi]
      rfl
    · simp only [hi, show i ≠ 0 from fun heq => hi (heq ▸ h0), ↓reduceIte] at hmem
      cases x with
      | eval _ => cases hp : s.pending <;> supp_cases hmem [hp] <;> rfl
      | _ =>
        supp_cases hmem
        rfl
  · supp_cases hmem [unifiedStep]
    rfl
  · cases netQ with
    | deliverToClient _ =>
      simp only [unifiedStep] at hmem
      cases hp : s.pending <;> supp_cases hmem [hp] <;> rfl
    | _ => supp_cases hmem [unifiedStep] <;> rfl
  · by_cases hi : i ∈ C
    · supp_cases hmem [unifiedStep, hi] with ⟨⟨_, _, _⟩, hv, -, rfl, rfl⟩
      exact unifiedROStep_bad_false_of_serverCorrupt F outBits κ h0 d k roQ s hv
    · supp_cases hmem [unifiedStep, hi]
      rfl
  · supp_cases hmem [unifiedStep] with ⟨⟨_, _, _⟩, hv, -, rfl, rfl⟩
    exact unifiedROStep_bad_false_of_serverCorrupt F outBits κ h0 d k roQ s hv

/-- Whenever the server is corrupted (`0 ∈ C`), `oprfBadGame` outputs `false` identically (`0`
bad-event probability). -/
theorem oprfBadGame_eq_pure_false_of_serverCorrupt (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F)
      AdvQ AdvR)
    {test : UCTest 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR}
    (h0 : (0 : Fin 2) ∈ test.corrupted) (κ : ℕ) :
    oprfBadGame F gen outBits A test κ = PMF.pure false := by
  have hinner (d : F.Desc) (k : ZMod (F.order d)) :
      ((ProbOracleComp.runWith
          (OracleComp.withBadFlag (unifiedStep F outBits κ test.corrupted d k false))
          (absorbAdversary test.corrupted A test.env κ test.aux) ({}, false)).map
        fun (_, (_, bad)) => bad) = PMF.pure false :=
    Probability.PMF.ext_bool (by
      rw [PMF.pure_apply_of_ne _ _ Bool.false_ne_true.symm, ← PMF.toOuterMeasure_apply_singleton,
        PMF.toOuterMeasure_map_apply]
      exact ProbOracleComp.toOuterMeasure_runWith_eq_zero_of_invariant _ (fun st => st.2 = false)
        (fun q ⟨s, b⟩ hb _ ⟨_, _⟩ hm => by
          subst hb
          exact unifiedStep_bad_false_of_serverCorrupt F outBits κ h0 d k q s
            (by simpa only [OracleComp.withBadFlag_false] using hm))
        _ rfl fun ⟨_, _, _⟩ hb hinv =>
          Bool.false_ne_true (hinv.symm.trans (Set.mem_singleton_iff.mp hb)))
  simp only [oprfBadGame, hinner, PMF.bind_const]

/-- Query predicate excluding `.deliverToServer _` on `OPRFExecSpec F` (`C = ∅` pre-response). -/
@[expose] def IsPreServerDeliverQuery {F : DecodablePrimeOrderGroupFamily} :
    (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F) → Prop
  | .inr (.inr (.inl (.deliverToServer _))) => False
  | _ => True

/-- Cost function counting `1` per backdoor `H₂` query `.hashOut` and `0` on all other queries. -/
@[expose] def oprfHashOutCost {F : DecodablePrimeOrderGroupFamily} :
    (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F) → ℕ
  | .inr (.inr (.inr (.inr (.hashOut _ _)))) => 1
  | _ => 0

/-- Resource-predicate modifier restricting `Within` to honest-world (`test.corrupted = ∅`)
tests that never invoke `.deliverToServer _` on `(κ, test.aux)`. -/
@[expose] def WithinPreServerDeliver (F : DecodablePrimeOrderGroupFamily) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F)
      AdvQ AdvR)
    {Resource : Type*}
    (Within : ℕ → Resource → UCTest 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR → Prop)
    (κ : ℕ) (r : Resource) (test : UCTest 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR) : Prop :=
  test.corrupted = ∅ ∧
    ProbOracleComp.QueriesSatisfy IsPreServerDeliverQuery
      (absorbAdversary test.corrupted A test.env κ test.aux) ∧
    Within κ r test

private theorem card_filter_oprfHit_le_one (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (u : List Bool) (t : (ZMod (F.order d))ˣ) :
    (Finset.univ.filter fun k : ZMod (F.order d) =>
      u = F.encode d ((k * (t : ZMod (F.order d))) • F.generator d)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
  have hmul : k₁ * (t : ZMod (F.order d)) = k₂ * (t : ZMod (F.order d)) :=
    F.smul_generator_injective d (F.encode_injective d (hk₁.symm.trans hk₂))
  exact t.isUnit.mul_left_inj.mp hmul

private theorem tsum_uniform_oprfHit_le (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (u : List Bool) (t : (ZMod (F.order d))ˣ) :
    (∑' k : ZMod (F.order d), (PMF.uniformOfFintype (ZMod (F.order d))) k *
      if u = F.encode d ((k * (t : ZMod (F.order d))) • F.generator d)
      then (1 : ℝ≥0∞) else 0) ≤ (F.order d : ℝ≥0∞)⁻¹ := by
  classical
  have hmeas : (∑' k : ZMod (F.order d), (PMF.uniformOfFintype (ZMod (F.order d))) k *
        if u = F.encode d ((k * (t : ZMod (F.order d))) • F.generator d)
        then (1 : ℝ≥0∞) else 0) =
      (PMF.uniformOfFintype (ZMod (F.order d))).toOuterMeasure
        {k | u = F.encode d ((k * (t : ZMod (F.order d))) • F.generator d)} := by
    rw [PMF.toOuterMeasure_apply]
    exact tsum_congr fun k => by simp [Set.indicator_apply]
  rw [hmeas, Probability.PMF.toOuterMeasure_uniformOfFintype, ZMod.card]
  exact (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_filter_oprfHit_le_one F d u t)) zero_le).trans_eq (by simp)

private theorem runWith_withBadFlag_true_eq_one {Query State α : Type} {spec : Query → Type}
    (step : (q : Query) → State → PMF (spec q × (State × Bool)))
    (P : ProbOracleComp spec α) (s : State) :
    ((ProbOracleComp.runWith (OracleComp.withBadFlag step) P (s, true)).map
      fun (_, (_, bad)) => bad) true = 1 := by
  have hfalse : ((ProbOracleComp.runWith (OracleComp.withBadFlag step) P (s, true)).map
      fun (_, (_, bad)) => bad) false = 0 := by
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    refine ProbOracleComp.toOuterMeasure_runWith_eq_zero_of_invariant
      (OracleComp.withBadFlag step) (fun st => OracleComp.FlagBad st)
      (fun q st hst a st' hm => (OracleComp.isFlagMonotone_withBadFlag step).absorb q st hst _ hm)
      P rfl fun ⟨_, _, b⟩ hb hbad => Bool.false_ne_true (hb.symm.trans hbad)
  have hsum := PMF.tsum_coe ((ProbOracleComp.runWith (OracleComp.withBadFlag step) P
    (s, true)).map fun (_, (_, bad)) => bad)
  rwa [tsum_bool, hfalse, zero_add] at hsum

private theorem unifiedStep_empty_preDeliver_ne_freshH2_indep
    (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ) (κ : ℕ) (d : F.Desc)
    (k : ZMod (F.order d)) {q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)}
    (s : UnifiedState F d) (hq : IsPreServerDeliverQuery q)
    (hne : ¬ ∃ x u, q = .inr (.inr (.inr (.inr (.hashOut x u)))) ∧ s.h2 (x, u) = none) :
    unifiedStep F outBits κ ∅ d k false q s =
      (unifiedStep F outBits κ ∅ d 0 false q s).map fun (r, (s', _)) => (r, (s', false)) := by
  rcases q with ⟨i, x⟩ | (⟨_, _⟩ | (netQ | (⟨_, _⟩ | roQ))) <;>
      simp only [unifiedStep, Finset.notMem_empty, ↓reduceIte, PMF.pure_map]
  · by_cases hi : i = 0
    · subst hi
      cases x <;>
        simp only [↓reduceIte, PMF.pure_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
    · simp only [hi, ↓reduceIte]
      cases x <;> simp only [PMF.pure_map]
      cases s.pending <;>
        simp only [PMF.pure_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
  · cases netQ <;> simp only [PMF.pure_map]
    · cases hq
    · cases s.pending with
      | none => simp only [PMF.pure_map]
      | some _ => split_ifs <;> simp only [PMF.pure_map, PMF.map_comp, Function.comp_def]
  · cases roQ with
    | hashGroup _ _ =>
      simp only [unifiedROStep]
      split_ifs <;> simp only [PMF.map_comp, Function.comp_def]
    | hashOut x u =>
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp fun h => hne ⟨x, u, rfl, h⟩
      simp only [unifiedROStep, hy, PMF.pure_map]

private theorem unifiedStep_empty_freshH2 (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d : F.Desc) (k : ZMod (F.order d)) {x u : List Bool} {s : UnifiedState F d}
    (hs : s.h2 (x, u) = none) :
    unifiedStep F outBits κ ∅ d k false (.inr (.inr (.inr (.inr (.hashOut x u))))) s =
      (stepH1Fn F d x s.h1).bind fun (t, h1') =>
        (dyadicSample outBits κ).eval.map fun y =>
          (.inr (.inr (.inr (.digest y))),
            ({ s with h1 := h1', h2 := Function.update s.h2 (x, u) (some y) },
              decide (u = F.encode d ((k * (t : ZMod (F.order d))) • F.generator d)))) := by
  simp only [unifiedStep, unifiedROStep, hs, Finset.notMem_empty, false_and, not_false_eq_true,
    ↓reduceIte, Bool.false_eq_true, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun p => ?_)
  by_cases heq : u = F.encode d ((k * (p.1 : ZMod (F.order d))) • F.generator d)
  · simp only [heq, beq_self_eq_true, decide_true, ↓reduceIte, PMF.map_comp, Function.comp_def]
  · simp only [heq, beq_false_of_ne heq, decide_false, Bool.false_eq_true, ↓reduceIte,
      PMF.map_comp, Function.comp_def]

private theorem oprfBad_freshH2_step_eq (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d : F.Desc) {α : Type} {x u : List Bool}
    (cont : OPRFExecSpec F (.inr (.inr (.inr (.inr (.hashOut x u))))) →
      ProbOracleComp (OPRFExecSpec F) α)
    (s : UnifiedState F d) (hs : s.h2 (x, u) = none) (k : ZMod (F.order d)) :
    ((ProbOracleComp.runWith (OracleComp.withBadFlag (unifiedStep F outBits κ ∅ d k false))
        (ProbOracleComp.query (spec := OPRFExecSpec F)
          (.inr (.inr (.inr (.inr (.hashOut x u))))) >>= cont)
        (s, false)).map fun (_, (_, bad)) => bad) true =
      ∑' p, stepH1Fn F d x s.h1 p * ∑' y, (dyadicSample outBits κ).eval y *
        if u = F.encode d ((k * (p.1 : ZMod (F.order d))) • F.generator d) then (1 : ℝ≥0∞)
        else ((ProbOracleComp.runWith
          (OracleComp.withBadFlag (unifiedStep F outBits κ ∅ d k false))
          (cont (.inr (.inr (.inr (.digest y)))))
          ({ s with h1 := p.2, h2 := Function.update s.h2 (x, u) (some y) }, false)).map
            fun (_, (_, bad)) => bad) true := by
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, OracleComp.withBadFlag_false,
    unifiedStep_empty_freshH2 F outBits κ d k hs, PMF.map_bind, PMF.bind_bind, PMF.bind_apply]
  refine tsum_congr fun p => congrArg (stepH1Fn F d x s.h1 p * ·) ?_
  rw [PMF.bind_map, PMF.bind_apply]
  refine tsum_congr fun y => congrArg ((dyadicSample outBits κ).eval y * ·) ?_
  split_ifs with heq
  · simp only [heq, decide_true]
    exact runWith_withBadFlag_true_eq_one _ _ _
  · simp only [heq, decide_false, Function.comp_def]

private theorem pmf_tsum_mul_comm_le {α β : Type} (u : PMF α) (μ : PMF β)
    (f : α → β → ℝ≥0∞) {B : ℝ≥0∞} (hf : ∀ b, (∑' a, u a * f a b) ≤ B) :
    (∑' a, u a * ∑' b, μ b * f a b) ≤ B := by
  trans ∑' b, μ b * ∑' a, u a * f a b
  · simp_rw [← ENNReal.tsum_mul_left, mul_left_comm (u _)]
    exact tsum_comm.le
  · exact Probability.PMF.tsum_mul_le_of_forall_le μ hf

private theorem avg_oprfBad_freshH2_step (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d : F.Desc) {α : Type} {x u : List Bool}
    (cont : OPRFExecSpec F (.inr (.inr (.inr (.inr (.hashOut x u))))) →
      ProbOracleComp (OPRFExecSpec F) α)
    {m : ℕ} (s : UnifiedState F d) (hs : s.h2 (x, u) = none)
    (ih : ∀ a s',
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun k =>
        (ProbOracleComp.runWith (OracleComp.withBadFlag (unifiedStep F outBits κ ∅ d k false))
          (cont a) (s', false)).map fun (_, (_, bad)) => bad) true ≤
        (m : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun k =>
      (ProbOracleComp.runWith (OracleComp.withBadFlag (unifiedStep F outBits κ ∅ d k false))
        (ProbOracleComp.query (spec := OPRFExecSpec F)
          (.inr (.inr (.inr (.inr (.hashOut x u))))) >>= cont)
        (s, false)).map fun (_, (_, bad)) => bad) true ≤
      ((m + 1 : ℕ) : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹ := by
  simp only [PMF.bind_apply, oprfBad_freshH2_step_eq F outBits κ d cont s hs]
  refine pmf_tsum_mul_comm_le _ (stepH1Fn F d x s.h1) _ fun p =>
    pmf_tsum_mul_comm_le _ (dyadicSample outBits κ).eval _ fun y => ?_
  have h2 := ih (.inr (.inr (.inr (.digest y))))
    { s with h1 := p.2, h2 := Function.update s.h2 (x, u) (some y) }
  simp only [PMF.bind_apply] at h2
  have hite (P : Prop) [Decidable P] (b : ℝ≥0∞) :
      (if P then (1 : ℝ≥0∞) else b) ≤ (if P then (1 : ℝ≥0∞) else 0) + b := by
    split_ifs <;> simp
  refine (tsum_le_tsum fun k => mul_le_mul_of_nonneg_left (hite _ _) zero_le).trans ?_
  simp only [mul_add, tsum_add]
  refine (add_le_add (tsum_uniform_oprfHit_le F d u p.1) h2).trans_eq ?_
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

private theorem avg_oprfBad_inl_step (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d : F.Desc) {α : Type} (len : ℕ)
    (cont : Fin (len + 1) → ProbOracleComp (OPRFExecSpec F) α)
    {m : ℕ} (s : UnifiedState F d)
    (ih : ∀ x,
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun k =>
        (ProbOracleComp.runWith (OracleComp.withBadFlag (unifiedStep F outBits κ ∅ d k false))
          (cont x) (s, false)).map fun (_, (_, bad)) => bad) true ≤
        (m : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun k =>
      (ProbOracleComp.runWith (OracleComp.withBadFlag (unifiedStep F outBits κ ∅ d k false))
        (OracleComp.query (Sum.inl len) >>= cont) (s, false)).map
          fun (_, (_, bad)) => bad) true ≤
      (m : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹ := by
  have hstep : ∀ k, ((ProbOracleComp.runWith
      (OracleComp.withBadFlag (unifiedStep F outBits κ ∅ d k false))
      (OracleComp.query (Sum.inl len) >>= cont) (s, false)).map
        fun (_, (_, bad)) => bad) true =
      ∑' x, ProbComp.unifOracle len x * ((ProbOracleComp.runWith
        (OracleComp.withBadFlag (unifiedStep F outBits κ ∅ d k false))
        (cont x) (s, false)).map fun (_, (_, bad)) => bad) true := fun k => by
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_eq_run_interpret,
      OracleComp.run_interpret_query, OracleComp.sumHandler_inl, StateT.lift, PMF.map_bind]
    simp [PMF.bind_apply, PMF.bind_bind, PMF.pure_bind]
  simp only [PMF.bind_apply, hstep]
  exact pmf_tsum_mul_comm_le _ (ProbComp.unifOracle len) _ fun x => by
    simpa only [PMF.bind_apply] using ih x

private theorem avg_oprfBad_other_step (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d : F.Desc) {α : Type}
    (q₀ : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
    (cont : OPRFExecSpec F q₀ → ProbOracleComp (OPRFExecSpec F) α)
    {m : ℕ} (s : UnifiedState F d) (hq₀ : IsPreServerDeliverQuery q₀)
    (hne : ¬ ∃ x u, q₀ = .inr (.inr (.inr (.inr (.hashOut x u)))) ∧ s.h2 (x, u) = none)
    (ih : ∀ a s',
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun k =>
        (ProbOracleComp.runWith (OracleComp.withBadFlag (unifiedStep F outBits κ ∅ d k false))
          (cont a) (s', false)).map fun (_, (_, bad)) => bad) true ≤
        (m : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun k =>
      (ProbOracleComp.runWith (OracleComp.withBadFlag (unifiedStep F outBits κ ∅ d k false))
        (ProbOracleComp.query q₀ >>= cont) (s, false)).map
          fun (_, (_, bad)) => bad) true ≤
      ((m + oprfHashOutCost q₀ : ℕ) : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹ := by
  simp only [PMF.bind_apply, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    OracleComp.withBadFlag_false]
  refine le_of_eq_of_le (tsum_congr fun k => congrArg
    ((PMF.uniformOfFintype (ZMod (F.order d))) k * ·) (by
      rw [unifiedStep_empty_preDeliver_ne_freshH2_indep F outBits κ d k s hq₀ hne,
        PMF.map_bind, PMF.bind_map, PMF.bind_apply])) ?_
  refine pmf_tsum_mul_comm_le _ (unifiedStep F outBits κ ∅ d 0 false q₀ s) _ fun r => ?_
  dsimp only [Function.comp_def]
  simpa only [PMF.bind_apply] using (ih r.1 r.2.1).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right _ _)) zero_le)

private theorem avg_oprfBad_preDeliver_le (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (d : F.Desc) {α : Type} {P : ProbOracleComp (OPRFExecSpec F) α}
    {qH2 : ℕ} (hsat : ProbOracleComp.QueriesSatisfy IsPreServerDeliverQuery P)
    (hcost : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) oprfHashOutCost) P qH2)
    (s : UnifiedState F d) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun k =>
      (ProbOracleComp.runWith (OracleComp.withBadFlag (unifiedStep F outBits κ ∅ d k false))
        P (s, false)).map fun (_, (_, bad)) => bad) true ≤
      (qH2 : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹ := by
  induction hcost generalizing s with
  | pure a n =>
    simp [ProbOracleComp.runWith_pure, PMF.pure_map, PMF.bind_const]
  | liftBind q cont m _ ih =>
    rcases q with len | q₀
    · have hsat' := (OracleComp.QueriesSatisfy.liftBind_iff.mp hsat).2
      simpa only [Sum.elim_inl, add_zero] using
        avg_oprfBad_inl_step F outBits κ d len cont s fun x => ih x (hsat' x) s
    · obtain ⟨hq₀, hsat'⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hsat
      by_cases hfresh : ∃ x u, q₀ = .inr (.inr (.inr (.inr (.hashOut x u)))) ∧ s.h2 (x, u) = none
      · rcases hfresh with ⟨x, u, rfl, hnone⟩
        simpa only [Sum.elim_inr, oprfHashOutCost, ProbOracleComp.query] using
          avg_oprfBad_freshH2_step F outBits κ d cont s hnone fun a s' => ih a (hsat' a) s'
      · simpa only [Sum.elim_inr, ProbOracleComp.query] using
          avg_oprfBad_other_step F outBits κ d q₀ cont s hq₀ hfresh fun a s' => ih a (hsat' a) s'

/-- **Concrete pre-response honest-world statistical bound (`C = ∅`, `qH2 / M κ`):** when
`test.corrupted = ∅`, `absorbAdversary ∅ A test.env κ test.aux` never queries `.deliverToServer _`,
makes at most `qH2` backdoor `.hashOut` queries, and `(gen κ).eval` produces groups of order at
least `M κ > 0`, `oprfBadGame` fires with probability at most `(qH2 : ℝ≥0) / (M κ : ℝ≥0)`. -/
theorem oprfBadGame_preDeliver_succWithin (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F)
      AdvQ AdvR)
    {M : ℕ → ℕ} (hM : ∀ κ, 0 < M κ) (hgen : ∀ κ, ∀ d ∈ (gen κ).eval.support, M κ ≤ F.order d) :
    Game.SuccWithin (oprfBadGame F gen outBits A)
      (WithinPreServerDeliver F A fun κ qH2 test =>
        OracleComp.IsCostBounded (Sum.elim (fun _ => 0) oprfHashOutCost)
          (absorbAdversary test.corrupted A test.env κ test.aux) qH2)
      (fun κ qH2 => (qH2 : ℝ≥0) / (M κ : ℝ≥0)) := by
  rintro κ qH2 test ⟨hC, hsat, hcost⟩
  have hbound : oprfBadGame F gen outBits A test κ true ≤
      (((qH2 : ℝ≥0) / (M κ : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (Nat.cast_ne_zero.mpr (hM κ).ne'), ENNReal.coe_natCast,
      ENNReal.coe_natCast, div_eq_mul_inv]
    refine Probability.PMF.bind_apply_le_on_support (gen κ).eval fun d hd => ?_
    rw [hC] at hsat hcost ⊢
    refine (avg_oprfBad_preDeliver_le F outBits κ d hsat hcost {}).trans ?_
    exact mul_le_mul_of_nonneg_left (ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (hgen κ d hd)))
      zero_le
  simpa [Game.succProbability] using ENNReal.toNNReal_mono ENNReal.coe_ne_top hbound

/-- **Concrete pre-response dummy UC security (`H₂`-query budget `qH2 / M κ`, covering `0 ∈ C` and
`C = ∅`):** when either the server is corrupted (`(0 : Fin 2) ∈ test.corrupted`) or `test`
satisfies `WithinPreServerDeliver` with at most `qH2` backdoor `H₂` queries, `oprfReal` emulates
`(foprf, oprfSim)` within error `(qH2 : ℝ≥0) / (M κ : ℝ≥0)`. -/
theorem oprf_preDeliver_dummy_indistinguishableWithin (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ)
    {M : ℕ → ℕ} (hM : ∀ κ, 0 < M κ) (hgen : ∀ κ, ∀ d ∈ (gen κ).eval.support, M κ ≤ F.order d) :
    Game.IndistinguishableWithin
      (ucDummyGame (oprfReal F gen outBits))
      (ucGame (foprf gen outBits).toProtocol (oprfSim F outBits))
      (fun κ qH2 test =>
        (0 : Fin 2) ∈ test.corrupted ∨
          WithinPreServerDeliver F (dummyAdversary 2 _ _)
            (fun κ q test => OracleComp.IsCostBounded (Sum.elim (fun _ => 0) oprfHashOutCost)
              (test.env κ test.aux) q) κ qH2 test)
      (fun κ qH2 => (qH2 : ℝ≥0) / (M κ : ℝ≥0)) := by
  intro κ qH2 test hw
  rcases hw with h0 | hpre
  · exact (oprf_serverCorrupt_dummy_indistinguishableWithin F gen outBits
      (fun _ _ _ => True) κ qH2 test ⟨h0, trivial⟩).trans zero_le
  · refine oprf_dummy_indistinguishableWithin_of_badDummy F gen outBits (Resource := ℕ)
      (Within := fun κ q test => WithinPreServerDeliver F (dummyAdversary 2 _ _)
        (fun κ q' t => OracleComp.IsCostBounded (Sum.elim (fun _ => 0) oprfHashOutCost)
          (t.env κ t.aux) q') κ q test)
      (fun κ' q' test' ⟨_, hw'⟩ => oprfBadGame_preDeliver_succWithin F gen outBits
        (dummyAdversary 2 _ _) hM hgen κ' q' test' (by
          simpa only [WithinPreServerDeliver, absorbAdversary_dummy] using hw')) κ qH2 test hpre

/-- **Concrete pre-response dummy UC security under `ucWithinCalls` (`qZ / M κ`):** restricting
`ucWithinCalls` to `test.corrupted = ∅` and pre-`deliverToServer` environments yields concrete
indistinguishability within `(qZ : ℝ≥0) / (M κ : ℝ≥0)`. -/
theorem oprf_preDeliver_ucWithinCalls_dummy_indistinguishableWithin
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ)
    {M : ℕ → ℕ} (hM : ∀ κ, 0 < M κ) (hgen : ∀ κ, ∀ d ∈ (gen κ).eval.support, M κ ≤ F.order d) :
    Game.IndistinguishableWithin
      (ucDummyGame (oprfReal F gen outBits))
      (ucGame (foprf gen outBits).toProtocol (oprfSim F outBits))
      (WithinPreServerDeliver F (dummyAdversary 2 _ _) ucWithinCalls)
      (fun κ qZ => (qZ : ℝ≥0) / (M κ : ℝ≥0)) := by
  refine (oprf_preDeliver_dummy_indistinguishableWithin F gen outBits hM hgen).of_within
    (fun _ qZ => qZ) fun κ qZ test ⟨hC, hsat, hZ⟩ => Or.inr ⟨hC, hsat, ?_⟩
  refine hZ.of_le fun q => ?_
  rcases q with _ | (⟨_, _⟩ | (⟨_, _⟩ | (_ | (⟨_, _⟩ | roQ)))) <;> try exact Nat.zero_le 1
  cases roQ <;> simp [oprfHashOutCost]

/-! ### Exact `1 / order` sharpness witness on `oprfBadDummyGame` -/

/-- Explicit `2`-query (`1` `.readParams` + `1` backdoor `.hashOut`) honest-world test guessing that
the server key `k` maps `H₁(d, x)` to `F.generator d`. -/
@[expose] def oprfGuessOnceTest (F : DecodablePrimeOrderGroupFamily) (x : List Bool) :
    UCTest 2 OPRFInput (OPRFOutput F.Desc)
      (RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
      (RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F)) :=
  { corrupted := ∅
    env := fun _ _ => do
      let r ← ProbOracleComp.query (spec := OPRFExecSpec F) (.inr (.inr (.inl .readParams)))
      match r with
      | .inr (.inl (.params d)) =>
        let _ ← ProbOracleComp.query (spec := OPRFExecSpec F)
          (.inr (.inr (.inr (.inr (.hashOut x (F.encode d (F.generator d)))))))
        return false
      | _ => return false
    aux := [] }

/-- `oprfGuessOnceTest` satisfies `ucWithinCalls κ 2`. -/
theorem oprfGuessOnceTest_ucWithinCalls (F : DecodablePrimeOrderGroupFamily) (x : List Bool)
    (κ : ℕ) : ucWithinCalls κ 2 (oprfGuessOnceTest F x) := by
  dsimp only [ucWithinCalls, oprfGuessOnceTest]
  exact ((OracleComp.IsCostBounded.query _).bind fun r => by
    rcases r with _ | ((d | _ | _) | _) <;> try exact OracleComp.IsCostBounded.pure false 1
    exact ((OracleComp.IsCostBounded.query _).bind fun _ =>
      OracleComp.IsCostBounded.pure false 0).mono (by omega)).mono (by omega)

/-- `oprfGuessOnceTest` satisfies `WithinPreServerDeliver` and makes at most `1` `H₂` query. -/
theorem oprfGuessOnceTest_withinPreServerDeliver (F : DecodablePrimeOrderGroupFamily)
    (x : List Bool) (κ : ℕ) :
    WithinPreServerDeliver F (dummyAdversary 2 _ _)
      (fun κ q test => OracleComp.IsCostBounded (Sum.elim (fun _ => 0) oprfHashOutCost)
        (test.env κ test.aux) q) κ 1 (oprfGuessOnceTest F x) := by
  dsimp only [WithinPreServerDeliver, oprfGuessOnceTest]
  rw [absorbAdversary_dummy]
  refine ⟨rfl, OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨trivial, fun r => ?_⟩,
    ((OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) oprfHashOutCost) _).bind
      fun r => by
        rcases r with _ | ((d | _ | _) | _) <;> try exact OracleComp.IsCostBounded.pure false 1
        exact ((OracleComp.IsCostBounded.query
            (cost := Sum.elim (fun _ => 0) oprfHashOutCost) _).bind fun _ =>
          OracleComp.IsCostBounded.pure false 0).mono (by simp [oprfHashOutCost])).mono
      (by simp [oprfHashOutCost])⟩
  rcases r with _ | ((d | _ | _) | _) <;> try exact OracleComp.QueriesSatisfy.pure false
  exact OracleComp.QueriesSatisfy.liftBind_iff.mpr
    ⟨trivial, fun _ => OracleComp.QueriesSatisfy.pure false⟩

private theorem oprfBad_guessOnce_run_eq (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (d : F.Desc) (x : List Bool) (k : ZMod (F.order d)) :
    ((ProbOracleComp.runWith (OracleComp.withBadFlag (unifiedStep F outBits κ ∅ d k false))
        ((oprfGuessOnceTest F x).env κ []) ({}, false)).map fun (_, (_, bad)) => bad) true =
      ∑' p, stepH1Fn F d x ({} : UnifiedState F d).h1 p *
        if F.encode d (F.generator d) =
            F.encode d ((k * (p.1 : ZMod (F.order d))) • F.generator d)
        then (1 : ℝ≥0∞) else 0 := by
  dsimp only [oprfGuessOnceTest]
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, OracleComp.withBadFlag_false]
  simp only [unifiedStep, PMF.pure_bind]
  rw [oprfBad_freshH2_step_eq F outBits κ d _ {} rfl k]
  refine tsum_congr fun p => congrArg (_ * ·) ?_
  simp only [ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_apply, Bool.true_eq_false,
    ↓reduceIte, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem oprfBadDummyGame_guessOnce_inner_eq (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (d : F.Desc) (x : List Bool) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun k =>
      (ProbOracleComp.runWith (OracleComp.withBadFlag (unifiedStep F outBits κ ∅ d k false))
        ((oprfGuessOnceTest F x).env κ []) ({}, false)).map
        fun (_, (_, bad)) => bad) true = (F.order d : ℝ≥0∞)⁻¹ := by
  set unif := PMF.uniformOfFintype (ZMod (F.order d))
  simp only [PMF.bind_apply, oprfBad_guessOnce_run_eq F outBits κ d x]
  simp_rw [← ENNReal.tsum_mul_left, mul_left_comm (unif _)]
  rw [tsum_comm]
  simp_rw [ENNReal.tsum_mul_left]
  refine (tsum_congr fun p => congrArg (_ * ·) (show _ = (F.order d : ℝ≥0∞)⁻¹ from ?_)).trans
    (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
  have huniq (k : ZMod (F.order d)) :
      (F.encode d (F.generator d) = F.encode d ((k * (p.1 : ZMod (F.order d))) • F.generator d)) ↔
        k = ((p.1⁻¹ : (ZMod (F.order d))ˣ) : ZMod (F.order d)) :=
    ⟨fun heq => p.1.isUnit.mul_left_inj.mp (by
        have hk := F.smul_generator_injective d
          ((one_smul (ZMod (F.order d)) _).trans (F.encode_injective d heq))
        rw [← hk, ← Units.val_mul, inv_mul_cancel, Units.val_one]),
     fun hk => by rw [hk, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]⟩
  simp_rw [huniq]
  rw [tsum_eq_single ((p.1⁻¹ : (ZMod (F.order d))ˣ) : ZMod (F.order d))
    (fun _ hk => by simp only [hk, ↓reduceIte, mul_zero])]
  simp only [↓reduceIte, mul_one, unif, PMF.uniformOfFintype_apply, ZMod.card]

/-- **Lower bound at `qH2 = 1`:** whenever every group on `(gen κ).eval.support` has order at most
`M`, `oprfGuessOnceTest` achieves `oprfBadDummyGame` success probability at least `(M : ℝ≥0)⁻¹`. -/
theorem succProbability_oprfBadDummyGame_guessOnce_ge (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (x : List Bool) {κ M : ℕ}
    (hgen : ∀ d ∈ (gen κ).eval.support, F.order d ≤ M) :
    (M : ℝ≥0)⁻¹ ≤
      Game.succProbability (oprfBadDummyGame F gen outBits (oprfGuessOnceTest F x) κ) := by
  by_cases hM0 : M = 0
  · simp [hM0]
  · refine ENNReal.le_toNNReal_of_coe_le ?_ (PMF.apply_ne_top _ _)
    rw [ENNReal.coe_inv (Nat.cast_ne_zero.mpr hM0), ENNReal.coe_natCast, oprfBadDummyGame_eq]
    exact Probability.PMF.le_bind_apply_on_support (gen κ).eval fun d hd =>
      (ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (hgen d hd))).trans_eq
        (oprfBadDummyGame_guessOnce_inner_eq F outBits κ d x).symm

/-- **Exact `1 / M` equality at `qH2 = 1`:** whenever every group on `(gen κ).eval.support` has
exact order `M`, `oprfGuessOnceTest` achieves `oprfBadDummyGame` success probability `(M : ℝ≥0)⁻¹`,
matching `oprfBadGame_preDeliver_succWithin` at `qH2 = 1` with equality. -/
theorem succProbability_oprfBadDummyGame_guessOnce_eq (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (x : List Bool) {κ M : ℕ}
    (hgen : ∀ d ∈ (gen κ).eval.support, F.order d = M) :
    Game.succProbability (oprfBadDummyGame F gen outBits (oprfGuessOnceTest F x) κ) =
      (M : ℝ≥0)⁻¹ := by
  have heq : oprfBadDummyGame F gen outBits (oprfGuessOnceTest F x) κ true = (M : ℝ≥0∞)⁻¹ := by
    rw [oprfBadDummyGame_eq, show (oprfGuessOnceTest F x).corrupted = ∅ from rfl,
      show (oprfGuessOnceTest F x).aux = [] from rfl]
    exact le_antisymm
      (Probability.PMF.bind_apply_le_on_support (gen κ).eval fun d hd =>
        (oprfBadDummyGame_guessOnce_inner_eq F outBits κ d x).trans_le (by rw [hgen d hd]))
      (Probability.PMF.le_bind_apply_on_support (gen κ).eval fun d hd =>
        (by rw [hgen d hd] : (M : ℝ≥0∞)⁻¹ ≤ (F.order d : ℝ≥0∞)⁻¹).trans_eq
          (oprfBadDummyGame_guessOnce_inner_eq F outBits κ d x).symm)
  rw [Game.succProbability, heq, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

end Cslib.Crypto.Protocols.UC.OPRF
