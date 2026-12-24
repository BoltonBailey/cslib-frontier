/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.GMW.ProbDDH
public import CslibFrontier.Crypto.Protocols.OPRF.FIPR.Protocol

import CslibFrontier.Tactic.Negligible

/-!
# Plain-Model DDH-OT Reduction Steps for the FIPR (2005) OPRF

Composes the exact-uniform-blinding group-OT-hybrid OPRF protocol `fiprOPRFGroupOTProtocol`
(`CslibFrontier.Crypto.Protocols.OPRF.FIPR.Protocol`, motivated by
[FreedmanIshaiPinkasReingold2005]) with the Naor–Pinkas DDH oblivious transfer protocols
(`ddhOTProtocol` and `PrimeOrderGroupFamily.ddhOTProbProtocol`, motivated by [NaorPinkas2001] and
reusing `CslibFrontier.Crypto.Protocols.MPC.GMW.FixedDDH` and
`CslibFrontier.Crypto.Protocols.MPC.GMW.ProbDDH`) in the plain model (`noOracleWorld`):

1. **Reflexive-oracle schedule properties**: proves `AllReflOracleRounds` for
   `fiprBatchOTSchedule` and `fiprOPRFGroupOTSchedule`.
2. **Fixed-group plain-model DDH-OT composition** (`fiprOPRFDDHOTProtocol`, `fiprOPRFDDHOTSim`):
   proves exact zero advantage for `I ≠ {1}` without requiring `g` to generate `G`
   (`semiHonestAdvantage_fiprOPRFDDHOT_eq_zero_of_ne_receiver`) and exact uniform-hop hybrid
   equality `semiHonestAdvantage = (L * B) * ddhAdvantage`
   (`semiHonestAdvantage_fiprOPRFDDHOT_eq_mul_ddhAdvantage`) via `fixedDDHOTHybridDistinguisher`.
3. **Composition with fair-coin `PrimeOrderGroupFamily.ddhOTProbProtocol`**
   (`fiprOPRFDDHOTProbProtocol`, `fiprOPRFDDHOTProbSim`): applies
   `advantage_bind_compose_ddhOTProb_refl_le` (`CslibFrontier.Crypto.Protocols.MPC.GMW.ProbDDH`)
   to obtain concrete four-coalition setup-averaged bounds (`advantage_fiprOPRFDDHOTProb_le`,
   `advantage_fiprOPRFDDHOTProb_eq_zero_of_ne`, `advantage_fiprOPRFDDHOTProb_sender_le`) and
   unconditional statistical negligibility for all non-receiver coalitions `I ≠ {1}` under
   polynomially bounded schedules (`negligible_advantage_fiprOPRFDDHOTProb_of_ne_receiver`).

## Scope and modeling boundaries

* **Exact-uniform-blinding OPRF composed with fair-coin DDH-OT.** In `fiprOPRFDDHOTProbProtocol`,
  only the inner OT sub-protocol `F.ddhOTProbProtocol` uses fair-coin bit-string randomness; the
  outer `fiprOPRFBatchProtocol` still draws exact uniform non-dyadic `(ZMod (F.order d))ˣ`
  blinding coins via `ProbComp.uniform`.
* **Concrete reductions vs. receiver-side asymptotic DDH security.** All concrete bounds here hold
  unconditionally for arbitrary unbounded distinguishers `D` with unrestricted `ProbComp`
  simulators and no `IsPPTOn` efficiency certificate for `ddhOTProbRoundEnvProg` (tracked under
  #5293; no asymptotic `F.DDH` theorem is claimed for `I = {1}`). The only asymptotic `Negligible`
  theorem here is the unconditional statistical non-receiver bound
  `negligible_advantage_fiprOPRFDDHOTProb_of_ne_receiver` (`I ≠ {1}`), which needs no DDH
  assumption or PPT certificate.

## Main definitions

* `Cslib.Crypto.Protocols.OPRF.FIPR.fiprOPRFDDHOTProtocol`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.fiprOPRFDDHOTSim`: fixed-group plain-model composition of
  `fiprOPRFGroupOTProtocol` with `ddhOTProtocol` and its all-coalition simulator.
* `Cslib.Crypto.Protocols.OPRF.FIPR.fiprOPRFDDHOTProbProtocol`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.fiprOPRFDDHOTProbSim`: `PrimeOrderGroupFamily` plain-model
  composition of exact-uniform-blinding `fiprOPRFGroupOTProtocol` with fair-coin
  `PrimeOrderGroupFamily.ddhOTProbProtocol` and its all-coalition simulator.

## Main results

* `Cslib.Crypto.Protocols.OPRF.FIPR.allReflOracleRounds_fiprBatchOTSchedule`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.allReflOracleRounds_fiprOPRFGroupOTSchedule`: reflexive-oracle
  properties of the FIPR OPRF schedules.
* `Cslib.Crypto.Protocols.OPRF.FIPR.semiHonestAdvantage_fiprOPRFDDHOT_eq_zero_of_ne_receiver`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.semiHonestAdvantage_fiprOPRFDDHOT_eq_mul_ddhAdvantage`: exact
  zero non-receiver-coalition (`I ≠ {1}`) advantage (with no generator-surjectivity assumption) and
  exact `(L * B) * ddhAdvantage` hybrid equality in the fixed-group plain model.
* `Cslib.Crypto.Protocols.OPRF.FIPR.advantage_fiprOPRFDDHOTProb_le`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.advantage_fiprOPRFDDHOTProb_eq_zero_of_ne`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.advantage_fiprOPRFDDHOTProb_sender_le`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.negligible_advantage_fiprOPRFDDHOTProb_of_ne_receiver`:
  setup-averaged concrete four-coalition reduction bounds, corrupt-sender (`I = {0}`, receiver
  privacy) statistical bound, and unconditional statistical negligibility for non-receiver
  coalitions `I ≠ {1}`.

## References

* [M. J. Freedman, Y. Ishai, B. Pinkas, and O. Reingold, *Keyword Search and Oblivious
  Pseudorandom Functions*][FreedmanIshaiPinkasReingold2005], TCC 2005, LNCS 3378, Springer, 2005,
  pp. 303–324.
* [M. Naor and B. Pinkas, *Efficient Oblivious Transfer Protocols*][NaorPinkas2001], SODA 2001,
  SIAM, 2001, pp. 448–457.
-/

public section

namespace Cslib.Crypto.Protocols.OPRF.FIPR

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.Composition
open Cslib.Probability
open scoped NNReal

/-! ### Reflexive-oracle tracking for FIPR OPRF schedules -/

/-- `AllReflOracleRounds` holds for `fiprBatchOTSchedule G q L`. -/
theorem allReflOracleRounds_fiprBatchOTSchedule (G : Type) (q L : ℕ) :
    AllReflOracleRounds (fiprBatchOTSchedule G q L) := by
  intro r hr op parties heq s
  rcases List.mem_cons.mp hr with rfl | hr'
  · cases heq
    rfl
  · rcases List.mem_cons.mp hr' with rfl | hr''
    · cases heq
    · cases hr''

/-- `AllReflOracleRounds` holds for `fiprOPRFGroupOTSchedule G q L B`. -/
theorem allReflOracleRounds_fiprOPRFGroupOTSchedule (G : Type) (q L B : ℕ) :
    AllReflOracleRounds (fiprOPRFGroupOTSchedule G q L B) :=
  allReflOracleRounds_compose
    (allReflOracleRounds_compose (allReflOracleRounds_fiprBatchOTSchedule G q L)
      (fun _ => allReflOracleRounds_replicate_refl (spec := otSpec (ZMod q)ˣ) L ()
        (Function.Embedding.refl (Fin 2)) (fun _ => rfl)))
    (fun _ => allReflOracleRounds_replicate_refl (spec := otSpec G) B ()
      (Function.Embedding.refl (Fin 2)) (fun _ => rfl))

/-! ### Fixed-group plain-model DDH-OT composition -/

section FixedDDHOPRF

variable {G : Type} [AddCommGroup G] [DecidableEq G] (g : G) (q L B : ℕ)
  [NeZero q] [Module (ZMod q) G]

/-- Fixed-group plain-model composition of `fiprOPRFGroupOTProtocol g q L B` with
Naor–Pinkas `ddhOTProtocol g q`. -/
@[expose] noncomputable def fiprOPRFDDHOTProtocol :=
  (fiprOPRFGroupOTProtocol g q L B).compose (fun _ => ddhOTProtocol g q)

/-- Composed all-coalition simulator for `fiprOPRFDDHOTProtocol`. -/
noncomputable def fiprOPRFDDHOTSim (I : Finset (Fin 2)) :=
  composeSim (fiprOPRFGroupOTProtocol g q L B) (fiprOPRFGroupOTSim g q L B I)
    (fun _ => ddhOTSimAll g q)

/-- Exact zero-error plain-model privacy of `fiprOPRFDDHOTProtocol` for every non-receiver
coalition `I ≠ {1}` (no assumption that `g` generates `G`). -/
theorem semiHonestAdvantage_fiprOPRFDDHOT_eq_zero_of_ne_receiver
    (hg : g ≠ 0) (hq : q ≤ 2 ^ B) {I : Finset (Fin 2)} (hI : I ≠ {1})
    (x : (i : Fin 2) → (oprfSpec (NRUnitKey q L) (BitString L) G).Query () i) :
    ∀ D, semiHonestAdvantage (fiprOPRFDDHOTProtocol g q L B) noOracleWorld
      (oprfFunctionality (nrUnitEval g)) I (fiprOPRFDDHOTSim g q L B I) x D = 0 := by
  intro D
  have hno : receiverOracleRounds I (fiprOPRFGroupOTSchedule G q L B) = ∅ := by
    rw [receiverOracleRounds_of_allReflOracleRounds
      (allReflOracleRounds_fiprOPRFGroupOTSchedule G q L B) I, ite_eq_right hI]
  exact semiHonestAdvantage_compose_ddhOT_eq_zero_of_receiverRounds_empty g q
    (fiprOPRFGroupOTProtocol g q L B) (oprfFunctionality (nrUnitEval g))
    (fiprOPRFGroupOTSim g q L B) I x (perfectSemiHonestPrivate_fiprOPRFGroupOT hg hq I x) hno D

/-- Exact fixed-group plain-model DDH-OT uniform-hop hybrid reduction step
(`= (L * B) * ddhAdvantage` via `fixedDDHOTHybridDistinguisher`, concrete per-instance bound with
unrestricted `ProbComp` simulator and no efficiency certificate; tracked under #5293). -/
theorem semiHonestAdvantage_fiprOPRFDDHOT_eq_mul_ddhAdvantage
    (hg : g ≠ 0) (hq : q ≤ 2 ^ B) (hgen : ∀ y : G, ∃ k : ZMod q, k • g = y) (I : Finset (Fin 2))
    (x : (i : Fin 2) → (oprfSpec (NRUnitKey q L) (BitString L) G).Query () i) :
    ∀ D, semiHonestAdvantage (fiprOPRFDDHOTProtocol g q L B) noOracleWorld
        (oprfFunctionality (nrUnitEval g)) I (fiprOPRFDDHOTSim g q L B I) x D =
      ((L * B : ℕ) : ℝ≥0) * ddhAdvantage q g
        (fixedDDHOTHybridDistinguisher g q (fiprOPRFGroupOTProtocol g q L B) I x D) := by
  intro D
  unfold fiprOPRFDDHOTProtocol fiprOPRFDDHOTSim
  rw [semiHonestAdvantage_compose_ddhOT_eq_mul_ddhAdvantage (g := g) (q := q) hgen
    (fiprOPRFGroupOTProtocol g q L B) (oprfFunctionality (nrUnitEval g)) I
    (fiprOPRFGroupOTSim g q L B I) x (perfectSemiHonestPrivate_fiprOPRFGroupOT hg hq I x) D]
  exact congrArg (fun n : ℕ => (n : ℝ≥0) * _) (oracleRounds_fiprOPRFGroupOTSchedule G q L B)

end FixedDDHOPRF

/-! ### Exact-uniform-blinding FIPR OPRF composed with fair-coin `F.ddhOTProbProtocol` -/

section ProbDDHOPRF

variable (F : PrimeOrderGroupFamily)

/-- Plain-model composition of exact-uniform-blinding `fiprOPRFGroupOTProtocol` with the fair-coin
`PrimeOrderGroupFamily` DDH-OT `F.ddhOTProbProtocol`. -/
@[expose] noncomputable def fiprOPRFDDHOTProbProtocol (nSec : ℕ) (d : F.Desc) (L B : ℕ) :=
  (fiprOPRFGroupOTProtocol (F.generator d) (F.order d) L B).compose
    (fun _ => F.ddhOTProbProtocol nSec d)

/-- Composed all-coalition simulator for `fiprOPRFDDHOTProbProtocol`. -/
noncomputable def fiprOPRFDDHOTProbSim (nSec : ℕ) (d : F.Desc) (L B : ℕ)
    (I : Finset (Fin 2)) :=
  composeSim (fiprOPRFGroupOTProtocol (F.generator d) (F.order d) L B)
    (fiprOPRFGroupOTSim (F.generator d) (F.order d) L B I) (fun _ => F.ddhOTProbSimAll nSec d)

/-- Concrete setup-averaged four-coalition reduction bound for `fiprOPRFDDHOTProbProtocol`
(`noOracleWorld`, unrestricted `ProbComp` simulator `fiprOPRFDDHOTProbSim`, no `IsPPTOn` claim;
step tracked under #5293). -/
theorem advantage_fiprOPRFDDHOTProb_le (setup : ℕ → PMF F.Desc) (nSec L B : ℕ)
    (hB : ∀ d ∈ (setup nSec).support, F.order d ≤ 2 ^ B) (I : Finset (Fin 2))
    (x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) →
      (oprfSpec (NRUnitKey (F.order d) L) (BitString L) (F.Carrier d)).Query () i) :
    ∀ D, setupSemiHonestAdvantage (setup nSec) (fun d => fiprOPRFDDHOTProbProtocol F nSec d L B)
        (fun _ => noOracleWorld) (fun d => oprfFunctionality (nrUnitEval (F.generator d))) I
        (fun d => fiprOPRFDDHOTProbSim F nSec d L B I) (x nSec) (D nSec) ≤
      if I = {1} then
        (∑ j ∈ Finset.range (L * B),
          Game.advantage
            (F.ddhRealGame setup
              (F.roundEnvToDDHDistinguisher
                (ddhOTProbRoundEnvProg F
                  (fun d => fiprOPRFGroupOTProtocol (F.generator d) (F.order d) L B) I x D j)) nSec)
            (F.ddhRandomGame setup
              (F.roundEnvToDDHDistinguisher
                (ddhOTProbRoundEnvProg F
                  (fun d => fiprOPRFGroupOTProtocol (F.generator d) (F.order d) L B) I x D j))
              nSec)) +
          ((L * B : ℕ) : ℝ≥0) * (14 / 2 ^ nSec)
      else if I = {0} then ((L * B : ℕ) : ℝ≥0) * (2 / 2 ^ nSec) else 0 :=
  fun D => advantage_bind_compose_ddhOTProb_refl_le F setup nSec (L * B)
    (fun d => fiprOPRFGroupOTProtocol (F.generator d) (F.order d) L B)
    (fun d => oprfFunctionality (nrUnitEval (F.generator d))) I
    (fun d => fiprOPRFGroupOTSim (F.generator d) (F.order d) L B I) x
    (fun d hd =>
      perfectSemiHonestPrivate_fiprOPRFGroupOT (F.generator_ne_zero d) (hB d hd) I (x nSec d))
    (fun d => le_of_eq (oracleRounds_fiprOPRFGroupOTSchedule (F.Carrier d) (F.order d) L B))
    (fun d => allReflOracleRounds_fiprOPRFGroupOTSchedule (F.Carrier d) (F.order d) L B) D

/-- Exact `= 0` setup-averaged advantage of `fiprOPRFDDHOTProbProtocol` for
`I ∈ {∅, Finset.univ}`. -/
theorem advantage_fiprOPRFDDHOTProb_eq_zero_of_ne (setup : ℕ → PMF F.Desc) (nSec L B : ℕ)
    (hB : ∀ d ∈ (setup nSec).support, F.order d ≤ 2 ^ B) {I : Finset (Fin 2)}
    (h1 : I ≠ {1}) (h0 : I ≠ {0})
    (x : (d : F.Desc) → (i : Fin 2) →
      (oprfSpec (NRUnitKey (F.order d) L) (BitString L) (F.Carrier d)).Query () i) :
    ∀ D, setupSemiHonestAdvantage (setup nSec) (fun d => fiprOPRFDDHOTProbProtocol F nSec d L B)
      (fun _ => noOracleWorld) (fun d => oprfFunctionality (nrUnitEval (F.generator d))) I
      (fun d => fiprOPRFDDHOTProbSim F nSec d L B I) x D = 0 := by
  intro D
  have hle := advantage_fiprOPRFDDHOTProb_le F setup nSec L B hB I (fun _ => x) (fun _ => D)
  rw [ite_eq_right h1, ite_eq_right h0] at hle
  exact le_antisymm hle zero_le

/-- Unconditional statistical security against a corrupt sender (`I = {0}`, i.e., receiver
privacy) of `fiprOPRFDDHOTProbProtocol`. -/
theorem advantage_fiprOPRFDDHOTProb_sender_le (setup : ℕ → PMF F.Desc) (nSec L B : ℕ)
    (hB : ∀ d ∈ (setup nSec).support, F.order d ≤ 2 ^ B)
    (x : (d : F.Desc) → (i : Fin 2) →
      (oprfSpec (NRUnitKey (F.order d) L) (BitString L) (F.Carrier d)).Query () i) :
    ∀ D, setupSemiHonestAdvantage (setup nSec) (fun d => fiprOPRFDDHOTProbProtocol F nSec d L B)
        (fun _ => noOracleWorld) (fun d => oprfFunctionality (nrUnitEval (F.generator d))) {0}
        (fun d => fiprOPRFDDHOTProbSim F nSec d L B {0}) x D ≤
      ((L * B : ℕ) : ℝ≥0) * (2 / 2 ^ nSec) := by
  intro D
  have hle := advantage_fiprOPRFDDHOTProb_le F setup nSec L B hB {0} (fun _ => x) (fun _ => D)
  rw [ite_eq_right (by decide : ({0} : Finset (Fin 2)) ≠ {1}), ite_eq_left rfl] at hle
  exact hle

/-- Unconditional statistical asymptotic security of `fiprOPRFDDHOTProbProtocol` for every
non-receiver coalition `I ≠ {1}` and polynomially bounded schedules `L B : ℕ → ℕ` with
`F.order d ≤ 2 ^ B nSec` on `(setup nSec).support` (no DDH assumption, unbounded distinguishers,
unrestricted `ProbComp` simulator). -/
theorem negligible_advantage_fiprOPRFDDHOTProb_of_ne_receiver (setup : ℕ → PMF F.Desc)
    (L B : ℕ → ℕ) (hL : PolynomiallyBounded L) (hB_poly : PolynomiallyBounded B)
    (hB : ∀ nSec, ∀ d ∈ (setup nSec).support, F.order d ≤ 2 ^ B nSec) {I : Finset (Fin 2)}
    (hI : I ≠ {1})
    (x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) →
      (oprfSpec (NRUnitKey (F.order d) (L n)) (BitString (L n)) (F.Carrier d)).Query () i) :
    ∀ D : (n : ℕ) → _, Negligible fun nSec =>
      setupSemiHonestAdvantage (setup nSec)
        (fun d => fiprOPRFDDHOTProbProtocol F nSec d (L nSec) (B nSec))
        (fun _ => noOracleWorld) (fun d => oprfFunctionality (nrUnitEval (F.generator d))) I
        (fun d => fiprOPRFDDHOTProbSim F nSec d (L nSec) (B nSec) I) (x nSec) (D nSec) := by
  intro D
  have hle : ∀ nSec, setupSemiHonestAdvantage (setup nSec)
        (fun d => fiprOPRFDDHOTProbProtocol F nSec d (L nSec) (B nSec))
        (fun _ => noOracleWorld) (fun d => oprfFunctionality (nrUnitEval (F.generator d))) I
        (fun d => fiprOPRFDDHOTProbSim F nSec d (L nSec) (B nSec) I) (x nSec) (D nSec) ≤
      (((L nSec * B nSec * 2 : ℕ) : ℝ≥0)) / 2 ^ nSec := fun nSec => by
    by_cases h0 : I = {0}
    · subst h0
      exact (advantage_fiprOPRFDDHOTProb_sender_le F setup nSec (L nSec) (B nSec) (hB nSec)
        (x nSec) (D nSec)).trans_eq (by push_cast; ring)
    · rw [advantage_fiprOPRFDDHOTProb_eq_zero_of_ne F setup nSec (L nSec) (B nSec) (hB nSec)
        hI h0 (x nSec) (D nSec)]
      exact zero_le
  negligible using hle

end ProbDDHOPRF

end Cslib.Crypto.Protocols.OPRF.FIPR
