/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.Constructions.GMW2PC.ActiveSeparation
public import CslibFrontier.Crypto.Protocols.UC.Constructions.GMW2PC.PassiveDefs
public import CslibFrontier.Crypto.Protocols.UC.Constructions.GMW2PC.WireInv
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Crypto.Protocols.UC.Constructions.GMW2PC.PassiveSimulation

/-!
# Concrete Security, Correctness, and Separation for Two-Party GMW in the `fot`-Hybrid Model

This module proves finite-parameter concrete security (`Game.IndistinguishableWithin` under
`ucWithinCalls`), full-circuit additive reconstruction correctness (re-exported from `WireInv`),
active-OT separation (`ActiveSeparation`), and all-corruption passive-OT realization
(`PassiveDefs`) for `CslibFrontier.Crypto.Protocols.UC.Constructions.GMW2PC`.

All results are **original library infrastructure** (no cited theorem endpoints) in the
**statistical, unbounded-local-computation, call-bounded, fixed-`2`-party, static-corruption,
pull-only UC port model** (`#6043`, `#11047`, `#4088`), where both `ucWithinCalls`
(`OracleComp.IsQueryBounded`) and `Machine.IsBounded` charge `1` per external oracle query and
private random sample.

## Model boundary

* **Semi-honest / passive-OT protocol (`gmwPassiveProtocol`):** `gmwHybrid C_circ` keeps corrupted
  parties' input sharing, local gate evaluation, and output reconstruction honest, and
  `gmwPassiveProtocol C_circ` hardcodes `sessionRouter ∅` for the `2 * C_circ.size` underlying
  `fot Bool` instances. This prevents active OT sender-table injection or party-`1` OT receiver
  drops while keeping corrupted-party `readView` inspection intact under `corruptRouter C`,
  modeling semi-honest / passive corruption with scheduling and abort in the `fot`-hybrid model
  (not active GMW with passive OT).
* **Non-composability of hardcoded `sessionRouter ∅`:** because `sessionRouter ∅` and
  `(fot Bool).toProtocol κ ∅` are hardcoded in `gmwPassiveProtocol`, `gmwPassiveProtocol` cannot
  plug into `UC.Realizes.composeMulti` to instantiate `fot Bool` for `C ≠ ∅`.
* **Honest-only `gmwFotProtocol` realization vs. active separation:**
  `gmwFotProtocol_honest_indistinguishableWithin` restricts testers with `test.corrupted = ∅`
  (strictly honest execution, where `gmwPassiveProtocol C_circ κ ∅ = gmwFotProtocol C_circ κ ∅`),
  paired with `not_indistinguishableWithin_gmwFot_andCircuit` and
  `not_emulatesDummyWithin_gmwFot_andCircuit` showing `13`-call distinguishing advantage `1` at
  `C = {0}` against `gmwFotProtocol andCircuit`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.GMW2PC.GMWState.WireInv`: inductive additive wire-sharing invariant
  up to `ctrl.gateDone ≤ C_circ.size` (from `WireInv`).
* `Cslib.Crypto.Protocols.UC.GMW2PC.gmwPassiveProtocol`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.GMWPassiveSimState`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.gmwPassiveSim`: passive-OT hybrid protocol and explicit
  `2`-call-per-activation simulator realizing `fsfe` (from `PassiveDefs`).

## Main results

* `Cslib.Crypto.Protocols.UC.GMW2PC.maliciousAndEnv_withinCalls`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.not_indistinguishableWithin_gmwFot_andCircuit`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.not_emulatesDummyWithin_gmwFot_andCircuit`: concrete `13`-call
  `Game.IndistinguishableWithin` and `EmulatesDummyWithin` active-OT separation at `C = {0}`
  against every simulator `S`.
* `Cslib.Crypto.Protocols.UC.GMW2PC.wireInv_stepLocalGate`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.wireInv_stepFinishMulGate`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.gmwState_reconstructOutput_eq`: full-circuit additive wire
  reconstruction correctness for arbitrary De Morgan circuits `C_circ` (from `WireInv`).
* `Cslib.Crypto.Protocols.UC.GMW2PC.exec_gmwFotProtocol_empty_eq`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.gmwFotProtocol_honest_indistinguishableWithin`: exact `0`-error
  concrete UC realization of `fsfe` by `gmwFotProtocol C_circ` under `test.corrupted = ∅`.
* `Cslib.Crypto.Protocols.UC.GMW2PC.exec_gmwPassiveProtocol_eq`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.gmwPassiveProtocol_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.gmwPassiveProtocol_emulatesDummyWithin`,
  `Cslib.Crypto.Protocols.UC.GMW2PC.gmwPassiveProtocol_realizes`: exact `0`-error concrete and
  asymptotic realization of `fsfe` by `gmwPassiveProtocol C_circ` for all `C : Finset (Fin 2)`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.GMW2PC

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open Cslib.Crypto.Protocols.MPC (circuitFunctionality)
open scoped NNReal

/-! ### Active-OT concrete separation (`C = {0}`, `andCircuit`) -/

/-- `maliciousAndEnv` at `C = {0}` satisfies `ucWithinCalls κ q` for every call budget
`q ≥ 13`. -/
theorem maliciousAndEnv_withinCalls (κ q : ℕ) (hq : 13 ≤ q) (aux : List Bool) :
    ucWithinCalls κ q ⟨{0}, maliciousAndEnv, aux⟩ := by
  have hb : OracleComp.IsQueryBounded (maliciousAndEnv κ aux) 13 := by
    simpa only [Polynomial.eval_C] using maliciousAndEnv_polyBounded κ aux
  exact hb.mono hq

/-- **Concrete active-OT separation (`Game.IndistinguishableWithin`):** for any simulator `S`,
`gmwFotProtocol andCircuit` cannot be `ε`-indistinguishable from
`(fsfe (circuitFunctionality 2 1 1 andCircuit)).toProtocol` under `ucWithinCalls` whenever some
`(κ, q)` satisfies `13 ≤ q` and `ε κ q < 1`. -/
theorem not_indistinguishableWithin_gmwFot_andCircuit
    (S : ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (SFEBackdoor 2) (SFEBackdoorReply 2) ActiveNetQ ActiveNetR)
    {ε : ℕ → ℕ → ℝ≥0} (hε : ∃ κ q, 13 ≤ q ∧ ε κ q < 1) :
    ¬ Game.IndistinguishableWithin (ucDummyGame (gmwFotProtocol andCircuit))
      (ucGame (fsfe (circuitFunctionality 2 1 1 andCircuit)).toProtocol S) ucWithinCalls ε := by
  intro hInd
  obtain ⟨κ, q, hq, hlt⟩ := hε
  refine Game.IndistinguishableWithin.not_of_lt κ q ⟨{0}, maliciousAndEnv, []⟩
    (maliciousAndEnv_withinCalls κ q hq []) ?_ hInd
  dsimp only [ucDummyGame, ucGame]
  change ε κ q < UC.advantage (gmwFotProtocol andCircuit)
    (fsfe (circuitFunctionality 2 1 1 andCircuit)).toProtocol
    (dummyAdversary 2 _ _) S {0} maliciousAndEnv κ []
  rwa [advantage_gmwFot_andCircuit_eq_one S κ []]

/-- **Concrete `EmulatesDummyWithin` refutation:** no polynomial simulator budget `pD` achieves
`EmulatesDummyWithin (gmwFotProtocol andCircuit) (fsfe ...).toProtocol pD ε` when
`ε (Polynomial.C 13) κ < 1` at some `κ`. -/
theorem not_emulatesDummyWithin_gmwFot_andCircuit {pD : Polynomial ℕ}
    {ε : Polynomial ℕ → ℕ → ℝ≥0} (hε : ∃ κ, ε (Polynomial.C 13) κ < 1) :
    ¬ EmulatesDummyWithin (gmwFotProtocol andCircuit)
      (fsfe (circuitFunctionality 2 1 1 andCircuit)).toProtocol pD ε := by
  rintro ⟨S, _, hS⟩
  obtain ⟨κ, hlt⟩ := hε
  have hadv := hS {0} maliciousAndEnv (Polynomial.C 13) maliciousAndEnv_polyBounded κ []
  rw [advantage_gmwFot_andCircuit_eq_one S κ []] at hadv
  exact not_le_of_gt hlt hadv

/-! ### All-corruption `0`-error passive-OT UC realization of `gmwPassiveProtocol` -/

/-- For every static corruption set `C : Finset (Fin 2)`, dummy-adversary execution of
`gmwPassiveProtocol C_circ` has the exact same output distribution as ideal `fsfe` composed with
`gmwPassiveSim C_circ`. Note that `gmwHybrid` keeps corrupted parties' input sharing, local gates,
and output reconstruction honest and hardcodes `sessionRouter ∅` / `(fot Bool).toProtocol κ ∅`,
so `gmwPassiveProtocol` cannot plug into `UC.Realizes.composeMulti` for `C ≠ ∅`. -/
theorem exec_gmwPassiveProtocol_eq {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) (C : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (GMWPassiveNetQ n C_circ.size) (GMWPassiveNetR n k C_circ.size))
    (κ : ℕ) (z : List Bool) :
    (exec (gmwPassiveProtocol C_circ) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
        (gmwPassiveSim C_circ) C Z κ z).eval := by
  rw [exec_dummyAdversary]
  let s0 : (corruptRouter C (gmwPassiveProtocol C_circ κ C)).State := ({}, fun _ => {})
  have hinit : (corruptRouter C (gmwPassiveProtocol C_circ κ C)).init.eval = PMF.pure s0 := by
    dsimp only [Machine.init, gmwPassiveProtocol, Machine.comp, multiHybridWrap,
      pkgMultiHybridWrap, gmwHybrid, sessionRouter, hetSessionRouter, SSP.parFinDep,
      corruptRouter, IdealFunctionality.toProtocol, fot]
    simp only [ProbComp.eval_bind, ProbComp.eval_pi_pure, ProbComp.eval_pure, PMF.pure_bind]
    rfl
  refine (Machine.eval_run_eq_of_kernel
    (execMachine (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
      (gmwPassiveSim C_circ) κ C)
    (corruptRouter C (gmwPassiveProtocol C_circ κ C))
    (GMWRealInv C_circ) (fun s => PMF.pure (passiveIdealOfReal C_circ C s))
    (passive_step C_circ κ C) (passive_keep C_circ κ C) ?_ ?_ (Z κ z)).symm
  · rw [hinit, PMF.pure_bind]
    refine Eq.trans ?_ (congrArg PMF.pure (passiveIdealOfReal_init C_circ C).symm)
    dsimp only [execMachine, Machine.init, liftAdversary, Machine.liftRight, fsfe,
      IdealFunctionality.toProtocol, gmwPassiveSim, Machine.comp, corruptRouter]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  · intro s hs
    have hs' : s = s0 := (PMF.mem_support_pure_iff _ _).mp (hinit ▸ hs)
    subst hs'
    exact ⟨by simp [s0], Nat.zero_le _, by simp [s0, gmw_simps], by simp [s0], by simp [s0],
      by simp [s0], by simp [s0], fun _ _ _ => ⟨rfl, rfl⟩, by simp [s0], fun _ _ => rfl⟩

/-- At `C = ∅`, dummy-adversary execution of `gmwFotProtocol C_circ` (definitionally equal to
`gmwPassiveProtocol C_circ` at `C = ∅`) has the exact same output distribution as ideal `fsfe`
composed with `gmwPassiveSim C_circ`. -/
theorem exec_gmwFotProtocol_empty_eq {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k))
    (Z : Environment 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (GMWPassiveNetQ n C_circ.size) (GMWPassiveNetR n k C_circ.size))
    (κ : ℕ) (z : List Bool) :
    (exec (gmwFotProtocol C_circ) (dummyAdversary 2 _ _) ∅ Z κ z).eval =
      (exec (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol
        (gmwPassiveSim C_circ) ∅ Z κ z).eval := by
  rw [show exec (gmwFotProtocol C_circ) (dummyAdversary 2 _ _) ∅ Z κ z =
    exec (gmwPassiveProtocol C_circ) (dummyAdversary 2 _ _) ∅ Z κ z from rfl]
  exact exec_gmwPassiveProtocol_eq C_circ ∅ Z κ z

/-- Concrete `0`-error honest execution (`test.corrupted = ∅`) UC realization for
`gmwFotProtocol C_circ`. The predicate `test.corrupted = ∅` restricts this guarantee strictly to
honest execution (`C = ∅`); active OT corruption breaks security
(`not_indistinguishableWithin_gmwFot_andCircuit`, `not_emulatesDummyWithin_gmwFot_andCircuit`). -/
theorem gmwFotProtocol_honest_indistinguishableWithin {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) {Resource : Type*} :
    Game.IndistinguishableWithin (ucDummyGame (gmwFotProtocol C_circ))
      (ucGame (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol (gmwPassiveSim C_circ))
      (fun (_ : ℕ) (_ : Resource) test => test.corrupted = ∅) (fun _ _ => 0) := by
  intro κ r test hc
  simp only [ucDummyGame, ucGame, hc, exec_gmwFotProtocol_empty_eq, Game.advantage_self, le_rfl]

/-- Concrete `0`-error dummy-adversary realization for `gmwPassiveProtocol C_circ` across every
static corruption set `C : Finset (Fin 2)` and arbitrary resource predicate `Within`. -/
theorem gmwPassiveProtocol_indistinguishableWithin {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) {Resource : Type*}
    (Within : ℕ → Resource → UCTest 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (GMWPassiveNetQ n C_circ.size) (GMWPassiveNetR n k C_circ.size) → Prop) :
    Game.IndistinguishableWithin (ucDummyGame (gmwPassiveProtocol C_circ))
      (ucGame (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol (gmwPassiveSim C_circ))
      Within (fun _ _ => 0) := by
  intro κ r test _
  simp only [ucDummyGame, ucGame, exec_gmwPassiveProtocol_eq, Game.advantage_self, le_rfl]

/-- Concrete `0`-error `EmulatesDummyWithin` realization of
`fsfe (MPC.circuitFunctionality 2 n k C_circ)` by `gmwPassiveProtocol C_circ` with simulator call
budget `Polynomial.C 2` (`2` calls per activation). -/
theorem gmwPassiveProtocol_emulatesDummyWithin {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) :
    EmulatesDummyWithin (gmwPassiveProtocol C_circ)
      (fsfe (circuitFunctionality 2 n k C_circ)).toProtocol (Polynomial.C 2) (fun _ _ => 0) :=
  ⟨gmwPassiveSim C_circ, fun κ C => by
      simpa only [Polynomial.eval_C] using gmwPassiveSim_isBounded C_circ κ C,
    fun C Z _ _ κ z => by
      rw [advantage, exec_gmwPassiveProtocol_eq]
      exact le_of_eq (nnDist_self _)⟩

/-- All-corruption UC realization of `fsfe (MPC.circuitFunctionality 2 n k C_circ)` by
`gmwPassiveProtocol C_circ`. Because `sessionRouter ∅` and honest local `gmwHybrid` party steps
are hardcoded, this models semi-honest / passive corruption with scheduling and abort in the
`fot`-hybrid model and cannot plug into `UC.Realizes.composeMulti` for `C ≠ ∅`. -/
theorem gmwPassiveProtocol_realizes {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) :
    Realizes (gmwPassiveProtocol C_circ) (fsfe (circuitFunctionality 2 n k C_circ)) :=
  (gmwPassiveProtocol_emulatesDummyWithin C_circ).emulatesWithin.emulates fun _ _ => negligible_zero

end Cslib.Crypto.Protocols.UC.GMW2PC
