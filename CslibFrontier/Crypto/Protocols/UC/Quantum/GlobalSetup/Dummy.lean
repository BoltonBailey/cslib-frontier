/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.Attach
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Forward
public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.Absorption

/-!
# Dummy adversary for an authenticated shared setup

The environment can run the adversary internally because its view includes every origin
available to that adversary. Direct requests retain their origin and their wire embedding.
Both executions use the same absorbed environment, including its initial quantum state.

## Main definitions

* `dummy` forwards network calls without making any setup calls of its own.
* `outer` and `front` name the routed adversary and protocol in the execution.

## Main results

* `exec_eq_dummy` moves the adversary inside the environment in the real execution.
* `exec_compSim` moves it inside the same environment in the ideal execution.
* `exec_pair_eq_dummy` gives the two output laws together. These identities do
  not impose resource bounds on the machines.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.GlobalPort

open Cslib.Quantum Cslib.Crypto.Protocols.UC.GlobalPort

variable {I Q : Type} {B : Q → Type} {n : ℕ} {D : Set I} {owner : I → Option (Fin n)}
  {In Out NQ NR AQ AR : Type} {LG : ℕ → Q → Type} {O : ℕ → Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NQ → Type} {LA : ℕ → AQ → Type}

/-- The routed adversary, passing party and direct setup queries through. -/
abbrev outer (A : ScopedAdv n D owner In Out NQ NR AQ AR LG B LP LN LA)
    (C : Finset (Fin n)) (κ : ℕ) :=
  ((routeAccess A) κ C).gLiftAdversary (LP := LP κ) (In := In) (Out := Out)

/-- The stamped and corruption-routed endpoint, with direct setup calls passed to its imports. -/
abbrev front
    (π : QGlobalProtocol n In Out NQ NR (fun κ => Inside D (LG κ)) (Inside D B) O LP LN)
    (C : Finset (Fin n)) (κ : ℕ) :=
  (((bindTarget (D := D) (LG := LG) (B := B) π) κ C).routeCorrupt C).shareRight

/-- Forward the routed network on its original wires. The dummy has no setup behavior of its own. -/
@[expose] def dummy (D : Set I) (owner : I → Option (Fin n)) (LG : ℕ → Q → Type) (B : Q → Type)
    (LP : ℕ → Fin n × In → Type) (LN : ℕ → NQ → Type) :
    ScopedAdv n D owner In Out NQ NR (RoutedNetQ n In NQ) (RoutedNetR Out NR)
      LG B LP LN (fun κ => Sum.elim (LP κ) (LN κ)) where
  Reg _ := Empty
  machine κ C := {
    State := Unit
    init := pure ()
    handle q := StateT.lift (ProbOracleComp.query (spec := QPorts
      (Empty ⊕ Sum.elim (LP κ) (LN κ) q)
      (Sum.elim (Sum.elim (LP κ) (LN κ)) (Inside (access D owner C) (LG κ)))
      (netSpec (RoutedNetQ n In NQ) (RoutedNetR Out NR) ⊕ₒ Inside (access D owner C) B))
      (.inr ⟨.inl q, Function.Embedding.inr⟩)) }

/-- Stamping the dummy gives the forwarder on the entire authenticated interface. -/
theorem outer_dummy (κ : ℕ) (C : Finset (Fin n)) :
    outer (dummy D owner LG B LP LN (Out := Out) (NR := NR)) C κ =
      QMachine.forward (Sum.elim (Sum.elim (LP κ) (Sum.elim (LP κ) (LN κ))) (Stamped I (LG κ)))
        (execSpec n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR) ⊕ₒ Stamped I B) :=
  congrArg (QMachine.mk Unit (pure ())) (funext fun
    | .inl (.inl _) | .inr _ => rfl
    | .inl (.inr _) => funext fun _ => by
      dsimp only [outer, dummy, routeAccess, Quantum.GlobalPort.bindAdv, bindRight, simulatePorts,
        QMachine.gLiftAdversary, QMachine.forward, StateT.run, StateT.lift]
      exact (congrArg (ProbOracleComp.simulate _) ((ProbOracleComp.simulate_bind _ _ _).trans
        (congrArg (· >>= _) (ProbOracleComp.simulate_query _ _)))).trans
        ((ProbOracleComp.simulate_bind _ _ _).trans
          (congrArg (· >>= _) (ProbOracleComp.simulate_query _ _))))

/-- The dummy gives the environment direct access to the routed protocol and the setup. -/
theorem exec_dummy [∀ κ, Wires (O κ)]
    (G : QGlobalSetup (fun κ => Stamped I (LG κ)) (Stamped I B))
    (π : QGlobalProtocol n In Out NQ NR (fun κ => Inside D (LG κ)) (Inside D B) O LP LN)
    (C : Finset (Fin n)) (Z : QGlobalEnvironment n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR)
      (fun κ => Inside (outside D owner C) (LG κ)) (Inside (outside D owner C) B)
      LP (fun κ => Sum.elim (LP κ) (LN κ))) (κ : ℕ) (z : List Bool) :
    exec G π (dummy D owner LG B LP LN) C Z κ z =
      ((front π C κ).comp (G κ)).run
        (bindEnv (LG := LG) (B := B) (outside D owner C) Z κ z) (Z.init κ z) :=
  (QMachine.run_comp_assoc (outer (dummy D owner LG B LP LN) C κ) (front π C κ) (G κ) _ _).trans
    (outer_dummy (D := D) (owner := owner) (LG := LG) (B := B) (LP := LP) (LN := LN)
      (Out := Out) (NR := NR) κ C ▸ QMachine.forward_run _ _ _)

/-- Running the dummy against the joint environment gives the original real output law. -/
theorem exec_eq_dummy [∀ κ, Wires (O κ)]
    (G : QGlobalSetup (fun κ => Stamped I (LG κ)) (Stamped I B))
    (π : QGlobalProtocol n In Out NQ NR (fun κ => Inside D (LG κ)) (Inside D B) O LP LN)
    (A : ScopedAdv n D owner In Out NQ NR AQ AR LG B LP LN LA)
    (C : Finset (Fin n)) (Z : QGlobalEnvironment n In Out AQ AR
      (fun κ => Inside (outside D owner C) (LG κ)) (Inside (outside D owner C) B) LP LA)
    (κ : ℕ) (z : List Bool) :
    exec G π A C Z κ z =
      exec G π (dummy D owner LG B LP LN) C (absorbAdversary A C Z) κ z := by
  rw [exec_dummy, bindEnv_absorbAdversary A C Z]
  exact (QMachine.run_comp_assoc (outer A C κ) (front π C κ) (G κ) _ _).trans
    (QMachine.run_comp _ _ _ _)

section Attach

variable {IQ IR : Type} {LI : ℕ → IQ → Type}

variable (A : ScopedAdv n D owner In Out NQ NR AQ AR LG B LP LN LA)
  (S : ScopedAdv n D owner In Out IQ IR (RoutedNetQ n In NQ)
    (RoutedNetR Out NR) LG B LP LI (fun κ => Sum.elim (LP κ) (LN κ)))

private theorem exec_compSim_run [∀ κ, Wires (O κ)]
    (G : QGlobalSetup (fun κ => Stamped I (LG κ)) (Stamped I B))
    (φ : QGlobalProtocol n In Out IQ IR (fun κ => Inside D (LG κ)) (Inside D B) O LP LI)
    (C : Finset (Fin n))
    (Z : QGlobalEnvironment n In Out AQ AR (fun κ => Inside (outside D owner C) (LG κ))
      (Inside (outside D owner C) B) LP LA) (κ : ℕ) (z : List Bool) :
    exec G φ (compSim A S) C Z κ z =
      ((outer A C κ).comp ((outer S C κ).comp ((front φ C κ).comp (G κ)))).run
        (bindEnv (LG := LG) (B := B) (outside D owner C) Z κ z) (Z.init κ z) := by
  have hf : outer (compSim A S) C κ = (outer A C κ).comp (outer S C κ) := by
    rw [outer, routeAccess_compSim]
    exact QMachine.gLiftAdversary_comp ((routeAccess A) κ C) ((routeAccess S) κ C)
  exact (congrArg (fun M => ((M.comp (front φ C κ)).comp (G κ)).run
      (bindEnv (LG := LG) (B := B) (outside D owner C) Z κ z) (Z.init κ z)) hf).trans
    ((QMachine.run_comp_assoc ((outer A C κ).comp (outer S C κ)) (front φ C κ) (G κ) _ _).trans
      (QMachine.run_comp_assoc (outer A C κ) (outer S C κ) ((front φ C κ).comp (G κ)) _ _))

/-- The simulator attached to the adversary gives the same output law as the simulator
alone against the environment that runs the adversary. -/
theorem exec_compSim [∀ κ, Wires (O κ)]
    (G : QGlobalSetup (fun κ => Stamped I (LG κ)) (Stamped I B))
    (φ : QGlobalProtocol n In Out IQ IR (fun κ => Inside D (LG κ)) (Inside D B) O LP LI)
    (C : Finset (Fin n))
    (Z : QGlobalEnvironment n In Out AQ AR (fun κ => Inside (outside D owner C) (LG κ))
      (Inside (outside D owner C) B) LP LA) (κ : ℕ) (z : List Bool) :
    exec G φ (compSim A S) C Z κ z =
      exec G φ S C (absorbAdversary A C Z) κ z := by
  rw [exec_compSim_run, exec, qgExec, bindEnv_absorbAdversary]
  exact (QMachine.run_comp _ _ _ _).trans
    (QMachine.run_comp_assoc (outer S C κ) (front φ C κ) (G κ) _ _).symm

/-- Attaching the forwarding adversary preserves the core simulator's execution. -/
theorem exec_compSim_dummy [∀ κ, Wires (O κ)]
    (G : QGlobalSetup (fun κ => Stamped I (LG κ)) (Stamped I B))
    (φ : QGlobalProtocol n In Out IQ IR (fun κ => Inside D (LG κ)) (Inside D B) O LP LI)
    (C : Finset (Fin n))
    (Z : QGlobalEnvironment n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR)
      (fun κ => Inside (outside D owner C) (LG κ)) (Inside (outside D owner C) B)
      LP (fun κ => Sum.elim (LP κ) (LN κ))) (κ : ℕ) (z : List Bool) :
    exec G φ (compSim (dummy D owner LG B LP LN) S) C Z κ z = exec G φ S C Z κ z := by
  rw [exec_compSim_run, outer_dummy]
  exact (QMachine.forward_run _ _ _).trans
    (QMachine.run_comp_assoc (outer S C κ) (front φ C κ) (G κ) _ _).symm

end Attach

/-- Both output laws use the same environment after absorption. Its advice is unchanged,
and the adversary's private wires start at zero. The attached simulator depends only
on the adversary and the simulator for the dummy. -/
theorem exec_pair_eq_dummy {IQ IR : Type} {OI : ℕ → Type} {LI : ℕ → IQ → Type}
    [∀ κ, Wires (O κ)] [∀ κ, Wires (OI κ)]
    (G : QGlobalSetup (fun κ => Stamped I (LG κ)) (Stamped I B))
    (π : QGlobalProtocol n In Out NQ NR (fun κ => Inside D (LG κ)) (Inside D B) O LP LN)
    (φ : QGlobalProtocol n In Out IQ IR (fun κ => Inside D (LG κ)) (Inside D B) OI LP LI)
    (A : ScopedAdv n D owner In Out NQ NR AQ AR LG B LP LN LA)
    (S : ScopedAdv n D owner In Out IQ IR (RoutedNetQ n In NQ)
      (RoutedNetR Out NR) LG B LP LI (fun κ => Sum.elim (LP κ) (LN κ)))
    (C : Finset (Fin n)) (Z : QGlobalEnvironment n In Out AQ AR
      (fun κ => Inside (outside D owner C) (LG κ)) (Inside (outside D owner C) B) LP LA)
    (κ : ℕ) (z : List Bool) :
    (exec G π A C Z κ z,
      exec G φ (compSim A S) C Z κ z) =
    (exec G π (dummy D owner LG B LP LN) C (absorbAdversary A C Z) κ z,
      exec G φ S C (absorbAdversary A C Z) κ z) :=
  Prod.ext (exec_eq_dummy G π A C Z κ z) (exec_compSim A S G φ C Z κ z)

end Cslib.Crypto.Protocols.UC.Quantum.GlobalPort
