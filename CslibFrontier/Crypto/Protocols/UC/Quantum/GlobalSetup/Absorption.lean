/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.Authenticated
import CslibFrontier.Crypto.Protocols.UC.Quantum.MachineEquivalence
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.Simulate

/-!
# Absorbing an adversary with authenticated setup access

The environment can run the adversary internally because its set of permitted
origins includes the adversary's. The classical `accessOutsideMap` changes the proof
of permission but keeps the caller's identity. The quantum routing also keeps the
embedding of every wire lent to the setup.

## Main definitions

* `absorbAdversary` runs the adversary inside the environment. It preserves the
  environment's advice and starts the adversary's private register at zero.

## Main results

* `bindEnv_absorbAdversary` shows that installing origins after absorption gives
  the same program as linking the two callers with their own permissions.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.GlobalPort

open Cslib.Quantum
open UC.GlobalPort (Inside Stamped access outside install accessOutsideMap)

section Routing

variable {Q R W α : Type} {B L : R → Type}
variable {O In Out NQ NR AQ AR : Type} {n : ℕ}
  {LP : Fin n × In → Type} {LN : NQ → Type} {LA : AQ → Type}

/-- Change the ambient caller view before or after absorbing the adversary into its
environment. The equality holds before running the setup or closing the quantum device. -/
private theorem link_bindAdv (f : Q → R)
    (A : QMachine O (Sum.elim LN (fun a => L (f a)))
      (netSpec NQ NR ⊕ₒ (fun a => B (f a))) LA (netSpec AQ AR))
    (Z : ProbOracleComp (QPorts W (Sum.elim (Sum.elim LP LA) (fun a => L (f a)))
      (execSpec n In Out AQ AR ⊕ₒ (fun a => B (f a)))) α) :
    (((bindAdv B L f A).gLiftAdversary (LP := LP) (In := In) (Out := Out)).host W).link
        (ProbOracleComp.simulate (onRight (B := B) (L := L)
          (Sum.elim LP LA) (execSpec n In Out AQ AR) f) Z) =
      ProbOracleComp.simulate (onRight (B := B) (L := L)
        (Sum.elim LP LN) (protocolSpec n In Out NQ NR) f)
        (((A.gLiftAdversary (LP := LP) (In := In) (Out := Out)).host W).link Z) := by
  refine link_simulate_onRight (LG := L) (B := B) (LJ := Sum.elim LP LA)
    (A := execSpec n In Out AQ AR) f
    (((bindAdv B L f A).gLiftAdversary (LP := LP) (In := In) (Out := Out)).host W)
    ((A.gLiftAdversary (LP := LP) (In := In) (Out := Out)).host W) id
    (onRight (B := B) (L := L) _ _ f)
    (fun _ st => (ProbOracleComp.simulate_map_query (onRight (B := B) (L := L) (Sum.elim LP LN)
      (protocolSpec n In Out NQ NR) f) (.inl _) (·, st)).symm.trans (id_map _).symm)
    (fun
      | .inl p, w, st => (simulate_wireMap_map_query (resolve w) (onRight (B := B) (L := L) _ _ f)
          (QMachine.gLiftAdversary_handle_party (bindAdv B L f A) p st)
          (QMachine.gLiftAdversary_handle_party A p st) rfl).trans (id_map _).symm
      | .inr a, w, st => ((congrArg (ProbOracleComp.simulate (wireMap (resolve w)))
          (ProbOracleComp.simulate_simulate_congr liftNetImportsWithG (onRight _ _ f)
            (onRight _ _ f) liftNetImportsWithG ((A.handle a).run st) fun
              | .inl _ | .inr ⟨.inl _, _⟩ | .inr ⟨.inr _, _⟩ =>
                  (ProbOracleComp.simulate_query _ _).trans
                    (ProbOracleComp.simulate_query _ _).symm)).trans
          (onRight_wireMap f (resolve w) _)).trans (id_map _).symm)
    (fun g w st => (simulate_wireMap_map_query (resolve w) (onRight (B := B) (L := L) _ _ f)
      (QMachine.gLiftAdversary_handle_setup (bindAdv B L f A) (f g) st)
      (QMachine.gLiftAdversary_handle_setup A g st) rfl).trans (id_map _).symm) (id_map _).symm Z

end Routing

variable {I Q : Type} {B : Q → Type} {n : ℕ} {D : Set I} {owner : I → Option (Fin n)}
  {In Out NQ NR AQ AR : Type} {LG : ℕ → Q → Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NQ → Type} {LA : ℕ → AQ → Type}

variable (A : ScopedAdv n D owner In Out NQ NR AQ AR LG B LP LN LA)

/-- Run the adversary inside the environment, keeping the call origins of both machines.
The joint register contains the original advice and the adversary's zeroed wires. -/
@[expose] noncomputable def absorbAdversary (C : Finset (Fin n))
    (Z : QGlobalEnvironment n In Out AQ AR (fun κ => Inside (outside D owner C) (LG κ))
      (Inside (outside D owner C) B) LP LA) :
    QGlobalEnvironment n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR)
      (fun κ => Inside (outside D owner C) (LG κ)) (Inside (outside D owner C) B) LP
      (fun κ => Sum.elim (LP κ) (LN κ)) where
  Reg κ := Z.Reg κ ⊕ A.Reg κ
  prog κ z :=
    let adv := bindAdv (Inside (outside D owner C) B) (Inside (outside D owner C) (LG κ))
      (accessOutsideMap D owner C) (A.machine κ C)
    ((adv.gLiftAdversary (LP := LP κ) (In := In) (Out := Out)).host (Z.Reg κ)).link (Z κ z)
  init κ z := zeroExtend (Z.init κ z) (Wires.card (A.Reg κ))

/-- Absorbing before stamping gives the same program as stamping independently before
absorption. The setup sees the same origin and the same ordered loan on each call. -/
theorem bindEnv_absorbAdversary (C : Finset (Fin n))
    (Z : QGlobalEnvironment n In Out AQ AR (fun κ => Inside (outside D owner C) (LG κ))
      (Inside (outside D owner C) B) LP LA) (κ : ℕ) (z : List Bool) :
    bindEnv (LG := LG) (B := B) (outside D owner C) (absorbAdversary A C Z) κ z =
      ((((routeAccess A) κ C).gLiftAdversary (LP := LP κ) (Out := Out)).host (Z.Reg κ)).link
        (bindEnv (LG := LG) (B := B) (outside D owner C) Z κ z) := by
  let small := bindAdv (Inside (outside D owner C) B) (Inside (outside D owner C) (LG κ))
    (accessOutsideMap D owner C) (A.machine κ C)
  have h : bindAdv (Stamped I B) (Stamped I (LG κ)) (install (outside D owner C)) small =
      (routeAccess A) κ C := by
    refine congrArg (QMachine.mk (A.machine κ C).State (A.machine κ C).init)
      (funext fun q => funext fun s => ?_)
    exact onRight_onRight (B := Stamped I B) (LG := Stamped I (LG κ))
      (install (outside D owner C)) (accessOutsideMap D owner C) (((A.machine κ C).handle q).run s)
  rw [← h]
  exact (link_bindAdv (B := Stamped I B) (L := Stamped I (LG κ)) (LP := LP κ) (Out := Out)
    (install (outside D owner C)) small (Z κ z)).symm

end Cslib.Crypto.Protocols.UC.Quantum.GlobalPort
