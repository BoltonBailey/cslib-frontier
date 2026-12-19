/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.Authenticated
public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.Forwarding
import CslibFrontier.Crypto.Protocols.UC.Quantum.MachineEquivalence
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.Simulate

/-!
# Attaching a scoped simulator

The simulator controls the routed network. Direct setup calls by the adversary bypass the
simulator. Installing origins commutes with this attachment, including when a setup call
borrows part of the adversary's register.

## Main definitions

* `compSim` connects the adversary to the simulator and forwards direct setup calls.

## Main results

* `routeAccess_compSim` shows that installing the caller permissions before or
  after attachment gives the same machine.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.GlobalPort

open Cslib.Quantum Cslib.Crypto.Protocols.UC.GlobalPort

section Stamp

variable {I Q N BQ NReply BReply E ER V OA OS : Type}
  {P : Set (Caller I)} {LG G : Q → Type}
  {LN : N → Type} {LB : BQ → Type} {LE : E → Type}

private abbrev stampMachine (S : QMachine OS (Sum.elim LB (Inside P LG))
    (netSpec BQ BReply ⊕ₒ Inside P G) LN (netSpec N NReply)) :=
  Quantum.GlobalPort.bindAdv (Stamped I G) (Stamped I LG) (install P) S

private theorem below_stamp (S : QMachine OS (Sum.elim LB (Inside P LG))
    (netSpec BQ BReply ⊕ₒ Inside P G) LN (netSpec N NReply)) {L α : Type}
    (f : (OA ⊕ OS) ⊕ L ↪ V)
    (prog : ProbOracleComp (QPorts (OA ⊕ L) (Sum.elim LN (Inside P LG))
      (netSpec N NReply ⊕ₒ Inside P G)) α)
    (s : S.State) :
    ((stampMachine S).passRight.below OA f).runFrom
      (ProbOracleComp.simulate (stamp P) prog) s =
    ProbOracleComp.simulate (stamp P) ((S.passRight.below OA f).runFrom prog s) := by
  refine (runFrom_simulate_onRight (LG := Stamped I LG) (B := Stamped I G) (LJ := LN)
    (A := netSpec N NReply) (install P) ((stampMachine S).passRight.below OA f)
    (S.passRight.below OA f) id (stamp P)
    (fun _ st => (ProbOracleComp.simulate_map_query (stamp P) (.inl _) (·, st)).symm.trans
      (id_map _).symm)
    (fun j w st => (Quantum.GlobalPort.onRight_wireMap (B := Stamped I G) (L := Stamped I LG)
      (E := netSpec BQ BReply) (K := LB) (install P) (innerWires f w)
      ((S.handle j).run st)).trans (id_map _).symm)
    (fun g w st => (simulate_wireMap_map_query (innerWires f w) (stamp P)
      (QMachine.passRight_handle_inr (stampMachine S) (install P g) st)
      (QMachine.passRight_handle_inr S g st) rfl).trans (id_map _).symm) prog s).trans (id_map _)

private theorem stampMachine_comp
    (A : QMachine OA (Sum.elim LN (Inside P LG)) (netSpec N NReply ⊕ₒ Inside P G) LE (netSpec E ER))
    (S : QMachine OS (Sum.elim LB (Inside P LG))
      (netSpec BQ BReply ⊕ₒ Inside P G) LN (netSpec N NReply)) :
    stampMachine (A.comp S.passRight) = (stampMachine A).comp ((stampMachine S).passRight) := by
  refine congrArg (QMachine.mk (A.State × S.State) (A.comp S.passRight).init)
    (funext fun q => funext fun s => ?_)
  refine (congrArg (ProbOracleComp.simulate (stamp P))
    (QMachine.comp_handle_run_below A S.passRight q s)).trans
    (Eq.trans ?_
      (QMachine.comp_handle_run_below (stampMachine A) (stampMachine S).passRight q s).symm)
  exact (ProbOracleComp.simulate_map (stamp P) _ _).trans
    (congrArg _ (below_stamp S _ _ s.2).symm)

end Stamp

section Attach

variable {I Q : Type} {B : Q → Type} {n : ℕ} {D : Set I} {owner : I → Option (Fin n)}
  {In Out NQ NR AQ AR IQ IR : Type} {LG : ℕ → Q → Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NQ → Type} {LA : ℕ → AQ → Type} {LI : ℕ → IQ → Type}

variable (A : ScopedAdv n D owner In Out NQ NR AQ AR LG B LP LN LA)
  (S : ScopedAdv n D owner In Out IQ IR (RoutedNetQ n In NQ)
    (RoutedNetR Out NR) LG B LP LI (fun κ => Sum.elim (LP κ) (LN κ)))

/-- Attach the adversary to the simulator's outer control port. The adversary's authenticated
setup calls go directly to the setup, alongside requests made by the simulator. -/
@[expose] def compSim : ScopedAdv n D owner In Out IQ IR AQ AR LG B LP LI LA where
  Reg κ := A.Reg κ ⊕ S.Reg κ
  machine κ C := (A.machine κ C).comp (S.machine κ C).passRight

/-- Exact machine equality, including initial state and every scoped setup
request. Setup forwarding keeps the stamp installed by the caller. -/
theorem routeAccess_compSim (k : ℕ) (C : Finset (Fin n)) :
    (routeAccess (compSim A S)) k C =
      ((routeAccess A) k C).comp ((routeAccess S) k C).passRight :=
  stampMachine_comp (A.machine k C) (S.machine k C)

end Attach

end Cslib.Crypto.Protocols.UC.Quantum.GlobalPort
