/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.Authenticated
public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.Classical

/-!
# Classical agreement for authenticated setup calls

`ofScoped` lifts a classical adversary with a different set of allowed origins for
each corruption set. `exec_ofScoped` shows that installing the permissions and then
lifting gives the same output law as installing them in the quantum execution.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.GlobalPort

variable {n : ℕ} {In Out NQ NR AQ AR : Type}

open UC.GlobalPort

variable {I Q : Type} {B : Q → Type} {D : Set I} {owner : I → Option (Fin n)}

/-- Lift the adversary before installing the access rights of the corruption set. -/
abbrev ofScoped (A : UC.GlobalPort.ScopedAdv D owner AQ AR
    (RoutedNetQ n In NQ) (RoutedNetR Out NR) B) :
    ScopedAdv n D owner In Out NQ NR AQ AR (fun _ _ => Empty) B
      (fun _ _ => Empty) (fun _ _ => Empty) (fun _ _ => Empty) where
  Reg _ := Empty
  machine k C := QMachine.ofMachine _ _ (A k C)

private theorem component_lift {V α : Type} (p : ProbOracleComp (Inside D B) α) :
    ProbOracleComp.simulate (component (V := V) (B := B) (L := fun _ => Empty) D)
      (ProbOracleComp.simulate liftC p) =
    ProbOracleComp.simulate (liftC (V := V) (L := fun _ => Empty))
      (ProbOracleComp.simulate (fun i =>
        ProbOracleComp.query (spec := Stamped I B) (inside D i)) p) := by
  erw [ProbOracleComp.simulate_simulate, ProbOracleComp.simulate_simulate]
  refine congrArg (fun h => ProbOracleComp.simulate h p) (funext fun i => ?_)
  exact (ProbOracleComp.simulate_query _ _).trans (ProbOracleComp.simulate_query _ _).symm

private theorem stamp_lift {V J α : Type} {E K : J → Type} [∀ i, IsEmpty (K i)]
    (P : Set (Caller I))
    (p : ProbOracleComp (E ⊕ₒ Inside P B) α) :
    ProbOracleComp.simulate (stamp (V := V) (B := B) (K := K)
      (L := fun _ => Empty) (R := E) P) (ProbOracleComp.simulate liftC p) =
    ProbOracleComp.simulate (liftC (V := V) (L := Sum.elim K (Stamped I (fun _ : Q => Empty))))
      (UC.GlobalPort.rename (B := Stamped I B) E (install P) p) := by
  unfold stamp UC.GlobalPort.rename
  erw [ProbOracleComp.simulate_simulate, ProbOracleComp.simulate_simulate]
  refine congrArg (fun h => ProbOracleComp.simulate h p) (funext fun q => ?_)
  cases q <;>
    exact (ProbOracleComp.simulate_query _ _).trans (ProbOracleComp.simulate_query _ _).symm

/-- Installing origins before or after lifting gives the classical authenticated
output distribution for every static corruption set and environment program. -/
theorem exec_ofScoped (G : GlobalSetup (Stamped I B))
    (π : GlobalProtocol n In Out NQ NR (Inside D B))
    (A : UC.GlobalPort.ScopedAdv D owner AQ AR (RoutedNetQ n In NQ) (RoutedNetR Out NR) B)
    (C : Finset (Fin n)) (Z : GlobalEnvironment n In Out AQ AR (Inside (outside D owner C) B))
    (k : ℕ) (z : List Bool) :
    Quantum.GlobalPort.exec G.toQ π.toQ (ofScoped A) C Z.toQ k z =
      (GlobalExec G (UC.GlobalPort.bindTarget (inside D) π) (UC.GlobalPort.routeAccess A) C
        (UC.GlobalPort.bindEnv (install (outside D owner C)) Z) k z).eval := by
  have hp : Quantum.GlobalPort.bindTarget (LG := fun _ _ => Empty) (B := B) (D := D) π.toQ =
      (UC.GlobalPort.bindTarget (B := Stamped I B) (inside D) π).toQ := by
    funext j c
    refine congrArg (QMachine.mk (π j c).State (π j c).init) (funext fun x => funext fun s => ?_)
    exact component_lift (((π j c).handle x).run s)
  have ha : Quantum.GlobalPort.routeAccess (ofScoped A) =
      GlobalExecAdversary.toQ (UC.GlobalPort.routeAccess A) := by
    unfold Quantum.GlobalPort.routeAccess GlobalExecAdversary.toQ
    congr 1
    funext j c
    refine congrArg (QMachine.mk (A j c).State (A j c).init) (funext fun x => funext fun s => ?_)
    exact stamp_lift (access D owner c) (((A j c).handle x).run s)
  have hz : Quantum.GlobalPort.bindEnv (LG := fun _ _ => Empty) (B := B)
      (outside D owner C) Z.toQ =
      (UC.GlobalPort.bindEnv (B := Stamped I B) (install (outside D owner C)) Z).toQ := by
    unfold Quantum.GlobalPort.bindEnv GlobalEnvironment.toQ
    congr 1
    funext j w
    exact stamp_lift (outside D owner C) (Z j w)
  unfold Quantum.GlobalPort.exec
  rw [hp, ha, hz, qgExec_ofMachine]

end Cslib.Crypto.Protocols.UC.Quantum.GlobalPort
