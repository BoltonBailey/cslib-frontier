/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup
public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate

/-!
# Classical agreement for the shared setup

The protocol, adversary and environment may all call the same classical setup.
We lift all four participants together. The execution keeps the classical state of
each machine and uses empty registers and empty wire loans throughout.

## Main definitions

* `GlobalSetup.toQ` and `GlobalProtocol.toQ` lift the setup and the protocol with
  empty quantum registers and empty wire loans.
* `GlobalExecAdversary.toQ` and `GlobalEnvironment.toQ` lift the adversary and
  environment, including their direct setup calls.

## Main results

* `qgExec_ofMachine` identifies the output distribution of the lifted execution with
  that of the classical execution for each input and static corruption set. The
  equality concerns executions in which all participants are lifted together.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR ιG : Type} {GSpec : ιG → Type}

namespace QMachine

/-- Forwarding the ambient port commutes with lifting a classical activation. -/
private theorem shareRight_ofMachine {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    (LI : ιI → Type) (LE : ιE → Type) [∀ i, IsEmpty (LI i)] (M : Machine I E) :
    (ofMachine LI LE M).shareRight =
      ofMachine LI (Sum.elim LE LI) (UC.shareRight M) := by
  change QMachine.mk M.State M.init _ = QMachine.mk M.State M.init _
  congr 1
  funext q s
  rcases q with e | i
  · rfl
  · exact (bind_query_eq_liftC _ _ _).trans rfl

/-- The two direct forwarding paths and the adversary's own calls commute with lifting. -/
private theorem gLiftAdversary_ofMachine (LP : Fin n × In → Type) (LN : NetQ → Type)
    (LG : ιG → Type) (LA : AdvQ → Type)
    [∀ i, IsEmpty (LP i)] [∀ i, IsEmpty (LN i)] [∀ i, IsEmpty (LG i)]
    (A : Machine (netSpec NetQ NetR ⊕ₒ GSpec) (netSpec AdvQ AdvR)) :
    (ofMachine (Sum.elim LN LG) LA A).gLiftAdversary (LP := LP) (Out := Out) =
      ofMachine (Sum.elim (Sum.elim LP LN) LG) (Sum.elim (Sum.elim LP LA) LG)
        (UC.gLiftAdversary (n := n) (In := In) (Out := Out) A) := by
  change QMachine.mk A.State A.init _ = QMachine.mk A.State A.init _
  congr 1
  funext q s
  rcases q with (p | a) | g
  · exact (bind_query_eq_liftC _ _ _).trans rfl
  · change ProbOracleComp.simulate _ (ProbOracleComp.simulate _ ((A.handle a).run s)) =
      ProbOracleComp.simulate _ (liftNetWithG (n := n) (In := In) (Out := Out)
        ((A.handle a).run s))
    unfold liftNetWithG ProbOracleComp.simulate
    simp only [OracleComp.substitute_eq_interpret, OracleComp.interpret_interpret]
    congr 1
    funext q
    rcases q with coin | (net | setup) <;> rfl
  · exact (bind_query_eq_liftC _ _ _).trans rfl

end QMachine

/-- Lift a classical setup with empty wire loans on every request. -/
@[expose] def _root_.Cslib.Crypto.Protocols.UC.GlobalSetup.toQ (G : GlobalSetup GSpec) :
    QGlobalSetup (fun _ _ => Empty) GSpec :=
  fun κ => QMachine.ofMachine _ _ (G κ)

/-- Lift a classical protocol with an empty register and empty loans on every port. -/
@[expose] def _root_.Cslib.Crypto.Protocols.UC.GlobalProtocol.toQ
    (π : GlobalProtocol n In Out NetQ NetR GSpec) :
    QGlobalProtocol n In Out NetQ NetR (fun _ _ => Empty) GSpec (fun _ => Empty)
      (fun _ _ => Empty) (fun _ _ => Empty) :=
  fun κ C => QMachine.ofMachine _ _ (π κ C)

/-- The classical adversary retains its network and setup ports. -/
@[expose] def _root_.Cslib.Crypto.Protocols.UC.GlobalExecAdversary.toQ
    (A : GlobalExecAdversary n In Out NetQ NetR AdvQ AdvR GSpec) :
    QGlobalExecAdversary n In Out NetQ NetR AdvQ AdvR (fun _ _ => Empty) GSpec
      (fun _ _ => Empty) (fun _ _ => Empty) (fun _ _ => Empty) where
  Reg _ := Empty
  machine κ C := QMachine.ofMachine _ _ (A κ C)

/-- Lift the whole environment program, including its direct setup calls. -/
@[expose] noncomputable def _root_.Cslib.Crypto.Protocols.UC.GlobalEnvironment.toQ
    (Z : GlobalEnvironment n In Out AdvQ AdvR GSpec) :
    QGlobalEnvironment n In Out AdvQ AdvR (fun _ _ => Empty) GSpec
      (fun _ _ => Empty) (fun _ _ => Empty) where
  Reg _ := Empty
  init _ _ := basis fun _ => false
  prog κ z := ProbOracleComp.simulate liftC (Z κ z)

/-- For every setup, static corruption set and auxiliary word, the output law
of the lifted execution is the classical shared-setup law. The setup may be stateful. -/
theorem qgExec_ofMachine (G : GlobalSetup GSpec) (π : GlobalProtocol n In Out NetQ NetR GSpec)
    (A : GlobalExecAdversary n In Out NetQ NetR AdvQ AdvR GSpec) (C : Finset (Fin n))
    (Z : GlobalEnvironment n In Out AdvQ AdvR GSpec) (κ : ℕ) (z : List Bool) :
    qgExec G.toQ π.toQ A.toQ C Z.toQ κ z = (GlobalExec G π A C Z κ z).eval := by
  simp only [qgExec, qgExecMachine, QMachine.run, GlobalProtocol.toQ, GlobalSetup.toQ,
    GlobalExecAdversary.toQ, GlobalEnvironment.toQ]
  rw [QMachine.gLiftAdversary_ofMachine, QMachine.routeCorrupt_ofMachine,
    QMachine.shareRight_ofMachine, QMachine.host_link_comp,
    QMachine.host_link_comp, QMachine.ofMachine_host_link,
    QMachine.ofMachine_host_link, simulate_wireMap_liftC, QMachine.ofMachine_host_link,
    simulate_wireMap_liftC, Machine.simulate_closed]
  refine (congrArg (PMF.map Prod.fst) (ProbOracleComp.runWith_sample _ _ _)).trans ?_
  rw [PMF.map_comp, GlobalExec, gExecMachine, Machine.run, Machine.link_comp, Machine.link_comp]
  exact PMF.map_id _

end Cslib.Crypto.Protocols.UC.Quantum
