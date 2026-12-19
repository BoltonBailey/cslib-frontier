/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup
import CslibFrontier.Crypto.Protocols.UC.Quantum.MachineEquivalence
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Closed
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.Simulate

/-!
# Recovering local quantum UC from global execution

A local protocol already has an empty import. The adversary and environment
acquire an extra branch for setup calls. Since there is no request on that branch,
we can remove it under linking. The last step removes the idle setup register
while preserving the environment's initial advice and every loan of wires.

## Main definitions

* `extra` and `extend` add an unused import to a program and a machine.
* `emptySetup` is a resource with no requests and trivial state.
* `adversary` and `environment` embed the two local participants into global execution.

## Main results

* `link_share` and `link_lift` remove forwarding and lifting on programs that
  use only the original ports.
* `empty_run` removes the extra empty register, allowing an arbitrary reference system.
* `qgExec_empty` recovers the local output distribution for each auxiliary input
  and static corruption set.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.LocalAmbient

open Cslib.Quantum

section Extra

variable {W O ιI ιE ιR : Type} {LI I : ιI → Type} {LE E : ιE → Type}
  {α : Type}

/-- Include the original ports on the left, preserving every wire loan. -/
@[expose] def extra (LR R : ιR → Type) :
    (q : QOp W ⊕ (Σ g : ιE, LE g ↪ W)) →
      ProbOracleComp (QPorts W (Sum.elim LE LR) (E ⊕ₒ R)) ((QPorts W LE E) q)
  | .inl op => ProbOracleComp.query (spec := QPorts W (Sum.elim LE LR) (E ⊕ₒ R)) (.inl op)
  | .inr ⟨g, e⟩ =>
      ProbOracleComp.query (spec := QPorts W (Sum.elim LE LR) (E ⊕ₒ R)) (.inr ⟨.inl g, e⟩)

/-- Give a machine a new import without changing its activations. -/
@[expose] def extend (LR R : ιR → Type) (M : QMachine O LI I LE E) :
    QMachine O (Sum.elim LI LR) (I ⊕ₒ R) LE E where
  State := M.State
  init := M.init
  handle q s := ProbOracleComp.simulate (extra LR R) ((M.handle q).run s)

/-- Re-exporting imports is invisible to programs that only use the original exports. -/
theorem link_share (M : QMachine O LI I LE E) (Z : ProbOracleComp (QPorts W LE E) α) :
    (M.shareRight.host W).link (ProbOracleComp.simulate (extra LI I) Z) =
      (M.host W).link Z := by
  refine Eq.trans ?_ (ProbOracleComp.simulate_query_self _)
  refine Machine.link_simulate_left (M.shareRight.host W) (M.host W) id (extra LI I)
    (fun q => ProbOracleComp.query q) (id_map _).symm ?_ Z
  rintro (op | ⟨q, e⟩) s <;>
    exact (Machine.runFrom_query _ _ _).trans
      ((ProbOracleComp.simulate_query_self _).symm.trans (id_map _).symm)

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type} {LP : Fin n × In → Type}
  {LN : NetQ → Type} {LA : AdvQ → Type}

/-- Adding an unused setup port to an adversary commutes with routing party calls.
The port can have any request and reply types. -/
theorem link_lift (LR R : ιR → Type)
    (A : QMachine O LN (netSpec NetQ NetR) LA (netSpec AdvQ AdvR))
    (Z : ProbOracleComp (QPorts W (Sum.elim LP LA) (execSpec n In Out AdvQ AdvR)) α) :
    (((extend LR R A).gLiftAdversary (LP := LP) (In := In) (Out := Out)).host W).link
        (ProbOracleComp.simulate (extra LR R) Z) =
      ProbOracleComp.simulate (extra LR R)
        (((A.liftRight LP (partySpec n In Out)).host W).link Z) := by
  refine Machine.link_simulate_left
    (((extend LR R A).gLiftAdversary (LP := LP) (In := In) (Out := Out)).host W)
    ((A.liftRight LP (partySpec n In Out)).host W) id (extra LR R) (extra LR R)
    (id_map _).symm ?_ Z
  rintro (op | ⟨p | a, w⟩) s
  · exact (Machine.runFrom_query _ _ _).trans
      ((ProbOracleComp.simulate_map_query (extra LR R) (.inl _) (·, s)).symm.trans (id_map _).symm)
  · exact (Machine.runFrom_query _ _ _).trans
      ((simulate_wireMap_map_query (resolve w) (extra LR R)
        (QMachine.gLiftAdversary_handle_party (extend LR R A) p s)
        (QMachine.liftRight_handle_inl LP _ A p s) rfl).trans (id_map _).symm)
  · refine (Machine.runFrom_query _ _ _).trans (Eq.trans ?_ (id_map _).symm)
    refine (ProbOracleComp.simulate_simulate _ _ _).trans
      (Eq.trans ?_ (ProbOracleComp.simulate_simulate _ _ _).symm)
    exact ProbOracleComp.simulate_simulate_congr _ _ _ _ ((A.handle a).run s) fun
      | .inl _ | .inr ⟨_, _⟩ =>
          (ProbOracleComp.simulate_query _ _).trans
            ((ProbOracleComp.simulate_query _ _).trans
              (ProbOracleComp.simulate_query _ _)).symm

end Extra

/-- A setup with no possible requests and a single classical state. -/
@[expose] def emptySetup : QGlobalSetup (fun _ (_ : Empty) => Empty) OracleSpec.empty :=
  fun _ => { State := Unit, init := pure (), handle := fun q => q.elim }

section Closed

variable {W Ref α : Type} {κ : ℕ}

private theorem empty_link
    (Z : ProbOracleComp (QPorts W (fun _ : Empty => Empty) OracleSpec.empty) α) :
    ((emptySetup κ).host W).link Z =
      ProbOracleComp.simulate (wireMap Function.Embedding.inl) Z := by
  refine (Machine.link_simulate (α := α) ((emptySetup κ).host W)
    (Machine.id (QPorts W (fun _ : Empty => Empty) OracleSpec.empty))
    id (wireMap Function.Embedding.inl) (id_map _).symm ?_ Z).trans
    (congrArg (ProbOracleComp.simulate (wireMap Function.Embedding.inl)) (Machine.link_id Z))
  rintro (op | ⟨g, _⟩) s
  · exact ((ProbOracleComp.simulate_map_query (wireMap Function.Embedding.inl) (.inl op)
      (·, s)).symm.trans (id_map _).symm)
  · exact g.elim

/-- Running the empty setup only adds an unused empty register. -/
theorem empty_run [Wires W] [Fintype Ref] [DecidableEq Ref]
    (Z : ProbOracleComp (QPorts W (fun _ : Empty => Empty) OracleSpec.empty) α)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    (emptySetup κ).run Z ρ =
      (ProbOracleComp.runWith (closedHandler W) Z ρ).map Prod.fst := by
  unfold QMachine.run
  rw [empty_link, ← runWith_closedHandler_zeroExtend, PMF.map_comp]
  rfl

end Closed

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type} {O : ℕ → Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type} {LA : ℕ → AdvQ → Type}

/-- Give a local adversary an additional, empty global port. -/
@[expose] def adversary (A : QExecAdversary n In Out NetQ NetR AdvQ AdvR LP LN LA) :
    QGlobalExecAdversary n In Out NetQ NetR AdvQ AdvR
      (fun _ (_ : Empty) => Empty) OracleSpec.empty LP LN LA where
  Reg := A.Reg
  wires := A.wires
  machine κ C := extend (fun _ : Empty => Empty) OracleSpec.empty (A κ C)

/-- Keep the environment's exact advice state and include its program on the left. -/
@[expose] def environment (Z : QEnvironment n In Out AdvQ AdvR LP LA) :
    QGlobalEnvironment n In Out AdvQ AdvR (fun _ (_ : Empty) => Empty) OracleSpec.empty LP LA where
  Reg := Z.Reg
  wires := Z.wires
  init := Z.init
  prog κ z := ProbOracleComp.simulate (extra (fun _ : Empty => Empty) OracleSpec.empty) (Z κ z)

/-- Global execution with an empty setup recovers local execution, with the same input,
corruption set, wire loans and initial quantum advice. -/
theorem qgExec_empty [∀ κ, Wires (O κ)] (π : QProtocol n In Out NetQ NetR O LP LN)
    (A : QExecAdversary n In Out NetQ NetR AdvQ AdvR LP LN LA) (C : Finset (Fin n))
    (Z : QEnvironment n In Out AdvQ AdvR LP LA) (κ : ℕ) (z : List Bool) :
    qgExec emptySetup π (adversary A) C (environment Z) κ z = qExec π A C Z κ z := by
  dsimp only [qgExec, qgExecMachine, qExec, qExecMachine, adversary, environment]
  refine (QMachine.run_comp_assoc _ _ _ _ _).trans ?_
  refine (QMachine.run_comp _ _ _ _).trans ?_
  refine (QMachine.run_comp _ _ _ _).trans ?_
  rw [link_lift, link_share, empty_run]
  exact (QMachine.run_comp _ _ _ _).symm

end Cslib.Crypto.Protocols.UC.Quantum.LocalAmbient
