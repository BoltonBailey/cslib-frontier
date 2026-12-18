/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate

/-!
# Classical UC as the empty setup

Use the existing global execution with no setup requests, and embed plain adversaries and
environments into an arbitrary global-setup interface `B` without querying `B`. A plain protocol
already imports the empty interface.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Ambient

variable {n : ℕ} {In Out NQ NR AQ AR J Q α : Type} {I : J → Type} {B : Q → Type}

/-- Inject one query into the left summand. This is the query handler used by
`Machine.link_simulate_left` when the new setup port is unused. -/
@[expose] def extra (B : Q → Type) (j : J) : ProbOracleComp (I ⊕ₒ B) (I j) :=
  ProbOracleComp.query (spec := I ⊕ₒ B) (.inl j)

/-- Re-exporting a setup is invisible to programs that never use the new port. -/
theorem share (P : Machine B I) (Z : ProbOracleComp I α) :
    (shareRight P).link (ProbOracleComp.simulate (extra B) Z) = P.link Z := by
  refine Eq.trans ?_ (ProbOracleComp.simulate_query_self _)
  refine Machine.link_simulate_left (shareRight P) P id (extra B)
    (fun q => ProbOracleComp.query q) (id_map _).symm ?_ Z
  intro q s
  rw [ProbOracleComp.simulate_query_self]
  refine Eq.trans ?_ (id_map _).symm
  exact Machine.runFrom_query _ _ _

/-- Give the adversary the extra import without changing its code. -/
@[expose] def extend (B : Q → Type) (M : Machine I (netSpec AQ AR)) :
    Machine (I ⊕ₒ B) (netSpec AQ AR) where
  State := M.State
  init := M.init
  handle q s := ProbOracleComp.simulate (extra B) ((M.handle q).run s)

/-- Lifting a local adversary past the party port commutes with adding an unused setup. -/
theorem lift (B : Q → Type) (A : Machine (netSpec NQ NR) (netSpec AQ AR))
    (Z : ProbOracleComp (execSpec n In Out AQ AR) α) :
    (gLiftAdversary (n := n) (In := In) (Out := Out) (extend B A)).link
      (ProbOracleComp.simulate (extra B) Z) =
    ProbOracleComp.simulate (extra B)
      ((liftAdversary (n := n) (In := In) (Out := Out) A).link Z) := by
  refine Machine.link_simulate_left
    (gLiftAdversary (n := n) (In := In) (Out := Out) (extend B A))
    (liftAdversary (n := n) (In := In) (Out := Out) A) id (extra B) (extra B)
    (id_map _).symm ?_ Z
  intro q s
  refine Eq.trans ?_ (id_map _).symm
  rcases q with p | a <;> erw [extra, Machine.runFrom_query]
  · change (_ >>= fun x => pure (x, s)) = ProbOracleComp.simulate _ (_ >>= fun x => pure (x, s))
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      ProbOracleComp.simulate_pure]
    rfl
  · change liftNetWithG (n := n) (In := In) (Out := Out)
        (ProbOracleComp.simulate (extra B) ((A.handle a).run s)) =
      ProbOracleComp.simulate (extra B)
        (Machine.liftRightProgram (partySpec n In Out) ((A.handle a).run s))
    unfold liftNetWithG Machine.liftRightProgram ProbOracleComp.simulate
    simp only [OracleComp.substitute_eq_interpret, OracleComp.interpret_interpret]
    congr 1
    funext q
    cases q <;> rfl

/-- No access for any caller. -/
@[expose] def emptySetup : GlobalSetup OracleSpec.empty := fun _ => Machine.id OracleSpec.empty

/-- Embed a plain adversary into the `B`-global-setup model without querying `B`. -/
@[expose] def adversary (B : Q → Type) (A : Adversary n AQ AR NQ NR) :
    GlobalAdversary n AQ AR NQ NR B :=
  fun k C => extend B (A k C)

/-- Embed a plain environment into the `B`-global-setup model without querying `B`. -/
@[expose] def environment (B : Q → Type) (Z : Environment n In Out AQ AR) :
    GlobalEnvironment n In Out AQ AR B :=
  fun k z => ProbOracleComp.simulate (extra B) (Z k z)

/-- Embedding the plain dummy adversary into any global setup interface yields `gDummyAdversary`. -/
@[simp] theorem adversary_dummyAdversary (B : Q → Type) :
    adversary B (dummyAdversary n NQ NR) = gDummyAdversary n NQ NR B := by
  funext κ C
  dsimp only [adversary, extend, dummyAdversary, gDummyAdversary, Machine.id]
  congr 1 with q s : 2

/-- Equality of the probabilistic programs, before taking their output distributions. -/
theorem globalExec_empty (π : Protocol n In Out NQ NR)
    (A : ExecAdversary n In Out NQ NR AQ AR) (C : Finset (Fin n))
    (Z : Environment n In Out AQ AR) (κ : ℕ) (z : List Bool) :
    GlobalExec emptySetup π (adversary OracleSpec.empty A) C (environment OracleSpec.empty Z) κ z =
      exec π A C Z κ z := by
  unfold GlobalExec emptySetup gExecMachine adversary environment exec execMachine Machine.run
  rw [Machine.link_comp, Machine.link_id, Machine.link_comp, lift, share, Machine.link_comp]
  rfl

end Cslib.Crypto.Protocols.UC.Ambient
