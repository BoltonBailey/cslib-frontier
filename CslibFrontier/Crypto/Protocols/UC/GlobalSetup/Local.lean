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

Use the existing global execution with no setup requests. Only the adversary and environment
need to inject their calls. A plain protocol already imports the empty interface.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Ambient

variable {n : ℕ} {In Out NQ NR AQ AR J Q α : Type} {I : J → Type} {B : Q → Type}

/-- Inject one query into the left summand. This is the query handler used by
`Machine.link_simulate_left` when the new setup port is unused. -/
@[expose] def extra (B : Q → Type) (j : J) : ProbOracleComp (I ⊕ₒ B) (I j) :=
  ProbOracleComp.query (spec := I ⊕ₒ B) (.inl j)

/-- Re-exporting a setup is invisible to programs that never use the new port. -/
private theorem share (P : Machine B I) (Z : ProbOracleComp I α) :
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
private theorem lift (B : Q → Type) (A : Machine (netSpec NQ NR) (netSpec AQ AR))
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

/-- The local adversary in the ambient execution. -/
@[expose] def adversary (A : ExecAdversary n In Out NQ NR AQ AR) :
    GlobalExecAdversary n In Out NQ NR AQ AR OracleSpec.empty :=
  fun k C => extend OracleSpec.empty (A k C)

/-- The local environment in the ambient execution. -/
@[expose] def environment (Z : Environment n In Out AQ AR) :
    GlobalEnvironment n In Out AQ AR OracleSpec.empty :=
  fun k z => ProbOracleComp.simulate (extra OracleSpec.empty) (Z k z)

/-- Equality of the probabilistic programs, before taking their output distributions. -/
theorem globalExec_empty (π : Protocol n In Out NQ NR)
    (A : ExecAdversary n In Out NQ NR AQ AR) (C : Finset (Fin n))
    (Z : Environment n In Out AQ AR) (κ : ℕ) (z : List Bool) :
    GlobalExec emptySetup π (adversary A) C (environment Z) κ z = exec π A C Z κ z := by
  unfold GlobalExec emptySetup gExecMachine adversary environment exec execMachine Machine.run
  rw [Machine.link_comp, Machine.link_id, Machine.link_comp, lift, share, Machine.link_comp]
  rfl

end Cslib.Crypto.Protocols.UC.Ambient
