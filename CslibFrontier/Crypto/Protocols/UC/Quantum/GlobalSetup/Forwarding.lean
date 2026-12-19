/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.Simulate

/-!
# Composing two adversaries with a shared setup

A simulator between an adversary and a protocol handles the adversary's network
calls. It must also let the adversary call the setup directly. `passRight` forwards
only the setup port, preserving both the simulator state and the ordered loan.
The related `shareRight` exposes every import.

## Main results

* `passRight_handle_inr` gives the forwarded query and resulting state.
* `gLiftAdversary_comp` lets us lift the two machines into a shared execution
  either before or after composition. The equality holds before running the
  protocol or choosing a setup.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.QMachine

section Forward

variable {ιL ιR ιE O : Type} {LL L : ιL → Type} {LR R : ιR → Type} {LE E : ιE → Type}

/-- Export the right import alongside the ordinary interface of a machine. Calls on
this port lend the caller's wires to the setup without invoking the machine. -/
@[expose] def passRight (M : QMachine O (Sum.elim LL LR) (L ⊕ₒ R) LE E) :
    QMachine O (Sum.elim LL LR) (L ⊕ₒ R) (Sum.elim LE LR) (E ⊕ₒ R) where
  State := M.State
  init := M.init
  handle
    | .inl e => M.handle e
    | .inr i => StateT.lift (ProbOracleComp.query
        (spec := QPorts (O ⊕ LR i) (Sum.elim LL LR) (L ⊕ₒ R))
        (.inr ⟨.inr i, Function.Embedding.inr⟩))

/-- Left-port calls on `passRight` delegate directly to the underlying machine. -/
@[simp] theorem passRight_handle_inl
    (M : QMachine O (Sum.elim LL LR) (L ⊕ₒ R) LE E) (q : ιE) :
    M.passRight.handle (.inl q) = M.handle q := rfl

/-- Right-port calls on `passRight` forward the query to the setup with unchanged state. -/
@[simp] theorem passRight_handle_inr
    (M : QMachine O (Sum.elim LL LR) (L ⊕ₒ R) LE E) (i : ιR) (s : M.passRight.State) :
    (M.passRight.handle (.inr i)).run s = (fun a => (a, s)) <$>
      ProbOracleComp.query (spec := QPorts (O ⊕ Sum.elim LE LR (.inr i)) (Sum.elim LL LR) (L ⊕ₒ R))
        (.inr ⟨.inr i, Function.Embedding.inr⟩) :=
  (StateT.run_lift _ _).trans (bind_pure_comp _ _)

end Forward

variable {n : ℕ} {In Out AdvQ AdvR NetQ₁ NetR₁ NetQ₂ NetR₂ ιG OA OD : Type}
  {LP : Fin n × In → Type} {LN₁ : NetQ₁ → Type} {LN₂ : NetQ₂ → Type}
  {LAdv : AdvQ → Type} {LG GSpec : ιG → Type}

private theorem wireMap_liftNetImportsWithG {V V' β : Type} (g : V ↪ V')
    (p : ProbOracleComp (QPorts V (Sum.elim LN₂ LG) (netSpec NetQ₂ NetR₂ ⊕ₒ GSpec)) β) :
    ProbOracleComp.simulate (wireMap g)
        (ProbOracleComp.simulate (liftNetImportsWithG (LP := LP) (Out := Out)) p) =
      ProbOracleComp.simulate (liftNetImportsWithG (LP := LP) (Out := Out))
        (ProbOracleComp.simulate (wireMap g) p) :=
  ProbOracleComp.simulate_simulate_congr _ _ _ _ p fun
    | .inl _ | .inr ⟨.inl _, _⟩ | .inr ⟨.inr _, _⟩ =>
        (ProbOracleComp.simulate_query _ _).trans (ProbOracleComp.simulate_query _ _).symm

private theorem gLiftAdversary_below_runFrom {Lw V β : Type}
    (D : QMachine OD (Sum.elim LN₂ LG) (netSpec NetQ₂ NetR₂ ⊕ₒ GSpec) LN₁
      (netSpec NetQ₁ NetR₁)) (ρ : (OA ⊕ OD) ⊕ Lw ↪ V)
    (X : ProbOracleComp (QPorts (OA ⊕ Lw) (Sum.elim LN₁ LG) (netSpec NetQ₁ NetR₁ ⊕ₒ GSpec)) β)
    (s : D.State) :
    ((D.gLiftAdversary (LP := LP) (Out := Out)).below OA ρ).runFrom
        (ProbOracleComp.simulate liftNetImportsWithG X) s =
      ProbOracleComp.simulate liftNetImportsWithG ((D.passRight.below OA ρ).runFrom X s) :=
  (Machine.runFrom_simulate_left ((D.gLiftAdversary (LP := LP) (Out := Out)).below OA ρ)
    (D.passRight.below OA ρ) _root_.id liftNetImportsWithG liftNetImportsWithG (fun
      | .inl _, _ => (Machine.runFrom_query _ _ _).trans ((below_handle_inl _ _ _ _ _).trans
          ((ProbOracleComp.simulate_map_query _ _ _).symm.trans (id_map _).symm))
      | .inr ⟨.inl _, _⟩, _ => (Machine.runFrom_query _ _ _).trans
          ((wireMap_liftNetImportsWithG _ _).trans (id_map _).symm)
      | .inr ⟨.inr _, _⟩, _ => (Machine.runFrom_query _ _ _).trans rfl) X s).trans (id_map _)

/-- Lift the composed adversary, or lift each adversary before composing them.
Both constructions forward the same wires to the same setup. -/
theorem gLiftAdversary_comp
    (A : QMachine OA (Sum.elim LN₁ LG) (netSpec NetQ₁ NetR₁ ⊕ₒ GSpec) LAdv (netSpec AdvQ AdvR))
    (D : QMachine OD (Sum.elim LN₂ LG) (netSpec NetQ₂ NetR₂ ⊕ₒ GSpec) LN₁
      (netSpec NetQ₁ NetR₁)) :
    (A.comp D.passRight).gLiftAdversary (LP := LP) (Out := Out) =
      A.gLiftAdversary.comp D.gLiftAdversary := by
  refine congrArg (QMachine.mk (A.comp D.passRight).State (A.comp D.passRight).init)
    (funext fun q => funext fun s => ?_)
  rcases q with (p | a) | i
  case inl.inr =>
    refine (gLiftAdversary_handle_adv (A.comp D.passRight) a s).trans
      (Eq.trans ?_ (comp_handle_run_below (A.gLiftAdversary (LP := LP) (Out := Out))
        D.gLiftAdversary (.inl (.inr a)) s).symm)
    rw [comp_handle_run_below, gLiftAdversary_handle_adv, ProbOracleComp.simulate_map]
    exact congrArg _ (gLiftAdversary_below_runFrom (LP := LP) (Out := Out) D _ _ s.2).symm
  all_goals
    first
      | refine (gLiftAdversary_handle_party (A.comp D.passRight) p s).trans
          (Eq.trans ?_ (comp_handle_run_below (A.gLiftAdversary (LP := LP) (Out := Out))
            D.gLiftAdversary (.inl (.inl p)) s).symm)
        rw [gLiftAdversary_handle_party]
      | refine (gLiftAdversary_handle_setup (A.comp D.passRight) i s).trans
          (Eq.trans ?_ (comp_handle_run_below (A.gLiftAdversary (LP := LP) (Out := Out))
            D.gLiftAdversary (.inr i) s).symm)
        rw [gLiftAdversary_handle_setup]
    rw [Machine.runFrom_map, Machine.runFrom_query]
    first | have hD := gLiftAdversary_handle_party (LP := LP) (Out := Out) D p s.2
          | have hD := gLiftAdversary_handle_setup (LP := LP) (Out := Out) D i s.2
    refine Eq.symm ((congrArg _ (congrArg _ ((below_handle_inr (D.gLiftAdversary (LP := LP)
      (Out := Out)) OA _ _ Function.Embedding.inr s.2).trans ((congrArg _ hD).trans
        (ProbOracleComp.simulate_map_query _ _ _))))).trans ?_)
    exact (Functor.map_map _ _ _).trans (Functor.map_map _ _ _)

end Cslib.Crypto.Protocols.UC.Quantum.QMachine
