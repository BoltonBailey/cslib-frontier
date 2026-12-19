/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate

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

@[simp] theorem passRight_handle_inl (M : QMachine O (Sum.elim LL LR) (L ⊕ₒ R) LE E) (q : ιE) :
    M.passRight.handle (.inl q) = M.handle q :=
  rfl

@[simp] theorem passRight_handle_inr (M : QMachine O (Sum.elim LL LR) (L ⊕ₒ R) LE E)
    (i : ιR) (s : M.passRight.State) :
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
        (ProbOracleComp.simulate (wireMap g) p) := by
  rw [ProbOracleComp.simulate_simulate, ProbOracleComp.simulate_simulate]
  refine congrArg (fun h => ProbOracleComp.simulate h p) (funext fun q => ?_)
  rcases q with op | ⟨nq | i, e⟩ <;>
    exact (ProbOracleComp.simulate_query _ _).trans (ProbOracleComp.simulate_query _ _).symm

private theorem gLiftAdversary_below_runFrom {Lw V β : Type}
    (D : QMachine OD (Sum.elim LN₂ LG) (netSpec NetQ₂ NetR₂ ⊕ₒ GSpec) LN₁
      (netSpec NetQ₁ NetR₁)) (ρ : (OA ⊕ OD) ⊕ Lw ↪ V)
    (X : ProbOracleComp (QPorts (OA ⊕ Lw) (Sum.elim LN₁ LG) (netSpec NetQ₁ NetR₁ ⊕ₒ GSpec)) β)
    (s : D.State) :
    ((D.gLiftAdversary (LP := LP) (Out := Out)).below OA ρ).runFrom
        (ProbOracleComp.simulate liftNetImportsWithG X) s =
      ProbOracleComp.simulate liftNetImportsWithG ((D.passRight.below OA ρ).runFrom X s) := by
  refine (Machine.runFrom_simulate_left ((D.gLiftAdversary (LP := LP) (Out := Out)).below OA ρ)
    (D.passRight.below OA ρ) _root_.id liftNetImportsWithG liftNetImportsWithG
    (fun q s => ?_) X s).trans (id_map _)
  rcases q with op | ⟨j | i, f⟩ <;> refine (Machine.runFrom_query _ _ _).trans ?_
  · refine (below_handle_inl _ _ _ _ _).trans ?_
    rw [below_handle_inl, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]
    exact (id_map _).symm
  · exact (wireMap_liftNetImportsWithG _ _).trans (id_map _).symm
  · rfl

/-- Lift the composed adversary, or lift each adversary before composing them.
Both constructions forward the same wires to the same setup. -/
theorem gLiftAdversary_comp
    (A : QMachine OA (Sum.elim LN₁ LG) (netSpec NetQ₁ NetR₁ ⊕ₒ GSpec) LAdv (netSpec AdvQ AdvR))
    (D : QMachine OD (Sum.elim LN₂ LG) (netSpec NetQ₂ NetR₂ ⊕ₒ GSpec) LN₁
      (netSpec NetQ₁ NetR₁)) :
    (A.comp D.passRight).gLiftAdversary (LP := LP) (Out := Out) =
      A.gLiftAdversary.comp D.gLiftAdversary := by
  have key : ∀ q (s : A.State × D.State),
      (((A.comp D.passRight).gLiftAdversary (LP := LP) (Out := Out)).handle q).run s =
        (((A.gLiftAdversary (LP := LP) (Out := Out)).comp D.gLiftAdversary).handle q).run s := by
    rintro ((p | a) | i) s
    · erw [gLiftAdversary_handle_party]
    · erw [gLiftAdversary_handle_adv, comp_handle_run_below, comp_handle_run_below,
        gLiftAdversary_handle_adv, ProbOracleComp.simulate_map, gLiftAdversary_below_runFrom]
      rfl
    · erw [gLiftAdversary_handle_setup]
  exact congrArg (QMachine.mk (A.comp D.passRight).State (A.comp D.passRight).init)
    (funext fun q => funext (key q))

end Cslib.Crypto.Protocols.UC.Quantum.QMachine
