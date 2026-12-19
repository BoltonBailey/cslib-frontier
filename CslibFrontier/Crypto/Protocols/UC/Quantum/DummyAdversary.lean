/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Execution
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Forward

/-!
# The quantum dummy adversary

`qDummyAdversary` forwards calls and their lent wires to the corruption-routed network port.
`qCompSim` runs an arbitrary adversary on top of a simulator for the dummy adversary.
`qExec_eq_exec_dummy` and `qExec_compSim` identify the two endpoints with executions against
the same absorbed environment. The identities hold for arbitrary initial environment states.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum

private theorem QMachine.forward_liftRight {ι ι' : Type} (L S : ι → Type) (L' S' : ι' → Type) :
    (forward L S).liftRight L' S' = forward (Sum.elim L' L) (S' ⊕ₒ S) := by
  refine congrArg (QMachine.mk Unit (pure ())) (funext fun q => ?_)
  cases q with
  | inl q => rfl
  | inr q =>
    funext s
    change Unit at s
    change ProbOracleComp.simulate (liftImports L' S')
      ((StateT.lift (ProbOracleComp.query (spec := QPorts (Empty ⊕ L q) L S)
        (.inr ⟨q, Function.Embedding.inr⟩)) : StateT Unit _ _).run s) =
      (StateT.lift (ProbOracleComp.query
        (spec := QPorts (Empty ⊕ L q) (Sum.elim L' L) (S' ⊕ₒ S))
        (.inr ⟨.inr q, Function.Embedding.inr⟩)) : StateT Unit _ _).run s
    simp only [StateT.run_lift, bind_pure_comp, ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_query, liftImports]
    rfl

/-- The quantum dummy adversary forwards every control query to the matching network port. -/
@[expose] def qDummyAdversary (n : ℕ) (NetQ NetR : Type) (L : ℕ → NetQ → Type) :
    QAdversary n NetQ NetR (netSpec NetQ NetR) L L where
  Reg _ := Empty
  machine k _ := QMachine.forward (L k) (netSpec NetQ NetR)

/-- Place an adversary in front of a simulator for its network port. The two machines keep their
private registers and communicate through the declared lending interface. -/
@[expose] def qCompSim {n : ℕ} {NetQ NetR AdvQ AdvR ι : Type} {I : ι → Type}
    {LI : ℕ → ι → Type} {LN : ℕ → NetQ → Type} {LA : ℕ → AdvQ → Type}
    (D : QAdversary n NetQ NetR I LI LN)
    (A : QAdversary n AdvQ AdvR (netSpec NetQ NetR) LN LA) :
    QAdversary n AdvQ AdvR I LI LA where
  Reg k := A.Reg k ⊕ D.Reg k
  machine k C := (A k C).comp (D k C)

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type} {O : ℕ → Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type} {LA : ℕ → AdvQ → Type}

/-- Running with the dummy adversary lets the environment access the routed protocol directly. -/
theorem qExec_dummyAdversary [∀ k, Wires (O k)] (π : QProtocol n In Out NetQ NetR O LP LN)
    (C : Finset (Fin n)) (Z : QEnvironment n In Out (RoutedNetQ n In NetQ)
      (RoutedNetR Out NetR) LP (fun k => Sum.elim (LP k) (LN k))) (k : ℕ) (z : List Bool) :
    qExec π (qDummyAdversary n _ _ _) C Z k z =
      ((π k C).routeCorrupt C).run (Z k z) (Z.init k z) := by
  unfold qExec qExecMachine
  change (((QMachine.forward _ _).liftRight (LP k) (partySpec n In Out)).comp
    ((π k C).routeCorrupt C)).run (Z k z) (Z.init k z) = _
  rw [QMachine.forward_liftRight]
  exact QMachine.forward_run _ _ _

/-- Running an arbitrary adversary is running the dummy adversary with the adversary absorbed
into the environment. -/
theorem qExec_eq_exec_dummy [∀ k, Wires (O k)] (π : QProtocol n In Out NetQ NetR O LP LN)
    (A : QExecAdversary n In Out NetQ NetR AdvQ AdvR LP LN LA) (C : Finset (Fin n))
    (Z : QEnvironment n In Out AdvQ AdvR LP LA) (k : ℕ) (z : List Bool) :
    qExec π A C Z k z = qExec π (qDummyAdversary n _ _ _) C (qAbsorbAdversary C A Z) k z := by
  rw [qExec_dummyAdversary]
  exact qExec_eq_run_qAbsorbAdversary π A C Z k z

/-- Running the attached simulator is running the core simulator against the absorbed
environment. The register reassociation preserves all caller and lent wires. -/
theorem qExec_compSim {NetQ' NetR' : Type} {LN' : ℕ → NetQ' → Type} [∀ k, Wires (O k)]
    (φ : QProtocol n In Out NetQ' NetR' O LP LN')
    (D : QExecAdversary n In Out NetQ' NetR' (RoutedNetQ n In NetQ) (RoutedNetR Out NetR)
      LP LN' (fun k => Sum.elim (LP k) (LN k)))
    (A : QExecAdversary n In Out NetQ NetR AdvQ AdvR LP LN LA) (C : Finset (Fin n))
    (Z : QEnvironment n In Out AdvQ AdvR LP LA) (k : ℕ) (z : List Bool) :
    qExec φ (qCompSim D A) C Z k z = qExec φ D C (qAbsorbAdversary C A Z) k z := by
  unfold qExec qExecMachine
  change ((((A k C).comp (D k C)).liftRight (LP k) (partySpec n In Out)).comp
    ((φ k C).routeCorrupt C)).run (Z k z) (Z.init k z) = _
  rw [QMachine.liftRight_comp, QMachine.run_comp_assoc]
  unfold qAbsorbAdversary QEnvironmentOn.link
  exact QMachine.run_comp ((A k C).liftRight (LP k) (partySpec n In Out))
    (((D k C).liftRight (LP k) (partySpec n In Out)).comp ((φ k C).routeCorrupt C))
    (Z k z) (Z.init k z)

end Cslib.Crypto.Protocols.UC.Quantum
