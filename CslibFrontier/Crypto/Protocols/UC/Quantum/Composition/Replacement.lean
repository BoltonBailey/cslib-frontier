/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Simulator
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Security
import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Exchange
import CslibFrontier.Crypto.Protocols.UC.Quantum.Worlds

/-!
# Single-child replacement in call-bounded quantum UC

This is a local composition result for static corruption. Both children have
the same party interface. Their network interfaces and private registers may differ.
The environment can choose its initial quantum advice and make adaptive calls.
The argument adapts the classical UC composition proof to the quantum machines
of this library.

## Main results

* `qExec_compose_dummy` and `qExec_compose_hybridSim` absorb the outer protocol
  into the environment in the real and ideal executions, respectively.
* `QEmulatesWithin.compose` replaces one child under finite wire loans. It charges
  the adversary and the outer protocol to the environment's total call budget.
* `QRealizesWithin.compose` specializes replacement to an ideal child.
  `QRealizesWithin.compose_trans` then applies a realization of the parent.

We choose the child simulator against the dummy before fixing the outer adversary.
The composed simulator depends on that adversary and works for every corruption set,
environment, security parameter and auxiliary input. The simulator budget bounds
initialization and each activation separately. A port
call, a private sample and a device operation each cost one call, regardless of
the unitary or measurement. There is no bound on local computation time.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type} {LS : ℕ → Fin n × SubIn → Type}
  {L₁ : ℕ → NQ₁ → Type} {L₂ : ℕ → NQ₂ → Type} {O O₁ O₂ : ℕ → Type}
  [∀ k, Wires (O k)] [∀ k, Wires (O₁ k)] [∀ k, Wires (O₂ k)]

/-- In the real execution the child dummy receives the absorbed outer test. -/
theorem qExec_compose_dummy
    (ρ : QHybridProtocol n In Out NetQ NetR SubIn SubOut O LS LP LN)
    (π : QProtocol n SubIn SubOut NQ₁ NR₁ O₁ LS L₁) (C : Finset (Fin n))
    (Z : QEnvironment n In Out (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)) LP
      (fun k => Sum.elim (LP k) (Sum.elim (LN k) (Sum.elim (LS k) (L₁ k)))))
    (k : ℕ) (z : List Bool) :
    qExec (QProtocol.compose ρ π) (qDummyAdversary n _ _ _) C Z k z =
      qExec π (qDummyAdversary n _ _ _) C (qAbsorbHybrid C ρ Z) k z := by
  rw [qExec_dummyAdversary, qExec_dummyAdversary]
  unfold QProtocol.compose
  rw [QMachine.routeCorrupt_comp]
  exact QMachine.run_comp _ _ _ _

/-- The ideal execution uses exactly the same absorbed test, independently of the simulator. -/
theorem qExec_compose_hybridSim
    (ρ : QHybridProtocol n In Out NetQ NetR SubIn SubOut O LS LP LN)
    (φ : QProtocol n SubIn SubOut NQ₂ NR₂ O₂ LS L₂)
    (S : QExecAdversary n SubIn SubOut NQ₂ NR₂ (RoutedNetQ n SubIn NQ₁)
      (RoutedNetR SubOut NR₁) LS L₂ (fun k => Sum.elim (LS k) (L₁ k))) (C : Finset (Fin n))
    (Z : QEnvironment n In Out (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)) LP
      (fun k => Sum.elim (LP k) (Sum.elim (LN k) (Sum.elim (LS k) (L₁ k)))))
    (k : ℕ) (z : List Bool) :
    qExec (QProtocol.compose ρ φ) (qHybridSim LP LN Out NetR S) C Z k z =
      qExec φ S C (qAbsorbHybrid C ρ Z) k z := by
  unfold qExec
  rw [qExecMachine_compose_run]
  refine (QMachine.hybrid_swap_run C (ρ k C) (S k C) ((φ k C).routeCorrupt C)
    (Z k z) (Z.init k z)).trans ?_
  rw [QMachine.run_comp_assoc]
  exact QMachine.run_comp _ _ _ _

open scoped NNReal

/-- A routed port lends the wires of its selected branch, which form a finite type. -/
local instance finiteLendSum {A B : Type} {L : A → Type} {R : B → Type}
    [∀ a, Finite (L a)] [∀ b, Finite (R b)] (q : A ⊕ B) : Finite (Sum.elim L R q) := by
  cases q with
  | inl a => exact inferInstanceAs (Finite (L a))
  | inr b => exact inferInstanceAs (Finite (R b))

variable
  [∀ k p, Finite (LP k p)] [∀ k q, Finite (LN k q)] [∀ k p, Finite (LS k p)]
  [∀ k q, Finite (L₁ k q)] [∀ k q, Finite (L₂ k q)]
  {ρ : QHybridProtocol n In Out NetQ NetR SubIn SubOut O LS LP LN}
  {π : QProtocol n SubIn SubOut NQ₁ NR₁ O₁ LS L₁}
  {pρ g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}

/-- Call-bounded emulation is preserved by replacing one child under finite wire loans.
The children may differ in network requests, replies, network loans and private registers. -/
theorem QEmulatesWithin.compose
    {φ : QProtocol n SubIn SubOut NQ₂ NR₂ O₂ LS L₂}
    (hρ : ρ.PolyBounded pρ) (h : QEmulatesWithin π φ g ε) :
    QEmulatesWithin (QProtocol.compose ρ π) (QProtocol.compose ρ φ)
      (compSimPoly (g.comp (Polynomial.X + 1) + 1))
      (fun pA pZ => ε 1 (absorbPoly (absorbPoly pZ pA) pρ)) := by
  obtain ⟨S, pS, hS, hcost, hchild⟩ :=
    h _ _ _ (qDummyAdversary n _ _ (fun k => Sum.elim (LS k) (L₁ k))) 1
      (qDummyAdversary_polyBounded n _ _ _)
  let d := g.comp (Polynomial.X + 1) + 1
  have hD : (qHybridSim LP LN Out NetR S).PolyBounded d :=
    qHybridSim_polyBounded LP LN Out NetR (hS.mono hcost.le_eval_comp)
  intro AdvQ AdvR LA _ A pA hA
  refine ⟨qCompSim (qHybridSim LP LN Out NetR S) A, pA * (d + 1) + d,
    qCompSim_polyBounded hD hA, simPolyBound_compSim d pA, ?_⟩
  intro C Z pZ hZ k z
  have htest := qAbsorbHybrid_polyBounded C hρ (qAbsorbAdversary_polyBounded C hA hZ)
  have bound := hchild C _ _ htest k z
  unfold qAdvantage at bound ⊢
  rw [qExec_eq_exec_dummy _ A, qExec_compSim, qExec_compose_dummy, qExec_compose_hybridSim]
  exact bound

/-- If the child realizes an ideal functionality, the composed protocol emulates
the parent with that ideal child at the stated call budgets. -/
theorem QRealizesWithin.compose
    {F : QIdealFunctionality n SubIn SubOut NQ₂ NR₂ LS L₂}
    (hρ : ρ.PolyBounded pρ) (h : QRealizesWithin π F g ε) :
    QEmulatesWithin (QProtocol.compose ρ π) (QProtocol.compose ρ F.toQProtocol)
      (compSimPoly (g.comp (Polynomial.X + 1) + 1))
      (fun pA pZ => ε 1 (absorbPoly (absorbPoly pZ pA) pρ)) :=
  QEmulatesWithin.compose hρ h

/-- Call-bounded realization of the parent with an ideal child carries over to the
real child. Evaluate the second error at the intermediate simulator budget. -/
theorem QRealizesWithin.compose_trans {GQ GR : Type} {LG : ℕ → GQ → Type}
    [∀ k q, Finite (LG k q)]
    {F : QIdealFunctionality n SubIn SubOut NQ₂ NR₂ LS L₂}
    {G : QIdealFunctionality n In Out GQ GR LP LG}
    {g' : Polynomial ℕ} {ε' : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (hρ : ρ.PolyBounded pρ) (hπ : QRealizesWithin π F g ε)
    (hG : QRealizesWithin (QProtocol.compose ρ F.toQProtocol) G g' ε') :
    QRealizesWithin (QProtocol.compose ρ π) G
      (g'.comp (Polynomial.X + compSimPoly (g.comp (Polynomial.X + 1) + 1)))
      (fun pA pZ k => ε 1 (absorbPoly (absorbPoly pZ pA) pρ) k +
        ε' ((compSimPoly (g.comp (Polynomial.X + 1) + 1)).comp (Polynomial.X + pA)) pZ k) :=
  (QRealizesWithin.compose hρ hπ).trans hG

end Cslib.Crypto.Protocols.UC.Quantum
