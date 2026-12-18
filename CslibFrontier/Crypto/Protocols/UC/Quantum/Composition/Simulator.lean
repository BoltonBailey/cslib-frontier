/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.ImportedCalls
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT

/-!
# Simulator and call bounds for local quantum subroutine replacement

The simulator for a child protocol handles calls on the child network. The enclosing
simulator forwards calls to the outer party and network ports. The forwarding branches
need one call even when the child simulator has budget zero.

A machine budget bounds initialization and each activation separately. An environment
budget bounds the total calls in its program for each input. Each port call, private
sample or device operation counts as one call, even for an arbitrary unitary or a
measurement. These bounds leave computation time unrestricted.

## Main definitions

* `liftChild` embeds a child query in the routed network and preserves its wire loan.
* `qHybridSimMachine` combines the two forwarding branches with the child simulator.
* `qHybridSim` lifts this machine to a simulator family.
* `qAbsorbHybrid` runs the outer protocol in the environment with a fresh register
  beside the original advice.

## Main results

* `qDummyAdversary_polyBounded` bounds the dummy by one call.
* `qCompSim_polyBounded` bounds attachment of an adversary to a simulator.
* `ImportedBound.qHybridSimMachine` counts only imported calls, with bound `max m 1`.
* `qHybridSim_polyBounded` allows one extra call for forwarding.
* `qAbsorbAdversary_polyBounded` and `qAbsorbHybrid_polyBounded` bound the total
  environment cost of each absorption using `absorbPoly`.

Execution equivalence and the composition theorem are separate steps.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum

section Machine

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
  {LP : Fin n × In → Type} {LN : NetQ → Type}
  {L₁ : RoutedNetQ n SubIn NQ₁ → Type} {L₂ : RoutedNetQ n SubIn NQ₂ → Type}
  {D : Type}

/-- Embed a child simulator's queries in the routed network of a composition. -/
@[expose] def liftChild {V : Type} (LP : Fin n × In → Type) (LN : NetQ → Type)
    (Out NetR : Type) :
    (q : QOp V ⊕ (Σ j, L₂ j ↪ V)) →
      ProbOracleComp (QPorts V (Sum.elim LP (Sum.elim LN L₂))
        (netSpec (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
          (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂))))
        ((QPorts V L₂ (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))) q)
  | .inl op => ProbOracleComp.query (spec := QPorts V (Sum.elim LP (Sum.elim LN L₂))
      (netSpec (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
        (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂)))) (.inl op)
  | .inr ⟨j, e⟩ => subReply <$> ProbOracleComp.query
      (spec := QPorts V (Sum.elim LP (Sum.elim LN L₂))
        (netSpec (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
          (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂)))) (.inr ⟨.inr (.inr j), e⟩)

/-- Forward the outer ports and run the child simulator only on the child network. -/
@[expose] def qHybridSimMachine (LP : Fin n × In → Type) (LN : NetQ → Type) (Out NetR : Type)
    (S : QMachine D L₂ (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
      L₁ (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁))) :
    QMachine D (Sum.elim LP (Sum.elim LN L₂))
      (netSpec (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
        (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂))) (Sum.elim LP (Sum.elim LN L₁))
      (netSpec (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
        (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))) where
  State := S.State
  init := S.init
  handle
    | .inl p => StateT.lift (outerReply <$> ProbOracleComp.query
        (spec := QPorts (D ⊕ LP p) (Sum.elim LP (Sum.elim LN L₂))
          (netSpec (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
            (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂))))
        (.inr ⟨.inl p, Function.Embedding.inr⟩))
    | .inr (.inl q) => StateT.lift (outerReply <$> ProbOracleComp.query
        (spec := QPorts (D ⊕ LN q) (Sum.elim LP (Sum.elim LN L₂))
          (netSpec (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
            (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂))))
        (.inr ⟨.inr (.inl q), Function.Embedding.inr⟩))
    | .inr (.inr j) => fun s => (fun x => (Sum.inr (Sum.inr x.1), x.2)) <$>
        ProbOracleComp.simulate (liftChild LP LN Out NetR) ((S.handle j).run s)

open OracleComp (IsCostBounded) in
/-- An outer request makes one imported call. A child request uses the child's bound
even if its computation makes private samples or device queries. -/
theorem ImportedBound.qHybridSimMachine
    {S : QMachine D L₂ (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
      L₁ (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁))}
    {m : ℕ} (h : ImportedBound S m) :
    ImportedBound (qHybridSimMachine LP LN Out NetR S) (max m 1) := by
  rintro (x | q | j) s
  case inr.inr =>
    erw [OracleComp.isCostBounded_map_iff]
    refine (portCost_simulate (handler := liftChild LP LN Out NetR) (h j s) ?_ ?_).mono
      (le_max_left _ _)
    · intro op
      rw [liftChild]
      exact IsCostBounded.query _
    · intro q e
      rw [liftChild, OracleComp.isCostBounded_map_iff]
      exact IsCostBounded.query _
  all_goals
    erw [StateT.run_lift, bind_pure_comp, OracleComp.isCostBounded_map_iff,
      OracleComp.isCostBounded_map_iff]
    exact (IsCostBounded.query _).mono (le_max_right _ _)

/-- Relabeling the child network adds no call, even for an activation with private samples. -/
private theorem liftChild_bound {V : Type} (LP : Fin n × In → Type) (LN : NetQ → Type)
    (Out NetR SubOut NR₂ : Type) (q : QOp V ⊕ (Σ j, L₂ j ↪ V)) :
    OracleComp.IsQueryBounded (liftChild (SubOut := SubOut) (NR₂ := NR₂) LP LN Out NetR q) 1 := by
  rcases q with op | ⟨j, e⟩
  · exact OracleComp.IsCostBounded.query _
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)

/-- The two relays need one call. The third branch uses the child simulator's own bound. -/
private theorem isBounded_qHybridSimMachine (LP : Fin n × In → Type) (LN : NetQ → Type)
    (Out NetR : Type)
    {S : QMachine D L₂ (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
      L₁ (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁))}
    {t : ℕ} (h : S.IsBounded t) :
    (qHybridSimMachine LP LN Out NetR S).IsBounded (t + 1) := by
  refine ⟨h.1.mono (Nat.le_succ t), fun q s => ?_⟩
  rcases q with p | q | j
  · exact (ProbOracleComp.isQueryBounded_run_lift_map_query _ _ s).mono (Nat.le_add_left 1 t)
  · exact (ProbOracleComp.isQueryBounded_run_lift_map_query _ _ s).mono (Nat.le_add_left 1 t)
  · dsimp only [qHybridSimMachine, StateT.run]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((ProbOracleComp.isQueryBounded_simulate_withSamples
        (liftChild_bound LP LN Out NetR SubOut NR₂) (h.2 j s)).mono (Nat.le_succ t))

end Machine

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type} {LS : ℕ → Fin n × SubIn → Type}
  {L₁ : ℕ → NQ₁ → Type} {L₂ : ℕ → NQ₂ → Type} {O : ℕ → Type}

/-- The simulator depends on the outer interface and one child simulator. -/
@[expose] def qHybridSim (LP : ℕ → Fin n × In → Type) (LN : ℕ → NetQ → Type) (Out NetR : Type)
    (S : QExecAdversary n SubIn SubOut NQ₂ NR₂ (RoutedNetQ n SubIn NQ₁)
      (RoutedNetR SubOut NR₁) LS L₂ (fun k => Sum.elim (LS k) (L₁ k))) :
    QExecAdversary n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ₂)
      (NetR ⊕ RoutedNetR SubOut NR₂) (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)) LP
      (fun k => Sum.elim (LN k) (Sum.elim (LS k) (L₂ k)))
      (fun k => Sum.elim (LP k) (Sum.elim (LN k) (Sum.elim (LS k) (L₁ k)))) where
  Reg := S.Reg
  machine k C := qHybridSimMachine (LP k) (LN k) Out NetR (S k C)

/-- Absorb the routed outer protocol into the test, zero-extending its original advice. -/
@[expose] noncomputable def qAbsorbHybrid [∀ k, Wires (O k)] (C : Finset (Fin n))
    (ρ : QHybridProtocol n In Out NetQ NetR SubIn SubOut O LS LP LN)
    (Z : QEnvironment n In Out (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)) LP
      (fun k => Sum.elim (LP k) (Sum.elim (LN k) (Sum.elim (LS k) (L₁ k))))) :
    QEnvironment n SubIn SubOut (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      LS (fun k => Sum.elim (LS k) (L₁ k)) :=
  Z.link (O := O) (fun k C => (ρ k C).hybridWrap.routeCorrupt C) C

/-! ### Call bounds -/

variable {AdvQ AdvR : Type} {LA : ℕ → AdvQ → Type} {pA pD pZ pρ : Polynomial ℕ}

/-- The quantum dummy has budget one at every parameter and corruption set. -/
theorem qDummyAdversary_polyBounded (n : ℕ) (NetQ NetR : Type) (L : ℕ → NetQ → Type) :
    (qDummyAdversary n NetQ NetR L).PolyBounded 1 := fun k _ => by
  rw [Polynomial.eval_one]
  exact ⟨.pure () 1, fun _ s => ProbOracleComp.isQueryBounded_run_lift_query _ s⟩

/-- Attach an arbitrary adversary to a bounded simulator. -/
theorem qCompSim_polyBounded {ι : Type} {I : ι → Type} {LI : ℕ → ι → Type}
    {D : QAdversary n NetQ NetR I LI LN}
    {A : QAdversary n AdvQ AdvR (netSpec NetQ NetR) LN LA}
    (hD : D.PolyBounded pD) (hA : A.PolyBounded pA) :
    (qCompSim D A).PolyBounded (pA * (pD + 1) + pD) := fun k C => by
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one]
  exact (hA k C).comp (hD k C)

/-- Charge the initial sampler and the linked adversary's activations, including relays. -/
theorem qAbsorbAdversary_polyBounded (C : Finset (Fin n))
    {A : QAdversary n AdvQ AdvR (netSpec NetQ NetR) LN LA}
    {Z : QEnvironment n In Out AdvQ AdvR LP LA} (hA : A.PolyBounded pA) (hZ : Z.PolyBounded pZ) :
    (qAbsorbAdversary C A Z).PolyBounded (absorbPoly pZ pA) := fun k z => by
  rw [eval_absorbPoly]
  exact QMachine.isQueryBounded_host_link
    (QMachine.isBounded_liftRight (LP k) (partySpec n In Out) (hA k C)) (hZ k z)

/-- Lifting the simulator introduces at most one call per activation. -/
theorem qHybridSim_polyBounded (LP : ℕ → Fin n × In → Type) (LN : ℕ → NetQ → Type)
    (Out NetR : Type)
    {S : QExecAdversary n SubIn SubOut NQ₂ NR₂ (RoutedNetQ n SubIn NQ₁)
      (RoutedNetR SubOut NR₁) LS L₂ (fun k => Sum.elim (LS k) (L₁ k))}
    (hS : S.PolyBounded pD) :
    (qHybridSim LP LN Out NetR S).PolyBounded (pD + 1) := fun k C => by
  rw [Polynomial.eval_add, Polynomial.eval_one]
  exact isBounded_qHybridSimMachine _ _ _ _ (hS k C)

/-- Absorbing the routed wrapper gives the same polynomial as absorbing an adversary. -/
theorem qAbsorbHybrid_polyBounded [∀ k, Wires (O k)] (C : Finset (Fin n))
    {ρ : QHybridProtocol n In Out NetQ NetR SubIn SubOut O LS LP LN}
    {Z : QEnvironment n In Out (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)) LP
      (fun k => Sum.elim (LP k) (Sum.elim (LN k) (Sum.elim (LS k) (L₁ k))))}
    (hρ : ρ.PolyBounded pρ) (hZ : Z.PolyBounded pZ) :
    (qAbsorbHybrid C ρ Z).PolyBounded (absorbPoly pZ pρ) := fun k z => by
  rw [eval_absorbPoly]
  exact QMachine.isQueryBounded_host_link
    (QMachine.isBounded_routeCorrupt C (QMachine.isBounded_hybridWrap (hρ k C))) (hZ k z)

end Cslib.Crypto.Protocols.UC.Quantum
