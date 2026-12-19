/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Live.Deployment
import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Live.Exchange
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate

/-!
# Paired executions for quantum subroutine replacement

An outer protocol reserves setup positions `E` and a child reserves `D`.
Disjointness lets the outer protocol run inside the child's environment.
The environment retains its advice and gains a zero-initialized register for
the outer protocol. Requests from the outer protocol still name positions
in `E`. The environment keeps its original origins.

* `absorbHybrid` constructs this environment. `bindEnv_absorbHybrid` shows
  that installing caller identities commutes with the construction.
* `exec_deploy_dummy` moves the outer protocol into the environment when
  the composite runs with the dummy adversary.
* `exec_deploy_lifted` does the same when the child simulator is lifted
  to the composite network.
* `exec_pair_deploy` first absorbs the external adversary. The two resulting
  child executions use one environment, including its initial state.

The last equality compares two pairs of output distributions pointwise in
the security parameter and auxiliary input. It imposes no resource bounds.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.Live

open Cslib.Quantum QMachine
open scoped Cslib.OracleSpec

section Routing

variable {G H J K O : Type} {LG B : G → Type} {LJ A : J → Type} {LK E : K → Type}

private theorem link_bindRight {W α : Type} (r : H → G)
    (M : QMachine O (Sum.elim LJ (fun i => LG (r i))) (A ⊕ₒ (fun i => B (r i))) LK E)
    (Z : ProbOracleComp (QPorts W (Sum.elim LK (fun i => LG (r i)))
      (E ⊕ₒ (fun i => B (r i)))) α) :
    (((GlobalPort.bindRight LG B r M).passRight).host W).link
        (ProbOracleComp.simulate (GlobalPort.onRight (B := B) (L := LG) LK E r) Z) =
      ProbOracleComp.simulate (GlobalPort.onRight (B := B) (L := LG) LJ A r)
        ((M.passRight.host W).link Z) := by
  refine Machine.link_simulate_left ((GlobalPort.bindRight LG B r M).passRight.host W)
    (M.passRight.host W) id (GlobalPort.onRight (B := B) (L := LG) _ _ r)
    (GlobalPort.onRight (B := B) (L := LG) _ _ r) (id_map _).symm ?_ Z
  intro q s
  refine Eq.trans ?_ (id_map _).symm
  rcases q with op | ⟨j | g, e⟩
  · erw [GlobalPort.onRight, Machine.runFrom_query, host_handle_inl, host_handle_inl,
      ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]
    rfl
  · erw [GlobalPort.onRight, Machine.runFrom_query, host_handle_inr, host_handle_inr,
      passRight_handle_inl, passRight_handle_inl]
    exact GlobalPort.onRight_wireMap (B := B) (L := LG) (E := A) (K := LJ) r _ ((M.handle j).run s)
  · erw [GlobalPort.onRight, Machine.runFrom_query, host_handle_inr, host_handle_inr,
      passRight_handle_inr, passRight_handle_inr,
      ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]

end Routing

open Cslib.Crypto.Protocols.UC.GlobalPort
open GlobalPort

variable {n : ℕ} {I Q : Type} {B : Q → Type} {LG : ℕ → Q → Type}
  {D E : Set I} {owner : I → Option (Fin n)}
  {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type} {LS : ℕ → Fin n × SubIn → Type}
  {L₁ : ℕ → NQ₁ → Type} {L₂ : ℕ → NQ₂ → Type} {O O₁ O₂ : ℕ → Type}

variable [∀ k, Wires (O k)]

/-- Run the outer protocol inside the environment. Its private register starts at zero.
The original setup calls keep their origins and the wrapper uses only its own reservation. -/
@[expose] noncomputable def absorbHybrid (hd : Disjoint D E)
    (ρ : Hybrid E LG B LP LN LS O Out NetR SubOut)
    (C : Finset (Fin n))
    (Z : QGlobalEnvironment n In Out (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))
      (fun k => Inside (outside (D ∪ E) owner C) (LG k)) (Inside (outside (D ∪ E) owner C) B)
      LP (fun k => Sum.elim (LP k) (Sum.elim (LN k) (Sum.elim (LS k) (L₁ k))))) :
    QGlobalEnvironment n SubIn SubOut (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (fun k => Inside (outside D owner C) (LG k)) (Inside (outside D owner C) B)
      LS (fun k => Sum.elim (LS k) (L₁ k)) where
  Reg k := Z.Reg k ⊕ O k
  init k z := zeroExtend (Z.init k z) (Wires.card (O k))
  prog k z := ((((wrap (Sum.elim (LS k) (L₁ k)) NR₁
    (Inside (outside D owner C) (LG k)) (Inside (outside D owner C) B) (sibling hd owner C)
    (ρ k C)).routeCorrupt C).passRight).host (Z.Reg k)).link
      (ProbOracleComp.simulate (GlobalPort.onRight (B := Inside (outside D owner C) B)
        (L := Inside (outside D owner C) (LG k)) _ _
        (Prod.map (Set.inclusion (outside_union_subset D E owner C)) id)) (Z k z))

/-- Installing origins before or after absorbing the outer protocol gives the same program. -/
theorem bindEnv_absorbHybrid (hd : Disjoint D E)
    (ρ : Hybrid E LG B LP LN LS O Out NetR SubOut)
    (C : Finset (Fin n))
    (Z : QGlobalEnvironment n In Out (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))
      (fun k => Inside (outside (D ∪ E) owner C) (LG k)) (Inside (outside (D ∪ E) owner C) B)
      LP (fun k => Sum.elim (LP k) (Sum.elim (LN k) (Sum.elim (LS k) (L₁ k)))))
    (k : ℕ) (z : List Bool) :
    GlobalPort.bindEnv (LG := LG) (B := B) (outside D owner C) (absorbHybrid hd ρ C Z) k z =
      ((((wrap (Sum.elim (LS k) (L₁ k)) NR₁ (Stamped I (LG k)) (Stamped I B) (inside E)
        (ρ k C)).routeCorrupt C).passRight).host (Z.Reg k)).link
          (GlobalPort.bindEnv (LG := LG) (B := B) (outside (D ∪ E) owner C) Z k z) := by
  simp only [GlobalPort.bindEnv, absorbHybrid, GlobalPort.stamp]
  erw [← link_bindRight, GlobalPort.bindRight, GlobalPort.simulatePorts_routeCorrupt,
    ← GlobalPort.bindRight, bindRight_wrap, GlobalPort.onRight_onRight]
  rfl

variable [∀ k, Wires (O₁ k)] [∀ k, Wires (O₂ k)]

/-- With a dummy adversary the outer protocol can run inside the child’s environment. -/
theorem exec_deploy_dummy (hd : Disjoint D E)
    (G : QGlobalSetup (fun k => Stamped I (LG k)) (Stamped I B))
    (ρ : Hybrid E LG B LP LN LS O Out NetR SubOut)
    (π : QGlobalProtocol n SubIn SubOut NQ₁ NR₁ (fun k => Inside D (LG k)) (Inside D B) O₁ LS L₁)
    (C : Finset (Fin n))
    (Z : QGlobalEnvironment n In Out (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))
      (fun k => Inside (outside (D ∪ E) owner C) (LG k)) (Inside (outside (D ∪ E) owner C) B)
      LP (fun k => Sum.elim (LP k) (Sum.elim (LN k) (Sum.elim (LS k) (L₁ k)))))
    (k : ℕ) (z : List Bool) :
    GlobalPort.exec G (deploy ρ π) (dummy (D ∪ E) owner LG B LP
      (fun k => Sum.elim (LN k) (Sum.elim (LS k) (L₁ k)))) C Z k z =
    GlobalPort.exec G π (dummy D owner LG B LS L₁) C (absorbHybrid hd ρ C Z) k z := by
  rw [exec_dummy, exec_dummy, bindEnv_absorbHybrid, front_deploy]
  exact (QMachine.run_comp_assoc _ _ _ _ _).trans (QMachine.run_comp _ _ _ _)

/-- Moving the outer protocol into the environment leaves the child simulator in place. -/
theorem exec_deploy_lifted (hd : Disjoint D E)
    (G : QGlobalSetup (fun k => Stamped I (LG k)) (Stamped I B))
    (ρ : Hybrid E LG B LP LN LS O Out NetR SubOut)
    (φ : QGlobalProtocol n SubIn SubOut NQ₂ NR₂ (fun k => Inside D (LG k)) (Inside D B) O₂ LS L₂)
    (S : ScopedAdv n D owner SubIn SubOut NQ₂ NR₂ (RoutedNetQ n SubIn NQ₁)
      (RoutedNetR SubOut NR₁) LG B LS L₂ (fun k => Sum.elim (LS k) (L₁ k)))
    (C : Finset (Fin n))
    (Z : QGlobalEnvironment n In Out (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))
      (fun k => Inside (outside (D ∪ E) owner C) (LG k)) (Inside (outside (D ∪ E) owner C) B)
      LP (fun k => Sum.elim (LP k) (Sum.elim (LN k) (Sum.elim (LS k) (L₁ k)))))
    (k : ℕ) (z : List Bool) :
    GlobalPort.exec G (deploy ρ φ) (lifted E LP LN Out NetR S) C Z k z =
    GlobalPort.exec G φ S C (absorbHybrid hd ρ C Z) k z := by
  let Y := GlobalPort.bindEnv (LG := LG) (B := B) (outside (D ∪ E) owner C) Z
  let T := GlobalPort.bindEnv (LG := LG) (B := B) (outside D owner C) (absorbHybrid hd ρ C Z)
  change (((outer (lifted E LP LN Out NetR S) C k).comp (front (deploy ρ φ) C k)).comp
    (G k)).run (Y k z) (Z.init k z) =
    (((outer S C k).comp (front φ C k)).comp (G k)).run (T k z) ((absorbHybrid hd ρ C Z).init k z)
  unfold T outer
  rw [routeAccess_lifted, front_deploy, bindEnv_absorbHybrid]
  erw [QMachine.run_comp_assoc, QMachine.run_comp, QMachine.run_comp_assoc,
    ← QMachine.run_comp, ← QMachine.run_comp_assoc]
  refine (exchange_run (f := inside E) (g := install (access D owner C))
    (LG := Stamped I (LG k)) (B := Stamped I B) C (ρ k C) (S.machine k C)
    ((front φ C k).comp (G k)) (Y k z) (Z.init k z)).trans ?_
  erw [QMachine.run_comp_assoc, QMachine.run_comp]
  exact (run_comp_assoc _ _ _ _ _).symm

variable {AQ AR : Type} {LA : ℕ → AQ → Type}

/-- Absorb the adversary and outer protocol once for both executions. -/
theorem exec_pair_deploy (hd : Disjoint D E)
    (G : QGlobalSetup (fun k => Stamped I (LG k)) (Stamped I B))
    (ρ : Hybrid E LG B LP LN LS O Out NetR SubOut)
    (π : QGlobalProtocol n SubIn SubOut NQ₁ NR₁ (fun k => Inside D (LG k)) (Inside D B) O₁ LS L₁)
    (φ : QGlobalProtocol n SubIn SubOut NQ₂ NR₂ (fun k => Inside D (LG k)) (Inside D B) O₂ LS L₂)
    (S : ScopedAdv n D owner SubIn SubOut NQ₂ NR₂ (RoutedNetQ n SubIn NQ₁)
      (RoutedNetR SubOut NR₁) LG B LS L₂ (fun k => Sum.elim (LS k) (L₁ k)))
    (A : ScopedAdv n (D ∪ E) owner In Out (NetQ ⊕ RoutedNetQ n SubIn NQ₁)
      (NetR ⊕ RoutedNetR SubOut NR₁) AQ AR LG B LP
      (fun k => Sum.elim (LN k) (Sum.elim (LS k) (L₁ k))) LA)
    (C : Finset (Fin n))
    (Z : QGlobalEnvironment n In Out AQ AR
      (fun k => Inside (outside (D ∪ E) owner C) (LG k)) (Inside (outside (D ∪ E) owner C) B)
      LP LA)
    (k : ℕ) (z : List Bool) :
    (GlobalPort.exec G (deploy ρ π) A C Z k z,
      GlobalPort.exec G (deploy ρ φ) (GlobalPort.compSim A (lifted E LP LN Out NetR S)) C Z k z) =
    (GlobalPort.exec G π (dummy D owner LG B LS L₁) C
      (absorbHybrid hd ρ C (GlobalPort.absorbAdversary A C Z)) k z,
      GlobalPort.exec G φ S C
        (absorbHybrid hd ρ C (GlobalPort.absorbAdversary A C Z)) k z) := by
  rw [exec_pair_eq_dummy]
  exact Prod.ext (exec_deploy_dummy hd G ρ π C _ k z)
    (exec_deploy_lifted hd G ρ φ S C _ k z)

end Cslib.Crypto.Protocols.UC.Quantum.Live
end
