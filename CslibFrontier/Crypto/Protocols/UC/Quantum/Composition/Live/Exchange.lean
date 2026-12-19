/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Live.Machines
public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.Forwarding
public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.Authenticated
public import CslibFrontier.Crypto.Protocols.UC.Quantum.MachineEquivalence
import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Transport
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate

/-!
# Exchanging a child simulator and an outer protocol with a shared setup

The outer protocol and the child simulator have separate views of one setup.
Each machine relays calls handled by the other. They may also use the setup
during an activation. A direct setup call passes through both machines.

`exchange_run` proves that the two orders have the same output distribution
after attaching any common backend. The proof swaps the two private registers
and the classical states. The caller keeps its ordered loan and reference
system. The result applies to every static corruption set.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.Live

open Cslib.Quantum QMachine
open scoped Cslib.OracleSpec

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
  {LP : Fin n × In → Type} {LN : NetQ → Type} {LS : Fin n × SubIn → Type}
  {L₁ : RoutedNetQ n SubIn NQ₁ → Type} {L₂ : RoutedNetQ n SubIn NQ₂ → Type}
  {O D : Type}
  {G U T : Type} {LG B : G → Type}
  {f : U → G} {g : T → G}

variable {L β : Type}

private theorem below_outer (LS : Fin n × SubIn → Type)
    (S : QMachine D (Sum.elim L₂ LG)
      (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) ⊕ₒ B)
      L₁ (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)))
    (p : ProbOracleComp (QPorts (O ⊕ L) (Sum.elim LS (fun u => LG (f u)))
      (partySpec n SubIn SubOut ⊕ₒ (fun u => B (f u)))) β) (b : S.State) :
    ((S.gLiftAdversary (LP := LS) (Out := SubOut)).below O (Function.Embedding.refl _)).runFrom
      (ProbOracleComp.simulate (feed L₁ NR₁ LG B f) p) b =
    (fun x => (x, b)) <$> ProbOracleComp.simulate (wireMap compWires)
      (ProbOracleComp.simulate (feed L₂ NR₂ LG B f) p) := by
  rw [ProbOracleComp.simulate_simulate]
  refine Machine.runFrom_simulate_of_forward _ _ _ _ ?_ p
  rintro (op | ⟨j | u, e⟩) <;> refine (Machine.runFrom_query _ _ _).trans ?_
  · erw [below_handle_inl, ProbOracleComp.simulate_query]
    rfl
  · erw [below_handle_inr, gLiftAdversary_handle_party, ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_query]
  · erw [below_handle_inr, gLiftAdversary_handle_setup, ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_query]

private theorem routed_child (C : Finset (Fin n))
    (M : QMachine O (Sum.elim LS (fun u => LG (f u)))
      (partySpec n SubIn SubOut ⊕ₒ (fun u => B (f u))) (Sum.elim LP LN)
      (protocolSpec n In Out NetQ NetR))
    (j : RoutedNetQ n SubIn NQ₂) (a : M.State) :
    ((((wrap L₂ NR₂ LG B f M).routeCorrupt C).passRight.handle
      (.inl (.inr (.inr (.inr j))))).run a) =
    (fun r => (Sum.inr (Sum.inr r), a)) <$> ProbOracleComp.query
      (spec := QPorts (O ⊕ L₂ j) (Sum.elim (Sum.elim LS L₂) LG)
        (protocolSpec n SubIn SubOut (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) ⊕ₒ B))
      (.inr ⟨.inl (.inr j), Function.Embedding.inr⟩) := rfl

private theorem below_sim (C : Finset (Fin n))
    (M : QMachine O (Sum.elim LS (fun u => LG (f u)))
      (partySpec n SubIn SubOut ⊕ₒ (fun u => B (f u))) (Sum.elim LP LN)
      (protocolSpec n In Out NetQ NetR))
    (p : ProbOracleComp (QPorts (D ⊕ L) (Sum.elim L₂ (fun u => LG (g u)))
      (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) ⊕ₒ (fun u => B (g u)))) β)
    (a : M.State) :
    (((wrap L₂ NR₂ LG B f M).routeCorrupt C).passRight.below D
      (Function.Embedding.refl _)).runFrom
      (ProbOracleComp.simulate (liftNetImportsWithG (LP := LP) (Out := Out))
        (ProbOracleComp.simulate (raiseChild LP LN Out NetR LG B g) p)) a =
    (fun x => (x, a)) <$> ProbOracleComp.simulate (wireMap compWires)
      (ProbOracleComp.simulate (liftNetImportsWithG (LP := LS) (Out := SubOut))
        (ProbOracleComp.simulate (GlobalPort.onRight (L := LG) (B := B) L₂
          (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)) g) p)) := by
  simp only [ProbOracleComp.simulate_simulate]
  refine Machine.runFrom_simulate_of_forward _ _ _ _ ?_ p
  rintro (op | ⟨j | u, e⟩)
  · simp only [raiseChild, GlobalPort.onRight, ProbOracleComp.simulate_query]
    erw [Machine.runFrom_query, below_handle_inl, ProbOracleComp.simulate_query]
    rfl
  · simp only [raiseChild, GlobalPort.onRight, ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_query]
    erw [Machine.runFrom_map, Machine.runFrom_query, below_handle_inr,
      routed_child, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query,
      Functor.map_map]
  · simp only [raiseChild, GlobalPort.onRight, ProbOracleComp.simulate_query]
    erw [Machine.runFrom_query, below_handle_inr, passRight_handle_inr, ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_query]

private theorem sim_party (LP : Fin n × In → Type) (LN : NetQ → Type)
    (Out NetR : Type)
    (S : QMachine D (Sum.elim L₂ (fun u => LG (g u)))
      (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) ⊕ₒ (fun u => B (g u)))
      L₁ (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)))
    (p : Fin n × In) (b : S.State) :
    ((controller LP LN Out NetR LG B g S).handle (.inl p)).run b =
      (fun r => (outerReply r, b)) <$> ProbOracleComp.query
        (spec := QPorts (D ⊕ LP p) (Sum.elim (Sum.elim LP (Sum.elim LN L₂)) LG)
        (netSpec (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
          (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂)) ⊕ₒ B))
        (.inr ⟨.inl (.inl p), Function.Embedding.inr⟩) := rfl

private theorem sim_net (LP : Fin n × In → Type) (LN : NetQ → Type)
    (Out NetR : Type)
    (S : QMachine D (Sum.elim L₂ (fun u => LG (g u)))
      (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) ⊕ₒ (fun u => B (g u)))
      L₁ (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)))
    (q : NetQ) (b : S.State) :
    ((controller LP LN Out NetR LG B g S).handle (.inr (.inl q))).run b =
      (fun r => (outerReply r, b)) <$> ProbOracleComp.query
        (spec := QPorts (D ⊕ LN q) (Sum.elim (Sum.elim LP (Sum.elim LN L₂)) LG)
        (netSpec (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
          (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂)) ⊕ₒ B))
        (.inr ⟨.inl (.inr (.inl q)), Function.Embedding.inr⟩) := rfl

private theorem sim_child (LP : Fin n × In → Type) (LN : NetQ → Type)
    (Out NetR : Type)
    (S : QMachine D (Sum.elim L₂ (fun u => LG (g u)))
      (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) ⊕ₒ (fun u => B (g u)))
      L₁ (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)))
    (j : RoutedNetQ n SubIn NQ₁) (b : S.State) :
    ((controller LP LN Out NetR LG B g S).handle (.inr (.inr j))).run b =
      (fun x => (Sum.inr (Sum.inr x.1), x.2)) <$>
        ProbOracleComp.simulate (raiseChild LP LN Out NetR LG B g) ((S.handle j).run b) := rfl

private theorem outer_net (L₂ : RoutedNetQ n SubIn NQ₂ → Type) (NR₂ : Type)
    (M : QMachine O (Sum.elim LS (fun u => LG (f u)))
      (partySpec n SubIn SubOut ⊕ₒ (fun u => B (f u))) (Sum.elim LP LN)
      (protocolSpec n In Out NetQ NetR))
    (q : NetQ) (a : M.State) :
    ((wrap L₂ NR₂ LG B f M).handle (.inr (.inl q))).run a =
    (fun v => (Sum.inl v.1, v.2)) <$> ProbOracleComp.simulate
      (feed L₂ NR₂ LG B f) ((M.handle (.inr q)).run a) := rfl

private theorem bindAdv_run (S : QMachine D (Sum.elim L₂ (fun u => LG (g u)))
      (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) ⊕ₒ (fun u => B (g u)))
      L₁ (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)))
    (j : RoutedNetQ n SubIn NQ₁) (s : S.State) :
    ((GlobalPort.bindAdv B LG g S).handle j).run s =
    ProbOracleComp.simulate (GlobalPort.onRight (L := LG) (B := B) L₂
      (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)) g) ((S.handle j).run s) := rfl

/-- Equality of the open programs. The only changes are the private register
permutation and the corresponding permutation of the two private states. -/
private theorem exchange_handle (C : Finset (Fin n))
    (M : QMachine O (Sum.elim LS (fun u => LG (f u)))
      (partySpec n SubIn SubOut ⊕ₒ (fun u => B (f u))) (Sum.elim LP LN)
      (protocolSpec n In Out NetQ NetR))
    (S : QMachine D (Sum.elim L₂ (fun u => LG (g u)))
      (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) ⊕ₒ (fun u => B (g u)))
      L₁ (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)))
    (q : ((Fin n × In) ⊕ RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁)) ⊕ G)
    (b : S.State) (a : M.State) :
    (fun x => (x.1, Prod.swap x.2)) <$> ProbOracleComp.simulate
      (wireMap (Equiv.sumCongr (Equiv.sumComm D O)
        (Equiv.refl (Sum.elim (Sum.elim LP (Sum.elim LP (Sum.elim LN L₁))) LG q))).toEmbedding)
      (((((controller LP LN Out NetR LG B g S).gLiftAdversary (LP := LP) (Out := Out)).comp
        ((wrap L₂ NR₂ LG B f M).routeCorrupt C).passRight).handle q).run (b, a)) =
    ((((wrap L₁ NR₁ LG B f M).routeCorrupt C).passRight.comp
      ((GlobalPort.bindAdv B LG g S).gLiftAdversary (LP := LS) (Out := SubOut))).handle q).run
        (a, b) := by
  rw [comp_handle_run_below, comp_handle_run_below]
  rcases q with (⟨i, x⟩ | ⟨i, x⟩ | q | j) | u
  · -- A party call reaches the outer protocol only for an honest party.
    erw [gLiftAdversary_handle_party, Machine.runFrom_map, Machine.runFrom_query, below_handle_inr]
    simp only [passRight_handle_inl]
    by_cases hi : i ∈ C
    · rw [routeCorrupt_handle_inl_of_mem _ _ hi, routeCorrupt_handle_inl_of_mem _ _ hi]
      rfl
    · rw [routeCorrupt_handle_inl_of_notMem _ _ hi, routeCorrupt_handle_inl_of_notMem _ _ hi]
      erw [below_outer]
      erw [ProbOracleComp.simulate_map, ProbOracleComp.simulate_map, simulate_wireMap_wireMap,
        Functor.map_map, Functor.map_map, Functor.map_map]
      erw [innerWires_trans_sumComm]
      rfl
  · -- A routed party call has the complementary corruption check.
    erw [gLiftAdversary_handle_adv, sim_party, ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, Machine.runFrom_map,
      Machine.runFrom_query, below_handle_inr]
    simp only [passRight_handle_inl]
    by_cases hi : i ∈ C
    · erw [routeCorrupt_handle_inr_inl_of_mem _ _ hi, routeCorrupt_handle_inr_inl_of_mem _ _ hi,
        StateT.run_map (m := ProbOracleComp _),
        StateT.run_map (m := ProbOracleComp _), Machine.runFrom_map, below_outer]
      simp only [ProbOracleComp.simulate_map, Functor.map_map]
      erw [simulate_wireMap_wireMap, innerWires_trans_sumComm,
        ProbOracleComp.simulate_map, Functor.map_map, Functor.map_map, Functor.map_map]
      rfl
    · rw [routeCorrupt_handle_inr_inl_of_notMem _ _ hi,
        routeCorrupt_handle_inr_inl_of_notMem _ _ hi]
      rfl
  · -- The outer network may itself activate the child through its party port.
    erw [gLiftAdversary_handle_adv, sim_net, ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, Machine.runFrom_map,
      Machine.runFrom_query, below_handle_inr, passRight_handle_inl, passRight_handle_inl,
      QMachine.routeCorrupt_handle_inr_inr,
      QMachine.routeCorrupt_handle_inr_inr, StateT.run_map (m := ProbOracleComp _),
      StateT.run_map (m := ProbOracleComp _),
      outer_net, outer_net,
      Machine.runFrom_map, Machine.runFrom_map, below_outer]
    simp only [ProbOracleComp.simulate_map, Functor.map_map]
    erw [simulate_wireMap_wireMap, innerWires_trans_sumComm,
      ProbOracleComp.simulate_map, Functor.map_map, Functor.map_map, Functor.map_map]
    erw [ProbOracleComp.simulate_map, Functor.map_map]
    rfl
  · -- Only the child network activates the simulator.
    erw [routed_child, Machine.runFrom_map, Machine.runFrom_query, below_handle_inr,
      gLiftAdversary_handle_adv, gLiftAdversary_handle_adv, sim_child, bindAdv_run,
      ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_map,
      Machine.runFrom_map, below_sim]
    erw [ProbOracleComp.simulate_map, ProbOracleComp.simulate_map,
      simulate_wireMap_wireMap, Functor.map_map, Functor.map_map, Functor.map_map,
      Functor.map_map, compWires_trans_sumComm]
    rfl
  · -- The direct setup call passes both machines without changing either state.
    erw [gLiftAdversary_handle_setup, Machine.runFrom_map, Machine.runFrom_query,
      below_handle_inr, passRight_handle_inr, passRight_handle_inr,
      Machine.runFrom_map, Machine.runFrom_query,
      below_handle_inr, gLiftAdversary_handle_setup]
    simp only [ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, Functor.map_map]
    rfl

/-- Placing the simulator above or below the wrapper preserves the output law
for every backend serving the child protocol and shared setup. -/
theorem exchange_run {P : Type} [Wires O] [Wires D] [Wires P] (C : Finset (Fin n))
    (M : QMachine O (Sum.elim LS (fun u => LG (f u)))
      (partySpec n SubIn SubOut ⊕ₒ (fun u => B (f u))) (Sum.elim LP LN)
      (protocolSpec n In Out NetQ NetR))
    (S : QMachine D (Sum.elim L₂ (fun u => LG (g u)))
      (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) ⊕ₒ (fun u => B (g u)))
      L₁ (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)))
    (F : QMachine P (fun _ : Empty => Empty) OracleSpec.empty (Sum.elim (Sum.elim LS L₂) LG)
      (protocolSpec n SubIn SubOut (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) ⊕ₒ B)) :
    RunEq ((((controller LP LN Out NetR LG B g S).gLiftAdversary (LP := LP) (Out := Out)).comp
        ((wrap L₂ NR₂ LG B f M).routeCorrupt C).passRight).comp F)
      ((((wrap L₁ NR₁ LG B f M).routeCorrupt C).passRight.comp
      ((GlobalPort.bindAdv B LG g S).gLiftAdversary (LP := LS) (Out := SubOut))).comp F) := by
  refine runEq_comp_of_place _ _ F (Equiv.sumComm D O) Prod.swap ?_ ?_
  · simp only [comp, ProbComp.eval_bind, ProbComp.eval_pure]
    change (S.init.eval.bind fun b => M.init.eval.bind fun a => PMF.pure (a, b)) =
      PMF.map Prod.swap (M.init.eval.bind fun a => S.init.eval.bind fun b => PMF.pure (b, a))
    simp only [PMF.map_bind, PMF.pure_map]
    exact PMF.bind_comm _ _ _
  · exact fun q s => exchange_handle (f := f) (g := g) C M S q s.1 s.2

end Cslib.Crypto.Protocols.UC.Quantum.Live
end
