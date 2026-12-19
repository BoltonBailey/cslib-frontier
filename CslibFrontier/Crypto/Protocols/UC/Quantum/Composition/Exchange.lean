/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Simulator
public import CslibFrontier.Crypto.Protocols.UC.Quantum.MachineEquivalence
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Transport

/-!
# Exchanging the outer protocol and the child simulator

The lifted simulator forwards outer party and network calls. It handles
child network calls itself. Exchanging the simulator and the outer protocol swaps
their classical states and their private registers. Each activation must
preserve the caller's ordered wire loan.

## Main results

* `hybrid_swap_run` gives equality of output laws after both orders are closed
  by the same child machine. It permits adaptive callers and an arbitrary
  reference system, including a reference entangled with the caller.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.QMachine

open Cslib.Quantum

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
  {LP : Fin n × In → Type} {LN : NetQ → Type} {LS : Fin n × SubIn → Type}
  {L₁ : RoutedNetQ n SubIn NQ₁ → Type} {L₂ : RoutedNetQ n SubIn NQ₂ → Type}
  {O D : Type}

variable {L β : Type}

/-- The simulator's party relay acts only on the wires lent to the child. -/
private theorem below_party (LS : Fin n × SubIn → Type)
    (S : QMachine D L₂ (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
      L₁ (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)))
    (p : ProbOracleComp (QPorts (O ⊕ L) LS (partySpec n SubIn SubOut)) β) (b : S.State) :
    ((S.liftRight LS (partySpec n SubIn SubOut)).below O (Function.Embedding.refl _)).runFrom
      (ProbOracleComp.simulate (liftSub (SubOut := SubOut) (NR := RoutedNetR SubOut NR₁)) p) b =
    (fun x => (x, b)) <$> ProbOracleComp.simulate (wireMap compWires)
      (ProbOracleComp.simulate (liftSub (SubOut := SubOut) (NR := RoutedNetR SubOut NR₂)) p) := by
  rw [ProbOracleComp.simulate_simulate]
  refine Machine.runFrom_simulate_of_forward _ _ _ _ ?_ p
  rintro (op | ⟨j, e⟩) <;> refine (Machine.runFrom_query _ _ _).trans ?_
  · erw [below_handle_inl, ProbOracleComp.simulate_query]
    rfl
  · erw [below_handle_inr, liftRight_handle_inl, ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_query]

/-- A routed child network request is re-lent on the right port. -/
private theorem routed_child (C : Finset (Fin n))
    (M : QMachine O LS (partySpec n SubIn SubOut) (Sum.elim LP LN)
      (protocolSpec n In Out NetQ NetR))
    (j : RoutedNetQ n SubIn NQ₂) (a : M.State) :
    (((M.hybridWrap (LNQ := L₂) (NR := RoutedNetR SubOut NR₂)).routeCorrupt C).handle
      (.inr (.inr (.inr j)))).run a =
    (fun r => (Sum.inr (Sum.inr r), a)) <$> ProbOracleComp.query
      (spec := QPorts (O ⊕ L₂ j) (Sum.elim LS L₂)
        (protocolSpec n SubIn SubOut (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)))
      (.inr ⟨.inr j, Function.Embedding.inr⟩) := by
  rfl

/-- Child network traffic passes through the routed outer protocol without running it. -/
private theorem below_child (C : Finset (Fin n))
    (M : QMachine O LS (partySpec n SubIn SubOut) (Sum.elim LP LN)
      (protocolSpec n In Out NetQ NetR))
    (p : ProbOracleComp (QPorts (D ⊕ L) L₂
      (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))) β) (a : M.State) :
    ((M.hybridWrap.routeCorrupt C).below D (Function.Embedding.refl _)).runFrom
      (ProbOracleComp.simulate (liftImports LP (partySpec n In Out))
        (ProbOracleComp.simulate (liftChild LP LN Out NetR) p)) a =
    (fun x => (x, a)) <$> ProbOracleComp.simulate (wireMap compWires)
      (ProbOracleComp.simulate (liftImports LS (partySpec n SubIn SubOut)) p) := by
  rw [ProbOracleComp.simulate_simulate, ProbOracleComp.simulate_simulate]
  refine Machine.runFrom_simulate_of_forward _ _ _ _ ?_ p
  rintro (op | ⟨j, e⟩)
  · simp only [liftChild, ProbOracleComp.simulate_query]
    refine (Machine.runFrom_query _ _ _).trans ?_
    erw [below_handle_inl]
    rfl
  · simp only [liftChild, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]
    erw [Machine.runFrom_map, Machine.runFrom_query, below_handle_inr,
      routed_child, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query,
      Functor.map_map]

private theorem sim_party (LP : Fin n × In → Type) (LN : NetQ → Type)
    (Out NetR : Type)
    (S : QMachine D L₂ (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
      L₁ (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)))
    (p : Fin n × In) (b : S.State) :
    ((qHybridSimMachine LP LN Out NetR S).handle (.inl p)).run b =
      (fun r => (outerReply r, b)) <$> ProbOracleComp.query
        (spec := QPorts (D ⊕ LP p) (Sum.elim LP (Sum.elim LN L₂))
          (netSpec (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
            (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂))))
        (.inr ⟨.inl p, Function.Embedding.inr⟩) := rfl

private theorem sim_net (LP : Fin n × In → Type) (LN : NetQ → Type)
    (Out NetR : Type)
    (S : QMachine D L₂ (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
      L₁ (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)))
    (q : NetQ) (b : S.State) :
    ((qHybridSimMachine LP LN Out NetR S).handle (.inr (.inl q))).run b =
      (fun r => (outerReply r, b)) <$> ProbOracleComp.query
        (spec := QPorts (D ⊕ LN q) (Sum.elim LP (Sum.elim LN L₂))
          (netSpec (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
            (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂))))
        (.inr ⟨.inr (.inl q), Function.Embedding.inr⟩) := rfl

private theorem sim_child (LP : Fin n × In → Type) (LN : NetQ → Type)
    (Out NetR : Type)
    (S : QMachine D L₂ (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
      L₁ (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)))
    (j : RoutedNetQ n SubIn NQ₁) (b : S.State) :
    ((qHybridSimMachine LP LN Out NetR S).handle (.inr (.inr j))).run b =
      (fun x => (Sum.inr (Sum.inr x.1), x.2)) <$>
        ProbOracleComp.simulate (liftChild LP LN Out NetR) ((S.handle j).run b) := rfl

private theorem outer_net (L₂ : RoutedNetQ n SubIn NQ₂ → Type) (NR₂ : Type)
    (M : QMachine O LS (partySpec n SubIn SubOut) (Sum.elim LP LN)
      (protocolSpec n In Out NetQ NetR))
    (q : NetQ) (a : M.State) :
    ((M.hybridWrap (LNQ := L₂) (NR := RoutedNetR SubOut NR₂)).handle (.inr (.inl q))).run a =
    (fun v => (Sum.inl v.1, v.2)) <$> ProbOracleComp.simulate
      (liftSub (NR := RoutedNetR SubOut NR₂)) ((M.handle (.inr q)).run a) := by
  change ProbOracleComp.simulate (liftSub (LNQ := L₂) (NR := RoutedNetR SubOut NR₂))
    (((Sum.inl <$> M.handle (.inr q) :
      StateT M.State (ProbOracleComp (QPorts (O ⊕ LN q) LS (partySpec n SubIn SubOut)))
        (NetR ⊕ RoutedNetR SubOut NR₂))).run a) = _
  erw [StateT.run_map (m := ProbOracleComp _), ProbOracleComp.simulate_map]
  rfl

/-- Exchange the two private states and registers above an arbitrary child.
Every activation uses the same lent wires, with device calls in the same order. -/
private theorem hybrid_swap_handle (C : Finset (Fin n))
    (M : QMachine O LS (partySpec n SubIn SubOut) (Sum.elim LP LN)
      (protocolSpec n In Out NetQ NetR))
    (S : QMachine D L₂ (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
      L₁ (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)))
    (q : (Fin n × In) ⊕ RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
    (b : S.State) (a : M.State) :
    (fun x => (x.1, Prod.swap x.2)) <$> ProbOracleComp.simulate
      (wireMap (Equiv.sumCongr (Equiv.sumComm D O)
        (Equiv.refl (Sum.elim LP (Sum.elim LP (Sum.elim LN L₁)) q))).toEmbedding)
      (((((qHybridSimMachine LP LN Out NetR S).liftRight LP (partySpec n In Out)).comp
        (M.hybridWrap.routeCorrupt C)).handle q).run (b, a)) =
    (((M.hybridWrap.routeCorrupt C).comp
      (S.liftRight LS (partySpec n SubIn SubOut))).handle q).run (a, b) := by
  rw [comp_handle_run_below, comp_handle_run_below]
  -- The relay laws use definitionally equal port types behind dependent sums.
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q | j
  · -- A party call reaches the outer protocol only for an honest party.
    erw [liftRight_handle_inl, Machine.runFrom_map, Machine.runFrom_query, below_handle_inr]
    by_cases hi : i ∈ C
    · rw [routeCorrupt_handle_inl_of_mem _ _ hi, routeCorrupt_handle_inl_of_mem _ _ hi]
      rfl
    · rw [routeCorrupt_handle_inl_of_notMem _ _ hi, routeCorrupt_handle_inl_of_notMem _ _ hi]
      erw [below_party]
      erw [ProbOracleComp.simulate_map, ProbOracleComp.simulate_map, simulate_wireMap_wireMap,
        Functor.map_map, Functor.map_map, Functor.map_map]
      erw [innerWires_trans_sumComm]
      rfl
  · -- A routed party call has the complementary corruption check.
    erw [liftRight_handle_inr, sim_party, ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, Machine.runFrom_map,
      Machine.runFrom_query, below_handle_inr]
    by_cases hi : i ∈ C
    · erw [routeCorrupt_handle_inr_inl_of_mem _ _ hi, routeCorrupt_handle_inr_inl_of_mem _ _ hi,
        StateT.run_map (m := ProbOracleComp _),
        StateT.run_map (m := ProbOracleComp _), Machine.runFrom_map, below_party]
      simp only [ProbOracleComp.simulate_map, Functor.map_map]
      erw [simulate_wireMap_wireMap, innerWires_trans_sumComm,
        ProbOracleComp.simulate_map, Functor.map_map, Functor.map_map, Functor.map_map]
      rfl
    · rw [routeCorrupt_handle_inr_inl_of_notMem _ _ hi,
        routeCorrupt_handle_inr_inl_of_notMem _ _ hi]
      rfl
  · -- The outer network may itself activate the child through its party port.
    erw [liftRight_handle_inr, sim_net, ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, Machine.runFrom_map,
      Machine.runFrom_query, below_handle_inr, routeCorrupt_handle_inr_inr,
      routeCorrupt_handle_inr_inr, StateT.run_map (m := ProbOracleComp _),
        StateT.run_map (m := ProbOracleComp _), outer_net, outer_net,
      Machine.runFrom_map, Machine.runFrom_map, below_party]
    simp only [ProbOracleComp.simulate_map, Functor.map_map]
    erw [simulate_wireMap_wireMap, innerWires_trans_sumComm,
      ProbOracleComp.simulate_map, Functor.map_map, Functor.map_map, Functor.map_map]
    erw [ProbOracleComp.simulate_map, Functor.map_map]
    rfl
  · -- Only the child network activates the simulator.
    erw [routed_child, Machine.runFrom_map, Machine.runFrom_query, below_handle_inr,
      liftRight_handle_inr, liftRight_handle_inr, sim_child, ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_map,
      Machine.runFrom_map, below_child]
    erw [ProbOracleComp.simulate_map, ProbOracleComp.simulate_map,
      simulate_wireMap_wireMap, Functor.map_map, Functor.map_map, Functor.map_map,
      Functor.map_map, compWires_trans_sumComm]
    rfl

/-- The two orders have the same law even with an entangled reference and adaptive calls. -/
theorem hybrid_swap_run {P : Type} [Wires O] [Wires D] [Wires P] (C : Finset (Fin n))
    (M : QMachine O LS (partySpec n SubIn SubOut) (Sum.elim LP LN)
      (protocolSpec n In Out NetQ NetR))
    (S : QMachine D L₂ (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
      L₁ (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)))
    (F : QMachine P (fun _ : Empty => Empty) OracleSpec.empty (Sum.elim LS L₂)
      (protocolSpec n SubIn SubOut (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))) :
    RunEq ((((qHybridSimMachine LP LN Out NetR S).liftRight LP (partySpec n In Out)).comp
        (M.hybridWrap.routeCorrupt C)).comp F)
      (((M.hybridWrap.routeCorrupt C).comp
        (S.liftRight LS (partySpec n SubIn SubOut))).comp F) := by
  refine runEq_comp_of_place _ _ F (Equiv.sumComm D O) Prod.swap ?_ ?_
  · simp only [comp, liftRight, routeCorrupt, hybridWrap, qHybridSimMachine,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
    exact PMF.bind_comm _ _ _
  · exact fun q s => hybrid_swap_handle C M S q s.1 s.2

end Cslib.Crypto.Protocols.UC.Quantum.QMachine
