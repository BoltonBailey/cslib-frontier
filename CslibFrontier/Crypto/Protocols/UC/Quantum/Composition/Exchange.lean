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
  · exact (congrArg ((·, b) <$> ·)
      (ProbOracleComp.simulate_query (wireMap compWires) (.inl op))).symm
  · refine (congrArg (ProbOracleComp.simulate (wireMap (innerWires _ e)))
      (liftRight_handle_inl LS _ S j b)).trans ?_
    exact (ProbOracleComp.simulate_map _ (·, b) _).trans
      (congrArg ((·, b) <$> ·)
        ((ProbOracleComp.simulate_query _ _).trans (ProbOracleComp.simulate_query _ _).symm))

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
  · simp only [liftChild_inl, ProbOracleComp.simulate_query]
    exact (Machine.runFrom_query _ _ _).trans
      (congrArg ((·, a) <$> ·) (ProbOracleComp.simulate_query (wireMap compWires) (.inl op))).symm
  · simp only [liftChild_inr, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]
    refine (Machine.runFrom_map _ _ _ _).trans ?_
    refine (congrArg _ (Machine.runFrom_query _ _ _)).trans ?_
    refine (congrArg _ ((ProbOracleComp.simulate_map _ _ _).trans
      (congrArg _ (ProbOracleComp.simulate_query _ _)))).trans ?_
    exact (Functor.map_map _ _ _).trans
      (congrArg ((·, a) <$> ·) (ProbOracleComp.simulate_query _ _)).symm

private theorem outer_net (L₂ : RoutedNetQ n SubIn NQ₂ → Type) (NR₂ : Type)
    (M : QMachine O LS (partySpec n SubIn SubOut) (Sum.elim LP LN)
      (protocolSpec n In Out NetQ NetR))
    (q : NetQ) (a : M.State) :
    ((M.hybridWrap (LNQ := L₂) (NR := RoutedNetR SubOut NR₂)).handle (.inr (.inl q))).run a =
    (fun v => (Sum.inl v.1, v.2)) <$> ProbOracleComp.simulate
      (liftSub (NR := RoutedNetR SubOut NR₂)) ((M.handle (.inr q)).run a) :=
  (ProbOracleComp.simulate_bind _ _ _).trans (bind_pure_comp _ _)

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
  let W₁ := M.hybridWrap (LNQ := L₁) (NR := RoutedNetR SubOut NR₁)
  let W₂ := M.hybridWrap (LNQ := L₂) (NR := RoutedNetR SubOut NR₂)
  let P₂ := W₂.routeCorrupt C
  let S' := S.liftRight LS (partySpec n SubIn SubOut)
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q | j
  · by_cases hi : i ∈ C
    · exact swap_forward_pure P₂ S' (.inl (i, x)) id rfl
        (routeCorrupt_handle_inl_of_mem_run C W₂ hi x a)
        (routeCorrupt_handle_inl_of_mem_run C W₁ hi x a)
    · exact swap_forward_live P₂ S' (.inl (i, x)) id id rfl
        ((routeCorrupt_handle_inl_of_notMem_run C W₂ hi x a).trans
          (id_map (f := ProbOracleComp _) _).symm)
        (below_party LS S _ b)
        ((routeCorrupt_handle_inl_of_notMem_run C W₁ hi x a).trans
          (id_map (f := ProbOracleComp _) _).symm)
  · have hr₁ := (congrArg (ProbOracleComp.simulate (liftImports LP (partySpec n In Out)))
        (qHybridSimMachine_handle_party (LP := LP) (LN := LN) (Out := Out) (NetR := NetR)
          (S := S) (i, x) b)).trans
      ((ProbOracleComp.simulate_map (liftImports LP (partySpec n In Out)) _ _).trans
        (congrArg _ (ProbOracleComp.simulate_query (liftImports LP (partySpec n In Out)) _)))
    by_cases hi : i ∈ C
    · exact swap_forward_live P₂ S' (.inr (.inl (i, x))) outerReply Sum.inl hr₁
        (routeCorrupt_handle_inr_inl_of_mem_run C W₂ hi x a)
        (below_party LS S _ b) (routeCorrupt_handle_inr_inl_of_mem_run C W₁ hi x a)
    · exact swap_forward_pure P₂ S' (.inr (.inl (i, x))) outerReply hr₁
        (routeCorrupt_handle_inr_inl_of_notMem_run C W₂ hi x a)
        (routeCorrupt_handle_inr_inl_of_notMem_run C W₁ hi x a)
  · exact swap_forward_live P₂ S' (.inr (.inr (.inl q))) outerReply (Sum.inr ∘ Sum.inl)
      ((congrArg (ProbOracleComp.simulate _) (qHybridSimMachine_handle_net (S := S) q b)).trans
        ((ProbOracleComp.simulate_map _ _ _).trans
          (congrArg _ (ProbOracleComp.simulate_query (liftImports LP (partySpec n In Out)) _))))
      ((routeCorrupt_handle_inr_inr_run C W₂ (.inl q) a).trans
        ((congrArg _ (outer_net L₂ NR₂ M q a)).trans (Functor.map_map _ _ _)))
      (below_party LS S _ b)
      ((routeCorrupt_handle_inr_inr_run C W₁ (.inl q) a).trans
        ((congrArg _ (outer_net L₁ NR₁ M q a)).trans (Functor.map_map _ _ _)))
  · exact swap_forward_child P₂ S' (.inr j) (Sum.inr ∘ Sum.inr)
      (ProbOracleComp.simulate_map _ (fun x : RoutedNetR SubOut NR₁ × S.State =>
        (Sum.inr (Sum.inr x.1), x.2)) _) (below_child C M _ a) rfl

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
