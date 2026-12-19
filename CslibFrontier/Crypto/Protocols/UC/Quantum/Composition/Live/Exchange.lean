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
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.Simulate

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
  rintro (op | ⟨j | u, e⟩)
  · exact (Machine.runFrom_query _ _ _).trans
      (congrArg ((·, b) <$> ·)
        (ProbOracleComp.simulate_query (wireMap compWires) (.inl op))).symm
  all_goals
    dsimp only [Sum.elim] at e
    first | have hS := gLiftAdversary_handle_party (LP := LS) (Out := SubOut) S j b
          | have hS := gLiftAdversary_handle_setup (LP := LS) (Out := SubOut) S (f u) b
    refine (Machine.runFrom_query _ _ _).trans
      ((congrArg (ProbOracleComp.simulate (wireMap (innerWires _ e))) hS).trans ?_)
    exact (ProbOracleComp.simulate_map _ (·, b) _).trans (congrArg ((·, b) <$> ·)
      ((ProbOracleComp.simulate_query _ _).trans (ProbOracleComp.simulate_query _ _).symm))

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
  · simp only [raiseChild, GlobalPort.onRight_inl, ProbOracleComp.simulate_query]
    exact (Machine.runFrom_query _ _ _).trans (congrArg ((·, a) <$> ·)
      ((ProbOracleComp.simulate_query _ _).trans
        (ProbOracleComp.simulate_query (wireMap compWires) (.inl op)))).symm
  · dsimp only [Sum.elim] at e
    simp only [raiseChild, GlobalPort.onRight_inr_inl, ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_query]
    exact (Machine.runFrom_map _ _ _ _).trans ((congrArg _ ((Machine.runFrom_query _ _ _).trans
      ((below_handle_inr _ _ _ _ _ _).trans
        (ProbOracleComp.simulate_map_query (wireMap (innerWires _ e)) _ _)))).trans
      ((Functor.map_map _ _ _).trans (congrArg ((·, a) <$> ·)
        ((ProbOracleComp.simulate_query _ _).trans (ProbOracleComp.simulate_query _ _))).symm))
  · dsimp only [Sum.elim] at e
    simp only [raiseChild, GlobalPort.onRight_inr_inr, ProbOracleComp.simulate_query]
    exact (Machine.runFrom_query _ _ _).trans
      (((congrArg (ProbOracleComp.simulate (wireMap (innerWires _ e)))
        (passRight_handle_inr ((wrap L₂ NR₂ LG B f M).routeCorrupt C) (g u) a)).trans
      (ProbOracleComp.simulate_map_query (wireMap _) _ (·, a))).trans (congrArg ((·, a) <$> ·)
        ((ProbOracleComp.simulate_query _ _).trans (ProbOracleComp.simulate_query _ _))).symm)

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
  let W₁ := wrap L₁ NR₁ LG B f M
  let W₂ := wrap L₂ NR₂ LG B f M
  let P₂ := (W₂.routeCorrupt C).passRight
  let S' := (GlobalPort.bindAdv B LG g S).gLiftAdversary (LP := LS) (Out := SubOut)
  have hlift {j₂ : RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂)} :
      ProbOracleComp.simulate (liftNetImportsWithG (LP := LP) (Out := Out))
        ((StateT.lift (outerReply (OuterR₁ := RoutedNetR SubOut NR₁) <$> ProbOracleComp.query
          (spec := QPorts (D ⊕ Sum.elim LP (Sum.elim LN L₂) j₂)
            (Sum.elim (Sum.elim LP (Sum.elim LN L₂)) LG)
            (netSpec (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
              (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂)) ⊕ₒ B))
          (.inr ⟨.inl j₂, Function.Embedding.inr⟩))).run b) =
      (fun r => (outerReply r, b)) <$> ProbOracleComp.query
        (Sum.inr (Sigma.mk (Sum.inl (Sum.inr j₂)) Function.Embedding.inr)) :=
    (congrArg _ ((StateT.run_lift _ _).trans
        ((bind_pure_comp _ _).trans (Functor.map_map _ _ _)))).trans
      (ProbOracleComp.simulate_map_query (liftNetImportsWithG (LP := LP) (Out := Out)) _ _)
  rcases q with (⟨i, x⟩ | ⟨i, x⟩ | q | j) | u
  · by_cases hi : i ∈ C
    · exact swap_forward_pure P₂ S' (.inl (.inl (i, x))) id rfl
        (routeCorrupt_handle_inl_of_mem_run C W₂ hi x a)
        (routeCorrupt_handle_inl_of_mem_run C W₁ hi x a)
    · exact swap_forward_live P₂ S' (.inl (.inl (i, x))) id id rfl
        ((routeCorrupt_handle_inl_of_notMem_run C W₂ hi x a).trans
          (id_map (f := ProbOracleComp _) _).symm)
        (below_outer LS (GlobalPort.bindAdv B LG g S) _ b)
        ((routeCorrupt_handle_inl_of_notMem_run C W₁ hi x a).trans
          (id_map (f := ProbOracleComp _) _).symm)
  · by_cases hi : i ∈ C
    · exact swap_forward_live P₂ S' (.inl (.inr (.inl (i, x)))) outerReply Sum.inl
        (hlift (j₂ := .inl (i, x)))
        (routeCorrupt_handle_inr_inl_of_mem_run C W₂ hi x a)
        (below_outer LS (GlobalPort.bindAdv B LG g S) _ b)
        (routeCorrupt_handle_inr_inl_of_mem_run C W₁ hi x a)
    · exact swap_forward_pure P₂ S' (.inl (.inr (.inl (i, x)))) outerReply
        (hlift (j₂ := .inl (i, x)))
        (routeCorrupt_handle_inr_inl_of_notMem_run C W₂ hi x a)
        (routeCorrupt_handle_inr_inl_of_notMem_run C W₁ hi x a)
  · exact swap_forward_live P₂ S' (.inl (.inr (.inr (.inl q)))) outerReply (Sum.inr ∘ Sum.inl)
      (hlift (j₂ := .inr (.inl q)))
      ((routeCorrupt_handle_inr_inr_run C W₂ (.inl q) a).trans (Functor.map_map _ _ _))
      (below_outer LS (GlobalPort.bindAdv B LG g S) _ b)
      ((routeCorrupt_handle_inr_inr_run C W₁ (.inl q) a).trans (Functor.map_map _ _ _))
  · exact swap_forward_child P₂ S' (.inl (.inr j)) (Sum.inr ∘ Sum.inr)
      (ProbOracleComp.simulate_map _ (fun x : RoutedNetR SubOut NR₁ × S.State =>
        (Sum.inr (Sum.inr x.1), x.2)) _) (below_sim C M _ a) rfl
  · refine swap_forward_live P₂ S' (.inr u) id id rfl
      ((passRight_handle_inr (W₂.routeCorrupt C) u a).trans (id_map (f := ProbOracleComp _) _).symm)
      ?_ ((passRight_handle_inr (W₁.routeCorrupt C) u a).trans
        (id_map (f := ProbOracleComp _) _).symm)
    exact (Machine.runFrom_map _ _ _ _).trans ((congrArg _ ((Machine.runFrom_query _ _ _).trans
      ((below_handle_inr _ _ _ _ _ _).trans
        ((congrArg (ProbOracleComp.simulate (wireMap (innerWires _ _)))
          (gLiftAdversary_handle_setup (GlobalPort.bindAdv B LG g S) u b)).trans
          ((ProbOracleComp.simulate_map _ _ _).trans
            (congrArg _ (ProbOracleComp.simulate_query _ _))))))).trans
      ((Functor.map_map _ _ _).trans (congrArg _ (ProbOracleComp.simulate_query _ _).symm)))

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
