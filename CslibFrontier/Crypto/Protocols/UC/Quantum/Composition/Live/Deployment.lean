/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Composition.Live.Machines
public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.Dummy
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.Simulate

/-!
# Composing quantum protocols with authenticated setup calls

The child reserves positions `D` in a shared setup and the outer protocol
reserves `E`. The composite runs in the union. Each component still makes
requests through its own interface. The two inclusions into the union
preserve the caller, the reply type and the wires lent with the request.

* `deploy` connects the two protocols. By `front_deploy`, routing the composite
  gives the same machine as routing each component with its own caller names.
* `lifted` adapts the child simulator to the network of the composite.
  By `routeAccess_lifted`, its direct calls still carry their original origins.

* `wrap_bindRight` and `controller_bindRight` compose the setup map on the input
  side of each adapter. With the identity as the second map the adapter can act on a
  machine whose setup requests already carry their origins.

These are routing identities. They also hold for overlapping reservations.
In a replacement argument disjointness lets the outer protocol run in the
environment of the child without using the child's reserved positions.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.Live

open Cslib.Quantum QMachine Quantum.GlobalPort
open scoped Cslib.OracleSpec

section Routing

variable {G J K O P : Type} {LG B : G → Type} {LJ A : J → Type}
  {LK E : K → Type}

private theorem shareRight_comp (X : QMachine O (Sum.elim LJ LG) (A ⊕ₒ B) LK E)
    (M : QMachine P LG B LJ A) :
    (X.comp M.shareRight).shareRight = X.passRight.comp M.shareRight := by
  refine congrArg (QMachine.mk (X.State × M.State) (X.comp M.shareRight).init)
    (funext fun q => funext fun s => ?_)
  cases q <;> rfl

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
  {LP : Fin n × In → Type} {LN : NetQ → Type} {LS : Fin n × SubIn → Type}
  {L₁ : RoutedNetQ n SubIn NQ₁ → Type} {L₂ : RoutedNetQ n SubIn NQ₂ → Type}
  {D H U T : Type}

/-- Translating setup calls after wrapping is equivalent to composing the request maps. -/
theorem bindRight_wrap (L₂ : RoutedNetQ n SubIn NQ₂ → Type) (NR₂ : Type)
    (LG B : G → Type) (r : H → G) (t : U → H)
    (M : QMachine O (Sum.elim LS (fun u => LG (r (t u))))
      (partySpec n SubIn SubOut ⊕ₒ (fun u => B (r (t u)))) (Sum.elim LP LN)
      (protocolSpec n In Out NetQ NetR)) :
    bindRight LG B r (wrap L₂ NR₂ (fun i => LG (r i)) (fun i => B (r i)) t M) =
      wrap L₂ NR₂ LG B (r ∘ t) M := by
  refine congrArg (QMachine.mk M.State M.init) (funext fun q => funext fun s => ?_)
  rcases q with x | j | j
  · exact (ProbOracleComp.simulate_simulate _ _ _).trans
      (congrArg (fun h => ProbOracleComp.simulate h _) (funext fun
        | .inl _ | .inr ⟨.inl _, _⟩ | .inr ⟨.inr _, _⟩ => ProbOracleComp.simulate_query _ _))
  · exact (ProbOracleComp.simulate_map _ _ _).trans (congrArg _
      ((ProbOracleComp.simulate_simulate _ _ _).trans
        (congrArg (fun h => ProbOracleComp.simulate h _) (funext fun
          | .inl _ | .inr ⟨.inl _, _⟩ | .inr ⟨.inr _, _⟩ => ProbOracleComp.simulate_query _ _))))
  · exact (ProbOracleComp.simulate_bind _ _ _).trans
      (congrArg (· >>= _) (ProbOracleComp.simulate_map_query _ _ _))

private theorem bindRight_controller (LP : Fin n × In → Type) (LN : NetQ → Type) (Out NetR : Type)
    (LG B : G → Type) (r : H → G) (t : T → H)
    (S : QMachine D (Sum.elim L₂ (fun u => LG (r (t u))))
      (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) ⊕ₒ (fun u => B (r (t u))))
      L₁ (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁))) :
    bindRight LG B r (controller LP LN Out NetR (fun i => LG (r i)) (fun i => B (r i)) t S) =
      controller LP LN Out NetR LG B (r ∘ t) S := by
  refine congrArg (QMachine.mk S.State S.init) (funext fun q => funext fun s => ?_)
  rcases q with x | j | j
  case inr.inr =>
    exact (ProbOracleComp.simulate_map _ _ _).trans (congrArg _
      ((ProbOracleComp.simulate_simulate _ _ _).trans
        (congrArg (fun h => ProbOracleComp.simulate h _) (funext fun
          | .inl _ | .inr ⟨.inr _, _⟩ => ProbOracleComp.simulate_query _ _
          | .inr ⟨.inl _, _⟩ => ProbOracleComp.simulate_map_query _ _ _))))
  all_goals
    exact (ProbOracleComp.simulate_bind _ _ _).trans
      (congrArg (· >>= _) (ProbOracleComp.simulate_map_query _ _ _))

/-- Translate setup requests in the outer protocol before wrapping it. -/
theorem wrap_bindRight (L₂ : RoutedNetQ n SubIn NQ₂ → Type) (NR₂ : Type)
    (LG B : G → Type) (r : H → G) (t : U → H)
    (M : QMachine O (Sum.elim LS (fun u => LG (r (t u))))
      (partySpec n SubIn SubOut ⊕ₒ (fun u => B (r (t u)))) (Sum.elim LP LN)
      (protocolSpec n In Out NetQ NetR)) :
    wrap L₂ NR₂ LG B r (bindRight (fun i => LG (r i)) (fun i => B (r i)) t M) =
      wrap L₂ NR₂ LG B (r ∘ t) M := by
  refine congrArg (QMachine.mk M.State M.init) (funext fun q => funext fun s => ?_)
  rcases q with x | j | j
  case inr.inr => rfl
  case' inr.inl =>
    dsimp only [wrap]
    refine congrArg _ ?_
  all_goals
    exact (ProbOracleComp.simulate_simulate _ _ _).trans
      (congrArg (fun h => ProbOracleComp.simulate h _) (funext fun
        | .inl _ | .inr ⟨.inl _, _⟩ | .inr ⟨.inr _, _⟩ => ProbOracleComp.simulate_query _ _))

/-- Translate setup requests in the child simulator before adapting its control port. -/
theorem controller_bindRight (LP : Fin n × In → Type) (LN : NetQ → Type) (Out NetR : Type)
    (LG B : G → Type) (r : H → G) (t : T → H)
    (S : QMachine D (Sum.elim L₂ (fun u => LG (r (t u))))
      (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) ⊕ₒ (fun u => B (r (t u))))
      L₁ (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁))) :
    controller LP LN Out NetR LG B r (bindRight (fun i => LG (r i)) (fun i => B (r i)) t S) =
      controller LP LN Out NetR LG B (r ∘ t) S := by
  refine congrArg (QMachine.mk S.State S.init) (funext fun q => funext fun s => ?_)
  rcases q with x | j | j
  · rfl
  · rfl
  · exact congrArg _ ((ProbOracleComp.simulate_simulate _ _ _).trans
      (congrArg (fun h => ProbOracleComp.simulate h _) (funext fun
        | .inl _ | .inr ⟨.inl _, _⟩ | .inr ⟨.inr _, _⟩ => ProbOracleComp.simulate_query _ _)))

private theorem bindPort_routeCorrupt (LG B : G → Type) (r : H → G)
    (M : QMachine O (fun i => LG (r i)) (fun i => B (r i)) (Sum.elim LP LN)
      (protocolSpec n In Out NetQ NetR)) (C : Finset (Fin n)) :
    bindPort LG B r (M.routeCorrupt C) = (bindPort LG B r M).routeCorrupt C :=
  simulatePorts_routeCorrupt (fun {_} => reindex LG B r) M C

end Routing

open Cslib.Crypto.Protocols.UC.GlobalPort

variable {n : ℕ} {I Q : Type} {B : Q → Type} {LG : ℕ → Q → Type}
  {D E : Set I} {owner : I → Option (Fin n)}
  {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type} {LS : ℕ → Fin n × SubIn → Type}
  {L₁ : ℕ → NQ₁ → Type} {L₂ : ℕ → NQ₂ → Type} {O O₁ : ℕ → Type}

/-- An outer protocol with a child party port and setup positions `E`. -/
abbrev Hybrid (E : Set I) (LG : ℕ → Q → Type) (B : Q → Type)
    (LP : ℕ → Fin n × In → Type) (LN : ℕ → NetQ → Type) (LS : ℕ → Fin n × SubIn → Type)
    (O : ℕ → Type) (Out NetR SubOut : Type) :=
  ∀ k, Finset (Fin n) → QMachine (O k) (Sum.elim (LS k) (Inside E (LG k)))
    (partySpec n SubIn SubOut ⊕ₒ Inside E B) (Sum.elim (LP k) (LN k))
    (protocolSpec n In Out NetQ NetR)

/-- Attach the routed child, embedding each component’s setup requests in the union. -/
@[expose] def deploy (ρ : Hybrid E LG B LP LN LS O Out NetR SubOut)
    (π : QGlobalProtocol n SubIn SubOut NQ₁ NR₁ (fun k => Inside D (LG k)) (Inside D B) O₁ LS L₁) :
    QGlobalProtocol n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ₁) (NetR ⊕ RoutedNetR SubOut NR₁)
      (fun k => Inside (D ∪ E) (LG k)) (Inside (D ∪ E) B) (fun k => O k ⊕ O₁ k) LP
      (fun k => Sum.elim (LN k) (Sum.elim (LS k) (L₁ k))) :=
  fun k C =>
    (wrap (Sum.elim (LS k) (L₁ k)) NR₁ (Inside (D ∪ E) (LG k)) (Inside (D ∪ E) B)
      (Prod.map (Set.inclusion Set.subset_union_right) id) (ρ k C)).comp
        ((bindPort (Inside (D ∪ E) (LG k)) (Inside (D ∪ E) B)
          (Prod.map (Set.inclusion Set.subset_union_left) id) (π k C)).routeCorrupt C).shareRight

/-- The child simulator keeps its original authority under the larger reservation. -/
@[expose] def lifted (E : Set I) (LP : ℕ → Fin n × In → Type) (LN : ℕ → NetQ → Type)
    (Out NetR : Type) (S : ScopedAdv n D owner SubIn SubOut NQ₂ NR₂ (RoutedNetQ n SubIn NQ₁)
      (RoutedNetR SubOut NR₁) LG B LS L₂ (fun k => Sum.elim (LS k) (L₁ k))) :
    ScopedAdv n (D ∪ E) owner In Out (NetQ ⊕ RoutedNetQ n SubIn NQ₂)
      (NetR ⊕ RoutedNetR SubOut NR₂) (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)) LG B LP
      (fun k => Sum.elim (LN k) (Sum.elim (LS k) (L₂ k)))
      (fun k => Sum.elim (LP k) (Sum.elim (LN k) (Sum.elim (LS k) (L₁ k)))) where
  Reg := S.Reg
  machine k C := controller (LP k) (LN k) Out NetR (Inside (access (D ∪ E) owner C) (LG k))
    (Inside (access (D ∪ E) owner C) B) (accessUnionMap D E owner C) (S.machine k C)

/-- Routing the lifted simulator stamps its original requests in the child’s scope. -/
theorem routeAccess_lifted (E : Set I) (LP : ℕ → Fin n × In → Type)
    (LN : ℕ → NetQ → Type)
    (Out NetR : Type) (S : ScopedAdv n D owner SubIn SubOut NQ₂ NR₂ (RoutedNetQ n SubIn NQ₁)
      (RoutedNetR SubOut NR₁) LG B LS L₂ (fun k => Sum.elim (LS k) (L₁ k)))
    (k : ℕ) (C : Finset (Fin n)) :
    GlobalPort.routeAccess (lifted E LP LN Out NetR S) k C =
      controller (LP k) (LN k) Out NetR (Stamped I (LG k)) (Stamped I B)
        (install (access D owner C)) (S.machine k C) :=
  bindRight_controller (LP k) (LN k) Out NetR (Stamped I (LG k)) (Stamped I B)
    (install (access (D ∪ E) owner C)) (accessUnionMap D E owner C) (S.machine k C)

/-- The routed composite uses the original caller positions of both components. -/
theorem front_deploy (ρ : Hybrid E LG B LP LN LS O Out NetR SubOut)
    (π : QGlobalProtocol n SubIn SubOut NQ₁ NR₁ (fun k => Inside D (LG k)) (Inside D B) O₁ LS L₁)
    (C : Finset (Fin n)) (k : ℕ) :
    front (deploy ρ π) C k =
      ((wrap (Sum.elim (LS k) (L₁ k)) NR₁ (Stamped I (LG k)) (Stamped I B) (inside E)
        (ρ k C)).routeCorrupt C).passRight.comp (front π C k) := by
  exact (congrArg (fun M => (QMachine.routeCorrupt C M).shareRight)
    ((bindPort_comp_shareRight (LG := Stamped I (LG k)) (B := Stamped I B)
        (inside (D ∪ E)) _ _).trans
      (congrArg₂ QMachine.comp
        (bindRight_wrap _ _ (Stamped I (LG k)) (Stamped I B) (inside (D ∪ E))
          (Prod.map (Set.inclusion Set.subset_union_right) id) (ρ k C))
        (congrArg QMachine.shareRight
          ((bindPort_routeCorrupt (Stamped I (LG k)) (Stamped I B) (inside (D ∪ E)) _ C).trans
            (congrArg (QMachine.routeCorrupt C)
              (bindPort_bindPort (LG := Stamped I (LG k)) (B := Stamped I B) (inside (D ∪ E))
                (Prod.map (Set.inclusion Set.subset_union_left) id) (π k C)))))))).trans
    ((congrArg QMachine.shareRight (QMachine.routeCorrupt_comp C _ _)).trans (shareRight_comp _ _))

end Cslib.Crypto.Protocols.UC.Quantum.Live
end
