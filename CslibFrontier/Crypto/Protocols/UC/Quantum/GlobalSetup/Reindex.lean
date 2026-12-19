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
# Reindexing a shared quantum setup

A machine can address the setup through a local set of requests. A map `r : H → G`
sends these requests to the common setup. A request `i` carries the loan type and
reply type of `r i`, so reindexing changes neither the ordered loan nor the reply.
Distinct local requests may address the same setup request.

* `bindPort` changes the view of a machine whose only import is the setup.
* `bindRight` changes just the setup branch of a machine with a second import.
* `bindPort_comp_shareRight` pushes one change of view through a composition.
  This lets an outer protocol and its child use one setup with different request maps.
* `onRight_wireMap` commutes a change of view with placement of the caller's wires.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.GlobalPort

open Cslib.Quantum QMachine
open scoped Cslib.OracleSpec

section Routing

variable {Q R J V W α : Type} {B L : R → Type} {E K : J → Type}

/-- Rename the setup request, keeping local operations, local calls and wire loans intact. -/
@[expose] def onRight (K E : J → Type) (f : Q → R) :
    (q : QOp V ⊕ (Σ i : J ⊕ Q, Sum.elim K (fun a => L (f a)) i ↪ V)) →
      ProbOracleComp (QPorts V (Sum.elim K L) (E ⊕ₒ B))
        ((QPorts V (Sum.elim K (fun a => L (f a))) (E ⊕ₒ (fun a => B (f a)))) q)
  | .inl op => ProbOracleComp.query
      (spec := QPorts V (Sum.elim K L) (E ⊕ₒ B)) (.inl op)
  | .inr ⟨.inl j, e⟩ => ProbOracleComp.query
      (spec := QPorts V (Sum.elim K L) (E ⊕ₒ B)) (.inr ⟨.inl j, e⟩)
  | .inr ⟨.inr q, e⟩ => ProbOracleComp.query
      (spec := QPorts V (Sum.elim K L) (E ⊕ₒ B)) (.inr ⟨.inr (f q), e⟩)

/-- Stamping and placement commute, including on arbitrary adaptive continuations. -/
theorem onRight_wireMap (f : Q → R) (g : V ↪ W)
    (p : ProbOracleComp (QPorts V (Sum.elim K (fun a => L (f a)))
      (E ⊕ₒ (fun a => B (f a)))) α) :
    ProbOracleComp.simulate (wireMap g)
        (ProbOracleComp.simulate (Quantum.GlobalPort.onRight (B := B) (L := L) K E f) p) =
      ProbOracleComp.simulate (Quantum.GlobalPort.onRight (B := B) (L := L) K E f)
        (ProbOracleComp.simulate (wireMap g) p) := by
  rw [ProbOracleComp.simulate_simulate, ProbOracleComp.simulate_simulate]
  refine congrArg (fun h => ProbOracleComp.simulate h p) (funext fun q => ?_)
  rcases q with op | ⟨i | j, e⟩ <;>
    exact (ProbOracleComp.simulate_query _ _).trans (ProbOracleComp.simulate_query _ _).symm

end Routing

variable {G H J K V O P L : Type} {LG B : G → Type} {LJ A : J → Type}
  {LK E : K → Type}

/-- Successive renamings of setup calls compose in request order. -/
theorem onRight_onRight {U W α : Type} (r : H → G) (t : U → H)
    (Z : ProbOracleComp (QPorts W (Sum.elim LK (fun i => LG (r (t i))))
      (E ⊕ₒ (fun i => B (r (t i))))) α) :
    ProbOracleComp.simulate (onRight (B := B) (L := LG) LK E r)
      (ProbOracleComp.simulate (onRight (B := fun i => B (r i))
        (L := fun i => LG (r i)) LK E t) Z) =
    ProbOracleComp.simulate (onRight (B := B) (L := LG) LK E (r ∘ t)) Z := by
  rw [ProbOracleComp.simulate_simulate]
  refine congrArg (fun h => ProbOracleComp.simulate h Z) (funext fun q => ?_)
  rcases q with op | ⟨j | u, e⟩ <;> exact ProbOracleComp.simulate_query _ _

/-- Translate each activation, keeping the state type and initialization unchanged. -/
@[expose] def simulatePorts {K J : Type} {A LK : K → Type} {E LJ : J → Type}
    (σ : ∀ {V : Type} (q : QOp V ⊕ (Σ i, LK i ↪ V)),
      ProbOracleComp (QPorts V LG B) ((QPorts V LK A) q))
    (M : QMachine O LK A LJ E) : QMachine O LG B LJ E where
  State := M.State
  init := M.init
  handle q s := ProbOracleComp.simulate σ ((M.handle q).run s)

/-- Rename a setup request without moving any wires or changing a private operation. -/
@[expose] def reindex (LG B : G → Type) (r : H → G) :
    (q : QOp V ⊕ (Σ i : H, LG (r i) ↪ V)) →
      ProbOracleComp (QPorts V LG B) ((QPorts V (fun i => LG (r i)) (fun i => B (r i))) q)
  | .inl op => ProbOracleComp.query (spec := QPorts V LG B) (.inl op)
  | .inr ⟨i, e⟩ => ProbOracleComp.query (spec := QPorts V LG B) (.inr ⟨r i, e⟩)

/-- Reindex the setup calls of a machine with no other imports. -/
@[expose] def bindPort (LG B : G → Type) (r : H → G)
    (M : QMachine O (fun i => LG (r i)) (fun i => B (r i)) LK E) :
    QMachine O LG B LK E :=
  simulatePorts (reindex LG B r) M

/-- Reindex setup calls on the right and preserve calls on the left. -/
@[expose] def bindRight (LG B : G → Type) (r : H → G)
    (M : QMachine O (Sum.elim LJ (fun i => LG (r i))) (A ⊕ₒ (fun i => B (r i))) LK E) :
    QMachine O (Sum.elim LJ LG) (A ⊕ₒ B) LK E :=
  simulatePorts (onRight (B := B) (L := LG) LJ A r) M

/-- Two successive changes of view compose in request order. -/
theorem bindPort_bindPort {U : Type} (r : H → G) (t : U → H)
    (M : QMachine O (fun i => LG (r (t i))) (fun i => B (r (t i))) LK E) :
    bindPort LG B r (bindPort (fun i => LG (r i)) (fun i => B (r i)) t M) =
      bindPort LG B (r ∘ t) M := by
  refine congrArg (QMachine.mk M.State M.init) (funext fun q => funext fun s => ?_)
  simp only [bindPort, simulatePorts, StateT.run, ProbOracleComp.simulate_simulate]
  refine congrArg (fun h => ProbOracleComp.simulate h ((M.handle q).run s)) (funext fun i => ?_)
  rcases i with op | ⟨j, e⟩ <;> exact ProbOracleComp.simulate_query _ _

/-- Moving the view through the inner machine preserves adaptive calls and their loans. -/
private theorem below_bindPort (r : H → G)
    (M : QMachine P (fun i => LG (r i)) (fun i => B (r i)) LJ A)
    (f : (O ⊕ P) ⊕ L ↪ V) {α : Type}
    (x : ProbOracleComp (QPorts (O ⊕ L) (Sum.elim LJ (fun i => LG (r i)))
      (A ⊕ₒ (fun i => B (r i)))) α) (s : M.State) :
    ((bindPort LG B r M).shareRight.below O f).runFrom
      (ProbOracleComp.simulate (GlobalPort.onRight (L := LG) (B := B) LJ A r) x) s =
    ProbOracleComp.simulate (reindex LG B r) ((M.shareRight.below O f).runFrom x s) := by
  refine (Machine.runFrom_simulate_left ((bindPort LG B r M).shareRight.below O f)
    (M.shareRight.below O f) id (GlobalPort.onRight (L := LG) (B := B) LJ A r)
    (reindex LG B r) (fun q st => ?_) x s).trans (id_map _)
  rcases q with op | ⟨j | g, e⟩
  · erw [id_map, Machine.runFrom_query, below_handle_inl, below_handle_inl,
      ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]
    rfl
  · erw [id_map, Machine.runFrom_query, below_handle_inr, below_handle_inr,
      shareRight_handle_inl, shareRight_handle_inl]
    simp only [bindPort, simulatePorts, StateT.run]
    erw [ProbOracleComp.simulate_simulate, ProbOracleComp.simulate_simulate]
    refine congrArg (fun h => ProbOracleComp.simulate h ((M.handle j).run st)) ?_
    funext i
    rcases i with op | ⟨j, u⟩ <;>
      exact (ProbOracleComp.simulate_query _ _).trans (ProbOracleComp.simulate_query _ _).symm
  · erw [id_map, Machine.runFrom_query, below_handle_inr, below_handle_inr,
      shareRight_handle_inr, shareRight_handle_inr, ProbOracleComp.simulate_map]

/-- Reindexing a composite is equivalent to reindexing the two machines separately. -/
theorem bindPort_comp_shareRight (r : H → G)
    (X : QMachine O (Sum.elim LJ (fun i => LG (r i))) (A ⊕ₒ (fun i => B (r i))) LK E)
    (M : QMachine P (fun i => LG (r i)) (fun i => B (r i)) LJ A) :
    bindPort LG B r (X.comp M.shareRight) =
      (bindRight LG B r X).comp (bindPort LG B r M).shareRight := by
  have h : ∀ q (s : X.State × M.State),
      ((bindPort LG B r (X.comp M.shareRight)).handle q).run s =
      (((bindRight LG B r X).comp (bindPort LG B r M).shareRight).handle q).run s := by
    intro q s
    change ProbOracleComp.simulate (reindex LG B r)
      (((X.comp M.shareRight).handle q).run s) = _
    erw [comp_handle_run_below, comp_handle_run_below, ProbOracleComp.simulate_map, below_bindPort]
    rfl
  exact congrArg (QMachine.mk (X.State × M.State) (X.comp M.shareRight).init)
    (funext fun q => funext (h q))

variable {n : ℕ} {In Out NetQ NetR : Type} {LP : Fin n × In → Type} {LN : NetQ → Type}

/-- Static corruption routing commutes with translation of the imported program. -/
theorem simulatePorts_routeCorrupt {K : Type} {A LK : K → Type}
    (σ : ∀ {V : Type} (q : QOp V ⊕ (Σ i, LK i ↪ V)),
      ProbOracleComp (QPorts V LG B) ((QPorts V LK A) q))
    (M : QMachine O LK A (Sum.elim LP LN) (protocolSpec n In Out NetQ NetR))
    (C : Finset (Fin n)) :
    simulatePorts σ (M.routeCorrupt C) = (simulatePorts σ M).routeCorrupt C := by
  refine congrArg (QMachine.mk M.State M.init) (funext fun q => funext fun s => ?_)
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | j
  · by_cases hi : i ∈ C <;> simp only [simulatePorts, QMachine.routeCorrupt, hi, ↓reduceIte] <;> rfl
  · by_cases hi : i ∈ C <;> simp only [simulatePorts, QMachine.routeCorrupt, hi, ↓reduceIte]
    · erw [StateT.run_map (m := ProbOracleComp _), ProbOracleComp.simulate_map]
      exact (StateT.run_map (Sum.inl (β := NetR)) ((simulatePorts σ M).handle (.inl (i, x))) s).symm
    · rfl
  · simp only [simulatePorts, QMachine.routeCorrupt]
    erw [StateT.run_map (m := ProbOracleComp _), ProbOracleComp.simulate_map]
    exact (StateT.run_map (Sum.inr (α := Option Out)) ((simulatePorts σ M).handle (.inr j)) s).symm

end Cslib.Crypto.Protocols.UC.Quantum.GlobalPort
