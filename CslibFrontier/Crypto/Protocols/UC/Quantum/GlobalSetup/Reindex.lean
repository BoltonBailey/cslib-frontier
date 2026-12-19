/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
import CslibFrontier.Crypto.Protocols.UC.Quantum.MachineEquivalence
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.Simulate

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

/-- Local quantum operations pass through `onRight` unchanged. -/
@[simp] theorem onRight_inl (K E : J → Type) (f : Q → R) (op : QOp V) :
    onRight (B := B) (L := L) K E f (.inl op) = ProbOracleComp.query (Sum.inl op) := rfl

/-- Left-port calls pass through `onRight` with their wire loan unchanged. -/
@[simp] theorem onRight_inr_inl (K E : J → Type) (f : Q → R) (j : J)
    (e : K j ↪ V) : onRight (B := B) (L := L) K E f (.inr ⟨.inl j, e⟩) =
      ProbOracleComp.query (Sum.inr (Sigma.mk (Sum.inl j) e)) := rfl

/-- Right-port setup calls are reindexed along `f` by `onRight` with the same wire loan. -/
@[simp] theorem onRight_inr_inr (K E : J → Type) (f : Q → R) (q : Q)
    (e : L (f q) ↪ V) : onRight (B := B) (L := L) K E f (.inr ⟨.inr q, e⟩) =
      ProbOracleComp.query (Sum.inr (Sigma.mk (Sum.inr (f q)) e)) := rfl

/-- Stamping and placement commute, including on arbitrary adaptive continuations. -/
theorem onRight_wireMap (f : Q → R) (g : V ↪ W)
    (p : ProbOracleComp (QPorts V (Sum.elim K (fun a => L (f a)))
      (E ⊕ₒ (fun a => B (f a)))) α) :
    ProbOracleComp.simulate (wireMap g)
        (ProbOracleComp.simulate (Quantum.GlobalPort.onRight (B := B) (L := L) K E f) p) =
      ProbOracleComp.simulate (Quantum.GlobalPort.onRight (B := B) (L := L) K E f)
        (ProbOracleComp.simulate (wireMap g) p) :=
  ProbOracleComp.simulate_simulate_congr _ _ _ _ p fun
    | .inl _ | .inr ⟨.inl _, _⟩ | .inr ⟨.inr _, _⟩ =>
        (ProbOracleComp.simulate_query _ _).trans (ProbOracleComp.simulate_query _ _).symm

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
    ProbOracleComp.simulate (onRight (B := B) (L := LG) LK E (r ∘ t)) Z :=
  (ProbOracleComp.simulate_simulate _ _ Z).trans (congrArg (ProbOracleComp.simulate · Z)
    (funext fun
      | .inl _ | .inr ⟨.inl _, _⟩ | .inr ⟨.inr _, _⟩ => ProbOracleComp.simulate_query _ _))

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
      bindPort LG B (r ∘ t) M :=
  congrArg (QMachine.mk M.State M.init) (funext fun q => funext fun s =>
    (ProbOracleComp.simulate_simulate _ _ ((M.handle q).run s)).trans
      (congrArg (ProbOracleComp.simulate · ((M.handle q).run s))
        (funext fun | .inl _ | .inr ⟨_, _⟩ => ProbOracleComp.simulate_query _ _)))

section OnRightSim

variable {W ιI ιI' α : Type} {I : ιI → Type} {I' : ιI' → Type} (r : H → G)
  (big : Machine I' (QPorts W (Sum.elim LJ LG) (A ⊕ₒ B)))
  (small : Machine I (QPorts W (Sum.elim LJ (fun i => LG (r i))) (A ⊕ₒ (fun i => B (r i)))))
  (e : small.State → big.State) (τ : (i : ιI) → ProbOracleComp I' (I i))
  (hop : ∀ op s, (big.handle (.inl op)).run (e s) =
    Prod.map id e <$> ProbOracleComp.simulate τ ((small.handle (.inl op)).run s))
  (hl : ∀ j (w : LJ j ↪ W) s, (big.handle (.inr ⟨.inl j, w⟩)).run (e s) =
    Prod.map id e <$> ProbOracleComp.simulate τ ((small.handle (.inr ⟨.inl j, w⟩)).run s))
  (hr : ∀ g (w : LG (r g) ↪ W) s, (big.handle (.inr ⟨.inr (r g), w⟩)).run (e s) =
    Prod.map id e <$> ProbOracleComp.simulate τ ((small.handle (.inr ⟨.inr g, w⟩)).run s))

include hop hl hr in
private theorem onRight_step :
    ∀ q s, big.runFrom (onRight (L := LG) (B := B) LJ A r q) (e s) =
      Prod.map id e <$> ProbOracleComp.simulate τ ((small.handle q).run s) := by
  rintro (op | ⟨j | g, w⟩) st
  · simpa only [onRight_inl, Machine.runFrom_query] using hop op st
  · dsimp only [Sum.elim] at w
    simpa only [onRight_inr_inl, Machine.runFrom_query] using hl j w st
  · dsimp only [Sum.elim] at w
    simpa only [onRight_inr_inr, Machine.runFrom_query] using hr g w st

include hop hl hr in
/-- Simulation bridge for `Machine.runFrom` along `Quantum.GlobalPort.onRight`. -/
theorem runFrom_simulate_onRight
    (x : ProbOracleComp (QPorts W (Sum.elim LJ (fun i => LG (r i))) (A ⊕ₒ (fun i => B (r i)))) α)
    (s : small.State) :
    big.runFrom (ProbOracleComp.simulate (onRight (L := LG) (B := B) LJ A r) x) (e s) =
      Prod.map id e <$> ProbOracleComp.simulate τ (small.runFrom x s) :=
  Machine.runFrom_simulate_left big small e _ τ (onRight_step r big small e τ hop hl hr) x s

include hop hl hr in
/-- Simulation bridge for `Machine.link` along `Quantum.GlobalPort.onRight`. -/
theorem link_simulate_onRight (hinit : big.init = e <$> small.init)
    (x : ProbOracleComp (QPorts W (Sum.elim LJ (fun i => LG (r i))) (A ⊕ₒ (fun i => B (r i)))) α) :
    big.link (ProbOracleComp.simulate (onRight (L := LG) (B := B) LJ A r) x) =
      ProbOracleComp.simulate τ (small.link x) :=
  Machine.link_simulate_left big small e _ τ hinit (onRight_step r big small e τ hop hl hr) x

end OnRightSim

/-- Moving the view through the inner machine preserves adaptive calls and their loans. -/
private theorem below_bindPort (r : H → G)
    (M : QMachine P (fun i => LG (r i)) (fun i => B (r i)) LJ A) (f : (O ⊕ P) ⊕ L ↪ V) {α : Type}
    (x : ProbOracleComp (QPorts (O ⊕ L) (Sum.elim LJ (fun i => LG (r i)))
      (A ⊕ₒ (fun i => B (r i)))) α) (s : M.State) :
    ((bindPort LG B r M).shareRight.below O f).runFrom
      (ProbOracleComp.simulate (GlobalPort.onRight (L := LG) (B := B) LJ A r) x) s =
    ProbOracleComp.simulate (reindex LG B r) ((M.shareRight.below O f).runFrom x s) :=
  (runFrom_simulate_onRight (LG := LG) (B := B) (LJ := LJ) (A := A) r
    ((bindPort LG B r M).shareRight.below O f) (M.shareRight.below O f) id (reindex LG B r)
    (fun _ st =>
      (ProbOracleComp.simulate_map_query (reindex LG B r) (.inl _) (·, st)).symm.trans
        (id_map _).symm)
    (fun j w st => (ProbOracleComp.simulate_simulate_congr (wireMap (innerWires f w))
      (reindex LG B r) (reindex LG B r) (wireMap (innerWires f w)) ((M.handle j).run st) fun
        | .inl _ | .inr ⟨_, _⟩ =>
            (ProbOracleComp.simulate_query _ _).trans
              (ProbOracleComp.simulate_query _ _).symm).trans (id_map _).symm)
    (fun g w st => (simulate_wireMap_map_query (innerWires f w) (reindex LG B r)
      (shareRight_handle_inr (bindPort LG B r M) (r g) st)
      (shareRight_handle_inr M g st) rfl).trans (id_map _).symm)
    x s).trans (id_map _)

/-- Reindexing a composite is equivalent to reindexing the two machines separately. -/
theorem bindPort_comp_shareRight (r : H → G)
    (X : QMachine O (Sum.elim LJ (fun i => LG (r i))) (A ⊕ₒ (fun i => B (r i))) LK E)
    (M : QMachine P (fun i => LG (r i)) (fun i => B (r i)) LJ A) :
    bindPort LG B r (X.comp M.shareRight) =
      (bindRight LG B r X).comp (bindPort LG B r M).shareRight := by
  refine congrArg (QMachine.mk (X.State × M.State) (X.comp M.shareRight).init)
    (funext fun q => funext fun s => ?_)
  refine (congrArg (ProbOracleComp.simulate (reindex LG B r))
    (comp_handle_run_below X M.shareRight q s)).trans
    (Eq.trans ?_
      (comp_handle_run_below (bindRight LG B r X) (bindPort LG B r M).shareRight q s).symm)
  rw [ProbOracleComp.simulate_map]
  exact congrArg _ (below_bindPort r M _ _ s.2).symm

variable {n : ℕ} {In Out NetQ NetR : Type} {LP : Fin n × In → Type} {LN : NetQ → Type}

/-- Static corruption routing commutes with translation of the imported program. -/
theorem simulatePorts_routeCorrupt {K : Type} {A LK : K → Type}
    (σ : ∀ {V : Type} (q : QOp V ⊕ (Σ i, LK i ↪ V)),
      ProbOracleComp (QPorts V LG B) ((QPorts V LK A) q))
    (M : QMachine O LK A (Sum.elim LP LN) (protocolSpec n In Out NetQ NetR))
    (C : Finset (Fin n)) :
    simulatePorts σ (M.routeCorrupt C) = (simulatePorts σ M).routeCorrupt C := by
  refine congrArg (QMachine.mk M.State M.init) (funext fun q => funext fun s => ?_)
  dsimp only [QMachine.routeCorrupt] at s
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | j
  · by_cases hi : i ∈ C <;> simp only [simulatePorts, QMachine.routeCorrupt, hi, ↓reduceIte] <;> rfl
  · by_cases hi : i ∈ C
    · simp only [simulatePorts, QMachine.routeCorrupt, hi, ↓reduceIte, Functor.map, StateT.map,
        StateT.run]
      exact (ProbOracleComp.simulate_bind σ _ _).trans (congrArg _ (funext fun _ => rfl))
    · simp only [simulatePorts, QMachine.routeCorrupt, hi, ↓reduceIte]
      rfl
  · simp only [simulatePorts, QMachine.routeCorrupt, Functor.map, StateT.map, StateT.run]
    exact (ProbOracleComp.simulate_bind σ _ _).trans (congrArg _ (funext fun _ => rfl))

end Cslib.Crypto.Protocols.UC.Quantum.GlobalPort
