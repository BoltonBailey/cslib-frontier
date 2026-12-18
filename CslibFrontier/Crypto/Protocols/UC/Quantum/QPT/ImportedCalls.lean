/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QueryCoupling
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale

/-!
# Imported calls in quantum-machine activations

The cost of calling a subroutine depends on how often the caller invokes it. A uniform
bound of `n` on the caller and `m` on the subroutine gives at most `n * m` calls to its
imports. Both bounds apply to every activation, including those on unreachable states.
Private sampling and device operations do not invoke a subroutine.

## Main definitions

* `ImportedBound` counts imported calls per handler activation, with no condition on initialization.

## Main results

* `ImportedBound.ofBounded` forgets the cost of device operations and coins.
* `portCost_simulate` transfers a port budget through a cost-preserving or cheaper handler.
* `portCost_simulate_wireMap` preserves arbitrary port costs when relabeling wires.
* `ImportedBound.comp` multiplies the component allowances under composition.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum
open OracleComp (IsCostBounded)

variable {OA OB O ιI ιJ ιE : Type}
  {LI I : ιI → Type} {LJ J : ιJ → Type} {LE E : ιE → Type}

/-- An upper bound on the number of calls to imported ports per activation.
Local device operations and private samples cost zero. -/
@[expose] def ImportedBound (M : QMachine O LI I LE E) (n : ℕ) : Prop :=
  ∀ q (s : M.State), IsCostBounded (portCost (WZ := O ⊕ LE q) (fun _ => 1))
    ((M.handle q).run s) n

/-- Enlarging the call allowance preserves an imported-call bound. -/
theorem ImportedBound.mono {M : QMachine O LI I LE E} {n m : ℕ}
    (h : ImportedBound M n) (hn : n ≤ m) : ImportedBound M m :=
  fun q s => (h q s).mono hn

/-- A bound on all queries of a machine also bounds the calls to imported ports. -/
theorem ImportedBound.ofBounded {M : QMachine O LI I LE E} {n : ℕ}
    (h : M.IsBounded n) : ImportedBound M n :=
  fun q s => (h.2 q s).of_le (by rintro (_ | _ | _) <;> simp [portCost])

/-- A simulation preserves a port budget when device handlers have zero port cost
and each port handler costs at most the original port's charge. -/
theorem portCost_simulate {V V' α : Type} {cost : ιI → ℕ} {cost' : ιJ → ℕ}
    {handler : (q : QOp V ⊕ (Σ i, LI i ↪ V)) →
      ProbOracleComp (QPorts V' LJ J) (QPorts V LI I q)}
    {p : ProbOracleComp (QPorts V LI I) α} {n : ℕ}
    (h : IsCostBounded (portCost (WZ := V) cost) p n)
    (device : ∀ op, IsCostBounded (portCost (WZ := V') cost') (handler (.inl op)) 0)
    (port : ∀ i e, IsCostBounded (portCost (WZ := V') cost') (handler (.inr ⟨i, e⟩)) (cost i)) :
    IsCostBounded (portCost (WZ := V') cost') (ProbOracleComp.simulate handler p) n := by
  have splitCost {W ι : Type} {L : ι → Type} (c : ι → ℕ) :
      portCost (WZ := W) (LE := L) c =
        Sum.elim (fun _ => 0) (fun q => portCost c (.inr q)) := by
    funext q
    cases q <;> rfl
  rw [splitCost] at h ⊢
  refine ProbOracleComp.isCostBounded_simulate (handler := handler) ?_ h
  rw [← splitCost]
  rintro (op | ⟨i, e⟩)
  · exact device op
  · exact port i e

/-- Relabeling the wires of a program preserves its port cost. -/
theorem portCost_simulate_wireMap {V V' α : Type} (f : V ↪ V')
    {cost : ιI → ℕ} {p : ProbOracleComp (QPorts V LI I) α} {n : ℕ}
    (h : IsCostBounded (portCost (WZ := V) cost) p n) :
    IsCostBounded (portCost (WZ := V') cost)
      (ProbOracleComp.simulate (wireMap f) p) n := by
  refine portCost_simulate (handler := wireMap f) h ?_ ?_
  · exact fun op => IsCostBounded.query (spec := probOracleSpec (QPorts V' LI I))
      (.inr (.inl (op.map f)))
  · exact fun q e => IsCostBounded.query (spec := probOracleSpec (QPorts V' LI I))
      (.inr (.inr ⟨q, e.trans f⟩))

/-- The imported-call bound for sequential composition is the product of the two bounds. -/
theorem ImportedBound.comp {A : QMachine OA LJ J LE E} {B : QMachine OB LI I LJ J}
    {n m : ℕ} (hA : ImportedBound A n) (hB : ImportedBound B m) :
    ImportedBound (A.comp B) (n * m) := by
  intro q s
  rw [QMachine.comp_handle_run_below]
  apply (OracleComp.isCostBounded_map_iff _ _ _).mpr
  -- Charge the caller m for each activation of B.
  have h := (hA q s.1).mul_of_le (c := m)
    (by rintro (_ | _ | _) <;> simp [portCost] :
      ∀ i, portCost (LE := LJ) (WZ := OA ⊕ LE q) (fun _ => m) i ≤
        portCost (fun _ => 1) i * m)
  let M := B.below OA (Function.Embedding.refl ((OA ⊕ OB) ⊕ LE q))
  have hb : ∀ j (t : M.State),
      IsCostBounded (portCost (LE := LI) (WZ := (OA ⊕ OB) ⊕ LE q) (fun _ => 1))
        ((M.handle j).run t) (portCost (LE := LJ) (WZ := OA ⊕ LE q) (fun _ => m) (.inr j)) := by
    rintro (op | ⟨j, f⟩) t
    · change IsCostBounded _ (((B.below OA _).handle (.inl op)).run t) _
      rw [QMachine.below_handle_inl]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (IsCostBounded.query _)
    · change IsCostBounded _ (((B.below OA _).handle (.inr ⟨j, f⟩)).run t) _
      rw [QMachine.below_handle_inr]
      exact portCost_simulate_wireMap _ (hB j t)
  refine h.run_interpret (handler := M.handler) (fun j t => ?_) s.2
  rcases j with k | j
  · exact (IsCostBounded.query (spec := probOracleSpec (QPorts ((OA ⊕ OB) ⊕ LE q) LI I))
      (cost := portCost (fun _ => 1)) (.inl k)).bind (m := 0) (fun _ => .pure _ _)
  · exact hb j t

end Cslib.Crypto.Protocols.UC.Quantum
