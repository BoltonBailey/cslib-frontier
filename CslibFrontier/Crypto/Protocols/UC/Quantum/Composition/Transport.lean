/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.MachineEquivalence
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate

/-!
# Changing private register placement before composition

Two machines can implement the same interface using different private wires
and different classical states. `runEq_comp_of_place` lets us compare their
activations before attaching a common backend. It extends the wire permutation
by the identity on the backend and on the wires lent by the caller.

When two machines exchange positions, `innerWires_trans_sumComm` and
`compWires_trans_sumComm` describe the placements of their private registers
after the exchange. Neither changes the order of the caller's loan.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.QMachine

open Cslib.Quantum

section Transport

variable {ιJ ιE A B D L : Type} {LJ J : ιJ → Type} {LE E : ιE → Type}

private theorem below_rename (P : QMachine D (fun _ : Empty => Empty) OracleSpec.empty LJ J)
    (e : A ≃ B) {β : Type} (p : ProbOracleComp (QPorts (A ⊕ L) LJ J) β) (s : P.State) :
    ProbOracleComp.simulate
        (wireMap (Equiv.sumCongr (Equiv.sumCongr e (Equiv.refl D)) (Equiv.refl L)).toEmbedding)
        ((P.below A (Function.Embedding.refl _)).runFrom p s) =
      (P.below B (Function.Embedding.refl _)).runFrom
        (ProbOracleComp.simulate (wireMap (Equiv.sumCongr e (Equiv.refl L)).toEmbedding) p) s := by
  symm
  refine (Machine.runFrom_simulate_left (P.below B (Function.Embedding.refl _))
    (P.below A (Function.Embedding.refl _)) _root_.id
    (wireMap (Equiv.sumCongr e (Equiv.refl L)).toEmbedding)
    (wireMap (Equiv.sumCongr (Equiv.sumCongr e (Equiv.refl D)) (Equiv.refl L)).toEmbedding)
    ?_ p s).trans (id_map _)
  rintro (op | ⟨j, f⟩) t
  · rw [wireMap_inl, Machine.runFrom_query, below_handle_inl, below_handle_inl,
      ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, wireMap_inl, Functor.map_map]
    have h : (Equiv.sumCongr e (Equiv.refl L)).toEmbedding.trans (compWires (OP := D)) =
        compWires.trans
          (Equiv.sumCongr (Equiv.sumCongr e (Equiv.refl D)) (Equiv.refl L)).toEmbedding := by
      ext x
      cases x <;> rfl
    refine congrArg (fun g : A ⊕ L ↪ (B ⊕ D) ⊕ L =>
      (fun a : op.action.Reply => (a, t)) <$> ProbOracleComp.query
      (spec := QPorts ((B ⊕ D) ⊕ L) (fun _ : Empty => Empty) OracleSpec.empty)
      (.inl (op.map g))) h
  · rw [wireMap_inr, Machine.runFrom_query, below_handle_inr, below_handle_inr,
      simulate_wireMap_wireMap]
    refine Eq.trans ?_ (id_map _).symm
    congr 2
    ext x
    rcases x with d | l
    · rfl
    · change compWires (OP := D) ((Equiv.sumCongr e (Equiv.refl L)) (f l)) =
        (Equiv.sumCongr (Equiv.sumCongr e (Equiv.refl D)) (Equiv.refl L))
          (compWires (f l))
      cases f l <;> rfl

/-- A state map and a wire permutation respecting open activations remain valid
after closing both machines with the same backend, for every reference system. -/
theorem runEq_comp_of_place [Wires A] [Wires B] [Wires D]
    (X : QMachine A LJ J LE E) (Y : QMachine B LJ J LE E)
    (P : QMachine D (fun _ : Empty => Empty) OracleSpec.empty LJ J)
    (e : A ≃ B) (f : X.State → Y.State) (init : Y.init.eval = X.init.eval.map f)
    (step : ∀ q s, (fun x => (x.1, f x.2)) <$> ProbOracleComp.simulate
      (wireMap (Equiv.sumCongr e (Equiv.refl (LE q))).toEmbedding) ((X.handle q).run s) =
      (Y.handle q).run (f s)) : RunEq (X.comp P) (Y.comp P) := by
  apply runEq_of_place (M := X.comp P) (N := Y.comp P) (Equiv.sumCongr e (Equiv.refl D))
    (Prod.map f _root_.id)
  · simp only [comp, ProbComp.eval_bind, ProbComp.eval_pure, init, PMF.map_bind, PMF.pure_map,
      PMF.bind_map]
    rfl
  · intro q s
    rcases s with ⟨a, b⟩
    change (fun x => (x.1, f x.2.1, x.2.2)) <$> ProbOracleComp.simulate
      (wireMap (Equiv.sumCongr (Equiv.sumCongr e (Equiv.refl D))
        (Equiv.refl (LE q))).toEmbedding) (((X.comp P).handle q).run (a, b)) =
        ((Y.comp P).handle q).run (f a, b)
    rw [comp_handle_run_below, comp_handle_run_below, ProbOracleComp.simulate_map,
      below_rename, ← step, Machine.runFrom_map, Functor.map_map, Functor.map_map]
    rfl

end Transport

variable {D O : Type}

/-- Exchange the register placement of the inner machine. -/
theorem innerWires_trans_sumComm {L : Type} :
    (innerWires (Function.Embedding.refl ((D ⊕ O) ⊕ L)) Function.Embedding.inr).trans
      (Equiv.sumCongr (Equiv.sumComm D O) (Equiv.refl L)).toEmbedding = compWires := by
  ext x
  cases x <;> rfl

/-- Exchange the register placement of the outer machine. -/
theorem compWires_trans_sumComm {L : Type} :
    compWires.trans (Equiv.sumCongr (Equiv.sumComm D O) (Equiv.refl L)).toEmbedding =
      innerWires (Function.Embedding.refl ((O ⊕ D) ⊕ L)) Function.Embedding.inr := by
  ext x
  cases x <;> rfl

end Cslib.Crypto.Protocols.UC.Quantum.QMachine
