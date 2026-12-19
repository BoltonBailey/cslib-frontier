/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.MachineEquivalence
import CslibFrontier.Crypto.Protocols.UC.Quantum.Parallel

/-!
# Forwarding quantum calls

`QMachine.forward` passes each call and its wire loan to the same port on the
machine below it. `QMachine.forward_run` shows that a caller sees the same outcome
distribution with or without the forwarder, even with an entangled reference.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum

/-- The forwarding machine has no private wires and makes one imported call, lending precisely
the wires it receives. -/
@[expose] def QMachine.forward {ι : Type} (L S : ι → Type) : QMachine Empty L S L S where
  State := Unit
  init := pure ()
  handle q := StateT.lift (ProbOracleComp.query (spec := QPorts (Empty ⊕ L q) L S)
    (.inr ⟨q, Function.Embedding.inr⟩))

/-- A stateless forwarder in front of a closed machine preserves its behavior
for every caller and initial joint state. -/
theorem QMachine.forward_run {ι O : Type} {L S : ι → Type} [Wires O]
    (P : QMachine O (fun _ : Empty => Empty) OracleSpec.empty L S) :
    RunEq ((forward L S).comp P) P := by
  let e : Empty ⊕ O ≃ O := Equiv.emptySum Empty O
  intro W Ref α _ _ _ Z ρ
  refine runEq_of_place (M := (forward L S).comp P) (N := P) e Prod.snd ?_ ?_ Z ρ
  · simp only [forward, QMachine.comp, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    change P.init.eval = PMF.map Prod.snd (PMF.map (Prod.mk ()) P.init.eval)
    rw [PMF.map_comp]
    exact (PMF.map_id _).symm
  · intro q s
    rcases s with ⟨a, b⟩
    have h : ((((forward L S).comp P).handle q).run (a, b)) =
        (fun x => (x.1, a, x.2)) <$> ProbOracleComp.simulate
          (wireMap (QMachine.Parallel.rightWires Empty O (L q))) ((P.handle q).run b) := by
      rw [QMachine.comp_handle_run_below]
      have h' := QMachine.Parallel.below_forward (OA := Empty) P q a b
      refine (congrArg (fun p => Equiv.prodAssoc _ _ _ <$> p) h').trans ?_
      rw [Functor.map_map]
      rfl
    change (fun x => (x.1, x.2.2)) <$> ProbOracleComp.simulate
      (wireMap (Equiv.sumCongr e (Equiv.refl (L q))).toEmbedding)
      ((((forward L S).comp P).handle q).run (a, b)) = _
    have he : (QMachine.Parallel.rightWires Empty O (L q)).trans
        (Equiv.sumCongr e (Equiv.refl (L q))).toEmbedding = (Equiv.refl _).toEmbedding := by
      ext x
      cases x <;> rfl
    rw [h, ProbOracleComp.simulate_map, simulate_wireMap_wireMap, he, simulate_wireMap_refl,
      Functor.map_map]
    exact id_map _

end Cslib.Crypto.Protocols.UC.Quantum
