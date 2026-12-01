/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Execution
public import CslibFrontier.Crypto.Protocols.UC.Linking
import CslibFrontier.Probability.PMF.Bind

/-!
# Relating two machines through a state kernel

Two machines over the same export interface can hold the same information in different
shapes. A typical case is a machine that samples a value when it starts and a machine that
samples the value only when it is first needed. No function between the two state spaces
relates such a pair, because a state of the first machine contains a value that the second
has not drawn yet. A *kernel* does: a map sending each state of the second machine to a
distribution over states of the first, which records the law of the values still to be
drawn.

This file shows that a kernel which commutes with every activation, on the states satisfying
an invariant that activations preserve, commutes with the run of every program, and that two
machines related in this way give every program the same outcome distribution. The
statements are exact equalities of outcome distributions, with no error term. They are
bookkeeping lemmas for the machine model of this library and are not taken from the
literature.

## Main results

* `Cslib.Crypto.Protocols.UC.Machine.closeEval_runFrom_kernel`: the kernel commutes with running
  a program from a state satisfying the invariant.
* `Cslib.Crypto.Protocols.UC.Machine.eval_run_eq_of_kernel`: two machines related by a kernel
  give every program the same outcome distribution.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: the framework whose executions
  the machines of this library model. The lemmas of this file are not results of that text.
-/

public section

namespace Cslib.Crypto.Protocols.UC

namespace Machine

variable {ιE : Type} {E : ιE → Type} {α : Type}

/-- A coin activation returns a uniform sample and leaves the state unchanged. -/
private theorem closeEval_handler_coin (M : Machine OracleSpec.empty E) (k : ℕ)
    (s : M.State) :
    closeEval ((M.handler (.inl k)).run s) =
      (ProbComp.unifFin k).eval.bind fun a => PMF.pure (a, s) := by
  change closeEval ((StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))).run s) = _
  rw [StateT.run_lift, closeEval_bind, closeEval_sample]
  rfl

/-- The kernel equation and the preservation of the invariant for every activation of the
handler of a machine, coin activations included. -/
private theorem handler_kernel (M₁ M₂ : Machine OracleSpec.empty E) (Inv : M₂.State → Prop)
    (μ : M₂.State → PMF M₁.State)
    (step : ∀ (q : ιE) (s : M₂.State), Inv s →
      (μ s).bind (fun s₁ => closeEval ((M₁.handle q).run s₁)) =
        (closeEval ((M₂.handle q).run s)).bind fun y => (μ y.2).map fun s₁ => (y.1, s₁))
    (keep : ∀ (q : ιE) (s : M₂.State), Inv s →
      ∀ y ∈ (closeEval ((M₂.handle q).run s)).support, Inv y.2)
    (q : ℕ ⊕ ιE) (s : M₂.State) (hs : Inv s) :
    ((μ s).bind (fun s₁ => closeEval ((M₁.handler q).run s₁)) =
        (closeEval ((M₂.handler q).run s)).bind fun y => (μ y.2).map fun s₁ => (y.1, s₁)) ∧
      ∀ y ∈ (closeEval ((M₂.handler q).run s)).support, Inv y.2 := by
  rcases q with k | e
  · refine ⟨?_, fun y hy => ?_⟩
    · refine (congrArg (PMF.bind (μ s))
        (funext fun s₁ => closeEval_handler_coin M₁ k s₁)).trans ?_
      rw [closeEval_handler_coin, PMF.bind_bind]
      refine (PMF.bind_comm _ _ _).trans ?_
      refine Probability.PMF.bind_congr_on_support _ _ _ fun a _ => ?_
      rw [PMF.pure_bind]
      rfl
    · rw [closeEval_handler_coin] at hy
      obtain ⟨a, -, ha⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy
      rw [(PMF.mem_support_pure_iff _ _).mp ha]
      exact hs
  · exact ⟨step e s hs, keep e s hs⟩

/-- **Kernel intertwining for runs.** Let `μ` send each state of `M₂` to a distribution over
states of `M₁`. Suppose that on every state `s` of `M₂` satisfying `Inv`, drawing a state of
`M₁` from `μ s` and then running an activation of `M₁` gives the same joint distribution of
reply and state as running the activation of `M₂` from `s` and then drawing the state of
`M₁` from `μ` at the new state (`step`), and that activations of `M₂` preserve `Inv`
(`keep`). Then the same holds with any program in place of a single activation.

A relation between single states cannot express this when one machine samples early what
the other samples late: the kernel carries the distribution of the values not drawn yet. -/
theorem closeEval_runFrom_kernel (M₁ M₂ : Machine OracleSpec.empty E) (Inv : M₂.State → Prop)
    (μ : M₂.State → PMF M₁.State)
    (step : ∀ (q : ιE) (s : M₂.State), Inv s →
      (μ s).bind (fun s₁ => closeEval ((M₁.handle q).run s₁)) =
        (closeEval ((M₂.handle q).run s)).bind fun y => (μ y.2).map fun s₁ => (y.1, s₁))
    (keep : ∀ (q : ιE) (s : M₂.State), Inv s →
      ∀ y ∈ (closeEval ((M₂.handle q).run s)).support, Inv y.2)
    (program : ProbOracleComp E α) (s : M₂.State) (hs : Inv s) :
    (μ s).bind (fun s₁ => closeEval (M₁.runFrom program s₁)) =
      (closeEval (M₂.runFrom program s)).bind fun y => (μ y.2).map fun s₁ => (y.1, s₁) := by
  induction program using OracleComp.induction generalizing s with
  | pure a =>
    change (μ s).bind (fun s₁ => PMF.pure (a, s₁)) =
      (PMF.pure (a, s)).bind fun y => (μ y.2).map fun s₁ => (y.1, s₁)
    rw [PMF.pure_bind]
    rfl
  | query_bind q cont ih =>
    obtain ⟨hq, hkeep⟩ := handler_kernel M₁ M₂ Inv μ step keep q s hs
    simp only [PFunctor.FreeM.bind_eq_bind, runFrom_bind, runFrom_call, closeEval_bind]
    rw [← PMF.bind_bind, hq, PMF.bind_bind, PMF.bind_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun y hy => ?_
    exact (PMF.bind_map _ _ _).trans (ih y.1 y.2 (hkeep y hy))

/-- The outcome distribution of a run: draw the initial state, run the program from it and
forget the final state. -/
private theorem eval_run_eq (M : Machine OracleSpec.empty E) (program : ProbOracleComp E α) :
    (M.run program).eval =
      M.init.eval.bind fun s => (closeEval (M.runFrom program s)).map Prod.fst := by
  change closeEval (M.link program) = _
  simp only [link, closeEval_bind, closeEval_sample, closeEval_map]

/-- Two machines related by a kernel as in `Machine.closeEval_runFrom_kernel` give every
program the same outcome distribution, provided the kernel carries the initial distribution
of `M₂` to that of `M₁` (`init`) and every initial state of `M₂` satisfies the invariant
(`hinit`). -/
theorem eval_run_eq_of_kernel (M₁ M₂ : Machine OracleSpec.empty E) (Inv : M₂.State → Prop)
    (μ : M₂.State → PMF M₁.State)
    (step : ∀ (q : ιE) (s : M₂.State), Inv s →
      (μ s).bind (fun s₁ => closeEval ((M₁.handle q).run s₁)) =
        (closeEval ((M₂.handle q).run s)).bind fun y => (μ y.2).map fun s₁ => (y.1, s₁))
    (keep : ∀ (q : ιE) (s : M₂.State), Inv s →
      ∀ y ∈ (closeEval ((M₂.handle q).run s)).support, Inv y.2)
    (init : M₁.init.eval = M₂.init.eval.bind μ)
    (hinit : ∀ s ∈ M₂.init.eval.support, Inv s)
    (program : ProbOracleComp E α) :
    (M₁.run program).eval = (M₂.run program).eval := by
  rw [eval_run_eq, eval_run_eq, init, PMF.bind_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun s hs => ?_
  have h := congrArg (PMF.map Prod.fst)
    (closeEval_runFrom_kernel M₁ M₂ Inv μ step keep program s (hinit s hs))
  have hc : ∀ y : α × M₂.State,
      (μ y.2).map (Prod.fst ∘ fun s₁ => (y.1, s₁)) = PMF.pure y.1 :=
    fun y => PMF.bind_const (μ y.2) (PMF.pure y.1)
  simp only [PMF.map_bind, PMF.map_comp, hc] at h
  exact h

end Machine

end Cslib.Crypto.Protocols.UC
