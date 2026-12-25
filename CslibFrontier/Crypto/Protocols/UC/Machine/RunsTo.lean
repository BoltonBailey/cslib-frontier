/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Machine.Combinators
import CslibFrontier.Probability.PMF.Support

/-!
# Continuation-passing Hoare runner for closed UC interactive machines

Library infrastructure (no cited result): packages a continuation-passing Hoare-triple predicate
`Machine.RunsTo` for closed interactive machines `M : Machine OracleSpec.empty E`, together with
its monadic combinators (`pure`, `bind`, `mono`, `forRange`), deterministic and probabilistic
single-step introduction rules (`of_eq`, `of_pmf_bind`, `query_bind_of_eq`,
`query_bind_of_pmf_bind`), and top-level `Machine.run` evaluation (`eval_run_of_init_pure`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.Machine.RunsTo`: continuation-passing Hoare triple asserting that
  running `program` against a closed machine `M` from state `s` reaches `(a, s')` satisfying
  `Q (a, s')` with total probability `1`.

## Main results

* `Cslib.Crypto.Protocols.UC.Machine.RunsTo.eval_run_of_init_pure`: reduces `(M.run program).eval =
  PMF.pure true` to `M.RunsTo s₀ program (fun y => y.1 = true)` under deterministic initialization.
* `Cslib.Crypto.Protocols.UC.Machine.RunsTo.pure`,
  `Cslib.Crypto.Protocols.UC.Machine.RunsTo.bind`,
  `Cslib.Crypto.Protocols.UC.Machine.RunsTo.mono`,
  `Cslib.Crypto.Protocols.UC.Machine.RunsTo.forRange`: monadic, weakening, and bounded-loop rules.
* `Cslib.Crypto.Protocols.UC.Machine.RunsTo.of_eq`,
  `Cslib.Crypto.Protocols.UC.Machine.RunsTo.of_pmf_bind`,
  `Cslib.Crypto.Protocols.UC.Machine.RunsTo.query_bind_of_eq`,
  `Cslib.Crypto.Protocols.UC.Machine.RunsTo.query_bind_of_pmf_bind`: deterministic and
  probabilistic introduction and query-stepping rules.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Machine

variable {ιE : Type} {E : ιE → Type} {α β ι : Type}

/-- Continuation-passing Hoare triple for a closed interactive machine `M`: running `program` from
state `s` reaches outputs and final states satisfying `Q` with total probability `1`. -/
structure RunsTo (M : Machine OracleSpec.empty E) (s : M.State) (program : ProbOracleComp E α)
    (Q : α × M.State → Prop) : Prop where
  /-- Any continuation `f` evaluating to `PMF.pure true` on `Q` binds with
  `closeEval (M.runFrom program s)` to `PMF.pure true`. -/
  run : ∀ (f : α × M.State → PMF Bool),
    (∀ y, Q y → f y = PMF.pure true) →
    (closeEval (M.runFrom program s)).bind f = PMF.pure true

/-- Reduces `(M.run program).eval = PMF.pure true` to `M.RunsTo s₀ program (fun y => y.1 = true)`
when `M.init.eval = PMF.pure s₀`. -/
theorem RunsTo.eval_run_of_init_pure {M : Machine OracleSpec.empty E} {s₀ : M.State}
    {program : ProbOracleComp E Bool} (hinit : M.init.eval = PMF.pure s₀)
    (h : M.RunsTo s₀ program fun y => y.1 = true) :
    (M.run program).eval = PMF.pure true := by
  rw [Machine.eval_run_of_init_pure M program hinit, ← PMF.bind_pure_comp]
  exact h.run (PMF.pure ∘ Prod.fst) fun _ hy => congrArg PMF.pure hy

/-- Pure-return rule for `RunsTo`. -/
theorem RunsTo.pure {M : Machine OracleSpec.empty E} {s : M.State} {a : α}
    {Q : α × M.State → Prop} (h : Q (a, s)) :
    M.RunsTo s (Pure.pure a) Q :=
  ⟨fun _ hf => (PMF.pure_bind _ _).trans (hf (a, s) h)⟩

/-- Monadic bind rule for `RunsTo`, proved from `closeEval_runFrom_bind`. -/
theorem RunsTo.bind {M : Machine OracleSpec.empty E} {s : M.State}
    {p : ProbOracleComp E α} {k : α → ProbOracleComp E β}
    {Q : α × M.State → Prop} {R : β × M.State → Prop}
    (hp : M.RunsTo s p Q) (hk : ∀ a s', Q (a, s') → M.RunsTo s' (k a) R) :
    M.RunsTo s (p >>= k) R :=
  ⟨fun f hf => by
    rw [closeEval_runFrom_bind, PMF.bind_bind]
    exact hp.run (fun y => (closeEval (M.runFrom (k y.1) y.2)).bind f)
      fun ⟨a, s'⟩ h => (hk a s' h).run f hf⟩

/-- Deterministic single-step introduction rule for `RunsTo`. -/
theorem RunsTo.of_eq {M : Machine OracleSpec.empty E} {s s' : M.State} {a : α}
    {p : ProbOracleComp E α} {Q : α × M.State → Prop}
    (heq : closeEval (M.runFrom p s) = PMF.pure (a, s')) (hQ : Q (a, s')) :
    M.RunsTo s p Q :=
  ⟨fun f hf => by
    rw [heq, PMF.pure_bind]
    exact hf (a, s') hQ⟩

/-- Probabilistic single-step introduction rule for `RunsTo` over a `PMF.bind` distribution. -/
theorem RunsTo.of_pmf_bind {M : Machine OracleSpec.empty E} {s : M.State}
    {p : ProbOracleComp E α} {Q : α × M.State → Prop}
    (μ : PMF ι) (g : ι → α × M.State)
    (heq : closeEval (M.runFrom p s) = μ.bind fun x => PMF.pure (g x))
    (hQ : ∀ x ∈ μ.support, Q (g x)) :
    M.RunsTo s p Q :=
  ⟨fun f hf => by
    rw [heq, PMF.bind_bind]
    exact Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun x hx => by
      rw [PMF.pure_bind]
      exact hf (g x) (hQ x hx)⟩

/-- Steps a deterministic single-query activation `(M.handle q).run s` to `(r, s')` before
continuing with `k r` from `s'`. -/
theorem RunsTo.query_bind_of_eq {M : Machine OracleSpec.empty E} {q : ιE} {s s' : M.State}
    {r : E q} {k : E q → ProbOracleComp E β} {Q : β × M.State → Prop}
    (heq : closeEval ((M.handle q).run s) = PMF.pure (r, s'))
    (hk : M.RunsTo s' (k r) Q) :
    M.RunsTo s (ProbOracleComp.query q >>= k) Q :=
  ⟨fun f hf => by
    rw [closeEval_runFrom_query_pure M q s r s' k heq]
    exact hk.run f hf⟩

/-- Steps a probabilistic single-query activation `(M.handle q).run s` whose closed evaluation is
`μ.bind (fun x => PMF.pure (g x))` before continuing with `k (g x).1` from `(g x).2`. -/
theorem RunsTo.query_bind_of_pmf_bind {M : Machine OracleSpec.empty E} {q : ιE} {s : M.State}
    (μ : PMF ι) (g : ι → E q × M.State)
    {k : E q → ProbOracleComp E β} {Q : β × M.State → Prop}
    (heq : closeEval ((M.handle q).run s) = μ.bind fun x => PMF.pure (g x))
    (hk : ∀ x ∈ μ.support, M.RunsTo (g x).2 (k (g x).1) Q) :
    M.RunsTo s (ProbOracleComp.query q >>= k) Q :=
  ⟨fun f hf => by
    rw [closeEval_runFrom_query_bind, heq, PMF.bind_bind, PMF.bind_bind]
    exact Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun x hx => by
      rw [PMF.pure_bind]
      exact (hk x hx).run f hf⟩

/-- Postcondition weakening rule for `RunsTo`. -/
theorem RunsTo.mono {M : Machine OracleSpec.empty E} {s : M.State}
    {p : ProbOracleComp E α} {Q R : α × M.State → Prop}
    (hp : M.RunsTo s p Q) (h : ∀ y, Q y → R y) :
    M.RunsTo s p R :=
  ⟨fun f hf => hp.run f fun y hq => hf y (h y hq)⟩

/-- Bounded loop rule for `(List.range n).forM f` under an indexed state invariant `I`. -/
theorem RunsTo.forRange (M : Machine OracleSpec.empty E)
    (I : ℕ → M.State → Prop) (f : ℕ → ProbOracleComp E Unit) (K : ℕ)
    (hstep : ∀ j < K, ∀ s, I j s → M.RunsTo s (f j) fun y => I (j + 1) y.2) :
    ∀ n ≤ K, ∀ s, I 0 s → M.RunsTo s ((List.range n).forM f) fun y => I n y.2
  | 0, _, _, h0 => RunsTo.pure h0
  | n + 1, hn, s, h0 => by
    have hApp : ((List.range n ++ [n]).forM f) = ((List.range n).forM f >>= fun _ => f n) := by
      simp
    rw [List.range_succ, hApp]
    exact RunsTo.bind (RunsTo.forRange M I f K hstep n (Nat.le_of_succ_le hn) s h0)
      fun _ s1 h1 => hstep n (Nat.lt_of_succ_le hn) s1 h1

end Cslib.Crypto.Protocols.UC.Machine
