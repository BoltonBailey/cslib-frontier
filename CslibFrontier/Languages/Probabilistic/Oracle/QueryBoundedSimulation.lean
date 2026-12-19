/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Coupling
import CslibFrontier.Probability.PMF.Support

/-!
# Simulating query-bounded programs

A program with private coins runs against a real stateful oracle or against an ideal oracle that
depends on a hidden sample. The two are linked by a law `exp s` of the hidden sample given the
real oracle state and by a representation `rep s` of that state. When each external query keeps
the link, the whole program keeps it, retaining its result and the final oracle state.

The local link need only hold on states satisfying an invariant indexed by the remaining query
budget. Each query may use one unit of the budget, as when the invariant reserves room in a
bounded cache for every query still to come. Private samples use none.

## Main results

* `Cslib.ProbOracleComp.IsQueryBounded.run_interpret_bind_comm_of_invariant`: a link kept by every
  external query on the remaining budget is kept by a query-bounded program.
* `Cslib.ProbOracleComp.IsQueryBounded.run_interpret_invariant`: a budget-indexed invariant kept by
  every external query holds after a query-bounded program.
* `Cslib.ProbOracleComp.runWith_of_isQueryBounded_zero`: evaluating a `0`-query program against any
  two stateful oracles on the same initial state yields the same output and state distribution.
* `Cslib.ProbOracleComp.map_fst_runWith_of_isQueryBounded_zero`: projecting the return value of a
  `0`-query program gives the same output distribution across arbitrary stateful oracles and state
  types.
* `Cslib.ProbOracleComp.snd_eq_of_mem_support_runWith_zero`: a `0`-query program leaves the
  initial oracle state unchanged on every support element of `runWith`.
* `Cslib.ProbOracleComp.runWith_map_state_of_budget_invariant`: budget- and query-predicate-indexed
  state bisimulation for `runWith` on a query-bounded program.
-/

public section

namespace Cslib.ProbOracleComp

variable {Query α : Type} {spec : Query → Type}

/-- A query-bounded program keeps the link `(exp s).map (·, a, rep s)` between the real run and
an ideal run on a hidden sample, when every external query keeps it on states satisfying the
invariant `inv (rem + 1)` and leads to states satisfying `inv rem`. Private samples are fresh in
both runs. -/
theorem IsQueryBounded.run_interpret_bind_comm_of_invariant {σ₁ σ₂ γ : Type}
    (h₁ : (q : Query) → StateT σ₁ PMF (spec q))
    (h₂ : γ → (q : Query) → StateT σ₂ PMF (spec q))
    (exp : σ₁ → PMF γ) (rep : σ₁ → σ₂) (inv : ℕ → σ₁ → Prop)
    (hweaken : ∀ r s, inv (r + 1) s → inv r s)
    (hstep : ∀ rem q s, inv (rem + 1) s →
      ((h₁ q s).bind fun x => (exp x.2).map fun k => (k, x.1, rep x.2)) =
        ((exp s).bind fun k => (h₂ k q (rep s)).map fun y => (k, y.1, y.2)) ∧
      ∀ ans s', (ans, s') ∈ (h₁ q s).support → inv rem s')
    {program : ProbOracleComp spec α} {rem : ℕ} (hq : program.IsQueryBounded rem)
    {s : σ₁} (hinv : inv rem s) :
    (((OracleComp.interpret
      (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) h₁)
      program).run s).bind fun x => (exp x.2).map fun k => (k, x.1, rep x.2)) =
      ((exp s).bind fun k =>
        ((OracleComp.interpret
          (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) (h₂ k))
          program).run (rep s)).map fun y => (k, y.1, y.2)) ∧
    ∀ res s', (res, s') ∈ ((OracleComp.interpret
      (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) h₁)
      program).run s).support → inv 0 s' := by
  have hzero : ∀ r s, inv r s → inv 0 s := fun r => by
    induction r with
    | zero => exact fun _ h => h
    | succ r ih => exact fun s h => ih s (hweaken r s h)
  induction hq generalizing s with
  | pure a rem =>
    refine ⟨by simp only [interp_norm, pmf_norm, PMF.map], fun res s' hm => ?_⟩
    simp only [OracleComp.run_interpret_pure, Probability.PMF.monad_pure_eq_pure,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
    exact hm.2 ▸ hzero rem _ hinv
  | liftBind q cont rem _ ih =>
    have hcall : Probability.PMF.HiddenCoupling
        (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) h₁ q s) (exp s)
        (fun x => exp x.2) (fun x => (x.1, rep x.2))
        (fun k => OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) (h₂ k) q
          (rep s))
        (fun x => inv rem x.2) := by
      cases q with
      | inl n =>
        simp only [Sum.elim_inl, Nat.add_zero] at hinv
        refine ⟨?_, fun ⟨ans, s'⟩ hm =>
          (Probability.PMF.snd_eq_of_mem_support_map_pair hm).symm ▸ hinv⟩
        change ((ProbComp.unifOracle n).map (·, s)).bind _ =
          (exp s).bind fun k => ((ProbComp.unifOracle n).map (·, rep s)).map _
        simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
        exact PMF.bind_comm _ _ _
      | inr q =>
        simp only [Sum.elim_inr] at hinv
        exact ⟨(hstep rem q s hinv).1, fun x hx => (hstep rem q s hinv).2 x.1 x.2 hx⟩
    simp only [interp_norm, Probability.PMF.monad_bind_eq_bind]
    have h := hcall.bind (f₂ := fun k y => (OracleComp.interpret
        (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) (h₂ k))
        (cont y.1)).run y.2)
      fun x _ hx => ⟨(ih x.1 hx).1, fun b hb => (ih x.1 hx).2 b.1 b.2 hb⟩
    exact ⟨h.bind_eq, fun res s' hm => h.support_inv (res, s') hm⟩

/-- A budget-indexed invariant holds after a query-bounded program when every external query from
a state satisfying `inv (rem + 1)` leads to states satisfying `inv rem`. Private samples leave the
state unchanged. -/
theorem IsQueryBounded.run_interpret_invariant {σ : Type}
    (h : (q : Query) → StateT σ PMF (spec q)) (inv : ℕ → σ → Prop)
    (hweaken : ∀ r s, inv (r + 1) s → inv r s)
    (hstep : ∀ rem q s, inv (rem + 1) s → ∀ ans s', (ans, s') ∈ (h q s).support → inv rem s')
    {program : ProbOracleComp spec α} {rem : ℕ} (hq : program.IsQueryBounded rem)
    {s : σ} (hinv : inv rem s) :
    ∀ res s', (res, s') ∈ ((OracleComp.interpret
      (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) h)
      program).run s).support → inv 0 s' :=
  (hq.run_interpret_bind_comm_of_invariant h (fun _ => h) (fun _ => PMF.pure ()) id inv hweaken
    (fun rem q s hs => ⟨by simp only [PMF.pure_bind, PMF.pure_map]; rfl, hstep rem q s hs⟩)
    hinv).2

/-- A `0`-query program evaluated against any two stateful oracles on the same initial state yields
the same distribution of outputs and final states. -/
theorem runWith_of_isQueryBounded_zero {State : Type}
    (oracle₁ oracle₂ : (q : Query) → StateT State PMF (spec q))
    {program : ProbOracleComp spec α} (h : program.IsQueryBounded 0) (s : State) :
    ProbOracleComp.runWith oracle₁ program s = ProbOracleComp.runWith oracle₂ program s := by
  have hsat : program.QueriesSatisfy (fun _ => False) :=
    h.of_le fun q => by cases q <;> simp
  rw [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_eq_run_interpret]
  exact congrArg (fun x => StateT.run x s)
    (OracleComp.QueriesSatisfy.interpret_congr hsat fun q hq => by cases q <;> simp_all)

/-- Projecting the return value of a `0`-query program yields the same output distribution across
any two stateful oracles and state types. -/
theorem map_fst_runWith_of_isQueryBounded_zero {σ₁ σ₂ : Type}
    (oracle₁ : (q : Query) → StateT σ₁ PMF (spec q))
    (oracle₂ : (q : Query) → StateT σ₂ PMF (spec q))
    {program : ProbOracleComp spec α} (h : program.IsQueryBounded 0)
    (s₁ : σ₁) (s₂ : σ₂) :
    (ProbOracleComp.runWith oracle₁ program s₁).map Prod.fst =
      (ProbOracleComp.runWith oracle₂ program s₂).map Prod.fst := by
  have hro {σ : Type} (oracle : (q : Query) → StateT σ PMF (spec q)) (s : σ) :
      (ProbOracleComp.runWith oracle program s).map Prod.fst =
        OracleComp.evalWith
          (OracleComp.sumHandler ProbComp.unifOracle fun q => (oracle q s).map Prod.fst)
          program := by
    rw [runWith_of_isQueryBounded_zero oracle
      (fun q state => ((oracle q s).map Prod.fst).map (·, state)) h s,
      runWith_readOnly, PMF.map_comp, Function.comp_def]
    exact PMF.map_id _
  have hsat : program.QueriesSatisfy (fun _ => False) :=
    h.of_le fun q => by cases q <;> simp
  rw [hro oracle₁ s₁, hro oracle₂ s₂, OracleComp.evalWith_eq_interpret,
    OracleComp.evalWith_eq_interpret]
  exact OracleComp.QueriesSatisfy.interpret_congr hsat fun q hq => by cases q <;> simp_all

/-- A `0`-query program preserves the initial oracle state across every support element of
`runWith`. -/
theorem snd_eq_of_mem_support_runWith_zero {State : Type}
    (oracle : (q : Query) → StateT State PMF (spec q))
    {program : ProbOracleComp spec α} (h : program.IsQueryBounded 0) (s : State)
    {res : α × State} (hm : res ∈ (ProbOracleComp.runWith oracle program s).support) :
    res.2 = s := by
  rw [ProbOracleComp.runWith_eq_run_interpret] at hm
  exact (ProbOracleComp.IsQueryBounded.run_interpret_invariant oracle (fun r s' => r = 0 ∧ s' = s)
    (fun r _ ⟨hr, _⟩ => absurd hr (Nat.succ_ne_zero r))
    (fun rem _ _ ⟨hr, _⟩ => absurd hr (Nat.succ_ne_zero rem))
    h ⟨rfl, rfl⟩ res.1 res.2 hm).2

/-- Budget- and query-predicate-indexed state bisimulation for `ProbOracleComp.runWith`: when
every external query `q` satisfying `pred q` from an invariant state at step `k < Q` maps via
`rep` to `h₂` and preserves `inv (k + 1)`, `runWith h₁` maps via `rep` to `runWith h₂` along any
`Q`-bounded program whose queries satisfy `pred`. -/
theorem runWith_map_state_of_budget_invariant {σ₁ σ₂ : Type}
    (h₁ : (q : Query) → StateT σ₁ PMF (spec q))
    (h₂ : (q : Query) → StateT σ₂ PMF (spec q))
    (rep : σ₁ → σ₂) (inv : ℕ → σ₁ → Prop) (pred : Query → Prop) (Q : ℕ)
    (hstep : ∀ k q s, k < Q → pred q → inv k s →
      PMF.map (Prod.map id rep) (h₁ q s) = h₂ q (rep s) ∧
      ∀ a s', (a, s') ∈ (h₁ q s).support → inv (k + 1) s')
    {prog : ProbOracleComp spec α} {rem : ℕ}
    (hqb : prog.IsQueryBounded rem)
    (hql : prog.QueriesSatisfy pred)
    {k : ℕ} (hk : k + rem ≤ Q) {s : σ₁} (hs : inv k s) :
    PMF.map (Prod.map id rep) (ProbOracleComp.runWith h₁ prog s) =
      ProbOracleComp.runWith h₂ prog (rep s) := by
  induction hqb generalizing k s with
  | pure a rem =>
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map, Prod.map, id_eq]
  | liftBind q cont rem _ ih =>
    obtain ⟨hqSat, hqlCont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hql
    cases q with
    | inl m =>
      simp only [Sum.elim_inl, Nat.add_zero] at hk ⊢
      simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm, PMF.map,
        Function.comp_def]
      exact congrArg (PMF.bind _) (funext fun x => by
        simpa only [ProbOracleComp.runWith_eq_run_interpret, PMF.map, Function.comp_def] using
          ih x (hqlCont x) hk hs)
    | inr q =>
      simp only [Sum.elim_inr] at hk hqSat ⊢
      simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm, PMF.map,
        Function.comp_def, StateT.run]
      dsimp only [Bind.bind, StateT.bind]
      obtain ⟨hEq, hInvNext⟩ := hstep k q s (by omega) hqSat hs
      have hEq' : ((h₁ q s).bind fun x => PMF.pure (x.1, rep x.2)) = h₂ q (rep s) := by
        simpa only [PMF.map, Prod.map, id_eq, Function.comp_def] using hEq
      rw [← hEq']
      simp only [pmf_norm]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨ans, s'⟩ hmem => ?_
      simpa only [ProbOracleComp.runWith_eq_run_interpret, PMF.map, Function.comp_def,
        StateT.run] using ih ans (hqlCont ans) (by omega) (hInvNext ans s' hmem)

end Cslib.ProbOracleComp
