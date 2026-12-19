/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-!
# Stateful oracle substitution preserving private randomness

`ProbOracleComp.simulateState handler program` interprets the external calls of `program` through
a stateful handler `handler : (q : Query) → StateT σ (ProbOracleComp spec') (spec q)` targeting an
outer oracle `spec'`, while forwarding every private `ProbComp.unifFin` sample unchanged.

Unlike stateless `ProbOracleComp.simulate`, the handler threads private state `σ` across calls;
unlike closed `ProbOracleComp.runState`, the handler itself may query an outer oracle `spec'`.
This matches stateful reduction wrappers (such as multi-key hybrid reductions and stateful
protocol challengers) while remaining inside the free-monadic `ProbOracleComp` language.

## Main definitions

* `Cslib.ProbOracleComp.simulateState`: stateful oracle substitution into
  `StateT σ (ProbOracleComp spec') α`.
* `Cslib.ProbOracleComp.fuseStateHandler`: fuse two nested stateful oracle handlers over the
  product state `σ × τ`.

## Main results

* `Cslib.ProbOracleComp.simulateState_isQueryBounded`: a `k`-query stateful handler scales a
  `Q`-query budget to `k * Q`.
* `Cslib.ProbOracleComp.QueriesSatisfy.simulateState`,
  `Cslib.ProbOracleComp.simulateState_queriesSatisfy`: outer query predicates propagate through
  stateful substitution.
* `Cslib.ProbOracleComp.run_simulateState`: running a statefully substituted program against a
  memoryless outer oracle collapses to `ProbOracleComp.runState`.
* `Cslib.ProbOracleComp.runState_simulateState`: running a statefully substituted program against
  a stateful outer oracle collapses to `ProbOracleComp.runState` on the joint state.
* `Cslib.ProbOracleComp.simulateState_simulate`: composing a stateless substitution with a
  stateful substitution pushes the stateful handler into the substitution handler.
* `Cslib.ProbOracleComp.simulate_simulateState`: commuting an outer stateless substitution through
  stateful `simulateState`.
* `Cslib.ProbOracleComp.map_simulateState_simulateState`: collapsing two nested `simulateState`
  substitutions into a single `simulateState` execution against `fuseStateHandler`.
* `Cslib.ProbOracleComp.runWith_simulateState`: running a statefully substituted program against
  an external stateful `PMF` oracle collapses to `ProbOracleComp.runWith` on the joint state.

## References

This extends `CslibFrontier.Languages.Probabilistic.Oracle.Substitution` (which follows the
separation of untouched sampling effects from simulated oracles in VCVio) to stateful handlers in
`StateT σ (ProbOracleComp spec')`, using `Cslib.OracleComp.interpret` and its monad-morphism and
nested-interpretation laws.
-/

public section

namespace Cslib.ProbOracleComp

section Definitions

variable {Query Query' : Type} {spec : Query → Type} {spec' : Query' → Type} {σ α β : Type}

/-- Stateful oracle substitution: interpret a `ProbOracleComp spec α` using a stateful handler
targeting an outer oracle `spec'`, forwarding private `unifFin` samples unchanged. -/
@[expose] def simulateState (handler : (q : Query) → StateT σ (ProbOracleComp spec') (spec q))
    (program : ProbOracleComp spec α) : StateT σ (ProbOracleComp spec') α :=
  OracleComp.interpret
    (OracleComp.sumHandler
      (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
      handler)
    program

/-- Stateful substitution leaves a returned value and state unchanged. -/
@[simp] theorem simulateState_pure
    (handler : (q : Query) → StateT σ (ProbOracleComp spec') (spec q)) (a : α) :
    simulateState handler (pure a) = pure a := rfl

/-- Stateful substitution preserves sequential composition. -/
@[simp] theorem simulateState_bind
    (handler : (q : Query) → StateT σ (ProbOracleComp spec') (spec q))
    (program : ProbOracleComp spec α) (next : α → ProbOracleComp spec β) :
    simulateState handler (program >>= next) =
      (simulateState handler program >>= fun a => simulateState handler (next a)) :=
  OracleComp.interpret_bind _ _ _

/-- Stateful substitution preserves deterministic postprocessing. -/
@[simp] theorem simulateState_map
    (handler : (q : Query) → StateT σ (ProbOracleComp spec') (spec q))
    (f : α → β) (program : ProbOracleComp spec α) :
    simulateState handler (f <$> program) = f <$> simulateState handler program :=
  OracleComp.interpret_map _ _ _

/-- A single external query is answered by the stateful handler. -/
@[simp] theorem simulateState_query
    (handler : (q : Query) → StateT σ (ProbOracleComp spec') (spec q)) (q : Query) :
    simulateState handler (query q) = handler q :=
  interpret_query _ _ _

/-- Private samples are forwarded unchanged and leave the handler state untouched. -/
@[simp] theorem simulateState_sample
    (handler : (q : Query) → StateT σ (ProbOracleComp spec') (spec q))
    (program : ProbComp α) :
    simulateState handler (sample program) = StateT.lift (sample program) := by
  funext s
  change (simulateState handler (sample program)).run s = _
  rw [simulateState]
  simpa only [StateT.lift, bind_pure_comp] using run_interpret_lift_sample handler program s

end Definitions

section Budgets

private lemma isCostBounded_scale {ι : Type*} {spec : OracleSpec ι} {α : Type*}
    {cost : ι → ℕ} {program : OracleComp spec α} {n : ℕ}
    (h : OracleComp.IsCostBounded cost program n) (k : ℕ) :
    OracleComp.IsCostBounded (fun q => k * cost q) program (k * n) := by
  induction h with
  | pure a n => exact .pure a (k * n)
  | liftBind q cont n _ ih =>
    rw [Nat.mul_add]
    exact .liftBind q cont (k * n) ih

/-- If every handler call makes at most `k` outer oracle queries, `simulateState` scales a `Q`-query
budget to `k * Q`. -/
theorem simulateState_isQueryBounded {Query Query' : Type}
    {spec : Query → Type} {spec' : Query' → Type} {σ α : Type}
    (handler : (q : Query) → StateT σ (ProbOracleComp spec') (spec q))
    {k Q : ℕ} (hh : ∀ q s, (handler q s).IsQueryBounded k)
    {program : ProbOracleComp spec α} (hp : program.IsQueryBounded Q) (s₀ : σ) :
    ((simulateState handler program).run s₀).IsQueryBounded (k * Q) := by
  have hscaled : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => k)) program (k * Q) :=
    (isCostBounded_scale hp k).of_le fun q => by
      cases q <;> simp only [Sum.elim_inl, Sum.elim_inr, Nat.mul_zero, Nat.mul_one, le_refl]
  exact IsCostBounded.run_interpret hh hscaled s₀

/-- If every external query of `program` satisfies `p`, and every handler call on a query
satisfying `p` satisfies `p'`, then `(simulateState handler program).run s₀` satisfies `p'`. -/
theorem QueriesSatisfy.simulateState {Query Query' : Type}
    {spec : Query → Type} {spec' : Query' → Type} {σ α : Type}
    {p : Query → Prop} {p' : Query' → Prop}
    {program : ProbOracleComp spec α} (hp : program.QueriesSatisfy p)
    (handler : (q : Query) → StateT σ (ProbOracleComp spec') (spec q))
    (hh : ∀ q, p q → ∀ s, (handler q s).QueriesSatisfy p') (s₀ : σ) :
    ((simulateState handler program).run s₀).QueriesSatisfy p' := by
  induction program generalizing s₀ with
  | pure a => exact OracleComp.QueriesSatisfy.pure (a, s₀)
  | liftBind q cont ih =>
    obtain ⟨hq, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hp
    cases q with
    | inl n =>
      change ((ProbOracleComp.simulateState handler
        (ProbOracleComp.sample (ProbComp.unifFin n) >>= cont)).run s₀).QueriesSatisfy p'
      simp only [simulateState_bind, simulateState_sample, StateT.run_bind, StateT.run_lift,
        bind_assoc, pure_bind]
      exact (QueriesSatisfy.sample (ProbComp.unifFin n)).bind fun a => ih a (hcont a) s₀
    | inr q =>
      change ((ProbOracleComp.simulateState handler
        (ProbOracleComp.query q >>= cont)).run s₀).QueriesSatisfy p'
      simp only [simulateState_bind, simulateState_query, StateT.run_bind]
      exact (hh q hq s₀).bind fun res => ih res.1 (hcont res.1) res.2

/-- If every handler call satisfies outer query predicate `p'`, so does `simulateState`. -/
theorem simulateState_queriesSatisfy {Query Query' : Type}
    {spec : Query → Type} {spec' : Query' → Type} {σ α : Type}
    (handler : (q : Query) → StateT σ (ProbOracleComp spec') (spec q))
    {p' : Query' → Prop} (hh : ∀ q s, (handler q s).QueriesSatisfy p')
    (program : ProbOracleComp spec α) (s₀ : σ) :
    ((simulateState handler program).run s₀).QueriesSatisfy p' :=
  (QueriesSatisfy.of_forall (fun _ => trivial) program).simulateState handler (fun q _ => hh q) s₀

end Budgets

section Composition

private lemma isMonadHom_run {Query : Type} {spec : Query → Type}
    (O : (q : Query) → ProbComp (spec q)) :
    IsMonadHom (ProbOracleComp spec) ProbComp (fun p => p.run O) :=
  .mk' (fun a => run_pure a O) (fun p next => run_bind p next O)

/-- Running a statefully substituted program against a memoryless outer oracle `O` equals running
the original program with `runState` against the handler evaluated under `O`. -/
theorem run_simulateState {Query Query' : Type}
    {spec : Query → Type} {spec' : Query' → Type} {σ α : Type}
    (handler : (q : Query) → StateT σ (ProbOracleComp spec') (spec q))
    (program : ProbOracleComp spec α) (s₀ : σ)
    (O : (q : Query') → ProbComp (spec' q)) :
    ((simulateState handler program).run s₀).run O =
      (program.runState fun q s => ((handler q).run s).run O).run s₀ := by
  rw [simulateState, OracleComp.map_run_interpret (isMonadHom_run O), runState]
  congr 2 with q s : 2
  cases q with
  | inl n =>
    change (StateT.lift (sample (ProbComp.unifFin n)) s).run O = StateT.lift (ProbComp.unifFin n) s
    simp only [StateT.lift, run_bind, run_sample, run_pure]
  | inr q => rfl

/-- Running a statefully substituted program against a stateful outer oracle `O` collapses into a
single `runState` execution over the joint state `σ × τ`. -/
theorem runState_simulateState {Query Query' : Type}
    {spec : Query → Type} {spec' : Query' → Type} {σ τ α : Type}
    (handler : (q : Query) → StateT σ (ProbOracleComp spec') (spec q))
    (program : ProbOracleComp spec α) (s₀ : σ)
    (O : (q : Query') → StateT τ ProbComp (spec' q)) (t₀ : τ) :
    (((simulateState handler program).run s₀).runState O).run t₀ =
      (fun ⟨a, s, t⟩ => ((a, s), t)) <$>
        (program.runState fun q st =>
          (fun ⟨⟨r, s'⟩, t'⟩ => (r, s', t')) <$>
            (((handler q).run st.1).runState O).run st.2).run (s₀, t₀) := by
  rw [runState, simulateState, OracleComp.run_interpret_run_interpret, runState]
  congr 3 with q st : 2
  cases q with
  | inl n =>
    change ((((StateT.lift (sample (ProbComp.unifFin n))).run st.1).runState O).run st.2).map
        (fun ⟨⟨a, b⟩, c⟩ => (a, b, c)) = StateT.lift (ProbComp.unifFin n) st
    simp only [StateT.run_lift, runState_map, runState_sample, StateT.run_map,
      Functor.map_map, StateT.lift, bind_pure_comp]
    rfl
  | inr q => rfl

/-- Composing a stateless oracle substitution with a stateful substitution pushes the stateful
handler into the substitution handler. -/
theorem simulateState_simulate {Query Query' Query'' : Type}
    {spec : Query → Type} {spec' : Query' → Type} {spec'' : Query'' → Type} {σ α : Type}
    (sub : (q : Query) → ProbOracleComp spec' (spec q))
    (handler : (q : Query') → StateT σ (ProbOracleComp spec'') (spec' q))
    (program : ProbOracleComp spec α) :
    simulateState handler (simulate sub program) =
      simulateState (fun q => simulateState handler (sub q)) program :=
  interpret_simulate _ handler sub program

/-- Commutes an outer stateless substitution `simulate sim` through stateful `simulateState`. -/
theorem simulate_simulateState {Query Query' Query'' : Type}
    {spec : Query → Type} {spec' : Query' → Type} {spec'' : Query'' → Type} {σ α : Type}
    (sim : (q : Query') → ProbOracleComp spec'' (spec' q))
    (handler : (q : Query) → StateT σ (ProbOracleComp spec') (spec q))
    (program : ProbOracleComp spec α) (s : σ) :
    simulate sim ((simulateState handler program).run s) =
      (simulateState (fun q st => simulate sim (handler q st)) program).run s := by
  rw [simulateState, simulateState,
    OracleComp.map_run_interpret (IsMonadHom.mk' (simulate_pure sim) (simulate_bind sim))]
  congr 2 with q st : 2
  cases q with
  | inl n =>
    change simulate sim ((StateT.lift (sample (ProbComp.unifFin n))).run st) =
      (StateT.lift (sample (ProbComp.unifFin n))).run st
    simp only [StateT.lift, StateT.run, simulate_bind, simulate_sample, simulate_pure]
  | inr q => rfl

/-- Fuse two nested stateful oracle handlers into a single stateful handler over the product state
`σ × τ`. -/
@[expose] def fuseStateHandler {Query Query' Query'' : Type}
    {spec : Query → Type} {spec' : Query' → Type} {spec'' : Query'' → Type} {σ τ : Type}
    (h₁ : (q : Query) → StateT σ (ProbOracleComp spec') (spec q))
    (h₂ : (q : Query') → StateT τ (ProbOracleComp spec'') (spec' q))
    (q : Query) (st : σ × τ) : ProbOracleComp spec'' (spec q × (σ × τ)) :=
  (fun ((r, s₁), s₂) => (r, (s₁, s₂))) <$> (simulateState h₂ (h₁ q st.1)).run st.2

/-- Running two nested `simulateState` substitutions collapses into a single `simulateState`
execution against `fuseStateHandler` over the joint state `σ × τ`. -/
theorem map_simulateState_simulateState {Query Query' Query'' : Type}
    {spec : Query → Type} {spec' : Query' → Type} {spec'' : Query'' → Type} {σ τ α : Type}
    (h₁ : (q : Query) → StateT σ (ProbOracleComp spec') (spec q))
    (h₂ : (q : Query') → StateT τ (ProbOracleComp spec'') (spec' q))
    (program : ProbOracleComp spec α) (s₁ : σ) (s₂ : τ) :
    (fun ((a, t₁), t₂) => (a, (t₁, t₂))) <$>
      (simulateState h₂ ((simulateState h₁ program).run s₁)).run s₂ =
      (simulateState (fuseStateHandler h₁ h₂) program).run (s₁, s₂) := by
  rw [simulateState, simulateState, simulateState, OracleComp.run_interpret_run_interpret,
    Functor.map_map]
  change id <$> _ = _
  rw [id_map]
  congr 2 with q st : 2
  cases q with
  | inl n =>
    change (fun ((a, t₁), t₂) => (a, (t₁, t₂))) <$>
        (simulateState h₂ ((StateT.lift (sample (ProbComp.unifFin n))).run st.1)).run st.2 =
      (StateT.lift (sample (ProbComp.unifFin n))).run st
    simp only [StateT.run_lift]
    rfl
  | inr q => rfl

/-- Running a statefully substituted program against an external stateful `PMF` oracle collapses
to a single `runWith` execution over the joint state `σ × τ`. -/
theorem runWith_simulateState {Query Query' : Type}
    {spec : Query → Type} {spec' : Query' → Type} {σ τ α : Type}
    (handler : (q : Query) → StateT σ (ProbOracleComp spec') (spec q))
    (program : ProbOracleComp spec α) (s₀ : σ)
    (O : (q : Query') → StateT τ PMF (spec' q)) (t₀ : τ) :
    runWith O ((simulateState handler program).run s₀) t₀ =
      (runWith (fun q st =>
          (runWith O ((handler q).run st.1) st.2).map
            (fun ⟨⟨r, s'⟩, t'⟩ => (r, s', t')))
        program (s₀, t₀)).map (fun ⟨a, s, t⟩ => ((a, s), t)) :=
  runWith_run_interpret handler O program s₀ t₀

end Composition

private example :
    let h : ℕ → StateT ℕ (ProbOracleComp (fun _ : ℕ => ℕ)) ℕ := fun q s => do
      let a ← query (2 * q)
      let b ← query (2 * q + 2)
      return (a + b + s, s + 1)
    let prog : ProbOracleComp (fun _ : ℕ => ℕ) ℕ := do
      let x ← query 1
      let y ← query 2
      return x + y
    ((simulateState h prog).run 0).IsQueryBounded 4 ∧
    ((simulateState h prog).run 0).QueriesSatisfy Even ∧
    ¬ ((simulateState h prog).run 0).QueriesSatisfy (fun n => n = 0) ∧
    ((simulateState h prog).run 0).run (fun n => pure n) = pure (17, 2) := by
  intro h prog
  have hh_qb : ∀ q s, (h q s).IsQueryBounded 2 := fun q s =>
    (IsQueryBounded.query (2 * q)).bind fun _ =>
      (IsQueryBounded.query (2 * q + 2)).bind fun _ => .pure _ 0
  have hp_qb : prog.IsQueryBounded 2 :=
    (IsQueryBounded.query 1).bind fun _ => (IsQueryBounded.query 2).bind fun _ => .pure _ 0
  have hh_even : ∀ q s, (h q s).QueriesSatisfy Even := fun q s =>
    (QueriesSatisfy.query (p := Even) (q := 2 * q) ⟨q, by omega⟩).bind fun _ =>
      (QueriesSatisfy.query (p := Even) (q := 2 * q + 2) ⟨q + 1, by omega⟩).bind fun _ =>
        OracleComp.QueriesSatisfy.pure _
  refine ⟨simulateState_isQueryBounded h hh_qb hp_qb 0,
    simulateState_queriesSatisfy h hh_even prog 0, ?_, ?_⟩
  · intro hzero
    simp only [prog, simulateState_bind, simulateState_query, simulateState_pure, StateT.run_bind,
      StateT.run_pure, h] at hzero
    have h1 := (OracleComp.QueriesSatisfy.liftBind_iff.mp hzero).1
    exact Nat.succ_ne_zero 1 h1
  · rw [run_simulateState]
    simp only [prog, runState_bind, runState_query, runState_pure, StateT.run_bind, StateT.run_pure]
    simp only [StateT.run, h, run_bind, run_query, run_pure, pure_bind]

end Cslib.ProbOracleComp
