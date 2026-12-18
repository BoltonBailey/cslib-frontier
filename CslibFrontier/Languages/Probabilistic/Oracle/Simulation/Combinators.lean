/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap

/-!
# Output-marginal and handler-projection combinators for stateful simulation

Library infrastructure (no cited result): collects recurring output-marginal and composed-handler
corollaries of `CslibFrontier.Languages.Probabilistic.Oracle.Simulation` that avoid boilerplate
`congrArg (PMF.map Prod.fst)`, dummy `Unit`-state oracles, and intermediate joint-state tuple
reassociations (`((a, s), e) ↦ (a, s, e)`):

* **Output marginals:** invariant-free output-law projections (`runWith_map_fst_of_represent`,
  `runWith_map_fst_simulation`) complementing `runWith_map_fst_of_invariant` and
  `runWith_map_fst_simulation_of_invariant`, plus `runWith_map_fst_of_reply` for stateful oracles
  whose per-query reply marginal is independent of state.
* **Query-restricted simulation:** `runWith_simulation_of_queries` and
  `runWith_map_fst_simulation_of_queries`, extending a stateful simulation guarded by a query
  predicate (`ProbOracleComp.QueriesSatisfy`) and a state invariant.
* **Downward handler projection:** `runWith_run_interpret_map_state` and
  `runWith_run_interpret_map_state_of_invariant`, projecting a stateful handler run against an
  outer oracle directly onto a target stateful oracle via `represent : Hidden → External → State'`
  (the downward counterpart to `Cslib.ProbOracleComp.runWith_run_interpret_map` in
  `CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Handler`).

## Main results

* `Cslib.ProbOracleComp.runWith_map_fst_of_represent`: invariant-free output marginal of
  `runWith_map_state`.
* `Cslib.ProbOracleComp.runWith_map_fst_simulation`: invariant-free output marginal of
  `runWith_simulation`.
* `Cslib.ProbOracleComp.runWith_map_fst_of_reply`: output marginal of a stateful oracle whose reply
  distribution does not depend on state.
* `Cslib.ProbOracleComp.runWith_simulation_of_queries`: stateful simulation guarded by a query
  predicate `ProbOracleComp.QueriesSatisfy` and a state invariant.
* `Cslib.ProbOracleComp.runWith_map_fst_simulation_of_queries`: output marginal of
  `runWith_simulation_of_queries`.
* `Cslib.ProbOracleComp.runWith_map_fst_eq_of_rel_of_queries`: output-marginal
  indistinguishability under a query-guarded state relation preserved with identical replies across
  step supports.
* `Cslib.ProbOracleComp.runWith_run_interpret_map_state_of_invariant`: invariant-guarded downward
  state representation of a stateful handler run against an outer oracle.
* `Cslib.ProbOracleComp.runWith_run_interpret_map_state`: invariant-free downward state
  representation of a stateful handler run against an outer oracle.
* `Cslib.ProbOracleComp.runWith_mask_eq_map_of_invariant`: masked involution equivariance for
  `runWith` up to a `done` stopping predicate.
-/

public section

namespace Cslib.ProbOracleComp

open OracleComp (sumHandler)

variable {Query α State State' : Type} {spec : Query → Type}

/-- Output marginal of `runWith_map_state`: if a state representation commutes with external calls,
then the two `runWith` runs have the same output distribution. -/
theorem runWith_map_fst_of_represent
    (oracle : (q : Query) → StateT State PMF (spec q))
    (oracle' : (q : Query) → StateT State' PMF (spec q))
    (represent : State → State')
    (step : ∀ q s, (oracle q s).map (fun (a, s') => (a, represent s')) =
      oracle' q (represent s))
    (program : ProbOracleComp spec α) (s : State) :
    (runWith oracle program s).map Prod.fst =
      (runWith oracle' program (represent s)).map Prod.fst :=
  runWith_map_fst_of_invariant oracle oracle' represent (fun _ => True)
    (fun _ _ _ _ _ _ => trivial) (fun q state _ => step q state) program s trivial

/-- Output-marginal corollary of `runWith_simulation`: if a probabilistic state relation commutes
with external calls, then the output distribution of `runWith oracle` is the `relate`-mixture of
the output distributions of `runWith oracle'`. -/
theorem runWith_map_fst_simulation
    (oracle : (q : Query) → StateT State PMF (spec q))
    (oracle' : (q : Query) → StateT State' PMF (spec q))
    (relate : State → PMF State')
    (step : ∀ q s, (oracle q s).bind (fun (a, s') => (relate s').map (a, ·)) =
      (relate s).bind (oracle' q))
    (program : ProbOracleComp spec α) (s : State) :
    (runWith oracle program s).map Prod.fst =
      (relate s).bind fun s' => (runWith oracle' program s').map Prod.fst :=
  runWith_map_fst_simulation_of_invariant oracle oracle' relate (fun _ => True)
    (fun _ _ _ _ _ _ => trivial) (fun q state _ => step q state) program s trivial

/-- Output marginal of a stateful oracle whose reply distribution does not depend on its state:
if `(oracle q s).map Prod.fst = reply q` for every query `q` and state `s`, then the output
distribution of `runWith oracle program s` evaluates `program` directly against `reply`. -/
theorem runWith_map_fst_of_reply
    (oracle : (q : Query) → StateT State PMF (spec q))
    (reply : (q : Query) → PMF (spec q))
    (hreply : ∀ q s, (oracle q s).map Prod.fst = reply q)
    (program : ProbOracleComp spec α) (s : State) :
    (runWith oracle program s).map Prod.fst =
      OracleComp.evalWith (sumHandler ProbComp.unifOracle reply) program := by
  have h := runWith_map_fst_of_represent oracle (fun q (u : Unit) => (reply q).map (·, u))
    (fun _ => ()) (fun q s => by rw [← hreply q s, PMF.map_comp]; rfl) program s
  rw [runWith_readOnly, PMF.map_comp] at h
  exact h.trans (PMF.map_id _)

/-- Invariant-guarded downward state representation of a stateful handler `inner` run against an
outer oracle `oOuter`: if supported calls preserve `invariant` and project via `represent` onto
`oTarget`, then the whole composed run projects onto `runWith oTarget`. -/
theorem runWith_run_interpret_map_state_of_invariant {Query' Hidden External : Type}
    {spec' : Query' → Type}
    (inner : (q : Query) → StateT Hidden (ProbOracleComp spec') (spec q))
    (oOuter : (q : Query') → StateT External PMF (spec' q))
    (oTarget : (q : Query) → StateT State' PMF (spec q))
    (represent : Hidden → External → State')
    (invariant : Hidden → External → Prop)
    (preserve : ∀ q s e, invariant s e → ∀ a s' e',
      ((a, s'), e') ∈ (runWith oOuter ((inner q).run s) e).support → invariant s' e')
    (step : ∀ q s e, invariant s e →
      (runWith oOuter ((inner q).run s) e).map (fun ((a, s'), e') => (a, represent s' e')) =
        oTarget q (represent s e))
    (program : ProbOracleComp spec α) (hidden : Hidden) (external : External)
    (hinv : invariant hidden external) :
    (runWith oOuter ((OracleComp.interpret
      (sumHandler (fun n => StateT.lift (sample (ProbComp.unifFin n))) inner)
      program).run hidden) external).map
        (fun ((a, s'), e') => (a, represent s' e')) =
      runWith oTarget program (represent hidden external) := by
  rw [runWith_run_interpret, PMF.map_comp]
  refine runWith_map_state_of_invariant _ oTarget (fun st => represent st.1 st.2)
    (fun st => invariant st.1 st.2) (fun q st hs a st' hmem => ?_)
    (fun q st hs => ?_) program (hidden, external) hinv
  · rcases (PMF.mem_support_map_iff _ _ _).mp hmem with ⟨⟨⟨a', s'⟩, e'⟩, hsupp, heq⟩
    cases heq
    exact preserve q st.1 st.2 hs a s' e' hsupp
  · rw [PMF.map_comp]
    exact step q st.1 st.2 hs

/-- Invariant-free downward state representation of a stateful handler `inner` run against an outer
oracle `oOuter`: if each call projects via `represent` onto `oTarget`, then the whole composed run
projects onto `runWith oTarget`. -/
theorem runWith_run_interpret_map_state {Query' Hidden External : Type}
    {spec' : Query' → Type}
    (inner : (q : Query) → StateT Hidden (ProbOracleComp spec') (spec q))
    (oOuter : (q : Query') → StateT External PMF (spec' q))
    (oTarget : (q : Query) → StateT State' PMF (spec q))
    (represent : Hidden → External → State')
    (step : ∀ q s e,
      (runWith oOuter ((inner q).run s) e).map (fun ((a, s'), e') => (a, represent s' e')) =
        oTarget q (represent s e))
    (program : ProbOracleComp spec α) (hidden : Hidden) (external : External) :
    (runWith oOuter ((OracleComp.interpret
      (sumHandler (fun n => StateT.lift (sample (ProbComp.unifFin n))) inner)
      program).run hidden) external).map
        (fun ((a, s'), e') => (a, represent s' e')) =
      runWith oTarget program (represent hidden external) :=
  runWith_run_interpret_map_state_of_invariant inner oOuter oTarget represent
    (fun _ _ => True) (fun _ _ _ _ _ _ _ _ => trivial) (fun q s e _ => step q s e)
    program hidden external trivial

/-- Masked involution equivariance for `runWith`: if `flip` is an involution on `State` that
preserves `done`, transforms `obs` by involution `flipObs`, preserves `Inv` while `done = false`,
equates each masked step of `oracle` at `Inv` states with `done = false`, and satisfies
`= PMF.pure none` once `done = true`, then the masked `runWith` distribution satisfies
equivariance from any `Inv` state with `done = false`. -/
theorem runWith_mask_eq_map_of_invariant {β : Type}
    (oracle : (q : Query) → StateT State PMF (spec q))
    (done : State → Bool) (Inv : State → Prop) (obs : State → β)
    (flip : State → State) (flipObs : β → β)
    (hflip : ∀ s, flip (flip s) = s)
    (hdone : ∀ s, done (flip s) = done s)
    (hobs : ∀ s, obs (flip s) = flipObs (obs s))
    (hflipObs : ∀ b, flipObs (flipObs b) = b)
    (hinv_step : ∀ q s r s', done s = false → Inv s → (r, s') ∈ (oracle q s).support →
      done s' = false → Inv s')
    (hmask_done : ∀ {γ : Type} (p : ProbOracleComp spec γ) (s : State), done s = true →
      (runWith oracle p s).map (fun res => if done res.2 then none else some (res.1, obs res.2)) =
        PMF.pure none)
    (hstep : ∀ q s, done s = false → Inv s →
      (oracle q s).map (fun p => if done p.2 then none else some p) =
        (oracle q (flip s)).map (fun p => if done p.2 then none else some (p.1, flip p.2)))
    (prog : ProbOracleComp spec α) (s : State) (hd : done s = false) (hs : Inv s) :
    (runWith oracle prog s).map
        (fun res => if done res.2 then none else some (res.1, obs res.2)) =
      ((runWith oracle prog (flip s)).map
        (fun res => if done res.2 then none else some (res.1, obs res.2))).map
        (Option.map (Prod.map _root_.id flipObs)) := by
  let mask : α × State → Option (α × β) := fun res =>
    if done res.2 then none else some (res.1, obs res.2)
  have hwrap (q : Query) (cont : spec q → ProbOracleComp spec α) (t : State) (g : State → State)
      (hgg : ∀ u, g (g u) = u) :
      (runWith oracle (query (spec := spec) q >>= cont) t).map mask =
        ((oracle q t).map fun p => if done p.2 then none else some (p.1, g p.2)).bind fun
          | none => PMF.pure none
          | some (r, s') => (runWith oracle (cont r) (g s')).map mask := by
    rw [runWith_bind, runWith_query, PMF.map_bind, PMF.bind_map]
    refine PMF.ext fun y => ?_
    simp only [PMF.bind_apply]
    refine tsum_congr fun ⟨r, s'⟩ => ?_
    by_cases hds' : done s'
    · simp only [Function.comp_def, hds', ↓reduceIte]
      dsimp only [mask]
      rw [hmask_done (cont r) s' hds']
    · simp only [Function.comp_def, hds', Bool.false_eq_true, ↓reduceIte, hgg]
  induction prog using ProbOracleComp.induction generalizing s with
  | pure a =>
    simp [runWith_pure, hd, hdone, hobs, hflipObs]
  | sample_bind n next ih =>
    simp only [runWith_sample_bind, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r s hd hs)
  | query_bind q next ih =>
    rw [hwrap q next s _root_.id (fun _ => rfl), hwrap q next (flip s) flip hflip,
      ← hstep q s hd hs, PMF.map_bind]
    refine PMF.ext fun y => ?_
    simp only [PMF.bind_apply]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ ((oracle q s).map fun p => if done p.2 then none else some p).support
    · cases x with
      | none => simp
      | some rs =>
        rcases rs with ⟨r, s'⟩
        rw [PMF.mem_support_map_iff] at hx
        rcases hx with ⟨⟨r', s''⟩, hsupp, hmk⟩
        cases hds'' : done s''
        · simp only [hds'', Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
            Prod.mk.injEq] at hmk
          rcases hmk with ⟨rfl, rfl⟩
          have hrfl := ih r' s'' hds'' (hinv_step q s r' s'' hd hs hsupp hds'')
          dsimp only [mask, _root_.id_eq] at hrfl ⊢
          rw [hrfl]
        · simp [hds''] at hmk
    · rw [PMF.mem_support_iff, not_not] at hx
      simp [hx]

/-- A probabilistic state simulation that holds on invariant states for every query satisfying
`queryInv` extends to `runWith` for programs whose external queries all satisfy `queryInv`. -/
theorem runWith_simulation_of_queries
    (oracle : (q : Query) → StateT State PMF (spec q))
    (oracle' : (q : Query) → StateT State' PMF (spec q))
    (relate : State → PMF State')
    (queryInv : Query → Prop) (invariant : State → Prop)
    (preserve : ∀ q s, queryInv q → invariant s → ∀ a s',
      (a, s') ∈ (oracle q s).support → invariant s')
    (step : ∀ q s, queryInv q → invariant s →
      (oracle q s).bind (fun (a, s') => (relate s').map (a, ·)) =
        (relate s).bind (oracle' q))
    (program : ProbOracleComp spec α) (s : State)
    (hprog : program.QueriesSatisfy queryInv)
    (hs : invariant s) :
    (runWith oracle program s).bind (fun (a, s') => (relate s').map (a, ·)) =
      (relate s).bind (runWith oracle' program) := by
  induction program using OracleComp.induction generalizing s with
  | pure a =>
    simp only [runWith_pure, PMF.pure_bind]
    rfl
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind] at hprog ⊢
    have hq := OracleComp.QueriesSatisfy.liftBind_iff.mp hprog
    rw [runWith_bind, PMF.bind_bind]
    have h_rhs :
        (relate s).bind (runWith oracle' (OracleComp.query q >>= cont)) =
          ((relate s).bind (fun s' =>
              runWith oracle' (OracleComp.query q) s')).bind
            fun r => runWith oracle' (cont r.1) r.2 := by
      rw [PMF.bind_bind]
      congr 1
      funext s'
      rw [runWith_bind]
    rw [h_rhs]
    rcases q with k | q
    · simp only [← sample_unifFin, runWith_sample, PMF.map, Function.comp_def, PMF.bind_bind,
        PMF.pure_bind]
      pmf_swap
      exact ih _ s (hq.2 _) hs
    · rw [show runWith oracle (OracleComp.query (.inr q)) s = oracle q s from
          runWith_query oracle q s]
      rw [show (fun s' => runWith oracle' (OracleComp.query (.inr q)) s') =
          oracle' q from funext (runWith_query oracle' q)]
      rw [← step q s hq.1 hs, PMF.bind_bind]
      refine Probability.PMF.bind_congr_on_support (oracle q s) _ _ fun ⟨r, s'⟩ hmem => ?_
      rw [PMF.bind_map]
      exact ih r s' (hq.2 r) (preserve q s hq.1 hs r s' hmem)

/-- Output-marginal corollary of `runWith_simulation_of_queries`. -/
theorem runWith_map_fst_simulation_of_queries
    (oracle : (q : Query) → StateT State PMF (spec q))
    (oracle' : (q : Query) → StateT State' PMF (spec q))
    (relate : State → PMF State')
    (queryInv : Query → Prop) (invariant : State → Prop)
    (preserve : ∀ q s, queryInv q → invariant s → ∀ a s',
      (a, s') ∈ (oracle q s).support → invariant s')
    (step : ∀ q s, queryInv q → invariant s →
      (oracle q s).bind (fun (a, s') => (relate s').map (a, ·)) =
        (relate s).bind (oracle' q))
    (program : ProbOracleComp spec α) (s : State)
    (hprog : program.QueriesSatisfy queryInv)
    (hs : invariant s) :
    (runWith oracle program s).map Prod.fst =
      (relate s).bind fun s' => (runWith oracle' program s').map Prod.fst := by
  have h := congrArg (·.map Prod.fst)
    (runWith_simulation_of_queries oracle oracle' relate queryInv invariant preserve step
      program s hprog hs)
  simpa only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind, PMF.bind_const] using h

/-- Output-marginal indistinguishability for `runWith` under a query-guarded state relation `R`:
if every `queryInv`-admitted external call maps `R`-related states to distributions whose supports
agree on the reply and preserve `R`, then any program whose external calls all satisfy `queryInv`
produces identical output distributions from `R`-related states. -/
theorem runWith_map_fst_eq_of_rel_of_queries
    (oracle : (q : Query) → StateT State PMF (spec q))
    (queryInv : Query → Prop) (R : State → State → Prop)
    (hstep : ∀ q, queryInv q → ∀ {s₁ s₂}, R s₁ s₂ →
      ∀ res₁ ∈ (oracle q s₁).support, ∀ res₂ ∈ (oracle q s₂).support,
        res₁.1 = res₂.1 ∧ R res₁.2 res₂.2)
    (program : ProbOracleComp spec α)
    (hprog : program.QueriesSatisfy queryInv)
    {s₁ s₂ : State} (hR : R s₁ s₂) :
    (runWith oracle program s₁).map Prod.fst =
      (runWith oracle program s₂).map Prod.fst := by
  induction program using OracleComp.induction generalizing s₁ s₂ with
  | pure a => simp only [runWith_pure, PMF.pure_map]
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind] at hprog ⊢
    obtain ⟨hq, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hprog
    rw [runWith_bind, runWith_bind, PMF.map_bind, PMF.map_bind]
    rcases q with k | q
    · simp only [← sample_unifFin, runWith_sample, PMF.bind_map]
      exact congrArg _ (funext fun a => ih a (hcont a) hR)
    · rw [show runWith oracle (OracleComp.query (.inr q)) s₁ = oracle q s₁ from
            runWith_query oracle q s₁,
          show runWith oracle (OracleComp.query (.inr q)) s₂ = oracle q s₂ from
            runWith_query oracle q s₂]
      obtain ⟨x₀, hx₀⟩ := (oracle q s₁).support_nonempty
      obtain ⟨y₀, hy₀⟩ := (oracle q s₂).support_nonempty
      have hconst : ∀ x ∈ (oracle q s₁).support, ∀ y ∈ (oracle q s₂).support,
          (runWith oracle (cont x.1) x.2).map Prod.fst =
            (runWith oracle (cont y.1) y.2).map Prod.fst := fun x hx y hy => by
        obtain ⟨hr, hR'⟩ := hstep q hq hR x hx y hy
        rw [hr]
        exact ih y.1 (hcont y.1) hR'
      rw [Probability.PMF.bind_congr_on_support (oracle q s₁) _ (fun _ =>
            (runWith oracle (cont y₀.1) y₀.2).map Prod.fst) (fun x hx => hconst x hx y₀ hy₀),
          PMF.bind_const,
          Probability.PMF.bind_congr_on_support (oracle q s₂) _ (fun _ =>
            (runWith oracle (cont x₀.1) x₀.2).map Prod.fst)
            (fun y hy => (hconst x₀ hx₀ y hy).symm),
          PMF.bind_const, hconst x₀ hx₀ y₀ hy₀]

end Cslib.ProbOracleComp
