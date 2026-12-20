/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
public import CslibFrontier.Languages.Probabilistic.QueryCount
import CslibFrontier.Probability.PMF.Bind

/-!
# Support and stateful runs of substituted programs

Running `ProbOracleComp.simulate handler A` against a stateful oracle is a stateful run of `A`
itself, in which each external query `q` is answered by running `handler q` against that oracle
from the current state. This lets a reduction built with `simulate` be analysed through
`runWith`, for example with an identical-until-bad bound, without unfolding the substitution.

## Main results

* `Cslib.ProbOracleComp.support_simulate_subset`: substitution cannot add possible results.
* `Cslib.ProbOracleComp.runWith_simulate`: a stateful run of a substituted program.
* `Cslib.ProbOracleComp.runWith_run_interpret_post_map`: reassociating `runWith` across a stateful
  adapter and pure output map.
* `Cslib.OracleComp.runWith_map_state_and_invariant_of_costBounded`: combined cost-bounded state
  simulation and final-state invariant for `OracleComp.runWith`.
-/

public section

namespace Cslib.ProbOracleComp

universe u v w

variable {Query : Type u} {Query' : Type v} {State : Type} {α : Type w}
  {spec : Query → Type} {spec' : Query' → Type}

/-- A handler may restrict possible replies to a query. Every result after substitution is
already possible with unrestricted replies to the original queries. -/
theorem support_simulate_subset (handler : (q : Query') → ProbOracleComp spec (spec' q))
    (program : ProbOracleComp spec' α) :
    OracleComp.support (simulate handler program) ⊆ OracleComp.support program := by
  rw [simulate, OracleComp.support, OracleComp.supportWith_substitute]
  exact OracleComp.supportWith_mono (fun _ => Set.subset_univ _) program

/-- Running a substituted program against `oracle` runs the original program against the oracle
that runs each handler program against `oracle`. -/
theorem runWith_simulate (oracle : (q : Query) → StateT State PMF (spec q))
    (handler : (q : Query') → ProbOracleComp spec (spec' q)) (program : ProbOracleComp spec' α)
    (s : State) :
    runWith oracle (simulate handler program) s =
      runWith (fun q => runWith oracle (handler q)) program s := by
  rw [simulate, runWith, OracleComp.runWith_substitute, runWith]
  congr 1 with q state : 2
  cases q with
  | inl n =>
    change runWith oracle (sample (ProbComp.unifFin n)) state =
      (ProbComp.unifOracle n).map (·, state)
    rw [runWith_sample, ProbComp.eval_unifFin]
    rfl
  | inr q => rfl

/-- Reassociate `ProbOracleComp.runWith` across a stateful adapter `adapt` followed by a pure output
map `f`. -/
theorem runWith_run_interpret_post_map
    {Q₁ Q₂ State B α β : Type} {S₁ : Q₁ → Type} {S₂ : Q₂ → Type}
    (mid : (q : Q₂) → StateT State PMF (S₂ q))
    (adapt : (q : Q₁) → StateT B (ProbOracleComp S₂) (S₁ q))
    (prog : OracleComp S₁ α) (f : α → β) (s0 : State) (b0 : B) :
    runWith mid ((OracleComp.interpret adapt prog).run b0 >>= fun res => pure (f res.1)) s0 =
      (OracleComp.runWith
        (fun q st => (runWith mid ((adapt q).run st.2) st.1).map
          fun ((a, b), c) => (a, c, b))
        prog (s0, b0)).map fun (res, st, _) => (f res, st) := by
  rw [runWith_bind, runWith_eq_run_interpret, OracleComp.run_interpret_run_interpret]
  have hswap := OracleComp.run_interpret_map_state
    (fun q (st : B × State) =>
      (runWith mid ((adapt q).run st.1) st.2).map fun ((a, b), c) => (a, b, c))
    (fun q (st : State × B) =>
      (runWith mid ((adapt q).run st.2) st.1).map fun ((a, b), c) => (a, c, b))
    Prod.swap (fun q ⟨b, st⟩ => by simp [Prod.swap, PMF.map_comp, Function.comp_def]) prog (b0, s0)
  dsimp only [Prod.swap] at hswap
  simp only [← runWith_eq_run_interpret, _root_.PMF.monad_map_eq_map,
    runWith_pure, OracleComp.runWith_eq_run_interpret]
  rw [← hswap, PMF.bind_map, PMF.map_comp, ← PMF.bind_pure_comp]
  rfl

end Cslib.ProbOracleComp

namespace Cslib.OracleComp

/-- Combined cost-bounded state simulation and final-state invariant for `OracleComp.runWith`. -/
theorem runWith_map_state_and_invariant_of_costBounded
    {Query : Type} {spec : OracleSpec Query} {α S₁ S₂ : Type}
    (cost : Query → ℕ)
    (stepL : (q : Query) → StateT S₁ PMF (spec q))
    (stepR : (q : Query) → StateT S₂ PMF (spec q))
    (rep : S₁ → S₂)
    (Inv : ℕ → S₁ → Prop)
    (hmono : ∀ r₁ r₂ s, r₁ ≤ r₂ → Inv r₂ s → Inv r₁ s)
    (hstep : ∀ rem q s, Inv rem s → cost q ≤ rem →
      (stepL q s).map (fun (a, s') => (a, rep s')) = stepR q (rep s) ∧
      ∀ a s', (a, s') ∈ (stepL q s).support → Inv (rem - cost q) s') :
    ∀ (program : OracleComp spec α) (rem : ℕ) (s : S₁),
      IsCostBounded cost program rem → Inv rem s →
        (runWith stepL program s).map (fun (a, s') => (a, rep s')) =
          runWith stepR program (rep s) ∧
        ∀ res s', (res, s') ∈ (runWith stepL program s).support → Inv 0 s' := by
  intro program
  induction program with
  | pure a =>
    intro rem s _ hinv
    refine ⟨by simp [runWith_pure, PMF.pure_map], fun res s' hsup => ?_⟩
    change (res, s') ∈ (PMF.pure (a, s)).support at hsup
    rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hsup
    exact hsup.2 ▸ hmono 0 rem s (Nat.zero_le rem) hinv
  | liftBind q k ih =>
    intro rem s hcost hinv
    rcases IsCostBounded.liftBind_iff.mp hcost with ⟨hq, hk⟩
    obtain ⟨hmap, hpres⟩ := hstep rem q s hinv hq
    have hbind : ∀ {S : Type} (step : (q : Query) → StateT S PMF (spec q)) (st : S),
        runWith step (PFunctor.FreeM.liftBind q k) st =
          (step q st).bind fun res => runWith step (k res.1) res.2 := fun _ _ => rfl
    refine ⟨?_, ?_⟩
    · rw [hbind, hbind, ← hmap, PMF.bind_map, PMF.map_bind]
      exact Probability.PMF.bind_congr_on_support _ _ _ fun ⟨a, s'⟩ ha =>
        (ih a (rem - cost q) s' (hk a) (hpres a s' ha)).1
    · intro res s' hsup
      rw [hbind, PMF.mem_support_bind_iff] at hsup
      rcases hsup with ⟨⟨a, s₁⟩, ha, hsup'⟩
      exact (ih a (rem - cost q) s₁ (hk a) (hpres a s₁ ha)).2 res s' hsup'

end Cslib.OracleComp
