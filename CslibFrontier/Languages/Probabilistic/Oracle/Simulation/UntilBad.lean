/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.SupportTsum

/-!
# Probabilistic simulation-until-bad for `ProbOracleComp.runWith`

When a probabilistic state relation `relate : σ₁ → PMF σ₂` couples a stateful oracle `h₁` to `h₂`
on every step while an invariant `inv : σ₁ → Prop` holds and a monotone bad flag `bad : σ₁ → Bool`
remains `false`, running any `ProbOracleComp` against `h₁` (postprocessed by `relate`) stays within
statistical distance equal to the probability that `h₁` reaches `bad = true`.

## Main results

* `Cslib.ProbOracleComp.closeTo_runWith_simulation_untilBad`: generic probabilistic
  simulation-until-bad theorem for `ProbOracleComp.runWith`.
* `Cslib.ProbOracleComp.simulation_untilBad_step_exact`: step helper when a query commutes with
  `relate` exactly and preserves `inv ∧ ¬bad`.
* `Cslib.ProbOracleComp.simulation_untilBad_step_split`: step helper when a query factors through
  a common first-stage draw whose outcomes either latch `bad = true` or commute cleanly with
  `relate` while preserving `inv ∧ ¬bad`.
-/

public section

namespace Cslib.ProbOracleComp

open Probability
open scoped ENNReal

/-- Generic probabilistic simulation-until-bad theorem for `ProbOracleComp.runWith`: if `relate`
couples `h₁` to `h₂` on every `inv ∧ ¬bad` step (allowing arbitrary divergence once `bad = true`
latches), then `runWith h₁ prog s` postprocessed by `relate` is `CloseTo` `(relate s).bind
(runWith h₂ prog)` within the probability that `h₁` triggers `bad`. -/
theorem closeTo_runWith_simulation_untilBad
    {Query α σ₁ σ₂ : Type} {spec : Query → Type}
    (h₁ : (q : Query) → StateT σ₁ PMF (spec q))
    (h₂ : (q : Query) → StateT σ₂ PMF (spec q))
    (relate : σ₁ → PMF σ₂) (inv : σ₁ → Prop) (bad : σ₁ → Bool)
    (hstep : ∀ (q : Query) (s : σ₁), inv s → bad s = false →
      ∀ (cont : spec q → ProbOracleComp spec α),
        (∀ a s', inv s' → bad s' = false →
          CloseTo
            ((runWith h₁ (cont a) s').bind fun (v, g') => (relate g').map (v, ·))
            ((relate s').bind fun t => runWith h₂ (cont a) t)
            ((runWith h₁ (cont a) s').toOuterMeasure {x | bad x.2 = true})) →
        CloseTo
          (((h₁ q s).bind fun (a, s') => runWith h₁ (cont a) s').bind
            fun (v, g') => (relate g').map (v, ·))
          (((relate s).bind (h₂ q)).bind fun (a, t') => runWith h₂ (cont a) t')
          (((h₁ q s).bind fun (a, s') => runWith h₁ (cont a) s').toOuterMeasure
            {x | bad x.2 = true}))
    (prog : ProbOracleComp spec α) (s : σ₁) (hinv : inv s) (hgood : bad s = false) :
    CloseTo
      ((runWith h₁ prog s).bind fun (v, g') => (relate g').map (v, ·))
      ((relate s).bind fun t => runWith h₂ prog t)
      ((runWith h₁ prog s).toOuterMeasure {x | bad x.2 = true}) := by
  induction prog generalizing s with
  | pure v =>
    change CloseTo
      ((runWith h₁ (pure v) s).bind fun (v, g') => (relate g').map (v, ·))
      ((relate s).bind fun t => runWith h₂ (pure v) t)
      ((runWith h₁ (pure v) s).toOuterMeasure {x | bad x.2 = true})
    simp only [runWith_pure, PMF.pure_bind]
    exact (CloseTo.refl _).mono zero_le
  | liftBind q cont ih =>
    have hbind : PFunctor.FreeM.liftBind q cont = OracleComp.query q >>= cont := rfl
    rw [hbind]
    cases q with
    | inl m =>
      have hrun : ∀ {σ : Type} (h : (q : Query) → StateT σ PMF (spec q)) (st : σ),
          runWith h (OracleComp.query (Sum.inl m) >>= cont) st =
            (ProbComp.unifOracle m).bind fun r => runWith h (cont r) st := by
        intro σ h st
        rw [runWith_bind]
        simp only [runWith_eq_run_interpret, OracleComp.run_interpret_query,
          StateT.lift, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
      simp_rw [hrun]
      rw [PMF.bind_bind, PMF.toOuterMeasure_bind_apply, PMF.bind_comm (relate s)]
      intro event
      rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
      exact (PMF.tsum_mul_mono_support (ProbComp.unifOracle m) fun r _ =>
        ih r s hinv hgood event).trans_eq (by simp only [mul_add, tsum_add])
    | inr req =>
      have hrun : ∀ {σ : Type} (h : (q : Query) → StateT σ PMF (spec q)) (st : σ),
          runWith h (OracleComp.query (Sum.inr req) >>= cont) st =
            (h req st).bind fun (a, st') => runWith h (cont a) st' := by
        intro σ h st
        rw [runWith_bind,
          show OracleComp.query (Sum.inr req) = query req from rfl,
          runWith_query]
      simp_rw [hrun]
      rw [← PMF.bind_bind]
      exact hstep req s hinv hgood cont (fun a s' hs' hgb => ih a s' hs' hgb)

/-- Exact-commutation step helper for `closeTo_runWith_simulation_untilBad`. -/
theorem simulation_untilBad_step_exact
    {Query α σ₁ σ₂ : Type} {spec : Query → Type}
    {h₁ : (q : Query) → StateT σ₁ PMF (spec q)}
    {h₂ : (q : Query) → StateT σ₂ PMF (spec q)}
    {relate : σ₁ → PMF σ₂} {inv : σ₁ → Prop} {bad : σ₁ → Bool}
    {q : Query} {s : σ₁} {cont : spec q → ProbOracleComp spec α}
    (hcomm : (h₁ q s).bind (fun (a, s') => (relate s').map (a, ·)) = (relate s).bind (h₂ q))
    (hgood' : ∀ a s', (a, s') ∈ (h₁ q s).support → inv s' ∧ bad s' = false)
    (ih : ∀ a s', inv s' → bad s' = false →
      CloseTo
        ((runWith h₁ (cont a) s').bind fun (v, g') => (relate g').map (v, ·))
        ((relate s').bind fun t => runWith h₂ (cont a) t)
        ((runWith h₁ (cont a) s').toOuterMeasure {x | bad x.2 = true})) :
    CloseTo
      (((h₁ q s).bind fun (a, s') => runWith h₁ (cont a) s').bind
        fun (v, g') => (relate g').map (v, ·))
      (((relate s).bind (h₂ q)).bind fun (a, t') => runWith h₂ (cont a) t')
      (((h₁ q s).bind fun (a, s') => runWith h₁ (cont a) s').toOuterMeasure
        {x | bad x.2 = true}) := by
  rw [← hcomm, PMF.bind_bind, PMF.bind_bind, PMF.toOuterMeasure_bind_apply]
  intro event
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  have hle : ∀ x ∈ (h₁ q s).support,
      ((runWith h₁ (cont x.1) x.2).bind fun (v, g') => (relate g').map (v, ·)).toOuterMeasure
          event ≤
        ((relate x.2).map (x.1, ·) |>.bind fun (a, t') => runWith h₂ (cont a) t').toOuterMeasure
            event +
          (runWith h₁ (cont x.1) x.2).toOuterMeasure {y | bad y.2 = true} := fun ⟨a, s'⟩ hm => by
    have ⟨hi', hb'⟩ := hgood' a s' hm
    simpa only [PMF.bind_map, Function.comp_def] using ih a s' hi' hb' event
  exact (PMF.tsum_mul_mono_support (h₁ q s) hle).trans_eq (by simp only [mul_add, tsum_add])

/-- Split-on-draw step helper for `closeTo_runWith_simulation_untilBad`: when a step factors through
a common first-stage draw `μ` whose outcomes either latch `bad = true` or commute identically with
`relate` while preserving `inv ∧ ¬bad`, the step closes the inductive goal. -/
theorem simulation_untilBad_step_split
    {Query α σ₁ σ₂ γ : Type} {spec : Query → Type}
    {h₁ : (q : Query) → StateT σ₁ PMF (spec q)}
    {h₂ : (q : Query) → StateT σ₂ PMF (spec q)}
    {relate : σ₁ → PMF σ₂} {inv : σ₁ → Prop} {bad : σ₁ → Bool}
    (hbad_pres : ∀ q s, bad s = true → ∀ x ∈ (h₁ q s).support, bad x.2 = true)
    {q : Query} {s : σ₁} {cont : spec q → ProbOracleComp spec α}
    (μ : PMF γ) (f₁ : γ → PMF (spec q × σ₁)) (f₂ : γ → σ₂ → PMF (spec q × σ₂))
    (hf₁ : h₁ q s = μ.bind f₁)
    (hf₂ : ∀ t ∈ (relate s).support, h₂ q t = μ.bind (fun r => f₂ r t))
    (hbranch : ∀ r ∈ μ.support,
      (∀ x ∈ (f₁ r).support, bad x.2 = true) ∨
      ((f₁ r).bind (fun (a, s') => (relate s').map (a, ·)) = (relate s).bind (f₂ r) ∧
        ∀ a s', (a, s') ∈ (f₁ r).support → inv s' ∧ bad s' = false))
    (ih : ∀ a s', inv s' → bad s' = false →
      CloseTo
        ((runWith h₁ (cont a) s').bind fun (v, g') => (relate g').map (v, ·))
        ((relate s').bind fun t => runWith h₂ (cont a) t)
        ((runWith h₁ (cont a) s').toOuterMeasure {x | bad x.2 = true})) :
    CloseTo
      (((h₁ q s).bind fun (a, s') => runWith h₁ (cont a) s').bind
        fun (v, g') => (relate g').map (v, ·))
      (((relate s).bind (h₂ q)).bind fun (a, t') => runWith h₂ (cont a) t')
      (((h₁ q s).bind fun (a, s') => runWith h₁ (cont a) s').toOuterMeasure
        {x | bad x.2 = true}) := by
  have hR_eq : (relate s).bind (h₂ q) = μ.bind fun r => (relate s).bind (f₂ r) := by
    rw [PMF.bind_congr_on_support (relate s) _ _ hf₂, PMF.bind_comm]
  rw [hf₁, hR_eq, PMF.bind_bind, PMF.bind_bind, PMF.bind_bind, PMF.bind_bind,
    PMF.toOuterMeasure_bind_apply]
  intro event
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  have hstep : ∀ r ∈ μ.support,
      ((f₁ r).bind fun a => (runWith h₁ (cont a.1) a.2).bind
        fun (v, g') => (relate g').map (v, ·)).toOuterMeasure event ≤
      (((relate s).bind (f₂ r)).bind fun (a, t') => runWith h₂ (cont a) t').toOuterMeasure event +
      ((f₁ r).bind fun (a, s') => runWith h₁ (cont a) s').toOuterMeasure {x | bad x.2 = true} := by
    intro r hr
    rcases hbranch r hr with hbad_r | ⟨hcomm_r, hgood_r⟩
    · have hmeas : ((f₁ r).bind fun (a, s') =>
          runWith h₁ (cont a) s').toOuterMeasure {x | bad x.2 = true} = 1 := by
        rw [PMF.toOuterMeasure_bind_apply]
        have h1 : ∀ x, (f₁ r) x * (runWith h₁ (cont x.1) x.2).toOuterMeasure
            {y | bad y.2 = true} = (f₁ r) x := fun x => by
          by_cases hx : (f₁ r) x = 0
          · simp [hx]
          · have hm : x ∈ (f₁ r).support := by simpa [PMF.mem_support_iff] using hx
            have hinv := runWith_invariant h₁ (fun st => bad st = true)
              (fun q st hst a st' hm' => hbad_pres q st hst (a, st') hm')
              (cont x.1) x.2 (hbad_r x hm)
            have hbad1 : (runWith h₁ (cont x.1) x.2).toOuterMeasure
                {y | bad y.2 = true} = 1 := by
              rw [PMF.toOuterMeasure_apply, ← (runWith h₁ (cont x.1) x.2).tsum_coe]
              refine tsum_congr fun y => ?_
              by_cases hy : y ∈ (runWith h₁ (cont x.1) x.2).support
              · exact Set.indicator_of_mem (hinv y.1 y.2 hy) _
              · rw [PMF.mem_support_iff, not_not] at hy
                simp [hy]
            rw [hbad1, mul_one]
        simp_rw [h1]
        exact (f₁ r).tsum_coe
      rw [hmeas]
      exact (PMF.toOuterMeasure_le_one _ event).trans le_add_self
    · rw [← hcomm_r, PMF.bind_bind, PMF.toOuterMeasure_bind_apply,
        PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
      have hle : ∀ x ∈ (f₁ r).support,
          ((runWith h₁ (cont x.1) x.2).bind fun (v, g') => (relate g').map (v, ·)).toOuterMeasure
              event ≤
            ((relate x.2).map (x.1, ·) |>.bind fun (a, t') =>
              runWith h₂ (cont a) t').toOuterMeasure event +
              (runWith h₁ (cont x.1) x.2).toOuterMeasure {y | bad y.2 = true} :=
        fun ⟨a, s'⟩ hm => by
          have ⟨hi', hb'⟩ := hgood_r a s' hm
          simpa only [PMF.bind_map, Function.comp_def] using ih a s' hi' hb' event
      exact (PMF.tsum_mul_mono_support (f₁ r) hle).trans_eq (by simp only [mul_add, tsum_add])
  refine (PMF.tsum_mul_mono_support μ hstep).trans_eq ?_
  simp only [mul_add, tsum_add]

end Cslib.ProbOracleComp
