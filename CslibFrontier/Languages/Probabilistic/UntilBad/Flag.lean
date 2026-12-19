/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.UntilBad
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.UntilBad.ChooseTwo
import CslibFrontier.Languages.Probabilistic.UntilBad.TwoCost
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.Support

/-!
# Stateful `ProbOracleComp` identical-until-bad hops and monotone bad-flag combinators

Cryptographic game hops on stateful oracle handlers typically augment a base state `σ` to `σ × Bool`
with a sticky Boolean bad flag (`FlagBad`), proving that two handlers agree on good transitions and
that dropping the flag recovers the unflagged executions. Meanwhile, adversaries with private
randomness (`ProbOracleComp spec`) run against `OracleComp.sumHandler` with stateless uniform coin
draws on the left, which preserve oracle state and never trigger bad events.

This module eliminates both sources of per-proof boilerplate:

1. **All-events `CloseTo` and `sumHandler` lifting for `OracleComp.IdenticalUntilBad`**:
   `IdenticalUntilBad.closeTo_run` upgrades the difference lemma to `CloseTo` on the joint
   result-and-state distribution `PMF (α × σ)`, and `IdenticalUntilBad.sumHandler_lift_left` lifts
   any external `IdenticalUntilBad` across memoryless left calls.
2. **Monotone Boolean bad-flag combinators (`FlagBad`, `IsFlagMonotone`,
   `IdenticalUntilBad.of_flag`, `withBadFlag`)**: `IsFlagMonotone` discharges absorption once for
   any handler that keeps `true` latched; `IdenticalUntilBad.of_flag` reduces `IdenticalUntilBad` to
   agreement on `(s, false)`
   transitions into `(s', false)`; `run_interpret_map_fst_of_flag` drops a flag whose marginal on
   `(a, s')` is independent of the flag bit; and `withBadFlag` packages a per-step `(a, (s', b'))`
   kernel into a monotone flagged handler automatically.
3. **`ProbOracleComp.IdenticalUntilBad`, bad-event bounds, invariant-guarded coupling, and
   cost-bounded liftings**: lifts `run_apply`, `symm`, `bind_apply_le`, `bad_eq`, `abs_sub_le`,
   `closeTo_run`, `closeTo_bind`, `runWith_map_fst`, `toOuterMeasure_bad_le`,
   `toOuterMeasure_bad_choose_two_cost_le`, `toOuterMeasure_bad_choose_two_le`,
   and `IsCostBounded.measure_runWith_le` directly to `ProbOracleComp.runWith` under external
   query budgets (`ProbOracleComp.IsQueryBounded` / `OracleComp.IsCostBounded`), with no manual
   `Sum.inl` case splits; adds `toOuterMeasure_runWith_le_of_good` for invariant-guarded two-cost
   residual-budget coupling (without requiring `¬good` absorption) and
   `toOuterMeasure_runWith_eq_zero_of_invariant` for zero-measure invariant discharge.

## Main definitions

* `Cslib.OracleComp.FlagBad`: the bad-state predicate `st.2 = true` on `σ × Bool`.
* `Cslib.OracleComp.IsFlagMonotone`: Boolean flag monotonicity (`true` transitions stay `true`).
* `Cslib.OracleComp.withBadFlag`: lift a step returning `(a, (s', stepBad))` into a monotone
  `StateT (σ × Bool) PMF` handler via `||`.
* `Cslib.ProbOracleComp.IdenticalUntilBad`: identical-until-bad relation lifted to
  `ProbOracleComp.runWith`.

## Main results

* `Cslib.OracleComp.IdenticalUntilBad.closeTo_run`,
  `Cslib.OracleComp.IdenticalUntilBad.closeTo_bind`: all-events `CloseTo` difference lemmas.
* `Cslib.OracleComp.IdenticalUntilBad.sumHandler_lift_left`: lift `IdenticalUntilBad` across
  memoryless left calls.
* `Cslib.OracleComp.IsFlagMonotone.absorb`, `Cslib.OracleComp.IdenticalUntilBad.of_flag`,
  `Cslib.OracleComp.run_interpret_map_fst_of_flag`: generic monotone-flag constructors and marginal
  projection.
* `Cslib.OracleComp.withBadFlag_false`, `Cslib.OracleComp.isFlagMonotone_withBadFlag`,
  `Cslib.OracleComp.identicalUntilBad_withBadFlag`,
  `Cslib.OracleComp.run_interpret_withBadFlag_map_fst`: `withBadFlag` laws.
* `Cslib.OracleComp.IdenticalUntilBad.probOracleComp`,
  `Cslib.ProbOracleComp.identicalUntilBad_iff`,
  `Cslib.ProbOracleComp.IdenticalUntilBad.run_apply`,
  `Cslib.ProbOracleComp.IdenticalUntilBad.symm`,
  `Cslib.ProbOracleComp.IdenticalUntilBad.bind_apply_le`,
  `Cslib.ProbOracleComp.IdenticalUntilBad.bad_eq`,
  `Cslib.ProbOracleComp.IdenticalUntilBad.abs_sub_le`,
  `Cslib.ProbOracleComp.IdenticalUntilBad.closeTo_run`,
  `Cslib.ProbOracleComp.IdenticalUntilBad.closeTo_bind`,
  `Cslib.ProbOracleComp.IdenticalUntilBad.of_flag`,
  `Cslib.ProbOracleComp.identicalUntilBad_withBadFlag`,
  `Cslib.ProbOracleComp.runWith_map_fst`,
  `Cslib.ProbOracleComp.runWith_withBadFlag_map_fst`: `ProbOracleComp.runWith` difference lemmas and
  flag combinators.
* `Cslib.ProbOracleComp.closeTo_runWith_of_untilBad_inv`: the all-events `CloseTo` difference lemma
  for two handlers that agree on the good states satisfying an invariant.
* `Cslib.ProbOracleComp.toOuterMeasure_bad_le`,
  `Cslib.ProbOracleComp.toOuterMeasure_bad_choose_two_cost_le`,
  `Cslib.ProbOracleComp.toOuterMeasure_bad_choose_two_le`: linear and triangular bad-event union
  bounds for `ProbOracleComp.runWith`.
* `Cslib.ProbOracleComp.toOuterMeasure_runWith_le_of_good`: invariant-guarded two-cost
  residual-budget coupling for `ProbOracleComp.runWith` (without `¬good` absorption).
* `Cslib.ProbOracleComp.toOuterMeasure_runWith_eq_zero_of_invariant`: zero-measure invariant
  discharge for `ProbOracleComp.runWith`.
* `Cslib.ProbOracleComp.runWith_bad_const`, `Cslib.ProbOracleComp.runWith_bisim_bind`:
  absorbing-bad-state and cross-state bisimulation-until-bad continuation identities under
  `ProbOracleComp.runWith`.
* `Cslib.ProbOracleComp.IsCostBounded.measure_runWith_le`: lifting state measures across
  private uniform sampling.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Theorem 4.7.
-/

public section

namespace Cslib.OracleComp

open Probability
open scoped ENNReal

section CloseToAndSum

variable {ι σ α β : Type} {spec : ι → Type}
  {first second : (q : ι) → StateT σ PMF (spec q)} {bad : σ → Prop}

/-- **All-events difference lemma**: handlers that agree until `bad` induce joint output-and-state
distributions within `CloseTo` error equal to the probability of reaching a bad state. -/
theorem IdenticalUntilBad.closeTo_run (h : IdenticalUntilBad first second bad)
    (program : OracleComp spec α) (s : σ) :
    CloseTo ((interpret first program).run s) ((interpret second program).run s)
      (((interpret first program).run s).toOuterMeasure {x | bad x.2}) :=
  CloseTo.of_le_off_event {x : α × σ | bad x.2} fun ⟨a, s'⟩ hs' =>
    (h.run_apply program s a s' hs').le

/-- **All-events difference lemma for continuations**: postprocessing two identical-until-bad runs
by a shared randomized continuation `next` preserves `CloseTo` within the bad-event probability. -/
theorem IdenticalUntilBad.closeTo_bind (h : IdenticalUntilBad first second bad)
    (program : OracleComp spec α) (s : σ) (next : α × σ → PMF β) :
    CloseTo (((interpret first program).run s).bind next)
      (((interpret second program).run s).bind next)
      (((interpret first program).run s).toOuterMeasure {x | bad x.2}) :=
  (h.closeTo_run program s).bind_left next

/-- Lifting a memoryless handler on the left of `sumHandler` preserves `IdenticalUntilBad` on the
right. -/
theorem IdenticalUntilBad.sumHandler_lift_left {ι₁ : Type} {spec₁ : ι₁ → Type}
    (left : (q : ι₁) → PMF (spec₁ q)) (h : IdenticalUntilBad first second bad) :
    IdenticalUntilBad
      (sumHandler (fun q => StateT.lift (left q)) first)
      (sumHandler (fun q => StateT.lift (left q)) second) bad :=
  have habsorb (right : (q : ι) → StateT σ PMF (spec q))
      (hr : ∀ q s, bad s → ∀ x ∈ (right q s).support, bad x.2) :
      ∀ q s, bad s → ∀ x ∈ (sumHandler (fun q => StateT.lift (left q)) right q s).support,
        bad x.2
    | .inl _, _, hs, _, hx => (Cslib.Probability.PMF.snd_eq_of_mem_support_lift hx).symm ▸ hs
    | .inr q₂, s, hs, x, hx => hr q₂ s hs x hx
  { agree
      | .inl _, _, _, _, _, _ => rfl
      | .inr q₂, s, hs, a, s', hs' => h.agree q₂ s hs a s' hs'
    absorb_first := habsorb first h.absorb_first
    absorb_second := habsorb second h.absorb_second }

end CloseToAndSum

/-! ### Monotone Boolean bad-flag combinators -/

section BadFlag

variable {ι σ α : Type} {spec : ι → Type}

/-- Bad-state predicate on an augmented state `σ × Bool` testing whether the Boolean flag is
`true`. -/
abbrev FlagBad {σ : Type} (st : σ × Bool) : Prop := st.2 = true

/-- A stateful handler on `σ × Bool` has a *monotone bad flag* when every supported transition from
`(s, true)` preserves `FlagBad`. -/
@[expose] def IsFlagMonotone (handler : (q : ι) → StateT (σ × Bool) PMF (spec q)) : Prop :=
  ∀ q s, ∀ x ∈ (handler q (s, true)).support, FlagBad x.2

/-- A monotone Boolean flag makes `FlagBad` absorbing on every state. -/
theorem IsFlagMonotone.absorb {handler : (q : ι) → StateT (σ × Bool) PMF (spec q)}
    (h : IsFlagMonotone handler) :
    ∀ q st, FlagBad st → ∀ x ∈ (handler q st).support, FlagBad x.2 := by
  rintro q ⟨s, b⟩ hst x hx
  dsimp only [FlagBad] at hst
  subst hst
  exact h q s x hx

/-- Construct `IdenticalUntilBad` on `σ × Bool` from flag monotonicity of both handlers and
pointwise agreement on `(s, false)` transitions that remain at `(s', false)`. -/
theorem IdenticalUntilBad.of_flag {first second : (q : ι) → StateT (σ × Bool) PMF (spec q)}
    (hfirst : IsFlagMonotone first) (hsecond : IsFlagMonotone second)
    (hagree : ∀ q s a s', first q (s, false) (a, (s', false)) =
      second q (s, false) (a, (s', false))) :
    IdenticalUntilBad first second FlagBad where
  agree := by
    rintro q ⟨s, b⟩ hs a ⟨s', b'⟩ hs'
    obtain rfl := Bool.eq_false_iff.mpr hs
    obtain rfl := Bool.eq_false_iff.mpr hs'
    exact hagree q s a s'
  absorb_first := hfirst.absorb
  absorb_second := hsecond.absorb

/-- Projecting away the Boolean flag of a handler on `σ × Bool` recovers an unflagged execution
whenever each step's `(a, s')` marginal is independent of the input flag. -/
theorem run_interpret_map_fst_of_flag (flagged : (q : ι) → StateT (σ × Bool) PMF (spec q))
    (unflagged : (q : ι) → StateT σ PMF (spec q))
    (hstep : ∀ q s b, (flagged q (s, b)).map (Prod.map id Prod.fst) = unflagged q s)
    (program : OracleComp spec α) (s : σ) (b : Bool) :
    ((interpret flagged program).run (s, b)).map (Prod.map id Prod.fst) =
      (interpret unflagged program).run s :=
  run_interpret_map_state flagged unflagged Prod.fst (fun q ⟨s', b'⟩ => hstep q s' b') program
    (s, b)

/-- Lift a step kernel `step : (q : ι) → σ → PMF (spec q × (σ × Bool))` returning an answer, next
state, and per-call bad indicator into a stateful handler on `σ × Bool` that latches the flag via
`||`. -/
@[expose] noncomputable def withBadFlag (step : (q : ι) → σ → PMF (spec q × (σ × Bool)))
    (q : ι) : StateT (σ × Bool) PMF (spec q) :=
  fun (s, b) => (step q s).map (Prod.map id (Prod.map id (b || ·)))

/-- Starting from `b = false`, one step of `withBadFlag step` has the exact law `step q s`. -/
@[simp] theorem withBadFlag_false (step : (q : ι) → σ → PMF (spec q × (σ × Bool)))
    (q : ι) (s : σ) :
    withBadFlag step q (s, false) = step q s := by
  have hid : (Prod.map (id : spec q → spec q) (Prod.map (id : σ → σ) (false || ·))) = id := by
    ext ⟨a, s', b'⟩ <;> simp
  simp only [withBadFlag, hid, PMF.map_id]

/-- Every handler built with `withBadFlag` has a monotone Boolean bad flag. -/
theorem isFlagMonotone_withBadFlag (step : (q : ι) → σ → PMF (spec q × (σ × Bool))) :
    IsFlagMonotone (withBadFlag step) := by
  intro q s
  rw [withBadFlag, PMF.support_map, Set.forall_mem_image]
  exact fun _ _ => rfl

/-- Two `withBadFlag` handlers are `IdenticalUntilBad` whenever their underlying kernels assign
equal probability to every unflagged outcome `(a, (s', false))`. -/
theorem identicalUntilBad_withBadFlag (step₁ step₂ : (q : ι) → σ → PMF (spec q × (σ × Bool)))
    (hagree : ∀ q s a s', step₁ q s (a, (s', false)) = step₂ q s (a, (s', false))) :
    IdenticalUntilBad (withBadFlag step₁) (withBadFlag step₂) FlagBad :=
  IdenticalUntilBad.of_flag (isFlagMonotone_withBadFlag step₁) (isFlagMonotone_withBadFlag step₂)
    fun q s a s' => by simp only [withBadFlag_false, hagree q s a s']

/-- Dropping the Boolean flag after one step of `withBadFlag` drops the per-step indicator,
independently of the prior flag `b`. -/
@[simp] theorem withBadFlag_map_fst (step : (q : ι) → σ → PMF (spec q × (σ × Bool)))
    (q : ι) (s : σ) (b : Bool) :
    (withBadFlag step q (s, b)).map (Prod.map id Prod.fst) =
      (step q s).map (Prod.map id Prod.fst) := by
  simp only [withBadFlag, PMF.map_comp]
  rfl

/-- Dropping the Boolean flag of an adaptive `withBadFlag` execution recovers the unflagged
execution whenever each step's `(a, s')` marginal matches `unflagged`. -/
theorem run_interpret_withBadFlag_map_fst (step : (q : ι) → σ → PMF (spec q × (σ × Bool)))
    (unflagged : (q : ι) → StateT σ PMF (spec q))
    (hstep : ∀ q s, (step q s).map (Prod.map id Prod.fst) = unflagged q s)
    (program : OracleComp spec α) (s : σ) (b : Bool) :
    ((interpret (withBadFlag step) program).run (s, b)).map (Prod.map id Prod.fst) =
      (interpret unflagged program).run s :=
  run_interpret_map_fst_of_flag (withBadFlag step) unflagged
    (fun q s' b' => (withBadFlag_map_fst step q s' b').trans (hstep q s')) program s b

end BadFlag

end Cslib.OracleComp

namespace Cslib.ProbOracleComp

open Probability OracleComp
open scoped ENNReal

variable {Query State α β : Type} {spec : Query → Type}

/-- Two stateful external handlers agree until `bad` under `ProbOracleComp.runWith`: their lifted
`sumHandler`s with private uniform coin sampling satisfy `OracleComp.IdenticalUntilBad`. -/
@[expose] def IdenticalUntilBad (first second : (q : Query) → StateT State PMF (spec q))
    (bad : State → Prop) : Prop :=
  OracleComp.IdenticalUntilBad
    (sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) first)
    (sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) second) bad

/-- Lift `OracleComp.IdenticalUntilBad` on external handlers to `ProbOracleComp.IdenticalUntilBad`
across private uniform sampling. -/
theorem _root_.Cslib.OracleComp.IdenticalUntilBad.probOracleComp
    {first second : (q : Query) → StateT State PMF (spec q)} {bad : State → Prop}
    (h : OracleComp.IdenticalUntilBad first second bad) :
    ProbOracleComp.IdenticalUntilBad first second bad :=
  h.sumHandler_lift_left ProbComp.unifOracle

/-- Restrict `ProbOracleComp.IdenticalUntilBad` back to the external handlers. -/
theorem IdenticalUntilBad.toOracleComp
    {first second : (q : Query) → StateT State PMF (spec q)} {bad : State → Prop}
    (h : ProbOracleComp.IdenticalUntilBad first second bad) :
    OracleComp.IdenticalUntilBad first second bad where
  agree q s hs a s' hs' := h.agree (.inr q) s hs a s' hs'
  absorb_first q s hs x hx := h.absorb_first (.inr q) s hs x hx
  absorb_second q s hs x hx := h.absorb_second (.inr q) s hs x hx

/-- `ProbOracleComp.IdenticalUntilBad` holds if and only if the external handlers satisfy
`OracleComp.IdenticalUntilBad`. -/
theorem identicalUntilBad_iff {first second : (q : Query) → StateT State PMF (spec q)}
    {bad : State → Prop} :
    ProbOracleComp.IdenticalUntilBad first second bad ↔
      OracleComp.IdenticalUntilBad first second bad :=
  ⟨IdenticalUntilBad.toOracleComp, OracleComp.IdenticalUntilBad.probOracleComp⟩

namespace IdenticalUntilBad

variable {first second : (q : Query) → StateT State PMF (spec q)} {bad : State → Prop}

/-- Construct `ProbOracleComp.IdenticalUntilBad` on `State × Bool` from monotone Boolean flags on
both external handlers and agreement on `(s, false) ↦ (a, (s', false))`. -/
theorem of_flag {first second : (q : Query) → StateT (State × Bool) PMF (spec q)}
    (hfirst : IsFlagMonotone first) (hsecond : IsFlagMonotone second)
    (hagree : ∀ q s a s', first q (s, false) (a, (s', false)) =
      second q (s, false) (a, (s', false))) :
    ProbOracleComp.IdenticalUntilBad first second FlagBad :=
  (OracleComp.IdenticalUntilBad.of_flag hfirst hsecond hagree).probOracleComp

/-- Symmetric relation for `ProbOracleComp.IdenticalUntilBad`. -/
theorem symm (h : ProbOracleComp.IdenticalUntilBad first second bad) :
    ProbOracleComp.IdenticalUntilBad second first bad :=
  OracleComp.IdenticalUntilBad.symm h

/-- Equal outcome probabilities at good final states under `ProbOracleComp.runWith`. -/
theorem run_apply (h : ProbOracleComp.IdenticalUntilBad first second bad)
    (program : ProbOracleComp spec α) (s : State) (a : α) (s' : State) (hs' : ¬bad s') :
    runWith first program s (a, s') = runWith second program s (a, s') := by
  rw [runWith_eq_run_interpret, runWith_eq_run_interpret]
  exact OracleComp.IdenticalUntilBad.run_apply h program s a s' hs'

/-- **The difference lemma** ([BonehShoup2023], Theorem 4.7) for `ProbOracleComp.runWith`. -/
theorem bind_apply_le (h : ProbOracleComp.IdenticalUntilBad first second bad)
    (program : ProbOracleComp spec α) (s : State) (next : α × State → PMF β) (b : β) :
    (runWith first program s).bind next b ≤
      (runWith second program s).bind next b +
        (runWith first program s).toOuterMeasure {x | bad x.2} := by
  rw [runWith_eq_run_interpret, runWith_eq_run_interpret]
  exact OracleComp.IdenticalUntilBad.bind_apply_le h program s next b

/-- Both external handlers reach `bad` with equal probability under `ProbOracleComp.runWith`. -/
theorem bad_eq (h : ProbOracleComp.IdenticalUntilBad first second bad)
    (program : ProbOracleComp spec α) (s : State) :
    (runWith first program s).toOuterMeasure {x | bad x.2} =
      (runWith second program s).toOuterMeasure {x | bad x.2} := by
  rw [runWith_eq_run_interpret, runWith_eq_run_interpret]
  exact OracleComp.IdenticalUntilBad.bad_eq h program s

/-- **Two-sided difference lemma** ([BonehShoup2023], Theorem 4.7) for `ProbOracleComp.runWith`. -/
theorem abs_sub_le (h : ProbOracleComp.IdenticalUntilBad first second bad)
    (program : ProbOracleComp spec α) (s : State) (next : α × State → PMF β) (b : β) :
    |((runWith first program s).bind next b).toReal -
        ((runWith second program s).bind next b).toReal| ≤
      ((runWith first program s).toOuterMeasure {x | bad x.2}).toReal := by
  rw [runWith_eq_run_interpret, runWith_eq_run_interpret]
  exact OracleComp.IdenticalUntilBad.abs_sub_le h program s next b

/-- All-events `CloseTo` difference lemma on joint `(α × State)` outcomes of
`ProbOracleComp.runWith`. -/
theorem closeTo_run (h : ProbOracleComp.IdenticalUntilBad first second bad)
    (program : ProbOracleComp spec α) (s : State) :
    CloseTo (runWith first program s) (runWith second program s)
      ((runWith first program s).toOuterMeasure {x | bad x.2}) := by
  rw [runWith_eq_run_interpret, runWith_eq_run_interpret]
  exact OracleComp.IdenticalUntilBad.closeTo_run h program s

/-- All-events `CloseTo` difference lemma across a continuation `next` after
`ProbOracleComp.runWith`. -/
theorem closeTo_bind (h : ProbOracleComp.IdenticalUntilBad first second bad)
    (program : ProbOracleComp spec α) (s : State) (next : α × State → PMF β) :
    CloseTo ((runWith first program s).bind next) ((runWith second program s).bind next)
      ((runWith first program s).toOuterMeasure {x | bad x.2}) := by
  rw [runWith_eq_run_interpret, runWith_eq_run_interpret]
  exact OracleComp.IdenticalUntilBad.closeTo_bind h program s next

end IdenticalUntilBad

/-- Two external `withBadFlag` handlers satisfy `ProbOracleComp.IdenticalUntilBad` whenever their
underlying kernels assign equal mass to unflagged outcomes `(a, (s', false))`. -/
theorem identicalUntilBad_withBadFlag
    (step₁ step₂ : (q : Query) → State → PMF (spec q × (State × Bool)))
    (hagree : ∀ q s a s', step₁ q s (a, (s', false)) = step₂ q s (a, (s', false))) :
    ProbOracleComp.IdenticalUntilBad (withBadFlag step₁) (withBadFlag step₂) FlagBad :=
  (OracleComp.identicalUntilBad_withBadFlag step₁ step₂ hagree).probOracleComp

/-- Projecting away the Boolean flag of an external handler on `State × Bool` recovers the unflagged
`ProbOracleComp.runWith` execution whenever each step's `(a, s')` marginal is independent of `b`. -/
theorem runWith_map_fst (flagged : (q : Query) → StateT (State × Bool) PMF (spec q))
    (unflagged : (q : Query) → StateT State PMF (spec q))
    (hstep : ∀ q s b, (flagged q (s, b)).map (Prod.map id Prod.fst) = unflagged q s)
    (program : ProbOracleComp spec α) (s : State) (b : Bool) :
    (runWith flagged program (s, b)).map (Prod.map id Prod.fst) = runWith unflagged program s :=
  runWith_map_state flagged unflagged Prod.fst (fun q ⟨s', b'⟩ => hstep q s' b') program (s, b)

/-- Projecting away the Boolean flag of `withBadFlag step` under `ProbOracleComp.runWith` recovers
`runWith unflagged` whenever each step's `(a, s')` marginal matches `unflagged`. -/
theorem runWith_withBadFlag_map_fst (step : (q : Query) → State → PMF (spec q × (State × Bool)))
    (unflagged : (q : Query) → StateT State PMF (spec q))
    (hstep : ∀ q s, (step q s).map (Prod.map id Prod.fst) = unflagged q s)
    (program : ProbOracleComp spec α) (s : State) (b : Bool) :
    (runWith (withBadFlag step) program (s, b)).map (Prod.map id Prod.fst) =
      runWith unflagged program s :=
  runWith_map_fst (withBadFlag step) unflagged
    (fun q s' b' => (withBadFlag_map_fst step q s' b').trans (hstep q s')) program s b

/-- Invariant-restricted identical-until-bad bound for `ProbOracleComp.runWith`. -/
theorem closeTo_runWith_of_untilBad_inv
    (h₁ h₂ : (q : Query) → StateT State PMF (spec q)) (inv bad : State → Prop)
    (hinv₁ : ∀ q s, inv s → ¬bad s → ∀ a s', (a, s') ∈ (h₁ q s).support → ¬bad s' → inv s')
    (habsorb₁ : ∀ q s, bad s → ∀ x ∈ (h₁ q s).support, bad x.2)
    (hagree : ∀ q s, inv s → ¬bad s → ∀ a s', ¬bad s' → h₁ q s (a, s') = h₂ q s (a, s'))
    (prog : ProbOracleComp spec α) {s₀ : State} (hi₀ : inv s₀) (hb₀ : ¬bad s₀) :
    CloseTo (runWith h₁ prog s₀) (runWith h₂ prog s₀)
      ((runWith h₁ prog s₀).toOuterMeasure {x | bad x.2}) := by
  rw [runWith_eq_run_interpret, runWith_eq_run_interpret]
  let lift (h : (q : Query) → StateT State PMF (spec q)) :=
    sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) h
  have hinv' : ∀ q s, inv s → ¬bad s → ∀ a s', (a, s') ∈ (lift h₁ q s).support → ¬bad s' → inv s'
    | .inl _, _, hs, _, a, s', hmem, _ =>
      Eq.mpr (congrArg inv (PMF.snd_eq_of_mem_support_lift (z := (a, s')) hmem)) hs
    | .inr q, s, hs, hnbs, a, s', hmem, hnbs' => hinv₁ q s hs hnbs a s' hmem hnbs'
  have habsorb' : ∀ q s, bad s → ∀ x ∈ (lift h₁ q s).support, bad x.2
    | .inl _, _, hs, _, hmem => (PMF.snd_eq_of_mem_support_lift hmem).symm ▸ hs
    | .inr q, s, hs, x, hmem => habsorb₁ q s hs x hmem
  have hagree' : ∀ q s, inv s → ¬bad s → ∀ a s', ¬bad s' → lift h₁ q s (a, s') = lift h₂ q s (a, s')
    | .inl _, _, _, _, _, _, _ => rfl
    | .inr q, s, hs, hnbs, a, s', hnbs' => hagree q s hs hnbs a s' hnbs'
  have hle : ∀ s, inv s → ¬bad s → ∀ a s', ¬bad s' →
      (interpret (lift h₁) prog).run s (a, s') ≤ (interpret (lift h₂) prog).run s (a, s') := by
    induction prog using OracleComp.induction with
    | pure _ => exact fun _ _ _ _ _ _ => le_rfl
    | query_bind q cont ih =>
      intro s hs hnbs a s' hnbs'
      simp only [PFunctor.FreeM.bind_eq_bind, run_interpret_bind, run_interpret_query,
        PMF.monad_bind_eq_bind, PMF.bind_apply]
      refine tsum_le_tsum fun y => ?_
      by_cases hyb : bad y.2
      · rw [(PMF.apply_eq_zero_iff _ (a, s')).mpr fun hm =>
          hnbs' (bad_of_mem_support_run habsorb' (cont y.1) hyb (a, s') hm), mul_zero]
        exact zero_le
      · by_cases hy : y ∈ (lift h₁ q s).support
        · rw [show y = (y.1, y.2) from rfl, hagree' q s hs hnbs y.1 y.2 hyb]
          exact mul_le_mul_of_nonneg_left
            (ih y.1 y.2 (hinv' q s hs hnbs y.1 y.2 hy hyb) hyb a s' hnbs') zero_le
        · rw [(PMF.apply_eq_zero_iff _ _).mpr hy, zero_mul]
          exact zero_le
  exact CloseTo.of_le_off_event _ fun ⟨a, s'⟩ hnbs' => hle s₀ hi₀ hb₀ a s' hnbs'

/-! ### Bad-event union bounds for `ProbOracleComp.runWith` -/

/-- **Accumulated probability of a bad state under `ProbOracleComp.runWith`.** Let each external
call `q` from a good state turn bad with probability at most `cost q * budget s` and raise `budget`
by at most `δ` (while private coin draws cost nothing and leave state unchanged). Then a program
making at most `n` external queries (`program.IsQueryBounded n`), whose external calls have cost at
most `k`, reaches a bad state from `s` with probability at most `k * (budget s + n * δ)`. -/
theorem toOuterMeasure_bad_le {handler : (q : Query) → StateT State PMF (spec q)}
    {bad : State → Prop} (cost : Query → ℕ) (budget : State → ℝ≥0∞) (δ : ℝ≥0∞)
    (hstep : ∀ q s, ¬bad s → (handler q s).toOuterMeasure {x | bad x.2} ≤ cost q * budget s)
    (hgrow : ∀ q s, ¬bad s → ∀ x ∈ (handler q s).support, ¬bad x.2 →
      budget x.2 ≤ budget s + δ)
    {program : ProbOracleComp spec α} {n k : ℕ} (hn : program.IsQueryBounded n)
    (hk : IsCostBounded (Sum.elim (fun _ => 0) cost) program k) {s : State} (hs : ¬bad s) :
    (runWith handler program s).toOuterMeasure {x | bad x.2} ≤ k * (budget s + n * δ) := by
  rw [runWith_eq_run_interpret]
  simpa only [mul_zero, add_zero] using
    OracleComp.toOuterMeasure_bad_le_two
      (handler := sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) handler) (bad := bad)
      (Sum.elim (fun _ => 0) cost) (Sum.elim (fun _ => 0) (fun _ => 1)) budget 0 δ 0
      (fun
        | .inl _, _, hst => by simp [Cslib.Probability.PMF.toOuterMeasure_lift_eq_zero _ _ hst]
        | .inr q, st, hst => by simpa only [Sum.elim_inr, mul_zero, add_zero] using hstep q st hst)
      (fun
        | .inl _, _, _, _, hx, _ => by simp [Cslib.Probability.PMF.snd_eq_of_mem_support_lift hx]
        | .inr q, st, hst, x, hx, hgood => by
          simpa only [Sum.elim_inr, mul_zero, add_zero, Nat.cast_one, one_mul] using
            hgrow q st hst x hx hgood)
      hk hn hs

/-- **Two-cost triangular bad-state union bound under `ProbOracleComp.runWith`.** When external
calls carry budgets `k₁` for `cost₁` (charging `(cost₁ q * size s + (cost₁ q).choose 2) * δ` and
growing `size`) and `k₂` for `cost₂` (growing `size` passively), `runWith handler program s`
reaches `bad` with probability at most `(k₁ * size s + k₁ * k₂ + k₁.choose 2) * δ`. The
`(cost₁ q).choose 2` term covers a call that adds several points and may collide among them. -/
theorem toOuterMeasure_bad_choose_two_cost_le {handler : (q : Query) → StateT State PMF (spec q)}
    {bad : State → Prop} (cost₁ cost₂ : Query → ℕ) (size : State → ℕ) (δ : ℝ≥0∞)
    (hstep : ∀ q s, ¬bad s →
      (handler q s).toOuterMeasure {x | bad x.2} ≤
        (cost₁ q * size s + (cost₁ q).choose 2 : ℕ) * δ)
    (hgrow : ∀ q s, ¬bad s → ∀ x ∈ (handler q s).support, ¬bad x.2 →
      size x.2 ≤ size s + cost₁ q + cost₂ q)
    {program : ProbOracleComp spec α} {k₁ k₂ : ℕ}
    (hk₁ : IsCostBounded (Sum.elim (fun _ => 0) cost₁) program k₁)
    (hk₂ : IsCostBounded (Sum.elim (fun _ => 0) cost₂) program k₂)
    {s : State} (hs : ¬bad s) :
    (runWith handler program s).toOuterMeasure {x | bad x.2} ≤
      (k₁ * size s + k₁ * k₂ + k₁.choose 2 : ℕ) * δ := by
  rw [runWith_eq_run_interpret]
  exact OracleComp.toOuterMeasure_bad_choose_two_cost_le
    (handler := sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) handler)
    (Sum.elim (fun _ => 0) cost₁) (Sum.elim (fun _ => 0) cost₂) size δ
    (fun
      | .inl _, _, hst => by simp [Cslib.Probability.PMF.toOuterMeasure_lift_eq_zero _ _ hst]
      | .inr q, st, hst => hstep q st hst)
    (fun
      | .inl _, _, _, _, hx, _ => by simp [Cslib.Probability.PMF.snd_eq_of_mem_support_lift hx]
      | .inr q, st, hst, x, hx, hgood => hgrow q st hst x hx hgood)
    hk₁ hk₂ hs

/-- **Triangular bad-state union bound under `ProbOracleComp.runWith`.** If each external call from
a good state `s` turns bad with probability at most `size s * δ` and increases `size` by at most
`1`, then a program making at most `n` external queries (`program.IsQueryBounded n`) reaches a bad
state from `s` with probability at most `(n * size s + n.choose 2) * δ`. -/
theorem toOuterMeasure_bad_choose_two_le {handler : (q : Query) → StateT State PMF (spec q)}
    {bad : State → Prop} (size : State → ℕ) (δ : ℝ≥0∞)
    (hstep : ∀ q s, ¬bad s → (handler q s).toOuterMeasure {x | bad x.2} ≤ size s * δ)
    (hgrow : ∀ q s, ¬bad s → ∀ x ∈ (handler q s).support, ¬bad x.2 → size x.2 ≤ size s + 1)
    {program : ProbOracleComp spec α} {n : ℕ} (hn : program.IsQueryBounded n)
    {s : State} (hs : ¬bad s) :
    (runWith handler program s).toOuterMeasure {x | bad x.2} ≤
      (n * size s + n.choose 2 : ℕ) * δ := by
  simpa only [mul_zero, add_zero] using
    toOuterMeasure_bad_choose_two_cost_le (fun _ => 1) (fun _ => 0) size δ
      (fun q s hs => by
        simpa only [one_mul, Nat.choose_eq_zero_of_lt Nat.one_lt_two, add_zero, Nat.cast_id] using
          hstep q s hs)
      (fun q s hs x hx hgood => by simpa only [add_zero] using hgrow q s hs x hx hgood)
      hn (IsCostBounded.of_forall_cost_eq_zero (fun q => by cases q <;> rfl) program) hs

/-- **Invariant-guarded two-cost residual-budget coupling for `ProbOracleComp.runWith`.**
Suppose `first` and `second` are stateful external oracle handlers, `good : State → Prop` is a
good-state predicate, and `a b : Set (α × State)` satisfy `x ∈ a → x ∈ b` on good final states.
If from every good state `s`:
- on good next states (`good x.2`), `first q s x ≤ second q s x` (without requiring `¬good` to be
  absorbing);
- whenever the residual budgets satisfy `used₁ s + cost₁ q ≤ Q₁` and `used₂ s + cost₂ q ≤ Q₂`,
  one call to `first q s` leaves `good` with probability at most `cost₁ q * δ₁ + cost₂ q * δ₂`;
- every supported transition of `first q s` from `good s` to `good r.2` increases `used₁` by at
  most `cost₁ q` and `used₂` by at most `cost₂ q`;

then for any `ProbOracleComp` program with external cost budgets `k₁, k₂` satisfying
`used₁ s + k₁ ≤ Q₁` and `used₂ s + k₂ ≤ Q₂`, starting at a good state `s`,
`(runWith first prog s).toOuterMeasure a ≤`
`(runWith second prog s).toOuterMeasure b + k₁ * δ₁ + k₂ * δ₂`. -/
theorem toOuterMeasure_runWith_le_of_good
    (first second : (q : Query) → StateT State PMF (spec q))
    (good : State → Prop) (a b : Set (α × State))
    (cost₁ cost₂ : Query → ℕ) (used₁ used₂ : State → ℕ) (Q₁ Q₂ : ℕ) (δ₁ δ₂ : ℝ≥0∞)
    (hterm : ∀ x, good x.2 → x ∈ a → x ∈ b)
    (hagree : ∀ q s, good s → ∀ x, good x.2 → first q s x ≤ second q s x)
    (hstep : ∀ q s, good s → used₁ s + cost₁ q ≤ Q₁ → used₂ s + cost₂ q ≤ Q₂ →
      (first q s).toOuterMeasure {r | ¬good r.2} ≤ cost₁ q * δ₁ + cost₂ q * δ₂)
    (hgrow : ∀ q s, good s → ∀ r ∈ (first q s).support, good r.2 →
      used₁ r.2 ≤ used₁ s + cost₁ q ∧ used₂ r.2 ≤ used₂ s + cost₂ q)
    {prog : ProbOracleComp spec α} {k₁ k₂ : ℕ}
    (hk₁ : IsCostBounded (Sum.elim (fun _ => 0) cost₁) prog k₁)
    (hk₂ : IsCostBounded (Sum.elim (fun _ => 0) cost₂) prog k₂)
    {s : State} (hs : good s) (hQ₁ : used₁ s + k₁ ≤ Q₁) (hQ₂ : used₂ s + k₂ ≤ Q₂) :
    (runWith first prog s).toOuterMeasure a ≤
      (runWith second prog s).toOuterMeasure b + k₁ * δ₁ + k₂ * δ₂ := by
  classical
  induction hk₁ generalizing s k₂ with
  | pure v k₁ =>
    simp only [runWith_pure, PMF.toOuterMeasure_pure_apply]
    split_ifs with ha hb
    · exact le_self_add.trans le_self_add
    · exact (hb (hterm (v, s) hs ha)).elim
    all_goals exact zero_le
  | liftBind q cont k₁ _ ih =>
    obtain ⟨hle₂, hcont₂⟩ := IsCostBounded.liftBind_iff.mp hk₂
    cases q with
    | inl m =>
      simp only [Sum.elim_inl, Nat.add_zero, Nat.sub_zero] at hQ₁ hQ₂ hcont₂ ⊢
      rw [runWith_bind, runWith_bind, add_assoc]
      simp only [runWith_eq_run_interpret, OracleComp.run_interpret_query, StateT.lift,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
      simpa only [not_true_eq_false, Set.ofPred_false, PMF.toOuterMeasure_apply,
        Set.indicator_empty, tsum_zero, add_zero, runWith_eq_run_interpret] using
        PMF.toOuterMeasure_bind_le_of_good (ProbComp.unifOracle m) (ProbComp.unifOracle m)
          (fun x => runWith first (cont x) s) (fun x => runWith second (cont x) s) a b
          (fun _ => True) ((k₁ : ℝ≥0∞) * δ₁ + (k₂ : ℝ≥0∞) * δ₂) (fun _ _ _ => le_rfl)
          fun x _ _ => by simpa only [add_assoc] using ih x (hcont₂ x) hs hQ₁ hQ₂
    | inr q =>
      simp only [Sum.elim_inr] at hQ₁ hle₂ hcont₂ ⊢
      rw [runWith_bind, runWith_bind,
        show OracleComp.query (Sum.inr q) = ProbOracleComp.query q from rfl,
        runWith_query, runWith_query]
      set K : ℝ≥0∞ := (k₁ : ℝ≥0∞) * δ₁ + ((k₂ - cost₂ q : ℕ) : ℝ≥0∞) * δ₂
      have htsum := PMF.toOuterMeasure_bind_le_of_good (first q s) (second q s)
        (fun x => runWith first (cont x.1) x.2) (fun x => runWith second (cont x.1) x.2)
        a b (fun x => good x.2) K
        (fun x _ hgx => hagree q s hs x hgx)
        fun x hx hgx => by
          obtain ⟨hg₁, hg₂⟩ := hgrow q s hs x hx hgx
          simpa only [K, add_assoc] using ih x.1 (hcont₂ x.1) hgx (by omega) (by omega)
      refine htsum.trans ((add_le_add le_rfl (hstep q s hs (by omega) (by omega))).trans_eq ?_)
      have hk₂ : ((k₂ - cost₂ q : ℕ) : ℝ≥0∞) + (cost₂ q : ℝ≥0∞) = (k₂ : ℝ≥0∞) := by
        exact_mod_cast Nat.sub_add_cancel hle₂
      simp only [K, Nat.cast_add]
      conv_rhs => rw [← hk₂]
      ring

/-- If `inv` is an invariant of `oracle` holding at `s`, then any event disjoint from `inv` on the
final state has outer measure zero under `runWith oracle prog s`. -/
theorem toOuterMeasure_runWith_eq_zero_of_invariant
    (oracle : (q : Query) → StateT State PMF (spec q)) (inv : State → Prop)
    (hstep : ∀ q s, inv s → ∀ a s', (a, s') ∈ (oracle q s).support → inv s')
    (prog : ProbOracleComp spec α) {s : State} (hs : inv s)
    {event : Set (α × State)} (hdisj : ∀ x ∈ event, ¬inv x.2) :
    (runWith oracle prog s).toOuterMeasure event = 0 := by
  rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
  rintro ⟨a, s'⟩ hsupp hev
  exact hdisj (a, s') hev (runWith_invariant oracle inv hstep prog s hs a s' hsupp)

/-! ### Cost-bounded state measures for `ProbOracleComp` -/

/-- If each external call `q` increases `size : State → ℕ` by at most `cost q` on every supported
transition, then any `cost`-bounded `ProbOracleComp` increases `size` by at most `n` under
`runWith` (private coin draws leave `State` unchanged). -/
theorem IsCostBounded.measure_runWith_le {cost : Query → ℕ} {program : ProbOracleComp spec α}
    {n : ℕ} (h : IsCostBounded (Sum.elim (fun _ => 0) cost) program n)
    (oracle : (q : Query) → StateT State PMF (spec q)) (size : State → ℕ)
    (hstep : ∀ q s res s', (res, s') ∈ (oracle q s).support → size s' ≤ size s + cost q)
    {s s' : State} {result : α}
    (hmem : (result, s') ∈ (runWith oracle program s).support) :
    size s' ≤ size s + n := by
  rw [runWith_eq_run_interpret] at hmem
  refine h.measure_le _ size (fun q st res st' hx => ?_) hmem
  cases q with
  | inl m =>
    have heq : st' = st := Cslib.Probability.PMF.snd_eq_of_mem_support_lift (z := (res, st')) hx
    simp [heq]
  | inr q => exact hstep q st res st' hx

private theorem runWith_sumInl_bind (h : (q : Query) → StateT State PMF (spec q))
    (m : ℕ) (cont : Fin (m + 1) → ProbOracleComp spec α) (s : State) (k : α × State → PMF β) :
    (runWith h (OracleComp.query (Sum.inl m) >>= cont) s).bind k =
      (ProbComp.unifOracle m).bind fun a => (runWith h (cont a) s).bind k := by
  rw [runWith_bind]
  simp only [runWith_eq_run_interpret, OracleComp.run_interpret_query, StateT.lift,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]

private theorem runWith_sumInr_bind (h : (q : Query) → StateT State PMF (spec q))
    (req : Query) (cont : spec req → ProbOracleComp spec α) (s : State)
    (k : α × State → PMF β) :
    (runWith h (OracleComp.query (Sum.inr req) >>= cont) s).bind k =
      (h req s).bind fun x => (runWith h (cont x.1) x.2).bind k := by
  rw [runWith_bind, show OracleComp.query (Sum.inr req) = ProbOracleComp.query req from rfl,
    runWith_query, PMF.bind_bind]

/-- If `bad : State → Bool` is preserved by `h` and `k` is constant `err` on bad final states,
then any query-bounded computation starting in a bad state has postprocessed distribution `err`. -/
theorem runWith_bad_const (h : (q : Query) → StateT State PMF (spec q))
    (bad : State → Bool)
    (hpres : ∀ req s, bad s = true → ∀ x ∈ (h req s).support, bad x.2 = true)
    {k : α × State → PMF β} {err : PMF β}
    (hk : ∀ a s', bad s' = true → k (a, s') = err) :
    ∀ {program : ProbOracleComp spec α} {rem : ℕ}, program.IsQueryBounded rem →
      ∀ {s : State}, bad s = true → (runWith h program s).bind k = err := by
  intro program rem hbound
  induction hbound with
  | pure a m =>
    intro s hs
    simp only [runWith_pure, PMF.pure_bind]
    exact hk a s hs
  | liftBind q cont rem _ ih =>
    intro s hs
    rcases q with m | req
    · rw [runWith_sumInl_bind]
      refine (PMF.bind_congr_on_support _ _ _ fun a _ => ih a hs).trans (PMF.bind_const _ _)
    · rw [runWith_sumInr_bind]
      refine (PMF.bind_congr_on_support _ _ _ fun x hx => ih x.1 (hpres req s hs x hx)).trans
        (PMF.bind_const _ _)

/-- **Cross-state bisimulation until bad for `ProbOracleComp.runWith`**: if two stateful handlers
`h₁, h₂` maintain a step-monotone relation `R rem s₁ s₂` coupling good transitions (and matching
absorbing Boolean bad flags `bad₁, bad₂`), and postprocessing maps all bad outcomes to `err` and
agrees on good related outcomes, then
`(runWith h₁ program s₁).bind k₁ = (runWith h₂ program s₂).bind k₂`. -/
theorem runWith_bisim_bind {σ₁ σ₂ : Type}
    (h₁ : (q : Query) → σ₁ → PMF (spec q × σ₁))
    (h₂ : (q : Query) → σ₂ → PMF (spec q × σ₂))
    (R : ℕ → σ₁ → σ₂ → Prop)
    (hmono : ∀ r s₁ s₂, R (r + 1) s₁ s₂ → R r s₁ s₂)
    (bad₁ : σ₁ → Bool) (bad₂ : σ₂ → Bool)
    (hbad_eq : ∀ rem s₁ s₂, R rem s₁ s₂ → bad₁ s₁ = bad₂ s₂)
    (hbad₁_pres : ∀ req s₁, bad₁ s₁ = true → ∀ x ∈ (h₁ req s₁).support, bad₁ x.2 = true)
    (hbad₂_pres : ∀ req s₂, bad₂ s₂ = true → ∀ x ∈ (h₂ req s₂).support, bad₂ x.2 = true)
    (hstep : ∀ rem req s₁ s₂, R (rem + 1) s₁ s₂ → bad₁ s₁ = false → bad₂ s₂ = false →
      ∃ (μ : PMF ((spec req × σ₁) × (spec req × σ₂))),
        PMF.map Prod.fst μ = h₁ req s₁ ∧
        PMF.map Prod.snd μ = h₂ req s₂ ∧
        ∀ a₁ s₁' a₂ s₂', ((a₁, s₁'), (a₂, s₂')) ∈ μ.support →
          R rem s₁' s₂' ∧ (bad₁ s₁' = false → a₁ = a₂))
    {k₁ : α × σ₁ → PMF β} {k₂ : α × σ₂ → PMF β} {err : PMF β}
    (hk₁_bad : ∀ a s₁', bad₁ s₁' = true → k₁ (a, s₁') = err)
    (hk₂_bad : ∀ a s₂', bad₂ s₂' = true → k₂ (a, s₂') = err)
    (hk_eq : ∀ a s₁' s₂', R 0 s₁' s₂' → bad₁ s₁' = false → bad₂ s₂' = false →
      k₁ (a, s₁') = k₂ (a, s₂')) :
    ∀ {program : ProbOracleComp spec α} {rem : ℕ}, program.IsQueryBounded rem →
      ∀ {s₁ : σ₁} {s₂ : σ₂}, R rem s₁ s₂ →
        (runWith h₁ program s₁).bind k₁ = (runWith h₂ program s₂).bind k₂ := by
  have hmono_le : ∀ r r' s₁ s₂, r ≤ r' → R r' s₁ s₂ → R r s₁ s₂ := fun r r' s₁ s₂ hle hr => by
    induction hle with
    | refl => exact hr
    | step _ ih => exact ih (hmono _ _ _ hr)
  intro program rem hbound
  induction hbound with
  | pure a m =>
    intro s₁ s₂ hs
    have h0 := hmono_le 0 m s₁ s₂ (Nat.zero_le m) hs
    simp only [runWith_pure, PMF.pure_bind]
    cases hb1 : bad₁ s₁
    · exact hk_eq a s₁ s₂ h0 hb1 ((hbad_eq 0 s₁ s₂ h0).symm.trans hb1)
    · rw [hk₁_bad a s₁ hb1, hk₂_bad a s₂ ((hbad_eq 0 s₁ s₂ h0).symm.trans hb1)]
  | liftBind q cont rem hsub ih =>
    intro s₁ s₂ hs
    rcases q with m | req
    · rw [runWith_sumInl_bind, runWith_sumInl_bind]
      exact PMF.bind_congr_on_support _ _ _ fun a _ => ih a hs
    · cases hb1 : bad₁ s₁
      · rcases hstep rem req s₁ s₂ hs hb1 ((hbad_eq (rem + 1) s₁ s₂ hs).symm.trans hb1) with
          ⟨μ, hμ1, hμ2, hμR⟩
        rw [runWith_sumInr_bind, runWith_sumInr_bind, ← hμ1, ← hμ2, PMF.bind_map, PMF.bind_map]
        refine PMF.bind_congr_on_support μ _ _ fun ⟨⟨a₁, s₁'⟩, ⟨a₂, s₂'⟩⟩ hx => ?_
        obtain ⟨hR, hans⟩ := hμR a₁ s₁' a₂ s₂' hx
        simp only [Function.comp_def]
        cases hbx : bad₁ s₁'
        · rw [hans hbx]
          exact ih a₂ hR
        · rw [runWith_bad_const h₁ bad₁ hbad₁_pres hk₁_bad (hsub a₁) hbx,
            runWith_bad_const h₂ bad₂ hbad₂_pres hk₂_bad (hsub a₂)
              ((hbad_eq rem s₁' s₂' hR).symm.trans hbx)]
      · have hbd : IsQueryBounded (OracleComp.query (Sum.inr req) >>= cont) (rem + 1) :=
          @OracleComp.IsCostBounded.liftBind _ _ _ (Sum.elim (fun _ => 0) (fun _ => 1))
            (Sum.inr req) cont rem hsub
        rw [runWith_bad_const h₁ bad₁ hbad₁_pres hk₁_bad hbd hb1,
          runWith_bad_const h₂ bad₂ hbad₂_pres hk₂_bad hbd
            ((hbad_eq (rem + 1) s₁ s₂ hs).symm.trans hb1)]

end Cslib.ProbOracleComp
