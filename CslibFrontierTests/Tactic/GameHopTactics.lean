/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (edge-case and negative diagnostic tests for GameHop tactics)

import CslibFrontier.Tactic.GameHop.HybridStep
import CslibFrontier.Tactic.GameHop.ROReprogram
import CslibFrontier.Tactic.GameHop.UntilBad

/-!
# Edge-case and diagnostic tests for `until_bad`, `ro_reprogram`, and `hybrid_step`

Concise regression suite verifying argument validation, sibling-goal preservation, and negative
`#guard_msgs` diagnostics. Library usage is exercised directly by migrated callers in
`CslibFrontier/Crypto/`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Tactic.GameHopTactics

open Cslib Cslib.Crypto Cslib.Interactive Cslib.OracleComp Cslib.Probability Cslib.RandomOracle
open scoped ENNReal NNReal

/-! ### `until_bad` argument-validation and sibling-goal regressions -/

section UntilBadTests

-- Explicit `bad₁` is not silently overridden by a `using` proof for `bad₂`, and sibling goals
-- are preserved.
set_option linter.style.multiGoal false in
example {Query State α : Type} {spec : Query → Type}
    {h₁ h₂ : (q : Query) → StateT State PMF (spec q)} {bad₁ bad₂ : State → Prop}
    (hiub₁ : OracleComp.IdenticalUntilBad h₁ h₂ bad₁)
    (_hiub₂ : OracleComp.IdenticalUntilBad h₁ h₂ bad₂)
    (prog : ProbOracleComp spec α) (s : State) (next : α × State → Game) :
    (Game.advantage
      ((ProbOracleComp.runWith h₁ prog s).bind next)
      ((ProbOracleComp.runWith h₂ prog s).bind next) : ℝ) ≤
      ((ProbOracleComp.runWith h₁ prog s).toOuterMeasure {x | bad₁ x.2}).toReal ∧ Nonempty ℕ := by
  constructor
  until_bad bad₁ using _hiub₂
  · exact hiub₁
  · exact ⟨0⟩

/--
error: until_bad: could not align an identical-until-bad hop in goal
  ↑(Game.advantage ((ProbOracleComp.runWith h₁ prog s).bind next) ((ProbOracleComp.runWith h₂ prog s).bind next)) ≤
    Pr[ProbOracleComp.runWith h₁ prog s, {x | bad x.2}]
Expected stateful `ProbOracleComp.runWith` runs or a `PMF.bind` mixture with a bad event `bad`.
-/
#guard_msgs in
example {Query State α : Type} {spec : Query → Type}
    {h₁ h₂ : (q : Query) → StateT State PMF (spec q)} {bad : State → Prop}
    (hiub : OracleComp.IdenticalUntilBad h₁ h₂ bad)
    (prog : ProbOracleComp spec α) (s : State) (next : α × State → Game) :
    (Game.advantage
      ((ProbOracleComp.runWith h₁ prog s).bind next)
      ((ProbOracleComp.runWith h₂ prog s).bind next) : ℝ) ≤
      ((ProbOracleComp.runWith h₁ prog s).toOuterMeasure {x | bad x.2}).toReal := by
  until_bad (fun _ : ℕ => True) using hiub

/--
error: until_bad: could not align an identical-until-bad hop in goal
  CloseTo (μ.bind f) (μ.bind g) B
Expected stateful `ProbOracleComp.runWith` runs or a `PMF.bind` mixture with a bad event `bad`.
-/
#guard_msgs in
example {α β : Type} (μ : PMF α) (f g : α → PMF β) (bad : Set α) (B : ℝ≥0∞)
    (hagree : ∀ a ∈ μ.support, a ∉ bad → f a = g a)
    (hB : μ.toOuterMeasure bad ≤ B) :
    CloseTo (μ.bind f) (μ.bind g) B := by
  until_bad (fun _ : ℕ => True) using [hagree, hB]

/--
error: until_bad: expected a `Game.advantage`, `(Game.advantage : ℝ)`, `Encryption.advantage`, `Experiment.advantage`, or `CloseTo` goal
  1 ≤ 2
-/
#guard_msgs in
example : (1 : ℕ) ≤ 2 := by
  until_bad

end UntilBadTests

/-! ### `ro_reprogram` argument-validation regressions -/

section ROReprogramTests

/--
error: ro_reprogram: could not match a lazy random-oracle commutation or reprogramming rule in goal
  ((answer dist 0 cache).bind fun p₁ => (answer dist 1 p₁.2).bind fun p₂ => k p₁.1 p₂.1 p₂.2) =
    (answer dist 1 cache).bind fun p₂ => (answer dist 0 p₂.2).bind fun p₁ => k p₁.1 p₂.1 p₁.2
-/
#guard_msgs in
example (cache : Cache (fun _ : Fin 3 => Bool))
    (k : Bool → Bool → Cache (fun _ : Fin 3 => Bool) → PMF Bool) :
    let dist := fun _ : Fin 3 => PMF.uniformOfFintype Bool
    ((answer dist 0 cache).bind fun p₁ =>
      (answer dist 1 p₁.2).bind fun p₂ => k p₁.1 p₂.1 p₂.2) =
    ((answer dist 1 cache).bind fun p₂ =>
      (answer dist 0 p₂.2).bind fun p₁ => k p₁.1 p₂.1 p₁.2) := by
  intro dist
  ro_reprogram (42 : ℕ)

/--
error: ro_reprogram: expected a `PMF` equality, `Game.advantage`, `(Game.advantage : ℝ)`, `Encryption.advantage`, `Experiment.advantage`, or `CloseTo` goal
  1 ≤ 2
-/
#guard_msgs in
example : (1 : ℕ) ≤ 2 := by
  ro_reprogram

end ROReprogramTests

/-! ### `hybrid_step` argument-validation regressions -/

section HybridStepTests

-- Reversed endpoints `(H q, H 0)` in `advantage_hybrid_average`.
example (H : ℕ → Game) (q c : ℕ) [NeZero c] (hle : q ≤ c) :
    Game.advantage (H q) (H 0) =
      (c : ℝ≥0) * Game.advantage
        ((PMF.uniformOfFintype (Fin c)).bind fun i =>
          if i.val < q then H i.val else PMF.pure false)
        ((PMF.uniformOfFintype (Fin c)).bind fun i =>
          if i.val < q then H (i.val + 1) else PMF.pure false) := by
  hybrid_step H, q using hle

/--
error: hybrid_step: could not infer hybrid family `H`; supply it via `hybrid_step H`
-/
#guard_msgs in
example (g₀ g₁ : Game) (B : ℝ≥0) : Game.advantage g₀ g₁ ≤ B := by
  hybrid_step

/--
error: hybrid_step: expected a `Game.advantage`, `(Game.advantage : ℝ)`, `Encryption.advantage`, `Experiment.advantage` goal
  1 ≤ 2
-/
#guard_msgs in
example : (1 : ℕ) ≤ 2 := by
  hybrid_step

end HybridStepTests

end CslibFrontierTests.Tactic.GameHopTactics
