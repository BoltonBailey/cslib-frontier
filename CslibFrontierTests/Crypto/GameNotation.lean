/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Game.Notation
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.ObservableRO
import CslibFrontier.Languages.Probabilistic.Notation -- shake: keep
import CslibFrontier.Tactic.GameHop

/-!
# Tests for `Adv[G₀, G₁]` notation and concrete `ObservableRO` witness

Checks syntactic elaboration (`#guard_expr`), delaboration (`#guard_msgs`), out-of-scope printing,
real coercion, and `game_trans` compatibility for `Adv[G₀, G₁]`, together with a concrete
non-vacuous execution witness for `ObservableRO.obsResource` exercising `.hash` and `.observe`
access control.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.GameNotation

/-! ### Out-of-scope printing -/

section OutOfScope

open scoped NNReal

-- Without opening `Cslib.Crypto`, `Game.advantage` prints without `Adv[...]`.
/-- info: fun prog₀ prog₁ => Cslib.Crypto.Game.advantage prog₀.eval prog₁.eval : Cslib.ProbComp Bool → Cslib.ProbComp Bool → ℝ≥0 -/
#guard_msgs in
#check fun (prog₀ prog₁ : Cslib.ProbComp Bool) =>
  Cslib.Crypto.Game.advantage (Cslib.ProbComp.eval prog₀) (Cslib.ProbComp.eval prog₁)

end OutOfScope

/-! ### `Adv[G₀, G₁]` elaboration, delaboration, coercion, and `game_trans` -/

section AdvNotation

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

variable (prog₀ prog₁ prog₂ : ProbComp Bool) (dist₀ dist₁ : Game)

section Elaboration

-- `#guard_expr` checks syntactic equality of elaborated terms and is silent when it succeeds,
-- which the `#`-command linter would otherwise report.
set_option linter.hashCommand false

#guard_expr Adv[prog₀, prog₁] =ₛ Game.advantage (ProbComp.eval prog₀) (ProbComp.eval prog₁)
#guard_expr Adv[dist₀, dist₁] =ₛ Game.advantage dist₀ dist₁
#guard_expr Adv[prog₀, dist₁] =ₛ Game.advantage (ProbComp.eval prog₀) dist₁
#guard_expr Adv[dist₀, prog₁] =ₛ Game.advantage dist₀ (ProbComp.eval prog₁)

-- Mixed polymorphic `pure` vs. explicit `PMF.pure` elaborates each side independently and
-- round-trips syntactically under `delabGameAdvantage`.
#guard_expr Adv[pure true, PMF.pure false] =ₛ
  Game.advantage (ProbComp.eval (pure true)) (PMF.pure false)
#guard_expr Adv[PMF.pure false, pure true] =ₛ
  Game.advantage (PMF.pure false) (ProbComp.eval (pure true))

-- A `do` block elaborates as `ProbComp Bool`, matching `Pr[e]`.
#guard_expr Adv[do let b ← $ᵗ Bool; return !b, pure false] =ₛ
  Game.advantage (ProbComp.eval (do let b ← $ᵗ Bool; return !b)) (ProbComp.eval (pure false))

end Elaboration

/-- info: Adv[prog₀, prog₁] : ℝ≥0 -/
#guard_msgs in
#check Game.advantage (ProbComp.eval prog₀) (ProbComp.eval prog₁)

/-- info: Adv[dist₀, dist₁] : ℝ≥0 -/
#guard_msgs in
#check Game.advantage dist₀ dist₁

/-- info: Adv[pure true, PMF.pure false] : ℝ≥0 -/
#guard_msgs in
#check Game.advantage (ProbComp.eval (pure true)) (PMF.pure false)

/-- info: Adv[PMF.pure false, pure true] : ℝ≥0 -/
#guard_msgs in
#check Game.advantage (PMF.pure false) (ProbComp.eval (pure true))

-- Coercion to `ℝ` works both explicitly and via expected type.
example : (Adv[prog₀, prog₁] : ℝ) = |Pr[prog₀] - Pr[prog₁]| :=
  Game.coe_advantage _ _

noncomputable example : ℝ := Adv[prog₀, prog₁]

-- Direct `game_trans` integration on `Adv[...]`.
example {ε₁ ε₂ : ℝ} (h₁ : (Adv[prog₀, prog₁] : ℝ) ≤ ε₁) (h₂ : (Adv[prog₁, prog₂] : ℝ) ≤ ε₂) :
    (Adv[prog₀, prog₂] : ℝ) ≤ ε₁ + ε₂ := by
  game_trans [ProbComp.eval prog₁] using [h₁, h₂]

end AdvNotation

/-! ### Concrete non-vacuous execution witness for `ObservableRO.obsResource` -/

section ObservableROWitness

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.GlobalPort
open Cslib.Crypto.Protocols.UC.ObservableRO Cslib.Probability

private abbrev WitnessSpec :=
  Stamped (ProgrammableRO.Position Unit 1) (ObsReply Unit (fun _ : Bool => Bool))

/-- Concrete 4-call trace: `.adversary` hashes `((), true)`, then the session functionality
`.component ⟨(), none⟩`, `.adversary`, and party `.component ⟨(), some 0⟩` each call `.observe`. -/
private def obsWitnessProg :
    ProbOracleComp WitnessSpec
      (Bool × Option (List (Sigma (fun _ : Bool => Bool))) ×
        Option (List (Sigma (fun _ : Bool => Bool))) ×
        Option (List (Sigma (fun _ : Bool => Bool)))) := do
  let v ← ProbOracleComp.query (spec := WitnessSpec) (.adversary, .hash () true)
  let funcObs ← ProbOracleComp.query (spec := WitnessSpec) (.component ⟨(), none⟩, .observe)
  let advObs ← ProbOracleComp.query (spec := WitnessSpec) (.adversary, .observe)
  let partyObs ← ProbOracleComp.query (spec := WitnessSpec) (.component ⟨(), some 0⟩, .observe)
  pure (v, funcObs, advObs, partyObs)

/-- Although `obsWitnessProg` makes 4 oracle queries, its `obsROHashCost` is `1` (3 `.observe`
calls cost `0`). -/
private theorem obsWitnessProg_hashCost :
    OracleComp.IsCostBounded
      (Sum.elim (fun _ => 1) (obsROHashCost (n := 1) (Sid := Unit) (X := Bool)))
      obsWitnessProg 1 := by
  let cost := Sum.elim (fun _ : ℕ => 1) (obsROHashCost (n := 1) (Sid := Unit) (X := Bool))
  change OracleComp.IsCostBounded cost obsWitnessProg 1
  unfold obsWitnessProg
  have h : OracleComp.IsCostBounded cost
      (do
        let v ← ProbOracleComp.query (spec := WitnessSpec) (.adversary, .hash () true)
        let funcObs ← ProbOracleComp.query (spec := WitnessSpec) (.component ⟨(), none⟩, .observe)
        let advObs ← ProbOracleComp.query (spec := WitnessSpec) (.adversary, .observe)
        let partyObs ←
          ProbOracleComp.query (spec := WitnessSpec) (.component ⟨(), some 0⟩, .observe)
        pure (v, funcObs, advObs, partyObs))
      (cost (Sum.inr (.adversary, .hash () true)) +
        (cost (Sum.inr (.component ⟨(), none⟩, .observe)) +
          (cost (Sum.inr (.adversary, .observe)) +
            (cost (Sum.inr (.component ⟨(), some 0⟩, .observe)) + 0)))) :=
    (OracleComp.IsCostBounded.query (cost := cost) _).bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := cost) _).bind fun _ =>
        (OracleComp.IsCostBounded.query (cost := cost) _).bind fun _ =>
          (OracleComp.IsCostBounded.query (cost := cost) _).bind fun _ =>
            OracleComp.IsCostBounded.pure _ 0
  exact h

/-- Concrete non-vacuous execution of `obsResource` under `nonFuncLog`: the `.adversary` hash of
`((), true)` is sampled uniformly from `Bool` and logged, so `.component ⟨(), none⟩` observes the
non-empty singleton `some [⟨true, v⟩]` while `.adversary` and `.component ⟨(), some 0⟩` both
observe `none`. -/
example :
    ((obsResource 1 Unit (fun _ : Bool => Bool) nonFuncLog 0).run obsWitnessProg).eval =
      ProbComp.eval (do let v ← $ᵗ Bool; pure (v, some [⟨true, v⟩], none, none)) := by
  let k : (q : Caller (ProgrammableRO.Position Unit 1) × ObsRequest Unit Bool) →
      ObsState Unit (fun _ : Bool => Bool) →
        PMF (WitnessSpec q × ObsState Unit (fun _ : Bool => Bool)) :=
    fun q t => match q with
      | (c, .hash sid x) => (obsQuery nonFuncLog c sid x t).eval
      | (c, .observe) => PMF.pure (obsObserve c t, t)
  have hker :
      (fun q (t : ObsState Unit (fun _ : Bool => Bool)) =>
        Machine.closeEval
          (((obsResource 1 Unit (fun _ : Bool => Bool) nonFuncLog 0).handle q).run t)) = k := by
    funext q t
    rcases q with ⟨c, ⟨sid, x⟩ | _⟩
    · exact Machine.closeEval_sample _
    · exact Machine.closeEval_pure _
  have hrun := Machine.closeEval_runFrom
    (obsResource 1 Unit (fun _ : Bool => Bool) nonFuncLog 0) obsWitnessProg ObsState.empty
  refine (obsResource_eval_run nonFuncLog 0 obsWitnessProg).trans <|
    (congrArg (PMF.map Prod.fst) hrun).trans <|
    (congrArg (fun h => (ProbOracleComp.runWith h obsWitnessProg ObsState.empty).map Prod.fst)
      hker).trans ?_
  simp only [obsWitnessProg, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, k, obsQuery_miss nonFuncLog .adversary () true ObsState.empty rfl,
    nonFuncLog_adversary, ↓reduceIte, obsObserve_component_none, obsObserve_adversary,
    obsObserve_component_some, ObsState.empty_obsLog, ProbComp.eval_map, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.map, Function.comp_def, PMF.pure_bind]
  dsimp only [WitnessSpec, Stamped, ObsReply]
  rw [PMF.bind_bind, PMF.bind_bind]
  simp only [PMF.pure_bind, Function.update_self]

/-- Concrete call-budget certificate on `obsWitnessProg`: 4 oracle calls reduce to `1` coin call. -/
example :
    OracleComp.IsQueryBounded
      ((obsResource 1 Unit (fun _ : Bool => Bool) nonFuncLog 0).run obsWitnessProg) 1 :=
  obsResource_run_isQueryBounded_of_hashCost nonFuncLog 0 obsWitnessProg obsWitnessProg_hashCost

end ObservableROWitness

end CslibFrontierTests.Crypto.GameNotation
