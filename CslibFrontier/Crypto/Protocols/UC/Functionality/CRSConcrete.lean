/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Functionality.CRS
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Protocols.UC.MachineCloseness
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Sampler Total-Variation Transfer and `1`-Query Evaluation for `fcrs`

This module equips the local ideal common-reference-string functionality `fcrs`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/CRS.lean`) with original library
characterizations (no cited theorem from a paper):

1. Exact `1×` total-variation transfer when replacing the CRS sampler `sample₁` by a `CloseTo`
   sampler `sample₂` (`advantage_fcrs_le_of_closeTo`) via `Machine.closeTo_eval_run`, lifting to
   asymptotic `UC.Computational.Close` (`fcrs_close_of_closeTo`).
2. Single-query backdoor distinguishing environment `crsDistinguishEnv`
   (`crsDistinguishEnv_isQueryBounded`) and exact evaluation against `dummyAdversary` via
   `exec_dummyAdversary` (`exec_fcrs_dummy_crsDistinguishEnv`).

## Scope

Game-based concrete security is tracked in `#4088`, whereas runtime-aware concrete UC reductions
are tracked in `#11047`. This module restricts itself to sampler-closeness transfer and single-query
backdoor distinguisher evaluation for `fcrs`; concrete machine-cost and runtime certificates remain
out of scope here.

## Main definitions

* `Cslib.Crypto.Protocols.UC.crsDistinguishEnv`: `1`-query UC environment querying the `fcrs`
  backdoor and evaluating a Boolean predicate.

## Main results

* `Cslib.Crypto.Protocols.UC.advantage_fcrs_le_of_closeTo`,
  `Cslib.Crypto.Protocols.UC.fcrs_close_of_closeTo`: `1×` total-variation transfer across `fcrs`
  samplers and its lift to `UC.Computational.Close`.
* `Cslib.Crypto.Protocols.UC.crsDistinguishEnv_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.exec_fcrs_dummy_crsDistinguishEnv`: `1`-query bound and exact
  evaluation against `dummyAdversary`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto
open Cslib.Probability
open scoped NNReal ENNReal

/-! ### Exact `1×` TV transfer across CRS samplers -/

/-- Exact `1×` total-variation transfer: replacing `sample₁` by `sample₂` within `CloseTo`
distance `ε` changes the execution distinguishing advantage by at most `ε` for every adversary,
corruption set, environment, and auxiliary word. -/
theorem advantage_fcrs_le_of_closeTo {n : ℕ} {CRS AdvQ AdvR : Type}
    {sample₁ sample₂ : ℕ → ProbComp CRS} {ε : ℝ≥0}
    (A : ExecAdversary n Unit CRS Unit CRS AdvQ AdvR) (C : Finset (Fin n))
    (Z : Environment n Unit CRS AdvQ AdvR) (κ : ℕ) (z : List Bool)
    (hclose : CloseTo (sample₁ κ).eval (sample₂ κ).eval ε) :
    Game.advantage (exec (fcrs n sample₁).toProtocol A C Z κ z).eval
      (exec (fcrs n sample₂).toProtocol A C Z κ z).eval ≤ ε := by
  refine Game.closeTo_iff_advantage_le.mp <| Machine.closeTo_eval_run
    (execMachine (fcrs n sample₁).toProtocol A κ C)
    (execMachine (fcrs n sample₂).toProtocol A κ C)
    Eq (fun _ => 0) (ε : ℝ≥0∞) (Z κ z) ?_ fun q s₁ s₂ k₁ k₂ hR hk => ?_
  · intro k₁ k₂ hk
    have hinit (s : ℕ → ProbComp CRS) (k : (liftAdversary (A κ C)).State × CRS → PMF Bool) :
        (execMachine (fcrs n s).toProtocol A κ C).init.eval.bind k =
          (s κ).eval.bind fun crs => ((liftAdversary (A κ C)).init).eval.bind fun u =>
            k (u, crs) := by
      uc_norm [execMachine, Machine.comp, corruptRouter, IdealFunctionality.toProtocol, fcrs]
    rw [hinit sample₁ k₁, hinit sample₂ k₂]
    exact (hclose.bind (ν := (sample₂ κ).eval) fun crs _ =>
      CloseTo.bind_right ((liftAdversary (A κ C)).init).eval fun u _ =>
        hk (u, crs) (u, crs) rfl).mono (by simp)
  · subst hR
    exact CloseTo.bind_right _ fun ⟨r, st'⟩ _ => hk r st' st' rfl

/-- Asymptotic `UC.Computational.Close` transfer across `fcrs` samplers within negligible total
variation distance. -/
theorem fcrs_close_of_closeTo {n : ℕ} {CRS AdvQ AdvR : Type}
    {sample₁ sample₂ : ℕ → ProbComp CRS} {ε : ℕ → ℝ≥0}
    (hclose : ∀ κ, CloseTo (sample₁ κ).eval (sample₂ κ).eval (ε κ))
    (hneg : Negligible ε)
    (A : ExecAdversary n Unit CRS Unit CRS AdvQ AdvR) (C : Finset (Fin n))
    (Z : Environment n Unit CRS AdvQ AdvR) :
    Computational.Close (exec (fcrs n sample₁).toProtocol A C Z)
      (exec (fcrs n sample₂).toProtocol A C Z) :=
  fun draw _ => negligible_of_le hneg fun κ =>
    Game.advantage_bind_le_nnreal (draw κ).eval
      (fun z => (exec (fcrs n sample₁).toProtocol A C Z κ z).eval)
      (fun z => (exec (fcrs n sample₂).toProtocol A C Z κ z).eval)
      (fun z => advantage_fcrs_le_of_closeTo A C Z κ z (hclose κ))

/-! ### `1`-query backdoor distinguisher and evaluation -/

/-- `1`-query UC environment querying the `fcrs` backdoor and applying a Boolean predicate
`pred κ`. -/
@[expose] def crsDistinguishEnv {n : ℕ} {CRS : Type} (pred : ℕ → CRS → Bool) :
    Environment n Unit CRS (RoutedNetQ n Unit Unit) (RoutedNetR CRS CRS) := fun κ _ => do
  let r ← queryAdv (In := Unit) (Out := CRS) (.inr () : RoutedNetQ n Unit Unit)
  match r with
  | .inr crs => return pred κ crs
  | .inl _ => return false

/-- `crsDistinguishEnv` makes at most `1` oracle query per execution for any word `z`. -/
theorem crsDistinguishEnv_isQueryBounded {n : ℕ} {CRS : Type}
    (pred : ℕ → CRS → Bool) (κ : ℕ) (z : List Bool) :
    (crsDistinguishEnv (n := n) pred κ z).IsQueryBounded 1 :=
  (OracleComp.IsCostBounded.query (spec := probOracleSpec _) _).bind (m := 0) fun r => by
    rcases r with _ | _ <;> exact .pure _ 0

/-- Executing `crsDistinguishEnv pred` against `fcrs n sample` and `dummyAdversary` reduces
directly via `exec_dummyAdversary` to mapping `pred κ` over `(sample κ).eval`. -/
theorem exec_fcrs_dummy_crsDistinguishEnv {n : ℕ} {CRS : Type}
    (sample : ℕ → ProbComp CRS) (pred : ℕ → CRS → Bool)
    (C : Finset (Fin n)) (κ : ℕ) (z : List Bool) :
    (exec (fcrs n sample).toProtocol (dummyAdversary n _ _) C (crsDistinguishEnv pred) κ z).eval =
      (sample κ).eval.map (pred κ) := by
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  refine congrArg (PMF.bind (sample κ).eval) (funext fun crs => ?_)
  uc_norm [crsDistinguishEnv, queryAdv, corruptRouter_handle_inr_inr,
    IdealFunctionality.toProtocol, fcrs]
  uc_norm [StateT.run]

end Cslib.Crypto.Protocols.UC
