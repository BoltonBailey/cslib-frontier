/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.SFE
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Concrete SFE Privacy and Output-Distinguishing Laws for `fsfe`

This module is **original library infrastructure** (no cited theorem) in the **statistical,
unbounded-local-computation pull-port model**: `ProbOracleComp.IsQueryBounded` counts external
oracle queries only, while private coin flips and local computation are unbounded (#6043).
Moreover, `sfeNetworkGame` models only the network-and-corrupt-party port running against
`(fsfe f).toProtocol κ C` from a fixed pre-populated state `s` (not full UC `exec` with honest
party ports).

1. **Concrete SFE honest-input privacy (`Game.IndistinguishableWithin`):** lifts
   `eval_runFrom_fsfe_corrupt_eq`, `eval_runFrom_fsfe_corrupt_inputs_eq`,
   `eval_runFrom_fsfe_corrupt_preAllSubmitted_eq`, and `eval_runFrom_fsfe_corrupt_preDeliver_eq`
   to `0`-error concrete games over arbitrary resource predicates `Within`.
2. **Concrete `2`-query output-distinguishing separation (`= 1` advantage):** defines
   `sfeOutputDistNetProg` and proves its `2`-query bound (`sfeOutputDistNetProg_isQueryBounded`)
   and exact advantage `1` (`advantage_sfeNetworkGame_outputDist`) whenever two full input vectors
   induce distinct corrupted-party outputs (`f x₁ iC ≠ f x₂ iC` for `iC ∈ C` before abort);
   callers refute `Game.IndistinguishableWithin` via `Game.IndistinguishableWithin.not_of_lt` at
   any query budget `q ≥ 2` on the executed call `P κ (z κ)` (coinciding with `Game.WithinQueries`
   when `z κ = []`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.sfeNetworkGame`,
  `Cslib.Crypto.Protocols.UC.WithinPreDeliver`,
  `Cslib.Crypto.Protocols.UC.sfeOutputDistNetProg`: concrete SFE network-port privacy game,
  pre-delivery resource modifier, and `2`-query output distinguisher.

## Main results

* `Cslib.Crypto.Protocols.UC.fsfe_corrupt_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.fsfe_corrupt_inputs_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.fsfe_preAllSubmitted_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.fsfe_preDeliver_indistinguishableWithin`: `0`-error concrete SFE
  honest-input privacy bounds.
* `Cslib.Crypto.Protocols.UC.sfeOutputDistNetProg_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.advantage_sfeNetworkGame_outputDist`: `2`-query budget certificate
  and exact advantage `1` separation when corrupted outputs differ (composed by callers with
  `Game.IndistinguishableWithin.not_of_lt`).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto
open scoped NNReal

/-! ### Concrete SFE honest-input privacy (`Game.IndistinguishableWithin`) -/

/-- Network-and-corrupt-party concrete game executing `prog κ (z κ)` against `corruptRouter C` and
`(fsfe f).toProtocol κ C` starting from SFE state `s`. -/
@[expose] noncomputable def sfeNetworkGame {n : ℕ} {In Out : Type}
    (C : Finset (Fin n)) (f : (Fin n → In) → (Fin n → Out))
    (s : SFEState n In) (z : ℕ → List Bool)
    (prog : ℕ → List Bool → ProbOracleComp
      (netSpec (RoutedNetQ n (SFEInput In) (SFEBackdoor n))
        (RoutedNetR (SFEOutput Out) (SFEBackdoorReply n))) Bool)
    (κ : ℕ) : Game :=
  (Prod.fst <$> Machine.closeProgram
    ((corruptRouter C ((fsfe f).toProtocol κ C)).runFrom (liftNet (prog κ (z κ))) s)).eval

/-- Auxiliary resource-predicate modifier restricting `Within` to programs that never invoke
`.deliver i` for a corrupted party `i ∈ C` on the executed input `(κ, z κ)`. -/
@[expose] def WithinPreDeliver {n : ℕ} {In Out : Type} {Resource : Type*}
    (C : Finset (Fin n)) (z : ℕ → List Bool)
    (Within : ℕ → Resource →
      (ℕ → List Bool → ProbOracleComp
        (netSpec (RoutedNetQ n (SFEInput In) (SFEBackdoor n))
          (RoutedNetR (SFEOutput Out) (SFEBackdoorReply n))) Bool) → Prop)
    (κ : ℕ) (r : Resource)
    (prog : ℕ → List Bool → ProbOracleComp
      (netSpec (RoutedNetQ n (SFEInput In) (SFEBackdoor n))
        (RoutedNetR (SFEOutput Out) (SFEBackdoorReply n))) Bool) : Prop :=
  Within κ r prog ∧
    ProbOracleComp.QueriesSatisfy
      (fun q => match q with | .inr (.deliver i) => i ∉ C | _ => True)
      (prog κ (z κ))

/-- **Concrete honest-input privacy (post-output):** any `SFECorruptEquiv C f s₁ s₂` yields
`0`-error `Game.IndistinguishableWithin` over every resource predicate `Within`. -/
theorem fsfe_corrupt_indistinguishableWithin {n : ℕ} {In Out : Type}
    (C : Finset (Fin n)) (f : (Fin n → In) → (Fin n → Out))
    {s₁ s₂ : SFEState n In} (h : SFECorruptEquiv C f s₁ s₂) (z : ℕ → List Bool)
    {Resource : Type*}
    (Within : ℕ → Resource →
      (ℕ → List Bool → ProbOracleComp
        (netSpec (RoutedNetQ n (SFEInput In) (SFEBackdoor n))
          (RoutedNetR (SFEOutput Out) (SFEBackdoorReply n))) Bool) → Prop) :
    Game.IndistinguishableWithin
      (sfeNetworkGame C f s₁ z) (sfeNetworkGame C f s₂ z) Within (fun _ _ => 0) := by
  intro κ r P _
  dsimp only [sfeNetworkGame]
  rw [eval_runFrom_fsfe_corrupt_eq C f κ h (P κ (z κ)), Game.advantage_self]

/-- **Concrete honest-input privacy (full-input form):** two full input vectors `x₁, x₂` whose
`f`-outputs agree on `C` achieve `0`-error `Game.IndistinguishableWithin` over every `Within`
without requiring `x₁` and `x₂` themselves to agree on `C` (since every party slot is already
populated so `.input` activations are no-ops, status exposes only flags, and polls reveal only
`f`-outputs on `C`). -/
theorem fsfe_corrupt_inputs_indistinguishableWithin {n : ℕ} {In Out : Type}
    (C : Finset (Fin n)) (f : (Fin n → In) → (Fin n → Out))
    {x₁ x₂ : Fin n → In} (hfC : ∀ i ∈ C, f x₁ i = f x₂ i)
    (delivered : Fin n → Bool) (aborted : Bool) (z : ℕ → List Bool) {Resource : Type*}
    (Within : ℕ → Resource →
      (ℕ → List Bool → ProbOracleComp
        (netSpec (RoutedNetQ n (SFEInput In) (SFEBackdoor n))
          (RoutedNetR (SFEOutput Out) (SFEBackdoorReply n))) Bool) → Prop) :
    Game.IndistinguishableWithin
      (sfeNetworkGame C f { inputs := fun i => some (x₁ i), delivered, aborted } z)
      (sfeNetworkGame C f { inputs := fun i => some (x₂ i), delivered, aborted } z)
      Within (fun _ _ => 0) := by
  intro κ r P _
  dsimp only [sfeNetworkGame]
  rw [eval_runFrom_fsfe_corrupt_inputs_eq C f κ hfC delivered aborted (P κ (z κ)),
    Game.advantage_self]

/-- **Concrete honest-input privacy (pre-all-submitted):** before all honest inputs arrive
(`∃ j ∉ C, s₁.inputs j = none`), `SFEPreOutputEquiv C s₁ s₂` yields `0`-error
`Game.IndistinguishableWithin` over every `Within`. -/
theorem fsfe_preAllSubmitted_indistinguishableWithin {n : ℕ} {In Out : Type}
    (C : Finset (Fin n)) (f : (Fin n → In) → (Fin n → Out))
    {s₁ s₂ : SFEState n In} (h : SFEPreOutputEquiv C s₁ s₂)
    (hhonest : ∃ j ∉ C, s₁.inputs j = none) (z : ℕ → List Bool) {Resource : Type*}
    (Within : ℕ → Resource →
      (ℕ → List Bool → ProbOracleComp
        (netSpec (RoutedNetQ n (SFEInput In) (SFEBackdoor n))
          (RoutedNetR (SFEOutput Out) (SFEBackdoorReply n))) Bool) → Prop) :
    Game.IndistinguishableWithin
      (sfeNetworkGame C f s₁ z) (sfeNetworkGame C f s₂ z) Within (fun _ _ => 0) := by
  intro κ r P _
  dsimp only [sfeNetworkGame]
  rw [eval_runFrom_fsfe_corrupt_preAllSubmitted_eq C f κ h hhonest (P κ (z κ)), Game.advantage_self]

/-- **Concrete honest-input privacy (pre-output, post-submission):** under `WithinPreDeliver`,
`SFEPreOutputEquiv C s₁ s₂` yields `0`-error `Game.IndistinguishableWithin`. -/
theorem fsfe_preDeliver_indistinguishableWithin {n : ℕ} {In Out : Type}
    (C : Finset (Fin n)) (f : (Fin n → In) → (Fin n → Out))
    {s₁ s₂ : SFEState n In} (h : SFEPreOutputEquiv C s₁ s₂) (z : ℕ → List Bool) {Resource : Type*}
    (Within : ℕ → Resource →
      (ℕ → List Bool → ProbOracleComp
        (netSpec (RoutedNetQ n (SFEInput In) (SFEBackdoor n))
          (RoutedNetR (SFEOutput Out) (SFEBackdoorReply n))) Bool) → Prop) :
    Game.IndistinguishableWithin
      (sfeNetworkGame C f s₁ z) (sfeNetworkGame C f s₂ z)
      (WithinPreDeliver C z Within) (fun _ _ => 0) := by
  intro κ r P hP
  dsimp only [sfeNetworkGame]
  rw [eval_runFrom_fsfe_corrupt_preDeliver_eq C f κ h (P κ (z κ)) hP.2, Game.advantage_self]

/-- Explicit `2`-query network-port distinguisher targeting corrupted party `iC`: delivers output to
`iC`, queries `(iC, .query)`, and tests equality with `expectedOut`. -/
@[expose] def sfeOutputDistNetProg {n : ℕ} {In Out : Type} [DecidableEq Out]
    (iC : Fin n) (expectedOut : Out) :
    ℕ → List Bool → ProbOracleComp
      (netSpec (RoutedNetQ n (SFEInput In) (SFEBackdoor n))
        (RoutedNetR (SFEOutput Out) (SFEBackdoorReply n))) Bool := fun _ _ => do
  let _ ← queryNet (.inr (.deliver iC))
  let r ← queryNet (.inl (iC, .query))
  return match r with
    | .inl (some (.output y)) => decide (y = expectedOut)
    | _ => false

/-- `sfeOutputDistNetProg` makes at most `2` oracle queries. -/
theorem sfeOutputDistNetProg_isQueryBounded {n : ℕ} {In Out : Type} [DecidableEq Out]
    (iC : Fin n) (expectedOut : Out) (κ : ℕ) (aux : List Bool) :
    (sfeOutputDistNetProg (n := n) (In := In) iC expectedOut κ aux).IsQueryBounded 2 := by
  dsimp only [sfeOutputDistNetProg, queryNet]
  exact ((OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by simp)

private theorem sfeNetworkGame_outputDist_eval {n : ℕ} {In Out : Type} [DecidableEq Out]
    {C : Finset (Fin n)} {f : (Fin n → In) → (Fin n → Out)} {iC : Fin n} (hiC : iC ∈ C)
    (expectedOut : Out) (x : Fin n → In) (delivered : Fin n → Bool) (z : ℕ → List Bool) (κ : ℕ) :
    sfeNetworkGame C f
        { inputs := fun i => some (x i), delivered := delivered, aborted := false } z
        (sfeOutputDistNetProg iC expectedOut) κ =
      PMF.pure (decide (f x iC = expectedOut)) := by
  set s0 : SFEState n In := { inputs := fun i => some (x i), delivered := delivered }
  let s1 : SFEState n In := { s0 with delivered := Function.update delivered iC true }
  have h1 :
      ((corruptRouter C ((fsfe f).toProtocol κ C)).handle (.inr (.inr (.deliver iC)))).run s0 =
        pure (.inr .ack, s1) := by
    rw [corruptRouter_fsfe_handle_inr_run]
    simp only [SFEState.backdoor, SFEState.allSubmitted, s0, s1, Option.isSome_some, implies_true,
      Bool.not_false, decide_true, Bool.and_self, ↓reduceIte]
    rfl
  have h2 : ((corruptRouter C ((fsfe f).toProtocol κ C)).handle (.inr (.inl (iC, .query)))).run s1 =
      pure (.inl (some (.output (f x iC))), s1) := by
    rw [corruptRouter_fsfe_handle_inl_run f κ hiC]
    simp only [SFEState.input, SFEState.partyOutput, SFEState.eval?, s0, s1, Function.update_self,
      Option.isSome_some, implies_true, ↓reduceIte, ↓reduceDIte, Option.get_some, Option.map_some]
    rfl
  dsimp only [sfeNetworkGame, sfeOutputDistNetProg, liftNet, queryNet]
  uc_norm
  rw [h1]
  uc_norm
  rw [h2]
  uc_norm

/-- When `f x₁ iC ≠ f x₂ iC` for some corrupted `iC ∈ C` (before abort), `sfeOutputDistNetProg`
achieves distinguishing advantage `1` on `sfeNetworkGame`. -/
theorem advantage_sfeNetworkGame_outputDist {n : ℕ} {In Out : Type} [DecidableEq Out]
    {C : Finset (Fin n)} {f : (Fin n → In) → (Fin n → Out)} {iC : Fin n} (hiC : iC ∈ C)
    {x₁ x₂ : Fin n → In} (hne : f x₁ iC ≠ f x₂ iC) (delivered : Fin n → Bool) (z : ℕ → List Bool)
    (κ : ℕ) :
    Game.advantage
      (sfeNetworkGame C f { inputs := fun i => some (x₁ i), delivered, aborted := false } z
        (sfeOutputDistNetProg iC (f x₁ iC)) κ)
      (sfeNetworkGame C f { inputs := fun i => some (x₂ i), delivered, aborted := false } z
        (sfeOutputDistNetProg iC (f x₁ iC)) κ) = 1 := by
  rw [sfeNetworkGame_outputDist_eval hiC, sfeNetworkGame_outputDist_eval hiC]
  simp [Game.advantage, Game.succProbability, hne.symm]

end Cslib.Crypto.Protocols.UC
