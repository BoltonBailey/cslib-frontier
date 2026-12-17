/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup
import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Concrete-security (`Game.IndistinguishableWithin`) global-setup UC transfers

This module equips global-setup UC (`CslibFrontier.Crypto.Protocols.UC.GlobalSetup`) with direct
`Game.IndistinguishableWithin` transfers over explicit non-polynomial query schedules (`ℕ → ℕ`,
without requiring `Polynomial` bounds) and explicit distinguishing error surfaces (`ℕ → ℕ → ℝ≥0`).

## Model and scope

All theorems are original library infrastructure in the **statistical, call-bounded port model**
(#6043, #11047):
* Participants have unbounded local computation; computational polynomial-time execution and runtime
  UC bounds remain open in #11047.
* Corruptions are static (`C : Finset (Fin n)`), protocols have a fixed party count `n` and fixed
  single-session structure sharing one global setup `G : GlobalSetup GSpec`, and communication is
  pull-only.
* `gWithinCalls` (`OracleComp.IsQueryBounded`) and `Machine.IsBounded` charge `1` per **external
  oracle query and private random sample** (unlike `ProbOracleComp.IsQueryBounded`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.GlobalTest`: concrete GUC distinguisher bundle `(corrupted, env, aux)`.
* `Cslib.Crypto.Protocols.UC.gWithinCalls`: concrete total-call budget predicate on `GlobalTest`.
* `Cslib.Crypto.Protocols.UC.gGame`, `Cslib.Crypto.Protocols.UC.gDummyGame`: `Game` adapters for
  global-setup UC execution.
* `Cslib.Crypto.Protocols.UC.gCompSimBound`: explicit black-box simulator call overhead
  `qA * (qD + 2) + (qD + 1)` matching `gCompSim_polyBounded`.

## Main results

* `Cslib.Crypto.Protocols.UC.gCompSim_indistinguishableWithin`: concrete black-box dummy-to-general
  compiler under `gWithinCalls` using `ucAbsorbBound`.
* `Cslib.Crypto.Protocols.UC.gCompose_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.gCompose_indistinguishableWithin`: single-session shared-setup EUC
  composition over arbitrary `ℕ → ℕ` budgets.
* `Cslib.Crypto.Protocols.UC.gEmulatesDummyWithin_to_game`,
  `Cslib.Crypto.Protocols.UC.gEmulatesDummyWithin_of_game`,
  `Cslib.Crypto.Protocols.UC.gEmulatesDummy_of_game`,
  `Cslib.Crypto.Protocols.UC.gEmulatesWithin_to_game`,
  `Cslib.Crypto.Protocols.UC.gEmulatesWithin_of_game`,
  `Cslib.Crypto.Protocols.UC.gEmulates_of_game`: bridges with `GEmulatesDummyWithin`,
  `GEmulatesWithin`, `GEmulatesDummy`, and `GEmulates`.
* `Cslib.Crypto.Protocols.UC.globalExec_isQueryBounded_of_run`: tight factor-`1` `GlobalExec`
  call-budget lift for any global setup whose `run` preserves `OracleComp.IsQueryBounded`.
* `Cslib.Crypto.Protocols.UC.gAdvantage_within_one_eq_zero_of_handle_fst`: `1`-query minimality
  helper for two pure-init global protocols whose initial party and network marginals agree.
* `Cslib.Crypto.Protocols.UC.not_gIndistinguishableWithin_coinSetup`: concrete `1 / 2`
  global-setup non-programmability separation against `coinSetup`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto
open scoped NNReal

variable {ιG : Type} {GSpec : ιG → Type}
variable {n : ℕ} {In Out NetQ NetR NetQ₁ NetR₁ NetQ₂ NetR₂ : Type}
variable {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ BackQ BackR AdvQ AdvR : Type}

/-! ### Concrete GUC game adapters and resource helpers -/

/-- A concrete global-setup UC distinguisher bundle fixing the static corruption set `C`,
global-setup environment `env`, and auxiliary input `aux`. -/
structure GlobalTest (n : ℕ) (In Out AdvQ AdvR : Type) {ιG : Type} (GSpec : ιG → Type) :
    Type 1 where
  /-- Static corruption set `C`. -/
  corrupted : Finset (Fin n)
  /-- Interactive environment querying `(execSpec, GSpec)`. -/
  env : GlobalEnvironment n In Out AdvQ AdvR GSpec
  /-- Auxiliary input string passed to `env`. -/
  aux : List Bool

/-- Concrete total-call budget predicate on `GlobalTest`: at security parameter `κ`,
`test.env κ test.aux` satisfies `OracleComp.IsQueryBounded · qZ`, which counts **external oracle
queries and private random samples** (contrast `ProbOracleComp.IsQueryBounded`). -/
@[expose] def gWithinCalls (κ qZ : ℕ) (test : GlobalTest n In Out AdvQ AdvR GSpec) : Prop :=
  OracleComp.IsQueryBounded (test.env κ test.aux) qZ

/-- `Game` view of a global-setup UC execution `GlobalExec G π A`. -/
@[expose] noncomputable def gGame (G : GlobalSetup GSpec)
    (π : GlobalProtocol n In Out NetQ NetR GSpec)
    (A : GlobalExecAdversary n In Out NetQ NetR AdvQ AdvR GSpec)
    (test : GlobalTest n In Out AdvQ AdvR GSpec) (κ : ℕ) : Game :=
  (GlobalExec G π A test.corrupted test.env κ test.aux).eval

/-- `Game` view of a global-setup UC execution against `gDummyAdversary`. -/
@[expose] noncomputable def gDummyGame (G : GlobalSetup GSpec)
    (π : GlobalProtocol n In Out NetQ NetR GSpec) :
    GlobalTest n In Out (RoutedNetQ n In NetQ) (RoutedNetR Out NetR) GSpec → ℕ → Game :=
  gGame G π (gDummyAdversary n _ _ GSpec)

-- Convert the game bound before specializing the setup, so the kernel need not reduce
-- a concrete interactive execution to compare its advantage with the game adapter.
private theorem gAdvantage_le_of_game {G : GlobalSetup GSpec}
    {π : GlobalProtocol n In Out NetQ₁ NetR₁ GSpec}
    {φ : GlobalProtocol n In Out NetQ₂ NetR₂ GSpec}
    {A : GlobalExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR GSpec}
    {S : GlobalExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR GSpec}
    {ε : ℕ → ℕ → ℝ≥0}
    (h : Game.IndistinguishableWithin (gGame G π A) (gGame G φ S) gWithinCalls ε)
    {κ q : ℕ} {C : Finset (Fin n)} {Z : GlobalEnvironment n In Out AdvQ AdvR GSpec}
    {z : List Bool} (hZ : OracleComp.IsQueryBounded (Z κ z) q) :
    gAdvantage G π φ A S C Z κ z ≤ ε κ q :=
  h κ q ⟨C, Z, z⟩ hZ

/-- Explicit black-box simulator call overhead `qA * (qD + 2) + (qD + 1)` matching
`gCompSim_polyBounded`. -/
@[expose] def gCompSimBound (qD qA : ℕ) : ℕ :=
  qA * (qD + 2) + (qD + 1)

private def gAbsorbTest (A : GlobalExecAdversary n In Out NetQ NetR AdvQ AdvR GSpec)
    (test : GlobalTest n In Out AdvQ AdvR GSpec) :
    GlobalTest n In Out (RoutedNetQ n In NetQ) (RoutedNetR Out NetR) GSpec :=
  ⟨test.corrupted, gAbsorbAdversary test.corrupted A test.env, test.aux⟩

private def gAbsorbHybridTest
    (ρ : GlobalHybridProtocol n In Out NetQ NetR SubIn SubOut GSpec)
    (test : GlobalTest n In Out
      (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)) GSpec) :
    GlobalTest n SubIn SubOut (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁) GSpec :=
  ⟨test.corrupted, gAbsorbHybrid test.corrupted ρ test.env, test.aux⟩

/-! ### Direct concrete `Game.IndistinguishableWithin` GUC transfers and composition -/

/-- Concrete black-box dummy-to-general GUC compiler: in the statistical, call-bounded shared-`G`
port model (#6043, #11047), any concrete dummy-adversary simulator `S_D` of call budget `qD κ`
compiles via `gCompSim S_D A` to a simulator of call budget `gCompSimBound (qD κ) (qA κ)` for any
adversary `A` of call budget `qA κ`, with absorbed call budget `ucAbsorbBound qZ (qA κ)`. -/
theorem gCompSim_indistinguishableWithin {G : GlobalSetup GSpec}
    {π : GlobalProtocol n In Out NetQ₁ NetR₁ GSpec}
    {φ : GlobalProtocol n In Out NetQ₂ NetR₂ GSpec}
    {S_D : GlobalAdversary n (RoutedNetQ n In NetQ₁) (RoutedNetR Out NetR₁)
      (RoutedNetQ n In NetQ₂) (RoutedNetR Out NetR₂) GSpec}
    {qD qA : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hSD : ∀ κ C, (S_D κ C).IsBounded (qD κ))
    (hReal : Game.IndistinguishableWithin (gDummyGame G π) (gGame G φ S_D) gWithinCalls ε)
    (A : GlobalExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR GSpec)
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    (∀ κ C, ((gCompSim S_D A) κ C).IsBounded (gCompSimBound (qD κ) (qA κ))) ∧
      Game.IndistinguishableWithin (gGame G π A) (gGame G φ (gCompSim S_D A))
        gWithinCalls (fun κ qZ => ε κ (ucAbsorbBound qZ (qA κ))) :=
  ⟨fun κ => gCompSim_isBounded_at (hSD κ) (hA κ), fun κ qZ test hZ =>
    (le_of_eq (gAdvantage_gCompSim G π φ S_D A test.corrupted test.env κ test.aux)).trans
      (hReal κ (ucAbsorbBound qZ (qA κ)) (gAbsorbTest A test)
        (gAbsorbAdversary_isBounded_at test.corrupted (hA κ test.corrupted) hZ))⟩

/-- Concrete single-session shared-setup EUC composition for dummy-adversary realizations: in the
statistical, call-bounded shared-`G` port model (#6043, #11047), replacing subroutine `π` by `φ`
inside a concrete hybrid protocol `ρ` (per-activation call budget `qρ κ`) yields `gHybridSim S_D` of
budget `qD κ + 1` and absorbed error `fun κ qZ => ε κ (ucAbsorbBound qZ (qρ κ))`. -/
theorem gCompose_dummy_indistinguishableWithin {G : GlobalSetup GSpec}
    {ρ : GlobalHybridProtocol n In Out NetQ NetR SubIn SubOut GSpec}
    {π : GlobalProtocol n SubIn SubOut NQ₁ NR₁ GSpec}
    {φ : GlobalProtocol n SubIn SubOut NQ₂ NR₂ GSpec}
    {S_D : GlobalAdversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) GSpec}
    {qρ qD : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hSD : ∀ κ C, (S_D κ C).IsBounded (qD κ))
    (hReal : Game.IndistinguishableWithin (gDummyGame G π) (gGame G φ S_D) gWithinCalls ε) :
    (∀ κ C, ((gHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        S_D) κ C).IsBounded (qD κ + 1)) ∧
      Game.IndistinguishableWithin (gDummyGame G (gCompose ρ π))
        (gGame G (gCompose ρ φ)
          (gHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S_D))
        gWithinCalls (fun κ qZ => ε κ (ucAbsorbBound qZ (qρ κ))) :=
  ⟨fun κ => gHybridSim_isBounded_at (hSD κ), fun κ qZ test hZ =>
    (le_of_eq (gAdvantage_gCompose G ρ π φ S_D test.corrupted test.env κ test.aux)).trans
      (hReal κ (ucAbsorbBound qZ (qρ κ)) (gAbsorbHybridTest ρ test)
        (gAbsorbHybrid_isBounded_at test.corrupted (hρ κ test.corrupted) hZ))⟩

/-- Concrete single-session shared-setup EUC composition for arbitrary concrete adversaries `A` of
call budget `qA : ℕ → ℕ` and arbitrary dummy simulator budget `qD : ℕ → ℕ`: in the statistical,
call-bounded shared-`G` port model (#6043, #11047), `gCompSim (gHybridSim S_D) A` has budget
`gCompSimBound (qD κ + 1) (qA κ)` and error
`fun κ qZ => ε κ (ucAbsorbBound (ucAbsorbBound qZ (qA κ)) (qρ κ))`. -/
theorem gCompose_indistinguishableWithin {G : GlobalSetup GSpec}
    {ρ : GlobalHybridProtocol n In Out NetQ NetR SubIn SubOut GSpec}
    {π : GlobalProtocol n SubIn SubOut NQ₁ NR₁ GSpec}
    {φ : GlobalProtocol n SubIn SubOut NQ₂ NR₂ GSpec}
    {S_D : GlobalAdversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) GSpec}
    {qρ qD qA : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hSD : ∀ κ C, (S_D κ C).IsBounded (qD κ))
    (hReal : Game.IndistinguishableWithin (gDummyGame G π) (gGame G φ S_D) gWithinCalls ε)
    (A : GlobalExecAdversary n In Out
      (NetQ ⊕ RoutedNetQ n SubIn NQ₁) (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR GSpec)
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    let S_out := gCompSim (gHybridSim S_D) A
    (∀ κ C, (S_out κ C).IsBounded (gCompSimBound (qD κ + 1) (qA κ))) ∧
      Game.IndistinguishableWithin (gGame G (gCompose ρ π) A) (gGame G (gCompose ρ φ) S_out)
        gWithinCalls (fun κ qZ => ε κ (ucAbsorbBound (ucAbsorbBound qZ (qA κ)) (qρ κ))) :=
  have ⟨hHD, hIndD⟩ := gCompose_dummy_indistinguishableWithin hρ hSD hReal
  gCompSim_indistinguishableWithin hHD hIndD A hA

/-! ### Compatibility bridges with `GEmulatesDummyWithin`, `GEmulatesWithin`, and `GEmulates` -/

/-- Every polynomial `GEmulatesDummyWithin` witness yields a concrete `Game.IndistinguishableWithin`
dummy-adversary statement under `gWithinCalls`. -/
theorem gEmulatesDummyWithin_to_game {G : GlobalSetup GSpec}
    {π : GlobalProtocol n In Out NetQ₁ NetR₁ GSpec}
    {φ : GlobalProtocol n In Out NetQ₂ NetR₂ GSpec}
    {pD : Polynomial ℕ} {ε : Polynomial ℕ → ℕ → ℝ≥0}
    (h : GEmulatesDummyWithin G π φ pD ε) :
    ∃ S_D : GlobalAdversary n (RoutedNetQ n In NetQ₁) (RoutedNetR Out NetR₁)
        (RoutedNetQ n In NetQ₂) (RoutedNetR Out NetR₂) GSpec,
      (∀ κ C, (S_D κ C).IsBounded (pD.eval κ)) ∧
        Game.IndistinguishableWithin (gDummyGame G π) (gGame G φ S_D) gWithinCalls
          (fun κ qZ => ε (Polynomial.C qZ) κ) := by
  obtain ⟨S_D, hS, hadv⟩ := h
  refine ⟨S_D, hS, fun κ qZ test hZ => ?_⟩
  let Z_fix : GlobalEnvironment n In Out (RoutedNetQ n In NetQ₁) (RoutedNetR Out NetR₁) GSpec :=
    fun _ _ => test.env κ test.aux
  have hZ_fix : Z_fix.PolyBounded (Polynomial.C qZ) := fun _ _ => by
    rw [Polynomial.eval_C]
    exact hZ
  exact hadv test.corrupted Z_fix (Polynomial.C qZ) hZ_fix κ test.aux

/-- Lifting a concrete `Game.IndistinguishableWithin` dummy-adversary witness with polynomial
simulator budget `pD` back to `GEmulatesDummyWithin`. -/
theorem gEmulatesDummyWithin_of_game {G : GlobalSetup GSpec}
    {π : GlobalProtocol n In Out NetQ₁ NetR₁ GSpec}
    {φ : GlobalProtocol n In Out NetQ₂ NetR₂ GSpec}
    {S_D : GlobalAdversary n (RoutedNetQ n In NetQ₁) (RoutedNetR Out NetR₁)
      (RoutedNetQ n In NetQ₂) (RoutedNetR Out NetR₂) GSpec}
    {pD : Polynomial ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hS : S_D.PolyBounded pD)
    (hInd : Game.IndistinguishableWithin (gDummyGame G π) (gGame G φ S_D) gWithinCalls ε) :
    GEmulatesDummyWithin G π φ pD (fun pZ κ => ε κ (pZ.eval κ)) :=
  ⟨S_D, hS, fun _ _ _ hZ κ z => gAdvantage_le_of_game hInd (hZ κ z)⟩

/-- Lifting a concrete `Game.IndistinguishableWithin` dummy-adversary witness with polynomial
simulator budget and negligible error along polynomial schedules to asymptotic `GEmulatesDummy`. -/
theorem gEmulatesDummy_of_game {G : GlobalSetup GSpec}
    {π : GlobalProtocol n In Out NetQ₁ NetR₁ GSpec}
    {φ : GlobalProtocol n In Out NetQ₂ NetR₂ GSpec}
    {S_D : GlobalAdversary n (RoutedNetQ n In NetQ₁) (RoutedNetR Out NetR₁)
      (RoutedNetQ n In NetQ₂) (RoutedNetR Out NetR₂) GSpec}
    {pD : Polynomial ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hS : S_D.PolyBounded pD)
    (hInd : Game.IndistinguishableWithin (gDummyGame G π) (gGame G φ S_D) gWithinCalls ε)
    (hε : ∀ pZ : Polynomial ℕ, Negligible (fun κ => ε κ (pZ.eval κ))) :
    GEmulatesDummy G π φ :=
  ⟨S_D, pD, hS, fun pZ => ⟨fun κ => ε κ (pZ.eval κ), hε pZ,
    fun _ _ hZ κ z => gAdvantage_le_of_game hInd (hZ κ z)⟩⟩

/-- Every polynomial `GEmulatesWithin` witness yields concrete `Game.IndistinguishableWithin`
simulation for every concrete adversary `A` of budget `qA : ℕ → ℕ`. -/
theorem gEmulatesWithin_to_game {G : GlobalSetup GSpec}
    {π : GlobalProtocol n In Out NetQ₁ NetR₁ GSpec}
    {φ : GlobalProtocol n In Out NetQ₂ NetR₂ GSpec}
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h : GEmulatesWithin G π φ g ε)
    (A : GlobalExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR GSpec)
    (qA : ℕ → ℕ) (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    ∃ S : GlobalExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR GSpec,
      (∀ κ C, (S κ C).IsBounded (g.eval (κ + qA κ))) ∧
        Game.IndistinguishableWithin (gGame G π A) (gGame G φ S) gWithinCalls
          (fun κ qZ => ε (Polynomial.C (qA κ)) (Polynomial.C qZ) κ) := by
  let ex (κ : ℕ) :=
    h AdvQ AdvR (fun _ => A κ) (Polynomial.C (qA κ))
      fun _ C' => by simpa only [Polynomial.eval_C] using hA κ C'
  refine ⟨fun κ C => (ex κ).choose κ C, fun κ C => ?_, fun κ qZ test hZ => ?_⟩
  · obtain ⟨pS, hS, hSim, _⟩ := (ex κ).choose_spec
    have hle : pS.eval κ ≤ g.eval (κ + qA κ) := by
      simpa only [Polynomial.eval_C] using hSim κ
    exact (hS κ C).mono hle
  · obtain ⟨_, _, _, hbound⟩ := (ex κ).choose_spec
    let Z_fix : GlobalEnvironment n In Out AdvQ AdvR GSpec := fun _ _ => test.env κ test.aux
    have hZ_fix : Z_fix.PolyBounded (Polynomial.C qZ) := fun _ _ => by
      rw [Polynomial.eval_C]
      exact hZ
    exact hbound test.corrupted Z_fix (Polynomial.C qZ) hZ_fix κ test.aux

/-- Lifting any concrete `Game.IndistinguishableWithin` simulator family with overhead bounded by
`g.eval (κ + qA)` back to `GEmulatesWithin`. -/
theorem gEmulatesWithin_of_game {G : GlobalSetup GSpec}
    {π : GlobalProtocol n In Out NetQ₁ NetR₁ GSpec}
    {φ : GlobalProtocol n In Out NetQ₂ NetR₂ GSpec}
    {g : Polynomial ℕ} {ε : (ℕ → ℕ) → ℕ → ℕ → ℝ≥0}
    (h : ∀ (AdvQ AdvR : Type) (A : GlobalExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR GSpec)
      (qA : ℕ → ℕ), (∀ κ C, (A κ C).IsBounded (qA κ)) →
      ∃ S : GlobalExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR GSpec,
        (∀ κ C, (S κ C).IsBounded (g.eval (κ + qA κ))) ∧
          Game.IndistinguishableWithin (gGame G π A) (gGame G φ S) gWithinCalls (ε qA)) :
    GEmulatesWithin G π φ g (fun pA pZ κ => ε (fun κ' => pA.eval κ') κ (pZ.eval κ)) := by
  intro AdvQ AdvR A pA hA
  obtain ⟨S, hS, hInd⟩ := h AdvQ AdvR A (fun κ => pA.eval κ) hA
  refine ⟨S, g.comp (Polynomial.X + pA), fun κ C => ?_, fun κ => ?_,
    fun _ _ _ hZ κ z => gAdvantage_le_of_game hInd (hZ κ z)⟩
  · simpa only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X] using hS κ C
  · simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, le_rfl]

/-- Lifting any concrete `Game.IndistinguishableWithin` simulator family with polynomial-preserving
overhead and negligible error along polynomial schedules to asymptotic `GEmulates`. -/
theorem gEmulates_of_game {G : GlobalSetup GSpec}
    {π : GlobalProtocol n In Out NetQ₁ NetR₁ GSpec}
    {φ : GlobalProtocol n In Out NetQ₂ NetR₂ GSpec}
    {simOverhead : ℕ → ℕ → ℕ} {ε : (ℕ → ℕ) → ℕ → ℕ → ℝ≥0}
    (h : ∀ (AdvQ AdvR : Type) (A : GlobalExecAdversary n In Out NetQ₁ NetR₁ AdvQ AdvR GSpec)
      (qA : ℕ → ℕ), (∀ κ C, (A κ C).IsBounded (qA κ)) →
      ∃ S : GlobalExecAdversary n In Out NetQ₂ NetR₂ AdvQ AdvR GSpec,
        (∀ κ C, (S κ C).IsBounded (simOverhead κ (qA κ))) ∧
          Game.IndistinguishableWithin (gGame G π A) (gGame G φ S) gWithinCalls (ε qA))
    (hpoly : ∀ pA : Polynomial ℕ, ∃ pS : Polynomial ℕ, ∀ κ, simOverhead κ (pA.eval κ) ≤ pS.eval κ)
    (hε : ∀ pA pZ : Polynomial ℕ, Negligible (fun κ => ε (fun κ' => pA.eval κ') κ (pZ.eval κ))) :
    GEmulates G π φ := by
  intro AdvQ AdvR A pA hA
  obtain ⟨S, hS, hInd⟩ := h AdvQ AdvR A (fun κ => pA.eval κ) hA
  obtain ⟨pS, hpS⟩ := hpoly pA
  exact ⟨S, pS, fun κ C => (hS κ C).mono (hpS κ),
    fun pZ => ⟨fun κ => ε (fun κ' => pA.eval κ') κ (pZ.eval κ), hε pA pZ,
      fun _ _ hZ κ z => gAdvantage_le_of_game hInd (hZ κ z)⟩⟩

/-! ### Concrete `1 / 2` global-vs-local non-programmability separation -/

/-- **Concrete global-setup non-programmability lower bound (`1 / 2`):** against shared `coinSetup`,
no simulator `S` (even computationally and call-unbounded) can make
`(coinReaderProto, gDummyAdversary)` `Game.IndistinguishableWithin`-indistinguishable from
`(indepCoinFunc.toGlobalProtocol, S)` with
concrete error strictly below `1 / 2` at call budget `qZ = 2`. -/
theorem not_gIndistinguishableWithin_coinSetup
    (S : GlobalExecAdversary 1 Unit Bool Unit Unit
      (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit) (netSpec Unit Bool))
    {ε : ℕ → ℕ → ℝ≥0} (κ : ℕ) (hε : ε κ 2 < 1 / 2) :
    ¬ Game.IndistinguishableWithin
      (gDummyGame coinSetup coinReaderProto)
      (gGame coinSetup indepCoinFunc.toGlobalProtocol S) gWithinCalls ε := by
  intro hInd
  exact hε.not_ge <| (gAdvantage_coinSetup_eq_half S κ []).symm.trans_le
    (gAdvantage_le_of_game hInd (by
      simpa only [Polynomial.eval_ofNat] using
        (coinDistinguisherEnv_polyBounded (AdvQ := RoutedNetQ 1 Unit Unit)
          (AdvR := RoutedNetR Bool Unit) κ [])))

/-- Tight factor-`1` call-budget lift for `GlobalExec` against any global setup `G` whose
`(G κ).run` preserves `OracleComp.IsQueryBounded`. -/
theorem globalExec_isQueryBounded_of_run (G : GlobalSetup GSpec)
    (π : GlobalProtocol n In Out NetQ NetR GSpec)
    (A : GlobalExecAdversary n In Out NetQ NetR AdvQ AdvR GSpec)
    (C : Finset (Fin n)) (Z : GlobalEnvironment n In Out AdvQ AdvR GSpec)
    {κ qπ qA qZ : ℕ} {z : List Bool}
    (hG : ∀ (p : ProbOracleComp GSpec Bool) {m : ℕ},
      OracleComp.IsQueryBounded p m → OracleComp.IsQueryBounded ((G κ).run p) m)
    (hπ : (π κ C).IsBounded qπ) (hA : (A κ C).IsBounded qA)
    (hZ : OracleComp.IsQueryBounded (Z κ z) qZ) :
    OracleComp.IsQueryBounded (GlobalExec G π A C Z κ z)
      (ucAbsorbBound (ucAbsorbBound qZ qA) qπ) := by
  rw [gExec_eq_gExec_dummy, gExec_dummyAdversary]
  refine hG _ ((Machine.isQueryBounded_link
    (isBounded_shareRight ((isBounded_routeCorrupt C hπ).mono (Nat.le_succ qπ)))
    (gAbsorbAdversary_isBounded_at C hA hZ)).mono (le_of_eq ?_))
  dsimp only [ucAbsorbBound]

/-- `1`-query minimality for global setups: if `G`, `π₁`, and `π₂` have pure initial states and
their initial single-activation party and network answer marginals agree, then every
`1`-external-query environment (`ProbOracleComp.IsQueryBounded · 1`, allowing arbitrary private
coins) has `0` distinguishing advantage against `gDummyAdversary`. -/
theorem gAdvantage_within_one_eq_zero_of_handle_fst
    (G : GlobalSetup GSpec) (π₁ π₂ : GlobalProtocol n In Out NetQ NetR GSpec)
    (C : Finset (Fin n)) (κ : ℕ)
    (s₁₀ : (π₁ κ C).State) (s₂₀ : (π₂ κ C).State) (sG₀ : (G κ).State)
    (hi₁ : (π₁ κ C).init = pure s₁₀) (hi₂ : (π₂ κ C).init = pure s₂₀)
    (hiG : (G κ).init = pure sG₀)
    (hparty : ∀ i x,
      (Machine.closeEval ((G κ).runFrom (((π₁ κ C).handle (.inl (i, x))).run s₁₀) sG₀)).map
          (Prod.fst ∘ Prod.fst) =
        (Machine.closeEval ((G κ).runFrom (((π₂ κ C).handle (.inl (i, x))).run s₂₀) sG₀)).map
          (Prod.fst ∘ Prod.fst))
    (hnet : ∀ u,
      (Machine.closeEval ((G κ).runFrom (((π₁ κ C).handle (.inr u)).run s₁₀) sG₀)).map
          (Prod.fst ∘ Prod.fst) =
        (Machine.closeEval ((G κ).runFrom (((π₂ κ C).handle (.inr u)).run s₂₀) sG₀)).map
          (Prod.fst ∘ Prod.fst))
    (Z : GlobalEnvironment n In Out (RoutedNetQ n In NetQ) (RoutedNetR Out NetR) GSpec)
    (z : List Bool) (hZ : ProbOracleComp.IsQueryBounded (Z κ z) 1) :
    gAdvantage G π₁ π₂ (gDummyAdversary n _ _ _) (gDummyAdversary n _ _ _) C Z κ z = 0 := by
  let M₁ := (shareRight (routeCorrupt C (π₁ κ C))).comp (G κ)
  let M₂ := (shareRight (routeCorrupt C (π₂ κ C))).comp (G κ)
  have hinit₁ : M₁.init = pure (s₁₀, sG₀) := by
    simp only [M₁, Machine.comp, shareRight, routeCorrupt, hi₁, hiG, pure_bind]
  have hinit₂ : M₂.init = pure (s₂₀, sG₀) := by
    simp only [M₂, Machine.comp, shareRight, routeCorrupt, hi₂, hiG, pure_bind]
  have h1 : ∀ q,
      (Machine.closeEval ((M₁.handle q).run (s₁₀, sG₀))).map Prod.fst =
        (Machine.closeEval ((M₂.handle q).run (s₂₀, sG₀))).map Prod.fst := fun q => by
    erw [Machine.closeEval_comp_handle, Machine.closeEval_comp_handle, PMF.map_comp, PMF.map_comp]
    rcases q with ⟨⟨i, x⟩ | ⟨⟨i, x⟩ | u⟩⟩ | g
    · by_cases hi : i ∈ C
      · simp only [shareRight, routeCorrupt, hi, ↓reduceIte]
        erw [StateT.run_pure, StateT.run_pure, Machine.runFrom_pure, Machine.runFrom_pure,
          Machine.closeEval_pure, Machine.closeEval_pure, PMF.pure_map, PMF.pure_map]
        rfl
      · simp only [shareRight, routeCorrupt, hi, ↓reduceIte]
        exact hparty i x
    · by_cases hi : i ∈ C
      · simp only [shareRight, routeCorrupt, routeNet, hi, ↓reduceIte]
        erw [StateT.run_map, StateT.run_map, Machine.runFrom_map, Machine.runFrom_map,
          Machine.closeEval_map, Machine.closeEval_map]
        have h' := congrArg (PMF.map (Sum.inl : Option Out → Option Out ⊕ NetR)) (hparty i x)
        simp only [PMF.map_comp] at h' ⊢
        erw [h']
        rfl
      · simp only [shareRight, routeCorrupt, routeNet, hi, ↓reduceIte]
        erw [StateT.run_pure, StateT.run_pure, Machine.runFrom_pure, Machine.runFrom_pure,
          Machine.closeEval_pure, Machine.closeEval_pure, PMF.pure_map, PMF.pure_map]
        rfl
    · simp only [shareRight, routeCorrupt, routeNet]
      erw [StateT.run_map, StateT.run_map, Machine.runFrom_map, Machine.runFrom_map,
        Machine.closeEval_map, Machine.closeEval_map]
      have h' := congrArg (PMF.map (Sum.inr : NetR → Option Out ⊕ NetR)) (hnet u)
      simp only [PMF.map_comp] at h' ⊢
      erw [h']
      rfl
    · uc_norm [shareRight, StateT.lift, StateT.run]
  have heq := Machine.eval_run_eq_of_probQueryBounded_one M₁ M₂ (s₁₀, sG₀) (s₂₀, sG₀)
    hinit₁ hinit₂ h1 hZ
  erw [gAdvantage, gExec_dummyAdversary, gExec_dummyAdversary, ← Machine.run_comp,
    ← Machine.run_comp, heq, Game.advantage_self]

end Cslib.Crypto.Protocols.UC
