/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup.Authenticated
public import CslibFrontier.Crypto.Protocols.UC.GlobalSetupConcrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Foundations.Control.Monad.StateT

/-!
# Concrete `Game.IndistinguishableWithin` transfers and composition for authenticated global setup

Original library infrastructure equipping authenticated shared-setup UC
(`CslibFrontier.Crypto.Protocols.UC.GlobalSetup.Authenticated`) with direct
`Game.IndistinguishableWithin` transfers, single-session disjoint-reservation composition,
application-boundary specialization, and bidirectional bridges with `AuthEmulatesWithin` and
`AuthEmulatesDummyWithin` over arbitrary `ℕ → ℕ` call schedules.

## Model and scope

* Lives in CSLib's statistical, static-corruption (`C : Finset (Fin n)`), fixed-`n`-party,
  call-bounded shared-setup port model (`Machine.IsBounded` and `OracleComp.IsQueryBounded` charge
  `1` per external oracle query and private random sample; local computation and runtime are not
  tracked, and dynamic allocation is out of scope; `#11047`).
* Every concrete theorem avoids `Polynomial` budget requirements:
  `authCompSim_indistinguishableWithin` uses `gCompSimBound (qD κ) (qA κ)` and
  `ucAbsorbBound qZ (qA κ)`, `authCompose_dummy_indistinguishableWithin` and
  `authCompose_indistinguishableWithin` require only `Disjoint D E` (or sibling `SessionPath`
  branches in `authCompose_children_indistinguishableWithin`), and
  `authApplication_indistinguishableWithin` specializes `outside D owner C` to `.environment`
  without call overhead.

## Main definitions

* `Cslib.Crypto.Protocols.UC.GlobalPort.AuthTest`: concrete distinguisher bundle
  `(corrupted, env, aux)` with `env` restricted to `Inside (outside D owner corrupted) B`.
* `Cslib.Crypto.Protocols.UC.GlobalPort.authWithinCalls`: concrete total-call budget predicate on
  `AuthTest`.
* `Cslib.Crypto.Protocols.UC.GlobalPort.authGame`,
  `Cslib.Crypto.Protocols.UC.GlobalPort.authDummyGame`: `Game` adapters for authenticated
  shared-setup execution.
* `Cslib.Crypto.Protocols.UC.GlobalPort.appTest`: embeds a raw-setup `GlobalTest` into the
  `.environment`-stamped setup view.
* `Cslib.Crypto.Protocols.UC.GlobalPort.authCompSim`,
  `Cslib.Crypto.Protocols.UC.GlobalPort.authHybridSim`: scoped black-box and composition
  simulators preserving delegated corruption access.
* `Cslib.Crypto.Protocols.UC.GlobalPort.ignoreStamp`: lifts any raw `GlobalSetup B` to a stamped
  setup ignoring caller stamps.
* `Cslib.Crypto.Protocols.UC.GlobalPort.tagFlagSetup`,
  `Cslib.Crypto.Protocols.UC.GlobalPort.tagWriteProto`,
  `Cslib.Crypto.Protocols.UC.GlobalPort.tagIdleProto`,
  `Cslib.Crypto.Protocols.UC.GlobalPort.tagReadHybrid`: stamped write-once flag setup, child
  protocols, and outer reader hybrid used for the overlapping-reservation separation.

## Main results

* `Cslib.Crypto.Protocols.UC.GlobalPort.authCompSim_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.GlobalPort.authCompose_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.GlobalPort.authCompose_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.GlobalPort.authCompose_children_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.GlobalPort.authApplication_indistinguishableWithin`: concrete
  simulation, composition, and application-boundary transfers over arbitrary `ℕ → ℕ` call budgets.
* `Cslib.Crypto.Protocols.UC.GlobalPort.authEmulatesDummyWithin_to_game`,
  `Cslib.Crypto.Protocols.UC.GlobalPort.authEmulatesDummyWithin_of_game`,
  `Cslib.Crypto.Protocols.UC.GlobalPort.authEmulatesWithin_to_game`,
  `Cslib.Crypto.Protocols.UC.GlobalPort.authEmulatesWithin_of_game`: bridges with
  `AuthEmulatesDummyWithin` and `AuthEmulatesWithin`.
* `Cslib.Crypto.Protocols.UC.GlobalPort.not_authIndistinguishableWithin_stampedCoinSetup`,
  `Cslib.Crypto.Protocols.UC.GlobalPort.authEmulatesDummyWithin_tagWrite_tagIdle`,
  `Cslib.Crypto.Protocols.UC.GlobalPort.tagReadHybrid_isBounded`,
  `Cslib.Crypto.Protocols.UC.GlobalPort.not_authCompose_indistinguishableWithin_overlap`: sharp
  concrete separations for global-setup non-programmability (`1 / 2` at `qZ = 2`) and overlapping
  parent/child reservations (`1` at `qZ = 1` when `¬ Disjoint D E`).
-/

public section

namespace Cslib.Crypto.Protocols.UC.GlobalPort

open Cslib.Crypto
open Cslib.Crypto.Protocols.UC
open scoped NNReal

variable {I Q : Type} {B : Q → Type} {D E : Set I}
variable {n : ℕ} {In Out X Y U V U' V' NQ NR AQ AR : Type}

/-! ### Concrete authenticated-view game adapters -/

/-- A concrete authenticated shared-setup UC distinguisher bundle fixing the static corruption set
`corrupted`, environment `env` restricted to `Inside (outside D owner corrupted) B`, and auxiliary
input `aux`. -/
structure AuthTest (n : ℕ) (In Out AQ AR : Type) {I Q : Type} (B : Q → Type)
    (D : Set I) (owner : I → Option (Fin n)) : Type 1 where
  /-- Static corruption set `C`. -/
  corrupted : Finset (Fin n)
  /-- Interactive environment restricted to allowed outside/corrupted positions. -/
  env : GlobalEnvironment n In Out AQ AR (Inside (outside D owner corrupted) B)
  /-- Auxiliary input string passed to `env`. -/
  aux : List Bool

/-- Concrete total-call budget predicate on `AuthTest`: at security parameter `κ`,
`test.env κ test.aux` satisfies `OracleComp.IsQueryBounded · qZ`, charging `1` per external oracle
query and private random sample. -/
@[expose] def authWithinCalls (owner : I → Option (Fin n)) (κ qZ : ℕ)
    (test : AuthTest n In Out AQ AR B D owner) : Prop :=
  OracleComp.IsQueryBounded (test.env κ test.aux) qZ

/-- `Game` view of an authenticated global-setup execution with protocol `π` bound to `D`. -/
@[expose] noncomputable def authGame (owner : I → Option (Fin n))
    (G : GlobalSetup (Stamped I B)) (π : GlobalProtocol n X Y U V (Inside D B))
    (A : GlobalExecAdversary n X Y U V AQ AR (Stamped I B))
    (test : AuthTest n X Y AQ AR B D owner) (κ : ℕ) : Game :=
  gGame G (bindTarget (inside D) π) A
    ⟨test.corrupted, bindEnv (install (outside D owner test.corrupted)) test.env, test.aux⟩ κ

/-- `Game` view of an authenticated global-setup execution against `gDummyAdversary`. -/
@[expose] noncomputable def authDummyGame (owner : I → Option (Fin n))
    (G : GlobalSetup (Stamped I B)) (π : GlobalProtocol n X Y U V (Inside D B)) :
    AuthTest n X Y (RoutedNetQ n X U) (RoutedNetR Y V) B D owner → ℕ → Game :=
  authGame owner G π (gDummyAdversary n _ _ _)

/-- Embed a raw-setup `GlobalTest` into the `.environment`-stamped setup view for application
executions. -/
@[expose] def appTest {n : ℕ} {In Out AQ AR I Q : Type} {B : Q → Type}
    (test : GlobalTest n In Out AQ AR B) : GlobalTest n In Out AQ AR (Stamped I B) :=
  ⟨test.corrupted, bindEnv (Prod.mk .environment) test.env, test.aux⟩

/-! ### Concrete black-box simulation, composition, and application boundary -/

/-- Scoped black-box simulator compiler preserving delegated corruption access under `D`. -/
@[expose] def authCompSim {owner : I → Option (Fin n)}
    (S_D : ScopedAdv D owner (RoutedNetQ n X U) (RoutedNetR Y V)
      (RoutedNetQ n X U') (RoutedNetR Y V') B)
    (A : ScopedAdv D owner AQ AR (RoutedNetQ n X U) (RoutedNetR Y V) B) :
    ScopedAdv D owner AQ AR (RoutedNetQ n X U') (RoutedNetR Y V') B :=
  fun κ C => gCompSim (fun k _ => S_D k C) (fun k _ => A k C) κ C

/-- Scoped hybrid-composition simulator lifting a child simulator from `D` to `D ∪ E`. -/
@[expose] def authHybridSim (D E : Set I) (owner : I → Option (Fin n))
    (S_D : ScopedAdv D owner (RoutedNetQ n X U) (RoutedNetR Y V)
      (RoutedNetQ n X U') (RoutedNetR Y V') B) :
    ScopedAdv (D ∪ E) owner
      (RoutedNetQ n In (NQ ⊕ RoutedNetQ n X U)) (RoutedNetR Out (NR ⊕ RoutedNetR Y V))
      (RoutedNetQ n In (NQ ⊕ RoutedNetQ n X U')) (RoutedNetR Out (NR ⊕ RoutedNetR Y V')) B :=
  fun κ C => gHybridSim (bindAdv (B := Inside (access (D ∪ E) owner C) B)
    (accessUnionMap D E owner C) (fun k _ => S_D k C)) κ C

private def authAbsorbTest {owner : I → Option (Fin n)}
    (A : ScopedAdv D owner AQ AR (RoutedNetQ n X U) (RoutedNetR Y V) B)
    (test : AuthTest n X Y AQ AR B D owner) :
    AuthTest n X Y (RoutedNetQ n X U) (RoutedNetR Y V) B D owner :=
  let f := accessOutsideMap (Q := Q) D owner test.corrupted
  let A_out : GlobalAdversary n AQ AR (RoutedNetQ n X U) (RoutedNetR Y V)
      (Inside (outside D owner test.corrupted) B) :=
    bindAdv (B := Inside (outside D owner test.corrupted) B) f (fun k _ => A k test.corrupted)
  ⟨test.corrupted, gAbsorbAdversary test.corrupted A_out test.env, test.aux⟩

private def authAbsorbHybridTest {owner : I → Option (Fin n)} (hd : Disjoint D E)
    (ρ : GlobalHybridProtocol n In Out NQ NR X Y (Inside E B))
    (test : AuthTest n In Out
      (RoutedNetQ n In (NQ ⊕ RoutedNetQ n X U))
      (RoutedNetR Out (NR ⊕ RoutedNetR Y V)) B (D ∪ E) owner) :
    AuthTest n X Y (RoutedNetQ n X U) (RoutedNetR Y V) B D owner :=
  let ho := bindOuter (B := Inside (outside D owner test.corrupted) B)
    (sibling hd owner test.corrupted) ρ
  let w := Prod.map (Set.inclusion (outside_union_subset D E owner test.corrupted)) (id : Q → Q)
  let Z_out := bindEnv (B := Inside (outside D owner test.corrupted) B) w test.env
  ⟨test.corrupted, gAbsorbHybrid test.corrupted ho Z_out, test.aux⟩

/-- Concrete black-box dummy-to-general compiler with authenticated setup positions: for arbitrary
`ℕ → ℕ` call schedules `qD` and `qA`, `authCompSim S_D A` has budget `gCompSimBound (qD κ) (qA κ)`
and concrete distinguishing error `fun κ qZ => ε κ (ucAbsorbBound qZ (qA κ))`. -/
theorem authCompSim_indistinguishableWithin {owner : I → Option (Fin n)}
    {G : GlobalSetup (Stamped I B)}
    {π : GlobalProtocol n X Y U V (Inside D B)}
    {φ : GlobalProtocol n X Y U' V' (Inside D B)}
    {S_D : ScopedAdv D owner (RoutedNetQ n X U) (RoutedNetR Y V)
      (RoutedNetQ n X U') (RoutedNetR Y V') B}
    {qD qA : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hSD : ∀ κ C, (S_D κ C).IsBounded (qD κ))
    (hReal : Game.IndistinguishableWithin (authDummyGame owner G π)
      (authGame owner G φ (routeAccess S_D)) (authWithinCalls owner) ε)
    (A : ScopedAdv D owner AQ AR (RoutedNetQ n X U) (RoutedNetR Y V) B)
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    (∀ κ C, (authCompSim S_D A κ C).IsBounded (gCompSimBound (qD κ) (qA κ))) ∧
      Game.IndistinguishableWithin
        (authGame owner G π (routeAccess A))
        (authGame owner G φ (routeAccess (authCompSim S_D A)))
        (authWithinCalls owner) (fun κ qZ => ε κ (ucAbsorbBound qZ (qA κ))) := by
  refine ⟨fun κ C => gCompSim_isBounded_at (S_D := fun k _ => S_D k C) (A := fun k _ => A k C)
      (fun _ => hSD κ C) (fun _ => hA κ C) C, fun κ qZ test hZ => ?_⟩
  let f := accessOutsideMap (Q := Q) D owner test.corrupted
  have hA_out : (bindAdv (B := Inside (outside D owner test.corrupted) B) f
      (fun k _ => A k test.corrupted) κ test.corrupted).IsBounded (qA κ) :=
    bindAdv_isBounded (B := Inside (outside D owner test.corrupted) B) f (hA κ test.corrupted)
  have hZabs : authWithinCalls owner κ (ucAbsorbBound qZ (qA κ)) (authAbsorbTest A test) :=
    gAbsorbAdversary_isBounded_at test.corrupted hA_out hZ
  have ht := hReal κ (ucAbsorbBound qZ (qA κ)) (authAbsorbTest A test) hZabs
  dsimp only [authDummyGame, authGame, gGame] at ht ⊢
  change gAdvantage G _ _ (routeAccess.atSet A test.corrupted)
    (routeAccess.atSet (fun k c => gCompSim (fun k' _ => S_D k' c) (fun k' _ => A k' c) k c)
      test.corrupted) test.corrupted _ κ test.aux ≤ _
  rw [routeAccess_atSet_gCompSim S_D A test.corrupted, gAdvantage_gCompSim,
    gAbsorbAdversary_install]
  exact ht

/-- Concrete single-session shared-setup EUC composition for dummy-adversary realizations under
disjoint authenticated reservations `Disjoint D E`: `authHybridSim` has budget `qD κ + 1` and
absorbed call budget `ucAbsorbBound qZ (qρ κ)`. -/
theorem authCompose_dummy_indistinguishableWithin {owner : I → Option (Fin n)}
    {G : GlobalSetup (Stamped I B)}
    {ρ : GlobalHybridProtocol n In Out NQ NR X Y (Inside E B)}
    {π : GlobalProtocol n X Y U V (Inside D B)}
    {φ : GlobalProtocol n X Y U' V' (Inside D B)}
    {S_D : ScopedAdv D owner (RoutedNetQ n X U) (RoutedNetR Y V)
      (RoutedNetQ n X U') (RoutedNetR Y V') B}
    {qρ qD : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hd : Disjoint D E)
    (hSD : ∀ κ C, (S_D κ C).IsBounded (qD κ))
    (hReal : Game.IndistinguishableWithin (authDummyGame owner G π)
      (authGame owner G φ (routeAccess S_D)) (authWithinCalls owner) ε) :
    (∀ κ C, (authHybridSim (In := In) (Out := Out) (NQ := NQ) (NR := NR)
        D E owner S_D κ C).IsBounded (qD κ + 1)) ∧
      Game.IndistinguishableWithin
        (authDummyGame owner G (GlobalPort.compose ρ π))
        (authGame owner G (GlobalPort.compose ρ φ) (routeAccess (authHybridSim D E owner S_D)))
        (authWithinCalls owner) (fun κ qZ => ε κ (ucAbsorbBound qZ (qρ κ))) := by
  refine ⟨fun κ C => gHybridSim_isBounded_at
      (S := fun k _ => bindAdv (B := Inside (access (D ∪ E) owner C) B)
        (accessUnionMap D E owner C) (fun k' _ => S_D k' C) k C)
      (fun _ => bindAdv_isBounded (B := Inside (access (D ∪ E) owner C) B)
        (accessUnionMap D E owner C) (hSD κ C)) C, fun κ qZ test hZ => ?_⟩
  have ho : (bindOuter (B := Inside (outside D owner test.corrupted) B)
      (sibling hd owner test.corrupted) ρ κ test.corrupted).IsBounded (qρ κ) :=
    bindOuter_isBounded (sibling hd owner test.corrupted) (hρ κ test.corrupted)
  let w := Prod.map (Set.inclusion (outside_union_subset D E owner test.corrupted)) (id : Q → Q)
  have hz : OracleComp.IsQueryBounded
      (bindEnv (B := Inside (outside D owner test.corrupted) B) w test.env κ test.aux) qZ :=
    bindEnv_isQueryBounded w hZ
  have hZabs : authWithinCalls owner κ (ucAbsorbBound qZ (qρ κ))
      (authAbsorbHybridTest hd ρ test) :=
    gAbsorbHybrid_isBounded_at test.corrupted ho hz
  have ht := hReal κ (ucAbsorbBound qZ (qρ κ)) (authAbsorbHybridTest hd ρ test) hZabs
  dsimp only [authDummyGame, authGame, gGame] at ht ⊢
  erw [← gAbsorbHybrid_bind, bindOuter_comp, bindEnv_comp] at ht
  change gAdvantage G _ _ (gDummyAdversary n _ _ _)
    (routeAccess.atSet
      (authHybridSim (In := In) (Out := Out) (NQ := NQ) (NR := NR) D E owner S_D)
      test.corrupted)
    test.corrupted _ κ test.aux ≤ _
  unfold GlobalPort.compose
  erw [bindTarget_gCompose, bindTarget_gCompose,
    routeAccess_atSet_gHybridSim D E owner S_D test.corrupted, gAdvantage_gCompose,
    bindOuter_comp, bindTarget_comp, bindTarget_comp]
  exact ht

/-- Concrete single-session shared-setup EUC composition for arbitrary concrete adversaries `A` of
budget `qA : ℕ → ℕ` under disjoint authenticated reservations `Disjoint D E`. -/
theorem authCompose_indistinguishableWithin {owner : I → Option (Fin n)}
    {G : GlobalSetup (Stamped I B)}
    {ρ : GlobalHybridProtocol n In Out NQ NR X Y (Inside E B)}
    {π : GlobalProtocol n X Y U V (Inside D B)}
    {φ : GlobalProtocol n X Y U' V' (Inside D B)}
    {S_D : ScopedAdv D owner (RoutedNetQ n X U) (RoutedNetR Y V)
      (RoutedNetQ n X U') (RoutedNetR Y V') B}
    {qρ qD qA : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hd : Disjoint D E)
    (hSD : ∀ κ C, (S_D κ C).IsBounded (qD κ))
    (hReal : Game.IndistinguishableWithin (authDummyGame owner G π)
      (authGame owner G φ (routeAccess S_D)) (authWithinCalls owner) ε)
    (A : ScopedAdv (D ∪ E) owner AQ AR
      (RoutedNetQ n In (NQ ⊕ RoutedNetQ n X U)) (RoutedNetR Out (NR ⊕ RoutedNetR Y V)) B)
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    let S_out := authCompSim (authHybridSim D E owner S_D) A
    (∀ κ C, (S_out κ C).IsBounded (gCompSimBound (qD κ + 1) (qA κ))) ∧
      Game.IndistinguishableWithin
        (authGame owner G (GlobalPort.compose ρ π) (routeAccess A))
        (authGame owner G (GlobalPort.compose ρ φ) (routeAccess S_out))
        (authWithinCalls owner)
        (fun κ qZ => ε κ (ucAbsorbBound (ucAbsorbBound qZ (qA κ)) (qρ κ))) :=
  let ⟨hHD, hIndD⟩ := authCompose_dummy_indistinguishableWithin hρ hd hSD hReal
  authCompSim_indistinguishableWithin hHD hIndD A hA

/-- Concrete single-session authenticated composition when child and parent reservations map into
distinct sibling subtrees of a `SessionPath`. -/
theorem authCompose_children_indistinguishableWithin {Root Label : Type}
    {p : SessionPath Root Label} {i j : Label} {owner : I → Option (Fin n)}
    {G : GlobalSetup (Stamped I B)}
    {ρ : GlobalHybridProtocol n In Out NQ NR X Y (Inside E B)}
    {π : GlobalProtocol n X Y U V (Inside D B)}
    {φ : GlobalProtocol n X Y U' V' (Inside D B)}
    {S_D : ScopedAdv D owner (RoutedNetQ n X U) (RoutedNetR Y V)
      (RoutedNetQ n X U') (RoutedNetR Y V') B}
    {qρ qD qA : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (path : I → SessionPath Root Label) (hne : i ≠ j)
    (hd : Set.MapsTo path D (p.child i).subtree)
    (he : Set.MapsTo path E (p.child j).subtree)
    (hSD : ∀ κ C, (S_D κ C).IsBounded (qD κ))
    (hReal : Game.IndistinguishableWithin (authDummyGame owner G π)
      (authGame owner G φ (routeAccess S_D)) (authWithinCalls owner) ε)
    (A : ScopedAdv (D ∪ E) owner AQ AR
      (RoutedNetQ n In (NQ ⊕ RoutedNetQ n X U)) (RoutedNetR Out (NR ⊕ RoutedNetR Y V)) B)
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    let S_out := authCompSim (authHybridSim D E owner S_D) A
    (∀ κ C, (S_out κ C).IsBounded (gCompSimBound (qD κ + 1) (qA κ))) ∧
      Game.IndistinguishableWithin
        (authGame owner G (GlobalPort.compose ρ π) (routeAccess A))
        (authGame owner G (GlobalPort.compose ρ φ) (routeAccess S_out))
        (authWithinCalls owner)
        (fun κ qZ => ε κ (ucAbsorbBound (ucAbsorbBound qZ (qA κ)) (qρ κ))) :=
  authCompose_indistinguishableWithin hρ (((p.disjoint_children hne).preimage path).mono hd he)
    hSD hReal A hA

/-- Specialize concrete authenticated indistinguishability to an external application environment
restricted to `Caller.environment`, preserving the environment query budget with zero overhead.
Holds for arbitrary stamped adversaries/simulators `A` and `S` (including `routeAccess` and
`gDummyAdversary`). -/
theorem authApplication_indistinguishableWithin {owner : I → Option (Fin n)}
    {G : GlobalSetup (Stamped I B)}
    {π : GlobalProtocol n X Y U V (Inside D B)}
    {φ : GlobalProtocol n X Y U' V' (Inside D B)}
    {A : GlobalExecAdversary n X Y U V AQ AR (Stamped I B)}
    {S : GlobalExecAdversary n X Y U' V' AQ AR (Stamped I B)}
    {ε : ℕ → ℕ → ℝ≥0}
    (h : Game.IndistinguishableWithin
      (authGame owner G π A) (authGame owner G φ S) (authWithinCalls owner) ε) :
    Game.IndistinguishableWithin
      (fun test κ => gGame G (bindTarget (inside D) π) A (appTest test) κ)
      (fun test κ => gGame G (bindTarget (inside D) φ) S (appTest test) κ)
      gWithinCalls ε := by
  intro κ qZ test hZ
  let Z_out : GlobalEnvironment n X Y AQ AR (Inside (outside D owner test.corrupted) B) :=
    bindEnv (B := Inside (outside D owner test.corrupted) B)
      (Prod.mk ⟨.environment, trivial⟩) test.env
  have hZ_out : authWithinCalls owner κ qZ ⟨test.corrupted, Z_out, test.aux⟩ :=
    bindEnv_isQueryBounded (B := Inside (outside D owner test.corrupted) B)
      (Prod.mk ⟨.environment, trivial⟩) hZ
  have ht := h κ qZ ⟨test.corrupted, Z_out, test.aux⟩ hZ_out
  dsimp only [authGame, gGame, appTest] at ht ⊢
  erw [bindEnv_comp (B := Stamped I B)
    (install (outside D owner test.corrupted)) (Prod.mk ⟨.environment, trivial⟩) test.env] at ht
  exact ht

/-! ### Compatibility bridges with `AuthEmulatesDummyWithin` and `AuthEmulatesWithin` -/

/-- Every `AuthEmulatesDummyWithin` witness yields concrete dummy-adversary
`Game.IndistinguishableWithin` security over `authWithinCalls`. -/
theorem authEmulatesDummyWithin_to_game {owner : I → Option (Fin n)}
    {G : GlobalSetup (Stamped I B)}
    {π : GlobalProtocol n X Y U V (Inside D B)}
    {φ : GlobalProtocol n X Y U' V' (Inside D B)}
    {pD : Polynomial ℕ} {ε : Polynomial ℕ → ℕ → ℝ≥0}
    (h : AuthEmulatesDummyWithin G owner π φ pD ε) :
    ∃ S_D : ScopedAdv D owner (RoutedNetQ n X U) (RoutedNetR Y V)
        (RoutedNetQ n X U') (RoutedNetR Y V') B,
      (∀ κ C, (S_D κ C).IsBounded (pD.eval κ)) ∧
        Game.IndistinguishableWithin
          (authDummyGame owner G π) (authGame owner G φ (routeAccess S_D))
          (authWithinCalls owner) (fun κ qZ => ε (Polynomial.C qZ) κ) := by
  obtain ⟨S_D, hS, hadv⟩ := h
  refine ⟨S_D, hS, fun κ qZ test hZ => ?_⟩
  let Z_fix : GlobalEnvironment n X Y (RoutedNetQ n X U) (RoutedNetR Y V)
      (Inside (outside D owner test.corrupted) B) := fun _ _ => test.env κ test.aux
  have hZ_fix : Z_fix.PolyBounded (Polynomial.C qZ) := fun _ _ => by
    rw [Polynomial.eval_C]
    exact hZ
  exact hadv test.corrupted Z_fix (Polynomial.C qZ) hZ_fix κ test.aux

/-- Lifting a concrete `authWithinCalls` dummy-adversary witness with polynomial simulator budget
back to `AuthEmulatesDummyWithin`. -/
theorem authEmulatesDummyWithin_of_game {owner : I → Option (Fin n)}
    {G : GlobalSetup (Stamped I B)}
    {π : GlobalProtocol n X Y U V (Inside D B)}
    {φ : GlobalProtocol n X Y U' V' (Inside D B)}
    {S_D : ScopedAdv D owner (RoutedNetQ n X U) (RoutedNetR Y V)
      (RoutedNetQ n X U') (RoutedNetR Y V') B}
    {pD : Polynomial ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hS : S_D.PolyBounded pD)
    (hInd : Game.IndistinguishableWithin
      (authDummyGame owner G π) (authGame owner G φ (routeAccess S_D))
      (authWithinCalls owner) ε) :
    AuthEmulatesDummyWithin G owner π φ pD (fun pZ κ => ε κ (pZ.eval κ)) :=
  ⟨S_D, hS, fun C Z pZ hZ κ z => hInd κ (pZ.eval κ) ⟨C, Z, z⟩ (hZ κ z)⟩

/-- Every `AuthEmulatesWithin` witness yields concrete `Game.IndistinguishableWithin` simulation
for every concrete scoped adversary `A` of budget `qA : ℕ → ℕ`. -/
theorem authEmulatesWithin_to_game {owner : I → Option (Fin n)}
    {G : GlobalSetup (Stamped I B)}
    {π : GlobalProtocol n X Y U V (Inside D B)}
    {φ : GlobalProtocol n X Y U' V' (Inside D B)}
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h : AuthEmulatesWithin G owner π φ g ε)
    (A : ScopedAdv D owner AQ AR (RoutedNetQ n X U) (RoutedNetR Y V) B)
    (qA : ℕ → ℕ) (hA : ∀ κ C, (A κ C).IsBounded (qA κ)) :
    ∃ S : ScopedAdv D owner AQ AR (RoutedNetQ n X U') (RoutedNetR Y V') B,
      (∀ κ C, (S κ C).IsBounded (g.eval (κ + qA κ))) ∧
        Game.IndistinguishableWithin
          (authGame owner G π (routeAccess A))
          (authGame owner G φ (routeAccess S))
          (authWithinCalls owner) (fun κ qZ => ε (Polynomial.C (qA κ)) (Polynomial.C qZ) κ) := by
  let ex (κ : ℕ) :=
    h AQ AR (fun _ C => A κ C) (Polynomial.C (qA κ))
      fun _ C => by simpa only [Polynomial.eval_C] using hA κ C
  refine ⟨fun κ C => (ex κ).choose κ C, fun κ C => ?_, fun κ qZ test hZ => ?_⟩
  · obtain ⟨pS, hS, hSim, _⟩ := (ex κ).choose_spec
    have hle : pS.eval κ ≤ g.eval (κ + qA κ) := by
      simpa only [Polynomial.eval_C] using hSim κ
    exact (hS κ C).mono hle
  · obtain ⟨_, _, _, hbound⟩ := (ex κ).choose_spec
    let Z_fix : GlobalEnvironment n X Y AQ AR
        (Inside (outside D owner test.corrupted) B) := fun _ _ => test.env κ test.aux
    have hZ_fix : Z_fix.PolyBounded (Polynomial.C qZ) := fun _ _ => by
      rw [Polynomial.eval_C]
      exact hZ
    exact hbound test.corrupted Z_fix (Polynomial.C qZ) hZ_fix κ test.aux

/-- Lifting any concrete `authWithinCalls` simulator family with overhead `g.eval (κ + qA κ)` back
to `AuthEmulatesWithin`. -/
theorem authEmulatesWithin_of_game {owner : I → Option (Fin n)}
    {G : GlobalSetup (Stamped I B)}
    {π : GlobalProtocol n X Y U V (Inside D B)}
    {φ : GlobalProtocol n X Y U' V' (Inside D B)}
    {g : Polynomial ℕ} {ε : (ℕ → ℕ) → ℕ → ℕ → ℝ≥0}
    (h : ∀ (AQ AR : Type) (A : ScopedAdv D owner AQ AR (RoutedNetQ n X U) (RoutedNetR Y V) B)
      (qA : ℕ → ℕ), (∀ κ C, (A κ C).IsBounded (qA κ)) →
      ∃ S : ScopedAdv D owner AQ AR (RoutedNetQ n X U') (RoutedNetR Y V') B,
        (∀ κ C, (S κ C).IsBounded (g.eval (κ + qA κ))) ∧
          Game.IndistinguishableWithin
            (authGame owner G π (routeAccess A))
            (authGame owner G φ (routeAccess S)) (authWithinCalls owner) (ε qA)) :
    AuthEmulatesWithin G owner π φ g (fun pA pZ κ => ε (fun κ' => pA.eval κ') κ (pZ.eval κ)) := by
  intro AQ AR A pA hA
  obtain ⟨S, hS, hInd⟩ := h AQ AR A (fun κ => pA.eval κ) hA
  refine ⟨S, g.comp (Polynomial.X + pA), fun κ C => ?_, fun κ => ?_,
    fun C Z pZ hZ κ z => hInd κ (pZ.eval κ) ⟨C, Z, z⟩ (hZ κ z)⟩
  · simpa only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X] using hS κ C
  · simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, le_rfl]

/-! ### Sharp concrete separations: non-programmability and overlapping reservations -/

/-- Lift any raw `GlobalSetup B` to a stamped setup `GlobalSetup (Stamped I B)` that ignores
caller stamps and delegates directly to `G`. -/
@[expose] def ignoreStamp (I : Type) (G : GlobalSetup B) : GlobalSetup (Stamped I B) :=
  fun κ => {
    State := (G κ).State
    init := (G κ).init
    handle := fun (_, q) s => ((G κ).handle q).run s }

private theorem run_ignoreStamp (G : GlobalSetup B) (κ : ℕ) {α : Type}
    (p : ProbOracleComp (Stamped I B) α) :
    (ignoreStamp I G κ).run p =
      (G κ).run (ProbOracleComp.simulate
        (fun r : Caller I × Q => ProbOracleComp.query (spec := B) r.2) p) := by
  unfold Machine.run
  have hstep : ∀ (q : Caller I × Q) (s : (G κ).State),
      (G κ).runFrom (ProbOracleComp.query (spec := B) q.2) s =
        Prod.map id id <$>
          ProbOracleComp.simulate (fun i => ProbOracleComp.query (spec := OracleSpec.empty) i)
            (((ignoreStamp I G κ).handle q).run s) := by
    intro ⟨_, q⟩ s
    rw [Machine.runFrom_query]
    change ((G κ).handle q).run s = id <$> _
    erw [id_map]
    exact (ProbOracleComp.simulate_query_self (((G κ).handle q).run s)).symm
  have hlink := Machine.link_simulate_left (G κ) (ignoreStamp I G κ) id
    (fun r : Caller I × Q => ProbOracleComp.query (spec := B) r.2)
    (fun i => ProbOracleComp.query (spec := OracleSpec.empty) i)
    (id_map _).symm hstep p
  rw [ProbOracleComp.simulate_query_self] at hlink
  exact congrArg Machine.closeProgram hlink.symm

private theorem gExec_ignoreStamp (G : GlobalSetup B)
    (π : GlobalProtocol n X Y U V (Stamped I B))
    (A : GlobalExecAdversary n X Y U V AQ AR (Stamped I B))
    (C : Finset (Fin n)) (Z : GlobalEnvironment n X Y AQ AR (Stamped I B))
    (κ : ℕ) (z : List Bool) :
    GlobalExec (ignoreStamp I G) π A C Z κ z =
      GlobalExec G (bindTarget (B := B) Prod.snd π) (bindAdv (B := B) Prod.snd A)
        C (bindEnv (B := B) Prod.snd Z) κ z := by
  rw [gExec_eq_gExec_dummy, gExec_dummyAdversary, run_ignoreStamp,
    ← link_bindTarget (B := B) Prod.snd π C κ (gAbsorbAdversary C A Z κ z)]
  change (G κ).run ((shareRight (routeCorrupt C (bindTarget (B := B) Prod.snd π κ C))).link
    (bindEnv (B := B) Prod.snd (gAbsorbAdversary C A Z) κ z)) = _
  rw [← gAbsorbAdversary_bind (B := B) Prod.snd C A Z, ← gExec_dummyAdversary,
    ← gExec_eq_gExec_dummy]

/-- **Concrete authenticated global-setup non-programmability lower bound (`1 / 2`):** even with
authenticated stamps and an unbounded simulator `S`, `atPosition i coinReaderProto` does not
realize `indepCoinFunc.toGlobalProtocol` against `ignoreStamp I coinSetup` with concrete error
strictly below `1 / 2` at call budget `qZ = 2`. Reduces directly through
`authApplication_indistinguishableWithin` and `not_gIndistinguishableWithin_coinSetup`. -/
theorem not_authIndistinguishableWithin_stampedCoinSetup {D : Set I} (i : D)
    (owner : I → Option (Fin 1))
    (S : GlobalAdversary 1 (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit)
      (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit) (Stamped I (netSpec Unit Bool)))
    {ε : ℕ → ℕ → ℝ≥0} (κ : ℕ) (hε : ε κ 2 < 1 / 2) :
    ¬ Game.IndistinguishableWithin
      (authDummyGame owner (ignoreStamp I coinSetup) (atPosition i coinReaderProto))
      (authGame owner (ignoreStamp I coinSetup) indepCoinFunc.toGlobalProtocol S)
      (authWithinCalls owner) ε := by
  intro hInd
  have hApp := authApplication_indistinguishableWithin hInd
  refine not_gIndistinguishableWithin_coinSetup
    (bindAdv (B := netSpec Unit Bool) Prod.snd S) κ hε fun κ' qZ test hZ => ?_
  have hle := hApp κ' qZ test hZ
  dsimp only [gDummyGame, gGame, appTest] at hle ⊢
  rw [gExec_ignoreStamp, gExec_ignoreStamp, atPosition, bindTarget_comp, bindTarget_comp,
    show (Prod.snd ∘ inside D) ∘ Prod.mk i = (id : Unit → Unit) from rfl, bindTarget_id,
    bindTarget_comp, bindTarget_toGlobalProtocol, bindAdv_dummy, bindEnv_comp,
    show Prod.snd ∘ Prod.mk (Caller.environment : Caller I) = (id : Unit → Unit) from rfl,
    bindEnv_id] at hle
  exact hle

/-- Stamped write-once flag setup on `Bool`: only `Caller.component false` can write (`true`) or
read the stored bit; all other callers (`.environment`, `.adversary`, `.component true`) receive
`false`. -/
@[expose] def tagFlagSetup : GlobalSetup (Stamped Bool (fun _ : Bool => Bool)) := fun _ => {
  State := Bool
  init := pure false
  handle := fun (c, isWrite) s =>
    if c = .component false then
      if isWrite then pure (true, true) else pure (s, s)
    else pure (false, s) }

/-- Real child protocol on `{false}` that sets the protected flag at `.component false`. -/
@[expose] def tagWriteProto :
    GlobalProtocol 1 Unit Bool Unit Unit (Inside ({false} : Set Bool) (fun _ : Bool => Bool)) :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle
      | .inl (_, _) => StateT.lift (do
          let _ ← ProbOracleComp.query
            (spec := Inside ({false} : Set Bool) _) (⟨false, rfl⟩, true)
          return some false)
      | .inr _ => pure () }

/-- Ideal child protocol on `{false}` that ignores the setup and outputs `false`. -/
@[expose] def tagIdleProto :
    GlobalProtocol 1 Unit Bool Unit Unit (Inside ({false} : Set Bool) (fun _ : Bool => Bool)) :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle
      | .inl (_, _) => pure (some false)
      | .inr _ => pure () }

/-- Outer hybrid protocol on `E` reading the protected flag at position `i : E`. When `i = false`
(`¬ Disjoint {false} E`), this observes `tagWriteProto`'s flag write. -/
@[expose] def tagReadHybrid (E : Set Bool) (i : E) :
    GlobalHybridProtocol 1 Unit Bool Unit Unit Unit Bool (Inside E (fun _ : Bool => Bool)) :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle
      | .inl (p, _) => StateT.lift (do
          let _ ← ProbOracleComp.query
            (spec := partySpec 1 Unit Bool ⊕ₒ Inside E (fun _ : Bool => Bool)) (.inl (p, ()))
          let flg ← ProbOracleComp.query
            (spec := partySpec 1 Unit Bool ⊕ₒ Inside E (fun _ : Bool => Bool)) (.inr (i, false))
          return some flg)
      | .inr _ => pure () }

/-- Every activation of `tagReadHybrid E i` makes at most `2` external calls (`1` party query
and `1` setup read). -/
theorem tagReadHybrid_isBounded (E : Set Bool) (i : E) (κ : ℕ) (C : Finset (Fin 1)) :
    (tagReadHybrid E i κ C).IsBounded 2 := by
  refine ⟨.pure _ _, ?_⟩
  rintro (⟨p, _⟩ | _) s
  · dsimp only [tagReadHybrid]
    erw [StateT.run_lift]
    exact (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0
  · exact .pure _ _

/-- Against `outside {false} (fun _ => none) C`, `tagWriteProto` and `tagIdleProto` are `0`-error
indistinguishable (`AuthEmulatesDummyWithin`): position `false` is unowned (`fun _ => none`), so
no caller in `outside {false} (fun _ => none) C` can query `.component false` or observe the
updated flag bit. -/
theorem authEmulatesDummyWithin_tagWrite_tagIdle :
    AuthEmulatesDummyWithin tagFlagSetup (fun _ => none) tagWriteProto tagIdleProto 1
      (fun _ _ => 0) := by
  refine ⟨fun κ C => gDummyAdversary 1 _ _ _ κ C,
    fun κ C => gDummyAdversary_polyBounded 1 _ _ _ κ C, fun C Z _ _ κ z => ?_⟩
  let M₁ := (shareRight (routeCorrupt C (bindTarget (B := Stamped Bool (fun _ : Bool => Bool))
    (inside ({false} : Set Bool)) tagWriteProto κ C))).comp (tagFlagSetup κ)
  let M₂ := (shareRight (routeCorrupt C (bindTarget (B := Stamped Bool (fun _ : Bool => Bool))
    (inside ({false} : Set Bool)) tagIdleProto κ C))).comp (tagFlagSetup κ)
  let prog := bindEnv (B := Stamped Bool (fun _ : Bool => Bool))
    (install (outside ({false} : Set Bool) (fun _ => none) C)) Z κ z
  have hrun : M₁.run prog = M₂.run prog := by
    have hlink (M : Machine OracleSpec.empty _) (s₀ : M.State) (hi : M.init = pure s₀) :
        M.link prog = (M.runFrom prog s₀ >>= fun x => pure x.1) := by
      rw [Machine.link, hi, ProbOracleComp.sample_pure, pure_bind, bind_pure_comp]
    rw [Machine.run, Machine.run, hlink M₁ ((), false) (by simp [M₁, Machine.comp, shareRight,
        routeCorrupt, bindTarget, tagWriteProto, tagFlagSetup]), hlink M₂ ((), false) (by simp [M₂,
        Machine.comp, shareRight, routeCorrupt, bindTarget, tagIdleProto, tagFlagSetup])]
    congr 1
    have hr := queriesSatisfy_rename (B := Stamped Bool (fun _ : Bool => Bool))
      (L := execSpec 1 Unit Bool (RoutedNetQ 1 Unit Unit) (RoutedNetR Bool Unit))
      (install (outside ({false} : Set Bool) (fun _ => none) C)) (Z κ z)
    refine Machine.runFrom_intertwine M₁ M₂ _ (fun _ _ => True) prog hr ((), false) ((), false)
      trivial (fun x => pure x.1) (fun x => pure x.1) (fun _ _ _ _ => rfl) ?_
    rintro ((⟨i, _⟩ | ⟨i, _⟩ | _) | r) ⟨_, _⟩ ⟨_, _⟩ k₁ k₂ hq _ hk
    · by_cases hi : i ∈ C <;>
        uc_norm [M₁, M₂, Machine.comp, shareRight, routeCorrupt, bindTarget, tagWriteProto,
          tagIdleProto, tagFlagSetup, inside, StateT.run, StateT.lift, StateT.map_apply,
          StateT.bind_apply, StateT.pure_apply, ProbOracleComp.simulate_bind,
          ProbOracleComp.simulate_query, ProbOracleComp.simulate_map,
          ProbOracleComp.simulate_pure, ↓reduceIte, hi] <;> exact hk _ _ _ trivial
    · by_cases hi : i ∈ C <;> (
        simp only [M₁, M₂, Machine.comp, shareRight, routeCorrupt, routeNet, hi, ↓reduceIte,
          StateT.run_map]
        uc_norm [bindTarget, tagWriteProto, tagIdleProto, tagFlagSetup, inside, StateT.run,
          StateT.lift, StateT.bind_apply, StateT.pure_apply, ProbOracleComp.simulate_bind,
          ProbOracleComp.simulate_query, ProbOracleComp.simulate_map,
          ProbOracleComp.simulate_pure]) <;> exact hk _ _ _ trivial
    · uc_norm [M₁, M₂, Machine.comp, shareRight, routeCorrupt, routeNet, bindTarget,
        tagWriteProto, tagIdleProto, tagFlagSetup, StateT.run, StateT.lift, StateT.map_apply,
        StateT.bind_apply, StateT.pure_apply, ProbOracleComp.simulate_pure]
      exact hk _ _ _ trivial
    · obtain ⟨⟨⟨c, hc⟩, hw⟩, rfl⟩ := hq
      have hne : c ≠ .component false := fun heq => absurd (heq ▸ hc) (by simp [outside])
      uc_norm [M₁, M₂, Machine.comp, shareRight, tagFlagSetup, install, StateT.run, StateT.lift,
        ↓reduceIte, hne]
      exact hk _ _ _ trivial
  erw [routeAccess_gDummyAdversary (B := fun _ : Bool => Bool) {false} (fun _ => none), gAdvantage,
    gExec_dummyAdversary, gExec_dummyAdversary, ← Machine.run_comp, ← Machine.run_comp, hrun,
    Game.advantage_self]

private def tagReadEnv :
    GlobalEnvironment 1 Unit Bool
      (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit))
      (Inside (outside (({false} : Set Bool) ∪ {false}) (fun _ => (none : Option (Fin 1))) ∅)
        (fun _ : Bool => Bool)) :=
  fun _ _ => do
    let out ← ProbOracleComp.query
      (spec := execSpec 1 Unit Bool _ _ ⊕ₒ
        Inside (outside (({false} : Set Bool) ∪ {false}) (fun _ => (none : Option (Fin 1))) ∅)
          (fun _ : Bool => Bool))
      (Sum.inl (Sum.inl ((0 : Fin 1), ())))
    return out.getD false

private theorem tagReadEnv_withinCalls (κ : ℕ) :
    authWithinCalls (fun _ => (none : Option (Fin 1))) κ 1 (⟨∅, tagReadEnv, []⟩ :
      AuthTest 1 Unit Bool
        (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
        (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit))
        (fun _ : Bool => Bool) (({false} : Set Bool) ∪ {false})
        (fun _ => (none : Option (Fin 1)))) :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)

private theorem eval_tagReadEnv_of (κ : ℕ)
    (M : Machine OracleSpec.empty
      (execSpec 1 Unit Bool (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
        (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)) ⊕ₒ
        Stamped Bool (fun _ : Bool => Bool)))
    {S0 : Type} (initComp : ProbComp S0) (mk : S0 → M.State) (b : Bool)
    (hi : M.init = (initComp >>= fun s => pure (mk s)))
    (hq : ∀ s, ∃ s', (M.handle (Sum.inl (Sum.inl ((0 : Fin 1), ())))).run (mk s) =
      pure (some b, s')) :
    (M.run (bindEnv (B := Stamped Bool (fun _ : Bool => Bool))
      (install (outside (({false} : Set Bool) ∪ {false}) (fun _ => (none : Option (Fin 1))) ∅))
      tagReadEnv κ [])).eval = PMF.pure b := by
  rw [Machine.eval_run_eq_bind_closeEval, hi]
  dsimp only [bindEnv, tagReadEnv, GlobalPort.rename]
  simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
    ProbOracleComp.simulate_pure, onRight, install]
  uc_norm
  rw [← PMF.bind_const initComp.eval (PMF.pure b)]
  congr 1
  funext s
  obtain ⟨s', hs'⟩ := hq s
  erw [hs']
  uc_norm [Option.getD_some]

/-- **Sharpness of `Disjoint D E` in `authCompose_*`:** although `tagWriteProto` and `tagIdleProto`
are `0`-indistinguishable under `{false}` (`authEmulatesDummyWithin_tagWrite_tagIdle`), composing
with `tagReadHybrid {false} ⟨false, rfl⟩` (which has call budget `2` by `tagReadHybrid_isBounded`,
violating only `Disjoint D E`) enables a `1`-query test to distinguish every simulator `S` with
advantage `1`, refuting `ε κ 1 < 1`. -/
theorem not_authCompose_indistinguishableWithin_overlap
    (S : GlobalAdversary 1
      (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit))
      (RoutedNetQ 1 Unit (Unit ⊕ RoutedNetQ 1 Unit Unit))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit))
      (Stamped Bool (fun _ : Bool => Bool)))
    {ε : ℕ → ℕ → ℝ≥0} (κ : ℕ) (hε : ε κ 1 < 1) :
    ¬ Game.IndistinguishableWithin
      (authDummyGame (fun _ => (none : Option (Fin 1))) tagFlagSetup
        (GlobalPort.compose (tagReadHybrid {false} ⟨false, rfl⟩) tagWriteProto))
      (authGame (fun _ => (none : Option (Fin 1))) tagFlagSetup
        (GlobalPort.compose (tagReadHybrid {false} ⟨false, rfl⟩) tagIdleProto) S)
      (authWithinCalls (fun _ => (none : Option (Fin 1)))) ε := by
  intro hInd
  have hle := hInd κ 1 ⟨∅, tagReadEnv, []⟩ (tagReadEnv_withinCalls κ)
  have hreal : authDummyGame (fun _ => (none : Option (Fin 1))) tagFlagSetup
      (GlobalPort.compose (tagReadHybrid {false} ⟨false, rfl⟩) tagWriteProto)
      ⟨∅, tagReadEnv, []⟩ κ = PMF.pure true := by
    let M₁ := gExecMachine tagFlagSetup (bindTarget (inside (({false} : Set Bool) ∪ {false}))
      (GlobalPort.compose (tagReadHybrid {false} ⟨false, rfl⟩) tagWriteProto))
      (gDummyAdversary 1 _ _ _) κ ∅
    dsimp only [authDummyGame, authGame, gGame, GlobalExec]
    exact eval_tagReadEnv_of κ M₁ (pure ()) (fun _ => (((), (), ()), false)) true
      (by simp [M₁, gExecMachine, Machine.comp, shareRight, routeCorrupt, gLiftAdversary,
        gDummyAdversary, bindTarget, GlobalPort.compose, gCompose, gHybridWrap, hybridWrapWith,
        bindOuter, tagReadHybrid, tagWriteProto, tagFlagSetup, StateT.run])
      (fun _ => ⟨(((), (), ()), true), by
        uc_norm [M₁, gExecMachine, Machine.comp, gLiftAdversary, gDummyAdversary, shareRight,
          routeCorrupt, routeNet, bindTarget, GlobalPort.compose, gCompose, gHybridWrap,
          hybridWrapWith, bindOuter, GlobalPort.rename, onRight, liftPartyWithG, tagReadHybrid,
          tagWriteProto, tagFlagSetup, inside, OracleComp.sumHandler, OracleComp.interpret_bind,
          OracleComp.interpret_query, OracleComp.interpret_map, OracleComp.interpret_pure,
          ProbOracleComp.interpret_query, ProbOracleComp.interpret_sample, StateT.run, StateT.lift,
          StateT.map_apply, StateT.bind_apply, StateT.pure_apply, Finset.notMem_empty, ↓reduceIte,
          ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ProbOracleComp.simulate_map,
          ProbOracleComp.simulate_pure, Equiv.prodAssoc_apply]⟩)
  have hideal : authGame (fun _ => (none : Option (Fin 1))) tagFlagSetup
      (GlobalPort.compose (tagReadHybrid {false} ⟨false, rfl⟩) tagIdleProto) S
      ⟨∅, tagReadEnv, []⟩ κ = PMF.pure false := by
    let M₂ := gExecMachine tagFlagSetup (bindTarget (inside (({false} : Set Bool) ∪ {false}))
      (GlobalPort.compose (tagReadHybrid {false} ⟨false, rfl⟩) tagIdleProto)) S κ ∅
    dsimp only [authGame, gGame, GlobalExec]
    exact eval_tagReadEnv_of κ M₂ (S κ ∅).init (fun sS => ((sS, ((), ())), false)) false
      (by simp [M₂, gExecMachine, Machine.comp, shareRight, routeCorrupt, gLiftAdversary,
        bindTarget, GlobalPort.compose, gCompose, gHybridWrap, hybridWrapWith, bindOuter,
        tagReadHybrid, tagIdleProto, tagFlagSetup, StateT.run])
      (fun sS => ⟨((sS, ((), ())), false), by
        uc_norm [M₂, gExecMachine, Machine.comp, gLiftAdversary, shareRight, routeCorrupt, routeNet,
          bindTarget, GlobalPort.compose, gCompose, gHybridWrap, hybridWrapWith, bindOuter,
          GlobalPort.rename, onRight, liftPartyWithG, tagReadHybrid, tagIdleProto, tagFlagSetup,
          inside, OracleComp.sumHandler, OracleComp.interpret_bind, OracleComp.interpret_query,
          OracleComp.interpret_map, OracleComp.interpret_pure, ProbOracleComp.interpret_query,
          ProbOracleComp.interpret_sample, StateT.run, StateT.lift, StateT.map_apply,
          StateT.bind_apply, StateT.pure_apply, Finset.notMem_empty, ↓reduceIte,
          Bool.false_eq_true, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
          ProbOracleComp.simulate_map, ProbOracleComp.simulate_pure, Equiv.prodAssoc_apply]⟩)
  rw [hreal, hideal, Game.advantage_pure_of_ne Bool.false_ne_true.symm] at hle
  exact not_lt_of_ge hle hε

end Cslib.Crypto.Protocols.UC.GlobalPort
