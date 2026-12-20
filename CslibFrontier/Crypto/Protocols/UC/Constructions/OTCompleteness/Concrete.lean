/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW
public import CslibFrontier.Crypto.Protocols.UC.DynamicMultiSessionConcrete
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Support

/-!
# Concrete UC Security, Modular Composition, and Separation Bounds for `fAuthGMW`-Hybrid GMW

This module equips `CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW`
(`#1212`) with concrete `Game.IndistinguishableWithin` security bounds, modular inner and outer
single- and dynamic multi-session UC composition transfers, call-budgeted honest-execution
completeness, and sharp concrete separations (`#11047`). These concrete bounds and separations
are original library infrastructure (no cited theorem endpoint).

## Model and scope

* **Statistical, call-bounded, static-corruption, pull-only UC port model (`#6043`, `#11047`):**
  `Machine.IsBounded` and `ucWithinCalls` (`OracleComp.IsQueryBounded`) charge `1` per external
  oracle query and per private coin sample while leaving local computation, wire state size, and
  message lengths unbounded. No equivalence to interactive Turing machine PPT UC ([Canetti2020])
  or word-port computational emulation is claimed; the OT-hybrid realization of `fAuthGMW` remains
  open under `#1212`.
* **Concrete `0`-error realization & simulator overhead:** `maliciousGMWAuthProtocol n wIn wOut C`
  realizes `fsfe (MPC.circuitFunctionality n wIn wOut C)` against both `dummyAdversary`
  (`maliciousGMWAuth_dummy_indistinguishableWithin`) and arbitrary adversaries `A` via `compSim`
  (`maliciousGMWAuth_indistinguishableWithin`), unconditionally with error `0` over arbitrary
  `{Resource : Type*}` and `Within`, yielding `RealizesWithin` with simulator overhead
  `Polynomial.X * Polynomial.C (n + 3) + Polynomial.C (n + 2)` (`maliciousGMWAuth_realizesWithin`).
* **Modular inner (`#1212`) & outer (`#11047`) composition:** instantiating `fAuthGMW` inside
  `maliciousGMWAuthHybrid` with any `εAuth`-realizing protocol `πAuth` composes with absorbed
  call budget `ucAbsorbBound _ (gmwHybridBudget n wIn wOut C)` and concrete simulator budget
  `ucCompSimBound (n + 2) (qAuth κ + 1)`
  (`maliciousGMWAuth_compose_auth_dummy_indistinguishableWithin`,
  `maliciousGMWAuth_compose_auth_indistinguishableWithin`). Outer single-session `UC.compose` and
  dynamic multi-session `composeDyn` preserve `0` distinguishing error unconditionally or under
  explicit router/adversary call budgets.
* **Sharp boundaries (`= 1` separations):**
  1. `gmwAbortEnv` (`2` calls, `0` private samples) triggers an honest-party abort that any
     `0`-external-query simulator misses (`advantage = 1`), refuting zero-overhead dummy-adversary
     emulation (`not_emulatesDummyWithin_maliciousGMWAuth_overhead_zero`).
  2. `maliciousGMWAuthHonestEnv` has explicit concrete query budget
     `n + (gmwWireSpec n wIn wOut C).length + (gmwPartyOpenWires n wIn wOut C target).length + 1`
     (`maliciousGMWAuthHonestEnv_isQueryBounded`) and separates `maliciousGMWAuthProtocol` with
     advantage `1` against every unbounded simulator whenever a candidate `fsfe g` disagrees with
     `MPC.circuitFunctionality n wIn wOut C` on `(x, target)`
     (`not_realizes_maliciousGMWAuth_wrongSFE`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.gmwAbortEnv`: explicit `2`-call abort-probing UC environment.

## Main results

* `Cslib.Crypto.Protocols.UC.maliciousGMWAuth_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuth_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuth_realizesWithin`: concrete `0`-error UC realization
  with explicit simulator call-overhead polynomial `Polynomial.X * Polynomial.C (n + 3) +
  Polynomial.C (n + 2)`.
* `Cslib.Crypto.Protocols.UC.maliciousGMWAuth_compose_auth_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuth_compose_auth_indistinguishableWithin`: modular
  subroutine instantiation of `fAuthGMW` inside `maliciousGMWAuthHybrid` with concrete absorbed
  and simulator call budgets (`#1212` bridge).
* `Cslib.Crypto.Protocols.UC.maliciousGMWAuth_compose_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuth_composeDyn_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuth_composeDyn_indistinguishableWithin`: outer
  single-session `UC.compose` and dynamic multi-session `composeDyn` `0`-error concrete transfers.
* `Cslib.Crypto.Protocols.UC.gmwAbortEnv_withinCalls`,
  `Cslib.Crypto.Protocols.UC.eval_exec_gmwAbortEnv_real`,
  `Cslib.Crypto.Protocols.UC.eval_exec_gmwAbortEnv_ideal_zero`,
  `Cslib.Crypto.Protocols.UC.advantage_gmwAbortEnv_zeroCall_eq_one`,
  `Cslib.Crypto.Protocols.UC.not_indistinguishableWithin_maliciousGMWAuth_zeroCall`,
  `Cslib.Crypto.Protocols.UC.not_emulatesDummyWithin_maliciousGMWAuth_overhead_zero`: `2`-call abort
  separation and zero-simulator-overhead impossibility.
* `Cslib.Crypto.Protocols.UC.advantage_maliciousGMWAuth_wrongSFE_eq_one`,
  `Cslib.Crypto.Protocols.UC.not_indistinguishableWithin_maliciousGMWAuth_wrongSFE`,
  `Cslib.Crypto.Protocols.UC.not_realizes_maliciousGMWAuth_wrongSFE`: `= 1` wrong-circuit
  separation against all unbounded simulators.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.1: UC realization
  and modular composition.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3
  (printed pp. 1043–1044): ideal SFE specification adapted by `fsfe`.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707): multi-party Boolean circuit evaluation.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability
open scoped NNReal

/-! ### Concrete `0`-error UC realization of `fsfe` -/

/-- Exact (`0`-error) concrete UC indistinguishability of `maliciousGMWAuthProtocol n wIn wOut C`
against `dummyAdversary` from `fsfe (MPC.circuitFunctionality n wIn wOut C)` with
`maliciousGMWAuthSim`, uniformly over arbitrary `{Resource : Type*}` and `Within`. -/
theorem maliciousGMWAuth_dummy_indistinguishableWithin (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Resource : Type*}
    (Within : ℕ → Resource →
      UCTest n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
        (GMWAuthRealQ n wIn) (GMWAuthRealR n wOut) → Prop) :
    Game.IndistinguishableWithin
      (ucDummyGame (maliciousGMWAuthProtocol n wIn wOut C))
      (ucGame (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
        (maliciousGMWAuthSim n wIn wOut C))
      Within (fun _ _ => 0) := by
  intro κ _ test _
  change Game.advantage
    (exec (maliciousGMWAuthProtocol n wIn wOut C) (dummyAdversary n _ _)
      test.corrupted test.env κ test.aux).eval
    (exec (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
      (maliciousGMWAuthSim n wIn wOut C)
      test.corrupted test.env κ test.aux).eval ≤ 0
  rw [exec_maliciousGMWAuth_eq C test.corrupted test.env κ test.aux, Game.advantage_self]

/-- Unconditional concrete UC indistinguishability (`0` error) for any adversary `A` via black-box
simulator `compSim (maliciousGMWAuthSim n wIn wOut C) A`, uniformly over arbitrary
`{Resource : Type*}` and `Within` (with no call-budget premise on `A`). -/
theorem maliciousGMWAuth_indistinguishableWithin (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {AdvQ AdvR : Type} {Resource : Type*}
    (A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR n)) AdvQ AdvR)
    (Within : ℕ → Resource →
      UCTest n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) AdvQ AdvR → Prop) :
    Game.IndistinguishableWithin
      (ucGame (maliciousGMWAuthProtocol n wIn wOut C) A)
      (ucGame (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
        (compSim (maliciousGMWAuthSim n wIn wOut C) A))
      Within (fun _ _ => 0) :=
  compSim_indistinguishableWithin_of_transfer (mapRes := fun _ r => r) A
    (fun _ _ _ _ => trivial)
    (maliciousGMWAuth_dummy_indistinguishableWithin n wIn wOut C
      (fun _ (_ : Resource) _ => True))

/-- Concrete UC realization of `fsfe (MPC.circuitFunctionality n wIn wOut C)` by
`maliciousGMWAuthProtocol n wIn wOut C` with simulator overhead polynomial
`Polynomial.X * Polynomial.C (n + 3) + Polynomial.C (n + 2)` and `0` distinguishing error. -/
theorem maliciousGMWAuth_realizesWithin (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    RealizesWithin (maliciousGMWAuthProtocol n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C))
      (Polynomial.X * Polynomial.C (n + 3) + Polynomial.C (n + 2)) (fun _ _ _ => 0) := by
  have hpoly : Polynomial.X * Polynomial.C (n + 3) + Polynomial.C (n + 2) =
      compSimPoly (Polynomial.C (n + 2)) := by
    rw [compSimPoly, show n + 3 = (n + 2) + 1 by omega, Polynomial.C_add, Polynomial.C_1]
  rw [hpoly]
  exact (emulatesDummyWithin_of_game (maliciousGMWAuthSim_polyBounded n wIn wOut C)
    (maliciousGMWAuth_dummy_indistinguishableWithin n wIn wOut C ucWithinCalls)).emulatesWithin

/-! ### Modular concrete composition: inner `fAuthGMW` substitution and outer composition -/

/-- Modular subroutine instantiation (`#1212` bridge, dummy adversary): replacing `fAuthGMW` inside
`maliciousGMWAuthHybrid n wIn wOut C` with any protocol `πAuth` that concretely realizes
`fAuthGMW n (gmwCap n wIn wOut C)` within `εAuth` via simulator `SAuth` (budget `qAuth κ`)
yields the composed simulator `compSim (maliciousGMWAuthSim n wIn wOut C) (hybridSim SAuth)`
with per-activation call budget `ucCompSimBound (n + 2) (qAuth κ + 1)` and error
`εAuth κ (ucAbsorbBound (qZ κ r) (gmwHybridBudget n wIn wOut C))` over arbitrary
`{Resource : Type*}` and `Within`. -/
theorem maliciousGMWAuth_compose_auth_dummy_indistinguishableWithin (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {NAuthQ NAuthR : Type} {Resource : Type*}
    (πAuth : Protocol n (AuthGMWInput n) AuthGMWOutput NAuthQ NAuthR)
    (SAuth : Adversary n (RoutedNetQ n (AuthGMWInput n) NAuthQ)
      (RoutedNetR AuthGMWOutput NAuthR)
      (RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (RoutedNetR AuthGMWOutput (AuthGMWBackR n)))
    {qAuth : ℕ → ℕ} {εAuth : ℕ → ℕ → ℝ≥0}
    (hSAuth : ∀ κ Cset, (SAuth κ Cset).IsBounded (qAuth κ))
    (hAuth : Game.IndistinguishableWithin (ucDummyGame πAuth)
      (ucGame (fAuthGMW n (gmwCap n wIn wOut C)).toProtocol SAuth) ucWithinCalls εAuth)
    (Within : ℕ → Resource →
      UCTest n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
        (RoutedNetQ n (SFEInput (BitString wIn))
          (Unit ⊕ RoutedNetQ n (AuthGMWInput n) NAuthQ))
        (RoutedNetR (SFEOutput (BitString wOut))
          (Unit ⊕ RoutedNetR AuthGMWOutput NAuthR)) → Prop)
    (qZ : ℕ → Resource → ℕ)
    (hW : ∀ κ r test, Within κ r test → ucWithinCalls κ (qZ κ r) test) :
    (∀ κ Cset, ((compSim (maliciousGMWAuthSim n wIn wOut C) (hybridSim SAuth)) κ Cset).IsBounded
      (ucCompSimBound (n + 2) (qAuth κ + 1))) ∧
      Game.IndistinguishableWithin
        (ucDummyGame (compose (maliciousGMWAuthHybrid n wIn wOut C) πAuth))
        (ucGame (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
          (compSim (maliciousGMWAuthSim n wIn wOut C) (hybridSim SAuth)))
        Within (fun κ r => εAuth κ (ucAbsorbBound (qZ κ r) (gmwHybridBudget n wIn wOut C))) := by
  refine ⟨fun κ Cset => (hybridSim_isBounded_at (hSAuth κ Cset)).comp
    (by simpa only [Polynomial.eval_C] using
      maliciousGMWAuthSim_polyBounded n wIn wOut C κ Cset), ?_⟩
  have hHyb : ∀ κ Cset,
      (maliciousGMWAuthHybrid n wIn wOut C κ Cset).IsBounded (gmwHybridBudget n wIn wOut C) :=
    fun κ Cset => by
      simpa only [Polynomial.eval_C] using maliciousGMWAuthHybrid_polyBounded n wIn wOut C κ Cset
  have h1 := (compose_dummy_indistinguishableWithin hHyb hAuth).of_within qZ hW
  have h2 := maliciousGMWAuth_indistinguishableWithin n wIn wOut C (hybridSim SAuth) Within
  simpa only [add_zero] using h1.trans h2

/-- Modular subroutine instantiation against an arbitrary adversary `A` of call budget `qA κ`:
compiling the dummy simulator of `maliciousGMWAuth_compose_auth_dummy_indistinguishableWithin`
via `compSim` yields call budget `ucCompSimBound (ucCompSimBound (n + 2) (qAuth κ + 1)) (qA κ)`
and error `εAuth κ (ucAbsorbBound (ucAbsorbBound qZ (qA κ)) (gmwHybridBudget n wIn wOut C))`
under `ucWithinCalls`. -/
theorem maliciousGMWAuth_compose_auth_indistinguishableWithin (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {NAuthQ NAuthR AdvQ AdvR : Type}
    (πAuth : Protocol n (AuthGMWInput n) AuthGMWOutput NAuthQ NAuthR)
    (SAuth : Adversary n (RoutedNetQ n (AuthGMWInput n) NAuthQ)
      (RoutedNetR AuthGMWOutput NAuthR)
      (RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (RoutedNetR AuthGMWOutput (AuthGMWBackR n)))
    {qAuth qA : ℕ → ℕ} {εAuth : ℕ → ℕ → ℝ≥0}
    (hSAuth : ∀ κ Cset, (SAuth κ Cset).IsBounded (qAuth κ))
    (hAuth : Game.IndistinguishableWithin (ucDummyGame πAuth)
      (ucGame (fAuthGMW n (gmwCap n wIn wOut C)).toProtocol SAuth) ucWithinCalls εAuth)
    (A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ RoutedNetQ n (AuthGMWInput n) NAuthQ)
      (Unit ⊕ RoutedNetR AuthGMWOutput NAuthR) AdvQ AdvR)
    (hA : ∀ κ Cset, (A κ Cset).IsBounded (qA κ)) :
    (∀ κ Cset, ((compSim (compSim (maliciousGMWAuthSim n wIn wOut C) (hybridSim SAuth)) A) κ
        Cset).IsBounded (ucCompSimBound (ucCompSimBound (n + 2) (qAuth κ + 1)) (qA κ))) ∧
      Game.IndistinguishableWithin
        (ucGame (compose (maliciousGMWAuthHybrid n wIn wOut C) πAuth) A)
        (ucGame (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
          (compSim (compSim (maliciousGMWAuthSim n wIn wOut C) (hybridSim SAuth)) A))
        ucWithinCalls
        (fun κ qZ => εAuth κ
          (ucAbsorbBound (ucAbsorbBound qZ (qA κ)) (gmwHybridBudget n wIn wOut C))) := by
  obtain ⟨hSD, hIndD⟩ := maliciousGMWAuth_compose_auth_dummy_indistinguishableWithin n wIn wOut C
    πAuth SAuth hSAuth hAuth ucWithinCalls (fun _ q => q) (fun _ _ _ h => h)
  exact compSim_indistinguishableWithin hSD hIndD A hA

/-- Unconditional (`0`-error) concrete single-session `UC.compose` transfer for
`maliciousGMWAuthProtocol n wIn wOut C`: replacing it inside any outer hybrid `ρ` against any
adversary `A` yields `0` distinguishing error over arbitrary `{Resource : Type*}` and `Within`,
requiring no call budget on `ρ` or `A`. -/
theorem maliciousGMWAuth_compose_indistinguishableWithin (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {In Out NetQ NetR AdvQ AdvR : Type} {Resource : Type*}
    (ρ : HybridProtocol n In Out NetQ NetR
      (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)))
    (A : ExecAdversary n In Out (NetQ ⊕ GMWAuthRealQ n wIn)
      (NetR ⊕ GMWAuthRealR n wOut) AdvQ AdvR)
    (Within : ℕ → Resource → UCTest n In Out AdvQ AdvR → Prop) :
    Game.IndistinguishableWithin
      (ucGame (UC.compose ρ (maliciousGMWAuthProtocol n wIn wOut C)) A)
      (ucGame (UC.compose ρ (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol)
        (compSim (hybridSim (maliciousGMWAuthSim n wIn wOut C)) A))
      Within (fun _ _ => 0) :=
  compose_indistinguishableWithin_of_transfer (mapRes := fun _ r => r) A (fun _ _ _ _ => trivial)
    (maliciousGMWAuth_dummy_indistinguishableWithin n wIn wOut C
      (fun _ (_ : Resource) _ => True))

/-- Dynamic multi-session (`composeDyn`) concrete realization (`0` error) over `[DecidableEq SID]`
against `dummyAdversary` under `StaticDynRouterWithin ρ`, requiring no call-budget bound on `ρ`. -/
theorem maliciousGMWAuth_composeDyn_dummy_indistinguishableWithin (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {SID In Out NetQ NetR : Type} [DecidableEq SID]
    (ρ : DynHybridProtocol SID n In Out NetQ NetR
      (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))) :
    Game.IndistinguishableWithin
      (ucDummyGame (composeDyn ρ (maliciousGMWAuthProtocol n wIn wOut C)))
      (ucGame (composeDyn ρ (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol)
        (dynHybridSim (maliciousGMWAuthSim n wIn wOut C)))
      (StaticDynRouterWithin ρ) (fun _ _ => 0) := by
  intro κ b test hb
  refine (advantage_composeDyn_le_sum ρ _ _ _ test.corrupted test.env κ test.aux hb).trans ?_
  simp only [advantage, exec_maliciousGMWAuth_eq, Game.advantage_self, Finset.sum_const_zero,
    le_rfl]

/-- Dynamic multi-session (`composeDyn`) concrete realization against any adversary `A` of call
budget `qA κ` and outer dynamic hybrid `ρ` of call budget `qρ κ` under `ucWithinCalls`, with
simulator call budget `ucCompSimBound (2 * (n + 2) + 1) (qA κ)` and `0` distinguishing error. -/
theorem maliciousGMWAuth_composeDyn_indistinguishableWithin (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {SID In Out NetQ NetR AdvQ AdvR : Type} [DecidableEq SID]
    (ρ : DynHybridProtocol SID n In Out NetQ NetR
      (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)))
    (A : ExecAdversary n In Out
      (DynNetQ SID NetQ (GMWAuthRealQ n wIn)) (NetR ⊕ GMWAuthRealR n wOut) AdvQ AdvR)
    {qρ qA : ℕ → ℕ}
    (hρ : ∀ κ Cset, (ρ κ Cset).IsBounded (qρ κ))
    (hA : ∀ κ Cset, (A κ Cset).IsBounded (qA κ)) :
    (∀ κ Cset, ((compSim (dynHybridSim (maliciousGMWAuthSim n wIn wOut C)) A) κ Cset).IsBounded
      (ucCompSimBound (2 * (n + 2) + 1) (qA κ))) ∧
      Game.IndistinguishableWithin
        (ucGame (composeDyn ρ (maliciousGMWAuthProtocol n wIn wOut C)) A)
        (ucGame (composeDyn ρ (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol)
          (compSim (dynHybridSim (maliciousGMWAuthSim n wIn wOut C)) A))
        ucWithinCalls (fun _ _ => 0) := by
  have hS : ∀ κ Cset, ((dynHybridSim (maliciousGMWAuthSim n wIn wOut C)) κ Cset).IsBounded
      (2 * (n + 2) + 1) := fun κ Cset => by
    have h := dynHybridSim_polyBounded (SID := SID) (In := In) (Out := Out)
      (NetQ := NetQ) (NetR := NetR) (maliciousGMWAuthSim_polyBounded n wIn wOut C) κ Cset
    simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_one, Polynomial.eval_C] using h
  refine ⟨fun κ Cset => (hA κ Cset).comp (hS κ Cset), ?_⟩
  have hDummy : Game.IndistinguishableWithin
      (ucDummyGame (composeDyn ρ (maliciousGMWAuthProtocol n wIn wOut C)))
      (ucGame (composeDyn ρ (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol)
        (dynHybridSim (maliciousGMWAuthSim n wIn wOut C)))
      ucWithinCalls (fun _ _ => 0) := fun κ qZ test hZ =>
    maliciousGMWAuth_composeDyn_dummy_indistinguishableWithin n wIn wOut C ρ κ
      (ucAbsorbBound qZ (qρ κ)) test
      (isQueryBounded_absorbDynHybrid_concrete test.corrupted (hρ κ test.corrupted) hZ)
  exact compSim_indistinguishableWithin_of_dummy hDummy A hA

/-! ### `2`-call abort separation and zero-overhead impossibility -/

/-- Explicit `2`-call UC environment probing adversarial abort on honest party `i`: the backdoor
invokes `AuthGMWBackQ.abort` and party `i` polls for `some .aborted`. -/
@[expose] def gmwAbortEnv (n wIn wOut : ℕ) (i : Fin n) :
    Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (GMWAuthRealQ n wIn) (GMWAuthRealR n wOut) := fun _ _ => do
  let _ ← queryAdv (Sum.inr (Sum.inr (Sum.inr AuthGMWBackQ.abort)))
  let out ← queryParty i .query
  return decide (out = some .aborted)

/-- `gmwAbortEnv` satisfies `ucWithinCalls κ q` whenever `2 ≤ q`. -/
theorem gmwAbortEnv_withinCalls {n wIn wOut : ℕ} (Cset : Finset (Fin n)) (i : Fin n)
    (aux : List Bool) {κ q : ℕ} (hq : 2 ≤ q) :
    ucWithinCalls κ q ⟨Cset, gmwAbortEnv n wIn wOut i, aux⟩ := by
  dsimp only [ucWithinCalls, gmwAbortEnv, queryParty, queryAdv]
  refine (OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query _) fun _ =>
    OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query _) fun _ =>
    OracleComp.IsCostBounded.pure _ 0).mono ?_
  omega

/-- Against `maliciousGMWAuthProtocol` and `dummyAdversary`, `gmwAbortEnv n wIn wOut i` succeeds
with probability `1` for every static coalition `Cset` avoiding `i`. -/
theorem eval_exec_gmwAbortEnv_real {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Cset : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ Cset) (κ : ℕ) (z : List Bool) :
    (exec (maliciousGMWAuthProtocol n wIn wOut C) (dummyAdversary n _ _) Cset
      (gmwAbortEnv n wIn wOut i) κ z).eval = PMF.pure true := by
  have hne : Cset ≠ Finset.univ := fun h => hi (h ▸ Finset.mem_univ i)
  rw [exec_maliciousGMWAuth_eq C Cset (gmwAbortEnv n wIn wOut i) κ z]
  dsimp only [exec, Machine.run, Machine.link, gmwAbortEnv, queryParty, queryAdv]
  uc_norm [gmwIdealMachine_init]
  refine (congrArg (fun p => (Machine.closeProgram p).eval.bind _)
    (gmwIdealMachine_handle_abort C κ hne _ _)).trans ?_
  uc_norm
  refine (congrArg (fun p => (Machine.closeProgram p).eval.bind _)
    (gmwIdealMachine_handle_inl_notMem C κ Cset hi _ _ _)).trans ?_
  uc_norm [SFEState.input, SFEState.partyOutput, Bool.false_eq_true, ↓reduceIte]

/-- Against `fsfe f`, any simulator `S` whose activations at `(κ, Cset)` make `0` external
network queries (even with arbitrary private coins) fails `gmwAbortEnv n wIn wOut i` with
probability `1` (`eval = PMF.pure false`). -/
theorem eval_exec_gmwAbortEnv_ideal_zero {n wIn wOut : ℕ}
    (f : (Fin n → BitString wIn) → (Fin n → BitString wOut))
    (S : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (SFEBackdoor n) (SFEBackdoorReply n) (GMWAuthRealQ n wIn) (GMWAuthRealR n wOut))
    {Cset : Finset (Fin n)} {i : Fin n}
    {κ : ℕ} (h0 : ∀ q sS, ProbOracleComp.IsQueryBounded (((S κ Cset).handle q).run sS) 0)
    (z : List Bool) :
    (exec (fsfe f).toProtocol S Cset (gmwAbortEnv n wIn wOut i) κ z).eval = PMF.pure false := by
  let M := execMachine (fsfe f).toProtocol S κ Cset
  rw [exec, Machine.eval_run_eq_bind_closeEval]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨sA₀, sP₀⟩ hinit => ?_
  obtain rfl : sP₀ = ({} : SFEState n (BitString wIn)) :=
    (PMF.mem_support_pure_iff _ _).mp (mem_support_execMachine_init hinit).2
  refine Probability.PMF.map_eq_pure_iff.mpr fun ⟨b', st'⟩ hclose => ?_
  dsimp only [Machine.link, gmwAbortEnv, queryParty, queryAdv] at hclose
  obtain ⟨⟨_, ⟨sA₁, sP₁⟩⟩, hstep₁, hstep₂⟩ := (PMF.mem_support_bind_iff _ _ _).mp
    (Machine.closeEval_bind _ _ ▸ (Machine.runFrom_bind M _ _ (sA₀, {}) ▸ hclose))
  obtain ⟨⟨⟨_, sA₁'⟩, sP₁''⟩, hlift, heq₁⟩ := (PMF.mem_support_map_iff _ _ _).mp
    (Machine.closeEval_map _ _ ▸ (congrArg Machine.closeEval
      (execMachine_handle_inr (fsfe f).toProtocol S κ Cset (.inr (.inr (.inr .abort))) (sA₀, {})) ▸
        (Machine.runFrom_query M _ (sA₀, {}) ▸ hstep₁)))
  cases heq₁
  have hLift0 : ProbOracleComp.IsQueryBounded (liftNet (n := n) (In := SFEInput (BitString wIn))
      (Out := SFEOutput (BitString wOut))
      (((S κ Cset).handle (.inr (.inr (.inr .abort)))).run sA₀)) 0 :=
    (h0 (.inr (.inr (.inr .abort))) sA₀).interpret (by rintro (_ | _) <;> exact .query _)
  obtain rfl : ({} : SFEState n (BitString wIn)) = sP₁ :=
    Machine.mem_support_closeEval_runFrom_invariant
      (corruptRouter Cset ((fsfe f).toProtocol κ Cset))
      (fun _ => False) Eq (fun _ => rfl) (fun h1 h2 => h1.trans h2) _
      (hLift0.of_le (by rintro (_ | _) <;> simp)) {} hlift fun _ _ {_} h _ => h.elim
  have hq : Machine.closeEval ((M.handle (.inl (i, .query))).run (sA₁, {})) =
      PMF.pure (none, (sA₁, {})) :=
    (closeEval_execMachine_ideal_inl (fsfe f) S κ Cset i .query (sA₁, {})).trans (by
      by_cases hi : i ∈ Cset <;>
        uc_norm [hi, ↓reduceIte, fsfe, SFEState.input, SFEState.partyOutput, StateT.run])
  have h2 : Machine.closeEval (M.runFrom (ProbOracleComp.query (.inl (i, SFEInput.query)) >>=
      fun out => pure (decide (out = some .aborted))) (sA₁, {})) = PMF.pure (false, (sA₁, {})) := by
    refine (Machine.closeEval_runFrom_query_bind M (.inl (i, .query)) _ (sA₁, {})).trans ?_
    uc_norm [hq]
  exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp (h2 ▸ hstep₂))).1

/-- Exact `= 1` distinguishing advantage of `gmwAbortEnv n wIn wOut i` between
`maliciousGMWAuthProtocol` (against `dummyAdversary`) and `fsfe` (against any `0`-external-query
simulator `S`), whenever `i ∉ Cset`. -/
theorem advantage_gmwAbortEnv_zeroCall_eq_one {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (S : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (SFEBackdoor n) (SFEBackdoorReply n) (GMWAuthRealQ n wIn) (GMWAuthRealR n wOut))
    {Cset : Finset (Fin n)} {i : Fin n} (hi : i ∉ Cset)
    {κ : ℕ} (h0 : ∀ q sS, ProbOracleComp.IsQueryBounded (((S κ Cset).handle q).run sS) 0)
    (z : List Bool) :
    UC.advantage (maliciousGMWAuthProtocol n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
      (dummyAdversary n _ _) S Cset (gmwAbortEnv n wIn wOut i) κ z = 1 := by
  rw [UC.advantage, eval_exec_gmwAbortEnv_real C hi κ z,
    eval_exec_gmwAbortEnv_ideal_zero _ S h0 z]
  simp [Game.advantage_pure_false, Game.succProbability]

/-- Over any `{Resource : Type*}` and `Within` admitting `⟨Cset, gmwAbortEnv n wIn wOut i, aux⟩`
with `i ∉ Cset` and concrete bound `ε κ r < 1`, no `0`-external-query simulator `S` achieves
`Game.IndistinguishableWithin`. -/
theorem not_indistinguishableWithin_maliciousGMWAuth_zeroCall {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (S : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (SFEBackdoor n) (SFEBackdoorReply n) (GMWAuthRealQ n wIn) (GMWAuthRealR n wOut))
    {Resource : Type*}
    {Within : ℕ → Resource →
      UCTest n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
        (GMWAuthRealQ n wIn) (GMWAuthRealR n wOut) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {κ : ℕ} {r : Resource} {Cset : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ Cset) (aux : List Bool)
    (hw : Within κ r ⟨Cset, gmwAbortEnv n wIn wOut i, aux⟩)
    (h0 : ∀ q sS, ProbOracleComp.IsQueryBounded (((S κ Cset).handle q).run sS) 0)
    (hε : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin
      (ucDummyGame (maliciousGMWAuthProtocol n wIn wOut C))
      (ucGame (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol S)
      Within ε := by
  refine Game.IndistinguishableWithin.not_of_lt κ r ⟨Cset, gmwAbortEnv n wIn wOut i, aux⟩ hw ?_
  dsimp only [ucDummyGame, ucGame]
  change ε κ r < UC.advantage (maliciousGMWAuthProtocol n wIn wOut C)
    (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
    (dummyAdversary n _ _) S Cset (gmwAbortEnv n wIn wOut i) κ aux
  rwa [advantage_gmwAbortEnv_zeroCall_eq_one C S hi h0 aux]

/-- Zero simulator call overhead (`0`) is impossible for dummy-adversary emulation of `fsfe` via
`maliciousGMWAuthProtocol` whenever `0 < n` and `ε (Polynomial.C 2) κ < 1` at some `κ`. -/
theorem not_emulatesDummyWithin_maliciousGMWAuth_overhead_zero {n wIn wOut : ℕ} (hn : 0 < n)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {ε : Polynomial ℕ → ℕ → ℝ≥0}
    (hε : ∃ κ, ε (Polynomial.C 2) κ < 1) :
    ¬ EmulatesDummyWithin (maliciousGMWAuthProtocol n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol 0 ε := by
  rintro ⟨S, hS, hadv⟩
  obtain ⟨κ, hlt⟩ := hε
  have h0 : ∀ q sS, ProbOracleComp.IsQueryBounded (((S κ ∅).handle q).run sS) 0 := by
    intro q sS
    have hb := (hS κ ∅).2 q sS
    rw [Polynomial.eval_zero] at hb
    exact hb.of_le fun x => by cases x <;> simp
  have hbd := hadv ∅ (gmwAbortEnv n wIn wOut ⟨0, hn⟩) (Polynomial.C 2)
    (fun κ' z' => by
      simpa only [ucWithinCalls, Polynomial.eval_C] using
        gmwAbortEnv_withinCalls (wIn := wIn) (wOut := wOut) ∅ ⟨0, hn⟩ z'
          (by decide : 2 ≤ 2))
    κ []
  rw [advantage_gmwAbortEnv_zeroCall_eq_one C S (Finset.notMem_empty ⟨0, hn⟩) h0 []] at hbd
  exact not_le_of_gt hlt hbd

/-! ### Wrong-circuit separation (`= 1`) -/

/-- **Wrong-circuit separation (`= 1` advantage against any unbounded simulator):** whenever a
candidate SFE functionality `fsfe g` disagrees with `MPC.circuitFunctionality n wIn wOut C` at some
`(x, target)`, `maliciousGMWAuthHonestEnv n wIn wOut C x target` distinguishes
`maliciousGMWAuthProtocol n wIn wOut C` from `(fsfe g).toProtocol` with exact advantage `1`
against every adversary/simulator `S`. -/
theorem advantage_maliciousGMWAuth_wrongSFE_eq_one {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (g : (Fin n → BitString wIn) → (Fin n → BitString wOut))
    (S : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (SFEBackdoor n) (SFEBackdoorReply n) (GMWAuthRealQ n wIn) (GMWAuthRealR n wOut))
    (x : Fin n → BitString wIn) (target : Fin n)
    (hne : g x target ≠ MPC.circuitFunctionality n wIn wOut C x target)
    (κ : ℕ) (z : List Bool) :
    UC.advantage (maliciousGMWAuthProtocol n wIn wOut C) (fsfe g).toProtocol
      (dummyAdversary n _ _) S ∅ (maliciousGMWAuthHonestEnv n wIn wOut C x target) κ z = 1 := by
  rw [UC.advantage, eval_exec_maliciousGMWAuthHonestEnv n wIn wOut C x target κ z,
    eval_exec_fsfe_maliciousGMWAuthHonestEnv_ne C g S x target hne κ z]
  simp [Game.advantage_pure_false, Game.succProbability]

/-- Concrete `Game.IndistinguishableWithin` refutation of any wrong `fsfe g` (`g x target ≠
MPC.circuitFunctionality n wIn wOut C x target`) under any `Within` admitting the honest-run
test (in particular `ucWithinCalls`) whenever `ε κ r < 1`. -/
theorem not_indistinguishableWithin_maliciousGMWAuth_wrongSFE {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (g : (Fin n → BitString wIn) → (Fin n → BitString wOut))
    (S : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (SFEBackdoor n) (SFEBackdoorReply n) (GMWAuthRealQ n wIn) (GMWAuthRealR n wOut))
    {Resource : Type*}
    {Within : ℕ → Resource →
      UCTest n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
        (GMWAuthRealQ n wIn) (GMWAuthRealR n wOut) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {κ : ℕ} {r : Resource}
    (x : Fin n → BitString wIn) (target : Fin n)
    (hne : g x target ≠ MPC.circuitFunctionality n wIn wOut C x target)
    (aux : List Bool)
    (hw : Within κ r ⟨∅, maliciousGMWAuthHonestEnv n wIn wOut C x target, aux⟩)
    (hε : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin
      (ucDummyGame (maliciousGMWAuthProtocol n wIn wOut C))
      (ucGame (fsfe g).toProtocol S) Within ε := by
  refine Game.IndistinguishableWithin.not_of_lt κ r
    ⟨∅, maliciousGMWAuthHonestEnv n wIn wOut C x target, aux⟩ hw ?_
  dsimp only [ucDummyGame, ucGame]
  change ε κ r < UC.advantage (maliciousGMWAuthProtocol n wIn wOut C) (fsfe g).toProtocol
    (dummyAdversary n _ _) S ∅ (maliciousGMWAuthHonestEnv n wIn wOut C x target) κ aux
  rwa [advantage_maliciousGMWAuth_wrongSFE_eq_one C g S x target hne κ aux]

/-- Asymptotic UC impossibility against any wrong SFE functionality `fsfe g` disagreeing with
`MPC.circuitFunctionality n wIn wOut C` at some `(x, target)`. -/
theorem not_realizes_maliciousGMWAuth_wrongSFE {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (g : (Fin n → BitString wIn) → (Fin n → BitString wOut))
    (x : Fin n → BitString wIn) (target : Fin n)
    (hne : g x target ≠ MPC.circuitFunctionality n wIn wOut C x target) :
    ¬ Realizes (maliciousGMWAuthProtocol n wIn wOut C) (fsfe g) := by
  intro hReal
  rw [Realizes, emulates_iff_emulatesDummy] at hReal
  obtain ⟨S, pS, _, hadv⟩ := hReal
  obtain ⟨ν, hν, hbound⟩ := hadv (Polynomial.C (n + (gmwWireSpec n wIn wOut C).length +
    (gmwPartyOpenWires n wIn wOut C target).length + 1))
  refine Cslib.Crypto.not_negligible_const one_ne_zero
    (negligible_of_eventually_le hν (Filter.Eventually.of_forall fun κ => ?_))
  have h1 := hbound ∅ (maliciousGMWAuthHonestEnv n wIn wOut C x target)
    (fun κ' z' => by
      simpa only [ucWithinCalls, Polynomial.eval_C] using
        (maliciousGMWAuthHonestEnv_isQueryBounded n wIn wOut C x target κ' z').mono (le_refl _))
    κ []
  rwa [advantage_maliciousGMWAuth_wrongSFE_eq_one C g S x target hne κ []] at h1

end Cslib.Crypto.Protocols.UC

end
