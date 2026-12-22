/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.Sim
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.SimBothHonest
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.SimOneCorrupt
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Simulation

/-!
# Unconditional Call-Bounded UC Realization for `authGMW2Protocol` and `fHComMul`-Hybrid 2PC

This module assembles the four static-corruption simulation regimes for `authGMW2Protocol cap`
(`eval_exec_authGMW2_bothHonest` in `SimBothHonest.lean`, `eval_exec_authGMW2_oneCorrupt` in
`SimOneCorrupt.lean`, and `eval_exec_authGMW2_bothCorrupt` in `Sim.lean`) into unconditional
exact zero-error UC realization of `fAuthGMW 2 cap` in the `fHComMul`-hybrid model, and composes
it with `maliciousGMWAuthHybrid 2 wIn wOut C` to obtain unconditional exact zero-error UC
realization of `fsfe (MPC.circuitFunctionality 2 wIn wOut C)` in the `fHComMul`-hybrid model.

## Security guarantees and model scope

* **All four static corruption regimes (`∀ C : Finset (Fin 2)`):** `eval_exec_authGMW2_dummy_eq`
  establishes exact `PMF` execution equality against `dummyAdversary` with the straight-line
  simulator `authGMW2Sim cap` (constant call budget `3`) for every capacity schedule `cap : ℕ → ℕ`
  (including `cap κ = 0`), every static corruption set `C`, and every environment `Z`.
* **Concrete and asymptotic `fAuthGMW 2 cap` realization:** `realizesWithin_authGMW2` proves
  `RealizesWithin (authGMW2Protocol cap) (fAuthGMW 2 cap) (compSimPoly 3) (fun _ _ _ => 0)`, and
  `realizes_authGMW2` deduces `Realizes (authGMW2Protocol cap) (fAuthGMW 2 cap)` with zero
  computational assumptions and no polynomial bound required on `cap`.
* **Composed two-party Boolean-circuit SFE in the `fHComMul`-hybrid model:** instantiating the
  `fAuthGMW 2 (gmwCap 2 wIn wOut C)` subroutine of `maliciousGMWAuthHybrid 2 wIn wOut C` with
  `authGMW2Protocol (gmwCap 2 wIn wOut C)` yields `maliciousGMW2FromHComMulProtocol wIn wOut C`
  (constant call budget `12 * gmwHybridBudget 2 wIn wOut C + 23`), exact `0`-error simulation by
  `compSim (maliciousGMWAuthSim 2 wIn wOut C) (hybridSim (authGMW2Sim (gmwCap 2 wIn wOut C)))`
  (constant call budget `24`), concrete `RealizesWithin` with overhead `compSimPoly 24` and error
  `0`, and asymptotic `Realizes` against `fsfe (MPC.circuitFunctionality 2 wIn wOut C)`.
* **Model boundaries:** All realization statements hold in this library's call-bounded,
  static-corruption, pull-based UC port model (`Execution.lean`, `DummyAdversary.lean`,
  `Composition.lean`), where budgets count external oracle queries and private coin draws while
  local computation is unbounded; no `Adversary.IsPPT`, `Computational.EmulatesOn`, or
  polynomial-time ITM UC implication ([Canetti2020]) is claimed. Outer network activations
  `finalizeWire` and `abort` of `authGMW2Hybrid` remain synchronous public-control ticks matching
  `fAuthGMW`'s global wire-ready and abort flags. `fHComMul` remains an ideal hybrid functionality
  here; composing it with the bit-OT-hybrid realization `hComMulProtocolOfFot`
  (`HComMulRealize.lean`) and uniform growing-circuit-family PPT remain open under `#1212` /
  `#5285`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.maliciousGMW2FromHComMulProtocol`: two-party malicious
  Boolean-circuit GMW protocol in the `fHComMul`-hybrid model, composing
  `maliciousGMWAuthHybrid 2 wIn wOut C` with `authGMW2Protocol (gmwCap 2 wIn wOut C)`.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_authGMW2_dummy_eq`: exact zero-error `PMF` execution
  equality for `authGMW2Protocol cap` against `fAuthGMW 2 cap` across all `C : Finset (Fin 2)`.
* `Cslib.Crypto.Protocols.UC.realizesWithin_authGMW2`: concrete zero-error call-bounded UC
  realization of `fAuthGMW 2 cap` with simulator overhead `compSimPoly 3`.
* `Cslib.Crypto.Protocols.UC.realizes_authGMW2`: unconditional asymptotic call-bounded UC
  realization `Realizes (authGMW2Protocol cap) (fAuthGMW 2 cap)` for every `cap : ℕ → ℕ`.
* `Cslib.Crypto.Protocols.UC.maliciousGMW2FromHComMulProtocol_polyBounded`: constant call budget
  `12 * gmwHybridBudget 2 wIn wOut C + 23` for `maliciousGMW2FromHComMulProtocol`.
* `Cslib.Crypto.Protocols.UC.eval_exec_maliciousGMW2FromHComMul_dummy_eq`: exact zero-error `PMF`
  execution equality for `maliciousGMW2FromHComMulProtocol wIn wOut C` against
  `fsfe (MPC.circuitFunctionality 2 wIn wOut C)`.
* `Cslib.Crypto.Protocols.UC.realizesWithin_maliciousGMW2FromHComMul`: concrete zero-error
  call-bounded UC realization of `fsfe (MPC.circuitFunctionality 2 wIn wOut C)` in the
  `fHComMul`-hybrid model with simulator overhead `compSimPoly 24`.
* `Cslib.Crypto.Protocols.UC.realizes_maliciousGMW2FromHComMul`: unconditional asymptotic
  call-bounded UC realization of `fsfe (MPC.circuitFunctionality 2 wIn wOut C)` in the
  `fHComMul`-hybrid model.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.1: UC execution,
  realization, dummy adversary, and modular composition adapted by this library's call-bounded
  port model.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707): malicious Boolean-circuit evaluation from authenticated shares.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3
  (printed pp. 1043–1044): ideal SFE specification adapted by `fsfe`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Polynomial
open scoped NNReal

/-! ### Full-`C` exact simulation and UC realization of `fAuthGMW 2 cap` -/

/-- Exact zero-error `PMF` execution equality between the `fHComMul`-hybrid protocol
`authGMW2Protocol cap` (with `dummyAdversary`) and `(fAuthGMW 2 cap).toProtocol` (with
`authGMW2Sim cap`) across all four static corruption sets `C : Finset (Fin 2)` and arbitrary
capacity schedules `cap : ℕ → ℕ`, in this library's call-bounded, static-corruption, pull-based UC
port model (an intermediate step toward `#1212`; no PPT ITM claim is made). -/
theorem eval_exec_authGMW2_dummy_eq (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput AGMWRealQ AGMWRealR)
    (κ : ℕ) (z : List Bool) :
    (exec (authGMW2Protocol cap) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) C Z κ z).eval := by
  by_cases h0 : (0 : Fin 2) ∈ C
  · by_cases h1 : (1 : Fin 2) ∈ C
    · exact eval_exec_authGMW2_bothCorrupt cap κ h0 h1 Z z
    · exact eval_exec_authGMW2_oneCorrupt cap κ 1 h1 h0 Z z
  · by_cases h1 : (1 : Fin 2) ∈ C
    · exact eval_exec_authGMW2_oneCorrupt cap κ 0 h0 h1 Z z
    · exact eval_exec_authGMW2_bothHonest cap κ h0 h1 Z z

/-- Concrete unconditional zero-error call-bounded UC realization of `fAuthGMW 2 cap` by
`authGMW2Protocol cap` across all static corruption sets `C : Finset (Fin 2)` and arbitrary
`cap : ℕ → ℕ`, with black-box simulator call overhead `compSimPoly 3` (an intermediate step toward
`#1212` in this library's call-bounded port model; no PPT ITM claim is made). -/
theorem realizesWithin_authGMW2 (cap : ℕ → ℕ) :
    RealizesWithin (authGMW2Protocol cap) (fAuthGMW 2 cap)
      (compSimPoly 3) (fun _ _ _ => 0) :=
  EmulatesDummyWithin.emulatesWithin
    ⟨authGMW2Sim cap, authGMW2Sim_polyBounded cap, fun C Z _ _ κ z => by
      rw [advantage, eval_exec_authGMW2_dummy_eq cap C Z κ z, Game.advantage_self]⟩

/-- Unconditional asymptotic call-bounded UC realization of `fAuthGMW 2 cap` by
`authGMW2Protocol cap` in the `fHComMul`-hybrid model for every capacity schedule `cap : ℕ → ℕ`
(an intermediate step toward `#1212` in this library's call-bounded port model; no PPT ITM claim
is made). -/
theorem realizes_authGMW2 (cap : ℕ → ℕ) :
    Realizes (authGMW2Protocol cap) (fAuthGMW 2 cap) :=
  (realizesWithin_authGMW2 cap).emulates fun _ _ => Crypto.negligible_zero

/-! ### Composed two-party malicious GMW in the `fHComMul`-hybrid model -/

/-- Two-party malicious Boolean-circuit GMW protocol in the `fHComMul`-hybrid model, obtained by
instantiating the `fAuthGMW 2 (gmwCap 2 wIn wOut C)` subroutine of
`maliciousGMWAuthHybrid 2 wIn wOut C` with `authGMW2Protocol (gmwCap 2 wIn wOut C)`. -/
abbrev maliciousGMW2FromHComMulProtocol (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) :=
  compose (maliciousGMWAuthHybrid 2 wIn wOut C) (authGMW2Protocol (gmwCap 2 wIn wOut C))

/-- Constant call budget `12 * gmwHybridBudget 2 wIn wOut C + 23` for
`maliciousGMW2FromHComMulProtocol wIn wOut C`. -/
theorem maliciousGMW2FromHComMulProtocol_polyBounded (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) :
    (maliciousGMW2FromHComMulProtocol wIn wOut C).PolyBounded
      (Polynomial.C (12 * gmwHybridBudget 2 wIn wOut C + 23)) :=
  (compose_polyBounded (maliciousGMWAuthHybrid_polyBounded 2 wIn wOut C)
    (authGMW2Protocol_polyBounded (gmwCap 2 wIn wOut C))).mono fun κ => by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one,
        Polynomial.eval_ofNat]
      omega

/-- Exact zero-error `PMF` execution equality between `maliciousGMW2FromHComMulProtocol wIn wOut C`
(with `dummyAdversary`) and `(fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol` with the
composed straight-line simulator
`compSim (maliciousGMWAuthSim 2 wIn wOut C) (hybridSim (authGMW2Sim (gmwCap 2 wIn wOut C)))`,
across all static corruption sets `Cset : Finset (Fin 2)` (an intermediate step toward `#1212` in
this library's call-bounded port model; `fHComMul` remains ideal and no PPT ITM claim is made). -/
theorem eval_exec_maliciousGMW2FromHComMul_dummy_eq (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) (Cset : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (RoutedNetQ 2 (SFEInput (BitString wIn))
        (Unit ⊕ RoutedNetQ 2 (AuthGMWInput 2) AGMWCompNetQ))
      (RoutedNetR (SFEOutput (BitString wOut))
        (Unit ⊕ RoutedNetR AuthGMWOutput AGMWCompNetR)))
    (κ : ℕ) (z : List Bool) :
    (exec (maliciousGMW2FromHComMulProtocol wIn wOut C) (dummyAdversary 2 _ _) Cset Z κ z).eval =
      (exec (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol
        (compSim (maliciousGMWAuthSim 2 wIn wOut C)
          (hybridSim (authGMW2Sim (gmwCap 2 wIn wOut C)))) Cset Z κ z).eval := by
  let ρ := maliciousGMWAuthHybrid 2 wIn wOut C
  let SAuth := authGMW2Sim (gmwCap 2 wIn wOut C)
  rw [maliciousGMW2FromHComMulProtocol,
    exec_compose_dummy ρ (authGMW2Protocol (gmwCap 2 wIn wOut C)) Cset Z κ z,
    eval_exec_authGMW2_dummy_eq (gmwCap 2 wIn wOut C) Cset (absorbHybrid Cset ρ Z) κ z,
    ← eval_exec_compose_hybridSim ρ (fAuthGMW 2 (gmwCap 2 wIn wOut C)).toProtocol SAuth Cset Z κ z]
  change (exec (maliciousGMWAuthProtocol 2 wIn wOut C) (hybridSim SAuth) Cset Z κ z).eval = _
  rw [exec_eq_exec_dummy (maliciousGMWAuthProtocol 2 wIn wOut C) (hybridSim SAuth) Cset Z κ z,
    exec_compSim (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol
      (maliciousGMWAuthSim 2 wIn wOut C) (hybridSim SAuth) Cset Z κ z,
    exec_maliciousGMWAuth_eq C Cset (absorbAdversary Cset (hybridSim SAuth) Z) κ z]

/-- Concrete unconditional zero-error call-bounded UC realization of
`fsfe (MPC.circuitFunctionality 2 wIn wOut C)` by `maliciousGMW2FromHComMulProtocol wIn wOut C` in
the `fHComMul`-hybrid model with constant black-box simulator call overhead `compSimPoly 24` (an
intermediate step toward `#1212` in this library's call-bounded port model; `fHComMul` remains
ideal and no PPT ITM claim is made). -/
theorem realizesWithin_maliciousGMW2FromHComMul (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) :
    RealizesWithin (maliciousGMW2FromHComMulProtocol wIn wOut C)
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C))
      (compSimPoly 24) (fun _ _ _ => 0) := by
  have hS : (compSim (maliciousGMWAuthSim 2 wIn wOut C)
      (hybridSim (authGMW2Sim (gmwCap 2 wIn wOut C)))).PolyBounded 24 :=
    (compSim_polyBounded (maliciousGMWAuthSim_polyBounded 2 wIn wOut C)
      (hybridSim_polyBounded (authGMW2Sim_polyBounded (gmwCap 2 wIn wOut C)))).mono fun κ => by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one,
          Polynomial.eval_ofNat]
        omega
  exact EmulatesDummyWithin.emulatesWithin
    ⟨_, hS, fun Cset Z _ _ κ z => by
      rw [advantage, eval_exec_maliciousGMW2FromHComMul_dummy_eq wIn wOut C Cset Z κ z,
        Game.advantage_self]⟩

/-- Unconditional asymptotic call-bounded UC realization of
`fsfe (MPC.circuitFunctionality 2 wIn wOut C)` by `maliciousGMW2FromHComMulProtocol wIn wOut C` in
the `fHComMul`-hybrid model for every Boolean circuit `C` (an intermediate step toward `#1212` in
this library's call-bounded port model; `fHComMul` remains ideal and no PPT ITM claim is made). -/
theorem realizes_maliciousGMW2FromHComMul (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) :
    Realizes (maliciousGMW2FromHComMulProtocol wIn wOut C)
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C)) :=
  (realizesWithin_maliciousGMW2FromHComMul wIn wOut C).emulates fun _ _ => Crypto.negligible_zero

end Cslib.Crypto.Protocols.UC

end
