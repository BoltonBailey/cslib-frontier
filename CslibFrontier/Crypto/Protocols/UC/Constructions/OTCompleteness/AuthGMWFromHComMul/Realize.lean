/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulRealize
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.Sim
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.SimBothHonest
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.SimOneCorrupt
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Simulation
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# Intermediate Synchronous-Barrier UC Realization Steps for Malicious 2PC

Intermediate `#1212` step module (falls short of a distributed, party-local, `C`-independent UC
realization because `authGMW2Hybrid` uses a monolithic `finalizeWire` synchronous barrier with
cross-party `wireCmd` reads and `i ∈ C` branching plus `C.Nonempty`-gated `AGMWNetQ.abort`; full
`#1212` remains open). This module assembles the four static-corruption simulation regimes for
`authGMW2Protocol cap` (`eval_exec_authGMW2_bothHonest` in `SimBothHonest.lean`,
`eval_exec_authGMW2_oneCorrupt` in `SimOneCorrupt.lean`, and `eval_exec_authGMW2_bothCorrupt` in
`Sim.lean`) into call-bounded synchronous-barrier realization steps for `fAuthGMW 2 cap` and
`fsfe (MPC.circuitFunctionality 2 wIn wOut C)` in the `fHComMul`-hybrid and bidirectional
1-out-of-2 bit-OT (`fot Bool`) hybrid models.

## Security guarantees and model scope

* **All four static corruption regimes (`∀ C : Finset (Fin 2)`):** `eval_exec_authGMW2_dummy_eq`
  establishes exact `PMF` execution equality against `dummyAdversary` with the straight-line
  simulator `authGMW2Sim cap` (constant call budget `3`) for every capacity schedule `cap : ℕ → ℕ`
  (including `cap κ = 0`), every static corruption set `C`, and every environment `Z`.
* **Concrete and asymptotic `fAuthGMW 2 cap` synchronous-barrier steps (`fHComMul`-hybrid):**
  `realizesWithin_authGMW2_of_syncBarrier` proves `RealizesWithin (authGMW2Protocol cap)
  (fAuthGMW 2 cap) (compSimPoly 3) (fun _ _ _ => 0)`, and `realizes_authGMW2_of_syncBarrier`
  deduces `Realizes (authGMW2Protocol cap) (fAuthGMW 2 cap)` with zero computational assumptions
  and no polynomial bound required on `cap`.
* **Composed two-party Boolean-circuit SFE synchronous-barrier steps (`fHComMul`-hybrid):**
  instantiating the `fAuthGMW 2 (gmwCap 2 wIn wOut C)` subroutine of
  `maliciousGMWAuthHybrid 2 wIn wOut C` with `authGMW2Protocol (gmwCap 2 wIn wOut C)` yields
  `maliciousGMW2FromHComMulProtocol wIn wOut C` (constant call budget
  `12 * gmwHybridBudget 2 wIn wOut C + 23`), exact `0`-error simulation by
  `compSim (maliciousGMWAuthSim 2 wIn wOut C) (hybridSim (authGMW2Sim (gmwCap 2 wIn wOut C)))`
  (constant call budget `24`), concrete `RealizesWithin` with overhead `compSimPoly 24` and error
  `0` (`realizesWithin_maliciousGMW2FromHComMul_of_syncBarrier`), and asymptotic `Realizes` against
  `fsfe (MPC.circuitFunctionality 2 wIn wOut C)`
  (`realizes_maliciousGMW2FromHComMul_of_syncBarrier`).
* **Bidirectional bit-OT-hybrid synchronous-barrier steps (`authGMW2ProtocolOfFot`,
  `maliciousGMW2ProtocolOfFot`):** instantiating `fHComMul (authGMW2MulCap cap)` inside
  `authGMW2Hybrid cap` with `hComMulProtocolOfFot (authGMW2MulCap cap)` yields
  `authGMW2ProtocolOfFot cap` (explicit polynomial call budget `authGMW2ProtocolOfFot_polyBounded`
  and `realizes_authGMW2_of_fot_syncBarrier` whenever `PolynomiallyBounded cap`). Composing with
  `maliciousGMWAuthHybrid 2 wIn wOut C` yields `maliciousGMW2ProtocolOfFot wIn wOut C` (explicit
  polynomial call budget `maliciousGMW2ProtocolOfFot_polyBounded` and
  `realizes_maliciousGMW2_of_fot_syncBarrier` with zero computational or capacity hypotheses, as
  `gmwCap 2 wIn wOut C` is constant in `κ`).
* **Model boundaries:** All realization statements are intermediate native call-bounded UC steps
  toward `#1212` (not `register_result` textbook endpoints) in this library's static-corruption,
  pull-based UC port model (`Execution.lean`, `DummyAdversary.lean`, `Composition.lean`,
  `DynamicMultiSession.lean`, `HetMultiSession.lean`), where budgets count external oracle queries
  and private coin draws while local computation, state size, and message length remain unbounded;
  no `Adversary.IsPPT`, `Computational.EmulatesOn`, or polynomial-time ITM UC implication
  ([Canetti2020]) is claimed. Outer network activation `finalizeWire` of `authGMW2Hybrid` remains a
  monolithic synchronous public-control barrier (flipping `ready w` across honest parties to match
  `fAuthGMW`'s global `wires` table, performing an unmodelled cross-party authenticated agreement
  check on `(st i).wireCmd w = some op` never transmitted over `fHComMul`, and branching directly on
  `i ∈ C` inside `agmwMaybeCanFinalize`), while `AGMWNetQ.abort` is gated on `C.Nonempty` (so
  zero-corruption `C = ∅` executions cannot be forced to output `.aborted`, and for `n = 2` at most
  one honest party can abort). For `authGMW2Protocol` and `maliciousGMW2FromHComMulProtocol`,
  `fHComMul` remains an ideal hybrid functionality. The bit-OT-hybrid compositions
  (`authGMW2ProtocolOfFot` and `maliciousGMW2ProtocolOfFot`) use pairwise bidirectional 1-out-of-2
  bit OT (`fot Bool` and `(fot Bool).embedPair 1 0 _`, not unidirectional OT reversal), inherit
  authenticated-channel outer-network wire guards from `hComHybrid0` (via `hComMulProtocolOfFot`),
  use `C.Nonempty`-gated outer `.abort` tokens alongside adversary-scheduled delivery, and (for
  `maliciousGMW2ProtocolOfFot`) are scoped to fixed `(wIn, wOut, C)` without separate end-to-end
  honest-run completeness on the composed bit-OT stack. Full `#1212` and uniform
  growing-circuit-family strict-PPT (`#5285`) remain open.

## Main definitions

* `Cslib.Crypto.Protocols.UC.maliciousGMW2FromHComMulProtocol`: two-party malicious
  Boolean-circuit GMW protocol in the `fHComMul`-hybrid model, composing
  `maliciousGMWAuthHybrid 2 wIn wOut C` with `authGMW2Protocol (gmwCap 2 wIn wOut C)`.
* `Cslib.Crypto.Protocols.UC.authGMW2ProtocolOfFot`: two-party `fAuthGMW` protocol in the
  bidirectional 1-out-of-2 bit-OT (`fot Bool`) hybrid model, composing `authGMW2Hybrid cap` with
  `hComMulProtocolOfFot (authGMW2MulCap cap)`.
* `Cslib.Crypto.Protocols.UC.maliciousGMW2ProtocolOfFot`: two-party malicious Boolean-circuit GMW
  protocol in the bidirectional 1-out-of-2 bit-OT (`fot Bool`) hybrid model (inheriting
  `authGMW2Hybrid`'s synchronous `finalizeWire` barrier and `C.Nonempty`-gated `abort`),
  composing `maliciousGMWAuthHybrid 2 wIn wOut C` with
  `authGMW2ProtocolOfFot (gmwCap 2 wIn wOut C)`.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_authGMW2_dummy_eq`: exact zero-error `PMF` execution
  equality for `authGMW2Protocol cap` against `fAuthGMW 2 cap` across all `C : Finset (Fin 2)`.
* `Cslib.Crypto.Protocols.UC.realizesWithin_authGMW2_of_syncBarrier`: intermediate synchronous-
  barrier step proving concrete zero-error call-bounded UC realization of `fAuthGMW 2 cap` with
  simulator overhead `compSimPoly 3`.
* `Cslib.Crypto.Protocols.UC.realizes_authGMW2_of_syncBarrier`: intermediate synchronous-barrier
  step proving asymptotic call-bounded UC realization `Realizes (authGMW2Protocol cap)
  (fAuthGMW 2 cap)` in the `fHComMul`-hybrid model for every `cap : ℕ → ℕ`.
* `Cslib.Crypto.Protocols.UC.maliciousGMW2FromHComMulProtocol_polyBounded`: constant call budget
  `12 * gmwHybridBudget 2 wIn wOut C + 23` for `maliciousGMW2FromHComMulProtocol`.
* `Cslib.Crypto.Protocols.UC.eval_exec_maliciousGMW2FromHComMul_dummy_eq`: exact zero-error `PMF`
  execution equality for `maliciousGMW2FromHComMulProtocol wIn wOut C` against
  `fsfe (MPC.circuitFunctionality 2 wIn wOut C)`.
* `Cslib.Crypto.Protocols.UC.realizesWithin_maliciousGMW2FromHComMul_of_syncBarrier`: intermediate
  synchronous-barrier step proving concrete zero-error call-bounded UC realization of
  `fsfe (MPC.circuitFunctionality 2 wIn wOut C)` in the `fHComMul`-hybrid model with simulator
  overhead `compSimPoly 24`.
* `Cslib.Crypto.Protocols.UC.realizes_maliciousGMW2FromHComMul_of_syncBarrier`: intermediate
  synchronous-barrier step proving asymptotic call-bounded UC realization of
  `fsfe (MPC.circuitFunctionality 2 wIn wOut C)` in the `fHComMul`-hybrid model.
* `Cslib.Crypto.Protocols.UC.authGMW2ProtocolOfFot_polyBounded`,
  `Cslib.Crypto.Protocols.UC.realizes_authGMW2_of_fot_syncBarrier`: explicit polynomial call-budget
  bound and intermediate synchronous-barrier statistical UC realization step for `fAuthGMW 2 cap`
  in the bidirectional bit-OT hybrid model for `PolynomiallyBounded cap`.
* `Cslib.Crypto.Protocols.UC.maliciousGMW2ProtocolOfFot_polyBounded`,
  `Cslib.Crypto.Protocols.UC.realizes_maliciousGMW2_of_fot_syncBarrier`: explicit polynomial
  call-budget bound and intermediate synchronous-barrier statistical UC realization step for
  `fsfe (MPC.circuitFunctionality 2 wIn wOut C)` in the bidirectional bit-OT hybrid model.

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

/-! ### Full-`C` exact simulation and synchronous-barrier `fAuthGMW 2 cap` steps -/

/-- Intermediate call-bounded UC step toward `#1212` (retaining `authGMW2Hybrid`'s monolithic
`finalizeWire` synchronous barrier, unmodelled cross-party `wireCmd` agreement check, and `i ∈ C`
branching in `agmwMaybeCanFinalize`, with `C.Nonempty`-gated `AGMWNetQ.abort`; no PPT ITM claim is
made): exact zero-error `PMF` execution equality between the `fHComMul`-hybrid protocol
`authGMW2Protocol cap` (with `dummyAdversary`) and `(fAuthGMW 2 cap).toProtocol` (with
`authGMW2Sim cap`) across all four static corruption sets `C : Finset (Fin 2)` and arbitrary
capacity schedules `cap : ℕ → ℕ`. -/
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

/-- Intermediate synchronous-barrier step of `#1212` (falls short of a distributed, party-local,
`C`-independent UC realization: `authGMW2Hybrid` retains the monolithic `finalizeWire` synchronous
barrier with unmodelled cross-party `wireCmd` agreement and `i ∈ C` branching in
`agmwMaybeCanFinalize`, plus `C.Nonempty`-gated `AGMWNetQ.abort`; `#1212` remains open and no PPT
ITM claim is made): concrete unconditional zero-error call-bounded UC realization of
`fAuthGMW 2 cap` by `authGMW2Protocol cap` across all static corruption sets `C : Finset (Fin 2)`
and arbitrary `cap : ℕ → ℕ`, with black-box simulator call overhead `compSimPoly 3`. -/
theorem realizesWithin_authGMW2_of_syncBarrier (cap : ℕ → ℕ) :
    RealizesWithin (authGMW2Protocol cap) (fAuthGMW 2 cap)
      (compSimPoly 3) (fun _ _ _ => 0) :=
  EmulatesDummyWithin.emulatesWithin
    ⟨authGMW2Sim cap, authGMW2Sim_polyBounded cap, fun C Z _ _ κ z => by
      rw [advantage, eval_exec_authGMW2_dummy_eq cap C Z κ z, Game.advantage_self]⟩

/-- Intermediate synchronous-barrier step of `#1212` (falls short of a distributed, party-local,
`C`-independent UC realization: `authGMW2Hybrid` retains the monolithic `finalizeWire` synchronous
barrier with unmodelled cross-party `wireCmd` agreement and `i ∈ C` branching in
`agmwMaybeCanFinalize`, plus `C.Nonempty`-gated `AGMWNetQ.abort`; `#1212` remains open and no PPT
ITM claim is made): unconditional asymptotic call-bounded UC realization of `fAuthGMW 2 cap` by
`authGMW2Protocol cap` in the `fHComMul`-hybrid model for every capacity schedule `cap : ℕ → ℕ`. -/
theorem realizes_authGMW2_of_syncBarrier (cap : ℕ → ℕ) :
    Realizes (authGMW2Protocol cap) (fAuthGMW 2 cap) :=
  (realizesWithin_authGMW2_of_syncBarrier cap).emulates fun _ _ => Crypto.negligible_zero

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

/-- Intermediate call-bounded UC step toward `#1212` (`fHComMul` remains ideal, `authGMW2Hybrid`
retains the monolithic `finalizeWire` synchronous barrier, unmodelled cross-party `wireCmd`
agreement check, and `i ∈ C` branching in `agmwMaybeCanFinalize`, with `C.Nonempty`-gated
`AGMWNetQ.abort`; no PPT ITM claim is made): exact zero-error `PMF` execution equality between
`maliciousGMW2FromHComMulProtocol wIn wOut C` (with `dummyAdversary`) and
`(fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol` with the composed straight-line
simulator
`compSim (maliciousGMWAuthSim 2 wIn wOut C) (hybridSim (authGMW2Sim (gmwCap 2 wIn wOut C)))`,
across all static corruption sets `Cset : Finset (Fin 2)`. -/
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

/-- Intermediate synchronous-barrier step of `#1212` (falls short of a distributed, party-local,
`C`-independent UC realization: `fHComMul` remains ideal, and `authGMW2Hybrid` retains the
monolithic `finalizeWire` synchronous barrier with unmodelled cross-party `wireCmd` agreement and
`i ∈ C` branching in `agmwMaybeCanFinalize`, plus `C.Nonempty`-gated `AGMWNetQ.abort`; `#1212`
remains open and no PPT ITM claim is made): concrete unconditional zero-error call-bounded UC
realization of `fsfe (MPC.circuitFunctionality 2 wIn wOut C)` by
`maliciousGMW2FromHComMulProtocol wIn wOut C` in the `fHComMul`-hybrid model with constant black-box
simulator call overhead `compSimPoly 24`. -/
theorem realizesWithin_maliciousGMW2FromHComMul_of_syncBarrier (wIn wOut : ℕ)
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

/-- Intermediate synchronous-barrier step of `#1212` (falls short of a distributed, party-local,
`C`-independent UC realization: `fHComMul` remains ideal, and `authGMW2Hybrid` retains the
monolithic `finalizeWire` synchronous barrier with unmodelled cross-party `wireCmd` agreement and
`i ∈ C` branching in `agmwMaybeCanFinalize`, plus `C.Nonempty`-gated `AGMWNetQ.abort`; `#1212`
remains open and no PPT ITM claim is made): unconditional asymptotic call-bounded UC realization of
`fsfe (MPC.circuitFunctionality 2 wIn wOut C)` by `maliciousGMW2FromHComMulProtocol wIn wOut C` in
the `fHComMul`-hybrid model for every Boolean circuit `C`. -/
theorem realizes_maliciousGMW2FromHComMul_of_syncBarrier (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) :
    Realizes (maliciousGMW2FromHComMulProtocol wIn wOut C)
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C)) :=
  (realizesWithin_maliciousGMW2FromHComMul_of_syncBarrier wIn wOut C).emulates fun _ _ =>
    Crypto.negligible_zero

/-! ### Synchronous-barrier bit-OT-hybrid realization steps -/

/-- Bidirectional 1-out-of-2 bit-OT (`fot Bool` and `(fot Bool).embedPair 1 0 _`) hybrid protocol
targeting `fAuthGMW 2 cap` in the call-bounded port model (inheriting `authGMW2Hybrid`'s
synchronous `finalizeWire` barrier and `C.Nonempty`-gated `abort`), obtained by instantiating the
`fHComMul (authGMW2MulCap cap)` subroutine of `authGMW2Hybrid cap` with
`hComMulProtocolOfFot (authGMW2MulCap cap)`. -/
abbrev authGMW2ProtocolOfFot (cap : ℕ → ℕ) :=
  compose (authGMW2Hybrid cap) (hComMulProtocolOfFot (authGMW2MulCap cap))

/-- Explicit polynomial call-budget bound for `authGMW2ProtocolOfFot cap` whenever
`∀ κ, cap κ ≤ pCap.eval κ`. -/
theorem authGMW2ProtocolOfFot_polyBounded {cap : ℕ → ℕ} {pCap : Polynomial ℕ}
    (hcap : ∀ κ, cap κ ≤ pCap.eval κ) :
    let pExt := (6 * pCap + 1) * (4 * Polynomial.X ^ 2 + 10 * Polynomial.X + 8)
    let pHCom2 :=
      6 * ((8 * Polynomial.X + 3) * (16 * ((2 * Polynomial.X + 1) * pExt) + 22 * Polynomial.X + 13))
        + 2
    let pSub := (3 * Polynomial.X + 5) * (pHCom2 + 1) + pHCom2
    let pMul := (4 * Polynomial.X + 9) * (2 * pSub + 1) + 2 * pSub
    (authGMW2ProtocolOfFot cap).PolyBounded (6 * pMul + 5) := by
  intro pExt pHCom2 pSub pMul
  have hmulCap : ∀ κ, authGMW2MulCap cap κ ≤ (6 * pCap + 1).eval κ := fun κ => by
    simp only [authGMW2MulCap, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_one]
    have hc := hcap κ
    omega
  refine (compose_polyBounded (authGMW2Hybrid_polyBounded cap)
    (hComMulProtocolOfFot_polyBounded hmulCap)).mono fun κ => ?_
  simp only [pMul, pSub, pHCom2, pExt, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C,
    Polynomial.eval_ofNat]
  exact le_of_eq (by ring)

/-- Intermediate synchronous-barrier step of `#1212` (falls short of a distributed, party-local,
`C`-independent UC realization, not PPT ITM UC [Canetti2020], and no `Adversary.IsPPT` or
`Computational.EmulatesOn` claim; `#1212` and `#5285` remain open): unconditional statistical
asymptotic UC realization of `fAuthGMW 2 cap` by `authGMW2ProtocolOfFot cap` in the bidirectional
1-out-of-2 bit-OT (`fot Bool` and `(fot Bool).embedPair 1 0 _`) hybrid model whenever
`PolynomiallyBounded cap`, with zero computational assumptions. Inherits `authGMW2Hybrid`'s
monolithic `finalizeWire` synchronous barrier (cross-party `wireCmd` agreement check and `i ∈ C`
branching in `agmwMaybeCanFinalize`), `C.Nonempty`-gated `AGMWNetQ.abort`, and `hComHybrid0`'s
authenticated-channel outer-network wire guards. -/
theorem realizes_authGMW2_of_fot_syncBarrier {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap) :
    Realizes (authGMW2ProtocolOfFot cap) (fAuthGMW 2 cap) :=
  Realizes.compose_trans (authGMW2Hybrid_polyBounded cap)
    (realizes_hComMul_of_fot (authGMW2MulCap_polynomiallyBounded hcap))
    (realizes_authGMW2_of_syncBarrier cap)

/-- Two-party malicious Boolean-circuit GMW protocol in the bidirectional 1-out-of-2 bit-OT
(`fot Bool` and `(fot Bool).embedPair 1 0 _`) hybrid model (inheriting `authGMW2Hybrid`'s
synchronous `finalizeWire` barrier and `C.Nonempty`-gated `abort`), obtained by instantiating the
`fAuthGMW 2 (gmwCap 2 wIn wOut C)` subroutine of `maliciousGMWAuthHybrid 2 wIn wOut C` with
`authGMW2ProtocolOfFot (gmwCap 2 wIn wOut C)`. -/
abbrev maliciousGMW2ProtocolOfFot (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) :=
  compose (maliciousGMWAuthHybrid 2 wIn wOut C) (authGMW2ProtocolOfFot (gmwCap 2 wIn wOut C))

/-- Explicit polynomial call-budget bound for `maliciousGMW2ProtocolOfFot wIn wOut C` (using the
`κ`-constant wire-ID capacity `gmwCap 2 wIn wOut C`). -/
theorem maliciousGMW2ProtocolOfFot_polyBounded (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) :
    let pExt :=
      Polynomial.C (6 * gmwCapVal 2 wIn wOut C + 1) * (4 * Polynomial.X ^ 2 + 10 * Polynomial.X + 8)
    let pHCom2 :=
      6 * ((8 * Polynomial.X + 3) * (16 * ((2 * Polynomial.X + 1) * pExt) + 22 * Polynomial.X + 13))
        + 2
    let pSub := (3 * Polynomial.X + 5) * (pHCom2 + 1) + pHCom2
    let pMul := (4 * Polynomial.X + 9) * (2 * pSub + 1) + 2 * pSub
    let pAuth := 6 * pMul + 5
    (maliciousGMW2ProtocolOfFot wIn wOut C).PolyBounded
      (Polynomial.C (gmwHybridBudget 2 wIn wOut C + 2) * pAuth +
        Polynomial.C (gmwHybridBudget 2 wIn wOut C + 1)) := by
  intro pExt pHCom2 pSub pMul pAuth
  have hauth := authGMW2ProtocolOfFot_polyBounded (cap := gmwCap 2 wIn wOut C)
    (pCap := Polynomial.C (gmwCapVal 2 wIn wOut C)) fun _ => le_of_eq Polynomial.eval_C.symm
  refine (compose_polyBounded (maliciousGMWAuthHybrid_polyBounded 2 wIn wOut C) hauth).mono
    fun κ => ?_
  simp only [pAuth, pMul, pSub, pHCom2, pExt, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C,
    Polynomial.eval_ofNat]
  exact le_of_eq (by ring)

/-- Intermediate synchronous-barrier step of `#1212` (falls short of a distributed, party-local,
`C`-independent UC realization, not a `register_result` textbook endpoint, not PPT ITM UC
[Canetti2020], and not uniform across growing circuit families `#5285`; `#1212` and `#5285` remain
open): unconditional statistical asymptotic UC realization of
`fsfe (MPC.circuitFunctionality 2 wIn wOut C)` by `maliciousGMW2ProtocolOfFot wIn wOut C` in the
bidirectional 1-out-of-2 bit-OT (`fot Bool` and `(fot Bool).embedPair 1 0 _`) hybrid model for
every fixed `(wIn, wOut, C)`, with zero computational assumptions.

Inherits the call-bounded, static-corruption, pull-based UC port model (`Execution.lean`,
`Composition.lean`, `DynamicMultiSession.lean`, `HetMultiSession.lean`: budgets count external
oracle calls and private coin draws only; local computation, state size, and message length remain
unbounded; no `Adversary.IsPPT` or `Computational.EmulatesOn` claim), `authGMW2Hybrid`'s monolithic
`finalizeWire` synchronous barrier (cross-party `wireCmd` agreement check and `i ∈ C` branching in
`agmwMaybeCanFinalize`), `C.Nonempty`-gated `AGMWNetQ.abort`, `hComHybrid0`'s authenticated-channel
outer-network wire guards, adversary-scheduled delivery, and fixed-circuit scoping (end-to-end
honest-run completeness of the composed bit-OT stack is not separately constructed here). -/
theorem realizes_maliciousGMW2_of_fot_syncBarrier (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) :
    Realizes (maliciousGMW2ProtocolOfFot wIn wOut C)
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C)) :=
  Realizes.compose_trans (maliciousGMWAuthHybrid_polyBounded 2 wIn wOut C)
    (realizes_authGMW2_of_fot_syncBarrier (PolynomiallyBounded.const (gmwCapVal 2 wIn wOut C)))
    (realizes_maliciousGMW_in_authGMW 2 wIn wOut C)

end Cslib.Crypto.Protocols.UC

end
