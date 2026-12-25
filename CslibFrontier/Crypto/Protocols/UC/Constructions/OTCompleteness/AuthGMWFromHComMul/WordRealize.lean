/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.Ports
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.SimWordState.Core
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.WordState.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMW.WordState
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
public import CslibFrontier.Crypto.Protocols.UC.RuntimeConcrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.Realize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.SimWordState
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.WordState
import CslibFrontier.Tactic.RealizePPT

/-!
# Intermediate Synchronous-Barrier Strict-PPT UC Emulation Steps for Two-Party Authenticated GMW

Intermediate `#1212` step module (falls short of a distributed, party-local, `C`-independent
strict-PPT UC realization because `authGMW2HybridWord` retains a monolithic `finalizeWire`
synchronous barrier reading both honest parties' uncommunicated `wireCmd` lists, short-circuiting
`i ∈ C` in `netMaybeCanFinalizeWord`, and atomically marking honest `ready` logs via
`agmwSetReadyWord`, plus `C.Nonempty`-gated `AGMWNetQ.abort` via `agmwSetAbortWord`; full
`#1212`, `#5293`, and `#10521` remain open). Composes the exact zero-error dummy-adversary
simulation `eval_exec_authGMW2_dummy_eq`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/OTCompleteness/AuthGMWFromHComMul/Realize.lean`),
the word-state protocol equivalence `eval_exec_authGMW2WordProtocol_eq`
(`AuthGMWFromHComMul.WordState.Hybrid`), and the word-state simulator `authGMW2SimWord` with
its execution equivalence `eval_exec_fAuthGMW2Word_authGMW2SimWord_eq` and uniform strict-PPT
certificates `authGMW2SimWord_isPPT` and `isPPT_compSim_authGMW2SimWord`
(`AuthGMWFromHComMul.SimWordState`) to prove concrete `RuntimeBudget`-indexed
(`Computational.ConcreteEmulates`) and asymptotic (`Computational.EmulatesOn`) synchronous-barrier
computational UC emulation steps targeting `fAuthGMWWord 2 cap` (and its abstract counterpart
`fAuthGMW 2 cap`) for `authGMW2WordProtocol cap` in the `fHComMulWord (authGMW2MulCap cap)`-hybrid
model across all four static corruption sets `C ∈ {∅, {0}, {1}, {0, 1}}` (#1212, #5293, #8377,
#11047).

## Model boundary

Every result is an intermediate step toward #1212 (not a registered textbook endpoint and not
unrestricted `Computational.Realizes`) in this library's two-party, single-session,
static-corruption, pull-based, uniform strict-PPT word-port UC model
(`CslibFrontier/Crypto/Protocols/UC/Computational.lean`, `PPT.lean`, and `RuntimeConcrete.lean`),
with zero computational hardness assumptions and ideal `fHComMulWord (authGMW2MulCap cap)` as the
hybrid functionality. No equivalence to interactive Turing machine UC [Canetti2020] is claimed:

* `authGMW2Source control` uses `agmwRealNetPort`, imposes `SteadyAdversaryAdmissible` on general
  adversaries `A` (excluding stateful adversaries whose additive growth depends on
  `PPTParam.replyBound` or whose per-activation request cost depends on untruncated replies;
  lifting this restriction to `Computational.Profile.all` and `Computational.Realizes` is tracked
  in #5293), and imposes no extra restriction (`tester := True`) on strict-PPT environments `Z`.
* `authGMW2Target` is uncapped `Computational.Profile.all (authGMWIdealNetPort 2)` without an
  `ExecCap` bound (#10521). Although `fAuthGMWWord 2` has constant-length replies (`≤ 4` bits on
  `authGMWPartyPort 2`, `≤ 17` bits on `authGMWBackPort 2`), `agmwRealNetPort` replies carry
  `HComMulOutput` and `HComMulBackR` payloads (such as `openedLin` index lists and `mulStatus`
  specifications) whose lengths are not bounded independently of queries and state.
* Against `dummyAdversary 2 AGMWRealQ AGMWRealR` at `agmwRealNetPort`,
  `authGMW2Source_eligible_dummy` and `authGMW2DummyWitness_of_syncBarrier` cover every strict-PPT
  environment `Z` and uniform strict-PPT auxiliary-input sampler across all four static corruption
  sets directly via `authGMW2SimWord cap`, without `SteadyAdversaryAdmissible` or cryptographic
  hardness assumptions.
* `Computational.Close` quantifies over uniform strict-PPT auxiliary-input samplers rather than
  non-uniform advice; however, the underlying pointwise identities `eval_exec_authGMW2Word_dummy_eq`
  and `advantage_authGMW2Word_compSim_eq_zero` hold with exact error `0` for every `cap : ℕ → ℕ` (no
  complexity or growth hypothesis), every (possibly unbounded) `A` and `Z`, and every
  `z : List Bool`.
* Because the distinguishing error is identically `0` (and independent of `A`), both the concrete
  `RuntimeBudget`-indexed theorems (where `RuntimeBudget` bounds `(Z, draw)` only, with reply-cap
  floor `0`) and the asymptotic theorems require only `ComputableInPolyTime cap encUnary encNat` —
  no `PolynomiallyBounded cap` or unary-output bound is needed (for example, `cap κ = 2 ^ κ` is
  admitted).
* Both endpoints of the primary word-state theorems are separately certified uniform strict PPT
  under the same `ComputableInPolyTime cap encUnary encNat` premise: `authGMW2WordProtocol_isPPT`
  (and `authGMW2HybridWord_isPPT`, `AuthGMWFromHComMul.WordState`, over `fHComMulWord_isPPT`)
  and `fAuthGMWWord_isPPT` (`Functionality.AuthGMW.WordState`). The abstract
  `authGMW2Protocol cap` and `fAuthGMW 2 cap` store `ℕ`-indexed total functions and carry no
  `WordCodec`; `authGMW2_emulatesOn_admissible_of_syncBarrier` transfers synchronous-barrier
  emulation to `(fAuthGMW 2 cap).toProtocol` via `eval_exec_fAuthGMWWord_eq` to match callers
  written against `fAuthGMW 2` (such as `maliciousGMWAuthProtocol`).
* Outer-network activation `finalizeWire` of `authGMW2HybridWord` remains a monolithic synchronous
  public-control barrier (reading both honest parties' uncommunicated `wireCmd` lists, branching on
  `i ∈ C` in `netMaybeCanFinalizeWord`, and atomically marking honest `ready` logs via
  `agmwSetReadyWord` to match `fAuthGMW`'s global `wires` table), while `AGMWNetQ.abort`
  (`agmwSetAbortWord`) branches directly on `0 ∈ C ∨ 1 ∈ C` (`C.Nonempty`) with zero `fHComMulWord`
  calls. Honest-run completeness (`eval_exec_authGMW2HonestEnv` in
  `AuthGMWFromHComMul.Completeness`, for `C = ∅` and `6 ≤ cap κ`) transfers directly to
  `authGMW2WordProtocol cap` via `eval_exec_authGMW2WordProtocol_eq`. Decoupling
  `finalizeWire`/`abort` into party-local `C`-independent activations, realizing `fHComMulWord`
  from bit OT, and composing `authGMW2WordProtocol` with `maliciousGMWAuthHybrid` in the strict-PPT
  layer remain subsequent work under #1212 (with uniform growing-circuit-family SFE tracked in
  #5285).

## Main definitions

* `Cslib.Crypto.Protocols.UC.authGMW2Source`, `Cslib.Crypto.Protocols.UC.authGMW2Target`:
  real- and ideal-world `Computational.Profile`s over `agmwRealNetPort` and `authGMWIdealNetPort 2`.
* `Cslib.Crypto.Protocols.UC.authGMW2RuntimeSource`,
  `Cslib.Crypto.Protocols.UC.authGMW2RuntimeTarget`: `RuntimeBudget`-indexed concrete profiles
  lifting `authGMW2Source` and `authGMW2Target` over an arbitrary control port with reply-cap floor
  `0`.

## Main results

* `Cslib.Crypto.Protocols.UC.authGMW2Source_eligible_dummy`: `dummyAdversary` is eligible under
  `authGMW2Source agmwRealNetPort`.
* `Cslib.Crypto.Protocols.UC.eval_exec_authGMW2Word_dummy_eq`: exact `PMF` execution equality
  between `authGMW2WordProtocol cap` with `dummyAdversary` and `(fAuthGMWWord 2 cap).toProtocol`
  with `authGMW2SimWord cap`.
* `Cslib.Crypto.Protocols.UC.advantage_authGMW2Word_compSim_eq_zero`: exact zero pointwise
  distinguishing advantage for any adversary `A` and `compSim (authGMW2SimWord cap) A`.
* `Cslib.Crypto.Protocols.UC.authGMW2_concreteWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.authGMW2_concreteEmulates_of_syncBarrier`: intermediate
  synchronous-barrier `RuntimeBudget`-indexed `Computational.ConcreteWitness` and
  `Computational.ConcreteEmulates` steps for `authGMW2WordProtocol cap` targeting
  `(fAuthGMWWord 2 cap).toProtocol` with identity budget map and error `0`.
* `Cslib.Crypto.Protocols.UC.authGMW2DummyWitness_of_syncBarrier`: intermediate synchronous-barrier
  `Computational.Witness` step pairing `dummyAdversary` directly with `authGMW2SimWord cap`
  targeting `(fAuthGMWWord 2 cap).toProtocol`.
* `Cslib.Crypto.Protocols.UC.authGMW2Witness_of_syncBarrier`: intermediate synchronous-barrier
  `Computational.Witness` step pairing any `authGMW2Source`-eligible adversary `A` with
  `compSim (authGMW2SimWord cap) A` targeting `(fAuthGMWWord 2 cap).toProtocol`.
* `Cslib.Crypto.Protocols.UC.authGMW2_emulatesOn_fAuthGMW2Word_admissible_of_syncBarrier`:
  intermediate synchronous-barrier uniform strict-PPT `Computational.EmulatesOn` step for
  `authGMW2WordProtocol cap` targeting `(fAuthGMWWord 2 cap).toProtocol` over
  `authGMW2Source control` and uncapped `authGMW2Target Q R`.
* `Cslib.Crypto.Protocols.UC.authGMW2_emulatesOn_admissible_of_syncBarrier`: intermediate
  synchronous-barrier transfer of `authGMW2Witness_of_syncBarrier` to the abstract ideal
  functionality `(fAuthGMW 2 cap).toProtocol`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC realization in the
  hybrid model; adapted here to this library's static-corruption pull-based word-port framework.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707): malicious Boolean-circuit evaluation from authenticated shares.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Source, target, and runtime-indexed concrete profiles -/

/-- Library construction (no cited definition): real-world computational UC profile for
`authGMW2WordProtocol cap` over control port `control` (#1212, #5293, #8377). Uses
`agmwRealNetPort`, requires `SteadyAdversaryAdmissible` on adversaries `A`, and imposes no extra
tester predicate beyond strict PPT of `Z`. -/
@[expose] def authGMW2Source {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 (AuthGMWInput 2) AuthGMWOutput AGMWCompNetQ AGMWCompNetR Q R where
  network := agmwRealNetPort
  adversary A := SteadyAdversaryAdmissible agmwRealNetPort control A
  tester _ _ _ := True

/-- Library construction (no cited definition): ideal-world computational UC profile for
`(fAuthGMWWord 2 cap).toProtocol` and `(fAuthGMW 2 cap).toProtocol` at `authGMWIdealNetPort 2`,
imposing no extra predicates beyond strict PPT (#1212, #5293, #8377). -/
@[expose] def authGMW2Target (Q R : Type) :
    Computational.Profile 2 (AuthGMWInput 2) AuthGMWOutput
      (AuthGMWBackQ 2) (AuthGMWBackR 2) Q R :=
  Computational.Profile.all (authGMWIdealNetPort 2)

/-- Concrete `RuntimeBudget`-indexed real-world profile for `authGMW2WordProtocol cap` over control
port `control` with reply-cap floor `0` (#11047, #1212). -/
@[expose] def authGMW2RuntimeSource {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile 2 (AuthGMWInput 2) AuthGMWOutput AGMWCompNetQ AGMWCompNetR
      Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (authGMWPartyPort 2) control (authGMW2Source control)
    (fun _ => 0)

/-- Concrete `RuntimeBudget`-indexed ideal-world profile for `(fAuthGMWWord 2 cap).toProtocol` and
`(fAuthGMW 2 cap).toProtocol` over an arbitrary control port `control` with reply-cap floor `0`
(#11047, #1212). Unlike `authGMWRuntimeProfile`, this is parameterized by `control` rather than
fixing `authGMWIdealNetPort 2` and imposes no positive reply-cap floor. -/
@[expose] def authGMW2RuntimeTarget {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile 2 (AuthGMWInput 2) AuthGMWOutput
      (AuthGMWBackQ 2) (AuthGMWBackR 2) Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (authGMWPartyPort 2) control (authGMW2Target Q R)
    (fun _ => 0)

/-- `dummyAdversary` satisfies `authGMW2Source` eligibility over `agmwRealNetPort`. -/
theorem authGMW2Source_eligible_dummy :
    (authGMW2Source agmwRealNetPort).Eligible agmwRealNetPort
      (dummyAdversary 2 AGMWRealQ AGMWRealR) :=
  ⟨Adversary.isPPT_dummyAdversary 2 agmwRealNetPort,
    steadyAdversaryAdmissible_dummy 2 agmwRealNetPort⟩

/-! ### Exact zero-error simulation and synchronous-barrier concrete emulation steps -/

/-- Intermediate `#1212` step (retaining `authGMW2HybridWord`'s monolithic `finalizeWire`
synchronous barrier with cross-party `wireCmd` reads, `i ∈ C` short-circuiting in
`netMaybeCanFinalizeWord`, and atomic `agmwSetReadyWord`, plus `C.Nonempty`-gated `AGMWNetQ.abort`
via `agmwSetAbortWord`): exact zero-error `PMF` execution equality between
`authGMW2WordProtocol cap` (with `dummyAdversary`) and `(fAuthGMWWord 2 cap).toProtocol` (with
`authGMW2SimWord cap`) for every capacity schedule `cap : ℕ → ℕ`, static corruption set
`C : Finset (Fin 2)`, environment `Z`, security parameter `κ`, and auxiliary input `z` (zero
hardness or complexity assumptions on `cap`, `Z`, or `z`). -/
theorem eval_exec_authGMW2Word_dummy_eq (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput AGMWRealQ AGMWRealR)
    (κ : ℕ) (z : List Bool) :
    (exec (authGMW2WordProtocol cap) (dummyAdversary 2 AGMWRealQ AGMWRealR) C Z κ z).eval =
      (exec (fAuthGMWWord 2 cap).toProtocol (authGMW2SimWord cap) C Z κ z).eval :=
  (eval_exec_authGMW2WordProtocol_eq cap _ C Z κ z).trans <|
    (eval_exec_authGMW2_dummy_eq cap C Z κ z).trans
      (eval_exec_fAuthGMW2Word_authGMW2SimWord_eq cap C Z κ z).symm

private theorem eval_exec_authGMW2Word_compSim_eq (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput AGMWCompNetQ AGMWCompNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput Q R)
    (κ : ℕ) (z : List Bool) :
    (exec (authGMW2WordProtocol cap) A C Z κ z).eval =
      (exec (fAuthGMWWord 2 cap).toProtocol (compSim (authGMW2SimWord cap) A) C Z κ z).eval := by
  rw [exec_eq_exec_dummy (authGMW2WordProtocol cap) A, exec_compSim]
  exact eval_exec_authGMW2Word_dummy_eq cap C (absorbAdversary C A Z) κ z

/-- Intermediate `#1212` step (retaining `authGMW2HybridWord`'s monolithic `finalizeWire`
synchronous barrier with cross-party `wireCmd` reads, `i ∈ C` short-circuiting in
`netMaybeCanFinalizeWord`, and atomic `agmwSetReadyWord`, plus `C.Nonempty`-gated `AGMWNetQ.abort`
via `agmwSetAbortWord`): exact zero pointwise distinguishing advantage between
`authGMW2WordProtocol cap` with any adversary `A` and `(fAuthGMWWord 2 cap).toProtocol` with
`compSim (authGMW2SimWord cap) A` (#1212, #11047), for every capacity schedule `cap`, static
corruption set `C : Finset (Fin 2)`, environment `Z`, security parameter `κ`, and auxiliary input
`z` (zero hardness assumptions). -/
theorem advantage_authGMW2Word_compSim_eq_zero (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput AGMWCompNetQ AGMWCompNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput Q R)
    (κ : ℕ) (z : List Bool) :
    advantage (authGMW2WordProtocol cap) (fAuthGMWWord 2 cap).toProtocol A
      (compSim (authGMW2SimWord cap) A) C Z κ z = 0 := by
  rw [advantage, eval_exec_authGMW2Word_compSim_eq, Game.advantage_self]

/-- Intermediate synchronous-barrier step of `#1212` (falls short of a distributed, party-local,
`C`-independent strict-PPT UC realization: `authGMW2HybridWord` retains the monolithic
`finalizeWire` synchronous barrier with cross-party `wireCmd` reads, `i ∈ C` short-circuiting in
`netMaybeCanFinalizeWord`, and atomic `agmwSetReadyWord`, plus `C.Nonempty`-gated `AGMWNetQ.abort`
via `agmwSetAbortWord`; restricts general adversaries to `SteadyAdversaryAdmissible`, `#5293`, and
leaves `authGMW2Target` uncapped, `#10521`; pull-based word-port model over ideal
`fHComMulWord (authGMW2MulCap cap)`, not ITM UC [Canetti2020]; `#1212` remains open):
`RuntimeBudget`-indexed `Computational.ConcreteWitness` pairing any `authGMW2Source`-eligible
adversary `A` with `compSim (authGMW2SimWord cap) A` for `authGMW2WordProtocol cap` targeting
`(fAuthGMWWord 2 cap).toProtocol`, for any `cap` computable in polynomial time from unary `κ` to
binary `encNat`, with identity budget map and exact error `0` across all four static corruption
sets `C : Finset (Fin 2)`. -/
theorem authGMW2_concreteWitness_of_syncBarrier {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput AGMWCompNetQ AGMWCompNetR Q R}
    (hA : (authGMW2Source control).Eligible control A) :
    Computational.ConcreteWitness (authGMW2RuntimeSource control) (authGMW2RuntimeTarget control)
      (authGMW2WordProtocol cap) (fAuthGMWWord 2 cap).toProtocol A
      (compSim (authGMW2SimWord cap) A) (fun _ b => b) (fun _ _ => 0) :=
  Computational.ConcreteWitness.of_eval_eq
    ⟨isPPT_compSim_authGMW2SimWord hcap hA.2, trivial⟩
    (fun _ _ _ _ _ h => h)
    (eval_exec_authGMW2Word_compSim_eq cap A)

/-- Intermediate synchronous-barrier step of `#1212` (falls short of a distributed, party-local,
`C`-independent strict-PPT UC realization: `authGMW2HybridWord` retains the monolithic
`finalizeWire` synchronous barrier with cross-party `wireCmd` reads, `i ∈ C` short-circuiting in
`netMaybeCanFinalizeWord`, and atomic `agmwSetReadyWord`, plus `C.Nonempty`-gated `AGMWNetQ.abort`
via `agmwSetAbortWord`; restricts general adversaries to `SteadyAdversaryAdmissible`, `#5293`, and
leaves `authGMW2Target` uncapped, `#10521`; pull-based word-port model over ideal
`fHComMulWord (authGMW2MulCap cap)`, not ITM UC [Canetti2020]; `#1212` remains open):
`RuntimeBudget`-indexed `Computational.ConcreteEmulates` step targeting
`(fAuthGMWWord 2 cap).toProtocol` for `authGMW2WordProtocol cap` over any control port `control`,
for any `cap` computable in polynomial time from unary `κ` to binary `encNat`, with identity budget
map and exact error `0`. -/
theorem authGMW2_concreteEmulates_of_syncBarrier {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates (authGMW2RuntimeSource control) (authGMW2RuntimeTarget control)
      (authGMW2WordProtocol cap) (fAuthGMWWord 2 cap).toProtocol
      (fun _ b => b) (fun _ _ => 0) :=
  fun _ hA =>
    ⟨compSim (authGMW2SimWord cap) _, authGMW2_concreteWitness_of_syncBarrier hcap control hA⟩

/-! ### Synchronous-barrier asymptotic uniform strict-PPT witness and emulation steps -/

/-- Intermediate synchronous-barrier step of `#1212` (falls short of a distributed, party-local,
`C`-independent strict-PPT UC realization: `authGMW2HybridWord` retains the monolithic
`finalizeWire` synchronous barrier with cross-party `wireCmd` reads, `i ∈ C` short-circuiting in
`netMaybeCanFinalizeWord`, and atomic `agmwSetReadyWord`, plus `C.Nonempty`-gated `AGMWNetQ.abort`
via `agmwSetAbortWord`; pull-based word-port model over ideal `fHComMulWord (authGMW2MulCap cap)`
with uncapped target `#10521`, not ITM UC [Canetti2020]; `#1212` remains open): designated uniform
strict-PPT `Computational.Witness` pairing `dummyAdversary` directly with `authGMW2SimWord cap`
over `agmwRealNetPort` for `authGMW2WordProtocol cap` targeting `(fAuthGMWWord 2 cap).toProtocol`,
for every strict-PPT environment `Z` and uniform strict-PPT sampler `draw` across all four static
corruption sets `∅, {0}, {1}, {0, 1}`, whenever `cap` is polynomial-time computable
(`encUnary → encNat`). No `SteadyAdversaryAdmissible` or `PolynomiallyBounded cap` hypothesis is
required. -/
theorem authGMW2DummyWitness_of_syncBarrier {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    Computational.Witness (authGMWPartyPort 2) agmwRealNetPort
      (authGMW2Source agmwRealNetPort) (authGMW2Target AGMWRealQ AGMWRealR)
      (authGMW2WordProtocol cap) (fAuthGMWWord 2 cap).toProtocol
      (dummyAdversary 2 AGMWRealQ AGMWRealR) (authGMW2SimWord cap) where
  eligible := ⟨authGMW2SimWord_isPPT hcap, trivial⟩
  carry _ _ h := ⟨h.1, trivial⟩
  close C Z _ := Computational.Close.of_eval_eq (eval_exec_authGMW2Word_dummy_eq cap C Z)

/-- Intermediate synchronous-barrier step of `#1212` (falls short of a distributed, party-local,
`C`-independent strict-PPT UC realization: `authGMW2HybridWord` retains the monolithic
`finalizeWire` synchronous barrier with cross-party `wireCmd` reads, `i ∈ C` short-circuiting in
`netMaybeCanFinalizeWord`, and atomic `agmwSetReadyWord`, plus `C.Nonempty`-gated `AGMWNetQ.abort`
via `agmwSetAbortWord`; restricts general adversaries to `SteadyAdversaryAdmissible`, `#5293`, and
leaves `authGMW2Target` uncapped, `#10521`; pull-based word-port model over ideal
`fHComMulWord (authGMW2MulCap cap)`, not ITM UC [Canetti2020]; `#1212` remains open): designated
uniform strict-PPT `Computational.Witness` pairing any `authGMW2Source`-eligible adversary `A` with
`compSim (authGMW2SimWord cap) A` for `authGMW2WordProtocol cap` targeting
`(fAuthGMWWord 2 cap).toProtocol` over any control port `control`, derived from
`authGMW2_concreteWitness_of_syncBarrier` via `Computational.ConcreteWitness.toWitness_runtime`
(requiring only `ComputableInPolyTime cap encUnary encNat`, not `PolynomiallyBounded cap`). -/
theorem authGMW2Witness_of_syncBarrier {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput AGMWCompNetQ AGMWCompNetR Q R}
    (hA : (authGMW2Source control).Eligible control A) :
    Computational.Witness (authGMWPartyPort 2) control
      (authGMW2Source control) (authGMW2Target Q R)
      (authGMW2WordProtocol cap) (fAuthGMWWord 2 cap).toProtocol
      A (compSim (authGMW2SimWord cap) A) :=
  (authGMW2_concreteWitness_of_syncBarrier hcap control hA).toWitness_runtime (.const 0) fun _ _ =>
    negligible_zero

/-- Intermediate synchronous-barrier step of `#1212` (falls short of a distributed, party-local,
`C`-independent strict-PPT UC realization: `authGMW2HybridWord` retains the monolithic
`finalizeWire` synchronous barrier with cross-party `wireCmd` reads, `i ∈ C` short-circuiting in
`netMaybeCanFinalizeWord`, and atomic `agmwSetReadyWord`, plus `C.Nonempty`-gated `AGMWNetQ.abort`
via `agmwSetAbortWord`; restricts general adversaries to `SteadyAdversaryAdmissible`, `#5293`,
rather than unrestricted `Computational.Realizes`, and leaves `authGMW2Target` uncapped without
`ExecCap`, `#10521`; pull-based word-port model over ideal `fHComMulWord (authGMW2MulCap cap)`,
not ITM UC [Canetti2020]; `#1212` remains open): uniform strict-PPT computational UC emulation step
(`Computational.EmulatesOn`) targeting `(fAuthGMWWord 2 cap).toProtocol` for
`authGMW2WordProtocol cap` over `authGMW2Source control` and `authGMW2Target Q R` across all four
static corruption sets `∅, {0}, {1}, {0, 1}`, whenever `cap` is polynomial-time computable
(`encUnary → encNat`), with zero computational hardness assumptions and no
`PolynomiallyBounded cap` hypothesis. Both endpoints are separately certified uniform strict PPT
under `hcap` (`authGMW2WordProtocol_isPPT`, `fAuthGMWWord_isPPT`). Derived from
`authGMW2_concreteEmulates_of_syncBarrier` via
`Computational.ConcreteEmulates.toEmulatesOn_runtime`; `authGMW2DummyWitness_of_syncBarrier` covers
`dummyAdversary` directly via `authGMW2SimWord cap` without `SteadyAdversaryAdmissible`. -/
theorem authGMW2_emulatesOn_fAuthGMW2Word_admissible_of_syncBarrier {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (authGMWPartyPort 2) control
      (authGMW2Source control) (authGMW2Target Q R)
      (authGMW2WordProtocol cap) (fAuthGMWWord 2 cap).toProtocol :=
  (authGMW2_concreteEmulates_of_syncBarrier hcap control).toEmulatesOn_runtime (.const 0)
    fun _ _ => negligible_zero

/-- Intermediate synchronous-barrier step of `#1212` (falls short of a distributed, party-local,
`C`-independent strict-PPT UC realization: `authGMW2HybridWord` retains the monolithic
`finalizeWire` synchronous barrier with cross-party `wireCmd` reads, `i ∈ C` short-circuiting in
`netMaybeCanFinalizeWord`, and atomic `agmwSetReadyWord`, plus `C.Nonempty`-gated `AGMWNetQ.abort`
via `agmwSetAbortWord`, with the same `SteadyAdversaryAdmissible` and uncapped-target restrictions
as `authGMW2_emulatesOn_fAuthGMW2Word_admissible_of_syncBarrier`, `#5293`, `#10521`; not
unrestricted `Computational.Realizes` and not ITM UC [Canetti2020]; `#1212` remains open):
transfers `authGMW2Witness_of_syncBarrier` from `(fAuthGMWWord 2 cap).toProtocol` to the abstract
ideal functionality `(fAuthGMW 2 cap).toProtocol` via exact execution equivalence
`eval_exec_fAuthGMWWord_eq`. -/
theorem authGMW2_emulatesOn_admissible_of_syncBarrier {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (authGMWPartyPort 2) control
      (authGMW2Source control) (authGMW2Target Q R)
      (authGMW2WordProtocol cap) (fAuthGMW 2 cap).toProtocol :=
  fun A hA =>
    let w := authGMW2Witness_of_syncBarrier hcap control hA
    ⟨compSim (authGMW2SimWord cap) A, w.eligible, w.carry, fun C Z hZ =>
      Game.Indistinguishable.trans (w.close C Z hZ)
        (Computational.Close.of_eval_eq fun κ z =>
          eval_exec_fAuthGMWWord_eq 2 cap _ C Z κ z)⟩

/-! ### Checked scaling and boundary witnesses -/

-- Scaling non-vacuity witness at `cap κ = κ`: both endpoints are uniform strict PPT, and the
-- concrete, dummy, and general-adversary emulation theorems instantiate on `dummyAdversary`, an
-- auxiliary-input-reading strict-PPT environment `Z`, and a scaling strict-PPT sampler `draw`
-- across every static corruption set `C : Finset (Fin 2)` and every security parameter `κ`.
private example {Q R : Type} (control : WordPort Q R) (C : Finset (Fin 2)) :
    let cap : ℕ → ℕ := fun κ => κ
    let D := dummyAdversary 2 AGMWRealQ AGMWRealR
    let Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput AGMWRealQ AGMWRealR :=
      fun _ z => pure (z.headD false)
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    (authGMW2WordProtocol cap).IsPPT (authGMWPartyPort 2) agmwCompNetPort ∧
      (fAuthGMWWord 2 cap).IsPPT (authGMWPartyPort 2) (authGMWBackPort 2) ∧
      Computational.EmulatesOn (authGMWPartyPort 2) control
        (authGMW2Source control) (authGMW2Target Q R)
        (authGMW2WordProtocol cap) (fAuthGMWWord 2 cap).toProtocol ∧
      Computational.EmulatesOn (authGMWPartyPort 2) control
        (authGMW2Source control) (authGMW2Target Q R)
        (authGMW2WordProtocol cap) (fAuthGMW 2 cap).toProtocol ∧
      Computational.ConcreteEmulates (authGMW2RuntimeSource control)
        (authGMW2RuntimeTarget control) (authGMW2WordProtocol cap)
        (fAuthGMWWord 2 cap).toProtocol (fun _ b => b) (fun _ _ => 0) ∧
      Computational.Close (exec (authGMW2WordProtocol cap) D C Z)
        (exec (fAuthGMWWord 2 cap).toProtocol (authGMW2SimWord cap) C Z) ∧
      Computational.Close (exec (authGMW2WordProtocol cap) D C Z)
        (exec (fAuthGMWWord 2 cap).toProtocol (compSim (authGMW2SimWord cap) D) C Z) ∧
      advantage (authGMW2WordProtocol cap) (fAuthGMWWord 2 cap).toProtocol D
        (compSim (authGMW2SimWord cap) D) C Z 5 [true, false] = 0 ∧
      (∃ budget : ℕ → Computational.RuntimeBudget,
        Computational.RuntimeBudget.IsPolynomial budget ∧
        ∀ κ, (authGMW2RuntimeSource agmwRealNetPort).tester κ (budget κ) D C Z draw ∧
          Game.advantage
            (Computational.sampled (exec (authGMW2WordProtocol cap) D C Z) draw κ)
            (Computational.sampled (exec (fAuthGMWWord 2 cap).toProtocol
              (compSim (authGMW2SimWord cap) D) C Z) draw κ) ≤ 0) := by
  intro cap D Z draw
  have hcap : ComputableInPolyTime cap encUnary encNat := ComputableInPolyTime.unary_to_binary
  have hZ : Z.IsPPT (authGMWPartyPort 2) agmwRealNetPort := by
    have hhead : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false)
        encEnvParam encBool := by
      realize_ppt
    exact hhead.isOraclePPTOn.congr fun _ _ _ _ => rfl
  have hTests :
      (authGMW2Source agmwRealNetPort).Tests (authGMWPartyPort 2) agmwRealNetPort D C Z :=
    ⟨hZ, trivial⟩
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.of_eq fun _ => rfl :
      ComputableInPolyTime (fun κ => encUnary κ) encUnary encBits).isPPTOn
  obtain ⟨budget, hpoly, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule hZ hdraw (fun _ => 0) (.const 0)
  have wC :=
    authGMW2_concreteWitness_of_syncBarrier hcap agmwRealNetPort authGMW2Source_eligible_dummy
  exact ⟨authGMW2WordProtocol_isPPT hcap,
    fAuthGMWWord_isPPT 2 hcap,
    authGMW2_emulatesOn_fAuthGMW2Word_admissible_of_syncBarrier hcap control,
    authGMW2_emulatesOn_admissible_of_syncBarrier hcap control,
    authGMW2_concreteEmulates_of_syncBarrier hcap control,
    (authGMW2DummyWitness_of_syncBarrier hcap).close C Z hTests,
    (authGMW2Witness_of_syncBarrier hcap agmwRealNetPort authGMW2Source_eligible_dummy).close
      C Z hTests,
    advantage_authGMW2Word_compSim_eq_zero cap D C Z 5 [true, false],
    ⟨budget, hpoly, fun κ =>
      let ht := ⟨trivial, Nat.zero_le _, hrun κ⟩
      ⟨ht, wC.bound κ (budget κ) C Z draw ht⟩⟩⟩

-- Boundary witness at `cap κ = 0`, `κ = 0`, `z = []`, together with rejection of a degenerate
-- zero-state `RuntimeBudget` by `authGMW2RuntimeSource`.
private example (C : Finset (Fin 2)) :
    let cap : ℕ → ℕ := fun _ => 0
    let D := dummyAdversary 2 AGMWRealQ AGMWRealR
    let Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput AGMWRealQ AGMWRealR :=
      fun _ z => pure (z.headD false)
    let draw : Computational.Sampler := fun _ => pure []
    (authGMW2WordProtocol cap).IsPPT (authGMWPartyPort 2) agmwCompNetPort ∧
      (fAuthGMWWord 2 cap).IsPPT (authGMWPartyPort 2) (authGMWBackPort 2) ∧
      Computational.ConcreteEmulates (authGMW2RuntimeSource agmwRealNetPort)
        (authGMW2RuntimeTarget agmwRealNetPort) (authGMW2WordProtocol cap)
        (fAuthGMWWord 2 cap).toProtocol (fun _ b => b) (fun _ _ => 0) ∧
      Computational.Witness (authGMWPartyPort 2) agmwRealNetPort
        (authGMW2Source agmwRealNetPort) (authGMW2Target AGMWRealQ AGMWRealR)
        (authGMW2WordProtocol cap) (fAuthGMWWord 2 cap).toProtocol D (authGMW2SimWord cap) ∧
      Computational.EmulatesOn (authGMWPartyPort 2) agmwRealNetPort
        (authGMW2Source agmwRealNetPort) (authGMW2Target AGMWRealQ AGMWRealR)
        (authGMW2WordProtocol cap) (fAuthGMWWord 2 cap).toProtocol ∧
      Computational.EmulatesOn (authGMWPartyPort 2) agmwRealNetPort
        (authGMW2Source agmwRealNetPort) (authGMW2Target AGMWRealQ AGMWRealR)
        (authGMW2WordProtocol cap) (fAuthGMW 2 cap).toProtocol ∧
      advantage (authGMW2WordProtocol cap) (fAuthGMWWord 2 cap).toProtocol D
        (compSim (authGMW2SimWord cap) D) C Z 0 [] = 0 ∧
      ¬ (authGMW2RuntimeSource agmwRealNetPort).tester 0
        ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, 0, 0⟩ D C Z draw := by
  intro cap D Z draw
  have hcap : ComputableInPolyTime cap encUnary encNat := .const 0
  exact ⟨authGMW2WordProtocol_isPPT hcap,
    fAuthGMWWord_isPPT 2 hcap,
    authGMW2_concreteEmulates_of_syncBarrier hcap agmwRealNetPort,
    authGMW2DummyWitness_of_syncBarrier hcap,
    authGMW2_emulatesOn_fAuthGMW2Word_admissible_of_syncBarrier hcap agmwRealNetPort,
    authGMW2_emulatesOn_admissible_of_syncBarrier hcap agmwRealNetPort,
    advantage_authGMW2Word_compSim_eq_zero cap D C Z 0 [],
    fun ⟨_, _, hrun, _⟩ => Computational.not_withinEnvControlTime_zero_states hrun⟩

-- Super-polynomial binary-encoded capacity witness `cap κ = 2 ^ κ`, confirming that
-- `PolynomiallyBounded cap` is not required for the synchronous-barrier strict-PPT emulation
-- steps.
private example :
    let cap : ℕ → ℕ := fun κ => 2 ^ κ
    (authGMW2WordProtocol cap).IsPPT (authGMWPartyPort 2) agmwCompNetPort ∧
      (fAuthGMWWord 2 cap).IsPPT (authGMWPartyPort 2) (authGMWBackPort 2) ∧
      Computational.EmulatesOn (authGMWPartyPort 2) agmwRealNetPort
        (authGMW2Source agmwRealNetPort) (authGMW2Target AGMWRealQ AGMWRealR)
        (authGMW2WordProtocol cap) (fAuthGMWWord 2 cap).toProtocol ∧
      Computational.EmulatesOn (authGMWPartyPort 2) agmwRealNetPort
        (authGMW2Source agmwRealNetPort) (authGMW2Target AGMWRealQ AGMWRealR)
        (authGMW2WordProtocol cap) (fAuthGMW 2 cap).toProtocol :=
  let hcap := ComputableInPolyTime.binary_two_pow
  ⟨authGMW2WordProtocol_isPPT hcap,
    fAuthGMWWord_isPPT 2 hcap,
    authGMW2_emulatesOn_fAuthGMW2Word_admissible_of_syncBarrier hcap agmwRealNetPort,
    authGMW2_emulatesOn_admissible_of_syncBarrier hcap agmwRealNetPort⟩

end Cslib.Crypto.Protocols.UC

end
