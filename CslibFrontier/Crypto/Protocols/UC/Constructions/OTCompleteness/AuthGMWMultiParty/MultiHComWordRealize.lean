/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComProtocolWord.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComSecurity
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComSimWord
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComSimWord.Ports
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordState
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
public import CslibFrontier.Crypto.Protocols.UC.RuntimeConcrete
import CslibFrontier.Crypto.Negligible.Dyadic

/-!
# Computational Strict-PPT UC Emulation Steps for `multiHComWordProtocol`

Intermediate `#1212` step module (falls short of unrestricted `Computational.Realizes` and of an
explicit-`fbc`, point-to-point-channel realization: `multiHComHybridWord` retains implicit
non-equivocating authenticated broadcast via `MultiHComHybridWordState.pub` and unconditional
synchronous abort via `MultiHComNetQ.abort` / `MultiHComHybridWordState.setAbortAll`,
`multiHComSource` restricts general adversaries to `SteadyAdversaryAdmissible`, and
`multiHComTarget` is uncapped without `ExecCap`; `#1212`, `#5293`, and `#10521` remain open).

Composes the concrete statistical dummy-adversary simulation bounds `closeTo_exec_multiHCom_dummy`,
`eval_exec_multiHCom_dummy_eq_of_err_zero`, and `advantage_multiHCom_dummy_le`
(`AuthGMWMultiParty.MultiHComSecurity`), the word-state protocol equivalence
`eval_exec_multiHComWordProtocol_eq` (`AuthGMWMultiParty.MultiHComProtocolWord.Hybrid`), and the
word-state simulator `multiHComSimWord` with its execution equivalence
`eval_exec_fMultiHComWord_multiHComSimWord_eq` and uniform strict-PPT certificates
`multiHComSimWord_isPPT` and `isPPT_compSim_multiHComSimWord` (`AuthGMWMultiParty.MultiHComSimWord`)
to prove concrete `RuntimeBudget`-indexed (`Computational.ConcreteEmulates`) and asymptotic
(`Computational.EmulatesOn`) uniform strict-PPT UC emulation steps targeting
`fMultiHComWord n cap` (and its abstract counterpart `fMultiHCom n cap`) for
`multiHComWordProtocol n cap` over `pairCount n` embedded pairwise
`fHCom2Word (multiHComPairCap n cap)` sessions across every static corruption set
`C : Finset (Fin n)` (#1212, #5293, #8377, #11047).

## Model boundary

Every result is an intermediate step toward #1212 (not a registered textbook endpoint and not
unrestricted `Computational.Realizes`) in this library's constant-party, single-session,
static-corruption, pull-based, uniform strict-PPT word-port UC model
(`CslibFrontier/Crypto/Protocols/UC/Computational.lean`, `PPT.lean`, and `RuntimeConcrete.lean`),
with zero computational hardness assumptions and ideal pairwise
`fHCom2Word (multiHComPairCap n cap)` sessions (`multiHComPairSubsWord n cap`) as the hybrid
functionalities. No equivalence to interactive Turing machine UC [Canetti2020] is claimed:

* **Embedded synchronous multi-party abstractions (`MultiHComProtocol.lean`,
  `MultiHComProtocolWord.Hybrid`):** beyond isolated pairwise `fHCom2Word` sessions and
  authenticated-channel wire guards, `multiHComHybridWord` retains (1) *implicit non-equivocating
  authenticated broadcast* via `MultiHComHybridWordState.pub` (a shared, write-once, globally
  consistent control transcript for `pubAckMask`, `challenge`, `response`, and `pubVer`, rather
  than composing explicit `fbc` from
  `CslibFrontier/Crypto/Protocols/UC/Functionality/Broadcast.lean`; strictly stronger than pairwise
  `fHCom2Word` plus point-to-point channels for `n ≥ 3`), and
  (2) *unconditional synchronous abort* via `MultiHComNetQ.abort` /
  `MultiHComHybridWordState.setAbortAll` (marking `sender` aborted for every honest party `i ∉ C`
  simultaneously, even when `C = ∅`, matching `fMultiHCom`'s unconditional `abort`;
  already-delivered outputs persist). Aside from `setAbortAll` (which prepends `sender` to `aborted`
  for every `i ∉ C`), each party's local state in `MultiHComHybridWordState.party` is read and
  updated only by that party's own honest activations (`i ∉ C`), and
  `MultiHComPubWordState.allAckMask` / `MultiHComPubWordState.canDeliverCommit` read only `pub`
  without branching on `C`, while `ackMask`, `sampleChallenge`, `respondCheck`, and `verifyCheck`
  branch on the acting party's membership in `C` so the adversary supplies corrupt parties'
  broadcast entries.
* **Party count and `n = 0` boundary:** the pointwise simulation bounds
  (`closeTo_exec_multiHComWord_dummy`, `eval_exec_multiHComWord_dummy_eq_of_err_zero`,
  `advantage_multiHComWord_compSim_le`) hold for every `n : ℕ` (including `n = 0`). The profiles
  and strict-PPT theorems hold for every constant `n : ℕ` with `[NeZero n]` (not a function of `κ`,
  including `n = 1` where `pairCount 1 = 0` and `n = 2` where `pairCount 2 = 1`); at `n = 0`,
  `MultiHComCompNetQ 0` and `MultiHComBackdoor 0` are empty so no total `WordPort` exists.
* **Source and target profiles:** `multiHComSource n control` uses `multiHComRealNetPort n`,
  imposes `SteadyAdversaryAdmissible` on general adversaries `A` (excluding stateful adversaries
  whose additive growth depends on `PPTParam.replyBound` or whose per-activation request cost is
  not bounded by a uniform polynomial-time unary function of `(p, req)`; lifting this restriction
  to `Computational.Profile.all` and `Computational.Realizes` is tracked in #5293), and imposes no
  extra restriction (`tester := True`) on strict-PPT environments `Z`. `multiHComTarget n` is
  uncapped `Computational.Profile.all (multiHComIdealNetPort n)` without an `ExecCap` bound
  (#10521): `fMultiHComWord n cap` replies encode in at most `2 * |query| + 4` bits
  (`length_reply_multiHComPartyPort_le`, `length_reply_multiHComBackPort_le`), and
  `multiHComRealNetPort n` replies carry `MultiHComOutput n` and `HComOutput` payloads (such as
  `committed` slot indices and `openedLin` index lists) whose lengths grow with queries.
* **Dummy-adversary witness:** against `dummyAdversary n (MultiHComRealQ n) (MultiHComRealR n)` at
  `multiHComRealNetPort n`, `multiHComSource_eligible_dummy` and `multiHComDummyWitness` cover
  every strict-PPT environment `Z` and uniform strict-PPT auxiliary-input sampler across all static
  corruption sets `C : Finset (Fin n)` directly via `multiHComSimWord n cap`, without a
  `SteadyAdversaryAdmissible` premise or cryptographic hardness assumptions.
* **Statistical error, auxiliary input, and capacity hypotheses:** `Computational.Close` quantifies
  over uniform strict-PPT auxiliary-input samplers rather than non-uniform advice; however,
  `closeTo_exec_multiHComWord_dummy` and `advantage_multiHComWord_compSim_le` hold with the sharp
  `C`-dependent statistical error `multiHComErr n cap C κ` (equal to
  `(C.card * cap κ) * 2⁻¹ ^ (κ + 1)` when `2 ≤ (Finset.univ \ C).card`, and `0` when `C = ∅`,
  `C = Finset.univ`, `(Finset.univ \ C).card ≤ 1`, or `n ≤ 2`) for every `cap : ℕ → ℕ`, every
  (possibly unbounded) `A` and `Z`, and every `z : List Bool`. Because the global upper bound
  `((n * cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)` (`multiHComErr_le_global`, matching
  `realizesWithin_multiHCom`) is independent of `A`, `Z`, and query counts,
  `multiHCom_concreteWitness` and `multiHCom_concreteEmulates` use `RuntimeBudget` (bounding
  `(Z, draw)` only, with reply-cap floor `0`) and require only
  `ComputableInPolyTime cap encUnary encNat` (no `PolynomiallyBounded cap`). The asymptotic
  theorems (`multiHComDummyWitness`, `multiHComWitness`,
  `multiHCom_emulatesOn_fMultiHComWord_admissible`, `multiHCom_emulatesOn_admissible`) additionally
  require `PolynomiallyBounded cap` so that `((n * cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)` is
  negligible.
* **Separate endpoint efficiency and completeness:** both endpoints of the primary word-state
  theorems (and the composed ideal-world execution machine for `multiHComSimWord n cap`) are
  separately certified uniform strict PPT under `ComputableInPolyTime cap encUnary encNat`:
  `multiHComWordProtocol_isPPT` (`AuthGMWMultiParty.MultiHComProtocolWord`, over
  `multiHComPairSubsWord_isPPT`), `fMultiHComWord_isPPT` (`AuthGMWMultiParty.MultiHComWordState`),
  and `isPPTFamily_execMachine_multiHComSimWord` (`AuthGMWMultiParty.MultiHComSimWord`). The
  abstract `multiHComProtocol n cap` and `fMultiHCom n cap` store total functions over infinite
  domains and carry no `WordCodec`; `multiHCom_emulatesOn_admissible` transfers emulation to
  `(fMultiHCom n cap).toProtocol` via `eval_exec_fMultiHComWord_eq` for callers written against
  `fMultiHCom n` (such as `authGMWProtocol`), while `multiHComIdealNetPort n` matches session `0`
  (`authGMWSubNetPort n 0` in `AuthGMWWordState.Ports`) of `authGMWWordProtocol`. Honest-run
  completeness (`eval_exec_multiHCom_honest_complete`, at `C = ∅`) transfers directly to
  `multiHComWordProtocol n cap` via `eval_exec_multiHComWordProtocol_eq`. Replacing `pub` with
  explicit `fbc`, realizing pairwise `fHCom2Word` from bit OT, and composing
  `multiHComWordProtocol` into `authGMWHybridWord` in the strict-PPT layer remain subsequent work
  under #1212.

## Main definitions

* `Cslib.Crypto.Protocols.UC.multiHComSource`, `Cslib.Crypto.Protocols.UC.multiHComTarget`:
  real- and ideal-world `Computational.Profile`s over `multiHComRealNetPort n` and
  `multiHComIdealNetPort n`.
* `Cslib.Crypto.Protocols.UC.multiHComRuntimeSource`,
  `Cslib.Crypto.Protocols.UC.multiHComRuntimeTarget`: `RuntimeBudget`-indexed concrete profiles
  lifting `multiHComSource` and `multiHComTarget` over an arbitrary control port with reply-cap
  floor `0`.

## Main results

* `Cslib.Crypto.Protocols.UC.multiHComSource_eligible_dummy`: `dummyAdversary` is eligible under
  `multiHComSource n (multiHComRealNetPort n)`.
* `Cslib.Crypto.Protocols.UC.closeTo_exec_multiHComWord_dummy`: concrete `CloseTo` bound
  `multiHComErr n cap C κ` between `multiHComWordProtocol n cap` (with `dummyAdversary`) and
  `(fMultiHComWord n cap).toProtocol` (with `multiHComSimWord n cap`) for every `n : ℕ`.
* `Cslib.Crypto.Protocols.UC.eval_exec_multiHComWord_dummy_eq_of_err_zero`: exact `PMF` execution
  equality whenever `multiHComErr n cap C κ = 0` (covering `C = ∅`, `C = Finset.univ`,
  `(Finset.univ \ C).card ≤ 1`, and `n ≤ 2`).
* `Cslib.Crypto.Protocols.UC.advantage_multiHComWord_compSim_le`: concrete pointwise distinguishing
  advantage bound `≤ multiHComErr n cap C κ` for any adversary `A` and
  `compSim (multiHComSimWord n cap) A`.
* `Cslib.Crypto.Protocols.UC.multiHCom_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.multiHCom_concreteEmulates`: `RuntimeBudget`-indexed
  `Computational.ConcreteWitness` and `Computational.ConcreteEmulates` steps targeting
  `(fMultiHComWord n cap).toProtocol` with identity budget map and error
  `((n * cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)`.
* `Cslib.Crypto.Protocols.UC.multiHComDummyWitness`: designated `Computational.Witness` step pairing
  `dummyAdversary` directly with `multiHComSimWord n cap` targeting
  `(fMultiHComWord n cap).toProtocol`.
* `Cslib.Crypto.Protocols.UC.multiHComWitness`: designated `Computational.Witness` step pairing any
  `multiHComSource`-eligible adversary `A` with `compSim (multiHComSimWord n cap) A` targeting
  `(fMultiHComWord n cap).toProtocol`.
* `Cslib.Crypto.Protocols.UC.multiHCom_emulatesOn_fMultiHComWord_admissible`: uniform strict-PPT
  `Computational.EmulatesOn` step for `multiHComWordProtocol n cap` targeting
  `(fMultiHComWord n cap).toProtocol` over `multiHComSource n control` and uncapped
  `multiHComTarget n Q R`.
* `Cslib.Crypto.Protocols.UC.multiHCom_emulatesOn_admissible`: transfer of `multiHComWitness` to
  the abstract ideal functionality `(fMultiHCom n cap).toProtocol`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC realization in the
  hybrid model; adapted here to this library's static-corruption pull-based word-port framework.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2:
  ideal commitment interface generalized by `fMultiHCom`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Source, target, and runtime-indexed concrete profiles -/

/-- Library construction (no cited definition): real-world computational UC profile for
`multiHComWordProtocol n cap` over control port `control` (#1212, #5293, #8377). Uses
`multiHComRealNetPort n`, requires `SteadyAdversaryAdmissible` on adversaries `A`, and imposes no
extra tester predicate beyond strict PPT of `Z`. -/
@[expose] def multiHComSource (n : ℕ) [NeZero n] {Q R : Type} (control : WordPort Q R) :
    Computational.Profile n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComCompNetQ n) MultiHComCompNetR Q R where
  network := multiHComRealNetPort n
  adversary A := SteadyAdversaryAdmissible (multiHComRealNetPort n) control A
  tester _ _ _ := True

/-- Library construction (no cited definition): ideal-world computational UC profile for
`(fMultiHComWord n cap).toProtocol` and `(fMultiHCom n cap).toProtocol` at
`multiHComIdealNetPort n`, imposing no extra predicates beyond strict PPT (#1212, #5293, #8377). -/
@[expose] def multiHComTarget (n : ℕ) [NeZero n] (Q R : Type) :
    Computational.Profile n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBackdoor n) (Option (MultiHComOutput n)) Q R :=
  Computational.Profile.all (multiHComIdealNetPort n)

/-- Concrete `RuntimeBudget`-indexed real-world profile for `multiHComWordProtocol n cap` over
control port `control` with reply-cap floor `0` (#11047, #1212). -/
@[expose] def multiHComRuntimeSource (n : ℕ) [NeZero n] {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComCompNetQ n) MultiHComCompNetR Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (multiHComPartyPort n) control
    (multiHComSource n control) (fun _ => 0)

/-- Concrete `RuntimeBudget`-indexed ideal-world profile for `(fMultiHComWord n cap).toProtocol` and
`(fMultiHCom n cap).toProtocol` over an arbitrary control port `control` with reply-cap floor `0`
(#11047, #1212). -/
@[expose] def multiHComRuntimeTarget (n : ℕ) [NeZero n] {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBackdoor n) (Option (MultiHComOutput n)) Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (multiHComPartyPort n) control
    (multiHComTarget n Q R) (fun _ => 0)

/-- `dummyAdversary` satisfies `multiHComSource` eligibility over `multiHComRealNetPort n`. -/
theorem multiHComSource_eligible_dummy (n : ℕ) [NeZero n] :
    (multiHComSource n (multiHComRealNetPort n)).Eligible (multiHComRealNetPort n)
      (dummyAdversary n (MultiHComRealQ n) (MultiHComRealR n)) :=
  ⟨Adversary.isPPT_dummyAdversary n (multiHComRealNetPort n),
    steadyAdversaryAdmissible_dummy n (multiHComRealNetPort n)⟩

/-! ### Concrete statistical simulation and `RuntimeBudget`-indexed emulation steps -/

/-- Intermediate `#1212` step (retaining `multiHComHybridWord`'s implicit non-equivocating
authenticated broadcast `MultiHComHybridWordState.pub` and unconditional synchronous abort
`MultiHComHybridWordState.setAbortAll` over pairwise `fHCom2Word (multiHComPairCap n cap)`):
statistical closeness within `multiHComErr n cap C κ` between `multiHComWordProtocol n cap` (with
`dummyAdversary`) and `(fMultiHComWord n cap).toProtocol` (with `multiHComSimWord n cap`) for every
party count `n : ℕ` (including `n = 0`), capacity schedule `cap`, static corruption set `C`,
environment `Z`, security parameter `κ`, and auxiliary input `z` (zero hardness or complexity
assumptions). -/
theorem closeTo_exec_multiHComWord_dummy {n : ℕ} (cap : ℕ → ℕ) (C : Finset (Fin n))
    (Z : Environment n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComRealQ n) (MultiHComRealR n))
    (κ : ℕ) (z : List Bool) :
    CloseTo
      (exec (multiHComWordProtocol n cap)
        (dummyAdversary n (MultiHComRealQ n) (MultiHComRealR n)) C Z κ z).eval
      (exec (fMultiHComWord n cap).toProtocol (multiHComSimWord n cap) C Z κ z).eval
      (multiHComErr n cap C κ) := by
  rw [eval_exec_multiHComWordProtocol_eq, eval_exec_fMultiHComWord_multiHComSimWord_eq]
  exact closeTo_exec_multiHCom_dummy cap C Z κ z

/-- Intermediate `#1212` step (retaining `multiHComHybridWord`'s implicit non-equivocating
authenticated broadcast `MultiHComHybridWordState.pub` and unconditional synchronous abort
`MultiHComHybridWordState.setAbortAll` over pairwise `fHCom2Word (multiHComPairCap n cap)`): exact
zero-error `PMF` execution equality between `multiHComWordProtocol n cap` (with `dummyAdversary`)
and `(fMultiHComWord n cap).toProtocol` (with `multiHComSimWord n cap`) whenever
`multiHComErr n cap C κ = 0` (including `C = ∅`, `C = Finset.univ`,
`(Finset.univ \ C).card ≤ 1`, and `n ≤ 2`), for every `n : ℕ` (including `n = 0`), `cap`, `Z`, and
`z`. -/
theorem eval_exec_multiHComWord_dummy_eq_of_err_zero {n : ℕ} (cap : ℕ → ℕ) {C : Finset (Fin n)}
    {κ : ℕ} (herr : multiHComErr n cap C κ = 0)
    (Z : Environment n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComRealQ n) (MultiHComRealR n))
    (z : List Bool) :
    (exec (multiHComWordProtocol n cap)
        (dummyAdversary n (MultiHComRealQ n) (MultiHComRealR n)) C Z κ z).eval =
      (exec (fMultiHComWord n cap).toProtocol (multiHComSimWord n cap) C Z κ z).eval :=
  (eval_exec_multiHComWordProtocol_eq n cap _ C Z κ z).trans <|
    (eval_exec_multiHCom_dummy_eq_of_err_zero cap herr Z z).trans
      (eval_exec_fMultiHComWord_multiHComSimWord_eq n cap C Z κ z).symm

private theorem advantage_multiHComWord_dummy_le {n : ℕ} (cap : ℕ → ℕ) (C : Finset (Fin n))
    (Z : Environment n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComRealQ n) (MultiHComRealR n))
    (κ : ℕ) (z : List Bool) :
    advantage (multiHComWordProtocol n cap) (fMultiHComWord n cap).toProtocol
      (dummyAdversary n (MultiHComRealQ n) (MultiHComRealR n))
      (multiHComSimWord n cap) C Z κ z ≤ multiHComErr n cap C κ := by
  dsimp only [advantage]
  rw [eval_exec_multiHComWordProtocol_eq, eval_exec_fMultiHComWord_multiHComSimWord_eq]
  exact advantage_multiHCom_dummy_le cap C Z κ z

/-- Intermediate `#1212` step (retaining `multiHComHybridWord`'s implicit non-equivocating
authenticated broadcast `MultiHComHybridWordState.pub` and unconditional synchronous abort
`MultiHComHybridWordState.setAbortAll` over pairwise `fHCom2Word (multiHComPairCap n cap)`):
concrete pointwise distinguishing advantage bound `≤ multiHComErr n cap C κ` between
`multiHComWordProtocol n cap` with any adversary `A` and `(fMultiHComWord n cap).toProtocol` with
`compSim (multiHComSimWord n cap) A` (#1212, #11047), for every `n : ℕ` (including `n = 0`),
capacity schedule `cap`, static corruption set `C`, environment `Z`, security parameter `κ`, and
auxiliary input `z` (zero hardness or complexity assumptions). -/
theorem advantage_multiHComWord_compSim_le {n : ℕ} (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComCompNetQ n) MultiHComCompNetR Q R)
    (C : Finset (Fin n)) (Z : Environment n (MultiHComInput n) (MultiHComOutput n) Q R)
    (κ : ℕ) (z : List Bool) :
    advantage (multiHComWordProtocol n cap) (fMultiHComWord n cap).toProtocol A
      (compSim (multiHComSimWord n cap) A) C Z κ z ≤ multiHComErr n cap C κ := by
  dsimp only [advantage]
  rw [exec_eq_exec_dummy (multiHComWordProtocol n cap) A, exec_compSim]
  exact advantage_multiHComWord_dummy_le cap C (absorbAdversary C A Z) κ z

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes` and of an
explicit-`fbc` realization: `multiHComHybridWord` retains implicit non-equivocating authenticated
broadcast `MultiHComHybridWordState.pub` and unconditional synchronous abort
`MultiHComHybridWordState.setAbortAll` over pairwise `fHCom2Word (multiHComPairCap n cap)`;
restricts general adversaries to `SteadyAdversaryAdmissible`, `#5293`, and leaves
`multiHComTarget` uncapped without `ExecCap`, `#10521`; pull-based word-port model, not ITM UC
[Canetti2020]; `#1212` remains open): `RuntimeBudget`-indexed `Computational.ConcreteWitness`
pairing any `multiHComSource`-eligible adversary `A` with `compSim (multiHComSimWord n cap) A` for
`multiHComWordProtocol n cap` targeting `(fMultiHComWord n cap).toProtocol`, for every constant
`n ≥ 1` and any `cap` computable in polynomial time from unary `κ` to binary `encNat` (no
`PolynomiallyBounded cap` required), with identity budget map and concrete statistical error
`((n * cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)` across all static corruption sets
`C : Finset (Fin n)`. -/
theorem multiHCom_concreteWitness (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComCompNetQ n) MultiHComCompNetR Q R}
    (hA : (multiHComSource n control).Eligible control A) :
    Computational.ConcreteWitness
      (multiHComRuntimeSource n control) (multiHComRuntimeTarget n control)
      (multiHComWordProtocol n cap) (fMultiHComWord n cap).toProtocol A
      (compSim (multiHComSimWord n cap) A) (fun _ b => b)
      (fun κ _ => ((n * cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) where
  eligible := ⟨isPPT_compSim_multiHComSimWord n hcap hA.2, trivial⟩
  carry _ _ _ _ _ h := h
  bound κ _ C Z draw _ := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
    (advantage_multiHComWord_compSim_le cap A C Z κ z).trans (multiHComErr_le_global n cap C κ)

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes` and of an
explicit-`fbc` realization: `multiHComHybridWord` retains implicit non-equivocating authenticated
broadcast `MultiHComHybridWordState.pub` and unconditional synchronous abort
`MultiHComHybridWordState.setAbortAll` over pairwise `fHCom2Word (multiHComPairCap n cap)`;
restricts general adversaries to `SteadyAdversaryAdmissible`, `#5293`, and leaves
`multiHComTarget` uncapped without `ExecCap`, `#10521`; pull-based word-port model, not ITM UC
[Canetti2020]; `#1212` remains open): `RuntimeBudget`-indexed `Computational.ConcreteEmulates` step
targeting `(fMultiHComWord n cap).toProtocol` for `multiHComWordProtocol n cap` over any control
port `control`, for every constant `n ≥ 1` and any `cap` computable in polynomial time from unary
`κ` to binary `encNat` (no `PolynomiallyBounded cap` required), with identity budget map and
concrete statistical error `((n * cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)`. -/
theorem multiHCom_concreteEmulates (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates
      (multiHComRuntimeSource n control) (multiHComRuntimeTarget n control)
      (multiHComWordProtocol n cap) (fMultiHComWord n cap).toProtocol (fun _ b => b)
      (fun κ _ => ((n * cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) :=
  fun _ hA =>
    ⟨compSim (multiHComSimWord n cap) _, multiHCom_concreteWitness n hcap control hA⟩

/-! ### Asymptotic uniform strict-PPT witnesses and `Computational.EmulatesOn` -/

private theorem negligible_multiHCom_global_err (n : ℕ) {cap : ℕ → ℕ}
    (hcapPoly : PolynomiallyBounded cap) :
    Negligible (fun κ => ((n * cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) := by
  have hpb : PolynomiallyBounded (fun κ => n * cap κ) := (PolynomiallyBounded.const n).mul hcapPoly
  simpa only [pow_succ, inv_pow, ← mul_assoc] using
    Crypto.Negligible.mul_const hpb.negligible_mul_inv_two_pow (2 : ℝ≥0)⁻¹

/-- Intermediate step of `#1212` (falls short of an explicit-`fbc` realization and of a capped
target: `multiHComHybridWord` retains implicit non-equivocating authenticated broadcast
`MultiHComHybridWordState.pub` and unconditional synchronous abort
`MultiHComHybridWordState.setAbortAll` over pairwise `fHCom2Word (multiHComPairCap n cap)`;
`multiHComTarget` is uncapped without `ExecCap`, `#10521`; pull-based word-port model, not ITM UC
[Canetti2020]; `#1212` remains open): designated uniform strict-PPT `Computational.Witness` pairing
`dummyAdversary` directly with `multiHComSimWord n cap` over `multiHComRealNetPort n` for
`multiHComWordProtocol n cap` targeting `(fMultiHComWord n cap).toProtocol`, for every constant
`n ≥ 1`, strict-PPT environment `Z`, uniform strict-PPT sampler `draw`, and static corruption set
`C : Finset (Fin n)`, whenever `cap` is polynomial-time computable (`encUnary → encNat`) and
polynomially bounded. No `SteadyAdversaryAdmissible` premise is required. -/
theorem multiHComDummyWitness (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap) :
    Computational.Witness (multiHComPartyPort n) (multiHComRealNetPort n)
      (multiHComSource n (multiHComRealNetPort n))
      (multiHComTarget n (MultiHComRealQ n) (MultiHComRealR n))
      (multiHComWordProtocol n cap) (fMultiHComWord n cap).toProtocol
      (dummyAdversary n (MultiHComRealQ n) (MultiHComRealR n)) (multiHComSimWord n cap) where
  eligible := ⟨multiHComSimWord_isPPT n hcap, trivial⟩
  carry _ _ h := ⟨h.1, trivial⟩
  close C Z _ draw _ := negligible_of_le (negligible_multiHCom_global_err n hcapPoly) fun κ =>
    Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
      (advantage_multiHComWord_dummy_le cap C Z κ z).trans (multiHComErr_le_global n cap C κ)

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes` and of an
explicit-`fbc` realization: `multiHComHybridWord` retains implicit non-equivocating authenticated
broadcast `MultiHComHybridWordState.pub` and unconditional synchronous abort
`MultiHComHybridWordState.setAbortAll` over pairwise `fHCom2Word (multiHComPairCap n cap)`;
restricts general adversaries to `SteadyAdversaryAdmissible`, `#5293`, and leaves
`multiHComTarget` uncapped without `ExecCap`, `#10521`; pull-based word-port model, not ITM UC
[Canetti2020]; `#1212` remains open): designated uniform strict-PPT `Computational.Witness` pairing
any `multiHComSource`-eligible adversary `A` with `compSim (multiHComSimWord n cap) A` for
`multiHComWordProtocol n cap` targeting `(fMultiHComWord n cap).toProtocol` over any control port
`control`, for every constant `n ≥ 1`, derived from `multiHCom_concreteWitness` via
`Computational.ConcreteWitness.toWitness_runtime`. -/
theorem multiHComWitness (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComCompNetQ n) MultiHComCompNetR Q R}
    (hA : (multiHComSource n control).Eligible control A) :
    Computational.Witness (multiHComPartyPort n) control
      (multiHComSource n control) (multiHComTarget n Q R)
      (multiHComWordProtocol n cap) (fMultiHComWord n cap).toProtocol
      A (compSim (multiHComSimWord n cap) A) :=
  (multiHCom_concreteWitness n hcap control hA).toWitness_runtime (.const 0) fun _ _ =>
    negligible_multiHCom_global_err n hcapPoly

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes` and of an
explicit-`fbc` realization: `multiHComHybridWord` retains implicit non-equivocating authenticated
broadcast `MultiHComHybridWordState.pub` and unconditional synchronous abort
`MultiHComHybridWordState.setAbortAll` over pairwise `fHCom2Word (multiHComPairCap n cap)`;
restricts general adversaries to `SteadyAdversaryAdmissible`, `#5293`, and leaves
`multiHComTarget` uncapped without `ExecCap`, `#10521`; pull-based word-port model, not ITM UC
[Canetti2020]; `#1212` remains open): uniform strict-PPT computational UC emulation step
(`Computational.EmulatesOn`) targeting `(fMultiHComWord n cap).toProtocol` for
`multiHComWordProtocol n cap` over `multiHComSource n control` and `multiHComTarget n Q R` across
all static corruption sets `C : Finset (Fin n)`, for every constant `n ≥ 1`, whenever `cap` is
polynomial-time computable (`encUnary → encNat`) and polynomially bounded, with zero computational
hardness assumptions. Both endpoints are separately certified uniform strict PPT under `hcap`
(`multiHComWordProtocol_isPPT`, `fMultiHComWord_isPPT`). Derived from `multiHCom_concreteEmulates`
via `Computational.ConcreteEmulates.toEmulatesOn_runtime`; `multiHComDummyWitness` covers
`dummyAdversary` directly via `multiHComSimWord n cap` without `SteadyAdversaryAdmissible`. -/
theorem multiHCom_emulatesOn_fMultiHComWord_admissible (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (multiHComPartyPort n) control
      (multiHComSource n control) (multiHComTarget n Q R)
      (multiHComWordProtocol n cap) (fMultiHComWord n cap).toProtocol :=
  (multiHCom_concreteEmulates n hcap control).toEmulatesOn_runtime (.const 0) fun _ _ =>
    negligible_multiHCom_global_err n hcapPoly

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes` and of an
explicit-`fbc` realization, with the same `MultiHComHybridWordState.pub`,
`MultiHComHybridWordState.setAbortAll`, `SteadyAdversaryAdmissible`, and uncapped-target
restrictions as `multiHCom_emulatesOn_fMultiHComWord_admissible`, `#5293`, `#10521`; pull-based
word-port model, not ITM UC [Canetti2020]; `#1212` remains open): transfers `multiHComWitness` from
`(fMultiHComWord n cap).toProtocol` to the abstract ideal functionality
`(fMultiHCom n cap).toProtocol` via exact execution equivalence `eval_exec_fMultiHComWord_eq`. -/
theorem multiHCom_emulatesOn_admissible (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (multiHComPartyPort n) control
      (multiHComSource n control) (multiHComTarget n Q R)
      (multiHComWordProtocol n cap) (fMultiHCom n cap).toProtocol :=
  fun A hA =>
    let w := multiHComWitness n hcap hcapPoly control hA
    ⟨compSim (multiHComSimWord n cap) A, w.eligible, w.carry, fun C Z hZ =>
      Game.Indistinguishable.trans (w.close C Z hZ)
        (Computational.Close.of_eval_eq fun κ z =>
          eval_exec_fMultiHComWord_eq n cap _ C Z κ z)⟩

end Cslib.Crypto.Protocols.UC

end
