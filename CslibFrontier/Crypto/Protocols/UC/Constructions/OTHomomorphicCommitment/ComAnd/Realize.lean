/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.Protocol.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.WordState.Core
public import CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment.AndWordState
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
public import CslibFrontier.Crypto.Protocols.UC.RuntimeConcrete
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.Security
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.WordState
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.WordState.Equiv

/-!
# Computational Strict-PPT UC Emulation for the Committed-AND Protocol

Pairs the concrete unconditional statistical advantage bound `advantage_comAnd_le`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/OTHomomorphicCommitment/ComAnd/Security.lean`)
with the word-state simulator `comAndSimWord`, its exact execution equivalence
`eval_exec_comAndSimWord_eq`, and its uniform strict-PPT certificates `comAndSimWord_isPPT` and
`isPPT_compSim_comAndSimWord`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/OTHomomorphicCommitment/ComAnd/WordState.lean`)
to prove concrete `RuntimeBudget`-indexed
(`Computational.ConcreteEmulates`) and asymptotic (`Computational.EmulatesOn`) computational UC
emulation of `fHComAnd cap` (and its `IsPPT`-certified word-state counterpart `fHComAndWord cap`)
by `comAndProtocol cap` in the `fHCom2 (extCap cap)` hybrid model across all four static corruption
sets `C ∈ {∅, {0}, {1}, {0, 1}}` (#1212, #5293, #8377, #11047).

## Model boundary

Every result holds in this library's two-party, static-corruption, pull-based, uniform strict-PPT
word-port UC model (`CslibFrontier/Crypto/Protocols/UC/Computational.lean`,
`CslibFrontier/Crypto/Protocols/UC/PPT.lean`, and `RuntimeConcrete.lean`), with zero computational
hardness assumptions and ideal `fHCom2 (extCap cap)` as the hybrid functionality (no equivalence to
interactive Turing machine UC [Canetti2020] is claimed):

* `comAndSource control` uses `comAndRealNetPort`, imposes `SteadyAdversaryAdmissible` on general
  adversaries `A` (excluding stateful adversaries whose additive growth depends on
  `PPTParam.replyBound` or whose per-activation request cost depends on untruncated replies;
  lifting this restriction is tracked in #5293), and imposes no extra restriction (`tester := True`)
  on strict-PPT environments `Z`.
* `comAndTarget` is uncapped `Computational.Profile.all comAndIdealNetPort` without an `ExecCap`
  bound (#10521).
* Against `dummyAdversary` at `comAndRealNetPort`, `comAndSource_eligible_dummy` and
  `comAndDummyWitness` cover every strict-PPT environment `Z` and uniform strict-PPT
  auxiliary-input sampler across all four static corruption sets directly via `comAndSimWord cap`,
  without `SteadyAdversaryAdmissible` or cryptographic hardness assumptions.
* `advantage_comAndWord_compSim_le` holds for every `cap : ℕ → ℕ` (no complexity or growth
  hypothesis on `cap`) with statistical error `(cap κ : ℝ≥0) * 2⁻¹ ^ κ`; `comAnd_concreteWitness`
  and `comAnd_concreteEmulates` require only `ComputableInPolyTime cap encUnary encNat` (no
  `PolynomiallyBounded cap`). The asymptotic theorems (`comAndDummyWitness`, `comAndWitness`,
  `comAnd_emulatesOn_admissible`, `comAnd_emulatesOn_fHComAndWord_admissible`) additionally require
  `PolynomiallyBounded cap` so that `(cap κ : ℝ≥0) * 2⁻¹ ^ κ` is negligible.
* This module does not certify `Protocol.IsPPT` for `comAndProtocol cap` itself (whose state
  `ComAndHybridState × HCom2State` stores uncountable `ℕ`-indexed functions; a separate word-state
  `comAndHybrid` counterpart and `Computational.Realizes` packaging remain subsequent work under
  #1212). `fHComAndWord_isPPT`
  (`CslibFrontier/Crypto/Protocols/UC/Functionality/HomomorphicCommitment/AndWordState.lean`)
  certifies the ideal endpoint of `comAnd_emulatesOn_fHComAndWord_admissible`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.comAndSource`, `Cslib.Crypto.Protocols.UC.comAndTarget`:
  real- and ideal-world `Computational.Profile`s for `comAndProtocol cap` and
  `(fHComAnd cap).toProtocol`.
* `Cslib.Crypto.Protocols.UC.comAndRuntimeSource`,
  `Cslib.Crypto.Protocols.UC.comAndRuntimeTarget`: `RuntimeBudget`-indexed concrete profiles
  lifting `comAndSource` and `comAndTarget`.

## Main results

* `Cslib.Crypto.Protocols.UC.comAndSource_eligible_dummy`: `dummyAdversary` is eligible under
  `comAndSource comAndRealNetPort`.
* `Cslib.Crypto.Protocols.UC.advantage_comAndWord_compSim_le`: concrete pointwise distinguishing
  advantage bound `≤ (cap κ : ℝ≥0) * 2⁻¹ ^ κ` for any adversary `A` and
  `compSim (comAndSimWord cap) A`.
* `Cslib.Crypto.Protocols.UC.comAnd_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.comAnd_concreteEmulates`: `RuntimeBudget`-indexed
  `Computational.ConcreteWitness` and `Computational.ConcreteEmulates` with identity budget map
  and error `(cap κ : ℝ≥0) * 2⁻¹ ^ κ`.
* `Cslib.Crypto.Protocols.UC.comAndDummyWitness`: designated `Computational.Witness` pairing
  `dummyAdversary` directly with `comAndSimWord cap`.
* `Cslib.Crypto.Protocols.UC.comAndWitness`: designated `Computational.Witness` pairing any
  `comAndSource`-eligible adversary `A` with `compSim (comAndSimWord cap) A`.
* `Cslib.Crypto.Protocols.UC.comAnd_emulatesOn_admissible`: uniform strict-PPT
  `Computational.EmulatesOn` realizing `(fHComAnd cap).toProtocol` from `comAndProtocol cap` over
  `comAndSource control` and uncapped `comAndTarget Q R`.
* `Cslib.Crypto.Protocols.UC.comAnd_emulatesOn_fHComAndWord_admissible`: transfer of
  `comAnd_emulatesOn_admissible` to the `IsPPT`-certified word-state functionality
  `(fHComAndWord cap).toProtocol`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC realization in the
  hybrid model; adapted here to this library's static-corruption pull-based word-port framework.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2:
  UC commitment interface extended by `fHComAnd`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Source, target, and runtime-indexed concrete profiles -/

/-- Library construction (no cited definition): real-world computational UC profile for
`comAndProtocol cap` over control port `control` (#1212, #5293, #8377). Uses `comAndRealNetPort`,
requires `SteadyAdversaryAdmissible` on adversaries `A`, and imposes no extra tester predicate
beyond strict PPT of `Z`. -/
@[expose] def comAndSource {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 HComAndInput HComAndOutput ComAndFullNetQ ComAndFullNetR Q R where
  network := comAndRealNetPort
  adversary A := SteadyAdversaryAdmissible comAndRealNetPort control A
  tester _ _ _ := True

/-- Library construction (no cited definition): ideal-world computational UC profile for
`(fHComAnd cap).toProtocol` and `(fHComAndWord cap).toProtocol` at `comAndIdealNetPort`, imposing
no extra predicates beyond strict PPT (#1212, #5293, #8377). -/
@[expose] def comAndTarget (Q R : Type) :
    Computational.Profile 2 HComAndInput HComAndOutput
      HComAndBackdoor (Option HComAndOutput) Q R :=
  Computational.Profile.all comAndIdealNetPort

/-- Concrete `RuntimeBudget`-indexed real-world profile for `comAndProtocol cap` over control port
`control` (#11047, #1212). -/
@[expose] def comAndRuntimeSource {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile 2 HComAndInput HComAndOutput ComAndFullNetQ ComAndFullNetR
      Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime hcomAndPartyPort control (comAndSource control)
    (fun _ => 0)

/-- Concrete `RuntimeBudget`-indexed ideal-world profile for `(fHComAnd cap).toProtocol` over
control port `control` (#11047, #1212). -/
@[expose] def comAndRuntimeTarget {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile 2 HComAndInput HComAndOutput
      HComAndBackdoor (Option HComAndOutput) Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime hcomAndPartyPort control (comAndTarget Q R) (fun _ => 0)

/-- `dummyAdversary` satisfies `comAndSource` eligibility over `comAndRealNetPort`. -/
theorem comAndSource_eligible_dummy :
    (comAndSource comAndRealNetPort).Eligible comAndRealNetPort
      (dummyAdversary 2 (RoutedNetQ 2 HComAndInput ComAndFullNetQ)
        (RoutedNetR HComAndOutput ComAndFullNetR)) :=
  ⟨Adversary.isPPT_dummyAdversary 2 comAndRealNetPort,
    steadyAdversaryAdmissible_dummy 2 comAndRealNetPort⟩

/-! ### Concrete statistical and `RuntimeBudget`-indexed bounds -/

/-- Concrete pointwise distinguishing advantage between `comAndProtocol cap` with any adversary `A`
and `(fHComAnd cap).toProtocol` with `compSim (comAndSimWord cap) A` (#1212, #11047): at most
`(cap κ : ℝ≥0) * 2⁻¹ ^ κ` for every capacity schedule `cap`, static corruption set `C ⊆ Fin 2`,
environment `Z`, security parameter `κ`, and auxiliary input `z` (zero hardness assumptions). -/
theorem advantage_comAndWord_compSim_le (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary 2 HComAndInput HComAndOutput ComAndFullNetQ ComAndFullNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 HComAndInput HComAndOutput Q R)
    (κ : ℕ) (z : List Bool) :
    advantage (comAndProtocol cap) (fHComAnd cap).toProtocol A
      (compSim (comAndSimWord cap) A) C Z κ z ≤ (cap κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ := by
  dsimp only [advantage]
  rw [exec_eq_exec_dummy (comAndProtocol cap) A, exec_compSim, eval_exec_comAndSimWord_eq]
  exact advantage_comAnd_le cap C (absorbAdversary C A Z) κ z

/-- Intermediate step toward `#1212` (restricts general adversaries to `SteadyAdversaryAdmissible`,
`#5293`, and leaves `comAndTarget` uncapped, `#10521`): `RuntimeBudget`-indexed
`Computational.ConcreteWitness` pairing any `comAndSource`-eligible adversary `A` with
`compSim (comAndSimWord cap) A` for any `cap` computable in polynomial time from unary `κ` to
binary `encNat`, with identity budget map and concrete statistical error
`(cap κ : ℝ≥0) * 2⁻¹ ^ κ` across all four static corruption sets `C ⊆ Fin 2`. -/
theorem comAnd_concreteWitness {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComAndInput HComAndOutput ComAndFullNetQ ComAndFullNetR Q R}
    (hA : (comAndSource control).Eligible control A) :
    Computational.ConcreteWitness (comAndRuntimeSource control) (comAndRuntimeTarget control)
      (comAndProtocol cap) (fHComAnd cap).toProtocol A (compSim (comAndSimWord cap) A)
      (fun _ b => b) (fun κ _ => (cap κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) where
  eligible := ⟨isPPT_compSim_comAndSimWord hcap hA.2, trivial⟩
  carry _ _ _ _ _ h := h
  bound κ _ C Z draw _ := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
    advantage_comAndWord_compSim_le cap A C Z κ z

/-- Intermediate step toward `#1212` (restricts general adversaries to `SteadyAdversaryAdmissible`,
`#5293`, and leaves `comAndTarget` uncapped, `#10521`): `RuntimeBudget`-indexed
`Computational.ConcreteEmulates` of `(fHComAnd cap).toProtocol` by `comAndProtocol cap` over any
control port `control`, for any `cap` computable in polynomial time from unary `κ` to binary
`encNat`, with identity budget map and error `(cap κ : ℝ≥0) * 2⁻¹ ^ κ`. -/
theorem comAnd_concreteEmulates {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates (comAndRuntimeSource control) (comAndRuntimeTarget control)
      (comAndProtocol cap) (fHComAnd cap).toProtocol
      (fun _ b => b) (fun κ _ => (cap κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) :=
  fun _ hA => ⟨compSim (comAndSimWord cap) _, comAnd_concreteWitness hcap control hA⟩

/-! ### Asymptotic uniform strict-PPT witnesses and `Computational.EmulatesOn` -/

private theorem negligible_cap_mul_inv_two_pow {cap : ℕ → ℕ} (hcapPoly : PolynomiallyBounded cap) :
    Negligible (fun κ => (cap κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) := by
  simpa only [inv_pow] using hcapPoly.negligible_mul_inv_two_pow

/-- Intermediate step toward `#1212` (pull-based word-port model over ideal `fHCom2 (extCap cap)`
with uncapped target `#10521`, not ITM UC [Canetti2020]): designated uniform strict-PPT
`Computational.Witness` pairing `dummyAdversary` directly with `comAndSimWord cap` over
`comAndRealNetPort`, for every strict-PPT environment `Z` and uniform strict-PPT sampler `draw`
across all four static corruption sets `∅, {0}, {1}, {0, 1}`, whenever `cap` is polytime
computable (`encUnary → encNat`) and polynomially bounded (no `SteadyAdversaryAdmissible` needed
for `dummyAdversary`). -/
theorem comAndDummyWitness {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (hcapPoly : PolynomiallyBounded cap) :
    Computational.Witness hcomAndPartyPort comAndRealNetPort
      (comAndSource comAndRealNetPort)
      (comAndTarget (RoutedNetQ 2 HComAndInput ComAndFullNetQ)
        (RoutedNetR HComAndOutput ComAndFullNetR))
      (comAndProtocol cap) (fHComAnd cap).toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 HComAndInput ComAndFullNetQ)
        (RoutedNetR HComAndOutput ComAndFullNetR))
      (comAndSimWord cap) where
  eligible := ⟨comAndSimWord_isPPT hcap, trivial⟩
  carry _ _ h := ⟨h.1, trivial⟩
  close C Z _ draw _ := negligible_of_le (negligible_cap_mul_inv_two_pow hcapPoly) fun κ =>
    Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ => by
      rw [eval_exec_comAndSimWord_eq]
      exact advantage_comAnd_le cap C Z κ z

/-- Intermediate step toward `#1212` (restricts general adversaries to `SteadyAdversaryAdmissible`,
`#5293`, and leaves `comAndTarget` uncapped, `#10521`; pull-based word-port model over ideal
`fHCom2 (extCap cap)`, not ITM UC [Canetti2020]): designated uniform strict-PPT
`Computational.Witness` pairing any `comAndSource`-eligible adversary `A` with
`compSim (comAndSimWord cap) A` over any control port `control`, derived from
`comAnd_concreteWitness` via `Computational.ConcreteWitness.toWitness_runtime`. -/
theorem comAndWitness {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (hcapPoly : PolynomiallyBounded cap) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComAndInput HComAndOutput ComAndFullNetQ ComAndFullNetR Q R}
    (hA : (comAndSource control).Eligible control A) :
    Computational.Witness hcomAndPartyPort control (comAndSource control) (comAndTarget Q R)
      (comAndProtocol cap) (fHComAnd cap).toProtocol A (compSim (comAndSimWord cap) A) :=
  (comAnd_concreteWitness hcap control hA).toWitness_runtime (.const 0) fun _ _ =>
    negligible_cap_mul_inv_two_pow hcapPoly

/-- Intermediate step toward `#1212` (restricts general adversaries to `SteadyAdversaryAdmissible`,
`#5293`, leaves `comAndTarget` uncapped without `ExecCap`, `#10521`, and does not certify
`comAndProtocol.IsPPT`; pull-based word-port model over ideal `fHCom2 (extCap cap)`, not ITM UC
[Canetti2020]): uniform strict-PPT computational UC emulation (`Computational.EmulatesOn`) of
`(fHComAnd cap).toProtocol` by `comAndProtocol cap` over `comAndSource control` and
`comAndTarget Q R` across all four static corruption sets `∅, {0}, {1}, {0, 1}`, whenever `cap` is
polytime computable (`encUnary → encNat`) and polynomially bounded, with zero computational
hardness assumptions. Derived from `comAnd_concreteEmulates` via
`Computational.ConcreteEmulates.toEmulatesOn_runtime`; `comAndDummyWitness` covers
`dummyAdversary` directly via `comAndSimWord cap` without `SteadyAdversaryAdmissible`. -/
theorem comAnd_emulatesOn_admissible {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn hcomAndPartyPort control (comAndSource control) (comAndTarget Q R)
      (comAndProtocol cap) (fHComAnd cap).toProtocol :=
  (comAnd_concreteEmulates hcap control).toEmulatesOn_runtime (.const 0) fun _ _ =>
    negligible_cap_mul_inv_two_pow hcapPoly

/-- Intermediate step toward `#1212` (same model boundary and `SteadyAdversaryAdmissible` /
uncapped-target restrictions as `comAnd_emulatesOn_admissible`, `#5293`, `#10521`): transfers
`comAnd_emulatesOn_admissible` to the `IsPPT`-certified word-state ideal functionality
`(fHComAndWord cap).toProtocol` (`fHComAndWord_isPPT`) via exact execution equivalence
`eval_exec_fHComAndWord_eq`. -/
theorem comAnd_emulatesOn_fHComAndWord_admissible {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn hcomAndPartyPort control (comAndSource control) (comAndTarget Q R)
      (comAndProtocol cap) (fHComAndWord cap).toProtocol :=
  fun A hA =>
    let w := comAndWitness hcap hcapPoly control hA
    ⟨compSim (comAndSimWord cap) A, w.eligible, w.carry, fun C Z hZ =>
      Game.Indistinguishable.trans (w.close C Z hZ)
        (Computational.Close.of_eval_eq fun κ z =>
          (eval_exec_fHComAndWord_eq cap _ C Z κ z).symm)⟩

end Cslib.Crypto.Protocols.UC

end
