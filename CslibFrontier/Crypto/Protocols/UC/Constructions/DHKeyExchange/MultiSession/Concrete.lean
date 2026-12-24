/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.WithKey.ControlConcrete
public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession
public import CslibFrontier.Crypto.Protocols.UC.RuntimeConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Multi-Session Security, Finite-Control DDH Reduction, and Separations for UC DHKE

This module extends
`CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession` with concrete
`FullRuntimeBudget` and `RuntimeBudget` UC profiles, unconditional `0`-error corrupted-session
(`C.Nonempty`) security over admissible adversaries, uniform finite-control all-honest (`C = ∅`)
DDH reductions (`WithinDDHControl`), and concrete `7`-query `ucWithinCalls` and `FullRuntimeBudget`
impossibility separations (#11047, #8377, #6043, #5293, #5285).

## Model and scope

* **Original concrete infrastructure (no new cited theorem endpoint):** All definitions and
  theorems here operate in `cslib-frontier`'s static-corruption (`C : Finset (Fin 2)`),
  pull-based, two-party word-port UC model without claiming ITM UC equivalence ([Canetti2020]).
* **Relationship to `MultiSession.lean`:** Certified uniform strict-PPT asymptotic realization
  (`dhMultiDummyWitness_of_ddh`, `dhMultiWitness_of_ddh`, `dhMulti_emulatesOn_admissible_of_ddh`)
  and the uniform lowered DDH distinguisher (`dhMultiLoweredAbsorbedProg`,
  `dhMultiLoweredDDHDistinguisher`) live in
  `CslibFrontier/Crypto/Protocols/UC/Constructions/DHKeyExchange/MultiSession.lean`.
* **Runtime-aware concrete UC profiles and inherited restrictions:**
  1. `dhMultiConcreteSource` wraps `dhMultiSource` in adversary-budgeted
     `ConcreteProfile.ofFullRuntime` (`FullRuntimeBudget`, enforcing `WithinAdvControlTime` on `A`
     alongside `WithinRuntime` on `(Z, draw)`), raises the reply-cap floor to
     `max (minCap κ) (dhMultiDummyReplyCap (descBits κ) (elemBits κ))`, and requires
     `DhMultiNetReplyBounded ... (descBits κ) (elemBits κ) b.replyCap A κ` when `C = ∅`, so
     `b.replyCap` dominates both honest `C = ∅` wire replies and `A`'s reachable untruncated
     control-port replies (blocking oversized-reply trigger adversaries). Callers should supply
     `(descBits, elemBits)` bounding `(F.encDesc d).length` and `(F.encode d x).length` across
     `(gen κ).eval.support`. It inherits `DhMultiAdversaryAdmissible` (excluding stateful
     adversaries storing `d` or leaked peer shares across activations and stateless active
     corrupted-party adversaries that send group-dependent shares or replay leaked shares; #5293)
     and `AdversaryCap` from `dhMultiSource`.
  2. Unconditional `0`-error corrupted-session (`C.Nonempty`) `RuntimeBudget` security
     (`dhMulti_corrupt_dummy_concreteWitness`, `dhMulti_corrupt_concreteWitness`,
     `dhMulti_corrupt_concreteEmulates_admissible`) holds without DDH or reduction-mapping
     hypotheses. `dhMultiCorruptConcreteSource` restricts `tester` to `C.Nonempty` (dropping the
     unused `AdversaryCap` predicate since `eval_exec_dhMulti_eq_of_nonempty` is exact for all `A`
     and `Z`) and inherits `DhMultiAdversaryAdmissible` (same exclusions as above; #5293) because
     `isPPT_compSim_dhMultiSim` requires it. For `dummyAdversary` against active environments, use
     `dhMulti_corrupt_dummy_concreteWitness`.
  3. Uniform all-honest (`C = ∅`) finite-control DDH reduction
     (`exists_withinDDHControl_dhMulti_le`, `exists_withinDDHControl_dhMulti_dummy_le`) and
     asymptotic recovery (`dhMulti_emulatesOn_admissible_of_ddhControlWithin`,
     `dhMultiDummyWitness_of_ddhControlWithin`): build one uniform `dhMultiLoweredDDHDistinguisher`
     sampling `aux ← draw κ` internally via explicit `ProbOracleComp.lowerWith` adaptation (with no
     unlowered `(A κ ∅).IsBounded` premise and no post-`(κ, Z)` existential environment), and hoist
     a unary polytime query schedule `Q` and polynomially bounded `ControlProfile` `B` certifying
     `WithinDDHControl` (`ComputesInControlTimeOn`) ahead of `gen`, `εDDH`, and `κ`. Because
     `(Q, B)` are extracted from uniform strict-PPT certificates on `(A, Z, draw)` rather than a
     closed-form `FullRuntimeBudget → ControlProfile` oracle-machine compiler (open under #5285),
     these are existential uniform finite-control steps rather than single-`κ` closed-form
     budget-to-profile transfers.
* **Multi-session `7`-query and `FullRuntimeBudget` separations:** `dhMultiKeyCheckEnv` makes `7`
  calls on one session `sid₀`, achieving success probability `1` against `dhMultiReal` and at most
  `E[1 / F.order d]` against `fkeGroupMulti` for every simulator `S`, refuting statistical
  `ucWithinCalls` unconditionally (`not_dhMulti_indistinguishableWithin_ucWithinCalls`) and,
  whenever a valid DDH checker is `ComputableInPolyTime`, refuting `ConcreteWitness` /
  `ConcreteEmulates` on `dhMultiConcreteSource` along a `FullRuntimeBudget.IsPolynomial` schedule
  (`isPPT_dhMultiKeyCheckEnv`, `not_dhMulti_concreteWitness_of_check`,
  `not_dhMulti_concreteEmulates_of_check`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.dhMultiDummyReplyCap`: wire reply bit-length cap
  `max (descBits + 3) (elemBits + 4)` on `keGroupMultiPartyPort` and `dhMultiRealNetPort` at
  `C = ∅`.
* `Cslib.Crypto.Protocols.UC.DhMultiNetReplyBounded`: wire reply-length certificate for a
  general real-world adversary `A` interacting with a reply-capped network oracle.
* `Cslib.Crypto.Protocols.UC.dhMultiConcreteSource`: `FullRuntimeBudget` real-world concrete UC
  profile over `dhMultiSource` (inheriting `DhMultiAdversaryAdmissible` and `AdversaryCap`,
  enforcing `WithinFullRuntime`, flooring `b.replyCap` at `dhMultiDummyReplyCap`, and requiring
  `DhMultiNetReplyBounded ... b.replyCap` at `C = ∅`).
* `Cslib.Crypto.Protocols.UC.dhMultiCorruptConcreteSource`: `RuntimeBudget` corrupted-session
  (`C.Nonempty`) concrete UC profile inheriting `DhMultiAdversaryAdmissible` without unused
  `AdversaryCap`.
* `Cslib.Crypto.Protocols.UC.dhMultiConcreteTarget`: `ConcreteProfile.ofRuntime` ideal-world
  endpoint around `dhMultiTarget`.
* `Cslib.Crypto.Protocols.UC.dhMultiKeyCheckEnv`: explicit `7`-call multi-session separating
  environment probing a fixed session `sid₀`.
* `Cslib.Crypto.Protocols.UC.encDhTripleInput`: binary framing encoding for `(d, u, v, k)`
  quadruples passed to key-check predicates.

## Main results

* `Cslib.Crypto.Protocols.UC.DhMultiNetReplyBounded.mono`,
  `Cslib.Crypto.Protocols.UC.dhMultiNetReplyBounded_dummy`,
  `Cslib.Crypto.Protocols.UC.dhMultiNetReplyBounded_of_forall_reply_le`: wire reply-length
  certificates for `dummyAdversary`, globally bounded control ports, and cap monotonicity.
* `Cslib.Crypto.Protocols.UC.dhMultiConcreteSource_admits_polyFullRuntimeSchedule`: uniform
  `FullRuntimeBudget.IsPolynomial` schedule admission into `dhMultiConcreteSource` for strict-PPT
  `(A, Z, draw)` with `AdversaryCap` and polynomial `DhMultiNetReplyBounded` cap.
* `Cslib.Crypto.Protocols.UC.dhMulti_corrupt_dummy_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.dhMulti_corrupt_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.dhMulti_corrupt_concreteEmulates_admissible`: unconditional `0`-error
  corrupted `RuntimeBudget` security (for `dummyAdversary` and `DhMultiAdversaryAdmissible`
  adversaries).
* `Cslib.Crypto.Protocols.UC.exists_withinDDHControl_dhMulti_le`,
  `Cslib.Crypto.Protocols.UC.exists_withinDDHControl_dhMulti_dummy_le`: uniform lowered all-honest
  (`C = ∅`) finite-control `WithinDDHControl` DDH reduction steps for general strict-PPT
  adversaries with `AdversaryCap` and for `dummyAdversary`.
* `Cslib.Crypto.Protocols.UC.dhMulti_emulatesOn_admissible_of_ddhControlWithin`,
  `Cslib.Crypto.Protocols.UC.dhMultiDummyWitness_of_ddhControlWithin`: full asymptotic
  `EmulatesOn` and dummy-adversary `Witness` recovery directly from concrete `WithinDDHControl`
  DDH bounds.
* `Cslib.Crypto.Protocols.UC.dhMultiKeyCheckEnv_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.dhMultiKeyCheckEnv_withinCalls`,
  `Cslib.Crypto.Protocols.UC.succProbability_ucDummyGame_dhMultiReal_keyCheck_eq_one`,
  `Cslib.Crypto.Protocols.UC.succProbability_ucGame_fkeGroupMulti_keyCheck_le`,
  `Cslib.Crypto.Protocols.UC.not_dhMulti_indistinguishableWithin_ucWithinCalls`,
  `Cslib.Crypto.Protocols.UC.isPPT_dhMultiKeyCheckEnv`,
  `Cslib.Crypto.Protocols.UC.not_dhMulti_concreteWitness_of_check`,
  `Cslib.Crypto.Protocols.UC.not_dhMulti_concreteEmulates_of_check`: multi-session `7`-query and
  `FullRuntimeBudget` separations against every simulator `S`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC and multi-session context.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Sections 10.5 and 10.11: concrete DDH and Multi-DDH context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

attribute [local uc_norm]
  ProbOracleComp.runWith_bind ProbOracleComp.runWith_query ProbOracleComp.runWith_pure
  closeEval_runFrom_liftNet Machine.runFrom_comp Machine.runFrom_liftRight_liftRightProgram

/-! ### 1. Runtime-Aware Concrete UC Security (`FullRuntimeBudget` and `RuntimeBudget`) -/

/-- Wire reply bit-length cap `max (descBits + 3) (elemBits + 4)` sufficient for every honest
(`C = ∅`) reply on both `keGroupMultiPartyPort` and `dhMultiRealNetPort` when every generated
group description has `(F.encDesc d).length ≤ descBits` and every encoded element has
`(F.encode d x).length ≤ elemBits`. -/
@[expose] def dhMultiDummyReplyCap (descBits elemBits : ℕ) : ℕ :=
  max (descBits + 3) (elemBits + 4)

/-- Wire reply-length certificate for a general real-world adversary `A` at `C = ∅`: whenever
every reply returned by the underlying network oracle preserves an invariant `inv` and fits in
`dhMultiDummyReplyCap descBits elemBits`, every reply `A` emits on `control` fits in `advCap`. -/
@[expose] def DhMultiNetReplyBounded (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (descBits elemBits advCap : ℕ)
    (A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR) (κ : ℕ) : Prop :=
  ∀ q (sA : (A κ ∅).State) {σ : Type}
    (netOracle : DhMultiRealQ SID → StateT σ PMF (DhMultiRealR F)) (inv : σ → Prop),
    (∀ nq s, inv s → ∀ y ∈ (netOracle nq s).support,
      ((dhMultiRealNetPort F descDecoder sidDecoder).reply y.1).length ≤
        dhMultiDummyReplyCap descBits elemBits ∧ inv y.2) →
    ∀ sP, inv sP →
      ∀ r sA' sP', ((r, sA'), sP') ∈
          (ProbOracleComp.runWith netOracle (((A κ ∅).handle q).run sA) sP).support →
        (control.reply r).length ≤ advCap

/-- Enlarging the control reply cap preserves `DhMultiNetReplyBounded`. -/
theorem DhMultiNetReplyBounded.mono {F : DecodablePrimeOrderGroupFamily}
    {descDecoder : Decoder F.encDesc} {SID : Type} {encSID : SID ↪ List Bool}
    {sidDecoder : Decoder encSID} {AdvQ AdvR : Type} {control : WordPort AdvQ AdvR}
    {descBits elemBits advCap₁ advCap₂ : ℕ}
    {A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR} {κ : ℕ}
    (h : DhMultiNetReplyBounded F descDecoder sidDecoder control descBits elemBits advCap₁ A κ)
    (hle : advCap₁ ≤ advCap₂) :
    DhMultiNetReplyBounded F descDecoder sidDecoder control descBits elemBits advCap₂ A κ :=
  fun q sA {_} netOracle inv hnet sP hsP r sA' sP' hz =>
    (h q sA netOracle inv hnet sP hsP r sA' sP' hz).trans hle

/-- `dummyAdversary` trivially satisfies `DhMultiNetReplyBounded` with cap
`dhMultiDummyReplyCap descBits elemBits`. -/
theorem dhMultiNetReplyBounded_dummy (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (descBits elemBits κ : ℕ) :
    DhMultiNetReplyBounded F descDecoder sidDecoder (dhMultiRealNetPort F descDecoder sidDecoder)
      descBits elemBits (dhMultiDummyReplyCap descBits elemBits)
      (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)) κ := by
  intro q sA σ netOracle inv hnet sP hsP r sA' sP' hz
  dsimp only [dummyAdversary, Machine.id, StateT.run, StateT.lift, bind_pure_comp, Functor.map]
    at hz
  uc_norm at hz
  supp_cases hz with ⟨⟨r', sP''⟩, hy, h1, _⟩
  obtain ⟨rfl, -⟩ := Prod.mk.inj h1
  exact (hnet q sP hsP (r, sP'') hy).1

/-- Any control port whose encoded replies are globally bounded by `advCap` satisfies
`DhMultiNetReplyBounded` for every adversary `A`. -/
theorem dhMultiNetReplyBounded_of_forall_reply_le (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (descBits elemBits advCap : ℕ)
    (A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR) (κ : ℕ)
    (h : ∀ r : AdvR, (control.reply r).length ≤ advCap) :
    DhMultiNetReplyBounded F descDecoder sidDecoder control descBits elemBits advCap A κ :=
  fun _ _ _ _ _ _ _ _ r _ _ _ => h r

/-- `FullRuntimeBudget`-parameterized real-world concrete UC profile for `dhMultiReal`.

Wraps `dhMultiSource` in `Computational.ConcreteProfile.ofFullRuntime` (bounding `A` via
`WithinAdvControlTime` alongside `(Z, draw)` via `WithinRuntime`), raises the reply-cap floor to
`max (minCap κ) (dhMultiDummyReplyCap (descBits κ) (elemBits κ))`, and requires
`DhMultiNetReplyBounded F descDecoder sidDecoder control (descBits κ) (elemBits κ) b.replyCap A κ`
at `C = ∅` so `b.replyCap` dominates both honest wire replies and `A`'s reachable untruncated
control-port replies (blocking oversized-reply trigger adversaries). Callers should supply
`(descBits, elemBits)` bounding `(F.encDesc d).length` and `(F.encode d x).length` across
`(gen κ).eval.support`.

**Inherited restrictions (`dhMultiSource`, #5293):** requires `DhMultiAdversaryAdmissible`
(excluding stateful adversaries that retain `d` or leaked peer shares across activations and
stateless active corrupted-party adversaries that send group-dependent shares or replay leaked
shares) and `Computational.AdversaryCap`. For `dummyAdversary`, `dhMultiSource_eligible_dummy`,
`dhMultiSource_tests_dummy`, and `dhMultiNetReplyBounded_dummy` hold unconditionally. -/
@[expose] def dhMultiConcreteSource (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (descBits elemBits minCap : ℕ → ℕ) :
    Computational.ConcreteProfile 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR Computational.FullRuntimeBudget :=
  let base := Computational.ConcreteProfile.ofFullRuntime
    (keGroupMultiPartyPort F descDecoder sidDecoder) control
    (dhMultiSource F descDecoder sidDecoder control)
    (fun κ => max (minCap κ) (dhMultiDummyReplyCap (descBits κ) (elemBits κ)))
  { base with
    tester := fun κ b A C Z draw =>
      base.tester κ b A C Z draw ∧
        (C = ∅ → DhMultiNetReplyBounded F descDecoder sidDecoder control
          (descBits κ) (elemBits κ) b.replyCap A κ) }

private theorem polynomiallyBounded_dhMultiDummyReplyCap {descBits elemBits : ℕ → ℕ}
    (hdesc : PolynomiallyBounded descBits) (helem : PolynomiallyBounded elemBits) :
    PolynomiallyBounded fun κ => dhMultiDummyReplyCap (descBits κ) (elemBits κ) :=
  ((hdesc.add (.const 3)).add (helem.add (.const 4))).mono
    (Filter.Eventually.of_forall fun κ => by dsimp only [dhMultiDummyReplyCap]; omega)

/-- Uniform `FullRuntimeBudget.IsPolynomial` schedule admission into `dhMultiConcreteSource`:
every strict-PPT triple `(A, Z, draw)` satisfying `AdversaryCap` and (when `C = ∅`) a polynomially
bounded `DhMultiNetReplyBounded` cap admits a polynomial `FullRuntimeBudget` schedule whose
`replyCap` dominates `minCap`, `dhMultiDummyReplyCap`, and `advCap` and satisfies
`dhMultiConcreteSource.tester` at every `κ`. -/
theorem dhMultiConcreteSource_admits_polyFullRuntimeSchedule
    (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc)
    {SID : Type} {encSID : SID ↪ List Bool} (sidDecoder : Decoder encSID)
    {AdvQ AdvR : Type} {control : WordPort AdvQ AdvR}
    {descBits elemBits minCap advCap : ℕ → ℕ}
    (hdesc : PolynomiallyBounded descBits) (helem : PolynomiallyBounded elemBits)
    (hminCap : PolynomiallyBounded minCap) (hadvCap : PolynomiallyBounded advCap)
    {A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR}
    {C : Finset (Fin 2)}
    {Z : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) AdvQ AdvR}
    {draw : Computational.Sampler}
    (hA : A.IsPPT (dhMultiRealNetPort F descDecoder sidDecoder) control)
    (hZ : Z.IsPPT (keGroupMultiPartyPort F descDecoder sidDecoder) control)
    (hcapA : Computational.AdversaryCap (keGroupMultiPartyPort F descDecoder sidDecoder)
      (dhMultiRealNetPort F descDecoder sidDecoder) control A C Z)
    (hdraw : IsPPTOn encUnary encBits draw)
    (hAReply : C = ∅ → ∀ κ, DhMultiNetReplyBounded F descDecoder sidDecoder control
      (descBits κ) (elemBits κ) (advCap κ) A κ) :
    ∃ budget : ℕ → Computational.FullRuntimeBudget,
      Computational.FullRuntimeBudget.IsPolynomial budget ∧
      (∀ κ, max (max (minCap κ) (dhMultiDummyReplyCap (descBits κ) (elemBits κ))) (advCap κ) ≤
        (budget κ).replyCap) ∧
      ∀ κ, (dhMultiConcreteSource F descDecoder sidDecoder control descBits elemBits minCap).tester
        κ (budget κ) A C Z draw := by
  let floor : ℕ → ℕ := fun κ => max (minCap κ) (dhMultiDummyReplyCap (descBits κ) (elemBits κ))
  let cap : ℕ → ℕ := fun κ => max (floor κ) (advCap κ)
  have hdummyP := polynomiallyBounded_dhMultiDummyReplyCap hdesc helem
  have hfloorP : PolynomiallyBounded floor :=
    (hminCap.add hdummyP).mono (Filter.Eventually.of_forall fun κ => by dsimp only [floor]; omega)
  have hcapP : PolynomiallyBounded cap :=
    (hfloorP.add hadvCap).mono (Filter.Eventually.of_forall fun κ => by dsimp only [cap]; omega)
  obtain ⟨budget, hpoly, hcapLe, hrun⟩ :=
    Computational.exists_polyFullRuntimeSchedule hA hZ hdraw cap hcapP
  refine ⟨budget, hpoly, hcapLe, fun κ =>
    ⟨⟨hcapA, (le_max_left (floor κ) (advCap κ)).trans (hcapLe κ), hrun κ⟩, fun hC =>
      (hAReply hC κ).mono ((le_max_right (floor κ) (advCap κ)).trans (hcapLe κ))⟩⟩

/-- Corrupted-session (`C.Nonempty`) `RuntimeBudget` concrete UC profile for `dhMultiReal`.

Drops the unused `AdversaryCap` predicate from `tester` (since `eval_exec_dhMulti_eq_of_nonempty`
holds with exact `0` advantage for all `A` and `Z`), while inheriting `DhMultiAdversaryAdmissible`
from `dhMultiSource` (`SteadyAdversaryAdmissible`, excluding stateful adversaries that retain `d`
or leaked shares across activations and stateless active corrupted-party adversaries that send
group-dependent shares or replay leaked shares; #5293) because `isPPT_compSim_dhMultiSim` requires
it. For `dummyAdversary` against active environments, see
`dhMulti_corrupt_dummy_concreteWitness`. -/
@[expose] def dhMultiCorruptConcreteSource (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (minCap : ℕ → ℕ) :
    Computational.ConcreteProfile 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR Computational.RuntimeBudget where
  adversary := (dhMultiSource F descDecoder sidDecoder control).Eligible control
  tester κ b _ C Z draw :=
    C.Nonempty ∧ minCap κ ≤ b.replyCap ∧
      Computational.WithinRuntime (keGroupMultiPartyPort F descDecoder sidDecoder) control
        κ b Z draw

/-- `RuntimeBudget`-parameterized ideal-world concrete UC profile for `fkeGroupMulti`. -/
@[expose] def dhMultiConcreteTarget (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (minCap : ℕ → ℕ) :
    Computational.ConcreteProfile 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (KeMultiBackdoor SID) (KeGroupStatus F) AdvQ AdvR Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (keGroupMultiPartyPort F descDecoder sidDecoder) control
    (dhMultiTarget F descDecoder sidDecoder AdvQ AdvR) minCap

/-- Unconditional `0`-error corrupted (`C.Nonempty`) `ConcreteWitness` for `dummyAdversary` and
`dhMultiSim` over `RuntimeBudget` (no DDH or reduction-mapping assumptions; covers active
environments via `dummyAdversary`). -/
theorem dhMulti_corrupt_dummy_concreteWitness (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (gen : ℕ → ProbComp F.Desc) {minCap₁ minCap₂ : ℕ → ℕ}
    (hcap : ∀ κ, minCap₂ κ ≤ minCap₁ κ) :
    Computational.ConcreteWitness
      (dhMultiCorruptConcreteSource F descDecoder sidDecoder
        (dhMultiRealNetPort F descDecoder sidDecoder) minCap₁)
      (dhMultiConcreteTarget F descDecoder sidDecoder
        (dhMultiRealNetPort F descDecoder sidDecoder) minCap₂)
      (dhMultiReal F gen SID) (fkeGroupMulti F gen SID).toProtocol
      (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)) (dhMultiSim F SID)
      (fun _ b => b) (fun _ _ => 0) where
  eligible := ⟨isPPT_dhMultiSim F descDecoder sidDecoder, trivial⟩
  carry κ _ _ _ _ hT := ⟨trivial, (hcap κ).trans hT.2.1, hT.2.2⟩
  bound κ _ C Z draw hT := by
    have heq :
        Computational.sampled (exec (dhMultiReal F gen SID)
          (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)) C Z) draw κ =
        Computational.sampled (exec (fkeGroupMulti F gen SID).toProtocol (dhMultiSim F SID) C Z)
          draw κ := by
      unfold Computational.sampled
      congr 1
      funext aux
      simpa only [exec_compSim, absorbAdversary_dummy] using
        eval_exec_dhMulti_eq_of_nonempty F gen C hT.1
          (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)) Z κ aux
    rw [heq, Game.advantage_self]

/-- Unconditional `0`-error corrupted (`C.Nonempty`) `ConcreteWitness` for any
`DhMultiAdversaryAdmissible` adversary `A` and compiled simulator `compSim (dhMultiSim F SID) A`
over `RuntimeBudget` (no DDH or reduction-mapping assumptions). Requires
`DhMultiAdversaryAdmissible` (`SteadyAdversaryAdmissible`, excluding stateful adversaries and
active corrupted-party replay/share-sending adversaries; #5293). For `dummyAdversary` against
active environments, see `dhMulti_corrupt_dummy_concreteWitness`. -/
theorem dhMulti_corrupt_concreteWitness (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (gen : ℕ → ProbComp F.Desc) {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR) {minCap₁ minCap₂ : ℕ → ℕ} (hcap : ∀ κ, minCap₂ κ ≤ minCap₁ κ)
    (A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR)
    (hA : (dhMultiSource F descDecoder sidDecoder control).adversary A) :
    Computational.ConcreteWitness
      (dhMultiCorruptConcreteSource F descDecoder sidDecoder control minCap₁)
      (dhMultiConcreteTarget F descDecoder sidDecoder control minCap₂)
      (dhMultiReal F gen SID) (fkeGroupMulti F gen SID).toProtocol
      A (compSim (dhMultiSim F SID) A) (fun _ b => b) (fun _ _ => 0) where
  eligible := ⟨isPPT_compSim_dhMultiSim F descDecoder sidDecoder hA, trivial⟩
  carry κ _ _ _ _ hT := ⟨trivial, (hcap κ).trans hT.2.1, hT.2.2⟩
  bound κ _ C Z draw hT := by
    have heq :
        Computational.sampled (exec (dhMultiReal F gen SID) A C Z) draw κ =
        Computational.sampled
          (exec (fkeGroupMulti F gen SID).toProtocol (compSim (dhMultiSim F SID) A) C Z)
          draw κ := by
      unfold Computational.sampled
      congr 1
      funext aux
      exact eval_exec_dhMulti_eq_of_nonempty F gen C hT.1 A Z κ aux
    rw [heq, Game.advantage_self]

/-- Unconditional `0`-error corrupted (`C.Nonempty`) `ConcreteEmulates` over `RuntimeBudget` for
`DhMultiAdversaryAdmissible` adversaries (no DDH or reduction-mapping assumptions).

**Inherited restriction (`DhMultiAdversaryAdmissible`, #5293):** quantifies only over
`dhMultiCorruptConcreteSource.adversary` (`A.IsPPT` and `SteadyAdversaryAdmissible`), excluding
stateful adversaries storing `d` or leaked peer shares across activations and stateless active
corrupted-party adversaries that send group-dependent shares or replay leaked shares. Unused
`AdversaryCap` is omitted from `dhMultiCorruptConcreteSource.tester`. For `dummyAdversary` against
active environments, see `dhMulti_corrupt_dummy_concreteWitness`. -/
theorem dhMulti_corrupt_concreteEmulates_admissible (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (gen : ℕ → ProbComp F.Desc) {AdvQ AdvR : Type}
    (control : WordPort AdvQ AdvR) {minCap₁ minCap₂ : ℕ → ℕ} (hcap : ∀ κ, minCap₂ κ ≤ minCap₁ κ) :
    Computational.ConcreteEmulates
      (dhMultiCorruptConcreteSource F descDecoder sidDecoder control minCap₁)
      (dhMultiConcreteTarget F descDecoder sidDecoder control minCap₂)
      (dhMultiReal F gen SID) (fkeGroupMulti F gen SID).toProtocol
      (fun _ b => b) (fun _ _ => 0) :=
  fun A hA => ⟨compSim (dhMultiSim F SID) A,
    dhMulti_corrupt_concreteWitness F descDecoder sidDecoder gen control hcap A hA.2⟩

/-! #### All-honest (`C = ∅`) finite-control DDH reduction and recovery -/

private theorem dhMultiDummyReplyCap_bounds (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) {descBits elemBits cap : ℕ} (d : F.Desc)
    (hd : (F.encDesc d).length ≤ descBits)
    (hx : ∀ x : F.Carrier d, (F.encode d x).length ≤ elemBits)
    (hcap : dhMultiDummyReplyCap descBits elemBits ≤ cap) :
    ((keGroupMultiPartyPort F descDecoder sidDecoder).reply none).length ≤ cap ∧
    ((keGroupMultiPartyPort F descDecoder sidDecoder).reply (some (Sum.inl d))).length ≤ cap ∧
    (∀ x : F.Carrier d,
      ((keGroupMultiPartyPort F descDecoder sidDecoder).reply
        (some (Sum.inr (F.encode d x)))).length ≤ cap) ∧
    ((dhMultiRealNetPort F descDecoder sidDecoder).reply (Sum.inl none)).length ≤ cap ∧
    ((dhMultiRealNetPort F descDecoder sidDecoder).reply (Sum.inr (Sum.inl none))).length ≤ cap ∧
    ((dhMultiRealNetPort F descDecoder sidDecoder).reply
      (Sum.inr (Sum.inl (some d)))).length ≤ cap ∧
    ((dhMultiRealNetPort F descDecoder sidDecoder).reply
      (Sum.inr (Sum.inr (Sum.inl none)))).length ≤ cap ∧
    ((dhMultiRealNetPort F descDecoder sidDecoder).reply
      (Sum.inr (Sum.inr (Sum.inr none)))).length ≤ cap ∧
    (∀ x : F.Carrier d,
      ((dhMultiRealNetPort F descDecoder sidDecoder).reply
        (Sum.inr (Sum.inr (Sum.inr (some (F.encode d x)))))).length ≤ cap) := by
  dsimp only [dhMultiDummyReplyCap] at hcap
  refine ⟨?_, ?_, fun x => ?_, ?_, ?_, ?_, ?_, ?_, fun x => ?_⟩
  · enc_len [keGroupMultiPartyPort_reply, keGroupPartyPort_reply]
  · enc_len [keGroupMultiPartyPort_reply, keGroupPartyPort_reply]
  · have := hx x
    enc_len [keGroupMultiPartyPort_reply, keGroupPartyPort_reply]
  · enc_len [dhMultiRealNetPort, WordPort.sum, keGroupMultiPartyPort_reply, keGroupPartyPort_reply]
  all_goals try have := hx x
  all_goals enc_len [dhMultiRealNetPort, WordPort.sum, dhMultiRawNetPort_reply,
    duplexMultiNetPort_reply, duplexNetPort, duplexPartyPort_reply, duplexBackdoorPort_reply,
    duplexMultiPartyPort, duplexMultiBackdoorPort, WordPort.party, subSessionInputPort,
    subSessionBackdoorPort]

/-- **Uniform finite-control all-honest (`C = ∅`) DDH reduction step (general strict-PPT
adversary with `AdversaryCap`):** for any unary polytime reply-cap schedule `L`, strict-PPT
adversary `A`, strict-PPT environment `Z` with `AdversaryCap`, and strict-PPT auxiliary-input
sampler `draw`, hoists one unary polytime query schedule `Q` and one polynomially bounded
`ControlProfile` `B` ahead of `gen`, `εDDH`, and `κ`, certifying `IsPPT` and `WithinDDHControl`
(`ComputesInControlTimeOn`) on the single uniform distinguisher
`dhMultiLoweredDDHDistinguisher F descDecoder sidDecoder L Q A Z draw` (sampling `aux ← draw κ`
internally with explicit `ProbOracleComp.lowerWith` adaptation; no post-`(κ, Z)` existential
environment and no unlowered `(A κ ∅).IsBounded` assumption), and bounding the all-honest sampled
distinguishing advantage both against `ddhRealGame`/`ddhRandomGame` and against any concrete
`WithinDDHControl` DDH bound `εDDH`.

Because `(Q, B)` are extracted from uniform strict-PPT certificates on `(A, Z, draw)` rather than
a closed-form `FullRuntimeBudget → ControlProfile` oracle-machine compiler (tracked under #5285),
this is an existential uniform finite-control step rather than a single-`κ` budget-to-profile
transfer. -/
theorem exists_withinDDHControl_dhMulti_le (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {L : ℕ → ℕ} (hL : ComputableInPolyTime L encUnary encUnary)
    (A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR)
    (Z : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) AdvQ AdvR)
    (draw : Computational.Sampler)
    (hA : A.IsPPT (dhMultiRealNetPort F descDecoder sidDecoder) control)
    (hZ : Z.IsPPT (keGroupMultiPartyPort F descDecoder sidDecoder) control)
    (hcapA : Computational.AdversaryCap (keGroupMultiPartyPort F descDecoder sidDecoder)
      (dhMultiRealNetPort F descDecoder sidDecoder) control A ∅ Z)
    (hdraw : IsPPTOn encUnary encBits draw) :
    ∃ (Q : ℕ → ℕ) (B : ControlTime.ControlProfile),
      ComputableInPolyTime Q encUnary encUnary ∧
      PolynomiallyBounded Q ∧
      PolynomiallyBounded B.profile ∧
      (dhMultiLoweredDDHDistinguisher F descDecoder sidDecoder L Q A Z draw).IsPPT ∧
      (∀ κ, F.toPrimeOrderGroupFamily.WithinDDHControl κ B
        (dhMultiLoweredDDHDistinguisher F descDecoder sidDecoder L Q A Z draw)) ∧
      (∀ (gen : ℕ → ProbComp F.Desc) (κ descBits elemBits : ℕ),
        (∀ d ∈ (gen κ).eval.support, (F.encDesc d).length ≤ descBits) →
        (∀ d ∈ (gen κ).eval.support, ∀ x : F.Carrier d, (F.encode d x).length ≤ elemBits) →
        dhMultiDummyReplyCap descBits elemBits ≤ L κ →
        Game.advantage
            (Computational.sampled (exec (dhMultiReal F gen SID) A ∅ Z) draw κ)
            (Computational.sampled
              (exec (fkeGroupMulti F gen SID).toProtocol (compSim (dhMultiSim F SID) A) ∅ Z)
              draw κ) ≤
          Game.advantage
            (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => (gen n).eval)
              (dhMultiLoweredDDHDistinguisher F descDecoder sidDecoder L Q A Z draw) κ)
            (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => (gen n).eval)
              (dhMultiLoweredDDHDistinguisher F descDecoder sidDecoder L Q A Z draw) κ) +
            (∑' d : F.Desc, ((gen κ).eval d).toNNReal * (F.order d : ℝ≥0)⁻¹) +
            (10 * (Q κ + 1) : ℝ≥0) / 2 ^ κ) ∧
      (∀ (gen : ℕ → ProbComp F.Desc) {εDDH : ℕ → ControlTime.ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin
          (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => (gen n).eval))
          (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => (gen n).eval))
          (PrimeOrderGroupFamily.WithinDDHControl F.toPrimeOrderGroupFamily) εDDH →
        ∀ (κ descBits elemBits : ℕ),
          (∀ d ∈ (gen κ).eval.support, (F.encDesc d).length ≤ descBits) →
          (∀ d ∈ (gen κ).eval.support, ∀ x : F.Carrier d, (F.encode d x).length ≤ elemBits) →
          dhMultiDummyReplyCap descBits elemBits ≤ L κ →
          Game.advantage
              (Computational.sampled (exec (dhMultiReal F gen SID) A ∅ Z) draw κ)
              (Computational.sampled
                (exec (fkeGroupMulti F gen SID).toProtocol (compSim (dhMultiSim F SID) A) ∅ Z)
                draw κ) ≤
            εDDH κ B +
              (∑' d : F.Desc, ((gen κ).eval d).toNNReal * (F.order d : ℝ≥0)⁻¹) +
              (10 * (Q κ + 1) : ℝ≥0) / 2 ^ κ) := by
  obtain ⟨Q, hQcomp, hQpoly, hD, hadv⟩ :=
    exists_dhMultiLoweredDDH_reduction F descDecoder sidDecoder hL hA hZ hcapA hdraw
  obtain ⟨B, hBpoly, hBctrl⟩ := ControlTime.exists_withinControlProfile_of_isPPTOn hD
  have hle : ∀ (gen : ℕ → ProbComp F.Desc) (κ descBits elemBits : ℕ),
      (∀ d ∈ (gen κ).eval.support, (F.encDesc d).length ≤ descBits) →
      (∀ d ∈ (gen κ).eval.support, ∀ x : F.Carrier d, (F.encode d x).length ≤ elemBits) →
      dhMultiDummyReplyCap descBits elemBits ≤ L κ →
      Game.advantage (Computational.sampled (exec (dhMultiReal F gen SID) A ∅ Z) draw κ)
          (Computational.sampled
            (exec (fkeGroupMulti F gen SID).toProtocol (compSim (dhMultiSim F SID) A) ∅ Z)
            draw κ) ≤
        Game.advantage
          (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => (gen n).eval)
            (dhMultiLoweredDDHDistinguisher F descDecoder sidDecoder L Q A Z draw) κ)
          (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => (gen n).eval)
            (dhMultiLoweredDDHDistinguisher F descDecoder sidDecoder L Q A Z draw) κ) +
          (∑' d : F.Desc, ((gen κ).eval d).toNNReal * (F.order d : ℝ≥0)⁻¹) +
          (10 * (Q κ + 1) : ℝ≥0) / 2 ^ κ :=
    fun gen κ _ _ hDesc hElem hcap =>
      hadv gen κ fun d hd =>
        dhMultiDummyReplyCap_bounds F descDecoder sidDecoder d (hDesc d hd) (hElem d hd) hcap
  refine ⟨Q, B, hQcomp, hQpoly, hBpoly, hD, hBctrl, hle,
    fun gen {εDDH} hDDH κ descBits elemBits hDesc hElem hcap =>
      (hle gen κ descBits elemBits hDesc hElem hcap).trans
        (add_le_add (add_le_add (hDDH κ B _ (hBctrl κ)) le_rfl) le_rfl)⟩

/-- **Uniform finite-control all-honest (`C = ∅`) DDH reduction step (dummy adversary):**
specializes `exists_withinDDHControl_dhMulti_le` to `dummyAdversary` and `dhMultiSim F SID`,
discharging `A.IsPPT` and `AdversaryCap` unconditionally. As in
`exists_withinDDHControl_dhMulti_le`, `(Q, B)` are extracted ahead of `gen`, `εDDH`, and `κ` from
uniform strict-PPT `(Z, draw)` (#5285). -/
theorem exists_withinDDHControl_dhMulti_dummy_le (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) {L : ℕ → ℕ} (hL : ComputableInPolyTime L encUnary encUnary)
    (Z : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiRealQ SID) (DhMultiRealR F))
    (draw : Computational.Sampler)
    (hZ : Z.IsPPT (keGroupMultiPartyPort F descDecoder sidDecoder)
      (dhMultiRealNetPort F descDecoder sidDecoder))
    (hdraw : IsPPTOn encUnary encBits draw) :
    let dummy := dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)
    ∃ (Q : ℕ → ℕ) (B : ControlTime.ControlProfile),
      ComputableInPolyTime Q encUnary encUnary ∧
      PolynomiallyBounded Q ∧
      PolynomiallyBounded B.profile ∧
      (dhMultiLoweredDDHDistinguisher F descDecoder sidDecoder L Q dummy Z draw).IsPPT ∧
      (∀ κ, F.toPrimeOrderGroupFamily.WithinDDHControl κ B
        (dhMultiLoweredDDHDistinguisher F descDecoder sidDecoder L Q dummy Z draw)) ∧
      (∀ (gen : ℕ → ProbComp F.Desc) {εDDH : ℕ → ControlTime.ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin
          (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => (gen n).eval))
          (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => (gen n).eval))
          (PrimeOrderGroupFamily.WithinDDHControl F.toPrimeOrderGroupFamily) εDDH →
        ∀ (κ descBits elemBits : ℕ),
          (∀ d ∈ (gen κ).eval.support, (F.encDesc d).length ≤ descBits) →
          (∀ d ∈ (gen κ).eval.support, ∀ x : F.Carrier d, (F.encode d x).length ≤ elemBits) →
          dhMultiDummyReplyCap descBits elemBits ≤ L κ →
          Game.advantage
              (Computational.sampled (exec (dhMultiReal F gen SID) dummy ∅ Z) draw κ)
              (Computational.sampled
                (exec (fkeGroupMulti F gen SID).toProtocol (dhMultiSim F SID) ∅ Z) draw κ) ≤
            εDDH κ B +
              (∑' d : F.Desc, ((gen κ).eval d).toNNReal * (F.order d : ℝ≥0)⁻¹) +
              (10 * (Q κ + 1) : ℝ≥0) / 2 ^ κ) := by
  let dummy := dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)
  obtain ⟨Q, B, hQcomp, hQpoly, hBpoly, hD, hBctrl, _, hddhLe⟩ :=
    exists_withinDDHControl_dhMulti_le F descDecoder sidDecoder
      (dhMultiRealNetPort F descDecoder sidDecoder) hL dummy Z draw
      (dhMultiSource_eligible_dummy F descDecoder sidDecoder).1 hZ
      (dhMultiSource_tests_dummy F descDecoder sidDecoder ∅ hZ).2 hdraw
  refine ⟨Q, B, hQcomp, hQpoly, hBpoly, hD, hBctrl,
    fun gen {εDDH} hDDH κ descBits elemBits hDesc hElem hcap => ?_⟩
  simpa only [dummy, Computational.sampled, exec_compSim, absorbAdversary_dummy] using
    hddhLe gen hDDH κ descBits elemBits hDesc hElem hcap

/-- **Asymptotic UC emulation recovery from concrete `WithinDDHControl` (admissible adversaries):**
recovers `dhMulti_emulatesOn_admissible_of_ddh` directly from any finite-control DDH bound
`εDDH` negligible on every polynomially bounded `ControlProfile`. Inherits the
`DhMultiAdversaryAdmissible` and `AdversaryCap` restrictions of `dhMultiSource` (#5293); see
`dhMultiDummyWitness_of_ddhControlWithin` for `dummyAdversary` against arbitrary strict-PPT
environments. -/
theorem dhMulti_emulatesOn_admissible_of_ddhControlWithin
    (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc)
    {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool} (sidDecoder : Decoder encSID)
    (gen : ℕ → ProbComp F.Desc) (hgen : IsPPTOn encUnary F.encDesc gen)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {εDDH : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin
      (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => (gen n).eval))
      (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => (gen n).eval))
      (PrimeOrderGroupFamily.WithinDDHControl F.toPrimeOrderGroupFamily) εDDH)
    (hneg : ∀ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun κ => εDDH κ B) :
    Computational.EmulatesOn (keGroupMultiPartyPort F descDecoder sidDecoder) control
      (dhMultiSource F descDecoder sidDecoder control)
      (dhMultiTarget F descDecoder sidDecoder AdvQ AdvR)
      (dhMultiReal F gen SID) (fkeGroupMulti F gen SID).toProtocol :=
  dhMulti_emulatesOn_admissible_of_ddh F descDecoder sidDecoder gen hgen control
    (PrimeOrderGroupFamily.ddh_of_controlWithin hDDH hneg)

/-- **Dummy-adversary asymptotic UC witness recovery from concrete `WithinDDHControl`:**
recovers `dhMultiDummyWitness_of_ddh` directly from any finite-control DDH bound `εDDH` negligible
on every polynomially bounded `ControlProfile`. -/
theorem dhMultiDummyWitness_of_ddhControlWithin
    (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc)
    {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool} (sidDecoder : Decoder encSID)
    (gen : ℕ → ProbComp F.Desc) (hgen : IsPPTOn encUnary F.encDesc gen)
    {εDDH : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin
      (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => (gen n).eval))
      (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => (gen n).eval))
      (PrimeOrderGroupFamily.WithinDDHControl F.toPrimeOrderGroupFamily) εDDH)
    (hneg : ∀ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun κ => εDDH κ B) :
    Computational.Witness (keGroupMultiPartyPort F descDecoder sidDecoder)
      (dhMultiRealNetPort F descDecoder sidDecoder)
      (dhMultiSource F descDecoder sidDecoder (dhMultiRealNetPort F descDecoder sidDecoder))
      (dhMultiTarget F descDecoder sidDecoder (DhMultiRealQ SID) (DhMultiRealR F))
      (dhMultiReal F gen SID) (fkeGroupMulti F gen SID).toProtocol
      (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)) (dhMultiSim F SID) :=
  dhMultiDummyWitness_of_ddh F descDecoder sidDecoder gen hgen
    (PrimeOrderGroupFamily.ddh_of_controlWithin hDDH hneg)

/-! ### 2. Multi-Session `7`-Query and `RuntimeBudget` Separations -/

/-- Explicit `7`-call multi-session environment probing a fixed session `sid₀`: queries party `0`
for `.params` (`d`), triggers party `0` and party `1` `.key` in session `sid₀`, reads both leaked
shares `u, v`, releases slot `0`, reads party `1`'s final key `k`, and outputs `check d u v k`. -/
@[expose] def dhMultiKeyCheckEnv (F : DecodablePrimeOrderGroupFamily) (SID : Type) (sid₀ : SID)
    (check : F.Desc → List Bool → List Bool → List Bool → Bool) :
    Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiRealQ SID) (DhMultiRealR F) := fun _ _ => do
  match ← queryParty (0 : Fin 2) ⟨sid₀, .params⟩ with
  | some (.inl d) =>
    let _ ← queryParty (0 : Fin 2) ⟨sid₀, .key⟩
    let _ ← queryParty (1 : Fin 2) ⟨sid₀, .key⟩
    let ru ← queryAdv (.inr (.inr (.inr ⟨sid₀, .leak 0⟩)))
    let rv ← queryAdv (.inr (.inr (.inr ⟨sid₀, .leak 1⟩)))
    let _ ← queryAdv (.inr (.inr (.inr ⟨sid₀, .release 0⟩)))
    let rk ← queryParty (1 : Fin 2) ⟨sid₀, .key⟩
    match ru, rv, rk with
    | .inr (.inr (.inr (some u))), .inr (.inr (.inr (some v))), some (.inr k) =>
        pure (check d u v k)
    | _, _, _ => pure false
  | _ => pure false

/-- `dhMultiKeyCheckEnv` makes at most `7` queries in total across all branches. -/
theorem dhMultiKeyCheckEnv_isQueryBounded (F : DecodablePrimeOrderGroupFamily) (SID : Type)
    (sid₀ : SID) (check : F.Desc → List Bool → List Bool → List Bool → Bool)
    (κ : ℕ) (aux : List Bool) :
    OracleComp.IsQueryBounded (dhMultiKeyCheckEnv F SID sid₀ check κ aux) 7 := by
  dsimp only [dhMultiKeyCheckEnv, queryParty, queryAdv, ProbOracleComp.query]
  suffices h7 : OracleComp.IsQueryBounded _ (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))) from
    h7.mono (by omega)
  refine OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query _) fun r0 => ?_
  rcases r0 with _ | (d | _)
  · exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
  · refine OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query _) fun _ => ?_
    refine OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query _) fun _ => ?_
    refine OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query _) fun ru => ?_
    refine OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query _) fun rv => ?_
    refine OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query _) fun _ => ?_
    refine OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query _) fun rk => ?_
    rcases ru with _ | (_ | (_ | (_ | _))) <;>
      rcases rv with _ | (_ | (_ | (_ | _))) <;>
      rcases rk with _ | (_ | _) <;>
      exact OracleComp.IsCostBounded.pure _ 0
  · exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)

/-- `dhMultiKeyCheckEnv` satisfies `ucWithinCalls κ qZ` for every call budget `7 ≤ qZ`. -/
theorem dhMultiKeyCheckEnv_withinCalls (F : DecodablePrimeOrderGroupFamily) (SID : Type)
    (sid₀ : SID) (check : F.Desc → List Bool → List Bool → List Bool → Bool)
    (C : Finset (Fin 2)) (aux : List Bool) {κ qZ : ℕ} (hq : 7 ≤ qZ) :
    ucWithinCalls κ qZ { corrupted := C, env := dhMultiKeyCheckEnv F SID sid₀ check, aux } := by
  dsimp only [ucWithinCalls]
  exact (dhMultiKeyCheckEnv_isQueryBounded F SID sid₀ check κ aux).mono hq

/-- In the real multi-session execution `dhMultiReal F gen SID` at `C = ∅`, `dhMultiKeyCheckEnv`
succeeds with probability `1` whenever `check` accepts valid Diffie–Hellman triples on every group
in `(gen κ).eval.support`. -/
theorem succProbability_ucDummyGame_dhMultiReal_keyCheck_eq_one
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) (SID : Type) [DecidableEq SID]
    (sid₀ : SID) (check : F.Desc → List Bool → List Bool → List Bool → Bool) (aux : List Bool)
    (κ : ℕ)
    (hreal : ∀ d ∈ (gen κ).eval.support, ∀ a b : ZMod (F.order d),
      check d (F.encode d (a • F.generator d)) (F.encode d (b • F.generator d))
        (F.encode d ((a * b) • F.generator d)) = true) :
    (ucDummyGame (dhMultiReal F gen SID)
      { corrupted := ∅, env := dhMultiKeyCheckEnv F SID sid₀ check, aux } κ).succProbability =
      1 := by
  dsimp only [ucDummyGame, ucGame]
  rw [Game.succProbability, eval_exec_dhMultiReal_empty, absorbAdversary_dummy]
  have hstep : ∀ d ∈ (gen κ).eval.support,
      ((SSP.parFinLazy fun _ : SID => dhUnitResource (dhRealTriple F κ d)).run
        ((dhMultiTupleOracle F SID d).link (dhMultiKeyCheckEnv F SID sid₀ check κ aux))).eval =
      PMF.pure true := fun d hd => by
    let m := (dhMultiTupleOracle F SID d).comp
      (SSP.parFinLazy fun _ : SID => dhUnitResource (dhRealTriple F κ d))
    let s0 : m.State := ([], fun _ => none)
    rw [← Machine.run_comp]
    change (m.run (dhMultiKeyCheckEnv F SID sid₀ check κ aux)).eval = PMF.pure true
    rw [SSP.eval_run_eq_runWith]
    have ⟨hinit, hq1⟩ : m.init.eval = PMF.pure s0 ∧
        Machine.closeEval ((m.handle (.inl (0, ⟨sid₀, .params⟩))).run s0) =
          PMF.pure (some (.inl d), s0) :=
      ⟨by uc_norm [m, s0, Machine.comp, dhMultiTupleOracle, dhMultiMappedOracle, SSP.parFinLazy],
       by uc_norm [m, s0, Machine.comp, dhMultiTupleOracle, dhMultiMappedOracle, StateT.run,
            Equiv.prodAssoc_apply]⟩
    have hq2 : Machine.closeEval ((m.handle (.inl (0, ⟨sid₀, .key⟩))).run s0) =
        (dhRealTriple F κ d).eval.map fun t => (none, ((assocSet [] sid₀ { started0 := true },
          Function.update (fun _ => none) sid₀ (some t)) : m.State)) := by
      uc_norm [m, s0, Machine.comp, dhMultiTupleOracle, dhMultiMappedOracle, SSP.parFinLazy,
        dhUnitResource, StateT.run, Equiv.prodAssoc_apply, assocGet, DhFlags.setStarted,
        DhFlags.released, Machine.closeEval_map, Machine.closeEval_sample, PMF.map_comp,
        Function.comp_def]
    rw [hinit, PMF.pure_bind]
    uc_norm [dhMultiKeyCheckEnv, queryParty, queryAdv, hq1, hq2]
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun t ht => ?_).trans (PMF.bind_const _ _)
    let st1 : m.State :=
      (assocSet [] sid₀ ({ started0 := true } : DhFlags),
        Function.update (fun _ => none) sid₀ (some t))
    let st2 : m.State :=
      (assocSet st1.1 sid₀ ({ started0 := true, started1 := true } : DhFlags), st1.2)
    let st3 : m.State :=
      (assocSet st2.1 sid₀ ({ started0 := true, started1 := true, released0 := true } : DhFlags),
        st1.2)
    have ⟨hs3, hs4, hs5, hs6, hs7⟩ :
        Machine.closeEval ((m.handle (.inl (1, ⟨sid₀, .key⟩))).run st1) =
          PMF.pure (none, st2) ∧
        Machine.closeEval ((m.handle (.inr (.inr (.inr (.inr ⟨sid₀, .leak 0⟩))))).run st2) =
          PMF.pure (.inr (.inr (.inr (some t.share0))), st2) ∧
        Machine.closeEval ((m.handle (.inr (.inr (.inr (.inr ⟨sid₀, .leak 1⟩))))).run st2) =
          PMF.pure (.inr (.inr (.inr (some t.share1))), st2) ∧
        Machine.closeEval ((m.handle (.inr (.inr (.inr (.inr ⟨sid₀, .release 0⟩))))).run st2) =
          PMF.pure (.inr (.inr (.inr none)), st3) ∧
        Machine.closeEval ((m.handle (.inl (1, ⟨sid₀, .key⟩))).run st3) =
          PMF.pure (some (.inr t.key), ((assocSet st3.1 sid₀
            { started0 := true, started1 := true, released0 := true }, st1.2) : m.State)) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      all_goals
        refine (congrArg Machine.closeEval ?_).trans (Machine.closeEval_pure _)
        uc_norm [m, st1, st2, st3, Machine.comp, dhMultiTupleOracle, dhMultiMappedOracle,
          SSP.parFinLazy, dhUnitResource, StateT.run, Equiv.prodAssoc_apply, dhke_simps,
          Function.update_self, Function.update_idem, Option.getD_some,
          show ((1 : Fin 2) = 0) = False by decide, ite_false, ite_true]
    change ((Machine.closeEval ((m.handle (.inl (1, ⟨sid₀, .key⟩))).run st1)).bind _) = _
    uc_norm [hs3, hs4, hs5, hs6, hs7]
    supp_cases ht [dhRealTriple] with ⟨x0, -, x1, -, rfl⟩
    simpa [shareWord, F.smul_encode, ZMod.natCast_zmod_val] using
      congrArg PMF.pure (hreal d hd (x0 : ZMod (F.order d)) (x1 : ZMod (F.order d)))
  simp [(Probability.PMF.bind_congr_on_support _ _ _ hstep).trans (PMF.bind_const _ _)]

private def dhCheckMatch {F : DecodablePrimeOrderGroupFamily}
    (check : F.Desc → List Bool → List Bool → List Bool → Bool) (d : F.Desc)
    (ru rv : DhMultiRealR F) (rk : Option (F.Desc ⊕ List Bool)) : Bool :=
  match ru, rv, rk with
  | .inr (.inr (.inr (some u))), .inr (.inr (.inr (some v))), some (.inr k) => check d u v k
  | _, _, _ => false

private def dhMultiKeyCheckStageAdv (F : DecodablePrimeOrderGroupFamily) (SID : Type) (sid₀ : SID) :
    ProbOracleComp (netSpec (DhMultiRealQ SID) (DhMultiRealR F))
      (DhMultiRealR F × DhMultiRealR F) := do
  let ru ← queryNet (.inr (.inr (.inr ⟨sid₀, .leak 0⟩)))
  let rv ← queryNet (.inr (.inr (.inr ⟨sid₀, .leak 1⟩)))
  let _ ← queryNet (.inr (.inr (.inr ⟨sid₀, .release 0⟩)))
  pure (ru, rv)

private noncomputable def setSidKey (F : DecodablePrimeOrderGroupFamily)
    {SID : Type} [DecidableEq SID] (sid₀ : SID) (k : List Bool)
    (ke : KeGroupMultiState F SID) : KeGroupMultiState F SID :=
  { ke with
    sessions := ke.sessions.map fun p =>
      (p.1, if p.1 = sid₀ then { p.2 with key := p.2.key.map fun _ => k } else p.2) }

private theorem assocGet_map_setSidKey {SID : Type} [DecidableEq SID]
    (tbl : List (SID × KeState)) (sid₀ sid : SID) (k : List Bool) :
    assocGet (tbl.map fun p =>
        (p.1, if p.1 = sid₀ then { p.2 with key := p.2.key.map fun _ => k } else p.2)) sid =
      (assocGet tbl sid).map fun st =>
        if sid = sid₀ then { st with key := st.key.map fun _ => k } else st := by
  induction tbl with
  | nil => simp [assocGet]
  | cons p rest ih =>
    rcases p with ⟨s, v⟩
    by_cases hsid : s = sid
    · subst hsid
      by_cases hs : s = sid₀ <;> simp [assocGet, hs]
    · simpa [assocGet, hsid] using ih

private theorem map_setSidKey_assocSet {SID : Type} [DecidableEq SID]
    (tbl : List (SID × KeState)) (sid₀ sid : SID) (k : List Bool) (v : KeState) :
    (assocSet tbl sid v).map (fun p =>
        (p.1, if p.1 = sid₀ then { p.2 with key := p.2.key.map fun _ => k } else p.2)) =
      assocSet (tbl.map fun p =>
        (p.1, if p.1 = sid₀ then { p.2 with key := p.2.key.map fun _ => k } else p.2)) sid
        (if sid = sid₀ then { v with key := v.key.map fun _ => k } else v) := by
  dsimp only [assocSet]
  rw [List.map_cons]
  congr 1
  induction tbl with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨s, u⟩
    by_cases hne : s = sid <;> simp [hne, ih]

private def DhKeStageInv (F : DecodablePrimeOrderGroupFamily) {SID : Type} [DecidableEq SID]
    (d : F.Desc) (sid₀ : SID) (ke : KeGroupMultiState F SID) : Prop :=
  ke.external = false ∧ ke.desc = d ∧
    ∃ st, assocGet ke.sessions sid₀ = some st ∧ st.external = false ∧ st.key = some []

private theorem keGroupMultiState_backdoor_setSidKey (F : DecodablePrimeOrderGroupFamily)
    {SID : Type} [DecidableEq SID] (d : F.Desc) (sid₀ : SID) (k : List Bool)
    (b : KeMultiBackdoor SID) (ke : KeGroupMultiState F SID) (hinv : DhKeStageInv F d sid₀ ke) :
    DhKeStageInv F d sid₀ (KeGroupMultiState.backdoor F b ke).2 ∧
      (KeGroupMultiState.backdoor F b (setSidKey F sid₀ k ke)).1 =
        (KeGroupMultiState.backdoor F b ke).1 ∧
      (KeGroupMultiState.backdoor F b (setSidKey F sid₀ k ke)).2 =
        setSidKey F sid₀ k (KeGroupMultiState.backdoor F b ke).2 := by
  rcases hinv with ⟨hext, hdesc, st, hst, hst_ext, hst_key⟩
  rcases b with ⟨⟩ | ⟨sid, bq⟩
  · exact ⟨⟨hext, hdesc, st, hst, hst_ext, hst_key⟩, rfl, rfl⟩
  · by_cases hsid : sid = sid₀
    · subst hsid
      have hbd : (KeState.backdoor (fun _ w => F.isElem (ke.desc, w)) bq
            { st with key := some k }).1 =
          (KeState.backdoor (fun _ w => F.isElem (ke.desc, w)) bq st).1 ∧
          (KeState.backdoor (fun _ w => F.isElem (ke.desc, w)) bq
            { st with key := some k }).2 =
          { (KeState.backdoor (fun _ w => F.isElem (ke.desc, w)) bq st).2 with
            key := some k } ∧
          (KeState.backdoor (fun _ w => F.isElem (ke.desc, w)) bq st).2.external = false ∧
          (KeState.backdoor (fun _ w => F.isElem (ke.desc, w)) bq st).2.key = some [] := by
        cases bq with
        | status => simp [KeState.backdoor, hst_ext, hst_key]
        | deliver i =>
          fin_cases i <;> simp [KeState.backdoor, KeState.setOut, hst_ext, hst_key]
        | setKey _ => simp [KeState.backdoor, hst_ext, hst_key]
      obtain ⟨h1, h2, he', hk'⟩ := hbd
      refine ⟨⟨hext, hdesc, _, assocGet_assocSet_self _ _ _, ?_, ?_⟩, ?_, ?_⟩
      · simpa only [KeGroupMultiState.backdoor, hst, Option.getD_some, KeState.backdoor] using he'
      · simpa only [KeGroupMultiState.backdoor, hst, Option.getD_some, KeState.backdoor] using hk'
      · simp [KeGroupMultiState.backdoor, setSidKey, assocGet_map_setSidKey, hst, hst_key, h1]
      · simp only [KeGroupMultiState.backdoor, setSidKey, assocGet_map_setSidKey, hst,
          Option.map_some, Option.getD_some, ↓reduceIte, hst_key, h2, map_setSidKey_assocSet, hk']
    · refine ⟨⟨hext, hdesc, st, by rw [KeGroupMultiState.backdoor]; exact
          (assocGet_assocSet_ne _ (Ne.symm hsid) _).trans hst, hst_ext, hst_key⟩, ?_, ?_⟩ <;>
        cases hget : assocGet ke.sessions sid <;>
        simp [KeGroupMultiState.backdoor, setSidKey, assocGet_map_setSidKey, hget, hsid,
          KeGroupMultiState.emptySession, map_setSidKey_assocSet]

private theorem execMachine_fkeGroupMulti_runFrom_liftNet_setSidKey
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID]
    (d : F.Desc) (sid₀ : SID) (k : List Bool) (κ : ℕ) {α : Type}
    (S : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (KeMultiBackdoor SID) (KeGroupStatus F) (DhMultiRealQ SID) (DhMultiRealR F))
    (prog : ProbOracleComp (netSpec (DhMultiRealQ SID) (DhMultiRealR F)) α)
    (sS : (S κ ∅).State) (ke : KeGroupMultiState F SID) (hinv : DhKeStageInv F d sid₀ ke) :
    let M := execMachine (fkeGroupMulti F gen SID).toProtocol S κ ∅
    Machine.closeEval (M.runFrom (liftNet prog) (sS, setSidKey F sid₀ k ke)) =
      (Machine.closeEval (M.runFrom (liftNet prog) (sS, ke))).map
        (fun x => (x.1, x.2.1, setSidKey F sid₀ k x.2.2)) ∧
      ∀ x ∈ (Machine.closeEval (M.runFrom (liftNet prog) (sS, ke))).support,
        DhKeStageInv F d sid₀ x.2.2 := by
  let P := corruptRouter ∅ ((fkeGroupMulti F gen SID).toProtocol κ ∅)
  let pS := (S κ ∅).runFrom prog sS
  have hfac (s : KeGroupMultiState F SID) :
      (execMachine (fkeGroupMulti F gen SID).toProtocol S κ ∅).runFrom (liftNet prog) (sS, s) =
        Equiv.prodAssoc _ _ _ <$> P.runFrom (liftNet pS) s := by
    uc_norm [execMachine, liftAdversary, liftNet, P, pS]
  have hsat : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True)
      (Sum.elim (fun _ => False) (fun _ => True)))
      (liftNet (n := 2) (In := SubSessionInput SID KeGroupInput) (Out := F.Desc ⊕ List Bool) pS) :=
    OracleComp.IsCostBounded.interpret
      (fun q => by rcases q with _ | _ <;>
        exact OracleComp.IsCostBounded.mono (OracleComp.IsCostBounded.query _) (by simp))
      (OracleComp.QueriesSatisfy.of_forall (fun _ => trivial) pS)
  have hinter : P.runFrom (liftNet pS) (setSidKey F sid₀ k ke) =
      Prod.map _root_.id (setSidKey F sid₀ k) <$> P.runFrom (liftNet pS) ke :=
    (bind_pure _).symm.trans ((Machine.runFrom_intertwine P P
      (Sum.elim (fun _ => False) (fun _ => True))
      (fun s₁ s₂ => s₁ = setSidKey F sid₀ k s₂ ∧ DhKeStageInv F d sid₀ s₂) (liftNet pS) hsat
      (setSidKey F sid₀ k ke) ke ⟨rfl, hinv⟩ pure (fun x => pure (x.1, setSidKey F sid₀ k x.2))
      (fun _ _ _ ⟨hs, _⟩ => hs ▸ rfl) (fun q _ s₂ k₁ k₂ hq ⟨hs12, hs2⟩ hcont => by
        subst hs12
        rcases q with ⟨i, _⟩ | ⟨⟨i, _⟩ | b⟩
        · exact False.elim hq
        · rw [corruptRouter_handle_inr_inl_of_notMem _ _ (Finset.notMem_empty i),
            StateT.run_pure, pure_bind]
          exact hcont (.inl none) _ _ ⟨rfl, hs2⟩
        · obtain ⟨hinv', h1, h2⟩ := keGroupMultiState_backdoor_setSidKey F d sid₀ k b s₂ hs2
          rw [corruptRouter_handle_inr_inr]
          change ((fun p => (Sum.inr p.1, p.2)) <$>
              pure (KeGroupMultiState.backdoor F b (setSidKey F sid₀ k s₂)) >>= k₁) =
            ((fun p => (Sum.inr p.1, p.2)) <$> pure (KeGroupMultiState.backdoor F b s₂) >>= k₂)
          simp only [map_pure, pure_bind, h1, h2]
          exact hcont _ _ _ ⟨rfl, hinv'⟩)).trans (bind_pure_comp _ _))
  refine ⟨?_, fun ⟨a, sA, sKe⟩ hx => ?_⟩
  · rw [hfac, hfac, hinter]
    uc_norm
  · rw [hfac] at hx
    have hx' : (a, sA, sKe) ∈
        ((Machine.closeEval (P.runFrom (liftNet pS) ke)).map (Equiv.prodAssoc _ _ _)).support :=
      (Machine.closeEval_map (Equiv.prodAssoc _ _ _) _) ▸ hx
    supp_cases hx' with ⟨⟨⟨a', sA'⟩, sKe'⟩, hz, rfl, rfl, rfl⟩
    refine Machine.mem_support_closeEval_runFrom_invariant P
      (Sum.elim (fun _ => False) (fun _ => True))
      (fun a b => DhKeStageInv F d sid₀ a → DhKeStageInv F d sid₀ b)
      (fun _ ha => ha) (fun h1 h2 ha => h2 (h1 ha)) (liftNet pS) hsat ke hz
      (fun q s y hq hy ha => ?_) hinv
    rcases q with ⟨i, _⟩ | ⟨⟨i, _⟩ | b⟩
    · exact False.elim hq
    · rw [corruptRouter_handle_inr_inl_of_notMem _ _ (Finset.notMem_empty i), StateT.run_pure,
        Machine.mem_support_closeEval_pure] at hy
      exact hy ▸ ha
    · have hstep : Machine.closeEval ((P.handle (.inr (.inr b))).run s) =
          PMF.pure (.inr (KeGroupMultiState.backdoor F b s).1,
            (KeGroupMultiState.backdoor F b s).2) := by
        uc_norm [P, corruptRouter_handle_inr_inr, fkeGroupMulti, IdealFunctionality.toProtocol,
          StateT.run]
      rw [hstep] at hy
      supp_cases hy
      exact (keGroupMultiState_backdoor_setSidKey F d sid₀ k b s ha).1

private theorem dhMultiIdeal_keyCheck_stage_le (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (sid₀ : SID)
    (S : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (KeMultiBackdoor SID) (KeGroupStatus F) (DhMultiRealQ SID) (DhMultiRealR F))
    (check : F.Desc → List Bool → List Bool → List Bool → Bool) (κ : ℕ) (d : F.Desc)
    (huniq_d : ∀ u v w₁ w₂, check d u v w₁ = true → check d u v w₂ = true → w₁ = w₂)
    (ru rv : DhMultiRealR F) (s3A : (S κ ∅).State)
    (s3ke : KeGroupMultiState F SID) (hinv : DhKeStageInv F d sid₀ s3ke) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
      (Machine.closeEval (((execMachine (fkeGroupMulti F gen SID).toProtocol S κ ∅).handle
        (.inl (1, ⟨sid₀, .key⟩))).run
        (s3A, setSidKey F sid₀ (F.encode d (c • F.generator d)) s3ke))).map fun (rk, _) =>
        dhCheckMatch check d ru rv rk) true ≤ (F.order d : ℝ≥0∞)⁻¹ := by
  rcases hinv with ⟨hext, hdesc, st3, hst3, hst3_ext, hk3⟩
  by_cases huv : (∃ u, ru = .inr (.inr (.inr (some u)))) ∧ (∃ v, rv = .inr (.inr (.inr (some v))))
  · obtain ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩ := huv
    have hstep (c : ZMod (F.order d)) :
        (Machine.closeEval (((execMachine (fkeGroupMulti F gen SID).toProtocol S κ ∅).handle
          (.inl (1, ⟨sid₀, .key⟩))).run
          (s3A, setSidKey F sid₀ (F.encode d (c • F.generator d)) s3ke))).map (fun (rk, _) =>
            dhCheckMatch check d (.inr (.inr (.inr (some u)))) (.inr (.inr (.inr (some v)))) rk) =
          PMF.pure (if st3.out1 then check d u v (F.encode d (c • F.generator d)) else false) := by
      refine (congrArg (fun p => (Machine.closeEval p).map _)
        (execMachine_handle_inl_of_notMem (fkeGroupMulti F gen SID).toProtocol S κ ∅
          (Finset.notMem_empty 1) ⟨sid₀, .key⟩
          (s3A, setSidKey F sid₀ (F.encode d (c • F.generator d)) s3ke))).trans ?_
      uc_norm [fkeGroupMulti, IdealFunctionality.toProtocol, KeGroupMultiState.input,
        KeGroupMultiState.resolveKey, setSidKey, hext, ↓reduceIte, StateT.run,
        assocGet_map_setSidKey, hst3, Option.map_some, Option.getD_some, hst3_ext, hk3, hdesc,
        KeState.input, KeState.setReq, KeState.out]
      by_cases hout : st3.out1 <;> simp [hout, dhCheckMatch]
    simp only [hstep]
    by_cases hout : st3.out1
    · have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
      simpa [hout, ZMod.card] using Probability.PMF.uniformOfFintype_bind_pure_apply_true_le
        (E := fun c : ZMod (F.order d) => check d u v (F.encode d (c • F.generator d)))
        fun c₁ hc₁ c₂ hc₂ =>
          F.smul_generator_injective d (F.encode_injective d (huniq_d u v _ _ hc₁ hc₂))
    · simp [hout]
  · have hf : ∀ rk, dhCheckMatch check d ru rv rk = false := fun rk => by
      rcases ru with _ | _ | _ | (_ | u) <;> rcases rv with _ | _ | _ | (_ | v) <;>
        rcases rk with _ | (_ | k) <;> first | rfl | exact absurd ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ huv
    simp [hf]

private def dhMultiKeyCheckEnvStage (F : DecodablePrimeOrderGroupFamily) (SID : Type) (sid₀ : SID)
    (check : F.Desc → List Bool → List Bool → List Bool → Bool) :
    ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiRealQ SID) (DhMultiRealR F)) Bool := do
  match ← queryParty (0 : Fin 2) ⟨sid₀, .params⟩ with
  | some (.inl d') =>
    let _ ← queryParty (0 : Fin 2) ⟨sid₀, .key⟩
    let _ ← queryParty (1 : Fin 2) ⟨sid₀, .key⟩
    let (ru, rv) ← liftNet (dhMultiKeyCheckStageAdv F SID sid₀)
    let rk ← queryParty (1 : Fin 2) ⟨sid₀, .key⟩
    pure (dhCheckMatch check d' ru rv rk)
  | _ => pure false

private theorem dhMultiIdeal_keyCheck_eval_d_le (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (sid₀ : SID)
    (S : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (KeMultiBackdoor SID) (KeGroupStatus F) (DhMultiRealQ SID) (DhMultiRealR F))
    (check : F.Desc → List Bool → List Bool → List Bool → Bool) (aux : List Bool) (κ : ℕ)
    (d : F.Desc) (huniq_d : ∀ u v w₁ w₂, check d u v w₁ = true → check d u v w₂ = true → w₁ = w₂)
    (sS : (liftAdversary (S κ ∅)).State) :
    ((Machine.closeEval ((execMachine (fkeGroupMulti F gen SID).toProtocol S κ ∅).runFrom
        (dhMultiKeyCheckEnv F SID sid₀ check κ aux)
        (sS, (({ secParam := κ, external := false, desc := d } : KeGroupMultiState F SID) :
          (corruptRouter ∅ ((fkeGroupMulti F gen SID).toProtocol κ ∅)).State)))).map
        Prod.fst) true ≤ (F.order d : ℝ≥0∞)⁻¹ := by
  let M := execMachine (fkeGroupMulti F gen SID).toProtocol S κ ∅
  let mkS (ke : KeGroupMultiState F SID) : M.State := (sS, ke)
  let ke0 : KeGroupMultiState F SID := { secParam := κ, external := false, desc := d }
  let st1 : KeState := { secParam := κ, external := false, key := some [], req0 := true }
  let ke1 : KeGroupMultiState F SID := { ke0 with sessions := assocSet [] sid₀ st1 }
  let ke2 : KeGroupMultiState F SID :=
    { ke0 with sessions := assocSet ke1.sessions sid₀ { st1 with req1 := true } }
  have hinv2 : DhKeStageInv F d sid₀ ke2 := ⟨rfl, rfl, _, assocGet_assocSet_self _ _ _, rfl, rfl⟩
  let μ := Machine.closeEval (M.runFrom (liftNet (dhMultiKeyCheckStageAdv F SID sid₀)) (mkS ke2))
  have hprog : dhMultiKeyCheckEnv F SID sid₀ check κ aux =
      dhMultiKeyCheckEnvStage F SID sid₀ check := by
    refine congrArg (Bind.bind _) (funext fun r0 => ?_)
    rcases r0 with _ | (d' | _) <;> try rfl
    simp only [dhMultiKeyCheckStageAdv, liftNet, queryParty, queryAdv, queryNet,
      Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
      Machine.liftRightProgram_pure, bind_assoc, pure_bind]
    refine congrArg (Bind.bind _) (funext fun _ => congrArg (Bind.bind _) (funext fun _ =>
      congrArg (Bind.bind _) (funext fun ru => congrArg (Bind.bind _) (funext fun rv =>
        congrArg (Bind.bind _) (funext fun _ => congrArg (Bind.bind _) (funext fun rk => by
          rcases ru with _ | _ | _ | (_ | u) <;> rcases rv with _ | _ | _ | (_ | v) <;>
            rcases rk with _ | (_ | k) <;> rfl))))))
  have h1 : Machine.closeEval ((M.handle (.inl (0, ⟨sid₀, .params⟩))).run (mkS ke0)) =
      PMF.pure (some (.inl d), mkS ke0) := by
    refine (congrArg Machine.closeEval (execMachine_handle_inl_of_notMem
      (fkeGroupMulti F gen SID).toProtocol S κ ∅
      (Finset.notMem_empty 0) ⟨sid₀, .params⟩ (mkS ke0))).trans ?_
    uc_norm [fkeGroupMulti, IdealFunctionality.toProtocol, KeGroupMultiState.input, ke0, mkS,
      StateT.run]
  have h3 (k : List Bool) : Machine.closeEval
      ((M.handle (.inl (1, ⟨sid₀, .key⟩))).run (mkS (setSidKey F sid₀ k ke1))) =
      PMF.pure (none, mkS (setSidKey F sid₀ k ke2)) := by
    refine (congrArg Machine.closeEval (execMachine_handle_inl_of_notMem
      (fkeGroupMulti F gen SID).toProtocol S κ ∅
      (Finset.notMem_empty 1) ⟨sid₀, .key⟩ (mkS (setSidKey F sid₀ k ke1)))).trans ?_
    rw [Machine.closeEval_map]
    refine (congrArg (PMF.map _) (show Machine.closeEval (((fkeGroupMulti F gen SID).toProtocol κ
        ∅).handle (.inl (1, ⟨sid₀, .key⟩)) |>.run (setSidKey F sid₀ k ke1)) =
        PMF.pure (none, setSidKey F sid₀ k ke2) by
      simp [fkeGroupMulti, IdealFunctionality.toProtocol, KeGroupMultiState.input,
        KeGroupMultiState.resolveKey, ke0, ke1, ke2, setSidKey, assocGet, assocSet,
        KeState.input, KeState.setReq, KeState.out, StateT.run, ProbOracleComp.sample_pure,
        Machine.closeEval_pure])).trans (PMF.pure_map _ _)
  have h2 : Machine.closeEval ((M.handle (.inl (0, ⟨sid₀, .key⟩))).run (mkS ke0)) =
      (PMF.uniformOfFintype (ZMod (F.order d))).map fun c =>
        (none, mkS (setSidKey F sid₀ (F.encode d (c • F.generator d)) ke1)) := by
    refine (congrArg Machine.closeEval (execMachine_handle_inl_of_notMem
      (fkeGroupMulti F gen SID).toProtocol S κ ∅
      (Finset.notMem_empty 0) ⟨sid₀, .key⟩ (mkS ke0))).trans ?_
    rw [Machine.closeEval_map]
    refine (congrArg (PMF.map _) (show Machine.closeEval (((fkeGroupMulti F gen SID).toProtocol κ
        ∅).handle (.inl (0, ⟨sid₀, .key⟩)) |>.run ke0) =
        (PMF.uniformOfFintype (ZMod (F.order d))).map fun c =>
          (none, setSidKey F sid₀ (F.encode d (c • F.generator d)) ke1) by
      dsimp only [fkeGroupMulti, IdealFunctionality.toProtocol, StateT.run]
      rw [Machine.closeEval_sample]
      simp [KeGroupMultiState.input, KeGroupMultiState.resolveKey, uniformKey,
        ProbComp.eval_uniform, assocGet, KeGroupMultiState.emptySession, KeState.input,
        KeState.setReq, KeState.out, setSidKey, ke0, st1, ke1, assocSet])).trans ?_
    exact PMF.map_comp _ _ _
  refine le_of_eq_of_le (congrArg (fun p : PMF Bool => p true) (show
      (Machine.closeEval (M.runFrom (dhMultiKeyCheckEnv F SID sid₀ check κ aux) (mkS ke0))).map
        Prod.fst =
      μ.bind fun ((ru, rv), (s3A, s3ke)) => (PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
        (Machine.closeEval ((M.handle (.inl (1, ⟨sid₀, .key⟩))).run
          ((s3A, setSidKey F sid₀ (F.encode d (c • F.generator d)) s3ke) : M.State))).map
          fun (rk, _) => dhCheckMatch check d ru rv rk by
    rw [hprog]
    uc_norm [dhMultiKeyCheckEnvStage, queryParty, h1, h2]
    refine (congrArg (PMF.bind _) (funext fun c => ?_)).trans
      (show (PMF.uniformOfFintype (ZMod (F.order d))).bind
        (fun c => μ.bind fun ((ru, rv), (s3A, s3ke)) =>
          (Machine.closeEval ((M.handle (.inl (1, ⟨sid₀, .key⟩))).run
            ((s3A, setSidKey F sid₀ (F.encode d (c • F.generator d)) s3ke) : M.State))).map
            fun (rk, _) => dhCheckMatch check d ru rv rk) = _ by pmf_swap)
    rw [h3, PMF.pure_bind, ← closeEval_runFrom_liftNet M,
      (execMachine_fkeGroupMulti_runFrom_liftNet_setSidKey F gen d sid₀ _ κ S _ sS ke2 hinv2).1]
    refine (PMF.bind_map _ _ _).trans
      (congrArg (PMF.bind μ) (funext fun ⟨⟨ru, rv⟩, s3A, s3ke⟩ => ?_))
    exact (PMF.bind_pure_comp _ _).symm)) ?_
  rw [PMF.bind_apply]
  refine (tsum_le_tsum (g := fun x => μ x * (F.order d : ℝ≥0∞)⁻¹) fun x => ?_).trans_eq
    (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
  by_cases hx : x ∈ μ.support
  · exact mul_le_mul_of_nonneg_left
      (dhMultiIdeal_keyCheck_stage_le F gen sid₀ S check κ d huniq_d x.1.1 x.1.2 x.2.1 x.2.2
        ((execMachine_fkeGroupMulti_runFrom_liftNet_setSidKey F gen d sid₀ [] κ S _ sS ke2
          hinv2).2 x hx)) bot_le
  · simp [(PMF.apply_eq_zero_iff μ x).mpr hx]

/-- Against `(fkeGroupMulti F gen SID).toProtocol` with ANY simulator `S` at `C = ∅`,
`dhMultiKeyCheckEnv` succeeds with probability at most
`∑' d, (gen κ).eval d * (F.order d)⁻¹` whenever `check d u v` accepts at most one key `w`. -/
theorem succProbability_ucGame_fkeGroupMulti_keyCheck_le
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) (SID : Type) [DecidableEq SID]
    (sid₀ : SID)
    (S : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (KeMultiBackdoor SID) (KeGroupStatus F) (DhMultiRealQ SID) (DhMultiRealR F))
    (check : F.Desc → List Bool → List Bool → List Bool → Bool) (aux : List Bool) (κ : ℕ)
    (huniq : ∀ d ∈ (gen κ).eval.support, ∀ u v w₁ w₂,
      check d u v w₁ = true → check d u v w₂ = true → w₁ = w₂) :
    (ucGame (fkeGroupMulti F gen SID).toProtocol S
      { corrupted := ∅, env := dhMultiKeyCheckEnv F SID sid₀ check, aux } κ).succProbability ≤
      (∑' d : F.Desc, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
  let M := execMachine (fkeGroupMulti F gen SID).toProtocol S κ ∅
  let mkInit (d : F.Desc) (sS : (liftAdversary (S κ ∅)).State) : M.State :=
    (sS, { secParam := κ, external := false, desc := d })
  have hinit : M.init.eval =
      (gen κ).eval.bind fun d => (ProbComp.eval (liftAdversary (S κ ∅)).init).bind fun sS =>
        PMF.pure (mkInit d sS) := by
    dsimp only [M, mkInit, execMachine, Machine.comp, liftAdversary, Machine.liftRight,
      corruptRouter, IdealFunctionality.toProtocol, fkeGroupMulti]
    simp only [ProbComp.eval_bind, PMF.bind_bind, ProbComp.eval_pure, PMF.pure_bind]
    rfl
  dsimp only [ucGame, exec]
  change ((M.run (dhMultiKeyCheckEnv F SID sid₀ check κ aux)).eval true).toNNReal ≤ _
  rw [Machine.eval_run_eq_bind_closeEval, hinit, PMF.bind_bind]
  refine ENNReal.toNNReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
    (Probability.PMF.tsum_mul_le_of_support (gen κ).eval fun d _ => by
      simpa using ENNReal.inv_le_inv.mpr
        (show (1 : ℝ≥0∞) ≤ F.order d by exact_mod_cast (F.prime_order d).one_lt.le))) ?_
  rw [PMF.bind_apply]
  refine tsum_le_tsum fun d => ?_
  by_cases hd : d ∈ (gen κ).eval.support
  · rw [PMF.bind_bind, PMF.bind_apply]
    refine (mul_le_mul_of_nonneg_left (tsum_le_tsum fun sS => mul_le_mul_of_nonneg_left ?_ bot_le)
      bot_le).trans_eq (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
    rw [PMF.pure_bind]
    dsimp only [mkInit, M]
    exact dhMultiIdeal_keyCheck_eval_d_le F gen sid₀ S check aux κ d (huniq d hd) sS
  · simp [(PMF.apply_eq_zero_iff (gen κ).eval d).mpr hd]

private theorem lt_advantage_of_succProbability {g₁ g₂ : Game} {a b : ℝ≥0}
    (h1 : g₁.succProbability = 1) (h2 : g₂.succProbability ≤ b) (hlt : a + b < 1) :
    a < Game.advantage g₁ g₂ := by
  rw [← NNReal.coe_lt_coe, Game.coe_advantage]
  cast_linarith [le_abs_self ((g₁.succProbability : ℝ) - g₂.succProbability)]

open Classical in
/-- **Multi-session `7`-query `ucWithinCalls` impossibility separation:** for every
`DecodablePrimeOrderGroupFamily` `F`, group-parameter sampler `gen`, session identifier `sid₀`,
and (even computationally and call-unbounded) simulator `S`, `dhMultiReal F gen SID` cannot be
`ε`-indistinguishable from `(fkeGroupMulti F gen SID).toProtocol` under `ucWithinCalls` at
`qZ ≥ 7` whenever `ε κ qZ + E[1 / |G|] < 1`. -/
theorem not_dhMulti_indistinguishableWithin_ucWithinCalls
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) (SID : Type) [DecidableEq SID]
    (sid₀ : SID)
    (S : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (KeMultiBackdoor SID) (KeGroupStatus F) (DhMultiRealQ SID) (DhMultiRealR F))
    {ε : ℕ → ℕ → NNReal} {κ qZ : ℕ} (hq : 7 ≤ qZ)
    (hε : ε κ qZ + (∑' d : F.Desc, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal < 1) :
    ¬ Game.IndistinguishableWithin
      (ucDummyGame (dhMultiReal F gen SID))
      (ucGame (fkeGroupMulti F gen SID).toProtocol S)
      ucWithinCalls ε := by
  let check : F.Desc → List Bool → List Bool → List Bool → Bool := fun d u v w =>
    decide (∃ a b : ZMod (F.order d),
      u = F.encode d (a • F.generator d) ∧
      v = F.encode d (b • F.generator d) ∧
      w = F.encode d ((a * b) • F.generator d))
  have hreal : ∀ d ∈ (gen κ).eval.support, ∀ a b : ZMod (F.order d),
      check d (F.encode d (a • F.generator d)) (F.encode d (b • F.generator d))
        (F.encode d ((a * b) • F.generator d)) = true :=
    fun _ _ a b => decide_eq_true ⟨a, b, rfl, rfl, rfl⟩
  have huniq : ∀ d ∈ (gen κ).eval.support, ∀ u v w₁ w₂,
      check d u v w₁ = true → check d u v w₂ = true → w₁ = w₂ := by
    intro d _ u v w₁ w₂ h1 h2
    obtain ⟨a₁, b₁, rfl, hv₁, rfl⟩ := of_decide_eq_true h1
    obtain ⟨a₂, b₂, hu₂, hv₂, rfl⟩ := of_decide_eq_true h2
    have ha : a₁ = a₂ := F.smul_generator_injective d (F.encode_injective d hu₂)
    have hb : b₁ = b₂ := F.smul_generator_injective d (F.encode_injective d (hv₁.symm.trans hv₂))
    rw [ha, hb]
  exact Game.IndistinguishableWithin.not_of_lt κ qZ
    ⟨∅, dhMultiKeyCheckEnv F SID sid₀ check, []⟩
    (dhMultiKeyCheckEnv_withinCalls F SID sid₀ check ∅ [] hq)
    (lt_advantage_of_succProbability
      (succProbability_ucDummyGame_dhMultiReal_keyCheck_eq_one F gen SID sid₀ check [] κ hreal)
      (succProbability_ucGame_fkeGroupMulti_keyCheck_le F gen SID sid₀ S check [] κ huniq) hε)

/-- Binary encoding for `(d, u, v, k)` quadruples passed to key-check predicates in
multi-session DDH impossibility separations. Encodes `(d, (u, (v, k)))` as right-nested
length-delimited pairs `encProd F.encDesc (encProd encBits (encProd encBits encBits))`, using
`F.encDesc` for the group description `d` and raw bitstrings (`encBits`) for the shares `u, v`
and key `k`. -/
abbrev encDhTripleInput (F : DecodablePrimeOrderGroupFamily) :
    (F.Desc × List Bool × List Bool × List Bool) ↪ List Bool :=
  encProd F.encDesc (encProd encBits (encProd encBits encBits))

private noncomputable def dhCheckNetExtract (F : DecodablePrimeOrderGroupFamily) :
    DhMultiRealR F → Option (List Bool) :=
  Sum.elim (fun _ => none) (Sum.elim (fun _ => none) (Sum.elim (fun _ => none) id))

/-- When `check` is uniformly computable in polynomial time, `dhMultiKeyCheckEnv F SID sid₀ check`
is uniform strict PPT over `keGroupMultiPartyPort` and `dhMultiRealNetPort`. -/
theorem isPPT_dhMultiKeyCheckEnv (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (sid₀ : SID)
    (check : F.Desc → List Bool → List Bool → List Bool → Bool)
    (hcheck : ComputableInPolyTime (fun x : F.Desc × List Bool × List Bool × List Bool =>
      check x.1 x.2.1 x.2.2.1 x.2.2.2) (encDhTripleInput F) encBool) :
    (dhMultiKeyCheckEnv F SID sid₀ check).IsPPT
      (keGroupMultiPartyPort F descDecoder sidDecoder)
      (dhMultiRealNetPort F descDecoder sidDecoder) := by
  let party := keGroupMultiPartyPort F descDecoder sidDecoder
  let adv := dhMultiRealNetPort F descDecoder sidDecoder
  let iface := WordInterface.exec party adv
  let cP : iface.Channel := iface.channel (.inl (0, ⟨sid₀, .params⟩))
  let cA : iface.Channel := iface.channel (.inr (.inr (.inr (.inr ⟨sid₀, .leak 0⟩))))
  let encP := encSilentOption (encSum F.encDesc encBits)
  let encA := encSum encP (encSum (encSilentOption F.encDesc)
    (encSum (encSilentOption encBits) (encSilentOption encBits)))
  have : Finite iface.Channel := iface.finite
  have hpartyR : party.reply = encP := DFunLike.ext _ _ fun r => by
    simp [party, encP, keGroupMultiPartyPort_reply, keGroupPartyPort_reply]
  have hadvR : adv.reply = encA := DFunLike.ext _ _ fun r => by
    rcases r with (_ | (_ | _)) | (_ | ((_ | _) | (_ | _))) <;>
      simp [adv, encA, encP, WordPort.sum, keGroupMultiPartyPort_reply, keGroupPartyPort_reply,
        dhMultiRawNetPort_reply, duplexPartyPort_reply, duplexBackdoorPort_reply]
  have _ : ComputableInPolyTime party.replyDecoder.decode encBits encP :=
    hpartyR ▸ party.replyDecoder.computableInPolyTime
  have _ : ComputableInPolyTime adv.replyDecoder.decode encBits encA :=
    hadvR ▸ adv.replyDecoder.computableInPolyTime
  have _ : ComputableInPolyTime (dhCheckNetExtract F) encA (encSilentOption encBits) := by
    realize_ppt [dhCheckNetExtract]
  refine IsOraclePPTOn.of_eq (f := fun e : EnvParam => do
    let r0 ← party.replyDecoder.decode <$> (List.take e.replyBound <$>
      ProbOracleComp.query (cP, party.query (0, ⟨sid₀, .params⟩)))
    match r0 with
    | none => pure false
    | some s0 => match s0 with
      | .inr _ => pure false
      | .inl d =>
        let _ ← List.take e.replyBound <$> ProbOracleComp.query (cP, party.query (0, ⟨sid₀, .key⟩))
        let _ ← List.take e.replyBound <$> ProbOracleComp.query (cP, party.query (1, ⟨sid₀, .key⟩))
        let ru ← adv.replyDecoder.decode <$> (List.take e.replyBound <$>
          ProbOracleComp.query (cA, adv.query (.inr (.inr (.inr ⟨sid₀, .leak 0⟩)))))
        let rv ← adv.replyDecoder.decode <$> (List.take e.replyBound <$>
          ProbOracleComp.query (cA, adv.query (.inr (.inr (.inr ⟨sid₀, .leak 1⟩)))))
        let _ ← List.take e.replyBound <$>
          ProbOracleComp.query (cA, adv.query (.inr (.inr (.inr ⟨sid₀, .release 0⟩))))
        let rk ← party.replyDecoder.decode <$> (List.take e.replyBound <$>
          ProbOracleComp.query (cP, party.query (1, ⟨sid₀, .key⟩)))
        pure <| match dhCheckNetExtract F ru with
          | none => false
          | some u => match dhCheckNetExtract F rv with
            | none => false
            | some v => match rk with
              | none => false
              | some sk => match sk with
                | .inl _ => false
                | .inr k => check d u v k)
    (by realize_ppt) fun e => ?_
  dsimp only [dhMultiKeyCheckEnv, queryParty, queryAdv]
  simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
    WordInterface.lowerQuery]
  refine congrArg (Bind.bind _) (funext fun r0 => ?_)
  rcases r0 with _ | (d | _) <;> try rfl
  simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, WordInterface.lowerQuery]
  refine (bind_map_left _ _ _).trans (congrArg (Bind.bind _) (funext fun _ =>
    (bind_map_left _ _ _).trans (congrArg (Bind.bind _) (funext fun _ =>
      congrArg (Bind.bind _) (funext fun ru => congrArg (Bind.bind _) (funext fun rv =>
        (bind_map_left _ _ _).trans (congrArg (Bind.bind _) (funext fun _ =>
          congrArg (Bind.bind _) (funext fun rk => by
            rcases ru with _ | (_ | (_ | (_ | u))) <;> rcases rv with _ | (_ | (_ | (_ | v))) <;>
              rcases rk with _ | (_ | k) <;> rfl)))))))))

/-- Refutes any `ConcreteWitness` over `dhMultiConcreteSource` for `dummyAdversary` uniformly
across all simulators `S`, resource maps `Φ`, error functions `ε`, and target reply floors
`minCap₂` along one `FullRuntimeBudget.IsPolynomial` schedule `budget` (whose `replyCap` covers
both `minCap₁` and `dhMultiDummyReplyCap`), whenever a polynomial-time computable `check` accepts
valid DH triples and uniquely identifies keys on `(gen κ).eval.support` with
`ε κ (budget κ) + E[1 / |G|] < 1`. Callers should choose `(descBits, elemBits)` bounding
`(F.encDesc d).length` and `(F.encode d x).length` across `(gen κ).eval.support` so
`dhMultiConcreteSource` covers every honest `C = ∅` wire reply. -/
theorem not_dhMulti_concreteWitness_of_check (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (gen : ℕ → ProbComp F.Desc) (sid₀ : SID)
    (check : F.Desc → List Bool → List Bool → List Bool → Bool)
    (hcheck : ComputableInPolyTime (fun x : F.Desc × List Bool × List Bool × List Bool =>
      check x.1 x.2.1 x.2.2.1 x.2.2.2) (encDhTripleInput F) encBool)
    {descBits elemBits minCap₁ : ℕ → ℕ}
    (hdesc : PolynomiallyBounded descBits) (helem : PolynomiallyBounded elemBits)
    (hminCap : PolynomiallyBounded minCap₁) :
    ∃ budget : ℕ → Computational.FullRuntimeBudget,
      Computational.FullRuntimeBudget.IsPolynomial budget ∧
      (∀ κ, max (minCap₁ κ) (dhMultiDummyReplyCap (descBits κ) (elemBits κ)) ≤
        (budget κ).replyCap) ∧
      ∀ {minCap₂ : ℕ → ℕ}
        (S : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
          (KeMultiBackdoor SID) (KeGroupStatus F) (DhMultiRealQ SID) (DhMultiRealR F))
        (Φ : ℕ → Computational.FullRuntimeBudget → Computational.RuntimeBudget)
        (ε : ℕ → Computational.FullRuntimeBudget → NNReal) (κ : ℕ),
        (∀ d ∈ (gen κ).eval.support, ∀ a b : ZMod (F.order d),
          check d (F.encode d (a • F.generator d)) (F.encode d (b • F.generator d))
            (F.encode d ((a * b) • F.generator d)) = true) →
        (∀ d ∈ (gen κ).eval.support, ∀ u v w₁ w₂,
          check d u v w₁ = true → check d u v w₂ = true → w₁ = w₂) →
        ε κ (budget κ) + (∑' d : F.Desc, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal < 1 →
        ¬ Computational.ConcreteWitness
          (dhMultiConcreteSource F descDecoder sidDecoder
            (dhMultiRealNetPort F descDecoder sidDecoder) descBits elemBits minCap₁)
          (dhMultiConcreteTarget F descDecoder sidDecoder
            (dhMultiRealNetPort F descDecoder sidDecoder) minCap₂)
          (dhMultiReal F gen SID) (fkeGroupMulti F gen SID).toProtocol
          (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)) S Φ ε := by
  let draw : Computational.Sampler := fun _ => pure []
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.const (encIn := encUnary) (encOut := encBits) []).isPPTOn
  have hEnvPPT := isPPT_dhMultiKeyCheckEnv F descDecoder sidDecoder sid₀ check hcheck
  have hdummyP := polynomiallyBounded_dhMultiDummyReplyCap hdesc helem
  obtain ⟨budget, hpoly, hcap, hct⟩ :=
    dhMultiConcreteSource_admits_polyFullRuntimeSchedule F descDecoder sidDecoder
      hdesc helem hminCap hdummyP
      (dhMultiSource_eligible_dummy F descDecoder sidDecoder).1 hEnvPPT
      (dhMultiSource_tests_dummy F descDecoder sidDecoder ∅ hEnvPPT).2 hdraw
      (fun _ κ => dhMultiNetReplyBounded_dummy F descDecoder sidDecoder (descBits κ) (elemBits κ) κ)
  refine ⟨budget, hpoly, fun κ => (le_max_left _ _).trans (hcap κ),
    fun {minCap₂} S Φ ε κ hreal huniq hε => ?_⟩
  refine Computational.ConcreteWitness.not_of_lt κ (budget κ) ∅
    (dhMultiKeyCheckEnv F SID sid₀ check) draw (hct κ) ?_
  simpa only [Computational.sampled, draw, ProbComp.eval_pure, PMF.pure_bind, ucDummyGame,
      ucGame] using
    lt_advantage_of_succProbability
      (succProbability_ucDummyGame_dhMultiReal_keyCheck_eq_one F gen SID sid₀ check [] κ hreal)
      (succProbability_ucGame_fkeGroupMulti_keyCheck_le F gen SID sid₀ S check [] κ huniq) hε

/-- Refutes `ConcreteEmulates` on `dhMultiConcreteSource` whenever `check` is computable in
polynomial time, accepts valid DH triples, and uniquely identifies keys on `(gen κ).eval.support`
with `ε κ (budget κ) + E[1 / |G|] < 1`. Callers should choose `(descBits, elemBits)` bounding
`(F.encDesc d).length` and `(F.encode d x).length` across `(gen κ).eval.support`. -/
theorem not_dhMulti_concreteEmulates_of_check (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (gen : ℕ → ProbComp F.Desc) (sid₀ : SID)
    (check : F.Desc → List Bool → List Bool → List Bool → Bool)
    (hcheck : ComputableInPolyTime (fun x : F.Desc × List Bool × List Bool × List Bool =>
      check x.1 x.2.1 x.2.2.1 x.2.2.2) (encDhTripleInput F) encBool)
    {descBits elemBits minCap₁ minCap₂ : ℕ → ℕ}
    (hdesc : PolynomiallyBounded descBits) (helem : PolynomiallyBounded elemBits)
    (hminCap : PolynomiallyBounded minCap₁)
    (Φ : ℕ → Computational.FullRuntimeBudget → Computational.RuntimeBudget)
    (ε : ℕ → Computational.FullRuntimeBudget → NNReal)
    (hbreak : ∀ budget : ℕ → Computational.FullRuntimeBudget,
      Computational.FullRuntimeBudget.IsPolynomial budget →
      (∀ κ, max (minCap₁ κ) (dhMultiDummyReplyCap (descBits κ) (elemBits κ)) ≤
        (budget κ).replyCap) →
      ∃ κ,
        (∀ d ∈ (gen κ).eval.support, ∀ a b : ZMod (F.order d),
          check d (F.encode d (a • F.generator d)) (F.encode d (b • F.generator d))
            (F.encode d ((a * b) • F.generator d)) = true) ∧
        (∀ d ∈ (gen κ).eval.support, ∀ u v w₁ w₂,
          check d u v w₁ = true → check d u v w₂ = true → w₁ = w₂) ∧
        ε κ (budget κ) + (∑' d : F.Desc, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal < 1) :
    ¬ Computational.ConcreteEmulates
      (dhMultiConcreteSource F descDecoder sidDecoder
        (dhMultiRealNetPort F descDecoder sidDecoder) descBits elemBits minCap₁)
      (dhMultiConcreteTarget F descDecoder sidDecoder
        (dhMultiRealNetPort F descDecoder sidDecoder) minCap₂)
      (dhMultiReal F gen SID) (fkeGroupMulti F gen SID).toProtocol Φ ε := by
  intro hEm
  obtain ⟨S, hS⟩ := hEm (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F))
    (dhMultiSource_eligible_dummy F descDecoder sidDecoder)
  obtain ⟨budget, hpoly, hcap, hnot⟩ := not_dhMulti_concreteWitness_of_check F descDecoder
    sidDecoder gen sid₀ check hcheck hdesc helem hminCap
  obtain ⟨κ, hreal, huniq, hε⟩ := hbreak budget hpoly hcap
  exact hnot S Φ ε κ hreal huniq hε hS

end Cslib.Crypto.Protocols.UC
