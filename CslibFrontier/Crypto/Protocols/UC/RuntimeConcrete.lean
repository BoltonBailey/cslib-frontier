/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Protocols.UC.ComputationalConcrete
public import CslibFrontier.Crypto.Protocols.UC.ConcreteSecurity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryBounds
import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Finite-control multi-tape PTM runtime budgets and sharpness for concrete UC

Instantiates `CslibFrontier.Crypto.Protocols.UC.ConcreteSecurity` with concrete finite-control
multi-tape probabilistic Turing-machine runtime budgets (`RuntimeBudget`):

* `RuntimeBudget`, `WithinEnvControlTime`, `WithinStageEnvControlTime`,
  `WithinSamplerControlTime`, `WithinRuntime`: explicit `(tapes, states, steps)`
  `StageControlBudget`s for the lowered UC environment and auxiliary-input sampler, paired with
  `replyCap` and `auxLen`, plus zero-state rejection.
* `FullRuntimeBudget`, `WithinAdvControlTime`, `WithinFullRuntime`,
  `exists_polyFullRuntimeSchedule`, `WithinAdvControlTime.exists_queryBounded_step`,
  `exists_queryBounded_exec_of_withinFullRuntime`: adversary-budgeted extension tracking a
  finite-control `StageControlBudget` for the adversary `A` alongside `(Z, draw)`, with uniform
  strict-PPT schedule extraction and execution-level query-bounded absorbed extraction.
* `exists_polyRuntimeSchedule`: uniform strict-PPT schedule extraction from `Environment.IsPPT`
  and `IsPPTOn encUnary encBits` for any polynomially bounded reply-cap floor.
* `exists_queryBounded_stageControl_of_withinEnv`,
  `exists_queryBounded_equiv_of_withinEnvControlTime`,
  `exists_queryAndReqBounded_equiv_of_withinEnvControlTime`: concrete halting-step to query-bounded
  (and normalized request-length-bounded) equivalent extraction (`≤ 2 * b.steps` total calls and
  `≤ b.steps` external oracle queries), preserving `WithinStageEnvControlTime` on the extracted
  environment.
* `ConcreteProfile.ofRuntime`, `ConcreteWitness.toWitness_runtime`,
  `ConcreteEmulates.toEmulatesOn_runtime`: environment-and-sampler runtime-indexed profiles and
  asymptotic recovery (valid for fixed/uniformly-bounded-adversary profiles or `A`-independent
  statistical bounds).
* `ConcreteProfile.ofFullRuntime`, `ConcreteWitness.toWitness_fullRuntime`,
  `ConcreteEmulates.toEmulatesOn_fullRuntime`: adversary-budgeted runtime-indexed profiles and
  asymptotic recovery over strict-PPT adversary classes such as `Profile.all` when `minCap κ`
  uniformly (independently of `A`) bounds encoded `execMachine` replies (both real
  `execMachine X A` and ideal `execMachine F S`, covering control replies alongside party and
  routed-network replies) across all `p`-admitted tests (e.g., bounded-reply control ports or
  profiles enforcing a uniform `≤ minCap κ` bound such as `ExecReplyBoundedOn ... (minCap κ)`;
  existential per-`(A, C, Z)` `ReplyCap` profiles such as `Profile.withAdversaryCap` and
  `Profile.execCut` do not suffice over unbounded-reply control ports).
* `exists_runtime_concreteWitness_sharpness`: parameterized `< 1` exact-sharpness and input-reading
  non-vacuity witness (with `budget` uniform over `(b, num)`) matching upper bound
  `(num : ℝ≥0) / 2 ^ b < 1` against refutations of every strictly tighter `ConcreteWitness` /
  `ConcreteEmulates` bound and asymptotic `Witness` / `EmulatesOn` for every simulator.

## Model and scope

Original library infrastructure (no cited theorem) in this library's static-corruption,
fixed-party, single-session, pull-based UC word model (`#6043`, `#11047`); no equivalence to
interactive Turing machine UC (`[Canetti2020]`) is claimed. Under pointwise `ConcreteWitness` over
`RuntimeBudget` or `FullRuntimeBudget`, witness machines may vary with `(κ, b)` and
`(tapes, states)` explicitly record machine dimensions (`#5285`), while asymptotic recovery
quantifies over uniform `IsPolynomial` schedules with fixed `(tapes, states)`.

`RuntimeBudget`, `ConcreteProfile.ofRuntime`, and `ConcreteEmulates.toEmulatesOn_runtime` bound
only the environment and auxiliary-input sampler `(Z, draw)` and do not constrain the adversary `A`
by the concrete budget. Consequently, `ConcreteEmulates` over `ConcreteProfile.ofRuntime` with a
single `A`-independent negligible error surface `ε` is satisfiable only for fixed-adversary or
uniformly adversary-bounded profiles or `A`-independent statistical bounds (such as zero-error or
query-count-independent protocols). For computational or query-bounded protocols over unrestricted
strict-PPT adversary classes such as `Profile.all`, use `FullRuntimeBudget`,
`ConcreteProfile.ofFullRuntime`, and `ConcreteEmulates.toEmulatesOn_fullRuntime` so the error
surface depends on `A`'s finite-control runtime budget as well as `(Z, draw)`, provided
`minCap κ` uniformly (independently of `A`) bounds encoded `execMachine` replies at
`WordInterface.exec party control` (in both real `execMachine X A` and ideal `execMachine F S`
executions, covering control replies alongside party and routed-network replies) across all
`p`-admitted tests (e.g., control ports whose encoded replies fit in `minCap κ`, or profiles
`p` enforcing a uniform `≤ minCap κ` bound such as `ExecReplyBoundedOn ... (minCap κ)`). Because
`p.tester` does not receive `b.replyCap` and `ofFullRuntime.tester` enforces only
`minCap κ ≤ b.replyCap`, `p` cannot substitute for `minCap`; over unbounded-reply control ports,
existential per-`(A, C, Z)` `ReplyCap` profiles (`Profile.withAdversaryCap`, `Profile.execCut`)
do not suffice.

## Main definitions

* `Cslib.Crypto.Protocols.UC.Computational.RuntimeBudget`,
  `Cslib.Crypto.Protocols.UC.Computational.RuntimeBudget.IsPolynomial`,
  `Cslib.Crypto.Protocols.UC.Computational.FullRuntimeBudget`,
  `Cslib.Crypto.Protocols.UC.Computational.FullRuntimeBudget.IsPolynomial`: finite-control runtime
  budgets (environment-sampler only, and adversary-plus-environment-sampler) and polynomial
  schedules.
* `Cslib.Crypto.Protocols.UC.Computational.WithinEnvControlTime`,
  `Cslib.Crypto.Protocols.UC.Computational.WithinStageEnvControlTime`,
  `Cslib.Crypto.Protocols.UC.Computational.WithinSamplerControlTime`,
  `Cslib.Crypto.Protocols.UC.Computational.WithinRuntime`,
  `Cslib.Crypto.Protocols.UC.Computational.WithinAdvControlTime`,
  `Cslib.Crypto.Protocols.UC.Computational.WithinFullRuntime`: concrete finite-control halting-time
  admissibility predicates.
* `Cslib.Crypto.Protocols.UC.Computational.ConcreteProfile.ofRuntime`,
  `Cslib.Crypto.Protocols.UC.Computational.ConcreteProfile.ofFullRuntime`: `RuntimeBudget`-indexed
  and `FullRuntimeBudget`-indexed profile constructors.

## Main results

* `Cslib.Crypto.Protocols.UC.Computational.not_withinEnvControlTime_zero_states`,
  `Cslib.Crypto.Protocols.UC.Computational.not_withinStageEnvControlTime_zero_states`,
  `Cslib.Crypto.Protocols.UC.Computational.not_withinSamplerControlTime_zero_states`,
  `Cslib.Crypto.Protocols.UC.Computational.not_withinAdvControlTime_zero_states`: zero-state
  rejection certifying non-triviality of finite-control machine dimensions.
* `Cslib.Crypto.Protocols.UC.Computational.exists_polyRuntimeSchedule`,
  `Cslib.Crypto.Protocols.UC.Computational.exists_polyFullRuntimeSchedule`: uniform strict-PPT
  schedule extraction over `RuntimeBudget.IsPolynomial` and `FullRuntimeBudget.IsPolynomial`.
* `Cslib.Crypto.Protocols.UC.Computational.exists_queryBounded_stageControl_of_withinEnv`,
  `Cslib.Crypto.Protocols.UC.Computational.exists_queryBounded_equiv_of_withinEnvControlTime`,
  `Cslib.Crypto.Protocols.UC.Computational.WithinAdvControlTime.exists_queryBounded_step`,
  `Cslib.Crypto.Protocols.UC.Computational.exists_queryBounded_exec_of_withinFullRuntime`:
  concrete halting-step to query-bounded equivalent extraction for environments, adversaries, and
  full executions.
* `Cslib.Crypto.Protocols.UC.Computational.exists_queryAndReqBounded_equiv_of_withinEnvControlTime`:
  concrete halting-step to query-bounded and normalized request-length-bounded equivalent
  extraction for environments.
* `Cslib.Crypto.Protocols.UC.Computational.ConcreteWitness.toWitness_runtime`,
  `Cslib.Crypto.Protocols.UC.Computational.ConcreteEmulates.toEmulatesOn_runtime`,
  `Cslib.Crypto.Protocols.UC.Computational.ConcreteWitness.toWitness_fullRuntime`,
  `Cslib.Crypto.Protocols.UC.Computational.ConcreteEmulates.toEmulatesOn_fullRuntime`: concrete
  runtime-to-asymptotic recovery to `UC.Computational.Witness` and `EmulatesOn`.
* `Cslib.Crypto.Protocols.UC.Computational.exists_runtime_concreteWitness_sharpness`: parameterized
  `< 1` exact-sharpness and input-reading non-vacuity witness matching upper bound
  `(num : ℝ≥0) / 2 ^ b < 1` against refutations of every strictly tighter `ConcreteWitness` /
  `ConcreteEmulates` bound and asymptotic `Witness` / `EmulatesOn`.
* `Cslib.Crypto.Protocols.UC.Computational.exists_withinStageEnvControlTime_witness`: concrete
  non-vacuity witness exhibiting a non-constant extracted environment satisfying
  `WithinStageEnvControlTime` along a `RuntimeBudget.IsPolynomial` schedule with
  `κ + 1 ≤ (budget κ).auxLen`, attaining advantage `1 / 2` on `true :: List.replicate κ true` and
  `0` on `false :: List.replicate κ true`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: context for UC emulation and
  composition.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Sections 3.1,
  3.11: concrete security and resource-mapping reductions.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Computational

open Cslib.Crypto Cslib.Probability _root_.Turing _root_.Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Finite-control multi-tape PTM runtime budgets (`RuntimeBudget`) -/

/-- Concrete finite-control runtime budget for a UC environment–sampler pair `(Z, draw)` at one
security parameter `κ`. -/
structure RuntimeBudget where
  /-- Finite-control oracle-PTM budget `(tapes, states, steps)` for the lowered environment `Z`. -/
  env : StageControlBudget
  /-- Finite-control closed-PTM budget `(tapes, states, steps)` for the sampler `draw`. -/
  sampler : StageControlBudget
  /-- Reply-prefix truncation cap `EnvParam.replyBound` covered by `env.steps`. -/
  replyCap : ℕ
  /-- Upper bound on auxiliary-input word lengths emitted by `draw κ`. -/
  auxLen : ℕ
  deriving DecidableEq

/-- A schedule `budget : ℕ → RuntimeBudget` is polynomial when `env` and `sampler` satisfy
`StageControlBudget.IsPolynomial`, and `replyCap` and `auxLen` are polynomially bounded. -/
structure RuntimeBudget.IsPolynomial (budget : ℕ → RuntimeBudget) : Prop where
  /-- Environment finite-control budget is polynomial. -/
  env_poly : StageControlBudget.IsPolynomial fun κ => (budget κ).env
  /-- Sampler finite-control budget is polynomial. -/
  sampler_poly : StageControlBudget.IsPolynomial fun κ => (budget κ).sampler
  /-- Reply-prefix truncation cap is polynomially bounded. -/
  replyCap_poly : PolynomiallyBounded fun κ => (budget κ).replyCap
  /-- Auxiliary-input word length bound is polynomially bounded. -/
  auxLen_poly : PolynomiallyBounded fun κ => (budget κ).auxLen

/-- Concrete finite-control halting-time admissibility for a UC environment `Z` at `(κ, replyCap,
auxLen, b)`: one finite-control oracle `MultiTapePTM` using at most `b.tapes` work tapes and
`b.states` control states realizes lowered `Z` on `encEnvParam` with some halting schedule `T`
satisfying `T ⟨κ, rc, z⟩ ≤ b.steps` for all `rc ≤ replyCap` and `z.length ≤ auxLen`.

As in `Game.WithinControlTimeUpTo`, `(b.tapes, b.states)` explicitly record machine dimensions
(`#5285`), while asymptotic recovery quantifies over uniform `RuntimeBudget.IsPolynomial` schedules
with fixed `(tapes, states)`. -/
@[expose] def WithinEnvControlTime {n : ℕ} {I O Q R : Type}
    (party : WordPort (Fin n × I) (Option O)) (control : WordPort Q R)
    (κ replyCap auxLen : ℕ) (b : StageControlBudget) (Z : Environment n I O Q R) : Prop :=
  ∃ (T : EnvParam → ℕ) (k : ℕ) (Control : Type) (_ : Finite Control)
    (M : Turing.MultiTapePTM k Bool Control (WordInterface.exec party control).Channel),
    k ≤ b.tapes ∧ Nat.card Control ≤ b.states ∧
    (∀ rc ≤ replyCap, ∀ z : List Bool, z.length ≤ auxLen → T ⟨κ, rc, z⟩ ≤ b.steps) ∧
    ∀ e (State : Type)
      (oracle : (WordInterface.exec party control).Channel × List Bool →
        StateT State PMF (List Bool)) s,
      ProbOracleComp.runWith oracle
        (encBool <$> ProbOracleComp.lowerWith (WordInterface.exec party control) e.replyBound
          (Z e.secParam e.aux)) s =
        ProbOracleComp.runWith oracle (M.runOracle (T e) (encEnvParam e)) s ∧
      ∀ final ∈ (ProbOracleComp.runWith oracle
          (M.runOracleConfigFrom (T e) (M.initialConfig (encEnvParam e))) s).support,
        final.1.tapes.state = none

/-- Concrete finite-control halting-time admissibility for an auxiliary-input sampler `draw` at
`(κ, b)`: one finite-control closed `MultiTapePTM` using at most `b.tapes` work tapes and
`b.states` control states realizes `draw` on `encUnary` within a halting schedule `T` satisfying
`T κ ≤ b.steps`. -/
@[expose] def WithinSamplerControlTime (κ : ℕ) (b : StageControlBudget) (draw : Sampler) : Prop :=
  ∃ T : ℕ → ℕ, T κ ≤ b.steps ∧
    ComputesInControlTimeOn encUnary encBits b.tapes b.states T draw

/-- Joint concrete finite-control runtime admissibility for a UC environment–sampler pair
`(Z, draw)` at `(κ, b)`. -/
@[expose] def WithinRuntime {n : ℕ} {I O Q R : Type}
    (party : WordPort (Fin n × I) (Option O)) (control : WordPort Q R)
    (κ : ℕ) (b : RuntimeBudget) (Z : Environment n I O Q R) (draw : Sampler) : Prop :=
  WithinEnvControlTime party control κ b.replyCap b.auxLen b.env Z ∧
    WithinSamplerControlTime κ b.sampler draw ∧
    WithinAuxLen κ b.auxLen draw

/-- Zero control states cannot satisfy `WithinEnvControlTime`. -/
theorem not_withinEnvControlTime_zero_states {n : ℕ} {I O Q R : Type}
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {κ replyCap auxLen tapes steps : ℕ} {Z : Environment n I O Q R} :
    ¬ WithinEnvControlTime party control κ replyCap auxLen ⟨tapes, 0, steps⟩ Z := by
  rintro ⟨_, _, Control, _, M, _, hcard, _, _⟩
  have : Nonempty Control := ⟨M.initial⟩
  have hpos : 0 < Nat.card Control := Nat.card_pos
  dsimp only at hcard
  omega

/-- Single-stage concrete finite-control halting-time admissibility for an extracted environment
`Z'` at `(κ, rc, auxLen, b)`: one finite-control oracle `MultiTapePTM` using at most `b.tapes`
work tapes and `b.states` control states realizes `Z' κ z` within `b.steps` halted steps on
`encEnvParam ⟨κ, rc, z⟩` for every `z.length ≤ auxLen`. -/
@[expose] def WithinStageEnvControlTime {n : ℕ} {I O Q R : Type}
    (party : WordPort (Fin n × I) (Option O)) (control : WordPort Q R)
    (κ rc auxLen : ℕ) (b : StageControlBudget) (Z' : Environment n I O Q R) : Prop :=
  ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
    (M : Turing.MultiTapePTM k Bool Control (WordInterface.exec party control).Channel),
    k ≤ b.tapes ∧ Nat.card Control ≤ b.states ∧
    ∀ z : List Bool, z.length ≤ auxLen →
      ∀ (State : Type)
        (oracle : (q : (Fin n × I) ⊕ Q) → StateT State PMF (execSpec n I O Q R q)) (s : State),
        ProbOracleComp.runWith oracle (encBool <$> Z' κ z) s =
          ProbOracleComp.runWith ((WordInterface.exec party control).encodeOracle oracle)
            (M.runOracle b.steps (encEnvParam ⟨κ, rc, z⟩)) s ∧
        ∀ final ∈ (ProbOracleComp.runWith ((WordInterface.exec party control).encodeOracle oracle)
            (M.runOracleConfigFrom b.steps (M.initialConfig (encEnvParam ⟨κ, rc, z⟩)))
              s).support,
          final.1.tapes.state = none

/-- Zero control states cannot satisfy `WithinStageEnvControlTime`. -/
theorem not_withinStageEnvControlTime_zero_states {n : ℕ} {I O Q R : Type}
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {κ rc auxLen tapes steps : ℕ} {Z' : Environment n I O Q R} :
    ¬ WithinStageEnvControlTime party control κ rc auxLen ⟨tapes, 0, steps⟩ Z' := by
  rintro ⟨_, Control, _, M, _, hcard, _⟩
  have : Nonempty Control := ⟨M.initial⟩
  have hpos : 0 < Nat.card Control := Nat.card_pos
  dsimp only at hcard
  omega

/-- Zero control states cannot satisfy `WithinSamplerControlTime`. -/
theorem not_withinSamplerControlTime_zero_states {κ tapes steps : ℕ} {draw : Sampler} :
    ¬ WithinSamplerControlTime κ ⟨tapes, 0, steps⟩ draw := by
  rintro ⟨_, _, hctrl⟩
  exact not_computesInControlTimeOn_zero_states hctrl

/-- **Uniform strict-PPT runtime schedule extraction:** every strict-PPT environment `Z` and
strict-PPT auxiliary-input sampler `draw`, paired with any polynomially bounded reply-cap schedule
`cap`, admit a `RuntimeBudget.IsPolynomial` schedule satisfying `cap κ ≤ (budget κ).replyCap` and
`WithinRuntime` at every security parameter `κ`. -/
theorem exists_polyRuntimeSchedule {n : ℕ} {I O Q R : Type}
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {Z : Environment n I O Q R} {draw : Sampler}
    (hZ : Z.IsPPT party control) (hdraw : IsPPTOn encUnary encBits draw)
    (cap : ℕ → ℕ) (hcap : PolynomiallyBounded cap) :
    ∃ budget : ℕ → RuntimeBudget,
      RuntimeBudget.IsPolynomial budget ∧
      (∀ κ, cap κ ≤ (budget κ).replyCap) ∧
      (∀ κ, WithinRuntime party control κ (budget κ) Z draw) := by
  obtain ⟨tS, htS, kS, StateS, hfinS, MS, hMS⟩ :=
    isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hdraw
  obtain ⟨cS, dS, hleS⟩ := htS.exists_le
  let TS : ℕ → ℕ := fun κ => cS * (κ + 1) ^ dS
  have hTS_poly : PolynomiallyBounded TS :=
    (PolynomiallyBounded.const cS).mul ((PolynomiallyBounded.id.add (.const 1)).pow dS)
  have hS_ctrl : ComputesInControlTimeOn encUnary encBits kS (Nat.card StateS) tS draw :=
    ⟨kS, StateS, hfinS, MS, le_rfl, le_rfl, hMS⟩
  have hS_comp : ComputesInTimeOn encUnary encBits tS draw := hS_ctrl.computesInTimeOn
  obtain ⟨tZ, htZ, _, kZ, ControlZ, hfinZ, MZ, hMZ⟩ :=
    isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp hZ
  obtain ⟨cZ, dZ, hleZ⟩ := htZ.exists_le
  let TZ : ℕ → ℕ := fun κ => cZ * (2 * κ + 2 * cap κ + TS κ + 3) ^ dZ
  have hTZ_poly : PolynomiallyBounded TZ :=
    (PolynomiallyBounded.const cZ).mul
      ((((((PolynomiallyBounded.const 2).mul .id).add
        ((PolynomiallyBounded.const 2).mul hcap)).add hTS_poly).add (.const 3)).pow dZ)
  let budget : ℕ → RuntimeBudget := fun κ =>
    ⟨⟨kZ, Nat.card ControlZ, TZ κ⟩, ⟨kS, Nat.card StateS, TS κ⟩, cap κ, TS κ⟩
  refine ⟨budget, ⟨⟨fun _ => rfl, fun _ => rfl, hTZ_poly⟩,
    ⟨fun _ => rfl, fun _ => rfl, hTS_poly⟩, hcap, hTS_poly⟩, fun _ => le_rfl, fun κ => ?_⟩
  have htS_le : tS κ ≤ TS κ := by
    simpa only [TS, encUnary_apply, List.length_replicate] using hleS κ
  refine ⟨⟨tZ, kZ, ControlZ, hfinZ, MZ, le_rfl, le_rfl, fun rc hrc z hz => ?_, hMZ⟩,
    ⟨tS, htS_le, hS_ctrl⟩, fun z hz => (hS_comp.length_le κ hz).trans htS_le⟩
  have hlen : (encEnvParam ⟨κ, rc, z⟩).length + 1 ≤ 2 * κ + 2 * cap κ + TS κ + 3 := by
    have hrc' : rc ≤ cap κ := hrc
    have hz' : z.length ≤ TS κ := hz
    enc_len [encEnvParam_apply, encEnvParamFields]
  exact (hleZ ⟨κ, rc, z⟩).trans (Nat.mul_le_mul_left cZ (Nat.pow_le_pow_left hlen dZ))

/-- Concrete finite-control runtime budget for a UC adversary-environment-sampler triple
`(A, Z, draw)` at one security parameter `κ`, extending `RuntimeBudget` with an explicit
finite-control budget `adv` for the adversary `A`. -/
structure FullRuntimeBudget extends RuntimeBudget where
  /-- Finite-control PTM budget `(tapes, states, steps)` for the adversary `A`. -/
  adv : StageControlBudget
  deriving DecidableEq

/-- A schedule `budget : ℕ → FullRuntimeBudget` is polynomial when its `RuntimeBudget` schedule
for `(Z, draw)` satisfies `RuntimeBudget.IsPolynomial` and its adversary budget schedule satisfies
`StageControlBudget.IsPolynomial`. -/
structure FullRuntimeBudget.IsPolynomial (budget : ℕ → FullRuntimeBudget) : Prop where
  /-- Environment, sampler, reply-cap, and auxiliary-input schedule is polynomial. -/
  runtime_poly : RuntimeBudget.IsPolynomial fun κ => (budget κ).toRuntimeBudget
  /-- Adversary finite-control budget is polynomial. -/
  adv_poly : StageControlBudget.IsPolynomial fun κ => (budget κ).adv

/-- Concrete finite-control halting-time admissibility for a UC adversary `A` at
`(κ, replyCap, reqCap, envSteps, b)`: one `StateCodec` for `A`, one closed finite-control
`MultiTapePTM` realizing encoded initialization within `b` (`tapes, states, steps`) and initial
encoded state cap `initCap`, one additive encoded-state growth cap `growthCap` for requests of
length `≤ reqCap` and routed-network replies truncated to `≤ replyCap`, and one oracle
finite-control `MultiTapePTM` realizing `wordHandle` within `b` (`tapes, states, steps`) for all
`rc ≤ replyCap`, `C : Finset (Fin n)`, request words `req.length ≤ reqCap`, and encoded states
`st.length ≤ initCap + envSteps * growthCap`. -/
@[expose] def WithinAdvControlTime {n : ℕ} {I O NQ NR Q R : Type}
    (net : WordPort (RoutedNetQ n I NQ) (RoutedNetR O NR)) (control : WordPort Q R)
    (κ replyCap reqCap envSteps : ℕ) (b : StageControlBudget)
    (A : ExecAdversary n I O NQ NR Q R) : Prop :=
  ∃ (codec : StateCodec A)
    (TInit : PPTParam n → ℕ) (initCap growthCap : ℕ)
    (THandle : PPTParam n × ((WordInterface.net control).Channel × List Bool) × List Bool → ℕ)
    (k : ℕ) (Control : Type) (_ : Finite Control)
    (M : Turing.MultiTapePTM k Bool Control (WordInterface.net net).Channel),
    ComputesInControlTimeOn (encPPTParam n) encBits b.tapes b.states TInit
      (fun p => (codec p.secParam p.corrupted).enc <$> (A p.secParam p.corrupted).init) ∧
    (∀ rc ≤ replyCap, ∀ C : Finset (Fin n),
      TInit ⟨κ, rc, C⟩ ≤ b.steps ∧ TInit ⟨κ, rc, C⟩ ≤ initCap) ∧
    (∀ rc ≤ replyCap, ∀ C : Finset (Fin n), ∀ ch req, req.length ≤ reqCap →
      ∀ s : (A κ C).State,
      ∀ res ∈ OracleComp.support
        (wordHandle A (WordInterface.net net) (WordInterface.net control) codec
          ⟨κ, rc, C⟩ (ch, req) ((codec κ C).enc s)),
        res.2.length ≤ ((codec κ C).enc s).length + growthCap) ∧
    k ≤ b.tapes ∧ Nat.card Control ≤ b.states ∧
    (∀ rc ≤ replyCap, ∀ C : Finset (Fin n), ∀ ch req st,
      req.length ≤ reqCap → st.length ≤ initCap + envSteps * growthCap →
      THandle (⟨κ, rc, C⟩, (ch, req), st) ≤ b.steps) ∧
    ∀ (p : PPTParam n) (req : (WordInterface.net control).Channel × List Bool) (st : List Bool)
      (State : Type)
      (oracle : (WordInterface.net net).Channel × List Bool → StateT State PMF (List Bool)) s,
      ProbOracleComp.runWith oracle
        (encProd encBits encBits <$>
          wordHandle A (WordInterface.net net) (WordInterface.net control) codec p req st) s =
        ProbOracleComp.runWith oracle
          (M.runOracle (THandle (p, req, st))
            (encHandlerCall (encPPTParam n)
              (encFinite (WordInterface.net control).Channel) encBits (p, req, st))) s ∧
      ∀ final ∈ (ProbOracleComp.runWith oracle
          (M.runOracleConfigFrom (THandle (p, req, st))
            (M.initialConfig (encHandlerCall (encPPTParam n)
              (encFinite (WordInterface.net control).Channel) encBits (p, req, st)))) s).support,
        final.1.tapes.state = none

/-- Joint concrete finite-control runtime admissibility for a UC adversary-environment-sampler
triple `(A, Z, draw)` at `(κ, b)`. -/
@[expose] def WithinFullRuntime {n : ℕ} {I O NQ NR Q R : Type}
    (party : WordPort (Fin n × I) (Option O))
    (net : WordPort (RoutedNetQ n I NQ) (RoutedNetR O NR)) (control : WordPort Q R)
    (κ : ℕ) (b : FullRuntimeBudget)
    (A : ExecAdversary n I O NQ NR Q R)
    (Z : Environment n I O Q R) (draw : Sampler) : Prop :=
  WithinRuntime party control κ b.toRuntimeBudget Z draw ∧
    WithinAdvControlTime net control κ b.replyCap b.env.steps b.env.steps b.adv A

/-- Zero control states cannot satisfy `WithinAdvControlTime`. -/
theorem not_withinAdvControlTime_zero_states {n : ℕ} {I O NQ NR Q R : Type}
    {net : WordPort (RoutedNetQ n I NQ) (RoutedNetR O NR)} {control : WordPort Q R}
    {κ replyCap reqCap envSteps tapes steps : ℕ}
    {A : ExecAdversary n I O NQ NR Q R} :
    ¬ WithinAdvControlTime net control κ replyCap reqCap envSteps ⟨tapes, 0, steps⟩ A := by
  rintro ⟨_, _, _, _, _, _, _, _, _, hinit, _⟩
  exact not_computesInControlTimeOn_zero_states hinit

/-- **Uniform strict-PPT full-runtime schedule extraction:** every strict-PPT adversary `A`,
strict-PPT environment `Z`, and strict-PPT auxiliary-input sampler `draw`, paired with any
polynomially bounded reply-cap schedule `cap`, admit a `FullRuntimeBudget.IsPolynomial` schedule
satisfying `cap κ ≤ (budget κ).replyCap` and `WithinFullRuntime` at every security parameter
`κ`. -/
theorem exists_polyFullRuntimeSchedule {n : ℕ} {I O NQ NR Q R : Type}
    {party : WordPort (Fin n × I) (Option O)}
    {net : WordPort (RoutedNetQ n I NQ) (RoutedNetR O NR)} {control : WordPort Q R}
    {A : ExecAdversary n I O NQ NR Q R}
    {Z : Environment n I O Q R} {draw : Sampler}
    (hA : A.IsPPT net control) (hZ : Z.IsPPT party control) (hdraw : IsPPTOn encUnary encBits draw)
    (cap : ℕ → ℕ) (hcap : PolynomiallyBounded cap) :
    ∃ budget : ℕ → FullRuntimeBudget,
      FullRuntimeBudget.IsPolynomial budget ∧
      (∀ κ, cap κ ≤ (budget κ).replyCap) ∧
      (∀ κ, WithinFullRuntime party net control κ (budget κ) A Z draw) := by
  obtain ⟨rb, hrbP, hcapLe, hrun⟩ := exists_polyRuntimeSchedule hZ hdraw cap hcap
  obtain ⟨cert⟩ := hA
  obtain ⟨tI, htI, kI, StateI, hfinI, MI, hMI⟩ :=
    isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp cert.init
  obtain ⟨tH, htH, _, kH, ControlH, hfinH, MH, hMH⟩ :=
    isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp cert.handle
  obtain ⟨cI, dI, hleI⟩ := htI.exists_le
  obtain ⟨cG, dG, hleG⟩ := cert.growth_poly.exists_le
  obtain ⟨cH, dH, hleH⟩ := htH.exists_le
  let lp (κ : ℕ) := 2 * κ + 2 * (rb κ).replyCap + Nat.card (Finset (Fin n)) + 2
  let initCap (κ : ℕ) := cI * (lp κ + 1) ^ dI
  let growthCap (κ : ℕ) := cG * (2 * lp κ + (rb κ).env.steps + 3) ^ dG
  let lc (κ : ℕ) := 2 * lp κ + 4 * Nat.card (WordInterface.net control).Channel +
    2 * (rb κ).env.steps + (initCap κ + (rb κ).env.steps * growthCap κ) + 8
  let handleCap (κ : ℕ) := cH * (lc κ + 1) ^ dH
  have hlp : PolynomiallyBounded lp := ((((PolynomiallyBounded.const 2).mul .id).add
    ((PolynomiallyBounded.const 2).mul hrbP.replyCap_poly)).add (.const _)).add (.const 2)
  have hinitP : PolynomiallyBounded initCap :=
    (PolynomiallyBounded.const cI).mul ((hlp.add (.const 1)).pow dI)
  have hgrowthP : PolynomiallyBounded growthCap := (PolynomiallyBounded.const cG).mul
    (((((PolynomiallyBounded.const 2).mul hlp).add hrbP.env_poly.steps_poly).add
      (.const 3)).pow dG)
  have hlc : PolynomiallyBounded lc :=
    (((((PolynomiallyBounded.const 2).mul hlp).add (.const _)).add
      ((PolynomiallyBounded.const 2).mul hrbP.env_poly.steps_poly)).add
        (hinitP.add (hrbP.env_poly.steps_poly.mul hgrowthP))).add (.const 8)
  have hhandleP : PolynomiallyBounded handleCap :=
    (PolynomiallyBounded.const cH).mul ((hlc.add (.const 1)).pow dH)
  refine ⟨fun κ => ⟨rb κ, ⟨max kI kH, max (Nat.card StateI) (Nat.card ControlH),
      initCap κ + handleCap κ⟩⟩, ⟨hrbP, ⟨fun _ => rfl, fun _ => rfl, hinitP.add hhandleP⟩⟩,
    hcapLe, fun κ => ⟨hrun κ, cert.codec, tI, initCap κ, growthCap κ, tH, kH, ControlH, hfinH, MH,
      ⟨kI, StateI, hfinI, MI, le_max_left _ _, le_max_left _ _, hMI⟩,
      fun rc hrc C => ?_, fun rc hrc C ch req hreq s res hres => ?_,
      le_max_right _ _, le_max_right _ _, fun rc hrc C ch req st hreq hst => ?_,
      fun p req st => hMH (p, req, st)⟩⟩
  · dsimp only at hrc
    have hC := length_encFinite_lt C
    have hlen : (encPPTParam n ⟨κ, rc, C⟩).length ≤ lp κ := by
      enc_len [encPPTParam_apply, encPPTParamFields, lp]
    have h1 := (hleI ⟨κ, rc, C⟩).trans
      (Nat.mul_le_mul_left cI (Nat.pow_le_pow_left (Nat.succ_le_succ hlen) dI))
    exact ⟨h1.trans (Nat.le_add_right _ _), h1⟩
  · dsimp only at hrc hreq
    have hC := length_encFinite_lt C
    have hlen : (encProd (encPPTParam n) encBits (⟨κ, rc, C⟩, req)).length + 1 ≤
        2 * lp κ + (rb κ).env.steps + 3 := by
      enc_len [encPPTParam_apply, encPPTParamFields, lp]
    exact (cert.preserve ⟨κ, rc, C⟩ (ch, req) s res hres).trans
      (Nat.add_le_add_left ((hleG _).trans
        (Nat.mul_le_mul_left cG (Nat.pow_le_pow_left hlen dG))) _)
  · dsimp only at hrc hreq hst
    have hC := length_encFinite_lt C
    have hch := length_encFinite_lt ch
    have hlen : (encHandlerCall (encPPTParam n) (encFinite (WordInterface.net control).Channel)
        encBits (⟨κ, rc, C⟩, (ch, req), st)).length ≤ lc κ := by
      enc_len [encHandlerCall, encPPTParam_apply, encPPTParamFields, lc, lp]
    exact ((hleH _).trans
      (Nat.mul_le_mul_left cH (Nat.pow_le_pow_left (Nat.succ_le_succ hlen) dH))).trans
        (Nat.le_add_left _ _)

/-! ### 2. Concrete halting-step to query-bounded reduction -/

private theorem isQueryBounded_ptm_runFrom {k : ℕ} {Control Op : Type} [DecidableEq Op]
    (M : MultiTapePTM k Bool Control Op) {inp : List Bool} (fuel : ℕ)
    (cfg : MultiTapeMachine.Config k Bool Control Op inp) :
    OracleComp.IsQueryBounded (M.runFrom (ProbOracleComp.sample (ProbComp.uniform Bool))
      (fun op w => ProbOracleComp.query (spec := fun _ : Op × List Bool => List Bool) (op, w))
      fuel cfg) (2 * fuel) := by
  induction fuel generalizing cfg with
  | zero =>
    rw [MultiTapePTM.runFrom_zero]
    exact OracleComp.IsCostBounded.pure _ 0
  | succ f ih =>
    rw [MultiTapePTM.runFrom_succ]
    cases cfg.tapes.state with
    | none => exact OracleComp.IsCostBounded.pure _ _
    | some ctrl =>
      refine ((Machine.isQueryBounded_sample (ProbComp.isQueryBounded_uniform Bool)).bind
        (m := 1 + 2 * f) fun coin => ?_).mono (by omega)
      cases M.tr ctrl cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols coin with
      | step _ _ _ => exact (ih _).mono (by omega)
      | query _ _ => exact ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind
          fun _ => ih _).mono (by omega)

private theorem runWith_simulate_encodeOracle {ι α σ : Type} {E : ι → Type}
    (iface : WordInterface E) (oracle : (q : ι) → StateT σ PMF (E q))
    (prog : FunctionOracleComp iface.Channel α) (s : σ) :
    ProbOracleComp.runWith oracle
      (ProbOracleComp.simulate
        (fun cw : iface.Channel × List Bool =>
          iface.reply (iface.decodeQuery cw.1 cw.2) <$>
            ProbOracleComp.query (iface.decodeQuery cw.1 cw.2)) prog) s =
      ProbOracleComp.runWith (iface.encodeOracle oracle) prog s := by
  uc_norm [runWith_norm]
  exact congrArg (fun f => ProbOracleComp.runWith f prog s)
    (funext fun ⟨ch, w⟩ => funext fun t => (iface.encodeOracle_apply oracle ch w t).symm)

private theorem runWith_runOracle_eq_of_withinEnv {n : ℕ} {I O Q R σ : Type}
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {κ rc : ℕ} {z : List Bool} {steps kZ : ℕ} {ControlZ : Type}
    {MZ : MultiTapePTM kZ Bool ControlZ (WordInterface.exec party control).Channel}
    {T : EnvParam → ℕ} {Z : Environment n I O Q R}
    (hTle : T ⟨κ, rc, z⟩ ≤ steps)
    (hMZ : ∀ (oracle : (WordInterface.exec party control).Channel × List Bool →
        StateT σ PMF (List Bool)) (s : σ),
      ProbOracleComp.runWith oracle
        (encBool <$> ProbOracleComp.lowerWith (WordInterface.exec party control) rc (Z κ z)) s =
        ProbOracleComp.runWith oracle (MZ.runOracle (T ⟨κ, rc, z⟩) (encEnvParam ⟨κ, rc, z⟩)) s ∧
      ∀ final ∈ (ProbOracleComp.runWith oracle
          (MZ.runOracleConfigFrom (T ⟨κ, rc, z⟩)
            (MZ.initialConfig (encEnvParam ⟨κ, rc, z⟩))) s).support,
        final.1.tapes.state = none)
    (oracle : (q : (Fin n × I) ⊕ Q) → StateT σ PMF (execSpec n I O Q R q)) (inv : σ → Prop)
    (hinv : ∀ q s, inv s → ∀ x ∈ (oracle q s).support,
      ((WordInterface.exec party control).reply q x.1).length ≤ rc ∧ inv x.2)
    (s : σ) (hs : inv s) :
    (ProbOracleComp.runWith oracle (Z κ z) s).map Prod.fst =
      (ProbOracleComp.runWith ((WordInterface.exec party control).encodeOracle oracle)
        (MZ.runOracle steps (encEnvParam ⟨κ, rc, z⟩)) s).map (Decoder.bool.decode ∘ Prod.fst) := by
  let iface := WordInterface.exec party control
  obtain ⟨hlaw, hhalt⟩ := hMZ (iface.encodeOracle oracle) s
  have hpad := MultiTapePTM.run_interpret_runOracleConfigFrom_eq_of_halted MZ
    (iface.encodeOracle oracle) (MZ.initialConfig _) hTle s hhalt
  have hdec : (ProbOracleComp.runWith (iface.encodeOracle oracle)
      (encBool <$> ProbOracleComp.lowerWith iface rc (Z κ z)) s).map
        (Decoder.bool.decode ∘ Prod.fst) =
      (ProbOracleComp.runWith (iface.encodeOracle oracle)
        (ProbOracleComp.lowerWith iface rc (Z κ z)) s).map Prod.fst := by
    uc_norm [runWith_norm, Decoder.decode_enc]
  rw [← ProbOracleComp.runWith_lowerWith_of_inv iface oracle inv hinv (Z κ z) s hs,
    ← hdec, hlaw, MultiTapePTM.runOracle_eq_map, ProbOracleComp.runWith_map, ← hpad,
    ← ProbOracleComp.runWith_map, ← MultiTapePTM.runOracle_eq_map]

/-- **Concrete runtime-to-query extraction with TM witness:** refines
`exists_queryBounded_equiv_of_withinEnvControlTime` by additionally exposing
`WithinStageEnvControlTime party control κ rc auxLen b Z'` on the extracted environment `Z'`. -/
theorem exists_queryBounded_stageControl_of_withinEnv
    {n : ℕ} {I O Q R : Type}
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {κ replyCap auxLen rc : ℕ} {b : StageControlBudget} {Z : Environment n I O Q R}
    (hZ : WithinEnvControlTime party control κ replyCap auxLen b Z)
    (hrc : rc ≤ replyCap) :
    ∃ Z' : Environment n I O Q R,
      (∀ κ' z', OracleComp.IsQueryBounded (Z' κ' z') (2 * b.steps)) ∧
      (∀ κ' z', ProbOracleComp.IsQueryBounded (Z' κ' z') b.steps) ∧
      WithinStageEnvControlTime party control κ rc auxLen b Z' ∧
      ∀ z, z.length ≤ auxLen →
        ∀ {σ : Type}
          (oracle : (q : (Fin n × I) ⊕ Q) → StateT σ PMF (execSpec n I O Q R q))
          (inv : σ → Prop),
          (∀ q s, inv s → ∀ x ∈ (oracle q s).support,
            ((WordInterface.exec party control).reply q x.1).length ≤ rc ∧ inv x.2) →
          ∀ s, inv s →
            (ProbOracleComp.runWith oracle (Z κ z) s).map Prod.fst =
              (ProbOracleComp.runWith oracle (Z' κ z) s).map Prod.fst := by
  obtain ⟨T, k, Control, hfin, M, hk, hcard, hTle, hM⟩ := hZ
  let iface := WordInterface.exec party control
  let lift (cw : iface.Channel × List Bool) : ProbOracleComp (execSpec n I O Q R) (List Bool) :=
    iface.reply (iface.decodeQuery cw.1 cw.2) <$>
      ProbOracleComp.query (iface.decodeQuery cw.1 cw.2)
  let Z' : Environment n I O Q R := fun _ z => Decoder.bool.decode <$>
    ProbOracleComp.simulate lift (M.runOracle b.steps (encEnvParam ⟨κ, rc, z⟩))
  have hpad : ∀ z, z.length ≤ auxLen → ∀ (σ : Type)
      (oracle : (q : (Fin n × I) ⊕ Q) → StateT σ PMF (execSpec n I O Q R q)) (s : σ),
      ProbOracleComp.runWith (iface.encodeOracle oracle)
          (M.runOracle (T ⟨κ, rc, z⟩) (encEnvParam ⟨κ, rc, z⟩)) s =
        ProbOracleComp.runWith (iface.encodeOracle oracle)
          (M.runOracle b.steps (encEnvParam ⟨κ, rc, z⟩)) s ∧
      ∀ f ∈ (ProbOracleComp.runWith (iface.encodeOracle oracle) (M.runOracleConfigFrom b.steps
          (M.initialConfig (encEnvParam ⟨κ, rc, z⟩))) s).support, f.1.tapes.state = none :=
    fun z hz σ oracle s => by
      obtain ⟨_, hhalt⟩ := hM ⟨κ, rc, z⟩ σ (iface.encodeOracle oracle) s
      have hp := MultiTapePTM.run_interpret_runOracleConfigFrom_eq_of_halted M
        (iface.encodeOracle oracle) (M.initialConfig (encEnvParam ⟨κ, rc, z⟩))
        (hTle rc hrc z hz) s hhalt
      refine ⟨?_, fun f hm => hhalt f (hp ▸ hm)⟩
      simp only [MultiTapePTM.runOracle_eq_map, ProbOracleComp.runWith_map, hp]
  refine ⟨Z', fun _ z => ?_, fun _ z => ?_,
      ⟨k, Control, hfin, M, hk, hcard, fun z hz σ oracle s => ?_⟩,
      fun z hz σ oracle inv hstep s hs => ?_⟩
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr <|
      ProbOracleComp.isQueryBounded_simulate_withSamples (fun _ =>
        (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _))
        (isQueryBounded_ptm_runFrom M _ _)
  · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    rw [ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
    exact (M.query_bounds_runOracle b.steps (encEnvParam ⟨κ, rc, z⟩)).1.interpret fun
      | .inl m => OracleComp.IsCostBounded.query (Sum.inl m)
      | .inr _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
          (OracleComp.IsCostBounded.query (Sum.inr _))
  · obtain ⟨hrun, hhalt⟩ := hpad z hz σ oracle s
    refine ⟨?_, hhalt⟩
    dsimp only [Z']
    rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_map,
      runWith_simulate_encodeOracle iface oracle _ s, PMF.map_comp]
    refine (PMF.bind_congr_on_support _ _ _ fun ⟨bits, s'⟩ hm => ?_).trans (PMF.bind_pure _)
    rw [← hrun, ← (hM ⟨κ, rc, z⟩ σ (iface.encodeOracle oracle) s).1,
      ProbOracleComp.runWith_map, PMF.mem_support_map_iff] at hm
    rcases hm with ⟨⟨b0, s0⟩, _, hbm⟩
    cases hbm
    simp only [Function.comp_def, Prod.map_apply, Decoder.decode_enc, id_eq]
  · dsimp only [Z']
    rw [ProbOracleComp.runWith_map, runWith_simulate_encodeOracle iface oracle _ s, PMF.map_comp]
    exact runWith_runOracle_eq_of_withinEnv (hTle rc hrc z hz) (hM ⟨κ, rc, z⟩ _)
      oracle inv hstep s hs

/-- **Concrete runtime-to-query-and-request extraction:** if an environment `Z` satisfies
`WithinEnvControlTime party control κ replyCap auxLen b Z`, then for every reply cap
`rc ≤ replyCap`, there exists an environment `Z'` making at most `2 * b.steps` total calls
(oracle queries plus coin draws) and at most `b.steps` external oracle queries on every input,
whose `WordInterface.request` bit-lengths are bounded by `ControlTime.gluePoly cN dN` at
`2 * Nat.card (WordInterface.exec party control).Channel + b.steps + 2`, and whose output law
against every stateful oracle preserving an invariant with reply lengths `≤ rc` equals that of
`Z κ z` for all `z.length ≤ auxLen`. -/
theorem exists_queryAndReqBounded_equiv_of_withinEnvControlTime
    {n : ℕ} {I O Q R : Type}
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R} :
    ∃ cN dN : ℕ, 1 ≤ cN ∧ 1 ≤ dN ∧
      ∀ {κ replyCap auxLen rc : ℕ} {b : StageControlBudget} {Z : Environment n I O Q R},
        WithinEnvControlTime party control κ replyCap auxLen b Z → rc ≤ replyCap →
        ∃ Z' : Environment n I O Q R,
          (∀ κ' z', OracleComp.IsQueryBounded (Z' κ' z') (2 * b.steps)) ∧
          (∀ κ' z', ProbOracleComp.IsQueryBounded (Z' κ' z') b.steps) ∧
          (∀ κ' z', (Z' κ' z').QueriesSatisfy fun q =>
            ((WordInterface.exec party control).request q).length ≤
              ControlTime.gluePoly cN dN
                (2 * Nat.card (WordInterface.exec party control).Channel + b.steps + 2)) ∧
          ∀ z, z.length ≤ auxLen →
            ∀ {σ : Type}
              (oracle : (q : (Fin n × I) ⊕ Q) → StateT σ PMF (execSpec n I O Q R q))
              (inv : σ → Prop),
              (∀ q s, inv s → ∀ x ∈ (oracle q s).support,
                ((WordInterface.exec party control).reply q x.1).length ≤ rc ∧ inv x.2) →
              ∀ s, inv s →
                (ProbOracleComp.runWith oracle (Z κ z) s).map Prod.fst =
                  (ProbOracleComp.runWith oracle (Z' κ z) s).map Prod.fst := by
  let iface := WordInterface.exec party control
  obtain ⟨bound, hpoly, hble⟩ := iface.computable_requestNormalize.polyBounded_length
  obtain ⟨cN, dN, hcN, hdN, hcd⟩ := ControlTime.exists_le_gluePoly hpoly
  have hnorm (ch : iface.Channel) (w : List Bool) : (iface.requestNormalize ch w).length ≤
      ControlTime.gluePoly cN dN (2 * Nat.card iface.Channel + w.length + 2) := by
    have hch := length_encFinite_lt ch
    exact ((hble (ch, w)).trans (hcd _)).trans (ControlTime.gluePoly_mono_right cN dN (by enc_len))
  refine ⟨cN, dN, hcN, hdN, fun {κ replyCap auxLen rc b Z} hZ hrc => ?_⟩
  obtain ⟨T, k, Control, _, M, _, _, hTle, hM⟩ := hZ
  let lift (cw : iface.Channel × List Bool) := iface.reply (iface.decodeQuery cw.1 cw.2) <$>
    ProbOracleComp.query (iface.decodeQuery cw.1 cw.2)
  let Z' : Environment n I O Q R := fun κ' z => Decoder.bool.decode <$>
    ProbOracleComp.simulate lift (M.runOracle b.steps (encEnvParam ⟨κ', rc, z⟩))
  refine ⟨Z', fun κ' z => ?_, fun κ' z => ?_, fun κ' z => ?_,
    fun z hz σ oracle inv hstep s hs => ?_⟩
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.isQueryBounded_simulate_withSamples
        (fun _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _))
        (isQueryBounded_ptm_runFrom M _ _))
  · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    rw [ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
    exact (M.query_bounds_runOracle b.steps (encEnvParam ⟨κ', rc, z⟩)).1.interpret fun
      | .inl m => OracleComp.IsCostBounded.query (Sum.inl m)
      | .inr _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
          (OracleComp.IsCostBounded.query (Sum.inr _))
  · let R := ControlTime.gluePoly cN dN (2 * Nat.card iface.Channel + b.steps + 2)
    have hbd : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) fun cw : iface.Channel × List Bool =>
        if cw.2.length ≤ b.steps then 0 else 1)
        (M.runOracle b.steps (encEnvParam ⟨κ', rc, z⟩)) 0 := (M.query_bounds_runOracle _ _).2.of_le
      fun | .inl _ => by simp | .inr cw => by by_cases hcw : cw.2.length ≤ b.steps <;> simp [hcw]
    refine (OracleComp.queriesSatisfy_map_iff _ _).mpr
      ((ProbOracleComp.isCostBounded_simulate (coinCost := fun _ => 0)
        (cost' := fun q => if (iface.request q).length ≤ R then 0 else 1) (fun cw =>
          (OracleComp.isCostBounded_map_iff _ _ _).mpr
            ((ProbOracleComp.isCostBounded_query _ (iface.decodeQuery cw.1 cw.2)).mono (by
              by_cases hcw : cw.2.length ≤ b.steps
              · simp only [hcw, show (iface.request (iface.decodeQuery cw.1 cw.2)).length ≤ R from
                    (iface.request_decodeQuery cw.1 cw.2).2 ▸ (hnorm cw.1 cw.2).trans
                      (ControlTime.gluePoly_mono_right cN dN (by omega)),
                  ↓reduceIte, le_rfl]
              · split_ifs <;> omega))) hbd).of_le fun
        | .inl _ => by simp only [Sum.elim_inl, ↓reduceIte, le_rfl]
        | .inr q => by by_cases hq : (iface.request q).length ≤ R <;>
            (dsimp only [iface, R] at hq ⊢; simp only [Sum.elim_inr, hq, ↓reduceIte, le_rfl]))
  · dsimp only [Z']
    rw [ProbOracleComp.runWith_map, runWith_simulate_encodeOracle iface oracle _ s, PMF.map_comp]
    exact runWith_runOracle_eq_of_withinEnv (hTle rc hrc z hz) (hM ⟨κ, rc, z⟩ _)
      oracle inv hstep s hs

/-- **Concrete runtime-to-query extraction:** projection of
`exists_queryAndReqBounded_equiv_of_withinEnvControlTime` retaining total-call and external-query
bounds for `WithinEnvControlTime`. -/
theorem exists_queryBounded_equiv_of_withinEnvControlTime
    {n : ℕ} {I O Q R : Type}
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {κ replyCap auxLen rc : ℕ} {b : StageControlBudget} {Z : Environment n I O Q R}
    (hZ : WithinEnvControlTime party control κ replyCap auxLen b Z)
    (hrc : rc ≤ replyCap) :
    ∃ Z' : Environment n I O Q R,
      (∀ κ' z', OracleComp.IsQueryBounded (Z' κ' z') (2 * b.steps)) ∧
      (∀ κ' z', ProbOracleComp.IsQueryBounded (Z' κ' z') b.steps) ∧
      ∀ z, z.length ≤ auxLen →
        ∀ {σ : Type}
          (oracle : (q : (Fin n × I) ⊕ Q) → StateT σ PMF (execSpec n I O Q R q))
          (inv : σ → Prop),
          (∀ q s, inv s → ∀ x ∈ (oracle q s).support,
            ((WordInterface.exec party control).reply q x.1).length ≤ rc ∧ inv x.2) →
          ∀ s, inv s →
            (ProbOracleComp.runWith oracle (Z κ z) s).map Prod.fst =
              (ProbOracleComp.runWith oracle (Z' κ z) s).map Prod.fst := by
  obtain ⟨_, _, _, _, hex⟩ := exists_queryAndReqBounded_equiv_of_withinEnvControlTime
    (party := party) (control := control)
  obtain ⟨Z', hCalls, hExt, -, hEq⟩ := hex hZ hrc
  exact ⟨Z', hCalls, hExt, hEq⟩

/-- **Concrete adversary halting-step to per-activation query extraction:** from
`WithinAdvControlTime` at `(κ, replyCap, reqCap, envSteps, b)`, extract a `StateCodec`, initial
encoded state cap `initCap`, additive growth cap `growthCap`, and `b.steps`-query-bounded single
activation handler `step'` whose stateful run against any `rc`-reply-bounded network oracle
(`rc ≤ replyCap`) matches `((A κ C).handle (control.queryDecoder.decode w)).run sA` (with encoded
control reply) on all `w.length ≤ reqCap` and reachable states
`((codec κ C).enc sA).length ≤ initCap + envSteps * growthCap`, while preserving the additive state
growth bound `≤ ((codec κ C).enc sA).length + growthCap`. -/
theorem WithinAdvControlTime.exists_queryBounded_step
    {n : ℕ} {I O NQ NR Q R : Type}
    {net : WordPort (RoutedNetQ n I NQ) (RoutedNetR O NR)} {control : WordPort Q R}
    {κ replyCap reqCap envSteps rc : ℕ} {b : StageControlBudget}
    {A : ExecAdversary n I O NQ NR Q R}
    (hA : WithinAdvControlTime net control κ replyCap reqCap envSteps b A)
    (hrc : rc ≤ replyCap) :
    ∃ (codec : StateCodec A) (initCap growthCap : ℕ)
      (step' : ∀ C : Finset (Fin n), List Bool → (A κ C).State →
        ProbOracleComp (netSpec (RoutedNetQ n I NQ) (RoutedNetR O NR))
          (List Bool × (A κ C).State)),
      (∀ C s₀, s₀ ∈ (A κ C).init.eval.support → ((codec κ C).enc s₀).length ≤ initCap) ∧
      (∀ C w sA, ProbOracleComp.IsQueryBounded (step' C w sA) b.steps) ∧
      ∀ (C : Finset (Fin n)) (w : List Bool) (sA : (A κ C).State),
        w.length ≤ reqCap →
        ((codec κ C).enc sA).length ≤ initCap + envSteps * growthCap →
        ∀ {σ : Type}
          (oracle : (q : RoutedNetQ n I NQ) → StateT σ PMF (RoutedNetR O NR))
          (inv : σ → Prop),
          (∀ q s, inv s → ∀ x ∈ (oracle q s).support,
            (net.reply x.1).length ≤ rc ∧ inv x.2) →
          ∀ sP, inv sP →
            ProbOracleComp.runWith oracle (step' C w sA) sP =
              (ProbOracleComp.runWith oracle
                (((A κ C).handle (control.queryDecoder.decode w)).run sA) sP).map
                  (fun ((r, sA'), sP') => ((control.reply r, sA'), sP')) ∧
            ∀ r sA' sP',
              ((r, sA'), sP') ∈ (ProbOracleComp.runWith oracle (step' C w sA) sP).support →
              ((codec κ C).enc sA').length ≤ ((codec κ C).enc sA).length + growthCap ∧
                inv sP' := by
  obtain ⟨codec, _, initCap, growthCap, _, _, _, _, M,
    hInitCtrl, hInitLe, hGrowth, _, _, hHandleLe, hM⟩ := hA
  let iNet := WordInterface.net net
  let liftNet (cw : iNet.Channel × List Bool) :=
    iNet.reply (iNet.decodeQuery cw.1 cw.2) <$> ProbOracleComp.query (iNet.decodeQuery cw.1 cw.2)
  let enc := encHandlerCall (encPPTParam n) (encFinite (WordInterface.net control).Channel) encBits
  let step' (C : Finset (Fin n)) (w : List Bool) (sA : (A κ C).State) :=
    (fun bits => let p := (Decoder.pair Decoder.bits Decoder.bits).decode bits
      (p.1, (codec κ C).decode p.2)) <$>
      ProbOracleComp.simulate liftNet (M.runOracle b.steps (enc (⟨κ, rc, C⟩, ((), w),
        (codec κ C).enc sA)))
  refine ⟨codec, initCap, growthCap, step', fun C s₀ hs₀ => ?_, fun C w sA => ?_,
    fun C w sA hw hst {σ} oracle inv hstep sP hsP => ?_⟩
  · exact (hInitCtrl.length_le ⟨κ, rc, C⟩ (ProbComp.eval_map _ _ ▸
      (PMF.mem_support_map_iff _ _ _).mpr ⟨s₀, hs₀, rfl⟩)).trans (hInitLe rc hrc C).2
  · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    rw [ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
    exact (M.query_bounds_runOracle b.steps _).1.interpret fun
      | .inl m => .query (Sum.inl m)
      | .inr _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query (Sum.inr _))
  · obtain ⟨hlaw, hhalt⟩ :=
      hM ⟨κ, rc, C⟩ ((), w) ((codec κ C).enc sA) σ (iNet.encodeOracle oracle) sP
    have hpad := MultiTapePTM.run_interpret_runOracleConfigFrom_eq_of_halted M
      (iNet.encodeOracle oracle) (M.initialConfig _) (hHandleLe rc hrc C () w _ hw hst) sP hhalt
    have hrunW : ProbOracleComp.runWith (iNet.encodeOracle oracle) (wordHandle A iNet
        (WordInterface.net control) codec ⟨κ, rc, C⟩ ((), w) ((codec κ C).enc sA)) sP =
        (ProbOracleComp.runWith oracle (((A κ C).handle (control.queryDecoder.decode w)).run sA)
          sP).map (fun ((r, sA'), sP') => ((control.reply r, (codec κ C).enc sA'), sP')) := by
      rw [wordHandle, ProbOracleComp.runWith_map, (codec κ C).decode_enc,
        ProbOracleComp.runWith_lowerWith_of_inv iNet oracle inv hstep _ sP hsP]
      rfl
    have heq : ProbOracleComp.runWith oracle (step' C w sA) sP =
        (ProbOracleComp.runWith oracle (((A κ C).handle (control.queryDecoder.decode w)).run sA)
          sP).map (fun ((r, sA'), sP') => ((control.reply r, sA'), sP')) := by
      rw [show step' C w sA = _ from rfl, ProbOracleComp.runWith_map,
        runWith_simulate_encodeOracle iNet oracle _ sP,
        MultiTapePTM.runOracle_eq_map, ProbOracleComp.runWith_map, hpad,
        ← ProbOracleComp.runWith_map, ← MultiTapePTM.runOracle_eq_map, ← hlaw,
        ProbOracleComp.runWith_map, PMF.map_comp, hrunW, PMF.map_comp]
      exact congrArg (fun f => PMF.map f _) (funext fun ⟨⟨_, _⟩, _⟩ => by
        simp only [Function.comp_def, Prod.map_apply, id_eq, Decoder.decode_enc,
          (codec κ C).decode_enc])
    refine ⟨heq, fun r sA' sP' hy => ?_⟩
    rw [heq] at hy
    supp_cases hy with ⟨⟨⟨r₀, sA₀⟩, sP₀⟩, hmem, heqy⟩
    obtain ⟨⟨_, rfl⟩, rfl⟩ : (control.reply r₀ = r ∧ sA₀ = sA') ∧ sP₀ = sP' := by
      simpa only [Prod.mk.injEq] using heqy
    exact ⟨hGrowth rc hrc C () w hw sA _ (OracleComp.mem_supportWith_of_mem_support_runWith _
        (possible := fun _ => Set.univ) (fun _ _ _ _ _ => trivial)
        (hrunW ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨((r₀, sA₀), sP₀), hmem, rfl⟩)),
      ProbOracleComp.runWith_invariant oracle inv (fun q s hs a s' h => (hstep q s hs (a, s') h).2)
        _ sP hsP (r₀, sA₀) sP₀ hmem⟩

private def wordAdvMachine {n : ℕ} {I O NQ NR Q R : Type}
    (party : WordPort (Fin n × I) (Option O)) (control : WordPort Q R)
    (A : ExecAdversary n I O NQ NR Q R) (κ : ℕ) (C : Finset (Fin n))
    (step : List Bool → (A κ C).State →
      ProbOracleComp (netSpec (RoutedNetQ n I NQ) (RoutedNetR O NR))
        (List Bool × (A κ C).State)) :
    Machine (protocolSpec n I O (RoutedNetQ n I NQ) (RoutedNetR O NR))
      (fun _ : (WordInterface.exec party control).Channel × List Bool => List Bool) where
  State := (A κ C).State
  init := (A κ C).init
  handle
    | (.inl _, w) => fun sA => (fun r => (party.reply r, sA)) <$>
        ProbOracleComp.query (spec := execSpec n I O (RoutedNetQ n I NQ) (RoutedNetR O NR))
          (.inl (party.queryDecoder.decode w))
    | (.inr _, w) => fun sA => liftNet (step w sA)

private theorem eval_run_map_link {ιJ ιE α β : Type} {J : ιJ → Type} {E : ιE → Type}
    (M : Machine J E) (P : Machine OracleSpec.empty J) (f : α → β) (prog : ProbOracleComp E α) :
    (P.run (f <$> M.link prog)).eval = ((M.comp P).run prog).eval.map f := by
  rw [Machine.run_comp, Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval,
    PMF.map_bind]
  exact congrArg (PMF.bind _) (funext fun _ => by uc_norm)

private theorem mem_support_execMachine_handle_inv {n : ℕ} {I O NQ NR Q R : Type}
    {party : WordPort (Fin n × I) (Option O)}
    {net : WordPort (RoutedNetQ n I NQ) (RoutedNetR O NR)} {control : WordPort Q R}
    {π : Protocol n I O NQ NR} {A : ExecAdversary n I O NQ NR Q R}
    {κ rc : ℕ} {C : Finset (Fin n)} {invP : (π κ C).State → Prop}
    (hstepP : ∀ q s, invP s →
      ∀ x ∈ (Machine.closeEval (((corruptRouter C (π κ C)).handle q).run s)).support,
        ((WordInterface.exec party net).reply q x.1).length ≤ rc ∧ invP x.2)
    (hstepCtrl : ∀ qA sA sP, invP sP →
      ∀ x ∈ (Machine.closeEval (((execMachine π A κ C).handle (.inr qA)).run (sA, sP))).support,
        (control.reply x.1).length ≤ rc)
    (q : (Fin n × I) ⊕ Q) (s : (execMachine π A κ C).State) (hsP : invP s.2)
    (x : execSpec n I O Q R q × (execMachine π A κ C).State)
    (hx : x ∈ (Machine.closeEval (((execMachine π A κ C).handle q).run s)).support) :
    ((WordInterface.exec party control).reply q x.1).length ≤ rc ∧ invP x.2.2 := by
  rcases q with p | qA
  · uc_norm [execMachine, liftAdversary, Machine.comp, Machine.liftRight, StateT.run,
      StateT.lift, Equiv.prodAssoc, Equiv.coe_fn_mk] at hx
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
    exact hstepP (.inl p) s.2 hsP y hy
  · refine ⟨hstepCtrl qA s.1 s.2 hsP x hx, ?_⟩
    obtain ⟨⟨a, sP₁⟩, hmem, rfl⟩ :=
      (PMF.mem_support_map_iff _ _ _).mp (Machine.closeEval_map _ _ ▸ hx)
    exact ProbOracleComp.runWith_invariant _ invP
      (fun q' st hst a' s' h => (hstepP q' st hst (a', s') h).2) _ s.2 hsP a sP₁
      (Machine.closeEval_runFrom _ _ _ ▸ hmem)

private theorem wordAdvMachine_step_inl {n : ℕ} {I O NQ NR Q R : Type}
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {π : Protocol n I O NQ NR} {A : ExecAdversary n I O NQ NR Q R}
    {κ : ℕ} {C : Finset (Fin n)}
    (step : List Bool → (A κ C).State →
      ProbOracleComp (netSpec (RoutedNetQ n I NQ) (RoutedNetR O NR))
        (List Bool × (A κ C).State))
    (c : (WordInterface.net party).Channel) (w : List Bool) (s : (execMachine π A κ C).State) :
    let iface := WordInterface.exec party control
    let M_adv := wordAdvMachine party control A κ C step
    let ch₀ : iface.Channel := Sum.inl c
    iface.encodeOracle (fun q st => Machine.closeEval (((execMachine π A κ C).handle q).run st))
        (ch₀, w) s =
      Machine.closeEval (((M_adv.comp (corruptRouter C (π κ C))).handle (ch₀, w)).run s) ∧
    Machine.closeEval (((M_adv.comp (corruptRouter C (π κ C))).handle (ch₀, w)).run s) =
      (Machine.closeEval (((corruptRouter C (π κ C)).handle
        (.inl (party.queryDecoder.decode w))).run s.2)).map
          (fun p => (party.reply p.1, ((s.1, p.2) : (execMachine π A κ C).State))) := by
  dsimp only
  refine ⟨?_, by uc_norm [Machine.comp, wordAdvMachine, StateT.run, Equiv.prodAssoc,
    Equiv.coe_fn_mk]⟩
  rw [(WordInterface.exec party control).encodeOracle_apply _ (.inl c) w s]
  uc_norm [execMachine, liftAdversary, Machine.comp, Machine.liftRight, wordAdvMachine,
    WordInterface.exec, WordInterface.sum, WordInterface.net, StateT.run, StateT.lift,
    Equiv.prodAssoc, Equiv.coe_fn_mk]

private theorem wordAdvMachine_step_inr {n : ℕ} {I O NQ NR Q R : Type}
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {π : Protocol n I O NQ NR} {A : ExecAdversary n I O NQ NR Q R}
    {κ : ℕ} {C : Finset (Fin n)}
    (step : List Bool → (A κ C).State →
      ProbOracleComp (netSpec (RoutedNetQ n I NQ) (RoutedNetR O NR))
        (List Bool × (A κ C).State))
    (c : (WordInterface.net control).Channel) (w : List Bool) (s : (execMachine π A κ C).State)
    (heqA : ProbOracleComp.runWith
        (fun q st => Machine.closeEval (((corruptRouter C (π κ C)).handle (.inr q)).run st))
        (step w s.1) s.2 =
      (ProbOracleComp.runWith
        (fun q st => Machine.closeEval (((corruptRouter C (π κ C)).handle (.inr q)).run st))
        (((A κ C).handle (control.queryDecoder.decode w)).run s.1) s.2).map
          (fun ((r, sA'), sP') => ((control.reply r, sA'), sP'))) :
    let iface := WordInterface.exec party control
    let M_adv := wordAdvMachine party control A κ C step
    let ch₀ : iface.Channel := Sum.inr c
    iface.encodeOracle (fun q st => Machine.closeEval (((execMachine π A κ C).handle q).run st))
        (ch₀, w) s =
      Machine.closeEval (((M_adv.comp (corruptRouter C (π κ C))).handle (ch₀, w)).run s) ∧
    Machine.closeEval (((M_adv.comp (corruptRouter C (π κ C))).handle (ch₀, w)).run s) =
      (ProbOracleComp.runWith
        (fun q st => Machine.closeEval (((corruptRouter C (π κ C)).handle (.inr q)).run st))
        (step w s.1) s.2).map
          (fun ((r, sA'), sP') => (r, ((sA', sP') : (execMachine π A κ C).State))) := by
  dsimp only
  dsimp only [StateT.run] at heqA
  refine ⟨?_, by uc_norm! [Machine.comp, wordAdvMachine, StateT.run, closeEval_runFrom_liftNet,
    Equiv.prodAssoc, Equiv.coe_fn_mk]⟩
  rw [(WordInterface.exec party control).encodeOracle_apply _ (.inr c) w s]
  uc_norm! [execMachine, liftAdversary, Machine.comp, Machine.liftRight, wordAdvMachine,
    WordInterface.exec, WordInterface.sum, WordInterface.net, StateT.run,
    closeEval_runFrom_liftNet, Equiv.prodAssoc, Equiv.coe_fn_mk, heqA]

/-- **Concrete full-runtime execution extraction:** from `WithinEnvControlTime` at
`(κ, replyCap, auxLen, bEnv)` and `WithinAdvControlTime` at
`(κ, replyCap, bEnv.steps, bEnv.steps, bAdv)` with `rc ≤ replyCap`, for every auxiliary word
`z.length ≤ auxLen` and static corruption set `C`, extract one
`(bEnv.steps * (bAdv.steps + 1))`-query-bounded absorbed program `Z_abs` against
`corruptRouter C (π κ C)` whose output distribution equals `(exec π A C Z κ z).eval` for EVERY
protocol `π` whose routed-protocol replies (at `WordInterface.exec party net`) and adversary
control replies (at `control` on `execMachine` `.inr` queries) stay within `rc` bits under an
invariant. -/
theorem exists_queryBounded_exec_of_withinFullRuntime
    {n : ℕ} {I O NQ NR Q R : Type}
    {party : WordPort (Fin n × I) (Option O)}
    {net : WordPort (RoutedNetQ n I NQ) (RoutedNetR O NR)} {control : WordPort Q R}
    {κ replyCap auxLen rc : ℕ} {bEnv bAdv : StageControlBudget}
    {A : ExecAdversary n I O NQ NR Q R} {C : Finset (Fin n)}
    {Z : Environment n I O Q R}
    (hZ : WithinEnvControlTime party control κ replyCap auxLen bEnv Z)
    (hA : WithinAdvControlTime net control κ replyCap bEnv.steps bEnv.steps bAdv A)
    (hrc : rc ≤ replyCap) :
    ∀ z : List Bool, z.length ≤ auxLen →
      ∃ Z_abs : ProbOracleComp (execSpec n I O (RoutedNetQ n I NQ) (RoutedNetR O NR)) Bool,
        ProbOracleComp.IsQueryBounded Z_abs (bEnv.steps * (bAdv.steps + 1)) ∧
        ∀ (π : Protocol n I O NQ NR) (invP : (π κ C).State → Prop),
          (∀ s ∈ (π κ C).init.eval.support, invP s) →
          (∀ q s, invP s →
            ∀ x ∈ (Machine.closeEval (((corruptRouter C (π κ C)).handle q).run s)).support,
              ((WordInterface.exec party net).reply q x.1).length ≤ rc ∧ invP x.2) →
          (∀ qA sA sP, invP sP →
            ∀ x ∈ (Machine.closeEval
                (((execMachine π A κ C).handle (.inr qA)).run (sA, sP))).support,
              (control.reply x.1).length ≤ rc) →
          (exec π A C Z κ z).eval = ((corruptRouter C (π κ C)).run Z_abs).eval := by
  obtain ⟨T, kZ, ControlZ, _, MZ, _, _, hTle, hMZ⟩ := hZ
  obtain ⟨codec, initCap, growthCap, step', hInitLen, hStepQ, hStepEq⟩ :=
    hA.exists_queryBounded_step hrc
  let iface := WordInterface.exec party control
  let M_adv := wordAdvMachine party control A κ C (step' C)
  intro z hz
  let progZ := MZ.runOracle bEnv.steps (encEnvParam ⟨κ, rc, z⟩)
  refine ⟨Decoder.bool.decode <$> M_adv.link progZ, ?_, fun π invP hinitP hstepP hstepExec => ?_⟩
  · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (Nat.mul_comm (bAdv.steps + 1) bEnv.steps ▸
        Machine.isExtQueryBounded_link ?_ (MZ.query_bounds_runOracle bEnv.steps _).1)
    rintro ⟨_ | _, w⟩ sA
    · exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
        (ProbOracleComp.IsQueryBounded.query _)).mono (by omega)
    · exact ((hStepQ C w sA).interpret fun
        | .inl m => OracleComp.IsCostBounded.query (Sum.inl m)
        | .inr q' => ProbOracleComp.IsQueryBounded.query (Sum.inr q')).mono (by omega)
  · let oExec q s := Machine.closeEval (((execMachine π A κ C).handle q).run s)
    let oSim q (s : (execMachine π A κ C).State) :=
      Machine.closeEval (((M_adv.comp (corruptRouter C (π κ C))).handle q).run s)
    rw [exec, Machine.eval_run_eq_bind_closeEval, eval_run_map_link,
      Machine.eval_run_eq_bind_closeEval, PMF.map_bind]
    refine PMF.bind_congr_on_support _ _ _ fun s hinit => ?_
    obtain ⟨hsA', hsP'⟩ := mem_support_execMachine_init hinit
    rw [Machine.closeEval_runFrom, PMF.map_comp,
      runWith_runOracle_eq_of_withinEnv (hTle rc hrc z hz) (hMZ ⟨κ, rc, z⟩ _) oExec (invP ·.2)
        (mem_support_execMachine_handle_inv hstepP hstepExec) s (hinitP _ hsP')]
    refine congrArg (PMF.map _) ((?hbisim : ProbOracleComp.runWith (iface.encodeOracle oExec)
        progZ s = ProbOracleComp.runWith oSim progZ s).trans
      (Machine.closeEval_runFrom (M_adv.comp (corruptRouter C (π κ C))) progZ s).symm)
    rw [← PMF.map_id (ProbOracleComp.runWith (iface.encodeOracle oExec) progZ s), ← Prod.map_id]
    refine ProbOracleComp.runWith_map_state_of_budget_invariant _ _ id
      (fun k (st : (execMachine π A κ C).State) =>
        ((codec κ C).enc st.1).length ≤ initCap + k * growthCap ∧ invP st.2)
      (·.2.length ≤ bEnv.steps) bEnv.steps (fun k ⟨ch, w⟩ s₁ hk hw ⟨hlen, hinvP⟩ => ?_)
      (MZ.query_bounds_runOracle bEnv.steps _).1 (MZ.query_bounds_runOracle bEnv.steps _).2
      (k := 0) (by omega) ⟨by simpa only [Nat.zero_mul, add_zero] using hInitLen C _ hsA',
        hinitP _ hsP'⟩
    rw [Prod.map_id, PMF.map_id]
    rcases ch with c | c
    · obtain ⟨heq, hSimL⟩ := wordAdvMachine_step_inl (step' C) c w s₁
      refine ⟨heq, fun a s' hx => ?_⟩
      obtain ⟨⟨r', sP₂⟩, hmemP, ⟨⟩⟩ := (PMF.mem_support_map_iff _ _ _).mp (hSimL ▸ heq ▸ hx)
      exact ⟨by nlinarith, (hstepP _ _ hinvP _ hmemP).2⟩
    · obtain ⟨heqA, hsuppA⟩ := hStepEq C w s₁.1 hw (by nlinarith)
        (fun q st => Machine.closeEval (((corruptRouter C (π κ C)).handle (.inr q)).run st)) invP
        (fun q s hs x hx => hstepP (.inr q) s hs x hx) s₁.2 hinvP
      obtain ⟨heq, hSimR⟩ := wordAdvMachine_step_inr (step' C) c w s₁ heqA
      refine ⟨heq, fun a s' hx => ?_⟩
      obtain ⟨⟨⟨_, _⟩, _⟩, hy, ⟨⟩⟩ := (PMF.mem_support_map_iff _ _ _).mp (hSimR ▸ heq ▸ hx)
      obtain ⟨hgrow, hinv'⟩ := hsuppA _ _ _ hy
      exact ⟨by nlinarith, hinv'⟩

/-! ### 3. Runtime-indexed `ConcreteProfile` and asymptotic recovery -/

section RuntimeProfile

variable {n : ℕ} {I O N₁ R₁ N₂ R₂ NQ NR Q R : Type}

/-- Lift an asymptotic `UC.Computational.Profile` and reply-cap floor `minCap : ℕ → ℕ` into a
`RuntimeBudget`-indexed `ConcreteProfile`.

Note: `RuntimeBudget` and `WithinRuntime` bound only `(Z, draw)` and do not constrain the
adversary `A` by the concrete budget. Consequently, `ConcreteEmulates` on `ofRuntime` with a single
`A`-independent negligible error surface applies only to fixed-adversary or uniformly
adversary-bounded profiles or `A`-independent statistical bounds (not computational or
query-bounded protocols over `Profile.all`; use `ConcreteProfile.ofFullRuntime` when `minCap κ`
uniformly (independently of `A`) bounds encoded `execMachine` replies at
`WordInterface.exec party control` in both real and ideal executions, covering control replies
alongside party and routed-network replies across all `p`-admitted tests; existential
per-`(A, C, Z)` `ReplyCap` profiles such as `Profile.withAdversaryCap` and `Profile.execCut` do
not suffice over unbounded-reply control ports). -/
@[expose] def ConcreteProfile.ofRuntime
    (party : WordPort (Fin n × I) (Option O)) (control : WordPort Q R)
    (p : Profile n I O NQ NR Q R) (minCap : ℕ → ℕ) :
    ConcreteProfile n I O NQ NR Q R RuntimeBudget where
  adversary := p.Eligible control
  tester κ b A C Z draw :=
    p.tester A C Z ∧ minCap κ ≤ b.replyCap ∧ WithinRuntime party control κ b Z draw

/-- **Concrete-to-asymptotic recovery for `RuntimeBudget` (`ConcreteWitness`):** lifts a
`ConcreteWitness` on `ConcreteProfile.ofRuntime` (with polynomially bounded reply-cap floor
`minCap₁`) to an asymptotic `UC.Computational.Witness`. Because `A` is fixed outside `ε`, this
recovery holds for arbitrary fixed adversaries `A`. -/
theorem ConcreteWitness.toWitness_runtime
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {p : Profile n I O N₁ R₁ Q R} {t : Profile n I O N₂ R₂ Q R}
    {minCap₁ minCap₂ : ℕ → ℕ}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {A : ExecAdversary n I O N₁ R₁ Q R} {S : ExecAdversary n I O N₂ R₂ Q R}
    {Φ : ℕ → RuntimeBudget → RuntimeBudget} {ε : ℕ → RuntimeBudget → ℝ≥0}
    (hcap : PolynomiallyBounded minCap₁)
    (w : ConcreteWitness (ConcreteProfile.ofRuntime party control p minCap₁)
      (ConcreteProfile.ofRuntime party control t minCap₂) X F A S Φ ε)
    (hneg : ∀ budget : ℕ → RuntimeBudget, RuntimeBudget.IsPolynomial budget →
      Negligible (fun κ => ε κ (budget κ))) :
    Witness party control p t X F A S :=
  w.toWitness RuntimeBudget.IsPolynomial id
    (fun _ _ hz ⟨_, _, _, ht⟩ => ⟨hz.1, ht.1⟩)
    (fun _ _ hz _ hdraw =>
      let ⟨budget, hpoly, hle, hrun⟩ := exists_polyRuntimeSchedule hz.1 hdraw minCap₁ hcap
      ⟨budget, hpoly, Filter.Eventually.of_forall fun κ => ⟨hz.2, hle κ, hrun κ⟩⟩)
    hneg

/-- **Concrete-to-asymptotic recovery for `RuntimeBudget` (`ConcreteEmulates`):** lifts a
`ConcreteEmulates` on `ConcreteProfile.ofRuntime` to asymptotic `UC.Computational.EmulatesOn`.

Because `ConcreteProfile.ofRuntime` does not constrain `A` by `b`, the joint premises `(h, hneg)`
require an `A`-independent error surface `ε` and are satisfiable only for fixed/uniformly-bounded
adversary profiles or `A`-independent statistical bounds (e.g., zero-error or query-independent
protocols). For computational or query-bounded protocols over unrestricted strict-PPT adversary
classes such as `Profile.all`, use `ConcreteProfile.ofFullRuntime` and
`ConcreteEmulates.toEmulatesOn_fullRuntime` when `minCap₁ κ` uniformly (independently of `A`)
bounds encoded `execMachine` replies at `WordInterface.exec party control` (both real
`execMachine X A` and ideal `execMachine F S`, covering control replies alongside party and
routed-network replies) across all `p`-admitted tests (e.g., control ports whose encoded replies
fit in `minCap₁ κ`, or profiles `p` enforcing a uniform `≤ minCap₁ κ` bound such as
`ExecReplyBoundedOn ... (minCap₁ κ)`; existential per-`(A, C, Z)` `ReplyCap` profiles such as
`Profile.withAdversaryCap` and `Profile.execCut` do not suffice over unbounded-reply control
ports). -/
theorem ConcreteEmulates.toEmulatesOn_runtime
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {p : Profile n I O N₁ R₁ Q R} {t : Profile n I O N₂ R₂ Q R}
    {minCap₁ minCap₂ : ℕ → ℕ}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {Φ : ℕ → RuntimeBudget → RuntimeBudget} {ε : ℕ → RuntimeBudget → ℝ≥0}
    (hcap : PolynomiallyBounded minCap₁)
    (h : ConcreteEmulates (ConcreteProfile.ofRuntime party control p minCap₁)
      (ConcreteProfile.ofRuntime party control t minCap₂) X F Φ ε)
    (hneg : ∀ budget : ℕ → RuntimeBudget, RuntimeBudget.IsPolynomial budget →
      Negligible (fun κ => ε κ (budget κ))) :
    EmulatesOn party control p t X F :=
  h.toEmulatesOn RuntimeBudget.IsPolynomial (fun _ hA => hA) (fun _ hS => hS)
    (fun _ _ _ _ _ _ hz ⟨_, _, _, ht⟩ => ⟨hz.1, ht.1⟩)
    (fun _ _ _ _ hz _ hdraw =>
      let ⟨budget, hpoly, hle, hrun⟩ := exists_polyRuntimeSchedule hz.1 hdraw minCap₁ hcap
      ⟨budget, hpoly, Filter.Eventually.of_forall fun κ => ⟨hz.2, hle κ, hrun κ⟩⟩)
    hneg

/-- Lift an asymptotic `UC.Computational.Profile` and reply-cap floor `minCap : ℕ → ℕ` into a
`FullRuntimeBudget`-indexed `ConcreteProfile` enforcing finite-control runtime budgets on the
adversary `A` (`WithinAdvControlTime`) alongside `(Z, draw)` (`WithinRuntime`). Use this profile
constructor (and `ConcreteEmulates.toEmulatesOn_fullRuntime`) for computational or query-bounded
protocols over strict-PPT adversary classes such as `Profile.all` when `minCap κ` uniformly
(independently of `A`) bounds encoded `execMachine` replies at
`WordInterface.exec party control` (in both real and ideal executions, covering control replies
alongside party and routed-network replies) across all `p`-admitted tests (e.g., control ports
whose encoded replies fit in `minCap κ`, or profiles `p` enforcing a uniform `≤ minCap κ` bound
such as `ExecReplyBoundedOn ... (minCap κ)`). Because `p.tester` does not receive `b.replyCap`
and `ofFullRuntime.tester` enforces only `minCap κ ≤ b.replyCap`, `p` cannot substitute for
`minCap`; over unbounded-reply control ports, existential per-`(A, C, Z)` `ReplyCap` profiles
(`Profile.withAdversaryCap`, `Profile.execCut`) do not suffice. -/
@[expose] def ConcreteProfile.ofFullRuntime
    (party : WordPort (Fin n × I) (Option O)) (control : WordPort Q R)
    (p : Profile n I O NQ NR Q R) (minCap : ℕ → ℕ) :
    ConcreteProfile n I O NQ NR Q R FullRuntimeBudget where
  adversary := p.Eligible control
  tester κ b A C Z draw :=
    p.tester A C Z ∧ minCap κ ≤ b.replyCap ∧
      WithinFullRuntime party p.network control κ b A Z draw

/-- **Concrete-to-asymptotic recovery for `FullRuntimeBudget` (`ConcreteWitness`):** lifts a
`ConcreteWitness` on `ConcreteProfile.ofFullRuntime` (for a strict-PPT adversary `A` and
polynomially bounded reply-cap floor `minCap₁`) to an asymptotic `UC.Computational.Witness`. -/
theorem ConcreteWitness.toWitness_fullRuntime
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {p : Profile n I O N₁ R₁ Q R} {t : Profile n I O N₂ R₂ Q R}
    {minCap₁ minCap₂ : ℕ → ℕ}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {A : ExecAdversary n I O N₁ R₁ Q R} {S : ExecAdversary n I O N₂ R₂ Q R}
    {Φ : ℕ → FullRuntimeBudget → FullRuntimeBudget} {ε : ℕ → FullRuntimeBudget → ℝ≥0}
    (hA : A.IsPPT p.network control)
    (hcap : PolynomiallyBounded minCap₁)
    (w : ConcreteWitness (ConcreteProfile.ofFullRuntime party control p minCap₁)
      (ConcreteProfile.ofFullRuntime party control t minCap₂) X F A S Φ ε)
    (hneg : ∀ budget : ℕ → FullRuntimeBudget, FullRuntimeBudget.IsPolynomial budget →
      Negligible (fun κ => ε κ (budget κ))) :
    Witness party control p t X F A S :=
  w.toWitness FullRuntimeBudget.IsPolynomial id
    (fun _ _ hz ⟨_, _, _, ht⟩ => ⟨hz.1, ht.1⟩)
    (fun _ _ hz _ hdraw =>
      let ⟨budget, hpoly, hle, hrun⟩ :=
        exists_polyFullRuntimeSchedule hA hz.1 hdraw minCap₁ hcap
      ⟨budget, hpoly, Filter.Eventually.of_forall fun κ => ⟨hz.2, hle κ, hrun κ⟩⟩)
    hneg

/-- **Concrete-to-asymptotic recovery for `FullRuntimeBudget` (`ConcreteEmulates`):** lifts a
`ConcreteEmulates` on `ConcreteProfile.ofFullRuntime` to asymptotic `UC.Computational.EmulatesOn`,
applying `ConcreteWitness.toWitness_fullRuntime` to each eligible adversary `A`'s concrete
witness. For computational or query-bounded protocols with negligible `ε` (as opposed to
zero-error or `A`-independent statistical bounds, which stay satisfiable at `minCap₁ = 0`),
satisfiability of the concrete premise over unrestricted classes such as `Profile.all`
additionally requires `minCap₁ κ` to uniformly (independently of `A`) bound encoded `execMachine`
replies at `WordInterface.exec party control` (both real `execMachine X A` and ideal
`execMachine F S`, covering control replies alongside party and routed-network replies) across
all `p`-admitted tests (e.g., control ports whose encoded replies fit in `minCap₁ κ`, or profiles
`p` enforcing a uniform `≤ minCap₁ κ` bound such as `ExecReplyBoundedOn ... (minCap₁ κ)`);
existential per-`(A, C, Z)` `ReplyCap` profiles (`Profile.withAdversaryCap`, `Profile.execCut`)
do not suffice over unbounded-reply control ports. -/
theorem ConcreteEmulates.toEmulatesOn_fullRuntime
    {party : WordPort (Fin n × I) (Option O)} {control : WordPort Q R}
    {p : Profile n I O N₁ R₁ Q R} {t : Profile n I O N₂ R₂ Q R}
    {minCap₁ minCap₂ : ℕ → ℕ}
    {X : Protocol n I O N₁ R₁} {F : Protocol n I O N₂ R₂}
    {Φ : ℕ → FullRuntimeBudget → FullRuntimeBudget} {ε : ℕ → FullRuntimeBudget → ℝ≥0}
    (hcap : PolynomiallyBounded minCap₁)
    (h : ConcreteEmulates (ConcreteProfile.ofFullRuntime party control p minCap₁)
      (ConcreteProfile.ofFullRuntime party control t minCap₂) X F Φ ε)
    (hneg : ∀ budget : ℕ → FullRuntimeBudget, FullRuntimeBudget.IsPolynomial budget →
      Negligible (fun κ => ε κ (budget κ))) :
    EmulatesOn party control p t X F :=
  fun A hA =>
    let ⟨S, w⟩ := h A hA
    ⟨S, w.toWitness_fullRuntime hA.1 hcap hneg⟩

end RuntimeProfile

/-! ### 4. Parameterized `< 1` concrete runtime sharpness and non-vacuity witness -/

open UCSharpnessInternal in
private theorem isOraclePPTOn_headTriggerQuery :
    let iface := WordInterface.exec bitPartyPort bitNetPort
    IsOraclePPTOn (Operation := iface.Channel) encEnvParam encBool fun e =>
      (fun r => (bitPartyPort.replyDecoder.decode r).getD false) <$>
        (iface.reply (.inl ((0 : Fin 1), e.aux.headD false)) <$>
          ProbOracleComp.lowerWith iface e.replyBound
            (ProbOracleComp.query (spec := execSpec 1 Bool Bool
              (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
              (.inl ((0 : Fin 1), e.aux.headD false)))) := by
  let iface := WordInterface.exec bitPartyPort bitNetPort
  have hhead : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false)
      encEnvParam encBool := by
    have h : ComputableInPolyTime (fun l : List Bool => l.headD false) encBits encBool := by
      have hhd : ComputableInPolyTime (fun l : List Bool => l.head?)
          encBits (encSilentOption encBool) := by
        realize_ppt
      exact (ComputableInPolyTime.optionGetDWithInput
        hhd (ComputableInPolyTime.const false)).of_enc_eq fun l => by cases l <;> rfl
    exact h.comp (by realize_ppt)
  have hcall := iface.isOraclePPTOn_lowerWith_query
    (input := encEnvParam)
    (query := fun e : EnvParam =>
      (Sum.inl ((0 : Fin 1), e.aux.headD false) : (Fin 1 × Bool) ⊕ RoutedNetQ 1 Bool Unit))
    (limit := fun e : EnvParam => e.replyBound)
    (by
      change ComputableInPolyTime (fun _ : EnvParam => (Sum.inl () : iface.Channel))
        encEnvParam (encFinite iface.Channel)
      realize_ppt)
    (by
      change ComputableInPolyTime
        (fun e : EnvParam =>
          encProd (encFinEnum (Fin 1)) encBool ((0 : Fin 1), e.aux.headD false))
        encEnvParam encBits
      realize_ppt)
    (by realize_ppt)
  have hdec : ComputableInPolyTime
      (fun w : List Bool => (bitPartyPort.replyDecoder.decode w).getD false)
      encBits encBool := by
    have h1 := bitPartyPort.replyDecoder.computableInPolyTime
    have h2 : ComputableInPolyTime (fun o : Option Bool => o.getD false)
        bitPartyPort.reply encBool := by
      change ComputableInPolyTime (fun o : Option Bool => o.getD false)
        (encSilentOption encBool) encBool
      exact ComputableInPolyTime.optionGetDWithInput
        ComputableInPolyTime.id' (ComputableInPolyTime.const false)
    exact h2.comp h1
  exact hcall.map hdec

namespace UCSharpnessInternal

/-- `headTriggerEnv` is uniform strict oracle PPT over `(bitPartyPort, bitNetPort)`. -/
theorem isPPT_headTriggerEnv : headTriggerEnv.IsPPT bitPartyPort bitNetPort := by
  let iface := WordInterface.exec bitPartyPort bitNetPort
  have hcond : ComputableInPolyTime (fun e : EnvParam => e.aux.isEmpty) encEnvParam encBool := by
    have h : ComputableInPolyTime (fun l : List Bool => l.isEmpty) encBits encBool := by
      realize_ppt
    exact h.comp (by realize_ppt)
  refine (IsOraclePPTOn.cond hcond
    ((ComputableInPolyTime.const (encIn := encEnvParam) (encOut := encBool)
      false).isPPTOn.isOraclePPTOn) isOraclePPTOn_headTriggerQuery).congr fun e State oracle s => ?_
  cases h : e.aux with
  | nil =>
    simp only [headTriggerEnv, List.isEmpty_nil, ↓reduceIte, ProbOracleComp.lowerWith_pure,
      ProbOracleComp.runWith_sample, ProbComp.eval_pure, PMF.pure_map, ProbOracleComp.runWith_pure]
  | cons bit rest =>
    have hfun :
        (fun a : Option Bool =>
          (bitPartyPort.replyDecoder.decode (iface.reply (.inl ((0 : Fin 1), bit)) a)).getD false) =
        fun r => r.getD false := by
      funext r
      exact congrArg (·.getD false) (bitPartyPort.replyDecoder.decode_enc r)
    simp only [headTriggerEnv, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      List.headD_cons, queryParty, ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure]
    rw [Functor.map_map, hfun, map_eq_bind_pure_comp]
    rfl

/-- Every execution reply on `(bitPartyPort, bitNetPort)` encodes within `3` bits. -/
theorem length_bitExecReply_le
    (q : (Fin 1 × Bool) ⊕ RoutedNetQ 1 Bool Unit)
    (r : execSpec 1 Bool Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit) q) :
    ((WordInterface.exec bitPartyPort bitNetPort).reply q r).length ≤ 3 := by
  have hopt : ∀ o : Option Bool, (encSilentOption encBool o).length ≤ 2 := by
    rintro (_ | (_ | _)) <;> decide
  have hsum : ∀ x : Option Bool ⊕ Unit,
      (encSum (encSilentOption encBool) encUnit x).length ≤ 3 := fun
    | .inl none => by decide
    | .inl (some false) => by decide
    | .inl (some true) => by decide
    | .inr () => by decide
  rcases q with ⟨_, _⟩ | (⟨_, _⟩ | ⟨⟩)
  · exact (hopt r).trans (by decide)
  · exact hsum r
  · exact hsum r

private theorem eval_exec_bitProto_eq_of_runEq (π : Protocol 1 Bool Bool Unit Unit)
    (C : Finset (Fin 1)) (κ : ℕ) (z : List Bool)
    {Z Z' : Environment 1 Bool Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)}
    (rc : ℕ) (hrc : 3 ≤ rc)
    (hEq : ∀ {σ : Type}
      (oracle : (q : (Fin 1 × Bool) ⊕ RoutedNetQ 1 Bool Unit) →
        StateT σ PMF (execSpec 1 Bool Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit) q))
      (inv : σ → Prop),
      (∀ q s, inv s → ∀ x ∈ (oracle q s).support,
        ((WordInterface.exec bitPartyPort bitNetPort).reply q x.1).length ≤ rc ∧ inv x.2) →
      ∀ s, inv s →
        (ProbOracleComp.runWith oracle (Z κ z) s).map Prod.fst =
          (ProbOracleComp.runWith oracle (Z' κ z) s).map Prod.fst) :
    (exec π (dummyAdversary 1 _ _) C Z κ z).eval =
      (exec π (dummyAdversary 1 _ _) C Z' κ z).eval := by
  rw [exec_dummyAdversary, exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval,
    Machine.eval_run_eq_bind_closeEval]
  congr 1
  funext s
  rw [Machine.closeEval_runFrom, Machine.closeEval_runFrom]
  exact hEq _ (fun _ => True)
    (fun q _ _ x _ => ⟨(length_bitExecReply_le q x.1).trans hrc, trivial⟩) s trivial

/-- Any environment `Z` equivalent up to `rc ≥ 3`-bit replies to a `Q`-query environment `Z'`
distinguishes `silentCoinProto` from `dyadicCoinProto b num` under `dummyAdversary` with advantage
at most `Q * (num / 2 ^ b)`. -/
theorem advantage_exec_silent_dyadic_le (b num κ Q : ℕ) (hlt : num < 2 ^ b)
    (C : Finset (Fin 1)) (z : List Bool)
    {Z Z' : Environment 1 Bool Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)}
    (rc : ℕ) (hrc : 3 ≤ rc) (hZQ : ProbOracleComp.IsQueryBounded (Z' κ z) Q)
    (hEq : ∀ {σ : Type}
      (oracle : (q : (Fin 1 × Bool) ⊕ RoutedNetQ 1 Bool Unit) →
        StateT σ PMF (execSpec 1 Bool Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit) q))
      (inv : σ → Prop),
      (∀ q s, inv s → ∀ x ∈ (oracle q s).support,
        ((WordInterface.exec bitPartyPort bitNetPort).reply q x.1).length ≤ rc ∧ inv x.2) →
      ∀ s, inv s →
        (ProbOracleComp.runWith oracle (Z κ z) s).map Prod.fst =
          (ProbOracleComp.runWith oracle (Z' κ z) s).map Prod.fst) :
    Game.advantage (exec silentCoinProto (dummyAdversary 1 _ _) C Z κ z).eval
      (exec (dyadicCoinProto b num) (dummyAdversary 1 _ _) C Z κ z).eval ≤
      (Q : ℝ≥0) * ((num : ℝ≥0) / (2 : ℝ≥0) ^ b) := by
  obtain ⟨f, s₀, hinitS, hinitD, hhandle⟩ := exists_stateEquiv_silent_dyadic hlt κ C
  rw [eval_exec_bitProto_eq_of_runEq silentCoinProto C κ z rc hrc hEq,
    eval_exec_bitProto_eq_of_runEq (dyadicCoinProto b num) C κ z rc hrc hEq,
    exec_dummyAdversary, exec_dummyAdversary]
  have hclos := Machine.closeTo_eval_run_of_isQueryBounded
    (corruptRouter C (silentCoinProto κ C)) (corruptRouter C (dyadicCoinProto b num κ C)) f
    (δ := 0) (ε := ((num : ℝ≥0) / (2 : ℝ≥0) ^ b : ℝ≥0))
    (by rw [hinitS, hinitD, PMF.pure_map]; exact CloseTo.refl _)
    (closeTo_closeEval_corruptRouter_handle C (silentCoinProto κ C) (dyadicCoinProto b num κ C) f
      hhandle)
    hZQ
  exact Game.closeTo_iff_advantage_le.mp (by
    simpa only [zero_add, ENNReal.coe_mul, ENNReal.coe_natCast] using hclos)

/-- One-party protocol that latches a single `num / 2 ^ b`-biased dyadic coin at initialization,
returning `some c` on party trigger `true` and `some false` on `false`, while ignoring network
queries. Latching the coin once in `init` yields an exact query-independent concrete upper bound
`(num : ℝ≥0) / 2 ^ b` matching the single-query lower bound of `headTriggerEnv`. -/
noncomputable def latchedDyadicCoinProto (b num : ℕ) : Protocol 1 Bool Bool Unit Unit :=
  fun _ _ => {
    State := Bool
    init := dyadicCoin b num
    handle := fun q c => match q with
      | .inl (_, trigger) => pure (some (trigger && c), c)
      | .inr _ => pure ((), c)
  }

private theorem eval_exec_latchedDyadicCoinProto (b num : ℕ)
    (A : ExecAdversary 1 Bool Bool Unit Unit (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
    (k : ℕ) (z : List Bool) :
    (exec (latchedDyadicCoinProto b num) A ∅ headTriggerEnv k z).eval =
      match z with
      | [] => PMF.pure false
      | bit :: _ => if bit then (dyadicCoin b num).eval else PMF.pure false := by
  rw [exec, Machine.eval_run_eq_bind_closeEval]
  let pair : Bool → (liftAdversary (A k ∅)).State →
      (execMachine (latchedDyadicCoinProto b num) A k ∅).State := fun c sA => (sA, c)
  have hMinit : (execMachine (latchedDyadicCoinProto b num) A k ∅).init.eval =
      (dyadicCoin b num).eval.bind fun c =>
        ((liftAdversary (A k ∅)).init.eval).map (pair c) := by
    change ((dyadicCoin b num) >>= fun c =>
      (liftAdversary (A k ∅)).init >>= fun sA => pure (sA, c)).eval = _
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, pair]
    rfl
  rw [hMinit, PMF.bind_bind]
  have hbody : ∀ (c : Bool) (sA : (liftAdversary (A k ∅)).State),
      (Machine.closeEval ((execMachine (latchedDyadicCoinProto b num) A k ∅).runFrom
        (headTriggerEnv k z) (pair c sA))).map Prod.fst =
        match z with
        | [] => PMF.pure false
        | bit :: _ => PMF.pure (bit && c) := fun c sA => by
    cases z with
    | nil =>
      dsimp only [headTriggerEnv]
      simp only [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    | cons bit _ =>
      dsimp only [headTriggerEnv, queryParty]
      rw [Machine.runFrom_bind, Machine.runFrom_query,
        execMachine_handle_inl_of_notMem (latchedDyadicCoinProto b num) A k ∅ (by decide),
        Machine.closeEval_bind, PMF.map_bind]
      dsimp only [latchedDyadicCoinProto, Machine.closeEval, StateT.run]
      simp only [map_pure, Machine.runFrom_pure, Machine.closeProgram_pure, ProbComp.eval_pure,
        PMF.pure_bind, PMF.pure_map, Option.getD_some, pair]
  cases z with
  | nil =>
    simp only [PMF.bind_map, Function.comp_def, hbody, PMF.bind_const]
  | cons bit _ =>
    cases bit
    · simp only [PMF.bind_map, Function.comp_def, hbody, Bool.false_and, PMF.bind_const,
        Bool.false_eq_true, ↓reduceIte]
    · simp only [PMF.bind_map, Function.comp_def, hbody, Bool.true_and, PMF.bind_const,
        PMF.bind_pure, ↓reduceIte]

private theorem advantage_exec_silent_latchedDyadic_le (b num κ Q : ℕ) (hlt : num < 2 ^ b)
    (C : Finset (Fin 1)) (z : List Bool)
    {Z Z' : Environment 1 Bool Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)}
    (rc : ℕ) (hrc : 3 ≤ rc) (hZQ : ProbOracleComp.IsQueryBounded (Z' κ z) Q)
    (hEq : ∀ {σ : Type}
      (oracle : (q : (Fin 1 × Bool) ⊕ RoutedNetQ 1 Bool Unit) →
        StateT σ PMF (execSpec 1 Bool Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit) q))
      (inv : σ → Prop),
      (∀ q s, inv s → ∀ x ∈ (oracle q s).support,
        ((WordInterface.exec bitPartyPort bitNetPort).reply q x.1).length ≤ rc ∧ inv x.2) →
      ∀ s, inv s →
        (ProbOracleComp.runWith oracle (Z κ z) s).map Prod.fst =
          (ProbOracleComp.runWith oracle (Z' κ z) s).map Prod.fst) :
    Game.advantage (exec silentCoinProto (dummyAdversary 1 _ _) C Z κ z).eval
      (exec (latchedDyadicCoinProto b num) (dummyAdversary 1 _ _) C Z κ z).eval ≤
      (num : ℝ≥0) / (2 : ℝ≥0) ^ b := by
  rw [eval_exec_bitProto_eq_of_runEq silentCoinProto C κ z rc hrc hEq,
    eval_exec_bitProto_eq_of_runEq (latchedDyadicCoinProto b num) C κ z rc hrc hEq,
    exec_dummyAdversary, exec_dummyAdversary]
  let rep : (silentCoinProto κ C).State → (latchedDyadicCoinProto b num κ C).State := fun _ => false
  let s₀ : (silentCoinProto κ C).State := ()
  have hinit : CloseTo ((corruptRouter C (silentCoinProto κ C)).init.eval.map rep)
      (corruptRouter C (latchedDyadicCoinProto b num κ C)).init.eval
      (((num : ℝ≥0) / (2 : ℝ≥0) ^ b : ℝ≥0) : ℝ≥0∞) := by
    change CloseTo ((PMF.pure s₀).map rep) (dyadicCoin b num).eval _
    rw [PMF.pure_map]
    exact Game.closeTo_iff_advantage_le.mpr (advantage_dyadicCoinProto_lt hlt).le
  have hhandle : ∀ q s,
      CloseTo
        ((Machine.closeEval (((silentCoinProto κ C).handle q).run s)).map (Prod.map id rep))
        (Machine.closeEval (((latchedDyadicCoinProto b num κ C).handle q).run (rep s))) 0 := by
    intro q s
    rcases q with ⟨_, trigger⟩ | ⟨⟩
    · change CloseTo ((Machine.closeEval (pure (some false, s))).map (Prod.map id rep))
        (Machine.closeEval (pure (some (trigger && false), false))) 0
      simp only [Bool.and_false, Machine.closeEval, Machine.closeProgram_pure, ProbComp.eval_pure,
        PMF.pure_map, rep]
      exact CloseTo.refl _
    · change CloseTo ((Machine.closeEval (pure ((), s))).map (Prod.map id rep))
        (Machine.closeEval (pure ((), false))) 0
      simp only [Machine.closeEval, Machine.closeProgram_pure, ProbComp.eval_pure, PMF.pure_map,
        rep]
      exact CloseTo.refl _
  have hclos := Machine.closeTo_eval_run_of_isQueryBounded
    (corruptRouter C (silentCoinProto κ C)) (corruptRouter C (latchedDyadicCoinProto b num κ C)) rep
    (δ := ((num : ℝ≥0) / (2 : ℝ≥0) ^ b : ℝ≥0)) (ε := 0) hinit
    (closeTo_closeEval_corruptRouter_handle C (silentCoinProto κ C)
      (latchedDyadicCoinProto b num κ C) rep hhandle)
    hZQ
  exact Game.closeTo_iff_advantage_le.mp (by simpa only [mul_zero, add_zero] using hclos)

end UCSharpnessInternal

open UCSharpnessInternal in
private theorem concreteWitness_silent_latchedDyadic (b num : ℕ) (hlt : num < 2 ^ b) :
    let A := dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)
    let p := ConcreteProfile.ofRuntime bitPartyPort bitNetPort (Profile.all bitNetPort) (fun _ => 3)
    ConcreteWitness p p silentCoinProto (latchedDyadicCoinProto b num) A A (fun _ r => r)
      (fun _ _ => (num : ℝ≥0) / (2 : ℝ≥0) ^ b) := by
  refine ⟨⟨Adversary.isPPT_dummyAdversary 1 bitNetPort, trivial⟩, fun _ _ _ _ _ h => h,
    fun κ r C Z draw h => ?_⟩
  obtain ⟨_, hcap, hEnv, _, hAux⟩ := h
  obtain ⟨Z', _, hExt, hEq⟩ := exists_queryBounded_equiv_of_withinEnvControlTime hEnv hcap
  refine Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz => ?_
  exact advantage_exec_silent_latchedDyadic_le b num κ r.env.steps hlt C z 3 le_rfl (hExt κ z)
    (hEq z (hAux z hz))

open UCSharpnessInternal in
private theorem exists_headTrigger_schedule :
    ∃ (draw : Sampler) (budget : ℕ → RuntimeBudget),
      draw = (fun κ => pure (true :: List.replicate κ true)) ∧
      IsPPTOn encUnary encBits draw ∧
      RuntimeBudget.IsPolynomial budget ∧
      (∀ κ, 3 ≤ (budget κ).replyCap) ∧
      (∀ κ, κ + 1 ≤ (budget κ).auxLen) ∧
      ∀ κ, WithinRuntime bitPartyPort bitNetPort κ (budget κ) headTriggerEnv draw := by
  let draw : Sampler := fun κ => pure (true :: List.replicate κ true)
  have hdraw : IsPPTOn encUnary encBits draw :=
    ((show ComputableInPolyTime (fun κ : ℕ => κ + 1) encUnary encUnary by
      realize_ppt).of_enc_eq fun κ => by
        simp only [encUnary_apply, encBits_apply, List.replicate_succ]).isPPTOn
  obtain ⟨budget, hpoly, hcap, hrun⟩ :=
    exists_polyRuntimeSchedule isPPT_headTriggerEnv hdraw (fun _ => 3) (.const 3)
  have haux : ∀ κ, κ + 1 ≤ (budget κ).auxLen := fun κ => by
    have hz := (hrun κ).2.2 (true :: List.replicate κ true)
      (by simp only [draw, ProbComp.eval_pure, PMF.mem_support_pure_iff])
    simpa only [List.length_cons, List.length_replicate] using hz
  exact ⟨draw, budget, rfl, hdraw, hpoly, hcap, haux, hrun⟩

open UCSharpnessInternal in
/-- **Parameterized `< 1` exact-sharpness and input-reading non-vacuity witness for concrete
runtime UC:** there exists a single `RuntimeBudget.IsPolynomial` schedule `budget` (uniform over
all `(b, num)`, with `3 ≤ (budget κ).replyCap` and `κ + 1 ≤ (budget κ).auxLen`) certifying
`WithinRuntime` for the explicit input-reading strict-PPT environment `headTriggerEnv` and
length-`κ + 1` sampler `draw κ = pure (true :: List.replicate κ true)` over
`(bitPartyPort, bitNetPort)` such that, for every binary precision `b` and `0 < num < 2 ^ b`
and `p = ConcreteProfile.ofRuntime bitPartyPort bitNetPort (Profile.all bitNetPort) (fun _ => 3)`:
1. `(silentCoinProto, latchedDyadicCoinProto b num)` admits a concrete runtime `ConcreteWitness`
   with exact `< 1` error `(num : ℝ≥0) / 2 ^ b` across all static corruption sets and all
   `WithinRuntime` environments and samplers;
2. `headTriggerEnv` attains exact distinguishing advantage `(num : ℝ≥0) / 2 ^ b < 1` on `draw κ`
   against every simulator `S`, and contrasting advantage `0` on `false :: List.replicate κ true`
   (of the same length `κ + 1 ≤ (budget κ).auxLen`);
3. every strictly tighter `ConcreteWitness` (`∃ κ, ε κ (budget κ) < (num : ℝ≥0) / 2 ^ b`, for every
   simulator `S` and transformer `Φ`), every strictly tighter `ConcreteEmulates`, every asymptotic
   `UC.Computational.Witness` (for every `S`), and asymptotic `UC.Computational.EmulatesOn` are
   refuted. -/
theorem exists_runtime_concreteWitness_sharpness :
    let A := dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)
    let p := ConcreteProfile.ofRuntime bitPartyPort bitNetPort (Profile.all bitNetPort) (fun _ => 3)
    let draw : Sampler := fun κ => pure (true :: List.replicate κ true)
    ∃ budget : ℕ → RuntimeBudget,
      headTriggerEnv.IsPPT bitPartyPort bitNetPort ∧
      IsPPTOn encUnary encBits draw ∧
      RuntimeBudget.IsPolynomial budget ∧
      (∀ κ, 3 ≤ (budget κ).replyCap) ∧
      (∀ κ, κ + 1 ≤ (budget κ).auxLen) ∧
      (∀ κ, WithinRuntime bitPartyPort bitNetPort κ (budget κ) headTriggerEnv draw) ∧
      ∀ (b num : ℕ), 0 < num → num < 2 ^ b →
        let X := silentCoinProto
        let Y := latchedDyadicCoinProto b num
        ConcreteWitness p p X Y A A (fun _ r => r) (fun _ _ => (num : ℝ≥0) / (2 : ℝ≥0) ^ b) ∧
        ((num : ℝ≥0) / (2 : ℝ≥0) ^ b < 1) ∧
        (∀ (S : ExecAdversary 1 Bool Bool Unit Unit
          (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)) (κ : ℕ),
          Game.advantage (sampled (exec X A ∅ headTriggerEnv) draw κ)
            (sampled (exec Y S ∅ headTriggerEnv) draw κ) = (num : ℝ≥0) / (2 : ℝ≥0) ^ b) ∧
        (∀ (S : ExecAdversary 1 Bool Bool Unit Unit
          (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)) (κ : ℕ),
          Game.advantage
            (exec X A ∅ headTriggerEnv κ (false :: List.replicate κ true)).eval
            (exec Y S ∅ headTriggerEnv κ (false :: List.replicate κ true)).eval = 0) ∧
        (∀ (S : ExecAdversary 1 Bool Bool Unit Unit
          (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
          (Φ : ℕ → RuntimeBudget → RuntimeBudget) (ε : ℕ → RuntimeBudget → ℝ≥0),
          (∃ κ, ε κ (budget κ) < (num : ℝ≥0) / (2 : ℝ≥0) ^ b) →
          ¬ ConcreteWitness p p X Y A S Φ ε) ∧
        (∀ (Φ : ℕ → RuntimeBudget → RuntimeBudget) (ε : ℕ → RuntimeBudget → ℝ≥0),
          (∃ κ, ε κ (budget κ) < (num : ℝ≥0) / (2 : ℝ≥0) ^ b) →
          ¬ ConcreteEmulates p p X Y Φ ε) ∧
        (∀ (S : ExecAdversary 1 Bool Bool Unit Unit
          (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)),
          ¬ Witness bitPartyPort bitNetPort (Profile.all bitNetPort) (Profile.all bitNetPort)
            X Y A S) ∧
        ¬ EmulatesOn bitPartyPort bitNetPort (Profile.all bitNetPort) (Profile.all bitNetPort)
          X Y := by
  obtain ⟨draw, budget, hdraw_eq, hdraw, hpoly, hcap, haux, hrun⟩ := exists_headTrigger_schedule
  subst hdraw_eq
  refine ⟨budget, isPPT_headTriggerEnv, hdraw, hpoly, hcap, haux, hrun, fun b num hpos hlt => ?_⟩
  have hadv : ∀ (S : ExecAdversary 1 Bool Bool Unit Unit
      (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)) (κ : ℕ),
      Game.advantage
        (sampled (exec silentCoinProto (dummyAdversary 1 _ _) ∅ headTriggerEnv)
          (fun κ => pure (true :: List.replicate κ true)) κ)
        (sampled (exec (latchedDyadicCoinProto b num) S ∅ headTriggerEnv)
          (fun κ => pure (true :: List.replicate κ true)) κ) =
        (num : ℝ≥0) / (2 : ℝ≥0) ^ b := fun S κ => by
    simp only [sampled, ProbComp.eval_pure, PMF.pure_bind,
      eval_exec_silentCoinProto, eval_exec_latchedDyadicCoinProto, ↓reduceIte,
      advantage_dyadicCoinProto_lt hlt]
  have hzero : ∀ (S : ExecAdversary 1 Bool Bool Unit Unit
      (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)) (κ : ℕ),
      Game.advantage
        (exec silentCoinProto (dummyAdversary 1 _ _) ∅ headTriggerEnv κ
          (false :: List.replicate κ true)).eval
        (exec (latchedDyadicCoinProto b num) S ∅ headTriggerEnv κ
          (false :: List.replicate κ true)).eval = 0 := fun S κ => by
    simp only [eval_exec_silentCoinProto, eval_exec_latchedDyadicCoinProto, Bool.false_eq_true,
      ↓reduceIte, Game.advantage_self]
  have hnotCW : ∀ (S : ExecAdversary 1 Bool Bool Unit Unit
      (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit))
      (Φ : ℕ → RuntimeBudget → RuntimeBudget) (ε : ℕ → RuntimeBudget → ℝ≥0),
      (∃ κ, ε κ (budget κ) < (num : ℝ≥0) / (2 : ℝ≥0) ^ b) →
      ¬ ConcreteWitness
        (ConcreteProfile.ofRuntime bitPartyPort bitNetPort (Profile.all bitNetPort) (fun _ => 3))
        (ConcreteProfile.ofRuntime bitPartyPort bitNetPort (Profile.all bitNetPort) (fun _ => 3))
        silentCoinProto (latchedDyadicCoinProto b num) (dummyAdversary 1 _ _) S Φ ε := by
    rintro S Φ ε ⟨κ, hκ⟩
    exact ConcreteWitness.not_of_lt κ (budget κ) ∅ headTriggerEnv _
      ⟨trivial, hcap κ, hrun κ⟩ (by simpa only [hadv S κ] using hκ)
  have hnotW : ∀ (S : ExecAdversary 1 Bool Bool Unit Unit
      (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)),
      ¬ Witness bitPartyPort bitNetPort (Profile.all bitNetPort) (Profile.all bitNetPort)
        silentCoinProto (latchedDyadicCoinProto b num) (dummyAdversary 1 _ _) S := fun S hW => by
    have hlim := hW.close ∅ headTriggerEnv ⟨isPPT_headTriggerEnv, trivial⟩ _ hdraw 0
    simp only [hadv S, pow_zero, one_mul, tendsto_const_nhds_iff] at hlim
    have hpos_frac : (0 : ℝ≥0) < (num : ℝ≥0) / (2 : ℝ≥0) ^ b :=
      div_pos (Nat.cast_pos.mpr hpos) (pow_pos two_pos _)
    exact hpos_frac.ne' hlim
  have hA_elig : (Profile.all bitNetPort).Eligible bitNetPort
      (dummyAdversary 1 (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)) :=
    ⟨Adversary.isPPT_dummyAdversary 1 bitNetPort, trivial⟩
  refine ⟨concreteWitness_silent_latchedDyadic b num hlt, ?_, hadv, hzero, hnotCW, ?_, hnotW, ?_⟩
  · have hpow : (0 : ℝ≥0) < (2 : ℝ≥0) ^ b := pow_pos two_pos _
    rw [div_lt_one hpow]
    exact_mod_cast hlt
  · intro Φ ε hltε hE
    obtain ⟨S, wS⟩ := hE _ hA_elig
    exact hnotCW S Φ ε hltε wS
  · intro hE
    obtain ⟨S, wS⟩ := hE _ hA_elig
    exact hnotW S wS

open UCSharpnessInternal in
/-- **Concrete non-vacuity witness for `WithinStageEnvControlTime`:** the input-reading strict-PPT
environment `headTriggerEnv` extracts along a `RuntimeBudget.IsPolynomial` schedule `budget` (with
`3 ≤ (budget κ).replyCap` and `κ + 1 ≤ (budget κ).auxLen`) to a bounded-step family `Z'`
satisfying `WithinStageEnvControlTime` over `(bitPartyPort, bitNetPort)` at every `κ`, while
distinguishing `silentCoinProto` from `dyadicCoinProto 1 1` with exact advantage `1 / 2` on
`true :: List.replicate κ true` and `0` on `false :: List.replicate κ true` (both of length
`κ + 1 ≤ (budget κ).auxLen`). -/
theorem exists_withinStageEnvControlTime_witness :
    ∃ (budget : ℕ → RuntimeBudget)
      (Z' : ℕ → Environment 1 Bool Bool (RoutedNetQ 1 Bool Unit) (RoutedNetR Bool Unit)),
      RuntimeBudget.IsPolynomial budget ∧
      (∀ κ, 3 ≤ (budget κ).replyCap) ∧
      (∀ κ, κ + 1 ≤ (budget κ).auxLen) ∧
      (∀ κ κ' z', OracleComp.IsQueryBounded (Z' κ κ' z') (2 * (budget κ).env.steps)) ∧
      (∀ κ κ' z', ProbOracleComp.IsQueryBounded (Z' κ κ' z') (budget κ).env.steps) ∧
      (∀ κ, WithinStageEnvControlTime bitPartyPort bitNetPort κ (budget κ).replyCap
        (budget κ).auxLen (budget κ).env (Z' κ)) ∧
      (∀ κ, Game.advantage
        (exec silentCoinProto (dummyAdversary 1 _ _) ∅ (Z' κ) κ
          (true :: List.replicate κ true)).eval
        (exec (dyadicCoinProto 1 1) (dummyAdversary 1 _ _) ∅ (Z' κ) κ
          (true :: List.replicate κ true)).eval = (1 : ℝ≥0) / 2) ∧
      (∀ κ, Game.advantage
        (exec silentCoinProto (dummyAdversary 1 _ _) ∅ (Z' κ) κ
          (false :: List.replicate κ true)).eval
        (exec (dyadicCoinProto 1 1) (dummyAdversary 1 _ _) ∅ (Z' κ) κ
          (false :: List.replicate κ true)).eval = 0) := by
  obtain ⟨_, budget, _, _, hpoly, hcap, haux, hrun⟩ := exists_headTrigger_schedule
  choose Z' hQtot hQ hTM hEq using fun κ =>
    exists_queryBounded_stageControl_of_withinEnv (hrun κ).1 le_rfl
  have hadv (κ : ℕ) (bit : Bool) :
      Game.advantage
        (exec silentCoinProto (dummyAdversary 1 _ _) ∅ (Z' κ) κ
          (bit :: List.replicate κ true)).eval
        (exec (dyadicCoinProto 1 1) (dummyAdversary 1 _ _) ∅ (Z' κ) κ
          (bit :: List.replicate κ true)).eval =
        if bit then (1 : ℝ≥0) / 2 else 0 := by
    have hz : (bit :: List.replicate κ true).length ≤ (budget κ).auxLen := by
      simpa only [List.length_cons, List.length_replicate] using haux κ
    have hR := eval_exec_bitProto_eq_of_runEq silentCoinProto ∅ κ _ (budget κ).replyCap (hcap κ)
      (hEq κ _ hz)
    have hI := eval_exec_bitProto_eq_of_runEq (dyadicCoinProto 1 1) ∅ κ _ (budget κ).replyCap
      (hcap κ) (hEq κ _ hz)
    rw [← hR, ← hI, eval_exec_silentCoinProto, eval_exec_dyadicCoinProto]
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte, Game.advantage_self]
    · simpa only [↓reduceIte, Nat.cast_one, pow_one] using
        advantage_dyadicCoinProto_lt (b := 1) (num := 1) (by omega)
  exact ⟨budget, Z', hpoly, hcap, haux, hQtot, hQ, hTM,
    fun κ => hadv κ true, fun κ => hadv κ false⟩

end Cslib.Crypto.Protocols.UC.Computational
