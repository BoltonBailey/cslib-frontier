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
import CslibFrontier.Crypto.Protocols.UC.MachineClosenessConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Finite-control multi-tape PTM runtime budgets and sharpness for concrete UC

Instantiates `CslibFrontier.Crypto.Protocols.UC.ConcreteSecurity` with concrete finite-control
multi-tape probabilistic Turing-machine runtime budgets (`RuntimeBudget`):

* `RuntimeBudget`, `WithinEnvControlTime`, `WithinStageEnvControlTime`,
  `WithinSamplerControlTime`, `WithinRuntime`: explicit `(tapes, states, steps)`
  `StageControlBudget`s for the lowered UC environment and auxiliary-input sampler, paired with
  `replyCap` and `auxLen`, plus zero-state rejection.
* `exists_polyRuntimeSchedule`: uniform strict-PPT schedule extraction from `Environment.IsPPT`
  and `IsPPTOn encUnary encBits` for any polynomially bounded reply-cap floor.
* `exists_queryBounded_stageControl_of_withinEnv`,
  `exists_queryBounded_equiv_of_withinEnvControlTime`,
  `exists_queryAndReqBounded_equiv_of_withinEnvControlTime`: concrete halting-step to query-bounded
  (and normalized request-length-bounded) equivalent extraction (`≤ 2 * b.steps` total calls and
  `≤ b.steps` external oracle queries), preserving `WithinStageEnvControlTime` on the extracted
  environment.
* `ConcreteProfile.ofRuntime`, `ConcreteWitness.toWitness_runtime`,
  `ConcreteEmulates.toEmulatesOn_runtime`: runtime-indexed profiles and asymptotic recovery.
* `exists_runtime_concreteWitness_sharpness`: parameterized `< 1` exact-sharpness and input-reading
  non-vacuity witness (with `budget` uniform over `(b, num)`) matching upper bound
  `(num : ℝ≥0) / 2 ^ b < 1` against refutations of every strictly tighter `ConcreteWitness` /
  `ConcreteEmulates` bound and asymptotic `Witness` / `EmulatesOn` for every simulator.

## Model and scope

Original library infrastructure (no cited theorem) in this library's static-corruption,
fixed-party, single-session, pull-based UC word model (`#6043`, `#11047`); no equivalence to
interactive Turing machine UC (`[Canetti2020]`) is claimed. Under pointwise `ConcreteWitness` over
`RuntimeBudget`, witness machines may vary with `(κ, b)` and `(tapes, states)` explicitly record
machine dimensions (`#5285`), while asymptotic recovery quantifies over uniform
`RuntimeBudget.IsPolynomial` schedules with fixed `(tapes, states)`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.Computational.RuntimeBudget`,
  `Cslib.Crypto.Protocols.UC.Computational.RuntimeBudget.IsPolynomial`: finite-control runtime
  budgets and polynomial schedules.
* `Cslib.Crypto.Protocols.UC.Computational.WithinEnvControlTime`,
  `Cslib.Crypto.Protocols.UC.Computational.WithinStageEnvControlTime`,
  `Cslib.Crypto.Protocols.UC.Computational.WithinSamplerControlTime`,
  `Cslib.Crypto.Protocols.UC.Computational.WithinRuntime`: concrete finite-control halting-time
  admissibility predicates.
* `Cslib.Crypto.Protocols.UC.Computational.ConcreteProfile.ofRuntime`: `RuntimeBudget`-indexed
  profile constructor.

## Main results

* `Cslib.Crypto.Protocols.UC.Computational.not_withinEnvControlTime_zero_states`,
  `Cslib.Crypto.Protocols.UC.Computational.not_withinStageEnvControlTime_zero_states`,
  `Cslib.Crypto.Protocols.UC.Computational.not_withinSamplerControlTime_zero_states`: zero-state
  rejection certifying non-triviality of finite-control machine dimensions.
* `Cslib.Crypto.Protocols.UC.Computational.exists_polyRuntimeSchedule`: uniform strict-PPT
  schedule extraction over `RuntimeBudget.IsPolynomial`.
* `Cslib.Crypto.Protocols.UC.Computational.exists_queryBounded_stageControl_of_withinEnv`,
  `Cslib.Crypto.Protocols.UC.Computational.exists_queryBounded_equiv_of_withinEnvControlTime`,
  `Cslib.Crypto.Protocols.UC.Computational.exists_queryAndReqBounded_equiv_of_withinEnvControlTime`:
  concrete halting-step to query-bounded and request-length-bounded equivalent extraction.
* `Cslib.Crypto.Protocols.UC.Computational.ConcreteWitness.toWitness_runtime`,
  `Cslib.Crypto.Protocols.UC.Computational.ConcreteEmulates.toEmulatesOn_runtime`: concrete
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
  have hsim : ∀ z (σ : Type) (oracle : (q : (Fin n × I) ⊕ Q) → StateT σ PMF (execSpec n I O Q R q))
      (s : σ), ProbOracleComp.runWith oracle (ProbOracleComp.simulate lift
        (M.runOracle b.steps (encEnvParam ⟨κ, rc, z⟩))) s =
      ProbOracleComp.runWith (iface.encodeOracle oracle)
        (M.runOracle b.steps (encEnvParam ⟨κ, rc, z⟩)) s := fun z σ oracle s => by
    uc_norm [runWith_norm, lift]
    exact congrArg (fun f => ProbOracleComp.runWith f _ s)
      (funext fun ⟨ch, w⟩ => funext fun t => (iface.encodeOracle_apply oracle ch w t).symm)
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
    rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_map, hsim z σ oracle s, PMF.map_comp]
    refine (PMF.bind_congr_on_support _ _ _ fun ⟨bits, s'⟩ hm => ?_).trans (PMF.bind_pure _)
    rw [← hrun, ← (hM ⟨κ, rc, z⟩ σ (iface.encodeOracle oracle) s).1,
      ProbOracleComp.runWith_map, PMF.mem_support_map_iff] at hm
    rcases hm with ⟨⟨b0, s0⟩, _, hbm⟩
    cases hbm
    simp only [Function.comp_def, Prod.map_apply, Decoder.decode_enc, id_eq]
  · dsimp only [Z']
    rw [ProbOracleComp.runWith_map, hsim z σ oracle s, ← (hpad z hz σ oracle s).1,
      ← (hM ⟨κ, rc, z⟩ σ (iface.encodeOracle oracle) s).1]
    uc_norm [runWith_norm, Decoder.decode_enc]
    rw [ProbOracleComp.runWith_lowerWith_of_inv iface oracle inv hstep (Z κ z) s hs]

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
  · have hsim : ProbOracleComp.runWith oracle (ProbOracleComp.simulate lift
        (M.runOracle b.steps (encEnvParam ⟨κ, rc, z⟩))) s = ProbOracleComp.runWith
          (iface.encodeOracle oracle) (M.runOracle b.steps (encEnvParam ⟨κ, rc, z⟩)) s := by
      uc_norm [runWith_norm, lift]
      congr 1
      exact funext fun ⟨ch, w⟩ => funext fun t => (iface.encodeOracle_apply oracle ch w t).symm
    obtain ⟨hlaw, hhalt⟩ := hM ⟨κ, rc, z⟩ σ (iface.encodeOracle oracle) s
    dsimp only [Z']
    rw [ProbOracleComp.runWith_map, hsim, MultiTapePTM.runOracle_eq_map, ProbOracleComp.runWith_map,
      MultiTapePTM.run_interpret_runOracleConfigFrom_eq_of_halted M _ _ (hTle rc hrc z hz) s hhalt,
      ← ProbOracleComp.runWith_map, ← MultiTapePTM.runOracle_eq_map, ← hlaw]
    uc_norm [runWith_norm, Decoder.decode_enc]
    rw [ProbOracleComp.runWith_lowerWith_of_inv iface oracle inv hstep (Z κ z) s hs]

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

/-! ### 3. Runtime-indexed `ConcreteProfile` and asymptotic recovery -/

section RuntimeProfile

variable {n : ℕ} {I O N₁ R₁ N₂ R₂ NQ NR Q R : Type}

/-- Lift an asymptotic `UC.Computational.Profile` and reply-cap floor `minCap : ℕ → ℕ` into a
`RuntimeBudget`-indexed `ConcreteProfile`. -/
@[expose] def ConcreteProfile.ofRuntime
    (party : WordPort (Fin n × I) (Option O)) (control : WordPort Q R)
    (p : Profile n I O NQ NR Q R) (minCap : ℕ → ℕ) :
    ConcreteProfile n I O NQ NR Q R RuntimeBudget where
  adversary := p.Eligible control
  tester κ b A C Z draw :=
    p.tester A C Z ∧ minCap κ ≤ b.replyCap ∧ WithinRuntime party control κ b Z draw

/-- **Concrete-to-asymptotic recovery for `RuntimeBudget` (`ConcreteWitness`):** lifts a
`ConcreteWitness` on `ConcreteProfile.ofRuntime` (with polynomially bounded reply-cap floor
`minCap₁`) to an asymptotic `UC.Computational.Witness`. -/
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
`ConcreteEmulates` on `ConcreteProfile.ofRuntime` to asymptotic `UC.Computational.EmulatesOn`. -/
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
