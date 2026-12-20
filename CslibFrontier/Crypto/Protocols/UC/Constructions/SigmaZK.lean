/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Interactive
public import CslibFrontier.Crypto.Protocols.UC.Composition
public import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.Core
public import CslibFrontier.Crypto.Protocols.UC.Functionality.ZeroKnowledge
public import CslibFrontier.Languages.Probabilistic.Repeat
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.CorruptProver
import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.HonestProver
import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.Steps
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Tactic.Negligible

/-!
# Language-Membership UC Zero-Knowledge from Sigma Protocols

This file proves that the commit-challenge-first Sigma-protocol construction
`Cslib.Crypto.Protocols.UC.sigmaZKProtocol` (defined in
`CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.Core`) realizes this library's
language-membership UC zero-knowledge functionality `Cslib.Crypto.Protocols.UC.fzkMembership` in
the `Cslib.Crypto.Protocols.UC.fcomVal`-hybrid model, in the call-bounded static-corruption
statistical UC framework.

**Target distinction.** `fzkMembership R` allows a corrupted prover's simulator to submit
`ZKBackdoor.corruptProve x` and classically checks `∃ w, R w x` without requiring a witness; it
is distinct from Canetti's witness-submission $\mathcal{F}_{\mathrm{zk}}$ (which demands
straight-line witness extraction and remains open; tracking issues #8377, #5293, #10521).

**Emulation vs. completeness.** The pull-based UC emulation bounds (`advantage_sigmaZK_le`,
`realizesWithin_sigmaZK`, `realizes_sigmaZK`) intentionally omit completeness because `sigmaZKSim`
runs `(proto κ).verify` explicitly and may withhold `deliver`. Honest-run completeness under an
explicit delivery schedule (`sigmaZKHonestEnv`) is proved separately in
`eval_exec_sigmaZKHonestEnv`, `eval_exec_sigmaZKHonestEnv_const`, and
`eval_exec_sigmaZKHonestEnv_listRepetition`.

## Protocol Intuition

To eliminate rewinding and obtain straight-line UC simulation for any Sigma protocol in the
commitment-hybrid model (the classical commit-to-challenge construction; cf.
[CanettiFischlin2001], [Canetti2020]):

1. The verifier `1` samples the challenge `e ← sampleChallenge κ` and commits to `e` via
   `fcomVal 1 E`.
2. Once the prover `0` receives the commitment receipt from `fcomVal 1 E`, it computes `(t, st)`
   via `sampleCommit κ w x` and sends `(x, t)` to `1`.
3. Upon receiving `(x, t)`, the verifier `1` opens `fcomVal 1 E` to reveal `e`.
4. Once `0` observes the opened challenge `e`, it responds with `z = respond w x st e`, and `1`
   accepts `x` if `(proto κ).verify x t e z = true`.

In the ideal world, `sigmaZKSim` emulates `fcomVal 1 E` internally:
* When `1` is corrupted (`C = {1}`) or both parties are honest (`C = ∅`), `sigmaZKSim` reads the
  committed challenge `e` from its internal `fcomVal` state and runs the straight-line HVZK
  simulator `simComp κ x e`, incurring at most `δ κ` statistical distance.
* When `0` is corrupted (`C = {0}`), the challenge `e` remains information-theoretically hidden
  until `0` fixes `(x, t)`. By 2-special soundness, any statement `x ∉ L_R` has at most one
  accepting challenge for a fixed `t`, so cheating succeeds with probability at most `α κ`.
* When both parties are corrupted (`C = {0, 1}`), simulation is exact (error `0`).

## Main Results

* `Cslib.Crypto.Protocols.UC.advantage_sigmaZK_le`: for every corruption set `C : Finset (Fin 2)`
  and arbitrary (even query-unbounded) environment `Env`, the dummy-adversary distinguishing
  advantage against `fzkMembership cfg.rel` is at most `max (δ κ) (α κ)`.
* `Cslib.Crypto.Protocols.UC.realizesWithin_sigmaZK` and
  `Cslib.Crypto.Protocols.UC.realizes_sigmaZK`: concrete `RealizesWithin` and asymptotic `Realizes`
  theorems for `fzkMembership cfg.rel`.
* `Cslib.Crypto.Protocols.UC.sigmaZKHonestEnv` and
  `Cslib.Crypto.Protocols.UC.eval_exec_sigmaZKHonestEnv`: generic honest-run completeness showing
  that on a valid `(w, x)` under completeness on the challenge support, the honest delivery
  schedule delivers `some (.verified x)` with probability `1`.
* `Cslib.Crypto.Protocols.UC.constParams`,
  `Cslib.Crypto.Protocols.UC.realizesWithin_sigmaZK_const`, and
  `Cslib.Crypto.Protocols.UC.eval_exec_sigmaZKHonestEnv_const`: specialization to a fixed Sigma
  protocol with uniform challenges (advantage bound at most the uniform atom
  `(Fintype.card E : ℝ≥0)⁻¹`).
* `Cslib.Crypto.Protocols.UC.listRepetition`,
  `Cslib.Crypto.Protocols.UC.listRepetitionSim`,
  `Cslib.Crypto.Protocols.UC.listRepetitionParams`,
  `Cslib.Crypto.Protocols.UC.sigmaZKSecurity_listRepetition`,
  `Cslib.Crypto.Protocols.UC.realizes_sigmaZK_listRepetition`, and
  `Cslib.Crypto.Protocols.UC.eval_exec_sigmaZKHonestEnv_listRepetition`: `(κ + 1)`-fold parallel
  repetition over fixed `List` carrier types amplifying any single Sigma protocol with
  `2 ≤ Fintype.card E` into an asymptotic `Realizes` construction for `fzkMembership R` with
  negligible error, reusing `OracleComp.replicate` and `Probability.PMF.iid`.

## References

* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001].
* [R. Canetti, *Universally Composable Security*][Canetti2020].
-/

open Cslib.Probability
open scoped ENNReal NNReal

namespace Cslib.Crypto.Protocols.UC

private theorem complete_of_specialHVZK {W X T E Z : Type} {R : W → X → Prop}
    {P : SigmaProtocol W X T E Z} {simulate : X → E → PMF (T × Z)}
    (hhvzk : P.SpecialHVZK R simulate) : P.Complete R := by
  intro w x hR e tz htz
  rw [← hhvzk.transcript_eq w x hR e] at htz
  exact hhvzk.accepts x e tz htz

private theorem eval_replicate_apply_le {α : Type} {p : ProbComp α} {c : ℝ≥0∞}
    (hc : ∀ a, p.eval a ≤ c) : ∀ k xs, ProbComp.eval (OracleComp.replicate k p) xs ≤ c ^ k
  | 0, xs => by cases xs <;> simp [OracleComp.replicate_zero]
  | k + 1, xs => by
    rw [OracleComp.replicate_succ, ProbComp.eval_bind]
    cases xs with
    | nil => simp [ProbComp.eval_map, PMF.bind_apply, PMF.map_apply]
    | cons a₀ rest₀ =>
      simp only [ProbComp.eval_map]
      rw [Cslib.Probability.PMF.bind_map_apply_eq_of_unique _ rfl fun _ _ _ _ h => List.cons.inj h,
        pow_succ']
      exact mul_le_mul' (hc a₀) (eval_replicate_apply_le hc k rest₀)

private def extractZip {W X T E Z : Type} [DecidableEq E]
    (extract : X → T → E → Z → E → Z → W) (x : X) (w₀ : W) :
    List T → List E → List Z → List E → List Z → W
  | t :: ts, e :: es, z :: zs, e' :: es', z' :: zs' =>
    if e ≠ e' then extract x t e z e' z' else extractZip extract x w₀ ts es zs es' zs'
  | _, _, _, _, _ => w₀

public section

variable {W X T E Z : Type} (cfg : SigmaZKParams W X T E Z)

/-! ### Main Security Theorems (Weak Emulation against `fzkMembership`) -/

/-- Master dummy-adversary distinguishing bound for `sigmaZKProtocol` against the
language-membership functionality `fzkMembership cfg.rel` (not witness-submission
$\mathcal{F}_{\mathrm{zk}}$): for every corruption set `C : Finset (Fin 2)` and arbitrary (even
query-unbounded) environment `Env`, the distinguishing advantage is at most `max (δ κ) (α κ)`.
This is a weak pull-based emulation bound; honest-run completeness is proved separately in
`eval_exec_sigmaZKHonestEnv`. -/
theorem advantage_sigmaZK_le [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T]
    [DecidableEq Z] {simComp : ℕ → X → E → ProbComp (T × Z)} {δ α : ℕ → ℝ≥0}
    (hsec : SigmaZKSecurity cfg simComp δ α)
    (C : Finset (Fin 2))
    (Env : Environment 2 (ZKInput X W) (ZKOutput X)
      (RoutedNetQ 2 (ZKInput X W) (SigmaZKFullNetQ X T E Z))
      (RoutedNetR (ZKOutput X) (SigmaZKFullNetR X T E Z)))
    (κ : ℕ) (z : List Bool) :
    advantage (sigmaZKProtocol cfg) (fzkMembership cfg.rel).toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 (ZKInput X W) (SigmaZKFullNetQ X T E Z))
        (RoutedNetR (ZKOutput X) (SigmaZKFullNetR X T E Z)))
      (sigmaZKSim cfg simComp) C Env κ z ≤ max (δ κ) (α κ) := by
  rcases finset_fin2_cases C with rfl | rfl | rfl | rfl
  · exact (SigmaZKInternal.advantage_sigmaZK_honestProver cfg κ ∅ (by decide)
      (hsec.commit_realized κ) (hsec.hvzk κ) Env z).trans (le_max_left _ _)
  · exact (SigmaZKInternal.advantage_sigmaZK_C0 cfg κ (hsec.sound κ) (hsec.challenge_atom κ)
      Env z).trans (le_max_right _ _)
  · exact (SigmaZKInternal.advantage_sigmaZK_honestProver cfg κ {1} (by decide)
      (hsec.commit_realized κ) (hsec.hvzk κ) Env z).trans (le_max_left _ _)
  · exact le_of_eq_of_le (SigmaZKInternal.advantage_sigmaZK_C01 cfg κ Env z) zero_le

/-- Concrete UC realization (`RealizesWithin`) of the language-membership functionality
`fzkMembership cfg.rel` by `sigmaZKProtocol cfg` in the `fcomVal`-hybrid model, with simulator
overhead `compSimPoly (pCh + pSim + 2)` and error bound at most `max (δ κ) (α κ)` independent of
adversary and environment budgets. See `eval_exec_sigmaZKHonestEnv` for honest completeness. -/
theorem realizesWithin_sigmaZK [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T]
    [DecidableEq Z] {simComp : ℕ → X → E → ProbComp (T × Z)} {pCh pSim : Polynomial ℕ}
    {δ α : ℕ → ℝ≥0} (hsec : SigmaZKSecurity cfg simComp δ α)
    (hCh : ∀ κ, (cfg.sampleChallenge κ).IsQueryBounded (pCh.eval κ))
    (hSim : ∀ κ x e, (simComp κ x e).IsQueryBounded (pSim.eval κ)) :
    RealizesWithin (sigmaZKProtocol cfg) (fzkMembership cfg.rel) (compSimPoly (pCh + pSim + 2))
      (fun _ _ κ => max (δ κ) (α κ)) := by
  have hdummy : EmulatesDummyWithin (sigmaZKProtocol cfg) (fzkMembership cfg.rel).toProtocol
      (pCh + pSim + 2) (fun _ κ => max (δ κ) (α κ)) :=
    ⟨sigmaZKSim cfg simComp, sigmaZKSim_polyBounded cfg hCh hSim,
      fun C Env _ _ κ z => advantage_sigmaZK_le cfg hsec C Env κ z⟩
  exact hdummy.emulatesWithin

/-- Asymptotic UC realization (`Realizes`) of the language-membership functionality
`fzkMembership cfg.rel` by `sigmaZKProtocol cfg` whenever the HVZK statistical distance `δ` and
challenge max-atom bound `α` are negligible. See `eval_exec_sigmaZKHonestEnv` for honest
completeness. -/
theorem realizes_sigmaZK [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T]
    [DecidableEq Z] {simComp : ℕ → X → E → ProbComp (T × Z)} {pCh pSim : Polynomial ℕ}
    {δ α : ℕ → ℝ≥0} (hsec : SigmaZKSecurity cfg simComp δ α)
    (hCh : ∀ κ, (cfg.sampleChallenge κ).IsQueryBounded (pCh.eval κ))
    (hSim : ∀ κ x e, (simComp κ x e).IsQueryBounded (pSim.eval κ))
    (hδ : Negligible δ) (hα : Negligible α) :
    Realizes (sigmaZKProtocol cfg) (fzkMembership cfg.rel) :=
  (realizesWithin_sigmaZK cfg hsec hCh hSim).emulates fun _ _ => by negligible

/-! ### Honest-Run Completeness -/

/-- Explicit 9-query honest-delivery environment for `sigmaZKProtocol`: sends `prove x w` to
prover `0`, initializes verifier `1`'s challenge commitment, delivers the receipt, forwards the
prover's `(x, t)`, delivers the commitment opening, forwards the response `z`, queries verifier
`1`, and returns `true` iff verifier `1` outputs `some (.verified x)`. -/
@[expose] def sigmaZKHonestEnv {W X T E Z : Type} [DecidableEq X] (x : X) (w : W) :
    Environment 2 (ZKInput X W) (ZKOutput X)
      (RoutedNetQ 2 (ZKInput X W) (SigmaZKFullNetQ X T E Z))
      (RoutedNetR (ZKOutput X) (SigmaZKFullNetR X T E Z)) :=
  fun _ _ => do
    let _ ← ProbOracleComp.query (Sum.inl (0, ZKInput.prove x w))
    let _ ← ProbOracleComp.query (Sum.inr (Sum.inr (Sum.inl SigmaZKNetQ.initChallenge)))
    let _ ← ProbOracleComp.query
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr CommitmentBackdoor.deliverCommit))))
    let rc ← ProbOracleComp.query (Sum.inr (Sum.inr (Sum.inl SigmaZKNetQ.readCommit)))
    match rc with
    | .inr (.inl (.commitMsg (some (x', t)))) =>
      let _ ← ProbOracleComp.query
        (Sum.inr (Sum.inr (Sum.inl (SigmaZKNetQ.deliverCommit x' t))))
      let _ ← ProbOracleComp.query
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr CommitmentBackdoor.deliverOpen))))
      let rr ← ProbOracleComp.query (Sum.inr (Sum.inr (Sum.inl SigmaZKNetQ.readResp)))
      match rr with
      | .inr (.inl (.respMsg (some z))) =>
        let _ ← ProbOracleComp.query (Sum.inr (Sum.inr (Sum.inl (SigmaZKNetQ.deliverResp z))))
        let out ← ProbOracleComp.query (Sum.inl (1, ZKInput.query))
        return decide (out = some (.verified x))
      | _ => return false
    | _ => return false

/-- Generic honest-run completeness of `sigmaZKProtocol cfg`: under the explicit honest delivery
schedule `sigmaZKHonestEnv x w` with no corrupted parties (`C = ∅`), whenever `cfg.rel w x`,
`sampleCommit κ` realizes `(cfg.proto κ).commit`, and every honest transcript for every challenge
in `(cfg.sampleChallenge κ).eval.support` accepts, the real protocol delivers `some (.verified x)`
with probability `1` (`PMF.pure true`). -/
theorem eval_exec_sigmaZKHonestEnv [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T]
    [DecidableEq Z] (κ : ℕ) {w : W} {x : X} (hR : cfg.rel w x)
    (hcom : (cfg.proto κ).CommitRealizedBy (cfg.sampleCommit κ))
    (hcomp : ∀ e ∈ (cfg.sampleChallenge κ).eval.support,
      ∀ tz ∈ ((cfg.proto κ).transcript w x e).support, (cfg.proto κ).Accepts x tz.1 e tz.2)
    (aux : List Bool) :
    (exec (sigmaZKProtocol cfg) (dummyAdversary 2 _ _) ∅ (sigmaZKHonestEnv x w) κ aux).eval =
      PMF.pure true := by
  rw [SigmaZKInternal.exec_real_eq_runWith]
  simp only [sigmaZKHonestEnv, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, sigma_zk_simps,
    SigmaZKInternal.ensureProverCommitPMF, SigmaZKInternal.ensureProverRespVal,
    ValComState.stepRouted, ValComState.stepInput, ValComState.stepBackdoor, ValComState.applyOpen,
    ValComState.applyDeliverCommit, ValComState.applyDeliverOpen, ValComState.receiverView,
    ValComState.committed, Finset.notMem_empty, ↓reduceIte, Fin.reduceEq, hR,
    Bool.false_eq_true, Bool.and_self, pmf_norm]
  trans ((cfg.sampleChallenge κ).eval.bind fun _ => PMF.pure true)
  · refine Probability.PMF.bind_congr_on_support _ _ _ fun e he => ?_
    trans ((cfg.sampleCommit κ w x).eval.bind fun _ => PMF.pure true)
    · refine Probability.PMF.bind_congr_on_support _ _ _ fun ts hts => ?_
      rw [hcom w x] at hts
      have hacc := hcomp e he _ ((PMF.mem_support_map_iff _ _ _).mpr ⟨ts, hts, rfl⟩)
      simp only [SigmaProtocol.Accepts] at hacc
      simp [hacc]
    · exact PMF.bind_const _ _
  · exact PMF.bind_const _ _

/-! ### Fixed-Protocol Specialization -/

/-- Constant-protocol specialization of `SigmaZKParams`: fixes a single Sigma protocol `P` with
uniform challenges over `[Fintype E] [Nonempty E]`. -/
@[reducible, expose] noncomputable def constParams {W X T E Z : Type} [Fintype E] [Nonempty E]
    (R : W → X → Prop) (P : SigmaProtocol W X T E Z)
    (sampleCommit : W → X → ProbComp (T × P.State)) : SigmaZKParams W X T E Z where
  rel := R
  proto := fun _ => P
  sampleCommit := fun _ => sampleCommit
  sampleChallenge := fun _ => ProbComp.uniform E

/-- Packages `SigmaZKSecurity` for the fixed uniform-challenge `constParams R P sampleCommit`
with zero simulation error and single-challenge atom `(Fintype.card E : ℝ≥0)⁻¹`. -/
theorem sigmaZKSecurity_const {W X T E Z : Type} [Fintype E] [Nonempty E]
    {R : W → X → Prop} (P : SigmaProtocol W X T E Z)
    (sampleCommit : W → X → ProbComp (T × P.State))
    (simComp : X → E → ProbComp (T × Z))
    (hcom : P.CommitRealizedBy sampleCommit)
    {extract : X → T → E → Z → E → Z → W} (hsound : P.SpecialSoundness R extract)
    {simulate : X → E → PMF (T × Z)} (hhvzk : P.SpecialHVZK R simulate)
    (hsim : ∀ x e, (simComp x e).eval = simulate x e) :
    SigmaZKSecurity (constParams R P sampleCommit) (fun _ => simComp)
      (fun _ => 0) (fun _ => (Fintype.card E : ℝ≥0)⁻¹) where
  commit_realized := fun _ => hcom
  sound := fun _ => ⟨extract, hsound⟩
  hvzk := fun _ w x hR e => by
    rw [constParams, hsim x e, hhvzk.transcript_eq w x hR e]
    exact CloseTo.refl _
  challenge_atom := fun _ e => by
    rw [constParams, ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply]
    have hne : (Fintype.card E : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [ENNReal.coe_inv hne, ENNReal.coe_natCast]

/-- Concrete UC realization of `fzkMembership R` for any fixed 2-special-sound,
perfect-special-HVZK Sigma protocol `P` with uniform challenges over `E`: achieves `RealizesWithin`
with distinguishing advantage at most the uniform challenge atom `(Fintype.card E : ℝ≥0)⁻¹`. -/
theorem realizesWithin_sigmaZK_const {W X T E Z : Type} [Fintype E] [Nonempty E]
    [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    {R : W → X → Prop} [DecidableRel R] (P : SigmaProtocol W X T E Z)
    (sampleCommit : W → X → ProbComp (T × P.State))
    (simComp : X → E → ProbComp (T × Z)) {bSim : ℕ}
    (hcom : P.CommitRealizedBy sampleCommit)
    (hsimB : ∀ x e, (simComp x e).IsQueryBounded bSim)
    {extract : X → T → E → Z → E → Z → W} (hsound : P.SpecialSoundness R extract)
    {simulate : X → E → PMF (T × Z)} (hhvzk : P.SpecialHVZK R simulate)
    (hsim : ∀ x e, (simComp x e).eval = simulate x e) :
    RealizesWithin (sigmaZKProtocol (constParams R P sampleCommit)) (fzkMembership R)
      (compSimPoly (1 + Polynomial.C bSim + 2))
      (fun _ _ _ => (Fintype.card E : ℝ≥0)⁻¹) := by
  have h := realizesWithin_sigmaZK (constParams R P sampleCommit)
    (sigmaZKSecurity_const P sampleCommit simComp hcom hsound hhvzk hsim) (pCh := 1)
    (pSim := Polynomial.C bSim)
    (fun _ => by simpa [constParams] using ProbComp.isQueryBounded_uniform E)
    (fun _ x e => by simpa using hsimB x e)
  simpa only [max_eq_right zero_le] using h

/-- Honest-run completeness for `constParams`, derived from `SigmaProtocol.SpecialHVZK` (via
`accepts` and `transcript_eq`). -/
theorem eval_exec_sigmaZKHonestEnv_const {W X T E Z : Type} [Fintype E] [Nonempty E]
    [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    {R : W → X → Prop} [DecidableRel R] (P : SigmaProtocol W X T E Z)
    (sampleCommit : W → X → ProbComp (T × P.State))
    (hcom : P.CommitRealizedBy sampleCommit)
    {simulate : X → E → PMF (T × Z)} (hhvzk : P.SpecialHVZK R simulate)
    {w : W} {x : X} (hR : R w x) (κ : ℕ) (aux : List Bool) :
    (exec (sigmaZKProtocol (constParams R P sampleCommit)) (dummyAdversary 2 _ _) ∅
      (sigmaZKHonestEnv x w) κ aux).eval = PMF.pure true :=
  eval_exec_sigmaZKHonestEnv (constParams R P sampleCommit) κ hR hcom
    (fun e _ => complete_of_specialHVZK hhvzk w x hR e) aux

/-! ### Parallel-Repetition Amplification (`listRepetition`) -/

private theorem isCostBounded_replicate {ι : Type} {spec : OracleSpec ι} {α : Type}
    {cost : ι → ℕ} {p : OracleComp spec α} {b : ℕ}
    (hp : OracleComp.IsCostBounded cost p b) :
    ∀ k, OracleComp.IsCostBounded cost (OracleComp.replicate k p) (k * b)
  | 0 => by simpa [OracleComp.replicate_zero] using OracleComp.IsCostBounded.pure [] 0
  | k + 1 => by
    rw [OracleComp.replicate_succ, Nat.succ_mul, Nat.add_comm]
    exact hp.bind fun _ =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (isCostBounded_replicate hp k)

/-- `k`-fold parallel repetition of `P` over fixed `List` carrier types, using `Probability.PMF.iid`
for independent commitment draws. -/
@[expose] noncomputable def listRepetition {W X T E Z : Type} (P : SigmaProtocol W X T E Z)
    (k : ℕ) : SigmaProtocol W X (List T) (List E) (List Z) where
  State := List P.State
  commit w x := (Probability.PMF.iid (P.commit w x) k).map fun v =>
    ((List.ofFn v).map Prod.fst, (List.ofFn v).map Prod.snd)
  respond w x sts es := List.zipWith (P.respond w x) sts es
  verify x ts es zs :=
    decide (ts.length = k ∧ es.length = k ∧ zs.length = k) &&
      (ts.zip (es.zip zs)).all fun (t, e, z) => P.verify x t e z

private def listRepetitionCommit {W X T E Z : Type} (P : SigmaProtocol W X T E Z)
    (sampleCommit : W → X → ProbComp (T × P.State)) (k : ℕ) (w : W) (x : X) :
    ProbComp (List T × List P.State) := do
  let tss ← OracleComp.replicate k (sampleCommit w x)
  return (tss.map Prod.fst, tss.map Prod.snd)

/-- `List.mapM`-based `(κ + 1)`-fold parallel-repetition HVZK simulator matching `listRepetition`:
pads `es` with `e₀` to length `κ + 1`, runs `simComp x` on each entry, and trims responses to
`es.length` to match `List.zipWith (P.respond w x) sts es`. -/
@[expose] def listRepetitionSim {X T E Z : Type} (e₀ : E)
    (simComp : X → E → ProbComp (T × Z)) (κ : ℕ) (x : X) (es : List E) :
    ProbComp (List T × List Z) := do
  let tzs ← ((es ++ List.replicate (κ + 1 - es.length) e₀).take (κ + 1)).mapM (simComp x)
  return (tzs.map Prod.fst, (tzs.take es.length).map Prod.snd)

private theorem listRepetition_commit_realized {W X T E Z : Type} (P : SigmaProtocol W X T E Z)
    {sampleCommit : W → X → ProbComp (T × P.State)} (hcom : P.CommitRealizedBy sampleCommit)
    (k : ℕ) : (listRepetition P k).CommitRealizedBy (listRepetitionCommit P sampleCommit k) := by
  intro w x
  simp only [listRepetitionCommit, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_replicate_iid, hcom w x, listRepetition, PMF.map, PMF.bind_bind, PMF.pure_bind,
    Function.comp_def]

private theorem listRepetitionSim_isQueryBounded {X T E Z : Type} (e₀ : E)
    {simComp : X → E → ProbComp (T × Z)} {bSim : ℕ}
    (hsimB : ∀ x e, (simComp x e).IsQueryBounded bSim) (κ : ℕ) (x : X) (es : List E) :
    (listRepetitionSim e₀ simComp κ x es).IsQueryBounded ((κ + 1) * bSim) := by
  have hlen : ((es ++ List.replicate (κ + 1 - es.length) e₀).take (κ + 1)).length = κ + 1 := by
    simp only [List.length_take, List.length_append, List.length_replicate]
    omega
  have hm := OracleComp.IsCostBounded.mapM (fun e _ => hsimB x e)
    (inputs := (es ++ List.replicate (κ + 1 - es.length) e₀).take (κ + 1))
  rw [hlen] at hm
  simpa [listRepetitionSim] using hm.bind fun tzs =>
    OracleComp.IsCostBounded.pure (tzs.map Prod.fst, (tzs.take es.length).map Prod.snd) 0

private theorem listRepetition_complete_of_length {W X T E Z : Type} {R : W → X → Prop}
    {P : SigmaProtocol W X T E Z} (hcomp : P.Complete R) {k : ℕ} {w : W} {x : X} (hR : R w x)
    {es : List E} (hlen : es.length = k) :
    ∀ tz ∈ ((listRepetition P k).transcript w x es).support,
      (listRepetition P k).Accepts x tz.1 es tz.2 := by
  intro tz htz
  simp only [SigmaProtocol.transcript, listRepetition, PMF.mem_support_map_iff] at htz
  rcases htz with ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  rw [Probability.PMF.mem_support_iid_iff] at hv
  simp only [SigmaProtocol.Accepts, listRepetition, List.length_map, List.length_ofFn,
    List.length_zipWith, hlen, min_self, and_self, decide_true, Bool.true_and]
  have aux : ∀ (m : ℕ) (v' : Fin m → T × P.State) (es' : List E),
      (∀ i, v' i ∈ (P.commit w x).support) → es'.length = m →
      (((List.ofFn v').map Prod.fst).zip
        (es'.zip (List.zipWith (P.respond w x) ((List.ofFn v').map Prod.snd) es'))).all
        (fun (t, e, z) => P.verify x t e z) = true := by
    intro m
    induction m with
    | zero =>
      rintro _ (_ | ⟨_, _⟩) _ hes'
      · rfl
      · simp at hes'
    | succ m ih =>
      rintro v' (_ | ⟨e, es''⟩) hv' hes'
      · simp at hes'
      · simp only [List.length_cons, Nat.succ.injEq] at hes'
        simp only [List.ofFn_succ, List.map_cons, List.zipWith_cons_cons, List.zip_cons_cons,
          List.all_cons, Bool.and_eq_true]
        exact ⟨hcomp.accepts_of_mem_support_commit hR (hv' 0) e,
          ih (fun i => v' i.succ) es'' (fun i => hv' i.succ) hes'⟩
  exact aux k v es hv hlen

private theorem extractZip_spec {W X T E Z : Type} [DecidableEq E] {R : W → X → Prop}
    {P : SigmaProtocol W X T E Z} {extract : X → T → E → Z → E → Z → W}
    (hsound : P.SpecialSoundness R extract) (x : X) (w₀ : W) :
    ∀ (k : ℕ) (ts : List T) (es : List E) (zs : List Z) (es' : List E) (zs' : List Z),
      ts.length = k → es.length = k → zs.length = k → es'.length = k → zs'.length = k →
      es ≠ es' →
      (ts.zip (es.zip zs)).all (fun (t, e, z) => P.verify x t e z) = true →
      (ts.zip (es'.zip zs')).all (fun (t, e, z) => P.verify x t e z) = true →
      R (extractZip extract x w₀ ts es zs es' zs') x := by
  intro k
  induction k with
  | zero =>
    intro _ _ _ _ _ _ he1 _ he2 _ hne _ _
    exact (hne ((List.eq_nil_of_length_eq_zero he1).trans
      (List.eq_nil_of_length_eq_zero he2).symm)).elim
  | succ k ih =>
    intro ts es zs es' zs' ht he1 hz1 he2 hz2 hne hv hv'
    cases ts with | nil => simp at ht | cons t ts =>
    cases es with | nil => simp at he1 | cons e es =>
    cases zs with | nil => simp at hz1 | cons z zs =>
    cases es' with | nil => simp at he2 | cons e' es' =>
    cases zs' with | nil => simp at hz2 | cons z' zs' =>
    simp only [List.length_cons, Nat.succ.injEq] at ht he1 hz1 he2 hz2
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hv hv'
    simp only [extractZip]
    split_ifs with he
    · exact hsound x t e z e' z' he hv.1 hv'.1
    · push Not at he
      exact ih ts es zs es' zs' ht he1 hz1 he2 hz2 (fun h => hne (by rw [he, h])) hv.2 hv'.2

private theorem listRepetition_specialSoundness {W X T E Z : Type} [Nonempty W]
    {R : W → X → Prop} {P : SigmaProtocol W X T E Z} {extract : X → T → E → Z → E → Z → W}
    (hsound : P.SpecialSoundness R extract) (k : ℕ) :
    ∃ extractList : X → List T → List E → List Z → List E → List Z → W,
      (listRepetition P k).SpecialSoundness R extractList := by
  classical
  let w₀ : W := Classical.arbitrary W
  refine ⟨fun x ts es zs es' zs' => extractZip extract x w₀ ts es zs es' zs', ?_⟩
  intro x ts es zs es' zs' hne hv hv'
  simp only [SigmaProtocol.Accepts, listRepetition, Bool.and_eq_true, decide_eq_true_eq] at hv hv'
  exact extractZip_spec hsound x w₀ k ts es zs es' zs'
    hv.1.1 hv.1.2.1 hv.1.2.2 hv'.1.2.1 hv'.1.2.2 hne hv.2 hv'.2

private theorem listRepetition_hvzk {W X T E Z : Type} {R : W → X → Prop}
    {P : SigmaProtocol W X T E Z} (e₀ : E) {simComp : X → E → ProbComp (T × Z)}
    {simulate : X → E → PMF (T × Z)} (hhvzk : P.SpecialHVZK R simulate)
    (hsim : ∀ x e, (simComp x e).eval = simulate x e) {w : W} {x : X} (hR : R w x) :
    ∀ (k : ℕ) (es : List E),
      ProbComp.eval (do
        let tzs ← ((es ++ List.replicate (k - es.length) e₀).take k).mapM (simComp x)
        return (tzs.map Prod.fst, (tzs.take es.length).map Prod.snd)) =
      (listRepetition P k).transcript w x es
  | 0, _ => by
    simp [SigmaProtocol.transcript, listRepetition, Probability.PMF.iid]
  | k + 1, [] => by
    have ih := listRepetition_hvzk e₀ hhvzk hsim hR k []
    simp only [List.nil_append, List.length_nil, Nat.sub_zero, List.replicate_succ,
      List.take_succ_cons, List.mapM_cons, ProbComp.eval_bind, ProbComp.eval_pure] at ih ⊢
    rw [hsim x e₀, hhvzk.transcript_eq w x hR e₀]
    simpa only [SigmaProtocol.transcript, listRepetition, Probability.PMF.iid, pmf_norm,
      List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.map_cons, List.zipWith_nil_right,
      List.take_zero, List.map_nil] using
      congrArg (fun m => (P.commit w x).bind fun ts =>
        m.map fun p => (ts.1 :: p.1, ([] : List Z))) ih
  | k + 1, e :: es => by
    have ih := listRepetition_hvzk e₀ hhvzk hsim hR k es
    simp only [List.cons_append, List.length_cons, Nat.succ_sub_succ_eq_sub,
      List.take_succ_cons, List.mapM_cons, ProbComp.eval_bind, ProbComp.eval_pure] at ih ⊢
    rw [hsim x e, hhvzk.transcript_eq w x hR e]
    simpa only [SigmaProtocol.transcript, listRepetition, Probability.PMF.iid, pmf_norm,
      List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.map_cons, List.zipWith_cons_cons,
      List.take_succ_cons] using
      congrArg (fun m => (P.commit w x).bind fun ts =>
        m.map fun p => (ts.1 :: p.1, P.respond w x ts.2 e :: p.2)) ih

/-- `(κ + 1)`-fold parallel-repetition `SigmaZKParams` family turning any fixed Sigma protocol `P`
with uniform challenges over `E` into a security-parameter-indexed family over fixed `List` carrier
types, reusing `OracleComp.replicate`. -/
@[reducible, expose] noncomputable def listRepetitionParams {W X T E Z : Type} [Fintype E]
    [Nonempty E] (R : W → X → Prop) (P : SigmaProtocol W X T E Z)
    (sampleCommit : W → X → ProbComp (T × P.State)) :
    SigmaZKParams W X (List T) (List E) (List Z) where
  rel := R
  proto := fun κ => listRepetition P (κ + 1)
  sampleCommit := fun κ w x => do
    let tss ← OracleComp.replicate (κ + 1) (sampleCommit w x)
    return (tss.map Prod.fst, tss.map Prod.snd)
  sampleChallenge := fun κ => OracleComp.replicate (κ + 1) (ProbComp.uniform E)

/-- `SigmaZKSecurity` certificate for `(κ + 1)`-fold parallel repetition
`listRepetitionParams R P sampleCommit` using the `List.mapM`-based straight-line simulator
`listRepetitionSim e₀ simComp`: exact `0` HVZK distance and challenge max-atom bound
`(Fintype.card E : ℝ≥0)⁻¹ ^ (κ + 1)`. -/
theorem sigmaZKSecurity_listRepetition {W X T E Z : Type} [Nonempty W] [Fintype E] [Nonempty E]
    {R : W → X → Prop} (P : SigmaProtocol W X T E Z) (e₀ : E)
    (sampleCommit : W → X → ProbComp (T × P.State))
    (simComp : X → E → ProbComp (T × Z))
    (hcom : P.CommitRealizedBy sampleCommit)
    {extract : X → T → E → Z → E → Z → W} (hsound : P.SpecialSoundness R extract)
    {simulate : X → E → PMF (T × Z)} (hhvzk : P.SpecialHVZK R simulate)
    (hsim : ∀ x e, (simComp x e).eval = simulate x e) :
    SigmaZKSecurity (listRepetitionParams R P sampleCommit) (listRepetitionSim e₀ simComp)
      (fun _ => 0) (fun κ => (Fintype.card E : ℝ≥0)⁻¹ ^ (κ + 1)) where
  commit_realized κ := listRepetition_commit_realized P hcom (κ + 1)
  sound κ := listRepetition_specialSoundness hsound (κ + 1)
  hvzk κ w x hR es := by
    rw [listRepetitionParams, listRepetitionSim, listRepetition_hvzk e₀ hhvzk hsim hR (κ + 1) es]
    exact CloseTo.refl _
  challenge_atom κ es := by
    have hne : (Fintype.card E : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hatom (e : E) :
        (ProbComp.uniform E).eval e ≤ (((Fintype.card E : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      rw [ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply, ENNReal.coe_inv hne,
        ENNReal.coe_natCast]
    simpa only [listRepetitionParams, ENNReal.coe_pow] using
      eval_replicate_apply_le hatom (κ + 1) es

/-- Asymptotic UC realization (`Realizes`) of the language-membership functionality
`fzkMembership R` via `(κ + 1)`-fold parallel repetition of any single fixed 2-special-sound,
perfect-special-HVZK Sigma protocol `P` with `2 ≤ Fintype.card E`. -/
theorem realizes_sigmaZK_listRepetition {W X T E Z : Type} [Nonempty W] [Fintype E] [Nonempty E]
    [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    {R : W → X → Prop} [DecidableRel R] (P : SigmaProtocol W X T E Z)
    (hcard : 2 ≤ Fintype.card E)
    (sampleCommit : W → X → ProbComp (T × P.State))
    (simComp : X → E → ProbComp (T × Z)) {bSim : ℕ}
    (hcom : P.CommitRealizedBy sampleCommit)
    (hsimB : ∀ x e, (simComp x e).IsQueryBounded bSim)
    {extract : X → T → E → Z → E → Z → W} (hsound : P.SpecialSoundness R extract)
    {simulate : X → E → PMF (T × Z)} (hhvzk : P.SpecialHVZK R simulate)
    (hsim : ∀ x e, (simComp x e).eval = simulate x e) :
    Realizes (sigmaZKProtocol (listRepetitionParams R P sampleCommit)) (fzkMembership R) := by
  let e₀ : E := Classical.arbitrary E
  have hsec := sigmaZKSecurity_listRepetition P e₀ sampleCommit simComp hcom hsound hhvzk hsim
  have hCh : ∀ κ, ((listRepetitionParams R P sampleCommit).sampleChallenge κ).IsQueryBounded
      ((Polynomial.X + 1).eval κ) := fun κ => by
    simpa [listRepetitionParams, Polynomial.eval_add] using
      isCostBounded_replicate (ProbComp.isQueryBounded_uniform E) (κ + 1)
  have hSim : ∀ κ x es, (listRepetitionSim e₀ simComp κ x es).IsQueryBounded
      (((Polynomial.X + 1) * Polynomial.C bSim).eval κ) := fun κ x es => by
    simpa [Polynomial.eval_mul, Polynomial.eval_add] using
      listRepetitionSim_isQueryBounded e₀ hsimB κ x es
  exact realizes_sigmaZK (listRepetitionParams R P sampleCommit) hsec hCh hSim negligible_zero
    ((negligible_geometric
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < Fintype.card E)))).shift 1)

/-- Honest-run completeness for `listRepetitionParams`, derived from `SigmaProtocol.SpecialHVZK`
and the challenge length invariant of `OracleComp.replicate`. -/
theorem eval_exec_sigmaZKHonestEnv_listRepetition {W X T E Z : Type} [Fintype E] [Nonempty E]
    [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    {R : W → X → Prop} [DecidableRel R] (P : SigmaProtocol W X T E Z)
    (sampleCommit : W → X → ProbComp (T × P.State))
    (hcom : P.CommitRealizedBy sampleCommit)
    {simulate : X → E → PMF (T × Z)} (hhvzk : P.SpecialHVZK R simulate)
    {w : W} {x : X} (hR : R w x) (κ : ℕ) (aux : List Bool) :
    (exec (sigmaZKProtocol (listRepetitionParams R P sampleCommit)) (dummyAdversary 2 _ _) ∅
      (sigmaZKHonestEnv x w) κ aux).eval = PMF.pure true :=
  eval_exec_sigmaZKHonestEnv (listRepetitionParams R P sampleCommit) κ hR
    (listRepetition_commit_realized P hcom (κ + 1))
    (fun es hes =>
      listRepetition_complete_of_length (complete_of_specialHVZK hhvzk) hR
        ((ProbComp.mem_support_replicate_iff (κ + 1) (ProbComp.uniform E) es).mp hes).1)
    aux

end

end Cslib.Crypto.Protocols.UC
