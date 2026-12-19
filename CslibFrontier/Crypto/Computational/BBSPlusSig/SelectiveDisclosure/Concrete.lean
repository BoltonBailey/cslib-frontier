/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BBSPlusSig.SelectiveDisclosure
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.FiatShamir.Concrete
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Interactive.Concrete
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.GameHop

/-!
# Concrete Security Bounds and Separations for BBS+ Selective Disclosure

Concrete interactive and Fiat–Shamir ROM zero-knowledge bounds, presentation unlinkability, and
boundary separations complementing
`CslibFrontier.Crypto.Computational.BBSPlusSig.SelectiveDisclosure`
(Boneh–Boyen–Shacham, CRYPTO 2004; Au–Susilo–Mu, SCN 2006, cited in plain prose without
proceedings locators). These bounds are library-level/original complements rather than a registered
cited theorem.

1. **Interactive HVZK and presentation unlinkability** (`bbsSDSampleCommit`, `bbsSDSimComp`,
   `bbsSD_hvzk_indistinguishableWithin`, `bbsSD_unlinkable_indistinguishableWithin`): exact
   `0`-advantage interactive HVZK and witness unlinkability for any resource predicate `Within`
   when `|G₁| = q` (prime `q`) and `params.h₀ ≠ 0`.
2. **Degenerate-`h₀` separations** (`bbsSDZeroH0Distinguisher`,
   `not_bbsSD_unlinkable_of_h0_eq_zero`, `advantage_bbsSDZeroH0Distinguisher_hvzk_eq`): when
   `params.h₀ = 0`, deterministic inspection of `blindedA` distinguishes witnesses with distinct
   `sig.A` with advantage `1` and separates real presentations from `bbsSDSimComp` with exact
   advantage `1 - |G₁|⁻¹`.
3. **Single-challenge cheating separation** (`bbsSDSingleChallengeProver`,
   `succProbability_bbsSD_soundGame_singleChallenge_eq_one`,
   `not_bbsSD_soundGame_succWithin_of_fixed`): when `|C| = 1`, deterministic cheating convinces
   the interactive verifier with probability `1` and refutes `Game.SuccWithin` below `1`.
4. **Fiat–Shamir ROM zero knowledge** (`bbsSD_nizk_zk_withinQueries`, `bbsSD_nizk_zk_queryBounded`):
   query-bounded concrete `(Qp, Qro)` and asymptotic adaptive multi-theorem ROM zero knowledge when
   `|G₁| = q` (prime `q`), `params.h₀ ≠ 0`, and `1 / q n` is negligible.

## Scope

* Interactive HVZK (`bbsSD_hvzk_indistinguishableWithin`) and Fiat–Shamir ROM zero knowledge
  (`bbsSD_nizk_zk_withinQueries`, `bbsSD_nizk_zk_queryBounded`) reduce against the exact-uniform /
  `PMF`-level simulator `bbsSDSimComp` (`simulate`), without a PPT or Turing-machine efficiency
  certificate for the simulator; uniform PPT simulator realizations and rewinding proof-of-knowledge
  extraction with PPT/query-bounded extractor certificates remain tracked under `#5293` (cf.
  `CslibFrontier/Crypto/Protocols/SigmaProtocol/FiatShamir/Concrete.lean`).
* False-statement soundness wrappers are omitted: over prime `q`, `Rel params D` is total not only
  when `pk ∈ ⟨g₂⟩` or when `|G₁| = q` with `h₀ ≠ 0` or `∃ i ∉ D, h i ≠ 0`, but also whenever
  `|G₂| ≤ q` or `|GT| ≤ q` (hence on every `toBBSParams P d r g₀ h₀ h` from any
  `PairingGroupFamily`). Callers on non-prime-order modules or high-rank `G₂`, `GT` can apply
  generic `SigmaProtocol` theorems directly to `sigmaProtocol_specialSoundness`.

## Main definitions

* `Cslib.Crypto.BBSPlusSig.SelectiveDisclosure.bbsSDSampleCommit`: `ProbComp` realization of the
  prover's first-round commitment sampler `(blindedA, comm)` and internal randomness `(r₂, ρ)`.
* `Cslib.Crypto.BBSPlusSig.SelectiveDisclosure.bbsSDSimComp`: `ProbComp` realization of
  `SelectiveDisclosure.simulate`, delegating the `GT` component to `SigmaProtocol.linearSimComp`.
* `Cslib.Crypto.BBSPlusSig.SelectiveDisclosure.bbsSDZeroH0Distinguisher`: deterministic transcript
  distinguisher testing whether `blindedA = targetA` when `params.h₀ = 0`.
* `Cslib.Crypto.BBSPlusSig.SelectiveDisclosure.bbsSDSingleChallengeProver`: deterministic cheating
  prover for a single known challenge `c₀`.

## Main results

* `Cslib.Crypto.BBSPlusSig.SelectiveDisclosure.bbsSD_hvzk_indistinguishableWithin`: concrete
  `0`-advantage interactive HVZK over arbitrary `Within`.
* `Cslib.Crypto.BBSPlusSig.SelectiveDisclosure.bbsSD_unlinkable_indistinguishableWithin`: concrete
  `0`-advantage witness unlinkability over arbitrary `Within`.
* `Cslib.Crypto.BBSPlusSig.SelectiveDisclosure.not_bbsSD_unlinkable_of_h0_eq_zero`: advantage-`1`
  unlinkability refutation when `params.h₀ = 0`.
* `Cslib.Crypto.BBSPlusSig.SelectiveDisclosure.advantage_bbsSDZeroH0Distinguisher_hvzk_eq`: exact
  `1 - |G₁|⁻¹` HVZK separation advantage when `params.h₀ = 0`.
* Exact `1` cheating probability and `Game.SuccWithin` refutation when `|C| = 1`:
`Cslib.Crypto.BBSPlusSig.SelectiveDisclosure.succProbability_bbsSD_soundGame_singleChallenge_eq_one`
  and `Cslib.Crypto.BBSPlusSig.SelectiveDisclosure.not_bbsSD_soundGame_succWithin_of_fixed`.
* `Cslib.Crypto.BBSPlusSig.SelectiveDisclosure.bbsSD_nizk_zk_withinQueries`,
  `Cslib.Crypto.BBSPlusSig.SelectiveDisclosure.bbsSD_nizk_zk_queryBounded`: concrete `(Qp, Qro)`
  and asymptotic polynomial-query Fiat–Shamir ROM zero-knowledge bounds.
-/

public section

namespace Cslib.Crypto.BBSPlusSig.SelectiveDisclosure

open Cslib.Crypto.BBSPlusSig Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SigmaProtocol
open Cslib.Probability
open scoped ENNReal NNReal

section InteractiveBounds

variable {G₁ G₂ GT C : Type} {q r : ℕ}
  [AddCommGroup G₁] [Module (ZMod q) G₁] [AddCommGroup G₂] [Module (ZMod q) G₂]
  [AddCommGroup GT] [Module (ZMod q) GT]

/-- `ProbComp` realization of the selective-disclosure prover's first-round commitment
and internal state `(blindedA, comm, r₂, ρ)`. -/
@[expose] noncomputable def bbsSDSampleCommit [NeZero q] (params : Params G₁ G₂ GT q r)
    (D : Finset (Fin r)) (w : Witness G₁ q r) (stmt : Statement G₂ q D) :
    ProbComp (Commitment G₁ GT × (ZMod q × Response q D)) :=
  (fun p : ZMod q × Response q D =>
    let blindedA := w.sig.A + p.1 • params.h₀
    (Commitment.mk blindedA (linearMap params stmt.pk D blindedA p.2), p)) <$>
    ProbComp.uniform (ZMod q × Response q D)

/-- `ProbComp` realization of `SelectiveDisclosure.simulate`, delegating the `GT` component to
`SigmaProtocol.linearSimComp`. -/
@[expose] noncomputable def bbsSDSimComp [NeZero q] [Fintype G₁] (params : Params G₁ G₂ GT q r)
    (D : Finset (Fin r)) (ι : C ↪ ZMod q) (stmt : Statement G₂ q D) (c : C) :
    ProbComp (Commitment G₁ GT × Response q D) := do
  let blindedA ← ProbComp.uniform G₁
  let ⟨t, z⟩ ← SigmaProtocol.linearSimComp
    (linearMap params stmt.pk D) (target params D stmt) ι blindedA c
  pure (⟨blindedA, t⟩, z)

private theorem commitRealizedBy_bbsSDSampleCommit [NeZero q] [DecidableEq GT]
    (params : Params G₁ G₂ GT q r) (D : Finset (Fin r)) (ι : C ↪ ZMod q) :
    (sigmaProtocol params D ι).CommitRealizedBy (bbsSDSampleCommit params D) := by
  intro w stmt
  simp [bbsSDSampleCommit, sigmaProtocol, ProbComp.eval_uniform]

/-- `bbsSDSimComp` evaluates to `SelectiveDisclosure.simulate`. -/
theorem eval_bbsSDSimComp [NeZero q] [Fintype G₁] (params : Params G₁ G₂ GT q r)
    (D : Finset (Fin r)) (ι : C ↪ ZMod q) (stmt : Statement G₂ q D) (c : C) :
    (bbsSDSimComp params D ι stmt c).eval = simulate params D ι stmt c := by
  simp only [bbsSDSimComp, simulate, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, SigmaProtocol.eval_linearSimComp]
  refine congrArg ((PMF.uniformOfFintype G₁).bind ·) (funext fun blindedA => ?_)
  simp [PMF.map, Function.comp_def]

/-- Concrete `0`-advantage interactive honest-verifier zero knowledge for selective disclosure over
any resource predicate `Within`, assuming `|G₁| = q` and `params.h₀ ≠ 0`. Uses the exact-uniform /
`PMF`-level simulator `bbsSDSimComp` (`simulate`), with no PPT efficiency certificate (`#5293`). -/
theorem bbsSD_hvzk_indistinguishableWithin [Fintype C] [Nonempty C] [DecidableEq GT] [Fintype G₁]
    (params : Params G₁ G₂ GT q r) (D : Finset (Fin r)) (ι : C ↪ ZMod q)
    [Fact (Nat.Prime q)] (hcard : Fintype.card G₁ = q) (hh₀ : params.h₀ ≠ 0)
    {w : Witness G₁ q r} {stmt : Statement G₂ q D} (hw : Rel params D w stmt)
    {Resource : Type*}
    (Within : ℕ → Resource →
      ((sigmaProtocol params D ι).interactiveSpec.Transcript → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      ((sigmaProtocol params D ι).interactiveHVZKRealGame (bbsSDSampleCommit params D) stmt w)
      ((sigmaProtocol params D ι).interactiveHVZKSimGame (bbsSDSimComp params D ι) stmt)
      Within (fun _ _ => 0) :=
  indistinguishableWithin_interactiveHVZK_of_hvzk
    (SpecialHVZK.hvzk_zero (sigmaProtocol_specialHVZK params D ι hcard hh₀)
      (commitRealizedBy_bbsSDSampleCommit params D ι) (eval_bbsSDSimComp params D ι))
    hw Within

/-- Concrete `0`-advantage presentation unlinkability across any two valid witnesses `w₀, w₁`
satisfying `Rel params D w stmt` when `|G₁| = q` and `params.h₀ ≠ 0`. -/
theorem bbsSD_unlinkable_indistinguishableWithin [Fintype C] [Nonempty C] [DecidableEq GT]
    [Fintype G₁] (params : Params G₁ G₂ GT q r) (D : Finset (Fin r)) (ι : C ↪ ZMod q)
    [Fact (Nat.Prime q)] (hcard : Fintype.card G₁ = q) (hh₀ : params.h₀ ≠ 0)
    {w₀ w₁ : Witness G₁ q r} {stmt : Statement G₂ q D}
    (hw₀ : Rel params D w₀ stmt) (hw₁ : Rel params D w₁ stmt)
    {Resource : Type*}
    (Within : ℕ → Resource →
      ((sigmaProtocol params D ι).interactiveSpec.Transcript → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      ((sigmaProtocol params D ι).interactiveHVZKRealGame (bbsSDSampleCommit params D) stmt w₀)
      ((sigmaProtocol params D ι).interactiveHVZKRealGame (bbsSDSampleCommit params D) stmt w₁)
      Within (fun _ _ => 0) := by
  intro n res dist hdist
  have h0 := bbsSD_hvzk_indistinguishableWithin params D ι hcard hh₀ hw₀ Within n res dist hdist
  have h1 := bbsSD_hvzk_indistinguishableWithin params D ι hcard hh₀ hw₁ Within n res dist hdist
  game_trans using [h0, h1]

/-- Deterministic transcript distinguisher checking whether `blindedA = targetA`, breaking
both presentation unlinkability and simulation HVZK when `params.h₀ = 0`. -/
@[expose] noncomputable def bbsSDZeroH0Distinguisher [NeZero q] [DecidableEq G₁] [DecidableEq GT]
    (params : Params G₁ G₂ GT q r) (D : Finset (Fin r)) (ι : C ↪ ZMod q)
    (targetA : G₁) (τ : (sigmaProtocol params D ι).interactiveSpec.Transcript) :
    ProbComp Bool :=
  pure (decide (((sigmaProtocol params D ι).commitOfTranscript τ).blindedA = targetA))

private theorem interactiveHVZKRealGame_zeroH0_eq [NeZero q] [Fintype C] [Nonempty C]
    [DecidableEq G₁] [DecidableEq GT]
    (params : Params G₁ G₂ GT q r) (D : Finset (Fin r)) (ι : C ↪ ZMod q)
    (hh₀ : params.h₀ = 0) (stmt : Statement G₂ q D) (w : Witness G₁ q r)
    (targetA : G₁) (n : ℕ) :
    (sigmaProtocol params D ι).interactiveHVZKRealGame (bbsSDSampleCommit params D) stmt w
      (bbsSDZeroH0Distinguisher params D ι targetA) n =
      PMF.pure (decide (w.sig.A = targetA)) := by
  dsimp only [SigmaProtocol.interactiveHVZKRealGame]
  have hmap := (sigmaProtocol params D ι).map_transcript_eval_toInteractiveReduction_run
    (commitRealizedBy_bbsSDSampleCommit params D ι) stmt w
  have hbm :
      ((Cslib.Interactive.World.plain.eval
          (((sigmaProtocol params D ι).toInteractiveReduction (bbsSDSampleCommit params D)).run
            stmt w)).bind
        fun exec => (bbsSDZeroH0Distinguisher params D ι targetA exec.transcript).eval) =
      ((Cslib.Interactive.World.plain.eval
          (((sigmaProtocol params D ι).toInteractiveReduction (bbsSDSampleCommit params D)).run
            stmt w)).map
          Cslib.Interactive.Execution.transcript).bind
        fun t => (bbsSDZeroH0Distinguisher params D ι targetA t).eval :=
    (PMF.bind_map _ Cslib.Interactive.Execution.transcript
      (fun t => (bbsSDZeroH0Distinguisher params D ι targetA t).eval)).symm
  rw [PMF.monad_bind_eq_bind, hbm, hmap, PMF.bind_map]
  refine PMF.bind_eq_pure_of_forall_mem_support fun tcz htcz => ?_
  rcases tcz with ⟨t, c, z⟩
  simp only [SigmaProtocol.conversation, PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at htcz
  rcases htcz with ⟨⟨t', st⟩, hcommit, c', _, hEq⟩
  rw [PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff] at hEq
  have hteq : t = t' := (Prod.mk.inj hEq).1
  have hcommit' : (t', (st : ZMod q × Response q D)) ∈
      ((PMF.uniformOfFintype (ZMod q × Response q D)).map fun ⟨r₂, ρ⟩ =>
        let blindedA := w.sig.A + r₂ • params.h₀
        (⟨blindedA, linearMap params stmt.pk D blindedA ρ⟩, (r₂, ρ))).support :=
    hcommit
  rw [PMF.mem_support_map_iff] at hcommit'
  rcases hcommit' with ⟨⟨r₂, ρ⟩, _, ht⟩
  have hblind : t.blindedA = w.sig.A := by
    have ht1 : t = Commitment.mk (w.sig.A + r₂ • params.h₀)
        ((linearMap params stmt.pk D (w.sig.A + r₂ • params.h₀)) ρ) := by
      rw [hteq]
      exact (Prod.mk.inj ht).1.symm
    rw [ht1, hh₀, smul_zero, add_zero]
  simp [bbsSDZeroH0Distinguisher, ProbComp.eval_pure, hblind, commitOfTranscript,
    transcriptOfConversation]

/-- Degenerate-`h₀` unlinkability refutation: when `params.h₀ = 0` and two witnesses have distinct
`sig.A`, `bbsSDZeroH0Distinguisher` achieves distinguishing advantage `1`, refuting
`Game.IndistinguishableWithin` for any bound `ε n₀ res₀ < 1`. -/
theorem not_bbsSD_unlinkable_of_h0_eq_zero [NeZero q] [Fintype C] [Nonempty C]
    [DecidableEq G₁] [DecidableEq GT]
    (params : Params G₁ G₂ GT q r) (D : Finset (Fin r)) (ι : C ↪ ZMod q)
    (hh₀ : params.h₀ = 0) (stmt : Statement G₂ q D) (w₀ w₁ : Witness G₁ q r)
    (hne : w₀.sig.A ≠ w₁.sig.A) {Resource : Type*}
    {Within : ℕ → Resource →
      ((sigmaProtocol params D ι).interactiveSpec.Transcript → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n₀ : ℕ} {res₀ : Resource}
    (hw : Within n₀ res₀ (bbsSDZeroH0Distinguisher params D ι w₀.sig.A))
    (hlt : ε n₀ res₀ < 1) :
    ¬ Game.IndistinguishableWithin
      ((sigmaProtocol params D ι).interactiveHVZKRealGame (bbsSDSampleCommit params D) stmt w₀)
      ((sigmaProtocol params D ι).interactiveHVZKRealGame (bbsSDSampleCommit params D) stmt w₁)
      Within ε :=
  Game.IndistinguishableWithin.not_of_lt n₀ res₀
    (bbsSDZeroH0Distinguisher params D ι w₀.sig.A) hw <| by
    rw [interactiveHVZKRealGame_zeroH0_eq params D ι hh₀ stmt w₀ w₀.sig.A n₀,
      interactiveHVZKRealGame_zeroH0_eq params D ι hh₀ stmt w₁ w₀.sig.A n₀]
    simpa [Ne.symm hne, Game.succProbability, PMF.pure_apply] using hlt

/-- Degenerate-`h₀` HVZK gap: when `params.h₀ = 0`, `bbsSDZeroH0Distinguisher w.sig.A` separates
honest presentations from `bbsSDSimComp` with exact advantage `1 - |G₁|⁻¹`. -/
theorem advantage_bbsSDZeroH0Distinguisher_hvzk_eq [NeZero q] [Fintype C] [Nonempty C]
    [DecidableEq G₁] [DecidableEq GT] [Fintype G₁]
    (params : Params G₁ G₂ GT q r) (D : Finset (Fin r)) (ι : C ↪ ZMod q)
    (hh₀ : params.h₀ = 0) (stmt : Statement G₂ q D) (w : Witness G₁ q r) (n : ℕ) :
    Game.advantage
        ((sigmaProtocol params D ι).interactiveHVZKRealGame (bbsSDSampleCommit params D) stmt w
          (bbsSDZeroH0Distinguisher params D ι w.sig.A) n)
        ((sigmaProtocol params D ι).interactiveHVZKSimGame (bbsSDSimComp params D ι) stmt
          (bbsSDZeroH0Distinguisher params D ι w.sig.A) n) =
      1 - (Fintype.card G₁ : ℝ≥0)⁻¹ := by
  have hsim :
      ((sigmaProtocol params D ι).interactiveHVZKSimGame (bbsSDSimComp params D ι) stmt
        (bbsSDZeroH0Distinguisher params D ι w.sig.A) n) true =
        (Fintype.card G₁ : ℝ≥0∞)⁻¹ := by
    simp only [SigmaProtocol.interactiveHVZKSimGame, (sigmaProtocol params D ι).eval_interactiveSim,
      eval_bbsSDSimComp, simulate, linearSimulate, pmf_norm, Function.comp_def,
      bbsSDZeroH0Distinguisher, ProbComp.eval_pure]
    have hcomm :
        ∀ (a : G₁) (u : GT) (c : C) (z : Response q D),
          decide (((sigmaProtocol params D ι).commitOfTranscript
            ((sigmaProtocol params D ι).interactiveTranscript ⟨a, u⟩ c z)).blindedA =
              w.sig.A) =
            decide (a = w.sig.A) := fun a u c z =>
      Bool.eq_iff_iff.mpr <| by
        rw [decide_eq_true_eq, decide_eq_true_eq, commitOfTranscript_interactiveTranscript]
    simp_rw [hcomm, PMF.bind_const]
    rw [Cslib.Probability.PMF.bind_pure_decide_eq_apply_true' (PMF.uniformOfFintype G₁) w.sig.A,
      PMF.uniformOfFintype_apply]
  have hsim' :
      Game.succProbability
        ((sigmaProtocol params D ι).interactiveHVZKSimGame (bbsSDSimComp params D ι) stmt
          (bbsSDZeroH0Distinguisher params D ι w.sig.A) n) = (Fintype.card G₁ : ℝ≥0)⁻¹ := by
    rw [← ENNReal.coe_inj, Game.coe_succProbability_ennreal, hsim,
      ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast]
  rw [interactiveHVZKRealGame_zeroH0_eq params D ι hh₀ stmt w w.sig.A n, decide_eq_true rfl,
    Game.advantage_pure_true_left, Game.failProbability_eq, hsim']

/-- Deterministic cheating prover strategy for a known challenge `c₀`, sending
`comm := -ι c₀ • target params D stmt 0` and response `0` with `blindedA = 0`. -/
@[expose] noncomputable def bbsSDSingleChallengeProver [NeZero q]
    [DecidableEq GT] (params : Params G₁ G₂ GT q r) (D : Finset (Fin r)) (ι : C ↪ ZMod q)
    (stmt : Statement G₂ q D) (c₀ : C) :
    ℕ → ProbOracleComp OracleSpec.empty
      (Cslib.Interactive.ProverStrategy (ProbOracleComp OracleSpec.empty)
        (sigmaProtocol params D ι).interactiveSpec Unit) :=
  (sigmaProtocol params D ι).interactiveFixedProver ⟨0, -(ι c₀ • target params D stmt 0)⟩ 0

/-- When `|C| = 1`, `bbsSDSingleChallengeProver` convinces the interactive verifier with exact
probability `1` (`= 1`). -/
theorem succProbability_bbsSD_soundGame_singleChallenge_eq_one [NeZero q] [Fintype C] [Nonempty C]
    [DecidableEq GT] (params : Params G₁ G₂ GT q r) (D : Finset (Fin r)) (ι : C ↪ ZMod q)
    (stmt : Statement G₂ q D) (c₀ : C) (hcard : Fintype.card C = 1) (n : ℕ) :
    Game.succProbability
      ((sigmaProtocol params D ι).soundGame stmt
        (bbsSDSingleChallengeProver params D ι stmt c₀) n) = 1 := by
  have hsub : Subsingleton C := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  have hver : ∀ c : C, (sigmaProtocol params D ι).verify stmt
      ⟨0, -(ι c₀ • target params D stmt 0)⟩ c 0 = true := fun c => by
    have hc : c = c₀ := Subsingleton.elim c c₀
    subst hc
    dsimp only [sigmaProtocol]
    simp [map_zero]
  have hsamplers : (sigmaProtocol params D ι).toInteractiveVerifier.samplers =
      (ProbComp.uniform C, ()) := rfl
  rw [SigmaProtocol.soundGame, bbsSDSingleChallengeProver,
    Cslib.Interactive.World.plain_eval_execute, hsamplers]
  simp [Game.succProbability, pmf_norm, SigmaProtocol.interactiveFixedProver,
    Cslib.Interactive.runStrategy, Cslib.Interactive.plainLaw_sample, ProbComp.eval_uniform,
    SigmaProtocol.toInteractiveVerifier_outputOn, SigmaProtocol.commitOfTranscript,
    SigmaProtocol.challengeOfTranscript, SigmaProtocol.responseOfTranscript, hver, hcard]

/-- Fixed-challenge soundness refutation: when `|C| = 1`, selective disclosure cannot satisfy
`Game.SuccWithin` with any bound `ε n₀ r₀ < 1`. -/
theorem not_bbsSD_soundGame_succWithin_of_fixed [NeZero q] [Fintype C] [Nonempty C]
    [DecidableEq GT] (params : Params G₁ G₂ GT q r) (D : Finset (Fin r)) (ι : C ↪ ZMod q)
    (stmt : Statement G₂ q D) (c₀ : C) (hcard : Fintype.card C = 1)
    {Resource : Type*}
    {Within : ℕ → Resource →
      (ℕ → ProbOracleComp OracleSpec.empty
        (Cslib.Interactive.ProverStrategy (ProbOracleComp OracleSpec.empty)
          (sigmaProtocol params D ι).interactiveSpec Unit)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n₀ : ℕ} {r₀ : Resource}
    (hw : Within n₀ r₀ (bbsSDSingleChallengeProver params D ι stmt c₀))
    (hlt : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin ((sigmaProtocol params D ι).soundGame stmt) Within ε :=
  Game.SuccWithin.not_of_lt n₀ r₀ (bbsSDSingleChallengeProver params D ι stmt c₀) hw <| by
    simpa [succProbability_bbsSD_soundGame_singleChallenge_eq_one
      params D ι stmt c₀ hcard n₀] using hlt

end InteractiveBounds

section FiatShamirNIZKBounds

variable {G₁ G₂ GT C : ℕ → Type} {q r : ℕ → ℕ}
  [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (ZMod (q n)) (G₁ n)]
  [∀ n, AddCommGroup (G₂ n)] [∀ n, Module (ZMod (q n)) (G₂ n)]
  [∀ n, AddCommGroup (GT n)] [∀ n, Module (ZMod (q n)) (GT n)]
  [∀ n, Fact (Nat.Prime (q n))]
  [∀ n, Fintype (C n)] [∀ n, Nonempty (C n)]

/-- Query-bounded concrete `(Qp, Qro)` adaptive multi-theorem Fiat–Shamir ROM zero knowledge for
selective disclosure, with distinguishing advantage `nizkZKError Qp Qro (q n)⁻¹` against the
exact-uniform / `PMF`-level simulator `simulate` (quantifying over computationally unbounded
query-bounded distinguishers, with no simulator PPT certificate; `#5293`). -/
theorem bbsSD_nizk_zk_withinQueries [∀ n, DecidableEq (G₁ n)] [∀ n, DecidableEq (G₂ n)]
    [∀ n, DecidableEq (GT n)] [∀ n, Fintype (G₁ n)]
    (params : ∀ n, Params (G₁ n) (G₂ n) (GT n) (q n) (r n))
    (D : ∀ n, Finset (Fin (r n))) (ι : ∀ n, C n ↪ ZMod (q n))
    (hcard : ∀ n, Fintype.card (G₁ n) = q n) (hh₀ : ∀ n, (params n).h₀ ≠ 0)
    (valid : ∀ n, Witness (G₁ n) (q n) (r n) → Statement (G₂ n) (q n) (D n) → Bool)
    (hvalid : ∀ n w stmt, valid n w stmt = true → Rel (params n) (D n) w stmt) :
    Game.IndistinguishableWithin
      (fun dist n => (sigmaProtocol (params n) (D n) (ι n)).fiatShamirNIZKRealGame (valid n)
        (dist n))
      (fun dist n => fiatShamirNIZKSimGame (simulate (params n) (D n) (ι n)) (valid n) (dist n))
      (WithinNIZKCalls (fun n => Witness (G₁ n) (q n) (r n)) (fun n => Statement (G₂ n) (q n) (D n))
        (fun n => Commitment (G₁ n) (GT n)) C (fun n => Response (q n) (D n)))
      (fun n res => nizkZKError res.1 res.2 (q n : ℝ≥0)⁻¹) :=
  fiatShamirNIZK_zk_withinQueries
    (fun n => sigmaProtocol (params n) (D n) (ι n))
    (fun n => Rel (params n) (D n))
    (fun n => simulate (params n) (D n) (ι n))
    valid (fun n => (q n : ℝ≥0)⁻¹) hvalid
    (fun n => sigmaProtocol_specialHVZK (params n) (D n) (ι n) (hcard n) (hh₀ n))
    (fun n => sigmaProtocol_unpredictableCommitments (params n) (D n) (ι n) (hh₀ n))

/-- Query-bounded asymptotic Fiat–Shamir ROM zero knowledge for selective disclosure whenever
`1 / q n` is negligible, against the exact-uniform / `PMF`-level simulator `simulate` (with no
simulator PPT efficiency certificate; `#5293`). -/
theorem bbsSD_nizk_zk_queryBounded [∀ n, DecidableEq (G₁ n)] [∀ n, DecidableEq (G₂ n)]
    [∀ n, DecidableEq (GT n)] [∀ n, Fintype (G₁ n)]
    (params : ∀ n, Params (G₁ n) (G₂ n) (GT n) (q n) (r n))
    (D : ∀ n, Finset (Fin (r n))) (ι : ∀ n, C n ↪ ZMod (q n))
    (hcard : ∀ n, Fintype.card (G₁ n) = q n) (hh₀ : ∀ n, (params n).h₀ ≠ 0)
    (valid : ∀ n, Witness (G₁ n) (q n) (r n) → Statement (G₂ n) (q n) (D n) → Bool)
    (hvalid : ∀ n w stmt, valid n w stmt = true → Rel (params n) (D n) w stmt)
    (hq : Negligible fun n => (q n : ℝ≥0)⁻¹) :
    Game.Indistinguishable
      (fun dist n => (sigmaProtocol (params n) (D n) (ι n)).fiatShamirNIZKRealGame (valid n)
        (dist n))
      (fun dist n => fiatShamirNIZKSimGame (simulate (params n) (D n) (ι n)) (valid n) (dist n))
      fun dist => ∃ Qp Qro : ℕ → ℕ, PolynomiallyBounded Qp ∧ PolynomiallyBounded Qro ∧
        ∀ n, WithinNIZKCalls (fun m => Witness (G₁ m) (q m) (r m))
          (fun m => Statement (G₂ m) (q m) (D m)) (fun m => Commitment (G₁ m) (GT m)) C
          (fun m => Response (q m) (D m)) n (Qp n, Qro n) dist :=
  fiatShamirNIZK_zk_queryBounded
    (fun n => sigmaProtocol (params n) (D n) (ι n))
    (fun n => Rel (params n) (D n))
    (fun n => simulate (params n) (D n) (ι n))
    valid (fun n => (q n : ℝ≥0)⁻¹) hvalid
    (fun n => sigmaProtocol_specialHVZK (params n) (D n) (ι n) (hcard n) (hh₀ n))
    (fun n => sigmaProtocol_unpredictableCommitments (params n) (D n) (ι n) (hh₀ n))
    hq

end FiatShamirNIZKBounds

end Cslib.Crypto.BBSPlusSig.SelectiveDisclosure
