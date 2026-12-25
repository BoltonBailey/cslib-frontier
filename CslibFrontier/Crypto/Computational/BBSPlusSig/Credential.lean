/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BBSPlusSig.Security
public import CslibFrontier.Crypto.Computational.BBSPlusSig.SelectiveDisclosure.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Extension
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Computational.DiscreteLog.WordArithmetic
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# BBS+ Selective-Disclosure Static-HV Unlinkability and Two-Transcript Unforgeability Games

This module bridges the interactive selective-disclosure Sigma protocol in
`CslibFrontier.Crypto.Computational.BBSPlusSig.SelectiveDisclosure` with the word-level vector
BBS+ signature algorithms and adaptive EUF-CMA security in
`CslibFrontier.Crypto.Computational.BBSPlusSig.Word` and
`CslibFrontier.Crypto.Computational.BBSPlusSig.Security` (after Boneh–Boyen–Shacham, CRYPTO 2004,
and Au–Susilo–Mu, SCN 2006, cited in plain prose without proceedings locators). These credential
games, reductions, and separation witnesses are library-level/original results.

## Overview

1. **Honest-verifier, static/non-adaptive multi-presentation anonymous-credential unlinkability**
   (`bbsCredPresentComp`, `bbsCredStaticHVMultiUnlinkGame`, `bbsCredStaticHVMultiSimGame`,
   `bbsCredStaticHVMultiUnlinkability`):
   * For any number of presentations `k`, per-presentation disclosed attribute subsets
     `D : Fin k → Finset (Fin r)`, and fixed statements `stmt : ∀ j : Fin k, Statement G₂ q (D j)`,
     `bbsCredStaticHVMultiUnlinkGame` generates `k` independent fresh honest-verifier (uniform
     challenge `c ← C`), static/non-adaptive selective-disclosure presentations from a witness
     sequence `ws : Fin k → Witness G₁ q r` via `bbsSDSampleCommit`.
   * When `q` is prime, `Fintype.card G₁ = q`, and `params.h₀ ≠ 0`,
     `bbsCredStaticHVMultiUnlinkGame` coincides identically with the witness-free simulator game
     `bbsCredStaticHVMultiSimGame` (`bbsCredStaticHVMultiUnlinkGame_eq_sim`), yielding exact
     `0`-advantage honest-verifier, static/non-adaptive multi-presentation unlinkability
     (`bbsCredStaticHVMultiUnlinkability`) between any two valid credential sequences `ws₀, ws₁`
     (in particular, `k` presentations of one credential `fun _ => w₀` versus `k` distinct
     credentials) for any resource predicate `Within`.
   * **Checked linkability separation (`adv = 1`)**: when presentations share a single blinding
     scalar `r₂` sampled from any distribution `r₂Dist : PMF (ZMod q)` (covering both unblinded
     `r₂Dist = PMF.pure 0` and reused uniform blinding `r₂Dist = PMF.uniformOfFintype (ZMod q)`),
     the target-free equality distinguisher `bbsCredLinkDistinguisher` achieves exact
     distinguishing advantage `1` (`advantage_bbsCredLinkDistinguisher_sharedBlinding_eq_one`)
     between same-`sig.A` and distinct-`sig.A` credential sequences and refutes
     `Game.IndistinguishableWithin` below `1` (`not_bbsCredStaticHVSharedBlinding_unlinkable`).

2. **Adaptive word-level two-transcript (special-soundness) selective-disclosure credential
   unforgeability and reduction to `QSDHHard`** (`CredCommitmentWord`, `CredResponseWord`,
   `CredTwoTranscriptForgeryWord`, `bbsCredVerifyTranscript`, `bbsCredTwoTranscriptUnforgeFixed`,
   `bbsCredTwoTranscriptUnforgeGame`, `bbsCredExtractWord`, `bbsCredForgerToVectorForger`):
   * In `bbsCredTwoTranscriptUnforgeFixed` / `bbsCredTwoTranscriptUnforgeGame`, an adaptive
     `CredTwoTranscriptForger` receives `(d, pkWord)` over a `BiDecodablePairingGroupFamily`,
     queries the canonical `r`-attribute issuance oracle (`bbsVectorSign`), and outputs a disclosed
     subset mask, disclosed values, and a special-soundness pair of accepting selective-disclosure
     transcripts `(comm, c₁, z₁)` and `(comm, c₂, z₂)` with `c₁ ≠ c₂` such that no queried
     attribute vector agrees with the disclosed values on the disclosed subset (`bbsCredFresh`).
   * `bbsCredVerifyTranscript` checks canonical word structure (`bbsCredTranscriptWellFormed`,
     including `P.isElem₁ (d, xWord)` and `xWord != P.G₁.encode d 0`) and the `GT` pairing
     verification equation (`bbsCredPairingCheck`), agreeing with non-identity `pk ≠ 0` together
     with `SelectiveDisclosure.sigmaProtocol.Accepts` on canonical encodings
     (`bbsCredVerifyTranscript_encode_iff`) without requiring a `GT` decoder.
   * `bbsCredExtractWord` implements the word-level counterpart of `SelectiveDisclosure.extract`
     in polynomial time (`computableInPolyTime_bbsCredExtractWord`), and
     `bbsCredForgerToVectorForger` lifts it to an explicit uniform strict oracle-PPT vector-BBS+
     forger (`isOraclePPT_bbsCredForgerToVectorForger`) via
     `ComputableInPolyTime.exists_bits_extension`.
   * Exact concrete reduction bounds (`bbsCredTwoTranscriptUnforgeFixed_mass_le`,
     `bbsCredTwoTranscriptUnforge_mass_le`) and asymptotic fixed-arity two-transcript
     unforgeability under the library-novel assumption `BonehBoyenSig.QSDHHard`
     (`bbsCredTwoTranscriptUnforge_of_qsdhHard`).
   * **Checked forgery separation (`adv = 1`)**: dropping only `bbsCredPairingCheck`
     (`bbsCredTwoTranscriptUnforgeNoPairingGame`) admits a `0`-query uniform strict oracle-PPT
     forger `bbsCredNoPairingForger` winning with exact probability `1`
     (`succProbability_bbsCredTwoTranscriptUnforgeNoPairingGame_eq_one`), confirming the game is
     non-vacuous and genuinely enforced by the pairing equation.

## Scope

* Multi-presentation unlinkability (`bbsCredStaticHVMultiUnlinkability`) is honest-verifier
  (uniform challenge `c ← C`), static/non-adaptive, and information-theoretic over fixed
  `ZMod q`-modules using the exact-uniform `PMF` simulator `bbsSDSimComp`, matching
  `CslibFrontier.Crypto.Computational.BBSPlusSig.SelectiveDisclosure.Concrete`.
* Adaptive credential unforgeability (`bbsCredTwoTranscriptUnforge_of_qsdhHard`) holds for each
  fixed attribute arity `r : ℕ` against **two-transcript (special-soundness)** credential forgers
  that output two distinct-challenge transcripts on the same commitment (rather than
  single-transcript interactive or Fiat–Shamir forgers requiring rewinding/forking), under the
  library-novel assumption `BonehBoyenSig.QSDHHard`, inheriting the fixed-arity scope of
  `bbsVectorEufCma_of_qsdhHard`.

## Main definitions

* `Cslib.Crypto.BBSPlusSig.bbsCredPresentComp`,
  `Cslib.Crypto.BBSPlusSig.bbsCredFixedBlindingPresentComp`: single-presentation samplers with
  fresh and fixed additive blinding.
* `Cslib.Crypto.BBSPlusSig.bbsCredStaticHVMultiUnlinkGame`,
  `Cslib.Crypto.BBSPlusSig.bbsCredStaticHVMultiSimGame`,
  `Cslib.Crypto.BBSPlusSig.bbsCredStaticHVSharedBlindingMultiGame`,
  `Cslib.Crypto.BBSPlusSig.bbsCredLinkDistinguisher`: static honest-verifier `k`-presentation
  unlinkability games and linkability attack distinguisher.
* `Cslib.Crypto.BBSPlusSig.CredCommitmentWord`, `Cslib.Crypto.BBSPlusSig.CredResponseWord`,
  `Cslib.Crypto.BBSPlusSig.CredTwoTranscriptForgeryWord`,
  `Cslib.Crypto.BBSPlusSig.CredTranscriptInput`, `Cslib.Crypto.BBSPlusSig.CredDescPK`,
  `Cslib.Crypto.BBSPlusSig.CredExtractInput`, `Cslib.Crypto.BBSPlusSig.CredTwoTranscriptForger`:
  word-level selective-disclosure transcript structures, encodings, and adaptive two-transcript
  credential forgers.
* `Cslib.Crypto.BBSPlusSig.bbsCredTranscriptWellFormed`,
  `Cslib.Crypto.BBSPlusSig.bbsCredPairingCheck`,
  `Cslib.Crypto.BBSPlusSig.bbsCredVerifyTranscript`, `Cslib.Crypto.BBSPlusSig.bbsCredFresh`,
  `Cslib.Crypto.BBSPlusSig.bbsCredTwoTranscriptUnforgeFixed`,
  `Cslib.Crypto.BBSPlusSig.bbsCredTwoTranscriptUnforgeGame`: word-level verification, freshness,
  and adaptive two-transcript credential unforgeability games.
* `Cslib.Crypto.BBSPlusSig.bbsCredExtractWord`,
  `Cslib.Crypto.BBSPlusSig.bbsCredForgerToVectorForger`: word-level extractor and uniform
  oracle-PPT reduction to vector BBS+ EUF-CMA.
* `Cslib.Crypto.BBSPlusSig.bbsCredTwoTranscriptUnforgeNoPairingGame`,
  `Cslib.Crypto.BBSPlusSig.bbsCredNoPairingForger`: pairing-dropped two-transcript game and
  `adv = 1` forger.

## Main results

* `Cslib.Crypto.BBSPlusSig.bbsCredStaticHVMultiUnlinkGame_eq_sim`,
  `Cslib.Crypto.BBSPlusSig.bbsCredStaticHVMultiUnlinkability`: exact `0`-advantage honest-verifier,
  static/non-adaptive multi-presentation anonymous-credential unlinkability across arbitrary `k`,
  `D`, and `Within`.
* `Cslib.Crypto.BBSPlusSig.advantage_bbsCredLinkDistinguisher_sharedBlinding_eq_one`,
  `Cslib.Crypto.BBSPlusSig.not_bbsCredStaticHVSharedBlinding_unlinkable`: exact advantage-`1`
  linkability attack under unblinded or reused blinding.
* `Cslib.Crypto.BBSPlusSig.bbsCredPairingCheck_encode_iff`,
  `Cslib.Crypto.BBSPlusSig.bbsCredVerifyTranscript_encode_iff`,
  `Cslib.Crypto.BBSPlusSig.bbsCredExtractWord_encode`: word-level pairing-check, transcript
  verification, and extraction agreement with `SelectiveDisclosure.sigmaProtocol` and
  `SelectiveDisclosure.extract`.
* `Cslib.Crypto.BBSPlusSig.computableInPolyTime_bbsCredVerifyTranscript`,
  `Cslib.Crypto.BBSPlusSig.computableInPolyTime_bbsCredExtractWord`,
  `Cslib.Crypto.BBSPlusSig.isOraclePPT_bbsCredForgerToVectorForger`: polynomial-time and strict
  oracle-PPT certificates.
* `Cslib.Crypto.BBSPlusSig.bbsCredTwoTranscriptUnforgeFixed_mass_le`,
  `Cslib.Crypto.BBSPlusSig.bbsCredTwoTranscriptUnforge_mass_le`,
  `Cslib.Crypto.BBSPlusSig.bbsCredTwoTranscriptUnforge_of_qsdhHard`: concrete reduction bounds and
  asymptotic two-transcript unforgeability under `BonehBoyenSig.QSDHHard`.
* `Cslib.Crypto.BBSPlusSig.isOraclePPT_bbsCredNoPairingForger`,
  `Cslib.Crypto.BBSPlusSig.succProbability_bbsCredTwoTranscriptUnforgeNoPairingGame_eq_one`,
  `Cslib.Crypto.BBSPlusSig.not_bbsCredTwoTranscriptUnforgeNoPairing_negligible`: exact
  probability-`1` forgery witness and asymptotic refutation when the pairing equation is dropped.
-/

public section

namespace Cslib.Crypto.BBSPlusSig

open Cslib.Crypto.BBSPlusSig.SelectiveDisclosure Cslib.Crypto.Protocols
  Cslib.Crypto.Protocols.SigmaProtocol Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Multi-presentation anonymous-credential unlinkability -/

section MultiUnlinkability

variable {G₁ G₂ GT C : Type} {q r : ℕ}
  [AddCommGroup G₁] [Module (ZMod q) G₁]
  [AddCommGroup G₂] [Module (ZMod q) G₂]
  [AddCommGroup GT] [Module (ZMod q) GT]

/-- Single fresh selective-disclosure presentation sampler using `bbsSDSampleCommit` and a
uniform challenge `c ← C`. -/
@[expose] noncomputable def bbsCredPresentComp [NeZero q] [Fintype C] [Nonempty C]
    [DecidableEq GT] (params : Params G₁ G₂ GT q r) (D : Finset (Fin r)) (ι : C ↪ ZMod q)
    (w : Witness G₁ q r) (stmt : Statement G₂ q D) :
    ProbComp ((sigmaProtocol params D ι).interactiveSpec.Transcript) := do
  let cs ← bbsSDSampleCommit params D w stmt
  let c ← ProbComp.uniform C
  return (sigmaProtocol params D ι).interactiveTranscript cs.1 c
    ((sigmaProtocol params D ι).respond w stmt cs.2 c)

/-- Single selective-disclosure presentation sampler using a caller-supplied additive blinding
scalar `r₂` (covering both unblinded `r₂ = 0` and reused blinding across presentations). -/
@[expose] noncomputable def bbsCredFixedBlindingPresentComp [NeZero q] [Fintype C] [Nonempty C]
    [DecidableEq GT] (params : Params G₁ G₂ GT q r) (D : Finset (Fin r)) (ι : C ↪ ZMod q)
    (w : Witness G₁ q r) (stmt : Statement G₂ q D) (r₂ : ZMod q) :
    ProbComp ((sigmaProtocol params D ι).interactiveSpec.Transcript) := do
  let ρ ← ProbComp.uniform (Response q D)
  let c ← ProbComp.uniform C
  let blindedA := w.sig.A + r₂ • params.h₀
  let comm : Commitment G₁ GT := ⟨blindedA, linearMap params stmt.pk D blindedA ρ⟩
  return (sigmaProtocol params D ι).interactiveTranscript comm c
    ((sigmaProtocol params D ι).respond w stmt (r₂, ρ) c)

/-- The static, honest-verifier `k`-presentation anonymous-credential unlinkability game: draws `k`
independent fresh honest-verifier (uniform challenge `c ← C`) selective-disclosure presentations for
fixed witness sequence `ws`, per-presentation disclosed subsets `D`, and statements `stmt`, then
feeds the tuple of `k` transcripts to `dist`. -/
@[expose] noncomputable def bbsCredStaticHVMultiUnlinkGame [NeZero q] [Fintype C] [Nonempty C]
    [DecidableEq GT] (params : Params G₁ G₂ GT q r) {k : ℕ} (D : Fin k → Finset (Fin r))
    (ι : C ↪ ZMod q) (stmt : ∀ j : Fin k, Statement G₂ q (D j)) (ws : Fin k → Witness G₁ q r)
    (dist : ((j : Fin k) → (sigmaProtocol params (D j) ι).interactiveSpec.Transcript) →
      ProbComp Bool)
    (_n : ℕ) : Game :=
  (PMF.piFin fun j =>
    ProbComp.eval (bbsCredPresentComp params (D j) ι (ws j) (stmt j))).bind
    fun τs => ProbComp.eval (dist τs)

/-- The witness-free simulated static honest-verifier `k`-presentation game: samples `k`
independent transcripts via `bbsSDSimComp` without using any credential witness or issuer secret
key. -/
@[expose] noncomputable def bbsCredStaticHVMultiSimGame [NeZero q] [Fintype C] [Nonempty C]
    [Fintype G₁] [DecidableEq GT] (params : Params G₁ G₂ GT q r) {k : ℕ}
    (D : Fin k → Finset (Fin r)) (ι : C ↪ ZMod q) (stmt : ∀ j : Fin k, Statement G₂ q (D j))
    (dist : ((j : Fin k) → (sigmaProtocol params (D j) ι).interactiveSpec.Transcript) →
      ProbComp Bool)
    (_n : ℕ) : Game :=
  (PMF.piFin fun j =>
    ProbComp.eval ((sigmaProtocol params (D j) ι).interactiveSim
      (bbsSDSimComp params (D j) ι) (stmt j))).bind
    fun τs => ProbComp.eval (dist τs)

/-- The shared-blinding static honest-verifier `k`-presentation variant: samples a single blinding
scalar `r₂ ← r₂Dist` and reuses it across all `k` presentations (setting `r₂Dist = PMF.pure 0`
gives unblinded presentations; `r₂Dist = PMF.uniformOfFintype (ZMod q)` gives reused uniform
blinding). -/
@[expose] noncomputable def bbsCredStaticHVSharedBlindingMultiGame [NeZero q] [Fintype C]
    [Nonempty C] [DecidableEq GT] (params : Params G₁ G₂ GT q r) {k : ℕ}
    (D : Fin k → Finset (Fin r)) (ι : C ↪ ZMod q) (stmt : ∀ j : Fin k, Statement G₂ q (D j))
    (ws : Fin k → Witness G₁ q r) (r₂Dist : PMF (ZMod q))
    (dist : ((j : Fin k) → (sigmaProtocol params (D j) ι).interactiveSpec.Transcript) →
      ProbComp Bool)
    (_n : ℕ) : Game :=
  r₂Dist.bind fun r₂ =>
    (PMF.piFin fun j =>
      ProbComp.eval (bbsCredFixedBlindingPresentComp params (D j) ι (ws j) (stmt j) r₂)).bind
      fun τs => ProbComp.eval (dist τs)

/-- Target-free linkability distinguisher comparing `blindedA` between presentation slots `i` and
`j`. -/
@[expose] noncomputable def bbsCredLinkDistinguisher [NeZero q] [DecidableEq G₁] [DecidableEq GT]
    (params : Params G₁ G₂ GT q r) {k : ℕ} (D : Fin k → Finset (Fin r)) (ι : C ↪ ZMod q)
    (i j : Fin k)
    (τs : (l : Fin k) → (sigmaProtocol params (D l) ι).interactiveSpec.Transcript) :
    ProbComp Bool :=
  pure (decide (((sigmaProtocol params (D i) ι).commitOfTranscript (τs i)).blindedA =
    ((sigmaProtocol params (D j) ι).commitOfTranscript (τs j)).blindedA))

/-- `bbsCredPresentComp` realizes the exact interactive conversation distribution of
`sigmaProtocol`. -/
theorem eval_bbsCredPresentComp_eq_conversation [NeZero q] [Fintype C] [Nonempty C]
    [DecidableEq GT] (params : Params G₁ G₂ GT q r) (D : Finset (Fin r)) (ι : C ↪ ZMod q)
    (w : Witness G₁ q r) (stmt : Statement G₂ q D) :
    ProbComp.eval (bbsCredPresentComp params D ι w stmt) =
      ((sigmaProtocol params D ι).conversation w stmt).map
        (sigmaProtocol params D ι).transcriptOfConversation := by
  simp only [bbsCredPresentComp, bbsSDSampleCommit, SigmaProtocol.conversation, sigmaProtocol,
    ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map, PMF.bind_bind, PMF.pure_bind,
    Function.comp_def, SigmaProtocol.transcriptOfConversation, SigmaProtocol.interactiveTranscript]

private theorem eval_bbsCredPresentComp_eq_interactiveSim [Fact q.Prime] [Fintype C] [Nonempty C]
    [Fintype G₁] [DecidableEq GT] (params : Params G₁ G₂ GT q r) (D : Finset (Fin r))
    (ι : C ↪ ZMod q) (hcard : Fintype.card G₁ = q) (hh₀ : params.h₀ ≠ 0)
    {w : Witness G₁ q r} {stmt : Statement G₂ q D} (hrel : Rel params D w stmt) :
    ProbComp.eval (bbsCredPresentComp params D ι w stmt) =
      ProbComp.eval ((sigmaProtocol params D ι).interactiveSim
        (bbsSDSimComp params D ι) stmt) := by
  have hconv := (sigmaProtocol_specialHVZK params D ι hcard hh₀).conversation_eq hrel
  rw [eval_bbsCredPresentComp_eq_conversation, hconv,
    (sigmaProtocol params D ι).eval_interactiveSim]
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map,
    PMF.bind_bind, PMF.pure_bind, eval_bbsSDSimComp, SigmaProtocol.transcriptOfConversation,
    SigmaProtocol.interactiveTranscript, Function.comp_def]

/-- Exact static honest-verifier multi-presentation simulation equivalence: for any `k`, any
per-presentation disclosed subsets `D`, and any valid credential sequence `ws`,
`bbsCredStaticHVMultiUnlinkGame` is identically equal to the witness-free simulated game
`bbsCredStaticHVMultiSimGame`. -/
theorem bbsCredStaticHVMultiUnlinkGame_eq_sim [Fact q.Prime] [Fintype C] [Nonempty C] [Fintype G₁]
    [DecidableEq GT] (params : Params G₁ G₂ GT q r) {k : ℕ} (D : Fin k → Finset (Fin r))
    (ι : C ↪ ZMod q) (hcard : Fintype.card G₁ = q) (hh₀ : params.h₀ ≠ 0)
    (stmt : ∀ j : Fin k, Statement G₂ q (D j)) (ws : Fin k → Witness G₁ q r)
    (hws : ∀ j : Fin k, Rel params (D j) (ws j) (stmt j))
    (dist : ((j : Fin k) → (sigmaProtocol params (D j) ι).interactiveSpec.Transcript) →
      ProbComp Bool)
    (n : ℕ) :
    bbsCredStaticHVMultiUnlinkGame params D ι stmt ws dist n =
      bbsCredStaticHVMultiSimGame params D ι stmt dist n := by
  unfold bbsCredStaticHVMultiUnlinkGame bbsCredStaticHVMultiSimGame
  congr 1
  refine congrArg PMF.piFin (funext fun j => ?_)
  exact eval_bbsCredPresentComp_eq_interactiveSim params (D j) ι hcard hh₀ (hws j)

/-- **Exact `0`-advantage honest-verifier, static/non-adaptive multi-presentation
anonymous-credential unlinkability**: for any number of presentations `k`, fixed per-presentation
disclosed subsets `D` and statements `stmt`, uniform independent challenges `c ← C`, and arbitrary
resource predicate `Within`, any two valid credential sequences `ws₀, ws₁` agreeing with `stmt` (in
particular, `k` presentations of one credential `fun _ => w₀` versus `k` distinct credentials) are
perfectly indistinguishable when `q` is prime, `Fintype.card G₁ = q`, and `params.h₀ ≠ 0`. -/
theorem bbsCredStaticHVMultiUnlinkability [Fact q.Prime] [Fintype C] [Nonempty C] [Fintype G₁]
    [DecidableEq GT] (params : Params G₁ G₂ GT q r) {k : ℕ} (D : Fin k → Finset (Fin r))
    (ι : C ↪ ZMod q) (hcard : Fintype.card G₁ = q) (hh₀ : params.h₀ ≠ 0)
    (stmt : ∀ j : Fin k, Statement G₂ q (D j)) (ws₀ ws₁ : Fin k → Witness G₁ q r)
    (hws₀ : ∀ j : Fin k, Rel params (D j) (ws₀ j) (stmt j))
    (hws₁ : ∀ j : Fin k, Rel params (D j) (ws₁ j) (stmt j))
    {Resource : Type*}
    (Within : ℕ → Resource →
      (((j : Fin k) → (sigmaProtocol params (D j) ι).interactiveSpec.Transcript) →
        ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (bbsCredStaticHVMultiUnlinkGame params D ι stmt ws₀)
      (bbsCredStaticHVMultiUnlinkGame params D ι stmt ws₁)
      Within (fun _ _ => 0) := by
  intro n _ dist _
  rw [bbsCredStaticHVMultiUnlinkGame_eq_sim params D ι hcard hh₀ stmt ws₀ hws₀ dist n,
    bbsCredStaticHVMultiUnlinkGame_eq_sim params D ι hcard hh₀ stmt ws₁ hws₁ dist n,
    Game.advantage_self]

private theorem blindedA_of_mem_support_fixedBlinding [NeZero q] [Fintype C] [Nonempty C]
    [DecidableEq GT] (params : Params G₁ G₂ GT q r) (D : Finset (Fin r)) (ι : C ↪ ZMod q)
    (w : Witness G₁ q r) (stmt : Statement G₂ q D) (r₂ : ZMod q)
    {τ : (sigmaProtocol params D ι).interactiveSpec.Transcript}
    (hτ : τ ∈ (ProbComp.eval (bbsCredFixedBlindingPresentComp params D ι w stmt r₂)).support) :
    ((sigmaProtocol params D ι).commitOfTranscript τ).blindedA = w.sig.A + r₂ • params.h₀ := by
  supp_cases hτ [bbsCredFixedBlindingPresentComp] with ⟨ρ, -, c, -, rfl⟩
  simp [commitOfTranscript_interactiveTranscript]

private theorem bbsCredStaticHVSharedBlindingMultiGame_linkDist_eq [NeZero q] [Fintype C]
    [Nonempty C] [DecidableEq G₁] [DecidableEq GT] (params : Params G₁ G₂ GT q r) {k : ℕ}
    (D : Fin k → Finset (Fin r)) (ι : C ↪ ZMod q) (stmt : ∀ j : Fin k, Statement G₂ q (D j))
    (ws : Fin k → Witness G₁ q r) (r₂Dist : PMF (ZMod q)) (i j : Fin k) (n : ℕ) :
    bbsCredStaticHVSharedBlindingMultiGame params D ι stmt ws r₂Dist
        (bbsCredLinkDistinguisher params D ι i j) n =
      PMF.pure (decide ((ws i).sig.A = (ws j).sig.A)) := by
  unfold bbsCredStaticHVSharedBlindingMultiGame
  refine PMF.bind_eq_pure_of_forall_mem_support fun r₂ _ => ?_
  let fam : ∀ l : Fin k, PMF ((sigmaProtocol params (D l) ι).interactiveSpec.Transcript) :=
    fun l => ProbComp.eval (bbsCredFixedBlindingPresentComp params (D l) ι (ws l) (stmt l) r₂)
  refine PMF.bind_eq_pure_of_forall_mem_support fun τs hτs => ?_
  have hi : τs i ∈ (fam i).support := by
    rw [← PMF.piFin_map_eval fam i]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨τs, hτs, rfl⟩
  have hj : τs j ∈ (fam j).support := by
    rw [← PMF.piFin_map_eval fam j]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨τs, hτs, rfl⟩
  have hAi := blindedA_of_mem_support_fixedBlinding params (D i) ι (ws i) (stmt i) r₂ hi
  have hAj := blindedA_of_mem_support_fixedBlinding params (D j) ι (ws j) (stmt j) r₂ hj
  have heqIff : (ws i).sig.A + r₂ • params.h₀ = (ws j).sig.A + r₂ • params.h₀ ↔
      (ws i).sig.A = (ws j).sig.A := add_left_inj (r₂ • params.h₀)
  simp only [bbsCredLinkDistinguisher, ProbComp.eval_pure, hAi, hAj, heqIff]

/-- **Checked linkability attack (`adv = 1`)**: under any shared blinding law `r₂Dist` (both
unblinded `PMF.pure 0` and reused uniform blinding `PMF.uniformOfFintype (ZMod q)`),
`bbsCredLinkDistinguisher` achieves exact distinguishing advantage `1` separating a credential
sequence with equal `sig.A` at slots `(i, j)` from one with distinct `sig.A` at `(i, j)`. -/
theorem advantage_bbsCredLinkDistinguisher_sharedBlinding_eq_one [NeZero q] [Fintype C]
    [Nonempty C] [DecidableEq G₁] [DecidableEq GT] (params : Params G₁ G₂ GT q r) {k : ℕ}
    (D : Fin k → Finset (Fin r)) (ι : C ↪ ZMod q) (stmt : ∀ j : Fin k, Statement G₂ q (D j))
    (ws₀ ws₁ : Fin k → Witness G₁ q r) (r₂Dist : PMF (ZMod q)) (i j : Fin k)
    (heq : (ws₀ i).sig.A = (ws₀ j).sig.A) (hne : (ws₁ i).sig.A ≠ (ws₁ j).sig.A) (n : ℕ) :
    Game.advantage
        (bbsCredStaticHVSharedBlindingMultiGame params D ι stmt ws₀ r₂Dist
          (bbsCredLinkDistinguisher params D ι i j) n)
        (bbsCredStaticHVSharedBlindingMultiGame params D ι stmt ws₁ r₂Dist
          (bbsCredLinkDistinguisher params D ι i j) n) = 1 := by
  rw [bbsCredStaticHVSharedBlindingMultiGame_linkDist_eq params D ι stmt ws₀ r₂Dist i j n,
    bbsCredStaticHVSharedBlindingMultiGame_linkDist_eq params D ι stmt ws₁ r₂Dist i j n,
    decide_eq_true heq, decide_eq_false hne]
  simp [Game.advantage_pure_false, Game.succProbability]

/-- Shared-blinding / unblinded static honest-verifier unlinkability refutation: whenever `Within`
admits `bbsCredLinkDistinguisher params D ι i j` at `(n₀, res₀)` and `ε n₀ res₀ < 1`,
`bbsCredStaticHVSharedBlindingMultiGame` fails `Game.IndistinguishableWithin`. -/
theorem not_bbsCredStaticHVSharedBlinding_unlinkable [NeZero q] [Fintype C] [Nonempty C]
    [DecidableEq G₁] [DecidableEq GT] (params : Params G₁ G₂ GT q r) {k : ℕ}
    (D : Fin k → Finset (Fin r)) (ι : C ↪ ZMod q) (stmt : ∀ j : Fin k, Statement G₂ q (D j))
    (ws₀ ws₁ : Fin k → Witness G₁ q r) (r₂Dist : PMF (ZMod q)) (i j : Fin k)
    (heq : (ws₀ i).sig.A = (ws₀ j).sig.A) (hne : (ws₁ i).sig.A ≠ (ws₁ j).sig.A)
    {Resource : Type*}
    {Within : ℕ → Resource →
      (((l : Fin k) → (sigmaProtocol params (D l) ι).interactiveSpec.Transcript) →
        ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n₀ : ℕ} {res₀ : Resource}
    (hw : Within n₀ res₀ (bbsCredLinkDistinguisher params D ι i j)) (hlt : ε n₀ res₀ < 1) :
    ¬ Game.IndistinguishableWithin
      (bbsCredStaticHVSharedBlindingMultiGame params D ι stmt ws₀ r₂Dist)
      (bbsCredStaticHVSharedBlindingMultiGame params D ι stmt ws₁ r₂Dist)
      Within ε :=
  Game.IndistinguishableWithin.not_of_lt n₀ res₀ (bbsCredLinkDistinguisher params D ι i j) hw <| by
    rw [advantage_bbsCredLinkDistinguisher_sharedBlinding_eq_one params D ι stmt ws₀ ws₁ r₂Dist
      i j heq hne n₀]
    exact hlt

end MultiUnlinkability

/-! ### Word-level selective-disclosure credential structures and mask API -/

/-- Word-level first-move commitment `(blindedAWord, commWord)` of a BBS+ selective-disclosure
presentation. -/
structure CredCommitmentWord where
  /-- Encoded additively blinded signature element `A' = A + r₂ • h₀` in `P.G₀`. -/
  blindedAWord : List Bool
  /-- Encoded `GT` first-move linear commitment `t = linearMap blindedA ρ`. -/
  commWord : List Bool
  deriving DecidableEq

/-- Bit-string encoding of `CredCommitmentWord`: `blindedAWord` is framed via `encProd`, followed
unframed by `commWord`. -/
enc_structure encCredCommitmentWord : CredCommitmentWord where
  blindedAWord : encBits, commWord : encBits

/-- Word-level selective-disclosure response `(eNat, r₂Nat, s'Nat, hiddenNats)` with canonical
`< q` scalars and length-`r` hidden-attribute vector zeroed on disclosed positions. -/
structure CredResponseWord where
  /-- Response scalar for the signature nonce `e`. -/
  eNat : ℕ
  /-- Response scalar for the additive blinding scalar `r₂`. -/
  r₂Nat : ℕ
  /-- Response scalar for the shifted blinding scalar `s' = s + r₂ * e`. -/
  s'Nat : ℕ
  /-- Length-`r` hidden-attribute response vector (canonical `< q`, `0` on disclosed indices). -/
  hiddenNats : List ℕ
  deriving DecidableEq

/-- Bit-string encoding of `CredResponseWord`: `eNat`, `r₂Nat`, and `s'Nat` are framed via
`encProd`, followed unframed by `hiddenNats` (`encList encNat`). -/
enc_structure encCredResponseWord : CredResponseWord where
  eNat : encNat, r₂Nat : encNat, s'Nat : encNat, hiddenNats : (encList encNat)

/-- Word-level two-transcript (special-soundness) selective-disclosure credential forgery: a
disclosed-subset mask, disclosed attribute values, common commitment, and two distinct-challenge
transcripts. -/
@[ext] structure CredTwoTranscriptForgeryWord where
  /-- Length-`r` Boolean mask indicating the disclosed attribute subset `D`. -/
  mask : List Bool
  /-- Length-`r` disclosed attribute vector (canonical `< q`, `0` on undisclosed indices). -/
  disclosedNats : List ℕ
  /-- Common first-move selective-disclosure commitment `(blindedAWord, commWord)`. -/
  comm : CredCommitmentWord
  /-- First challenge scalar `c₁` (canonical `< q`). -/
  c₁Nat : ℕ
  /-- First accepting response `z₁`. -/
  z₁ : CredResponseWord
  /-- Second challenge scalar `c₂` (canonical `< q`, distinct from `c₁Nat`). -/
  c₂Nat : ℕ
  /-- Second accepting response `z₂`. -/
  z₂ : CredResponseWord
  deriving DecidableEq

/-- Bit-string encoding of `CredTwoTranscriptForgeryWord`: each field except `z₂` is framed via
`encProd`. -/
enc_structure encCredTwoTranscriptForgeryWord : CredTwoTranscriptForgeryWord where
  mask : encBits, disclosedNats : (encList encNat), comm : encCredCommitmentWord,
  c₁Nat : encNat, z₁ : encCredResponseWord, c₂Nat : encNat, z₂ : encCredResponseWord

/-- Adaptive word-level two-transcript (special-soundness) selective-disclosure credential forger
receiving `(d, pkWord)`, querying the credential-issuance oracle on chosen canonical `r`-attribute
vectors, and outputting two distinct-challenge transcripts on a common commitment. -/
abbrev CredTwoTranscriptForger :=
  ℕ → List Bool → FunctionOracleComp Unit CredTwoTranscriptForgeryWord

/-- Convert a Boolean mask of length `r` into the disclosed attribute subset `D : Finset (Fin r)`.
-/
@[expose] def maskToFinset (r : ℕ) (mask : List Bool) : Finset (Fin r) :=
  Finset.univ.filter fun i : Fin r => mask[i.val]?.getD false = true

/-- Encode a disclosed attribute subset `D : Finset (Fin r)` as a length-`r` Boolean mask. -/
@[expose] def finsetToMask {r : ℕ} (D : Finset (Fin r)) : List Bool :=
  List.ofFn fun i : Fin r => decide (i ∈ D)

/-- Membership in `maskToFinset r mask` is equivalent to `mask[i.val]?.getD false = true`. -/
@[simp, scoped grind =]
theorem mem_maskToFinset_iff {r : ℕ} {mask : List Bool} {i : Fin r} :
    i ∈ maskToFinset r mask ↔ mask[i.val]?.getD false = true := by
  simp [maskToFinset]

/-- The mask encoding of `D : Finset (Fin r)` has length `r`. -/
@[simp, scoped grind =]
theorem length_finsetToMask {r : ℕ} (D : Finset (Fin r)) : (finsetToMask D).length = r := by
  simp [finsetToMask]

/-- Index lookup in `finsetToMask D` for `i < r`. -/
@[scoped grind =]
theorem getD_finsetToMask {r : ℕ} (D : Finset (Fin r)) {i : ℕ} (hi : i < r) :
    (finsetToMask D).getD i false = decide (⟨i, hi⟩ ∈ D) := by
  simp [finsetToMask, List.getD_eq_getElem?_getD, hi]

/-- Round-trip: `maskToFinset` recovers `D` from `finsetToMask D`. -/
@[simp, scoped grind =]
theorem maskToFinset_finsetToMask {r : ℕ} (D : Finset (Fin r)) :
    maskToFinset r (finsetToMask D) = D := by
  ext i
  simp [finsetToMask]

/-- Round-trip: `finsetToMask` recovers any length-`r` mask from `maskToFinset r mask`. -/
theorem finsetToMask_maskToFinset {r : ℕ} {mask : List Bool} (hlen : mask.length = r) :
    finsetToMask (maskToFinset r mask) = mask := by
  apply List.ext_getElem (by simp [hlen])
  intro i hi1 hi2
  simp [finsetToMask, hi2]

/-- Canonically encode disclosed attributes `disclosed : ↥D → ZMod q` as a length-`r` list of
`< q` naturals, zeroed outside `D`. -/
@[expose] def encodeDisclosedNats {q r : ℕ} (D : Finset (Fin r))
    (disclosed : ↥D → ZMod q) : List ℕ :=
  List.ofFn fun i : Fin r => if h : i ∈ D then (disclosed ⟨i, h⟩).val else 0

/-- Canonically encode a selective-disclosure response `z : Response q D` as a `CredResponseWord`
with hidden entries zeroed on `D`. -/
@[expose] def encodeCredResponse {q r : ℕ} (D : Finset (Fin r))
    (z : Response q D) : CredResponseWord :=
  ⟨z.e.val, z.r₂.val, z.s'.val,
   List.ofFn fun i : Fin r => if h : i ∈ D then 0 else (z.hidden ⟨i, Finset.mem_compl.mpr h⟩).val⟩

/-- Canonically encode a selective-disclosure commitment `comm : Commitment G₀ GT`. -/
@[expose] def encodeCredCommitment (P : PairingGroupFamily) (d : P.G₀.Desc)
    (comm : Commitment (P.G₀.Carrier d) (P.GT.Carrier d)) : CredCommitmentWord :=
  ⟨P.G₀.encode d comm.blindedA, P.GT.encode d comm.comm⟩

/-- `encodeDisclosedNats D disclosed` has length `r`. -/
@[simp, scoped grind =]
theorem length_encodeDisclosedNats {q r : ℕ} (D : Finset (Fin r)) (disclosed : ↥D → ZMod q) :
    (encodeDisclosedNats D disclosed).length = r := by
  simp [encodeDisclosedNats]

/-- `(encodeCredResponse D z).hiddenNats` has length `r`. -/
@[simp, scoped grind =]
theorem length_encodeCredResponse_hiddenNats {q r : ℕ} (D : Finset (Fin r)) (z : Response q D) :
    (encodeCredResponse D z).hiddenNats.length = r := by
  simp [encodeCredResponse]

/-- Lookup in `encodeDisclosedNats D disclosed` at a disclosed index `i ∈ D`. -/
@[scoped grind =]
theorem getD_encodeDisclosedNats_of_mem {q r : ℕ} (D : Finset (Fin r))
    (disclosed : ↥D → ZMod q) {i : Fin r} (hi : i ∈ D) :
    (encodeDisclosedNats D disclosed).getD i.val 0 = (disclosed ⟨i, hi⟩).val := by
  simp [encodeDisclosedNats, List.getD_eq_getElem?_getD, hi]

/-- Lookup in `encodeDisclosedNats D disclosed` at an undisclosed index `i ∉ D`. -/
@[scoped grind =]
theorem getD_encodeDisclosedNats_of_not_mem {q r : ℕ} (D : Finset (Fin r))
    (disclosed : ↥D → ZMod q) {i : Fin r} (hi : i ∉ D) :
    (encodeDisclosedNats D disclosed).getD i.val 0 = 0 := by
  simp [encodeDisclosedNats, List.getD_eq_getElem?_getD, hi]

/-- Lookup in `(encodeCredResponse D z).hiddenNats` at a disclosed index `i ∈ D`. -/
@[scoped grind =]
theorem getD_encodeCredResponse_hiddenNats_of_mem {q r : ℕ} (D : Finset (Fin r))
    (z : Response q D) {i : Fin r} (hi : i ∈ D) :
    (encodeCredResponse D z).hiddenNats.getD i.val 0 = 0 := by
  simp [encodeCredResponse, List.getD_eq_getElem?_getD, hi]

/-- Lookup in `(encodeCredResponse D z).hiddenNats` at a hidden index `i ∉ D`. -/
@[scoped grind =]
theorem getD_encodeCredResponse_hiddenNats_of_not_mem {q r : ℕ} (D : Finset (Fin r))
    (z : Response q D) {i : Fin r} (hi : i ∉ D) :
    (encodeCredResponse D z).hiddenNats.getD i.val 0 =
      (z.hidden ⟨i, Finset.mem_compl.mpr hi⟩).val := by
  simp [encodeCredResponse, List.getD_eq_getElem?_getD, hi]

/-- Every entry of `encodeDisclosedNats D disclosed` is `< q` when `q ≠ 0`. -/
theorem encodeDisclosedNats_getD_lt {q r : ℕ} [NeZero q] (D : Finset (Fin r))
    (disclosed : ↥D → ZMod q) (i : ℕ) :
    (encodeDisclosedNats D disclosed).getD i 0 < q := by
  by_cases hi : i < r
  · by_cases hmem : (⟨i, hi⟩ : Fin r) ∈ D
    · rw [getD_encodeDisclosedNats_of_mem D disclosed hmem]
      exact ZMod.val_lt _
    · rw [getD_encodeDisclosedNats_of_not_mem D disclosed hmem]
      exact NeZero.pos q
  · rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simpa [length_encodeDisclosedNats] using not_lt.mp hi)]
    exact NeZero.pos q

scoped grind_pattern encodeDisclosedNats_getD_lt =>
  (encodeDisclosedNats D disclosed).getD i 0

/-- Every entry of `(encodeCredResponse D z).hiddenNats` is `< q` when `q ≠ 0`. -/
theorem encodeCredResponse_hiddenNats_getD_lt {q r : ℕ} [NeZero q] (D : Finset (Fin r))
    (z : Response q D) (i : ℕ) :
    (encodeCredResponse D z).hiddenNats.getD i 0 < q := by
  by_cases hi : i < r
  · by_cases hmem : (⟨i, hi⟩ : Fin r) ∈ D
    · rw [getD_encodeCredResponse_hiddenNats_of_mem D z hmem]
      exact NeZero.pos q
    · rw [getD_encodeCredResponse_hiddenNats_of_not_mem D z hmem]
      exact ZMod.val_lt _
  · rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simpa [length_encodeCredResponse_hiddenNats] using not_lt.mp hi)]
    exact NeZero.pos q

scoped grind_pattern encodeCredResponse_hiddenNats_getD_lt =>
  (encodeCredResponse D z).hiddenNats.getD i 0

/-- Fixed-arity unrolled check that `xs[i] = 0` whenever `bs[i] ≠ wantTrue`. -/
@[expose] def maskedZeroCheck (wantTrue : Bool) : ℕ → List Bool → List ℕ → Bool
  | 0, _, _ => true
  | k + 1, bs, xs =>
    ((bs.headD false == wantTrue) || (xs.headD 0 == 0)) &&
      maskedZeroCheck wantTrue k bs.tail xs.tail

/-- Fixed-arity unrolled check that `ds` and `qs` agree on all indices where `bs[i] = true`. -/
@[expose] def matchOnMask : ℕ → List Bool → List ℕ → List ℕ → Bool
  | 0, _, _, _ => true
  | k + 1, bs, ds, qs =>
    ((!bs.headD false) || (ds.headD 0 == qs.headD 0)) &&
      matchOnMask k bs.tail ds.tail qs.tail

private def assembleMsgNats : ℕ → List Bool → List ℕ → List ℕ → List ℕ
  | 0, _, _, _ => []
  | k + 1, bs, ds, hs =>
    (if bs.headD false then ds.headD 0 else hs.headD 0) ::
      assembleMsgNats k bs.tail ds.tail hs.tail

@[local simp, local grind =]
private theorem length_assembleMsgNats :
    ∀ (k : ℕ) (bs : List Bool) (ds hs : List ℕ), (assembleMsgNats k bs ds hs).length = k
  | 0, _, _, _ => rfl
  | k + 1, bs, ds, hs => by simp [assembleMsgNats, length_assembleMsgNats k]

/-- Pointwise characterization of `maskedZeroCheck`. -/
theorem maskedZeroCheck_eq_true_iff (wantTrue : Bool) :
    ∀ (k : ℕ) (bs : List Bool) (xs : List ℕ),
      maskedZeroCheck wantTrue k bs xs = true ↔
        ∀ i : Fin k, bs.getD i.val false ≠ wantTrue → xs.getD i.val 0 = 0
  | 0, _, _ => by simp [maskedZeroCheck]
  | k + 1, bs, xs => by
    simp only [maskedZeroCheck, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      maskedZeroCheck_eq_true_iff wantTrue k, List.headD_eq_getD, List.getD_eq_getElem?_getD,
      List.getElem?_tail]
    constructor
    · rintro ⟨h0, htail⟩ i hne
      cases i using Fin.cases with
      | zero => exact h0.resolve_left hne
      | succ j => exact htail j hne
    · intro h
      refine ⟨?_, fun j hne => h j.succ hne⟩
      by_cases hb : bs[0]?.getD false = wantTrue
      · exact Or.inl hb
      · exact Or.inr (h 0 hb)

/-- Pointwise characterization of `matchOnMask`. -/
theorem matchOnMask_eq_true_iff :
    ∀ (k : ℕ) (bs : List Bool) (ds qs : List ℕ),
      matchOnMask k bs ds qs = true ↔
        ∀ i : Fin k, bs.getD i.val false = true → ds.getD i.val 0 = qs.getD i.val 0
  | 0, _, _, _ => by simp [matchOnMask]
  | k + 1, bs, ds, qs => by
    simp only [matchOnMask, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
      matchOnMask_eq_true_iff k, List.headD_eq_getD, List.getD_eq_getElem?_getD,
      List.getElem?_tail]
    constructor
    · rintro ⟨h0, htail⟩ i hbi
      cases i using Fin.cases with
      | zero =>
        rw [Fin.val_zero] at hbi
        exact h0.resolve_left (by rw [hbi]; decide)
      | succ j => exact htail j hbi
    · intro h
      refine ⟨?_, fun j hbj => h j.succ hbj⟩
      cases hb : bs[0]?.getD false
      · exact Or.inl rfl
      · exact Or.inr (h 0 hb)

@[local grind =]
private theorem getD_assembleMsgNats :
    ∀ (k : ℕ) (bs : List Bool) (ds hs : List ℕ) {i : ℕ} (_hi : i < k),
      (assembleMsgNats k bs ds hs).getD i 0 =
        if bs.getD i false then ds.getD i 0 else hs.getD i 0
  | 0, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, bs, ds, hs, 0, _ => by
    simp only [assembleMsgNats, List.getD_cons_zero, List.headD_eq_getD]
  | k + 1, bs, ds, hs, i + 1, hi => by
    rw [assembleMsgNats, List.getD_cons_succ,
      getD_assembleMsgNats k bs.tail ds.tail hs.tail (Nat.lt_of_succ_lt_succ hi)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_tail]

@[local fun_prop]
private theorem computableInPolyTime_maskedZeroCheck (wantTrue : Bool)
    {α : Type} {enc : α ↪ List Bool} {bs : α → List Bool} {xs : α → List ℕ} :
    ∀ k : ℕ,
      ComputableInPolyTime bs enc encBits →
      ComputableInPolyTime xs enc (encList encNat) →
      ComputableInPolyTime (fun a => maskedZeroCheck wantTrue k (bs a) (xs a)) enc encBool
  | 0, _, _ => by realize_ppt [maskedZeroCheck]
  | k + 1, hbs, hxs => by
    have _ := computableInPolyTime_maskedZeroCheck wantTrue k
      (bs := fun a => (bs a).tail) (xs := fun a => (xs a).tail)
      (by realize_ppt) (by realize_ppt)
    realize_ppt [maskedZeroCheck]

@[local fun_prop]
private theorem computableInPolyTime_assembleMsgNats
    {α : Type} {enc : α ↪ List Bool} {bs : α → List Bool} {ds hs : α → List ℕ} :
    ∀ k : ℕ,
      ComputableInPolyTime bs enc encBits →
      ComputableInPolyTime ds enc (encList encNat) →
      ComputableInPolyTime hs enc (encList encNat) →
      ComputableInPolyTime (fun a => assembleMsgNats k (bs a) (ds a) (hs a)) enc (encList encNat)
  | 0, _, _, _ => by realize_ppt [assembleMsgNats]
  | k + 1, hbs, hds, hhs => by
    have _ := computableInPolyTime_assembleMsgNats k
      (bs := fun a => (bs a).tail) (ds := fun a => (ds a).tail) (hs := fun a => (hs a).tail)
      (by realize_ppt) (by realize_ppt) (by realize_ppt)
    realize_ppt [assembleMsgNats]

/-! ### Word-level selective-disclosure verification, freshness, and unforgeability games -/

/-- Structural well-formedness check for a word-level BBS+ selective-disclosure transcript over a
`BiDecodablePairingGroupFamily`: canonical `G₀` elements for `(g₀, h₀, h, blindedA)`, canonical
non-identity `G₁` public key `xWord` (`P.isElem₁ (d, xWord) && (xWord != P.G₁.encode d 0)`),
length-`r` mask and attribute lists, `< q` scalars, and canonical zeroing on unused mask slots. -/
@[expose] def bbsCredTranscriptWellFormed (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (r : ℕ) (pkWord : List Bool) (mask : List Bool) (disclosedNats : List ℕ)
    (comm : CredCommitmentWord) (cNat : ℕ) (z : CredResponseWord) : Bool :=
  match pkPayloadDecoder.decode pkWord with
  | none => false
  | some ⟨⟨g₀Word, h₀Word, hWords⟩, xWord⟩ =>
    let q := P.G₀.order d
    P.isElem₀ (d, g₀Word) && P.isElem₀ (d, h₀Word) && (hWords.length == r) &&
      hWords.all (fun w => P.isElem₀ (d, w)) &&
      P.isElem₁ (d, xWord) && (xWord != P.G₁.encode d 0) &&
      (mask.length == r) && (disclosedNats.length == r) && disclosedNats.all (· < q) &&
      maskedZeroCheck true r mask disclosedNats &&
      P.isElem₀ (d, comm.blindedAWord) && (cNat < q) &&
      (z.eNat < q) && (z.r₂Nat < q) && (z.s'Nat < q) &&
      (z.hiddenNats.length == r) && z.hiddenNats.all (· < q) &&
      maskedZeroCheck false r mask z.hiddenNats

/-- `GT` pairing verification check for a word-level BBS+ selective-disclosure transcript:
checks `commWord == linearMap(z) - c • target` directly in `P.GT`, simultaneously verifying the
Sigma-protocol equation and canonical `P.GT.encode d` membership of `commWord`. -/
def bbsCredPairingCheck (P : PairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (pkWord : List Bool) (disclosedNats : List ℕ)
    (comm : CredCommitmentWord) (cNat : ℕ) (z : CredResponseWord) : Bool :=
  match pkPayloadDecoder.decode pkWord with
  | none => false
  | some ⟨⟨g₀Word, h₀Word, hWords⟩, xWord⟩ =>
    let q := P.G₀.order d
    let g₁Word := P.G₁.encode d (P.G₁.generator d)
    let negE := PrimeOrderGroupFamily.negModNat q z.eNat
    let negC := PrimeOrderGroupFamily.negModNat q cNat
    let baseG₀ := P.G₀.add (d, P.G₀.smul (d, negE, comm.blindedAWord),
      P.G₀.smul (d, z.s'Nat, h₀Word))
    let g₀Lin := P.G₀.addScaledList d r baseG₀ z.hiddenNats hWords
    let termPK := P.pairEncoded (d, P.G₀.smul (d, z.r₂Nat, h₀Word), xWord)
    let termG₂ := P.pairEncoded (d, g₀Lin, g₁Word)
    let lhsWord := P.GT.add (d, termPK, termG₂)
    let discCommit := P.G₀.addScaledList d r g₀Word disclosedNats hWords
    let targetWord := P.GT.add (d, P.pairEncoded (d, comm.blindedAWord, xWord),
      P.GT.smul (d, q - 1, P.pairEncoded (d, discCommit, g₁Word)))
    let rhsWord := P.GT.add (d, lhsWord, P.GT.smul (d, negC, targetWord))
    comm.commWord == rhsWord

/-- Deterministic word-level verifier for a single BBS+ selective-disclosure transcript. -/
@[expose] def bbsCredVerifyTranscript (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (pkWord : List Bool) (mask : List Bool) (disclosedNats : List ℕ)
    (comm : CredCommitmentWord) (cNat : ℕ) (z : CredResponseWord) : Bool :=
  bbsCredTranscriptWellFormed P d r pkWord mask disclosedNats comm cNat z &&
    bbsCredPairingCheck P.toPairingGroupFamily d r pkWord disclosedNats comm cNat z

/-- Bundled input record for polynomial-time word-level transcript verification. -/
structure CredTranscriptInput (P : PairingGroupFamily) where
  /-- Public group parameters. -/
  desc : P.G₀.Desc
  /-- Encoded BBS+ public key word. -/
  pkWord : List Bool
  /-- Disclosed-attribute Boolean mask of length `r`. -/
  mask : List Bool
  /-- Disclosed attribute vector of length `r`. -/
  disclosedNats : List ℕ
  /-- First-move selective-disclosure commitment. -/
  comm : CredCommitmentWord
  /-- Challenge scalar in `ℕ`. -/
  cNat : ℕ
  /-- Selective-disclosure response. -/
  z : CredResponseWord

/-- Bit-string encoding of `CredTranscriptInput`: each field except `z` is framed via `encProd`. -/
enc_structure encCredTranscriptInput (P : PairingGroupFamily) : CredTranscriptInput P where
  desc : (P.G₀.encDesc), pkWord : encBits, mask : encBits, disclosedNats : (encList encNat),
  comm : encCredCommitmentWord, cNat : encNat, z : encCredResponseWord

/-- Polynomial-time certificate for `bbsCredVerifyTranscript` at each fixed arity `r`. -/
@[program_certificate]
theorem computableInPolyTime_bbsCredVerifyTranscript (P : BiDecodablePairingGroupFamily) (r : ℕ) :
    ComputableInPolyTime
      (fun x : CredTranscriptInput P.toPairingGroupFamily =>
        bbsCredVerifyTranscript P x.desc r x.pkWord x.mask x.disclosedNats x.comm x.cNat x.z)
      (encCredTranscriptInput P.toPairingGroupFamily) encBool := by
  have _ := pkPayloadDecoder.computable
  realize_ppt [bbsCredVerifyTranscript, bbsCredTranscriptWellFormed, bbsCredPairingCheck, bne]

/-- Freshness check for selective-disclosure credential unforgeability: no queried attribute
vector in `queried` agrees with `disclosedNats` on the disclosed indices indicated by `mask`. -/
@[expose] def bbsCredFresh (r : ℕ) (mask : List Bool) (disclosedNats : List ℕ)
    (queried : List (List Bool)) : Bool :=
  queried.all fun qWord =>
    match natListDecoder.decode qWord with
    | none => true
    | some qNats => !(matchOnMask r mask disclosedNats qNats)

/-- Winning predicate of the adaptive two-transcript (special-soundness) BBS+ selective-disclosure
credential unforgeability game. -/
@[expose] def bbsCredTwoTranscriptUnforgeWin (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (r : ℕ) (pkWord : List Bool) (forg : CredTwoTranscriptForgeryWord)
    (queried : List (List Bool)) : Bool :=
  (forg.c₁Nat != forg.c₂Nat) &&
    bbsCredFresh r forg.mask forg.disclosedNats queried &&
    bbsCredVerifyTranscript P d r pkWord forg.mask forg.disclosedNats
      forg.comm forg.c₁Nat forg.z₁ &&
    bbsCredVerifyTranscript P d r pkWord forg.mask forg.disclosedNats
      forg.comm forg.c₂Nat forg.z₂

/-- Fixed-group adaptive two-transcript (special-soundness) selective-disclosure
anonymous-credential unforgeability game for word-level BBS+ credentials over `r`-attribute
vectors. -/
@[expose] noncomputable def bbsCredTwoTranscriptUnforgeFixed (P : BiDecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r : ℕ) (adversary : CredTwoTranscriptForger) (n : ℕ) : Game :=
  (ProbComp.eval (bbsVectorKeyGen P.toDecodablePairingGroupFamily d r n)).bind
    fun (pkWord, skWord) =>
      (ProbOracleComp.runWith
        (fun req queried => ProbComp.eval
          (SignatureScheme.signingOracleOn (isMsgVector (P.G₀.order d) r)
            (bbsVectorSign P.toDecodablePairingGroupFamily n d r) skWord req queried))
        (adversary n (encProd P.G₀.encDesc encBits (d, pkWord))) []).map fun (forg, queried) =>
        bbsCredTwoTranscriptUnforgeWin P d r pkWord forg queried

/-- Setup-randomized adaptive two-transcript (special-soundness) selective-disclosure
anonymous-credential unforgeability game for word-level BBS+ credentials relative to group
parameter setup `setup : ℕ → PMF P.G₀.Desc`. -/
@[expose] noncomputable def bbsCredTwoTranscriptUnforgeGame (P : BiDecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (r : ℕ) (adversary : CredTwoTranscriptForger) (n : ℕ) : Game :=
  (setup n).bind fun d => bbsCredTwoTranscriptUnforgeFixed P d r adversary n

/-! ### Word-level verification equivalence and unpacking -/

private theorem sum_disclosedNats_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (h : Fin r → P.G₀.Carrier d) (D : Finset (Fin r))
    (disclosed : ↥D → ZMod (P.G₀.order d)) :
    (∑ i : Fin r, (if hi : i ∈ D then disclosed ⟨i, hi⟩ else 0) • h i) =
      ∑ i : ↥D, disclosed i • h i.val := by
  rw [← Finset.sum_add_sum_compl D]
  have h1 : (∑ i ∈ D, (if hi : i ∈ D then disclosed ⟨i, hi⟩ else 0) • h i) =
      ∑ i : ↥D, disclosed i • h i.val := by
    rw [← Finset.sum_attach D]
    exact Finset.sum_congr rfl fun i _ => by simp [i.property]
  have h2 : (∑ i ∈ Dᶜ, (if hi : i ∈ D then disclosed ⟨i, hi⟩ else 0) • h i) = 0 :=
    Finset.sum_eq_zero fun i hi => by simp [Finset.mem_compl.mp hi]
  rw [h1, h2, add_zero]

private theorem sum_hiddenNats_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (h : Fin r → P.G₀.Carrier d) (D : Finset (Fin r))
    (hidden : ↥Dᶜ → ZMod (P.G₀.order d)) :
    (∑ i : Fin r,
        (if hi : i ∈ D then (0 : ZMod (P.G₀.order d))
          else hidden ⟨i, Finset.mem_compl.mpr hi⟩) • h i) =
      ∑ i : ↥Dᶜ, hidden i • h i.val := by
  rw [← Finset.sum_add_sum_compl D]
  have h1 : (∑ i ∈ D,
      (if hi : i ∈ D then (0 : ZMod (P.G₀.order d))
        else hidden ⟨i, Finset.mem_compl.mpr hi⟩) • h i) = 0 :=
    Finset.sum_eq_zero fun i hi => by simp [hi]
  have h2 : (∑ i ∈ Dᶜ,
      (if hi : i ∈ D then (0 : ZMod (P.G₀.order d))
        else hidden ⟨i, Finset.mem_compl.mpr hi⟩) • h i) =
      ∑ i : ↥Dᶜ, hidden i • h i.val := by
    rw [← Finset.sum_attach Dᶜ]
    exact Finset.sum_congr rfl fun i _ => by simp [Finset.mem_compl.mp i.property]
  rw [h1, h2, zero_add]

private theorem bbsCredPairingCheck_rhs_eq (P : PairingGroupFamily) (d : P.G₀.Desc)
    (r : ℕ) (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d) (pk : P.G₁.Carrier d)
    (D : Finset (Fin r)) (disclosed : ↥D → ZMod (P.G₀.order d))
    (blindedA : P.G₀.Carrier d) (c : ZMod (P.G₀.order d))
    (z : Response (P.G₀.order d) D) :
    let q := P.G₀.order d
    let params := toBBSParams P d r g₀ h₀ h
    let g₁Word := P.G₁.encode d (P.G₁.generator d)
    let baseG₀ := P.G₀.add (d, P.G₀.smul (d, PrimeOrderGroupFamily.negModNat q z.e.val,
      P.G₀.encode d blindedA), P.G₀.smul (d, z.s'.val, P.G₀.encode d h₀))
    let g₀Lin := P.G₀.addScaledList d r baseG₀ (encodeCredResponse D z).hiddenNats
      (List.ofFn fun i => P.G₀.encode d (h i))
    let lhsWord := P.GT.add (d,
      P.pairEncoded (d, P.G₀.smul (d, z.r₂.val, P.G₀.encode d h₀), P.G₁.encode d pk),
      P.pairEncoded (d, g₀Lin, g₁Word))
    let discCommit := P.G₀.addScaledList d r (P.G₀.encode d g₀) (encodeDisclosedNats D disclosed)
      (List.ofFn fun i => P.G₀.encode d (h i))
    let targetWord := P.GT.add (d, P.pairEncoded (d, P.G₀.encode d blindedA, P.G₁.encode d pk),
      P.GT.smul (d, q - 1, P.pairEncoded (d, discCommit, g₁Word)))
    P.GT.add (d, lhsWord, P.GT.smul (d, PrimeOrderGroupFamily.negModNat q c.val, targetWord)) =
      P.GT.encode d (linearMap params pk D blindedA z -
        c • target params D ⟨pk, disclosed⟩ blindedA) := by
  intro q params g₁Word baseG₀ g₀Lin lhsWord discCommit targetWord
  have hbase : baseG₀ = P.G₀.encode d ((-z.e) • blindedA + z.s' • h₀) := by
    simp only [baseG₀, P.G₀.smul_encode, PrimeOrderGroupFamily.negModNat_natCast,
      ZMod.natCast_zmod_val, P.G₀.add_encode]
  let hVec : Fin r → ZMod q := fun i =>
    if hi : i ∈ D then 0 else z.hidden ⟨i, Finset.mem_compl.mpr hi⟩
  have hhidList : (encodeCredResponse D z).hiddenNats = List.ofFn fun i => (hVec i).val := by
    refine congrArg List.ofFn (funext fun i => ?_)
    by_cases hi : i ∈ D <;> simp [hVec, hi]
  have hg₀Lin : g₀Lin = P.G₀.encode d
      ((-z.e) • blindedA + z.s' • h₀ + ∑ i : ↥Dᶜ, z.hidden i • h i.val) := by
    simp only [g₀Lin, hbase, hhidList, P.G₀.addScaledList_ofFn]
    dsimp only [hVec]
    rw [sum_hiddenNats_eq]
  have hlhs : lhsWord = P.GT.encode d (linearMap params pk D blindedA z) := by
    simp only [lhsWord, hg₀Lin, g₁Word, P.G₀.smul_encode, ZMod.natCast_zmod_val,
      P.pairEncoded_encode, P.GT.add_encode, linearMap, params, toBBSParams,
      LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, map_sum,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply]
    congr 1
    abel
  let dVec : Fin r → ZMod q := fun i => if hi : i ∈ D then disclosed ⟨i, hi⟩ else 0
  have hdiscList : encodeDisclosedNats D disclosed = List.ofFn fun i => (dVec i).val := by
    refine congrArg List.ofFn (funext fun i => ?_)
    by_cases hi : i ∈ D <;> simp [dVec, hi]
  have hdisc : discCommit = P.G₀.encode d (disclosedCommit params D disclosed) := by
    simp only [discCommit, hdiscList, P.G₀.addScaledList_ofFn, disclosedCommit, params, toBBSParams]
    dsimp only [dVec]
    rw [sum_disclosedNats_eq]
  have htgt : targetWord = P.GT.encode d (target params D ⟨pk, disclosed⟩ blindedA) := by
    simp only [targetWord, hdisc, g₁Word, P.pairEncoded_encode, P.GT.smul_encode,
      ZMod.natCast_self_sub_one, neg_one_smul, P.GT.add_encode, target, params, toBBSParams,
      sub_eq_add_neg]
  simp only [hlhs, htgt, P.GT.smul_encode, PrimeOrderGroupFamily.negModNat_natCast,
    ZMod.natCast_zmod_val, neg_smul, P.GT.add_encode, sub_eq_add_neg]

private theorem bbsCredTranscriptWellFormed_encode (P : BiDecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r : ℕ) (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d)
    (pk : P.G₁.Carrier d) (D : Finset (Fin r)) (disclosed : ↥D → ZMod (P.G₀.order d))
    (comm : Commitment (P.G₀.Carrier d) (P.GT.Carrier d)) (c : ZMod (P.G₀.order d))
    (z : Response (P.G₀.order d) D) :
    let pkWord := encPKPayloadWord ⟨⟨P.G₀.encode d g₀, P.G₀.encode d h₀,
      List.ofFn fun i => P.G₀.encode d (h i)⟩, P.G₁.encode d pk⟩
    bbsCredTranscriptWellFormed P d r pkWord (finsetToMask D) (encodeDisclosedNats D disclosed)
      (encodeCredCommitment P.toPairingGroupFamily d comm) c.val (encodeCredResponse D z) =
      decide (pk ≠ 0) := by
  intro pkWord
  have his : ∀ x : P.G₀.Carrier d, P.isElem₀ (d, P.G₀.encode d x) = true :=
    fun x => P.toDecodableG₀.isElem_encode d x
  have his₁ : P.isElem₁ (d, P.G₁.encode d pk) = true := P.G₁Dec.isElem_encode d pk
  have hallH : (List.ofFn fun i : Fin r => P.G₀.encode d (h i)).all
      (fun w => P.isElem₀ (d, w)) = true := by
    simp only [List.all_eq_true, List.mem_ofFn]
    rintro _ ⟨i, rfl⟩
    exact his (h i)
  have hallD : (encodeDisclosedNats D disclosed).all (· < P.G₀.order d) = true :=
    List.all_eq_true.mpr fun _ hx => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using
        encodeDisclosedNats_getD_lt D disclosed i
  have hallZ : (encodeCredResponse D z).hiddenNats.all (· < P.G₀.order d) = true :=
    List.all_eq_true.mpr fun _ hx => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using
        encodeCredResponse_hiddenNats_getD_lt D z i
  have hmzD : maskedZeroCheck true r (finsetToMask D) (encodeDisclosedNats D disclosed) = true :=
    (maskedZeroCheck_eq_true_iff true r _ _).mpr fun i hi => by
      have hni : i ∉ D := fun hmem =>
        hi (by rw [getD_finsetToMask D i.isLt]; exact decide_eq_true hmem)
      exact getD_encodeDisclosedNats_of_not_mem D disclosed hni
  have hmzZ : maskedZeroCheck false r (finsetToMask D)
      (encodeCredResponse D z).hiddenNats = true :=
    (maskedZeroCheck_eq_true_iff false r _ _).mpr fun i hi => by
      have hmi : i ∈ D := by
        by_contra hni
        exact hi (by rw [getD_finsetToMask D i.isLt]; exact decide_eq_false hni)
      exact getD_encodeCredResponse_hiddenNats_of_mem D z hmi
  have heLt : (encodeCredResponse D z).eNat < P.G₀.order d := ZMod.val_lt z.e
  have hr₂Lt : (encodeCredResponse D z).r₂Nat < P.G₀.order d := ZMod.val_lt z.r₂
  have hs'Lt : (encodeCredResponse D z).s'Nat < P.G₀.order d := ZMod.val_lt z.s'
  have hne : (P.G₁.encode d pk != P.G₁.encode d 0) = decide (pk ≠ 0) := by
    by_cases hpk : pk = 0
    · simp only [hpk, bne_self_eq_false, ne_eq, not_true_eq_false, decide_false]
    · rw [bne_iff_ne.mpr ((P.G₁.encode_injective d).ne hpk), decide_eq_true hpk]
  simp only [bbsCredTranscriptWellFormed, pkWord, pkPayloadDecoder.decode_enc, his, his₁, hne,
    List.length_ofFn, beq_self_eq_true, hallH, length_finsetToMask, length_encodeDisclosedNats,
    hallD, hmzD, encodeCredCommitment, ZMod.val_lt, heLt, hr₂Lt, hs'Lt, decide_true,
    length_encodeCredResponse_hiddenNats, hallZ, hmzZ, Bool.true_and, Bool.and_true]

/-- **Word-level pairing-check specification**: on canonically encoded public keys, disclosed
attributes, commitments, challenges, and responses, `bbsCredPairingCheck` holds if and only if
the `GT` Sigma-protocol verification equation `linearMap(z) = comm + c • target` holds. -/
theorem bbsCredPairingCheck_encode_iff (P : PairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d) (pk : P.G₁.Carrier d)
    (D : Finset (Fin r)) (disclosed : ↥D → ZMod (P.G₀.order d))
    (comm : Commitment (P.G₀.Carrier d) (P.GT.Carrier d)) (c : ZMod (P.G₀.order d))
    (z : Response (P.G₀.order d) D) :
    let pkWord := encPKPayloadWord ⟨⟨P.G₀.encode d g₀, P.G₀.encode d h₀,
      List.ofFn fun i => P.G₀.encode d (h i)⟩, P.G₁.encode d pk⟩
    let params := toBBSParams P d r g₀ h₀ h
    bbsCredPairingCheck P d r pkWord (encodeDisclosedNats D disclosed)
        (encodeCredCommitment P d comm) c.val (encodeCredResponse D z) =
        true ↔
      linearMap params pk D comm.blindedA z =
        comm.comm + c • target params D ⟨pk, disclosed⟩ comm.blindedA := by
  intro pkWord params
  have hrhs := bbsCredPairingCheck_rhs_eq P d r g₀ h₀ h pk D disclosed comm.blindedA c z
  dsimp only [bbsCredPairingCheck, pkWord]
  rw [pkPayloadDecoder.decode_enc]
  dsimp only [encodeCredCommitment]
  rw [show (encodeCredResponse D z).eNat = z.e.val from rfl,
    show (encodeCredResponse D z).r₂Nat = z.r₂.val from rfl,
    show (encodeCredResponse D z).s'Nat = z.s'.val from rfl,
    hrhs, beq_iff_eq, (P.GT.encode_injective d).eq_iff, eq_sub_iff_add_eq, eq_comm]

/-- **Word-level selective-disclosure verification equivalence**: on canonically encoded public
keys, masks, disclosed attributes, commitments, challenges, and responses,
`bbsCredVerifyTranscript` agrees with non-identity `pk ≠ 0` together with
`SelectiveDisclosure.sigmaProtocol.Accepts`. -/
theorem bbsCredVerifyTranscript_encode_iff (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (r : ℕ) (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d) (pk : P.G₁.Carrier d)
    (D : Finset (Fin r)) (disclosed : ↥D → ZMod (P.G₀.order d))
    (comm : Commitment (P.G₀.Carrier d) (P.GT.Carrier d)) (c : ZMod (P.G₀.order d))
    (z : Response (P.G₀.order d) D) :
    let pkWord := encPKPayloadWord ⟨⟨P.G₀.encode d g₀, P.G₀.encode d h₀,
      List.ofFn fun i => P.G₀.encode d (h i)⟩, P.G₁.encode d pk⟩
    bbsCredVerifyTranscript P d r pkWord (finsetToMask D) (encodeDisclosedNats D disclosed)
        (encodeCredCommitment P.toPairingGroupFamily d comm) c.val (encodeCredResponse D z) =
        true ↔
      pk ≠ 0 ∧
        (sigmaProtocol (toBBSParams P.toPairingGroupFamily d r g₀ h₀ h) D
          (Function.Embedding.refl _)).Accepts ⟨pk, disclosed⟩ comm c z := by
  intro pkWord
  have hpair := bbsCredPairingCheck_encode_iff P.toPairingGroupFamily d r g₀ h₀ h pk D disclosed
    comm c z
  dsimp only at hpair
  dsimp only [bbsCredVerifyTranscript]
  rw [bbsCredTranscriptWellFormed_encode P d r g₀ h₀ h pk D disclosed comm c z, Bool.and_eq_true,
    decide_eq_true_eq, hpair, sigmaProtocol_accepts_iff, Function.Embedding.refl_apply]

private theorem unpack_wellFormed_fields (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d) (pk : P.G₁.Carrier d)
    (mask : List Bool) (disclosedNats : List ℕ) (comm : CredCommitmentWord) (cNat : ℕ)
    (z : CredResponseWord)
    (hwf : bbsCredTranscriptWellFormed P d r
      (encPKPayloadWord ⟨⟨P.G₀.encode d g₀, P.G₀.encode d h₀,
        List.ofFn fun i => P.G₀.encode d (h i)⟩, P.G₁.encode d pk⟩)
      mask disclosedNats comm cNat z = true) :
    let q := P.G₀.order d
    let D := maskToFinset r mask
    let disclosed : ↥D → ZMod q := fun i => (disclosedNats.getD i.val.val 0 : ZMod q)
    ∃ (blindedA : P.G₀.Carrier d) (c : ZMod q) (u : Response q D),
      pk ≠ 0 ∧
      mask = finsetToMask D ∧
      disclosedNats = encodeDisclosedNats D disclosed ∧
      comm.blindedAWord = P.G₀.encode d blindedA ∧
      cNat = c.val ∧
      z = encodeCredResponse D u := by
  intro q D disclosed
  simp only [bbsCredTranscriptWellFormed, pkPayloadDecoder.decode_enc, Bool.and_eq_true,
    beq_iff_eq, bne_iff_ne, decide_eq_true_eq, List.all_eq_true] at hwf
  rcases hwf with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hpkNeW⟩, hmLen⟩, hdLen⟩, hdLt⟩, hmzD⟩,
    haElem⟩, hcLt⟩, heLt⟩, hr₂Lt⟩, hs'Lt⟩, hzLen⟩, hzLt⟩, hmzZ⟩
  have hpkNe : pk ≠ 0 := (P.G₁.encode_injective d).ne_iff.mp hpkNeW
  cases hdecA : P.decode₀ d comm.blindedAWord with
  | none =>
    simp [DecodablePairingGroupFamily.isElem₀, DecodablePrimeOrderGroupFamily.isElem,
      DecodablePairingGroupFamily.toDecodableG₀, hdecA] at haElem
  | some blindedA =>
    have haW : comm.blindedAWord = P.G₀.encode d blindedA :=
      P.encode_eq_of_decode₀_eq_some hdecA
    let c : ZMod q := (cNat : ZMod q)
    let u : Response q D :=
      ⟨(z.eNat : ZMod q), (z.r₂Nat : ZMod q), (z.s'Nat : ZMod q),
       fun i : ↥Dᶜ => (z.hiddenNats.getD i.val.val 0 : ZMod q)⟩
    have hDzero := (maskedZeroCheck_eq_true_iff true r mask disclosedNats).mp hmzD
    have hZzero := (maskedZeroCheck_eq_true_iff false r mask z.hiddenNats).mp hmzZ
    have hvalOfLt : ∀ {a : ℕ}, a < q → a = ((a : ZMod q)).val := fun hlt =>
      (ZMod.val_natCast_of_lt hlt).symm
    have hdEnc : disclosedNats = encodeDisclosedNats D disclosed :=
      List.ext_getElem (by simp [hdLen]) fun i hi1 _ => by
        by_cases hmem : (⟨i, by omega⟩ : Fin r) ∈ D
        · simpa [encodeDisclosedNats, disclosed, hmem, List.getD_eq_getElem?_getD, hi1] using
            hvalOfLt (hdLt _ (List.getElem_mem hi1))
        · simpa [encodeDisclosedNats, hmem, List.getD_eq_getElem?_getD, hi1] using
            hDzero ⟨i, by omega⟩ (by simpa [D] using hmem)
    have hzHid : z.hiddenNats = (encodeCredResponse D u).hiddenNats :=
      List.ext_getElem (by simp [hzLen]) fun i hi1 _ => by
        by_cases hmem : (⟨i, by omega⟩ : Fin r) ∈ D
        · simpa [encodeCredResponse, hmem, List.getD_eq_getElem?_getD, hi1] using
            hZzero ⟨i, by omega⟩ (by simpa [D] using hmem)
        · simpa [encodeCredResponse, u, hmem, List.getD_eq_getElem?_getD, hi1] using
            hvalOfLt (hzLt _ (List.getElem_mem hi1))
    refine ⟨blindedA, c, u, hpkNe, (finsetToMask_maskToFinset hmLen).symm, hdEnc, haW,
      hvalOfLt hcLt, ?_⟩
    cases z
    simp only [encodeCredResponse, CredResponseWord.mk.injEq, u]
    exact ⟨hvalOfLt heLt, hvalOfLt hr₂Lt, hvalOfLt hs'Lt, hzHid⟩

/-- Unpack a passing word-level selective-disclosure verification check into exact algebraic
`SigmaProtocol.Accepts` witnesses (including non-identity `pk ≠ 0` and canonical `P.GT.encode d t`
for `comm.commWord`). -/
theorem bbsCredVerifyTranscript_unpack (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d) (pk : P.G₁.Carrier d)
    (mask : List Bool) (disclosedNats : List ℕ) (comm : CredCommitmentWord) (cNat : ℕ)
    (z : CredResponseWord)
    (hver : bbsCredVerifyTranscript P d r
      (encPKPayloadWord ⟨⟨P.G₀.encode d g₀, P.G₀.encode d h₀,
        List.ofFn fun i => P.G₀.encode d (h i)⟩, P.G₁.encode d pk⟩)
      mask disclosedNats comm cNat z = true) :
    let q := P.G₀.order d
    let D := maskToFinset r mask
    let disclosed : ↥D → ZMod q := fun i => (disclosedNats.getD i.val.val 0 : ZMod q)
    ∃ (blindedA : P.G₀.Carrier d) (t : P.GT.Carrier d) (c : ZMod q) (u : Response q D),
      pk ≠ 0 ∧
      mask = finsetToMask D ∧
      disclosedNats = encodeDisclosedNats D disclosed ∧
      comm = encodeCredCommitment P.toPairingGroupFamily d ⟨blindedA, t⟩ ∧
      cNat = c.val ∧
      z = encodeCredResponse D u ∧
      (sigmaProtocol (toBBSParams P.toPairingGroupFamily d r g₀ h₀ h) D
        (Function.Embedding.refl _)).Accepts ⟨pk, disclosed⟩ ⟨blindedA, t⟩ c u := by
  intro q D disclosed
  rcases Bool.and_eq_true_iff.mp hver with ⟨hwf, hpair⟩
  obtain ⟨blindedA, c, u, hpkNe, hmask, hdisc, haW, hc, hz⟩ :=
    unpack_wellFormed_fields P d r g₀ h₀ h pk mask disclosedNats comm cNat z hwf
  let params := toBBSParams P.toPairingGroupFamily d r g₀ h₀ h
  let t : P.GT.Carrier d :=
    linearMap params pk D blindedA u - c • target params D ⟨pk, disclosed⟩ blindedA
  have htW : comm.commWord = P.GT.encode d t := by
    dsimp only [bbsCredPairingCheck] at hpair
    rw [pkPayloadDecoder.decode_enc] at hpair
    dsimp only at hpair
    rw [hdisc, haW, hc, hz] at hpair
    exact (beq_iff_eq.mp hpair).trans (bbsCredPairingCheck_rhs_eq P.toPairingGroupFamily d r g₀ h₀
      h pk D disclosed blindedA c u)
  have hcomm : comm = encodeCredCommitment P.toPairingGroupFamily d ⟨blindedA, t⟩ := by
    cases comm
    exact congrArg₂ CredCommitmentWord.mk haW htW
  exact ⟨blindedA, t, c, u, hpkNe, hmask, hdisc, hcomm, hc, hz,
    (sigmaProtocol_accepts_iff ..).mpr (sub_add_cancel _ _).symm⟩

/-! ### Word-level extractor and uniform strict oracle-PPT reduction to BBS+ EUF-CMA -/

/-- Public group parameters paired with an encoded BBS+ public key word (same framing layout as
`encProd P.G₀.encDesc encBits`). -/
structure CredDescPK (P : PairingGroupFamily) where
  /-- Public group parameters. -/
  desc : P.G₀.Desc
  /-- Encoded BBS+ public key word. -/
  pkWord : List Bool

/-- Bit-string encoding of `CredDescPK`: `desc` is framed via `encProd`, followed by `pkWord`. -/
enc_structure encCredDescPK (P : PairingGroupFamily) : CredDescPK P where
  desc : (P.G₀.encDesc), pkWord : encBits

private structure CredExtractCtx (P : PairingGroupFamily) where
  desc : P.G₀.Desc
  h₀Word : List Bool
  forg : CredTwoTranscriptForgeryWord

private enc_structure encCredExtractCtx (P : PairingGroupFamily) : CredExtractCtx P where
  desc : (P.G₀.encDesc), h₀Word : encBits, forg : encCredTwoTranscriptForgeryWord

private def bbsCredExtractBody (P : PairingGroupFamily) (r : ℕ)
    (x : CredExtractCtx P) : List Bool × List Bool :=
  let q := P.G₀.order x.desc
  let invΔ := PrimeOrderGroupFamily.invModNat q
    (PrimeOrderGroupFamily.subModNat q x.forg.c₁Nat x.forg.c₂Nat)
  let uE := (invΔ * PrimeOrderGroupFamily.subModNat q x.forg.z₁.eNat x.forg.z₂.eNat) % q
  let uR₂ := (invΔ * PrimeOrderGroupFamily.subModNat q x.forg.z₁.r₂Nat x.forg.z₂.r₂Nat) % q
  let uS' := (invΔ * PrimeOrderGroupFamily.subModNat q x.forg.z₁.s'Nat x.forg.z₂.s'Nat) % q
  let uHidden := PrimeOrderGroupFamily.vecSMulMod q invΔ
    (PrimeOrderGroupFamily.vecSubMod q x.forg.z₁.hiddenNats x.forg.z₂.hiddenNats)
  let mNats := assembleMsgNats r x.forg.mask x.forg.disclosedNats uHidden
  let aWord := P.G₀.add (x.desc, x.forg.comm.blindedAWord,
    P.G₀.smul (x.desc, PrimeOrderGroupFamily.negModNat q uR₂, x.h₀Word))
  let sNat := PrimeOrderGroupFamily.subModNat q uS' ((uR₂ * uE) % q)
  (encList encNat mNats, encSigPayloadWord ⟨aWord, uE, sNat⟩)

/-- Explicit polynomial-time word-level special-soundness extractor for BBS+ selective-disclosure
credentials: recovers the canonical `(msgWord, sigWord)` pair from two distinct-challenge
selective-disclosure transcripts using modular inversion and `P.G₀` operations. -/
def bbsCredExtractWord (P : PairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (pkWord : List Bool) (forg : CredTwoTranscriptForgeryWord) : List Bool × List Bool :=
  match pkPayloadDecoder.decode pkWord with
  | none => ([], [])
  | some pk => bbsCredExtractBody P r ⟨d, pk.triple.h₀Word, forg⟩

private def bbsCredInvDelta (P : PairingGroupFamily) (x : CredExtractCtx P) : ℕ :=
  let q := P.G₀.order x.desc
  PrimeOrderGroupFamily.invModNat q
    (PrimeOrderGroupFamily.subModNat q x.forg.c₁Nat x.forg.c₂Nat)

@[local fun_prop]
private theorem computableInPolyTime_bbsCredInvDelta (P : PairingGroupFamily) :
    ComputableInPolyTime (bbsCredInvDelta P) (encCredExtractCtx P) encNat :=
  PrimeOrderGroupFamily.computableInPolyTime_invModNat P.G₀ (by fun_prop) (by realize_ppt)

private def bbsCredExtractMsgWord (P : PairingGroupFamily) (r : ℕ) (x : CredExtractCtx P) :
    List Bool :=
  let q := P.G₀.order x.desc
  let uHid := PrimeOrderGroupFamily.vecSMulMod q (bbsCredInvDelta P x)
    (PrimeOrderGroupFamily.vecSubMod q x.forg.z₁.hiddenNats x.forg.z₂.hiddenNats)
  encList encNat (assembleMsgNats r x.forg.mask x.forg.disclosedNats uHid)

private theorem computableInPolyTime_bbsCredExtractMsgWord (P : PairingGroupFamily) (r : ℕ) :
    ComputableInPolyTime (bbsCredExtractMsgWord P r) (encCredExtractCtx P) encBits := by
  have huHid : ComputableInPolyTime
      (fun x : CredExtractCtx P =>
        PrimeOrderGroupFamily.vecSMulMod (P.G₀.order x.desc) (bbsCredInvDelta P x)
          (PrimeOrderGroupFamily.vecSubMod (P.G₀.order x.desc)
            x.forg.z₁.hiddenNats x.forg.z₂.hiddenNats))
      (encCredExtractCtx P) (encList encNat) :=
    PrimeOrderGroupFamily.computableInPolyTime_vecSMulMod (by fun_prop) (by fun_prop)
      (by realize_ppt)
  exact (computableInPolyTime_assembleMsgNats r (by fun_prop) (by fun_prop) huHid).encoding_comp

private def bbsCredExtractSigWord (P : PairingGroupFamily) (x : CredExtractCtx P) : List Bool :=
  let q := P.G₀.order x.desc
  let invΔ := bbsCredInvDelta P x
  let uE := (invΔ * PrimeOrderGroupFamily.subModNat q x.forg.z₁.eNat x.forg.z₂.eNat) % q
  let uR₂ := (invΔ * PrimeOrderGroupFamily.subModNat q x.forg.z₁.r₂Nat x.forg.z₂.r₂Nat) % q
  let uS' := (invΔ * PrimeOrderGroupFamily.subModNat q x.forg.z₁.s'Nat x.forg.z₂.s'Nat) % q
  let aWord := P.G₀.add (x.desc, x.forg.comm.blindedAWord,
    P.G₀.smul (x.desc, PrimeOrderGroupFamily.negModNat q uR₂, x.h₀Word))
  let sNat := PrimeOrderGroupFamily.subModNat q uS' ((uR₂ * uE) % q)
  encSigPayloadWord ⟨aWord, uE, sNat⟩

private theorem computableInPolyTime_bbsCredExtractSigWord (P : PairingGroupFamily) :
    ComputableInPolyTime (bbsCredExtractSigWord P) (encCredExtractCtx P) encBits := by
  realize_ppt [bbsCredExtractSigWord, encSigPayloadWord]

@[local fun_prop]
private theorem computableInPolyTime_bbsCredExtractBody (P : PairingGroupFamily) (r : ℕ) :
    ComputableInPolyTime (bbsCredExtractBody P r) (encCredExtractCtx P) (encProd encBits encBits) :=
  (computableInPolyTime_bbsCredExtractMsgWord P r).prod
    (computableInPolyTime_bbsCredExtractSigWord P)

/-- Bundled input record `(descPK, forg)` for word-level special-soundness extraction (with the
same framing layout as `encProd (encProd P.G₀.encDesc encBits) encCredTwoTranscriptForgeryWord`). -/
structure CredExtractInput (P : PairingGroupFamily) where
  /-- Public group parameters paired with the encoded BBS+ public key word. -/
  descPK : CredDescPK P
  /-- Candidate two-transcript selective-disclosure forgery. -/
  forg : CredTwoTranscriptForgeryWord

/-- Bit-string encoding of `CredExtractInput`: `descPK` is framed via `encProd`, followed by
`forg`. -/
enc_structure encCredExtractInput (P : PairingGroupFamily) : CredExtractInput P where
  descPK : (encCredDescPK P), forg : encCredTwoTranscriptForgeryWord

/-- Polynomial-time certificate for `bbsCredExtractWord` at each fixed arity `r`. -/
@[program_certificate]
theorem computableInPolyTime_bbsCredExtractWord (P : PairingGroupFamily) (r : ℕ) :
    ComputableInPolyTime
      (fun p : CredExtractInput P =>
        bbsCredExtractWord P p.descPK.desc r p.descPK.pkWord p.forg)
      (encCredExtractInput P)
      (encProd encBits encBits) := by
  have _ := pkPayloadDecoder.computable
  realize_ppt [bbsCredExtractWord]

private noncomputable def bbsCredExtractOnInput (P : PairingGroupFamily) (r : ℕ)
    (input : List Bool) (forg : CredTwoTranscriptForgeryWord) : List Bool × List Bool :=
  let g := (computableInPolyTime_bbsCredExtractWord P r).exists_bits_extension.choose
  let out := g (encProd encBits encCredTwoTranscriptForgeryWord (input, forg))
  (undelimit out, dropDelimited out)

private theorem bbsCredExtractOnInput_encode (P : PairingGroupFamily) (r : ℕ)
    (d : P.G₀.Desc) (pkWord : List Bool) (forg : CredTwoTranscriptForgeryWord) :
    bbsCredExtractOnInput P r (encProd P.G₀.encDesc encBits (d, pkWord)) forg =
      bbsCredExtractWord P d r pkWord forg := by
  unfold bbsCredExtractOnInput
  dsimp only
  have hagree := (computableInPolyTime_bbsCredExtractWord P r).exists_bits_extension.choose_spec.2
    ⟨⟨d, pkWord⟩, forg⟩
  have harg : encProd encBits encCredTwoTranscriptForgeryWord
      (encProd P.G₀.encDesc encBits (d, pkWord), forg) =
      encCredExtractInput P ⟨⟨d, pkWord⟩, forg⟩ := by
    simp [encProd_apply, encCredExtractInput_apply, encCredDescPK_apply]
  rw [harg, hagree]
  exact Prod.ext (undelimit_encProd_encBits encBits _ _)
    (dropDelimited_encProd_encBits encBits _ _)

private theorem computableInPolyTime_bbsCredExtractOnInput (P : PairingGroupFamily)
    (r : ℕ) :
    ComputableInPolyTime
      (fun p : List Bool × CredTwoTranscriptForgeryWord => bbsCredExtractOnInput P r p.1 p.2)
      (encProd encBits encCredTwoTranscriptForgeryWord) (encProd encBits encBits) := by
  have _ := (computableInPolyTime_bbsCredExtractWord P r).exists_bits_extension.choose_spec.1
  have _ := Internal.DecoderWords.undelimit_degree.computableInPolyTime
  have _ := Internal.DecoderWords.dropDelimited_degree.computableInPolyTime
  realize_ppt [bbsCredExtractOnInput]

/-- Explicit uniform strict oracle-PPT reduction turning any adaptive two-transcript BBS+
selective-disclosure credential forger into a word-level vector BBS+ EUF-CMA forger (forwarding
all credential-issuance queries verbatim and extracting `(msgWord, sigWord)` in polynomial time
from the two accepting transcripts). -/
noncomputable def bbsCredForgerToVectorForger (P : PairingGroupFamily) (r : ℕ)
    (adversary : CredTwoTranscriptForger) : Forger :=
  fun n input =>
    (fun forg => bbsCredExtractOnInput P r input forg) <$> adversary n input

/-- **Uniform strict oracle-PPT certificate for `bbsCredForgerToVectorForger`** at each fixed
arity `r`: whenever `adversary` is `IsOraclePPT encCredTwoTranscriptForgeryWord`, the induced
vector BBS+ forger is `IsOraclePPT (encProd encBits encBits)`. -/
theorem isOraclePPT_bbsCredForgerToVectorForger (P : PairingGroupFamily) (r : ℕ)
    (adversary : CredTwoTranscriptForger)
    (hadv : IsOraclePPT encCredTwoTranscriptForgeryWord adversary) :
    IsOraclePPT (encProd encBits encBits) (bbsCredForgerToVectorForger P r adversary) := by
  have hpaired := hadv.on.pair' (ComputableInPolyTime.snd encUnary encBits)
  have hmapped := hpaired.map (computableInPolyTime_bbsCredExtractOnInput P r)
  refine (hmapped.congr fun p _ oracle st => ?_).isOraclePPT
  simp only [bbsCredForgerToVectorForger, ProbOracleComp.runWith_map, PMF.map_comp,
    Function.comp_def, Prod.map]
  rfl

private theorem assembleMsgNats_extract_eq {q r : ℕ} [NeZero q] (D : Finset (Fin r))
    (disclosed : ↥D → ZMod q) (invC : ZMod q) (u₁ u₂ : Response q D) :
    assembleMsgNats r (finsetToMask D) (encodeDisclosedNats D disclosed)
        (PrimeOrderGroupFamily.vecSMulMod q invC.val
          (PrimeOrderGroupFamily.vecSubMod q
            (encodeCredResponse D u₁).hiddenNats (encodeCredResponse D u₂).hiddenNats)) =
      List.ofFn fun i : Fin r =>
        (assembleMsg D disclosed (invC • (u₁ - u₂)).hidden i).val := by
  let f₁ : Fin r → ZMod q := fun i =>
    if hi : i ∈ D then 0 else u₁.hidden ⟨i, Finset.mem_compl.mpr hi⟩
  let f₂ : Fin r → ZMod q := fun i =>
    if hi : i ∈ D then 0 else u₂.hidden ⟨i, Finset.mem_compl.mpr hi⟩
  have hf₁ : (encodeCredResponse D u₁).hiddenNats = List.ofFn fun i => (f₁ i).val :=
    congrArg List.ofFn (funext fun i => by by_cases hi : i ∈ D <;> simp [f₁, hi])
  have hf₂ : (encodeCredResponse D u₂).hiddenNats = List.ofFn fun i => (f₂ i).val :=
    congrArg List.ofFn (funext fun i => by by_cases hi : i ∈ D <;> simp [f₂, hi])
  rw [hf₁, hf₂, PrimeOrderGroupFamily.vecSubMod_ofFn, PrimeOrderGroupFamily.vecSMulMod_ofFn]
  apply List.ext_getElem (by simp)
  intro i hi1 _
  have hi : i < r := by simpa using hi1
  have hget := getD_assembleMsgNats r (finsetToMask D) (encodeDisclosedNats D disclosed)
    (List.ofFn fun j : Fin r => (invC * (f₁ j - f₂ j)).val) hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some] at hget
  rw [hget, List.getElem_ofFn, getD_finsetToMask D hi]
  by_cases hmem : (⟨i, hi⟩ : Fin r) ∈ D
  · rw [decide_eq_true hmem, ite_eq_left rfl, assembleMsg_of_mem hmem]
    exact getD_encodeDisclosedNats_of_mem D disclosed hmem
  · rw [decide_eq_false hmem, ite_eq_right Bool.false_ne_true, assembleMsg_of_not_mem hmem]
    simp [f₁, f₂, hmem, List.getD_eq_getElem?_getD, hi]

/-- **Word-level extraction correctness**: on canonically encoded two-transcript witnesses with
distinct challenges `c₁ ≠ c₂`, `bbsCredExtractWord` outputs the exact canonical encoding of
`SelectiveDisclosure.extract`. -/
theorem bbsCredExtractWord_encode (P : PairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d) (pk : P.G₁.Carrier d)
    (D : Finset (Fin r)) (disclosed : ↥D → ZMod (P.G₀.order d))
    (comm : Commitment (P.G₀.Carrier d) (P.GT.Carrier d))
    {c₁ c₂ : ZMod (P.G₀.order d)} (hc : c₁ ≠ c₂)
    (u₁ u₂ : Response (P.G₀.order d) D) :
    let pkWord := encPKPayloadWord ⟨⟨P.G₀.encode d g₀, P.G₀.encode d h₀,
      List.ofFn fun i => P.G₀.encode d (h i)⟩, P.G₁.encode d pk⟩
    let forg : CredTwoTranscriptForgeryWord :=
      ⟨finsetToMask D, encodeDisclosedNats D disclosed,
       encodeCredCommitment P d comm,
       c₁.val, encodeCredResponse D u₁, c₂.val, encodeCredResponse D u₂⟩
    let w := SelectiveDisclosure.extract (toBBSParams P d r g₀ h₀ h) D
      (Function.Embedding.refl _) ⟨pk, disclosed⟩ comm c₁ u₁ c₂ u₂
    bbsCredExtractWord P d r pkWord forg =
      (encodeMsgVector w.messages,
        encSigPayloadWord ⟨P.G₀.encode d w.sig.A, w.sig.e.val, w.sig.s.val⟩) := by
  intro pkWord forg w
  let q := P.G₀.order d
  let u := SigmaProtocol.linearExtract (Function.Embedding.refl _) comm.blindedA comm.comm
    c₁ u₁ c₂ u₂
  have hinv : PrimeOrderGroupFamily.invModNat q
      (PrimeOrderGroupFamily.subModNat q c₁.val c₂.val) = ((c₁ - c₂)⁻¹).val := by
    rw [PrimeOrderGroupFamily.subModNat_cast,
      PrimeOrderGroupFamily.invModNat_zmod_val (P.G₀.prime_order d) (sub_ne_zero.mpr hc)]
  have hmul : ∀ a b : ZMod q,
      (PrimeOrderGroupFamily.invModNat q (PrimeOrderGroupFamily.subModNat q c₁.val c₂.val) *
        PrimeOrderGroupFamily.subModNat q a.val b.val) % q =
      ((c₁ - c₂)⁻¹ * (a - b)).val := fun a b => by
    rw [hinv, PrimeOrderGroupFamily.subModNat_cast, ZMod.val_mul]
  have haW : P.G₀.add (d, P.G₀.encode d comm.blindedA,
      P.G₀.smul (d, PrimeOrderGroupFamily.negModNat q u.r₂.val, P.G₀.encode d h₀)) =
      P.G₀.encode d w.sig.A := by
    simp only [P.G₀.smul_encode, PrimeOrderGroupFamily.negModNat_natCast, ZMod.natCast_zmod_val,
      neg_smul, P.G₀.add_encode, ← sub_eq_add_neg, w, SelectiveDisclosure.extract, toBBSParams, u]
  have hsNat : PrimeOrderGroupFamily.subModNat q u.s'.val ((u.r₂.val * u.e.val) % q) =
      w.sig.s.val := by
    rw [← ZMod.val_mul, PrimeOrderGroupFamily.subModNat_cast]
    rfl
  dsimp only [bbsCredExtractWord, bbsCredExtractBody, pkWord, forg]
  rw [pkPayloadDecoder.decode_enc]
  dsimp only [encodeCredCommitment]
  refine Prod.ext ?_ ?_
  · rw [hinv, assembleMsgNats_extract_eq D disclosed (c₁ - c₂)⁻¹ u₁ u₂]
    rfl
  · dsimp only [encodeCredResponse]
    rw [hmul u₁.e u₂.e, hmul u₁.r₂ u₂.r₂, hmul u₁.s' u₂.s']
    change encSigPayloadWord ⟨P.G₀.add (d, P.G₀.encode d comm.blindedA,
      P.G₀.smul (d, PrimeOrderGroupFamily.negModNat q u.r₂.val, P.G₀.encode d h₀)),
      u.e.val, PrimeOrderGroupFamily.subModNat q u.s'.val ((u.r₂.val * u.e.val) % q)⟩ = _
    rw [haW, hsNat]
    rfl

private theorem fresh_not_contains_extracted {q r : ℕ} (D : Finset (Fin r))
    (disclosed : ↥D → ZMod q) (m : Fin r → ZMod q)
    (hm : ∀ i : ↥D, m i.val = disclosed i) (queried : List (List Bool))
    (hfresh : bbsCredFresh r (finsetToMask D) (encodeDisclosedNats D disclosed) queried = true) :
    queried.contains (encodeMsgVector m) = false := by
  refine Bool.eq_false_iff.mpr fun hmem => ?_
  have hq := (List.all_eq_true.mp hfresh) (encodeMsgVector m) (List.elem_iff.mp hmem)
  dsimp only [encodeMsgVector] at hq
  rw [natListDecoder.decode_enc, Bool.not_eq_true'] at hq
  have hmatch : matchOnMask r (finsetToMask D) (encodeDisclosedNats D disclosed)
      (List.ofFn fun i : Fin r => (m i).val) = true :=
    (matchOnMask_eq_true_iff r _ _ _).mpr fun i hi => by
      rw [getD_finsetToMask D i.isLt, decide_eq_true_eq] at hi
      simpa [List.getD_eq_getElem?_getD, ← hm ⟨i, hi⟩] using
        getD_encodeDisclosedNats_of_mem D disclosed hi
  exact Bool.noConfusion (hmatch ▸ hq)

private theorem bbsCredTwoTranscriptUnforgeWin_implies_vectorWin (P : BiDecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r : ℕ) (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d)
    (pk : P.G₁.Carrier d) (forg : CredTwoTranscriptForgeryWord) (queried : List (List Bool)) :
    let pkWord := encPKPayloadWord ⟨⟨P.G₀.encode d g₀, P.G₀.encode d h₀,
      List.ofFn fun i => P.G₀.encode d (h i)⟩, P.G₁.encode d pk⟩
    bbsCredTwoTranscriptUnforgeWin P d r pkWord forg queried = true →
      let (msgWord, sigWord) := bbsCredExtractWord P.toPairingGroupFamily d r pkWord forg
      (isMsgVector (P.G₀.order d) r msgWord && !queried.contains msgWord &&
        bbsVectorVerify P d r pkWord msgWord sigWord) = true := by
  intro pkWord hwin
  simp only [bbsCredTwoTranscriptUnforgeWin, Bool.and_eq_true, bne_iff_ne] at hwin
  rcases hwin with ⟨⟨⟨hne, hfresh⟩, hv1⟩, hv2⟩
  obtain ⟨bA1, t1, c1, u1, hpkNe, hmask, hdisc, hcomm1, hc1, hz1, hacc1⟩ :=
    bbsCredVerifyTranscript_unpack P d r g₀ h₀ h pk _ _ _ _ _ hv1
  obtain ⟨bA2, t2, c2, u2, -, -, -, hcomm2, hc2, hz2, hacc2⟩ :=
    bbsCredVerifyTranscript_unpack P d r g₀ h₀ h pk _ _ _ _ _ hv2
  have hcommEq : (⟨bA1, t1⟩ : Commitment _ _) = ⟨bA2, t2⟩ := by
    have hce := hcomm1.symm.trans hcomm2
    simp only [encodeCredCommitment, CredCommitmentWord.mk.injEq] at hce
    exact Commitment.ext (P.G₀.encode_injective d hce.1) (P.GT.encode_injective d hce.2)
  cases hcommEq
  have hcne : c1 ≠ c2 := fun hEq => hne (by rw [hc1, hc2, hEq])
  let D := maskToFinset r forg.mask
  let disclosed : ↥D → ZMod (P.G₀.order d) := fun i => (forg.disclosedNats.getD i.val.val 0 : _)
  let params := toBBSParams P.toPairingGroupFamily d r g₀ h₀ h
  have hrel := sigmaProtocol_specialSoundness params D (Function.Embedding.refl _)
    ⟨pk, disclosed⟩ ⟨bA1, t1⟩ c1 u1 c2 u2 hcne hacc1 hacc2
  have hforgEq : forg = ⟨finsetToMask D, encodeDisclosedNats D disclosed,
      encodeCredCommitment P.toPairingGroupFamily d ⟨bA1, t1⟩,
      c1.val, encodeCredResponse D u1, c2.val, encodeCredResponse D u2⟩ :=
    CredTwoTranscriptForgeryWord.ext hmask hdisc hcomm1 hc1 hz1 hc2 hz2
  have hextr := bbsCredExtractWord_encode P.toPairingGroupFamily d r g₀ h₀ h pk D disclosed
    ⟨bA1, t1⟩ hcne u1 u2
  rw [← hforgEq] at hextr
  dsimp only
  rw [hextr]
  dsimp only
  let w := SelectiveDisclosure.extract params D (Function.Embedding.refl _)
    ⟨pk, disclosed⟩ ⟨bA1, t1⟩ c1 u1 c2 u2
  have hisM : isMsgVector (P.G₀.order d) r (encodeMsgVector w.messages) = true := by
    rw [isMsgVector_eq_isSome_decodeMsgVector, decodeMsgVector_encode]; rfl
  have hnotC : queried.contains (encodeMsgVector w.messages) = false :=
    fresh_not_contains_extracted D disclosed w.messages hrel.2 queried
      (hmask ▸ hdisc ▸ hfresh)
  have hvecV : bbsVectorVerify P d r pkWord (encodeMsgVector w.messages)
      (encSigPayloadWord ⟨P.G₀.encode d w.sig.A, w.sig.e.val, w.sig.s.val⟩) = true :=
    (bbsVectorVerify_encode_iff P d r g₀ h₀ h pk w.messages w.sig).mpr ⟨hpkNe, hrel.1⟩
  dsimp only [w, params] at hisM hnotC hvecV
  simp only [hisM, hnotC, hvecV, Bool.not_false, Bool.and_self]

/-- **Concrete fixed-group two-transcript reduction bound**: the probability that `adversary` wins
`bbsCredTwoTranscriptUnforgeFixed` is bounded above by the probability that
`bbsCredForgerToVectorForger` wins `bbsVectorEufCmaFixed`. -/
theorem bbsCredTwoTranscriptUnforgeFixed_mass_le (P : BiDecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r : ℕ) (adversary : CredTwoTranscriptForger) (n : ℕ) :
    (bbsCredTwoTranscriptUnforgeFixed P d r adversary n) true ≤
      (bbsVectorEufCmaFixed P d r
        (bbsCredForgerToVectorForger P.toPairingGroupFamily r adversary) n) true := by
  dsimp only [bbsCredTwoTranscriptUnforgeFixed, bbsVectorEufCmaFixed]
  rw [bbsVectorKeyGen_eval_eq, PMF.bind_map, PMF.bind_map, PMF.bind_apply, PMF.bind_apply]
  refine tsum_le_tsum fun zs => mul_le_mul_of_nonneg_left ?_ zero_le
  dsimp only [Function.comp_def, bbsCredForgerToVectorForger]
  rw [ProbOracleComp.runWith_map, PMF.map_comp, PMF.map_apply, PMF.map_apply]
  refine tsum_le_tsum fun p => ?_
  simp only [Function.comp_def, Prod.map, id_eq, bbsCredExtractOnInput_encode]
  set x : ZMod (P.G₀.order d) :=
    if (zs 2 : ZMod (P.G₀.order d)) = 0 then 1 else (zs 2 : ZMod (P.G₀.order d))
  split_ifs with hwin hvec
  · exact le_rfl
  · exact absurd (bbsCredTwoTranscriptUnforgeWin_implies_vectorWin P d r _ _ _ _ p.1 p.2
      hwin.symm).symm hvec
  · exact zero_le
  · exact le_rfl

/-- **Concrete setup-randomized two-transcript reduction bound**: for any group setup `setup` and
any adaptive two-transcript credential forger `adversary`, the winning mass in
`bbsCredTwoTranscriptUnforgeGame` is at most the winning mass of
`bbsCredForgerToVectorForger P.toPairingGroupFamily r adversary` in `bbsVectorEufCmaGame`. -/
theorem bbsCredTwoTranscriptUnforge_mass_le (P : BiDecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (r : ℕ) (adversary : CredTwoTranscriptForger) (n : ℕ) :
    (bbsCredTwoTranscriptUnforgeGame P setup r adversary n) true ≤
      (bbsVectorEufCmaGame P setup r
        (bbsCredForgerToVectorForger P.toPairingGroupFamily r adversary) n) true := by
  dsimp only [bbsCredTwoTranscriptUnforgeGame, bbsVectorEufCmaGame]
  rw [PMF.bind_apply, PMF.bind_apply]
  exact tsum_le_tsum fun d =>
    mul_le_mul_of_nonneg_left (bbsCredTwoTranscriptUnforgeFixed_mass_le P d r adversary n) zero_le

/-- Fixed-arity word-level adaptive **two-transcript (special-soundness)** selective-disclosure
anonymous-credential unforgeability under the library-novel predicate `BonehBoyenSig.QSDHHard`
(the extraction reduction and polynomial bounds depend on the fixed attribute arity `r`, so
uniformity over `r` is not claimed here): against any uniform strict oracle-PPT two-transcript
credential forger `adversary` receiving `(d, pkWord)` and querying the credential-issuance oracle
over `(ZMod (P.G₀.order d)) ^ r`, for any setup distribution `setup` with polynomially bounded
group descriptions, the probability of outputting a fresh two-transcript selective-disclosure
forgery on a common commitment is negligible. -/
theorem bbsCredTwoTranscriptUnforge_of_qsdhHard (P : BiDecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (r : ℕ)
    (hdescBound : ∃ upper : ℕ → ℕ, PolynomiallyBounded upper ∧
      ∀ n, ∀ d ∈ (setup n).support, (P.G₀.encDesc d).length ≤ upper n)
    (hHard : BonehBoyenSig.QSDHHard P.toPairingGroupFamily setup)
    (adversary : CredTwoTranscriptForger)
    (hadv : IsOraclePPT encCredTwoTranscriptForgeryWord adversary) :
    Negligible fun n =>
      Game.succProbability (bbsCredTwoTranscriptUnforgeGame P setup r adversary n) := by
  refine negligible_of_le
    (bbsVectorEufCma_of_qsdhHard P setup r hdescBound hHard
      (bbsCredForgerToVectorForger P.toPairingGroupFamily r adversary)
      (isOraclePPT_bbsCredForgerToVectorForger P.toPairingGroupFamily r adversary hadv))
    fun n => ENNReal.toNNReal_mono (PMF.apply_ne_top _ _)
      (bbsCredTwoTranscriptUnforge_mass_le P setup r adversary n)

/-! ### Checked forgery separation when the pairing equation is dropped (`adv = 1`) -/

/-- Pairing-dropped variant of `bbsCredTwoTranscriptUnforgeWin`: retains every structural,
canonicality, distinct-challenge, and freshness check while omitting `bbsCredPairingCheck`. -/
@[expose] def bbsCredTwoTranscriptUnforgeNoPairingWin (P : BiDecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r : ℕ) (pkWord : List Bool) (forg : CredTwoTranscriptForgeryWord)
    (queried : List (List Bool)) : Bool :=
  (forg.c₁Nat != forg.c₂Nat) &&
    bbsCredFresh r forg.mask forg.disclosedNats queried &&
    bbsCredTranscriptWellFormed P d r pkWord forg.mask forg.disclosedNats
      forg.comm forg.c₁Nat forg.z₁ &&
    bbsCredTranscriptWellFormed P d r pkWord forg.mask forg.disclosedNats
      forg.comm forg.c₂Nat forg.z₂

/-- Fixed-group two-transcript credential unforgeability game with `bbsCredPairingCheck` dropped. -/
@[expose] noncomputable def bbsCredTwoTranscriptUnforgeNoPairingFixed
    (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (adversary : CredTwoTranscriptForger) (n : ℕ) : Game :=
  (ProbComp.eval (bbsVectorKeyGen P.toDecodablePairingGroupFamily d r n)).bind
    fun (pkWord, skWord) =>
      (ProbOracleComp.runWith
        (fun req queried => ProbComp.eval
          (SignatureScheme.signingOracleOn (isMsgVector (P.G₀.order d) r)
            (bbsVectorSign P.toDecodablePairingGroupFamily n d r) skWord req queried))
        (adversary n (encProd P.G₀.encDesc encBits (d, pkWord))) []).map fun (forg, queried) =>
        bbsCredTwoTranscriptUnforgeNoPairingWin P d r pkWord forg queried

/-- Setup-randomized two-transcript credential unforgeability game with `bbsCredPairingCheck`
dropped. -/
@[expose] noncomputable def bbsCredTwoTranscriptUnforgeNoPairingGame
    (P : BiDecodablePairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc) (r : ℕ)
    (adversary : CredTwoTranscriptForger) (n : ℕ) : Game :=
  (setup n).bind fun d => bbsCredTwoTranscriptUnforgeNoPairingFixed P d r adversary n

/-- Zero-query uniform strict oracle-PPT two-transcript forger against
`bbsCredTwoTranscriptUnforgeNoPairingGame`: reads `g₀Word` from `pkWord` and emits two well-formed
transcripts with challenges `0 ≠ 1` and empty disclosed mask `D = ∅`. -/
@[expose] def bbsCredNoPairingForger (r : ℕ) : CredTwoTranscriptForger := fun _ inp =>
  let aW :=
    match pkPayloadDecoder.decode (dropDelimited inp) with
    | none => []
    | some pk => pk.triple.g₀Word
  let zeros := List.replicate r 0
  let resp : CredResponseWord := ⟨0, 0, 0, zeros⟩
  pure ⟨List.replicate r false, zeros, ⟨aW, []⟩, 0, resp, 1, resp⟩

/-- `bbsCredNoPairingForger` is uniformly strict oracle PPT. -/
theorem isOraclePPT_bbsCredNoPairingForger (r : ℕ) :
    IsOraclePPT encCredTwoTranscriptForgeryWord (bbsCredNoPairingForger r) := by
  have hforg : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        let aW :=
          match pkPayloadDecoder.decode (dropDelimited p.2) with
          | none => []
          | some pk => pk.triple.g₀Word
        let zeros := List.replicate r 0
        let resp : CredResponseWord := ⟨0, 0, 0, zeros⟩
        CredTwoTranscriptForgeryWord.mk (List.replicate r false) zeros ⟨aW, []⟩ 0 resp 1 resp)
      (encProd encUnary encBits) encCredTwoTranscriptForgeryWord := by
    have _ := Internal.DecoderWords.dropDelimited_degree.computableInPolyTime
    have _ := pkPayloadDecoder.computable
    realize_ppt
  exact hforg.isPPTOn.isOraclePPTOn

private theorem maskedZeroCheck_replicate_zero (wantTrue : Bool) :
    ∀ k : ℕ, maskedZeroCheck wantTrue k (List.replicate k false) (List.replicate k 0) = true
  | 0 => rfl
  | k + 1 => by
    simp [maskedZeroCheck, List.replicate_succ, maskedZeroCheck_replicate_zero wantTrue k]

/-- **Checked forgery attack (`adv = 1`)**: when `bbsCredPairingCheck` is dropped,
`bbsCredNoPairingForger r` wins `bbsCredTwoTranscriptUnforgeNoPairingGame` with exact probability
`1`. -/
theorem succProbability_bbsCredTwoTranscriptUnforgeNoPairingGame_eq_one
    (P : BiDecodablePairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc) (r n : ℕ) :
    Game.succProbability
        (bbsCredTwoTranscriptUnforgeNoPairingGame P setup r (bbsCredNoPairingForger r) n) = 1 := by
  have hpure : bbsCredTwoTranscriptUnforgeNoPairingGame P setup r (bbsCredNoPairingForger r) n =
      PMF.pure true := by
    refine PMF.bind_eq_pure_of_forall_mem_support fun d _ => ?_
    have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    have hqPos : 0 < P.G₀.order d := hprime.elim.pos
    have h1lt : 1 < P.G₀.order d := hprime.elim.one_lt
    dsimp only [bbsCredTwoTranscriptUnforgeNoPairingFixed]
    rw [bbsVectorKeyGen_eval_eq, PMF.bind_map]
    refine PMF.bind_eq_pure_of_forall_mem_support fun zs _ => ?_
    have his : ∀ x : P.G₀.Carrier d, P.isElem₀ (d, P.G₀.encode d x) = true :=
      fun x => P.toDecodableG₀.isElem_encode d x
    let x : ZMod (P.G₀.order d) :=
      if (zs 2 : ZMod (P.G₀.order d)) = 0 then 1 else (zs 2 : ZMod (P.G₀.order d))
    have hx0 : x ≠ 0 := by
      dsimp only [x]
      split_ifs with h0
      · exact one_ne_zero
      · exact h0
    have hpk0 : x • P.G₁.generator d ≠ 0 := fun h =>
      hx0 (P.G₁.toFamily.smul_generator_injective d (by simpa only [zero_smul] using h))
    have his₁ : P.isElem₁ (d, P.G₁.encode d (x • P.G₁.generator d)) = true :=
      P.G₁Dec.isElem_encode d _
    have hne₁ : (P.G₁.encode d (x • P.G₁.generator d) != P.G₁.encode d 0) = true :=
      bne_iff_ne.mpr ((P.G₁.encode_injective d).ne hpk0)
    have hallH : (List.ofFn fun i : Fin r =>
        P.G₀.encode d ((zs ⟨i.val + 3, by omega⟩ : ZMod (P.G₀.order d)) •
          P.G₀.generator d)).all (fun w => P.isElem₀ (d, w)) = true := by
      simp only [List.all_eq_true, List.mem_ofFn]
      rintro _ ⟨i, rfl⟩
      exact his _
    have hallZ : (List.replicate r 0).all (· < P.G₀.order d) = true := by
      simp [hqPos]
    dsimp only [x] at his₁ hne₁
    simp only [Function.comp_def, bbsCredNoPairingForger, dropDelimited_encProd_encBits,
      pkPayloadDecoder.decode_enc, ProbOracleComp.runWith_pure, PMF.map, PMF.pure_bind,
      bbsCredTwoTranscriptUnforgeNoPairingWin, bbsCredFresh, bbsCredTranscriptWellFormed,
      List.all_nil, his, his₁, hne₁, List.length_ofFn, beq_self_eq_true, hallH,
      List.length_replicate, hallZ, maskedZeroCheck_replicate_zero, hqPos, h1lt, decide_true,
      Bool.true_and]
    rfl
  simp [hpure, Game.succProbability]

/-- Pairing-check necessity refutation: `bbsCredTwoTranscriptUnforgeNoPairingGame` cannot be
asymptotically unforgeable against uniform strict oracle-PPT two-transcript credential forgers,
witnessed by `bbsCredNoPairingForger r`. -/
theorem not_bbsCredTwoTranscriptUnforgeNoPairing_negligible (P : BiDecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (r : ℕ) :
    ¬ ∀ adversary : CredTwoTranscriptForger,
      IsOraclePPT encCredTwoTranscriptForgeryWord adversary →
      Negligible fun n =>
        Game.succProbability
          (bbsCredTwoTranscriptUnforgeNoPairingGame P setup r adversary n) := by
  intro hunf
  have hneg := hunf (bbsCredNoPairingForger r) (isOraclePPT_bbsCredNoPairingForger r)
  exact not_negligible_const (c := 1) one_ne_zero <|
    hneg.congr fun n =>
      succProbability_bbsCredTwoTranscriptUnforgeNoPairingGame_eq_one P setup r n

end Cslib.Crypto.BBSPlusSig
