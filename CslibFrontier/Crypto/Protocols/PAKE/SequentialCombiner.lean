/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Foundations.Control.Monad.Memoize
public import CslibFrontier.Languages.Probabilistic.Oracle.Codec
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.CachedSampler
import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Passive Single-Session Security of the Sequential PAKE Combiner

Formalizes the abstract two-stage **Sequential PAKE Combiner** (`seqCombine S₁ S₂`) specified for
CPaceOQUAKE in `draft-vos-cfrg-pqpake.md` (commit `b07674277361`, §6.1, §7, §11.1–11.3, §A.5;
building on Hesse–Rosenberg, ePrint 2024/1621, locator not verified; Lyu–Liu, ePrint 2024/1630,
locator not verified; Vos et al., ePrint 2025/1343, locator not verified). Stage 1 outputs
`(th₁, key₁)`, `CombROQuery.eff` derives `eprs = H_eff(pw, th₁, key₁)` (§6.1, §7.2–7.4), Stage 2
runs on `eprs` to output `(th₂, key₂)`, and `CombROQuery.kdf` derives the final session key
`H_kdf(key₂, th₂, key₁)` (§7.2–7.4).

## Security model and scope

Proves **concrete single-session, passive real-vs-random key-indistinguishability and passive
transcript password-hiding bounds in the classical lazy ROM** against `q`-query adaptive
adversaries, together with **eager-ROM equivalences** (`seqCombineROMKeyIndGame_eq_combKeyIndGame`,
`seqCombineROMTranscriptGame_eq_combTranscriptGame`) showing that `combKeyIndGame` and
`combTranscriptGame` faithfully execute `seqCombine` whenever `S₁.Correct` holds, plus
**fixed-parameter strict-PPT efficiency certificates** (`IsPPTOn`, using `encUnit` for fixed `pw`
and `sampleOut`; family-level instantiation is tracked downstream) for `stage1Reduction`,
`stage2Reduction`, and `pwHidingStage1Reduction` on `OracleCodec.adapt`-wrapped `IsOraclePPTOn`
word adversaries.

Abstracts each stage's honest execution as a closed `ProbComp` (internal stage random oracles are
outside `CombROQuery`) and abstracts CPaceOQUAKE §7's `public_context2 = EncodePublicContext(sid =
th₁)` context chaining into the paired transcript `CombTranscript = (th₁, th₂)`. Active sessions,
multi-session UC security, Stage-2 computational password hiding, and QROM bounds (§11.2) remain
open.

## Main results

* `seqCombine_honest_correctness`: matching passwords yield equal transcripts and session keys.
* `seqCombineROMKeyIndGame_eq_combKeyIndGame`, `seqCombineROMTranscriptGame_eq_combTranscriptGame`:
  eager-ROM equivalence linking `seqCombine` to `combKeyIndGame` and `combTranscriptGame` under
  `S₁.Correct`.
* `seqCombine_adv_le_stage1`, `seqCombine_adv_le_stage2`, `seqCombine_passiveKeyInd_adv_le_min`:
  Stage-1-secure, Stage-2-secure (under known-password passive key indistinguishability), and
  combined `min` passive key-indistinguishability reductions with exact `q / |Kᵢ|` RO
  query-guessing loss (§A.5).
* `seqCombine_passwordHiding_of_stage1`, `parallelCombiner_leaks_if_stage2_leaks_pw`: sequential
  passive transcript password hiding from Stage 1 vs. failure of parallel composition
  (§7, §11.1, §11.3).
* `isPPTOn_stage1Reduction`, `isPPTOn_stage2Reduction`, `isPPTOn_pwHidingStage1Reduction`:
  fixed-parameter strict-PPT efficiency certificates for the three public reductions.

## References

* J. Vos, S. Jarecki, C. A. Wood, `draft-vos-cfrg-pqpake.md` (commit `b07674277361`),
  §6.1, §7 (§7.2–7.4), §11.1–11.3, §A.5.
* J. Hesse, M. Rosenberg, ePrint 2024/1621 (locator not verified); Y. Lyu, S. Liu, ePrint
  2024/1630 (locator not verified); J. Vos et al., ePrint 2025/1343 (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.PAKE

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Abstract PAKE stages, views, transcripts, and domain-separated RO queries -/

/-- Outcome of one two-party PAKE stage execution. -/
structure StageOutcome (T K : Type) where
  /-- Client transcript. -/
  clientTranscript : T
  /-- Server transcript. -/
  serverTranscript : T
  /-- Client session key. -/
  clientKey : K
  /-- Server session key. -/
  serverKey : K
  deriving DecidableEq

/-- Two-party symmetric PAKE stage specified by its honest probabilistic execution. -/
structure StagePAKE (PW T K : Type) where
  /-- Probabilistic execution on `(pwC, pwS)`. -/
  execute : PW → PW → ProbComp (StageOutcome T K)
/-- Public view handed to a passive key-indistinguishability distinguisher. -/
structure PAKEView (T K : Type) where
  /-- Observed session transcript. -/
  transcript : T
  /-- Candidate session key (real or uniform). -/
  key : K
  deriving DecidableEq
/-- Combined transcript of a two-stage PAKE combiner (`draft-vos-cfrg-pqpake.md`, §7). -/
structure CombTranscript (T₁ T₂ : Type) where
  /-- Stage 1 transcript. -/
  stage1 : T₁
  /-- Stage 2 transcript. -/
  stage2 : T₂
  deriving DecidableEq

section Encodings
variable {T K T₁ T₂ : Type}
/-- Framed tuple encoding of `StageOutcome T K`. -/
enc_structure encStageOutcome (encT : T ↪ List Bool) (encK : K ↪ List Bool) :
    StageOutcome T K where
  clientTranscript : encT, serverTranscript : encT, clientKey : encK, serverKey : encK
/-- Framed tuple encoding of `PAKEView T K`. -/
enc_structure encPAKEView (encT : T ↪ List Bool) (encK : K ↪ List Bool) : PAKEView T K where
  transcript : encT, key : encK
/-- Framed tuple encoding of `CombTranscript T₁ T₂`. -/
enc_structure encCombTranscript (encT₁ : T₁ ↪ List Bool) (encT₂ : T₂ ↪ List Bool) :
    CombTranscript T₁ T₂ where
  stage1 : encT₁, stage2 : encT₂
end Encodings

/-- Domain-separated RO query of the sequential PAKE combiner (§6.1, §7.2–7.4). -/
inductive CombROQuery (PW T₁ K₁ T₂ K₂ : Type) where
  /-- Effective-password derivation query `H_eff(pw, th₁, key₁)`. -/
  | eff (pw : PW) (th₁ : T₁) (key₁ : K₁)
  /-- Final session-key derivation query `H_kdf(key₂, th₂, key₁)`. -/
  | kdf (key₂ : K₂) (th₂ : T₂) (key₁ : K₁)
  deriving DecidableEq

/-- Equivalence between `CombROQuery` and the disjoint sum of its `eff` and `kdf` tuples. -/
@[expose] def CombROQuery.equivSum {PW T₁ K₁ T₂ K₂ : Type} :
    CombROQuery PW T₁ K₁ T₂ K₂ ≃ (PW × T₁ × K₁) ⊕ (K₂ × T₂ × K₁) where
  toFun
    | .eff pw th₁ k₁ => .inl (pw, th₁, k₁)
    | .kdf k₂ th₂ k₁ => .inr (k₂, th₂, k₁)
  invFun
    | .inl (pw, th₁, k₁) => .eff pw th₁ k₁
    | .inr (k₂, th₂, k₁) => .kdf k₂ th₂ k₁
  left_inv := by rintro (⟨_, _, _⟩ | ⟨_, _, _⟩) <;> rfl
  right_inv := by rintro (⟨_, _, _⟩ | ⟨_, _, _⟩) <;> rfl

/-- Finite enumeration of combiner RO queries. -/
instance CombROQuery.instFintype {PW T₁ K₁ T₂ K₂ : Type}
    [Fintype PW] [Fintype T₁] [Fintype K₁] [Fintype T₂] [Fintype K₂] :
    Fintype (CombROQuery PW T₁ K₁ T₂ K₂) :=
  Fintype.ofEquiv _ CombROQuery.equivSum.symm

namespace StagePAKE
variable {PW T K : Type}

/-- Honest-run correctness: matching passwords yield equal transcripts and session keys. -/
@[expose] def Correct (S : StagePAKE PW T K) : Prop :=
  ∀ pw, ∀ out ∈ (ProbComp.eval (S.execute pw pw)).support,
    out.clientTranscript = out.serverTranscript ∧ out.clientKey = out.serverKey

/-- Unconditional password hiding (§11.3): honest transcript law is independent of `pw`. -/
@[expose] def IsUnconditionallyPasswordHiding (S : StagePAKE PW T K) : Prop :=
  ∀ pw₁ pw₂,
    (ProbComp.eval (S.execute pw₁ pw₁)).map StageOutcome.clientTranscript =
      (ProbComp.eval (S.execute pw₂ pw₂)).map StageOutcome.clientTranscript

/-- Unconditional password hiding gives zero advantage to any transcript-only distinguisher. -/
theorem IsUnconditionallyPasswordHiding.transcript_advantage_eq_zero {S : StagePAKE PW T K}
    (hph : S.IsUnconditionallyPasswordHiding) (pw₁ pw₂ : PW) (D : T → Game) :
    Game.advantage
      ((ProbComp.eval (S.execute pw₁ pw₁)).bind fun out => D out.clientTranscript)
      ((ProbComp.eval (S.execute pw₂ pw₂)).bind fun out => D out.clientTranscript) = 0 := by
  have h (pw : PW) : ((ProbComp.eval (S.execute pw pw)).bind fun out => D out.clientTranscript) =
      ((ProbComp.eval (S.execute pw pw)).map StageOutcome.clientTranscript).bind D :=
    (PMF.bind_map _ _ _).symm
  rw [h pw₁, h pw₂, hph pw₁ pw₂, Game.advantage_self]

end StagePAKE

/-! ### 2. Combiners, games, and explicit lazy-memoization reductions -/

section CombinersAndGames
variable {PW T K T₁ K₁ KOut T₂ K₂ : Type}

/-- **Sequential PAKE combiner** (`draft-vos-cfrg-pqpake.md`, §7 CPaceOQUAKE). Abstracts §7's
`public_context2` chaining into paired transcripts `CombTranscript = (th₁, th₂)`. -/
@[expose] def seqCombine (S₁ : StagePAKE PW T₁ K₁) (S₂ : StagePAKE KOut T₂ K₂)
    (hEff : PW → T₁ → K₁ → KOut) (hKdf : K₂ → T₂ → K₁ → KOut) :
    StagePAKE PW (CombTranscript T₁ T₂) KOut where
  execute pwC pwS := do
    let out₁ ← S₁.execute pwC pwS
    let out₂ ← S₂.execute (hEff pwC out₁.clientTranscript out₁.clientKey)
      (hEff pwS out₁.serverTranscript out₁.serverKey)
    return ⟨⟨out₁.clientTranscript, out₂.clientTranscript⟩,
      ⟨out₁.serverTranscript, out₂.serverTranscript⟩,
      hKdf out₂.clientKey out₂.clientTranscript out₁.clientKey,
      hKdf out₂.serverKey out₂.serverTranscript out₁.serverKey⟩

/-- **Honest correctness of `seqCombine`**: Stage 1 and Stage 2 correctness imply agreement. -/
theorem seqCombine_honest_correctness {S₁ : StagePAKE PW T₁ K₁} {S₂ : StagePAKE KOut T₂ K₂}
    (h₁ : S₁.Correct) (h₂ : S₂.Correct) (hEff : PW → T₁ → K₁ → KOut)
    (hKdf : K₂ → T₂ → K₁ → KOut) : (seqCombine S₁ S₂ hEff hKdf).Correct := by
  intro pw out hout
  supp_cases hout [seqCombine] with ⟨out₁, hout₁, out₂, hout₂, rfl⟩
  obtain ⟨ht₁, hk₁⟩ := h₁ pw out₁ hout₁
  rw [ht₁, hk₁] at hout₂
  obtain ⟨ht₂, hk₂⟩ := h₂ (hEff pw out₁.serverTranscript out₁.serverKey) out₂ hout₂
  exact ⟨congrArg₂ CombTranscript.mk ht₁ ht₂, by rw [hk₁, ht₂, hk₂]⟩

/-- **Parallel PAKE combiner** (§7 & §11.1): runs both stages independently on `(pwC, pwS)`. -/
@[expose] def parallelCombine (S₁ : StagePAKE PW T₁ K₁) (S₂ : StagePAKE PW T₂ K₂)
    (hKdf : K₂ → T₂ → K₁ → KOut) : StagePAKE PW (CombTranscript T₁ T₂) KOut where
  execute pwC pwS := do
    let out₁ ← S₁.execute pwC pwS
    let out₂ ← S₂.execute pwC pwS
    return ⟨⟨out₁.clientTranscript, out₂.clientTranscript⟩,
      ⟨out₁.serverTranscript, out₂.serverTranscript⟩,
      hKdf out₂.clientKey out₂.clientTranscript out₁.clientKey,
      hKdf out₂.serverKey out₂.serverTranscript out₁.serverKey⟩

/-- Passive key-indistinguishability distinguisher against a single PAKE stage. -/
abbrev StageDistinguisher (T K : Type) : Type := PAKEView T K → ProbComp Bool
/-- Known-password passive key-indistinguishability distinguisher receiving `(pw, view)`. -/
abbrev PwStageDistinguisher (PW T K : Type) : Type := PW × PAKEView T K → ProbComp Bool
/-- Adaptive random-oracle distinguisher against `seqCombine`. -/
abbrev CombROAdversary (PW T₁ K₁ T₂ K₂ KOut : Type) : Type :=
  PAKEView (CombTranscript T₁ T₂) KOut →
    ProbOracleComp (fun _ : CombROQuery PW T₁ K₁ T₂ K₂ => KOut) Bool
/-- Adaptive random-oracle transcript distinguisher for password-hiding games. -/
abbrev CombTranscriptAdversary (PW T₁ K₁ T₂ K₂ KOut : Type) : Type :=
  CombTranscript T₁ T₂ → ProbOracleComp (fun _ : CombROQuery PW T₁ K₁ T₂ K₂ => KOut) Bool

/-- Single-stage real-vs-random session-key distinguishing game at password `pw`. -/
@[expose] noncomputable def pakeKeyIndGame [Fintype K] [Nonempty K]
    (S : StagePAKE PW T K) (pw : PW) (A : StageDistinguisher T K) (ideal : Bool) : Game :=
  (ProbComp.eval (S.execute pw pw)).bind fun out =>
    if ideal then
      (PMF.uniformOfFintype K).bind fun kRand => ProbComp.eval (A ⟨out.clientTranscript, kRand⟩)
    else ProbComp.eval (A ⟨out.clientTranscript, out.clientKey⟩)
/-- Single-stage real-vs-random key-indistinguishability advantage at password `pw`. -/
@[expose] noncomputable def pakeKeyIndAdv [Fintype K] [Nonempty K]
    (S : StagePAKE PW T K) (pw : PW) (A : StageDistinguisher T K) : ℝ≥0 :=
  Game.advantage (pakeKeyIndGame S pw A false) (pakeKeyIndGame S pw A true)
/-- Known-password random-password passive key-indistinguishability game (passive forward secrecy):
draws `pw ← pwDist` and hands `(pw, view)` to `A`. -/
@[expose] noncomputable def pakeRandPwKeyIndGame [Fintype K] [Nonempty K]
    (S : StagePAKE PW T K) (pwDist : PMF PW) (A : PwStageDistinguisher PW T K)
    (ideal : Bool) : Game :=
  pwDist.bind fun pw => pakeKeyIndGame S pw (fun v => A (pw, v)) ideal
/-- Distinguishing advantage in the known-password game `pakeRandPwKeyIndGame`. -/
@[expose] noncomputable def pakeRandPwKeyIndAdv [Fintype K] [Nonempty K]
    (S : StagePAKE PW T K) (pwDist : PMF PW) (A : PwStageDistinguisher PW T K) : ℝ≥0 :=
  Game.advantage (pakeRandPwKeyIndGame S pwDist A false) (pakeRandPwKeyIndGame S pwDist A true)

/-- Any uniform per-password advantage bound transfers directly to `pakeRandPwKeyIndAdv`. -/
theorem pakeRandPwKeyIndAdv_le_of_forall [Fintype K] [Nonempty K]
    (S : StagePAKE PW T K) (pwDist : PMF PW) (A : PwStageDistinguisher PW T K) {ε : ℝ≥0}
    (h : ∀ pw ∈ pwDist.support, pakeKeyIndAdv S pw (fun v => A (pw, v)) ≤ ε) :
    pakeRandPwKeyIndAdv S pwDist A ≤ ε :=
  Game.advantage_bind_le_of_support pwDist _ _ h

/-- Initial RO cache for `combKeyIndGame`: programs `H_eff`, plus `H_kdf` iff `ideal = false`. -/
@[expose] def combInitCache (pw : PW) (th₁ : T₁) (key₁ : K₁) (eprs : KOut)
    (key₂ : K₂) (th₂ : T₂) (kChallenge : KOut) (ideal : Bool) :
    List (CombROQuery PW T₁ K₁ T₂ K₂ × KOut) :=
  if ideal then [(.eff pw th₁ key₁, eprs)]
  else [(.kdf key₂ th₂ key₁, kChallenge), (.eff pw th₁ key₁, eprs)]

/-- In the ideal world (`ideal = true`), `combInitCache` programs only `H_eff`. -/
@[simp, scoped grind =]
theorem combInitCache_true (pw : PW) (th₁ : T₁) (key₁ : K₁) (eprs : KOut)
    (key₂ : K₂) (th₂ : T₂) (kChallenge : KOut) :
    combInitCache pw th₁ key₁ eprs key₂ th₂ kChallenge true = [(.eff pw th₁ key₁, eprs)] := rfl
/-- In the real world (`ideal = false`), `combInitCache` programs both `H_kdf` and `H_eff`. -/
@[simp, scoped grind =]
theorem combInitCache_false (pw : PW) (th₁ : T₁) (key₁ : K₁) (eprs : KOut)
    (key₂ : K₂) (th₂ : T₂) (kChallenge : KOut) :
    combInitCache pw th₁ key₁ eprs key₂ th₂ kChallenge false =
      [(.kdf key₂ th₂ key₁, kChallenge), (.eff pw th₁ key₁, eprs)] := rfl

section DecQueries
variable [DecidableEq PW] [DecidableEq T₁] [DecidableEq K₁] [DecidableEq T₂] [DecidableEq K₂]

/-- Run a combiner RO computation against lazy memoization of `sampleOut` from `cache`. -/
@[expose] def runCombRO (sampleOut : ProbComp KOut)
    (prog : ProbOracleComp (fun _ : CombROQuery PW T₁ K₁ T₂ K₂ => KOut) Bool)
    (cache : List (CombROQuery PW T₁ K₁ T₂ K₂ × KOut)) : ProbComp Bool :=
  Prod.fst <$> ((prog.runState (Cslib.memoize fun _ => sampleOut)).run cache)

private def stage1BitReduction (S₂ : StagePAKE KOut T₂ K₂) (sampleOut : ProbComp KOut)
    (pw : PW) (A : CombROAdversary PW T₁ K₁ T₂ K₂ KOut) (ideal : Bool) :
    StageDistinguisher T₁ K₁ :=
  fun view => do
    let eprs ← sampleOut
    let out₂ ← S₂.execute eprs eprs
    let kChal ← sampleOut
    runCombRO sampleOut (A ⟨⟨view.transcript, out₂.clientTranscript⟩, kChal⟩)
      (combInitCache pw view.transcript view.key eprs out₂.clientKey out₂.clientTranscript kChal
        ideal)

/-- Single hidden-bit Stage-1 reduction for `seqCombine`. -/
@[expose] noncomputable def stage1Reduction (S₂ : StagePAKE KOut T₂ K₂) (sampleOut : ProbComp KOut)
    (pw : PW) (A : CombROAdversary PW T₁ K₁ T₂ K₂ KOut) : StageDistinguisher T₁ K₁ :=
  fun view => do
    let bit ← ProbComp.uniform Bool
    let eprs ← sampleOut
    let out₂ ← S₂.execute eprs eprs
    let kChal ← sampleOut
    let guess ← runCombRO sampleOut (A ⟨⟨view.transcript, out₂.clientTranscript⟩, kChal⟩)
      (combInitCache pw view.transcript view.key eprs out₂.clientKey out₂.clientTranscript kChal
        bit)
    return guess ^^ bit

/-- Stage-2 reduction for `seqCombine` given `(eprs, ⟨th₂, k₂⟩)`. -/
@[expose] def stage2Reduction (S₁ : StagePAKE PW T₁ K₁) (sampleOut : ProbComp KOut)
    (pw : PW) (A : CombROAdversary PW T₁ K₁ T₂ K₂ KOut) : PwStageDistinguisher KOut T₂ K₂ :=
  fun input => do
    let out₁ ← S₁.execute pw pw
    let kChal ← sampleOut
    runCombRO sampleOut (A ⟨⟨out₁.clientTranscript, input.2.transcript⟩, kChal⟩)
      (combInitCache pw out₁.clientTranscript out₁.clientKey input.1
        input.2.key input.2.transcript kChal false)

/-- Stage-1 reduction for passive transcript password hiding of `seqCombine`. -/
@[expose] def pwHidingStage1Reduction (S₂ : StagePAKE KOut T₂ K₂) (sampleOut : ProbComp KOut)
    (pw : PW) (A : CombTranscriptAdversary PW T₁ K₁ T₂ K₂ KOut) : StageDistinguisher T₁ K₁ :=
  fun view => do
    let eprs ← sampleOut
    let out₂ ← S₂.execute eprs eprs
    runCombRO sampleOut (A ⟨view.transcript, out₂.clientTranscript⟩)
      [(.eff pw view.transcript view.key, eprs)]

variable [Fintype KOut] [Nonempty KOut]

/-- Lazy random-oracle passive key-indistinguishability game for `seqCombine S₁ S₂` (§7, §A.5).
Faithfully represents eager-ROM execution of `seqCombine` whenever `S₁.Correct` holds
(`seqCombineROMKeyIndGame_eq_combKeyIndGame`). -/
@[expose] noncomputable def combKeyIndGame (S₁ : StagePAKE PW T₁ K₁) (S₂ : StagePAKE KOut T₂ K₂)
    (pw : PW) (A : CombROAdversary PW T₁ K₁ T₂ K₂ KOut) (ideal : Bool) : Game :=
  (ProbComp.eval (S₁.execute pw pw)).bind fun out₁ => (PMF.uniformOfFintype KOut).bind fun eprs =>
    (ProbComp.eval (S₂.execute eprs eprs)).bind fun out₂ =>
      (PMF.uniformOfFintype KOut).bind fun kChal =>
        (ProbOracleComp.runWith (Cslib.memoize fun _ => PMF.uniformOfFintype KOut)
          (A ⟨⟨out₁.clientTranscript, out₂.clientTranscript⟩, kChal⟩)
          (combInitCache pw out₁.clientTranscript out₁.clientKey eprs
            out₂.clientKey out₂.clientTranscript kChal ideal)).map Prod.fst

/-- Passive key-indistinguishability advantage of `A` against `seqCombine S₁ S₂` in the lazy ROM.
-/
@[expose] noncomputable def combKeyIndAdv (S₁ : StagePAKE PW T₁ K₁) (S₂ : StagePAKE KOut T₂ K₂)
    (pw : PW) (A : CombROAdversary PW T₁ K₁ T₂ K₂ KOut) : ℝ≥0 :=
  Game.advantage (combKeyIndGame S₁ S₂ pw A false) (combKeyIndGame S₁ S₂ pw A true)

/-- Passive transcript password-hiding game for `seqCombine S₁ S₂` in the lazy ROM. Faithfully
represents eager-ROM execution of `seqCombine` whenever `S₁.Correct` holds
(`seqCombineROMTranscriptGame_eq_combTranscriptGame`). -/
@[expose] noncomputable def combTranscriptGame (S₁ : StagePAKE PW T₁ K₁) (S₂ : StagePAKE KOut T₂ K₂)
    (pw : PW) (A : CombTranscriptAdversary PW T₁ K₁ T₂ K₂ KOut) : Game :=
  (ProbComp.eval (S₁.execute pw pw)).bind fun out₁ => (PMF.uniformOfFintype KOut).bind fun eprs =>
    (ProbComp.eval (S₂.execute eprs eprs)).bind fun out₂ =>
      (ProbOracleComp.runWith (Cslib.memoize fun _ => PMF.uniformOfFintype KOut)
        (A ⟨out₁.clientTranscript, out₂.clientTranscript⟩)
        [(.eff pw out₁.clientTranscript out₁.clientKey, eprs)]).map Prod.fst

/-- Eager random-oracle passive key-indistinguishability game directly executing `seqCombine S₁ S₂`
with a uniformly sampled random oracle `f : CombROQuery PW T₁ K₁ T₂ K₂ → KOut` (§7, §11.1). -/
@[expose] noncomputable def seqCombineROMKeyIndGame
    [Fintype PW] [Fintype T₁] [Fintype K₁] [Fintype T₂] [Fintype K₂]
    (S₁ : StagePAKE PW T₁ K₁) (S₂ : StagePAKE KOut T₂ K₂)
    (pw : PW) (A : CombROAdversary PW T₁ K₁ T₂ K₂ KOut) (ideal : Bool) : Game :=
  (PMF.uniformOfFintype (CombROQuery PW T₁ K₁ T₂ K₂ → KOut)).bind fun f =>
    (ProbComp.eval ((seqCombine S₁ S₂ (fun p th₁ k₁ => f (.eff p th₁ k₁))
      (fun k₂ th₂ k₁ => f (.kdf k₂ th₂ k₁))).execute pw pw)).bind fun out =>
      if ideal then
        (PMF.uniformOfFintype KOut).bind fun kRand =>
          OracleComp.interpret
            (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (f q)))
            (A ⟨out.clientTranscript, kRand⟩)
      else
        OracleComp.interpret
          (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (f q)))
          (A ⟨out.clientTranscript, out.clientKey⟩)

/-- Eager random-oracle passive transcript password-hiding game executing `seqCombine S₁ S₂`
directly with a uniformly sampled random oracle `f : CombROQuery PW T₁ K₁ T₂ K₂ → KOut` (§7, §11.3).
-/
@[expose] noncomputable def seqCombineROMTranscriptGame
    [Fintype PW] [Fintype T₁] [Fintype K₁] [Fintype T₂] [Fintype K₂]
    (S₁ : StagePAKE PW T₁ K₁) (S₂ : StagePAKE KOut T₂ K₂)
    (pw : PW) (A : CombTranscriptAdversary PW T₁ K₁ T₂ K₂ KOut) : Game :=
  (PMF.uniformOfFintype (CombROQuery PW T₁ K₁ T₂ K₂ → KOut)).bind fun f =>
    (ProbComp.eval ((seqCombine S₁ S₂ (fun p th₁ k₁ => f (.eff p th₁ k₁))
      (fun k₂ th₂ k₁ => f (.kdf k₂ th₂ k₁))).execute pw pw)).bind fun out =>
      OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (f q)))
        (A out.clientTranscript)

end DecQueries
end CombinersAndGames

/-! ### 3. Lazy-memoization bridges and two-cache query-guessing lemma -/

section CoreLemmas
variable {PW T₁ K₁ KOut T₂ K₂ : Type}

private abbrev ROCache (Q V : Type) := RandomOracle.Cache (fun _ : Q => V)
private abbrev AgreeOff {Q V β : Type} (S : β → Set Q) (w : β → ℝ≥0∞)
    (b : β → ROCache Q V) (b₀ : ROCache Q V) : Prop :=
  ∀ a, w a ≠ 0 → ∀ q, q ∉ S a → b a q = b₀ q
private abbrev HitBound {Q β : Type} (S : β → Set Q) (w : β → ℝ≥0∞) (ε : ℝ≥0∞) : Prop :=
  ∀ q, (∑' a, Set.indicator {a | q ∈ S a} w a) ≤ ε

section CombBridges
variable [Fintype KOut] [Nonempty KOut]
private noncomputable def combBind3 (S₁ : StagePAKE PW T₁ K₁) (S₂ : StagePAKE KOut T₂ K₂)
    (pw : PW) (f : StageOutcome T₁ K₁ → KOut → StageOutcome T₂ K₂ → Game) : Game :=
  (ProbComp.eval (S₁.execute pw pw)).bind fun out₁ => (PMF.uniformOfFintype KOut).bind fun eprs =>
    (ProbComp.eval (S₂.execute eprs eprs)).bind fun out₂ => f out₁ eprs out₂
private theorem advantage_combBind3_le (S₁ : StagePAKE PW T₁ K₁) (S₂ : StagePAKE KOut T₂ K₂)
    (pw : PW) (f g : StageOutcome T₁ K₁ → KOut → StageOutcome T₂ K₂ → Game) {ε : ℝ≥0}
    (h : ∀ o₁ e o₂, Game.advantage (f o₁ e o₂) (g o₁ e o₂) ≤ ε) :
    Game.advantage (combBind3 S₁ S₂ pw f) (combBind3 S₁ S₂ pw g) ≤ ε := by
  unfold combBind3
  peel_binds
  exact h _ _ _
variable [DecidableEq PW] [DecidableEq T₁] [DecidableEq K₁] [DecidableEq T₂] [DecidableEq K₂]
private noncomputable def combRunAns
    (prog : ProbOracleComp (fun _ : CombROQuery PW T₁ K₁ T₂ K₂ => KOut) Bool)
    (cache : ROCache (CombROQuery PW T₁ K₁ T₂ K₂) KOut) : Game :=
  (ProbOracleComp.runWith (RandomOracle.answer fun _ => PMF.uniformOfFintype KOut)
    prog cache).map Prod.fst

private theorem eval_runCombRO {sampleOut : ProbComp KOut}
    (hsample : ProbComp.eval sampleOut = PMF.uniformOfFintype KOut)
    (prog : ProbOracleComp (fun _ : CombROQuery PW T₁ K₁ T₂ K₂ => KOut) Bool)
    (cache : List (CombROQuery PW T₁ K₁ T₂ K₂ × KOut)) :
    ProbComp.eval (runCombRO sampleOut prog cache) =
      (ProbOracleComp.runWith (Cslib.memoize fun _ => PMF.uniformOfFintype KOut) prog cache).map
        Prod.fst := by
  simp only [runCombRO, ProbComp.eval_map, ProbOracleComp.eval_runState]
  refine congrArg (PMF.map Prod.fst) (congrArg (fun h => ProbOracleComp.runWith h prog cache)
    (funext fun (_ : CombROQuery PW T₁ K₁ T₂ K₂) => funext fun _ => by
      simp only [ProbComp.eval_memoize, hsample]))

private theorem runWith_memoize_eq_combRunAns
    (prog : ProbOracleComp (fun _ : CombROQuery PW T₁ K₁ T₂ K₂ => KOut) Bool)
    (cache : List (CombROQuery PW T₁ K₁ T₂ K₂ × KOut)) :
    (ProbOracleComp.runWith (Cslib.memoize fun _ => PMF.uniformOfFintype KOut) prog cache).map
        Prod.fst = combRunAns prog (RandomOracle.ofList cache) := by
  simpa only [combRunAns, PMF.map_comp, Function.comp_def] using
    congrArg (PMF.map Prod.fst) (RandomOracle.run_interpret_memoize_prob _ prog cache)

private theorem combRunAns_eq_complete
    [Fintype PW] [Fintype T₁] [Fintype K₁] [Fintype T₂] [Fintype K₂]
    (prog : ProbOracleComp (fun _ : CombROQuery PW T₁ K₁ T₂ K₂ => KOut) Bool)
    (cache : ROCache (CombROQuery PW T₁ K₁ T₂ K₂) KOut) :
    (RandomOracle.complete (fun _ => PMF.uniformOfFintype KOut) cache).bind (fun f =>
      OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (f q)))
        prog) = combRunAns prog cache := by
  have h := congrArg (PMF.map Prod.fst)
    (RandomOracle.run_interpret_answer_complete_prob
      (fun _ : CombROQuery PW T₁ K₁ T₂ K₂ => PMF.uniformOfFintype KOut) prog cache)
  have hlhs : ((ProbOracleComp.runWith (RandomOracle.answer fun _ => PMF.uniformOfFintype KOut)
        prog cache).bind fun p =>
        (RandomOracle.complete (fun _ => PMF.uniformOfFintype KOut) p.2).map (p.1, ·)).map
        Prod.fst = combRunAns prog cache := by
    rw [PMF.map_bind, combRunAns, PMF.map]
    exact congrArg (PMF.bind _) (funext fun ⟨res, c'⟩ => by
      rw [PMF.map_comp, PMF.map]
      dsimp only [Function.comp_def]
      exact PMF.bind_const _ _)
  have hrhs : ((RandomOracle.complete (fun _ => PMF.uniformOfFintype KOut) cache).bind fun f =>
        (OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
          (fun q => PMF.pure (f q))) prog).map (·, f)).map Prod.fst =
      (RandomOracle.complete (fun _ => PMF.uniformOfFintype KOut) cache).bind fun f =>
        OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
          (fun q => PMF.pure (f q))) prog := by
    rw [PMF.map_bind]
    exact congrArg (PMF.bind _) (funext fun f => by
      rw [PMF.map_comp]
      exact PMF.map_id _)
  simpa only [pmf_norm, hlhs, hrhs] using h.symm

private theorem seqCombineROM_peel_eff
    [Fintype PW] [Fintype T₁] [Fintype K₁] [Fintype T₂] [Fintype K₂]
    (S₁ : StagePAKE PW T₁ K₁) (S₂ : StagePAKE KOut T₂ K₂) (h₁ : S₁.Correct) (pw : PW)
    (G : StageOutcome (CombTranscript T₁ T₂) KOut →
      (CombROQuery PW T₁ K₁ T₂ K₂ → KOut) → Game) :
    ((PMF.uniformOfFintype (CombROQuery PW T₁ K₁ T₂ K₂ → KOut)).bind fun f =>
      (ProbComp.eval ((seqCombine S₁ S₂ (fun p th₁ k₁ => f (.eff p th₁ k₁))
        (fun k₂ th₂ k₁ => f (.kdf k₂ th₂ k₁))).execute pw pw)).bind fun out => G out f) =
      combBind3 S₁ S₂ pw fun out₁ eprs out₂ =>
        (RandomOracle.complete (fun _ => PMF.uniformOfFintype KOut)
          (RandomOracle.ofList [(.eff pw out₁.clientTranscript out₁.clientKey, eprs)])).bind
          fun f => G ⟨⟨out₁.clientTranscript, out₂.clientTranscript⟩,
            ⟨out₁.serverTranscript, out₂.serverTranscript⟩,
            f (.kdf out₂.clientKey out₂.clientTranscript out₁.clientKey),
            f (.kdf out₂.serverKey out₂.serverTranscript out₁.serverKey)⟩ f := by
  let d : CombROQuery PW T₁ K₁ T₂ K₂ → PMF KOut := fun _ => PMF.uniformOfFintype KOut
  have hcomp : PMF.uniformOfFintype (CombROQuery PW T₁ K₁ T₂ K₂ → KOut) =
      RandomOracle.complete d (fun _ => none) := by
    simp only [RandomOracle.complete, Option.elim_none, d, PMF.pi_uniformOfFintype]
  simp only [seqCombine, combBind3, pmf_norm, hcomp]
  rw [PMF.bind_comm]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun out₁ hout₁ => ?_
  obtain ⟨ht₁, hk₁⟩ := h₁ pw out₁ hout₁
  let qEff : CombROQuery PW T₁ K₁ T₂ K₂ := .eff pw out₁.clientTranscript out₁.clientKey
  have heq1 : (RandomOracle.complete d (fun _ => none)).bind (fun f =>
        (ProbComp.eval (S₂.execute (f qEff)
          (f (.eff pw out₁.serverTranscript out₁.serverKey)))).bind
          fun out₂ => G ⟨⟨out₁.clientTranscript, out₂.clientTranscript⟩,
            ⟨out₁.serverTranscript, out₂.serverTranscript⟩,
            f (.kdf out₂.clientKey out₂.clientTranscript out₁.clientKey),
            f (.kdf out₂.serverKey out₂.serverTranscript out₁.serverKey)⟩ f) =
      (RandomOracle.complete d (fun _ => none)).bind (fun f =>
        (ProbComp.eval (S₂.execute (f qEff) (f qEff))).bind fun out₂ =>
          G ⟨⟨out₁.clientTranscript, out₂.clientTranscript⟩,
            ⟨out₁.serverTranscript, out₂.serverTranscript⟩,
            f (.kdf out₂.clientKey out₂.clientTranscript out₁.clientKey),
            f (.kdf out₂.serverKey out₂.serverTranscript out₁.serverKey)⟩ f) := by
    refine congrArg (PMF.bind _) (funext fun f => ?_)
    rw [← ht₁, ← hk₁]
  rw [heq1, ← RandomOracle.answer_bind_complete d (fun _ => none) qEff
    (fun x f => (ProbComp.eval (S₂.execute x.1 x.1)).bind fun out₂ =>
      G ⟨⟨out₁.clientTranscript, out₂.clientTranscript⟩,
        ⟨out₁.serverTranscript, out₂.serverTranscript⟩,
        f (.kdf out₂.clientKey out₂.clientTranscript out₁.clientKey),
        f (.kdf out₂.serverKey out₂.serverTranscript out₁.serverKey)⟩ f) (fun _ _ _ => rfl)]
  rw [RandomOracle.answer_of_none d (fun _ => none) qEff rfl, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun eprs => ?_)
  dsimp only [Function.comp_def]
  rw [← RandomOracle.ofList_nil, ← RandomOracle.ofList_cons, PMF.bind_comm]

/-- **Eager-to-lazy ROM bridge for `seqCombine` key indistinguishability** (§7, §11.1): under
Stage-1 honest correctness `S₁.Correct`, directly executing `seqCombine S₁ S₂` against a uniformly
sampled random oracle yields the exact distribution of `combKeyIndGame S₁ S₂ pw A ideal`. -/
theorem seqCombineROMKeyIndGame_eq_combKeyIndGame
    [Fintype PW] [Fintype T₁] [Fintype K₁] [Fintype T₂] [Fintype K₂]
    (S₁ : StagePAKE PW T₁ K₁) (S₂ : StagePAKE KOut T₂ K₂) (h₁ : S₁.Correct)
    (pw : PW) (A : CombROAdversary PW T₁ K₁ T₂ K₂ KOut) (ideal : Bool) :
    seqCombineROMKeyIndGame S₁ S₂ pw A ideal = combKeyIndGame S₁ S₂ pw A ideal := by
  let d : CombROQuery PW T₁ K₁ T₂ K₂ → PMF KOut := fun _ => PMF.uniformOfFintype KOut
  rw [seqCombineROMKeyIndGame, seqCombineROM_peel_eff S₁ S₂ h₁ pw]
  unfold combKeyIndGame combBind3
  refine congrArg (PMF.bind _) (funext fun out₁ =>
    congrArg (PMF.bind _) (funext fun eprs => congrArg (PMF.bind _) (funext fun out₂ => ?_)))
  cases ideal with
  | true =>
    simp only [↓reduceIte, combInitCache_true]
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun kRand => ?_)
    rw [combRunAns_eq_complete, ← runWith_memoize_eq_combRunAns]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, combInitCache_false]
    let c₁ : ROCache (CombROQuery PW T₁ K₁ T₂ K₂) KOut :=
      RandomOracle.ofList [(.eff pw out₁.clientTranscript out₁.clientKey, eprs)]
    let qKdf : CombROQuery PW T₁ K₁ T₂ K₂ :=
      .kdf out₂.clientKey out₂.clientTranscript out₁.clientKey
    have hnone : c₁ qKdf = none := by simp [c₁, qKdf, RandomOracle.ofList]
    rw [← RandomOracle.answer_bind_complete d c₁ qKdf (fun x f =>
      OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (f q)))
        (A ⟨⟨out₁.clientTranscript, out₂.clientTranscript⟩, x.1⟩)) (fun _ _ _ => rfl)]
    rw [RandomOracle.answer_of_none d c₁ qKdf hnone, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun kChal => ?_)
    dsimp only [Function.comp_def, c₁]
    rw [← RandomOracle.ofList_cons, combRunAns_eq_complete, ← runWith_memoize_eq_combRunAns]

/-- **Eager-to-lazy ROM bridge for `seqCombine` transcript password hiding** (§7, §11.3): under
Stage-1 honest correctness `S₁.Correct`, directly executing `seqCombine S₁ S₂` against a uniformly
sampled random oracle yields the exact distribution of `combTranscriptGame S₁ S₂ pw A`. -/
theorem seqCombineROMTranscriptGame_eq_combTranscriptGame
    [Fintype PW] [Fintype T₁] [Fintype K₁] [Fintype T₂] [Fintype K₂]
    (S₁ : StagePAKE PW T₁ K₁) (S₂ : StagePAKE KOut T₂ K₂) (h₁ : S₁.Correct)
    (pw : PW) (A : CombTranscriptAdversary PW T₁ K₁ T₂ K₂ KOut) :
    seqCombineROMTranscriptGame S₁ S₂ pw A = combTranscriptGame S₁ S₂ pw A := by
  rw [seqCombineROMTranscriptGame, seqCombineROM_peel_eff S₁ S₂ h₁ pw]
  unfold combTranscriptGame combBind3
  refine congrArg (PMF.bind _) (funext fun out₁ =>
    congrArg (PMF.bind _) (funext fun eprs => congrArg (PMF.bind _) (funext fun out₂ => ?_)))
  dsimp only
  rw [combRunAns_eq_complete, ← runWith_memoize_eq_combRunAns]

end CombBridges

private theorem uniform_hit_le {α : Type} [Fintype α] [Nonempty α] {P : α → Prop} (a₀ : α)
    (h : ∀ a, P a → a = a₀) :
    (PMF.uniformOfFintype α).toOuterMeasure {a | P a} ≤ (Fintype.card α : ℝ≥0∞)⁻¹ := by
  refine ((PMF.uniformOfFintype α).toOuterMeasure.mono (s₂ := {a₀}) fun a ha => h a ha).trans ?_
  simpa [PMF.uniformOfFintype_apply] using
    (PMF.toOuterMeasure_apply_singleton (PMF.uniformOfFintype α) a₀).le

private theorem tsum_mul_tsum_comm {α β : Type} (w : α → ℝ≥0∞) (d : β → ℝ≥0∞) (f : α → β → ℝ≥0∞) :
    (∑' a, w a * ∑' b, d b * f a b) = ∑' b, d b * ∑' a, w a * f a b := by
  have h (a : α) : w a * ∑' b, d b * f a b = ∑' b, d b * (w a * f a b) := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun _ => mul_left_comm ..
  simp_rw [h]
  rw [tsum_comm]
  exact tsum_congr fun _ => ENNReal.tsum_mul_left

section RoPair
variable {Q V β : Type} [DecidableEq Q] (dist : Q → PMF V) (S : β → Set Q) (ε : ℝ≥0∞)

private noncomputable def roProb (prog : ProbOracleComp (fun _ : Q => V) Bool)
    (c : ROCache Q V) : ℝ≥0∞ :=
  ((ProbOracleComp.runWith (RandomOracle.answer dist) prog c).map Prod.fst) true
private noncomputable def roReply (req : Q) (c : ROCache Q V) : PMF V :=
  match c req with | some v => PMF.pure v | none => dist req
private def roNext (req : Q) (c : ROCache Q V) (v : V) : ROCache Q V :=
  match c req with | some _ => c | none => Function.update c req (some v)

private theorem roProb_query (req : Q) (cont : V → ProbOracleComp (fun _ : Q => V) Bool)
    (c : ROCache Q V) :
    roProb dist (OracleComp.query (Sum.inr req) >>= cont) c =
      ∑' v, roReply dist req c v * roProb dist (cont v) (roNext req c v) := by
  simp only [roProb, roReply, roNext, ProbOracleComp.runWith_eq_run_interpret, interp_norm]
  cases h : c req with
  | some v₀ =>
    have hbind := PMF.bind_apply (PMF.pure v₀)
      (fun v => (ProbOracleComp.runWith (RandomOracle.answer dist) (cont v) c).map Prod.fst) true
    rw [PMF.pure_bind] at hbind
    simpa only [StateT.run, RandomOracle.answer_of_some dist c req v₀ h,
      ProbOracleComp.runWith_eq_run_interpret, pmf_norm] using hbind
  | none =>
    simp only [StateT.run, RandomOracle.answer_of_none dist c req h, pmf_norm, PMF.bind_apply]

private abbrev PairBound (n : ℕ) (prog : ProbOracleComp (fun _ : Q => V) Bool) : Prop :=
  ∀ w b₁ b₂ b₀, AgreeOff S w b₁ b₀ → AgreeOff S w b₂ b₀ → HitBound S w ε →
    (∑' a, w a * roProb dist prog (b₁ a)) ≤ (∑' a, w a * roProb dist prog (b₂ a)) + (n : ℝ≥0∞) * ε
private theorem roProb_pair_query_step (req : Q)
    (cont : V → ProbOracleComp (fun _ : Q => V) Bool) (n : ℕ)
    (ih : ∀ v, PairBound dist S ε n (cont v)) :
    PairBound dist S ε (n + 1)
      ((OracleComp.query (Sum.inr req) : ProbOracleComp (fun _ : Q => V) V) >>= cont) := by
  classical
  intro w base₁ base₂ base₀ h10 h20 hhit
  let step := (OracleComp.query (Sum.inr req) : ProbOracleComp (fun _ : Q => V) V) >>= cont
  let w' : β → ℝ≥0∞ := fun a => if req ∈ S a then 0 else w a
  have hw'_le (a : β) : w' a ≤ w a := by by_cases hm : req ∈ S a <;> simp [w', hm]
  have hnz (a : β) (ha : w' a ≠ 0) : w a ≠ 0 ∧ req ∉ S a := by
    by_cases hm : req ∈ S a
    · simp only [w', hm, ↓reduceIte, ne_eq, not_true_eq_false] at ha
    · simp only [w', hm, ↓reduceIte] at ha
      exact ⟨ha, hm⟩
  have hside (base : β → ROCache Q V) (hb : AgreeOff S w base base₀) :
      (∑' a, w' a * roProb dist step (base a)) = ∑' v, roReply dist req base₀ v *
        ∑' a, w' a * roProb dist (cont v) (roNext req (base a) v) := by
    rw [← tsum_mul_tsum_comm]
    refine tsum_congr fun a => ?_
    by_cases ha : w' a = 0
    · simp [ha]
    · rw [roProb_query, roReply, hb a (hnz a ha).1 req (hnz a ha).2]
      rfl
  have hupd (base : β → ROCache Q V) (hb : AgreeOff S w base base₀) (v : V) :
      AgreeOff S w' (fun a => roNext req (base a) v) (roNext req base₀ v) := fun a ha q hqS => by
    have ⟨hw, hr⟩ := hnz a ha
    simp only [roNext, hb a hw req hr]
    cases base₀ req with
    | some _ => exact hb a hw q hqS
    | none => by_cases hqr : q = req <;> simp [Function.update, hqr, hb a hw q hqS]
  have hbad : (∑' a, if req ∈ S a then w a * roProb dist step (base₁ a) else 0) ≤ ε :=
    (tsum_le_tsum fun a => by
      by_cases hm : req ∈ S a
      · simp only [Set.indicator, Set.mem_ofPred_eq, hm, ↓reduceIte]
        exact mul_le_of_le_one_right zero_le (PMF.coe_le_one _ true)
      · simp only [Set.indicator, Set.mem_ofPred_eq, hm, ↓reduceIte, le_refl]).trans (hhit req)
  have hgood : (∑' a, w' a * roProb dist step (base₁ a)) ≤
      (∑' a, w' a * roProb dist step (base₂ a)) + (n : ℝ≥0∞) * ε := by
    rw [hside base₁ h10, hside base₂ h20]
    have hhit' : HitBound S w' ε := fun q =>
      (tsum_le_tsum fun a => Set.indicator_le_indicator (hw'_le a)).trans (hhit q)
    calc ∑' v, roReply dist req base₀ v * _
        ≤ ∑' v, roReply dist req base₀ v *
            ((∑' a, w' a * roProb dist (cont v) (roNext req (base₂ a) v)) + (n : ℝ≥0∞) * ε) :=
          tsum_le_tsum fun v => mul_le_mul_of_nonneg_left
            (ih v w' _ _ _ (hupd base₁ h10 v) (hupd base₂ h20 v) hhit') zero_le
      _ = _ := by
          simp only [mul_add, tsum_add, ENNReal.tsum_mul_right,
            (roReply dist req base₀).tsum_coe, one_mul]
  calc (∑' a, w a * roProb dist step (base₁ a))
      = (∑' a, if req ∈ S a then w a * roProb dist step (base₁ a) else 0) +
          ∑' a, w' a * roProb dist step (base₁ a) := by
        rw [← tsum_add]
        exact tsum_congr fun a => by by_cases hm : req ∈ S a <;> simp [w', hm]
    _ ≤ ε + ((∑' a, w a * roProb dist step (base₂ a)) + (n : ℝ≥0∞) * ε) :=
        add_le_add hbad (hgood.trans (add_le_add (tsum_le_tsum fun a =>
          mul_le_mul_of_nonneg_right (hw'_le a) zero_le) le_rfl))
    _ = _ := by
        push_cast
        ring

private theorem roProb_pair_le {prog : ProbOracleComp (fun _ : Q => V) Bool} {qMax : ℕ}
    (hq : prog.IsQueryBounded qMax) : PairBound dist S ε qMax prog := by
  induction hq with
  | pure b n =>
    intro _ _ _ _ _ _ _
    simp only [roProb, ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm]
    exact le_self_add
  | liftBind q cont n _ ih =>
    cases q with
    | inl k =>
      intro w base₁ base₂ base₀ h10 h20 hhit
      have hstep (base : β → ROCache Q V) :
          (∑' a, w a * roProb dist (OracleComp.query (.inl k) >>= cont) (base a)) =
            ∑' r, ProbComp.unifOracle k r * ∑' a, w a * roProb dist (cont r) (base a) := by
        simp only [roProb, ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm,
          PMF.bind_apply]
        exact tsum_mul_tsum_comm w (fun r => ProbComp.unifOracle k r) _
      rw [hstep base₁, hstep base₂]
      refine (tsum_le_tsum fun r => mul_le_mul_of_nonneg_left
        (ih r w base₁ base₂ base₀ h10 h20 hhit) zero_le).trans_eq ?_
      simp only [mul_add, tsum_add, ENNReal.tsum_mul_right,
        (ProbComp.unifOracle k).tsum_coe, one_mul, Sum.elim_inl, add_zero]
    | inr req => simpa only [Sum.elim_inr] using roProb_pair_query_step dist S ε req cont n ih

private theorem advantage_runWith_answer_pair_of_hit_le (μ : PMF β)
    (base₁ base₂ : β → ROCache Q V) (base₀ : ROCache Q V) {card qMax : ℕ} (hcard : card ≠ 0)
    (h10 : ∀ a ∈ μ.support, ∀ q, q ∉ S a → base₁ a q = base₀ q)
    (h20 : ∀ a ∈ μ.support, ∀ q, q ∉ S a → base₂ a q = base₀ q)
    (hhit : ∀ q, μ.toOuterMeasure {a | q ∈ S a} ≤ (card : ℝ≥0∞)⁻¹)
    {prog : ProbOracleComp (fun _ : Q => V) Bool} (hq : prog.IsQueryBounded qMax) :
    let run := fun b => (ProbOracleComp.runWith (RandomOracle.answer dist) prog b).map Prod.fst
    Game.advantage (μ.bind fun a => run (base₁ a)) (μ.bind fun a => run (base₂ a)) ≤
      (qMax : ℝ≥0) / (card : ℝ≥0) := by
  intro run
  have hne : ((qMax : ℝ≥0∞) * (card : ℝ≥0∞)⁻¹) ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.natCast_ne_top qMax) (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hcard))
  have hdir (b₁ b₂ : β → ROCache Q V) (hb1 : ∀ a ∈ μ.support, ∀ q, q ∉ S a → b₁ a q = base₀ q)
      (hb2 : ∀ a ∈ μ.support, ∀ q, q ∉ S a → b₂ a q = base₀ q) :
      (μ.bind fun a => run (b₁ a)) true ≤
        (μ.bind fun a => run (b₂ a)) true + (qMax : ℝ≥0∞) * (card : ℝ≥0∞)⁻¹ := by
    simp only [PMF.bind_apply]
    exact roProb_pair_le dist S (card : ℝ≥0∞)⁻¹ hq (fun a => μ a) b₁ b₂ base₀
      (fun a ha => hb1 a ((PMF.mem_support_iff μ a).mpr ha))
      (fun a ha => hb2 a ((PMF.mem_support_iff μ a).mpr ha))
      (fun q => (PMF.toOuterMeasure_apply μ {a | q ∈ S a}).symm ▸ hhit q)
  rw [← NNReal.coe_le_coe]
  simpa [div_eq_mul_inv, ENNReal.toReal_mul, ENNReal.toReal_inv] using
    Game.advantage_le_of_apply_le hne (hdir base₁ base₂ h10 h20) (hdir base₂ base₁ h20 h10)

end RoPair
end CoreLemmas

/-! ### 4. Passive best-of-both-worlds key-indistinguishability reductions -/

section BestOfBothWorlds
variable {PW T₁ K₁ KOut T₂ K₂ : Type}
  [DecidableEq PW] [DecidableEq T₁] [DecidableEq K₁] [DecidableEq T₂] [DecidableEq K₂]
  [Fintype KOut] [Nonempty KOut]
  (S₁ : StagePAKE PW T₁ K₁) (S₂ : StagePAKE KOut T₂ K₂)
  {sampleOut : ProbComp KOut} (hsample : ProbComp.eval sampleOut = PMF.uniformOfFintype KOut)
  (pw : PW)
include hsample

private theorem stage1Ideal_mid_advantage_le [Fintype K₁] [Nonempty K₁]
    {q : ℕ} (A : CombROAdversary PW T₁ K₁ T₂ K₂ KOut) (hq : ∀ v, (A v).IsQueryBounded q) :
    Game.advantage
      (pakeKeyIndGame S₁ pw (stage1BitReduction S₂ sampleOut pw A false) true)
      (pakeKeyIndGame S₁ pw (stage1BitReduction S₂ sampleOut pw A true) true) ≤
      (q : ℝ≥0) / (Fintype.card K₁ : ℝ≥0) := by
  have hrew (b : Bool) : pakeKeyIndGame S₁ pw (stage1BitReduction S₂ sampleOut pw A b) true =
      combBind3 S₁ S₂ pw fun out₁ eprs out₂ => (PMF.uniformOfFintype KOut).bind fun kChal =>
        (PMF.uniformOfFintype K₁).bind fun k₁ =>
          combRunAns (A ⟨⟨out₁.clientTranscript, out₂.clientTranscript⟩, kChal⟩)
            (RandomOracle.ofList (combInitCache pw out₁.clientTranscript k₁ eprs
              out₂.clientKey out₂.clientTranscript kChal b)) := by
    unfold pakeKeyIndGame stage1BitReduction combBind3
    simp only [↓reduceIte, ProbComp.eval_bind, hsample, eval_runCombRO hsample]
    refine congrArg (PMF.bind _) (funext fun out₁ => ?_)
    pmf_swap with eprs out₂ kChal k₁
    exact runWith_memoize_eq_combRunAns _ _
  rw [hrew false, hrew true]
  refine advantage_combBind3_le S₁ S₂ pw _ _ fun out₁ eprs out₂ =>
    Game.advantage_bind_le_nnreal _ _ _ fun kChal =>
      advantage_runWith_answer_pair_of_hit_le _
        (fun k₁ => {.eff pw out₁.clientTranscript k₁, .kdf out₂.clientKey out₂.clientTranscript k₁})
        (PMF.uniformOfFintype K₁) _ _ (fun _ => none) Fintype.card_ne_zero ?_ ?_ ?_ (hq _)
  · exact fun _ _ _ hr => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hr
      simp [RandomOracle.ofList, combInitCache, hr.1, hr.2]
  · exact fun _ _ _ hr => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hr
      simp [RandomOracle.ofList, combInitCache, hr.1]
  · rintro (⟨_, _, k₁'⟩ | ⟨_, _, k₁'⟩) <;>
      exact uniform_hit_le k₁' fun _ hk => by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, CombROQuery.eff.injEq,
          CombROQuery.kdf.injEq, reduceCtorEq, or_false, false_or] at hk
        obtain ⟨_, _, h⟩ := hk
        exact h.symm

/-- **Half 1 — Stage-1-secure passive key-indistinguishability branch** (§7, §11.1, §A.5): for
**any** (even completely broken) Stage 2, every `q`-query adaptive lazy-ROM distinguisher satisfies
`combKeyIndAdv S₁ S₂ pw A ≤ 2 * pakeKeyIndAdv S₁ pw (stage1Reduction …) + q / |K₁|`. -/
theorem seqCombine_adv_le_stage1 [Fintype K₁] [Nonempty K₁]
    {q : ℕ} (A : CombROAdversary PW T₁ K₁ T₂ K₂ KOut) (hq : ∀ v, (A v).IsQueryBounded q) :
    combKeyIndAdv S₁ S₂ pw A ≤
      2 * pakeKeyIndAdv S₁ pw (stage1Reduction S₂ sampleOut pw A) +
        (q : ℝ≥0) / (Fintype.card K₁ : ℝ≥0) := by
  let g₀ : Bool → Game := combKeyIndGame S₁ S₂ pw A
  let g₁ : Bool → Game :=
    fun b => pakeKeyIndGame S₁ pw (stage1BitReduction S₂ sampleOut pw A b) true
  have hxor (ideal₁ : Bool) : pakeKeyIndGame S₁ pw (stage1Reduction S₂ sampleOut pw A) ideal₁ =
      (PMF.uniformOfFintype Bool).bind fun bit =>
        (pakeKeyIndGame S₁ pw (stage1BitReduction S₂ sampleOut pw A bit) ideal₁).map
          (· ^^ bit) := by
    cases ideal₁ <;> (
      simp only [pakeKeyIndGame, stage1Reduction, stage1BitReduction, Bool.false_eq_true,
        ↓reduceIte, pmf_norm, ProbComp.eval_uniform]
      pmf_swap)
  have hxor0 : pakeKeyIndGame S₁ pw (stage1Reduction S₂ sampleOut pw A) false =
      (PMF.uniformOfFintype Bool).bind fun bit => (g₀ bit).map (· ^^ bit) := by
    rw [hxor false]
    refine congrArg (PMF.bind _) (funext fun bit => congrArg (PMF.map _) ?_)
    dsimp only [g₀]
    unfold pakeKeyIndGame stage1BitReduction combKeyIndGame
    simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, hsample, eval_runCombRO hsample]
  refine (Game.advantage_le_two_mul_uniform_bool_xor g₀ g₁).trans ?_
  rw [← hxor0, ← hxor true]
  exact add_le_add le_rfl (stage1Ideal_mid_advantage_le S₁ S₂ hsample pw A hq)

private theorem stage2Ideal_mid_advantage_le [Fintype K₂] [Nonempty K₂]
    {q : ℕ} (A : CombROAdversary PW T₁ K₁ T₂ K₂ KOut) (hq : ∀ v, (A v).IsQueryBounded q) :
    Game.advantage
      (pakeRandPwKeyIndGame S₂ (PMF.uniformOfFintype KOut) (stage2Reduction S₁ sampleOut pw A) true)
      (combKeyIndGame S₁ S₂ pw A true) ≤ (q : ℝ≥0) / (Fintype.card K₂ : ℝ≥0) := by
  have hlhs : pakeRandPwKeyIndGame S₂ (PMF.uniformOfFintype KOut)
        (stage2Reduction S₁ sampleOut pw A) true =
      combBind3 S₁ S₂ pw fun out₁ eprs out₂ => (PMF.uniformOfFintype KOut).bind fun kChal =>
        (PMF.uniformOfFintype K₂).bind fun k₂ =>
          combRunAns (A ⟨⟨out₁.clientTranscript, out₂.clientTranscript⟩, kChal⟩)
            (RandomOracle.ofList (combInitCache pw out₁.clientTranscript out₁.clientKey eprs
              k₂ out₂.clientTranscript kChal false)) := by
    unfold pakeRandPwKeyIndGame pakeKeyIndGame stage2Reduction combBind3
    simp only [↓reduceIte, ProbComp.eval_bind, hsample, eval_runCombRO hsample]
    pmf_swap with out₁ eprs out₂ kChal k₂
    exact runWith_memoize_eq_combRunAns _ _
  have hrhs : combKeyIndGame S₁ S₂ pw A true =
      combBind3 S₁ S₂ pw fun out₁ eprs out₂ => (PMF.uniformOfFintype KOut).bind fun kChal =>
        (PMF.uniformOfFintype K₂).bind fun _ =>
          combRunAns (A ⟨⟨out₁.clientTranscript, out₂.clientTranscript⟩, kChal⟩)
            (RandomOracle.ofList [(.eff pw out₁.clientTranscript out₁.clientKey, eprs)]) := by
    unfold combKeyIndGame combBind3
    simp only [combInitCache_true, PMF.bind_const, runWith_memoize_eq_combRunAns]
  rw [hlhs, hrhs]
  refine advantage_combBind3_le S₁ S₂ pw _ _ fun out₁ eprs out₂ =>
    Game.advantage_bind_le_nnreal _ _ _ fun kChal => ?_
  let c₀ : ROCache (CombROQuery PW T₁ K₁ T₂ K₂) KOut :=
    RandomOracle.ofList [(CombROQuery.eff pw out₁.clientTranscript out₁.clientKey, eprs)]
  refine advantage_runWith_answer_pair_of_hit_le _
    (fun k₂ => {.kdf k₂ out₂.clientTranscript out₁.clientKey}) (PMF.uniformOfFintype K₂)
    (fun k₂ => RandomOracle.ofList (combInitCache pw out₁.clientTranscript out₁.clientKey eprs
      k₂ out₂.clientTranscript kChal false)) (fun _ => c₀) c₀
    Fintype.card_ne_zero ?_ (fun _ _ _ _ => rfl) ?_ (hq _)
  · exact fun _ _ _ hr => by
      simp [c₀, RandomOracle.ofList, combInitCache, List.lookup, beq_eq_false_iff_ne.mpr hr]
  · rintro (⟨_, _, _⟩ | ⟨k₂', _, _⟩)
    · simp
    · exact uniform_hit_le k₂' fun _ hk => (CombROQuery.kdf.inj hk).1.symm

/-- **Half 2 — Stage-2-secure passive key-indistinguishability branch** (§7, §11.1, §A.5): for
**any** (even quantum-broken) Stage 1, bounds `combKeyIndAdv` by Stage 2's **known-password**
random-password passive key-indistinguishability advantage `pakeRandPwKeyIndAdv` plus `q / |K₂|`.
By `seqCombineROMKeyIndGame_eq_combKeyIndGame`, `combKeyIndGame` faithfully represents `seqCombine`
in the eager ROM whenever `S₁.Correct` holds (e.g., an honest but quantum-broken classical PAKE).
-/
theorem seqCombine_adv_le_stage2 [Fintype K₂] [Nonempty K₂]
    {q : ℕ} (A : CombROAdversary PW T₁ K₁ T₂ K₂ KOut) (hq : ∀ v, (A v).IsQueryBounded q) :
    combKeyIndAdv S₁ S₂ pw A ≤
      pakeRandPwKeyIndAdv S₂ (PMF.uniformOfFintype KOut) (stage2Reduction S₁ sampleOut pw A) +
        (q : ℝ≥0) / (Fintype.card K₂ : ℝ≥0) := by
  have hreal : pakeRandPwKeyIndGame S₂ (PMF.uniformOfFintype KOut)
        (stage2Reduction S₁ sampleOut pw A) false = combKeyIndGame S₁ S₂ pw A false := by
    unfold pakeRandPwKeyIndGame pakeKeyIndGame stage2Reduction combKeyIndGame
    simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, hsample, eval_runCombRO hsample]
    pmf_swap with out₁ eprs out₂ kChal
    rfl
  rw [combKeyIndAdv, ← hreal]
  exact (Game.advantage_triangle _ _ _).trans
    (add_le_add le_rfl (stage2Ideal_mid_advantage_le S₁ S₂ hsample pw A hq))

/-- **Passive single-session best-of-both-worlds key-indistinguishability bound** for `seqCombine`
in the classical lazy ROM (§7, §11.1, §A.5): combines `seqCombine_adv_le_stage1` and
`seqCombine_adv_le_stage2` into a `min` bound against adaptive `q`-query passive distinguishers.
Active sessions, multi-session UC security, and QROM bounds remain open. -/
theorem seqCombine_passiveKeyInd_adv_le_min [Fintype K₁] [Nonempty K₁] [Fintype K₂] [Nonempty K₂]
    {q : ℕ} (A : CombROAdversary PW T₁ K₁ T₂ K₂ KOut) (hq : ∀ v, (A v).IsQueryBounded q) :
    combKeyIndAdv S₁ S₂ pw A ≤ min
      (2 * pakeKeyIndAdv S₁ pw (stage1Reduction S₂ sampleOut pw A) +
        (q : ℝ≥0) / (Fintype.card K₁ : ℝ≥0))
      (pakeRandPwKeyIndAdv S₂ (PMF.uniformOfFintype KOut) (stage2Reduction S₁ sampleOut pw A) +
        (q : ℝ≥0) / (Fintype.card K₂ : ℝ≥0)) :=
  le_min (seqCombine_adv_le_stage1 S₁ S₂ hsample pw A hq)
    (seqCombine_adv_le_stage2 S₁ S₂ hsample pw A hq)

end BestOfBothWorlds

/-! ### 5. Passive transcript password hiding vs. failure of parallel composition -/

section PasswordHiding
variable {PW T₁ K₁ KOut T₂ K₂ : Type}
  [DecidableEq PW] [DecidableEq T₁] [DecidableEq K₁] [DecidableEq T₂] [DecidableEq K₂]
  [Fintype KOut] [Nonempty KOut]
  (S₁ : StagePAKE PW T₁ K₁) (S₂ : StagePAKE KOut T₂ K₂)

private noncomputable def combUnprogTranscriptGame (pw : PW)
    (A : CombTranscriptAdversary PW T₁ K₁ T₂ K₂ KOut) : Game :=
  combBind3 S₁ S₂ pw fun out₁ _ out₂ =>
    combRunAns (A ⟨out₁.clientTranscript, out₂.clientTranscript⟩) (fun _ => none)

variable {sampleOut : ProbComp KOut}
  (hsample : ProbComp.eval sampleOut = PMF.uniformOfFintype KOut)
include hsample

private theorem pwHiding_drop_advantage_le [Fintype K₁] [Nonempty K₁] (pw : PW) {q : ℕ}
    (A : CombTranscriptAdversary PW T₁ K₁ T₂ K₂ KOut) (hq : ∀ tr, (A tr).IsQueryBounded q) :
    Game.advantage (pakeKeyIndGame S₁ pw (pwHidingStage1Reduction S₂ sampleOut pw A) true)
      (combUnprogTranscriptGame S₁ S₂ pw A) ≤ (q : ℝ≥0) / (Fintype.card K₁ : ℝ≥0) := by
  have hlhs : pakeKeyIndGame S₁ pw (pwHidingStage1Reduction S₂ sampleOut pw A) true =
      combBind3 S₁ S₂ pw fun out₁ eprs out₂ => (PMF.uniformOfFintype K₁).bind fun k₁ =>
        combRunAns (A ⟨out₁.clientTranscript, out₂.clientTranscript⟩)
          (RandomOracle.ofList [(.eff pw out₁.clientTranscript k₁, eprs)]) := by
    unfold pakeKeyIndGame pwHidingStage1Reduction combBind3
    simp only [↓reduceIte, ProbComp.eval_bind, hsample, eval_runCombRO hsample]
    refine congrArg (PMF.bind _) (funext fun out₁ => ?_)
    pmf_swap with eprs out₂ k₁
    exact runWith_memoize_eq_combRunAns _ _
  have hrhs : combUnprogTranscriptGame S₁ S₂ pw A =
      combBind3 S₁ S₂ pw fun out₁ _ out₂ => (PMF.uniformOfFintype K₁).bind fun _ =>
        combRunAns (A ⟨out₁.clientTranscript, out₂.clientTranscript⟩) (fun _ => none) := by
    simp only [combUnprogTranscriptGame, PMF.bind_const]
  rw [hlhs, hrhs]
  refine advantage_combBind3_le S₁ S₂ pw _ _ fun out₁ eprs out₂ =>
    advantage_runWith_answer_pair_of_hit_le _ (fun k₁ => {.eff pw out₁.clientTranscript k₁})
      (PMF.uniformOfFintype K₁) _ _ (fun _ => none) Fintype.card_ne_zero ?_
      (fun _ _ _ _ => rfl) ?_ (hq _)
  · exact fun _ _ _ hr => by simp [RandomOracle.ofList, Set.mem_singleton_iff.not.mp hr]
  · rintro (⟨_, _, k₁'⟩ | ⟨_, _, _⟩)
    · exact uniform_hit_le k₁' fun _ hk => by
        obtain ⟨_, _, h⟩ := CombROQuery.eff.inj hk
        exact h.symm
    · simp

/-- **Sequential passive transcript password hiding from Stage 1** (§7, §11.1, §11.3): requires
**both** Stage-1 unconditional password hiding (`hph`) and Stage-1 key indistinguishability
(`pakeKeyIndAdv S₁`) to protect `pw₀` vs `pw₁` even if Stage 2 leaks `eprs` in plaintext. Covers
the Stage-1-secure half of hybrid password hiding; Stage-2 computational password hiding remains
open. -/
theorem seqCombine_passwordHiding_of_stage1 [Fintype K₁] [Nonempty K₁]
    (hph : S₁.IsUnconditionallyPasswordHiding) (pw₀ pw₁ : PW) {q : ℕ}
    (A : CombTranscriptAdversary PW T₁ K₁ T₂ K₂ KOut) (hq : ∀ tr, (A tr).IsQueryBounded q) :
    Game.advantage (combTranscriptGame S₁ S₂ pw₀ A) (combTranscriptGame S₁ S₂ pw₁ A) ≤
      pakeKeyIndAdv S₁ pw₀ (pwHidingStage1Reduction S₂ sampleOut pw₀ A) +
        pakeKeyIndAdv S₁ pw₁ (pwHidingStage1Reduction S₂ sampleOut pw₁ A) +
        2 * ((q : ℝ≥0) / (Fintype.card K₁ : ℝ≥0)) := by
  let F : T₁ → Game := fun th₁ => (PMF.uniformOfFintype KOut).bind fun eprs =>
    (ProbComp.eval (S₂.execute eprs eprs)).bind fun out₂ =>
      combRunAns (A ⟨th₁, out₂.clientTranscript⟩) (fun _ => none)
  have hmid : Game.advantage (combUnprogTranscriptGame S₁ S₂ pw₀ A)
      (combUnprogTranscriptGame S₁ S₂ pw₁ A) ≤ 0 :=
    (hph.transcript_advantage_eq_zero pw₀ pw₁ F).le
  have hside (pw : PW) : Game.advantage (combTranscriptGame S₁ S₂ pw A)
      (combUnprogTranscriptGame S₁ S₂ pw A) ≤
      pakeKeyIndAdv S₁ pw (pwHidingStage1Reduction S₂ sampleOut pw A) +
        (q : ℝ≥0) / (Fintype.card K₁ : ℝ≥0) := by
    have hreal : pakeKeyIndGame S₁ pw (pwHidingStage1Reduction S₂ sampleOut pw A) false =
        combTranscriptGame S₁ S₂ pw A := by
      unfold pakeKeyIndGame pwHidingStage1Reduction combTranscriptGame
      simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, hsample,
        eval_runCombRO hsample]
    rw [← hreal]
    exact (Game.advantage_triangle _ _ _).trans
      (add_le_add le_rfl (pwHiding_drop_advantage_le S₁ S₂ hsample pw A hq))
  game_trans using [hside pw₀, hmid, hside pw₁]

end PasswordHiding

/-- Completely password-leaking Stage 2 (§7 & §11.1): puts passwords into transcripts and returns
constant key `k₀`. -/
@[expose] def pwLeakingStage (PW : Type) {K₂ : Type} (k₀ : K₂) : StagePAKE PW PW K₂ where
  execute pwC pwS := pure ⟨pwC, pwS, k₀, k₀⟩

/-- **Why parallel PAKE composition fails** (§7 & §11.1): running any Stage 1 in parallel with
`pwLeakingStage PW k₀` gives a `0`-query distinguisher advantage `1` on any `pw₀ ≠ pw₁`. -/
theorem parallelCombiner_leaks_if_stage2_leaks_pw {PW T₁ K₁ KOut K₂ : Type} [DecidableEq PW]
    (S₁ : StagePAKE PW T₁ K₁) (k₀ : K₂) (hKdf : K₂ → PW → K₁ → KOut)
    {pw₀ pw₁ : PW} (hne : pw₀ ≠ pw₁) :
    let comb := parallelCombine S₁ (pwLeakingStage PW k₀) hKdf
    let D : CombTranscript T₁ PW → Bool := fun tr => decide (tr.stage2 = pw₀)
    Game.advantage
      ((ProbComp.eval (comb.execute pw₀ pw₀)).map fun out => D out.clientTranscript)
      ((ProbComp.eval (comb.execute pw₁ pw₁)).map fun out => D out.clientTranscript) = 1 := by
  intro comb D
  have h0 : ((ProbComp.eval (comb.execute pw₀ pw₀)).map fun out => D out.clientTranscript) =
      PMF.pure true := by
    simp only [comb, parallelCombine, pwLeakingStage, D, pmf_norm, decide_true]
    exact PMF.bind_const _ _
  have h1 : ((ProbComp.eval (comb.execute pw₁ pw₁)).map fun out => D out.clientTranscript) =
      PMF.pure false := by
    simp only [comb, parallelCombine, pwLeakingStage, D, hne.symm, pmf_norm, decide_false]
    exact PMF.bind_const _ _
  rw [h0, h1, Game.advantage_pure_false]
  simp [Game.succProbability]

/-! ### 6. Fixed-parameter strict-PPT efficiency certificates for the reductions -/

section EfficiencyCertificates
variable {PW T₁ K₁ KOut T₂ K₂ : Type}

/-- Fixed-parameter encoding and polynomial-time codec context for `seqCombine` reductions at a
fixed password `pw`. -/
structure CombROEncCtx (PW T₁ K₁ KOut T₂ K₂ : Type) (pw : PW) where
  /-- Stage 1 transcript encoding. -/
  encT₁ : T₁ ↪ List Bool
  /-- Stage 1 key encoding. -/
  encK₁ : K₁ ↪ List Bool
  /-- Combiner RO output encoding. -/
  encKOut : KOut ↪ List Bool
  /-- Stage 2 transcript encoding. -/
  encT₂ : T₂ ↪ List Bool
  /-- Stage 2 key encoding. -/
  encK₂ : K₂ ↪ List Bool
  /-- Combiner RO query encoding. -/
  encQ : CombROQuery PW T₁ K₁ T₂ K₂ ↪ List Bool
  /-- Partial RO query decoder. -/
  decQ : List Bool → Option (CombROQuery PW T₁ K₁ T₂ K₂)
  /-- Round-trip law for `decQ`. -/
  hdecQ : ∀ w q, decQ w = some q ↔ encQ q = w
  /-- Polytime query validity check. -/
  hisSome : ComputableInPolyTime (fun w : List Bool => (decQ w).isSome) encBits encBool
  /-- Polytime `H_eff` query encoding. -/
  heff : ComputableInPolyTime (fun p : T₁ × K₁ => encQ (.eff pw p.1 p.2))
    (encProd encT₁ encK₁) encBits
  /-- Polytime `H_kdf` query encoding. -/
  hkdf : ComputableInPolyTime
    (fun p : PAKEView T₂ K₂ × K₁ => encQ (.kdf p.1.key p.1.transcript p.2))
    (encProd (encPAKEView encT₂ encK₂) encK₁) encBits

/-- Single-channel word oracle codec packaged in a `CombROEncCtx`. -/
@[expose] def CombROEncCtx.codec {pw : PW} (ctx : CombROEncCtx PW T₁ K₁ KOut T₂ K₂ pw) :
    OracleCodec Unit (CombROQuery PW T₁ K₁ T₂ K₂) (fun _ => KOut) where
  encodeQuery q := ((), ctx.encQ q)
  decodeQuery req := ctx.decQ req.2
  decodeQuery_eq_some_iff := fun ⟨⟨⟩, w⟩ q => by simp only [ctx.hdecQ w q, Prod.mk.injEq, true_and]
  encodeReply _ := ctx.encKOut

variable [DecidableEq PW] [DecidableEq T₁] [DecidableEq K₁] [DecidableEq T₂] [DecidableEq K₂]

private theorem eval_runCombRO_adapt_eq_cachedSampler {pw : PW}
    (ctx : CombROEncCtx PW T₁ K₁ KOut T₂ K₂ pw) (sampleOut : ProbComp KOut)
    (prog : FunctionOracleComp Unit Bool) (cache : List (CombROQuery PW T₁ K₁ T₂ K₂ × KOut)) :
    ProbComp.eval (runCombRO sampleOut (ctx.codec.adapt prog) cache) =
      ProbComp.eval (Prod.fst <$> (prog.runState fun req =>
        cachedSamplerOracle (fun w => (ctx.decQ w).isSome) (ctx.encKOut <$> sampleOut) req.2).run
        (cache.map fun e => (ctx.encQ e.1, ctx.encKOut e.2))) := by
  let rep : List (CombROQuery PW T₁ K₁ T₂ K₂ × KOut) → List (List Bool × List Bool) :=
    fun l => l.map fun e => (ctx.encQ e.1, ctx.encKOut e.2)
  have hstep : ∀ (req : Unit × List Bool) (l : List (CombROQuery PW T₁ K₁ T₂ K₂ × KOut)),
      (ctx.codec.functionOracle (Cslib.memoize fun _ => ProbComp.eval sampleOut) req l).map
          (fun z => (z.1, rep z.2)) =
        cachedDistOracle (fun w => (ctx.decQ w).isSome) ((ProbComp.eval sampleOut).map ctx.encKOut)
          req.2 (rep l) := by
    rintro ⟨⟨⟩, w⟩ l
    simp only [OracleCodec.functionOracle, CombROEncCtx.codec, cachedDistOracle]
    cases hd : ctx.decQ w with
    | none => simp [Pure.pure, StateT.pure, PMF.pure_map]
    | some q =>
      rw [← (ctx.hdecQ w q).mp hd]
      have hmap : ((ctx.encKOut <$> Cslib.memoize (fun _ => ProbComp.eval sampleOut) q) l).map
            (fun z => (z.1, rep z.2)) =
          (Cslib.memoize (fun _ => ProbComp.eval sampleOut) q l).map
            (fun z => (ctx.encKOut z.1, rep z.2)) := by
        simp only [Functor.map, StateT.map, pmf_norm, PMF.map]
      simpa only [Option.isSome_some, ↓reduceIte, hmap, rep, PMF.monad_map_eq_map] using
        Cslib.memoize_map ctx.encQ ctx.encKOut (fun _ => ProbComp.eval sampleOut)
          (fun _ => (ProbComp.eval sampleOut).map ctx.encKOut)
          (fun _ => (PMF.monad_map_eq_map _ _).symm) q l
  simpa only [runCombRO, ProbComp.eval_map, ProbOracleComp.eval_runState, ProbComp.eval_memoize,
    eval_cachedSamplerOracle, OracleCodec.runWith_adapt, PMF.map_comp, Function.comp_def] using
    congrArg (PMF.map Prod.fst) (ProbOracleComp.runWith_map_state
      (ctx.codec.functionOracle (Cslib.memoize fun _ => ProbComp.eval sampleOut))
      (fun req => cachedDistOracle (fun w => (ctx.decQ w).isSome)
        ((ProbComp.eval sampleOut).map ctx.encKOut) req.2) rep hstep prog cache)

private theorem isPPTOn_runCombRO {Caller V : Type} {pw : PW}
    {encCaller : Caller ↪ List Bool} {encView : V ↪ List Bool}
    (ctx : CombROEncCtx PW T₁ K₁ KOut T₂ K₂ pw)
    {sampleOut : ProbComp KOut} (hsample : IsPPTOn encCaller ctx.encKOut fun _ => sampleOut)
    {AWord : V → FunctionOracleComp Unit Bool} (hA : IsOraclePPTOn encView encBool AWord)
    {mkView : Caller → V} (hmkView : ComputableInPolyTime mkView encCaller encView)
    {initCache : Caller → List (CombROQuery PW T₁ K₁ T₂ K₂ × KOut)}
    (hinit : ComputableInPolyTime
      (fun a => (initCache a).map fun e => (ctx.encQ e.1, ctx.encKOut e.2))
      encCaller (encMemoCache encBits encBits)) :
    IsPPTOn encCaller encBool (fun a =>
      runCombRO sampleOut (ctx.codec.adapt (AWord (mkView a))) (initCache a)) := by
  have hsampleW : IsPPTOn encCaller encBits (fun _ => ctx.encKOut <$> sampleOut) :=
    hsample.map (ComputableInPolyTime.id' (encIn := ctx.encKOut)).encoding_comp
  obtain ⟨cS, dS, hlenS⟩ := hsampleW.length_le
  refine ((hA.run_interpret_preprocess_of_cons_le (operationEncoding := encFinEnum Unit)
    (entryEncoding := encProd encBits encBits)
    (handler := fun _ req => cachedSamplerOracle (fun w => (ctx.decQ w).isSome)
      (ctx.encKOut <$> sampleOut) req.2)
    (entryBound := fun a w => 2 * w.length + cS * ((encCaller a).length + 1) ^ dS + 1)
    hmkView ?_ hinit (by growth_poly) ?_).map
    (ComputableInPolyTime.fst encBool (encMemoCache encBits encBits))).congr fun a =>
      (eval_runCombRO_adapt_eq_cachedSampler ctx sampleOut (AWord (mkView a)) (initCache a)).symm
  · exact isPPTOn_cachedSamplerOracle (valid := fun _ w => (ctx.decQ w).isSome)
      (sampleReply := fun _ => ctx.encKOut <$> sampleOut) (ctx.hisSome.comp (by polytime))
      (hsampleW.preprocess (prepare := Prod.fst) (by polytime)) (by polytime) (by polytime)
  · intro a req cache result hresult
    rcases cachedSamplerOracle_cache_of_mem_support hresult with heq | ⟨hv, hfresh, heq⟩
    · exact Or.inl heq
    · simp only [cachedSamplerOracle, ite_eq_left hv, Cslib.memoize_of_none _ _ _ hfresh] at hresult
      supp_cases hresult with ⟨v, hv', heqRes⟩
      have hf : result.1 = v := congrArg Prod.fst heqRes
      have hlen := hlenS a result.1 (by
        simpa only [ProbComp.eval_map, PMF.support_map, Set.mem_image, hf] using hv')
      exact Or.inr ⟨(req.2, result.1), heq, by enc_len at hlen ⊢⟩

private def runCombInit {V : Type} {pw : PW} (ctx : CombROEncCtx PW T₁ K₁ KOut T₂ K₂ pw)
    (sampleOut : ProbComp KOut) (AWord : V → FunctionOracleComp Unit Bool) (ideal : Bool)
    (v : V) (th₁ : T₁) (k₁ : K₁) (eprs : KOut) (k₂ : K₂) (th₂ : T₂) (kChal : KOut) :
    ProbComp Bool :=
  runCombRO sampleOut (ctx.codec.adapt (AWord v))
    (combInitCache pw th₁ k₁ eprs k₂ th₂ kChal ideal)

section ReductionCerts
variable {pw : PW} (ctx : CombROEncCtx PW T₁ K₁ KOut T₂ K₂ pw)
  {sampleOut : ProbComp KOut} (hsample : IsPPTOn encUnit ctx.encKOut fun _ => sampleOut)
include hsample

@[local fun_prop]
private theorem isPPTOn_runCombInit {Caller V : Type} {encCaller : Caller ↪ List Bool}
    {encView : V ↪ List Bool} {AWord : V → FunctionOracleComp Unit Bool} {ideal : Bool}
    {mkView : Caller → V} {mkTh₁ : Caller → T₁} {mkK₁ : Caller → K₁}
    {mkEprs mkKChal : Caller → KOut} {mkK₂ : Caller → K₂} {mkTh₂ : Caller → T₂}
    (hA : IsOraclePPTOn encView encBool AWord)
    (hmkView : ComputableInPolyTime mkView encCaller encView)
    (hTh₁ : ComputableInPolyTime mkTh₁ encCaller ctx.encT₁)
    (hK₁ : ComputableInPolyTime mkK₁ encCaller ctx.encK₁)
    (hEprs : ComputableInPolyTime mkEprs encCaller ctx.encKOut)
    (hK₂ : ComputableInPolyTime mkK₂ encCaller ctx.encK₂)
    (hTh₂ : ComputableInPolyTime mkTh₂ encCaller ctx.encT₂)
    (hKChal : ComputableInPolyTime mkKChal encCaller ctx.encKOut) :
    IsPPTOn encCaller encBool (fun a => runCombInit ctx sampleOut AWord ideal
      (mkView a) (mkTh₁ a) (mkK₁ a) (mkEprs a) (mkK₂ a) (mkTh₂ a) (mkKChal a)) := by
  have hEffArg : ComputableInPolyTime (fun a => (mkTh₁ a, mkK₁ a))
      encCaller (encProd ctx.encT₁ ctx.encK₁) := by realize_ppt
  have hKdfArg : ComputableInPolyTime (fun a => (PAKEView.mk (mkTh₂ a) (mkK₂ a), mkK₁ a))
      encCaller (encProd (encPAKEView ctx.encT₂ ctx.encK₂) ctx.encK₁) := by realize_ppt
  have hEff := ctx.heff.comp hEffArg
  have hKdf := ctx.hkdf.comp hKdfArg
  have hInit : ComputableInPolyTime
      (fun a => (combInitCache pw (mkTh₁ a) (mkK₁ a) (mkEprs a) (mkK₂ a) (mkTh₂ a)
        (mkKChal a) ideal).map fun e => (ctx.encQ e.1, ctx.encKOut e.2))
      encCaller (encMemoCache encBits encBits) := by
    cases ideal <;> simp only [combInitCache_false, combInitCache_true, List.map_cons,
      List.map_nil] <;> realize_ppt
  exact isPPTOn_runCombRO ctx (hsample.preprocess (.const ())) hA hmkView hInit

private theorem isPPTOn_stage1BitReduction (S₂ : StagePAKE KOut T₂ K₂)
    (hS₂ : IsPPTOn ctx.encKOut (encStageOutcome ctx.encT₂ ctx.encK₂) fun e => S₂.execute e e)
    (AWord : PAKEView (CombTranscript T₁ T₂) KOut → FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn (encPAKEView (encCombTranscript ctx.encT₁ ctx.encT₂) ctx.encKOut)
      encBool AWord) (ideal : Bool) :
    IsPPTOn (encPAKEView ctx.encT₁ ctx.encK₁) encBool
      (stage1BitReduction S₂ sampleOut pw (fun v => ctx.codec.adapt (AWord v)) ideal) := by
  change IsPPTOn _ _ fun (view : PAKEView T₁ K₁) => do
    let eprs ← sampleOut
    let out₂ ← S₂.execute eprs eprs
    let kChal ← sampleOut
    runCombInit ctx sampleOut AWord ideal ⟨⟨view.transcript, out₂.clientTranscript⟩, kChal⟩
      view.transcript view.key eprs out₂.clientKey out₂.clientTranscript kChal
  realize_ppt

/-- **Fixed-parameter strict-PPT certificate for `stage1Reduction`** (uses `encUnit` for fixed
`pw` and `sampleOut`; family-level instantiation is deferred to downstream security-parameter
compositions). -/
theorem isPPTOn_stage1Reduction (S₂ : StagePAKE KOut T₂ K₂)
    (hS₂ : IsPPTOn ctx.encKOut (encStageOutcome ctx.encT₂ ctx.encK₂) fun e => S₂.execute e e)
    (AWord : PAKEView (CombTranscript T₁ T₂) KOut → FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn (encPAKEView (encCombTranscript ctx.encT₁ ctx.encT₂) ctx.encKOut)
      encBool AWord) :
    IsPPTOn (encPAKEView ctx.encT₁ ctx.encK₁) encBool
      (stage1Reduction S₂ sampleOut pw (fun v => ctx.codec.adapt (AWord v))) := by
  let eV₁ := encPAKEView ctx.encT₁ ctx.encK₁
  have hBit (b : Bool) := (isPPTOn_stage1BitReduction ctx hsample S₂ hS₂ AWord hA b).preprocess
    (ComputableInPolyTime.fst eV₁ encBool)
  have hrun : IsPPTOn (encProd eV₁ encBool) encBool (fun p : PAKEView T₁ K₁ × Bool =>
      stage1BitReduction S₂ sampleOut pw (fun v => ctx.codec.adapt (AWord v)) p.2 p.1) :=
    (IsPPTOn.cond (ComputableInPolyTime.snd eV₁ encBool) (hBit true) (hBit false)).congr
      fun p => by cases p.2 <;> rfl
  exact ((isPPTOn_uniform_bool eV₁).keep_input.bind
    (hrun.map_with (f := fun p g => g ^^ p.2) (by realize_ppt))).congr fun _ => by
    simp [stage1Reduction, stage1BitReduction, pmf_norm]

/-- **Fixed-parameter strict-PPT certificate for `stage2Reduction`** (uses `encUnit` for fixed
`pw`, `sampleOut`, and `S₁.execute pw pw`). -/
theorem isPPTOn_stage2Reduction (S₁ : StagePAKE PW T₁ K₁)
    (hS₁ : IsPPTOn encUnit (encStageOutcome ctx.encT₁ ctx.encK₁) fun _ => S₁.execute pw pw)
    (AWord : PAKEView (CombTranscript T₁ T₂) KOut → FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn (encPAKEView (encCombTranscript ctx.encT₁ ctx.encT₂) ctx.encKOut)
      encBool AWord) :
    IsPPTOn (encProd ctx.encKOut (encPAKEView ctx.encT₂ ctx.encK₂)) encBool
      (stage2Reduction S₁ sampleOut pw (fun v => ctx.codec.adapt (AWord v))) := by
  change IsPPTOn _ _ fun (input : KOut × PAKEView T₂ K₂) => do
    let out₁ ← S₁.execute pw pw
    let kChal ← sampleOut
    runCombInit ctx sampleOut AWord false ⟨⟨out₁.clientTranscript, input.2.transcript⟩, kChal⟩
      out₁.clientTranscript out₁.clientKey input.1 input.2.key input.2.transcript kChal
  realize_ppt

/-- **Fixed-parameter strict-PPT certificate for `pwHidingStage1Reduction`** (uses `encUnit` for
fixed `pw` and `sampleOut`). -/
theorem isPPTOn_pwHidingStage1Reduction (S₂ : StagePAKE KOut T₂ K₂)
    (hS₂ : IsPPTOn ctx.encKOut (encStageOutcome ctx.encT₂ ctx.encK₂) fun e => S₂.execute e e)
    (AWord : CombTranscript T₁ T₂ → FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn (encCombTranscript ctx.encT₁ ctx.encT₂) encBool AWord) :
    IsPPTOn (encPAKEView ctx.encT₁ ctx.encK₁) encBool
      (pwHidingStage1Reduction S₂ sampleOut pw (fun tr => ctx.codec.adapt (AWord tr))) := by
  change IsPPTOn _ _ fun (view : PAKEView T₁ K₁) => do
    let eprs ← sampleOut
    let out₂ ← S₂.execute eprs eprs
    runCombInit ctx sampleOut AWord true ⟨view.transcript, out₂.clientTranscript⟩
      view.transcript view.key eprs out₂.clientKey out₂.clientTranscript eprs
  realize_ppt

end ReductionCerts
end EfficiencyCertificates

/-! ### 7. Concrete non-vacuous witnesses (both security halves, ROM bridge, and PPT certs) -/

private noncomputable def idealFin16 (PW : Type) : StagePAKE PW Unit (Fin 16) :=
  ⟨fun _ _ => (fun k => ⟨(), (), k, k⟩) <$> ProbComp.uniform (Fin 16)⟩
private theorem idealFin16_spec (PW : Type) :
    (idealFin16 PW).Correct ∧ (idealFin16 PW).IsUnconditionallyPasswordHiding ∧
      ∀ pw (B : StageDistinguisher Unit (Fin 16)), pakeKeyIndAdv (idealFin16 PW) pw B = 0 := by
  refine ⟨fun _ _ h => ?_, fun _ _ => rfl, fun pw B => ?_⟩
  · supp_cases h [idealFin16] with ⟨_, _, rfl⟩
    exact ⟨rfl, rfl⟩
  · rw [pakeKeyIndAdv, (by simp [pakeKeyIndGame, idealFin16, pmf_norm, ProbComp.eval_uniform] :
      pakeKeyIndGame (idealFin16 PW) pw B false = pakeKeyIndGame (idealFin16 PW) pw B true),
      Game.advantage_self]

/-- Non-vacuity witness for **Half 1**, the **eager-ROM bridge**, and **parallel-vs-sequential
separation** (`|K₁| = 16`, `q = 2`, bound `2 / 16 < 1`, parallel advantage `1` vs sequential
`≤ 4 / 16 < 1`). -/
private example :
    let S₁ := idealFin16 Bool
    let S₂ := pwLeakingStage (Fin 16) (0 : Fin 16)
    let combPar := parallelCombine S₁ (pwLeakingStage Bool (0 : Fin 16)) (fun _ _ k₁ => k₁)
    (∀ hEff hKdf, (seqCombine S₁ S₂ hEff hKdf).Correct) ∧
      (∀ (pw : Bool) (A : CombROAdversary Bool Unit (Fin 16) (Fin 16) (Fin 16) (Fin 16)),
        (∀ v, (A v).IsQueryBounded 2) →
        Game.advantage (seqCombineROMKeyIndGame S₁ S₂ pw A false)
          (seqCombineROMKeyIndGame S₁ S₂ pw A true) ≤ (2 : ℝ≥0) / 16) ∧
      ((2 : ℝ≥0) / 16 < 1) ∧
      Game.advantage
        ((ProbComp.eval (combPar.execute false false)).map fun o =>
          decide (o.clientTranscript.stage2 = false))
        ((ProbComp.eval (combPar.execute true true)).map fun o =>
          decide (o.clientTranscript.stage2 = false)) = 1 ∧
      (∀ (A : CombTranscriptAdversary Bool Unit (Fin 16) (Fin 16) (Fin 16) (Fin 16)),
        (∀ tr, (A tr).IsQueryBounded 2) →
        Game.advantage (seqCombineROMTranscriptGame S₁ S₂ false A)
          (seqCombineROMTranscriptGame S₁ S₂ true A) ≤ (4 : ℝ≥0) / 16) ∧
      ((4 : ℝ≥0) / 16 < 1) := by
  obtain ⟨h1, hph, hzero⟩ := idealFin16_spec Bool
  have h2 : (pwLeakingStage (Fin 16) (0 : Fin 16)).Correct := fun _ _ h => by
    supp_cases h [pwLeakingStage]
    exact ⟨rfl, rfl⟩
  refine ⟨fun hEff hKdf => seqCombine_honest_correctness h1 h2 hEff hKdf, fun pw A hq => ?_,
    by norm_num, parallelCombiner_leaks_if_stage2_leaks_pw (idealFin16 Bool) (0 : Fin 16)
      (fun _ _ k₁ => k₁) Bool.false_ne_true, fun A hq => ?_, by norm_num⟩
  · rw [seqCombineROMKeyIndGame_eq_combKeyIndGame _ _ h1,
      seqCombineROMKeyIndGame_eq_combKeyIndGame _ _ h1]
    have hmin := seqCombine_passiveKeyInd_adv_le_min (idealFin16 Bool) (pwLeakingStage (Fin 16) 0)
      (ProbComp.eval_uniform (Fin 16)) pw A hq
    simpa [combKeyIndAdv, hzero] using hmin.trans (min_le_left _ _)
  · rw [seqCombineROMTranscriptGame_eq_combTranscriptGame _ _ h1,
      seqCombineROMTranscriptGame_eq_combTranscriptGame _ _ h1]
    have hle := seqCombine_passwordHiding_of_stage1 (idealFin16 Bool) (pwLeakingStage (Fin 16) 0)
      (ProbComp.eval_uniform (Fin 16)) hph false true A hq
    rw [hzero, hzero, zero_add, zero_add] at hle
    exact hle.trans_eq (by norm_num)

/-- Non-vacuity witness for **Half 2** and **`seqCombine_passiveKeyInd_adv_le_min`**: constant-`0`
Stage 1 + ideal Stage 2 (`|K₂| = 16`, `q = 2`, bound `2 / 16 < 1`). -/
private example :
    let S₁ : StagePAKE Bool (Fin 16) (Fin 16) := ⟨fun _ _ => pure ⟨0, 0, 0, 0⟩⟩
    let S₂ := idealFin16 (Fin 16)
    S₁.Correct ∧ S₂.Correct ∧
      (∀ (pw : Bool) (A : CombROAdversary Bool (Fin 16) (Fin 16) Unit (Fin 16) (Fin 16)),
        (∀ v, (A v).IsQueryBounded 2) →
        Game.advantage (seqCombineROMKeyIndGame S₁ S₂ pw A false)
          (seqCombineROMKeyIndGame S₁ S₂ pw A true) ≤ (2 : ℝ≥0) / 16) ∧
      ((2 : ℝ≥0) / 16 < 1) := by
  intro S₁
  obtain ⟨h2, _, hzero⟩ := idealFin16_spec (Fin 16)
  have h1 : S₁.Correct := fun _ _ h => by
    supp_cases h [S₁]
    exact ⟨rfl, rfl⟩
  refine ⟨h1, h2, fun pw A hq => ?_, by norm_num⟩
  rw [seqCombineROMKeyIndGame_eq_combKeyIndGame _ _ h1,
    seqCombineROMKeyIndGame_eq_combKeyIndGame _ _ h1]
  have hz : pakeRandPwKeyIndAdv (idealFin16 (Fin 16)) (PMF.uniformOfFintype (Fin 16))
      (stage2Reduction S₁ (ProbComp.uniform (Fin 16)) pw A) = 0 :=
    le_antisymm (pakeRandPwKeyIndAdv_le_of_forall _ _ _ fun eprs _ => (hzero eprs _).le) zero_le
  have hmin := seqCombine_passiveKeyInd_adv_le_min S₁ (idealFin16 (Fin 16))
    (ProbComp.eval_uniform (Fin 16)) pw A hq
  simpa [combKeyIndAdv, hz] using hmin.trans (min_le_right _ _)

private def toyEncQ : CombROQuery Bool Bool Bool Bool Bool ↪ List Bool where
  toFun
    | .eff pw th₁ k₁ => [false, pw, th₁, k₁]
    | .kdf k₂ th₂ k₁ => [true, k₂, th₂, k₁]
  inj' := by rintro (⟨_, _, _⟩ | ⟨_, _, _⟩) (⟨_, _, _⟩ | ⟨_, _, _⟩) h <;> cases h <;> rfl

private def toyDecQ : List Bool → Option (CombROQuery Bool Bool Bool Bool Bool)
  | [false, pw, th₁, k₁] => some (.eff pw th₁ k₁)
  | [true, k₂, th₂, k₁] => some (.kdf k₂ th₂ k₁)
  | _ => none

/-- Non-vacuity witness for **`CombROEncCtx`** and the strict-PPT reduction certificates
(`isPPTOn_stage1Reduction` and `isPPTOn_stage2Reduction`) on a concrete 1-query `IsOraclePPTOn`
word adversary. -/
private example :
    ∃ (ctx : CombROEncCtx Bool Bool Bool Bool Bool Bool false)
      (S₁ : StagePAKE Bool Bool Bool) (S₂ : StagePAKE Bool Bool Bool)
      (AWord : PAKEView (CombTranscript Bool Bool) Bool → FunctionOracleComp Unit Bool),
      (∀ v, (ctx.codec.adapt (AWord v)).IsQueryBounded 1) ∧
        IsPPTOn (encPAKEView ctx.encT₁ ctx.encK₁) encBool
          (stage1Reduction S₂ (ProbComp.uniform Bool) false fun v => ctx.codec.adapt (AWord v)) ∧
        IsPPTOn (encProd ctx.encKOut (encPAKEView ctx.encT₂ ctx.encK₂)) encBool
          (stage2Reduction S₁ (ProbComp.uniform Bool) false
            fun v => ctx.codec.adapt (AWord v)) := by
  have hisSome : ComputableInPolyTime (fun w : List Bool => (toyDecQ w).isSome)
      encBits encBool := by
    have heq : (fun w : List Bool => (toyDecQ w).isSome) = fun w => decide (w.length = 4) := by
      funext w
      rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> try cases a
      all_goals rfl
    rw [heq]
    realize_ppt
  let ctx : CombROEncCtx Bool Bool Bool Bool Bool Bool false :=
    { encT₁ := encBool, encK₁ := encBool, encKOut := encBool, encT₂ := encBool, encK₂ := encBool,
      encQ := toyEncQ, decQ := toyDecQ,
      hdecQ := fun w q => ⟨fun h => by
        rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> try cases a
        all_goals cases h
        all_goals rfl,
        fun h => by
          subst h
          cases q <;> rfl⟩,
      hisSome := hisSome,
      heff := by
        change ComputableInPolyTime (fun p : Bool × Bool => [false, false, p.1, p.2]) _ _
        realize_ppt,
      hkdf := by
        change ComputableInPolyTime (fun p : PAKEView Bool Bool × Bool =>
          [true, p.1.key, p.1.transcript, p.2]) _ _
        realize_ppt }
  let S₁ : StagePAKE Bool Bool Bool :=
    ⟨fun _ _ => (fun k => ⟨false, false, k, k⟩) <$> ProbComp.uniform Bool⟩
  let S₂ : StagePAKE Bool Bool Bool := pwLeakingStage Bool false
  let AWord : PAKEView (CombTranscript Bool Bool) Bool → FunctionOracleComp Unit Bool := fun v => do
    let r ← List.take 1 <$> ProbOracleComp.query ((), [true, false, v.transcript.stage2, v.key])
    return decide (r = [v.key])
  have hsample : IsPPTOn encUnit ctx.encKOut fun _ => ProbComp.uniform Bool :=
    isPPTOn_uniform_bool encUnit
  have hS₁ : IsPPTOn encUnit (encStageOutcome ctx.encT₁ ctx.encK₁)
      fun _ => S₁.execute false false := by
    dsimp only [S₁, ctx]
    realize_ppt
  have hS₂ : IsPPTOn ctx.encKOut (encStageOutcome ctx.encT₂ ctx.encK₂) fun e => S₂.execute e e := by
    unfold S₂ pwLeakingStage
    realize_ppt
  have hA : IsOraclePPTOn (encPAKEView (encCombTranscript ctx.encT₁ ctx.encT₂) ctx.encKOut)
      encBool AWord := by
    dsimp only [AWord, ctx]
    realize_ppt
  refine ⟨ctx, S₁, S₂, AWord, fun v => ?_,
    isPPTOn_stage1Reduction ctx hsample S₂ hS₂ AWord hA,
    isPPTOn_stage2Reduction ctx hsample S₁ hS₁ AWord hA⟩
  exact ctx.codec.isQueryBounded_adapt
    (((OracleComp.isCostBounded_map_iff (List.take 1) _ 1).mpr
      (OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) (fun _ => 1))
        (Sum.inr ((), [true, false, v.transcript.stage2, v.key])))).bind
      fun r => OracleComp.IsCostBounded.pure (decide (r = [v.key])) 0)

end Cslib.Crypto.Protocols.PAKE
