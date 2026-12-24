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
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Passive Single-Session Security of the Sequential PAKE Combiner

Formalizes the abstract two-stage **Sequential PAKE Combiner** (`seqCombine S₁ S₂`) specified for
CPaceOQUAKE in `draft-vos-cfrg-pqpake.md` (commit `b07674277361`, §6.1, §7, §11.1-11.3, §A.5;
building on Hesse-Rosenberg, ePrint 2024/1621, locator not verified; Lyu-Liu, ePrint 2024/1630,
locator not verified; Vos et al., ePrint 2025/1343, locator not verified). Stage 1 outputs
`(th₁, key₁)`, `CombROQuery.eff` derives `eprs = H_eff(pw, th₁, key₁)` (§6.1, §7.2-7.4), Stage 2
runs on `eprs` to output `(th₂, key₂)`, and `CombROQuery.kdf` derives the final session key
`H_kdf(key₂, th₂, key₁)` (§7.2-7.4).

## Security model and scope

Proves **concrete single-session, passive real-vs-random key-indistinguishability and passive
transcript password-hiding bounds in the classical lazy ROM** against `q`-query adaptive
adversaries across **both matching (`pwC = pwS`) and mismatching (`pwC ≠ pwS`) password pairs**,
observing both parties' transcripts and session keys (`StageOutcome`). In the ideal world,
matching sessions receive one shared uniform key `(k, k)` while mismatching sessions receive two
independent uniform keys `(kC, kS)`.

Also proves **eager-ROM equivalences** (`seqCombineROMKeyIndGame_eq_combKeyIndGame`,
`seqCombineROMTranscriptGame_eq_combTranscriptGame`) showing that `combKeyIndGame` and
`combTranscriptGame` faithfully execute `seqCombine` (on matching sessions under Stage correctness,
and on mismatching sessions unconditionally), plus **fixed-parameter strict-PPT efficiency
certificates** (`CombROEncCtx`, `isPPTOn_stage1Reduction`, `isPPTOn_stage2Reduction`,
`isPPTOn_pwHidingStage1Reduction`) for fixed `(pwC, pwS)` and `sampleOut`.

Abstracts each stage's honest execution as a closed `ProbComp` (internal stage random oracles are
outside `CombROQuery`) and abstracts CPaceOQUAKE §7's `public_context2 = EncodePublicContext(sid =
th₁)` context chaining into the paired transcript `CombTranscript = (th₁, th₂)`. Active sessions,
multi-session UC security, Stage-2 computational password hiding, and QROM bounds (§11.2) remain
open.

## Main results

* `seqCombine_honest_correctness`: matching passwords yield equal transcripts and session keys.
* `seqCombineROMKeyIndGame_eq_combKeyIndGame`, `seqCombineROMTranscriptGame_eq_combTranscriptGame`:
  eager-ROM equivalence linking `seqCombine` to `combKeyIndGame` and `combTranscriptGame` for both
  matching and mismatching password pairs.
* `seqCombine_adv_le_stage1`, `seqCombine_adv_le_stage2`, `seqCombine_passiveKeyInd_adv_le_min`,
  `seqCombine_adv_le_stage1_mismatch`, `seqCombine_adv_le_stage2_mismatch`,
  `seqCombine_passiveKeyInd_adv_le_min_mismatch`: Stage-1-secure, Stage-2-secure (under
  known-password passive key indistinguishability), and combined `min` passive
  key-indistinguishability reductions for matching (`q / |Kᵢ|` loss) and mismatching
  (`(2 * q + 1) / |K₁|` and `(2 * q + 1) / |K₂| + 1 / |KOut|` loss) sessions (§A.5).
* `seqCombine_passwordHiding_of_stage1`, `parallelCombiner_leaks_if_stage2_leaks_pw`: sequential
  passive transcript password hiding from Stage 1 (across both matching and mismatching sessions)
  vs. failure of parallel composition (§7, §11.1, §11.3).
* `CombROEncCtx`, `isPPTOn_stage1Reduction`, `isPPTOn_stage2Reduction`,
  `isPPTOn_pwHidingStage1Reduction`: fixed-parameter strict-PPT efficiency certificates for the
  three public reductions across both matching and mismatching `(pwC, pwS)`.

## References

* J. Vos, S. Jarecki, C. A. Wood, `draft-vos-cfrg-pqpake.md` (commit `b07674277361`),
  §6.1, §7 (§7.2-7.4), §11.1-11.3, §A.5.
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
/-- Public view handed to a single-party passive key-indistinguishability distinguisher. -/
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

/-- Domain-separated RO query of the sequential PAKE combiner (§6.1, §7.2-7.4). -/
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

/-- Unconditional password hiding (§11.3): joint `(clientTranscript, serverTranscript)` law is
independent of `(pwC, pwS)` across both matching and mismatching sessions. -/
@[expose] def IsUnconditionallyPasswordHiding (S : StagePAKE PW T K) : Prop :=
  ∀ pwC₁ pwS₁ pwC₂ pwS₂,
    (ProbComp.eval (S.execute pwC₁ pwS₁)).map
        (fun out => (out.clientTranscript, out.serverTranscript)) =
      (ProbComp.eval (S.execute pwC₂ pwS₂)).map
        (fun out => (out.clientTranscript, out.serverTranscript))

/-- Unconditional password hiding gives zero advantage to any joint transcript distinguisher. -/
theorem IsUnconditionallyPasswordHiding.transcript_advantage_eq_zero {S : StagePAKE PW T K}
    (hph : S.IsUnconditionallyPasswordHiding) (pwC₁ pwS₁ pwC₂ pwS₂ : PW) (D : T × T → Game) :
    Game.advantage
      ((ProbComp.eval (S.execute pwC₁ pwS₁)).bind fun out =>
        D (out.clientTranscript, out.serverTranscript))
      ((ProbComp.eval (S.execute pwC₂ pwS₂)).bind fun out =>
        D (out.clientTranscript, out.serverTranscript)) = 0 := by
  have h (pwC pwS : PW) :
      ((ProbComp.eval (S.execute pwC pwS)).bind fun out =>
        D (out.clientTranscript, out.serverTranscript)) =
      ((ProbComp.eval (S.execute pwC pwS)).map
        fun out => (out.clientTranscript, out.serverTranscript)).bind D :=
    (PMF.bind_map _ _ _).symm
  rw [h pwC₁ pwS₁, h pwC₂ pwS₂, hph pwC₁ pwS₁ pwC₂ pwS₂, Game.advantage_self]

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

/-- Passive key-indistinguishability distinguisher against a single PAKE stage, observing both
parties' transcripts and candidate session keys. -/
abbrev StageDistinguisher (T K : Type) : Type := StageOutcome T K → ProbComp Bool
/-- Known-password passive key-indistinguishability distinguisher receiving
`((pwC, pwS), outcome)`. -/
abbrev PwStageDistinguisher (PW T K : Type) : Type :=
  (PW × PW) × StageOutcome T K → ProbComp Bool
/-- Adaptive random-oracle distinguisher against `seqCombine`, observing both parties' transcripts
and candidate session keys. -/
abbrev CombROAdversary (PW T₁ K₁ T₂ K₂ KOut : Type) : Type :=
  StageOutcome (CombTranscript T₁ T₂) KOut →
    ProbOracleComp (fun _ : CombROQuery PW T₁ K₁ T₂ K₂ => KOut) Bool
/-- Adaptive random-oracle transcript distinguisher observing `(clientTranscript, serverTranscript)`
for password-hiding games. -/
abbrev CombTranscriptAdversary (PW T₁ K₁ T₂ K₂ KOut : Type) : Type :=
  CombTranscript T₁ T₂ × CombTranscript T₁ T₂ →
    ProbOracleComp (fun _ : CombROQuery PW T₁ K₁ T₂ K₂ => KOut) Bool

/-- Diagonal uniform password-pair distribution `(e, e)` for matching sessions. -/
@[expose] noncomputable def diagUniform [Fintype KOut] [Nonempty KOut] : PMF (KOut × KOut) :=
  (PMF.uniformOfFintype KOut).map fun e => (e, e)

/-- Single-stage real-vs-random session-key distinguishing game at password pair `(pwC, pwS)`:
in the ideal world, matching sessions (`pwC = pwS`) receive one shared uniform key `(kRand, kRand)`
and mismatching sessions (`pwC ≠ pwS`) receive two independent uniform keys `(kC, kS)`. -/
@[expose] noncomputable def pakeKeyIndGame [DecidableEq PW] [Fintype K] [Nonempty K]
    (S : StagePAKE PW T K) (pwC pwS : PW) (A : StageDistinguisher T K) (ideal : Bool) : Game :=
  (ProbComp.eval (S.execute pwC pwS)).bind fun out =>
    if ideal then
      if pwC = pwS then
        (PMF.uniformOfFintype K).bind fun kRand =>
          ProbComp.eval (A ⟨out.clientTranscript, out.serverTranscript, kRand, kRand⟩)
      else
        (PMF.uniformOfFintype K).bind fun kC =>
          (PMF.uniformOfFintype K).bind fun kS =>
            ProbComp.eval (A ⟨out.clientTranscript, out.serverTranscript, kC, kS⟩)
    else ProbComp.eval (A out)

/-- Single-stage real-vs-random key-indistinguishability advantage at `(pwC, pwS)`. -/
@[expose] noncomputable def pakeKeyIndAdv [DecidableEq PW] [Fintype K] [Nonempty K]
    (S : StagePAKE PW T K) (pwC pwS : PW) (A : StageDistinguisher T K) : ℝ≥0 :=
  Game.advantage (pakeKeyIndGame S pwC pwS A false) (pakeKeyIndGame S pwC pwS A true)

/-- Known-password random-password-pair passive key-indistinguishability game: draws
`(pwC, pwS) ← pwDist` and hands `((pwC, pwS), outcome)` to `A`. -/
@[expose] noncomputable def pakeRandPwKeyIndGame [DecidableEq PW] [Fintype K] [Nonempty K]
    (S : StagePAKE PW T K) (pwDist : PMF (PW × PW)) (A : PwStageDistinguisher PW T K)
    (ideal : Bool) : Game :=
  pwDist.bind fun p => pakeKeyIndGame S p.1 p.2 (fun out => A (p, out)) ideal

/-- Distinguishing advantage in the known-password game `pakeRandPwKeyIndGame`. -/
@[expose] noncomputable def pakeRandPwKeyIndAdv [DecidableEq PW] [Fintype K] [Nonempty K]
    (S : StagePAKE PW T K) (pwDist : PMF (PW × PW)) (A : PwStageDistinguisher PW T K) : ℝ≥0 :=
  Game.advantage (pakeRandPwKeyIndGame S pwDist A false) (pakeRandPwKeyIndGame S pwDist A true)

/-- Any uniform per-password-pair advantage bound transfers directly to `pakeRandPwKeyIndAdv`. -/
theorem pakeRandPwKeyIndAdv_le_of_forall [DecidableEq PW] [Fintype K] [Nonempty K]
    (S : StagePAKE PW T K) (pwDist : PMF (PW × PW)) (A : PwStageDistinguisher PW T K) {ε : ℝ≥0}
    (h : ∀ p ∈ pwDist.support, pakeKeyIndAdv S p.1 p.2 (fun out => A (p, out)) ≤ ε) :
    pakeRandPwKeyIndAdv S pwDist A ≤ ε :=
  Game.advantage_bind_le_of_support pwDist _ _ h

/-- Initial RO cache for a matching-password session (`pwC = pwS`): programs `H_eff`, plus `H_kdf`
iff `ideal = false`. -/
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

/-- Initial RO cache for a mismatching-password session (`pwC ≠ pwS`): programs both distinct
`H_eff` queries, plus both `H_kdf` queries (client first so colliding `H_kdf` queries resolve to
`kC`) when `ideal = false`. -/
@[expose] def combMismatchInitCache (pwC pwS : PW) (out₁ : StageOutcome T₁ K₁)
    (eprsC eprsS : KOut) (out₂ : StageOutcome T₂ K₂) (kC kS : KOut) (ideal : Bool) :
    List (CombROQuery PW T₁ K₁ T₂ K₂ × KOut) :=
  let eff := [(.eff pwS out₁.serverTranscript out₁.serverKey, eprsS),
    (.eff pwC out₁.clientTranscript out₁.clientKey, eprsC)]
  if ideal then eff
  else (.kdf out₂.clientKey out₂.clientTranscript out₁.clientKey, kC) ::
    (.kdf out₂.serverKey out₂.serverTranscript out₁.serverKey, kS) :: eff

/-- In the ideal world (`ideal = true`), `combMismatchInitCache` programs only the two `H_eff`
queries. -/
@[simp]
theorem combMismatchInitCache_true (pwC pwS : PW) (out₁ : StageOutcome T₁ K₁)
    (eprsC eprsS : KOut) (out₂ : StageOutcome T₂ K₂) (kC kS : KOut) :
    combMismatchInitCache pwC pwS out₁ eprsC eprsS out₂ kC kS true =
      [(.eff pwS out₁.serverTranscript out₁.serverKey, eprsS),
       (.eff pwC out₁.clientTranscript out₁.clientKey, eprsC)] := rfl

/-- In the real world (`ideal = false`), `combMismatchInitCache` programs both `H_kdf` queries
ahead of both `H_eff` queries. -/
@[simp]
theorem combMismatchInitCache_false (pwC pwS : PW) (out₁ : StageOutcome T₁ K₁)
    (eprsC eprsS : KOut) (out₂ : StageOutcome T₂ K₂) (kC kS : KOut) :
    combMismatchInitCache pwC pwS out₁ eprsC eprsS out₂ kC kS false =
      [(.kdf out₂.clientKey out₂.clientTranscript out₁.clientKey, kC),
       (.kdf out₂.serverKey out₂.serverTranscript out₁.serverKey, kS),
       (.eff pwS out₁.serverTranscript out₁.serverKey, eprsS),
       (.eff pwC out₁.clientTranscript out₁.clientKey, eprsC)] := rfl

/-- Server session key in a mismatching-password (`pwC ≠ pwS`) real-world lazy-ROM execution:
equals `kC` iff both parties evaluate the identical `H_kdf` query, else independent `kS`. -/
@[expose] def combMismatchServerKey [DecidableEq K₁] [DecidableEq T₂] [DecidableEq K₂]
    (out₁ : StageOutcome T₁ K₁) (out₂ : StageOutcome T₂ K₂) (kC kS : KOut) : KOut :=
  if (out₂.serverKey, out₂.serverTranscript, out₁.serverKey) =
      (out₂.clientKey, out₂.clientTranscript, out₁.clientKey) then kC else kS

section DecQueries
variable [DecidableEq PW] [DecidableEq T₁] [DecidableEq K₁] [DecidableEq T₂] [DecidableEq K₂]

/-- Run a combiner RO computation against lazy memoization of `sampleOut` from `cache`. -/
@[expose] def runCombRO (sampleOut : ProbComp KOut)
    (prog : ProbOracleComp (fun _ : CombROQuery PW T₁ K₁ T₂ K₂ => KOut) Bool)
    (cache : List (CombROQuery PW T₁ K₁ T₂ K₂ × KOut)) : ProbComp Bool :=
  Prod.fst <$> ((prog.runState (Cslib.memoize fun _ => sampleOut)).run cache)

/-- Single-bit Stage-1 simulation helper for `stage1Reduction` on `(pwC, pwS)`. -/
@[expose] def stage1BitReduction (S₂ : StagePAKE KOut T₂ K₂) (sampleOut : ProbComp KOut)
    (pwC pwS : PW) (A : CombROAdversary PW T₁ K₁ T₂ K₂ KOut) (ideal : Bool) :
    StageDistinguisher T₁ K₁ :=
  fun out₁ =>
    if pwC = pwS then do
      let eprs ← sampleOut
      let out₂ ← S₂.execute eprs eprs
      let kChal ← sampleOut
      runCombRO sampleOut
        (A ⟨⟨out₁.clientTranscript, out₂.clientTranscript⟩,
          ⟨out₁.serverTranscript, out₂.serverTranscript⟩, kChal, kChal⟩)
        (combInitCache pwC out₁.clientTranscript out₁.clientKey eprs
          out₂.clientKey out₂.clientTranscript kChal ideal)
    else do
      let eprsC ← sampleOut
      let eprsS ← sampleOut
      let out₂ ← S₂.execute eprsC eprsS
      let kC ← sampleOut
      let kS ← sampleOut
      let kSOut := if ideal then kS else combMismatchServerKey out₁ out₂ kC kS
      runCombRO sampleOut
        (A ⟨⟨out₁.clientTranscript, out₂.clientTranscript⟩,
          ⟨out₁.serverTranscript, out₂.serverTranscript⟩, kC, kSOut⟩)
        (combMismatchInitCache pwC pwS out₁ eprsC eprsS out₂ kC kS ideal)

/-- Single hidden-bit Stage-1 reduction for `seqCombine` on `(pwC, pwS)`. -/
@[expose] noncomputable def stage1Reduction (S₂ : StagePAKE KOut T₂ K₂) (sampleOut : ProbComp KOut)
    (pwC pwS : PW) (A : CombROAdversary PW T₁ K₁ T₂ K₂ KOut) : StageDistinguisher T₁ K₁ :=
  fun out₁ => do
    let bit ← ProbComp.uniform Bool
    let guess ← stage1BitReduction S₂ sampleOut pwC pwS A bit out₁
    return guess ^^ bit

/-- Stage-2 reduction for `seqCombine` on `(pwC, pwS)` given `((eprsC, eprsS), out₂)`. -/
@[expose] def stage2Reduction (S₁ : StagePAKE PW T₁ K₁) (sampleOut : ProbComp KOut)
    (pwC pwS : PW) (A : CombROAdversary PW T₁ K₁ T₂ K₂ KOut) :
    PwStageDistinguisher KOut T₂ K₂ :=
  fun ((eprsC, eprsS), out₂) => do
    let out₁ ← S₁.execute pwC pwS
    if pwC = pwS then do
      let kChal ← sampleOut
      runCombRO sampleOut
        (A ⟨⟨out₁.clientTranscript, out₂.clientTranscript⟩,
          ⟨out₁.serverTranscript, out₂.serverTranscript⟩, kChal, kChal⟩)
        (combInitCache pwC out₁.clientTranscript out₁.clientKey eprsC
          out₂.clientKey out₂.clientTranscript kChal false)
    else do
      let kC ← sampleOut
      let kS ← sampleOut
      let kSOut := combMismatchServerKey out₁ out₂ kC kS
      runCombRO sampleOut
        (A ⟨⟨out₁.clientTranscript, out₂.clientTranscript⟩,
          ⟨out₁.serverTranscript, out₂.serverTranscript⟩, kC, kSOut⟩)
        (combMismatchInitCache pwC pwS out₁ eprsC eprsS out₂ kC kS false)

/-- Stage-1 reduction for passive transcript password hiding of `seqCombine` on `(pwC, pwS)`. -/
@[expose] def pwHidingStage1Reduction (S₂ : StagePAKE KOut T₂ K₂) (sampleOut : ProbComp KOut)
    (pwC pwS : PW) (A : CombTranscriptAdversary PW T₁ K₁ T₂ K₂ KOut) :
    StageDistinguisher T₁ K₁ :=
  fun out₁ =>
    if pwC = pwS then do
      let eprs ← sampleOut
      let out₂ ← S₂.execute eprs eprs
      runCombRO sampleOut
        (A (⟨out₁.clientTranscript, out₂.clientTranscript⟩,
          ⟨out₁.serverTranscript, out₂.serverTranscript⟩))
        [(.eff pwC out₁.clientTranscript out₁.clientKey, eprs)]
    else do
      let eprsC ← sampleOut
      let eprsS ← sampleOut
      let out₂ ← S₂.execute eprsC eprsS
      runCombRO sampleOut
        (A (⟨out₁.clientTranscript, out₂.clientTranscript⟩,
          ⟨out₁.serverTranscript, out₂.serverTranscript⟩))
        [(.eff pwS out₁.serverTranscript out₁.serverKey, eprsS),
         (.eff pwC out₁.clientTranscript out₁.clientKey, eprsC)]

variable [Fintype KOut] [Nonempty KOut]

/-- Lazy random-oracle passive key-indistinguishability game for `seqCombine S₁ S₂` on `(pwC, pwS)`
(§7, §A.5). Faithfully represents eager-ROM execution of `seqCombine` on matching sessions under
`S₁.Correct ∧ S₂.Correct` and on mismatching sessions unconditionally
(`seqCombineROMKeyIndGame_eq_combKeyIndGame`). -/
@[expose] noncomputable def combKeyIndGame (S₁ : StagePAKE PW T₁ K₁) (S₂ : StagePAKE KOut T₂ K₂)
    (pwC pwS : PW) (A : CombROAdversary PW T₁ K₁ T₂ K₂ KOut) (ideal : Bool) : Game :=
  (ProbComp.eval (S₁.execute pwC pwS)).bind fun out₁ =>
    if pwC = pwS then
      (PMF.uniformOfFintype KOut).bind fun eprs =>
        (ProbComp.eval (S₂.execute eprs eprs)).bind fun out₂ =>
          (PMF.uniformOfFintype KOut).bind fun kChal =>
            (ProbOracleComp.runWith (Cslib.memoize fun _ => PMF.uniformOfFintype KOut)
              (A ⟨⟨out₁.clientTranscript, out₂.clientTranscript⟩,
                ⟨out₁.serverTranscript, out₂.serverTranscript⟩, kChal, kChal⟩)
              (combInitCache pwC out₁.clientTranscript out₁.clientKey eprs
                out₂.clientKey out₂.clientTranscript kChal ideal)).map Prod.fst
    else
      (PMF.uniformOfFintype KOut).bind fun eprsC =>
        (PMF.uniformOfFintype KOut).bind fun eprsS =>
          (ProbComp.eval (S₂.execute eprsC eprsS)).bind fun out₂ =>
            (PMF.uniformOfFintype KOut).bind fun kC =>
              (PMF.uniformOfFintype KOut).bind fun kS =>
                let kSOut := if ideal then kS else combMismatchServerKey out₁ out₂ kC kS
                (ProbOracleComp.runWith (Cslib.memoize fun _ => PMF.uniformOfFintype KOut)
                  (A ⟨⟨out₁.clientTranscript, out₂.clientTranscript⟩,
                    ⟨out₁.serverTranscript, out₂.serverTranscript⟩, kC, kSOut⟩)
                  (combMismatchInitCache pwC pwS out₁ eprsC eprsS out₂ kC kS ideal)).map Prod.fst

/-- Passive key-indistinguishability advantage of `A` against `seqCombine S₁ S₂` on `(pwC, pwS)`
in the lazy ROM. -/
@[expose] noncomputable def combKeyIndAdv (S₁ : StagePAKE PW T₁ K₁) (S₂ : StagePAKE KOut T₂ K₂)
    (pwC pwS : PW) (A : CombROAdversary PW T₁ K₁ T₂ K₂ KOut) : ℝ≥0 :=
  Game.advantage (combKeyIndGame S₁ S₂ pwC pwS A false) (combKeyIndGame S₁ S₂ pwC pwS A true)

/-- Passive transcript password-hiding game for `seqCombine S₁ S₂` on `(pwC, pwS)` in the lazy ROM.
Faithfully represents eager-ROM execution of `seqCombine` on matching sessions under `S₁.Correct`
and on mismatching sessions unconditionally (`seqCombineROMTranscriptGame_eq_combTranscriptGame`).
-/
@[expose] noncomputable def combTranscriptGame (S₁ : StagePAKE PW T₁ K₁)
    (S₂ : StagePAKE KOut T₂ K₂) (pwC pwS : PW)
    (A : CombTranscriptAdversary PW T₁ K₁ T₂ K₂ KOut) : Game :=
  (ProbComp.eval (S₁.execute pwC pwS)).bind fun out₁ =>
    if pwC = pwS then
      (PMF.uniformOfFintype KOut).bind fun eprs =>
        (ProbComp.eval (S₂.execute eprs eprs)).bind fun out₂ =>
          (ProbOracleComp.runWith (Cslib.memoize fun _ => PMF.uniformOfFintype KOut)
            (A (⟨out₁.clientTranscript, out₂.clientTranscript⟩,
              ⟨out₁.serverTranscript, out₂.serverTranscript⟩))
            [(.eff pwC out₁.clientTranscript out₁.clientKey, eprs)]).map Prod.fst
    else
      (PMF.uniformOfFintype KOut).bind fun eprsC =>
        (PMF.uniformOfFintype KOut).bind fun eprsS =>
          (ProbComp.eval (S₂.execute eprsC eprsS)).bind fun out₂ =>
            (ProbOracleComp.runWith (Cslib.memoize fun _ => PMF.uniformOfFintype KOut)
              (A (⟨out₁.clientTranscript, out₂.clientTranscript⟩,
                ⟨out₁.serverTranscript, out₂.serverTranscript⟩))
              [(.eff pwS out₁.serverTranscript out₁.serverKey, eprsS),
               (.eff pwC out₁.clientTranscript out₁.clientKey, eprsC)]).map Prod.fst

/-- Eager random-oracle passive key-indistinguishability game directly executing `seqCombine S₁ S₂`
on `(pwC, pwS)` with a uniformly sampled random oracle `f : CombROQuery → KOut` (§7, §11.1). -/
@[expose] noncomputable def seqCombineROMKeyIndGame
    [Fintype PW] [Fintype T₁] [Fintype K₁] [Fintype T₂] [Fintype K₂]
    (S₁ : StagePAKE PW T₁ K₁) (S₂ : StagePAKE KOut T₂ K₂)
    (pwC pwS : PW) (A : CombROAdversary PW T₁ K₁ T₂ K₂ KOut) (ideal : Bool) : Game :=
  (PMF.uniformOfFintype (CombROQuery PW T₁ K₁ T₂ K₂ → KOut)).bind fun f =>
    (ProbComp.eval ((seqCombine S₁ S₂ (fun p th₁ k₁ => f (.eff p th₁ k₁))
      (fun k₂ th₂ k₁ => f (.kdf k₂ th₂ k₁))).execute pwC pwS)).bind fun out =>
      if ideal then
        if pwC = pwS then
          (PMF.uniformOfFintype KOut).bind fun kRand =>
            OracleComp.interpret
              (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (f q)))
              (A ⟨out.clientTranscript, out.serverTranscript, kRand, kRand⟩)
        else
          (PMF.uniformOfFintype KOut).bind fun kC =>
            (PMF.uniformOfFintype KOut).bind fun kS =>
              OracleComp.interpret
                (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (f q)))
                (A ⟨out.clientTranscript, out.serverTranscript, kC, kS⟩)
      else
        OracleComp.interpret
          (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (f q))) (A out)

/-- Eager random-oracle passive transcript password-hiding game executing `seqCombine S₁ S₂`
directly on `(pwC, pwS)` with a uniformly sampled random oracle `f : CombROQuery → KOut` (§7,
§11.3). -/
@[expose] noncomputable def seqCombineROMTranscriptGame
    [Fintype PW] [Fintype T₁] [Fintype K₁] [Fintype T₂] [Fintype K₂]
    (S₁ : StagePAKE PW T₁ K₁) (S₂ : StagePAKE KOut T₂ K₂)
    (pwC pwS : PW) (A : CombTranscriptAdversary PW T₁ K₁ T₂ K₂ KOut) : Game :=
  (PMF.uniformOfFintype (CombROQuery PW T₁ K₁ T₂ K₂ → KOut)).bind fun f =>
    (ProbComp.eval ((seqCombine S₁ S₂ (fun p th₁ k₁ => f (.eff p th₁ k₁))
      (fun k₂ th₂ k₁ => f (.kdf k₂ th₂ k₁))).execute pwC pwS)).bind fun out =>
      OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (f q)))
        (A (out.clientTranscript, out.serverTranscript))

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

private noncomputable def combBind4 (S₁ : StagePAKE PW T₁ K₁) (S₂ : StagePAKE KOut T₂ K₂)
    (pwC pwS : PW) (f : StageOutcome T₁ K₁ → KOut → KOut → StageOutcome T₂ K₂ → Game) : Game :=
  (ProbComp.eval (S₁.execute pwC pwS)).bind fun out₁ =>
    (PMF.uniformOfFintype KOut).bind fun eprsC => (PMF.uniformOfFintype KOut).bind fun eprsS =>
      (ProbComp.eval (S₂.execute eprsC eprsS)).bind fun out₂ => f out₁ eprsC eprsS out₂

private theorem advantage_combBind4_le (S₁ : StagePAKE PW T₁ K₁) (S₂ : StagePAKE KOut T₂ K₂)
    (pwC pwS : PW) (f g : StageOutcome T₁ K₁ → KOut → KOut → StageOutcome T₂ K₂ → Game) {ε : ℝ≥0}
    (h : ∀ o₁ eC eS o₂, Game.advantage (f o₁ eC eS o₂) (g o₁ eC eS o₂) ≤ ε) :
    Game.advantage (combBind4 S₁ S₂ pwC pwS f) (combBind4 S₁ S₂ pwC pwS g) ≤ ε := by
  unfold combBind4
  peel_binds
  exact h _ _ _ _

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

private theorem seqCombineROM_peel_out1
    [Fintype PW] [Fintype T₁] [Fintype K₁] [Fintype T₂] [Fintype K₂]
    (S₁ : StagePAKE PW T₁ K₁) (S₂ : StagePAKE KOut T₂ K₂) (pwC pwS : PW)
    (G : StageOutcome (CombTranscript T₁ T₂) KOut →
      (CombROQuery PW T₁ K₁ T₂ K₂ → KOut) → Game) :
    ((PMF.uniformOfFintype (CombROQuery PW T₁ K₁ T₂ K₂ → KOut)).bind fun f =>
      (ProbComp.eval ((seqCombine S₁ S₂ (fun p th₁ k₁ => f (.eff p th₁ k₁))
        (fun k₂ th₂ k₁ => f (.kdf k₂ th₂ k₁))).execute pwC pwS)).bind fun out => G out f) =
      (ProbComp.eval (S₁.execute pwC pwS)).bind fun out₁ =>
        (RandomOracle.complete (fun _ => PMF.uniformOfFintype KOut) (fun _ => none)).bind
          fun f => (ProbComp.eval (S₂.execute (f (.eff pwC out₁.clientTranscript out₁.clientKey))
            (f (.eff pwS out₁.serverTranscript out₁.serverKey)))).bind fun out₂ =>
              G ⟨⟨out₁.clientTranscript, out₂.clientTranscript⟩,
                ⟨out₁.serverTranscript, out₂.serverTranscript⟩,
                f (.kdf out₂.clientKey out₂.clientTranscript out₁.clientKey),
                f (.kdf out₂.serverKey out₂.serverTranscript out₁.serverKey)⟩ f := by
  have hcomp : PMF.uniformOfFintype (CombROQuery PW T₁ K₁ T₂ K₂ → KOut) =
      RandomOracle.complete (fun _ => PMF.uniformOfFintype KOut) (fun _ => none) := by
    simp only [RandomOracle.complete, Option.elim_none, PMF.pi_uniformOfFintype]
  simp only [seqCombine, pmf_norm, hcomp]
  rw [PMF.bind_comm]

private theorem complete_bind_peel_none {Q β : Type} [Fintype Q] [DecidableEq Q]
    (c : ROCache Q KOut) (q : Q) (hc : c q = none) (F : KOut → (Q → KOut) → PMF β) :
    (RandomOracle.complete (fun _ => PMF.uniformOfFintype KOut) c).bind (fun f => F (f q) f) =
      (PMF.uniformOfFintype KOut).bind fun v =>
        (RandomOracle.complete (fun _ => PMF.uniformOfFintype KOut)
          (Function.update c q (some v))).bind (F v) := by
  rw [← RandomOracle.answer_bind_complete (fun _ => PMF.uniformOfFintype KOut) c q
      (fun x f => F x.1 f) (fun _ _ _ => rfl),
    RandomOracle.answer_of_none _ c q hc, PMF.bind_map]
  rfl

private theorem complete_bind_peel_some {Q β : Type} [Fintype Q]
    (c : ROCache Q KOut) (q : Q) (v : KOut) (hc : c q = some v)
    (F : KOut → (Q → KOut) → PMF β) :
    (RandomOracle.complete (fun _ => PMF.uniformOfFintype KOut) c).bind (fun f => F (f q) f) =
      (RandomOracle.complete (fun _ => PMF.uniformOfFintype KOut) c).bind (F v) := by
  classical
  rw [← RandomOracle.answer_bind_complete (fun _ => PMF.uniformOfFintype KOut) c q
      (fun x f => F x.1 f) (fun _ _ _ => rfl),
    RandomOracle.answer_of_some _ c q v hc, PMF.pure_bind]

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
  rw [seqCombineROM_peel_out1, combBind3]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun out₁ hout₁ => ?_
  obtain ⟨ht₁, hk₁⟩ := h₁ pw out₁ hout₁
  let qEff : CombROQuery PW T₁ K₁ T₂ K₂ := .eff pw out₁.clientTranscript out₁.clientKey
  have hqS : (CombROQuery.eff pw out₁.serverTranscript out₁.serverKey :
      CombROQuery PW T₁ K₁ T₂ K₂) = qEff := by
    simp only [qEff, ht₁, hk₁]
  simp_rw [hqS]
  rw [complete_bind_peel_none (fun _ => none) qEff rfl
    (fun eprs f => (ProbComp.eval (S₂.execute eprs eprs)).bind fun out₂ =>
      G ⟨⟨out₁.clientTranscript, out₂.clientTranscript⟩,
        ⟨out₁.serverTranscript, out₂.serverTranscript⟩,
        f (.kdf out₂.clientKey out₂.clientTranscript out₁.clientKey),
        f (.kdf out₂.serverKey out₂.serverTranscript out₁.serverKey)⟩ f)]
  refine congrArg (PMF.bind _) (funext fun eprs => ?_)
  rw [← RandomOracle.ofList_nil, ← RandomOracle.ofList_cons, PMF.bind_comm]

private theorem seqCombineROM_peel_eff_mismatch
    [Fintype PW] [Fintype T₁] [Fintype K₁] [Fintype T₂] [Fintype K₂]
    (S₁ : StagePAKE PW T₁ K₁) (S₂ : StagePAKE KOut T₂ K₂) {pwC pwS : PW} (hne : pwC ≠ pwS)
    (G : StageOutcome (CombTranscript T₁ T₂) KOut →
      (CombROQuery PW T₁ K₁ T₂ K₂ → KOut) → Game) :
    ((PMF.uniformOfFintype (CombROQuery PW T₁ K₁ T₂ K₂ → KOut)).bind fun f =>
      (ProbComp.eval ((seqCombine S₁ S₂ (fun p th₁ k₁ => f (.eff p th₁ k₁))
        (fun k₂ th₂ k₁ => f (.kdf k₂ th₂ k₁))).execute pwC pwS)).bind fun out => G out f) =
      combBind4 S₁ S₂ pwC pwS fun out₁ eprsC eprsS out₂ =>
        (RandomOracle.complete (fun _ => PMF.uniformOfFintype KOut)
          (RandomOracle.ofList
            [(.eff pwS out₁.serverTranscript out₁.serverKey, eprsS),
             (.eff pwC out₁.clientTranscript out₁.clientKey, eprsC)])).bind
          fun f => G ⟨⟨out₁.clientTranscript, out₂.clientTranscript⟩,
            ⟨out₁.serverTranscript, out₂.serverTranscript⟩,
            f (.kdf out₂.clientKey out₂.clientTranscript out₁.clientKey),
            f (.kdf out₂.serverKey out₂.serverTranscript out₁.serverKey)⟩ f := by
  rw [seqCombineROM_peel_out1, combBind4]
  refine congrArg (PMF.bind _) (funext fun out₁ => ?_)
  let qC : CombROQuery PW T₁ K₁ T₂ K₂ := .eff pwC out₁.clientTranscript out₁.clientKey
  let qS : CombROQuery PW T₁ K₁ T₂ K₂ := .eff pwS out₁.serverTranscript out₁.serverKey
  rw [complete_bind_peel_none (fun _ => none) qC rfl
    (fun eprsC f => (ProbComp.eval (S₂.execute eprsC (f qS))).bind fun out₂ =>
      G ⟨⟨out₁.clientTranscript, out₂.clientTranscript⟩,
        ⟨out₁.serverTranscript, out₂.serverTranscript⟩,
        f (.kdf out₂.clientKey out₂.clientTranscript out₁.clientKey),
        f (.kdf out₂.serverKey out₂.serverTranscript out₁.serverKey)⟩ f)]
  refine congrArg (PMF.bind _) (funext fun eprsC => ?_)
  have hnoneS : Function.update (fun _ : CombROQuery PW T₁ K₁ T₂ K₂ => (none : Option KOut))
      qC (some eprsC) qS = none := by
    simp [Function.update, qC, qS, hne.symm]
  rw [complete_bind_peel_none _ qS hnoneS
    (fun eprsS f => (ProbComp.eval (S₂.execute eprsC eprsS)).bind fun out₂ =>
      G ⟨⟨out₁.clientTranscript, out₂.clientTranscript⟩,
        ⟨out₁.serverTranscript, out₂.serverTranscript⟩,
        f (.kdf out₂.clientKey out₂.clientTranscript out₁.clientKey),
        f (.kdf out₂.serverKey out₂.serverTranscript out₁.serverKey)⟩ f)]
  refine congrArg (PMF.bind _) (funext fun eprsS => ?_)
  rw [← RandomOracle.ofList_nil, ← RandomOracle.ofList_cons, ← RandomOracle.ofList_cons,
    PMF.bind_comm]

/-- **Eager-to-lazy ROM bridge for `seqCombine` key indistinguishability** (§7, §11.1): directly
executing `seqCombine S₁ S₂` on `(pwC, pwS)` against a uniformly sampled random oracle yields the
exact distribution of `combKeyIndGame S₁ S₂ pwC pwS A ideal` (requiring `S₁.Correct ∧ S₂.Correct`
on matching sessions `pwC = pwS`, and unconditionally on mismatching sessions `pwC ≠ pwS`). -/
theorem seqCombineROMKeyIndGame_eq_combKeyIndGame
    [Fintype PW] [Fintype T₁] [Fintype K₁] [Fintype T₂] [Fintype K₂]
    (S₁ : StagePAKE PW T₁ K₁) (S₂ : StagePAKE KOut T₂ K₂) (pwC pwS : PW)
    (hcorr : pwC = pwS → S₁.Correct ∧ S₂.Correct)
    (A : CombROAdversary PW T₁ K₁ T₂ K₂ KOut) (ideal : Bool) :
    seqCombineROMKeyIndGame S₁ S₂ pwC pwS A ideal = combKeyIndGame S₁ S₂ pwC pwS A ideal := by
  by_cases hEq : pwC = pwS
  · subst hEq
    obtain ⟨h₁, h₂⟩ := hcorr rfl
    simp only [seqCombineROMKeyIndGame, seqCombineROM_peel_eff S₁ S₂ h₁ pwC, combKeyIndGame,
      combBind3, ↓reduceIte]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun out₁ hout₁ =>
      congrArg (PMF.bind _) (funext fun eprs =>
        Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun out₂ hout₂ => ?_)
    cases ideal with
    | true =>
      simp only [↓reduceIte, combInitCache_true, runWith_memoize_eq_combRunAns,
        ← combRunAns_eq_complete]
      pmf_swap
    | false =>
      obtain ⟨_, hk₁⟩ := h₁ pwC out₁ hout₁
      obtain ⟨ht₂, hk₂⟩ := h₂ eprs out₂ hout₂
      simp only [Bool.false_eq_true, ↓reduceIte, combInitCache_false, ← hk₁, ← ht₂, ← hk₂]
      rw [complete_bind_peel_none _ (.kdf out₂.clientKey out₂.clientTranscript out₁.clientKey)
        (by simp [RandomOracle.ofList]) (fun k f =>
          OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (f q)))
            (A ⟨⟨out₁.clientTranscript, out₂.clientTranscript⟩,
              ⟨out₁.serverTranscript, out₂.clientTranscript⟩, k, k⟩))]
      simp only [runWith_memoize_eq_combRunAns, ← combRunAns_eq_complete, RandomOracle.ofList_cons]
  · simp only [seqCombineROMKeyIndGame, seqCombineROM_peel_eff_mismatch S₁ S₂ hEq, combKeyIndGame,
      combBind4, hEq, ↓reduceIte]
    refine congrArg (PMF.bind _) (funext fun out₁ => congrArg (PMF.bind _) (funext fun eprsC =>
      congrArg (PMF.bind _) (funext fun eprsS => congrArg (PMF.bind _) (funext fun out₂ => ?_))))
    cases ideal with
    | true =>
      simp only [↓reduceIte, combMismatchInitCache_true, runWith_memoize_eq_combRunAns,
        ← combRunAns_eq_complete]
      pmf_swap
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, combMismatchInitCache_false, combMismatchServerKey]
      let Q := CombROQuery PW T₁ K₁ T₂ K₂
      let eff : List (Q × KOut) := [(.eff pwS out₁.serverTranscript out₁.serverKey, eprsS),
        (.eff pwC out₁.clientTranscript out₁.clientKey, eprsC)]
      let qC : Q := .kdf out₂.clientKey out₂.clientTranscript out₁.clientKey
      let qS : Q := .kdf out₂.serverKey out₂.serverTranscript out₁.serverKey
      let run (kC kS : KOut) (f : Q → KOut) : Game :=
        OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (f q)))
          (A ⟨⟨out₁.clientTranscript, out₂.clientTranscript⟩,
            ⟨out₁.serverTranscript, out₂.serverTranscript⟩, kC, kS⟩)
      rw [complete_bind_peel_none (RandomOracle.ofList eff) qC
        (by simp [eff, qC, RandomOracle.ofList]) (fun kC f => run kC (f qS) f)]
      refine congrArg (PMF.bind _) (funext fun kC => ?_)
      by_cases hq : (out₂.serverKey, out₂.serverTranscript, out₁.serverKey) =
          (out₂.clientKey, out₂.clientTranscript, out₁.clientKey)
      · have hqEq : (.kdf out₂.serverKey out₂.serverTranscript out₁.serverKey : Q) = qC := by grind
        rw [complete_bind_peel_some _ qS kC
          (by simp only [qS, hqEq, Function.update_self]) (run kC)]
        simp only [run, hq, ↓reduceIte, runWith_memoize_eq_combRunAns, combRunAns_eq_complete,
          RandomOracle.ofList_cons, hqEq, Function.update_idem, PMF.bind_const, eff, qC, Q]
      · have hqNe : qS ≠ qC := by grind
        rw [complete_bind_peel_none _ qS
          (by simp [Function.update, hqNe, eff, qS, RandomOracle.ofList]) (run kC)]
        simp only [run, hq, ↓reduceIte, runWith_memoize_eq_combRunAns, ← combRunAns_eq_complete,
          RandomOracle.ofList_cons, eff, qC, qS]
        exact congrArg (PMF.bind _) (funext fun _ => by rw [Function.update_comm hqNe.symm])

/-- **Eager-to-lazy ROM bridge for `seqCombine` transcript password hiding** (§7, §11.3): directly
executing `seqCombine S₁ S₂` on `(pwC, pwS)` against a uniformly sampled random oracle yields the
exact distribution of `combTranscriptGame S₁ S₂ pwC pwS A` (requiring `S₁.Correct` on matching
sessions `pwC = pwS`, and unconditionally on mismatching sessions `pwC ≠ pwS`). -/
theorem seqCombineROMTranscriptGame_eq_combTranscriptGame
    [Fintype PW] [Fintype T₁] [Fintype K₁] [Fintype T₂] [Fintype K₂]
    (S₁ : StagePAKE PW T₁ K₁) (S₂ : StagePAKE KOut T₂ K₂) (pwC pwS : PW)
    (hcorr : pwC = pwS → S₁.Correct)
    (A : CombTranscriptAdversary PW T₁ K₁ T₂ K₂ KOut) :
    seqCombineROMTranscriptGame S₁ S₂ pwC pwS A = combTranscriptGame S₁ S₂ pwC pwS A := by
  by_cases hEq : pwC = pwS
  · subst hEq
    rw [seqCombineROMTranscriptGame, seqCombineROM_peel_eff S₁ S₂ (hcorr rfl) pwC]
    unfold combTranscriptGame combBind3
    simp only [↓reduceIte]
    refine congrArg (PMF.bind _) (funext fun out₁ =>
      congrArg (PMF.bind _) (funext fun eprs => congrArg (PMF.bind _) (funext fun out₂ => ?_)))
    rw [combRunAns_eq_complete, ← runWith_memoize_eq_combRunAns]
  · rw [seqCombineROMTranscriptGame, seqCombineROM_peel_eff_mismatch S₁ S₂ hEq]
    unfold combTranscriptGame combBind4
    simp only [hEq, ↓reduceIte]
    refine congrArg (PMF.bind _) (funext fun out₁ =>
      congrArg (PMF.bind _) (funext fun eprsC =>
        congrArg (PMF.bind _) (funext fun eprsS => congrArg (PMF.bind _) (funext fun out₂ => ?_))))
    rw [combRunAns_eq_complete, ← runWith_memoize_eq_combRunAns]

end CombBridges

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
    (base₁ base₂ : β → ROCache Q V) (base₀ : ROCache Q V) {qMax : ℕ} {hitBound : ℝ≥0}
    (h10 : ∀ a ∈ μ.support, ∀ q, q ∉ S a → base₁ a q = base₀ q)
    (h20 : ∀ a ∈ μ.support, ∀ q, q ∉ S a → base₂ a q = base₀ q)
    (hhit : ∀ q, μ.toOuterMeasure {a | q ∈ S a} ≤ (hitBound : ℝ≥0∞))
    {prog : ProbOracleComp (fun _ : Q => V) Bool} (hq : prog.IsQueryBounded qMax) :
    let run := fun b => (ProbOracleComp.runWith (RandomOracle.answer dist) prog b).map Prod.fst
    Game.advantage (μ.bind fun a => run (base₁ a)) (μ.bind fun a => run (base₂ a)) ≤
      (qMax : ℝ≥0) * hitBound := by
  intro run
  have hne : ((qMax : ℝ≥0∞) * (hitBound : ℝ≥0∞)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top qMax) ENNReal.coe_ne_top
  have hdir (b₁ b₂ : β → ROCache Q V) (hb1 : ∀ a ∈ μ.support, ∀ q, q ∉ S a → b₁ a q = base₀ q)
      (hb2 : ∀ a ∈ μ.support, ∀ q, q ∉ S a → b₂ a q = base₀ q) :
      (μ.bind fun a => run (b₁ a)) true ≤
        (μ.bind fun a => run (b₂ a)) true + (qMax : ℝ≥0∞) * (hitBound : ℝ≥0∞) := by
    simp only [PMF.bind_apply]
    exact roProb_pair_le dist S (hitBound : ℝ≥0∞) hq (fun a => μ a) b₁ b₂ base₀
      (fun a ha => hb1 a ((PMF.mem_support_iff μ a).mpr ha))
      (fun a ha => hb2 a ((PMF.mem_support_iff μ a).mpr ha))
      (fun q => (PMF.toOuterMeasure_apply μ {a | q ∈ S a}).symm ▸ hhit q)
  rw [← NNReal.coe_le_coe]
  simpa [ENNReal.toReal_mul] using
    Game.advantage_le_of_apply_le hne (hdir base₁ base₂ h10 h20) (hdir base₂ base₁ h20 h10)

end RoPair
end CoreLemmas

/-! ### 4. Passive best-of-both-worlds key-indistinguishability reductions -/

section BestOfBothWorlds
variable {PW T₁ K₁ KOut T₂ K₂ : Type}
  [DecidableEq PW] [DecidableEq T₁] [DecidableEq K₁] [DecidableEq T₂] [DecidableEq K₂]
  [Fintype KOut] [Nonempty KOut]
  (S₁ : StagePAKE PW T₁ K₁) (S₂ : StagePAKE KOut T₂ K₂)

private theorem advantage_drop_mismatchServerKey {α : Type} [Fintype α] [Nonempty α]
    (mk : α × α → StageOutcome T₁ K₁ × StageOutcome T₂ K₂)
    (hneq : ∀ kp : α × α, kp.1 ≠ kp.2 →
      ((mk kp).2.serverKey, (mk kp).2.serverTranscript, (mk kp).1.serverKey) ≠
      ((mk kp).2.clientKey, (mk kp).2.clientTranscript, (mk kp).1.clientKey))
    (c : α × α → ROCache (CombROQuery PW T₁ K₁ T₂ K₂) KOut)
    (A : CombROAdversary PW T₁ K₁ T₂ K₂ KOut) (thC thS : CombTranscript T₁ T₂) (kC kS : KOut) :
    Game.advantage
      ((PMF.uniformOfFintype (α × α)).bind fun kp =>
        combRunAns (A ⟨thC, thS, kC, combMismatchServerKey (mk kp).1 (mk kp).2 kC kS⟩) (c kp))
      ((PMF.uniformOfFintype (α × α)).bind fun kp =>
        combRunAns (A ⟨thC, thS, kC, kS⟩) (c kp)) ≤ (Fintype.card α : ℝ≥0)⁻¹ := by
  classical
  let diag : Finset (α × α) := Finset.univ.image fun a => (a, a)
  refine (Game.advantage_bind_uniformOfFintype_of_notMem_le diag _ _ fun kp hmem => ?_).trans_eq ?_
  · have hne : kp.1 ≠ kp.2 := fun h =>
      hmem (Finset.mem_image.mpr ⟨kp.1, Finset.mem_univ _, Prod.ext rfl h⟩)
    simp only [combMismatchServerKey, hneq kp hne, ↓reduceIte]
  · have hcard : diag.card = Fintype.card α := by
      simpa [diag] using Finset.card_image_of_injective Finset.univ fun _ _ h => (Prod.mk.inj h).1
    rw [hcard, Fintype.card_prod, Nat.cast_mul, div_mul_eq_div_div,
      div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_div]

private noncomputable def stage2MismatchIndepGame [Fintype K₂] [Nonempty K₂]
    (pwC pwS : PW) (A : CombROAdversary PW T₁ K₁ T₂ K₂ KOut) : Game :=
  combBind4 S₁ S₂ pwC pwS fun out₁ eprsC eprsS out₂ =>
    (PMF.uniformOfFintype KOut).bind fun kC => (PMF.uniformOfFintype KOut).bind fun kS =>
      (PMF.uniformOfFintype (K₂ × K₂)).bind fun kp =>
        let o₂ : StageOutcome T₂ K₂ := ⟨out₂.clientTranscript, out₂.serverTranscript, kp.1, kp.2⟩
        combRunAns (A ⟨⟨out₁.clientTranscript, out₂.clientTranscript⟩,
          ⟨out₁.serverTranscript, out₂.serverTranscript⟩, kC,
          combMismatchServerKey out₁ o₂ kC kS⟩)
          (RandomOracle.ofList (combMismatchInitCache pwC pwS out₁ eprsC eprsS o₂ kC kS false))

private theorem stage2Ideal_indep_advantage_le_mismatch [Fintype K₂] [Nonempty K₂]
    {pwC pwS : PW} (hne : pwC ≠ pwS) {q : ℕ} (A : CombROAdversary PW T₁ K₁ T₂ K₂ KOut)
    (hq : ∀ v, (A v).IsQueryBounded q) :
    Game.advantage (stage2MismatchIndepGame S₁ S₂ pwC pwS A)
      (combKeyIndGame S₁ S₂ pwC pwS A true) ≤
      ((2 * q + 1 : ℕ) : ℝ≥0) / (Fintype.card K₂ : ℝ≥0) := by
  simp only [stage2MismatchIndepGame, combKeyIndGame, hne, ↓reduceIte, combMismatchInitCache_true,
    runWith_memoize_eq_combRunAns]
  refine advantage_combBind4_le S₁ S₂ pwC pwS _ _
    fun ⟨t₁C, t₁S, k₁C, k₁S⟩ eprsC eprsS ⟨t₂C, t₂S, _, _⟩ =>
      Game.advantage_bind_le_nnreal _ _ _ fun kC => Game.advantage_bind_le_nnreal _ _ _ fun kS => ?_
  rw [← PMF.bind_const (PMF.uniformOfFintype (K₂ × K₂)) (combRunAns _ _)]
  let o₁ : StageOutcome T₁ K₁ := ⟨t₁C, t₁S, k₁C, k₁S⟩
  let mkO₂ (kp : K₂ × K₂) : StageOutcome T₂ K₂ := ⟨t₂C, t₂S, kp.1, kp.2⟩
  let c₀ : ROCache (CombROQuery PW T₁ K₁ T₂ K₂) KOut :=
    RandomOracle.ofList [(.eff pwS t₁S k₁S, eprsS), (.eff pwC t₁C k₁C, eprsC)]
  let cf (kp : K₂ × K₂) :=
    RandomOracle.ofList (combMismatchInitCache pwC pwS o₁ eprsC eprsS (mkO₂ kp) kC kS false)
  refine (Game.advantage_triangle _ _ _).trans ((add_le_add
    (advantage_drop_mismatchServerKey (fun kp => (o₁, mkO₂ kp))
      (fun kp hneK h => hneK (Prod.mk.inj h).1.symm) cf A ⟨t₁C, t₂C⟩ ⟨t₁S, t₂S⟩ kC kS)
    (advantage_runWith_answer_pair_of_hit_le _
      (fun kp => {.kdf kp.1 t₂C k₁C, .kdf kp.2 t₂S k₁S})
      (PMF.uniformOfFintype (K₂ × K₂)) cf (fun _ => c₀) c₀
      (hitBound := (Fintype.card K₂ : ℝ≥0)⁻¹ + (Fintype.card K₂ : ℝ≥0)⁻¹)
      (fun _ _ _ hr => by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hr
        simp [cf, c₀, RandomOracle.ofList, combMismatchInitCache, o₁, mkO₂, List.lookup,
          beq_eq_false_iff_ne.mpr hr.1, beq_eq_false_iff_ne.mpr hr.2])
      (fun _ _ _ _ => rfl) (fun req => by
        rw [ENNReal.coe_add, ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
          ENNReal.coe_natCast]
        rcases req with ⟨_, _, _⟩ | ⟨k₂', _, _⟩
        · simp
        · exact PMF.toOuterMeasure_uniformOfFintype_cond_le (Equiv.refl _) (· ≠ k₂') _
            (PMF.toOuterMeasure_uniformOfFintype_le_of_subsingleton fun _ ha _ hb =>
              (not_ne_iff.mp ha).trans (not_ne_iff.mp hb).symm)
            fun a ha => PMF.toOuterMeasure_uniformOfFintype_le_of_subsingleton fun _ hb₁ _ hb₂ => by
              simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hb₁ hb₂
              grind)
      (hq _))).trans_eq ?_)
  push_cast
  ring

variable {sampleOut : ProbComp KOut} (hsample : ProbComp.eval sampleOut = PMF.uniformOfFintype KOut)
include hsample

private theorem stage1Ideal_mid_advantage_le [Fintype K₁] [Nonempty K₁] (pw : PW)
    {q : ℕ} (A : CombROAdversary PW T₁ K₁ T₂ K₂ KOut) (hq : ∀ v, (A v).IsQueryBounded q) :
    Game.advantage
      (pakeKeyIndGame S₁ pw pw (stage1BitReduction S₂ sampleOut pw pw A false) true)
      (pakeKeyIndGame S₁ pw pw (stage1BitReduction S₂ sampleOut pw pw A true) true) ≤
      (q : ℝ≥0) / (Fintype.card K₁ : ℝ≥0) := by
  have hrew (b : Bool) : pakeKeyIndGame S₁ pw pw (stage1BitReduction S₂ sampleOut pw pw A b) true =
      combBind3 S₁ S₂ pw fun out₁ eprs out₂ => (PMF.uniformOfFintype KOut).bind fun kChal =>
        (PMF.uniformOfFintype K₁).bind fun k₁ =>
          combRunAns
            (A ⟨⟨out₁.clientTranscript, out₂.clientTranscript⟩,
              ⟨out₁.serverTranscript, out₂.serverTranscript⟩, kChal, kChal⟩)
            (RandomOracle.ofList (combInitCache pw out₁.clientTranscript k₁ eprs
              out₂.clientKey out₂.clientTranscript kChal b)) := by
    unfold pakeKeyIndGame stage1BitReduction combBind3
    simp only [↓reduceIte, ProbComp.eval_bind, hsample, eval_runCombRO hsample]
    refine congrArg (PMF.bind _) (funext fun out₁ => ?_)
    pmf_swap with eprs out₂ kChal k₁
    exact runWith_memoize_eq_combRunAns _ _
  rw [hrew false, hrew true]
  refine advantage_combBind3_le S₁ S₂ pw _ _ fun out₁ eprs out₂ =>
    Game.advantage_bind_le_nnreal _ _ _ fun kChal => ?_
  rw [div_eq_mul_inv]
  exact advantage_runWith_answer_pair_of_hit_le _
    (fun k₁ => {.eff pw out₁.clientTranscript k₁, .kdf out₂.clientKey out₂.clientTranscript k₁})
    (PMF.uniformOfFintype K₁) _ _ (fun _ => none) (hitBound := (Fintype.card K₁ : ℝ≥0)⁻¹)
    (fun _ _ _ hr => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hr
      simp [RandomOracle.ofList, combInitCache, hr.1, hr.2])
    (fun _ _ _ hr => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hr
      simp [RandomOracle.ofList, combInitCache, hr.1])
    (fun req => by
      rw [ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast]
      rcases req with ⟨_, _, k₁'⟩ | ⟨_, _, k₁'⟩ <;>
        exact PMF.toOuterMeasure_uniformOfFintype_le_of_subsingleton fun _ ha _ hb => by
          simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
            CombROQuery.eff.injEq, CombROQuery.kdf.injEq, reduceCtorEq, or_false, false_or] at ha hb
          exact ha.2.2.symm.trans hb.2.2)
    (hq _)

private theorem stage1_xor_reduction_le [Fintype K₁] [Nonempty K₁] (pwC pwS : PW)
    (A : CombROAdversary PW T₁ K₁ T₂ K₂ KOut) {δ : ℝ≥0}
    (hmid : Game.advantage
      (pakeKeyIndGame S₁ pwC pwS (stage1BitReduction S₂ sampleOut pwC pwS A false) true)
      (pakeKeyIndGame S₁ pwC pwS (stage1BitReduction S₂ sampleOut pwC pwS A true) true) ≤ δ) :
    combKeyIndAdv S₁ S₂ pwC pwS A ≤
      2 * pakeKeyIndAdv S₁ pwC pwS (stage1Reduction S₂ sampleOut pwC pwS A) + δ := by
  let g₀ : Bool → Game := combKeyIndGame S₁ S₂ pwC pwS A
  let g₁ : Bool → Game :=
    fun b => pakeKeyIndGame S₁ pwC pwS (stage1BitReduction S₂ sampleOut pwC pwS A b) true
  have hxor (ideal₁ : Bool) :
      pakeKeyIndGame S₁ pwC pwS (stage1Reduction S₂ sampleOut pwC pwS A) ideal₁ =
      (PMF.uniformOfFintype Bool).bind fun bit =>
        (pakeKeyIndGame S₁ pwC pwS (stage1BitReduction S₂ sampleOut pwC pwS A bit) ideal₁).map
          (· ^^ bit) := by
    cases ideal₁ <;> by_cases hEq : pwC = pwS <;> (
      simp only [pakeKeyIndGame, stage1Reduction, Bool.false_eq_true, hEq, ↓reduceIte, pmf_norm,
        ProbComp.eval_uniform]
      pmf_swap)
  have hxor0 : pakeKeyIndGame S₁ pwC pwS (stage1Reduction S₂ sampleOut pwC pwS A) false =
      (PMF.uniformOfFintype Bool).bind fun bit => (g₀ bit).map (· ^^ bit) := by
    rw [hxor false]
    refine congrArg (PMF.bind _) (funext fun bit => congrArg (PMF.map _) ?_)
    dsimp only [g₀]
    unfold pakeKeyIndGame stage1BitReduction combKeyIndGame
    by_cases hEq : pwC = pwS <;>
      simp only [Bool.false_eq_true, hEq, ↓reduceIte, ProbComp.eval_bind, hsample,
        eval_runCombRO hsample]
  refine (Game.advantage_le_two_mul_uniform_bool_xor g₀ g₁).trans ?_
  rw [← hxor0, ← hxor true]
  exact add_le_add le_rfl hmid

/-- **Half 1 (matching sessions): Stage-1-secure passive key-indistinguishability branch** (§7,
§11.1, §A.5): for any Stage 2, every `q`-query adaptive lazy-ROM distinguisher satisfies
`combKeyIndAdv S₁ S₂ pw pw A ≤ 2 * pakeKeyIndAdv S₁ pw pw (stage1Reduction ...) + q / |K₁|`. -/
theorem seqCombine_adv_le_stage1 [Fintype K₁] [Nonempty K₁] (pw : PW)
    {q : ℕ} (A : CombROAdversary PW T₁ K₁ T₂ K₂ KOut) (hq : ∀ v, (A v).IsQueryBounded q) :
    combKeyIndAdv S₁ S₂ pw pw A ≤
      2 * pakeKeyIndAdv S₁ pw pw (stage1Reduction S₂ sampleOut pw pw A) +
        (q : ℝ≥0) / (Fintype.card K₁ : ℝ≥0) :=
  stage1_xor_reduction_le S₁ S₂ hsample pw pw A
    (stage1Ideal_mid_advantage_le S₁ S₂ hsample pw A hq)

private theorem stage1Ideal_mid_advantage_le_mismatch [Fintype K₁] [Nonempty K₁]
    {pwC pwS : PW} (hne : pwC ≠ pwS) {q : ℕ} (A : CombROAdversary PW T₁ K₁ T₂ K₂ KOut)
    (hq : ∀ v, (A v).IsQueryBounded q) :
    Game.advantage
      (pakeKeyIndGame S₁ pwC pwS (stage1BitReduction S₂ sampleOut pwC pwS A false) true)
      (pakeKeyIndGame S₁ pwC pwS (stage1BitReduction S₂ sampleOut pwC pwS A true) true) ≤
      ((2 * q + 1 : ℕ) : ℝ≥0) / (Fintype.card K₁ : ℝ≥0) := by
  have hrew (b : Bool) :
      pakeKeyIndGame S₁ pwC pwS (stage1BitReduction S₂ sampleOut pwC pwS A b) true =
      combBind4 S₁ S₂ pwC pwS fun out₁ eprsC eprsS out₂ =>
        (PMF.uniformOfFintype KOut).bind fun kC => (PMF.uniformOfFintype KOut).bind fun kS =>
          (PMF.uniformOfFintype (K₁ × K₁)).bind fun kp =>
            let o₁ : StageOutcome T₁ K₁ :=
              ⟨out₁.clientTranscript, out₁.serverTranscript, kp.1, kp.2⟩
            combRunAns (A ⟨⟨out₁.clientTranscript, out₂.clientTranscript⟩,
              ⟨out₁.serverTranscript, out₂.serverTranscript⟩, kC,
              if b then kS else combMismatchServerKey o₁ out₂ kC kS⟩)
              (RandomOracle.ofList
                (combMismatchInitCache pwC pwS o₁ eprsC eprsS out₂ kC kS b)) := by
    unfold pakeKeyIndGame stage1BitReduction combBind4
    simp only [hne, ↓reduceIte, ProbComp.eval_bind, hsample, eval_runCombRO hsample,
      ← PMF.uniformOfFintype_prod, pmf_norm]
    refine congrArg (PMF.bind _) (funext fun out₁ => ?_)
    pmf_swap with eprsC eprsS out₂ kC kS k₁C k₁S
    exact runWith_memoize_eq_combRunAns _ _
  rw [hrew false, hrew true]
  refine advantage_combBind4_le S₁ S₂ pwC pwS _ _ fun out₁ eprsC eprsS out₂ =>
    Game.advantage_bind_le_nnreal _ _ _ fun kC => Game.advantage_bind_le_nnreal _ _ _ fun kS => ?_
  let mkO₁ (kp : K₁ × K₁) : StageOutcome T₁ K₁ :=
    ⟨out₁.clientTranscript, out₁.serverTranscript, kp.1, kp.2⟩
  let cache (b : Bool) (kp : K₁ × K₁) : ROCache (CombROQuery PW T₁ K₁ T₂ K₂) KOut :=
    RandomOracle.ofList (combMismatchInitCache pwC pwS (mkO₁ kp) eprsC eprsS out₂ kC kS b)
  refine (Game.advantage_triangle _ _ _).trans ((add_le_add
    (advantage_drop_mismatchServerKey (fun kp => (mkO₁ kp, out₂))
      (fun kp hneK h => hneK (Prod.mk.inj (Prod.mk.inj h).2).2.symm) (cache false) A
      ⟨out₁.clientTranscript, out₂.clientTranscript⟩
      ⟨out₁.serverTranscript, out₂.serverTranscript⟩ kC kS)
    (advantage_runWith_answer_pair_of_hit_le _
      (fun kp => {.eff pwC out₁.clientTranscript kp.1, .eff pwS out₁.serverTranscript kp.2,
        .kdf out₂.clientKey out₂.clientTranscript kp.1,
        .kdf out₂.serverKey out₂.serverTranscript kp.2})
      (PMF.uniformOfFintype (K₁ × K₁)) (cache false) (cache true) (fun _ => none)
      (hitBound := (Fintype.card K₁ : ℝ≥0)⁻¹ + (Fintype.card K₁ : ℝ≥0)⁻¹)
      (fun _ _ _ hr => by simp_all [cache, RandomOracle.ofList, combMismatchInitCache, mkO₁])
      (fun _ _ _ hr => by simp_all [cache, RandomOracle.ofList, combMismatchInitCache, mkO₁])
      (fun req => by
        rw [ENNReal.coe_add, ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
          ENNReal.coe_natCast]
        rcases req with ⟨_, _, k⟩ | ⟨_, _, k⟩ <;>
          exact PMF.toOuterMeasure_uniformOfFintype_cond_le (Equiv.refl _) (· ≠ k) _
            (PMF.toOuterMeasure_uniformOfFintype_le_of_subsingleton fun _ ha _ hb =>
              (not_ne_iff.mp ha).trans (not_ne_iff.mp hb).symm)
            fun a ha => PMF.toOuterMeasure_uniformOfFintype_le_of_subsingleton fun _ hb₁ _ hb₂ => by
              simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hb₁ hb₂
              grind)
      (hq _))).trans_eq ?_)
  push_cast
  ring

/-- **Half 1 (mismatching sessions): Stage-1-secure passive key-indistinguishability branch**
for `pwC ≠ pwS`: every `q`-query adaptive lazy-ROM distinguisher satisfies
`combKeyIndAdv S₁ S₂ pwC pwS A ≤ 2 * pakeKeyIndAdv S₁ pwC pwS (stage1Reduction …) + (2*q+1)/|K₁|`.
-/
theorem seqCombine_adv_le_stage1_mismatch [Fintype K₁] [Nonempty K₁]
    {pwC pwS : PW} (hne : pwC ≠ pwS) {q : ℕ} (A : CombROAdversary PW T₁ K₁ T₂ K₂ KOut)
    (hq : ∀ v, (A v).IsQueryBounded q) :
    combKeyIndAdv S₁ S₂ pwC pwS A ≤
      2 * pakeKeyIndAdv S₁ pwC pwS (stage1Reduction S₂ sampleOut pwC pwS A) +
        ((2 * q + 1 : ℕ) : ℝ≥0) / (Fintype.card K₁ : ℝ≥0) :=
  stage1_xor_reduction_le S₁ S₂ hsample pwC pwS A
    (stage1Ideal_mid_advantage_le_mismatch S₁ S₂ hsample hne A hq)

private theorem stage2Ideal_mid_advantage_le [DecidableEq KOut] [Fintype K₂] [Nonempty K₂]
    (pw : PW) {q : ℕ} (A : CombROAdversary PW T₁ K₁ T₂ K₂ KOut)
    (hq : ∀ v, (A v).IsQueryBounded q) :
    Game.advantage
      (pakeRandPwKeyIndGame S₂ diagUniform (stage2Reduction S₁ sampleOut pw pw A) true)
      (combKeyIndGame S₁ S₂ pw pw A true) ≤ (q : ℝ≥0) / (Fintype.card K₂ : ℝ≥0) := by
  have hlhs : pakeRandPwKeyIndGame S₂ diagUniform (stage2Reduction S₁ sampleOut pw pw A) true =
      combBind3 S₁ S₂ pw fun out₁ eprs out₂ => (PMF.uniformOfFintype KOut).bind fun kChal =>
        (PMF.uniformOfFintype K₂).bind fun k₂ =>
          let thC := CombTranscript.mk out₁.clientTranscript out₂.clientTranscript
          let thS := CombTranscript.mk out₁.serverTranscript out₂.serverTranscript
          combRunAns (A ⟨thC, thS, kChal, kChal⟩)
            (RandomOracle.ofList (combInitCache pw out₁.clientTranscript out₁.clientKey eprs
              k₂ out₂.clientTranscript kChal false)) := by
    unfold pakeRandPwKeyIndGame diagUniform pakeKeyIndGame stage2Reduction combBind3
    simp only [↓reduceIte, ProbComp.eval_bind, hsample, eval_runCombRO hsample, pmf_norm]
    pmf_swap with out₁ eprs out₂ kChal k₂
    exact runWith_memoize_eq_combRunAns _ _
  have hrhs : combKeyIndGame S₁ S₂ pw pw A true =
      combBind3 S₁ S₂ pw fun out₁ eprs out₂ => (PMF.uniformOfFintype KOut).bind fun kChal =>
        (PMF.uniformOfFintype K₂).bind fun _ =>
          combRunAns
            (A ⟨⟨out₁.clientTranscript, out₂.clientTranscript⟩,
              ⟨out₁.serverTranscript, out₂.serverTranscript⟩, kChal, kChal⟩)
            (RandomOracle.ofList [(.eff pw out₁.clientTranscript out₁.clientKey, eprs)]) := by
    unfold combKeyIndGame combBind3
    simp only [↓reduceIte, combInitCache_true, PMF.bind_const, runWith_memoize_eq_combRunAns]
  rw [hlhs, hrhs]
  refine advantage_combBind3_le S₁ S₂ pw _ _ fun out₁ eprs out₂ =>
    Game.advantage_bind_le_nnreal _ _ _ fun kChal => ?_
  let c₀ : ROCache (CombROQuery PW T₁ K₁ T₂ K₂) KOut :=
    RandomOracle.ofList [(CombROQuery.eff pw out₁.clientTranscript out₁.clientKey, eprs)]
  rw [div_eq_mul_inv]
  exact advantage_runWith_answer_pair_of_hit_le _
    (fun k₂ => {.kdf k₂ out₂.clientTranscript out₁.clientKey}) (PMF.uniformOfFintype K₂)
    (fun k₂ => RandomOracle.ofList (combInitCache pw out₁.clientTranscript out₁.clientKey eprs
      k₂ out₂.clientTranscript kChal false)) (fun _ => c₀) c₀
    (hitBound := (Fintype.card K₂ : ℝ≥0)⁻¹)
    (fun _ _ _ hr => by
      simp [c₀, RandomOracle.ofList, combInitCache, List.lookup, beq_eq_false_iff_ne.mpr hr])
    (fun _ _ _ _ => rfl)
    (fun req => by
      rw [ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast]
      rcases req with ⟨_, _, _⟩ | ⟨k₂', _, _⟩
      · simp
      · exact PMF.toOuterMeasure_uniformOfFintype_le_of_subsingleton fun _ ha _ hb =>
          (CombROQuery.kdf.inj ha).1.symm.trans (CombROQuery.kdf.inj hb).1)
    (hq _)

/-- **Half 2 (matching sessions): Stage-2-secure passive key-indistinguishability branch** (§7,
§11.1, §A.5): for any Stage 1, bounds `combKeyIndAdv S₁ S₂ pw pw A` by Stage 2's known-password
passive key-indistinguishability advantage on `diagUniform` plus `q / |K₂|`. -/
theorem seqCombine_adv_le_stage2 [DecidableEq KOut] [Fintype K₂] [Nonempty K₂] (pw : PW)
    {q : ℕ} (A : CombROAdversary PW T₁ K₁ T₂ K₂ KOut) (hq : ∀ v, (A v).IsQueryBounded q) :
    combKeyIndAdv S₁ S₂ pw pw A ≤
      pakeRandPwKeyIndAdv S₂ diagUniform (stage2Reduction S₁ sampleOut pw pw A) +
        (q : ℝ≥0) / (Fintype.card K₂ : ℝ≥0) := by
  have hreal : pakeRandPwKeyIndGame S₂ diagUniform (stage2Reduction S₁ sampleOut pw pw A) false =
      combKeyIndGame S₁ S₂ pw pw A false := by
    unfold pakeRandPwKeyIndGame diagUniform pakeKeyIndGame stage2Reduction combKeyIndGame
    simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, hsample, eval_runCombRO hsample,
      pmf_norm]
    pmf_swap with out₁ eprs out₂ kChal
    rfl
  rw [combKeyIndAdv, ← hreal]
  exact (Game.advantage_triangle _ _ _).trans
    (add_le_add le_rfl (stage2Ideal_mid_advantage_le S₁ S₂ hsample pw A hq))

/-- **Passive single-session best-of-both-worlds key-indistinguishability bound (matching
sessions)** for `seqCombine` in the classical lazy ROM (§7, §11.1, §A.5). -/
theorem seqCombine_passiveKeyInd_adv_le_min [DecidableEq KOut] [Fintype K₁] [Nonempty K₁]
    [Fintype K₂] [Nonempty K₂] (pw : PW) {q : ℕ} (A : CombROAdversary PW T₁ K₁ T₂ K₂ KOut)
    (hq : ∀ v, (A v).IsQueryBounded q) :
    combKeyIndAdv S₁ S₂ pw pw A ≤ min
      (2 * pakeKeyIndAdv S₁ pw pw (stage1Reduction S₂ sampleOut pw pw A) +
        (q : ℝ≥0) / (Fintype.card K₁ : ℝ≥0))
      (pakeRandPwKeyIndAdv S₂ diagUniform (stage2Reduction S₁ sampleOut pw pw A) +
        (q : ℝ≥0) / (Fintype.card K₂ : ℝ≥0)) :=
  le_min (seqCombine_adv_le_stage1 S₁ S₂ hsample pw A hq)
    (seqCombine_adv_le_stage2 S₁ S₂ hsample pw A hq)

/-- **Half 2 (mismatching sessions): Stage-2-secure passive key-indistinguishability branch**
for `pwC ≠ pwS`: bounds `combKeyIndAdv S₁ S₂ pwC pwS A` by Stage 2's known-password advantage on
`PMF.uniformOfFintype (KOut × KOut)` plus `(2 * q + 1) / |K₂| + 1 / |KOut|` (`1 / |KOut|` accounts
for `eprsC = eprsS` collision). -/
theorem seqCombine_adv_le_stage2_mismatch [DecidableEq KOut] [Fintype K₂] [Nonempty K₂]
    {pwC pwS : PW} (hne : pwC ≠ pwS) {q : ℕ} (A : CombROAdversary PW T₁ K₁ T₂ K₂ KOut)
    (hq : ∀ v, (A v).IsQueryBounded q) :
    combKeyIndAdv S₁ S₂ pwC pwS A ≤
      pakeRandPwKeyIndAdv S₂ (PMF.uniformOfFintype (KOut × KOut))
          (stage2Reduction S₁ sampleOut pwC pwS A) +
        ((2 * q + 1 : ℕ) : ℝ≥0) / (Fintype.card K₂ : ℝ≥0) +
        (1 : ℝ≥0) / (Fintype.card KOut : ℝ≥0) := by
  let R := stage2Reduction S₁ sampleOut pwC pwS A
  have hreal : pakeRandPwKeyIndGame S₂ (PMF.uniformOfFintype (KOut × KOut)) R false =
      combKeyIndGame S₁ S₂ pwC pwS A false := by
    simp only [R, pakeRandPwKeyIndGame, pakeKeyIndGame, stage2Reduction, combKeyIndGame,
      Bool.false_eq_true, hne, ↓reduceIte, ProbComp.eval_bind, hsample, eval_runCombRO hsample,
      ← PMF.uniformOfFintype_prod, pmf_norm]
    pmf_swap with out₁ eprsC eprsS out₂ kC kS
    rfl
  let indepSlice (ep : KOut × KOut) : Game := (ProbComp.eval (S₂.execute ep.1 ep.2)).bind
    fun ⟨t₂C, t₂S, _, _⟩ => (PMF.uniformOfFintype (K₂ × K₂)).bind fun kp =>
      ProbComp.eval (R (ep, ⟨t₂C, t₂S, kp.1, kp.2⟩))
  have hcoll : Game.advantage (pakeRandPwKeyIndGame S₂ (PMF.uniformOfFintype (KOut × KOut)) R true)
      ((PMF.uniformOfFintype (KOut × KOut)).bind indepSlice) ≤ (Fintype.card KOut : ℝ≥0)⁻¹ := by
    let diag : Finset (KOut × KOut) := Finset.univ.image fun e => (e, e)
    refine (Game.advantage_bind_uniformOfFintype_of_notMem_le diag _ _ fun ep hmem => ?_).trans_eq
      ?_
    · have hneE : ep.1 ≠ ep.2 := fun h =>
        hmem (Finset.mem_image.mpr ⟨ep.1, Finset.mem_univ _, Prod.ext rfl h⟩)
      simp only [pakeKeyIndGame, indepSlice, hneE, ↓reduceIte, ← PMF.uniformOfFintype_prod,
        pmf_norm]
    · have hcard : diag.card = Fintype.card KOut := by
        simpa [diag] using Finset.card_image_of_injective Finset.univ fun _ _ h => (Prod.mk.inj h).1
      rw [hcard, Fintype.card_prod, Nat.cast_mul, div_mul_eq_div_div,
        div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_div]
  have hindepEq : (PMF.uniformOfFintype (KOut × KOut)).bind indepSlice =
      stage2MismatchIndepGame S₁ S₂ pwC pwS A := by
    simp only [indepSlice, R, stage2Reduction, stage2MismatchIndepGame, combBind4,
      hne, ↓reduceIte, ProbComp.eval_bind, hsample, eval_runCombRO hsample,
      ← PMF.uniformOfFintype_prod, pmf_norm]
    pmf_swap with out₁ eprsC eprsS out₂ kC kS k₂C k₂S
    exact runWith_memoize_eq_combRunAns _ _
  rw [combKeyIndAdv, ← hreal]
  refine (Game.advantage_triangle _ _ _).trans ((add_le_add le_rfl
    ((Game.advantage_triangle _ ((PMF.uniformOfFintype (KOut × KOut)).bind indepSlice) _).trans
      (add_le_add hcoll
        (hindepEq ▸ stage2Ideal_indep_advantage_le_mismatch S₁ S₂ hne A hq)))).trans_eq
    (by rw [pakeRandPwKeyIndAdv, one_div]; ring))

/-- **Passive single-session best-of-both-worlds key-indistinguishability bound (mismatching
sessions)** for `seqCombine` in the classical lazy ROM (`pwC ≠ pwS`). -/
theorem seqCombine_passiveKeyInd_adv_le_min_mismatch [DecidableEq KOut] [Fintype K₁] [Nonempty K₁]
    [Fintype K₂] [Nonempty K₂] {pwC pwS : PW} (hne : pwC ≠ pwS) {q : ℕ}
    (A : CombROAdversary PW T₁ K₁ T₂ K₂ KOut) (hq : ∀ v, (A v).IsQueryBounded q) :
    combKeyIndAdv S₁ S₂ pwC pwS A ≤ min
      (2 * pakeKeyIndAdv S₁ pwC pwS (stage1Reduction S₂ sampleOut pwC pwS A) +
        ((2 * q + 1 : ℕ) : ℝ≥0) / (Fintype.card K₁ : ℝ≥0))
      (pakeRandPwKeyIndAdv S₂ (PMF.uniformOfFintype (KOut × KOut))
          (stage2Reduction S₁ sampleOut pwC pwS A) +
        ((2 * q + 1 : ℕ) : ℝ≥0) / (Fintype.card K₂ : ℝ≥0) +
        (1 : ℝ≥0) / (Fintype.card KOut : ℝ≥0)) :=
  le_min (seqCombine_adv_le_stage1_mismatch S₁ S₂ hsample hne A hq)
    (seqCombine_adv_le_stage2_mismatch S₁ S₂ hsample hne A hq)

end BestOfBothWorlds

/-! ### 5. Passive transcript password hiding vs. failure of parallel composition -/

section PasswordHiding
variable {PW T₁ K₁ KOut T₂ K₂ : Type}
  [DecidableEq PW] [DecidableEq T₁] [DecidableEq K₁] [DecidableEq T₂] [DecidableEq K₂]
  [Fintype KOut] [Nonempty KOut]
  (S₁ : StagePAKE PW T₁ K₁) (S₂ : StagePAKE KOut T₂ K₂)

private noncomputable def combUnprogTranscriptGame (pwC pwS : PW)
    (A : CombTranscriptAdversary PW T₁ K₁ T₂ K₂ KOut) : Game :=
  if pwC = pwS then
    combBind3 S₁ S₂ pwC fun out₁ _ out₂ =>
      combRunAns (A (⟨out₁.clientTranscript, out₂.clientTranscript⟩,
        ⟨out₁.serverTranscript, out₂.serverTranscript⟩)) (fun _ => none)
  else
    combBind4 S₁ S₂ pwC pwS fun out₁ _ _ out₂ =>
      combRunAns (A (⟨out₁.clientTranscript, out₂.clientTranscript⟩,
        ⟨out₁.serverTranscript, out₂.serverTranscript⟩)) (fun _ => none)

variable {sampleOut : ProbComp KOut}
  (hsample : ProbComp.eval sampleOut = PMF.uniformOfFintype KOut)
include hsample

private theorem pwHiding_drop_match [Fintype K₁] [Nonempty K₁] (pw : PW) {q : ℕ}
    (A : CombTranscriptAdversary PW T₁ K₁ T₂ K₂ KOut) (hq : ∀ tr, (A tr).IsQueryBounded q) :
    Game.advantage (combTranscriptGame S₁ S₂ pw pw A) (combUnprogTranscriptGame S₁ S₂ pw pw A) ≤
      pakeKeyIndAdv S₁ pw pw (pwHidingStage1Reduction S₂ sampleOut pw pw A) +
        (q : ℝ≥0) / (Fintype.card K₁ : ℝ≥0) := by
  have hreal : pakeKeyIndGame S₁ pw pw (pwHidingStage1Reduction S₂ sampleOut pw pw A) false =
      combTranscriptGame S₁ S₂ pw pw A := by
    simp only [pakeKeyIndGame, pwHidingStage1Reduction, combTranscriptGame, Bool.false_eq_true,
      ↓reduceIte, ProbComp.eval_bind, hsample, eval_runCombRO hsample]
  rw [← hreal]
  refine (Game.advantage_triangle _
    (pakeKeyIndGame S₁ pw pw (pwHidingStage1Reduction S₂ sampleOut pw pw A) true) _).trans
    (add_le_add le_rfl ?_)
  have hlhs : pakeKeyIndGame S₁ pw pw (pwHidingStage1Reduction S₂ sampleOut pw pw A) true =
      combBind3 S₁ S₂ pw fun out₁ eprs out₂ => (PMF.uniformOfFintype K₁).bind fun k₁ =>
        combRunAns (A (⟨out₁.clientTranscript, out₂.clientTranscript⟩,
          ⟨out₁.serverTranscript, out₂.serverTranscript⟩))
          (RandomOracle.ofList [(.eff pw out₁.clientTranscript k₁, eprs)]) := by
    unfold pakeKeyIndGame pwHidingStage1Reduction combBind3
    simp only [↓reduceIte, ProbComp.eval_bind, hsample, eval_runCombRO hsample]
    refine congrArg (PMF.bind _) (funext fun out₁ => ?_)
    pmf_swap with eprs out₂ k₁
    exact runWith_memoize_eq_combRunAns _ _
  simp only [hlhs, combUnprogTranscriptGame, ↓reduceIte]
  refine advantage_combBind3_le S₁ S₂ pw _ _ fun out₁ eprs out₂ => ?_
  rw [← PMF.bind_const (PMF.uniformOfFintype K₁) (combRunAns _ _), div_eq_mul_inv]
  exact advantage_runWith_answer_pair_of_hit_le _ (fun k₁ => {.eff pw out₁.clientTranscript k₁})
    (PMF.uniformOfFintype K₁) _ _ (fun _ => none) (hitBound := (Fintype.card K₁ : ℝ≥0)⁻¹)
    (fun _ _ _ hr => by simp [RandomOracle.ofList, Set.mem_singleton_iff.not.mp hr])
    (fun _ _ _ _ => rfl) (fun req => by
      rw [ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast]
      rcases req with ⟨_, _, k₁'⟩ | ⟨_, _, _⟩
      · exact PMF.toOuterMeasure_uniformOfFintype_le_of_subsingleton fun _ ha _ hb =>
          (CombROQuery.eff.inj ha).2.2.symm.trans (CombROQuery.eff.inj hb).2.2
      · simp) (hq _)

private theorem pwHiding_drop_mismatch [Fintype K₁] [Nonempty K₁] {pwC pwS : PW} (hne : pwC ≠ pwS)
    {q : ℕ} (A : CombTranscriptAdversary PW T₁ K₁ T₂ K₂ KOut)
    (hq : ∀ tr, (A tr).IsQueryBounded q) :
    Game.advantage (combTranscriptGame S₁ S₂ pwC pwS A) (combUnprogTranscriptGame S₁ S₂ pwC pwS A) ≤
      pakeKeyIndAdv S₁ pwC pwS (pwHidingStage1Reduction S₂ sampleOut pwC pwS A) +
        (q : ℝ≥0) / (Fintype.card K₁ : ℝ≥0) := by
  have hreal : pakeKeyIndGame S₁ pwC pwS (pwHidingStage1Reduction S₂ sampleOut pwC pwS A) false =
      combTranscriptGame S₁ S₂ pwC pwS A := by
    simp only [pakeKeyIndGame, pwHidingStage1Reduction, combTranscriptGame, Bool.false_eq_true,
      hne, ↓reduceIte, ProbComp.eval_bind, hsample, eval_runCombRO hsample]
  have hdrop : Game.advantage
      (pakeKeyIndGame S₁ pwC pwS (pwHidingStage1Reduction S₂ sampleOut pwC pwS A) true)
      (combUnprogTranscriptGame S₁ S₂ pwC pwS A) ≤ (q : ℝ≥0) / (Fintype.card K₁ : ℝ≥0) := by
    have hlhs : pakeKeyIndGame S₁ pwC pwS (pwHidingStage1Reduction S₂ sampleOut pwC pwS A) true =
        combBind4 S₁ S₂ pwC pwS fun out₁ eprsC eprsS out₂ =>
          (PMF.uniformOfFintype (K₁ × K₁)).bind fun kp =>
            combRunAns (A (⟨out₁.clientTranscript, out₂.clientTranscript⟩,
              ⟨out₁.serverTranscript, out₂.serverTranscript⟩))
              (RandomOracle.ofList [(.eff pwS out₁.serverTranscript kp.2, eprsS),
                (.eff pwC out₁.clientTranscript kp.1, eprsC)]) := by
      unfold pakeKeyIndGame pwHidingStage1Reduction combBind4
      simp only [hne, ↓reduceIte, ProbComp.eval_bind, hsample, eval_runCombRO hsample,
        ← PMF.uniformOfFintype_prod, pmf_norm]
      refine congrArg (PMF.bind _) (funext fun out₁ => ?_)
      pmf_swap with eprsC eprsS out₂ k₁C k₁S
      exact runWith_memoize_eq_combRunAns _ _
    simp only [hlhs, combUnprogTranscriptGame, hne, ↓reduceIte]
    refine advantage_combBind4_le S₁ S₂ pwC pwS _ _ fun out₁ eprsC eprsS out₂ => ?_
    rw [← PMF.bind_const (PMF.uniformOfFintype (K₁ × K₁)) (combRunAns _ _), div_eq_mul_inv]
    exact advantage_runWith_answer_pair_of_hit_le _
      (fun kp => {.eff pwS out₁.serverTranscript kp.2, .eff pwC out₁.clientTranscript kp.1})
      (PMF.uniformOfFintype (K₁ × K₁)) _ _ (fun _ => none) (hitBound := (Fintype.card K₁ : ℝ≥0)⁻¹)
      (fun _ _ _ hr => by simp_all [RandomOracle.ofList]) (fun _ _ _ _ => rfl) (fun req => by
        rw [ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast]
        rcases req with ⟨p, _, k₁'⟩ | ⟨_, _, _⟩
        · by_cases hpC : p = pwC
          · refine ((MeasureTheory.measure_mono fun kp hk => by
                simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
                  CombROQuery.eff.injEq] at hk
                exact hk.elim (fun h => absurd (hpC.symm.trans h.1) hne) fun h => h.2.2.symm).trans
              (PMF.toOuterMeasure_uniformOfFintype_fst (Equiv.refl (K₁ × K₁)) (· = k₁')).le).trans
              (PMF.toOuterMeasure_uniformOfFintype_le_of_subsingleton fun _ ha _ hb =>
                ha.trans hb.symm)
          · refine ((MeasureTheory.measure_mono fun kp hk => by
                simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
                  CombROQuery.eff.injEq] at hk
                exact hk.elim (fun h => h.2.2.symm) fun h => absurd h.1 hpC).trans
              (PMF.toOuterMeasure_uniformOfFintype_fst (Equiv.prodComm K₁ K₁) (· = k₁')).le).trans
              (PMF.toOuterMeasure_uniformOfFintype_le_of_subsingleton fun _ ha _ hb =>
                ha.trans hb.symm)
        · simp) (hq _)
  rw [← hreal]
  exact (Game.advantage_triangle _ _ _).trans (add_le_add le_rfl hdrop)

/-- **Sequential passive transcript password hiding from Stage 1** (§7, §11.1, §11.3): requires
both Stage-1 unconditional password hiding (`hph`) and Stage-1 key indistinguishability
(`pakeKeyIndAdv S₁`) to hide `(pwC₀, pwS₀)` vs `(pwC₁, pwS₁)` whenever both sessions share match
status (`hmatch : (pwC₀ = pwS₀) ↔ (pwC₁ = pwS₁)`), even if Stage 2 leaks `eprs` in plaintext.
Hiding match-vs-mismatch requires Stage 2 itself not to leak whether its inputs coincide. -/
theorem seqCombine_passwordHiding_of_stage1 [Fintype K₁] [Nonempty K₁]
    (hph : S₁.IsUnconditionallyPasswordHiding) (pwC₀ pwS₀ pwC₁ pwS₁ : PW)
    (hmatch : (pwC₀ = pwS₀) ↔ (pwC₁ = pwS₁)) {q : ℕ}
    (A : CombTranscriptAdversary PW T₁ K₁ T₂ K₂ KOut) (hq : ∀ tr, (A tr).IsQueryBounded q) :
    Game.advantage (combTranscriptGame S₁ S₂ pwC₀ pwS₀ A) (combTranscriptGame S₁ S₂ pwC₁ pwS₁ A) ≤
      pakeKeyIndAdv S₁ pwC₀ pwS₀ (pwHidingStage1Reduction S₂ sampleOut pwC₀ pwS₀ A) +
        pakeKeyIndAdv S₁ pwC₁ pwS₁ (pwHidingStage1Reduction S₂ sampleOut pwC₁ pwS₁ A) +
        2 * ((q : ℝ≥0) / (Fintype.card K₁ : ℝ≥0)) := by
  let tail (eC eS : KOut) (th₁ : T₁ × T₁) : Game :=
    (ProbComp.eval (S₂.execute eC eS)).bind fun out₂ =>
      combRunAns (A (⟨th₁.1, out₂.clientTranscript⟩, ⟨th₁.2, out₂.serverTranscript⟩))
        (fun _ => none)
  by_cases h0 : pwC₀ = pwS₀
  · have h1 : pwC₁ = pwS₁ := hmatch.mp h0
    subst h0 h1
    have hmid : Game.advantage (combUnprogTranscriptGame S₁ S₂ pwC₀ pwC₀ A)
        (combUnprogTranscriptGame S₁ S₂ pwC₁ pwC₁ A) ≤ 0 := by
      simpa only [combUnprogTranscriptGame, combBind3, ↓reduceIte] using
        (hph.transcript_advantage_eq_zero pwC₀ pwC₀ pwC₁ pwC₁ fun th₁ =>
          (PMF.uniformOfFintype KOut).bind fun eprs => tail eprs eprs th₁).le
    game_trans using [pwHiding_drop_match S₁ S₂ hsample pwC₀ A hq, hmid,
      pwHiding_drop_match S₁ S₂ hsample pwC₁ A hq]
  · have h1 : pwC₁ ≠ pwS₁ := fun h => h0 (hmatch.mpr h)
    have hmid : Game.advantage (combUnprogTranscriptGame S₁ S₂ pwC₀ pwS₀ A)
        (combUnprogTranscriptGame S₁ S₂ pwC₁ pwS₁ A) ≤ 0 := by
      simpa only [combUnprogTranscriptGame, combBind4, h0, h1, ↓reduceIte] using
        (hph.transcript_advantage_eq_zero pwC₀ pwS₀ pwC₁ pwS₁ fun th₁ =>
          (PMF.uniformOfFintype KOut).bind fun eC =>
            (PMF.uniformOfFintype KOut).bind fun eS => tail eC eS th₁).le
    game_trans using [pwHiding_drop_mismatch S₁ S₂ hsample h0 A hq, hmid,
      pwHiding_drop_mismatch S₁ S₂ hsample h1 A hq]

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
fixed password pair `(pwC, pwS)`. -/
structure CombROEncCtx (PW T₁ K₁ KOut T₂ K₂ : Type) (pwC pwS : PW) where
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
  /-- Polytime client `H_eff` query encoding at `pwC`. -/
  heffC : ComputableInPolyTime (fun p : T₁ × K₁ => encQ (.eff pwC p.1 p.2))
    (encProd encT₁ encK₁) encBits
  /-- Polytime server `H_eff` query encoding at `pwS`. -/
  heffS : ComputableInPolyTime (fun p : T₁ × K₁ => encQ (.eff pwS p.1 p.2))
    (encProd encT₁ encK₁) encBits
  /-- Polytime `H_kdf` query encoding. -/
  hkdf : ComputableInPolyTime
    (fun p : PAKEView T₂ K₂ × K₁ => encQ (.kdf p.1.key p.1.transcript p.2))
    (encProd (encPAKEView encT₂ encK₂) encK₁) encBits

/-- Single-channel word oracle codec packaged in a `CombROEncCtx`. -/
@[expose] def CombROEncCtx.codec {pwC pwS : PW}
    (ctx : CombROEncCtx PW T₁ K₁ KOut T₂ K₂ pwC pwS) :
    OracleCodec Unit (CombROQuery PW T₁ K₁ T₂ K₂) (fun _ => KOut) where
  encodeQuery q := ((), ctx.encQ q)
  decodeQuery req := ctx.decQ req.2
  decodeQuery_eq_some_iff := fun ⟨⟨⟩, w⟩ q => by simp only [ctx.hdecQ w q, Prod.mk.injEq, true_and]
  encodeReply _ := ctx.encKOut

private theorem computable_combMismatchServerKey {Caller : Type}
    [DecidableEq K₁] [DecidableEq T₂] [DecidableEq K₂]
    {encCaller : Caller ↪ List Bool} {encT₁ : T₁ ↪ List Bool} {encK₁ : K₁ ↪ List Bool}
    {encKOut : KOut ↪ List Bool} {encT₂ : T₂ ↪ List Bool} {encK₂ : K₂ ↪ List Bool}
    {mkOut₁ : Caller → StageOutcome T₁ K₁} {mkOut₂ : Caller → StageOutcome T₂ K₂}
    {mkKC mkKS : Caller → KOut}
    (hOut₁ : ComputableInPolyTime mkOut₁ encCaller (encStageOutcome encT₁ encK₁))
    (hOut₂ : ComputableInPolyTime mkOut₂ encCaller (encStageOutcome encT₂ encK₂))
    (hKC : ComputableInPolyTime mkKC encCaller encKOut)
    (hKS : ComputableInPolyTime mkKS encCaller encKOut) :
    ComputableInPolyTime
      (fun a => combMismatchServerKey (mkOut₁ a) (mkOut₂ a) (mkKC a) (mkKS a))
      encCaller encKOut := by
  let eTriple := encProd encK₂ (encProd encT₂ encK₁)
  have hL : ComputableInPolyTime
      (fun a => eTriple ((mkOut₂ a).serverKey, (mkOut₂ a).serverTranscript, (mkOut₁ a).serverKey))
      encCaller encBits := ComputableInPolyTime.encoding_comp (by realize_ppt)
  have hR : ComputableInPolyTime
      (fun a => eTriple ((mkOut₂ a).clientKey, (mkOut₂ a).clientTranscript, (mkOut₁ a).clientKey))
      encCaller encBits := ComputableInPolyTime.encoding_comp (by realize_ppt)
  have hcond : ComputableInPolyTime
      (fun a => decide (eTriple ((mkOut₂ a).serverKey, (mkOut₂ a).serverTranscript,
          (mkOut₁ a).serverKey) =
        eTriple ((mkOut₂ a).clientKey, (mkOut₂ a).clientTranscript, (mkOut₁ a).clientKey)))
      encCaller encBool := by realize_ppt
  have heq : (fun a => combMismatchServerKey (mkOut₁ a) (mkOut₂ a) (mkKC a) (mkKS a)) =
      fun a => if decide (eTriple ((mkOut₂ a).serverKey, (mkOut₂ a).serverTranscript,
            (mkOut₁ a).serverKey) =
          eTriple ((mkOut₂ a).clientKey, (mkOut₂ a).clientTranscript, (mkOut₁ a).clientKey))
        then mkKC a else mkKS a := by
    funext a
    simp only [combMismatchServerKey, decide_eq_true_eq, EmbeddingLike.apply_eq_iff_eq]
  rw [heq]
  exact ComputableInPolyTime.ite hcond hKC hKS

private theorem isPPTOn_execute_diag {encKOut : KOut ↪ List Bool}
    {encT₂ : T₂ ↪ List Bool} {encK₂ : K₂ ↪ List Bool} {S₂ : StagePAKE KOut T₂ K₂}
    (hS₂ : IsPPTOn (encProd encKOut encKOut) (encStageOutcome encT₂ encK₂)
      fun ep => S₂.execute ep.1 ep.2) :
    IsPPTOn encKOut (encStageOutcome encT₂ encK₂) fun e => S₂.execute e e :=
  hS₂.preprocess (prepare := fun e => (e, e)) (by realize_ppt)

variable [DecidableEq PW] [DecidableEq T₁] [DecidableEq K₁] [DecidableEq T₂] [DecidableEq K₂]

private theorem eval_runCombRO_adapt_eq_cachedSampler {pwC pwS : PW}
    (ctx : CombROEncCtx PW T₁ K₁ KOut T₂ K₂ pwC pwS) (sampleOut : ProbComp KOut)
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

private theorem isPPTOn_runCombRO {Caller V : Type} {pwC pwS : PW}
    {encCaller : Caller ↪ List Bool} {encView : V ↪ List Bool}
    (ctx : CombROEncCtx PW T₁ K₁ KOut T₂ K₂ pwC pwS)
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

private def runCombInit {V : Type} {pwC pwS : PW}
    (ctx : CombROEncCtx PW T₁ K₁ KOut T₂ K₂ pwC pwS)
    (sampleOut : ProbComp KOut) (AWord : V → FunctionOracleComp Unit Bool) (ideal : Bool)
    (v : V) (th₁ : T₁) (k₁ : K₁) (eprs : KOut) (k₂ : K₂) (th₂ : T₂) (kChal : KOut) :
    ProbComp Bool :=
  runCombRO sampleOut (ctx.codec.adapt (AWord v))
    (combInitCache pwC th₁ k₁ eprs k₂ th₂ kChal ideal)

private def runCombMismatchInit {V : Type} {pwC pwS : PW}
    (ctx : CombROEncCtx PW T₁ K₁ KOut T₂ K₂ pwC pwS)
    (sampleOut : ProbComp KOut) (AWord : V → FunctionOracleComp Unit Bool) (ideal : Bool)
    (v : V) (out₁ : StageOutcome T₁ K₁) (eprsC eprsS : KOut)
    (out₂ : StageOutcome T₂ K₂) (kC kS : KOut) : ProbComp Bool :=
  runCombRO sampleOut (ctx.codec.adapt (AWord v))
    (combMismatchInitCache pwC pwS out₁ eprsC eprsS out₂ kC kS ideal)

section ReductionCerts
variable {pwC pwS : PW} (ctx : CombROEncCtx PW T₁ K₁ KOut T₂ K₂ pwC pwS)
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
  have hEff := ctx.heffC.comp hEffArg
  have hKdf := ctx.hkdf.comp hKdfArg
  have hInit : ComputableInPolyTime
      (fun a => (combInitCache pwC (mkTh₁ a) (mkK₁ a) (mkEprs a) (mkK₂ a) (mkTh₂ a)
        (mkKChal a) ideal).map fun e => (ctx.encQ e.1, ctx.encKOut e.2))
      encCaller (encMemoCache encBits encBits) := by
    cases ideal <;> simp only [combInitCache_false, combInitCache_true, List.map_cons,
      List.map_nil] <;> realize_ppt
  exact isPPTOn_runCombRO ctx (hsample.preprocess (.const ())) hA hmkView hInit

private theorem isPPTOn_runCombMismatchInit {Caller V : Type} {encCaller : Caller ↪ List Bool}
    {encView : V ↪ List Bool} {AWord : V → FunctionOracleComp Unit Bool} {ideal : Bool}
    {mkView : Caller → V} {mkOut₁ : Caller → StageOutcome T₁ K₁}
    {mkEprsC mkEprsS mkKC mkKS : Caller → KOut} {mkOut₂ : Caller → StageOutcome T₂ K₂}
    (hA : IsOraclePPTOn encView encBool AWord)
    (hmkView : ComputableInPolyTime mkView encCaller encView)
    (hOut₁ : ComputableInPolyTime mkOut₁ encCaller (encStageOutcome ctx.encT₁ ctx.encK₁))
    (hEprsC : ComputableInPolyTime mkEprsC encCaller ctx.encKOut)
    (hEprsS : ComputableInPolyTime mkEprsS encCaller ctx.encKOut)
    (hOut₂ : ComputableInPolyTime mkOut₂ encCaller (encStageOutcome ctx.encT₂ ctx.encK₂))
    (hKC : ComputableInPolyTime mkKC encCaller ctx.encKOut)
    (hKS : ComputableInPolyTime mkKS encCaller ctx.encKOut) :
    IsPPTOn encCaller encBool (fun a => runCombMismatchInit ctx sampleOut AWord ideal
      (mkView a) (mkOut₁ a) (mkEprsC a) (mkEprsS a) (mkOut₂ a) (mkKC a) (mkKS a)) := by
  have hEffC := ctx.heffC.comp (show ComputableInPolyTime
    (fun a => ((mkOut₁ a).clientTranscript, (mkOut₁ a).clientKey))
    encCaller (encProd ctx.encT₁ ctx.encK₁) by realize_ppt)
  have hEffS := ctx.heffS.comp (show ComputableInPolyTime
    (fun a => ((mkOut₁ a).serverTranscript, (mkOut₁ a).serverKey))
    encCaller (encProd ctx.encT₁ ctx.encK₁) by realize_ppt)
  have hKdfC := ctx.hkdf.comp (show ComputableInPolyTime
    (fun a => (PAKEView.mk (mkOut₂ a).clientTranscript (mkOut₂ a).clientKey, (mkOut₁ a).clientKey))
    encCaller (encProd (encPAKEView ctx.encT₂ ctx.encK₂) ctx.encK₁) by realize_ppt)
  have hKdfS := ctx.hkdf.comp (show ComputableInPolyTime
    (fun a => (PAKEView.mk (mkOut₂ a).serverTranscript (mkOut₂ a).serverKey, (mkOut₁ a).serverKey))
    encCaller (encProd (encPAKEView ctx.encT₂ ctx.encK₂) ctx.encK₁) by realize_ppt)
  have hInit : ComputableInPolyTime
      (fun a => (combMismatchInitCache pwC pwS (mkOut₁ a) (mkEprsC a) (mkEprsS a) (mkOut₂ a)
        (mkKC a) (mkKS a) ideal).map fun e => (ctx.encQ e.1, ctx.encKOut e.2))
      encCaller (encMemoCache encBits encBits) := by
    cases ideal <;> simp only [combMismatchInitCache_false, combMismatchInitCache_true,
      List.map_cons, List.map_nil] <;> realize_ppt
  exact isPPTOn_runCombRO ctx (hsample.preprocess (.const ())) hA hmkView hInit

private theorem isPPTOn_runCombMismatchOutcome
    {AWord : StageOutcome (CombTranscript T₁ T₂) KOut → FunctionOracleComp Unit Bool}
    (hA : IsOraclePPTOn (encStageOutcome (encCombTranscript ctx.encT₁ ctx.encT₂) ctx.encKOut)
      encBool AWord) (ideal : Bool) :
    IsPPTOn
      (encProd (encProd (encStageOutcome ctx.encT₁ ctx.encK₁) (encStageOutcome ctx.encT₂ ctx.encK₂))
        (encProd (encProd ctx.encKOut ctx.encKOut) (encProd ctx.encKOut ctx.encKOut)))
      encBool
      (fun ((out₁, out₂), ((eprsC, eprsS), (kC, kS))) =>
        let kSOut := if ideal then kS else combMismatchServerKey out₁ out₂ kC kS
        runCombMismatchInit ctx sampleOut AWord ideal
          ⟨⟨out₁.clientTranscript, out₂.clientTranscript⟩,
            ⟨out₁.serverTranscript, out₂.serverTranscript⟩, kC, kSOut⟩
          out₁ eprsC eprsS out₂ kC kS) := by
  let eSt := encProd (encProd (encStageOutcome ctx.encT₁ ctx.encK₁)
      (encStageOutcome ctx.encT₂ ctx.encK₂))
    (encProd (encProd ctx.encKOut ctx.encKOut) (encProd ctx.encKOut ctx.encKOut))
  have hSrv := computable_combMismatchServerKey (encCaller := eSt)
    (encT₁ := ctx.encT₁) (encK₁ := ctx.encK₁) (encKOut := ctx.encKOut)
    (encT₂ := ctx.encT₂) (encK₂ := ctx.encK₂)
    (mkOut₁ := fun s => s.1.1) (mkOut₂ := fun s => s.1.2)
    (mkKC := fun s => s.2.2.1) (mkKS := fun s => s.2.2.2)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  exact isPPTOn_runCombMismatchInit ctx hsample hA (by cases ideal <;> realize_ppt)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt)

private theorem isPPTOn_stage1BitReduction (S₂ : StagePAKE KOut T₂ K₂)
    (hS₂ : IsPPTOn (encProd ctx.encKOut ctx.encKOut) (encStageOutcome ctx.encT₂ ctx.encK₂)
      fun ep => S₂.execute ep.1 ep.2)
    (AWord : StageOutcome (CombTranscript T₁ T₂) KOut → FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn (encStageOutcome (encCombTranscript ctx.encT₁ ctx.encT₂) ctx.encKOut)
      encBool AWord) (ideal : Bool) :
    IsPPTOn (encStageOutcome ctx.encT₁ ctx.encK₁) encBool
      (stage1BitReduction S₂ sampleOut pwC pwS (fun v => ctx.codec.adapt (AWord v)) ideal) := by
  by_cases hEq : pwC = pwS
  · have hS₂Diag := isPPTOn_execute_diag hS₂
    have hprog : IsPPTOn (encStageOutcome ctx.encT₁ ctx.encK₁) encBool
        (fun out₁ : StageOutcome T₁ K₁ => do
          let eprs ← sampleOut
          let out₂ ← S₂.execute eprs eprs
          let kChal ← sampleOut
          runCombInit ctx sampleOut AWord ideal
            ⟨⟨out₁.clientTranscript, out₂.clientTranscript⟩,
              ⟨out₁.serverTranscript, out₂.serverTranscript⟩, kChal, kChal⟩
            out₁.clientTranscript out₁.clientKey eprs out₂.clientKey out₂.clientTranscript kChal) :=
      by realize_ppt
    exact hprog.congr fun out₁ => by simp only [stage1BitReduction, hEq, ↓reduceIte, runCombInit]
  · have hPrep : IsPPTOn (encStageOutcome ctx.encT₁ ctx.encK₁)
        (encProd (encProd (encStageOutcome ctx.encT₁ ctx.encK₁)
            (encStageOutcome ctx.encT₂ ctx.encK₂))
          (encProd (encProd ctx.encKOut ctx.encKOut) (encProd ctx.encKOut ctx.encKOut)))
        (fun out₁ => do
          let eprsC ← sampleOut
          let eprsS ← sampleOut
          let out₂ ← S₂.execute eprsC eprsS
          let kC ← sampleOut
          let kS ← sampleOut
          return ((out₁, out₂), ((eprsC, eprsS), (kC, kS)))) := by realize_ppt
    exact (hPrep.bind (isPPTOn_runCombMismatchOutcome ctx hsample hA ideal)).congr fun out₁ => by
      simp only [stage1BitReduction, hEq, ↓reduceIte, runCombMismatchInit, pmf_norm]

/-- **Fixed-parameter strict-PPT certificate for `stage1Reduction`** (uses `encUnit` for fixed
`(pwC, pwS)` and `sampleOut`; family-level instantiation is deferred to downstream
security-parameter compositions). -/
theorem isPPTOn_stage1Reduction (S₂ : StagePAKE KOut T₂ K₂)
    (hS₂ : IsPPTOn (encProd ctx.encKOut ctx.encKOut) (encStageOutcome ctx.encT₂ ctx.encK₂)
      fun ep => S₂.execute ep.1 ep.2)
    (AWord : StageOutcome (CombTranscript T₁ T₂) KOut → FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn (encStageOutcome (encCombTranscript ctx.encT₁ ctx.encT₂) ctx.encKOut)
      encBool AWord) :
    IsPPTOn (encStageOutcome ctx.encT₁ ctx.encK₁) encBool
      (stage1Reduction S₂ sampleOut pwC pwS (fun v => ctx.codec.adapt (AWord v))) := by
  let eO₁ := encStageOutcome ctx.encT₁ ctx.encK₁
  have hBit (b : Bool) := (isPPTOn_stage1BitReduction ctx hsample S₂ hS₂ AWord hA b).preprocess
    (ComputableInPolyTime.fst eO₁ encBool)
  have hrun : IsPPTOn (encProd eO₁ encBool) encBool (fun p : StageOutcome T₁ K₁ × Bool =>
      stage1BitReduction S₂ sampleOut pwC pwS (fun v => ctx.codec.adapt (AWord v)) p.2 p.1) :=
    (IsPPTOn.cond (ComputableInPolyTime.snd eO₁ encBool) (hBit true) (hBit false)).congr
      fun p => by cases p.2 <;> rfl
  exact ((isPPTOn_uniform_bool eO₁).keep_input.bind
    (hrun.map_with (f := fun p g => g ^^ p.2) (by realize_ppt))).congr fun _ => by
    simp [stage1Reduction, stage1BitReduction, pmf_norm]

/-- **Fixed-parameter strict-PPT certificate for `stage2Reduction`** (uses `encUnit` for fixed
`(pwC, pwS)`, `sampleOut`, and `S₁.execute pwC pwS`). -/
theorem isPPTOn_stage2Reduction (S₁ : StagePAKE PW T₁ K₁)
    (hS₁ : IsPPTOn encUnit (encStageOutcome ctx.encT₁ ctx.encK₁) fun _ => S₁.execute pwC pwS)
    (AWord : StageOutcome (CombTranscript T₁ T₂) KOut → FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn (encStageOutcome (encCombTranscript ctx.encT₁ ctx.encT₂) ctx.encKOut)
      encBool AWord) :
    IsPPTOn (encProd (encProd ctx.encKOut ctx.encKOut) (encStageOutcome ctx.encT₂ ctx.encK₂))
      encBool
      (stage2Reduction S₁ sampleOut pwC pwS (fun v => ctx.codec.adapt (AWord v))) := by
  by_cases hEq : pwC = pwS
  · have hprog : IsPPTOn
        (encProd (encProd ctx.encKOut ctx.encKOut) (encStageOutcome ctx.encT₂ ctx.encK₂)) encBool
        (fun input : (KOut × KOut) × StageOutcome T₂ K₂ => do
          let out₁ ← S₁.execute pwC pwS
          let kChal ← sampleOut
          runCombInit ctx sampleOut AWord false
            ⟨⟨out₁.clientTranscript, input.2.clientTranscript⟩,
              ⟨out₁.serverTranscript, input.2.serverTranscript⟩, kChal, kChal⟩
            out₁.clientTranscript out₁.clientKey input.1.1 input.2.clientKey
            input.2.clientTranscript kChal) := by realize_ppt
    exact hprog.congr fun ⟨⟨_, _⟩, _⟩ => by simp only [stage2Reduction, hEq, ↓reduceIte,
      runCombInit]
  · have hPrep : IsPPTOn
        (encProd (encProd ctx.encKOut ctx.encKOut) (encStageOutcome ctx.encT₂ ctx.encK₂))
        (encProd (encProd (encStageOutcome ctx.encT₁ ctx.encK₁)
            (encStageOutcome ctx.encT₂ ctx.encK₂))
          (encProd (encProd ctx.encKOut ctx.encKOut) (encProd ctx.encKOut ctx.encKOut)))
        (fun ((eprsC, eprsS), out₂) => do
          let out₁ ← S₁.execute pwC pwS
          let kC ← sampleOut
          let kS ← sampleOut
          return ((out₁, out₂), ((eprsC, eprsS), (kC, kS)))) := by realize_ppt
    exact (hPrep.bind (isPPTOn_runCombMismatchOutcome ctx hsample hA false)).congr
      fun ⟨⟨_, _⟩, _⟩ => by
        simp only [stage2Reduction, hEq, Bool.false_eq_true, ↓reduceIte, runCombMismatchInit,
          pmf_norm]

/-- **Fixed-parameter strict-PPT certificate for `pwHidingStage1Reduction`** (uses `encUnit` for
fixed `(pwC, pwS)` and `sampleOut`). -/
theorem isPPTOn_pwHidingStage1Reduction (S₂ : StagePAKE KOut T₂ K₂)
    (hS₂ : IsPPTOn (encProd ctx.encKOut ctx.encKOut) (encStageOutcome ctx.encT₂ ctx.encK₂)
      fun ep => S₂.execute ep.1 ep.2)
    (AWord : CombTranscript T₁ T₂ × CombTranscript T₁ T₂ → FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn
      (encProd (encCombTranscript ctx.encT₁ ctx.encT₂) (encCombTranscript ctx.encT₁ ctx.encT₂))
      encBool AWord) :
    IsPPTOn (encStageOutcome ctx.encT₁ ctx.encK₁) encBool
      (pwHidingStage1Reduction S₂ sampleOut pwC pwS (fun tr => ctx.codec.adapt (AWord tr))) := by
  by_cases hEq : pwC = pwS
  · have hS₂Diag := isPPTOn_execute_diag hS₂
    exact (show IsPPTOn (encStageOutcome ctx.encT₁ ctx.encK₁) encBool
        (fun out₁ : StageOutcome T₁ K₁ => do
          let eprs ← sampleOut
          let out₂ ← S₂.execute eprs eprs
          runCombInit ctx sampleOut AWord true
            (⟨out₁.clientTranscript, out₂.clientTranscript⟩,
              ⟨out₁.serverTranscript, out₂.serverTranscript⟩)
            out₁.clientTranscript out₁.clientKey eprs out₂.clientKey out₂.clientTranscript eprs)
        by realize_ppt).congr fun out₁ => by
      simp only [pwHidingStage1Reduction, hEq, ↓reduceIte, runCombInit, combInitCache_true]
  · have hPrep : IsPPTOn (encStageOutcome ctx.encT₁ ctx.encK₁)
        (encProd (encProd (encStageOutcome ctx.encT₁ ctx.encK₁)
            (encStageOutcome ctx.encT₂ ctx.encK₂))
          (encProd ctx.encKOut ctx.encKOut))
        (fun out₁ => do
          let eprsC ← sampleOut
          let eprsS ← sampleOut
          let out₂ ← S₂.execute eprsC eprsS
          return ((out₁, out₂), (eprsC, eprsS))) := by realize_ppt
    have hRun : IsPPTOn
        (encProd (encProd (encStageOutcome ctx.encT₁ ctx.encK₁)
            (encStageOutcome ctx.encT₂ ctx.encK₂))
          (encProd ctx.encKOut ctx.encKOut))
        encBool
        (fun ((out₁, out₂), (eprsC, eprsS)) =>
          runCombMismatchInit ctx sampleOut AWord true
            (⟨out₁.clientTranscript, out₂.clientTranscript⟩,
              ⟨out₁.serverTranscript, out₂.serverTranscript⟩)
            out₁ eprsC eprsS out₂ eprsC eprsS) :=
      isPPTOn_runCombMismatchInit ctx hsample hA (by realize_ppt)
        (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
        (by realize_ppt) (by realize_ppt)
    exact (hPrep.bind hRun).congr fun out₁ => by
      simp only [pwHidingStage1Reduction, hEq, ↓reduceIte, runCombMismatchInit,
        combMismatchInitCache_true, pmf_norm]

end ReductionCerts
end EfficiencyCertificates

/-! ### 7. Concrete non-vacuous and negative witnesses -/

private noncomputable def idealFin16 (PW : Type) [DecidableEq PW] :
    StagePAKE PW Unit (Fin 16) where
  execute pwC pwS :=
    if pwC = pwS then (fun k => ⟨(), (), k, k⟩) <$> ProbComp.uniform (Fin 16)
    else do
      let kC ← ProbComp.uniform (Fin 16)
      let kS ← ProbComp.uniform (Fin 16)
      return ⟨(), (), kC, kS⟩

private theorem idealFin16_spec (PW : Type) [DecidableEq PW] :
    (idealFin16 PW).Correct ∧ (idealFin16 PW).IsUnconditionallyPasswordHiding ∧
      ∀ pwC pwS (B : StageDistinguisher Unit (Fin 16)),
        pakeKeyIndAdv (idealFin16 PW) pwC pwS B = 0 := by
  refine ⟨fun pw _ h => ?_, fun pwC₁ pwS₁ pwC₂ pwS₂ => ?_, fun pwC pwS B => ?_⟩
  · simp only [idealFin16, ↓reduceIte] at h
    supp_cases h with ⟨_, _, rfl⟩
    exact ⟨rfl, rfl⟩
  · have htr (p q : PW) : (ProbComp.eval ((idealFin16 PW).execute p q)).map
        (fun out => (out.clientTranscript, out.serverTranscript)) = PMF.pure ((), ()) := by
      by_cases hEq : p = q <;>
        simp [idealFin16, hEq, pmf_norm, ProbComp.eval_uniform, PMF.map, Function.comp_def]
    rw [htr, htr]
  · rw [pakeKeyIndAdv, (by
      by_cases hEq : pwC = pwS <;>
        simp [pakeKeyIndGame, idealFin16, hEq, pmf_norm, ProbComp.eval_uniform] :
      pakeKeyIndGame (idealFin16 PW) pwC pwS B false =
        pakeKeyIndGame (idealFin16 PW) pwC pwS B true), Game.advantage_self]

/-- Non-vacuity witness for **Half 1** (matching and mismatching sessions), the **eager-ROM
bridge**, and **parallel-vs-sequential separation** (`|K₁| = 16`, `q = 2`). -/
private example :
    let S₁ := idealFin16 Bool
    let S₂ := pwLeakingStage (Fin 16) (0 : Fin 16)
    let combPar := parallelCombine S₁ (pwLeakingStage Bool (0 : Fin 16)) (fun _ _ k₁ => k₁)
    (∀ hEff hKdf, (seqCombine S₁ S₂ hEff hKdf).Correct) ∧
      (∀ (pw : Bool) (A : CombROAdversary Bool Unit (Fin 16) (Fin 16) (Fin 16) (Fin 16)),
        (∀ v, (A v).IsQueryBounded 2) →
        Game.advantage (seqCombineROMKeyIndGame S₁ S₂ pw pw A false)
          (seqCombineROMKeyIndGame S₁ S₂ pw pw A true) ≤ (2 : ℝ≥0) / 16) ∧
      (∀ (A : CombROAdversary Bool Unit (Fin 16) (Fin 16) (Fin 16) (Fin 16)),
        (∀ v, (A v).IsQueryBounded 2) →
        Game.advantage (seqCombineROMKeyIndGame S₁ S₂ false true A false)
          (seqCombineROMKeyIndGame S₁ S₂ false true A true) ≤ (5 : ℝ≥0) / 16) ∧
      Game.advantage
        ((ProbComp.eval (combPar.execute false false)).map fun o =>
          decide (o.clientTranscript.stage2 = false))
        ((ProbComp.eval (combPar.execute true true)).map fun o =>
          decide (o.clientTranscript.stage2 = false)) = 1 ∧
      (∀ (A : CombTranscriptAdversary Bool Unit (Fin 16) (Fin 16) (Fin 16) (Fin 16)),
        (∀ tr, (A tr).IsQueryBounded 2) →
        Game.advantage (seqCombineROMTranscriptGame S₁ S₂ false true A)
          (seqCombineROMTranscriptGame S₁ S₂ true false A) ≤ (4 : ℝ≥0) / 16) := by
  obtain ⟨h1, hph, hzero⟩ := idealFin16_spec Bool
  have h2 : (pwLeakingStage (Fin 16) (0 : Fin 16)).Correct := fun _ _ h => by
    supp_cases h [pwLeakingStage]
    exact ⟨rfl, rfl⟩
  refine ⟨fun hEff hKdf => seqCombine_honest_correctness h1 h2 hEff hKdf,
    fun pw A hq => ?_, fun A hq => ?_,
    parallelCombiner_leaks_if_stage2_leaks_pw (idealFin16 Bool) (0 : Fin 16)
      (fun _ _ k₁ => k₁) Bool.false_ne_true, fun A hq => ?_⟩
  · rw [seqCombineROMKeyIndGame_eq_combKeyIndGame _ _ pw pw (fun _ => ⟨h1, h2⟩),
      seqCombineROMKeyIndGame_eq_combKeyIndGame _ _ pw pw (fun _ => ⟨h1, h2⟩)]
    have hmin := seqCombine_passiveKeyInd_adv_le_min (idealFin16 Bool) (pwLeakingStage (Fin 16) 0)
      (ProbComp.eval_uniform (Fin 16)) pw A hq
    simpa [combKeyIndAdv, hzero] using hmin.trans (min_le_left _ _)
  · rw [seqCombineROMKeyIndGame_eq_combKeyIndGame _ _ false true
        (fun h => absurd h Bool.false_ne_true),
      seqCombineROMKeyIndGame_eq_combKeyIndGame _ _ false true
        (fun h => absurd h Bool.false_ne_true)]
    have hmin := seqCombine_passiveKeyInd_adv_le_min_mismatch (idealFin16 Bool)
      (pwLeakingStage (Fin 16) 0) (ProbComp.eval_uniform (Fin 16)) Bool.false_ne_true A hq
    simpa [combKeyIndAdv, hzero] using hmin.trans (min_le_left _ _)
  · rw [seqCombineROMTranscriptGame_eq_combTranscriptGame _ _ false true
        (fun h => absurd h Bool.false_ne_true),
      seqCombineROMTranscriptGame_eq_combTranscriptGame _ _ true false
        (fun h => absurd h Bool.false_ne_true.symm)]
    have hle := seqCombine_passwordHiding_of_stage1 (idealFin16 Bool) (pwLeakingStage (Fin 16) 0)
      (ProbComp.eval_uniform (Fin 16)) hph false true true false (by simp) A hq
    rw [hzero, hzero, zero_add, zero_add] at hle
    exact hle.trans_eq (by norm_num)

/-- Non-vacuity witness for **Half 2** (matching and mismatching sessions) and the `min` bounds:
constant-`0` Stage 1 + ideal Stage 2 (`|K₂| = |KOut| = 16`, `q = 2`, bounds `2 / 16` and `6 / 16`).
-/
private example :
    let S₁ : StagePAKE Bool (Fin 16) (Fin 16) := ⟨fun _ _ => pure ⟨0, 0, 0, 0⟩⟩
    let S₂ := idealFin16 (Fin 16)
    S₁.Correct ∧ S₂.Correct ∧
      (∀ (pw : Bool) (A : CombROAdversary Bool (Fin 16) (Fin 16) Unit (Fin 16) (Fin 16)),
        (∀ v, (A v).IsQueryBounded 2) →
        Game.advantage (seqCombineROMKeyIndGame S₁ S₂ pw pw A false)
          (seqCombineROMKeyIndGame S₁ S₂ pw pw A true) ≤ (2 : ℝ≥0) / 16) ∧
      (∀ (A : CombROAdversary Bool (Fin 16) (Fin 16) Unit (Fin 16) (Fin 16)),
        (∀ v, (A v).IsQueryBounded 2) →
        Game.advantage (seqCombineROMKeyIndGame S₁ S₂ false true A false)
          (seqCombineROMKeyIndGame S₁ S₂ false true A true) ≤ (6 : ℝ≥0) / 16) := by
  intro S₁
  obtain ⟨h2, _, hzero⟩ := idealFin16_spec (Fin 16)
  have h1 : S₁.Correct := fun _ _ h => by
    supp_cases h [S₁]
    exact ⟨rfl, rfl⟩
  refine ⟨h1, h2, fun pw A hq => ?_, fun A hq => ?_⟩
  · rw [seqCombineROMKeyIndGame_eq_combKeyIndGame _ _ pw pw (fun _ => ⟨h1, h2⟩),
      seqCombineROMKeyIndGame_eq_combKeyIndGame _ _ pw pw (fun _ => ⟨h1, h2⟩)]
    have hz : pakeRandPwKeyIndAdv (idealFin16 (Fin 16)) diagUniform
        (stage2Reduction S₁ (ProbComp.uniform (Fin 16)) pw pw A) = 0 :=
      le_antisymm (pakeRandPwKeyIndAdv_le_of_forall _ _ _ fun p _ => (hzero p.1 p.2 _).le) zero_le
    have hmin := seqCombine_passiveKeyInd_adv_le_min S₁ (idealFin16 (Fin 16))
      (ProbComp.eval_uniform (Fin 16)) pw A hq
    simpa [combKeyIndAdv, hz] using hmin.trans (min_le_right _ _)
  · rw [seqCombineROMKeyIndGame_eq_combKeyIndGame _ _ false true
        (fun h => absurd h Bool.false_ne_true),
      seqCombineROMKeyIndGame_eq_combKeyIndGame _ _ false true
        (fun h => absurd h Bool.false_ne_true)]
    have hz : pakeRandPwKeyIndAdv (idealFin16 (Fin 16)) (PMF.uniformOfFintype (Fin 16 × Fin 16))
        (stage2Reduction S₁ (ProbComp.uniform (Fin 16)) false true A) = 0 :=
      le_antisymm (pakeRandPwKeyIndAdv_le_of_forall _ _ _ fun p _ => (hzero p.1 p.2 _).le) zero_le
    have hmin := seqCombine_passiveKeyInd_adv_le_min_mismatch S₁ (idealFin16 (Fin 16))
      (ProbComp.eval_uniform (Fin 16)) Bool.false_ne_true A hq
    have hle := hmin.trans (min_le_right _ _)
    rw [combKeyIndAdv, hz, zero_add] at hle
    exact hle.trans_eq (by norm_num)

private def toyEncQ : CombROQuery Bool Bool Bool Bool Bool ↪ List Bool where
  toFun
    | .eff pw th₁ k₁ => [false, pw, th₁, k₁]
    | .kdf k₂ th₂ k₁ => [true, k₂, th₂, k₁]
  inj' := by rintro (⟨_, _, _⟩ | ⟨_, _, _⟩) (⟨_, _, _⟩ | ⟨_, _, _⟩) h <;> cases h <;> rfl

private def toyDecQ : List Bool → Option (CombROQuery Bool Bool Bool Bool Bool)
  | [false, pw, th₁, k₁] => some (.eff pw th₁ k₁)
  | [true, k₂, th₂, k₁] => some (.kdf k₂ th₂ k₁)
  | _ => none

private theorem toyDecQ_iff (w : List Bool) (q : CombROQuery Bool Bool Bool Bool Bool) :
    toyDecQ w = some q ↔ toyEncQ q = w :=
  ⟨fun h => by
      rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> try cases a
      all_goals cases h
      all_goals rfl,
   fun h => by
      subst h
      cases q <;> rfl⟩

private theorem toyDecQ_isSome :
    ComputableInPolyTime (fun w : List Bool => (toyDecQ w).isSome) encBits encBool := by
  have heq : (fun w : List Bool => (toyDecQ w).isSome) = fun w => decide (w.length = 4) := by
    funext w
    rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> try cases a
    all_goals rfl
  rw [heq]
  realize_ppt

private def toyCtx (pwC pwS : Bool) : CombROEncCtx Bool Bool Bool Bool Bool Bool pwC pwS where
  encT₁ := encBool
  encK₁ := encBool
  encKOut := encBool
  encT₂ := encBool
  encK₂ := encBool
  encQ := toyEncQ
  decQ := toyDecQ
  hdecQ := toyDecQ_iff
  hisSome := toyDecQ_isSome
  heffC := by
    change ComputableInPolyTime (fun p : Bool × Bool => [false, pwC, p.1, p.2]) _ _
    realize_ppt
  heffS := by
    change ComputableInPolyTime (fun p : Bool × Bool => [false, pwS, p.1, p.2]) _ _
    realize_ppt
  hkdf := by
    change ComputableInPolyTime (fun p : PAKEView Bool Bool × Bool =>
      [true, p.1.key, p.1.transcript, p.2]) _ _
    realize_ppt

/-- Non-vacuity witness for **`CombROEncCtx`** and all three strict-PPT reduction certificates
(`isPPTOn_stage1Reduction`, `isPPTOn_stage2Reduction`, `isPPTOn_pwHidingStage1Reduction`) on both
matching (`(false, false)`) and mismatching (`(false, true)`) sessions with a 1-query
`IsOraclePPTOn` word adversary. -/
private example :
    ∃ (ctxM : CombROEncCtx Bool Bool Bool Bool Bool Bool false false)
      (ctxD : CombROEncCtx Bool Bool Bool Bool Bool Bool false true)
      (S₁ : StagePAKE Bool Bool Bool) (S₂ : StagePAKE Bool Bool Bool)
      (AWord : StageOutcome (CombTranscript Bool Bool) Bool → FunctionOracleComp Unit Bool)
      (TWord : CombTranscript Bool Bool × CombTranscript Bool Bool → FunctionOracleComp Unit Bool),
      (∀ v, (ctxM.codec.adapt (AWord v)).IsQueryBounded 1) ∧
        IsPPTOn (encStageOutcome ctxM.encT₁ ctxM.encK₁) encBool
          (stage1Reduction S₂ (ProbComp.uniform Bool) false false
            fun v => ctxM.codec.adapt (AWord v)) ∧
        IsPPTOn (encStageOutcome ctxD.encT₁ ctxD.encK₁) encBool
          (stage1Reduction S₂ (ProbComp.uniform Bool) false true
            fun v => ctxD.codec.adapt (AWord v)) ∧
        IsPPTOn (encProd (encProd ctxD.encKOut ctxD.encKOut)
            (encStageOutcome ctxD.encT₂ ctxD.encK₂)) encBool
          (stage2Reduction S₁ (ProbComp.uniform Bool) false true
            fun v => ctxD.codec.adapt (AWord v)) ∧
        IsPPTOn (encStageOutcome ctxD.encT₁ ctxD.encK₁) encBool
          (pwHidingStage1Reduction S₂ (ProbComp.uniform Bool) false true
            fun tr => ctxD.codec.adapt (TWord tr)) := by
  let S₁ : StagePAKE Bool Bool Bool :=
    ⟨fun _ _ => (fun k => ⟨false, false, k, k⟩) <$> ProbComp.uniform Bool⟩
  let S₂ : StagePAKE Bool Bool Bool := pwLeakingStage Bool false
  let AWord : StageOutcome (CombTranscript Bool Bool) Bool → FunctionOracleComp Unit Bool :=
    fun v => do
      let r ← List.take 1 <$> ProbOracleComp.query
        ((), [true, false, v.clientTranscript.stage2, v.clientKey])
      return decide (r = [v.clientKey])
  let TWord : CombTranscript Bool Bool × CombTranscript Bool Bool → FunctionOracleComp Unit Bool :=
    fun tr => do
      let r ← List.take 1 <$> ProbOracleComp.query ((), [false, false, tr.1.stage1, false])
      return decide (r = [tr.1.stage1])
  have hsample : IsPPTOn encUnit encBool fun _ => ProbComp.uniform Bool :=
    isPPTOn_uniform_bool encUnit
  have hS₁ : IsPPTOn encUnit (encStageOutcome encBool encBool) fun _ => S₁.execute false true := by
    dsimp only [S₁]; realize_ppt
  have hS₂ : IsPPTOn (encProd encBool encBool) (encStageOutcome encBool encBool)
      fun ep => S₂.execute ep.1 ep.2 := by
    unfold S₂ pwLeakingStage; realize_ppt
  have hA : IsOraclePPTOn (encStageOutcome (encCombTranscript encBool encBool) encBool)
      encBool AWord := by
    dsimp only [AWord]; realize_ppt
  have hT : IsOraclePPTOn (encProd (encCombTranscript encBool encBool)
      (encCombTranscript encBool encBool)) encBool TWord := by
    dsimp only [TWord]; realize_ppt
  refine ⟨toyCtx false false, toyCtx false true, S₁, S₂, AWord, TWord, fun v => ?_,
    isPPTOn_stage1Reduction (toyCtx false false) hsample S₂ hS₂ AWord hA,
    isPPTOn_stage1Reduction (toyCtx false true) hsample S₂ hS₂ AWord hA,
    isPPTOn_stage2Reduction (toyCtx false true) hsample S₁ hS₁ AWord hA,
    isPPTOn_pwHidingStage1Reduction (toyCtx false true) hsample S₂ hS₂ TWord hT⟩
  exact (toyCtx false false).codec.isQueryBounded_adapt
    (((OracleComp.isCostBounded_map_iff (List.take 1) _ 1).mpr
      (OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) (fun _ => 1))
        (Sum.inr ((), [true, false, v.clientTranscript.stage2, v.clientKey])))).bind
      fun r => OracleComp.IsCostBounded.pure (decide (r = [v.clientKey])) 0)

/-- **Negative/boundary witness (mismatch-session attack)**: a PAKE that behaves ideally on
matching passwords (`pwC = pwS`) yet leaks both passwords in plaintext and outputs colliding
constant keys `(0, 0)` on mismatching passwords (`pwC ≠ pwS`). Satisfies `Correct` and has zero
matching-session advantage, yet is rejected by both `IsUnconditionallyPasswordHiding` and
mismatch-session `pakeKeyIndAdv` (exact advantage `15 / 16 > 0`). -/
private example :
    let Sbad : StagePAKE Bool (Option Bool) (Fin 16) :=
      ⟨fun pwC pwS =>
        if pwC = pwS then (fun k => ⟨none, none, k, k⟩) <$> ProbComp.uniform (Fin 16)
        else pure ⟨some pwC, some pwS, 0, 0⟩⟩
    let D : StageDistinguisher (Option Bool) (Fin 16) :=
      fun out => pure (decide (out.clientKey = out.serverKey))
    Sbad.Correct ∧
      (∀ pw B, pakeKeyIndAdv Sbad pw pw B = 0) ∧
      ¬ Sbad.IsUnconditionallyPasswordHiding ∧
      0 < pakeKeyIndAdv Sbad false true D := by
  intro Sbad D
  refine ⟨fun pw _ h => ?_, fun pw B => ?_, fun hph => ?_, ?_⟩
  · simp only [Sbad, ↓reduceIte] at h
    supp_cases h with ⟨_, _, rfl⟩
    exact ⟨rfl, rfl⟩
  · have heq : pakeKeyIndGame Sbad pw pw B false = pakeKeyIndGame Sbad pw pw B true := by
      simp [pakeKeyIndGame, Sbad, pmf_norm, ProbComp.eval_uniform]
    rw [pakeKeyIndAdv, heq, Game.advantage_self]
  · have hEq := congrArg (fun μ => μ (none, none)) (hph false false false true)
    simp [Sbad, pmf_norm, ProbComp.eval_uniform, PMF.map, Function.comp_def] at hEq
  · have hreal : pakeKeyIndGame Sbad false true D false = PMF.pure true := by
      simp [pakeKeyIndGame, Sbad, D, pmf_norm]
    have hideal : Game.succProbability (pakeKeyIndGame Sbad false true D true) = (16 : ℝ≥0)⁻¹ := by
      have hev : pakeKeyIndGame Sbad false true D true =
          (PMF.uniformOfFintype (Fin 16)).bind fun kC =>
            (PMF.uniformOfFintype (Fin 16)).map fun kS => decide (kS = kC) := by
        simp only [pakeKeyIndGame, Sbad, D, Bool.false_eq_true, ↓reduceIte, pmf_norm, PMF.map,
          Function.comp_def, eq_comm]
      rw [Game.succProbability, hev, PMF.bind_apply]
      have hinner (kC : Fin 16) : ((PMF.uniformOfFintype (Fin 16)).map fun kS =>
          decide (kS = kC)) true = (16 : ℝ≥0∞)⁻¹ := by
        rw [PMF.map_decide_eq_apply_true, PMF.uniformOfFintype_apply, Fintype.card_fin]
        rfl
      simp_rw [hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ENNReal.toNNReal_inv,
        ENNReal.toNNReal_ofNat]
    rw [pakeKeyIndAdv, hreal, Game.advantage_pure_true_left, Game.failProbability_eq, hideal]
    norm_num

end Cslib.Crypto.Protocols.PAKE
