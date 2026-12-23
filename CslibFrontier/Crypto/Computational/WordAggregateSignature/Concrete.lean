/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Computability.Probabilistic.Oracle.Time
public import CslibFrontier.Crypto.Computational.CollisionResistant.Concrete
public import CslibFrontier.Crypto.Computational.WordAggregateSignature.AppendHash
public import CslibFrontier.Crypto.Computational.WordAggregateSignature.BLS
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete security bounds, finite-control transfers, and attacks for word aggregate signatures

Original concrete-security infrastructure (`#4088`, not registered textbook theorem endpoints of
[BonehShoup2023]) building on `Cslib.Crypto.WordAggregateSignatureScheme`,
`WordAggregateSignatureScheme.appendHash`
(`CslibFrontier/Crypto/Computational/WordAggregateSignature/AppendHash.lean`),
`WordAggregateSignatureScheme.naiveBLS` / `blsBase`
(`CslibFrontier/Crypto/Computational/WordAggregateSignature/BLS.lean`), and
`Cslib.Probability.ControlTime`:

1. **Finite-control strong binding for `appendHash` (`appendHashCollisionFinder`,
   `WithinSBAdversaryControl`, `appendHash_strongBinding_controlWithin`,
   `appendHash_strongBinding`):**
   reduces any strong-binding adversary against `S.appendHash` to a keyed collision finder for `H`
   with `loss = 1` and `err = 0`. Fixed reduction overheads
   `(kGlue, sGlue, cPrep, dPrep, cPost, dPost)` independent of `adversary`, `n`, and `B` lift
   `WithinSBAdversaryControl` through `appendHashSBControlProfile` to
   `WithinCollisionControl encParam`, recovering asymptotic `StrongBinding` from
   `CollisionResistantForOn` as an unregistered corollary. Unlike size-unbounded
   `Game.WithinUnboundedControlTime`, `WithinSBAdversaryControl` bounds `(tapes, states, profile)`
   simultaneously (`#5285`).
2. **Concrete `(t, q, ε)` ASIG transfer for `appendHash` (`appendHashASIGForger`,
   `WithinASIGQueries`, `WithinASIGTime`, `WithinASIGTimeAndQueries`,
   `appendHash_asig_succWithin_timeAndQueries`, `appendHash_asig`):**
   reduces any `ASIGForger` against `S.appendHash` to an `ASIGForger` against `S` with `loss = 1`,
   `err = 0`, exact query preservation (`q → q`, zero extra queries), and an explicit polynomial
   step schedule overhead `appendHashASIGSteps` in `ComputesOracleInTimeOn`, recovering
   `appendHash_asig` from `S.ASIG` as an unregistered corollary. (Per `#5285`,
   `ComputesOracleInTimeOn` tracks halting steps and queries without bounding machine control-state
   or tape dimensions.)
3. **Concrete forgery and sharpness witnesses:**
   * `0`-query `= 1` rogue-key attack bounds for `naiveBLS` and `(naiveBLS ...).appendHash`
     (`withinASIGQueries_rogueKeyForger`, `appendHashRogueKeyForger`,
     `not_succWithin_asigGame_naiveBLS`, `not_asig_appendHash_naiveBLS`): appending a
     collision-resistant hash repairs strong binding and preserves `ASIG`, but cannot repair
     `naiveBLS`.
   * Deterministic PPT order-swap strong-binding break against `naiveBLS`
     (`naiveBLSSwapSBAdversary`, `not_strongBinding_naiveBLS`) and collision-exploitation sharpness
     witness against `S.appendHash` (`appendHashCollisionSBAdversary`).
   * `1`-query collapsed-hash `= 1` forgery witnesses for `blsBase` and `naiveBLS`
     (`WordSignatureScheme.fixedPairForger`, `naiveBLSCollapsedHashForger`).

## Main definitions

* `Cslib.Crypto.WordAggregateSignatureScheme.WithinSBAdversaryControl`,
  `Cslib.Crypto.WordAggregateSignatureScheme.appendHashSBControlProfile`: finite-control
  strong-binding resource class and reduction overhead profile.
* `Cslib.Crypto.WordAggregateSignatureScheme.appendHashCollisionFinder`: keyed collision
  reduction adversary for `S.appendHash`.
* `Cslib.Crypto.WordAggregateSignatureScheme.WithinASIGQueries`,
  `Cslib.Crypto.WordAggregateSignatureScheme.ASIGTimeQueryBudget`,
  `Cslib.Crypto.WordAggregateSignatureScheme.WithinASIGTime`,
  `Cslib.Crypto.WordAggregateSignatureScheme.WithinASIGTimeAndQueries`,
  `Cslib.Crypto.WordAggregateSignatureScheme.appendHashASIGSteps`,
  `Cslib.Crypto.WordAggregateSignatureScheme.appendHashASIGBudget`,
  `Cslib.Crypto.WordAggregateSignatureScheme.appendHashASIGForger`: query/step ASIG classes,
  schedules, and `appendHash` forgery reduction.
* `Cslib.Crypto.WordAggregateSignatureScheme.appendHashRogueKeyForger`,
  `Cslib.Crypto.WordAggregateSignatureScheme.naiveBLSSwapSBAdversary`,
  `Cslib.Crypto.WordAggregateSignatureScheme.appendHashCollisionSBAdversary`,
  `Cslib.Crypto.WordAggregateSignatureScheme.naiveBLSCollapsedHashForger`: explicit attack and
  sharpness witnesses.

## Main results

* `Cslib.Crypto.WordAggregateSignatureScheme.appendHash_strongBinding_controlWithin`,
  `Cslib.Crypto.WordAggregateSignatureScheme.appendHash_strongBinding`: finite-control and
  asymptotic strong-binding security of `S.appendHash`.
* `Cslib.Crypto.WordAggregateSignatureScheme.appendHash_asig_succWithin_queries`,
  `Cslib.Crypto.WordAggregateSignatureScheme.appendHash_asig_succWithin_timeAndQueries`,
  `Cslib.Crypto.WordAggregateSignatureScheme.appendHash_asig`: query-bounded, `(t, q)`-bounded,
  and asymptotic ASIG security of `S.appendHash`.
* `WordAggregateSignatureScheme.exists_withinSBAdversaryControl_naiveBLSSwapSBAdversary`,
  `WordAggregateSignatureScheme.exists_withinSBAdversaryControl_appendHashCollisionSBAdversary`:
  non-vacuity witnesses for `WithinSBAdversaryControl`.
* `Cslib.Crypto.WordAggregateSignatureScheme.not_succWithin_asigGame_naiveBLS`,
  `Cslib.Crypto.WordAggregateSignatureScheme.not_succWithin_asigGame_appendHash_naiveBLS`,
  `Cslib.Crypto.WordAggregateSignatureScheme.not_succWithin_sbAsigGame_naiveBLS`,
  `Cslib.Crypto.WordAggregateSignatureScheme.not_succWithin_sbAsigGame_appendHash_of_collision`,
  `Cslib.Crypto.WordAggregateSignatureScheme.succProbability_eufCmaGame_blsBase_collapsed_eq_one`,
  `Cslib.Crypto.WordAggregateSignatureScheme.succProbability_asigGame_naiveBLS_collapsed_eq_one`:
  concrete `= 1` attacks and `< 1` impossibility results.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 15.5.2 (pp. 630–633) and Exercise 15.11(c) (p. 675), as background for `naiveBLS` and
  `appendHash`.
-/

public section

namespace Cslib.Crypto.WordAggregateSignatureScheme

open Probability Probability.ControlTime Turing.MultiTapeTM AggregateSignature
open scoped ENNReal NNReal

section AppendHashStrongBinding

/-! ### Finite-control strong-binding reduction for `appendHash` -/

/-- An `SBAdversary` runs within finite-control profile `B` (`B.tapes`, `B.states`, `B.profile`) on
`sbAsigInputEnc (n, param)`. -/
abbrev WithinSBAdversaryControl (n : ℕ) (B : ControlProfile) (adversary : SBAdversary) : Prop :=
  WithinControlProfile sbAsigInputEnc sbAsigOutputEnc n B adversary

/-- Lifted finite-control profile for `appendHashCollisionFinder`: first charges post-processing of
`SBAdversary`'s output via `seqTime (stepEnvelope B.profile) (gluePoly cPost dPost)`, then wraps
sampling of `S.setup n` and preparation of `(n, encProd encBits encParam (param, d))` via
`samplePrepareControlProfile`. -/
@[expose] def appendHashSBControlProfile (kGlue sGlue cPrep dPrep cPost dPost : ℕ)
    (B : ControlProfile) : ControlProfile :=
  samplePrepareControlProfile kGlue sGlue cPrep dPrep
    { tapes := B.tapes
      states := B.states
      profile := seqTime (stepEnvelope B.profile) (gluePoly cPost dPost) }

/-- Deterministic post-processing mapping `SBAdversary` output `(pks, ms, pks', ms', sigAg)` to
the two encoded `(pks, ms)` / `(pks', ms')` collision candidates hashed by `appendHash`. -/
private def appendHashSBPost
    (out : List (List Bool) × List (List Bool) × List (List Bool) × List (List Bool) × List Bool) :
    List Bool × List Bool :=
  (encProd (encList encBits) (encList encBits) (out.1, out.2.1),
   encProd (encList encBits) (encList encBits) (out.2.2.1, out.2.2.2.1))

/-- Explicit collision-finder reduction from `SBAdversary` against `S.appendHash` to
`CollisionFinderFor Param` against `H`: samples `param ← S.setup n`, runs `adversary` on
`(n, encProd encBits encParam (param, d))`, and emits the two encoded `(keyVec, msgVec)` inputs.
-/
@[expose] def appendHashCollisionFinder (S : WordAggregateSignatureScheme)
    {Param : Type} (encParam : Param ↪ List Bool) (adversary : SBAdversary) :
    CollisionFinderFor Param :=
  fun n d => do
    let param ← S.setup n
    let (pks, ms, pks', ms', _) ← adversary (n, encProd encBits encParam (param, d))
    return (encProd (encList encBits) (encList encBits) (pks, ms),
            encProd (encList encBits) (encList encBits) (pks', ms'))

private theorem appendHashCollisionFinder_eq_post (S : WordAggregateSignatureScheme)
    {Param : Type} (encParam : Param ↪ List Bool) (adversary : SBAdversary) (n : ℕ) (d : Param) :
    appendHashCollisionFinder S encParam adversary n d = do
      let param ← S.setup n
      let out ← adversary (n, encProd encBits encParam (param, d))
      return appendHashSBPost out := rfl

private theorem computableInPolyTime_appendHashSBPost :
    ComputableInPolyTime appendHashSBPost sbAsigOutputEnc (encProd encBits encBits) := by
  realize_ppt [appendHashSBPost, sbAsigOutputEnc]

/-- `appendHashCollisionFinder` preserves uniform strict PPT (`IsPPTOn`). -/
theorem isPPT_appendHashCollisionFinder (S : WordAggregateSignatureScheme) {Param : Type}
    (encParam : Param ↪ List Bool) {adversary : SBAdversary}
    (hadversary : IsPPTOn sbAsigInputEnc sbAsigOutputEnc adversary) :
    IsPPTOn (encProd encUnary encParam) (encProd encBits encBits)
      (fun p => appendHashCollisionFinder S encParam adversary p.1 p.2) := by
  have _ := S.setup_ppt
  have _ := hadversary
  realize_ppt [appendHashCollisionFinder]

private theorem isCollisionFor_appendHashSBPost_of_sbAsigWin (S : WordAggregateSignatureScheme)
    {Param : Type} {Digest : Param → Type} [∀ d, DecidableEq (Digest d)]
    {encDigest : (d : Param) → Digest d ↪ List Bool}
    {H : (d : Param) → List Bool → Digest d}
    {n : ℕ} {param : List Bool} {d : Param}
    {out : List (List Bool) × List (List Bool) × List (List Bool) × List (List Bool) × List Bool} :
    let decSig := (Decoder.bits.pair Decoder.bits).decode out.2.2.2.2
    let h₁ := (decSig.1 ==
        encDigest d (H d (encProd (encList encBits) (encList encBits) (out.1, out.2.1)))) &&
      S.aggregateVerify param out.1 out.2.1 decSig.2
    let h₂ := (decSig.1 ==
        encDigest d (H d (encProd (encList encBits) (encList encBits) (out.2.2.1, out.2.2.2.1)))) &&
      S.aggregateVerify param out.2.2.1 out.2.2.2.1 decSig.2
    sbAsigWin h₁ h₂ out.1 out.2.1 out.2.2.1 out.2.2.2.1 = true →
      isCollisionFor H (fun _ _ _ => true) n d (appendHashSBPost out).1 (appendHashSBPost out).2 =
        true := by
  intro decSig h₁ h₂ hwin
  rcases out with ⟨pks, ms, pks', ms', sigAg'⟩
  rw [sbAsigWin_eq_true_iff] at hwin
  rcases hwin with ⟨hne, _, _, hv₁, hv₂⟩
  simp only [h₁, h₂, Bool.and_eq_true, beq_iff_eq] at hv₁ hv₂
  have hcol : H d (encProd (encList encBits) (encList encBits) (pks, ms)) =
      H d (encProd (encList encBits) (encList encBits) (pks', ms')) :=
    (encDigest d).injective (hv₁.1.symm.trans hv₂.1)
  have hneEnc : encProd (encList encBits) (encList encBits) (pks, ms) ≠
      encProd (encList encBits) (encList encBits) (pks', ms') :=
    fun h => hne ((encProd (encList encBits) (encList encBits)).injective h)
  rw [isCollisionFor_eq_true_iff]
  exact ⟨rfl, rfl, hneEnc, hcol⟩

private theorem appendHash_setup (S : WordAggregateSignatureScheme)
    {Param : Type} {Digest : Param → Type}
    (encParam : Param ↪ List Bool) (decParam : Decoder encParam)
    (encDigest : (d : Param) → Digest d ↪ List Bool)
    (setupH : ℕ → ProbComp Param) (hsetupH : IsPPTOn encUnary encParam setupH)
    (H : (d : Param) → List Bool → Digest d)
    (hH : ComputableInPolyTime (fun p : Param × List Bool => encDigest p.1 (H p.1 p.2))
      (encProd encParam encBits) encBits)
    (n : ℕ) :
    (S.appendHash encParam decParam encDigest setupH hsetupH H hH).setup n = do
      let param ← S.setup n
      let d ← setupH n
      return encProd encBits encParam (param, d) := rfl

private theorem appendHash_aggregateVerify_enc (S : WordAggregateSignatureScheme)
    {Param : Type} {Digest : Param → Type}
    (encParam : Param ↪ List Bool) (decParam : Decoder encParam)
    (encDigest : (d : Param) → Digest d ↪ List Bool)
    (setupH : ℕ → ProbComp Param) (hsetupH : IsPPTOn encUnary encParam setupH)
    (H : (d : Param) → List Bool → Digest d)
    (hH : ComputableInPolyTime (fun p : Param × List Bool => encDigest p.1 (H p.1 p.2))
      (encProd encParam encBits) encBits)
    (param : List Bool) (d : Param) (pks ms : List (List Bool)) (sigAg' : List Bool) :
    (S.appendHash encParam decParam encDigest setupH hsetupH H hH).aggregateVerify
        (encProd encBits encParam (param, d)) pks ms sigAg' =
      let decSig := (Decoder.bits.pair Decoder.bits).decode sigAg'
      (decSig.1 ==
          encDigest d (H d (encProd (encList encBits) (encList encBits) (pks, ms)))) &&
        S.aggregateVerify param pks ms decSig.2 := by
  change (let (param₀, d₀) :=
      (Decoder.bits.pair decParam).decode (encProd encBits encParam (param, d))
    let (h, sigAg) := (Decoder.bits.pair Decoder.bits).decode sigAg'
    (h == encDigest d₀ (H d₀ (encProd (encList encBits) (encList encBits) (pks, ms)))) &&
      S.aggregateVerify param₀ pks ms sigAg) = _
  rw [Decoder.decode_enc]

/-- Pointwise strong-binding bound for `appendHash`: at every `n` and every `SBAdversary`,
`sbAsigGame` success probability is at most `appendHashCollisionFinder`'s collision-finding
probability against `H` (loss `1`, additive error `0`). -/
theorem succProbability_sbAsigGame_appendHash_le (S : WordAggregateSignatureScheme)
    {Param : Type} {Digest : Param → Type} [∀ d, DecidableEq (Digest d)]
    (encParam : Param ↪ List Bool) (decParam : Decoder encParam)
    (encDigest : (d : Param) → Digest d ↪ List Bool)
    (setupH : ℕ → ProbComp Param) (hsetupH : IsPPTOn encUnary encParam setupH)
    (H : (d : Param) → List Bool → Digest d)
    (hH : ComputableInPolyTime (fun p : Param × List Bool => encDigest p.1 (H p.1 p.2))
      (encProd encParam encBits) encBits)
    (adversary : SBAdversary) (n : ℕ) :
    Game.succProbability
        (ProbComp.eval ((S.appendHash encParam decParam encDigest setupH hsetupH H hH).sbAsigGame
          adversary n)) ≤
      Game.succProbability
        (collisionGameFor (fun m => ProbComp.eval (setupH m)) H (fun _ _ _ => true)
          (appendHashCollisionFinder S encParam adversary) n) := by
  apply ENNReal.toNNReal_mono (PMF.apply_ne_top _ _)
  simp only [sbAsigGame, appendHash_setup, appendHash_aggregateVerify_enc, collisionGameFor,
    Game.withSetup, collisionExperiment, appendHashCollisionFinder, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  rw [PMF.bind_comm (ProbComp.eval (S.setup n))]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun d _ =>
    Probability.PMF.bind_apply_mono_on_support _ true fun param _ =>
      Probability.PMF.bind_apply_mono_on_support _ true fun out _ => ?_
  dsimp only [PMF.pure_apply]
  split_ifs with hs hc hc
  · exact le_rfl
  · exact absurd (isCollisionFor_appendHashSBPost_of_sbAsigWin S hs.symm).symm hc
  · exact zero_le
  · exact le_rfl

/-- **Explicit finite-control reduction certificate for `appendHashCollisionFinder`:** fixed
overheads `(kGlue, sGlue, cPrep, dPrep, cPost, dPost)` independent of `adversary`, `n`, and `B`
lift every `WithinSBAdversaryControl n B` adversary to `WithinCollisionControl encParam` at profile
`appendHashSBControlProfile kGlue sGlue cPrep dPrep cPost dPost B`. -/
theorem exists_withinCollisionControl_appendHashCollisionFinder
    (S : WordAggregateSignatureScheme) {Param : Type} (encParam : Param ↪ List Bool) :
    ∃ kGlue sGlue cPrep dPrep cPost dPost : ℕ,
      1 ≤ cPrep ∧ 1 ≤ dPrep ∧ 1 ≤ cPost ∧ 1 ≤ dPost ∧
      ∀ (n : ℕ) (B : ControlProfile) (adversary : SBAdversary),
        WithinSBAdversaryControl n B adversary →
        WithinCollisionControl encParam n
          (appendHashSBControlProfile kGlue sGlue cPrep dPrep cPost dPost B)
          (appendHashCollisionFinder S encParam adversary) := by
  obtain ⟨tPost, sPost, cPost, dPost, hcPost, hdPost, hpost⟩ :=
    exists_pure_controlTime computableInPolyTime_appendHashSBPost
  have hsamp : IsPPTOn (encProd encUnary encParam) encBits
      fun p : ℕ × Param => S.setup p.1 :=
    S.setup_ppt.preprocess (ComputableInPolyTime.fst encUnary encParam)
  let prep : (ℕ × Param) × List Bool → ℕ × List Bool :=
    fun z => (z.1.1, encProd encBits encParam (z.2, z.1.2))
  have hprep : ComputableInPolyTime prep (encProd (encProd encUnary encParam) encBits)
      sbAsigInputEnc := by
    realize_ppt [prep, sbAsigInputEnc]
  obtain ⟨kPrep, sPrep, cPrep, dPrep, hcPrep, hdPrep, hsp⟩ :=
    exists_withinControlProfile_samplePrepare hsamp hprep
  refine ⟨kPrep + tPost + 2, sPrep + sPost + compOverheadStates, cPrep, dPrep, cPost, dPost,
    hcPrep, hdPrep, hcPost, hdPost, fun n B adversary hA => ?_⟩
  have hA_env : ComputesInControlTimeOn sbAsigInputEnc sbAsigOutputEnc B.tapes B.states
      (fun x => stepEnvelope B.profile (sbAsigInputEnc x).length) adversary :=
    hA.mono le_rfl le_rfl fun _ => le_stepEnvelope B.profile le_rfl
  have hcomb : WithinControlProfile sbAsigInputEnc (encProd encBits encBits) n
      { tapes := tPost + B.tapes + 2
        states := B.states + sPost + compOverheadStates
        profile := seqTime (stepEnvelope B.profile) (gluePoly cPost dPost) }
      (fun x => adversary x >>= fun out => pure (appendHashSBPost out)) :=
    hA_env.bind_seqTime (gluePoly_mono_right cPost dPost) hpost
  have hsp' := hsp n _ _ hcomb
  refine (hsp'.mono ?_ ?_ fun _ => le_rfl).congr fun p => ?_
  · dsimp only [appendHashSBControlProfile, samplePrepareControlProfile]; omega
  · dsimp only [appendHashSBControlProfile, samplePrepareControlProfile]; omega
  · rw [appendHashCollisionFinder_eq_post]

/-- **Concrete finite-control strong-binding transfer for `appendHash`:** any finite-control
collision-resistance bound `(WithinCollisionControl encParam, ε_CR)` on `H` yields fixed
overheads `(kGlue, sGlue, cPrep, dPrep, cPost, dPost)` and a concrete `Game.SuccWithin` bound for
`(S.appendHash ...).sbAsigGame` under `WithinSBAdversaryControl` (`loss = 1`, `err = 0`). -/
theorem appendHash_strongBinding_controlWithin (S : WordAggregateSignatureScheme)
    {Param : Type} {Digest : Param → Type} [∀ d, DecidableEq (Digest d)]
    (encParam : Param ↪ List Bool) (decParam : Decoder encParam)
    (encDigest : (d : Param) → Digest d ↪ List Bool)
    (setupH : ℕ → ProbComp Param) (hsetupH : IsPPTOn encUnary encParam setupH)
    (H : (d : Param) → List Bool → Digest d)
    (hH : ComputableInPolyTime (fun p : Param × List Bool => encDigest p.1 (H p.1 p.2))
      (encProd encParam encBits) encBits)
    {ε_CR : ℕ → ControlProfile → ℝ≥0}
    (hCR : Game.SuccWithin
      (collisionGameFor (fun m => ProbComp.eval (setupH m)) H (fun _ _ _ => true))
      (WithinCollisionControl encParam) ε_CR) :
    ∃ kGlue sGlue cPrep dPrep cPost dPost : ℕ,
      1 ≤ cPrep ∧ 1 ≤ dPrep ∧ 1 ≤ cPost ∧ 1 ≤ dPost ∧
      Game.SuccWithin
        (fun A n =>
          ProbComp.eval ((S.appendHash encParam decParam encDigest setupH hsetupH H hH).sbAsigGame
            A n))
        WithinSBAdversaryControl
        (fun n B => ε_CR n (appendHashSBControlProfile kGlue sGlue cPrep dPrep cPost dPost B)) := by
  obtain ⟨kGlue, sGlue, cPrep, dPrep, cPost, dPost, hcP, hdP, hcQ, hdQ, hctrl⟩ :=
    exists_withinCollisionControl_appendHashCollisionFinder S encParam
  refine ⟨kGlue, sGlue, cPrep, dPrep, cPost, dPost, hcP, hdP, hcQ, hdQ, ?_⟩
  simpa only [one_mul, add_zero] using
    Game.SuccWithin.of_reduction hCR (appendHashCollisionFinder S encParam)
      (fun _ B => appendHashSBControlProfile kGlue sGlue cPrep dPrep cPost dPost B)
      (fun _ _ => 1) (fun _ _ => 0)
      (fun n B adversary hA => hctrl n B adversary hA)
      fun n _ adversary _ => by
        simpa only [one_mul, add_zero] using
          succProbability_sbAsigGame_appendHash_le S encParam decParam encDigest setupH hsetupH
            H hH adversary n

/-- **Asymptotic strong binding of `appendHash` (`[BonehShoup2023]` Exercise 15.11(c), p. 675):**
direct asymptotic corollary recovering `(S.appendHash ...).StrongBinding` from collision resistance
of `H`. -/
theorem appendHash_strongBinding (S : WordAggregateSignatureScheme)
    {Param : Type} {Digest : Param → Type} [∀ d, DecidableEq (Digest d)]
    (encParam : Param ↪ List Bool) (decParam : Decoder encParam)
    (encDigest : (d : Param) → Digest d ↪ List Bool)
    (setupH : ℕ → ProbComp Param) (hsetupH : IsPPTOn encUnary encParam setupH)
    (H : (d : Param) → List Bool → Digest d)
    (hH : ComputableInPolyTime (fun p : Param × List Bool => encDigest p.1 (H p.1 p.2))
      (encProd encParam encBits) encBits)
    (hCR : CollisionResistantForOn encParam (fun n => ProbComp.eval (setupH n)) H
      (fun _ _ _ => true)) :
    (S.appendHash encParam decParam encDigest setupH hsetupH H hH).StrongBinding := by
  intro adversary hadversary
  have hred := isPPT_appendHashCollisionFinder S encParam hadversary
  exact negligible_of_le (hCR.negligible _ hred) fun n => by
    simpa only [Game.advantage_pure_false] using
      succProbability_sbAsigGame_appendHash_le S encParam decParam encDigest setupH hsetupH H hH
        adversary n

end AppendHashStrongBinding

section AppendHashASIG

/-! ### Concrete `(t, q, ε)` ASIG transfer for `appendHash` -/

/-- Explicit `ASIG` reduction for `S.appendHash`: given `((n, param), pk)`, samples `d ← setupH n`,
forwards signing oracle queries verbatim to `S`'s oracle while running `adversary` on
`((n, encProd encBits encParam (param, d)), pk)`, and strips the appended hash word via
`(Decoder.bits.pair Decoder.bits).decode`. -/
@[expose] def appendHashASIGForger {Param : Type} (encParam : Param ↪ List Bool)
    (setupH : ℕ → ProbComp Param) (adversary : ASIGForger) : ASIGForger :=
  fun ⟨⟨n, param⟩, pk⟩ => do
    let d ← ProbOracleComp.sample (setupH n)
    let (pks, ms, sigAg') ← adversary ((n, encProd encBits encParam (param, d)), pk)
    let (_, sigAg) := (Decoder.bits.pair Decoder.bits).decode sigAg'
    return (pks, ms, sigAg)

/-- Deterministic post-processing stripping the hash prefix from `ASIGForger` output. -/
private def appendHashASIGPost
    (out : List (List Bool) × List (List Bool) × List Bool) :
    List (List Bool) × List (List Bool) × List Bool :=
  (out.1, out.2.1, ((Decoder.bits.pair Decoder.bits).decode out.2.2).2)

private theorem appendHashASIGForger_eq_map {Param : Type} (encParam : Param ↪ List Bool)
    (setupH : ℕ → ProbComp Param) (adversary : ASIGForger) (x : (ℕ × List Bool) × List Bool) :
    appendHashASIGForger encParam setupH adversary x =
      (ProbOracleComp.sample (setupH x.1.1)).bind fun d =>
        appendHashASIGPost <$> adversary ((x.1.1, encProd encBits encParam (x.1.2, d)), x.2) := by
  rcases x with ⟨⟨n, param⟩, pk⟩
  simp only [appendHashASIGForger, appendHashASIGPost, map_eq_pure_bind]
  rfl

/-- `appendHashASIGForger` preserves uniform strict oracle-PPT (`IsOraclePPTOn`). -/
theorem isOraclePPT_appendHashASIGForger {Param : Type} (encParam : Param ↪ List Bool)
    {setupH : ℕ → ProbComp Param} (hsetupH : IsPPTOn encUnary encParam setupH)
    {adversary : ASIGForger} (hadversary : IsOraclePPTOn asigInputEnc asigOutputEnc adversary) :
    IsOraclePPTOn asigInputEnc asigOutputEnc
      (appendHashASIGForger encParam setupH adversary) := by
  have _ := hsetupH
  have _ := hadversary
  realize_ppt [appendHashASIGForger, asigInputEnc, asigOutputEnc]

/-- Query-only concrete ASIG predicate at parameter `n`: `adversary ((n, param), pk)` issues at
most `q` signing queries for every `(param, pk)`. -/
@[expose] def WithinASIGQueries (n q : ℕ) (adversary : ASIGForger) : Prop :=
  ∀ param pk : List Bool, (adversary ((n, param), pk)).IsQueryBounded q

/-- `appendHashASIGForger` preserves `WithinASIGQueries n q` with **zero** extra signing queries
(`q → q`). -/
theorem withinASIGQueries_appendHashASIGForger {Param : Type} (encParam : Param ↪ List Bool)
    (setupH : ℕ → ProbComp Param) (adversary : ASIGForger) {n q : ℕ}
    (hq : WithinASIGQueries n q adversary) :
    WithinASIGQueries n q (appendHashASIGForger encParam setupH adversary) := by
  intro param pk
  rw [appendHashASIGForger]
  refine (ProbOracleComp.IsQueryBounded.sample (setupH n)).bind_zero_left fun d => ?_
  simpa only [bind_assoc] using (hq (encProd encBits encParam (param, d)) pk).bind_pure

/-- Pointwise ASIG bound for `appendHash`: at every `n` and every `ASIGForger`, `asigGame`
success probability against `S.appendHash` is at most `S.asigGame` against `appendHashASIGForger`
(loss `1`, additive error `0`). -/
theorem succProbability_asigGame_appendHash_le (S : WordAggregateSignatureScheme)
    {Param : Type} {Digest : Param → Type}
    (encParam : Param ↪ List Bool) (decParam : Decoder encParam)
    (encDigest : (d : Param) → Digest d ↪ List Bool)
    (setupH : ℕ → ProbComp Param) (hsetupH : IsPPTOn encUnary encParam setupH)
    (H : (d : Param) → List Bool → Digest d)
    (hH : ComputableInPolyTime (fun p : Param × List Bool => encDigest p.1 (H p.1 p.2))
      (encProd encParam encBits) encBits)
    (adversary : ASIGForger) (n : ℕ) :
    Game.succProbability
        (ProbComp.eval ((S.appendHash encParam decParam encDigest setupH hsetupH H hH).asigGame
          adversary n)) ≤
      Game.succProbability
        (ProbComp.eval (S.asigGame (appendHashASIGForger encParam setupH adversary) n)) := by
  apply ENNReal.toNNReal_mono (PMF.apply_ne_top _ _)
  simp only [asigGame, appendHash, appendHashASIGForger,
    ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, ProbOracleComp.runState_pure,
    StateT.run_bind, StateT.run_lift, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind, Decoder.decode_enc]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun param _ => ?_
  rw [PMF.bind_comm (ProbComp.eval (setupH n))]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun ⟨pk, sk⟩ _ =>
    Probability.PMF.bind_apply_mono_on_support _ true fun d _ =>
      Probability.PMF.bind_apply_mono_on_support _ true
        fun ⟨⟨pks, ms, sigAg'⟩, queried⟩ _ => ?_
  dsimp only [PMF.pure_apply]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · have h1' := h1.symm
    simp only [Bool.and_eq_true] at h1'
    exact absurd (Bool.and_eq_true _ _ |>.mpr ⟨h1'.1.2, h1'.2⟩).symm h2
  · exact zero_le
  · exact le_rfl

/-- Polymorphic concrete `Game.SuccWithin` transfer for `(S.appendHash ...).asigGame` over any
target/source predicates `{TargetWithin}` and `{SourceWithin}` with admissibility map
`hwithin`. -/
private theorem succWithin_asigGame_appendHash_of_within (S : WordAggregateSignatureScheme)
    {TargetResource SourceResource : Type*}
    {Param : Type} {Digest : Param → Type}
    (encParam : Param ↪ List Bool) (decParam : Decoder encParam)
    (encDigest : (d : Param) → Digest d ↪ List Bool)
    (setupH : ℕ → ProbComp Param) (hsetupH : IsPPTOn encUnary encParam setupH)
    (H : (d : Param) → List Bool → Digest d)
    (hH : ComputableInPolyTime (fun p : Param × List Bool => encDigest p.1 (H p.1 p.2))
      (encProd encParam encBits) encBits)
    {TargetWithin : ℕ → TargetResource → ASIGForger → Prop}
    {SourceWithin : ℕ → SourceResource → ASIGForger → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hS : Game.SuccWithin (fun A n => ProbComp.eval (S.asigGame A n)) SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hwithin : ∀ n r adversary, TargetWithin n r adversary →
      SourceWithin n (mapRes n r) (appendHashASIGForger encParam setupH adversary)) :
    Game.SuccWithin
      (fun A n =>
        ProbComp.eval ((S.appendHash encParam decParam encDigest setupH hsetupH H hH).asigGame
          A n))
      TargetWithin (fun n r => ε n (mapRes n r)) := by
  simpa only [one_mul, add_zero] using
    Game.SuccWithin.of_reduction hS (appendHashASIGForger encParam setupH) mapRes
      (fun _ _ => 1) (fun _ _ => 0) hwithin fun n _ adversary _ => by
        simpa only [one_mul, add_zero] using
          succProbability_asigGame_appendHash_le S encParam decParam encDigest setupH hsetupH H hH
            adversary n

/-- Exact query-bounded `Game.SuccWithin` transfer for `(S.appendHash ...).asigGame` (`q → q`,
zero extra queries). -/
theorem appendHash_asig_succWithin_queries (S : WordAggregateSignatureScheme)
    {Param : Type} {Digest : Param → Type}
    (encParam : Param ↪ List Bool) (decParam : Decoder encParam)
    (encDigest : (d : Param) → Digest d ↪ List Bool)
    (setupH : ℕ → ProbComp Param) (hsetupH : IsPPTOn encUnary encParam setupH)
    (H : (d : Param) → List Bool → Digest d)
    (hH : ComputableInPolyTime (fun p : Param × List Bool => encDigest p.1 (H p.1 p.2))
      (encProd encParam encBits) encBits)
    {ε : ℕ → ℕ → ℝ≥0}
    (hS : Game.SuccWithin (fun A n => ProbComp.eval (S.asigGame A n)) WithinASIGQueries ε) :
    Game.SuccWithin
      (fun A n =>
        ProbComp.eval ((S.appendHash encParam decParam encDigest setupH hsetupH H hH).asigGame
          A n))
      WithinASIGQueries ε :=
  succWithin_asigGame_appendHash_of_within S encParam decParam encDigest setupH hsetupH H hH hS
    (fun _ q => q) fun _ _ adversary hq =>
      withinASIGQueries_appendHashASIGForger encParam setupH adversary hq

/-- Joint `(steps, queries)` resource budget for an `ASIGForger`: a halting step profile indexed
by `m = (asigInputEnc x).length` and a scalar signing-query cap `queries` at parameter `n`. -/
structure ASIGTimeQueryBudget where
  /-- Halting step profile indexed by `(asigInputEnc x).length`. -/
  steps : ℕ → ℕ
  /-- Scalar signing-query limit at parameter `n`. -/
  queries : ℕ

/-- Halting oracle-machine realization for an `ASIGForger` within step profile `T`.

Note on `#5285`: `ComputesOracleInTimeOn` bounds halting steps (and hence total oracle queries by
`T m`) without bounding machine tape count, control-state cardinality, or encoded description size.
-/
@[expose] def WithinASIGTime (_n : ℕ) (T : ℕ → ℕ) (adversary : ASIGForger) : Prop :=
  ComputesOracleInTimeOn asigInputEnc asigOutputEnc
    (fun x => T (asigInputEnc x).length) adversary

/-- Concrete `(t, q)` admissibility for `ASIGForger`: realized by a halting oracle machine within
`B.steps |(asigInputEnc x)|` steps and issuing at most `B.queries` signing queries at parameter `n`.

Note on `#5285`: `ComputesOracleInTimeOn` bounds halting steps and queries without bounding
machine tape count, control-state cardinality, or encoded description size. -/
@[expose] def WithinASIGTimeAndQueries (n : ℕ) (B : ASIGTimeQueryBudget)
    (adversary : ASIGForger) : Prop :=
  WithinASIGTime n B.steps adversary ∧ WithinASIGQueries n B.queries adversary

/-- Transformed halting step schedule for `appendHashASIGForger` with polynomial glue constants
`(c₁, d₁, c₂, d₂, c₃, d₃)` covering `setupH` sampling, input wrapping, `adversary`, and hash
stripping. -/
@[expose] def appendHashASIGSteps (c₁ d₁ c₂ d₂ c₃ d₃ : ℕ) (T : ℕ → ℕ) (m : ℕ) : ℕ :=
  let t1 := gluePoly c₁ d₁ m
  let t2 := gluePoly c₂ d₂ t1
  let tPrep := 2 * t2 + stepEnvelope T t2 + 4
  let tInner := 2 * t1 + tPrep + 4
  2 * tInner + gluePoly c₃ d₃ tInner + 4

/-- Lifted `(steps, queries)` budget for `appendHashASIGForger`, preserving `B.queries`
unchanged (`q → q`). -/
@[expose] def appendHashASIGBudget (c₁ d₁ c₂ d₂ c₃ d₃ : ℕ) (B : ASIGTimeQueryBudget) :
    ASIGTimeQueryBudget where
  steps := appendHashASIGSteps c₁ d₁ c₂ d₂ c₃ d₃ B.steps
  queries := B.queries

/-- **Explicit halting step-profile transfer for `appendHashASIGForger`:** fixed polynomial
constants `(c₁, d₁, c₂, d₂, c₃, d₃)` independent of `adversary`, `n`, and `T` lift every
`WithinASIGTime n T` adversary to `WithinASIGTime n (appendHashASIGSteps ...)`. -/
theorem exists_withinASIGTime_appendHashASIGForger
    {Param : Type} (encParam : Param ↪ List Bool)
    {setupH : ℕ → ProbComp Param} (hsetupH : IsPPTOn encUnary encParam setupH) :
    ∃ c₁ d₁ c₂ d₂ c₃ d₃ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧ 1 ≤ c₃ ∧ 1 ≤ d₃ ∧
      ∀ (n : ℕ) (T : ℕ → ℕ) (adversary : ASIGForger),
        WithinASIGTime n T adversary →
        WithinASIGTime n (appendHashASIGSteps c₁ d₁ c₂ d₂ c₃ d₃ T)
          (appendHashASIGForger encParam setupH adversary) := by
  let samp : (ℕ × List Bool) × List Bool → ProbComp (((ℕ × List Bool) × List Bool) × Param) :=
    fun x => (fun d => (x, d)) <$> setupH x.1.1
  have hsampPPT : IsPPTOn asigInputEnc (encProd asigInputEnc encParam) samp := by
    have _ := hsetupH
    realize_ppt [samp, asigInputEnc]
  obtain ⟨_, _, c₁, d₁, hc₁, hd₁, hsampCtrl⟩ := exists_computesInControlTimeOn_of_isPPTOn hsampPPT
  have hsampTime := hsampCtrl.computesInTimeOn
  let prep : ((ℕ × List Bool) × List Bool) × Param → (ℕ × List Bool) × List Bool :=
    fun z => ((z.1.1.1, encProd encBits encParam (z.1.1.2, z.2)), z.1.2)
  have hprepPoly : ComputableInPolyTime prep (encProd asigInputEnc encParam) asigInputEnc := by
    realize_ppt [prep, asigInputEnc]
  obtain ⟨_, _, c₂, d₂, hc₂, hd₂, hprepCtrl⟩ := exists_pure_controlTime hprepPoly
  have hprepTime := hprepCtrl.computesInTimeOn
  have hpostPoly : ComputableInPolyTime appendHashASIGPost asigOutputEnc asigOutputEnc := by
    realize_ppt [appendHashASIGPost, asigOutputEnc]
  obtain ⟨_, _, c₃, d₃, hc₃, hd₃, hpostCtrl⟩ := exists_pure_controlTime hpostPoly
  have hpostTime := hpostCtrl.computesInTimeOn
  refine ⟨c₁, d₁, c₂, d₂, c₃, d₃, hc₁, hd₁, hc₂, hd₂, hc₃, hd₃, fun n T adversary hA => ?_⟩
  have hA_env : ComputesOracleInTimeOn asigInputEnc asigOutputEnc
      (fun y => stepEnvelope T (asigInputEnc y).length) adversary :=
    hA.mono fun _ => le_stepEnvelope T le_rfl
  have hLenPrep : ∀ z, (asigInputEnc (prep z)).length ≤
      gluePoly c₂ d₂ (encProd asigInputEnc encParam z).length := fun z =>
    hprepTime.length_le z (by rw [ProbComp.eval_pure, PMF.mem_support_pure_iff])
  have hPrepAdv : ComputesOracleInTimeOn (encProd asigInputEnc encParam) asigOutputEnc
      (fun z => 2 * gluePoly c₂ d₂ (encProd asigInputEnc encParam z).length +
        stepEnvelope T (gluePoly c₂ d₂ (encProd asigInputEnc encParam z).length) + 4)
      (fun z => adversary (prep z)) := by
    have hbind := ComputesOracleInTimeOn.bind_sample_left
      (t₂' := fun z => stepEnvelope T (gluePoly c₂ d₂ (encProd asigInputEnc encParam z).length))
      hprepTime hA_env fun z y hy => by
        rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hy
        rw [hy]
        exact stepEnvelope_mono T (hLenPrep z)
    exact hbind.congr fun z _ _ _ => by simp only [ProbOracleComp.sample_pure, pure_bind]
  have hBind := ComputesOracleInTimeOn.bind_sample_left
    (t₂' := fun x =>
      2 * gluePoly c₂ d₂ (gluePoly c₁ d₁ (asigInputEnc x).length) +
        stepEnvelope T (gluePoly c₂ d₂ (gluePoly c₁ d₁ (asigInputEnc x).length)) + 4)
    hsampTime hPrepAdv fun x z hz => by
      have hzLen := hsampTime.length_le x hz
      have hg2 := gluePoly_mono_right c₂ d₂ hzLen
      have hstep := stepEnvelope_mono T hg2
      exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 2 hg2) hstep) 4
  have hMap := hBind.bind_sample_right hpostTime fun x _ oracle s s' y hy =>
    gluePoly_mono_right c₃ d₃ (hBind.length_le x oracle s s' hy)
  exact hMap.congr fun x _ oracle s =>
    congrArg (fun p => ProbOracleComp.runWith oracle p s) (by
      rw [appendHashASIGForger_eq_map]
      simp only [samp, prep, map_eq_pure_bind, ProbOracleComp.sample_bind,
        ProbOracleComp.sample_pure, bind_assoc, pure_bind]
      rfl)

/-- **Concrete `(t, q, ε)` ASIG transfer for `appendHash`:** fixed polynomial glue constants
`(c₁, d₁, c₂, d₂, c₃, d₃)` lift any `WithinASIGTimeAndQueries` bound on `S` to
`S.appendHash ...`, keeping the query limit `q` unchanged (`q → q`) and transforming steps via
`appendHashASIGSteps`.

Note on `#5285`: `WithinASIGTimeAndQueries` uses `ComputesOracleInTimeOn`, which bounds halting
steps and signing queries without bounding oracle-machine tape count, control-state cardinality,
or encoded description size. -/
theorem appendHash_asig_succWithin_timeAndQueries (S : WordAggregateSignatureScheme)
    {Param : Type} {Digest : Param → Type}
    (encParam : Param ↪ List Bool) (decParam : Decoder encParam)
    (encDigest : (d : Param) → Digest d ↪ List Bool)
    (setupH : ℕ → ProbComp Param) (hsetupH : IsPPTOn encUnary encParam setupH)
    (H : (d : Param) → List Bool → Digest d)
    (hH : ComputableInPolyTime (fun p : Param × List Bool => encDigest p.1 (H p.1 p.2))
      (encProd encParam encBits) encBits)
    {ε : ℕ → ASIGTimeQueryBudget → ℝ≥0}
    (hS : Game.SuccWithin (fun A n => ProbComp.eval (S.asigGame A n))
      WithinASIGTimeAndQueries ε) :
    ∃ c₁ d₁ c₂ d₂ c₃ d₃ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧ 1 ≤ c₃ ∧ 1 ≤ d₃ ∧
      Game.SuccWithin
        (fun A n =>
          ProbComp.eval ((S.appendHash encParam decParam encDigest setupH hsetupH H hH).asigGame
            A n))
        WithinASIGTimeAndQueries
        (fun n B => ε n (appendHashASIGBudget c₁ d₁ c₂ d₂ c₃ d₃ B)) := by
  obtain ⟨c₁, d₁, c₂, d₂, c₃, d₃, hc₁, hd₁, hc₂, hd₂, hc₃, hd₃, htime⟩ :=
    exists_withinASIGTime_appendHashASIGForger encParam hsetupH
  refine ⟨c₁, d₁, c₂, d₂, c₃, d₃, hc₁, hd₁, hc₂, hd₂, hc₃, hd₃, ?_⟩
  exact succWithin_asigGame_appendHash_of_within S encParam decParam encDigest setupH hsetupH H hH
    hS (fun _ B => appendHashASIGBudget c₁ d₁ c₂ d₂ c₃ d₃ B)
    fun n B adversary hA =>
      ⟨htime n B.steps adversary hA.1,
       withinASIGQueries_appendHashASIGForger encParam setupH adversary hA.2⟩

/-- **Asymptotic ASIG security of `appendHash` (`[BonehShoup2023]` Exercise 15.11(c), p. 675):**
direct asymptotic corollary recovering `(S.appendHash ...).ASIG` from `S.ASIG`. -/
theorem appendHash_asig (S : WordAggregateSignatureScheme)
    {Param : Type} {Digest : Param → Type}
    (encParam : Param ↪ List Bool) (decParam : Decoder encParam)
    (encDigest : (d : Param) → Digest d ↪ List Bool)
    (setupH : ℕ → ProbComp Param) (hsetupH : IsPPTOn encUnary encParam setupH)
    (H : (d : Param) → List Bool → Digest d)
    (hH : ComputableInPolyTime (fun p : Param × List Bool => encDigest p.1 (H p.1 p.2))
      (encProd encParam encBits) encBits)
    (hS : S.ASIG) :
    (S.appendHash encParam decParam encDigest setupH hsetupH H hH).ASIG := by
  intro adversary hadversary
  have hred := isOraclePPT_appendHashASIGForger encParam hsetupH hadversary
  exact negligible_of_le (hS.negligible_succProbability _ hred) fun n => by
    simpa only [Game.advantage_pure_false] using
      succProbability_asigGame_appendHash_le S encParam decParam encDigest setupH hsetupH H hH
        adversary n

end AppendHashASIG

section RegimesAndWitnesses

/-! ### Concrete forgery and sharpness witnesses -/

/-! #### Zero-query rogue-key attacks on `naiveBLS` and `(naiveBLS ...).appendHash` -/

/-- `rogueKeyForger` issues **zero** signing queries (`WithinASIGQueries n 0`). -/
theorem withinASIGQueries_rogueKeyForger (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d') (skAdv : ℕ) (msg : List Bool) (n : ℕ) :
    WithinASIGQueries n 0 (rogueKeyForger P d H skAdv msg) := fun _ _ => by
  dsimp only [rogueKeyForger]
  exact OracleComp.IsCostBounded.pure _ 0

/-- `rogueKeyForger` satisfies `WithinASIGTimeAndQueries n ⟨T, 0⟩` for some polynomial halting
schedule `T` and `0` queries. -/
theorem exists_withinASIGTimeAndQueries_rogueKeyForger (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    {H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d'}
    (hH : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool => P.G₀.encode p.fst (H p.fst p.snd))
      (encProd P.G₀.encDesc encBits) encBits)
    (skAdv : ℕ) (msg : List Bool) :
    ∃ T : ℕ → ℕ, PolynomiallyBounded T ∧
      ∀ n, WithinASIGTimeAndQueries n ⟨T, 0⟩ (rogueKeyForger P d H skAdv msg) := by
  obtain ⟨t, ht, hcomp⟩ := isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp
    (isOraclePPT_rogueKeyForger P hd hH skAdv msg)
  obtain ⟨c, d', hle⟩ := ht.exists_le
  exact ⟨gluePoly c d', polynomiallyBounded_gluePoly c d', fun n =>
    ⟨hcomp.mono hle, withinASIGQueries_rogueKeyForger P d H skAdv msg n⟩⟩

/-- Concrete impossibility for `naiveBLS`: no `Game.SuccWithin` bound `ε n r < 1` holds for any
resource predicate `(Within, r)` admitting `rogueKeyForger P d H skAdv msg` (in particular,
`0`-query and polynomial-time `WithinASIGTimeAndQueries` classes). -/
theorem not_succWithin_asigGame_naiveBLS {Resource : Type*}
    (P : BiDecodablePairingGroupFamily) {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    {H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d'}
    (hH : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => P.G₀.encode p.fst (H p.fst p.snd))
      (encProd P.G₀.encDesc encBits) encBits)
    (skAdv : ℕ) (msg : List Bool)
    {Within : ℕ → Resource → ASIGForger → Prop} {ε : ℕ → Resource → ℝ≥0}
    (n : ℕ) (r : Resource)
    (hadmit : Within n r (rogueKeyForger P.toPairingGroupFamily d H skAdv msg))
    (hε : ε n r < 1) :
    ¬ Game.SuccWithin (fun A m => ProbComp.eval ((naiveBLS P d hd H hH).asigGame A m)) Within ε :=
  Game.SuccWithin.not_of_lt n r (rogueKeyForger P.toPairingGroupFamily d H skAdv msg) hadmit
    (by simpa [succProbability_asigGame_rogueKeyForger] using hε)

/-- `0`-query rogue-key wrapper against `(naiveBLS ...).appendHash`: decodes `d` from
`param' = encProd encBits encParam (param, d)` and attaches the valid hash tag
`H_cr d (enc (pks, ms))` to the `0`-query output of `rogueKeyForger`. -/
@[expose] def appendHashRogueKeyForger (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d') (skAdv : ℕ) (msg : List Bool)
    {Param : Type} {Digest : Param → Type}
    (encParam : Param ↪ List Bool) (decParam : Decoder encParam)
    (encDigest : (d' : Param) → Digest d' ↪ List Bool)
    (H_cr : (d' : Param) → List Bool → Digest d') : ASIGForger :=
  fun ⟨⟨n, param'⟩, pk⟩ => do
    let (param, d_cr) := (Decoder.bits.pair decParam).decode param'
    let (pks, ms, sigAg) ← rogueKeyForger P d H skAdv msg ((n, param), pk)
    let h := encDigest d_cr (H_cr d_cr (encProd (encList encBits) (encList encBits) (pks, ms)))
    return (pks, ms, encProd encBits encBits (h, sigAg))

/-- `appendHashRogueKeyForger` makes **zero** signing queries (`WithinASIGQueries n 0`). -/
theorem withinASIGQueries_appendHashRogueKeyForger (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d') (skAdv : ℕ) (msg : List Bool)
    {Param : Type} {Digest : Param → Type}
    (encParam : Param ↪ List Bool) (decParam : Decoder encParam)
    (encDigest : (d' : Param) → Digest d' ↪ List Bool)
    (H_cr : (d' : Param) → List Bool → Digest d') (n : ℕ) :
    WithinASIGQueries n 0
      (appendHashRogueKeyForger P d H skAdv msg encParam decParam encDigest H_cr) := fun _ _ => by
  dsimp only [appendHashRogueKeyForger, rogueKeyForger]
  simp only [pure_bind]
  exact OracleComp.IsCostBounded.pure _ 0

/-- `appendHashRogueKeyForger` is uniform strict oracle-PPT (`IsOraclePPTOn`). -/
theorem isOraclePPT_appendHashRogueKeyForger (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    {H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d'}
    (hH : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => P.G₀.encode p.fst (H p.fst p.snd))
      (encProd P.G₀.encDesc encBits) encBits)
    (skAdv : ℕ) (msg : List Bool)
    {Param : Type} {Digest : Param → Type}
    (encParam : Param ↪ List Bool) (decParam : Decoder encParam)
    (encDigest : (d' : Param) → Digest d' ↪ List Bool)
    (H_cr : (d' : Param) → List Bool → Digest d')
    (hH_cr : ComputableInPolyTime (fun p : Param × List Bool => encDigest p.1 (H_cr p.1 p.2))
      (encProd encParam encBits) encBits) :
    IsOraclePPTOn asigInputEnc asigOutputEnc
      (appendHashRogueKeyForger P d H skAdv msg encParam decParam encDigest H_cr) := by
  have _ := isOraclePPT_rogueKeyForger P hd hH skAdv msg
  have _ := decParam.computableInPolyTime
  have _ := hH_cr
  realize_ppt [appendHashRogueKeyForger, asigInputEnc, asigOutputEnc]

/-- `appendHashRogueKeyForger` breaks `((naiveBLS ...).appendHash ...).asigGame` with exact
probability `1` at every `n` using zero signing queries. -/
theorem succProbability_asigGame_appendHash_naiveBLS_rogueKey_eq_one
    (P : BiDecodablePairingGroupFamily) {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    {H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d'}
    (hH : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => P.G₀.encode p.fst (H p.fst p.snd))
      (encProd P.G₀.encDesc encBits) encBits)
    (skAdv : ℕ) (msg : List Bool)
    {Param : Type} {Digest : Param → Type}
    (encParam : Param ↪ List Bool) (decParam : Decoder encParam)
    (encDigest : (d' : Param) → Digest d' ↪ List Bool)
    (setupH : ℕ → ProbComp Param) (hsetupH : IsPPTOn encUnary encParam setupH)
    (H_cr : (d' : Param) → List Bool → Digest d')
    (hH_cr : ComputableInPolyTime (fun p : Param × List Bool => encDigest p.1 (H_cr p.1 p.2))
      (encProd encParam encBits) encBits) (n : ℕ) :
    Game.succProbability (ProbComp.eval
      (((naiveBLS P d hd H hH).appendHash encParam decParam encDigest setupH hsetupH H_cr
        hH_cr).asigGame
        (appendHashRogueKeyForger P.toPairingGroupFamily d H skAdv msg
          encParam decParam encDigest H_cr) n)) = 1 := by
  have hnaive := succProbability_asigGame_rogueKeyForger P hd hH skAdv msg n
  rw [Game.succProbability_eq_one_iff] at hnaive ⊢
  have hfalse : false ∉ (ProbComp.eval ((naiveBLS P d hd H hH).asigGame
      (rogueKeyForger P.toPairingGroupFamily d H skAdv msg) n)).support := by
    rw [hnaive, PMF.mem_support_pure_iff]
    decide
  let rkf := rogueKeyForger P.toPairingGroupFamily d H skAdv msg
  let param0 := encProd encUnary P.G₀.encDesc (n, d n)
  have hcond : ∀ keys ∈ (ProbComp.eval ((blsBase P d hd H hH).keyGen n)).support,
      let pk := keys.1
      let out := rkf ((n, param0), pk)
      (ProbComp.eval ((ProbOracleComp.runState out
          ((blsBase P d hd H hH).signingOracle keys.2)).run [])).bind
        (fun ((pks, ms, sigAg), queried) => PMF.pure
          ((naiveBLS P d hd H hH).aggregateVerify param0 pks ms sigAg &&
            asigFresh pk pks ms queried)) = PMF.pure true := by
    intro keys hkeys
    simp only [rkf, rogueKeyForger, ProbOracleComp.runState_pure, StateT.run_pure,
      ProbComp.eval_pure, PMF.pure_bind]
    by_contra hne
    apply hfalse
    simp only [asigGame, naiveBLS_setup_eq, naiveBLS_base_eq, rogueKeyForger,
      ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    refine ⟨keys, hkeys, ?_⟩
    exact (Bool.eq_false_iff.mpr fun h => hne (congrArg PMF.pure h)).symm
  dsimp only [asigGame, appendHash, appendHashRogueKeyForger]
  simp only [naiveBLS_setup_eq, naiveBLS_base_eq, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbOracleComp.runState_bind, ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure,
    PMF.bind_bind, PMF.pure_bind, Decoder.decode_enc]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun d_cr _ => ?_).trans
    (PMF.bind_const _ _)
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun keys hkeys => ?_).trans
    (PMF.bind_const _ _)
  have hk := hcond keys hkeys
  simp only [rkf, rogueKeyForger, ProbOracleComp.runState_pure, StateT.run_pure,
    ProbComp.eval_pure, PMF.pure_bind] at hk
  simp only [rogueKeyForger, ProbOracleComp.runState_pure, StateT.run_pure,
    ProbComp.eval_pure, PMF.pure_bind, beq_self_eq_true, Bool.true_and]
  exact hk

/-- Concrete impossibility for `(naiveBLS ...).appendHash ...`: no `Game.SuccWithin` bound
`ε n r < 1` holds for any resource predicate `(Within, r)` admitting `appendHashRogueKeyForger`
(in particular `0`-query classes). -/
theorem not_succWithin_asigGame_appendHash_naiveBLS {Resource : Type*}
    (P : BiDecodablePairingGroupFamily) {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    {H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d'}
    (hH : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => P.G₀.encode p.fst (H p.fst p.snd))
      (encProd P.G₀.encDesc encBits) encBits)
    (skAdv : ℕ) (msg : List Bool)
    {Param : Type} {Digest : Param → Type}
    (encParam : Param ↪ List Bool) (decParam : Decoder encParam)
    (encDigest : (d' : Param) → Digest d' ↪ List Bool)
    (setupH : ℕ → ProbComp Param) (hsetupH : IsPPTOn encUnary encParam setupH)
    (H_cr : (d' : Param) → List Bool → Digest d')
    (hH_cr : ComputableInPolyTime (fun p : Param × List Bool => encDigest p.1 (H_cr p.1 p.2))
      (encProd encParam encBits) encBits)
    {Within : ℕ → Resource → ASIGForger → Prop} {ε : ℕ → Resource → ℝ≥0}
    (n : ℕ) (r : Resource)
    (hadmit : Within n r
      (appendHashRogueKeyForger P.toPairingGroupFamily d H skAdv msg
        encParam decParam encDigest H_cr))
    (hε : ε n r < 1) :
    ¬ Game.SuccWithin
        (fun A m =>
          ProbComp.eval (((naiveBLS P d hd H hH).appendHash encParam decParam encDigest
            setupH hsetupH H_cr hH_cr).asigGame A m))
        Within ε :=
  Game.SuccWithin.not_of_lt n r _ hadmit (by
    simpa [succProbability_asigGame_appendHash_naiveBLS_rogueKey_eq_one] using hε)

/-- Appending a collision-resistant hash (`appendHash`) preserves `ASIG` when the base scheme has
it (`appendHash_asig`), but cannot repair a rogue-key vulnerable scheme:
`(naiveBLS P d hd H hH).appendHash ...` fails `ASIG` for every `H_cr`. -/
theorem not_asig_appendHash_naiveBLS
    (P : BiDecodablePairingGroupFamily) {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    {H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d'}
    (hH : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => P.G₀.encode p.fst (H p.fst p.snd))
      (encProd P.G₀.encDesc encBits) encBits)
    {Param : Type} {Digest : Param → Type}
    (encParam : Param ↪ List Bool) (decParam : Decoder encParam)
    (encDigest : (d' : Param) → Digest d' ↪ List Bool)
    (setupH : ℕ → ProbComp Param) (hsetupH : IsPPTOn encUnary encParam setupH)
    (H_cr : (d' : Param) → List Bool → Digest d')
    (hH_cr : ComputableInPolyTime (fun p : Param × List Bool => encDigest p.1 (H_cr p.1 p.2))
      (encProd encParam encBits) encBits) :
    ¬ ((naiveBLS P d hd H hH).appendHash encParam decParam encDigest setupH hsetupH H_cr
        hH_cr).ASIG := by
  intro hASIG
  let A := appendHashRogueKeyForger P.toPairingGroupFamily d H 1 []
    encParam decParam encDigest H_cr
  have hA := isOraclePPT_appendHashRogueKeyForger P.toPairingGroupFamily hd hH 1 []
    encParam decParam encDigest H_cr hH_cr
  have hneg := hASIG.negligible_succProbability A hA
  have hone : ∀ n, (1 : ℝ≥0) ≤ Game.succProbability (ProbComp.eval
      (((naiveBLS P d hd H hH).appendHash encParam decParam encDigest setupH hsetupH H_cr
        hH_cr).asigGame A n)) :=
    fun n => (succProbability_asigGame_appendHash_naiveBLS_rogueKey_eq_one P hd hH 1 []
      encParam decParam encDigest setupH hsetupH H_cr hH_cr n).ge
  exact not_negligible_const one_ne_zero (negligible_of_le hneg hone)

/-! #### Strong-binding swap break on `naiveBLS` and collision break on `appendHash` -/

/-- Deterministic `SBAdversary` breaking strong binding of `naiveBLS`: emits two distinct
message orders `([pk₀, pk₀], [m₀, m₁])` and `([pk₀, pk₀], [m₁, m₀])` under `pk₀ = (n, 0 • g₁)`
and `sigAg = 0 • g₀`, where every pairing term cancels to `0`. -/
@[expose] def naiveBLSSwapSBAdversary (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (m₀ m₁ : List Bool) : SBAdversary :=
  fun ⟨n, _⟩ =>
    let dn := d n
    let pk₀ := encProd encUnary encBits
      (n, P.G₁.smul (dn, 0, P.G₁.encode dn (P.G₁.generator dn)))
    let sig₀ := P.G₀.smul (dn, 0, P.G₀.encode dn (P.G₀.generator dn))
    pure ([pk₀, pk₀], [m₀, m₁], [pk₀, pk₀], [m₁, m₀], sig₀)

/-- `naiveBLSSwapSBAdversary` is uniform strict PPT (`IsPPTOn`). -/
theorem isPPT_naiveBLSSwapSBAdversary (P : PairingGroupFamily) {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) (m₀ m₁ : List Bool) :
    IsPPTOn sbAsigInputEnc sbAsigOutputEnc
      (naiveBLSSwapSBAdversary P d m₀ m₁) := by
  have _ := hd
  realize_ppt [naiveBLSSwapSBAdversary]

/-- `naiveBLSSwapSBAdversary` runs within a single polynomially bounded `ControlProfile` across all
security parameters `n`, witnessing non-vacuity of `WithinSBAdversaryControl`. -/
theorem exists_withinSBAdversaryControl_naiveBLSSwapSBAdversary (P : PairingGroupFamily)
    {d : ℕ → P.G₀.Desc} (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    (m₀ m₁ : List Bool) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, WithinSBAdversaryControl n B (naiveBLSSwapSBAdversary P d m₀ m₁) :=
  exists_withinControlProfile_of_isPPTOn (isPPT_naiveBLSSwapSBAdversary P hd m₀ m₁)

private theorem naiveBLSAggregateVerify_zero_pair (P : BiDecodablePairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d')
    (n : ℕ) (mₐ m_b : List Bool) :
    let pk₀ := encProd encUnary encBits (n, P.G₁.encode (d n) (0 : P.G₁.Carrier (d n)))
    naiveBLSAggregateVerify P d H (encProd encUnary P.G₀.encDesc (n, d n))
      [pk₀, pk₀] [mₐ, m_b] (P.G₀.encode (d n) (0 : P.G₀.Carrier (d n))) = true := by
  intro pk₀
  have hdec : (Decoder.unary.pair Decoder.bits).decode
        (encProd encUnary encBits (n, P.G₁.encode (d n) (0 : P.G₁.Carrier (d n)))) =
      (n, P.G₁.encode (d n) (0 : P.G₁.Carrier (d n))) :=
    Decoder.decode_enc _ _
  have hpk0 : P.isElem₁ (d n, P.G₁.encode (d n) (0 : P.G₁.Carrier (d n))) = true :=
    P.G₁Dec.isElem_encode (d n) (0 : P.G₁.Carrier (d n))
  have hsig0 : P.isElem₀ (d n, P.G₀.encode (d n) (0 : P.G₀.Carrier (d n))) = true :=
    P.toDecodableG₀.isElem_encode (d n) (0 : P.G₀.Carrier (d n))
  have hzero : ∀ m, P.pairEncoded
        (d n, P.G₀.encode (d n) (H (d n) m), P.G₁.encode (d n) (0 : P.G₁.Carrier (d n))) =
      P.GT.encode (d n) (0 : P.GT.Carrier (d n)) := fun m => by
    rw [P.pairEncoded_encode, map_zero]
  dsimp only [naiveBLSAggregateVerify, pk₀]
  rw [blsParamIdx_enc]
  simp only [beq_self_eq_true, List.length_cons, List.length_nil, hsig0, List.zip_cons_cons,
    List.zip_nil_right, List.foldl_cons, List.foldl_nil, Option.elim_some, hdec, hpk0,
    Bool.and_self, ↓reduceIte, hzero, P.GT.add_encode, zero_add, P.pairEncoded_encode, map_zero,
    LinearMap.zero_apply]

/-- For every `m₀ ≠ m₁`, `naiveBLSSwapSBAdversary` wins `sbAsigGame (naiveBLS ...)` with exact
probability `1` at every `n`. -/
theorem succProbability_sbAsigGame_naiveBLSSwap_eq_one (P : BiDecodablePairingGroupFamily)
    {d : ℕ → P.G₀.Desc} (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    {H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d'}
    (hH : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool => P.G₀.encode p.fst (H p.fst p.snd))
      (encProd P.G₀.encDesc encBits) encBits)
    {m₀ m₁ : List Bool} (hne : m₀ ≠ m₁) (n : ℕ) :
    Game.succProbability (ProbComp.eval ((naiveBLS P d hd H hH).sbAsigGame
      (naiveBLSSwapSBAdversary P.toPairingGroupFamily d m₀ m₁) n)) = 1 := by
  rw [Game.succProbability_eq_one_iff]
  have hpk0 : P.G₁.smul (d n, 0, P.G₁.encode (d n) (P.G₁.generator (d n))) =
      P.G₁.encode (d n) (0 : P.G₁.Carrier (d n)) := by
    rw [P.G₁.smul_encode, Nat.cast_zero, zero_smul]
  have hsig0 : P.G₀.smul (d n, 0, P.G₀.encode (d n) (P.G₀.generator (d n))) =
      P.G₀.encode (d n) (0 : P.G₀.Carrier (d n)) := by
    rw [P.G₀.smul_encode, Nat.cast_zero, zero_smul]
  simp only [sbAsigGame, naiveBLS_setup_eq, naiveBLS_aggregateVerify_eq, naiveBLSSwapSBAdversary,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, hpk0, hsig0]
  rw [naiveBLSAggregateVerify_zero_pair P d H n m₀ m₁,
    naiveBLSAggregateVerify_zero_pair P d H n m₁ m₀]
  simp [sbAsigWin, hne]

/-- Concrete finite-control strong-binding impossibility for `naiveBLS`: no `Game.SuccWithin`
bound `ε n r < 1` holds for any resource class admitting `naiveBLSSwapSBAdversary P d [] [true]`.
-/
theorem not_succWithin_sbAsigGame_naiveBLS {Resource : Type*}
    (P : BiDecodablePairingGroupFamily) {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    {H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d'}
    (hH : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => P.G₀.encode p.fst (H p.fst p.snd))
      (encProd P.G₀.encDesc encBits) encBits)
    {Within : ℕ → Resource → SBAdversary → Prop} {ε : ℕ → Resource → ℝ≥0}
    (n : ℕ) (r : Resource)
    (hadmit : Within n r (naiveBLSSwapSBAdversary P.toPairingGroupFamily d [] [true]))
    (hε : ε n r < 1) :
    ¬ Game.SuccWithin (fun A m => ProbComp.eval ((naiveBLS P d hd H hH).sbAsigGame A m))
        Within ε :=
  Game.SuccWithin.not_of_lt n r _ hadmit (by
    simpa [succProbability_sbAsigGame_naiveBLSSwap_eq_one P hd hH (by decide : ([] : List Bool) ≠
      [true])] using hε)

/-- **Asymptotic strong-binding refutation for `naiveBLS`:** `naiveBLS` is not strongly binding
for any `BiDecodablePairingGroupFamily`, polynomial-time schedule `d`, or hash `H`. -/
theorem not_strongBinding_naiveBLS (P : BiDecodablePairingGroupFamily) {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    {H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d'}
    (hH : ComputableInPolyTime (fun p : P.G₀.Desc × List Bool => P.G₀.encode p.fst (H p.fst p.snd))
      (encProd P.G₀.encDesc encBits) encBits) :
    ¬ (naiveBLS P d hd H hH).StrongBinding := by
  intro hSB
  let A := naiveBLSSwapSBAdversary P.toPairingGroupFamily d [] [true]
  have hA := isPPT_naiveBLSSwapSBAdversary P.toPairingGroupFamily hd [] [true]
  have hneg := hSB.negligible_succProbability A hA
  have hone : ∀ n, (1 : ℝ≥0) ≤ Game.succProbability
      (ProbComp.eval ((naiveBLS P d hd H hH).sbAsigGame A n)) :=
    fun n => (succProbability_sbAsigGame_naiveBLSSwap_eq_one P hd hH
      (by decide : ([] : List Bool) ≠ [true]) n).ge
  exact not_negligible_const one_ne_zero (negligible_of_le hneg hone)

/-- Sharpness witness for `appendHash_strongBinding`: if two distinct equal-length vector pairs
`(pks, ms) ≠ (pks', ms')` both verify under `S.aggregateVerify param _ _ sigAg` and collide under
`H d_cr`, then `appendHashCollisionSBAdversary` breaks `StrongBinding` of `S.appendHash` with
exact probability `1`. -/
@[expose] def appendHashCollisionSBAdversary {Param : Type} {Digest : Param → Type}
    (encParam : Param ↪ List Bool) (decParam : Decoder encParam)
    (encDigest : (d : Param) → Digest d ↪ List Bool)
    (H : (d : Param) → List Bool → Digest d)
    (pks ms pks' ms' : List (List Bool)) (sigAg : List Bool) : SBAdversary :=
  fun ⟨_, param'⟩ =>
    let (_, d_cr) := (Decoder.bits.pair decParam).decode param'
    let h := encDigest d_cr (H d_cr (encProd (encList encBits) (encList encBits) (pks, ms)))
    pure (pks, ms, pks', ms', encProd encBits encBits (h, sigAg))

/-- `appendHashCollisionSBAdversary` is uniform strict PPT (`IsPPTOn`). -/
theorem isPPT_appendHashCollisionSBAdversary {Param : Type} {Digest : Param → Type}
    (encParam : Param ↪ List Bool) (decParam : Decoder encParam)
    (encDigest : (d : Param) → Digest d ↪ List Bool)
    (H : (d : Param) → List Bool → Digest d)
    (hH : ComputableInPolyTime (fun p : Param × List Bool => encDigest p.1 (H p.1 p.2))
      (encProd encParam encBits) encBits)
    (pks ms pks' ms' : List (List Bool)) (sigAg : List Bool) :
    IsPPTOn sbAsigInputEnc sbAsigOutputEnc
      (appendHashCollisionSBAdversary encParam decParam encDigest H pks ms pks' ms' sigAg) := by
  have _ := decParam.computableInPolyTime
  have _ := hH
  realize_ppt [appendHashCollisionSBAdversary]

/-- `appendHashCollisionSBAdversary` runs within a single polynomially bounded `ControlProfile`
across all security parameters `n`. -/
theorem exists_withinSBAdversaryControl_appendHashCollisionSBAdversary
    {Param : Type} {Digest : Param → Type}
    (encParam : Param ↪ List Bool) (decParam : Decoder encParam)
    (encDigest : (d : Param) → Digest d ↪ List Bool)
    (H : (d : Param) → List Bool → Digest d)
    (hH : ComputableInPolyTime (fun p : Param × List Bool => encDigest p.1 (H p.1 p.2))
      (encProd encParam encBits) encBits)
    (pks ms pks' ms' : List (List Bool)) (sigAg : List Bool) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, WithinSBAdversaryControl n B
        (appendHashCollisionSBAdversary encParam decParam encDigest H pks ms pks' ms' sigAg) :=
  exists_withinControlProfile_of_isPPTOn
    (isPPT_appendHashCollisionSBAdversary encParam decParam encDigest H hH pks ms pks' ms' sigAg)

/-- Exact probability-`1` strong-binding break for `S.appendHash` from any valid hash collision. -/
theorem succProbability_sbAsigGame_appendHash_collision_eq_one
    (S : WordAggregateSignatureScheme)
    {Param : Type} {Digest : Param → Type}
    (encParam : Param ↪ List Bool) (decParam : Decoder encParam)
    (encDigest : (d : Param) → Digest d ↪ List Bool)
    (setupH : ℕ → ProbComp Param) (hsetupH : IsPPTOn encUnary encParam setupH)
    (H : (d : Param) → List Bool → Digest d)
    (hH : ComputableInPolyTime (fun p : Param × List Bool => encDigest p.1 (H p.1 p.2))
      (encProd encParam encBits) encBits)
    {n : ℕ} {pks ms pks' ms' : List (List Bool)} {sigAg : List Bool}
    (hne : (pks, ms) ≠ (pks', ms'))
    (hlen₁ : pks.length = ms.length) (hlen₂ : pks'.length = ms'.length)
    (hver₁ : ∀ param ∈ (ProbComp.eval (S.setup n)).support,
      S.aggregateVerify param pks ms sigAg = true)
    (hver₂ : ∀ param ∈ (ProbComp.eval (S.setup n)).support,
      S.aggregateVerify param pks' ms' sigAg = true)
    (hcol : ∀ d ∈ (ProbComp.eval (setupH n)).support,
      H d (encProd (encList encBits) (encList encBits) (pks, ms)) =
        H d (encProd (encList encBits) (encList encBits) (pks', ms'))) :
    Game.succProbability (ProbComp.eval
      ((S.appendHash encParam decParam encDigest setupH hsetupH H hH).sbAsigGame
        (appendHashCollisionSBAdversary encParam decParam encDigest H pks ms pks' ms' sigAg)
        n)) = 1 := by
  rw [Game.succProbability_eq_one_iff]
  simp only [sbAsigGame, appendHash_setup, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
    PMF.pure_bind]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun param hparam => ?_).trans
    (PMF.bind_const _ _)
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun d hd => ?_).trans
    (PMF.bind_const _ _)
  have hAdv :
      appendHashCollisionSBAdversary encParam decParam encDigest H pks ms pks' ms' sigAg
          (n, encProd encBits encParam (param, d)) =
        pure (pks, ms, pks', ms', encProd encBits encBits
          (encDigest d (H d (encProd (encList encBits) (encList encBits) (pks, ms))), sigAg)) := by
    change (let d₀ := ((Decoder.bits.pair decParam).decode (encProd encBits encParam (param, d))).2
      pure (pks, ms, pks', ms', encProd encBits encBits
        (encDigest d₀ (H d₀ (encProd (encList encBits) (encList encBits) (pks, ms))), sigAg))) = _
    rw [Decoder.decode_enc]
  rw [hAdv, ProbComp.eval_pure, PMF.pure_bind, appendHash_aggregateVerify_enc,
    appendHash_aggregateVerify_enc, Decoder.decode_enc, hcol d hd]
  simp [sbAsigWin, hne, hlen₁, hlen₂, hver₁ param hparam, hver₂ param hparam]

/-- Concrete `< 1` impossibility for `S.appendHash` strong binding whenever a colliding input pair
`(pks, ms) ≠ (pks', ms')` verifies under `S.aggregateVerify`. -/
theorem not_succWithin_sbAsigGame_appendHash_of_collision
    (S : WordAggregateSignatureScheme)
    {Resource : Type*} {Param : Type} {Digest : Param → Type}
    (encParam : Param ↪ List Bool) (decParam : Decoder encParam)
    (encDigest : (d : Param) → Digest d ↪ List Bool)
    (setupH : ℕ → ProbComp Param) (hsetupH : IsPPTOn encUnary encParam setupH)
    (H : (d : Param) → List Bool → Digest d)
    (hH : ComputableInPolyTime (fun p : Param × List Bool => encDigest p.1 (H p.1 p.2))
      (encProd encParam encBits) encBits)
    {n : ℕ} {pks ms pks' ms' : List (List Bool)} {sigAg : List Bool}
    (hne : (pks, ms) ≠ (pks', ms'))
    (hlen₁ : pks.length = ms.length) (hlen₂ : pks'.length = ms'.length)
    (hver₁ : ∀ param ∈ (ProbComp.eval (S.setup n)).support,
      S.aggregateVerify param pks ms sigAg = true)
    (hver₂ : ∀ param ∈ (ProbComp.eval (S.setup n)).support,
      S.aggregateVerify param pks' ms' sigAg = true)
    (hcol : ∀ d ∈ (ProbComp.eval (setupH n)).support,
      H d (encProd (encList encBits) (encList encBits) (pks, ms)) =
        H d (encProd (encList encBits) (encList encBits) (pks', ms')))
    {Within : ℕ → Resource → SBAdversary → Prop} {ε : ℕ → Resource → ℝ≥0}
    (r : Resource)
    (hadmit : Within n r
      (appendHashCollisionSBAdversary encParam decParam encDigest H pks ms pks' ms' sigAg))
    (hε : ε n r < 1) :
    ¬ Game.SuccWithin
        (fun A m =>
          ProbComp.eval ((S.appendHash encParam decParam encDigest setupH hsetupH H hH).sbAsigGame
            A m))
        Within ε :=
  Game.SuccWithin.not_of_lt n r _ hadmit (by
    simpa [succProbability_sbAsigGame_appendHash_collision_eq_one S encParam decParam encDigest
      setupH hsetupH H hH hne hlen₁ hlen₂ hver₁ hver₂ hcol] using hε)

/-! #### One-query collapsed-hash forgery witnesses for `blsBase` and `naiveBLS` -/

private theorem blsBase_bind_keys_sign_eq_pure_true
    (P : BiDecodablePairingGroupFamily) {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    {H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d'}
    (hH : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool => P.G₀.encode p.fst (H p.fst p.snd))
      (encProd P.G₀.encDesc encBits) encBits)
    (n : ℕ) (m₀ : List Bool) (F : List Bool × List Bool → List Bool → List (List Bool) → Bool)
    (hF : ∀ keys ∈ (ProbComp.eval ((blsBase P d hd H hH).keyGen n)).support,
      ∀ sig ∈ (ProbComp.eval ((blsBase P d hd H hH).sign keys.2 m₀)).support,
        F keys sig [m₀] = true) :
    (ProbComp.eval ((blsBase P d hd H hH).keyGen n)).bind (fun keys =>
      (ProbComp.eval
        ((SignatureScheme.signingOracleOf (blsBase P d hd H hH).sign keys.2 ((), m₀)).run [])).bind
        (fun sq => PMF.pure (F keys sq.1 sq.2))) = PMF.pure true := by
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun keys hkeys => ?_).trans
    (PMF.bind_const _ _)
  change (ProbComp.eval ((blsBase P d hd H hH).sign keys.2 m₀ >>= fun sig =>
      pure (sig, [m₀]))).bind _ = PMF.pure true
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun sig hsig => ?_).trans
    (PMF.bind_const _ _)
  exact congrArg PMF.pure (hF keys hkeys sig hsig)

/-- Exact probability-`1` `1`-query EUF-CMA break against `blsBase` using
`WordSignatureScheme.fixedPairForger` whenever `H (d n) m₀ = H (d n) m₁` (`m₀ ≠ m₁`) and `G₀`
encodings have length at most `bound n`. -/
theorem succProbability_eufCmaGame_blsBase_collapsed_eq_one
    (P : BiDecodablePairingGroupFamily) {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    {H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d'}
    (hH : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool => P.G₀.encode p.fst (H p.fst p.snd))
      (encProd P.G₀.encDesc encBits) encBits)
    {n : ℕ} {bound : ℕ → ℕ}
    (hbound : ∀ y : P.G₀.Carrier (d n), (P.G₀.encode (d n) y).length ≤ bound n)
    {m₀ m₁ : List Bool} (hne : m₀ ≠ m₁) (hcoll : H (d n) m₀ = H (d n) m₁) :
    Game.succProbability (ProbComp.eval ((blsBase P d hd H hH).eufCmaGame
      (WordSignatureScheme.fixedPairForger bound m₀ m₁) n)) = 1 := by
  rw [Game.succProbability_eq_one_iff]
  simp only [WordSignatureScheme.eufCmaGame, WordSignatureScheme.fixedPairForger,
    WordSignatureScheme.signingOracle, map_eq_pure_bind, bind_assoc, interp_norm,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  refine blsBase_bind_keys_sign_eq_pure_true P hd hH n m₀
    (fun keys sig q =>
      !q.contains m₁ && (blsBase P d hd H hH).verify keys.1 m₁ (List.take (bound n) sig))
    fun keys hkeys sig hsig => ?_
  have hver0 := (blsBase P d hd H hH).verify_sign n keys.1 keys.2 hkeys m₀ sig hsig
  have htag : ((Decoder.unary.pair Decoder.bits).decode keys.1).fst = n :=
    blsParamIdx_of_mem_support_blsBase_keyGen P d hd H hH hkeys
  rw [blsBase_verify_eq] at hver0 ⊢
  have hsigElem : P.isElem₀ (d n, sig) = true := by
    dsimp only [blsBaseVerify] at hver0
    rw [htag] at hver0
    simp only [Bool.and_eq_true] at hver0
    exact hver0.1.1.2
  obtain ⟨y, hy⟩ := (P.toDecodableG₀.isElem_eq_true_iff (d n) sig).mp hsigElem
  have htake : List.take (bound n) sig = sig := hy ▸ List.take_of_length_le (hbound y)
  have hver1 : blsBaseVerify P d H keys.1 m₁ sig = true := by
    dsimp only [blsBaseVerify] at hver0 ⊢
    rw [htag] at hver0
    rwa [htag, ← hcoll]
  simp [htake, hver1, hne.symm]

/-- `1`-query `ASIG` forger against `naiveBLS` exploiting a hash collision
`H (d n) m₀ = H (d n) m₁`: queries `m₀` once, truncates to `bound n` bits, and outputs
`([pk], [m₁], sig)`. -/
@[expose] def naiveBLSCollapsedHashForger (bound : ℕ → ℕ) (m₀ m₁ : List Bool) : ASIGForger :=
  fun x =>
    let (pair, pk) := x
    let (n, _) := pair
    do
      let sig ← List.take (bound n) <$> ProbOracleComp.query ((), m₀)
      return ([pk], [m₁], sig)

/-- `naiveBLSCollapsedHashForger` issues at most `1` signing query (`WithinASIGQueries n 1`). -/
theorem withinASIGQueries_naiveBLSCollapsedHashForger
    (bound : ℕ → ℕ) (m₀ m₁ : List Bool) (n : ℕ) :
    WithinASIGQueries n 1 (naiveBLSCollapsedHashForger bound m₀ m₁) := fun _ _ => by
  unfold naiveBLSCollapsedHashForger
  dsimp only
  rw [bind_map_left]
  exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0

/-- `naiveBLSCollapsedHashForger` is uniform strict oracle-PPT (`IsOraclePPTOn`) whenever `bound`
is computable in polynomial time on unary `n`. -/
theorem isOraclePPT_naiveBLSCollapsedHashForger {bound : ℕ → ℕ}
    (hbound : ComputableInPolyTime bound encUnary encUnary) (m₀ m₁ : List Bool) :
    IsOraclePPTOn asigInputEnc asigOutputEnc (naiveBLSCollapsedHashForger bound m₀ m₁) := by
  have _ := hbound
  realize_ppt [naiveBLSCollapsedHashForger]

/-- Exact probability-`1` `1`-query `ASIG` break against `naiveBLS` whenever `H (d n) m₀ =
H (d n) m₁` (`m₀ ≠ m₁`) and `G₀` encodings have length at most `bound n`. -/
theorem succProbability_asigGame_naiveBLS_collapsed_eq_one
    (P : BiDecodablePairingGroupFamily) {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc)
    {H : (d' : P.G₀.Desc) → List Bool → P.G₀.Carrier d'}
    (hH : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool => P.G₀.encode p.fst (H p.fst p.snd))
      (encProd P.G₀.encDesc encBits) encBits)
    {n : ℕ} {bound : ℕ → ℕ}
    (hbound : ∀ y : P.G₀.Carrier (d n), (P.G₀.encode (d n) y).length ≤ bound n)
    {m₀ m₁ : List Bool} (hne : m₀ ≠ m₁) (hcoll : H (d n) m₀ = H (d n) m₁) :
    Game.succProbability (ProbComp.eval ((naiveBLS P d hd H hH).asigGame
      (naiveBLSCollapsedHashForger bound m₀ m₁) n)) = 1 := by
  rw [Game.succProbability_eq_one_iff]
  simp only [asigGame, naiveBLS_setup_eq, naiveBLS_base_eq, naiveBLS_aggregateVerify_eq,
    naiveBLSCollapsedHashForger, WordSignatureScheme.signingOracle,
    map_eq_pure_bind, bind_assoc, ProbOracleComp.runState_bind, ProbOracleComp.runState_query,
    ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.pure_bind]
  refine blsBase_bind_keys_sign_eq_pure_true P hd hH n m₀
    (fun keys sig q =>
      naiveBLSAggregateVerify P d H (encProd encUnary P.G₀.encDesc (n, d n))
        [keys.1] [m₁] (List.take (bound n) sig) &&
      asigFresh keys.1 [keys.1] [m₁] q)
    fun keys hkeys sig hsig => ?_
  have hver0 := (blsBase P d hd H hH).verify_sign n keys.1 keys.2 hkeys m₀ sig hsig
  have htag : blsParamIdx keys.1 = n :=
    blsParamIdx_of_mem_support_blsBase_keyGen P d hd H hH hkeys
  rw [blsBase_verify_eq] at hver0
  have hagg : naiveBLSAggregateVerify P d H (encProd encUnary P.G₀.encDesc (n, d n))
      [keys.1] [m₁] (List.take (bound n) sig) = true := by
    dsimp only [blsBaseVerify] at hver0
    change ((keys.1 ==
        encProd encUnary encBits (((Decoder.unary.pair Decoder.bits).decode keys.1).1,
          ((Decoder.unary.pair Decoder.bits).decode keys.1).2)) &&
      P.isElem₀ (d ((Decoder.unary.pair Decoder.bits).decode keys.1).1, sig) &&
      P.isElem₁ (d ((Decoder.unary.pair Decoder.bits).decode keys.1).1,
        ((Decoder.unary.pair Decoder.bits).decode keys.1).2) &&
      (P.pairEncoded (d ((Decoder.unary.pair Decoder.bits).decode keys.1).1, sig,
          P.G₁.encode (d ((Decoder.unary.pair Decoder.bits).decode keys.1).1)
            (P.G₁.generator (d ((Decoder.unary.pair Decoder.bits).decode keys.1).1))) ==
        P.pairEncoded (d ((Decoder.unary.pair Decoder.bits).decode keys.1).1,
          P.G₀.encode (d ((Decoder.unary.pair Decoder.bits).decode keys.1).1)
            (H (d ((Decoder.unary.pair Decoder.bits).decode keys.1).1) m₀),
          ((Decoder.unary.pair Decoder.bits).decode keys.1).2))) = true at hver0
    rw [show ((Decoder.unary.pair Decoder.bits).decode keys.1).1 = n from htag] at hver0
    simp only [Bool.and_eq_true, beq_iff_eq] at hver0
    rcases hver0 with ⟨⟨⟨hpkCanon, hsigElem⟩, hpkElem⟩, hpairEq⟩
    obtain ⟨y, hy⟩ := (P.toDecodableG₀.isElem_eq_true_iff (d n) sig).mp hsigElem
    have htake : List.take (bound n) sig = sig := hy ▸ List.take_of_length_le (hbound y)
    have hpkBeq :
        (keys.1 ==
          encProd encUnary encBits (n, ((Decoder.unary.pair Decoder.bits).decode keys.1).2)) =
          true :=
      beq_iff_eq.mpr hpkCanon
    obtain ⟨u, _, hu⟩ := P.G₁Dec.exists_decode_eq_some_of_isElem hpkElem
    change P.G₁.Carrier (d n) at u
    change P.G₁.encode (d n) u = ((Decoder.unary.pair Decoder.bits).decode keys.1).2 at hu
    dsimp only [naiveBLSAggregateVerify]
    rw [blsParamIdx_enc]
    simp only [htake, beq_self_eq_true, List.length_cons, List.length_nil, hsigElem,
      List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil, Option.elim_some,
      hpkBeq, hpkElem, Bool.and_self, ↓reduceIte, ← hcoll, hpairEq]
    rw [← hu, P.pairEncoded_encode, P.GT.add_encode, zero_add]
    simp only [beq_self_eq_true, Bool.true_and]
  have hfresh : asigFresh keys.1 [keys.1] [m₁] [m₀] = true := by
    simp [asigFresh, hne.symm]
  rw [hagg, hfresh]
  rfl

end RegimesAndWitnesses

end Cslib.Crypto.WordAggregateSignatureScheme
