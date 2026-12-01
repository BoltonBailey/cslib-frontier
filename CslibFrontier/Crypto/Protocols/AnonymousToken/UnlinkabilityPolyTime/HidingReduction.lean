/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate


public import CslibFrontier.Crypto.Protocols.AnonymousToken.UnlinkabilityPolyTime.SimLoops
public import CslibFrontier.Crypto.Protocols.AnonymousToken.UnlinkabilityPolyTime.ZKDistinguisher
-- `import all`: reads private `Encoding` branch/cap/step helpers
-- (`isPPTOn_*`, `length_encCommitMsg_le`, `simNoteMax`, `simStepMax`,
-- `simStep_iteCommit_bounds`, `WordSimContinuation.toTyped`).
import all CslibFrontier.Crypto.Protocols.AnonymousToken.UnlinkabilityPolyTime.Encoding
-- `import all`: reads private `SimLoops` cap/loop helpers (`computableInPolyTime_sim*Caps`,
-- `defaultSim*State`, `isPPTOn_*`, `eval_resumeAfterComWord_eq`, `simChal*`, `simPre*`).
import all CslibFrontier.Crypto.Protocols.AnonymousToken.UnlinkabilityPolyTime.SimLoops
-- `import all`: reads private `Unlinkability` simulator hybrids (`challengeLoopPause`,
-- `preLoopPause`, `runPause`, `resumeAfterCom`, `preLoopSim`, `challengeLoopSim`).
import all CslibFrontier.Crypto.Protocols.AnonymousToken.Unlinkability
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Adaptive
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Crypto.Negligible
import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime


/-!
# Pause simulators, hiding reduction `unlinkHidingReductionWord`, and unlinkability security

Certifies `unlinkHidingReductionWord` (`isPPT_unlinkHidingReductionWord`), its exact hiding
advantage transfer (`advantage_hidingGame_unlinkHidingReductionWord_eq`), and the concrete and
asymptotic malicious-issuer unlinkability theorems (`unlinkabilityWordGame_advantage_le` and
`negligible_unlinkabilityWordGame_of_wordMultiProofZK`).
-/

@[expose] public section

namespace Cslib.Crypto.AnonymousToken.Unlinkability

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

section HidingReduction

/-! ##### 4c. Pause simulators and hiding reduction -/

private theorem encWordSimContinuation_pre_polyTime {γ : Type} {eg : γ ↪ List Bool}
    {b cClient : γ → Bool} {pk ctx st nfPrime : γ → List Bool}
    {note0 note1 : γ → SimNote (List Bool)} {d tPrime i : γ → ℕ}
    (hb : ComputableInPolyTime b eg encBool) (hpk : ComputableInPolyTime pk eg encBits)
    (hctx : ComputableInPolyTime ctx eg encBits) (hn0 : ComputableInPolyTime note0 eg encSimNote)
    (hn1 : ComputableInPolyTime note1 eg encSimNote) (hc : ComputableInPolyTime cClient eg encBool)
    (hd : ComputableInPolyTime d eg encNat) (hst : ComputableInPolyTime st eg encBits)
    (hnf : ComputableInPolyTime nfPrime eg encBits) (ht : ComputableInPolyTime tPrime eg encNat)
    (hi : ComputableInPolyTime i eg encUnary) :
    ComputableInPolyTime (fun x => WordSimContinuation.pre ⟨b x, pk x, ctx x, note0 x,
      note1 x, cClient x, d x, st x, nfPrime x, tPrime x, i x⟩)
      eg encWordSimContinuation := by
  let ES2 := encSum encWordContChal encBool
  let ES1 := encSum encWordContPre ES2
  let ES0 := encSum encWordContIssue1 ES1
  have h1 := encWordContPre_mk_polyTime hb hpk hctx hn0 hn1 hc hd hst hnf ht hi
  have h2 := (ComputableInPolyTime.sumInr encWordContIssue1 ES1).comp
    ((ComputableInPolyTime.sumInl encWordContPre ES2).comp h1)
  exact ((ComputableInPolyTime.sumInr encWordContIssue0 ES0).comp h2).of_enc_eq fun _ => rfl

private theorem encWordSimContinuation_chal_polyTime {γ : Type} {eg : γ ↪ List Bool}
    {pk ctx st nfPrime : γ → List Bool} {noteAct : γ → SimNote (List Bool)}
    {balOther refOther d tPrime j : γ → ℕ}
    (hpk : ComputableInPolyTime pk eg encBits) (hctx : ComputableInPolyTime ctx eg encBits)
    (hnAct : ComputableInPolyTime noteAct eg encSimNote)
    (hbO : ComputableInPolyTime balOther eg encNat)
    (hrO : ComputableInPolyTime refOther eg encNat)
    (hst : ComputableInPolyTime st eg encBits) (hd : ComputableInPolyTime d eg encNat)
    (hnf : ComputableInPolyTime nfPrime eg encBits) (ht : ComputableInPolyTime tPrime eg encNat)
    (hj : ComputableInPolyTime j eg encUnary) :
    ComputableInPolyTime (fun x => WordSimContinuation.chal ⟨pk x, ctx x, noteAct x,
      balOther x, refOther x, st x, d x, nfPrime x, tPrime x, j x⟩)
      eg encWordSimContinuation := by
  let ES2 := encSum encWordContChal encBool
  let ES1 := encSum encWordContPre ES2
  let ES0 := encSum encWordContIssue1 ES1
  have h1 := encWordContChal_mk_polyTime hpk hctx hnAct hbO hrO hst hd hnf ht hj
  have h2 := (ComputableInPolyTime.sumInr encWordContPre ES2).comp
    ((ComputableInPolyTime.sumInl encWordContChal encBool).comp h1)
  have h3 := (ComputableInPolyTime.sumInr encWordContIssue0 ES0).comp
    ((ComputableInPolyTime.sumInr encWordContIssue1 ES1).comp h2)
  exact h3.of_enc_eq fun _ => rfl

private theorem encWordSimContinuation_done_polyTime {γ : Type} {eg : γ ↪ List Bool}
    {g : γ → Bool} (hg : ComputableInPolyTime g eg encBool) :
    ComputableInPolyTime (fun x => WordSimContinuation.done (g x))
      eg encWordSimContinuation := by
  let ES2 := encSum encWordContChal encBool
  let ES1 := encSum encWordContPre ES2
  let ES0 := encSum encWordContIssue1 ES1
  have h1 := (ComputableInPolyTime.sumInr encWordContPre ES2).comp
    ((ComputableInPolyTime.sumInr encWordContChal encBool).comp hg)
  have h2 := (ComputableInPolyTime.sumInr encWordContIssue0 ES0).comp
    ((ComputableInPolyTime.sumInr encWordContIssue1 ES1).comp h1)
  exact h2.of_enc_eq fun _ => rfl

private theorem length_encWordPauseResult_le
    (mReal mDummy : CommitMsg (List Bool) (List Bool)) (cont : WordSimContinuation) :
    (encWordPauseResult ⟨mReal, mDummy, cont⟩).length =
      2 * (encCommitMsg mReal).length + 2 * (encCommitMsg mDummy).length +
        (encWordSimContinuation cont).length + 2 := by
  simp only [encWordPauseResult_apply, length_encPair]
  omega

private theorem length_encWordSimContinuation_done_le (g : Bool) :
    (encWordSimContinuation (.done g)).length = 5 := by
  simp only [encWordSimContinuation, encOfEquiv_apply, wordSimContEquiv, Equiv.coe_fn_mk,
    length_encSum, Sum.elim_inr, encBool_apply, List.length_singleton]

private theorem length_encWordSimContinuation_chal_le
    (pk ctx : List Bool) (noteAct : SimNote (List Bool)) (balOther refOther : ℕ)
    (st : List Bool) (d : ℕ) (nfPrime : List Bool) (tPrime j : ℕ) :
    (encWordSimContinuation
        (.chal ⟨pk, ctx, noteAct, balOther, refOther, st, d, nfPrime, tPrime, j⟩)).length ≤
      2 * pk.length + 2 * ctx.length + 2 * (encSimNote noteAct).length +
        2 * (encNat balOther).length + 2 * (encNat refOther).length + 2 * st.length +
        2 * (encNat d).length + 2 * nfPrime.length + 2 * (encNat tPrime).length + j + 15 := by
  simp only [encWordSimContinuation, encOfEquiv_apply, wordSimContEquiv, Equiv.coe_fn_mk,
    length_encSum, Sum.elim_inr, Sum.elim_inl, encWordContChal_apply, length_encPair,
    encBits_apply, encUnary_apply, List.length_replicate]
  omega

private theorem length_encWordSimContinuation_pre_le
    (b : Bool) (pk ctx : List Bool) (note0 note1 : SimNote (List Bool))
    (cClient : Bool) (d : ℕ) (st nfPrime : List Bool) (tPrime i : ℕ) :
    (encWordSimContinuation
        (.pre ⟨b, pk, ctx, note0, note1, cClient, d, st, nfPrime, tPrime, i⟩)).length ≤
      2 * pk.length + 2 * ctx.length + 2 * (encSimNote note0).length +
        2 * (encSimNote note1).length + 2 * (encNat d).length + 2 * st.length +
        2 * nfPrime.length + 2 * (encNat tPrime).length + i + 20 := by
  simp only [encWordSimContinuation, encOfEquiv_apply, wordSimContEquiv, Equiv.coe_fn_mk,
    length_encSum, Sum.elim_inr, Sum.elim_inl, encWordContPre_apply, length_encPair,
    encBool_apply, List.length_singleton, encBits_apply, encUnary_apply, List.length_replicate]
  omega

private theorem mem_support_simSpendAfterOpen_some {α : Type}
    (simComp : ProbComp (List Bool)) (finComp : List Bool → ProbComp (List Bool))
    (boundVal : ℕ) (ver : ℕ → List Bool → Bool) (mkNext : SpendResp (List Bool) (List Bool) → α)
    (nextSt : α)
    (hmem : some nextSt ∈ (ProbComp.eval (do
      let pi ← simComp
      let rawResp ← finComp pi
      let resp := spendRespDecoder.decode rawResp
      if !(resp.refund < boundVal && ver resp.refund resp.sig) then
        return none
      else
        return some (mkNext resp))).support) :
    ∃ pi rawResp,
      pi ∈ (ProbComp.eval simComp).support ∧
      rawResp ∈ (ProbComp.eval (finComp pi)).support ∧
      (spendRespDecoder.decode rawResp).refund < boundVal ∧
      nextSt = mkNext (spendRespDecoder.decode rawResp) := by
  simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hmem
  rcases hmem with ⟨pi, hpi, rawResp, hraw, hres⟩
  by_cases hok : (spendRespDecoder.decode rawResp).refund < boundVal &&
      ver (spendRespDecoder.decode rawResp).refund (spendRespDecoder.decode rawResp).sig
  · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
      PMF.mem_support_pure_iff, Option.some.injEq] at hres
    have href : (spendRespDecoder.decode rawResp).refund < boundVal := by
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using ((Bool.and_eq_true _ _).mp hok).1
    exact ⟨pi, rawResp, hpi, hraw, href, hres⟩
  · have hokF : ((spendRespDecoder.decode rawResp).refund < boundVal &&
        ver (spendRespDecoder.decode rawResp).refund
          (spendRespDecoder.decode rawResp).sig) = false := Bool.eq_false_iff.mpr hok
    simp only [hokF, Bool.not_false, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff,
      reduceCtorEq] at hres

private theorem mem_support_simChalStepAfterOpen_some (preRounds : ℕ → ℕ)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (adv : WordUnlinkAdversary) (c : WordSimChalCtx) (nextSt : WordSimChalState)
    (hmem : some nextSt ∈ (ProbComp.eval
      (simChalStepAfterOpen preRounds Com tag S bound sys adv c)).support) :
    let tPrime := c.state.noteAct.bal + c.state.noteAct.ref - c.choice.debit
    let cPrime := Com.eval c.args.n c.args.ck (encCommitMsg
      (if 2 + preRounds c.args.n + c.state.j < c.args.cutoff then ⟨c.args.dummyNf, c.state.ctx, 0⟩
      else ⟨c.nfPrime, c.state.ctx, tPrime⟩)) c.rPrime
    ∃ pi rawResp,
      pi ∈ (ProbComp.eval (sys.simulate c.args.n c.args.ck
        (encProofStatement (.spend ⟨c.state.pk, c.state.ctx, c.state.noteAct.nf,
          c.choice.debit, cPrime⟩)))).support ∧
      rawResp ∈ (ProbComp.eval (adv.finalizeChallenge c.args.n c.state.j c.choice.st
        c.state.noteAct.nf c.choice.debit cPrime pi)).support ∧
      (spendRespDecoder.decode rawResp).refund < bound c.args.n ∧
      nextSt = {
        pk := c.state.pk
        ctx := c.state.ctx
        noteAct := ⟨c.nfPrime, tPrime, (spendRespDecoder.decode rawResp).refund⟩
        balOther := c.state.balOther + c.state.refOther - c.choice.debit
        refOther := (spendRespDecoder.decode rawResp).refund
        st := (spendRespDecoder.decode rawResp).st
        j := c.state.j + 1
      } := by
  intro tPrime cPrime
  exact mem_support_simSpendAfterOpen_some
    (sys.simulate c.args.n c.args.ck (encProofStatement
      (.spend ⟨c.state.pk, c.state.ctx, c.state.noteAct.nf, c.choice.debit, cPrime⟩)))
    (adv.finalizeChallenge c.args.n c.state.j c.choice.st c.state.noteAct.nf c.choice.debit
      cPrime)
    (bound c.args.n) (fun r s => S.verify c.state.pk (tag c.args.n cPrime r) s)
    (fun resp => {
      pk := c.state.pk, ctx := c.state.ctx
      noteAct := ⟨c.nfPrime, tPrime, resp.refund⟩
      balOther := c.state.balOther + c.state.refOther - c.choice.debit
      refOther := resp.refund, st := resp.st, j := c.state.j + 1
    })
    nextSt (by simpa only [simChalStepAfterOpen, tPrime, cPrime] using hmem)

private theorem mem_support_simPreStepAfterOpen_some
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (adv : WordUnlinkAdversary) (c : WordSimPreCtx) (nextSt : WordSimPreState)
    (hmem : some nextSt ∈ (ProbComp.eval
      (simPreStepAfterOpen Com tag S bound sys adv c)).support) :
    let noteSel := if c.choice.client then c.state.note1 else c.state.note0
    let tPrime := noteSel.bal + noteSel.ref - c.choice.debit
    let cPrime := Com.eval c.args.n c.args.ck (encCommitMsg
      (if 2 + c.state.i < c.args.cutoff then ⟨c.args.dummyNf, c.state.ctx, 0⟩
      else ⟨c.nfPrime, c.state.ctx, tPrime⟩)) c.rPrime
    ∃ pi rawResp,
      pi ∈ (ProbComp.eval (sys.simulate c.args.n c.args.ck (encProofStatement
        (.spend ⟨c.state.pk, c.state.ctx, noteSel.nf, c.choice.debit, cPrime⟩)))).support ∧
      rawResp ∈ (ProbComp.eval (adv.finalizePre c.args.n c.state.i c.choice.st noteSel.nf
        c.choice.debit cPrime pi)).support ∧
      (spendRespDecoder.decode rawResp).refund < bound c.args.n ∧
      nextSt = {
        pk := c.state.pk
        ctx := c.state.ctx
        note0 := if c.choice.client then c.state.note0
          else ⟨c.nfPrime, tPrime, (spendRespDecoder.decode rawResp).refund⟩
        note1 := if c.choice.client
          then ⟨c.nfPrime, tPrime, (spendRespDecoder.decode rawResp).refund⟩
          else c.state.note1
        st := (spendRespDecoder.decode rawResp).st
        i := c.state.i + 1
      } := by
  intro noteSel tPrime cPrime
  exact mem_support_simSpendAfterOpen_some
    (sys.simulate c.args.n c.args.ck (encProofStatement
      (.spend ⟨c.state.pk, c.state.ctx, noteSel.nf, c.choice.debit, cPrime⟩)))
    (adv.finalizePre c.args.n c.state.i c.choice.st noteSel.nf c.choice.debit cPrime)
    (bound c.args.n) (fun r s => S.verify c.state.pk (tag c.args.n cPrime r) s)
    (fun resp => {
      pk := c.state.pk, ctx := c.state.ctx
      note0 := if c.choice.client then c.state.note0 else ⟨c.nfPrime, tPrime, resp.refund⟩
      note1 := if c.choice.client then ⟨c.nfPrime, tPrime, resp.refund⟩ else c.state.note1
      st := resp.st, i := c.state.i + 1
    })
    nextSt (by simpa only [simPreStepAfterOpen, noteSel, tPrime, cPrime] using hmem)

/-- Step body of `chalPauseStepWord` for pausing before challenge commitment slot `a.cutoff`. -/
noncomputable def chalPauseStepBody (preRounds : ℕ → ℕ)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (a : WordSimChalArgs) (cs : WordSimChalState) :
    ProbComp (WordSimChalState ⊕ WordPauseResult) := do
  let dummyMsg : CommitMsg (List Bool) (List Bool) := ⟨a.dummyNf, cs.ctx, 0⟩
  let doneFalse : WordSimChalState ⊕ WordPauseResult :=
    .inr ⟨dummyMsg, dummyMsg, .done false⟩
  let choiceWord ← adv.chooseChallenge a.n cs.j cs.st
  let choice := challengeChoiceDecoder.decode choiceWord
  if !(spendAdmissible (bound a.n) cs.noteAct.bal cs.noteAct.ref choice.debit &&
      spendAdmissible (bound a.n) cs.balOther cs.refOther choice.debit) then
    return doneFalse
  else
    let nfPrime ← nfGen a.n
    let idx := 2 + preRounds a.n + cs.j
    let tPrime := cs.noteAct.bal + cs.noteAct.ref - choice.debit
    if idx = a.cutoff then
      return .inr ⟨⟨nfPrime, cs.ctx, tPrime⟩, dummyMsg,
        .chal ⟨cs.pk, cs.ctx, cs.noteAct, cs.balOther, cs.refOther, choice.st, choice.debit,
          nfPrime, tPrime, cs.j⟩⟩
    else
      let rPrime ← Com.openSample a.n
      let next? ← simChalStepAfterOpen preRounds Com tag S bound sys adv
        ⟨a, cs, choice, nfPrime, rPrime⟩
      pure (match next? with
      | none => doneFalse
      | some nextSt => .inl nextSt)

private theorem isPPTOn_chalPauseStepBody (preRounds : ℕ → ℕ)
    (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encNat)) encBits)
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (sys : WordProverSystem) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsPPTOn (encPair encWordSimChalArgs encWordSimChalState)
      (encSum encWordSimChalState encWordPauseResult)
      (fun p => chalPauseStepBody preRounds Com tag S bound sys nfGen adv p.1 p.2) := by
  let E0 := encPair encWordSimChalArgs encWordSimChalState
  let E1 := encPair E0 encBits
  let E2 := encPair E1 encBits
  let E3 := encPair E2 encBits
  let EOut := encSum encWordSimChalState encWordPauseResult
  have hchoice : IsPPTOn E0 encBits fun p => adv.chooseChallenge p.1.n p.2.j p.2.st :=
    hadv.chooseChallenge.preprocess
      (show ComputableInPolyTime
          (fun p : WordSimChalArgs × WordSimChalState => (p.1.n, p.2.j, p.2.st))
          E0 (encPair encUnary (encPair encUnary encBits)) by
        dsimp only [E0]; fun_prop)
  have hch1 : ComputableInPolyTime
      (fun q : (WordSimChalArgs × WordSimChalState) × List Bool =>
        challengeChoiceDecoder.decode q.2) E1 encChallengeChoice :=
    challengeChoiceDecoder.computableInPolyTime.comp (ComputableInPolyTime.snd _ _)
  have hn1 : ComputableInPolyTime
      (fun q : (WordSimChalArgs × WordSimChalState) × List Bool => q.1.1.n) E1 encUnary := by
    dsimp only [E1, E0]; fun_prop
  have hcond1 : ComputableInPolyTime
      (fun q : (WordSimChalArgs × WordSimChalState) × List Bool =>
        let choice := challengeChoiceDecoder.decode q.2
        !(spendAdmissible (bound q.1.1.n) q.1.2.noteAct.bal q.1.2.noteAct.ref choice.debit &&
          spendAdmissible (bound q.1.1.n) q.1.2.balOther q.1.2.refOther choice.debit))
      E1 encBool := by
    have hdeb := encChallengeChoice_debit_polyTime hch1
    have hok1 : ComputableInPolyTime
        (fun q : (WordSimChalArgs × WordSimChalState) × List Bool =>
          spendAdmissible (bound q.1.1.n) q.1.2.noteAct.bal q.1.2.noteAct.ref
            (challengeChoiceDecoder.decode q.2).debit)
        E1 encBool :=
      computableInPolyTime_spendAdmissible (hbound.comp hn1)
        (by dsimp only [E1, E0]; fun_prop) (by dsimp only [E1, E0]; fun_prop) hdeb
    have hok2 : ComputableInPolyTime
        (fun q : (WordSimChalArgs × WordSimChalState) × List Bool =>
          spendAdmissible (bound q.1.1.n) q.1.2.balOther q.1.2.refOther
            (challengeChoiceDecoder.decode q.2).debit)
        E1 encBool :=
      computableInPolyTime_spendAdmissible (hbound.comp hn1)
        (by dsimp only [E1, E0]; fun_prop) (by dsimp only [E1, E0]; fun_prop) hdeb
    exact ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.bool_and.comp (hok1.prod hok2))
  have hdone1 : ComputableInPolyTime
      (fun q : (WordSimChalArgs × WordSimChalState) × List Bool =>
        let dummyMsg : CommitMsg (List Bool) (List Bool) := ⟨q.1.1.dummyNf, q.1.2.ctx, 0⟩
        (Sum.inr ⟨dummyMsg, dummyMsg, .done false⟩ : WordSimChalState ⊕ WordPauseResult))
      E1 EOut := by
    have hdm : ComputableInPolyTime
        (fun q : (WordSimChalArgs × WordSimChalState) × List Bool =>
          (⟨q.1.1.dummyNf, q.1.2.ctx, 0⟩ : CommitMsg (List Bool) (List Bool)))
        E1 encCommitMsg := by
      dsimp only [E1, E0]
      exact encCommitMsg_mk_polyTime (by fun_prop) (by fun_prop) (.const 0)
    have hres := encWordPauseResult_mk_polyTime hdm hdm
      (encWordSimContinuation_done_polyTime (.const false))
    exact (ComputableInPolyTime.sumInr encWordSimChalState encWordPauseResult).comp hres
  have hnf : IsPPTOn E1 encBits fun q => nfGen q.1.1.n :=
    hnfGen.preprocess hn1
  have hch2 : ComputableInPolyTime
      (fun r : ((WordSimChalArgs × WordSimChalState) × List Bool) × List Bool =>
        challengeChoiceDecoder.decode r.1.2) E2 encChallengeChoice :=
    hch1.comp (ComputableInPolyTime.fst E1 encBits)
  have hidxEq : ComputableInPolyTime
      (fun r : ((WordSimChalArgs × WordSimChalState) × List Bool) × List Bool =>
        decide (2 + preRounds r.1.1.1.n + r.1.1.2.j = r.1.1.1.cutoff)) E2 encBool := by
    have hn2 : ComputableInPolyTime
        (fun r : ((WordSimChalArgs × WordSimChalState) × List Bool) × List Bool => r.1.1.1.n)
        E2 encUnary := by
      dsimp only [E2, E1, E0]; fun_prop
    have hj2 : ComputableInPolyTime
        (fun r : ((WordSimChalArgs × WordSimChalState) × List Bool) × List Bool => r.1.1.2.j)
        E2 encUnary := by
      dsimp only [E2, E1, E0]; fun_prop
    have hcut2 : ComputableInPolyTime
        (fun r : ((WordSimChalArgs × WordSimChalState) × List Bool) × List Bool =>
          r.1.1.1.cutoff) E2 encUnary := by
      dsimp only [E2, E1, E0]; fun_prop
    have hidx := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (.const 2) (hpreRounds.comp hn2)) hj2
    exact ComputableInPolyTime.unary_eq' hidx hcut2
  have hchalRes : ComputableInPolyTime
      (fun r : ((WordSimChalArgs × WordSimChalState) × List Bool) × List Bool =>
        let cs := r.1.1.2
        let choice := challengeChoiceDecoder.decode r.1.2
        let tPrime := cs.noteAct.bal + cs.noteAct.ref - choice.debit
        (Sum.inr ⟨⟨r.2, cs.ctx, tPrime⟩, ⟨r.1.1.1.dummyNf, cs.ctx, 0⟩,
          .chal ⟨cs.pk, cs.ctx, cs.noteAct, cs.balOther, cs.refOther, choice.st, choice.debit,
            r.2, tPrime, cs.j⟩⟩ : WordSimChalState ⊕ WordPauseResult))
      E2 EOut := by
    let E2' := encPair (encPair (encPair encWordSimChalArgs encWordSimChalState) encBits) encBits
    change ComputableInPolyTime _ E2' EOut
    dsimp only [E2, E1, E0] at hch2
    have hpk : ComputableInPolyTime
        (fun r : ((WordSimChalArgs × WordSimChalState) × List Bool) × List Bool => r.1.1.2.pk)
        E2' encBits := by fun_prop
    have hctx : ComputableInPolyTime
        (fun r : ((WordSimChalArgs × WordSimChalState) × List Bool) × List Bool => r.1.1.2.ctx)
        E2' encBits := by fun_prop
    have hnAct : ComputableInPolyTime
        (fun r : ((WordSimChalArgs × WordSimChalState) × List Bool) × List Bool =>
          r.1.1.2.noteAct) E2' encSimNote := by fun_prop
    have hbalAct : ComputableInPolyTime
        (fun r : ((WordSimChalArgs × WordSimChalState) × List Bool) × List Bool =>
          r.1.1.2.noteAct.bal) E2' encNat := by fun_prop
    have hrefAct : ComputableInPolyTime
        (fun r : ((WordSimChalArgs × WordSimChalState) × List Bool) × List Bool =>
          r.1.1.2.noteAct.ref) E2' encNat := by fun_prop
    have hbO : ComputableInPolyTime
        (fun r : ((WordSimChalArgs × WordSimChalState) × List Bool) × List Bool =>
          r.1.1.2.balOther) E2' encNat := by fun_prop
    have hrO : ComputableInPolyTime
        (fun r : ((WordSimChalArgs × WordSimChalState) × List Bool) × List Bool =>
          r.1.1.2.refOther) E2' encNat := by fun_prop
    have hj : ComputableInPolyTime
        (fun r : ((WordSimChalArgs × WordSimChalState) × List Bool) × List Bool => r.1.1.2.j)
        E2' encUnary := by fun_prop
    have hnfP : ComputableInPolyTime
        (fun r : ((WordSimChalArgs × WordSimChalState) × List Bool) × List Bool => r.2)
        E2' encBits := ComputableInPolyTime.snd _ _
    have hdnf : ComputableInPolyTime
        (fun r : ((WordSimChalArgs × WordSimChalState) × List Bool) × List Bool => r.1.1.1.dummyNf)
        E2' encBits := by fun_prop
    have hst : ComputableInPolyTime
        (fun r : ((WordSimChalArgs × WordSimChalState) × List Bool) × List Bool =>
          (challengeChoiceDecoder.decode r.1.2).st) E2' encBits :=
      encChallengeChoice_st_polyTime hch2
    have hdeb : ComputableInPolyTime
        (fun r : ((WordSimChalArgs × WordSimChalState) × List Bool) × List Bool =>
          (challengeChoiceDecoder.decode r.1.2).debit) E2' encNat :=
      encChallengeChoice_debit_polyTime hch2
    have htP := ComputableInPolyTime.binary_sub'
      (ComputableInPolyTime.binary_add' hbalAct hrefAct) hdeb
    have hmReal := encCommitMsg_mk_polyTime hnfP hctx htP
    have hmDummy := encCommitMsg_mk_polyTime hdnf hctx (.const 0)
    have hcont := encWordSimContinuation_chal_polyTime hpk hctx hnAct hbO hrO hst hdeb hnfP htP hj
    exact (ComputableInPolyTime.sumInr encWordSimChalState encWordPauseResult).comp
      (encWordPauseResult_mk_polyTime hmReal hmDummy hcont)
  have hr : IsPPTOn E2 encBits fun r => Com.openSample r.1.1.1.n :=
    Com.openSample_ppt.preprocess (by dsimp only [E2, E1, E0]; fun_prop)
  have hafter : IsPPTOn E3 (encOption encWordSimChalState) fun s =>
      simChalStepAfterOpen preRounds Com tag S bound sys adv
        ⟨s.1.1.1.1, s.1.1.1.2, challengeChoiceDecoder.decode s.1.1.2, s.1.2, s.2⟩ := by
    refine (isPPTOn_simChalStepAfterOpen preRounds hpreRounds Com tag htag S bound hbound sys
      adv hadv).preprocess ?_
    dsimp only [E3, E2, E1, E0]
    exact encWordSimChalCtx_mk_polyTime (by fun_prop) (by fun_prop)
      (challengeChoiceDecoder.computableInPolyTime.comp (by fun_prop))
      (by fun_prop) (by fun_prop)
  let doneFn
      (s : (((WordSimChalArgs × WordSimChalState) × List Bool) × List Bool) × List Bool) :
      WordSimChalState ⊕ WordPauseResult :=
    let dm : CommitMsg (List Bool) (List Bool) := ⟨s.1.1.1.1.dummyNf, s.1.1.1.2.ctx, 0⟩
    .inr ⟨dm, dm, .done false⟩
  let optBody
      (s : (((WordSimChalArgs × WordSimChalState) × List Bool) × List Bool) × List Bool) :
      ProbComp (WordSimChalState ⊕ WordPauseResult) := do
    let next? ← simChalStepAfterOpen preRounds Com tag S bound sys adv
      ⟨s.1.1.1.1, s.1.1.1.2, challengeChoiceDecoder.decode s.1.1.2, s.1.2, s.2⟩
    pure (next?.elim (doneFn s) .inl)
  have hopt : IsPPTOn E3 EOut optBody := by
    have hdone3 : ComputableInPolyTime doneFn E3 EOut :=
      (hdone1.comp (ComputableInPolyTime.fst E1 encBits)).comp (ComputableInPolyTime.fst E2 encBits)
    have hbranch := isPPTOn_optionPairBranch defaultSimChalState
      (someFn := fun (q : (((((WordSimChalArgs × WordSimChalState) × List Bool) × List Bool) ×
          List Bool) × Option WordSimChalState) × WordSimChalState) => pure (Sum.inl q.2))
      (noneFn := fun p => pure (doneFn p.1))
      ((ComputableInPolyTime.sumInl encWordSimChalState encWordPauseResult).comp
        (ComputableInPolyTime.snd _ _)).isPPTOn
      (hdone3.comp (ComputableInPolyTime.fst _ _)).isPPTOn
      (fun s next? => pure (next?.elim (doneFn s) .inl))
      (fun _ => rfl) (fun _ _ => rfl)
    exact (IsPPTOn.bind_pair hafter hbranch).congr fun s => rfl
  have helse2 := IsPPTOn.bind_pair hr hopt
  have hif2 := IsPPTOn.cond hidxEq hchalRes.isPPTOn helse2
  have hif1 := IsPPTOn.cond hcond1 hdone1.isPPTOn (IsPPTOn.bind_pair hnf hif2)
  exact (IsPPTOn.bind_pair hchoice hif1).congr fun p => by
    dsimp only [optBody, doneFn, chalPauseStepBody]
    simp only [ProbComp.eval_bind, apply_ite ProbComp.eval, decide_eq_true_eq]
    congr 1; funext choiceWord
    split_ifs <;> try rfl
    congr 1; funext nfPrime
    congr 1; funext rPrime
    congr 1; funext next?
    cases next? <;> rfl

private def defaultPauseResult : WordPauseResult :=
  ⟨⟨[], [], 0⟩, ⟨[], [], 0⟩, .done false⟩

/-- Iteration step of `runChalPauseWord` on `WordSimChalState ⊕ WordPauseResult`. -/
noncomputable def chalPauseStepWord (preRounds : ℕ → ℕ)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (a : WordSimChalArgs) :
    WordSimChalState ⊕ WordPauseResult → ProbComp (WordSimChalState ⊕ WordPauseResult)
  | .inl cs => chalPauseStepBody preRounds Com tag S bound sys nfGen adv a cs
  | .inr res => return .inr res

private theorem isPPTOn_chalPauseStepWord (preRounds : ℕ → ℕ)
    (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encNat)) encBits)
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (sys : WordProverSystem) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsPPTOn (encPair encWordSimChalArgs (encSum encWordSimChalState encWordPauseResult))
      (encSum encWordSimChalState encWordPauseResult)
      (fun p => chalPauseStepWord preRounds Com tag S bound sys nfGen adv p.1 p.2) :=
  isPPTOn_sumPairBranch defaultSimChalState defaultPauseResult
    (inlFn := fun p => chalPauseStepBody preRounds Com tag S bound sys nfGen adv p.1 p.2)
    (inrFn := fun p => pure (.inr p.2))
    (isPPTOn_chalPauseStepBody preRounds hpreRounds Com tag htag S bound hbound sys nfGen hnfGen
      adv hadv)
    ((ComputableInPolyTime.sumInr encWordSimChalState encWordPauseResult).comp
      (ComputableInPolyTime.snd _ _)).isPPTOn
    (chalPauseStepWord preRounds Com tag S bound sys nfGen adv)
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- Standalone word-level pause prefix through the challenge spend loop, matching
`Unlinkability.challengeLoopPause`. -/
noncomputable def runChalPauseWord (preRounds : ℕ → ℕ)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (a : WordSimChalArgs) : ProbComp WordPauseResult := do
  let s ← OracleComp.iterate a.rem
    (chalPauseStepWord preRounds Com tag S bound sys nfGen adv a) (.inl a.init)
  match s with
  | .inr res => return res
  | .inl cs =>
    let g ← adv.guess a.n cs.st
    let dummyMsg : CommitMsg (List Bool) (List Bool) := ⟨a.dummyNf, cs.ctx, 0⟩
    return ⟨dummyMsg, dummyMsg, .done g⟩

private def simPauseResMax (pkLen ctxLen nfCap noteMax balCap refCap stMax roundMax : ℕ) :
    ℕ :=
  12 * ctxLen + 4 * pkLen + 12 * nfCap + 6 * noteMax + 8 * balCap + 2 * refCap +
    2 * stMax + roundMax + 80

private theorem simPause_dummyMsg_le {dummyNf ctx ctxInit : List Bool} {nfCap : ℕ}
    (hctx : ctx.length = ctxInit.length) (hdn : dummyNf.length ≤ nfCap) :
    (encCommitMsg ⟨dummyNf, ctx, 0⟩).length ≤ 2 * nfCap + 2 * ctxInit.length + 4 := by
  have h1 := length_encCommitMsg_le dummyNf ctx 0
  have h0 : (encNat 0).length = 0 := by simp [encNat_apply]
  omega

private theorem simPause_realMsg_le {nfPrime ctx ctxInit : List Bool}
    {tPrime nfCap bndBitsL : ℕ}
    (hctx : ctx.length = ctxInit.length) (hnfP : nfPrime.length ≤ nfCap)
    (htP : (encNat tPrime).length ≤ bndBitsL) :
    (encCommitMsg ⟨nfPrime, ctx, tPrime⟩).length ≤
      2 * nfCap + 2 * ctxInit.length + bndBitsL + 3 := by
  have h1 := length_encCommitMsg_le nfPrime ctx tPrime
  omega

private theorem encWordPauseResult_done_false_le {dummyNf ctx pk ctxInit : List Bool}
    {nfCap noteMax balCap refCap stMax roundMax : ℕ}
    (hctx : ctx.length = ctxInit.length) (hdn : dummyNf.length ≤ nfCap) :
    (encWordPauseResult ⟨⟨dummyNf, ctx, 0⟩, ⟨dummyNf, ctx, 0⟩, .done false⟩).length ≤
      simPauseResMax pk.length ctxInit.length nfCap noteMax balCap refCap stMax roundMax := by
  have hdm := simPause_dummyMsg_le hctx hdn
  have htot := length_encWordPauseResult_le ⟨dummyNf, ctx, 0⟩ ⟨dummyNf, ctx, 0⟩ (.done false)
  have hdl := length_encWordSimContinuation_done_le false
  dsimp only [simPauseResMax]
  omega

private theorem simPause_choice_bounds
    {cnf dnf cb db cg dg n nfCap bal ref debit roundIdx roundMax idx rem initStLen
      stepMax : ℕ}
    {nfPrime st choiceSt : List Bool} {bound : ℕ → ℕ}
    (hnfPLen_raw : nfPrime.length ≤ cnf * ((encUnary n).length + 1) ^ dnf)
    (hnfL_le : cnf * (n + 1) ^ dnf ≤ nfCap)
    (hbnd_raw : (encNat (bound n)).length ≤ cb * ((encUnary n).length + 1) ^ db)
    (hok : spendAdmissible (bound n) bal ref debit = true)
    (hchg_raw : choiceSt.length ≤ st.length + cg * (n + roundIdx + 1) ^ dg)
    (hround : roundIdx ≤ roundMax) (hidx : idx < rem)
    (hst : st.length ≤ initStLen + idx * stepMax)
    (hstep : cg * (n + roundMax + 1) ^ dg ≤ stepMax) :
    nfPrime.length ≤ nfCap ∧
    (encNat (bal + ref - debit)).length ≤ cb * (n + 1) ^ db ∧
    (encNat debit).length ≤ cb * (n + 1) ^ db ∧
    choiceSt.length ≤ initStLen + rem * stepMax := by
  simp only [encUnary_apply, List.length_replicate] at hnfPLen_raw hbnd_raw
  simp only [spendAdmissible, decide_eq_true_eq] at hok
  have hchg' : choiceSt.length ≤ st.length + stepMax :=
    (hchg_raw.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left cg (Nat.pow_le_pow_left (by omega) dg)) _)).trans
      (Nat.add_le_add_left hstep _)
  have hrem : (idx + 1) * stepMax ≤ rem * stepMax := Nat.mul_le_mul_right _ hidx
  have hst' : choiceSt.length ≤ initStLen + rem * stepMax := by
    calc choiceSt.length
        ≤ initStLen + idx * stepMax + stepMax := by omega
      _ = initStLen + (idx + 1) * stepMax := by rw [Nat.succ_mul]; omega
      _ ≤ initStLen + rem * stepMax := Nat.add_le_add_left hrem _
  exact ⟨hnfPLen_raw.trans hnfL_le, (length_encNat_mono hok.2.2.le).trans hbnd_raw,
    (length_encNat_mono hok.1.le).trans hbnd_raw, hst'⟩

private theorem isPPTOn_runChalPauseWord (preRounds : ℕ → ℕ)
    (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encNat)) encBits)
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (sys : WordProverSystem) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsPPTOn encWordSimChalArgs encWordPauseResult
      (runChalPauseWord preRounds Com tag S bound sys nfGen adv) := by
  obtain ⟨cnf, dnf, hnfLen⟩ := hnfGen.length_le
  obtain ⟨copen, dopen, hopenLen⟩ := Com.openSample_ppt.length_le
  obtain ⟨cb, db, hbLen⟩ := hbound.polyBounded_length.exists_le
  obtain ⟨ceval, deval, hevalLen⟩ := Com.eval_polyTime.polyBounded_length.exists_le
  obtain ⟨cpi, dpi, hpiLen⟩ := sys.simulate_ppt.length_le
  obtain ⟨cg, dg, _, _, hchgGrow, hfinGrow⟩ := hadv.exists_state_growth
  let nfCap := simChalNfCap cnf dnf
  let balCap := simChalBalCap cb db
  let refCap := simChalRefCap cb db
  let jMax : WordSimChalArgs → ℕ := fun a => a.init.j + a.rem
  let stepMax := simChalStepMax cnf dnf copen dopen cb db ceval deval cpi dpi cg dg
  let stMax := simChalStMax cnf dnf copen dopen cb db ceval deval cpi dpi cg dg
  let noteMax := simChalNoteMax cnf dnf cb db
  let stateSize : WordSimChalArgs → ℕ := fun a =>
    2 * a.init.pk.length + 2 * a.init.ctx.length + 2 * noteMax a +
      2 * balCap a + 2 * refCap a + 2 * stMax a + jMax a + 7
  let pauseResSize : WordSimChalArgs → ℕ := fun a =>
    simPauseResMax a.init.pk.length a.init.ctx.length (nfCap a) (noteMax a)
      (balCap a) (refCap a) (stMax a) (jMax a)
  let sumSize : WordSimChalArgs → ℕ := fun a => max (stateSize a) (pauseResSize a) + 1
  let inv : WordSimChalArgs → ℕ → WordSimChalState ⊕ WordPauseResult → Prop := fun a idx s =>
    match s with
    | .inr res => (encWordPauseResult res).length ≤ pauseResSize a
    | .inl cs =>
      cs.pk = a.init.pk ∧ cs.ctx = a.init.ctx ∧ cs.j = a.init.j + idx ∧
        cs.noteAct.nf.length ≤ nfCap a ∧ (encNat cs.noteAct.bal).length ≤ balCap a ∧
        (encNat cs.noteAct.ref).length ≤ refCap a ∧
        (encNat cs.balOther).length ≤ balCap a ∧ (encNat cs.refOther).length ≤ refCap a ∧
        cs.st.length ≤ a.init.st.length + idx * stepMax a
  have hcount : ComputableInPolyTime (fun a : WordSimChalArgs => a.rem)
      encWordSimChalArgs encUnary := by fun_prop
  have hinit : ComputableInPolyTime (fun a : WordSimChalArgs => (Sum.inl a.init :
      WordSimChalState ⊕ WordPauseResult))
      encWordSimChalArgs (encSum encWordSimChalState encWordPauseResult) :=
    (ComputableInPolyTime.sumInl encWordSimChalState encWordPauseResult).comp (by fun_prop)
  have hstep := isPPTOn_chalPauseStepWord preRounds hpreRounds Com tag htag S bound hbound
    sys nfGen hnfGen adv hadv
  have hbase : ∀ a, inv a 0 (.inl a.init) := by
    intro a
    refine ⟨rfl, rfl, (Nat.add_zero _).symm, ?_, ?_, ?_, ?_, ?_, by simp⟩
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
  have hpreserve : ∀ a idx s, idx < a.rem → inv a idx s →
      ∀ next ∈ (ProbComp.eval
        (chalPauseStepWord preRounds Com tag S bound sys nfGen adv a s)).support,
        inv a (idx + 1) next := by
    intro a idx s hidx hs next hnext
    cases s with
    | inr res =>
      simp only [chalPauseStepWord, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hnext
      subst hnext
      exact hs
    | inl cs =>
      rcases hs with ⟨hpk, hctx, hj, hnf, hbal, href, hbalO, hrefO, hst⟩
      simp only [chalPauseStepWord, chalPauseStepBody, ProbComp.eval_bind,
        PMF.mem_support_bind_iff] at hnext
      rcases hnext with ⟨choiceWord, hchW, hnext⟩
      set choice := challengeChoiceDecoder.decode choiceWord
      have hbndLen : (encNat (bound a.n)).length ≤ cb * (a.n + 1) ^ db := by
        simpa only [encUnary_apply, List.length_replicate] using hbLen a.n
      have hdn : a.dummyNf.length ≤ nfCap a := (le_max_right _ _).trans (le_max_left _ _)
      have hctxL : cs.ctx.length = a.init.ctx.length := congrArg List.length hctx
      by_cases hguard : spendAdmissible (bound a.n) cs.noteAct.bal cs.noteAct.ref choice.debit &&
          spendAdmissible (bound a.n) cs.balOther cs.refOther choice.debit
      · simp only [hguard, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
          PMF.mem_support_bind_iff] at hnext
        rcases hnext with ⟨nfPrime, hnfP, hnext⟩
        have hokAct :
            spendAdmissible (bound a.n) cs.noteAct.bal cs.noteAct.ref choice.debit = true :=
          ((Bool.and_eq_true _ _).mp hguard).1
        have hokOth :
            spendAdmissible (bound a.n) cs.balOther cs.refOther choice.debit = true :=
          ((Bool.and_eq_true _ _).mp hguard).2
        simp only [spendAdmissible, decide_eq_true_eq] at hokOth
        have hpkL : cs.pk.length = a.init.pk.length := congrArg List.length hpk
        have hjLt : cs.j ≤ jMax a := by dsimp only [jMax]; omega
        have hnfCapLe : cnf * (a.n + 1) ^ dnf ≤ nfCap a := le_max_right _ _
        obtain ⟨hnfPLen, htPLen, hdebLen, hchSt_raw⟩ := simPause_choice_bounds
          (hnfLen a.n nfPrime hnfP) hnfCapLe (hbLen a.n) hokAct
          (hchgGrow a.n cs.j cs.st choiceWord hchW) hjLt hidx hst
          (by dsimp only [stepMax, simChalStepMax, simStepMax, jMax]; omega)
        simp only [encBits_apply] at hnfPLen
        by_cases hcut : 2 + preRounds a.n + cs.j = a.cutoff
        · simp only [hcut, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hnext
          subst hnext
          have hdmLe := simPause_dummyMsg_le hctxL hdn
          have hrealLe := simPause_realMsg_le hctxL hnfPLen htPLen
          have hsnLen : (encSimNote cs.noteAct).length ≤ noteMax a := by
            simp only [encSimNote_apply, length_encPair, encBits_apply]
            dsimp only [nfCap, balCap, refCap] at hnf hbal href
            dsimp only [noteMax, simChalNoteMax, simNoteMax]
            omega
          have hbb : cb * (a.n + 1) ^ db ≤ balCap a := le_max_right _ _
          have hchSt : choice.st.length ≤ stMax a := by
            dsimp only [stMax, simChalStMax]; exact hchSt_raw
          have hcLen := length_encWordSimContinuation_chal_le cs.pk cs.ctx cs.noteAct
            cs.balOther cs.refOther choice.st choice.debit nfPrime
            (cs.noteAct.bal + cs.noteAct.ref - choice.debit) cs.j
          have htot := length_encWordPauseResult_le
            ⟨nfPrime, cs.ctx, cs.noteAct.bal + cs.noteAct.ref - choice.debit⟩
            ⟨a.dummyNf, cs.ctx, 0⟩
            (.chal ⟨cs.pk, cs.ctx, cs.noteAct, cs.balOther, cs.refOther, choice.st, choice.debit,
              nfPrime, (cs.noteAct.bal + cs.noteAct.ref - choice.debit), cs.j⟩)
          dsimp only [inv, pauseResSize, simPauseResMax]
          omega
        · simp only [hcut, ↓reduceIte, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hnext
          rcases hnext with ⟨rPrime, hrP, next?, hnext?, hmatch⟩
          cases next? with
          | none =>
            simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmatch
            subst hmatch
            exact encWordPauseResult_done_false_le hctxL hdn
          | some nextSt =>
            simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmatch
            subst hmatch
            obtain ⟨pi, rawResp, hpi, hraw, hrefNew, rfl⟩ :=
              mem_support_simChalStepAfterOpen_some preRounds Com tag S bound sys adv _ _ hnext?
            let mPrime : List Bool := encCommitMsg
              (if 2 + preRounds a.n + cs.j < a.cutoff then ⟨a.dummyNf, cs.ctx, 0⟩
              else ⟨nfPrime, cs.ctx, cs.noteAct.bal + cs.noteAct.ref - choice.debit⟩)
            let cPrime := Com.eval a.n a.ck mPrime rPrime
            obtain ⟨href_raw, hstNext⟩ := simStep_iteCommit_bounds
              (2 + preRounds a.n + cs.j < a.cutoff)
              (hopenLen a.n rPrime hrP) le_rfl (hbLen a.n) hrefNew hdn hnfPLen htPLen hdebLen
              rfl (congrArg List.length hpk) hctxL hnf (by omega) hst
              (hevalLen (a.n, a.ck, mPrime, rPrime)) (hpiLen _ pi hpi)
              (hchgGrow a.n cs.j cs.st choiceWord hchW)
              (hfinGrow a.n cs.j choice.st cs.noteAct.nf choice.debit cPrime pi rawResp hraw)
            have hrefLen' : (encNat (spendRespDecoder.decode rawResp).refund).length ≤ refCap a :=
              href_raw.trans (le_max_right _ _)
            have hbalOLen :
                (encNat (cs.balOther + cs.refOther - choice.debit)).length ≤ balCap a :=
              ((length_encNat_mono hokOth.2.2.le).trans hbndLen).trans (le_max_right _ _)
            exact ⟨hpk, hctx, by rw [hj, Nat.add_assoc], hnfPLen, htPLen.trans (le_max_right _ _),
              hrefLen', hbalOLen, hrefLen', hstNext⟩
      · have hgF : (spendAdmissible (bound a.n) cs.noteAct.bal cs.noteAct.ref choice.debit &&
            spendAdmissible (bound a.n) cs.balOther cs.refOther choice.debit) = false :=
          Bool.eq_false_iff.mpr hguard
        simp only [hgF, Bool.not_false, ↓reduceIte, ProbComp.eval_pure,
          PMF.mem_support_pure_iff] at hnext
        subst hnext
        exact encWordPauseResult_done_false_le hctxL hdn
  have hsize : PolyBounded (fun a => (encWordSimChalArgs a).length) sumSize := by
    obtain ⟨_, hbalCapP, hrefCapP, hnoteMaxP, hstMaxP⟩ :=
      computableInPolyTime_simChalCaps cnf dnf copen dopen cb db ceval deval cpi dpi cg dg
    have hnfCapP : ComputableInPolyTime nfCap encWordSimChalArgs encUnary :=
      (computableInPolyTime_simChalCaps cnf dnf copen dopen cb db ceval deval cpi dpi cg dg).1
    have hpoly : ComputableInPolyTime sumSize encWordSimChalArgs encUnary := by
      dsimp only [sumSize, stateSize, pauseResSize, simPauseResMax, jMax]
      fun_prop
    exact hpoly.polyBounded
  have hboundInv : ∀ a idx s, idx ≤ a.rem → inv a idx s →
      (encSum encWordSimChalState encWordPauseResult s).length ≤ sumSize a := by
    intro a idx s hidx hs
    rw [length_encSum]
    cases s with
    | inr res =>
      dsimp only [Sum.elim, sumSize]
      have : (encWordPauseResult res).length ≤ pauseResSize a := hs
      omega
    | inl cs =>
      rcases hs with ⟨hpk, hctx, hj, hnf, hbal, href, hbalO, hrefO, hst⟩
      have hsn : (encSimNote cs.noteAct).length ≤ noteMax a := by
        simp only [encSimNote_apply, length_encPair, encBits_apply]
        dsimp only [nfCap, balCap, refCap] at hnf hbal href
        dsimp only [noteMax, simChalNoteMax, simNoteMax]
        omega
      have hcs : (encWordSimChalState cs).length ≤ stateSize a := by
        simp only [encWordSimChalState_apply, length_encPair, encBits_apply, encUnary_apply,
          List.length_replicate]
        have hj' : cs.j ≤ jMax a := by dsimp only [jMax]; omega
        have hst' : cs.st.length ≤ stMax a :=
          hst.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hidx) _)
        rw [hpk, hctx]
        dsimp only [stateSize]
        omega
      dsimp only [Sum.elim, sumSize]
      omega
  have hloop := (IsPPTOn.iterateWith_spec hcount hinit hstep inv hbase hpreserve hsize hboundInv).1
  have htail : IsPPTOn (encPair encWordSimChalArgs (encSum encWordSimChalState encWordPauseResult))
      encWordPauseResult (fun p =>
        match p.2 with
        | .inr res => pure res
        | .inl cs => do
          let g ← adv.guess p.1.n cs.st
          let dummyMsg : CommitMsg (List Bool) (List Bool) := ⟨p.1.dummyNf, cs.ctx, 0⟩
          return ⟨dummyMsg, dummyMsg, .done g⟩) := by
    let ELeft := encPair encWordSimChalArgs encWordSimChalState
    have hguess : IsPPTOn ELeft encBool fun q => adv.guess q.1.n q.2.st :=
      hadv.guess.preprocess
        (show ComputableInPolyTime
            (fun q : WordSimChalArgs × WordSimChalState => (q.1.n, q.2.st))
            ELeft (encPair encUnary encBits) by
          dsimp only [ELeft]; fun_prop)
    have hmk : ComputableInPolyTime
        (fun r : (WordSimChalArgs × WordSimChalState) × Bool =>
          let dummyMsg : CommitMsg (List Bool) (List Bool) := ⟨r.1.1.dummyNf, r.1.2.ctx, 0⟩
          (⟨dummyMsg, dummyMsg, .done r.2⟩ : WordPauseResult))
        (encPair ELeft encBool) encWordPauseResult := by
      have hd : ComputableInPolyTime
          (fun r : (WordSimChalArgs × WordSimChalState) × Bool =>
            (⟨r.1.1.dummyNf, r.1.2.ctx, 0⟩ : CommitMsg (List Bool) (List Bool)))
          (encPair ELeft encBool) encCommitMsg := by
        dsimp only [ELeft]
        exact encCommitMsg_mk_polyTime (by fun_prop) (by fun_prop) (.const 0)
      exact encWordPauseResult_mk_polyTime hd hd
        (encWordSimContinuation_done_polyTime (by fun_prop))
    exact isPPTOn_sumPairBranch defaultSimChalState defaultPauseResult
      (inlFn := fun p : WordSimChalArgs × WordSimChalState => do
        let g ← adv.guess p.1.n p.2.st
        let dummyMsg : CommitMsg (List Bool) (List Bool) := ⟨p.1.dummyNf, p.2.ctx, 0⟩
        return ⟨dummyMsg, dummyMsg, .done g⟩)
      (inrFn := fun p : WordSimChalArgs × WordPauseResult => pure p.2)
      (hguess.bind_with hmk.isPPTOn)
      (ComputableInPolyTime.snd _ _).isPPTOn
      (fun (a : WordSimChalArgs) (s : WordSimChalState ⊕ WordPauseResult) => match s with
        | .inr res => pure res
        | .inl cs => do
          let g ← adv.guess a.n cs.st
          let dummyMsg : CommitMsg (List Bool) (List Bool) := ⟨a.dummyNf, cs.ctx, 0⟩
          return ⟨dummyMsg, dummyMsg, .done g⟩)
      (fun _ _ => rfl) (fun _ _ => rfl)
  exact hloop.bind_with htail

private theorem chalPauseStepWord_eq (preRounds : ℕ → ℕ)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (a b : WordSimChalArgs) (hn : a.n = b.n) (hck : a.ck = b.ck)
    (hdnf : a.dummyNf = b.dummyNf) (hcut : a.cutoff = b.cutoff) :
    chalPauseStepWord preRounds Com tag S bound sys nfGen adv a =
      chalPauseStepWord preRounds Com tag S bound sys nfGen adv b := by
  funext s
  cases s with
  | inr res => rfl
  | inl cs =>
    simp only [chalPauseStepWord, chalPauseStepBody, simChalStepAfterOpen, hn, hck, hdnf, hcut]

private theorem run_chalPauseIterate_eq (preRounds challengeSpends : ℕ → ℕ)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (n : ℕ) (ck dummyNf pk ctx : List Bool) (cutoff rem : ℕ)
    (hrem : rem ≤ challengeSpends n) (noteAct : SimNote (List Bool))
    (balOther refOther : ℕ) (st : List Bool) :
    (ProbComp.eval do
      let s ← OracleComp.iterate rem
        (chalPauseStepWord preRounds Com tag S bound sys nfGen adv
          ⟨n, ck, dummyNf, cutoff, rem,
            ⟨pk, ctx, noteAct, balOther, refOther, st, challengeSpends n - rem⟩⟩)
        (.inl ⟨pk, ctx, noteAct, balOther, refOther, st, challengeSpends n - rem⟩)
      match s with
      | .inr res => return res
      | .inl cs =>
        let g ← adv.guess n cs.st
        let dummyMsg : CommitMsg (List Bool) (List Bool) := ⟨dummyNf, cs.ctx, 0⟩
        return ⟨dummyMsg, dummyMsg, .done g⟩).map
        (WordPauseResult.toTyped (preRounds n) (challengeSpends n)) =
      ProbComp.eval (challengeLoopPause
        ⟨Com.openingCommitment n, nfGen n, tag n, S.toScheme n, bound n, sys.prover n, ck,
          dummyNf⟩
        (adv.toTyped (preRounds n) (challengeSpends n) n)
        pk ctx cutoff rem hrem noteAct balOther refOther st) := by
  induction rem generalizing noteAct balOther refOther st with
  | zero =>
    simp only [OracleComp.iterate_zero, ProbComp.eval_pure, ProbComp.eval_bind, PMF.pure_bind,
      PMF.map_bind, PMF.pure_map, challengeLoopPause, WordUnlinkAdversary.toTyped,
      WordPauseResult.toTyped, WordSimContinuation.toTyped]
  | succ rem' ih =>
    have hj : challengeSpends n - (rem' + 1) < challengeSpends n := by omega
    simp only [ProbComp.eval_bind]
    rw [OracleComp.iterate_succ_bind]
    simp only [chalPauseStepWord, chalPauseStepBody, ProbComp.eval_bind, PMF.bind_bind,
      PMF.map_bind, challengeLoopPause, WordUnlinkAdversary.toTyped, ProbComp.eval_map,
      PMF.bind_map, Function.comp_def]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun choiceWord _ => ?_
    set choice := challengeChoiceDecoder.decode choiceWord
    by_cases hguard :
        spendAdmissible (bound n) noteAct.bal noteAct.ref choice.debit &&
          spendAdmissible (bound n) balOther refOther choice.debit
    · simp only [hguard, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
        PMF.bind_bind]
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun nfPrime _ => ?_
      by_cases hcut : 2 + preRounds n + (challengeSpends n - (rem' + 1)) = cutoff
      · simp only [hcut, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
        rw [OracleComp.iterate_eq_pure rem'
          (chalPauseStepWord preRounds Com tag S bound sys nfGen adv _) _ rfl]
        simp [WordPauseResult.toTyped, WordSimContinuation.toTyped, hj]
      · simp only [hcut, ↓reduceIte, ProbComp.eval_bind, PMF.bind_bind]
        refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun rPrime _ => ?_
        simp only [simChalStepAfterOpen, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_bind,
          PMF.bind_map, Function.comp_def, WordOpeningCommitment.openingCommitment,
          WordProverSystem.prover]
        refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun pi _ => ?_
        refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun rawResp _ => ?_
        let resp := spendRespDecoder.decode rawResp
        let cPrime := Com.eval n ck (encCommitMsg
          (if 2 + preRounds n + (challengeSpends n - (rem' + 1)) < cutoff then ⟨dummyNf, ctx, 0⟩
          else ⟨nfPrime, ctx, noteAct.bal + noteAct.ref - choice.debit⟩)) rPrime
        by_cases hok : resp.refund < bound n &&
            S.verify pk (tag n cPrime resp.refund) resp.sig
        · dsimp only [resp, cPrime] at hok ⊢
          simp only [hok, WordSignatureScheme.toScheme_verify, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
          have hstepEq :
              chalPauseStepWord preRounds Com tag S bound sys nfGen adv
                  ⟨n, ck, dummyNf, cutoff, rem' + 1,
                    ⟨pk, ctx, noteAct, balOther, refOther, st, challengeSpends n - (rem' + 1)⟩⟩ =
                chalPauseStepWord preRounds Com tag S bound sys nfGen adv
                  ⟨n, ck, dummyNf, cutoff, rem',
                    ⟨pk, ctx, ⟨nfPrime, noteAct.bal + noteAct.ref - choice.debit, resp.refund⟩,
                      balOther + refOther - choice.debit, resp.refund, resp.st,
                      challengeSpends n - rem'⟩⟩ :=
            chalPauseStepWord_eq preRounds Com tag S bound sys nfGen adv _ _ rfl rfl rfl rfl
          have hsub : challengeSpends n - (rem' + 1) + 1 = challengeSpends n - rem' := by omega
          simpa only [hstepEq, hsub, resp, ProbComp.eval_bind, PMF.map_bind, Function.comp_def,
              WordUnlinkAdversary.toTyped, WordOpeningCommitment.openingCommitment,
              WordProverSystem.prover]
            using ih (by omega)
              ⟨nfPrime, noteAct.bal + noteAct.ref - choice.debit, resp.refund⟩
              (balOther + refOther - choice.debit) resp.refund resp.st
        · dsimp only [resp] at hok ⊢
          have hokF : ((spendRespDecoder.decode rawResp).refund < bound n &&
              S.verify pk (tag n cPrime (spendRespDecoder.decode rawResp).refund)
                (spendRespDecoder.decode rawResp).sig) = false := Bool.eq_false_iff.mpr hok
          dsimp only [cPrime] at hokF
          simp only [hokF, WordSignatureScheme.toScheme_verify, Bool.not_false, ↓reduceIte,
            ProbComp.eval_pure, PMF.pure_bind]
          rw [OracleComp.iterate_eq_pure rem'
            (chalPauseStepWord preRounds Com tag S bound sys nfGen adv _) _ rfl]
          simp [WordPauseResult.toTyped, WordSimContinuation.toTyped]
    · have hgF : (spendAdmissible (bound n) noteAct.bal noteAct.ref choice.debit &&
          spendAdmissible (bound n) balOther refOther choice.debit) = false :=
        Bool.eq_false_iff.mpr hguard
      simp only [hgF, Bool.not_false, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
      rw [OracleComp.iterate_eq_pure rem'
        (chalPauseStepWord preRounds Com tag S bound sys nfGen adv _) _ rfl]
      simp [WordPauseResult.toTyped, WordSimContinuation.toTyped]

/-- Step body of `prePauseStepWord` for pausing before pre-challenge slot `a.cutoff`. -/
noncomputable def prePauseStepBody
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (a : WordSimPreArgs) (ps : WordSimPreState) :
    ProbComp (WordSimPreState ⊕ WordPauseResult) := do
  let dummyMsg : CommitMsg (List Bool) (List Bool) := ⟨a.dummyNf, ps.ctx, 0⟩
  let doneFalse : WordSimPreState ⊕ WordPauseResult :=
    .inr ⟨dummyMsg, dummyMsg, .done false⟩
  let choiceWord ← adv.choosePre a.n ps.i ps.st
  let choice := preSpendChoiceDecoder.decode choiceWord
  let noteSel := if choice.client then ps.note1 else ps.note0
  if !spendAdmissible (bound a.n) noteSel.bal noteSel.ref choice.debit then
    return doneFalse
  else
    let nfPrime ← nfGen a.n
    let idx := 2 + ps.i
    let tPrime := noteSel.bal + noteSel.ref - choice.debit
    if idx = a.cutoff then
      return .inr ⟨⟨nfPrime, ps.ctx, tPrime⟩, dummyMsg,
        .pre ⟨a.b, ps.pk, ps.ctx, ps.note0, ps.note1, choice.client, choice.debit, choice.st,
          nfPrime, tPrime, ps.i⟩⟩
    else
      let rPrime ← Com.openSample a.n
      let next? ← simPreStepAfterOpen Com tag S bound sys adv ⟨a, ps, choice, nfPrime, rPrime⟩
      pure (match next? with
      | none => doneFalse
      | some nextSt => .inl nextSt)

private theorem isPPTOn_prePauseStepBody
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encNat)) encBits)
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (sys : WordProverSystem) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsPPTOn (encPair encWordSimPreArgs encWordSimPreState)
      (encSum encWordSimPreState encWordPauseResult)
      (fun p => prePauseStepBody Com tag S bound sys nfGen adv p.1 p.2) := by
  let E0 := encPair encWordSimPreArgs encWordSimPreState
  let E1 := encPair E0 encBits
  let E2 := encPair E1 encBits
  let E3 := encPair E2 encBits
  let EOut := encSum encWordSimPreState encWordPauseResult
  have hchoice : IsPPTOn E0 encBits fun p => adv.choosePre p.1.n p.2.i p.2.st :=
    hadv.choosePre.preprocess
      (show ComputableInPolyTime
          (fun p : WordSimPreArgs × WordSimPreState => (p.1.n, p.2.i, p.2.st))
          E0 (encPair encUnary (encPair encUnary encBits)) by
        dsimp only [E0]; fun_prop)
  have hch1 : ComputableInPolyTime
      (fun q : (WordSimPreArgs × WordSimPreState) × List Bool =>
        preSpendChoiceDecoder.decode q.2) E1 encPreSpendChoice :=
    preSpendChoiceDecoder.computableInPolyTime.comp (ComputableInPolyTime.snd _ _)
  have hn1 : ComputableInPolyTime
      (fun q : (WordSimPreArgs × WordSimPreState) × List Bool => q.1.1.n) E1 encUnary := by
    dsimp only [E1, E0]; fun_prop
  have hcond1 : ComputableInPolyTime
      (fun q : (WordSimPreArgs × WordSimPreState) × List Bool =>
        let choice := preSpendChoiceDecoder.decode q.2
        let noteSel := if choice.client then q.1.2.note1 else q.1.2.note0
        !spendAdmissible (bound q.1.1.n) noteSel.bal noteSel.ref choice.debit) E1 encBool := by
    dsimp only [E1, E0]
    have hnoteSel : ComputableInPolyTime
        (fun q : (WordSimPreArgs × WordSimPreState) × List Bool =>
          let choice := preSpendChoiceDecoder.decode q.2
          if choice.client then q.1.2.note1 else q.1.2.note0) _ encSimNote :=
      ComputableInPolyTime.ite (encPreSpendChoice_client_polyTime hch1)
        (by fun_prop) (by fun_prop)
    exact ComputableInPolyTime.bool_not.comp (computableInPolyTime_spendAdmissible
      (hbound.comp hn1) (encSimNote_bal_polyTime hnoteSel)
      (encSimNote_ref_polyTime hnoteSel) (encPreSpendChoice_debit_polyTime hch1))
  have hdone1 : ComputableInPolyTime
      (fun q : (WordSimPreArgs × WordSimPreState) × List Bool =>
        let dummyMsg : CommitMsg (List Bool) (List Bool) := ⟨q.1.1.dummyNf, q.1.2.ctx, 0⟩
        (Sum.inr ⟨dummyMsg, dummyMsg, .done false⟩ : WordSimPreState ⊕ WordPauseResult))
      E1 EOut := by
    have hdm : ComputableInPolyTime
        (fun q : (WordSimPreArgs × WordSimPreState) × List Bool =>
          (⟨q.1.1.dummyNf, q.1.2.ctx, 0⟩ : CommitMsg (List Bool) (List Bool)))
        E1 encCommitMsg := by
      dsimp only [E1, E0]
      exact encCommitMsg_mk_polyTime (by fun_prop) (by fun_prop) (.const 0)
    have hres := encWordPauseResult_mk_polyTime hdm hdm
      (encWordSimContinuation_done_polyTime (.const false))
    exact (ComputableInPolyTime.sumInr encWordSimPreState encWordPauseResult).comp hres
  have hnf : IsPPTOn E1 encBits fun q => nfGen q.1.1.n :=
    hnfGen.preprocess hn1
  have hch2 : ComputableInPolyTime
      (fun r : ((WordSimPreArgs × WordSimPreState) × List Bool) × List Bool =>
        preSpendChoiceDecoder.decode r.1.2) E2 encPreSpendChoice :=
    hch1.comp (ComputableInPolyTime.fst E1 encBits)
  have hidxEq : ComputableInPolyTime
      (fun r : ((WordSimPreArgs × WordSimPreState) × List Bool) × List Bool =>
        decide (2 + r.1.1.2.i = r.1.1.1.cutoff)) E2 encBool := by
    dsimp only [E2, E1, E0]
    exact ComputableInPolyTime.unary_eq'
      (ComputableInPolyTime.unary_add' (.const 2) (by fun_prop)) (by fun_prop)
  have hpreRes : ComputableInPolyTime
      (fun r : ((WordSimPreArgs × WordSimPreState) × List Bool) × List Bool =>
        let ps := r.1.1.2
        let choice := preSpendChoiceDecoder.decode r.1.2
        let noteSel := if choice.client then ps.note1 else ps.note0
        let tPrime := noteSel.bal + noteSel.ref - choice.debit
        (Sum.inr ⟨⟨r.2, ps.ctx, tPrime⟩, ⟨r.1.1.1.dummyNf, ps.ctx, 0⟩,
          .pre ⟨r.1.1.1.b, ps.pk, ps.ctx, ps.note0, ps.note1, choice.client, choice.debit,
            choice.st, r.2, tPrime, ps.i⟩⟩ : WordSimPreState ⊕ WordPauseResult))
      E2 EOut := by
    let E2' := encPair (encPair (encPair encWordSimPreArgs encWordSimPreState) encBits) encBits
    change ComputableInPolyTime _ E2' EOut
    dsimp only [E2, E1, E0] at hch2
    have hb : ComputableInPolyTime
        (fun r : ((WordSimPreArgs × WordSimPreState) × List Bool) × List Bool => r.1.1.1.b)
        E2' encBool := by fun_prop
    have hpk : ComputableInPolyTime
        (fun r : ((WordSimPreArgs × WordSimPreState) × List Bool) × List Bool => r.1.1.2.pk)
        E2' encBits := by fun_prop
    have hctx : ComputableInPolyTime
        (fun r : ((WordSimPreArgs × WordSimPreState) × List Bool) × List Bool => r.1.1.2.ctx)
        E2' encBits := by fun_prop
    have hn0 : ComputableInPolyTime
        (fun r : ((WordSimPreArgs × WordSimPreState) × List Bool) × List Bool => r.1.1.2.note0)
        E2' encSimNote := by fun_prop
    have hn1' : ComputableInPolyTime
        (fun r : ((WordSimPreArgs × WordSimPreState) × List Bool) × List Bool => r.1.1.2.note1)
        E2' encSimNote := by fun_prop
    have hc : ComputableInPolyTime
        (fun r : ((WordSimPreArgs × WordSimPreState) × List Bool) × List Bool =>
          (preSpendChoiceDecoder.decode r.1.2).client) E2' encBool :=
      encPreSpendChoice_client_polyTime hch2
    have hd : ComputableInPolyTime
        (fun r : ((WordSimPreArgs × WordSimPreState) × List Bool) × List Bool =>
          (preSpendChoiceDecoder.decode r.1.2).debit) E2' encNat :=
      encPreSpendChoice_debit_polyTime hch2
    have hst : ComputableInPolyTime
        (fun r : ((WordSimPreArgs × WordSimPreState) × List Bool) × List Bool =>
          (preSpendChoiceDecoder.decode r.1.2).st) E2' encBits :=
      encPreSpendChoice_st_polyTime hch2
    have hi : ComputableInPolyTime
        (fun r : ((WordSimPreArgs × WordSimPreState) × List Bool) × List Bool => r.1.1.2.i)
        E2' encUnary := by fun_prop
    have hnfP : ComputableInPolyTime
        (fun r : ((WordSimPreArgs × WordSimPreState) × List Bool) × List Bool => r.2)
        E2' encBits := ComputableInPolyTime.snd _ _
    have hdnf : ComputableInPolyTime
        (fun r : ((WordSimPreArgs × WordSimPreState) × List Bool) × List Bool => r.1.1.1.dummyNf)
        E2' encBits := by fun_prop
    have hsel := ComputableInPolyTime.ite hc hn1' hn0
    have htP := ComputableInPolyTime.binary_sub'
      (ComputableInPolyTime.binary_add'
        (encSimNote_bal_polyTime hsel) (encSimNote_ref_polyTime hsel)) hd
    have hmReal := encCommitMsg_mk_polyTime hnfP hctx htP
    have hmDummy := encCommitMsg_mk_polyTime hdnf hctx (.const 0)
    have hcont := encWordSimContinuation_pre_polyTime hb hpk hctx hn0 hn1' hc hd hst hnfP htP hi
    exact (ComputableInPolyTime.sumInr encWordSimPreState encWordPauseResult).comp
      (encWordPauseResult_mk_polyTime hmReal hmDummy hcont)
  have hr : IsPPTOn E2 encBits fun r => Com.openSample r.1.1.1.n :=
    Com.openSample_ppt.preprocess (by dsimp only [E2, E1, E0]; fun_prop)
  have hafter : IsPPTOn E3 (encOption encWordSimPreState) fun s =>
      simPreStepAfterOpen Com tag S bound sys adv
        ⟨s.1.1.1.1, s.1.1.1.2, preSpendChoiceDecoder.decode s.1.1.2, s.1.2, s.2⟩ := by
    refine (isPPTOn_simPreStepAfterOpen Com tag htag S bound hbound sys adv hadv).preprocess ?_
    dsimp only [E3, E2, E1, E0]
    exact encWordSimPreCtx_mk_polyTime (by fun_prop) (by fun_prop)
      (preSpendChoiceDecoder.computableInPolyTime.comp (by fun_prop))
      (by fun_prop) (by fun_prop)
  let doneFn
      (s : (((WordSimPreArgs × WordSimPreState) × List Bool) × List Bool) × List Bool) :
      WordSimPreState ⊕ WordPauseResult :=
    let dm : CommitMsg (List Bool) (List Bool) := ⟨s.1.1.1.1.dummyNf, s.1.1.1.2.ctx, 0⟩
    .inr ⟨dm, dm, .done false⟩
  let optBody
      (s : (((WordSimPreArgs × WordSimPreState) × List Bool) × List Bool) × List Bool) :
      ProbComp (WordSimPreState ⊕ WordPauseResult) := do
    let next? ← simPreStepAfterOpen Com tag S bound sys adv
      ⟨s.1.1.1.1, s.1.1.1.2, preSpendChoiceDecoder.decode s.1.1.2, s.1.2, s.2⟩
    pure (next?.elim (doneFn s) .inl)
  have hopt : IsPPTOn E3 EOut optBody := by
    have hdone3 : ComputableInPolyTime doneFn E3 EOut :=
      (hdone1.comp (ComputableInPolyTime.fst E1 encBits)).comp (ComputableInPolyTime.fst E2 encBits)
    have hbranch := isPPTOn_optionPairBranch defaultSimPreState
      (someFn := fun (q : (((((WordSimPreArgs × WordSimPreState) × List Bool) × List Bool) ×
          List Bool) × Option WordSimPreState) × WordSimPreState) => pure (Sum.inl q.2))
      (noneFn := fun p => pure (doneFn p.1))
      ((ComputableInPolyTime.sumInl encWordSimPreState encWordPauseResult).comp
        (ComputableInPolyTime.snd _ _)).isPPTOn
      (hdone3.comp (ComputableInPolyTime.fst _ _)).isPPTOn
      (fun s next? => pure (next?.elim (doneFn s) .inl))
      (fun _ => rfl) (fun _ _ => rfl)
    exact (IsPPTOn.bind_pair hafter hbranch).congr fun s => rfl
  have helse2 := IsPPTOn.bind_pair hr hopt
  have hif2 := IsPPTOn.cond hidxEq hpreRes.isPPTOn helse2
  have hif1 := IsPPTOn.cond hcond1 hdone1.isPPTOn (IsPPTOn.bind_pair hnf hif2)
  exact (IsPPTOn.bind_pair hchoice hif1).congr fun p => by
    dsimp only [optBody, doneFn, prePauseStepBody]
    simp only [ProbComp.eval_bind, apply_ite ProbComp.eval, decide_eq_true_eq]
    congr 1; funext choiceWord
    split_ifs <;> try rfl
    all_goals
      congr 1; funext nfPrime
      congr 1; funext rPrime
      congr 1; funext next?
      cases next? <;> rfl

/-- Iteration step of `runPrePauseWord` on `WordSimPreState ⊕ WordPauseResult`. -/
noncomputable def prePauseStepWord
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (a : WordSimPreArgs) :
    WordSimPreState ⊕ WordPauseResult → ProbComp (WordSimPreState ⊕ WordPauseResult)
  | .inl ps => prePauseStepBody Com tag S bound sys nfGen adv a ps
  | .inr res => return .inr res

private theorem isPPTOn_prePauseStepWord
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encNat)) encBits)
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (sys : WordProverSystem) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsPPTOn (encPair encWordSimPreArgs (encSum encWordSimPreState encWordPauseResult))
      (encSum encWordSimPreState encWordPauseResult)
      (fun p => prePauseStepWord Com tag S bound sys nfGen adv p.1 p.2) :=
  isPPTOn_sumPairBranch defaultSimPreState defaultPauseResult
    (inlFn := fun p => prePauseStepBody Com tag S bound sys nfGen adv p.1 p.2)
    (inrFn := fun p => pure (.inr p.2))
    (isPPTOn_prePauseStepBody Com tag htag S bound hbound sys nfGen hnfGen adv hadv)
    ((ComputableInPolyTime.sumInr encWordSimPreState encWordPauseResult).comp
      (ComputableInPolyTime.snd _ _)).isPPTOn
    (prePauseStepWord Com tag S bound sys nfGen adv)
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- Standalone word-level pause prefix from the pre-challenge spend loop into `runChalPauseWord`,
matching `Unlinkability.preLoopPause`. -/
noncomputable def runPrePauseWord
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (preRounds challengeSpends : ℕ → ℕ)
    (adv : WordUnlinkAdversary) (a : WordSimPreArgs) : ProbComp WordPauseResult := do
  let s ← OracleComp.iterate a.rem
    (prePauseStepWord Com tag S bound sys nfGen adv a) (.inl a.init)
  match s with
  | .inr res => return res
  | .inl ps =>
    let chalInit : WordSimChalState :=
      if a.b then
        { pk := ps.pk, ctx := ps.ctx, noteAct := ps.note1, balOther := ps.note0.bal,
          refOther := ps.note0.ref, st := ps.st, j := 0 }
      else
        { pk := ps.pk, ctx := ps.ctx, noteAct := ps.note0, balOther := ps.note1.bal,
          refOther := ps.note1.ref, st := ps.st, j := 0 }
    runChalPauseWord preRounds Com tag S bound sys nfGen adv
      { n := a.n, ck := a.ck, dummyNf := a.dummyNf, cutoff := a.cutoff,
        rem := challengeSpends a.n, init := chalInit }

private theorem isPPTOn_runPrePauseWord
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encNat)) encBits)
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (sys : WordProverSystem) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (preRounds challengeSpends : ℕ → ℕ)
    (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
    (hchallengeSpends : ComputableInPolyTime challengeSpends encUnary encUnary)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsPPTOn encWordSimPreArgs encWordPauseResult
      (runPrePauseWord Com tag S bound sys nfGen preRounds challengeSpends adv) := by
  obtain ⟨cnf, dnf, hnfLen⟩ := hnfGen.length_le
  obtain ⟨copen, dopen, hopenLen⟩ := Com.openSample_ppt.length_le
  obtain ⟨cb, db, hbLen⟩ := hbound.polyBounded_length.exists_le
  obtain ⟨ceval, deval, hevalLen⟩ := Com.eval_polyTime.polyBounded_length.exists_le
  obtain ⟨cpi, dpi, hpiLen⟩ := sys.simulate_ppt.length_le
  obtain ⟨cg, dg, hpreChgGrow, hpreFinGrow, _, _⟩ := hadv.exists_state_growth
  let nfCap := simPreNfCap cnf dnf
  let balCap := simPreBalCap cb db
  let refCap := simPreRefCap cb db
  let iMax : WordSimPreArgs → ℕ := fun a => a.init.i + a.rem
  let stepMax := simPreStepMax cnf dnf copen dopen cb db ceval deval cpi dpi cg dg
  let stMax := simPreStMax cnf dnf copen dopen cb db ceval deval cpi dpi cg dg
  let noteMax := simPreNoteMax cnf dnf cb db
  let stateSize : WordSimPreArgs → ℕ := fun a =>
    2 * a.init.pk.length + 2 * a.init.ctx.length + 4 * noteMax a +
      2 * stMax a + iMax a + 5
  let pauseResSize : WordSimPreArgs → ℕ := fun a =>
    simPauseResMax a.init.pk.length a.init.ctx.length (nfCap a) (noteMax a)
      (balCap a) (refCap a) (stMax a) (iMax a)
  let sumSize : WordSimPreArgs → ℕ := fun a => max (stateSize a) (pauseResSize a) + 1
  let noteBound (a : WordSimPreArgs) (note : SimNote (List Bool)) : Prop :=
    note.nf.length ≤ nfCap a ∧ (encNat note.bal).length ≤ balCap a ∧
      (encNat note.ref).length ≤ refCap a
  let inv : WordSimPreArgs → ℕ → WordSimPreState ⊕ WordPauseResult → Prop := fun a idx s =>
    match s with
    | .inr res => (encWordPauseResult res).length ≤ pauseResSize a
    | .inl ps =>
      ps.pk = a.init.pk ∧ ps.ctx = a.init.ctx ∧ ps.i = a.init.i + idx ∧
        noteBound a ps.note0 ∧ noteBound a ps.note1 ∧
        ps.st.length ≤ a.init.st.length + idx * stepMax a
  have hcount : ComputableInPolyTime (fun a : WordSimPreArgs => a.rem)
      encWordSimPreArgs encUnary := by fun_prop
  have hinit : ComputableInPolyTime (fun a : WordSimPreArgs => (Sum.inl a.init :
      WordSimPreState ⊕ WordPauseResult))
      encWordSimPreArgs (encSum encWordSimPreState encWordPauseResult) :=
    (ComputableInPolyTime.sumInl encWordSimPreState encWordPauseResult).comp (by fun_prop)
  have hstep := isPPTOn_prePauseStepWord Com tag htag S bound hbound sys nfGen hnfGen adv hadv
  have hbase : ∀ a, inv a 0 (.inl a.init) := by
    intro a
    refine ⟨rfl, rfl, (Nat.add_zero _).symm,
      ⟨(le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)),
        (le_max_left _ _).trans (le_max_left _ _),
        (le_max_left _ _).trans (le_max_left _ _)⟩,
      ⟨(le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)),
        (le_max_right _ _).trans (le_max_left _ _),
        (le_max_right _ _).trans (le_max_left _ _)⟩, by simp⟩
  have hpreserve : ∀ a idx s, idx < a.rem → inv a idx s →
      ∀ next ∈ (ProbComp.eval
        (prePauseStepWord Com tag S bound sys nfGen adv a s)).support,
        inv a (idx + 1) next := by
    intro a idx s hidx hs next hnext
    cases s with
    | inr res =>
      simp only [prePauseStepWord, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hnext
      subst hnext
      exact hs
    | inl ps =>
      rcases hs with ⟨hpk, hctx, hi, hn0, hn1, hst⟩
      simp only [prePauseStepWord, prePauseStepBody, ProbComp.eval_bind,
        PMF.mem_support_bind_iff] at hnext
      rcases hnext with ⟨choiceWord, hchW, hnext⟩
      set choice := preSpendChoiceDecoder.decode choiceWord
      set noteSel := if choice.client then ps.note1 else ps.note0
      have hselB : noteBound a noteSel := by
        cases hcl : choice.client <;> simp only [noteSel, hcl, ↓reduceIte, Bool.false_eq_true]
        · exact hn0
        · exact hn1
      have hbndLen : (encNat (bound a.n)).length ≤ cb * (a.n + 1) ^ db := by
        simpa only [encUnary_apply, List.length_replicate] using hbLen a.n
      have hdn : a.dummyNf.length ≤ nfCap a := (le_max_right _ _).trans (le_max_left _ _)
      have hctxL : ps.ctx.length = a.init.ctx.length := congrArg List.length hctx
      by_cases hguard : spendAdmissible (bound a.n) noteSel.bal noteSel.ref choice.debit
      · simp only [hguard, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
          PMF.mem_support_bind_iff] at hnext
        rcases hnext with ⟨nfPrime, hnfP, hnext⟩
        have hiLt : ps.i ≤ iMax a := by dsimp only [iMax]; omega
        have hnfCapLe : cnf * (a.n + 1) ^ dnf ≤ nfCap a := le_max_right _ _
        obtain ⟨hnfPLen, htPLen, hdebLen, hchSt_raw⟩ := simPause_choice_bounds
          (hnfLen a.n nfPrime hnfP) hnfCapLe (hbLen a.n) hguard
          (hpreChgGrow a.n ps.i ps.st choiceWord hchW) hiLt hidx hst
          (by dsimp only [stepMax, simPreStepMax, simStepMax, iMax]; omega)
        simp only [encBits_apply] at hnfPLen
        by_cases hcut : 2 + ps.i = a.cutoff
        · simp only [hcut, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hnext
          subst hnext
          have hdmLe := simPause_dummyMsg_le hctxL hdn
          have hrealLe := simPause_realMsg_le hctxL hnfPLen htPLen
          have hpkL : ps.pk.length = a.init.pk.length := congrArg List.length hpk
          have hsn0 : (encSimNote ps.note0).length ≤ noteMax a := by
            simp only [encSimNote_apply, length_encPair, encBits_apply]
            obtain ⟨hn0Nf, hn0Bal, hn0Ref⟩ := hn0
            dsimp only [nfCap, balCap, refCap] at hn0Nf hn0Bal hn0Ref
            dsimp only [noteMax, simPreNoteMax, simNoteMax]
            omega
          have hsn1 : (encSimNote ps.note1).length ≤ noteMax a := by
            simp only [encSimNote_apply, length_encPair, encBits_apply]
            obtain ⟨hn1Nf, hn1Bal, hn1Ref⟩ := hn1
            dsimp only [nfCap, balCap, refCap] at hn1Nf hn1Bal hn1Ref
            dsimp only [noteMax, simPreNoteMax, simNoteMax]
            omega
          have hbb : cb * (a.n + 1) ^ db ≤ balCap a := le_max_right _ _
          have hchSt : choice.st.length ≤ stMax a := by
            dsimp only [stMax, simPreStMax]; exact hchSt_raw
          have hpLen := length_encWordSimContinuation_pre_le a.b ps.pk ps.ctx ps.note0 ps.note1
            choice.client choice.debit choice.st nfPrime
            (noteSel.bal + noteSel.ref - choice.debit) ps.i
          have htot := length_encWordPauseResult_le
            ⟨nfPrime, ps.ctx, noteSel.bal + noteSel.ref - choice.debit⟩
            ⟨a.dummyNf, ps.ctx, 0⟩
            (.pre ⟨a.b, ps.pk, ps.ctx, ps.note0, ps.note1, choice.client, choice.debit, choice.st,
              nfPrime, (noteSel.bal + noteSel.ref - choice.debit), ps.i⟩)
          dsimp only [inv, pauseResSize, simPauseResMax]
          omega
        · simp only [hcut, ↓reduceIte, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hnext
          rcases hnext with ⟨rPrime, hrP, next?, hnext?, hmatch⟩
          cases next? with
          | none =>
            simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmatch
            subst hmatch
            exact encWordPauseResult_done_false_le hctxL hdn
          | some nextSt =>
            simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmatch
            subst hmatch
            obtain ⟨pi, rawResp, hpi, hraw, hrefNew, rfl⟩ :=
              mem_support_simPreStepAfterOpen_some Com tag S bound sys adv _ _ hnext?
            let mPrime : List Bool := encCommitMsg
              (if 2 + ps.i < a.cutoff then ⟨a.dummyNf, ps.ctx, 0⟩
              else ⟨nfPrime, ps.ctx, noteSel.bal + noteSel.ref - choice.debit⟩)
            let cPrime := Com.eval a.n a.ck mPrime rPrime
            obtain ⟨href_raw, hstNext⟩ := simStep_iteCommit_bounds
              (2 + ps.i < a.cutoff)
              (hopenLen a.n rPrime hrP) le_rfl (hbLen a.n) hrefNew hdn hnfPLen htPLen hdebLen
              rfl (congrArg List.length hpk) hctxL hselB.1 (by omega) hst
              (hevalLen (a.n, a.ck, mPrime, rPrime)) (hpiLen _ pi hpi)
              (hpreChgGrow a.n ps.i ps.st choiceWord hchW)
              (hpreFinGrow a.n ps.i choice.st noteSel.nf choice.debit cPrime pi rawResp hraw)
            have hnewB : noteBound a
                ⟨nfPrime, noteSel.bal + noteSel.ref - choice.debit,
                  (spendRespDecoder.decode rawResp).refund⟩ :=
              ⟨hnfPLen, htPLen.trans (le_max_right _ _), href_raw.trans (le_max_right _ _)⟩
            refine ⟨hpk, hctx, by rw [hi, Nat.add_assoc], ?_, ?_, hstNext⟩
            · cases hcl : choice.client <;> simp only [↓reduceIte, Bool.false_eq_true]
              · simpa only [noteSel, hcl, ↓reduceIte, Bool.false_eq_true] using hnewB
              · exact hn0
            · cases hcl : choice.client <;> simp only [↓reduceIte, Bool.false_eq_true]
              · exact hn1
              · simpa only [noteSel, hcl, ↓reduceIte, Bool.false_eq_true] using hnewB
      · simp only [hguard, Bool.not_false, ↓reduceIte, ProbComp.eval_pure,
          PMF.mem_support_pure_iff] at hnext
        subst hnext
        exact encWordPauseResult_done_false_le hctxL hdn
  have hsize : PolyBounded (fun a => (encWordSimPreArgs a).length) sumSize := by
    obtain ⟨_, hbalCapP, hrefCapP, hnoteMaxP, hstMaxP⟩ :=
      computableInPolyTime_simPreCaps cnf dnf copen dopen cb db ceval deval cpi dpi cg dg
    have hnfCapP : ComputableInPolyTime nfCap encWordSimPreArgs encUnary :=
      (computableInPolyTime_simPreCaps cnf dnf copen dopen cb db ceval deval cpi dpi cg dg).1
    have hpoly : ComputableInPolyTime sumSize encWordSimPreArgs encUnary := by
      dsimp only [sumSize, stateSize, pauseResSize, simPauseResMax, iMax]
      fun_prop
    exact hpoly.polyBounded
  have hboundInv : ∀ a idx s, idx ≤ a.rem → inv a idx s →
      (encSum encWordSimPreState encWordPauseResult s).length ≤ sumSize a := by
    intro a idx s hidx hs
    rw [length_encSum]
    cases s with
    | inr res =>
      dsimp only [Sum.elim, sumSize]
      have : (encWordPauseResult res).length ≤ pauseResSize a := hs
      omega
    | inl ps =>
      rcases hs with ⟨hpk, hctx, hi, ⟨hnf0, hbal0, href0⟩, ⟨hnf1, hbal1, href1⟩, hst⟩
      have hsn0 : (encSimNote ps.note0).length ≤ noteMax a := by
        simp only [encSimNote_apply, length_encPair, encBits_apply]
        dsimp only [nfCap, balCap, refCap] at hnf0 hbal0 href0
        dsimp only [noteMax, simPreNoteMax, simNoteMax]
        omega
      have hsn1 : (encSimNote ps.note1).length ≤ noteMax a := by
        simp only [encSimNote_apply, length_encPair, encBits_apply]
        dsimp only [nfCap, balCap, refCap] at hnf1 hbal1 href1
        dsimp only [noteMax, simPreNoteMax, simNoteMax]
        omega
      have hps : (encWordSimPreState ps).length ≤ stateSize a := by
        simp only [encWordSimPreState_apply, length_encPair, encBits_apply, encUnary_apply,
          List.length_replicate]
        have hi' : ps.i ≤ iMax a := by dsimp only [iMax]; omega
        have hst' : ps.st.length ≤ stMax a :=
          hst.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hidx) _)
        rw [hpk, hctx]
        dsimp only [stateSize]
        omega
      dsimp only [Sum.elim, sumSize]
      omega
  have hloop := (IsPPTOn.iterateWith_spec hcount hinit hstep inv hbase hpreserve hsize hboundInv).1
  have hchal := isPPTOn_runChalPauseWord preRounds hpreRounds Com tag htag S bound hbound
    sys nfGen hnfGen adv hadv
  have hleft : IsPPTOn (encPair encWordSimPreArgs encWordSimPreState) encWordPauseResult
      (fun q =>
        let chalInit : WordSimChalState :=
          if q.1.b then
            { pk := q.2.pk, ctx := q.2.ctx, noteAct := q.2.note1, balOther := q.2.note0.bal,
              refOther := q.2.note0.ref, st := q.2.st, j := 0 }
          else
            { pk := q.2.pk, ctx := q.2.ctx, noteAct := q.2.note0, balOther := q.2.note1.bal,
              refOther := q.2.note1.ref, st := q.2.st, j := 0 }
        runChalPauseWord preRounds Com tag S bound sys nfGen adv
          { n := q.1.n, ck := q.1.ck, dummyNf := q.1.dummyNf, cutoff := q.1.cutoff,
            rem := challengeSpends q.1.n, init := chalInit }) := by
    refine hchal.preprocess ?_
    let EQ := encPair encWordSimPreArgs encWordSimPreState
    change ComputableInPolyTime _ EQ encWordSimChalArgs
    have hn : ComputableInPolyTime (fun q : WordSimPreArgs × WordSimPreState => q.1.n)
        EQ encUnary := by dsimp only [EQ]; fun_prop
    have hrem : ComputableInPolyTime
        (fun q : WordSimPreArgs × WordSimPreState => challengeSpends q.1.n) EQ encUnary :=
      hchallengeSpends.comp hn
    have hinitC : ComputableInPolyTime
        (fun q : WordSimPreArgs × WordSimPreState =>
          if q.1.b then
            (⟨q.2.pk, q.2.ctx, q.2.note1, q.2.note0.bal, q.2.note0.ref, q.2.st, 0⟩ :
              WordSimChalState)
          else
            ⟨q.2.pk, q.2.ctx, q.2.note0, q.2.note1.bal, q.2.note1.ref, q.2.st, 0⟩)
        EQ encWordSimChalState := by
      have hite : ComputableInPolyTime
          (fun q : WordSimPreArgs × WordSimPreState =>
            (⟨q.2.pk, q.2.ctx, if q.1.b then q.2.note1 else q.2.note0,
              if q.1.b then q.2.note0.bal else q.2.note1.bal,
              if q.1.b then q.2.note0.ref else q.2.note1.ref, q.2.st, 0⟩ : WordSimChalState))
          EQ encWordSimChalState := by
        dsimp only [EQ]
        exact encWordSimChalState_mk_polyTime (by fun_prop) (by fun_prop)
          (ComputableInPolyTime.ite (by fun_prop) (by fun_prop) (by fun_prop))
          (ComputableInPolyTime.ite (by fun_prop) (by fun_prop) (by fun_prop))
          (ComputableInPolyTime.ite (by fun_prop) (by fun_prop) (by fun_prop))
          (by fun_prop) (.const 0)
      exact hite.of_enc_eq fun q => by cases q.1.b <;> rfl
    exact encWordSimChalArgs_mk_polyTime hn (by dsimp only [EQ]; fun_prop)
      (by dsimp only [EQ]; fun_prop) (by dsimp only [EQ]; fun_prop) hrem hinitC
  have htail := isPPTOn_sumPairBranch defaultSimPreState defaultPauseResult
    (inlFn := fun p : WordSimPreArgs × WordSimPreState =>
      let chalInit : WordSimChalState :=
        if p.1.b then
          { pk := p.2.pk, ctx := p.2.ctx, noteAct := p.2.note1, balOther := p.2.note0.bal,
            refOther := p.2.note0.ref, st := p.2.st, j := 0 }
        else
          { pk := p.2.pk, ctx := p.2.ctx, noteAct := p.2.note0, balOther := p.2.note1.bal,
            refOther := p.2.note1.ref, st := p.2.st, j := 0 }
      runChalPauseWord preRounds Com tag S bound sys nfGen adv
        { n := p.1.n, ck := p.1.ck, dummyNf := p.1.dummyNf, cutoff := p.1.cutoff,
          rem := challengeSpends p.1.n, init := chalInit })
    (inrFn := fun p : WordSimPreArgs × WordPauseResult => pure p.2)
    hleft
    (ComputableInPolyTime.snd _ _).isPPTOn
    (fun (a : WordSimPreArgs) (s : WordSimPreState ⊕ WordPauseResult) => match s with
      | .inr res => pure res
      | .inl ps =>
        let chalInit : WordSimChalState :=
          if a.b then
            { pk := ps.pk, ctx := ps.ctx, noteAct := ps.note1, balOther := ps.note0.bal,
              refOther := ps.note0.ref, st := ps.st, j := 0 }
          else
            { pk := ps.pk, ctx := ps.ctx, noteAct := ps.note0, balOther := ps.note1.bal,
              refOther := ps.note1.ref, st := ps.st, j := 0 }
        runChalPauseWord preRounds Com tag S bound sys nfGen adv
          { n := a.n, ck := a.ck, dummyNf := a.dummyNf, cutoff := a.cutoff,
            rem := challengeSpends a.n, init := chalInit })
    (fun _ _ => rfl) (fun _ _ => rfl)
  exact hloop.bind_with htail

private theorem prePauseStepWord_eq
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (a b : WordSimPreArgs) (hn : a.n = b.n) (hck : a.ck = b.ck)
    (hdnf : a.dummyNf = b.dummyNf) (hb : a.b = b.b) (hcut : a.cutoff = b.cutoff) :
    prePauseStepWord Com tag S bound sys nfGen adv a =
      prePauseStepWord Com tag S bound sys nfGen adv b := by
  funext s
  cases s with
  | inr res => rfl
  | inl ps =>
    simp only [prePauseStepWord, prePauseStepBody, simPreStepAfterOpen, hn, hck, hdnf, hb, hcut]

private theorem run_prePauseIterate_eq (preRounds challengeSpends : ℕ → ℕ)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (n : ℕ) (ck dummyNf pk ctx : List Bool) (b : Bool) (cutoff rem : ℕ)
    (hrem : rem ≤ preRounds n) (note0 note1 : SimNote (List Bool)) (st : List Bool) :
    (ProbComp.eval do
      let s ← OracleComp.iterate rem
        (prePauseStepWord Com tag S bound sys nfGen adv
          ⟨n, ck, dummyNf, b, cutoff, rem, ⟨pk, ctx, note0, note1, st, preRounds n - rem⟩⟩)
        (.inl ⟨pk, ctx, note0, note1, st, preRounds n - rem⟩)
      match s with
      | .inr res => return res
      | .inl ps =>
        let chalInit : WordSimChalState :=
          if b then
            { pk := ps.pk, ctx := ps.ctx, noteAct := ps.note1, balOther := ps.note0.bal,
              refOther := ps.note0.ref, st := ps.st, j := 0 }
          else
            { pk := ps.pk, ctx := ps.ctx, noteAct := ps.note0, balOther := ps.note1.bal,
              refOther := ps.note1.ref, st := ps.st, j := 0 }
        runChalPauseWord preRounds Com tag S bound sys nfGen adv
          { n := n, ck := ck, dummyNf := dummyNf, cutoff := cutoff,
            rem := challengeSpends n, init := chalInit }).map
        (WordPauseResult.toTyped (preRounds n) (challengeSpends n)) =
      ProbComp.eval (preLoopPause
        ⟨Com.openingCommitment n, nfGen n, tag n, S.toScheme n, bound n, sys.prover n, ck,
          dummyNf⟩
        (adv.toTyped (preRounds n) (challengeSpends n) n)
        pk ctx b cutoff rem hrem note0 note1 st) := by
  induction rem generalizing note0 note1 st with
  | zero =>
    simp only [OracleComp.iterate_zero, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
      preLoopPause]
    cases b <;>
      simpa only [Bool.false_eq_true, ↓reduceIte, Nat.sub_self, runChalPauseWord] using
        run_chalPauseIterate_eq preRounds challengeSpends Com tag S bound sys nfGen adv n ck
          dummyNf pk ctx cutoff (challengeSpends n) (le_refl _) _ _ _ st
  | succ rem' ih =>
    have hi : preRounds n - (rem' + 1) < preRounds n := by omega
    simp only [ProbComp.eval_bind]
    rw [OracleComp.iterate_succ_bind]
    simp only [prePauseStepWord, prePauseStepBody, ProbComp.eval_bind, PMF.bind_bind, PMF.map_bind,
      preLoopPause, WordUnlinkAdversary.toTyped, ProbComp.eval_map, PMF.bind_map, Function.comp_def]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun choiceWord _ => ?_
    set choice := preSpendChoiceDecoder.decode choiceWord
    set noteSel := if choice.client then note1 else note0
    by_cases hguard : spendAdmissible (bound n) noteSel.bal noteSel.ref choice.debit
    · simp only [hguard, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
        PMF.bind_bind]
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun nfPrime _ => ?_
      by_cases hcut : 2 + (preRounds n - (rem' + 1)) = cutoff
      · simp only [hcut, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
        rw [OracleComp.iterate_eq_pure rem'
          (prePauseStepWord Com tag S bound sys nfGen adv _) _ rfl]
        simp [WordPauseResult.toTyped, WordSimContinuation.toTyped, hi, noteSel]
      · simp only [hcut, ↓reduceIte, ProbComp.eval_bind, PMF.bind_bind]
        refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun rPrime _ => ?_
        simp only [simPreStepAfterOpen, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_bind,
          PMF.bind_map, Function.comp_def, WordOpeningCommitment.openingCommitment,
          WordProverSystem.prover]
        refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun pi _ => ?_
        refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun rawResp _ => ?_
        let resp := spendRespDecoder.decode rawResp
        let cPrime := Com.eval n ck (encCommitMsg
          (if 2 + (preRounds n - (rem' + 1)) < cutoff then ⟨dummyNf, ctx, 0⟩
          else ⟨nfPrime, ctx, noteSel.bal + noteSel.ref - choice.debit⟩)) rPrime
        by_cases hok : resp.refund < bound n && S.verify pk (tag n cPrime resp.refund) resp.sig
        · dsimp only [resp, noteSel, cPrime] at hok ⊢
          simp only [hok, WordSignatureScheme.toScheme_verify, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
          have hstepEq :
              prePauseStepWord Com tag S bound sys nfGen adv
                  ⟨n, ck, dummyNf, b, cutoff, rem' + 1,
                    ⟨pk, ctx, note0, note1, st, preRounds n - (rem' + 1)⟩⟩ =
                prePauseStepWord Com tag S bound sys nfGen adv
                  ⟨n, ck, dummyNf, b, cutoff, rem',
                    ⟨pk, ctx,
                      if choice.client then note0
                      else ⟨nfPrime, noteSel.bal + noteSel.ref - choice.debit, resp.refund⟩,
                      if choice.client
                      then ⟨nfPrime, noteSel.bal + noteSel.ref - choice.debit, resp.refund⟩
                      else note1,
                      resp.st, preRounds n - rem'⟩⟩ :=
            prePauseStepWord_eq Com tag S bound sys nfGen adv _ _ rfl rfl rfl rfl rfl
          have hsub : preRounds n - (rem' + 1) + 1 = preRounds n - rem' := by omega
          simpa only [hstepEq, hsub, resp, ProbComp.eval_bind, PMF.map_bind, Function.comp_def,
              WordUnlinkAdversary.toTyped, WordOpeningCommitment.openingCommitment,
              WordProverSystem.prover]
            using ih (by omega)
              (if choice.client then note0
                else ⟨nfPrime, noteSel.bal + noteSel.ref - choice.debit, resp.refund⟩)
              (if choice.client
                then ⟨nfPrime, noteSel.bal + noteSel.ref - choice.debit, resp.refund⟩
                else note1)
              resp.st
        · dsimp only [resp, noteSel] at hok ⊢
          have hokF : ((spendRespDecoder.decode rawResp).refund < bound n &&
              S.verify pk (tag n cPrime (spendRespDecoder.decode rawResp).refund)
                (spendRespDecoder.decode rawResp).sig) = false := Bool.eq_false_iff.mpr hok
          dsimp only [cPrime, noteSel] at hokF
          simp only [hokF, WordSignatureScheme.toScheme_verify, Bool.not_false, ↓reduceIte,
            ProbComp.eval_pure, PMF.pure_bind]
          rw [OracleComp.iterate_eq_pure rem'
            (prePauseStepWord Com tag S bound sys nfGen adv _) _ rfl]
          simp [WordPauseResult.toTyped, WordSimContinuation.toTyped]
    · simp only [hguard, Bool.not_false, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
      rw [OracleComp.iterate_eq_pure rem'
        (prePauseStepWord Com tag S bound sys nfGen adv _) _ rfl]
      simp [WordPauseResult.toTyped, WordSimContinuation.toTyped]

/-- Input parameters to `runPauseWord`. -/
structure WordRunPauseArgs where
  /-- Security parameter `n` (unary). -/
  n : ℕ
  /-- Commitment key `ck`. -/
  ck : List Bool
  /-- Sampled dummy nullifier `dummyNf`. -/
  dummyNf : List Bool
  /-- Challenge bit `b`. -/
  b : Bool
  /-- Commitment pause slot `pauseSlot` (unary). -/
  pauseSlot : ℕ

/-- Word encoding of `WordRunPauseArgs`. -/
enc_structure encWordRunPauseArgs : WordRunPauseArgs where
  n : encUnary, ck : encBits, dummyNf : encBits, b : encBool, pauseSlot : encUnary

attribute [fun_prop] encWordRunPauseArgs_n_polyTime encWordRunPauseArgs_ck_polyTime
  encWordRunPauseArgs_dummyNf_polyTime encWordRunPauseArgs_b_polyTime
  encWordRunPauseArgs_pauseSlot_polyTime encWordRunPauseArgs_mk_polyTime

/-- Context after sampling `nf0` and simulating `pi0` in `runPauseWord`. -/
structure WordPauseAfterPi0Ctx where
  /-- Top-level pause arguments `(n, ck, dummyNf, b, pauseSlot)`. -/
  args : WordRunPauseArgs
  /-- Decoded adversarial `InitOutput`. -/
  initOut : InitOutput (List Bool) (List Bool) (List Bool)
  /-- Sampled client 0 nullifier `nf0`. -/
  nf0 : List Bool
  /-- Dummy commitment `c0` for client 0. -/
  c0 : List Bool
  /-- Simulated issuance proof `pi0` for client 0. -/
  pi0 : List Bool

/-- Word encoding of `WordPauseAfterPi0Ctx`. -/
enc_structure encWordPauseAfterPi0Ctx : WordPauseAfterPi0Ctx where
  args : encWordRunPauseArgs, initOut : encInitOutput, nf0 : encBits, c0 : encBits, pi0 : encBits

attribute [fun_prop] encWordPauseAfterPi0Ctx_args_polyTime encWordPauseAfterPi0Ctx_initOut_polyTime
  encWordPauseAfterPi0Ctx_nf0_polyTime encWordPauseAfterPi0Ctx_c0_polyTime
  encWordPauseAfterPi0Ctx_pi0_polyTime encWordPauseAfterPi0Ctx_mk_polyTime

/-- Tail of `runPauseWord` after `nf1` when `1 ≠ u.args.pauseSlot`. -/
noncomputable def runPauseAfterNf1Word
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (preRounds challengeSpends : ℕ → ℕ)
    (adv : WordUnlinkAdversary) (p : WordPauseAfterPi0Ctx × List Bool) :
    ProbComp WordPauseResult := do
  let u := p.1.args
  let initOut := p.1.initOut
  let nf1 := p.2
  let dummyMsg : CommitMsg (List Bool) (List Bool) := ⟨u.dummyNf, initOut.ctx, 0⟩
  let r1 ← Com.openSample u.n
  let c1 := Com.eval u.n u.ck (encCommitMsg dummyMsg) r1
  let stmt1 := encProofStatement (.issue ⟨initOut.ctx, c1, initOut.t1⟩)
  let pi1 ← sys.simulate u.n u.ck stmt1
  let rawIss ← adv.issue u.n initOut.st p.1.c0 p.1.pi0 c1 pi1
  let issResp := issueRespDecoder.decode rawIss
  if !(S.verify initOut.pk (tag u.n p.1.c0 0) issResp.s0 &&
      S.verify initOut.pk (tag u.n c1 0) issResp.s1) then
    return ⟨dummyMsg, dummyMsg, .done false⟩
  else
    let preInit : WordSimPreState := {
      pk := initOut.pk, ctx := initOut.ctx,
      note0 := ⟨p.1.nf0, initOut.t0, 0⟩, note1 := ⟨nf1, initOut.t1, 0⟩,
      st := issResp.st, i := 0
    }
    runPrePauseWord Com tag S bound sys nfGen preRounds challengeSpends adv
      { n := u.n, ck := u.ck, dummyNf := u.dummyNf, b := u.b, cutoff := u.pauseSlot,
        rem := preRounds u.n, init := preInit }

private theorem isPPTOn_runPauseAfterNf1Word
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encNat)) encBits)
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (sys : WordProverSystem) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (preRounds challengeSpends : ℕ → ℕ)
    (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
    (hchallengeSpends : ComputableInPolyTime challengeSpends encUnary encUnary)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsPPTOn (encPair encWordPauseAfterPi0Ctx encBits) encWordPauseResult
      (runPauseAfterNf1Word Com tag S bound sys nfGen preRounds challengeSpends adv) := by
  let E0 := encPair encWordPauseAfterPi0Ctx encBits
  let E1 := encPair E0 encBits
  let E2 := encPair E1 encBits
  let E3 := encPair E2 encBits
  have hr1 : IsPPTOn E0 encBits fun p => Com.openSample p.1.args.n :=
    Com.openSample_ppt.preprocess (by dsimp only [E0]; fun_prop)
  have hc1 : ComputableInPolyTime
      (fun q : (WordPauseAfterPi0Ctx × List Bool) × List Bool =>
        Com.eval q.1.1.args.n q.1.1.args.ck
          (encCommitMsg ⟨q.1.1.args.dummyNf, q.1.1.initOut.ctx, 0⟩) q.2) E1 encBits := by
    dsimp only [E1, E0]
    have hmsg : ComputableInPolyTime
        (fun q : (WordPauseAfterPi0Ctx × List Bool) × List Bool =>
          encCommitMsg ⟨q.1.1.args.dummyNf, q.1.1.initOut.ctx, 0⟩) E1 encBits := by
      dsimp only [E1, E0]
      exact ComputableInPolyTime.encoding_comp (encCommitMsg_mk_polyTime (by fun_prop) (by fun_prop)
        (.const 0))
    exact Com.eval_polyTime.comp
      ((by fun_prop : ComputableInPolyTime _ _ encUnary).prod
        ((by fun_prop : ComputableInPolyTime _ _ encBits).prod
          (hmsg.prod (ComputableInPolyTime.snd _ _))))
  have hpi1 : IsPPTOn E1 encBits fun q =>
      let u := q.1.1.args
      let initOut := q.1.1.initOut
      let c1 := Com.eval u.n u.ck (encCommitMsg ⟨u.dummyNf, initOut.ctx, 0⟩) q.2
      sys.simulate u.n u.ck (encProofStatement (.issue ⟨initOut.ctx, c1, initOut.t1⟩)) := by
    have hst : ComputableInPolyTime
        (fun q : (WordPauseAfterPi0Ctx × List Bool) × List Bool =>
          encProofStatement (.issue ⟨q.1.1.initOut.ctx,
            Com.eval q.1.1.args.n q.1.1.args.ck
              (encCommitMsg ⟨q.1.1.args.dummyNf, q.1.1.initOut.ctx, 0⟩) q.2,
            q.1.1.initOut.t1⟩)) E1 encBits := by
      have hiss : ComputableInPolyTime
          (fun q : (WordPauseAfterPi0Ctx × List Bool) × List Bool =>
            (IssueStmt.mk q.1.1.initOut.ctx
              (Com.eval q.1.1.args.n q.1.1.args.ck
                (encCommitMsg ⟨q.1.1.args.dummyNf, q.1.1.initOut.ctx, 0⟩) q.2)
              q.1.1.initOut.t1 : IssueStmt (List Bool) (List Bool)))
          E1 encIssueStmt :=
        encIssueStmt_mk_polyTime (by dsimp only [E1, E0]; fun_prop) hc1
          (by dsimp only [E1, E0]; fun_prop)
      exact ComputableInPolyTime.encoding_comp (encProofStatement_issue_polyTime hiss)
    have harg : ComputableInPolyTime
        (fun q : (WordPauseAfterPi0Ctx × List Bool) × List Bool =>
          (q.1.1.args.n, q.1.1.args.ck, encProofStatement (.issue ⟨q.1.1.initOut.ctx,
            Com.eval q.1.1.args.n q.1.1.args.ck
              (encCommitMsg ⟨q.1.1.args.dummyNf, q.1.1.initOut.ctx, 0⟩) q.2,
            q.1.1.initOut.t1⟩))) E1 (encPair encUnary (encPair encBits encBits)) := by
      dsimp only [E1, E0] at hst ⊢
      exact (by fun_prop : ComputableInPolyTime _ _ encUnary).prod
        ((by fun_prop : ComputableInPolyTime _ _ encBits).prod hst)
    exact (sys.simulate_ppt.preprocess harg).congr fun _ => rfl
  have hiss : IsPPTOn E2 encBits fun r =>
      let u := r.1.1.1.args
      let initOut := r.1.1.1.initOut
      let c1 := Com.eval u.n u.ck (encCommitMsg ⟨u.dummyNf, initOut.ctx, 0⟩) r.1.2
      adv.issue u.n initOut.st r.1.1.1.c0 r.1.1.1.pi0 c1 r.2 := by
    have hc1' := hc1.comp (ComputableInPolyTime.fst E1 encBits)
    have harg : ComputableInPolyTime
        (fun r : ((WordPauseAfterPi0Ctx × List Bool) × List Bool) × List Bool =>
          (r.1.1.1.args.n, r.1.1.1.initOut.st, r.1.1.1.c0, r.1.1.1.pi0,
            Com.eval r.1.1.1.args.n r.1.1.1.args.ck
              (encCommitMsg ⟨r.1.1.1.args.dummyNf, r.1.1.1.initOut.ctx, 0⟩) r.1.2, r.2))
        E2
        (encPair encUnary (encPair encBits (encPair encBits (encPair encBits
          (encPair encBits encBits))))) := by
      dsimp only [E2, E1, E0] at hc1' ⊢
      exact (by fun_prop : ComputableInPolyTime _ _ encUnary).prod
        ((by fun_prop : ComputableInPolyTime _ _ encBits).prod
          ((by fun_prop : ComputableInPolyTime _ _ encBits).prod
            ((by fun_prop : ComputableInPolyTime _ _ encBits).prod
              (hc1'.prod (ComputableInPolyTime.snd _ _)))))
    exact (hadv.issue.preprocess harg).congr fun _ => rfl
  have hissDec : ComputableInPolyTime
      (fun s : (((WordPauseAfterPi0Ctx × List Bool) × List Bool) × List Bool) × List Bool =>
        issueRespDecoder.decode s.2) E3 encIssueResp :=
    issueRespDecoder.computableInPolyTime.comp (ComputableInPolyTime.snd _ _)
  have hc1'' : ComputableInPolyTime
      (fun s : (((WordPauseAfterPi0Ctx × List Bool) × List Bool) × List Bool) × List Bool =>
        Com.eval s.1.1.1.1.args.n s.1.1.1.1.args.ck
          (encCommitMsg ⟨s.1.1.1.1.args.dummyNf, s.1.1.1.1.initOut.ctx, 0⟩) s.1.1.2) E3 encBits :=
    (hc1.comp (ComputableInPolyTime.fst E1 encBits)).comp (ComputableInPolyTime.fst E2 encBits)
  have hcond : ComputableInPolyTime
      (fun s : (((WordPauseAfterPi0Ctx × List Bool) × List Bool) × List Bool) × List Bool =>
        let p0 := s.1.1.1.1
        let issResp := issueRespDecoder.decode s.2
        !(S.verify p0.initOut.pk (tag p0.args.n p0.c0 0) issResp.s0 &&
          S.verify p0.initOut.pk (tag p0.args.n
            (Com.eval p0.args.n p0.args.ck (encCommitMsg ⟨p0.args.dummyNf, p0.initOut.ctx, 0⟩)
              s.1.1.2) 0) issResp.s1)) E3 encBool := by
    have hn : ComputableInPolyTime
        (fun s : (((WordPauseAfterPi0Ctx × List Bool) × List Bool) × List Bool) × List Bool =>
          s.1.1.1.1.args.n) E3 encUnary := by dsimp only [E3, E2, E1, E0]; fun_prop
    have hpk : ComputableInPolyTime
        (fun s : (((WordPauseAfterPi0Ctx × List Bool) × List Bool) × List Bool) × List Bool =>
          s.1.1.1.1.initOut.pk) E3 encBits := by dsimp only [E3, E2, E1, E0]; fun_prop
    have hc0 : ComputableInPolyTime
        (fun s : (((WordPauseAfterPi0Ctx × List Bool) × List Bool) × List Bool) × List Bool =>
          s.1.1.1.1.c0) E3 encBits := by dsimp only [E3, E2, E1, E0]; fun_prop
    have ht0 := htag.comp (hn.prod (hc0.prod (.const 0)))
    have ht1 := htag.comp (hn.prod (hc1''.prod (.const 0)))
    have hv0 := S.computableInPolyTime_verify_comp hpk ht0 (encIssueResp_s0_polyTime hissDec)
    have hv1 := S.computableInPolyTime_verify_comp hpk ht1 (encIssueResp_s1_polyTime hissDec)
    exact ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.bool_and.comp (hv0.prod hv1))
  have hdone : ComputableInPolyTime
      (fun s : (((WordPauseAfterPi0Ctx × List Bool) × List Bool) × List Bool) × List Bool =>
        let dm : CommitMsg (List Bool) (List Bool) :=
          ⟨s.1.1.1.1.args.dummyNf, s.1.1.1.1.initOut.ctx, 0⟩
        (⟨dm, dm, .done false⟩ : WordPauseResult)) E3 encWordPauseResult := by
    have hdm : ComputableInPolyTime
        (fun s : (((WordPauseAfterPi0Ctx × List Bool) × List Bool) × List Bool) × List Bool =>
          (⟨s.1.1.1.1.args.dummyNf, s.1.1.1.1.initOut.ctx, 0⟩ :
            CommitMsg (List Bool) (List Bool))) E3 encCommitMsg := by
      dsimp only [E3, E2, E1, E0]
      exact encCommitMsg_mk_polyTime (by fun_prop) (by fun_prop) (.const 0)
    exact encWordPauseResult_mk_polyTime hdm hdm
      (encWordSimContinuation_done_polyTime (.const false))
  have hpre : IsPPTOn E3 encWordPauseResult fun s =>
      let p0 := s.1.1.1.1
      let issResp := issueRespDecoder.decode s.2
      let preInit : WordSimPreState := {
        pk := p0.initOut.pk, ctx := p0.initOut.ctx,
        note0 := ⟨p0.nf0, p0.initOut.t0, 0⟩, note1 := ⟨s.1.1.1.2, p0.initOut.t1, 0⟩,
        st := issResp.st, i := 0
      }
      runPrePauseWord Com tag S bound sys nfGen preRounds challengeSpends adv
        { n := p0.args.n, ck := p0.args.ck, dummyNf := p0.args.dummyNf, b := p0.args.b,
          cutoff := p0.args.pauseSlot, rem := preRounds p0.args.n, init := preInit } := by
    refine (isPPTOn_runPrePauseWord Com tag htag S bound hbound sys nfGen hnfGen
      preRounds challengeSpends hpreRounds hchallengeSpends adv hadv).preprocess ?_
    let E3' := encPair (encPair (encPair (encPair encWordPauseAfterPi0Ctx encBits) encBits)
      encBits) encBits
    change ComputableInPolyTime _ E3' encWordSimPreArgs
    dsimp only [E3, E2, E1, E0] at hissDec
    have hn : ComputableInPolyTime
        (fun s : (((WordPauseAfterPi0Ctx × List Bool) × List Bool) × List Bool) × List Bool =>
          s.1.1.1.1.args.n) E3' encUnary := by fun_prop
    have hck : ComputableInPolyTime
        (fun s : (((WordPauseAfterPi0Ctx × List Bool) × List Bool) × List Bool) × List Bool =>
          s.1.1.1.1.args.ck) E3' encBits := by fun_prop
    have hdnf : ComputableInPolyTime
        (fun s : (((WordPauseAfterPi0Ctx × List Bool) × List Bool) × List Bool) × List Bool =>
          s.1.1.1.1.args.dummyNf) E3' encBits := by fun_prop
    have hb : ComputableInPolyTime
        (fun s : (((WordPauseAfterPi0Ctx × List Bool) × List Bool) × List Bool) × List Bool =>
          s.1.1.1.1.args.b) E3' encBool := by fun_prop
    have hcut : ComputableInPolyTime
        (fun s : (((WordPauseAfterPi0Ctx × List Bool) × List Bool) × List Bool) × List Bool =>
          s.1.1.1.1.args.pauseSlot) E3' encUnary := by fun_prop
    have hpk : ComputableInPolyTime
        (fun s : (((WordPauseAfterPi0Ctx × List Bool) × List Bool) × List Bool) × List Bool =>
          s.1.1.1.1.initOut.pk) E3' encBits := by fun_prop
    have hctx : ComputableInPolyTime
        (fun s : (((WordPauseAfterPi0Ctx × List Bool) × List Bool) × List Bool) × List Bool =>
          s.1.1.1.1.initOut.ctx) E3' encBits := by fun_prop
    have hnf0 : ComputableInPolyTime
        (fun s : (((WordPauseAfterPi0Ctx × List Bool) × List Bool) × List Bool) × List Bool =>
          s.1.1.1.1.nf0) E3' encBits := by fun_prop
    have ht0 : ComputableInPolyTime
        (fun s : (((WordPauseAfterPi0Ctx × List Bool) × List Bool) × List Bool) × List Bool =>
          s.1.1.1.1.initOut.t0) E3' encNat := by fun_prop
    have hnf1 : ComputableInPolyTime
        (fun s : (((WordPauseAfterPi0Ctx × List Bool) × List Bool) × List Bool) × List Bool =>
          s.1.1.1.2) E3' encBits := by fun_prop
    have ht1 : ComputableInPolyTime
        (fun s : (((WordPauseAfterPi0Ctx × List Bool) × List Bool) × List Bool) × List Bool =>
          s.1.1.1.1.initOut.t1) E3' encNat := by fun_prop
    have hnote0 := encSimNote_mk_polyTime hnf0 ht0 (.const 0)
    have hnote1 := encSimNote_mk_polyTime hnf1 ht1 (.const 0)
    have hinit := encWordSimPreState_mk_polyTime hpk hctx hnote0 hnote1
      (encIssueResp_st_polyTime hissDec) (.const 0)
    exact encWordSimPreArgs_mk_polyTime hn hck hdnf hb hcut (hpreRounds.comp hn) hinit
  have hif := IsPPTOn.cond hcond hdone.isPPTOn hpre
  exact (IsPPTOn.bind_pair hr1
    (IsPPTOn.bind_pair hpi1 (IsPPTOn.bind_pair hiss hif))).congr fun p => by
    simp only [runPauseAfterNf1Word, ProbComp.eval_bind, ProbComp.eval_pure,
      apply_ite ProbComp.eval]

/-- Top-level pause prefix matching `Unlinkability.runPause`. -/
noncomputable def runPauseWord
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (preRounds challengeSpends : ℕ → ℕ)
    (adv : WordUnlinkAdversary) (u : WordRunPauseArgs) : ProbComp WordPauseResult := do
  let rawInit ← adv.init u.n u.ck
  let initOut := initOutputDecoder.decode rawInit
  let dummyMsg : CommitMsg (List Bool) (List Bool) := ⟨u.dummyNf, initOut.ctx, 0⟩
  if !(0 < initOut.t0 && initOut.t0 < bound u.n &&
      0 < initOut.t1 && initOut.t1 < bound u.n) then
    return ⟨dummyMsg, dummyMsg, .done false⟩
  else
    let nf0 ← nfGen u.n
    if 0 = u.pauseSlot then
      return ⟨⟨nf0, initOut.ctx, initOut.t0⟩, dummyMsg,
        .issue0 ⟨u.b, initOut.pk, initOut.ctx, initOut.t0, initOut.t1, initOut.st, nf0⟩⟩
    else
      let r0 ← Com.openSample u.n
      let c0 := Com.eval u.n u.ck (encCommitMsg dummyMsg) r0
      let stmt0 := encProofStatement (.issue ⟨initOut.ctx, c0, initOut.t0⟩)
      let pi0 ← sys.simulate u.n u.ck stmt0
      let nf1 ← nfGen u.n
      if 1 = u.pauseSlot then
        return ⟨⟨nf1, initOut.ctx, initOut.t1⟩, dummyMsg,
          .issue1 ⟨u.b, initOut.pk, initOut.ctx, initOut.t0, initOut.t1, initOut.st, nf0, c0, pi0,
            nf1⟩⟩
      else
        runPauseAfterNf1Word Com tag S bound sys nfGen preRounds challengeSpends adv
          (⟨u, initOut, nf0, c0, pi0⟩, nf1)

private theorem isPPTOn_runPauseWord
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encNat)) encBits)
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (sys : WordProverSystem) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (preRounds challengeSpends : ℕ → ℕ)
    (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
    (hchallengeSpends : ComputableInPolyTime challengeSpends encUnary encUnary)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsPPTOn encWordRunPauseArgs encWordPauseResult
      (runPauseWord Com tag S bound sys nfGen preRounds challengeSpends adv) := by
  let E0 := encWordRunPauseArgs
  let E1 := encPair E0 encBits
  let E2 := encPair E1 encBits
  let E3 := encPair E2 encBits
  let E4 := encPair E3 encBits
  let E5 := encPair E4 encBits
  have hinit : IsPPTOn E0 encBits fun u => adv.init u.n u.ck :=
    hadv.init.preprocess
      (show ComputableInPolyTime (fun u : WordRunPauseArgs => (u.n, u.ck)) E0 encParamInput by
        dsimp only [E0, encParamInput]
        exact (by fun_prop : ComputableInPolyTime (fun u : WordRunPauseArgs => u.n) _ encUnary).prod
          (by fun_prop : ComputableInPolyTime (fun u : WordRunPauseArgs => u.ck) _ encBits))
  have hdec1 : ComputableInPolyTime
      (fun q : WordRunPauseArgs × List Bool => initOutputDecoder.decode q.2) E1 encInitOutput :=
    initOutputDecoder.computableInPolyTime.comp (ComputableInPolyTime.snd _ _)
  have hbnds : ComputableInPolyTime
      (fun q : WordRunPauseArgs × List Bool =>
        let initOut := initOutputDecoder.decode q.2
        !(0 < initOut.t0 && initOut.t0 < bound q.1.n &&
          0 < initOut.t1 && initOut.t1 < bound q.1.n)) E1 encBool := by
    have hb : ComputableInPolyTime (fun q : WordRunPauseArgs × List Bool => bound q.1.n)
        E1 encNat :=
      hbound.comp (by dsimp only [E1, E0]; fun_prop)
    have ht0 := encInitOutput_t0_polyTime hdec1
    have ht1 := encInitOutput_t1_polyTime hdec1
    have h0lt0 := ComputableInPolyTime.binary_lt' (.const 0) ht0
    have ht0lt := ComputableInPolyTime.binary_lt' ht0 hb
    have h0lt1 := ComputableInPolyTime.binary_lt' (.const 0) ht1
    have ht1lt := ComputableInPolyTime.binary_lt' ht1 hb
    exact ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_and.comp
          ((ComputableInPolyTime.bool_and.comp (h0lt0.prod ht0lt)).prod h0lt1)).prod ht1lt))
  have hdone : ComputableInPolyTime
      (fun q : WordRunPauseArgs × List Bool =>
        let dm : CommitMsg (List Bool) (List Bool) :=
          ⟨q.1.dummyNf, (initOutputDecoder.decode q.2).ctx, 0⟩
        (⟨dm, dm, .done false⟩ : WordPauseResult)) E1 encWordPauseResult := by
    have hdm : ComputableInPolyTime
        (fun q : WordRunPauseArgs × List Bool =>
          (⟨q.1.dummyNf, (initOutputDecoder.decode q.2).ctx, 0⟩ :
            CommitMsg (List Bool) (List Bool))) E1 encCommitMsg := by
      dsimp only [E1, E0]
      exact encCommitMsg_mk_polyTime (by fun_prop) (encInitOutput_ctx_polyTime hdec1) (.const 0)
    exact encWordPauseResult_mk_polyTime hdm hdm
      (encWordSimContinuation_done_polyTime (.const false))
  have hnf0 : IsPPTOn E1 encBits fun q => nfGen q.1.n :=
    hnfGen.preprocess (by dsimp only [E1, E0]; fun_prop)
  have hcut0 : ComputableInPolyTime
      (fun r : (WordRunPauseArgs × List Bool) × List Bool => decide (0 = r.1.1.pauseSlot))
      E2 encBool := by
    dsimp only [E2, E1, E0]
    exact ComputableInPolyTime.unary_eq' (.const 0) (by fun_prop)
  have hdec2 : ComputableInPolyTime
      (fun r : (WordRunPauseArgs × List Bool) × List Bool => initOutputDecoder.decode r.1.2)
      E2 encInitOutput :=
    hdec1.comp (ComputableInPolyTime.fst _ _)
  have hiss0 : ComputableInPolyTime
      (fun r : (WordRunPauseArgs × List Bool) × List Bool =>
        let initOut := initOutputDecoder.decode r.1.2
        (⟨⟨r.2, initOut.ctx, initOut.t0⟩, ⟨r.1.1.dummyNf, initOut.ctx, 0⟩,
          .issue0 ⟨r.1.1.b, initOut.pk, initOut.ctx, initOut.t0, initOut.t1, initOut.st, r.2⟩⟩ :
          WordPauseResult)) E2 encWordPauseResult := by
    have hctx := encInitOutput_ctx_polyTime hdec2
    have hnf := ComputableInPolyTime.snd E1 encBits
    have hdnf : ComputableInPolyTime
        (fun r : (WordRunPauseArgs × List Bool) × List Bool => r.1.1.dummyNf)
        E2 encBits := by dsimp only [E2, E1, E0]; fun_prop
    have hmReal := encCommitMsg_mk_polyTime hnf hctx (encInitOutput_t0_polyTime hdec2)
    have hmDummy := encCommitMsg_mk_polyTime hdnf hctx (.const 0)
    have hb : ComputableInPolyTime
        (fun r : (WordRunPauseArgs × List Bool) × List Bool => r.1.1.b)
        E2 encBool := by dsimp only [E2, E1, E0]; fun_prop
    have hcont : ComputableInPolyTime
        (fun r : (WordRunPauseArgs × List Bool) × List Bool =>
          let initOut := initOutputDecoder.decode r.1.2
          WordSimContinuation.issue0
            ⟨r.1.1.b, initOut.pk, initOut.ctx, initOut.t0, initOut.t1, initOut.st, r.2⟩)
        E2 encWordSimContinuation := by
      let ES1 := encSum encWordContIssue1 (encSum encWordContPre (encSum encWordContChal encBool))
      have h1 := encWordContIssue0_mk_polyTime hb (encInitOutput_pk_polyTime hdec2) hctx
        (encInitOutput_t0_polyTime hdec2) (encInitOutput_t1_polyTime hdec2)
        (encInitOutput_st_polyTime hdec2) hnf
      exact ((ComputableInPolyTime.sumInl encWordContIssue0 ES1).comp h1).of_enc_eq fun _ => rfl
    exact encWordPauseResult_mk_polyTime hmReal hmDummy hcont
  have hr0 : IsPPTOn E2 encBits fun r => Com.openSample r.1.1.n :=
    Com.openSample_ppt.preprocess (by dsimp only [E2, E1, E0]; fun_prop)
  have hc0 : ComputableInPolyTime
      (fun s : ((WordRunPauseArgs × List Bool) × List Bool) × List Bool =>
        Com.eval s.1.1.1.n s.1.1.1.ck
          (encCommitMsg ⟨s.1.1.1.dummyNf, (initOutputDecoder.decode s.1.1.2).ctx, 0⟩) s.2)
      E3 encBits := by
    have hdec3 := hdec2.comp (ComputableInPolyTime.fst E2 encBits)
    have hmsg : ComputableInPolyTime
        (fun s : ((WordRunPauseArgs × List Bool) × List Bool) × List Bool =>
          encCommitMsg ⟨s.1.1.1.dummyNf, (initOutputDecoder.decode s.1.1.2).ctx, 0⟩) E3 encBits :=
      ComputableInPolyTime.encoding_comp (encCommitMsg_mk_polyTime
        (by dsimp only [E3, E2, E1, E0]; fun_prop) (encInitOutput_ctx_polyTime hdec3) (.const 0))
    dsimp only [E3, E2, E1, E0]
    exact Com.eval_polyTime.comp
      ((by fun_prop : ComputableInPolyTime _ _ encUnary).prod
        ((by fun_prop : ComputableInPolyTime _ _ encBits).prod
          (hmsg.prod (ComputableInPolyTime.snd _ _))))
  have hpi0 : IsPPTOn E3 encBits fun s =>
      let initOut := initOutputDecoder.decode s.1.1.2
      let c0 := Com.eval s.1.1.1.n s.1.1.1.ck
        (encCommitMsg ⟨s.1.1.1.dummyNf, initOut.ctx, 0⟩) s.2
      sys.simulate s.1.1.1.n s.1.1.1.ck
        (encProofStatement (.issue ⟨initOut.ctx, c0, initOut.t0⟩)) := by
    have hdec3 := hdec2.comp (ComputableInPolyTime.fst E2 encBits)
    have hiss := encIssueStmt_mk_polyTime (encInitOutput_ctx_polyTime hdec3) hc0
      (encInitOutput_t0_polyTime hdec3)
    have hst := ComputableInPolyTime.encoding_comp (encProofStatement_issue_polyTime hiss)
    have harg : ComputableInPolyTime
        (fun s : ((WordRunPauseArgs × List Bool) × List Bool) × List Bool =>
          (s.1.1.1.n, s.1.1.1.ck, encProofStatement (.issue ⟨(initOutputDecoder.decode s.1.1.2).ctx,
            Com.eval s.1.1.1.n s.1.1.1.ck
              (encCommitMsg ⟨s.1.1.1.dummyNf, (initOutputDecoder.decode s.1.1.2).ctx, 0⟩) s.2,
            (initOutputDecoder.decode s.1.1.2).t0⟩)))
        E3 (encPair encUnary (encPair encBits encBits)) := by
      dsimp only [E3, E2, E1, E0] at hst ⊢
      exact (by fun_prop : ComputableInPolyTime _ _ encUnary).prod
        ((by fun_prop : ComputableInPolyTime _ _ encBits).prod hst)
    exact (sys.simulate_ppt.preprocess harg).congr fun _ => rfl
  have hnf1 : IsPPTOn E4 encBits fun t => nfGen t.1.1.1.1.n :=
    hnfGen.preprocess (by dsimp only [E4, E3, E2, E1, E0]; fun_prop)
  have hcut1 : ComputableInPolyTime
      (fun u : ((((WordRunPauseArgs × List Bool) × List Bool) × List Bool) × List Bool) ×
          List Bool => decide (1 = u.1.1.1.1.1.pauseSlot)) E5 encBool := by
    dsimp only [E5, E4, E3, E2, E1, E0]
    exact ComputableInPolyTime.unary_eq' (.const 1) (by fun_prop)
  have hdec5 : ComputableInPolyTime
      (fun u : ((((WordRunPauseArgs × List Bool) × List Bool) × List Bool) × List Bool) ×
          List Bool => initOutputDecoder.decode u.1.1.1.1.2) E5 encInitOutput :=
    (hdec2.comp (ComputableInPolyTime.fst E2 encBits)).comp
      ((ComputableInPolyTime.fst E3 encBits).comp (ComputableInPolyTime.fst E4 encBits))
  have hc0'' : ComputableInPolyTime
      (fun u : ((((WordRunPauseArgs × List Bool) × List Bool) × List Bool) × List Bool) ×
          List Bool =>
        Com.eval u.1.1.1.1.1.n u.1.1.1.1.1.ck
          (encCommitMsg ⟨u.1.1.1.1.1.dummyNf, (initOutputDecoder.decode u.1.1.1.1.2).ctx, 0⟩)
          u.1.1.2) E5 encBits :=
    (hc0.comp (ComputableInPolyTime.fst E3 encBits)).comp (ComputableInPolyTime.fst E4 encBits)
  have hiss1 : ComputableInPolyTime
      (fun u : ((((WordRunPauseArgs × List Bool) × List Bool) × List Bool) × List Bool) ×
          List Bool =>
        let initOut := initOutputDecoder.decode u.1.1.1.1.2
        let c0 := Com.eval u.1.1.1.1.1.n u.1.1.1.1.1.ck
          (encCommitMsg ⟨u.1.1.1.1.1.dummyNf, initOut.ctx, 0⟩) u.1.1.2
        (⟨⟨u.2, initOut.ctx, initOut.t1⟩, ⟨u.1.1.1.1.1.dummyNf, initOut.ctx, 0⟩,
          .issue1 ⟨u.1.1.1.1.1.b, initOut.pk, initOut.ctx, initOut.t0, initOut.t1, initOut.st,
            u.1.1.1.2, c0, u.1.2, u.2⟩⟩ : WordPauseResult)) E5 encWordPauseResult := by
    have hctx := encInitOutput_ctx_polyTime hdec5
    have hnf1' : ComputableInPolyTime
        (fun u : ((((WordRunPauseArgs × List Bool) × List Bool) × List Bool) × List Bool) ×
            List Bool => u.2) E5 encBits := ComputableInPolyTime.snd _ _
    have hdnf : ComputableInPolyTime
        (fun u : ((((WordRunPauseArgs × List Bool) × List Bool) × List Bool) × List Bool) ×
            List Bool => u.1.1.1.1.1.dummyNf) E5 encBits := by
      dsimp only [E5, E4, E3, E2, E1, E0]; fun_prop
    have hb : ComputableInPolyTime
        (fun u : ((((WordRunPauseArgs × List Bool) × List Bool) × List Bool) × List Bool) ×
            List Bool => u.1.1.1.1.1.b) E5 encBool := by
      dsimp only [E5, E4, E3, E2, E1, E0]; fun_prop
    have hnf0' : ComputableInPolyTime
        (fun u : ((((WordRunPauseArgs × List Bool) × List Bool) × List Bool) × List Bool) ×
            List Bool => u.1.1.1.2) E5 encBits := by
      dsimp only [E5, E4, E3, E2, E1, E0]; fun_prop
    have hpi0' : ComputableInPolyTime
        (fun u : ((((WordRunPauseArgs × List Bool) × List Bool) × List Bool) × List Bool) ×
            List Bool => u.1.2) E5 encBits := by
      dsimp only [E5, E4, E3, E2, E1, E0]; fun_prop
    have hmReal := encCommitMsg_mk_polyTime hnf1' hctx (encInitOutput_t1_polyTime hdec5)
    have hmDummy := encCommitMsg_mk_polyTime hdnf hctx (.const 0)
    have hcont : ComputableInPolyTime
        (fun u : ((((WordRunPauseArgs × List Bool) × List Bool) × List Bool) × List Bool) ×
            List Bool =>
          let initOut := initOutputDecoder.decode u.1.1.1.1.2
          let c0 := Com.eval u.1.1.1.1.1.n u.1.1.1.1.1.ck
            (encCommitMsg ⟨u.1.1.1.1.1.dummyNf, initOut.ctx, 0⟩) u.1.1.2
          WordSimContinuation.issue1 ⟨u.1.1.1.1.1.b, initOut.pk, initOut.ctx, initOut.t0,
            initOut.t1, initOut.st, u.1.1.1.2, c0, u.1.2, u.2⟩) E5 encWordSimContinuation := by
      let ES1 := encSum encWordContPre (encSum encWordContChal encBool)
      let ES0 := encSum encWordContIssue1 ES1
      have h1 := encWordContIssue1_mk_polyTime hb (encInitOutput_pk_polyTime hdec5) hctx
        (encInitOutput_t0_polyTime hdec5) (encInitOutput_t1_polyTime hdec5)
        (encInitOutput_st_polyTime hdec5) hnf0' hc0'' hpi0' hnf1'
      have h2 := (ComputableInPolyTime.sumInl encWordContIssue1 ES1).comp h1
      exact ((ComputableInPolyTime.sumInr encWordContIssue0 ES0).comp h2).of_enc_eq fun _ => rfl
    exact encWordPauseResult_mk_polyTime hmReal hmDummy hcont
  have hafterNf1 : IsPPTOn E5 encWordPauseResult fun u =>
      let initOut := initOutputDecoder.decode u.1.1.1.1.2
      let c0 := Com.eval u.1.1.1.1.1.n u.1.1.1.1.1.ck
        (encCommitMsg ⟨u.1.1.1.1.1.dummyNf, initOut.ctx, 0⟩) u.1.1.2
      runPauseAfterNf1Word Com tag S bound sys nfGen preRounds challengeSpends adv
        (⟨u.1.1.1.1.1, initOut, u.1.1.1.2, c0, u.1.2⟩, u.2) := by
    refine (isPPTOn_runPauseAfterNf1Word Com tag htag S bound hbound sys nfGen hnfGen
      preRounds challengeSpends hpreRounds hchallengeSpends adv hadv).preprocess ?_
    dsimp only [E5, E4, E3, E2, E1, E0] at hdec5 hc0'' ⊢
    have hctx : ComputableInPolyTime
        (fun u : ((((WordRunPauseArgs × List Bool) × List Bool) × List Bool) × List Bool) ×
            List Bool =>
          WordPauseAfterPi0Ctx.mk u.1.1.1.1.1 (initOutputDecoder.decode u.1.1.1.1.2)
            u.1.1.1.2 _ u.1.2)
        (encPair (encPair (encPair (encPair (encPair encWordRunPauseArgs encBits) encBits) encBits)
          encBits) encBits)
        encWordPauseAfterPi0Ctx :=
      encWordPauseAfterPi0Ctx_mk_polyTime (by fun_prop) hdec5 (by fun_prop) hc0'' (by fun_prop)
    exact hctx.prod (ComputableInPolyTime.snd _ _)
  have hif2 := IsPPTOn.cond hcut1 hiss1.isPPTOn hafterNf1
  have htail0 := IsPPTOn.bind_pair hr0 (IsPPTOn.bind_pair hpi0 (IsPPTOn.bind_pair hnf1 hif2))
  have hif1 := IsPPTOn.cond hcut0 hiss0.isPPTOn htail0
  have hif0 := IsPPTOn.cond hbnds hdone.isPPTOn (IsPPTOn.bind_pair hnf0 hif1)
  exact (IsPPTOn.bind_pair hinit hif0).congr fun u => by
    simp only [runPauseWord, ProbComp.eval_bind, ProbComp.eval_pure,
      apply_ite ProbComp.eval, decide_eq_true_eq]

private theorem eval_runPauseWord_eq
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (preRounds challengeSpends : ℕ → ℕ)
    (adv : WordUnlinkAdversary) (n : ℕ) (ck dummyNf : List Bool) (b : Bool) (cutoff : ℕ) :
    (ProbComp.eval (runPauseWord Com tag S bound sys nfGen preRounds challengeSpends adv
        ⟨n, ck, dummyNf, b, cutoff⟩)).map
        (WordPauseResult.toTyped (preRounds n) (challengeSpends n)) =
      ProbComp.eval (Unlinkability.runPause
        ⟨Com.openingCommitment n, nfGen n, tag n, S.toScheme n, bound n, sys.prover n, ck,
          dummyNf⟩
        (adv.toTyped (preRounds n) (challengeSpends n) n) b cutoff) := by
  simp only [runPauseWord, runPause, ProbComp.eval_bind, PMF.map_bind, WordUnlinkAdversary.toTyped,
    ProbComp.eval_map, PMF.bind_map, Function.comp_def]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun rawInit _ => ?_
  set initOut := initOutputDecoder.decode rawInit
  by_cases hbounds :
      0 < initOut.t0 && initOut.t0 < bound n && 0 < initOut.t1 && initOut.t1 < bound n
  · simp only [hbounds, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
      PMF.map_bind]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun nf0 _ => ?_
    by_cases h0 : 0 = cutoff
    · simp [h0, WordPauseResult.toTyped, WordSimContinuation.toTyped]
    · simp only [h0, ↓reduceIte, ProbComp.eval_bind, PMF.map_bind,
        WordOpeningCommitment.openingCommitment, WordProverSystem.prover]
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun r0 _ => ?_
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun pi0 _ => ?_
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun nf1 _ => ?_
      by_cases h1 : 1 = cutoff
      · simp [h1, WordPauseResult.toTyped, WordSimContinuation.toTyped]
      · simp only [h1, ↓reduceIte, runPauseAfterNf1Word, ProbComp.eval_bind, ProbComp.eval_map,
          PMF.map_bind, PMF.bind_map, Function.comp_def]
        refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun r1 _ => ?_
        refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun pi1 _ => ?_
        refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun rawIss _ => ?_
        let issResp := issueRespDecoder.decode rawIss
        let c0 := Com.eval n ck (encCommitMsg ⟨dummyNf, initOut.ctx, 0⟩) r0
        let c1 := Com.eval n ck (encCommitMsg ⟨dummyNf, initOut.ctx, 0⟩) r1
        by_cases hiss : S.verify initOut.pk (tag n c0 0) issResp.s0 &&
            S.verify initOut.pk (tag n c1 0) issResp.s1
        · dsimp only [issResp, c0, c1] at hiss ⊢
          simp only [hiss, WordSignatureScheme.toScheme_verify, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, runPrePauseWord]
          simpa only [Nat.sub_self, WordOpeningCommitment.openingCommitment,
            WordProverSystem.prover, WordUnlinkAdversary.toTyped] using
            run_prePauseIterate_eq preRounds challengeSpends Com tag S bound sys nfGen adv n ck
              dummyNf initOut.pk initOut.ctx b cutoff (preRounds n) (le_refl _)
              ⟨nf0, initOut.t0, 0⟩ ⟨nf1, initOut.t1, 0⟩ issResp.st
        · dsimp only [issResp, c0, c1] at hiss ⊢
          have hissF : (S.verify initOut.pk (tag n c0 0) (issueRespDecoder.decode rawIss).s0 &&
              S.verify initOut.pk (tag n c1 0) (issueRespDecoder.decode rawIss).s1) = false :=
            Bool.eq_false_iff.mpr hiss
          dsimp only [c0, c1] at hissF
          simp only [hissF, WordSignatureScheme.toScheme_verify, Bool.not_false, ↓reduceIte,
            ProbComp.eval_pure, PMF.pure_map]
          rfl
  · have hbF : (0 < initOut.t0 && initOut.t0 < bound n && 0 < initOut.t1 &&
        initOut.t1 < bound n) = false := Bool.eq_false_iff.mpr hbounds
    simp [hbF, WordPauseResult.toTyped, WordSimContinuation.toTyped]

/-- Word-level `Encryption.WordAdversary` hiding reduction realizing
`Unlinkability.unlinkHidingReduction` via dyadic slot sampling (`sampleDyadicIndex`). -/
noncomputable def unlinkHidingReductionWord
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (preRounds challengeSpends : ℕ → ℕ)
    (adv : WordUnlinkAdversary) : Encryption.WordAdversary where
  choose n keyWord := do
    let ck := ((Decoder.pair Decoder.unary Decoder.bits).decode keyWord).2
    let total := 2 + preRounds n + challengeSpends n
    let hop ← ProbComp.sampleDyadicIndex total
    if hop < total then
      let dummyNf ← nfGen n
      let b ← ProbComp.uniform Bool
      let res ← runPauseWord Com tag S bound sys nfGen preRounds challengeSpends adv
        ⟨n, ck, dummyNf, b, hop⟩
      return ((encCommitMsg res.msgReal, encCommitMsg res.msgDummy),
        encWordUnlinkHidingState ⟨ck, dummyNf, b, hop, res.cont⟩)
    else
      let dummyMsg := encCommitMsg ⟨[], [], 0⟩
      return ((dummyMsg, dummyMsg), encWordUnlinkHidingState ⟨ck, [], true, 0, .done false⟩)
  guess n stateWord cStar := do
    let st := wordUnlinkHidingStateDecoder.decode stateWord
    let g ← resumeAfterComWord Com tag S bound sys nfGen preRounds challengeSpends adv n st cStar
    return decide (g = st.b)

/-- `unlinkHidingReductionWord` is uniform strict PPT (`Encryption.WordAdversary.IsPPT`). -/
theorem isPPT_unlinkHidingReductionWord
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encNat)) encBits)
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (sys : WordProverSystem) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (preRounds challengeSpends : ℕ → ℕ)
    (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
    (hchallengeSpends : ComputableInPolyTime challengeSpends encUnary encUnary)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    (unlinkHidingReductionWord Com tag S bound sys nfGen preRounds challengeSpends adv).IsPPT := by
  constructor
  · let E0 := encPair encUnary encBits
    let E1 := encPair E0 encUnary
    let E2 := encPair E1 encBits
    let E3 := encPair E2 encBool
    let EOut := Encryption.encChoiceOut encBits
    have htotal : ComputableInPolyTime
        (fun p : ℕ × List Bool => 2 + preRounds p.1 + challengeSpends p.1) E0 encUnary := by
      have hn : ComputableInPolyTime (fun p : ℕ × List Bool => p.1) E0 encUnary := by
        dsimp only [E0]; fun_prop
      exact ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (.const 2) (hpreRounds.comp hn))
        (hchallengeSpends.comp hn)
    have hhop : IsPPTOn E0 encUnary
        (fun p => ProbComp.sampleDyadicIndex (2 + preRounds p.1 + challengeSpends p.1)) :=
      Cslib.Probability.isPPTOn_sampleDyadicIndex htotal
    have hcond : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × ℕ =>
          decide (q.2 < 2 + preRounds q.1.1 + challengeSpends q.1.1)) E1 encBool :=
      ComputableInPolyTime.unary_lt' (ComputableInPolyTime.snd E0 encUnary)
        (htotal.comp (ComputableInPolyTime.fst E0 encUnary))
    have hck1 : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × ℕ =>
          ((Decoder.pair Decoder.unary Decoder.bits).decode q.1.2).2) E1 encBits :=
      (ComputableInPolyTime.snd encUnary encBits).comp
        ((Decoder.pair Decoder.unary Decoder.bits).computableInPolyTime.comp
          (by dsimp only [E1, E0]; fun_prop))
    have hnf : IsPPTOn E1 encBits fun q => nfGen q.1.1 :=
      hnfGen.preprocess (by dsimp only [E1, E0]; fun_prop)
    have hb : IsPPTOn E2 encBool fun _ => ProbComp.uniform Bool := by ppt
    have hpause : IsPPTOn E3 encWordPauseResult fun s =>
        let ck := ((Decoder.pair Decoder.unary Decoder.bits).decode s.1.1.1.2).2
        runPauseWord Com tag S bound sys nfGen preRounds challengeSpends adv
          ⟨s.1.1.1.1, ck, s.1.2, s.2, s.1.1.2⟩ := by
      refine (isPPTOn_runPauseWord Com tag htag S bound hbound sys nfGen hnfGen
        preRounds challengeSpends hpreRounds hchallengeSpends adv hadv).preprocess ?_
      have hck3 := (hck1.comp (ComputableInPolyTime.fst E1 encBits)).comp
        (ComputableInPolyTime.fst E2 encBool)
      dsimp only [E3, E2, E1, E0]
      exact encWordRunPauseArgs_mk_polyTime (by fun_prop) hck3 (by fun_prop) (by fun_prop)
        (by fun_prop)
    have hret : ComputableInPolyTime
        (fun r : ((((ℕ × List Bool) × ℕ) × List Bool) × Bool) × WordPauseResult =>
          let ck := ((Decoder.pair Decoder.unary Decoder.bits).decode r.1.1.1.1.2).2
          ((encCommitMsg r.2.msgReal, encCommitMsg r.2.msgDummy),
            encWordUnlinkHidingState
              ⟨ck, r.1.1.2, r.1.2, r.1.1.1.2, r.2.cont⟩)) (encPair E3 encWordPauseResult) EOut := by
      have hckR := ((hck1.comp (ComputableInPolyTime.fst E1 encBits)).comp
        (ComputableInPolyTime.fst E2 encBool)).comp
        (ComputableInPolyTime.fst E3 encWordPauseResult)
      have hmReal : ComputableInPolyTime
          (fun r : ((((ℕ × List Bool) × ℕ) × List Bool) × Bool) × WordPauseResult =>
            encCommitMsg r.2.msgReal) (encPair E3 encWordPauseResult) encBits :=
        ComputableInPolyTime.encoding_comp (by dsimp only [E3, E2, E1, E0]; fun_prop)
      have hmDummy : ComputableInPolyTime
          (fun r : ((((ℕ × List Bool) × ℕ) × List Bool) × Bool) × WordPauseResult =>
            encCommitMsg r.2.msgDummy) (encPair E3 encWordPauseResult) encBits :=
        ComputableInPolyTime.encoding_comp (by dsimp only [E3, E2, E1, E0]; fun_prop)
      have hst : ComputableInPolyTime
          (fun r : ((((ℕ × List Bool) × ℕ) × List Bool) × Bool) × WordPauseResult =>
            encWordUnlinkHidingState ⟨((Decoder.pair Decoder.unary Decoder.bits).decode
              r.1.1.1.1.2).2, r.1.1.2, r.1.2, r.1.1.1.2, r.2.cont⟩)
          (encPair E3 encWordPauseResult) encBits := by
        refine ComputableInPolyTime.encoding_comp ?_
        dsimp only [E3, E2, E1, E0]
        exact encWordUnlinkHidingState_mk_polyTime hckR (by fun_prop) (by fun_prop)
          (by fun_prop) (by fun_prop)
      exact (hmReal.prod hmDummy).prod hst
    have hifTrue :=
      IsPPTOn.bind_pair hnf (IsPPTOn.bind_pair hb (IsPPTOn.bind_pair hpause hret.isPPTOn))
    have hifFalse : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × ℕ =>
          let ck := ((Decoder.pair Decoder.unary Decoder.bits).decode q.1.2).2
          let dummyMsg := encCommitMsg ⟨[], [], 0⟩
          ((dummyMsg, dummyMsg), encWordUnlinkHidingState ⟨ck, [], true, 0, .done false⟩))
        E1 EOut := by
      have hdm : ComputableInPolyTime (fun _ : (ℕ × List Bool) × ℕ => encCommitMsg ⟨[], [], 0⟩)
          E1 encBits := .const _
      have hst : ComputableInPolyTime
          (fun q : (ℕ × List Bool) × ℕ => encWordUnlinkHidingState
            ⟨((Decoder.pair Decoder.unary Decoder.bits).decode q.1.2).2, [], true, 0, .done false⟩)
          E1 encBits :=
        ComputableInPolyTime.encoding_comp
          (encWordUnlinkHidingState_mk_polyTime hck1 (.const []) (.const true) (.const 0)
            (encWordSimContinuation_done_polyTime (.const false)))
      exact (hdm.prod hdm).prod hst
    exact (IsPPTOn.bind_pair hhop (IsPPTOn.cond hcond hifTrue hifFalse.isPPTOn)).congr fun p => by
      simp only [unlinkHidingReductionWord, ProbComp.eval_bind, ProbComp.eval_pure,
        apply_ite ProbComp.eval, decide_eq_true_eq]
  · have hres : IsPPTOn Encryption.encGuessInput encBool fun p =>
        resumeAfterComWord Com tag S bound sys nfGen preRounds challengeSpends adv p.1
          (wordUnlinkHidingStateDecoder.decode p.2.1) p.2.2 := by
      have hdec := wordUnlinkHidingStateDecoder.computableInPolyTime.comp
        ((ComputableInPolyTime.fst encBits encBits).comp
          (ComputableInPolyTime.snd encUnary (encPair encBits encBits)))
      exact (isPPTOn_resumeAfterComWord Com tag htag S bound hbound sys nfGen hnfGen
        preRounds challengeSpends hpreRounds hchallengeSpends adv hadv).preprocess
        ((ComputableInPolyTime.fst encUnary (encPair encBits encBits)).prod
          (hdec.prod ((ComputableInPolyTime.snd encBits encBits).comp
            (ComputableInPolyTime.snd encUnary (encPair encBits encBits)))))
    have hfin : ComputableInPolyTime
        (fun q : (ℕ × List Bool × List Bool) × Bool =>
          decide (q.2 = (wordUnlinkHidingStateDecoder.decode q.1.2.1).b))
        (encPair Encryption.encGuessInput encBool) encBool := by
      have hdec := wordUnlinkHidingStateDecoder.computableInPolyTime.comp
        (((ComputableInPolyTime.fst encBits encBits).comp
          (ComputableInPolyTime.snd encUnary (encPair encBits encBits))).comp
            (ComputableInPolyTime.fst Encryption.encGuessInput encBool))
      exact (ComputableInPolyTime.snd Encryption.encGuessInput encBool).decide_eq'
        (encWordUnlinkHidingState_b_polyTime hdec)
    exact (hres.map_with (f := fun p g =>
        decide (g = (wordUnlinkHidingStateDecoder.decode p.2.1).b)) hfin).congr
      fun p => by
        simp only [← bind_pure_comp, unlinkHidingReductionWord,
          ProbComp.eval_bind, ProbComp.eval_pure]

/-- Exact scaled hiding-advantage correspondence between `Unlinkability.unlinkHidingReduction`
and `unlinkHidingReductionWord` at security parameter `n`. -/
theorem advantage_hidingGame_unlinkHidingReductionWord_eq
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (preRounds challengeSpends : ℕ → ℕ)
    (adv : WordUnlinkAdversary) (n : ℕ) :
    ((2 + preRounds n + challengeSpends n : ℕ) : ℝ) *
        (Experiment.advantage
          ((Com.openingCommitment n).toScheme.hidingExperiment
            (unlinkHidingReduction (Com.openingCommitment n) (nfGen n) (tag n) (S.toScheme n)
              (bound n) (sys.prover n) (adv.toTyped (preRounds n) (challengeSpends n) n)) false)
          ((Com.openingCommitment n).toScheme.hidingExperiment
            (unlinkHidingReduction (Com.openingCommitment n) (nfGen n) (tag n) (S.toScheme n)
              (bound n) (sys.prover n) (adv.toTyped (preRounds n) (challengeSpends n) n)) true) :
          ℝ) =
      ((dyadicSize (2 + preRounds n + challengeSpends n) : ℕ) : ℝ) *
        (Game.advantage
          (Com.toCommitmentScheme.hidingGame Com.keyDist
            (unlinkHidingReductionWord Com tag S bound sys nfGen preRounds challengeSpends adv)
            false n)
          (Com.toCommitmentScheme.hidingGame Com.keyDist
            (unlinkHidingReductionWord Com tag S bound sys nfGen preRounds challengeSpends adv)
            true n) : ℝ) := by
  let N : ℕ := 2 + preRounds n + challengeSpends n
  let D : ℕ := dyadicSize N
  have hNpos : 0 < N := by dsimp only [N]; omega
  have : NeZero N := ⟨hNpos.ne'⟩
  have hle : N ≤ D := (lt_dyadicSize N).le
  let slotGame (bHide : Bool) (slot : ℕ) : Game := do
    let ck ← ProbComp.eval (Com.keyGen n)
    let dummyNf ← ProbComp.eval (nfGen n)
    let b ← ProbComp.eval (ProbComp.uniform Bool)
    let res ← ProbComp.eval (runPauseWord Com tag S bound sys nfGen preRounds challengeSpends adv
      ⟨n, ck, dummyNf, b, slot⟩)
    let r ← ProbComp.eval (Com.openSample n)
    let cStar := Com.eval n ck
      (encCommitMsg (if bHide then res.msgDummy else res.msgReal)) r
    let g ← ProbComp.eval
      (resumeAfterComWord Com tag S bound sys nfGen preRounds challengeSpends adv
        n ⟨ck, dummyNf, b, slot, res.cont⟩ cStar)
    return decide (g = b)
  have hTyped (bHide : Bool) :
      ProbComp.eval ((Com.openingCommitment n).toScheme.hidingExperiment
        (unlinkHidingReduction (Com.openingCommitment n) (nfGen n) (tag n) (S.toScheme n)
          (bound n) (sys.prover n) (adv.toTyped (preRounds n) (challengeSpends n) n)) bHide) =
        (PMF.uniformOfFintype (Fin N)).bind fun h => slotGame bHide h.val := by
    simp only [Commitment.Scheme.hidingExperiment, lrExperiment, unlinkHidingReduction,
      OpeningCommitment.toScheme, Commitment.Scheme.commitment,
      WordOpeningCommitment.openingCommitment, WordProverSystem.prover, ProbComp.eval_bind,
      ProbComp.eval_map, ProbComp.eval_pure, ↓reduceIte, PMF.bind_bind, PMF.pure_bind,
      PMF.bind_map, Function.comp_def, N]
    conv_lhs => enter [2, ck, 2, dummyNf]; rw [PMF.bind_comm]
    conv_lhs => enter [2, ck]; rw [PMF.bind_comm]
    rw [PMF.bind_comm, ProbComp.eval_uniform (Fin N)]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun h _ => ?_
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ck _ => ?_
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun dummyNf _ => ?_
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun b _ => ?_
    have hpause := eval_runPauseWord_eq Com tag S bound sys nfGen preRounds challengeSpends adv
      n ck dummyNf b h.val
    simp only [WordOpeningCommitment.openingCommitment, WordProverSystem.prover] at hpause
    rw [← hpause, PMF.bind_map]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun wres _ => ?_
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun r _ => ?_
    have hsel : (MessagePair.mk wres.msgReal wres.msgDummy).select bHide =
        if bHide then wres.msgDummy else wres.msgReal := by
      cases bHide <;> rfl
    simp only [WordPauseResult.toTyped, hsel]
    have hres :=
      eval_resumeAfterComWord_eq Com tag S bound sys nfGen preRounds challengeSpends adv n
        ⟨ck, dummyNf, b, h.val, wres.cont⟩
        (Com.eval n ck (encCommitMsg (if bHide then wres.msgDummy else wres.msgReal)) r)
    simp only [WordOpeningCommitment.openingCommitment, WordProverSystem.prover] at hres
    exact congrArg (PMF.bind · fun g => PMF.pure (decide (g = b))) hres.symm
  have hWord (bHide : Bool) :
      Com.toCommitmentScheme.hidingGame Com.keyDist
          (unlinkHidingReductionWord Com tag S bound sys nfGen preRounds challengeSpends adv)
          bHide n =
        (PMF.uniformOfFintype (Fin D)).bind
          fun h => if h.val < N then slotGame bHide h.val else PMF.pure false := by
    simp only [CommitmentScheme.hidingGame, CommitmentScheme.hidingForKey,
      WordOpeningCommitment.keyDist, WordOpeningCommitment.toCommitmentScheme,
      unlinkHidingReductionWord, PMF.monad_bind_eq_bind, ProbComp.eval_bind, PMF.bind_bind,
      PMF.bind_map, Function.comp_def, Decoder.decode_enc, and_true, D, N]
    rw [PMF.bind_comm]
    simp only [ProbComp.eval_sampleDyadicIndex, PMF.bind_map, Function.comp_def]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun h _ => ?_
    by_cases hlt : h.val < 2 + preRounds n + challengeSpends n
    · simp only [hlt, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
        PMF.pure_bind, wordUnlinkHidingStateDecoder.decode_enc]
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ck _ => ?_
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun dummyNf _ => ?_
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun b _ => ?_
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun wres _ => ?_
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun r _ => ?_
      cases bHide <;> rfl
    · simp only [hlt, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind,
        wordUnlinkHidingStateDecoder.decode_enc, resumeAfterComWord, Bool.false_eq_true,
        decide_false, PMF.bind_const]
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hDne : (D : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne D
  have hLHS :
      (N : ℝ) * ((Game.succProbability (ProbComp.eval
          ((Com.openingCommitment n).toScheme.hidingExperiment
            (unlinkHidingReduction (Com.openingCommitment n) (nfGen n) (tag n) (S.toScheme n)
              (bound n) (sys.prover n) (adv.toTyped (preRounds n) (challengeSpends n) n))
            false)) : ℝ) -
        Game.succProbability (ProbComp.eval
          ((Com.openingCommitment n).toScheme.hidingExperiment
            (unlinkHidingReduction (Com.openingCommitment n) (nfGen n) (tag n) (S.toScheme n)
              (bound n) (sys.prover n) (adv.toTyped (preRounds n) (challengeSpends n) n))
            true))) =
      ∑ i ∈ Finset.range N,
        ((Game.succProbability (slotGame false i) : ℝ) -
          Game.succProbability (slotGame true i)) := by
    rw [hTyped false, hTyped true, Game.succProbability_uniform, Game.succProbability_uniform]
    simp only [NNReal.coe_div, NNReal.coe_sum, NNReal.coe_natCast, Fintype.card_fin, ← sub_div,
      ← Finset.sum_sub_distrib, mul_div_cancel₀ _ hNne]
    exact Fin.sum_univ_eq_sum_range (fun i =>
      (Game.succProbability (slotGame false i) : ℝ) - Game.succProbability (slotGame true i)) _
  have hRHS :
      (D : ℝ) * ((Game.succProbability
          (Com.toCommitmentScheme.hidingGame Com.keyDist
            (unlinkHidingReductionWord Com tag S bound sys nfGen preRounds challengeSpends adv)
            false n) : ℝ) -
        Game.succProbability
          (Com.toCommitmentScheme.hidingGame Com.keyDist
            (unlinkHidingReductionWord Com tag S bound sys nfGen preRounds challengeSpends adv)
            true n)) =
      ∑ i ∈ Finset.range N,
        ((Game.succProbability (slotGame false i) : ℝ) -
          Game.succProbability (slotGame true i)) := by
    rw [hWord false, hWord true, Game.succProbability_uniform, Game.succProbability_uniform]
    simp only [NNReal.coe_div, NNReal.coe_sum, NNReal.coe_natCast, Fintype.card_fin, ← sub_div,
      ← Finset.sum_sub_distrib, mul_div_cancel₀ _ hDne]
    have hdiff (i : Fin D) :
        (Game.succProbability (if i.val < N then slotGame false i.val else PMF.pure false) : ℝ) -
          Game.succProbability (if i.val < N then slotGame true i.val else PMF.pure false) =
        if i.val < N then
          (Game.succProbability (slotGame false i.val) : ℝ) -
            Game.succProbability (slotGame true i.val) else 0 := by
      split_ifs <;> simp [Game.succProbability]
    simp only [hdiff]
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < N then
      (Game.succProbability (slotGame false i) : ℝ) - Game.succProbability (slotGame true i)
      else 0), ← Finset.sum_range_add_sum_Ico _ hle]
    simp +contextual [Finset.sum_ite_of_true, Finset.sum_ite_of_false]
  simp only [Experiment.advantage, Game.coe_advantage]
  rw [← Nat.abs_cast N, ← Nat.abs_cast D, ← abs_mul, ← abs_mul, hLHS, hRHS]

end HidingReduction

/-! ### 5. Word-level unlinkability game and concrete/asymptotic security -/

section WordUnlinkabilityGame

/-- Word-level adaptive malicious-issuer unlinkability experiment at security parameter `n`. -/
noncomputable def unlinkabilityWordGame
    (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
    (tag : ℕ → List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (bound : ℕ → ℕ) (sys : WordProverSystem) (preRounds challengeSpends : ℕ → ℕ)
    (adv : WordUnlinkAdversary) (b : Bool) (n : ℕ) : Game :=
  unlinkabilityExperiment (Com.openingCommitment n) (nfGen n) (tag n) (S.toScheme n)
    (bound n) (sys.prover n) (adv.toTyped (preRounds n) (challengeSpends n) n) b

/-- Concrete adaptive malicious-issuer unlinkability advantage bound for `unlinkabilityWordGame`
via `zkDistinguisherWord` against `multiProofZKWordGame` and `unlinkHidingReductionWord` against
`Com.toCommitmentScheme.hidingGame`. -/
theorem unlinkabilityWordGame_advantage_le
    (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
    (tag : ℕ → List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (bound : ℕ → ℕ) (sys : WordProverSystem) (proofBound : ℕ → ℕ → ℕ)
    (hproofBoundP : ∀ n ck stmtWord witWord pi,
      pi ∈ (ProbComp.eval (sys.prove n ck stmtWord witWord)).support →
        pi.length ≤ proofBound n (ck.length + stmtWord.length + witWord.length))
    (hproofBoundS : ∀ n ck stmtWord pi,
      pi ∈ (ProbComp.eval (sys.simulate n ck stmtWord)).support →
        pi.length ≤ proofBound n (ck.length + stmtWord.length))
    (hproofMono : ∀ n L₁ L₂, L₁ ≤ L₂ → proofBound n L₁ ≤ proofBound n L₂)
    (preRounds challengeSpends : ℕ → ℕ) (adv : WordUnlinkAdversary) (n : ℕ) :
    (Game.advantage
      (unlinkabilityWordGame Com nfGen tag S bound sys preRounds challengeSpends adv false n)
      (unlinkabilityWordGame Com nfGen tag S bound sys preRounds challengeSpends adv true n) :
        ℝ) ≤
      2 * (Game.advantage
        (multiProofZKWordGame Com tag S bound sys
          (zkDistinguisherWord Com nfGen tag S bound proofBound preRounds challengeSpends adv)
          true n)
        (multiProofZKWordGame Com tag S bound sys
          (zkDistinguisherWord Com nfGen tag S bound proofBound preRounds challengeSpends adv)
          false n) : ℝ) +
        2 * ((dyadicSize (2 + preRounds n + challengeSpends n) : ℕ) : ℝ) *
          (Game.advantage
            (Com.toCommitmentScheme.hidingGame Com.keyDist
              (unlinkHidingReductionWord Com tag S bound sys nfGen preRounds challengeSpends adv)
              false n)
            (Com.toCommitmentScheme.hidingGame Com.keyDist
              (unlinkHidingReductionWord Com tag S bound sys nfGen preRounds challengeSpends adv)
              true n) : ℝ) := by
  have hbase := unlinkabilityExperiment_advantage_le (Com.openingCommitment n) (nfGen n) (tag n)
    (S.toScheme n) (bound n) (sys.prover n) (adv.toTyped (preRounds n) (challengeSpends n) n)
  have hzkT := eval_multiProofZKWordGame_eq Com nfGen tag S bound sys proofBound hproofBoundP
    hproofBoundS hproofMono preRounds challengeSpends adv true n
  have hzkF := eval_multiProofZKWordGame_eq Com nfGen tag S bound sys proofBound hproofBoundP
    hproofBoundS hproofMono preRounds challengeSpends adv false n
  simp only [↓reduceIte, Bool.false_eq_true] at hzkT hzkF
  have hhide := advantage_hidingGame_unlinkHidingReductionWord_eq Com tag S bound sys nfGen
    preRounds challengeSpends adv n
  rw [← hzkT, ← hzkF] at hbase
  rw [mul_assoc, hhide, ← mul_assoc] at hbase
  exact hbase

/-- Asymptotic adaptive malicious-issuer unlinkability for uniform strict-PPT word adversaries with
additive per-round state growth: assuming polynomial-time `Com`, `nfGen`, `tag`, `bound`,
`preRounds`, `challengeSpends`, a polynomial-time valid-signature length bound for `S`, multi-proof
computational zero knowledge (`WordMultiProofZK`), and commitment hiding
(`Com.toCommitmentScheme.ComputationalHiding`), every uniform strict-PPT `WordUnlinkAdversary`
with additive per-round state growth has negligible advantage in `unlinkabilityWordGame`. -/
theorem negligible_unlinkabilityWordGame_of_wordMultiProofZK
    (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      encSecParamKeyBound encBits)
    (S : WordSignatureScheme)
    (hsigVerify : ∃ sigVerifyBound : ℕ → ℕ → ℕ,
      ComputableInPolyTime (fun p : ℕ × ℕ => sigVerifyBound p.1 p.2) encNatPair encUnary ∧
      ∀ n pk msg sig, S.verify pk msg sig = true →
        sig.length ≤ sigVerifyBound n (pk.length + msg.length))
    (bound : ℕ → ℕ) (hbound : ComputableInPolyTime bound encUnary encNat)
    (sys : WordProverSystem) (preRounds challengeSpends : ℕ → ℕ)
    (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
    (hchallengeSpends : ComputableInPolyTime challengeSpends encUnary encUnary)
    (hzk : WordMultiProofZK Com tag S bound sys)
    (hhide : Com.toCommitmentScheme.ComputationalHiding Com.keyDist)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    Negligible fun n =>
      Game.advantage
        (unlinkabilityWordGame Com nfGen tag S bound sys preRounds challengeSpends adv false n)
        (unlinkabilityWordGame Com nfGen tag S bound sys preRounds challengeSpends adv true n) := by
  obtain ⟨proofBound, hproofPoly, hproofMono, hproofP, hproofS⟩ := sys.exists_proof_length_bound
  obtain ⟨sigVerifyBound, hsigPoly, hsigBound⟩ := hsigVerify
  have hZK := hzk (zkDistinguisherWord Com nfGen tag S bound proofBound preRounds challengeSpends
      adv)
    (isOraclePPT_zkDistinguisherWord Com nfGen hnfGen tag htag S sigVerifyBound hsigPoly hsigBound
      bound hbound proofBound hproofPoly preRounds challengeSpends hpreRounds hchallengeSpends
      adv hadv)
  have hHide := hhide
    (unlinkHidingReductionWord Com tag S bound sys nfGen preRounds challengeSpends adv)
    (isPPT_unlinkHidingReductionWord Com tag htag S bound hbound sys nfGen hnfGen preRounds
      challengeSpends hpreRounds hchallengeSpends adv hadv)
  have hprePoly : PolynomiallyBounded preRounds := by
    obtain ⟨c, d, h⟩ := hpreRounds.polyBounded_length.exists_le
    exact polynomiallyBounded_iff_le.mpr ⟨c, d, by
      simpa only [encUnary_apply, List.length_replicate] using h⟩
  have hchalPoly : PolynomiallyBounded challengeSpends := by
    obtain ⟨c, d, h⟩ := hchallengeSpends.polyBounded_length.exists_le
    exact polynomiallyBounded_iff_le.mpr ⟨c, d, by
      simpa only [encUnary_apply, List.length_replicate] using h⟩
  have hdyadPoly :
      PolynomiallyBounded (fun n => 2 * dyadicSize (2 + preRounds n + challengeSpends n)) := by
    fun_prop
  have htwoPoly : PolynomiallyBounded (fun _ : ℕ => 2) := by fun_prop
  have hdom := (hZK.polynomiallyBounded_mul htwoPoly).add_fun
    (hHide.polynomiallyBounded_mul hdyadPoly)
  refine negligible_of_le hdom fun n => ?_
  rw [← NNReal.coe_le_coe]
  have hle := unlinkabilityWordGame_advantage_le Com nfGen tag S bound sys proofBound hproofP
    hproofS hproofMono preRounds challengeSpends adv n
  refine hle.trans_eq (by
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_mul]
    ring)

end WordUnlinkabilityGame

end Cslib.Crypto.AnonymousToken.Unlinkability
