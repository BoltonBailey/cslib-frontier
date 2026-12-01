/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate


public import CslibFrontier.Crypto.Protocols.AnonymousToken.UnlinkabilityPolyTime.Encoding
-- `import all`: reads private `Encoding` cap/branch/step helpers (`computableInPolyTime_*`,
-- `isPPTOn_*`, `simComMax`/`simNoteMax`/`simPiMax`/`simQMax`/`simStepMax`,
-- `eval_ite_pure_option_bind`, `simSpendAfterOpen_bind_congr`, `simStep_iteCommit_bounds`,
-- `length_encOption_*`, `WordSimContinuation.toTyped`).
import all CslibFrontier.Crypto.Protocols.AnonymousToken.UnlinkabilityPolyTime.Encoding
-- `import all`: reads private `Unlinkability` simulator hybrids (`runPause`, `resumeAfterCom`,
-- `preLoopSim`, `challengeLoopSim`) for exact law equalities.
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
# Simulator loops and post-commitment resumption for `unlinkHidingReductionWord`

Defines and certifies the word-level simulator challenge and pre-challenge loops
(`runSimChalLoopWord`, `runSimPreLoopWord`) together with post-commitment continuation resumption
(`resumeAfterComWord`).
-/

@[expose] public section

namespace Cslib.Crypto.AnonymousToken.Unlinkability

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

section SimLoops

/-- Word-level challenge-spend simulator loop state. -/
structure WordSimChalState where
  /-- Issuer public signature verification key `pk`. -/
  pk : List Bool
  /-- Context `ctx`. -/
  ctx : List Bool
  /-- Active simulated note `(nf, bal, ref)`. -/
  noteAct : SimNote (List Bool)
  /-- Tracked balance on the opposite branch. -/
  balOther : ℕ
  /-- Tracked refund on the opposite branch. -/
  refOther : ℕ
  /-- Adversary state word `st`. -/
  st : List Bool
  /-- Challenge round index `j` (unary). -/
  j : ℕ

/-- Word encoding of `WordSimChalState`. -/
enc_structure encWordSimChalState : WordSimChalState where
  pk : encBits, ctx : encBits, noteAct : encSimNote, balOther : encNat, refOther : encNat,
  st : encBits, j : encUnary

attribute [fun_prop] encWordSimChalState_pk_polyTime encWordSimChalState_ctx_polyTime
  encWordSimChalState_noteAct_polyTime encWordSimChalState_balOther_polyTime
  encWordSimChalState_refOther_polyTime encWordSimChalState_st_polyTime
  encWordSimChalState_j_polyTime encWordSimChalState_mk_polyTime

/-- Captured inputs for the standalone simulator challenge loop `runSimChalLoopWord`. -/
structure WordSimChalArgs where
  /-- Security parameter `n` (unary). -/
  n : ℕ
  /-- Commitment key `ck`. -/
  ck : List Bool
  /-- Sampled dummy nullifier `dummyNf`. -/
  dummyNf : List Bool
  /-- Commitment replacement cutoff slot `cutoff` (unary). -/
  cutoff : ℕ
  /-- Remaining iterations `rem` (unary). -/
  rem : ℕ
  /-- Initial simulator challenge loop state. -/
  init : WordSimChalState

/-- Word encoding of `WordSimChalArgs`. -/
enc_structure encWordSimChalArgs : WordSimChalArgs where
  n : encUnary, ck : encBits, dummyNf : encBits, cutoff : encUnary, rem : encUnary,
  init : encWordSimChalState

attribute [fun_prop] encWordSimChalArgs_n_polyTime encWordSimChalArgs_ck_polyTime
  encWordSimChalArgs_dummyNf_polyTime encWordSimChalArgs_cutoff_polyTime
  encWordSimChalArgs_rem_polyTime encWordSimChalArgs_init_polyTime encWordSimChalArgs_mk_polyTime

/-- Loop state for the word-level simulator pre-challenge spend loop. -/
structure WordSimPreState where
  /-- Issuer public signature verification key `pk`. -/
  pk : List Bool
  /-- Context `ctx`. -/
  ctx : List Bool
  /-- Client `0` simulated note `(nf, bal, ref)`. -/
  note0 : SimNote (List Bool)
  /-- Client `1` simulated note `(nf, bal, ref)`. -/
  note1 : SimNote (List Bool)
  /-- Adversary state word `st`. -/
  st : List Bool
  /-- Pre-challenge round index `i` (unary). -/
  i : ℕ

/-- Word encoding of `WordSimPreState`. -/
enc_structure encWordSimPreState : WordSimPreState where
  pk : encBits, ctx : encBits, note0 : encSimNote, note1 : encSimNote, st : encBits, i : encUnary

attribute [fun_prop] encWordSimPreState_pk_polyTime encWordSimPreState_ctx_polyTime
  encWordSimPreState_note0_polyTime encWordSimPreState_note1_polyTime
  encWordSimPreState_st_polyTime encWordSimPreState_i_polyTime encWordSimPreState_mk_polyTime

/-- Captured inputs for the standalone simulator pre-challenge loop `runSimPreLoopWord`. -/
structure WordSimPreArgs where
  /-- Security parameter `n` (unary). -/
  n : ℕ
  /-- Commitment key `ck`. -/
  ck : List Bool
  /-- Sampled dummy nullifier `dummyNf`. -/
  dummyNf : List Bool
  /-- Challenge bit `b`. -/
  b : Bool
  /-- Commitment replacement cutoff slot `cutoff` (unary). -/
  cutoff : ℕ
  /-- Remaining iterations `rem` (unary). -/
  rem : ℕ
  /-- Initial simulator pre-challenge loop state. -/
  init : WordSimPreState

/-- Word encoding of `WordSimPreArgs`. -/
enc_structure encWordSimPreArgs : WordSimPreArgs where
  n : encUnary, ck : encBits, dummyNf : encBits, b : encBool, cutoff : encUnary, rem : encUnary,
  init : encWordSimPreState

attribute [fun_prop] encWordSimPreArgs_n_polyTime encWordSimPreArgs_ck_polyTime
  encWordSimPreArgs_dummyNf_polyTime encWordSimPreArgs_b_polyTime
  encWordSimPreArgs_cutoff_polyTime encWordSimPreArgs_rem_polyTime
  encWordSimPreArgs_init_polyTime encWordSimPreArgs_mk_polyTime

/-- Context passed into the tail of `simChalLoopStepWord` after sampling `nfPrime` and `rPrime`. -/
structure WordSimChalCtx where
  /-- Loop arguments `(n, ck, dummyNf, cutoff, rem, init)`. -/
  args : WordSimChalArgs
  /-- Active challenge loop state. -/
  state : WordSimChalState
  /-- Decoded challenge spend choice `(debit, st)`. -/
  choice : ChallengeChoice (List Bool)
  /-- Sampled fresh nullifier `nfPrime`. -/
  nfPrime : List Bool
  /-- Sampled commitment opening randomness `rPrime`. -/
  rPrime : List Bool

/-- Word encoding of `WordSimChalCtx`. -/
enc_structure encWordSimChalCtx : WordSimChalCtx where
  args : encWordSimChalArgs, state : encWordSimChalState, choice : encChallengeChoice,
  nfPrime : encBits, rPrime : encBits

attribute [fun_prop] encWordSimChalCtx_args_polyTime encWordSimChalCtx_state_polyTime
  encWordSimChalCtx_choice_polyTime encWordSimChalCtx_nfPrime_polyTime
  encWordSimChalCtx_rPrime_polyTime encWordSimChalCtx_mk_polyTime

/-- Tail step of `simChalLoopStepWord` after sampling `nfPrime` and `rPrime`. -/
noncomputable def simChalStepAfterOpen (preRounds : ℕ → ℕ)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (adv : WordUnlinkAdversary) (c : WordSimChalCtx) : ProbComp (Option WordSimChalState) := do
  let a := c.args
  let cs := c.state
  let choice := c.choice
  let tPrime := cs.noteAct.bal + cs.noteAct.ref - choice.debit
  let idx := 2 + preRounds a.n + cs.j
  let msg : CommitMsg (List Bool) (List Bool) :=
    if idx < a.cutoff then ⟨a.dummyNf, cs.ctx, 0⟩ else ⟨c.nfPrime, cs.ctx, tPrime⟩
  let cPrime := Com.eval a.n a.ck (encCommitMsg msg) c.rPrime
  let stmtWord := encProofStatement
    (.spend ⟨cs.pk, cs.ctx, cs.noteAct.nf, choice.debit, cPrime⟩)
  let pi ← sys.simulate a.n a.ck stmtWord
  let rawResp ← adv.finalizeChallenge a.n cs.j choice.st cs.noteAct.nf choice.debit cPrime pi
  let resp := spendRespDecoder.decode rawResp
  if !(resp.refund < bound a.n && S.verify cs.pk (tag a.n cPrime resp.refund) resp.sig) then
    return none
  else
    return some {
      pk := cs.pk
      ctx := cs.ctx
      noteAct := ⟨c.nfPrime, tPrime, resp.refund⟩
      balOther := cs.balOther + cs.refOther - choice.debit
      refOther := resp.refund
      st := resp.st
      j := cs.j + 1
    }

private theorem computableInPolyTime_simChalCPrime {Caller : Type} {encC : Caller ↪ List Bool}
    (preRounds : ℕ → ℕ) (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
    (Com : WordOpeningCommitment) {f : Caller → WordSimChalCtx}
    (hf : ComputableInPolyTime f encC encWordSimChalCtx) :
    ComputableInPolyTime
      (fun c =>
        let x := f c
        let tPrime := x.state.noteAct.bal + x.state.noteAct.ref - x.choice.debit
        let msg : CommitMsg (List Bool) (List Bool) :=
          if 2 + preRounds x.args.n + x.state.j < x.args.cutoff then
            ⟨x.args.dummyNf, x.state.ctx, 0⟩
          else ⟨x.nfPrime, x.state.ctx, tPrime⟩
        Com.eval x.args.n x.args.ck (encCommitMsg msg) x.rPrime)
      encC encBits := by
  have hn : ComputableInPolyTime (fun c => (f c).args.n) encC encUnary :=
    encWordSimChalArgs_n_polyTime (encWordSimChalCtx_args_polyTime hf)
  have hck : ComputableInPolyTime (fun c => (f c).args.ck) encC encBits :=
    encWordSimChalArgs_ck_polyTime (encWordSimChalCtx_args_polyTime hf)
  have hdum : ComputableInPolyTime (fun c => (f c).args.dummyNf) encC encBits :=
    encWordSimChalArgs_dummyNf_polyTime (encWordSimChalCtx_args_polyTime hf)
  have hcut : ComputableInPolyTime (fun c => (f c).args.cutoff) encC encUnary :=
    encWordSimChalArgs_cutoff_polyTime (encWordSimChalCtx_args_polyTime hf)
  have hst : ComputableInPolyTime (fun c => (f c).state) encC encWordSimChalState :=
    encWordSimChalCtx_state_polyTime hf
  have hctx : ComputableInPolyTime (fun c => (f c).state.ctx) encC encBits :=
    encWordSimChalState_ctx_polyTime hst
  have hj : ComputableInPolyTime (fun c => (f c).state.j) encC encUnary :=
    encWordSimChalState_j_polyTime hst
  have hnfP : ComputableInPolyTime (fun c => (f c).nfPrime) encC encBits :=
    encWordSimChalCtx_nfPrime_polyTime hf
  have hrP : ComputableInPolyTime (fun c => (f c).rPrime) encC encBits :=
    encWordSimChalCtx_rPrime_polyTime hf
  have hnote : ComputableInPolyTime (fun c => (f c).state.noteAct) encC encSimNote :=
    encWordSimChalState_noteAct_polyTime hst
  have htPrime : ComputableInPolyTime
      (fun c => (f c).state.noteAct.bal + (f c).state.noteAct.ref - (f c).choice.debit)
      encC encNat :=
    ComputableInPolyTime.binary_sub'
      (ComputableInPolyTime.binary_add'
        (encSimNote_bal_polyTime hnote) (encSimNote_ref_polyTime hnote))
      (encChallengeChoice_debit_polyTime (encWordSimChalCtx_choice_polyTime hf))
  have hidx : ComputableInPolyTime (fun c => 2 + preRounds (f c).args.n + (f c).state.j)
      encC encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 2) (hpreRounds.comp hn)) hj
  have hlt : ComputableInPolyTime
      (fun c => decide (2 + preRounds (f c).args.n + (f c).state.j < (f c).args.cutoff))
      encC encBool :=
    ComputableInPolyTime.unary_lt' hidx hcut
  have hmsgDummy : ComputableInPolyTime
      (fun c => (⟨(f c).args.dummyNf, (f c).state.ctx, 0⟩ : CommitMsg (List Bool) (List Bool)))
      encC encCommitMsg :=
    encCommitMsg_mk_polyTime hdum hctx (ComputableInPolyTime.const 0)
  have hmsgReal : ComputableInPolyTime
      (fun c => (⟨(f c).nfPrime, (f c).state.ctx,
        (f c).state.noteAct.bal + (f c).state.noteAct.ref - (f c).choice.debit⟩ :
        CommitMsg (List Bool) (List Bool))) encC encCommitMsg :=
    encCommitMsg_mk_polyTime hnfP hctx htPrime
  have hmsg : ComputableInPolyTime
      (fun c =>
        if 2 + preRounds (f c).args.n + (f c).state.j < (f c).args.cutoff then
          ⟨(f c).args.dummyNf, (f c).state.ctx, 0⟩
        else ⟨(f c).nfPrime, (f c).state.ctx,
          (f c).state.noteAct.bal + (f c).state.noteAct.ref - (f c).choice.debit⟩)
      encC encCommitMsg :=
    (ComputableInPolyTime.ite hlt hmsgDummy hmsgReal).of_enc_eq fun _ => by simp
  exact Com.eval_polyTime.comp (hn.prod (hck.prod (hmsg.encoding_comp.prod hrP)))

private theorem isPPTOn_simChalStepAfterOpen (preRounds : ℕ → ℕ)
    (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encNat)) encBits)
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (sys : WordProverSystem) (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsPPTOn encWordSimChalCtx (encOption encWordSimChalState)
      (simChalStepAfterOpen preRounds Com tag S bound sys adv) := by
  have hcom := computableInPolyTime_simChalCPrime preRounds hpreRounds Com
    (ComputableInPolyTime.id' : ComputableInPolyTime id encWordSimChalCtx encWordSimChalCtx)
  let E := encPair encWordSimChalCtx encBits
  have hcomE := computableInPolyTime_simChalCPrime preRounds hpreRounds Com
    (ComputableInPolyTime.fst encWordSimChalCtx encBits)
  let finFn : WordSimChalCtx → List Bool → ProbComp (List Bool) := fun c pi =>
    let a := c.args
    let cs := c.state
    let choice := c.choice
    let tPrime := cs.noteAct.bal + cs.noteAct.ref - choice.debit
    let idx := 2 + preRounds a.n + cs.j
    let msg : CommitMsg (List Bool) (List Bool) :=
      if idx < a.cutoff then ⟨a.dummyNf, cs.ctx, 0⟩ else ⟨c.nfPrime, cs.ctx, tPrime⟩
    let cPrime := Com.eval a.n a.ck (encCommitMsg msg) c.rPrime
    adv.finalizeChallenge a.n cs.j choice.st cs.noteAct.nf choice.debit cPrime pi
  have hfin : IsPPTOn E encBits fun p => finFn p.1 p.2 :=
    hadv.finalizeChallenge.preprocess
      ((by fun_prop : ComputableInPolyTime (fun p : WordSimChalCtx × List Bool => p.1.args.n)
        E encUnary).prod
      ((by fun_prop : ComputableInPolyTime (fun p : WordSimChalCtx × List Bool => p.1.state.j)
        E encUnary).prod
      ((by fun_prop : ComputableInPolyTime (fun p : WordSimChalCtx × List Bool => p.1.choice.st)
        E encBits).prod
      ((by fun_prop : ComputableInPolyTime (fun p : WordSimChalCtx × List Bool =>
        p.1.state.noteAct.nf) E encBits).prod
      ((by fun_prop : ComputableInPolyTime (fun p : WordSimChalCtx × List Bool =>
        p.1.choice.debit) E encNat).prod (hcomE.prod (by fun_prop)))))))
  let mkNext : WordSimChalCtx → SpendResp (List Bool) (List Bool) → WordSimChalState :=
    fun c resp =>
      let cs := c.state
      {
        pk := cs.pk
        ctx := cs.ctx
        noteAct := ⟨c.nfPrime, cs.noteAct.bal + cs.noteAct.ref - c.choice.debit, resp.refund⟩
        balOther := cs.balOther + cs.refOther - c.choice.debit
        refOther := resp.refund
        st := resp.st
        j := cs.j + 1
      }
  have hnext : ComputableInPolyTime
      (fun q : (WordSimChalCtx × List Bool) × List Bool =>
        mkNext q.1.1 (spendRespDecoder.decode q.2))
      (encPair E encBits) encWordSimChalState := by
    have hresp : ComputableInPolyTime
        (fun q : (WordSimChalCtx × List Bool) × List Bool => spendRespDecoder.decode q.2)
        (encPair E encBits) encSpendResp :=
      spendRespDecoder.computableInPolyTime.comp (ComputableInPolyTime.snd _ _)
    have href := encSpendResp_refund_polyTime hresp
    exact encWordSimChalState_mk_polyTime (by fun_prop) (by fun_prop)
      (encSimNote_mk_polyTime (by fun_prop) (by fun_prop) href)
      (by fun_prop) href (encSpendResp_st_polyTime hresp) (by fun_prop)
  have hnCtx : ComputableInPolyTime (fun c : WordSimChalCtx => c.args.n)
      encWordSimChalCtx encUnary := by fun_prop
  have hckCtx : ComputableInPolyTime (fun c : WordSimChalCtx => c.args.ck)
      encWordSimChalCtx encBits := by fun_prop
  have hpkCtx : ComputableInPolyTime (fun c : WordSimChalCtx => c.state.pk)
      encWordSimChalCtx encBits := by fun_prop
  have hctxCtx : ComputableInPolyTime (fun c : WordSimChalCtx => c.state.ctx)
      encWordSimChalCtx encBits := by fun_prop
  have hnfCtx : ComputableInPolyTime (fun c : WordSimChalCtx => c.state.noteAct.nf)
      encWordSimChalCtx encBits := by fun_prop
  have hdebCtx : ComputableInPolyTime (fun c : WordSimChalCtx => c.choice.debit)
      encWordSimChalCtx encNat := by fun_prop
  exact (isPPTOn_simAfterOpen tag htag S bound hbound sys
    (finFn := finFn) (mkNext := mkNext)
    hnCtx hckCtx hpkCtx hctxCtx hnfCtx hdebCtx hcom hfin hnext).congr fun _ => rfl

/-- One step body of `simChalLoopStepWord` on active challenge loop state `cs`. -/
noncomputable def simChalLoopStepBody (preRounds : ℕ → ℕ)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (a : WordSimChalArgs) (cs : WordSimChalState) : ProbComp (Option WordSimChalState) := do
  let rawChoice ← adv.chooseChallenge a.n cs.j cs.st
  let choice := challengeChoiceDecoder.decode rawChoice
  let okAct := spendAdmissible (bound a.n) cs.noteAct.bal cs.noteAct.ref choice.debit
  let okOther := spendAdmissible (bound a.n) cs.balOther cs.refOther choice.debit
  if !(okAct && okOther) then
    return none
  else
    let nfPrime ← nfGen a.n
    let rPrime ← Com.openSample a.n
    simChalStepAfterOpen preRounds Com tag S bound sys adv ⟨a, cs, choice, nfPrime, rPrime⟩

private theorem isPPTOn_simChalLoopStepBody (preRounds : ℕ → ℕ)
    (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encNat)) encBits)
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (sys : WordProverSystem) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsPPTOn (encPair encWordSimChalArgs encWordSimChalState) (encOption encWordSimChalState)
      (fun p => simChalLoopStepBody preRounds Com tag S bound sys nfGen adv p.1 p.2) := by
  have hchoice : IsPPTOn (encPair encWordSimChalArgs encWordSimChalState) encBits fun p =>
      adv.chooseChallenge p.1.n p.2.j p.2.st :=
    hadv.chooseChallenge.preprocess
      ((by fun_prop :
        ComputableInPolyTime (fun p : WordSimChalArgs × WordSimChalState => p.1.n) _ encUnary).prod
        ((by fun_prop :
          ComputableInPolyTime (fun p : WordSimChalArgs × WordSimChalState => p.2.j)
          _ encUnary).prod (by fun_prop)))
  have hnf : IsPPTOn (encPair (encPair encWordSimChalArgs encWordSimChalState) encBits) encBits
      fun q => nfGen q.1.1.n :=
    hnfGen.preprocess (by fun_prop)
  have hr : IsPPTOn (encPair (encPair (encPair encWordSimChalArgs encWordSimChalState) encBits)
      encBits) encBits fun r => Com.openSample r.1.1.1.n :=
    Com.openSample_ppt.preprocess (by fun_prop)
  have hafter := (isPPTOn_simChalStepAfterOpen preRounds hpreRounds Com tag htag S bound hbound
    sys adv hadv).preprocess (show ComputableInPolyTime
      (fun s : ((WordSimChalArgs × WordSimChalState) × List Bool) × List Bool × List Bool =>
        ⟨s.1.1.1, s.1.1.2, challengeChoiceDecoder.decode s.1.2, s.2.1, s.2.2⟩)
      (encPair (encPair (encPair encWordSimChalArgs encWordSimChalState) encBits)
        (encPair encBits encBits)) encWordSimChalCtx by
      refine encWordSimChalCtx_mk_polyTime (by fun_prop) (by fun_prop)
        (challengeChoiceDecoder.computableInPolyTime.comp (by fun_prop))
        (by fun_prop) (by fun_prop))
  have hopen := IsPPTOn.bind_pair hr (hafter.preprocess (show ComputableInPolyTime
    (fun s : (((WordSimChalArgs × WordSimChalState) × List Bool) × List Bool) × List Bool =>
      (s.1.1, (s.1.2, s.2)))
    (encPair (encPair (encPair (encPair encWordSimChalArgs encWordSimChalState) encBits) encBits)
      encBits)
    (encPair (encPair (encPair encWordSimChalArgs encWordSimChalState) encBits)
      (encPair encBits encBits)) by fun_prop))
  have hbranch := IsPPTOn.bind_pair hnf hopen
  have hcond : ComputableInPolyTime
      (fun q : (WordSimChalArgs × WordSimChalState) × List Bool =>
        !(spendAdmissible (bound q.1.1.n) q.1.2.noteAct.bal q.1.2.noteAct.ref
            (challengeChoiceDecoder.decode q.2).debit &&
          spendAdmissible (bound q.1.1.n) q.1.2.balOther q.1.2.refOther
            (challengeChoiceDecoder.decode q.2).debit))
      (encPair (encPair encWordSimChalArgs encWordSimChalState) encBits) encBool := by
    let E := encPair (encPair encWordSimChalArgs encWordSimChalState) encBits
    have hch : ComputableInPolyTime
        (fun q : (WordSimChalArgs × WordSimChalState) × List Bool =>
          challengeChoiceDecoder.decode q.2) E encChallengeChoice :=
      challengeChoiceDecoder.computableInPolyTime.comp (ComputableInPolyTime.snd _ _)
    have hn : ComputableInPolyTime
        (fun q : (WordSimChalArgs × WordSimChalState) × List Bool => q.1.1.n) E encUnary := by
      fun_prop
    have hok1 := computableInPolyTime_spendAdmissible (hbound.comp hn)
      (by fun_prop : ComputableInPolyTime
        (fun q : (WordSimChalArgs × WordSimChalState) × List Bool => q.1.2.noteAct.bal) E encNat)
      (by fun_prop : ComputableInPolyTime
        (fun q : (WordSimChalArgs × WordSimChalState) × List Bool => q.1.2.noteAct.ref) E encNat)
      (encChallengeChoice_debit_polyTime hch)
    have hok2 := computableInPolyTime_spendAdmissible (hbound.comp hn)
      (by fun_prop : ComputableInPolyTime
        (fun q : (WordSimChalArgs × WordSimChalState) × List Bool => q.1.2.balOther) E encNat)
      (by fun_prop : ComputableInPolyTime
        (fun q : (WordSimChalArgs × WordSimChalState) × List Bool => q.1.2.refOther) E encNat)
      (encChallengeChoice_debit_polyTime hch)
    exact ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.bool_and.comp (hok1.prod hok2))
  have hif := IsPPTOn.cond hcond (ComputableInPolyTime.const none).isPPTOn hbranch
  exact (IsPPTOn.bind_pair hchoice hif).congr fun p => by
    simp [simChalLoopStepBody]

/-- Iteration step of `runSimChalLoopWord` on `Option WordSimChalState`. -/
noncomputable def simChalLoopStepWord (preRounds : ℕ → ℕ)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (a : WordSimChalArgs) : Option WordSimChalState → ProbComp (Option WordSimChalState)
  | none => return none
  | some cs => simChalLoopStepBody preRounds Com tag S bound sys nfGen adv a cs

private def defaultSimChalState : WordSimChalState :=
  { pk := [], ctx := [], noteAct := ⟨[], 0, 0⟩, balOther := 0, refOther := 0, st := [], j := 0 }

private theorem isPPTOn_simChalLoopStepWord (preRounds : ℕ → ℕ)
    (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encNat)) encBits)
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (sys : WordProverSystem) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsPPTOn (encPair encWordSimChalArgs (encOption encWordSimChalState))
      (encOption encWordSimChalState)
      (fun p => simChalLoopStepWord preRounds Com tag S bound sys nfGen adv p.1 p.2) :=
  isPPTOn_optionPairBranch defaultSimChalState
    (someFn := fun q =>
      simChalLoopStepBody preRounds Com tag S bound sys nfGen adv q.1.1 q.2)
    (noneFn := fun _ => pure none)
    ((isPPTOn_simChalLoopStepBody preRounds hpreRounds Com tag htag S bound hbound sys nfGen hnfGen
      adv hadv).preprocess
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _) |>.prod
        (ComputableInPolyTime.snd _ _)))
    (ComputableInPolyTime.const none).isPPTOn
    (simChalLoopStepWord preRounds Com tag S bound sys nfGen adv)
    (fun _ => rfl) (fun _ _ => rfl)

/-- Standalone word-level simulator challenge loop matching `challengeLoopSim`. -/
noncomputable def runSimChalLoopWord (preRounds : ℕ → ℕ)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (a : WordSimChalArgs) : ProbComp Bool := do
  let res? ← OracleComp.iterate a.rem
    (simChalLoopStepWord preRounds Com tag S bound sys nfGen adv a) (some a.init)
  match res? with
  | none => return false
  | some cs => adv.guess a.n cs.st

private def simChalNfCap (cnf dnf : ℕ) (a : WordSimChalArgs) : ℕ :=
  max (max a.init.noteAct.nf.length a.dummyNf.length) (cnf * (a.n + 1) ^ dnf)

private def simChalBalCap (cb db : ℕ) (a : WordSimChalArgs) : ℕ :=
  max (max (encNat a.init.noteAct.bal).length (encNat a.init.balOther).length)
    (cb * (a.n + 1) ^ db)

private def simChalRefCap (cb db : ℕ) (a : WordSimChalArgs) : ℕ :=
  max (max (encNat a.init.noteAct.ref).length (encNat a.init.refOther).length)
    (cb * (a.n + 1) ^ db)

private def simChalStepMax (cnf dnf copen dopen cb db ceval deval cpi dpi cg dg : ℕ)
    (a : WordSimChalArgs) : ℕ :=
  let nfCap := simChalNfCap cnf dnf a
  let comMax := simComMax ceval deval a.n a.ck.length nfCap a.init.ctx.length
    (cb * (a.n + 1) ^ db) (copen * (a.n + 1) ^ dopen)
  let qMax := simQMax a.init.pk.length a.init.ctx.length nfCap (cb * (a.n + 1) ^ db) comMax
  let piMax := simPiMax cpi dpi a.n a.ck.length qMax
  simStepMax cg dg a.n (a.init.j + a.rem) nfCap (cb * (a.n + 1) ^ db) comMax piMax

private def simChalNoteMax (cnf dnf cb db : ℕ) (a : WordSimChalArgs) : ℕ :=
  simNoteMax (simChalNfCap cnf dnf a) (simChalBalCap cb db a) (simChalRefCap cb db a)

private def simChalStMax (cnf dnf copen dopen cb db ceval deval cpi dpi cg dg : ℕ)
    (a : WordSimChalArgs) : ℕ :=
  a.init.st.length + a.rem * simChalStepMax cnf dnf copen dopen cb db ceval deval cpi dpi cg dg a

private theorem computableInPolyTime_simChalCaps
    (cnf dnf copen dopen cb db ceval deval cpi dpi cg dg : ℕ) :
    ComputableInPolyTime (simChalNfCap cnf dnf) encWordSimChalArgs encUnary ∧
    ComputableInPolyTime (simChalBalCap cb db) encWordSimChalArgs encUnary ∧
    ComputableInPolyTime (simChalRefCap cb db) encWordSimChalArgs encUnary ∧
    ComputableInPolyTime (simChalNoteMax cnf dnf cb db) encWordSimChalArgs encUnary ∧
    ComputableInPolyTime
      (simChalStMax cnf dnf copen dopen cb db ceval deval cpi dpi cg dg)
      encWordSimChalArgs encUnary := by
  have hn : ComputableInPolyTime (fun a : WordSimChalArgs => a.n)
      encWordSimChalArgs encUnary := by fun_prop
  have hrem : ComputableInPolyTime (fun a : WordSimChalArgs => a.rem)
      encWordSimChalArgs encUnary := by fun_prop
  have hpkLen : ComputableInPolyTime (fun a : WordSimChalArgs => a.init.pk.length)
      encWordSimChalArgs encUnary := by fun_prop
  have hctxLen : ComputableInPolyTime (fun a : WordSimChalArgs => a.init.ctx.length)
      encWordSimChalArgs encUnary := by fun_prop
  have hckLen : ComputableInPolyTime (fun a : WordSimChalArgs => a.ck.length)
      encWordSimChalArgs encUnary := by fun_prop
  have hdumLen : ComputableInPolyTime (fun a : WordSimChalArgs => a.dummyNf.length)
      encWordSimChalArgs encUnary := by fun_prop
  have hnfLenA : ComputableInPolyTime (fun a : WordSimChalArgs => a.init.noteAct.nf.length)
      encWordSimChalArgs encUnary := by fun_prop
  have hbalLenA : ComputableInPolyTime
      (fun a : WordSimChalArgs => (encNat a.init.noteAct.bal).length)
      encWordSimChalArgs encUnary := computableInPolyTime_encNatLen (by fun_prop)
  have hbalOLenA : ComputableInPolyTime
      (fun a : WordSimChalArgs => (encNat a.init.balOther).length)
      encWordSimChalArgs encUnary := computableInPolyTime_encNatLen (by fun_prop)
  have hrefLenA : ComputableInPolyTime
      (fun a : WordSimChalArgs => (encNat a.init.noteAct.ref).length)
      encWordSimChalArgs encUnary := computableInPolyTime_encNatLen (by fun_prop)
  have hrefOLenA : ComputableInPolyTime
      (fun a : WordSimChalArgs => (encNat a.init.refOther).length)
      encWordSimChalArgs encUnary := computableInPolyTime_encNatLen (by fun_prop)
  have hjA : ComputableInPolyTime (fun a : WordSimChalArgs => a.init.j)
      encWordSimChalArgs encUnary := by fun_prop
  have hnfLP : ComputableInPolyTime (fun a : WordSimChalArgs => cnf * (a.n + 1) ^ dnf)
      encWordSimChalArgs encUnary := by fun_prop
  have hopenLP : ComputableInPolyTime (fun a : WordSimChalArgs => copen * (a.n + 1) ^ dopen)
      encWordSimChalArgs encUnary := by fun_prop
  have hbndLP : ComputableInPolyTime (fun a : WordSimChalArgs => cb * (a.n + 1) ^ db)
      encWordSimChalArgs encUnary := by fun_prop
  have hnfCapP : ComputableInPolyTime (simChalNfCap cnf dnf) encWordSimChalArgs encUnary :=
    ComputableInPolyTime.unary_max.comp
      ((ComputableInPolyTime.unary_max.comp (hnfLenA.prod hdumLen)).prod hnfLP)
  have hbalCapP : ComputableInPolyTime (simChalBalCap cb db) encWordSimChalArgs encUnary :=
    ComputableInPolyTime.unary_max.comp
      ((ComputableInPolyTime.unary_max.comp (hbalLenA.prod hbalOLenA)).prod hbndLP)
  have hrefCapP : ComputableInPolyTime (simChalRefCap cb db) encWordSimChalArgs encUnary :=
    ComputableInPolyTime.unary_max.comp
      ((ComputableInPolyTime.unary_max.comp (hrefLenA.prod hrefOLenA)).prod hbndLP)
  have hnoteP : ComputableInPolyTime (fun a => simChalNoteMax cnf dnf cb db a)
      encWordSimChalArgs encUnary := by
    dsimp only [simChalNoteMax, simNoteMax]
    fun_prop
  have hjMaxP : ComputableInPolyTime (fun a : WordSimChalArgs => a.init.j + a.rem)
      encWordSimChalArgs encUnary := ComputableInPolyTime.unary_add' hjA hrem
  have hstepP : ComputableInPolyTime
      (simChalStepMax cnf dnf copen dopen cb db ceval deval cpi dpi cg dg)
      encWordSimChalArgs encUnary :=
    simStepMax_poly ceval deval cpi dpi cg dg hn hckLen hpkLen hctxLen hjMaxP
      hnfCapP hbndLP hopenLP
  have hstMaxP : ComputableInPolyTime
      (fun a => simChalStMax cnf dnf copen dopen cb db ceval deval cpi dpi cg dg a)
      encWordSimChalArgs encUnary := by
    dsimp only [simChalStMax]
    fun_prop
  exact ⟨hnfCapP, hbalCapP, hrefCapP, hnoteP, hstMaxP⟩

private theorem isPPTOn_runSimChalLoopWord (preRounds : ℕ → ℕ)
    (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encNat)) encBits)
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (sys : WordProverSystem) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsPPTOn encWordSimChalArgs encBool
      (runSimChalLoopWord preRounds Com tag S bound sys nfGen adv) := by
  obtain ⟨cnf, dnf, hnfLen⟩ := hnfGen.length_le
  obtain ⟨copen, dopen, hopenLen⟩ := Com.openSample_ppt.length_le
  obtain ⟨cb, db, hbLen⟩ := hbound.polyBounded_length.exists_le
  obtain ⟨ceval, deval, hevalLen⟩ := Com.eval_polyTime.polyBounded_length.exists_le
  obtain ⟨cpi, dpi, hpiLen⟩ := sys.simulate_ppt.length_le
  obtain ⟨cg, dg, _, _, hchgGrow, hfinGrow⟩ := hadv.exists_state_growth
  let nfCap := simChalNfCap cnf dnf
  let balCap := simChalBalCap cb db
  let refCap := simChalRefCap cb db
  let stepMax := simChalStepMax cnf dnf copen dopen cb db ceval deval cpi dpi cg dg
  let stMax := simChalStMax cnf dnf copen dopen cb db ceval deval cpi dpi cg dg
  let noteMax := simChalNoteMax cnf dnf cb db
  let stateSize : WordSimChalArgs → ℕ := fun a =>
    2 * a.init.pk.length + 2 * a.init.ctx.length + 2 * noteMax a +
      2 * balCap a + 2 * refCap a + 2 * stMax a + (a.init.j + a.rem) + 7
  let inv : WordSimChalArgs → ℕ → Option WordSimChalState → Prop := fun a idx s? =>
    match s? with
    | none => True
    | some cs =>
      cs.pk = a.init.pk ∧ cs.ctx = a.init.ctx ∧ cs.j = a.init.j + idx ∧
        cs.noteAct.nf.length ≤ nfCap a ∧ (encNat cs.noteAct.bal).length ≤ balCap a ∧
        (encNat cs.noteAct.ref).length ≤ refCap a ∧
        (encNat cs.balOther).length ≤ balCap a ∧ (encNat cs.refOther).length ≤ refCap a ∧
        cs.st.length ≤ a.init.st.length + idx * stepMax a
  have hcount : ComputableInPolyTime (fun a : WordSimChalArgs => a.rem)
      encWordSimChalArgs encUnary := by fun_prop
  have hinit : ComputableInPolyTime (fun a : WordSimChalArgs => some a.init)
      encWordSimChalArgs (encOption encWordSimChalState) :=
    (ComputableInPolyTime.optionSome encWordSimChalState).comp (by fun_prop)
  have hstep := isPPTOn_simChalLoopStepWord preRounds hpreRounds Com tag htag S bound hbound
    sys nfGen hnfGen adv hadv
  have hbase : ∀ a, inv a 0 (some a.init) := by
    intro a
    refine ⟨rfl, rfl, (Nat.add_zero _).symm, ?_, ?_, ?_, ?_, ?_, by simp⟩
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
  have hpres : ∀ a idx st? (hi : idx < a.rem) (hs : inv a idx st?) next,
      next ∈ (ProbComp.eval
        (simChalLoopStepWord preRounds Com tag S bound sys nfGen adv a st?)).support →
      inv a (idx + 1) next := by
    intro a idx st? hi hs next hnext
    cases st? with
    | none =>
      simp only [simChalLoopStepWord, ProbComp.eval_pure, PMF.support_pure,
        Set.mem_singleton_iff] at hnext
      subst hnext
      trivial
    | some cs =>
      obtain ⟨hpk, hctx, hj, hnf, hbal, href, hbalO, hrefO, hst⟩ := hs
      simp only [simChalLoopStepWord, simChalLoopStepBody, ProbComp.eval_bind,
        PMF.mem_support_bind_iff] at hnext
      rcases hnext with ⟨rawChoice, hrawChoice, hrest⟩
      let choice := challengeChoiceDecoder.decode rawChoice
      by_cases hadm :
          spendAdmissible (bound a.n) cs.noteAct.bal cs.noteAct.ref choice.debit &&
            spendAdmissible (bound a.n) cs.balOther cs.refOther choice.debit
      · simp only [hadm, choice, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          ProbComp.eval_bind, PMF.mem_support_bind_iff] at hrest
        rcases hrest with ⟨nfPrime, hnfP, rPrime, hrP, hstep⟩
        let tPrime := cs.noteAct.bal + cs.noteAct.ref - choice.debit
        let idxSlot := 2 + preRounds a.n + cs.j
        let msg : CommitMsg (List Bool) (List Bool) :=
          if idxSlot < a.cutoff then ⟨a.dummyNf, cs.ctx, 0⟩ else ⟨nfPrime, cs.ctx, tPrime⟩
        let cPrime := Com.eval a.n a.ck (encCommitMsg msg) rPrime
        simp only [simChalStepAfterOpen, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hstep
        rcases hstep with ⟨pi, hpi, rawResp, hrawResp, hout⟩
        let resp := spendRespDecoder.decode rawResp
        by_cases hok : resp.refund < bound a.n &&
            S.verify cs.pk (tag a.n cPrime resp.refund) resp.sig
        · dsimp only [resp, cPrime, msg, idxSlot, tPrime, choice] at hok hout
          simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
            PMF.support_pure, Set.mem_singleton_iff] at hout
          subst hout
          have hadmAct := (Bool.and_eq_true _ _).mp hadm
          have hdeb_lt : choice.debit < bound a.n := (of_decide_eq_true hadmAct.1).1
          have htP_lt : tPrime < bound a.n := (of_decide_eq_true hadmAct.1).2.2
          have hbalO_lt : cs.balOther + cs.refOther - choice.debit < bound a.n :=
            (of_decide_eq_true hadmAct.2).2.2
          have href_lt : resp.refund < bound a.n :=
            of_decide_eq_true ((Bool.and_eq_true _ _).mp hok).1
          have hnfP_len : nfPrime.length ≤ nfCap a := by
            have h := hnfLen a.n nfPrime hnfP
            simp only [encUnary_apply, List.length_replicate, encBits_apply] at h
            exact h.trans (le_max_right _ _)
          have hbnd_len : (encNat (bound a.n)).length ≤ cb * (a.n + 1) ^ db := by
            simpa only [encUnary_apply, List.length_replicate] using hbLen a.n
          have htP_raw : (encNat tPrime).length ≤ cb * (a.n + 1) ^ db :=
            (length_encNat_mono htP_lt.le).trans hbnd_len
          have hdeb_len : (encNat choice.debit).length ≤ cb * (a.n + 1) ^ db :=
            (length_encNat_mono hdeb_lt.le).trans hbnd_len
          have hbalO_len : (encNat (cs.balOther + cs.refOther - choice.debit)).length ≤
              balCap a :=
            ((length_encNat_mono hbalO_lt.le).trans hbnd_len).trans (le_max_right _ _)
          have hopenB := hopenLen a.n rPrime hrP
          simp only [encUnary_apply, List.length_replicate, encBits_apply] at hopenB
          have hpiB := hpiLen
            (a.n, a.ck, encProofStatement (.spend ⟨cs.pk, cs.ctx, cs.noteAct.nf, choice.debit,
              cPrime⟩)) pi hpi
          simp only [encBits_apply] at hpiB
          have hevalB := hevalLen (a.n, a.ck, encCommitMsg msg, rPrime)
          simp only [encSecWordTriple, encBits_apply] at hevalB
          have hfinB := hfinGrow a.n cs.j choice.st cs.noteAct.nf choice.debit cPrime pi rawResp
            (by simpa only [choice, cPrime, msg, idxSlot, tPrime] using hrawResp)
          obtain ⟨href_raw, hst'⟩ := simStep_iteCommit_bounds
            (2 + preRounds a.n + cs.j < a.cutoff)
            (by simpa only [encUnary_apply, List.length_replicate] using hopenB)
            le_rfl (hbLen a.n) href_lt
            ((le_max_right _ _).trans (le_max_left _ _)) hnfP_len htP_raw hdeb_len
            rfl (congrArg List.length hpk) (congrArg List.length hctx) hnf (by omega) hst
            (by simpa only [msg, idxSlot, tPrime] using hevalB)
            (by simpa only [cPrime, msg, idxSlot, tPrime] using hpiB)
            (hchgGrow a.n cs.j cs.st rawChoice hrawChoice)
            (by simpa only [choice, cPrime, msg, idxSlot, tPrime] using hfinB)
          refine ⟨hpk, hctx, by dsimp; omega, hnfP_len, htP_raw.trans (le_max_right _ _),
            href_raw.trans (le_max_right _ _), hbalO_len, href_raw.trans (le_max_right _ _), hst'⟩
        · dsimp only [resp, cPrime, msg, idxSlot, tPrime, choice] at hok hout
          simp only [hok, Bool.not_false, ↓reduceIte, ProbComp.eval_pure, PMF.support_pure,
            Set.mem_singleton_iff] at hout
          subst hout
          trivial
      · simp only [hadm, choice, Bool.not_false, ↓reduceIte, ProbComp.eval_pure,
          PMF.support_pure, Set.mem_singleton_iff] at hrest
        subst hrest
        trivial
  have hSizePoly : ComputableInPolyTime stateSize encWordSimChalArgs encUnary := by
    obtain ⟨_, hbalCapP, hrefCapP, hnoteP, hstMaxP⟩ :=
      computableInPolyTime_simChalCaps cnf dnf copen dopen cb db ceval deval cpi dpi cg dg
    dsimp only [stateSize]
    fun_prop
  have hSizeInv : ∀ a idx st?, idx ≤ a.rem → inv a idx st? →
      ((encOption encWordSimChalState) st?).length ≤ stateSize a := by
    intro a idx st? hi hs
    cases st? with
    | none =>
      rw [length_encOption_none]
      dsimp only [stateSize]
      omega
    | some cs =>
      obtain ⟨hpk, hctx, hj, hnf, hbal, href, hbalO, hrefO, hst⟩ := hs
      have hpkL : cs.pk.length = a.init.pk.length := congrArg List.length hpk
      have hctxL : cs.ctx.length = a.init.ctx.length := congrArg List.length hctx
      have hstMax : cs.st.length ≤ stMax a :=
        hst.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _)
      have hnote : (encSimNote cs.noteAct).length ≤ noteMax a := by
        dsimp only [nfCap, balCap, refCap] at hnf hbal href
        simp only [encSimNote_apply, length_encPair, encBits_apply]
        dsimp only [noteMax, simChalNoteMax, simNoteMax]
        omega
      rw [length_encOption_some, encWordSimChalState_apply, length_encPair, length_encPair,
        length_encPair, length_encPair, length_encPair, length_encPair]
      simp only [encBits_apply, encUnary_apply, List.length_replicate]
      dsimp only [stateSize]
      omega
  have hloop := (IsPPTOn.iterateWith_spec (input := encWordSimChalArgs)
    (stateEncoding := encOption encWordSimChalState) (step := fun a =>
      simChalLoopStepWord preRounds Com tag S bound sys nfGen adv a)
    hcount hinit hstep inv hbase hpres
    (ComputableInPolyTime.polyBounded hSizePoly) hSizeInv).1
  have hguess : IsPPTOn (encPair encWordSimChalArgs (encOption encWordSimChalState)) encBool
      fun p => match p.2 with
        | none => return false
        | some cs => adv.guess p.1.n cs.st :=
    isPPTOn_optionPairBranch (Caller := WordSimChalArgs) defaultSimChalState
      (someFn := fun (q : (WordSimChalArgs × Option WordSimChalState) × WordSimChalState) =>
        adv.guess q.1.1.n q.2.st)
      (noneFn := fun _ => pure false)
      (hadv.guess.preprocess
        ((by fun_prop :
          ComputableInPolyTime
            (fun q : (WordSimChalArgs × Option WordSimChalState) × WordSimChalState => q.1.1.n)
            (encPair (encPair encWordSimChalArgs (encOption encWordSimChalState))
              encWordSimChalState) encUnary).prod (by fun_prop)))
      (ComputableInPolyTime.const false).isPPTOn
      (fun (a : WordSimChalArgs) s? => match s? with
        | none => return false
        | some cs => adv.guess a.n cs.st)
      (fun _ => rfl) (fun _ _ => rfl)
  exact IsPPTOn.bind_pair hloop hguess

private theorem simChalLoopStepWord_eq {preRounds : ℕ → ℕ}
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (n : ℕ) (ck dummyNf : List Bool) (cutoff rem1 rem2 : ℕ)
    (init1 init2 : WordSimChalState) :
    simChalLoopStepWord preRounds Com tag S bound sys nfGen adv
        ⟨n, ck, dummyNf, cutoff, rem1, init1⟩ =
      simChalLoopStepWord preRounds Com tag S bound sys nfGen adv
        ⟨n, ck, dummyNf, cutoff, rem2, init2⟩ := by
  funext s?
  cases s? <;> simp only [simChalLoopStepWord, simChalLoopStepBody, simChalStepAfterOpen]

private theorem run_simChalLoopIterate_eq {preRounds challengeSpends : ℕ → ℕ}
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (n : ℕ) (ck dummyNf pk ctx : List Bool) (cutoff rem : ℕ) (hrem : rem ≤ challengeSpends n)
    (noteAct : SimNote (List Bool)) (balOther refOther : ℕ) (st : List Bool) :
    ProbComp.eval (runSimChalLoopWord preRounds Com tag S bound sys nfGen adv
      ⟨n, ck, dummyNf, cutoff, rem,
        ⟨pk, ctx, noteAct, balOther, refOther, st, challengeSpends n - rem⟩⟩) =
      ProbComp.eval (challengeLoopSim
        ⟨Com.openingCommitment n, nfGen n, tag n, S.toScheme n, bound n, sys.prover n, ck, dummyNf⟩
        (adv.toTyped (preRounds n) (challengeSpends n) n) pk ctx cutoff rem hrem
        noteAct balOther refOther st) := by
  induction rem generalizing noteAct balOther refOther st with
  | zero =>
    simp [runSimChalLoopWord, challengeLoopSim, OracleComp.iterate_zero,
      WordUnlinkAdversary.toTyped]
  | succ rem' ih =>
    simp only [runSimChalLoopWord]
    rw [OracleComp.iterate_succ_bind]
    simp only [bind_assoc, challengeLoopSim, simChalLoopStepWord, simChalLoopStepBody,
      WordUnlinkAdversary.toTyped, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map,
      Function.comp_def]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun rawChoice _ => ?_
    let choice := challengeChoiceDecoder.decode rawChoice
    by_cases hadm : spendAdmissible (bound n) noteAct.bal noteAct.ref choice.debit &&
        spendAdmissible (bound n) balOther refOther choice.debit
    · dsimp only [choice] at hadm ⊢
      simp only [hadm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
        PMF.bind_bind]
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun nfPrime _ => ?_
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun rPrime _ => ?_
      dsimp only [simChalStepAfterOpen]
      simp only [ProbComp.eval_bind, PMF.bind_bind, WordProverSystem.prover, ProbComp.eval_map]
      simp_rw [eval_ite_pure_option_bind, apply_ite ProbComp.eval]
      let cPrime := Com.eval n ck (encCommitMsg
        (if 2 + preRounds n + (challengeSpends n - (rem' + 1)) < cutoff
          then ⟨dummyNf, ctx, 0⟩
          else ⟨nfPrime, ctx, noteAct.bal + noteAct.ref - choice.debit⟩)) rPrime
      have hcEq : (Com.openingCommitment n).eval ck
          (if 2 + preRounds n + (challengeSpends n - (rem' + 1)) < cutoff
            then ⟨dummyNf, ctx, 0⟩
            else ⟨nfPrime, ctx,
              noteAct.bal + noteAct.ref - (challengeChoiceDecoder.decode rawChoice).debit⟩)
          rPrime = cPrime := rfl
      conv_rhs => simp only [hcEq]
      refine simSpendAfterOpen_bind_congr S tag bound n pk cPrime
        (sys.simulate n ck
          (encProofStatement (.spend ⟨pk, ctx, noteAct.nf, choice.debit, cPrime⟩)))
        (fun pi => adv.finalizeChallenge n (challengeSpends n - (rem' + 1)) choice.st
          noteAct.nf choice.debit cPrime pi)
        ((ProbComp.eval (OracleComp.iterate rem'
          (simChalLoopStepWord preRounds Com tag S bound sys nfGen adv
            ⟨n, ck, dummyNf, cutoff, rem' + 1,
              ⟨pk, ctx, noteAct, balOther, refOther, st, challengeSpends n - (rem' + 1)⟩⟩)
          none)).bind fun a => ProbComp.eval (match a with
            | none => pure false
            | some cs => adv.guess n cs.st))
        (fun resp => (ProbComp.eval (OracleComp.iterate rem'
          (simChalLoopStepWord preRounds Com tag S bound sys nfGen adv
            ⟨n, ck, dummyNf, cutoff, rem' + 1,
              ⟨pk, ctx, noteAct, balOther, refOther, st, challengeSpends n - (rem' + 1)⟩⟩)
          (some ⟨pk, ctx, ⟨nfPrime, noteAct.bal + noteAct.ref - choice.debit, resp.refund⟩,
            balOther + refOther - choice.debit, resp.refund, resp.st,
            challengeSpends n - (rem' + 1) + 1⟩))).bind fun a =>
          ProbComp.eval (match a with
            | none => pure false
            | some cs => adv.guess n cs.st))
        (fun resp => challengeLoopSim
          ⟨Com.openingCommitment n, nfGen n, tag n, S.toScheme n, bound n, sys.prover n, ck,
            dummyNf⟩
          (adv.toTyped (preRounds n) (challengeSpends n) n) pk ctx cutoff rem'
          (Nat.le_of_succ_le hrem)
          ⟨nfPrime, noteAct.bal + noteAct.ref - choice.debit, resp.refund⟩
          (balOther + refOther - choice.debit) resp.refund resp.st)
        ?_ ?_
      · intro rawResp _ _
        let resp := spendRespDecoder.decode rawResp
        have hsub : challengeSpends n - (rem' + 1) + 1 = challengeSpends n - rem' := by omega
        rw [simChalLoopStepWord_eq Com tag S bound sys nfGen adv n ck dummyNf cutoff
          (rem' + 1) rem' _ ⟨pk, ctx, ⟨nfPrime, noteAct.bal + noteAct.ref - choice.debit,
            resp.refund⟩, balOther + refOther - choice.debit, resp.refund, resp.st,
            challengeSpends n - rem'⟩]
        simpa only [runSimChalLoopWord, ProbComp.eval_bind, hsub] using
          ih (by omega) ⟨nfPrime, noteAct.bal + noteAct.ref - choice.debit, resp.refund⟩
            (balOther + refOther - choice.debit) resp.refund resp.st
      · rw [OracleComp.iterate_eq_pure rem'
          (simChalLoopStepWord preRounds Com tag S bound sys nfGen adv _) none rfl]
        simp [ProbComp.eval_pure]
    · dsimp only [choice] at hadm ⊢
      simp only [hadm, Bool.not_false, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
      rw [OracleComp.iterate_eq_pure rem'
        (simChalLoopStepWord preRounds Com tag S bound sys nfGen adv _) none rfl]
      simp only [ProbComp.eval_pure, PMF.pure_bind]

/-- Context passed into the tail of `simPreLoopStepWord` after sampling `nfPrime` and `rPrime`. -/
structure WordSimPreCtx where
  /-- Loop arguments `(n, ck, dummyNf, b, cutoff, rem, init)`. -/
  args : WordSimPreArgs
  /-- Pre-challenge loop state. -/
  state : WordSimPreState
  /-- Decoded pre-challenge spend choice `(client, debit, st)`. -/
  choice : PreSpendChoice (List Bool)
  /-- Sampled fresh nullifier `nfPrime`. -/
  nfPrime : List Bool
  /-- Sampled commitment opening randomness `rPrime`. -/
  rPrime : List Bool

/-- Word encoding of `WordSimPreCtx`. -/
enc_structure encWordSimPreCtx : WordSimPreCtx where
  args : encWordSimPreArgs, state : encWordSimPreState, choice : encPreSpendChoice,
  nfPrime : encBits, rPrime : encBits

attribute [fun_prop] encWordSimPreCtx_args_polyTime encWordSimPreCtx_state_polyTime
  encWordSimPreCtx_choice_polyTime encWordSimPreCtx_nfPrime_polyTime
  encWordSimPreCtx_rPrime_polyTime encWordSimPreCtx_mk_polyTime

/-- Tail step of `simPreLoopStepWord` after sampling `nfPrime` and `rPrime`. -/
noncomputable def simPreStepAfterOpen
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (adv : WordUnlinkAdversary) (c : WordSimPreCtx) : ProbComp (Option WordSimPreState) := do
  let a := c.args
  let ps := c.state
  let choice := c.choice
  let noteSel := if choice.client then ps.note1 else ps.note0
  let tPrime := noteSel.bal + noteSel.ref - choice.debit
  let idx := 2 + ps.i
  let msg : CommitMsg (List Bool) (List Bool) :=
    if idx < a.cutoff then ⟨a.dummyNf, ps.ctx, 0⟩ else ⟨c.nfPrime, ps.ctx, tPrime⟩
  let cPrime := Com.eval a.n a.ck (encCommitMsg msg) c.rPrime
  let stmtWord := encProofStatement
    (.spend ⟨ps.pk, ps.ctx, noteSel.nf, choice.debit, cPrime⟩)
  let pi ← sys.simulate a.n a.ck stmtWord
  let rawResp ← adv.finalizePre a.n ps.i choice.st noteSel.nf choice.debit cPrime pi
  let resp := spendRespDecoder.decode rawResp
  if !(resp.refund < bound a.n && S.verify ps.pk (tag a.n cPrime resp.refund) resp.sig) then
    return none
  else
    let noteUpdated : SimNote (List Bool) := ⟨c.nfPrime, tPrime, resp.refund⟩
    let note0' := if choice.client then ps.note0 else noteUpdated
    let note1' := if choice.client then noteUpdated else ps.note1
    return some {
      pk := ps.pk
      ctx := ps.ctx
      note0 := note0'
      note1 := note1'
      st := resp.st
      i := ps.i + 1
    }

private theorem computableInPolyTime_simPreCPrime {Caller : Type} {encC : Caller ↪ List Bool}
    (Com : WordOpeningCommitment) {f : Caller → WordSimPreCtx}
    (hf : ComputableInPolyTime f encC encWordSimPreCtx) :
    ComputableInPolyTime
      (fun c =>
        let x := f c
        let noteSel := if x.choice.client then x.state.note1 else x.state.note0
        let tPrime := noteSel.bal + noteSel.ref - x.choice.debit
        let msg : CommitMsg (List Bool) (List Bool) :=
          if 2 + x.state.i < x.args.cutoff then
            ⟨x.args.dummyNf, x.state.ctx, 0⟩
          else ⟨x.nfPrime, x.state.ctx, tPrime⟩
        Com.eval x.args.n x.args.ck (encCommitMsg msg) x.rPrime)
      encC encBits := by
  have hn : ComputableInPolyTime (fun c => (f c).args.n) encC encUnary :=
    encWordSimPreArgs_n_polyTime (encWordSimPreCtx_args_polyTime hf)
  have hck : ComputableInPolyTime (fun c => (f c).args.ck) encC encBits :=
    encWordSimPreArgs_ck_polyTime (encWordSimPreCtx_args_polyTime hf)
  have hdum : ComputableInPolyTime (fun c => (f c).args.dummyNf) encC encBits :=
    encWordSimPreArgs_dummyNf_polyTime (encWordSimPreCtx_args_polyTime hf)
  have hcut : ComputableInPolyTime (fun c => (f c).args.cutoff) encC encUnary :=
    encWordSimPreArgs_cutoff_polyTime (encWordSimPreCtx_args_polyTime hf)
  have hst : ComputableInPolyTime (fun c => (f c).state) encC encWordSimPreState :=
    encWordSimPreCtx_state_polyTime hf
  have hctx : ComputableInPolyTime (fun c => (f c).state.ctx) encC encBits :=
    encWordSimPreState_ctx_polyTime hst
  have hi : ComputableInPolyTime (fun c => (f c).state.i) encC encUnary :=
    encWordSimPreState_i_polyTime hst
  have hnfP : ComputableInPolyTime (fun c => (f c).nfPrime) encC encBits :=
    encWordSimPreCtx_nfPrime_polyTime hf
  have hrP : ComputableInPolyTime (fun c => (f c).rPrime) encC encBits :=
    encWordSimPreCtx_rPrime_polyTime hf
  have hcli : ComputableInPolyTime (fun c => (f c).choice.client) encC encBool :=
    encPreSpendChoice_client_polyTime (encWordSimPreCtx_choice_polyTime hf)
  have hnote : ComputableInPolyTime
      (fun c => if (f c).choice.client then (f c).state.note1 else (f c).state.note0)
      encC encSimNote :=
    ComputableInPolyTime.ite hcli
      (encWordSimPreState_note1_polyTime hst) (encWordSimPreState_note0_polyTime hst)
  have htPrime : ComputableInPolyTime
      (fun c =>
        let noteSel := if (f c).choice.client then (f c).state.note1 else (f c).state.note0
        noteSel.bal + noteSel.ref - (f c).choice.debit) encC encNat :=
    ComputableInPolyTime.binary_sub'
      (ComputableInPolyTime.binary_add'
        (encSimNote_bal_polyTime hnote) (encSimNote_ref_polyTime hnote))
      (encPreSpendChoice_debit_polyTime (encWordSimPreCtx_choice_polyTime hf))
  have hidx : ComputableInPolyTime (fun c => 2 + (f c).state.i) encC encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 2) hi
  have hlt : ComputableInPolyTime (fun c => decide (2 + (f c).state.i < (f c).args.cutoff))
      encC encBool :=
    ComputableInPolyTime.unary_lt' hidx hcut
  have hmsgDummy : ComputableInPolyTime
      (fun c => (⟨(f c).args.dummyNf, (f c).state.ctx, 0⟩ : CommitMsg (List Bool) (List Bool)))
      encC encCommitMsg :=
    encCommitMsg_mk_polyTime hdum hctx (ComputableInPolyTime.const 0)
  have hmsgReal : ComputableInPolyTime
      (fun c =>
        let noteSel := if (f c).choice.client then (f c).state.note1 else (f c).state.note0
        (⟨(f c).nfPrime, (f c).state.ctx, noteSel.bal + noteSel.ref - (f c).choice.debit⟩ :
          CommitMsg (List Bool) (List Bool))) encC encCommitMsg :=
    encCommitMsg_mk_polyTime hnfP hctx htPrime
  have hmsg : ComputableInPolyTime
      (fun c =>
        let noteSel := if (f c).choice.client then (f c).state.note1 else (f c).state.note0
        if 2 + (f c).state.i < (f c).args.cutoff then
          ⟨(f c).args.dummyNf, (f c).state.ctx, 0⟩
        else ⟨(f c).nfPrime, (f c).state.ctx,
          noteSel.bal + noteSel.ref - (f c).choice.debit⟩)
      encC encCommitMsg :=
    (ComputableInPolyTime.ite hlt hmsgDummy hmsgReal).of_enc_eq fun _ => by simp
  exact Com.eval_polyTime.comp (hn.prod (hck.prod (hmsg.encoding_comp.prod hrP)))

private theorem isPPTOn_simPreStepAfterOpen
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encNat)) encBits)
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (sys : WordProverSystem) (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsPPTOn encWordSimPreCtx (encOption encWordSimPreState)
      (simPreStepAfterOpen Com tag S bound sys adv) := by
  have hnoteSelC : ComputableInPolyTime
      (fun c : WordSimPreCtx => if c.choice.client then c.state.note1 else c.state.note0)
      encWordSimPreCtx encSimNote := by fun_prop
  have hcom := computableInPolyTime_simPreCPrime Com
    (ComputableInPolyTime.id' : ComputableInPolyTime id encWordSimPreCtx encWordSimPreCtx)
  let E := encPair encWordSimPreCtx encBits
  have hcomE := computableInPolyTime_simPreCPrime Com
    (ComputableInPolyTime.fst encWordSimPreCtx encBits)
  have hnoteSelE : ComputableInPolyTime (fun p : WordSimPreCtx × List Bool =>
      if p.1.choice.client then p.1.state.note1 else p.1.state.note0) E encSimNote := by
    fun_prop
  let finFn : WordSimPreCtx → List Bool → ProbComp (List Bool) := fun c pi =>
    let a := c.args
    let ps := c.state
    let choice := c.choice
    let noteSel := if choice.client then ps.note1 else ps.note0
    let tPrime := noteSel.bal + noteSel.ref - choice.debit
    let idx := 2 + ps.i
    let msg : CommitMsg (List Bool) (List Bool) :=
      if idx < a.cutoff then ⟨a.dummyNf, ps.ctx, 0⟩ else ⟨c.nfPrime, ps.ctx, tPrime⟩
    let cPrime := Com.eval a.n a.ck (encCommitMsg msg) c.rPrime
    adv.finalizePre a.n ps.i choice.st noteSel.nf choice.debit cPrime pi
  have hfin : IsPPTOn E encBits fun p => finFn p.1 p.2 :=
    hadv.finalizePre.preprocess
      ((by fun_prop :
        ComputableInPolyTime (fun p : WordSimPreCtx × List Bool => p.1.args.n) E encUnary).prod
      ((by fun_prop :
        ComputableInPolyTime (fun p : WordSimPreCtx × List Bool => p.1.state.i) E encUnary).prod
      ((by fun_prop :
        ComputableInPolyTime (fun p : WordSimPreCtx × List Bool => p.1.choice.st) E encBits).prod
      ((encSimNote_nf_polyTime hnoteSelE).prod
      ((by fun_prop :
        ComputableInPolyTime (fun p : WordSimPreCtx × List Bool => p.1.choice.debit)
        E encNat).prod (hcomE.prod (by fun_prop)))))))
  let mkNext : WordSimPreCtx → SpendResp (List Bool) (List Bool) → WordSimPreState :=
    fun c resp =>
      let ps := c.state
      let choice := c.choice
      let noteSel := if choice.client then ps.note1 else ps.note0
      let tPrime := noteSel.bal + noteSel.ref - choice.debit
      let noteUpdated : SimNote (List Bool) := ⟨c.nfPrime, tPrime, resp.refund⟩
      let note0' := if choice.client then ps.note0 else noteUpdated
      let note1' := if choice.client then noteUpdated else ps.note1
      {
        pk := ps.pk
        ctx := ps.ctx
        note0 := note0'
        note1 := note1'
        st := resp.st
        i := ps.i + 1
      }
  have hnext : ComputableInPolyTime
      (fun q : (WordSimPreCtx × List Bool) × List Bool =>
        mkNext q.1.1 (spendRespDecoder.decode q.2))
      (encPair E encBits) encWordSimPreState := by
    have hresp : ComputableInPolyTime
        (fun q : (WordSimPreCtx × List Bool) × List Bool => spendRespDecoder.decode q.2)
        (encPair E encBits) encSpendResp :=
      spendRespDecoder.computableInPolyTime.comp (ComputableInPolyTime.snd _ _)
    have href := encSpendResp_refund_polyTime hresp
    have hns : ComputableInPolyTime (fun q : (WordSimPreCtx × List Bool) × List Bool =>
        if q.1.1.choice.client then q.1.1.state.note1 else q.1.1.state.note0)
        (encPair E encBits) encSimNote := by fun_prop
    have htPrime : ComputableInPolyTime (fun q : (WordSimPreCtx × List Bool) × List Bool =>
        (if q.1.1.choice.client then q.1.1.state.note1 else q.1.1.state.note0).bal +
          (if q.1.1.choice.client then q.1.1.state.note1 else q.1.1.state.note0).ref -
          q.1.1.choice.debit) (encPair E encBits) encNat :=
      ComputableInPolyTime.binary_sub'
        (ComputableInPolyTime.binary_add'
          (encSimNote_bal_polyTime hns) (encSimNote_ref_polyTime hns))
        (by fun_prop)
    have hnoteUpd : ComputableInPolyTime (fun q : (WordSimPreCtx × List Bool) × List Bool =>
        (⟨q.1.1.nfPrime,
          (if q.1.1.choice.client then q.1.1.state.note1 else q.1.1.state.note0).bal +
            (if q.1.1.choice.client then q.1.1.state.note1 else q.1.1.state.note0).ref -
            q.1.1.choice.debit,
          (spendRespDecoder.decode q.2).refund⟩ : SimNote (List Bool)))
        (encPair E encBits) encSimNote :=
      encSimNote_mk_polyTime (by fun_prop) htPrime href
    have hn0 : ComputableInPolyTime (fun q : (WordSimPreCtx × List Bool) × List Bool =>
        if q.1.1.choice.client then q.1.1.state.note0 else
          ⟨q.1.1.nfPrime,
            (if q.1.1.choice.client then q.1.1.state.note1 else q.1.1.state.note0).bal +
              (if q.1.1.choice.client then q.1.1.state.note1 else q.1.1.state.note0).ref -
              q.1.1.choice.debit,
            (spendRespDecoder.decode q.2).refund⟩)
        (encPair E encBits) encSimNote :=
      ComputableInPolyTime.ite (by fun_prop) (by fun_prop) hnoteUpd
    have hn1 : ComputableInPolyTime (fun q : (WordSimPreCtx × List Bool) × List Bool =>
        if q.1.1.choice.client then
          ⟨q.1.1.nfPrime,
            (if q.1.1.choice.client then q.1.1.state.note1 else q.1.1.state.note0).bal +
              (if q.1.1.choice.client then q.1.1.state.note1 else q.1.1.state.note0).ref -
              q.1.1.choice.debit,
            (spendRespDecoder.decode q.2).refund⟩
        else q.1.1.state.note1)
        (encPair E encBits) encSimNote :=
      ComputableInPolyTime.ite (by fun_prop) hnoteUpd (by fun_prop)
    exact encWordSimPreState_mk_polyTime (by fun_prop) (by fun_prop) hn0 hn1
      (encSpendResp_st_polyTime hresp) (by fun_prop)
  have hnCtx : ComputableInPolyTime (fun c : WordSimPreCtx => c.args.n)
      encWordSimPreCtx encUnary := by fun_prop
  have hckCtx : ComputableInPolyTime (fun c : WordSimPreCtx => c.args.ck)
      encWordSimPreCtx encBits := by fun_prop
  have hpkCtx : ComputableInPolyTime (fun c : WordSimPreCtx => c.state.pk)
      encWordSimPreCtx encBits := by fun_prop
  have hctxCtx : ComputableInPolyTime (fun c : WordSimPreCtx => c.state.ctx)
      encWordSimPreCtx encBits := by fun_prop
  have hdebCtx : ComputableInPolyTime (fun c : WordSimPreCtx => c.choice.debit)
      encWordSimPreCtx encNat := by fun_prop
  exact (isPPTOn_simAfterOpen tag htag S bound hbound sys
    (finFn := finFn) (mkNext := mkNext)
    hnCtx hckCtx hpkCtx hctxCtx (encSimNote_nf_polyTime hnoteSelC) hdebCtx hcom hfin hnext).congr
    fun _ => rfl

/-- One step body of `simPreLoopStepWord` on active pre-challenge state `ps`. -/
noncomputable def simPreLoopStepBody
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (a : WordSimPreArgs) (ps : WordSimPreState) : ProbComp (Option WordSimPreState) := do
  let rawChoice ← adv.choosePre a.n ps.i ps.st
  let choice := preSpendChoiceDecoder.decode rawChoice
  let noteSel := if choice.client then ps.note1 else ps.note0
  if !spendAdmissible (bound a.n) noteSel.bal noteSel.ref choice.debit then
    return none
  else
    let nfPrime ← nfGen a.n
    let rPrime ← Com.openSample a.n
    simPreStepAfterOpen Com tag S bound sys adv ⟨a, ps, choice, nfPrime, rPrime⟩

private theorem isPPTOn_simPreLoopStepBody
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encNat)) encBits)
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (sys : WordProverSystem) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsPPTOn (encPair encWordSimPreArgs encWordSimPreState) (encOption encWordSimPreState)
      (fun p => simPreLoopStepBody Com tag S bound sys nfGen adv p.1 p.2) := by
  have hchoice : IsPPTOn (encPair encWordSimPreArgs encWordSimPreState) encBits fun p =>
      adv.choosePre p.1.n p.2.i p.2.st :=
    hadv.choosePre.preprocess
      ((by fun_prop :
        ComputableInPolyTime (fun p : WordSimPreArgs × WordSimPreState => p.1.n) _ encUnary).prod
        ((by fun_prop :
          ComputableInPolyTime (fun p : WordSimPreArgs × WordSimPreState => p.2.i)
          _ encUnary).prod (by fun_prop)))
  have hnf : IsPPTOn (encPair (encPair encWordSimPreArgs encWordSimPreState) encBits) encBits
      fun q => nfGen q.1.1.n :=
    hnfGen.preprocess (by fun_prop)
  have hr : IsPPTOn (encPair (encPair (encPair encWordSimPreArgs encWordSimPreState) encBits)
      encBits) encBits fun r => Com.openSample r.1.1.1.n :=
    Com.openSample_ppt.preprocess (by fun_prop)
  have hafter := (isPPTOn_simPreStepAfterOpen Com tag htag S bound hbound sys adv hadv).preprocess
    (show ComputableInPolyTime
      (fun s : ((WordSimPreArgs × WordSimPreState) × List Bool) × List Bool × List Bool =>
        ⟨s.1.1.1, s.1.1.2, preSpendChoiceDecoder.decode s.1.2, s.2.1, s.2.2⟩)
      (encPair (encPair (encPair encWordSimPreArgs encWordSimPreState) encBits)
        (encPair encBits encBits)) encWordSimPreCtx by
      refine encWordSimPreCtx_mk_polyTime (by fun_prop) (by fun_prop)
        (preSpendChoiceDecoder.computableInPolyTime.comp (by fun_prop)) (by fun_prop) (by fun_prop))
  have hopen := IsPPTOn.bind_pair hr (hafter.preprocess (show ComputableInPolyTime
    (fun s : (((WordSimPreArgs × WordSimPreState) × List Bool) × List Bool) × List Bool =>
      (s.1.1, (s.1.2, s.2)))
    (encPair (encPair (encPair (encPair encWordSimPreArgs encWordSimPreState) encBits) encBits)
      encBits)
    (encPair (encPair (encPair encWordSimPreArgs encWordSimPreState) encBits)
      (encPair encBits encBits)) by fun_prop))
  have hbranch := IsPPTOn.bind_pair hnf hopen
  have hcond : ComputableInPolyTime
      (fun q : (WordSimPreArgs × WordSimPreState) × List Bool =>
        let choice := preSpendChoiceDecoder.decode q.2
        let noteSel := if choice.client then q.1.2.note1 else q.1.2.note0
        !spendAdmissible (bound q.1.1.n) noteSel.bal noteSel.ref choice.debit)
      (encPair (encPair encWordSimPreArgs encWordSimPreState) encBits) encBool := by
    let E := encPair (encPair encWordSimPreArgs encWordSimPreState) encBits
    have hch : ComputableInPolyTime
        (fun q : (WordSimPreArgs × WordSimPreState) × List Bool =>
          preSpendChoiceDecoder.decode q.2) E encPreSpendChoice :=
      preSpendChoiceDecoder.computableInPolyTime.comp (ComputableInPolyTime.snd _ _)
    have hn : ComputableInPolyTime
        (fun q : (WordSimPreArgs × WordSimPreState) × List Bool => q.1.1.n) E encUnary := by
      fun_prop
    have hnoteSel : ComputableInPolyTime
        (fun q : (WordSimPreArgs × WordSimPreState) × List Bool =>
          let choice := preSpendChoiceDecoder.decode q.2
          if choice.client then q.1.2.note1 else q.1.2.note0) E encSimNote :=
      ComputableInPolyTime.ite (encPreSpendChoice_client_polyTime hch)
        (by fun_prop) (by fun_prop)
    exact ComputableInPolyTime.bool_not.comp (computableInPolyTime_spendAdmissible
      (hbound.comp hn) (encSimNote_bal_polyTime hnoteSel)
      (encSimNote_ref_polyTime hnoteSel) (encPreSpendChoice_debit_polyTime hch))
  have hif := IsPPTOn.cond hcond (ComputableInPolyTime.const none).isPPTOn hbranch
  exact (IsPPTOn.bind_pair hchoice hif).congr fun p => by
    simp [simPreLoopStepBody]

/-- Iteration step of `runSimPreLoopWord` on `Option WordSimPreState`. -/
noncomputable def simPreLoopStepWord
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (a : WordSimPreArgs) : Option WordSimPreState → ProbComp (Option WordSimPreState)
  | none => return none
  | some ps => simPreLoopStepBody Com tag S bound sys nfGen adv a ps

private def defaultSimPreState : WordSimPreState :=
  { pk := [], ctx := [], note0 := ⟨[], 0, 0⟩, note1 := ⟨[], 0, 0⟩, st := [], i := 0 }

private theorem isPPTOn_simPreLoopStepWord
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encNat)) encBits)
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (sys : WordProverSystem) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsPPTOn (encPair encWordSimPreArgs (encOption encWordSimPreState))
      (encOption encWordSimPreState)
      (fun p => simPreLoopStepWord Com tag S bound sys nfGen adv p.1 p.2) :=
  isPPTOn_optionPairBranch defaultSimPreState
    (someFn := fun q => simPreLoopStepBody Com tag S bound sys nfGen adv q.1.1 q.2)
    (noneFn := fun _ => pure none)
    ((isPPTOn_simPreLoopStepBody Com tag htag S bound hbound sys nfGen hnfGen adv hadv).preprocess
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _) |>.prod
        (ComputableInPolyTime.snd _ _)))
    (ComputableInPolyTime.const none).isPPTOn
    (simPreLoopStepWord Com tag S bound sys nfGen adv)
    (fun _ => rfl) (fun _ _ => rfl)

/-- Standalone word-level simulator pre-challenge loop followed by `runSimChalLoopWord`. -/
noncomputable def runSimPreLoopWord
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool))
    (preRounds challengeSpends : ℕ → ℕ) (adv : WordUnlinkAdversary)
    (a : WordSimPreArgs) : ProbComp Bool := do
  let res? ← OracleComp.iterate a.rem (simPreLoopStepWord Com tag S bound sys nfGen adv a)
    (some a.init)
  match res? with
  | none => return false
  | some ps =>
    let chalInit : WordSimChalState :=
      if a.b then
        { pk := ps.pk, ctx := ps.ctx, noteAct := ps.note1, balOther := ps.note0.bal,
          refOther := ps.note0.ref, st := ps.st, j := 0 }
      else
        { pk := ps.pk, ctx := ps.ctx, noteAct := ps.note0, balOther := ps.note1.bal,
          refOther := ps.note1.ref, st := ps.st, j := 0 }
    runSimChalLoopWord preRounds Com tag S bound sys nfGen adv
      { n := a.n, ck := a.ck, dummyNf := a.dummyNf, cutoff := a.cutoff,
        rem := challengeSpends a.n, init := chalInit }

private def simPreNfCap (cnf dnf : ℕ) (a : WordSimPreArgs) : ℕ :=
  max (max (max a.init.note0.nf.length a.init.note1.nf.length) a.dummyNf.length)
    (cnf * (a.n + 1) ^ dnf)

private def simPreBalCap (cb db : ℕ) (a : WordSimPreArgs) : ℕ :=
  max (max (encNat a.init.note0.bal).length (encNat a.init.note1.bal).length)
    (cb * (a.n + 1) ^ db)

private def simPreRefCap (cb db : ℕ) (a : WordSimPreArgs) : ℕ :=
  max (max (encNat a.init.note0.ref).length (encNat a.init.note1.ref).length)
    (cb * (a.n + 1) ^ db)

private def simPreStepMax (cnf dnf copen dopen cb db ceval deval cpi dpi cg dg : ℕ)
    (a : WordSimPreArgs) : ℕ :=
  let nfCap := simPreNfCap cnf dnf a
  let comMax := simComMax ceval deval a.n a.ck.length nfCap a.init.ctx.length
    (cb * (a.n + 1) ^ db) (copen * (a.n + 1) ^ dopen)
  let qMax := simQMax a.init.pk.length a.init.ctx.length nfCap (cb * (a.n + 1) ^ db) comMax
  let piMax := simPiMax cpi dpi a.n a.ck.length qMax
  simStepMax cg dg a.n (a.init.i + a.rem) nfCap (cb * (a.n + 1) ^ db) comMax piMax

private def simPreNoteMax (cnf dnf cb db : ℕ) (a : WordSimPreArgs) : ℕ :=
  simNoteMax (simPreNfCap cnf dnf a) (simPreBalCap cb db a) (simPreRefCap cb db a)

private def simPreStMax (cnf dnf copen dopen cb db ceval deval cpi dpi cg dg : ℕ)
    (a : WordSimPreArgs) : ℕ :=
  a.init.st.length + a.rem * simPreStepMax cnf dnf copen dopen cb db ceval deval cpi dpi cg dg a

private theorem computableInPolyTime_simPreCaps
    (cnf dnf copen dopen cb db ceval deval cpi dpi cg dg : ℕ) :
    ComputableInPolyTime (simPreNfCap cnf dnf) encWordSimPreArgs encUnary ∧
    ComputableInPolyTime (simPreBalCap cb db) encWordSimPreArgs encUnary ∧
    ComputableInPolyTime (simPreRefCap cb db) encWordSimPreArgs encUnary ∧
    ComputableInPolyTime (simPreNoteMax cnf dnf cb db) encWordSimPreArgs encUnary ∧
    ComputableInPolyTime
      (simPreStMax cnf dnf copen dopen cb db ceval deval cpi dpi cg dg)
      encWordSimPreArgs encUnary := by
  have hn : ComputableInPolyTime (fun a : WordSimPreArgs => a.n)
      encWordSimPreArgs encUnary := by fun_prop
  have hrem : ComputableInPolyTime (fun a : WordSimPreArgs => a.rem)
      encWordSimPreArgs encUnary := by fun_prop
  have hpkLen : ComputableInPolyTime (fun a : WordSimPreArgs => a.init.pk.length)
      encWordSimPreArgs encUnary := by fun_prop
  have hctxLen : ComputableInPolyTime (fun a : WordSimPreArgs => a.init.ctx.length)
      encWordSimPreArgs encUnary := by fun_prop
  have hckLen : ComputableInPolyTime (fun a : WordSimPreArgs => a.ck.length)
      encWordSimPreArgs encUnary := by fun_prop
  have hdumLen : ComputableInPolyTime (fun a : WordSimPreArgs => a.dummyNf.length)
      encWordSimPreArgs encUnary := by fun_prop
  have hnf0LenA : ComputableInPolyTime (fun a : WordSimPreArgs => a.init.note0.nf.length)
      encWordSimPreArgs encUnary := by fun_prop
  have hnf1LenA : ComputableInPolyTime (fun a : WordSimPreArgs => a.init.note1.nf.length)
      encWordSimPreArgs encUnary := by fun_prop
  have hbal0LenA : ComputableInPolyTime
      (fun a : WordSimPreArgs => (encNat a.init.note0.bal).length)
      encWordSimPreArgs encUnary := computableInPolyTime_encNatLen (by fun_prop)
  have hbal1LenA : ComputableInPolyTime
      (fun a : WordSimPreArgs => (encNat a.init.note1.bal).length)
      encWordSimPreArgs encUnary := computableInPolyTime_encNatLen (by fun_prop)
  have href0LenA : ComputableInPolyTime
      (fun a : WordSimPreArgs => (encNat a.init.note0.ref).length)
      encWordSimPreArgs encUnary := computableInPolyTime_encNatLen (by fun_prop)
  have href1LenA : ComputableInPolyTime
      (fun a : WordSimPreArgs => (encNat a.init.note1.ref).length)
      encWordSimPreArgs encUnary := computableInPolyTime_encNatLen (by fun_prop)
  have hiA : ComputableInPolyTime (fun a : WordSimPreArgs => a.init.i)
      encWordSimPreArgs encUnary := by fun_prop
  have hnfLP : ComputableInPolyTime (fun a : WordSimPreArgs => cnf * (a.n + 1) ^ dnf)
      encWordSimPreArgs encUnary := by fun_prop
  have hopenLP : ComputableInPolyTime (fun a : WordSimPreArgs => copen * (a.n + 1) ^ dopen)
      encWordSimPreArgs encUnary := by fun_prop
  have hbndLP : ComputableInPolyTime (fun a : WordSimPreArgs => cb * (a.n + 1) ^ db)
      encWordSimPreArgs encUnary := by fun_prop
  have hnfCapP : ComputableInPolyTime (simPreNfCap cnf dnf) encWordSimPreArgs encUnary :=
    ComputableInPolyTime.unary_max.comp
      ((ComputableInPolyTime.unary_max.comp
        ((ComputableInPolyTime.unary_max.comp (hnf0LenA.prod hnf1LenA)).prod hdumLen)).prod hnfLP)
  have hbalCapP : ComputableInPolyTime (simPreBalCap cb db) encWordSimPreArgs encUnary :=
    ComputableInPolyTime.unary_max.comp
      ((ComputableInPolyTime.unary_max.comp (hbal0LenA.prod hbal1LenA)).prod hbndLP)
  have hrefCapP : ComputableInPolyTime (simPreRefCap cb db) encWordSimPreArgs encUnary :=
    ComputableInPolyTime.unary_max.comp
      ((ComputableInPolyTime.unary_max.comp (href0LenA.prod href1LenA)).prod hbndLP)
  have hnoteP : ComputableInPolyTime (fun a => simPreNoteMax cnf dnf cb db a)
      encWordSimPreArgs encUnary := by
    dsimp only [simPreNoteMax, simNoteMax]
    fun_prop
  have hiMaxP : ComputableInPolyTime (fun a : WordSimPreArgs => a.init.i + a.rem)
      encWordSimPreArgs encUnary := ComputableInPolyTime.unary_add' hiA hrem
  have hstepP : ComputableInPolyTime
      (simPreStepMax cnf dnf copen dopen cb db ceval deval cpi dpi cg dg)
      encWordSimPreArgs encUnary :=
    simStepMax_poly ceval deval cpi dpi cg dg hn hckLen hpkLen hctxLen hiMaxP
      hnfCapP hbndLP hopenLP
  have hstMaxP : ComputableInPolyTime
      (fun a => simPreStMax cnf dnf copen dopen cb db ceval deval cpi dpi cg dg a)
      encWordSimPreArgs encUnary := by
    dsimp only [simPreStMax]
    fun_prop
  exact ⟨hnfCapP, hbalCapP, hrefCapP, hnoteP, hstMaxP⟩

private theorem computableInPolyTime_preToChalArgs {γ : Type} {eg : γ ↪ List Bool}
    (challengeSpends : ℕ → ℕ)
    (hchallengeSpends : ComputableInPolyTime challengeSpends encUnary encUnary)
    {aFn : γ → WordSimPreArgs} {psFn : γ → WordSimPreState}
    (ha : ComputableInPolyTime aFn eg encWordSimPreArgs)
    (hps : ComputableInPolyTime psFn eg encWordSimPreState) :
    ComputableInPolyTime (fun q =>
      let a := aFn q
      let ps := psFn q
      let chalInit : WordSimChalState :=
        if a.b then
          { pk := ps.pk, ctx := ps.ctx, noteAct := ps.note1, balOther := ps.note0.bal,
            refOther := ps.note0.ref, st := ps.st, j := 0 }
        else
          { pk := ps.pk, ctx := ps.ctx, noteAct := ps.note0, balOther := ps.note1.bal,
            refOther := ps.note1.ref, st := ps.st, j := 0 }
      ({ n := a.n, ck := a.ck, dummyNf := a.dummyNf, cutoff := a.cutoff,
         rem := challengeSpends a.n, init := chalInit } : WordSimChalArgs))
      eg encWordSimChalArgs := by
  have hn : ComputableInPolyTime (fun q => (aFn q).n) eg encUnary := by
    fun_prop
  have hrem : ComputableInPolyTime (fun q => challengeSpends (aFn q).n) eg encUnary :=
    hchallengeSpends.comp hn
  have hst1 : ComputableInPolyTime (fun q =>
      (⟨(psFn q).pk, (psFn q).ctx, (psFn q).note1, (psFn q).note0.bal, (psFn q).note0.ref,
        (psFn q).st, 0⟩ : WordSimChalState)) eg encWordSimChalState :=
    encWordSimChalState_mk_polyTime (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop) (.const 0)
  have hst0 : ComputableInPolyTime (fun q =>
      (⟨(psFn q).pk, (psFn q).ctx, (psFn q).note0, (psFn q).note1.bal, (psFn q).note1.ref,
        (psFn q).st, 0⟩ : WordSimChalState)) eg encWordSimChalState :=
    encWordSimChalState_mk_polyTime (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop) (.const 0)
  have hinitC : ComputableInPolyTime (fun q =>
      if (aFn q).b then
        (⟨(psFn q).pk, (psFn q).ctx, (psFn q).note1, (psFn q).note0.bal, (psFn q).note0.ref,
          (psFn q).st, 0⟩ : WordSimChalState)
      else
        ⟨(psFn q).pk, (psFn q).ctx, (psFn q).note0, (psFn q).note1.bal, (psFn q).note1.ref,
          (psFn q).st, 0⟩) eg encWordSimChalState :=
    ComputableInPolyTime.ite (by fun_prop) hst1 hst0
  exact encWordSimChalArgs_mk_polyTime hn (by fun_prop) (by fun_prop) (by fun_prop) hrem hinitC

private theorem isPPTOn_runSimPreLoopWord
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
    IsPPTOn encWordSimPreArgs encBool
      (runSimPreLoopWord Com tag S bound sys nfGen preRounds challengeSpends adv) := by
  obtain ⟨cnf, dnf, hnfLen⟩ := hnfGen.length_le
  obtain ⟨copen, dopen, hopenLen⟩ := Com.openSample_ppt.length_le
  obtain ⟨cb, db, hbLen⟩ := hbound.polyBounded_length.exists_le
  obtain ⟨ceval, deval, hevalLen⟩ := Com.eval_polyTime.polyBounded_length.exists_le
  obtain ⟨cpi, dpi, hpiLen⟩ := sys.simulate_ppt.length_le
  obtain ⟨cg, dg, hchgGrow, hfinGrow, _, _⟩ := hadv.exists_state_growth
  let nfCap := simPreNfCap cnf dnf
  let balCap := simPreBalCap cb db
  let refCap := simPreRefCap cb db
  let stepMax := simPreStepMax cnf dnf copen dopen cb db ceval deval cpi dpi cg dg
  let stMax := simPreStMax cnf dnf copen dopen cb db ceval deval cpi dpi cg dg
  let noteMax := simPreNoteMax cnf dnf cb db
  let stateSize : WordSimPreArgs → ℕ := fun a =>
    2 * a.init.pk.length + 2 * a.init.ctx.length + 2 * noteMax a +
      2 * noteMax a + 2 * stMax a + (a.init.i + a.rem) + 6
  let inv : WordSimPreArgs → ℕ → Option WordSimPreState → Prop := fun a idx s? =>
    match s? with
    | none => True
    | some ps =>
      ps.pk = a.init.pk ∧ ps.ctx = a.init.ctx ∧ ps.i = a.init.i + idx ∧
        ps.note0.nf.length ≤ nfCap a ∧ (encNat ps.note0.bal).length ≤ balCap a ∧
        (encNat ps.note0.ref).length ≤ refCap a ∧
        ps.note1.nf.length ≤ nfCap a ∧ (encNat ps.note1.bal).length ≤ balCap a ∧
        (encNat ps.note1.ref).length ≤ refCap a ∧
        ps.st.length ≤ a.init.st.length + idx * stepMax a
  have hcount : ComputableInPolyTime (fun a : WordSimPreArgs => a.rem)
      encWordSimPreArgs encUnary := by fun_prop
  have hinit : ComputableInPolyTime (fun a : WordSimPreArgs => some a.init)
      encWordSimPreArgs (encOption encWordSimPreState) :=
    (ComputableInPolyTime.optionSome encWordSimPreState).comp (by fun_prop)
  have hstep := isPPTOn_simPreLoopStepWord Com tag htag S bound hbound sys nfGen hnfGen adv hadv
  have hbase : ∀ a, inv a 0 (some a.init) := by
    intro a
    refine ⟨rfl, rfl, (Nat.add_zero _).symm, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩
    · exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
  have hpres : ∀ a idx st? (hi : idx < a.rem) (hs : inv a idx st?) next,
      next ∈ (ProbComp.eval (simPreLoopStepWord Com tag S bound sys nfGen adv a st?)).support →
      inv a (idx + 1) next := by
    intro a idx st? hi hs next hnext
    cases st? with
    | none =>
      simp only [simPreLoopStepWord, ProbComp.eval_pure, PMF.support_pure,
        Set.mem_singleton_iff] at hnext
      subst hnext
      trivial
    | some ps =>
      obtain ⟨hpk, hctx, hiEq, hn0f, hn0b, hn0r, hn1f, hn1b, hn1r, hst⟩ := hs
      simp only [simPreLoopStepWord, simPreLoopStepBody, ProbComp.eval_bind,
        PMF.mem_support_bind_iff] at hnext
      rcases hnext with ⟨rawChoice, hrawChoice, hrest⟩
      let choice := preSpendChoiceDecoder.decode rawChoice
      let noteSel := if choice.client then ps.note1 else ps.note0
      by_cases hadm : spendAdmissible (bound a.n) noteSel.bal noteSel.ref choice.debit
      · simp only [hadm, choice, noteSel, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          ProbComp.eval_bind, PMF.mem_support_bind_iff] at hrest
        rcases hrest with ⟨nfPrime, hnfP, rPrime, hrP, hstep⟩
        let tPrime := noteSel.bal + noteSel.ref - choice.debit
        let idxSlot := 2 + ps.i
        let msg : CommitMsg (List Bool) (List Bool) :=
          if idxSlot < a.cutoff then ⟨a.dummyNf, ps.ctx, 0⟩ else ⟨nfPrime, ps.ctx, tPrime⟩
        let cPrime := Com.eval a.n a.ck (encCommitMsg msg) rPrime
        simp only [simPreStepAfterOpen, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hstep
        rcases hstep with ⟨pi, hpi, rawResp, hrawResp, hout⟩
        let resp := spendRespDecoder.decode rawResp
        by_cases hok : resp.refund < bound a.n &&
            S.verify ps.pk (tag a.n cPrime resp.refund) resp.sig
        · dsimp only [resp, cPrime, msg, idxSlot, tPrime, noteSel, choice] at hok hout
          simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
            PMF.support_pure, Set.mem_singleton_iff] at hout
          subst hout
          have hadmAct := of_decide_eq_true hadm
          have hdeb_lt : choice.debit < bound a.n := hadmAct.1
          have htP_lt : tPrime < bound a.n := hadmAct.2.2
          have href_lt : resp.refund < bound a.n :=
            of_decide_eq_true ((Bool.and_eq_true _ _).mp hok).1
          have hnfP_len : nfPrime.length ≤ nfCap a := by
            have h := hnfLen a.n nfPrime hnfP
            simp only [encUnary_apply, List.length_replicate, encBits_apply] at h
            exact h.trans (le_max_right _ _)
          have hbnd_len : (encNat (bound a.n)).length ≤ cb * (a.n + 1) ^ db := by
            simpa only [encUnary_apply, List.length_replicate] using hbLen a.n
          have htP_raw : (encNat tPrime).length ≤ cb * (a.n + 1) ^ db :=
            (length_encNat_mono htP_lt.le).trans hbnd_len
          have htP_len : (encNat tPrime).length ≤ balCap a := htP_raw.trans (le_max_right _ _)
          have hdeb_len : (encNat choice.debit).length ≤ cb * (a.n + 1) ^ db :=
            (length_encNat_mono hdeb_lt.le).trans hbnd_len
          have hsel_nf : noteSel.nf.length ≤ nfCap a := by
            dsimp only [noteSel]
            cases choice.client <;> simp [hn0f, hn1f]
          have hopenB := hopenLen a.n rPrime hrP
          simp only [encUnary_apply, List.length_replicate, encBits_apply] at hopenB
          have hpiB := hpiLen
            (a.n, a.ck, encProofStatement (.spend ⟨ps.pk, ps.ctx, noteSel.nf, choice.debit,
              cPrime⟩)) pi hpi
          simp only [encBits_apply] at hpiB
          have hevalB := hevalLen (a.n, a.ck, encCommitMsg msg, rPrime)
          simp only [encSecWordTriple, encBits_apply] at hevalB
          have hfinB := hfinGrow a.n ps.i choice.st noteSel.nf choice.debit cPrime pi rawResp
            (by simpa only [choice, noteSel, cPrime, msg, idxSlot, tPrime] using hrawResp)
          obtain ⟨href_raw, hst'⟩ := simStep_iteCommit_bounds
            (2 + ps.i < a.cutoff)
            (by simpa only [encUnary_apply, List.length_replicate] using hopenB)
            le_rfl (hbLen a.n) href_lt
            ((le_max_right _ _).trans (le_max_left _ _)) hnfP_len htP_raw hdeb_len
            rfl (congrArg List.length hpk) (congrArg List.length hctx) hsel_nf (by omega) hst
            (by simpa only [msg, idxSlot, tPrime] using hevalB)
            (by simpa only [cPrime, msg, idxSlot, tPrime] using hpiB)
            (hchgGrow a.n ps.i ps.st rawChoice hrawChoice)
            (by simpa only [choice, noteSel, cPrime, msg, idxSlot, tPrime] using hfinB)
          have href_len : (encNat resp.refund).length ≤ refCap a :=
            href_raw.trans (le_max_right _ _)
          cases hcli : choice.client
          · have hnt : noteSel = ps.note0 := by simp [noteSel, hcli]
            have hbal' : (encNat (ps.note0.bal + ps.note0.ref - choice.debit)).length ≤
                balCap a := by
              simpa [tPrime, hnt] using htP_len
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨hpk, hctx, by dsimp; omega, hnfP_len, hbal', href_len,
              hn1f, hn1b, hn1r, hst'⟩
          · have hnt : noteSel = ps.note1 := by simp [noteSel, hcli]
            have hbal' : (encNat (ps.note1.bal + ps.note1.ref - choice.debit)).length ≤
                balCap a := by
              simpa [tPrime, hnt] using htP_len
            simp only [↓reduceIte]
            refine ⟨hpk, hctx, by dsimp; omega, hn0f, hn0b, hn0r,
              hnfP_len, hbal', href_len, hst'⟩
        · dsimp only [resp, cPrime, msg, idxSlot, tPrime, noteSel, choice] at hok hout
          simp only [hok, Bool.not_false, ↓reduceIte, ProbComp.eval_pure, PMF.support_pure,
            Set.mem_singleton_iff] at hout
          subst hout
          trivial
      · simp only [hadm, choice, noteSel, Bool.not_false, ↓reduceIte, ProbComp.eval_pure,
          PMF.support_pure, Set.mem_singleton_iff] at hrest
        subst hrest
        trivial
  have hSizePoly : ComputableInPolyTime stateSize encWordSimPreArgs encUnary := by
    obtain ⟨_, _, _, hnoteP, hstMaxP⟩ :=
      computableInPolyTime_simPreCaps cnf dnf copen dopen cb db ceval deval cpi dpi cg dg
    dsimp only [stateSize]
    fun_prop
  have hSizeInv : ∀ a idx st?, idx ≤ a.rem → inv a idx st? →
      ((encOption encWordSimPreState) st?).length ≤ stateSize a := by
    intro a idx st? hi hs
    cases st? with
    | none =>
      rw [length_encOption_none]
      dsimp only [stateSize]
      omega
    | some ps =>
      obtain ⟨hpk, hctx, hiEq, hn0f, hn0b, hn0r, hn1f, hn1b, hn1r, hst⟩ := hs
      have hpkL : ps.pk.length = a.init.pk.length := congrArg List.length hpk
      have hctxL : ps.ctx.length = a.init.ctx.length := congrArg List.length hctx
      have hstMax : ps.st.length ≤ stMax a :=
        hst.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _)
      have hnote0 : (encSimNote ps.note0).length ≤ noteMax a := by
        dsimp only [nfCap, balCap, refCap] at hn0f hn0b hn0r
        simp only [encSimNote_apply, length_encPair, encBits_apply]
        dsimp only [noteMax, simPreNoteMax, simNoteMax]
        omega
      have hnote1 : (encSimNote ps.note1).length ≤ noteMax a := by
        dsimp only [nfCap, balCap, refCap] at hn1f hn1b hn1r
        simp only [encSimNote_apply, length_encPair, encBits_apply]
        dsimp only [noteMax, simPreNoteMax, simNoteMax]
        omega
      rw [length_encOption_some, encWordSimPreState_apply, length_encPair, length_encPair,
        length_encPair, length_encPair, length_encPair]
      simp only [encBits_apply, encUnary_apply, List.length_replicate]
      dsimp only [stateSize]
      omega
  have hloop := (IsPPTOn.iterateWith_spec (input := encWordSimPreArgs)
    (stateEncoding := encOption encWordSimPreState) (step := fun a =>
      simPreLoopStepWord Com tag S bound sys nfGen adv a)
    hcount hinit hstep inv hbase hpres
    (ComputableInPolyTime.polyBounded hSizePoly) hSizeInv).1
  have hchal := isPPTOn_runSimChalLoopWord preRounds hpreRounds Com tag htag S bound hbound
    sys nfGen hnfGen adv hadv
  have hsome : IsPPTOn (encPair (encPair encWordSimPreArgs (encOption encWordSimPreState))
      encWordSimPreState) encBool fun q =>
      let a := q.1.1
      let ps := q.2
      let chalInit : WordSimChalState :=
        if a.b then
          { pk := ps.pk, ctx := ps.ctx, noteAct := ps.note1, balOther := ps.note0.bal,
            refOther := ps.note0.ref, st := ps.st, j := 0 }
        else
          { pk := ps.pk, ctx := ps.ctx, noteAct := ps.note0, balOther := ps.note1.bal,
            refOther := ps.note1.ref, st := ps.st, j := 0 }
      runSimChalLoopWord preRounds Com tag S bound sys nfGen adv
        { n := a.n, ck := a.ck, dummyNf := a.dummyNf, cutoff := a.cutoff,
          rem := challengeSpends a.n, init := chalInit } :=
    hchal.preprocess (computableInPolyTime_preToChalArgs challengeSpends hchallengeSpends
      (by fun_prop) (by fun_prop))
  have htail := isPPTOn_optionPairBranch (Caller := WordSimPreArgs) defaultSimPreState
    (someFn := fun (q : (WordSimPreArgs × Option WordSimPreState) × WordSimPreState) =>
      let a := q.1.1
      let ps := q.2
      let chalInit : WordSimChalState :=
        if a.b then
          ⟨ps.pk, ps.ctx, ps.note1, ps.note0.bal, ps.note0.ref, ps.st, 0⟩
        else
          ⟨ps.pk, ps.ctx, ps.note0, ps.note1.bal, ps.note1.ref, ps.st, 0⟩
      runSimChalLoopWord preRounds Com tag S bound sys nfGen adv
        ⟨a.n, a.ck, a.dummyNf, a.cutoff, challengeSpends a.n, chalInit⟩)
    (noneFn := fun _ => pure false)
    hsome (ComputableInPolyTime.const false).isPPTOn
    (fun (a : WordSimPreArgs) res? => match res? with
      | none => return false
      | some ps =>
        let chalInit : WordSimChalState :=
          if a.b then
            ⟨ps.pk, ps.ctx, ps.note1, ps.note0.bal, ps.note0.ref, ps.st, 0⟩
          else
            ⟨ps.pk, ps.ctx, ps.note0, ps.note1.bal, ps.note1.ref, ps.st, 0⟩
        runSimChalLoopWord preRounds Com tag S bound sys nfGen adv
          ⟨a.n, a.ck, a.dummyNf, a.cutoff, challengeSpends a.n, chalInit⟩)
    (fun _ => rfl) (fun _ _ => rfl)
  exact IsPPTOn.bind_pair hloop htail

private theorem simPreLoopStepWord_eq
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (n : ℕ) (ck dummyNf : List Bool) (b : Bool) (cutoff rem1 rem2 : ℕ)
    (init1 init2 : WordSimPreState) :
    simPreLoopStepWord Com tag S bound sys nfGen adv
        ⟨n, ck, dummyNf, b, cutoff, rem1, init1⟩ =
      simPreLoopStepWord Com tag S bound sys nfGen adv
        ⟨n, ck, dummyNf, b, cutoff, rem2, init2⟩ := by
  funext s?
  cases s? <;> simp only [simPreLoopStepWord, simPreLoopStepBody, simPreStepAfterOpen]

private theorem run_simPreLoopIterate_eq {preRounds challengeSpends : ℕ → ℕ}
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (adv : WordUnlinkAdversary)
    (n : ℕ) (ck dummyNf pk ctx : List Bool) (b : Bool) (cutoff rem : ℕ) (hrem : rem ≤ preRounds n)
    (note0 note1 : SimNote (List Bool)) (st : List Bool) :
    ProbComp.eval (runSimPreLoopWord Com tag S bound sys nfGen preRounds challengeSpends adv
      ⟨n, ck, dummyNf, b, cutoff, rem, ⟨pk, ctx, note0, note1, st, preRounds n - rem⟩⟩) =
      ProbComp.eval (preLoopSim
        ⟨Com.openingCommitment n, nfGen n, tag n, S.toScheme n, bound n, sys.prover n, ck, dummyNf⟩
        (adv.toTyped (preRounds n) (challengeSpends n) n) pk ctx b cutoff rem hrem
        note0 note1 st) := by
  induction rem generalizing note0 note1 st with
  | zero =>
    simp only [runSimPreLoopWord, preLoopSim, OracleComp.iterate_zero, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind]
    cases b <;>
      simpa only [Bool.false_eq_true, ↓reduceIte, Nat.sub_self] using
        run_simChalLoopIterate_eq (preRounds := preRounds) Com tag S bound sys nfGen adv n ck
          dummyNf pk ctx cutoff (challengeSpends n) (le_refl _) _ _ _ st
  | succ rem' ih =>
    simp only [runSimPreLoopWord]
    rw [OracleComp.iterate_succ_bind]
    simp only [bind_assoc, preLoopSim, simPreLoopStepWord, simPreLoopStepBody,
      WordUnlinkAdversary.toTyped, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map,
      Function.comp_def]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun rawChoice _ => ?_
    let choice := preSpendChoiceDecoder.decode rawChoice
    let noteSel := if choice.client then note1 else note0
    by_cases hadm : spendAdmissible (bound n) noteSel.bal noteSel.ref choice.debit
    · dsimp only [choice, noteSel] at hadm ⊢
      simp only [hadm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
        PMF.bind_bind]
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun nfPrime _ => ?_
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun rPrime _ => ?_
      dsimp only [simPreStepAfterOpen]
      simp only [ProbComp.eval_bind, PMF.bind_bind, WordProverSystem.prover, ProbComp.eval_map]
      simp_rw [eval_ite_pure_option_bind, apply_ite ProbComp.eval]
      let cPrime := Com.eval n ck (encCommitMsg
        (if 2 + (preRounds n - (rem' + 1)) < cutoff then ⟨dummyNf, ctx, 0⟩
        else ⟨nfPrime, ctx, noteSel.bal + noteSel.ref - choice.debit⟩)) rPrime
      have hcEq : (Com.openingCommitment n).eval ck
          (if 2 + (preRounds n - (rem' + 1)) < cutoff then ⟨dummyNf, ctx, 0⟩
          else ⟨nfPrime, ctx,
            (if (preSpendChoiceDecoder.decode rawChoice).client then note1 else note0).bal +
              (if (preSpendChoiceDecoder.decode rawChoice).client then note1 else note0).ref -
              (preSpendChoiceDecoder.decode rawChoice).debit⟩)
          rPrime = cPrime := rfl
      conv_rhs => simp only [hcEq]
      refine simSpendAfterOpen_bind_congr S tag bound n pk cPrime
        (sys.simulate n ck (encProofStatement (.spend ⟨pk, ctx, noteSel.nf, choice.debit, cPrime⟩)))
        (fun pi => adv.finalizePre n (preRounds n - (rem' + 1)) choice.st noteSel.nf choice.debit
          cPrime pi)
        ((ProbComp.eval (OracleComp.iterate rem'
          (simPreLoopStepWord Com tag S bound sys nfGen adv
            ⟨n, ck, dummyNf, b, cutoff, rem' + 1,
              ⟨pk, ctx, note0, note1, st, preRounds n - (rem' + 1)⟩⟩)
          none)).bind fun a => ProbComp.eval (match a with
            | none => pure false
            | some ps =>
              runSimChalLoopWord preRounds Com tag S bound sys nfGen adv
                ⟨n, ck, dummyNf, cutoff, challengeSpends n,
                  if b then ⟨ps.pk, ps.ctx, ps.note1, ps.note0.bal, ps.note0.ref, ps.st, 0⟩
                  else ⟨ps.pk, ps.ctx, ps.note0, ps.note1.bal, ps.note1.ref, ps.st, 0⟩⟩))
        (fun resp =>
          let noteUpdated : SimNote (List Bool) :=
            ⟨nfPrime, noteSel.bal + noteSel.ref - choice.debit, resp.refund⟩
          (ProbComp.eval (OracleComp.iterate rem'
            (simPreLoopStepWord Com tag S bound sys nfGen adv
              ⟨n, ck, dummyNf, b, cutoff, rem' + 1,
                ⟨pk, ctx, note0, note1, st, preRounds n - (rem' + 1)⟩⟩)
            (some ⟨pk, ctx, if choice.client then note0 else noteUpdated,
              if choice.client then noteUpdated else note1, resp.st,
              preRounds n - (rem' + 1) + 1⟩))).bind fun a =>
            ProbComp.eval (match a with
              | none => pure false
              | some ps =>
                runSimChalLoopWord preRounds Com tag S bound sys nfGen adv
                  ⟨n, ck, dummyNf, cutoff, challengeSpends n,
                    if b then ⟨ps.pk, ps.ctx, ps.note1, ps.note0.bal, ps.note0.ref, ps.st, 0⟩
                    else ⟨ps.pk, ps.ctx, ps.note0, ps.note1.bal, ps.note1.ref, ps.st, 0⟩⟩))
        (fun resp =>
          let noteUpdated : SimNote (List Bool) :=
            ⟨nfPrime, noteSel.bal + noteSel.ref - choice.debit, resp.refund⟩
          preLoopSim
            ⟨Com.openingCommitment n, nfGen n, tag n, S.toScheme n, bound n, sys.prover n, ck,
              dummyNf⟩
            (adv.toTyped (preRounds n) (challengeSpends n) n) pk ctx b cutoff rem'
            (Nat.le_of_succ_le hrem) (if choice.client then note0 else noteUpdated)
            (if choice.client then noteUpdated else note1) resp.st)
        ?_ ?_
      · intro rawResp _ _
        let resp := spendRespDecoder.decode rawResp
        have hsub : preRounds n - (rem' + 1) + 1 = preRounds n - rem' := by omega
        let noteUpdated : SimNote (List Bool) :=
          ⟨nfPrime, noteSel.bal + noteSel.ref - choice.debit, resp.refund⟩
        rw [simPreLoopStepWord_eq Com tag S bound sys nfGen adv n ck dummyNf b cutoff
          (rem' + 1) rem' _ ⟨pk, ctx, if choice.client then note0 else noteUpdated,
            if choice.client then noteUpdated else note1, resp.st, preRounds n - rem'⟩]
        simpa only [runSimPreLoopWord, ProbComp.eval_bind, hsub] using
          ih (by omega) (if choice.client then note0 else noteUpdated)
            (if choice.client then noteUpdated else note1) resp.st
      · rw [OracleComp.iterate_eq_pure rem'
          (simPreLoopStepWord Com tag S bound sys nfGen adv _) none rfl]
        simp [ProbComp.eval_pure]
    · dsimp only [choice, noteSel] at hadm ⊢
      simp only [hadm, Bool.not_false, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
      rw [OracleComp.iterate_eq_pure rem'
        (simPreLoopStepWord Com tag S bound sys nfGen adv _) none rfl]
      simp only [ProbComp.eval_pure, PMF.pure_bind]

/-- Resume branch `.issue0` for `resumeAfterComWord`. -/
noncomputable def resumeIssue0Word
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (preRounds challengeSpends : ℕ → ℕ)
    (adv : WordUnlinkAdversary) (n : ℕ) (st : WordUnlinkHidingState) (cStar : List Bool)
    (v : WordContIssue0) : ProbComp Bool := do
  let pi0 ← sys.simulate n st.ck (encProofStatement (.issue ⟨v.ctx, cStar, v.t0⟩))
  let nf1 ← nfGen n
  let r1 ← Com.openSample n
  let c1 := Com.eval n st.ck (encCommitMsg ⟨nf1, v.ctx, v.t1⟩) r1
  let pi1 ← sys.simulate n st.ck (encProofStatement (.issue ⟨v.ctx, c1, v.t1⟩))
  let rawIss ← adv.issue n v.st cStar pi0 c1 pi1
  let issResp := issueRespDecoder.decode rawIss
  if !(S.verify v.pk (tag n cStar 0) issResp.s0 && S.verify v.pk (tag n c1 0) issResp.s1) then
    return false
  else
    runSimPreLoopWord Com tag S bound sys nfGen preRounds challengeSpends adv
      ⟨n, st.ck, st.dummyNf, v.b, st.hop + 1, preRounds n,
        ⟨v.pk, v.ctx, ⟨v.nf0, v.t0, 0⟩, ⟨nf1, v.t1, 0⟩, issResp.st, 0⟩⟩

/-- Resume branch `.issue1` for `resumeAfterComWord`. -/
noncomputable def resumeIssue1Word
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (preRounds challengeSpends : ℕ → ℕ)
    (adv : WordUnlinkAdversary) (n : ℕ) (st : WordUnlinkHidingState) (cStar : List Bool)
    (v : WordContIssue1) : ProbComp Bool := do
  let pi1 ← sys.simulate n st.ck (encProofStatement (.issue ⟨v.ctx, cStar, v.t1⟩))
  let rawIss ← adv.issue n v.st v.c0 v.pi0 cStar pi1
  let issResp := issueRespDecoder.decode rawIss
  if !(S.verify v.pk (tag n v.c0 0) issResp.s0 && S.verify v.pk (tag n cStar 0) issResp.s1) then
    return false
  else
    runSimPreLoopWord Com tag S bound sys nfGen preRounds challengeSpends adv
      ⟨n, st.ck, st.dummyNf, v.b, st.hop + 1, preRounds n,
        ⟨v.pk, v.ctx, ⟨v.nf0, v.t0, 0⟩, ⟨v.nf1, v.t1, 0⟩, issResp.st, 0⟩⟩

/-- Resume branch `.pre` for `resumeAfterComWord`. -/
noncomputable def resumePreWord
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (preRounds challengeSpends : ℕ → ℕ)
    (adv : WordUnlinkAdversary) (n : ℕ) (st : WordUnlinkHidingState) (cStar : List Bool)
    (v : WordContPre) : ProbComp Bool :=
  if !(v.i < preRounds n) then
    return false
  else
    let noteSel := if v.cClient then v.note1 else v.note0
    do
      let pi ←
        sys.simulate n st.ck (encProofStatement (.spend ⟨v.pk, v.ctx, noteSel.nf, v.d, cStar⟩))
      let rawResp ← adv.finalizePre n v.i v.st noteSel.nf v.d cStar pi
      let resp := spendRespDecoder.decode rawResp
      if !(resp.refund < bound n && S.verify v.pk (tag n cStar resp.refund) resp.sig) then
        return false
      else
        let noteUpdated : SimNote (List Bool) := ⟨v.nfPrime, v.tPrime, resp.refund⟩
        let note0' := if v.cClient then v.note0 else noteUpdated
        let note1' := if v.cClient then noteUpdated else v.note1
        runSimPreLoopWord Com tag S bound sys nfGen preRounds challengeSpends adv
          ⟨n, st.ck, st.dummyNf, v.b, st.hop + 1, preRounds n - (v.i + 1),
            ⟨v.pk, v.ctx, note0', note1', resp.st, v.i + 1⟩⟩

/-- Resume branch `.chal` for `resumeAfterComWord`. -/
noncomputable def resumeChalWord
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (preRounds challengeSpends : ℕ → ℕ)
    (adv : WordUnlinkAdversary) (n : ℕ) (st : WordUnlinkHidingState) (cStar : List Bool)
    (v : WordContChal) : ProbComp Bool :=
  if !(v.j < challengeSpends n) then
    return false
  else
    do
      let pi ←
        sys.simulate n st.ck (encProofStatement (.spend ⟨v.pk, v.ctx, v.noteAct.nf, v.d, cStar⟩))
      let rawResp ← adv.finalizeChallenge n v.j v.st v.noteAct.nf v.d cStar pi
      let resp := spendRespDecoder.decode rawResp
      if !(resp.refund < bound n && S.verify v.pk (tag n cStar resp.refund) resp.sig) then
        return false
      else
        runSimChalLoopWord preRounds Com tag S bound sys nfGen adv
          ⟨n, st.ck, st.dummyNf, st.hop + 1, challengeSpends n - (v.j + 1),
            ⟨v.pk, v.ctx, ⟨v.nfPrime, v.tPrime, resp.refund⟩, v.balOther + v.refOther - v.d,
              resp.refund, resp.st, v.j + 1⟩⟩

/-- Word-level resumption of the simulator hybrid after receiving challenge commitment `cStar`,
matching `Unlinkability.resumeAfterCom`. -/
noncomputable def resumeAfterComWord
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (preRounds challengeSpends : ℕ → ℕ)
    (adv : WordUnlinkAdversary) (n : ℕ) (st : WordUnlinkHidingState) (cStar : List Bool) :
    ProbComp Bool :=
  match st.cont with
  | .issue0 v =>
    resumeIssue0Word Com tag S bound sys nfGen preRounds challengeSpends adv n st cStar v
  | .issue1 v =>
    resumeIssue1Word Com tag S bound sys nfGen preRounds challengeSpends adv n st cStar v
  | .pre v =>
    resumePreWord Com tag S bound sys nfGen preRounds challengeSpends adv n st cStar v
  | .chal v =>
    resumeChalWord Com tag S bound sys nfGen preRounds challengeSpends adv n st cStar v
  | .done res => pure res

/-- Context passed into the post-sampling tail of `resumeIssue0Word`. -/
structure WordResumeIssue0Ctx where
  /-- Security parameter `n` (unary). -/
  n : ℕ
  /-- Saved hiding-reduction state. -/
  hs : WordUnlinkHidingState
  /-- Challenge commitment word `cStar`. -/
  cStar : List Bool
  /-- Challenge bit `b`. -/
  b : Bool
  /-- Issuer public key `pk`. -/
  pk : List Bool
  /-- Context `ctx`. -/
  ctx : List Bool
  /-- Client `0` initial balance `t0`. -/
  t0 : ℕ
  /-- Client `1` initial balance `t1`. -/
  t1 : ℕ
  /-- Adversary state word `advSt`. -/
  advSt : List Bool
  /-- Client `0` nullifier `nf0`. -/
  nf0 : List Bool
  /-- Issuance proof `pi0`. -/
  pi0 : List Bool
  /-- Client `1` nullifier `nf1`. -/
  nf1 : List Bool
  /-- Client `1` opening randomness `r1`. -/
  r1 : List Bool

/-- Word encoding of `WordResumeIssue0Ctx`. -/
enc_structure encWordResumeIssue0Ctx : WordResumeIssue0Ctx where
  n : encUnary, hs : encWordUnlinkHidingState, cStar : encBits, b : encBool, pk : encBits,
  ctx : encBits, t0 : encNat, t1 : encNat, advSt : encBits, nf0 : encBits, pi0 : encBits,
  nf1 : encBits, r1 : encBits

attribute [fun_prop] encWordResumeIssue0Ctx_n_polyTime encWordResumeIssue0Ctx_hs_polyTime
  encWordResumeIssue0Ctx_cStar_polyTime encWordResumeIssue0Ctx_b_polyTime
  encWordResumeIssue0Ctx_pk_polyTime encWordResumeIssue0Ctx_ctx_polyTime
  encWordResumeIssue0Ctx_t0_polyTime encWordResumeIssue0Ctx_t1_polyTime
  encWordResumeIssue0Ctx_advSt_polyTime encWordResumeIssue0Ctx_nf0_polyTime
  encWordResumeIssue0Ctx_pi0_polyTime encWordResumeIssue0Ctx_nf1_polyTime
  encWordResumeIssue0Ctx_r1_polyTime encWordResumeIssue0Ctx_mk_polyTime

/-- Tail of `resumeIssue0Word` after generating `(pi0, nf1, r1)`. -/
noncomputable def resumeIssue0AfterOpen
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (preRounds challengeSpends : ℕ → ℕ)
    (adv : WordUnlinkAdversary) (c : WordResumeIssue0Ctx) : ProbComp Bool := do
  let c1 := Com.eval c.n c.hs.ck (encCommitMsg ⟨c.nf1, c.ctx, c.t1⟩) c.r1
  let pi1 ← sys.simulate c.n c.hs.ck (encProofStatement (.issue ⟨c.ctx, c1, c.t1⟩))
  let rawIss ← adv.issue c.n c.advSt c.cStar c.pi0 c1 pi1
  let issResp := issueRespDecoder.decode rawIss
  if !(S.verify c.pk (tag c.n c.cStar 0) issResp.s0 &&
      S.verify c.pk (tag c.n c1 0) issResp.s1) then
    return false
  else
    runSimPreLoopWord Com tag S bound sys nfGen preRounds challengeSpends adv
      ⟨c.n, c.hs.ck, c.hs.dummyNf, c.b, c.hs.hop + 1, preRounds c.n,
        ⟨c.pk, c.ctx, ⟨c.nf0, c.t0, 0⟩, ⟨c.nf1, c.t1, 0⟩, issResp.st, 0⟩⟩

private theorem isPPTOn_resumeIssueAfter {γ : Type} {eg : γ ↪ List Bool}
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      encSecParamKeyBound encBits)
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (sys : WordProverSystem) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (preRounds challengeSpends : ℕ → ℕ)
    (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
    (hchallengeSpends : ComputableInPolyTime challengeSpends encUnary encUnary)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT)
    {n : γ → ℕ} {ck dnf pk ctx c0 c1 nf0 nf1 : γ → List Bool}
    {b : γ → Bool} {t0 t1 hop : γ → ℕ}
    (hn : ComputableInPolyTime n eg encUnary)
    (hck : ComputableInPolyTime ck eg encBits)
    (hdnf : ComputableInPolyTime dnf eg encBits)
    (hb : ComputableInPolyTime b eg encBool)
    (hhop : ComputableInPolyTime hop eg encUnary)
    (hpk : ComputableInPolyTime pk eg encBits)
    (hctx : ComputableInPolyTime ctx eg encBits)
    (hc0 : ComputableInPolyTime c0 eg encBits)
    (hc1 : ComputableInPolyTime c1 eg encBits)
    (hnf0 : ComputableInPolyTime nf0 eg encBits)
    (ht0 : ComputableInPolyTime t0 eg encNat)
    (hnf1 : ComputableInPolyTime nf1 eg encBits)
    (ht1 : ComputableInPolyTime t1 eg encNat) :
    IsPPTOn (encPair eg encBits) encBool fun q =>
      let issResp := issueRespDecoder.decode q.2
      if !(S.verify (pk q.1) (tag (n q.1) (c0 q.1) 0) issResp.s0 &&
          S.verify (pk q.1) (tag (n q.1) (c1 q.1) 0) issResp.s1) then
        return false
      else
        runSimPreLoopWord Com tag S bound sys nfGen preRounds challengeSpends adv
          ⟨n q.1, ck q.1, dnf q.1, b q.1, hop q.1 + 1, preRounds (n q.1),
            ⟨pk q.1, ctx q.1, ⟨nf0 q.1, t0 q.1, 0⟩, ⟨nf1 q.1, t1 q.1, 0⟩, issResp.st, 0⟩⟩ := by
  let E := encPair eg encBits
  have hfst : ComputableInPolyTime (fun q : γ × List Bool => q.1) E eg :=
    ComputableInPolyTime.fst _ _
  have hresp : ComputableInPolyTime (fun q : γ × List Bool => issueRespDecoder.decode q.2)
      E encIssueResp :=
    issueRespDecoder.computableInPolyTime.comp (ComputableInPolyTime.snd _ _)
  have htg0 : ComputableInPolyTime (fun q : γ × List Bool => tag (n q.1) (c0 q.1) 0) E encBits :=
    htag.comp ((hn.comp hfst).prod ((hc0.comp hfst).prod (.const 0)))
  have htg1 : ComputableInPolyTime (fun q : γ × List Bool => tag (n q.1) (c1 q.1) 0) E encBits :=
    htag.comp ((hn.comp hfst).prod ((hc1.comp hfst).prod (.const 0)))
  have hv0 :=
    S.computableInPolyTime_verify_comp (hpk.comp hfst) htg0 (encIssueResp_s0_polyTime hresp)
  have hv1 :=
    S.computableInPolyTime_verify_comp (hpk.comp hfst) htg1 (encIssueResp_s1_polyTime hresp)
  have hcond :=
    ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.bool_and.comp (hv0.prod hv1))
  have hargs : ComputableInPolyTime (fun q : γ × List Bool =>
      (⟨n q.1, ck q.1, dnf q.1, b q.1, hop q.1 + 1, preRounds (n q.1),
        ⟨pk q.1, ctx q.1, ⟨nf0 q.1, t0 q.1, 0⟩, ⟨nf1 q.1, t1 q.1, 0⟩,
          (issueRespDecoder.decode q.2).st, 0⟩⟩ : WordSimPreArgs)) E encWordSimPreArgs :=
    encWordSimPreArgs_mk_polyTime (hn.comp hfst) (hck.comp hfst) (hdnf.comp hfst) (hb.comp hfst)
      (ComputableInPolyTime.unary_add' (hhop.comp hfst) (.const 1))
      (hpreRounds.comp (hn.comp hfst))
      (encWordSimPreState_mk_polyTime (hpk.comp hfst) (hctx.comp hfst)
        (encSimNote_mk_polyTime (hnf0.comp hfst) (ht0.comp hfst) (.const 0))
        (encSimNote_mk_polyTime (hnf1.comp hfst) (ht1.comp hfst) (.const 0))
        (encIssueResp_st_polyTime hresp) (.const 0))
  have hpreRun := isPPTOn_runSimPreLoopWord Com tag htag S bound hbound sys nfGen hnfGen
    preRounds challengeSpends hpreRounds hchallengeSpends adv hadv
  exact IsPPTOn.cond hcond (ComputableInPolyTime.const false).isPPTOn (hpreRun.preprocess hargs)

private theorem isPPTOn_resumeIssue0AfterOpen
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
    IsPPTOn encWordResumeIssue0Ctx encBool
      (resumeIssue0AfterOpen Com tag S bound sys nfGen preRounds challengeSpends adv) := by
  have hc1 : ComputableInPolyTime
      (fun c : WordResumeIssue0Ctx =>
        Com.eval c.n c.hs.ck (encCommitMsg ⟨c.nf1, c.ctx, c.t1⟩) c.r1)
      encWordResumeIssue0Ctx encBits :=
    Com.eval_polyTime.comp ((by fun_prop :
      ComputableInPolyTime (fun c : WordResumeIssue0Ctx => c.n) _ encUnary).prod
      ((by fun_prop :
        ComputableInPolyTime (fun c : WordResumeIssue0Ctx => c.hs.ck) _ encBits).prod
        ((encCommitMsg_mk_polyTime (by fun_prop) (by fun_prop) (by fun_prop)).encoding_comp.prod
          (by fun_prop))))
  have hpi1 : IsPPTOn encWordResumeIssue0Ctx encBits fun c =>
      let c1 := Com.eval c.n c.hs.ck (encCommitMsg ⟨c.nf1, c.ctx, c.t1⟩) c.r1
      sys.simulate c.n c.hs.ck (encProofStatement (.issue ⟨c.ctx, c1, c.t1⟩)) :=
    isPPTOn_simulateIssue sys (by fun_prop) (by fun_prop) (by fun_prop) hc1 (by fun_prop)
  have hiss : IsPPTOn (encPair encWordResumeIssue0Ctx encBits) encBits fun p =>
      let c := p.1
      let c1 := Com.eval c.n c.hs.ck (encCommitMsg ⟨c.nf1, c.ctx, c.t1⟩) c.r1
      adv.issue c.n c.advSt c.cStar c.pi0 c1 p.2 := by
    let E := encPair encWordResumeIssue0Ctx encBits
    have hc1' : ComputableInPolyTime (fun p : WordResumeIssue0Ctx × List Bool =>
        Com.eval p.1.n p.1.hs.ck (encCommitMsg ⟨p.1.nf1, p.1.ctx, p.1.t1⟩) p.1.r1)
        E encBits :=
      hc1.comp (ComputableInPolyTime.fst _ _)
    exact hadv.issue.preprocess ((by fun_prop :
      ComputableInPolyTime (fun p : WordResumeIssue0Ctx × List Bool => p.1.n) E encUnary).prod
      ((by fun_prop : ComputableInPolyTime (fun p => p.1.advSt) E encBits).prod
        ((by fun_prop : ComputableInPolyTime (fun p => p.1.cStar) E encBits).prod
          ((by fun_prop : ComputableInPolyTime (fun p => p.1.pi0) E encBits).prod
            (hc1'.prod (by fun_prop))))))
  have hbranch : IsPPTOn (encPair (encPair encWordResumeIssue0Ctx encBits) encBits) encBool fun q =>
      let c := q.1.1
      let c1 := Com.eval c.n c.hs.ck (encCommitMsg ⟨c.nf1, c.ctx, c.t1⟩) c.r1
      let issResp := issueRespDecoder.decode q.2
      if !(S.verify c.pk (tag c.n c.cStar 0) issResp.s0 &&
          S.verify c.pk (tag c.n c1 0) issResp.s1) then
        return false
      else
        runSimPreLoopWord Com tag S bound sys nfGen preRounds challengeSpends adv
          ⟨c.n, c.hs.ck, c.hs.dummyNf, c.b, c.hs.hop + 1, preRounds c.n,
            ⟨c.pk, c.ctx, ⟨c.nf0, c.t0, 0⟩, ⟨c.nf1, c.t1, 0⟩, issResp.st, 0⟩⟩ :=
    isPPTOn_resumeIssueAfter (γ := WordResumeIssue0Ctx × List Bool)
      (eg := encPair encWordResumeIssue0Ctx encBits)
      Com tag htag S bound hbound sys nfGen hnfGen
      preRounds challengeSpends hpreRounds hchallengeSpends adv hadv
      (n := fun p => p.1.n) (ck := fun p => p.1.hs.ck) (dnf := fun p => p.1.hs.dummyNf)
      (b := fun p => p.1.b) (hop := fun p => p.1.hs.hop) (pk := fun p => p.1.pk)
      (ctx := fun p => p.1.ctx) (c0 := fun p => p.1.cStar)
      (c1 := fun p => Com.eval p.1.n p.1.hs.ck (encCommitMsg ⟨p.1.nf1, p.1.ctx, p.1.t1⟩) p.1.r1)
      (nf0 := fun p => p.1.nf0) (t0 := fun p => p.1.t0) (nf1 := fun p => p.1.nf1)
      (t1 := fun p => p.1.t1) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (hc1.comp (ComputableInPolyTime.fst _ _)) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop)
  exact (IsPPTOn.bind_pair hpi1 (IsPPTOn.bind_pair hiss hbranch)).congr fun c => by
    simp [resumeIssue0AfterOpen]

private theorem isPPTOn_resumeIssue0Word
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
    IsPPTOn
      (encPair (encPair encUnary (encPair encWordUnlinkHidingState encBits)) encWordContIssue0)
      encBool (fun q => resumeIssue0Word Com tag S bound sys nfGen preRounds challengeSpends
        adv q.1.1 q.1.2.1 q.1.2.2 q.2) := by
  let E0 := encPair (encPair encUnary (encPair encWordUnlinkHidingState encBits)) encWordContIssue0
  let E1 := encPair E0 encBits
  let E2 := encPair E1 encBits
  let E3 := encPair E2 encBits
  have hpi0 : IsPPTOn E0 encBits fun q =>
      sys.simulate q.1.1 q.1.2.1.ck (encProofStatement (.issue ⟨q.2.ctx, q.1.2.2, q.2.t0⟩)) :=
    isPPTOn_simulateIssue sys (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hnf1 : IsPPTOn E1 encBits fun q => nfGen q.1.1.1 :=
    hnfGen.preprocess (by fun_prop)
  have hr1 : IsPPTOn E2 encBits fun q => Com.openSample q.1.1.1.1 :=
    Com.openSample_ppt.preprocess (by fun_prop)
  have hafter := (isPPTOn_resumeIssue0AfterOpen Com tag htag S bound hbound sys nfGen hnfGen
    preRounds challengeSpends hpreRounds hchallengeSpends adv hadv).preprocess
    (show ComputableInPolyTime
      (fun q : ((((ℕ × WordUnlinkHidingState × List Bool) × WordContIssue0) × List Bool) ×
          List Bool) × List Bool =>
        let v := q.1.1.1.2
        (⟨q.1.1.1.1.1, q.1.1.1.1.2.1, q.1.1.1.1.2.2, v.b, v.pk, v.ctx, v.t0, v.t1, v.st, v.nf0,
          q.1.1.2, q.1.2, q.2⟩ : WordResumeIssue0Ctx))
      E3 encWordResumeIssue0Ctx by
      exact encWordResumeIssue0Ctx_mk_polyTime (by fun_prop) (by fun_prop) (by fun_prop)
        (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
        (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
  have h1 := IsPPTOn.bind_pair hr1 hafter
  have h2 := IsPPTOn.bind_pair hnf1 h1
  exact (IsPPTOn.bind_pair hpi0 h2).congr fun q => by
    rcases q with ⟨⟨n, st, cStar⟩, v⟩
    simp [resumeIssue0Word, resumeIssue0AfterOpen]

private theorem isPPTOn_resumeIssue1Word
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
    IsPPTOn
      (encPair (encPair encUnary (encPair encWordUnlinkHidingState encBits)) encWordContIssue1)
      encBool (fun q => resumeIssue1Word Com tag S bound sys nfGen preRounds challengeSpends
        adv q.1.1 q.1.2.1 q.1.2.2 q.2) := by
  let E0 := encPair (encPair encUnary (encPair encWordUnlinkHidingState encBits)) encWordContIssue1
  let E1 := encPair E0 encBits
  let E2 := encPair E1 encBits
  have hpi1 : IsPPTOn E0 encBits fun q =>
      sys.simulate q.1.1 q.1.2.1.ck (encProofStatement (.issue ⟨q.2.ctx, q.1.2.2, q.2.t1⟩)) :=
    isPPTOn_simulateIssue sys (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hiss : IsPPTOn E1 encBits fun p =>
      adv.issue p.1.1.1 p.1.2.st p.1.2.c0 p.1.2.pi0 p.1.1.2.2 p.2 :=
    hadv.issue.preprocess ((by fun_prop :
      ComputableInPolyTime (fun p => p.1.1.1) E1 encUnary).prod
      ((by fun_prop : ComputableInPolyTime (fun p => p.1.2.st) E1 encBits).prod
        ((by fun_prop : ComputableInPolyTime (fun p => p.1.2.c0) E1 encBits).prod
          ((by fun_prop : ComputableInPolyTime (fun p => p.1.2.pi0) E1 encBits).prod
            ((by fun_prop : ComputableInPolyTime (fun p => p.1.1.2.2) E1 encBits).prod
              (by fun_prop))))))
  have hbranch : IsPPTOn E2 encBool fun q =>
      let n := q.1.1.1.1
      let st := q.1.1.1.2.1
      let cStar := q.1.1.1.2.2
      let v := q.1.1.2
      let issResp := issueRespDecoder.decode q.2
      if !(S.verify v.pk (tag n v.c0 0) issResp.s0 &&
          S.verify v.pk (tag n cStar 0) issResp.s1) then
        return false
      else
        runSimPreLoopWord Com tag S bound sys nfGen preRounds challengeSpends adv
          ⟨n, st.ck, st.dummyNf, v.b, st.hop + 1, preRounds n,
            ⟨v.pk, v.ctx, ⟨v.nf0, v.t0, 0⟩, ⟨v.nf1, v.t1, 0⟩, issResp.st, 0⟩⟩ :=
    isPPTOn_resumeIssueAfter Com tag htag S bound hbound sys nfGen hnfGen
      preRounds challengeSpends hpreRounds hchallengeSpends adv hadv (eg := E1)
      (n := fun p => p.1.1.1) (ck := fun p => p.1.1.2.1.ck)
      (dnf := fun p => p.1.1.2.1.dummyNf) (b := fun p => p.1.2.b) (hop := fun p => p.1.1.2.1.hop)
      (pk := fun p => p.1.2.pk) (ctx := fun p => p.1.2.ctx)
      (c0 := fun p => p.1.2.c0) (c1 := fun p => p.1.1.2.2)
      (nf0 := fun p => p.1.2.nf0) (t0 := fun p => p.1.2.t0)
      (nf1 := fun p => p.1.2.nf1) (t1 := fun p => p.1.2.t1)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  exact (IsPPTOn.bind_pair hpi1 (IsPPTOn.bind_pair hiss hbranch)).congr fun q => by
    rcases q with ⟨⟨n, st, cStar⟩, v⟩
    simp [resumeIssue1Word]

private theorem isPPTOn_resumePreWord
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
    IsPPTOn
      (encPair (encPair encUnary (encPair encWordUnlinkHidingState encBits)) encWordContPre)
      encBool (fun q => resumePreWord Com tag S bound sys nfGen preRounds challengeSpends
        adv q.1.1 q.1.2.1 q.1.2.2 q.2) := by
  let E0 := encPair (encPair encUnary (encPair encWordUnlinkHidingState encBits)) encWordContPre
  let E1 := encPair E0 encBits
  let E2 := encPair E1 encBits
  have hltPre : ComputableInPolyTime
      (fun q : (ℕ × WordUnlinkHidingState × List Bool) × WordContPre =>
        !(q.2.i < preRounds q.1.1)) E0 encBool :=
    ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.unary_lt'
      (by fun_prop :
        ComputableInPolyTime
          (fun q : (ℕ × WordUnlinkHidingState × List Bool) × WordContPre => q.2.i) E0 encUnary)
      (hpreRounds.comp (by fun_prop)))
  have hpi : IsPPTOn E0 encBits fun q =>
      let noteSel := if q.2.cClient then q.2.note1 else q.2.note0
      sys.simulate q.1.1 q.1.2.1.ck
        (encProofStatement (.spend ⟨q.2.pk, q.2.ctx, noteSel.nf, q.2.d, q.1.2.2⟩)) := by
    have hnoteSel : ComputableInPolyTime
        (fun q : (ℕ × WordUnlinkHidingState × List Bool) × WordContPre =>
          if q.2.cClient then q.2.note1 else q.2.note0) E0 encSimNote :=
      ComputableInPolyTime.ite (by fun_prop) (by fun_prop) (by fun_prop)
    have hstmt : ComputableInPolyTime
        (fun q : (ℕ × WordUnlinkHidingState × List Bool) × WordContPre =>
          let noteSel := if q.2.cClient then q.2.note1 else q.2.note0
          encProofStatement (.spend ⟨q.2.pk, q.2.ctx, noteSel.nf, q.2.d, q.1.2.2⟩))
        E0 encBits := by
      exact (encProofStatement_spend_polyTime (encSpendStmt_mk_polyTime
        (by fun_prop) (by fun_prop) (encSimNote_nf_polyTime hnoteSel)
        (by fun_prop) (by fun_prop))).encoding_comp
    exact sys.simulate_ppt.preprocess
      ((by fun_prop : ComputableInPolyTime (fun q => q.1.1) E0 encUnary).prod
        ((by fun_prop : ComputableInPolyTime (fun q => q.1.2.1.ck) E0 encBits).prod hstmt))
  have hfin : IsPPTOn E1 encBits fun p =>
      let q := p.1
      let v := q.2
      let noteSel := if v.cClient then v.note1 else v.note0
      adv.finalizePre q.1.1 v.i v.st noteSel.nf v.d q.1.2.2 p.2 := by
    have hnoteSel : ComputableInPolyTime
        (fun p : ((ℕ × WordUnlinkHidingState × List Bool) × WordContPre) × List Bool =>
          if p.1.2.cClient then p.1.2.note1 else p.1.2.note0) E1 encSimNote := by
      fun_prop
    exact hadv.finalizePre.preprocess ((by fun_prop :
      ComputableInPolyTime (fun p => p.1.1.1) E1 encUnary).prod
      ((by fun_prop : ComputableInPolyTime (fun p => p.1.2.i) E1 encUnary).prod
        ((by fun_prop : ComputableInPolyTime (fun p => p.1.2.st) E1 encBits).prod
          ((encSimNote_nf_polyTime hnoteSel).prod
            ((by fun_prop : ComputableInPolyTime (fun p => p.1.2.d) E1 encNat).prod
              ((by fun_prop : ComputableInPolyTime (fun p => p.1.1.2.2) E1 encBits).prod
                (by fun_prop)))))))
  have hpreRun := isPPTOn_runSimPreLoopWord Com tag htag S bound hbound sys nfGen hnfGen
    preRounds challengeSpends hpreRounds hchallengeSpends adv hadv
  have hbranch : IsPPTOn E2 encBool fun q =>
      let n := q.1.1.1.1
      let st := q.1.1.1.2.1
      let cStar := q.1.1.1.2.2
      let v := q.1.1.2
      let resp := spendRespDecoder.decode q.2
      if !(resp.refund < bound n && S.verify v.pk (tag n cStar resp.refund) resp.sig) then
        return false
      else
        let noteUpdated : SimNote (List Bool) := ⟨v.nfPrime, v.tPrime, resp.refund⟩
        let note0' := if v.cClient then v.note0 else noteUpdated
        let note1' := if v.cClient then noteUpdated else v.note1
        runSimPreLoopWord Com tag S bound sys nfGen preRounds challengeSpends adv
          ⟨n, st.ck, st.dummyNf, v.b, st.hop + 1, preRounds n - (v.i + 1),
            ⟨v.pk, v.ctx, note0', note1', resp.st, v.i + 1⟩⟩ := by
    have hcond := computableInPolyTime_spendRespReject htag S hbound
      (by fun_prop :
        ComputableInPolyTime
          (fun q : (((ℕ × WordUnlinkHidingState × List Bool) × WordContPre) × List Bool) ×
              List Bool => q.1.1.1.1) E2 encUnary)
      (by fun_prop :
        ComputableInPolyTime
          (fun q : (((ℕ × WordUnlinkHidingState × List Bool) × WordContPre) × List Bool) ×
              List Bool => q.1.1.2.pk) E2 encBits)
      (by fun_prop :
        ComputableInPolyTime
          (fun q : (((ℕ × WordUnlinkHidingState × List Bool) × WordContPre) × List Bool) ×
              List Bool => q.1.1.1.2.2) E2 encBits)
      (ComputableInPolyTime.snd _ _)
    have hresp : ComputableInPolyTime
        (fun q : (((ℕ × WordUnlinkHidingState × List Bool) × WordContPre) × List Bool) ×
            List Bool => spendRespDecoder.decode q.2) E2 encSpendResp :=
      spendRespDecoder.computableInPolyTime.comp (ComputableInPolyTime.snd _ _)
    have href : ComputableInPolyTime (fun q => (spendRespDecoder.decode q.2).refund) E2 encNat :=
      encSpendResp_refund_polyTime hresp
    have hnoteUpd : ComputableInPolyTime
        (fun q : (((ℕ × WordUnlinkHidingState × List Bool) × WordContPre) × List Bool) ×
            List Bool =>
          (⟨q.1.1.2.nfPrime, q.1.1.2.tPrime, (spendRespDecoder.decode q.2).refund⟩ :
            SimNote (List Bool))) E2 encSimNote :=
      encSimNote_mk_polyTime (by fun_prop) (by fun_prop) href
    have hn0 : ComputableInPolyTime
        (fun q => if q.1.1.2.cClient then q.1.1.2.note0 else
          ⟨q.1.1.2.nfPrime, q.1.1.2.tPrime, (spendRespDecoder.decode q.2).refund⟩)
        E2 encSimNote :=
      ComputableInPolyTime.ite (by fun_prop) (by fun_prop) hnoteUpd
    have hn1 : ComputableInPolyTime
        (fun q => if q.1.1.2.cClient then
          ⟨q.1.1.2.nfPrime, q.1.1.2.tPrime, (spendRespDecoder.decode q.2).refund⟩ else
          q.1.1.2.note1) E2 encSimNote :=
      ComputableInPolyTime.ite (by fun_prop) hnoteUpd (by fun_prop)
    have hi : ComputableInPolyTime
        (fun q : (((ℕ × WordUnlinkHidingState × List Bool) × WordContPre) × List Bool) ×
            List Bool => q.1.1.2.i) E2 encUnary := by fun_prop
    have hiSucc : ComputableInPolyTime
        (fun q : (((ℕ × WordUnlinkHidingState × List Bool) × WordContPre) × List Bool) ×
            List Bool => q.1.1.2.i + 1) E2 encUnary :=
      ComputableInPolyTime.unary_add' hi (ComputableInPolyTime.const 1)
    have hrem : ComputableInPolyTime
        (fun q => preRounds q.1.1.1.1 - (q.1.1.2.i + 1)) E2 encUnary :=
      ComputableInPolyTime.unary_sub' (hpreRounds.comp (by fun_prop)) hiSucc
    have hargs : ComputableInPolyTime
        (fun q : (((ℕ × WordUnlinkHidingState × List Bool) × WordContPre) × List Bool) ×
            List Bool =>
          let n := q.1.1.1.1
          let st := q.1.1.1.2.1
          let v := q.1.1.2
          let resp := spendRespDecoder.decode q.2
          let noteUpdated : SimNote (List Bool) := ⟨v.nfPrime, v.tPrime, resp.refund⟩
          (⟨n, st.ck, st.dummyNf, v.b, st.hop + 1, preRounds n - (v.i + 1),
            ⟨v.pk, v.ctx, if v.cClient then v.note0 else noteUpdated,
              if v.cClient then noteUpdated else v.note1, resp.st, v.i + 1⟩⟩ : WordSimPreArgs))
        E2 encWordSimPreArgs :=
      encWordSimPreArgs_mk_polyTime (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
        (by fun_prop) hrem (encWordSimPreState_mk_polyTime (by fun_prop) (by fun_prop) hn0 hn1
          (encSpendResp_st_polyTime hresp) hiSucc)
    exact IsPPTOn.cond hcond (ComputableInPolyTime.const false).isPPTOn (hpreRun.preprocess hargs)
  have hbody := IsPPTOn.bind_pair hpi (IsPPTOn.bind_pair hfin hbranch)
  exact (IsPPTOn.cond hltPre (ComputableInPolyTime.const false).isPPTOn hbody).congr fun q => by
    rcases q with ⟨⟨n, st, cStar⟩, v⟩
    simp [resumePreWord]

private theorem isPPTOn_resumeChalWord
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
    IsPPTOn
      (encPair (encPair encUnary (encPair encWordUnlinkHidingState encBits)) encWordContChal)
      encBool (fun q => resumeChalWord Com tag S bound sys nfGen preRounds challengeSpends
        adv q.1.1 q.1.2.1 q.1.2.2 q.2) := by
  let E0 := encPair (encPair encUnary (encPair encWordUnlinkHidingState encBits)) encWordContChal
  let E1 := encPair E0 encBits
  let E2 := encPair E1 encBits
  have hltChal : ComputableInPolyTime
      (fun q : (ℕ × WordUnlinkHidingState × List Bool) × WordContChal =>
        !(q.2.j < challengeSpends q.1.1)) E0 encBool :=
    ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.unary_lt'
      (by fun_prop :
        ComputableInPolyTime
          (fun q : (ℕ × WordUnlinkHidingState × List Bool) × WordContChal => q.2.j) E0 encUnary)
      (hchallengeSpends.comp (by fun_prop)))
  have hpi : IsPPTOn E0 encBits fun q =>
      sys.simulate q.1.1 q.1.2.1.ck
        (encProofStatement (.spend ⟨q.2.pk, q.2.ctx, q.2.noteAct.nf, q.2.d, q.1.2.2⟩)) := by
    have hstmt : ComputableInPolyTime
        (fun q : (ℕ × WordUnlinkHidingState × List Bool) × WordContChal =>
          encProofStatement (.spend ⟨q.2.pk, q.2.ctx, q.2.noteAct.nf, q.2.d, q.1.2.2⟩))
        E0 encBits :=
      (encProofStatement_spend_polyTime (encSpendStmt_mk_polyTime
        (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))).encoding_comp
    exact sys.simulate_ppt.preprocess
      ((by fun_prop : ComputableInPolyTime (fun q => q.1.1) E0 encUnary).prod
        ((by fun_prop : ComputableInPolyTime (fun q => q.1.2.1.ck) E0 encBits).prod hstmt))
  have hfin : IsPPTOn E1 encBits fun p =>
      let q := p.1
      adv.finalizeChallenge q.1.1 q.2.j q.2.st q.2.noteAct.nf q.2.d q.1.2.2 p.2 :=
    hadv.finalizeChallenge.preprocess ((by fun_prop :
      ComputableInPolyTime (fun p => p.1.1.1) E1 encUnary).prod
      ((by fun_prop : ComputableInPolyTime (fun p => p.1.2.j) E1 encUnary).prod
        ((by fun_prop : ComputableInPolyTime (fun p => p.1.2.st) E1 encBits).prod
          ((by fun_prop : ComputableInPolyTime (fun p => p.1.2.noteAct.nf) E1 encBits).prod
            ((by fun_prop : ComputableInPolyTime (fun p => p.1.2.d) E1 encNat).prod
              ((by fun_prop : ComputableInPolyTime (fun p => p.1.1.2.2) E1 encBits).prod
                (by fun_prop)))))))
  have hchalRun := isPPTOn_runSimChalLoopWord preRounds hpreRounds Com tag htag S bound hbound
    sys nfGen hnfGen adv hadv
  have hbranch : IsPPTOn E2 encBool fun q =>
      let n := q.1.1.1.1
      let st := q.1.1.1.2.1
      let cStar := q.1.1.1.2.2
      let v := q.1.1.2
      let resp := spendRespDecoder.decode q.2
      if !(resp.refund < bound n && S.verify v.pk (tag n cStar resp.refund) resp.sig) then
        return false
      else
        runSimChalLoopWord preRounds Com tag S bound sys nfGen adv
          ⟨n, st.ck, st.dummyNf, st.hop + 1, challengeSpends n - (v.j + 1),
            ⟨v.pk, v.ctx, ⟨v.nfPrime, v.tPrime, resp.refund⟩,
              v.balOther + v.refOther - v.d, resp.refund, resp.st, v.j + 1⟩⟩ := by
    have hcond := computableInPolyTime_spendRespReject htag S hbound
      (by fun_prop :
        ComputableInPolyTime
          (fun q : (((ℕ × WordUnlinkHidingState × List Bool) × WordContChal) × List Bool) ×
              List Bool => q.1.1.1.1) E2 encUnary)
      (by fun_prop :
        ComputableInPolyTime
          (fun q : (((ℕ × WordUnlinkHidingState × List Bool) × WordContChal) × List Bool) ×
              List Bool => q.1.1.2.pk) E2 encBits)
      (by fun_prop :
        ComputableInPolyTime
          (fun q : (((ℕ × WordUnlinkHidingState × List Bool) × WordContChal) × List Bool) ×
              List Bool => q.1.1.1.2.2) E2 encBits)
      (ComputableInPolyTime.snd _ _)
    have hresp : ComputableInPolyTime
        (fun q : (((ℕ × WordUnlinkHidingState × List Bool) × WordContChal) × List Bool) ×
            List Bool => spendRespDecoder.decode q.2) E2 encSpendResp :=
      spendRespDecoder.computableInPolyTime.comp (ComputableInPolyTime.snd _ _)
    have href : ComputableInPolyTime (fun q => (spendRespDecoder.decode q.2).refund) E2 encNat :=
      encSpendResp_refund_polyTime hresp
    have hj : ComputableInPolyTime
        (fun q : (((ℕ × WordUnlinkHidingState × List Bool) × WordContChal) × List Bool) ×
            List Bool => q.1.1.2.j) E2 encUnary := by fun_prop
    have hjSucc : ComputableInPolyTime
        (fun q : (((ℕ × WordUnlinkHidingState × List Bool) × WordContChal) × List Bool) ×
            List Bool => q.1.1.2.j + 1) E2 encUnary :=
      ComputableInPolyTime.unary_add' hj (ComputableInPolyTime.const 1)
    have hrem : ComputableInPolyTime
        (fun q => challengeSpends q.1.1.1.1 - (q.1.1.2.j + 1)) E2 encUnary :=
      ComputableInPolyTime.unary_sub' (hchallengeSpends.comp (by fun_prop)) hjSucc
    have hbalO : ComputableInPolyTime
        (fun q : (((ℕ × WordUnlinkHidingState × List Bool) × WordContChal) × List Bool) ×
            List Bool => q.1.1.2.balOther) E2 encNat := by fun_prop
    have hrefO : ComputableInPolyTime
        (fun q : (((ℕ × WordUnlinkHidingState × List Bool) × WordContChal) × List Bool) ×
            List Bool => q.1.1.2.refOther) E2 encNat := by fun_prop
    have hd : ComputableInPolyTime
        (fun q : (((ℕ × WordUnlinkHidingState × List Bool) × WordContChal) × List Bool) ×
            List Bool => q.1.1.2.d) E2 encNat := by fun_prop
    have hbalOther' : ComputableInPolyTime
        (fun q : (((ℕ × WordUnlinkHidingState × List Bool) × WordContChal) × List Bool) ×
            List Bool =>
          q.1.1.2.balOther + q.1.1.2.refOther - q.1.1.2.d) E2 encNat :=
      ComputableInPolyTime.binary_sub' (ComputableInPolyTime.binary_add' hbalO hrefO) hd
    have hnfP : ComputableInPolyTime
        (fun q : (((ℕ × WordUnlinkHidingState × List Bool) × WordContChal) × List Bool) ×
            List Bool => q.1.1.2.nfPrime) E2 encBits := by fun_prop
    have htP : ComputableInPolyTime
        (fun q : (((ℕ × WordUnlinkHidingState × List Bool) × WordContChal) × List Bool) ×
            List Bool => q.1.1.2.tPrime) E2 encNat := by fun_prop
    have hargs : ComputableInPolyTime
        (fun q : (((ℕ × WordUnlinkHidingState × List Bool) × WordContChal) × List Bool) ×
            List Bool =>
          let n := q.1.1.1.1
          let st := q.1.1.1.2.1
          let v := q.1.1.2
          let resp := spendRespDecoder.decode q.2
          (⟨n, st.ck, st.dummyNf, st.hop + 1, challengeSpends n - (v.j + 1),
            ⟨v.pk, v.ctx, ⟨v.nfPrime, v.tPrime, resp.refund⟩,
              v.balOther + v.refOther - v.d, resp.refund, resp.st, v.j + 1⟩⟩ : WordSimChalArgs))
        E2 encWordSimChalArgs :=
      encWordSimChalArgs_mk_polyTime (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
        hrem (encWordSimChalState_mk_polyTime (by fun_prop) (by fun_prop)
          (encSimNote_mk_polyTime hnfP htP href)
          hbalOther' href (encSpendResp_st_polyTime hresp) hjSucc)
    exact IsPPTOn.cond hcond (ComputableInPolyTime.const false).isPPTOn (hchalRun.preprocess hargs)
  have hbody := IsPPTOn.bind_pair hpi (IsPPTOn.bind_pair hfin hbranch)
  exact (IsPPTOn.cond hltChal (ComputableInPolyTime.const false).isPPTOn hbody).congr fun q => by
    rcases q with ⟨⟨n, st, cStar⟩, v⟩
    simp [resumeChalWord]

private theorem isPPTOn_resumeAfterComWord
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
    IsPPTOn (encPair encUnary (encPair encWordUnlinkHidingState encBits)) encBool
      (fun p => resumeAfterComWord Com tag S bound sys nfGen preRounds challengeSpends
        adv p.1 p.2.1 p.2.2) := by
  let EC := encPair encUnary (encPair encWordUnlinkHidingState encBits)
  have helim := isPPTOn_wordSimContElimSnd (encC := EC) (encG := encBool)
    (isPPTOn_resumeIssue0Word Com tag htag S bound hbound sys nfGen hnfGen
      preRounds challengeSpends hpreRounds hchallengeSpends adv hadv)
    (isPPTOn_resumeIssue1Word Com tag htag S bound hbound sys nfGen hnfGen
      preRounds challengeSpends hpreRounds hchallengeSpends adv hadv)
    (isPPTOn_resumePreWord Com tag htag S bound hbound sys nfGen hnfGen
      preRounds challengeSpends hpreRounds hchallengeSpends adv hadv)
    (isPPTOn_resumeChalWord Com tag htag S bound hbound sys nfGen hnfGen
      preRounds challengeSpends hpreRounds hchallengeSpends adv hadv)
    (ComputableInPolyTime.snd _ _).isPPTOn
  have hprep : ComputableInPolyTime
      (fun p : ℕ × WordUnlinkHidingState × List Bool => (p, p.2.1.cont))
      EC (encPair EC encWordSimContinuation) := by fun_prop
  exact (helim.preprocess hprep).congr fun p => by
    rcases p with ⟨n, st, cStar⟩
    cases hcont : st.cont <;> simp [resumeAfterComWord, hcont]

private theorem eval_resumeAfterComWord_eq
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (nfGen : ℕ → ProbComp (List Bool)) (preRounds challengeSpends : ℕ → ℕ)
    (adv : WordUnlinkAdversary) (n : ℕ) (st : WordUnlinkHidingState) (cStar : List Bool) :
    ProbComp.eval (resumeAfterComWord Com tag S bound sys nfGen preRounds challengeSpends
        adv n st cStar) =
      ProbComp.eval (resumeAfterCom
        ⟨Com.openingCommitment n, nfGen n, tag n, S.toScheme n, bound n, sys.prover n, st.ck,
          st.dummyNf⟩
        (adv.toTyped (preRounds n) (challengeSpends n) n) st.hop
        (st.cont.toTyped (preRounds n) (challengeSpends n)) cStar) := by
  cases hcont : st.cont with
  | done res =>
    simp [resumeAfterComWord, hcont, WordSimContinuation.toTyped, resumeAfterCom]
  | issue0 v =>
    rcases v with ⟨b, pk, ctx, t0, t1, advSt, nf0⟩
    simp only [resumeAfterComWord, hcont, resumeIssue0Word, WordSimContinuation.toTyped,
      resumeAfterCom, ProbComp.eval_bind, WordOpeningCommitment.openingCommitment,
      WordProverSystem.prover, WordUnlinkAdversary.toTyped, ProbComp.eval_map, PMF.bind_map,
      Function.comp_def]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun pi0 _ => ?_
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun nf1 _ => ?_
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun r1 _ => ?_
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun pi1 _ => ?_
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun rawIss _ => ?_
    let issResp := issueRespDecoder.decode rawIss
    let c1 := Com.eval n st.ck (encCommitMsg ⟨nf1, ctx, t1⟩) r1
    by_cases hiss : S.verify pk (tag n cStar 0) issResp.s0 && S.verify pk (tag n c1 0) issResp.s1
    · dsimp only [issResp, c1] at hiss ⊢
      simp only [hiss, WordSignatureScheme.toScheme_verify, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte]
      simpa only [Nat.sub_self, WordOpeningCommitment.openingCommitment, WordProverSystem.prover,
        WordUnlinkAdversary.toTyped] using
        run_simPreLoopIterate_eq Com tag S bound sys nfGen adv n st.ck st.dummyNf pk ctx b
          (st.hop + 1) (preRounds n) (le_refl _) ⟨nf0, t0, 0⟩ ⟨nf1, t1, 0⟩ issResp.st
    · dsimp only [issResp, c1] at hiss ⊢
      have hissF : (S.verify pk (tag n cStar 0) (issueRespDecoder.decode rawIss).s0 &&
          S.verify pk (tag n (Com.eval n st.ck (encCommitMsg ⟨nf1, ctx, t1⟩) r1) 0)
            (issueRespDecoder.decode rawIss).s1) = false := Bool.eq_false_iff.mpr hiss
      simp only [hissF, WordSignatureScheme.toScheme_verify, Bool.not_false, ↓reduceIte,
        ProbComp.eval_pure]
  | issue1 v =>
    rcases v with ⟨b, pk, ctx, t0, t1, advSt, nf0, c0, pi0, nf1⟩
    simp only [resumeAfterComWord, hcont, resumeIssue1Word, WordSimContinuation.toTyped,
      resumeAfterCom, ProbComp.eval_bind, WordProverSystem.prover,
      WordUnlinkAdversary.toTyped, ProbComp.eval_map, PMF.bind_map, Function.comp_def]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun pi1 _ => ?_
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun rawIss _ => ?_
    let issResp := issueRespDecoder.decode rawIss
    by_cases hiss : S.verify pk (tag n c0 0) issResp.s0 &&
        S.verify pk (tag n cStar 0) issResp.s1
    · dsimp only [issResp] at hiss ⊢
      simp only [hiss, WordSignatureScheme.toScheme_verify, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte]
      simpa only [Nat.sub_self, WordOpeningCommitment.openingCommitment, WordProverSystem.prover,
        WordUnlinkAdversary.toTyped] using
        run_simPreLoopIterate_eq Com tag S bound sys nfGen adv n st.ck st.dummyNf pk ctx b
          (st.hop + 1) (preRounds n) (le_refl _) ⟨nf0, t0, 0⟩ ⟨nf1, t1, 0⟩ issResp.st
    · dsimp only [issResp] at hiss ⊢
      have hissF : (S.verify pk (tag n c0 0) (issueRespDecoder.decode rawIss).s0 &&
          S.verify pk (tag n cStar 0) (issueRespDecoder.decode rawIss).s1) = false :=
        Bool.eq_false_iff.mpr hiss
      simp only [hissF, WordSignatureScheme.toScheme_verify, Bool.not_false, ↓reduceIte,
        ProbComp.eval_pure]
  | pre v =>
    rcases v with ⟨b, pk, ctx, note0, note1, cClient, d, advSt, nfPrime, tPrime, i⟩
    by_cases hi : i < preRounds n
    · simp only [resumeAfterComWord, hcont, resumePreWord, hi, decide_true, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, WordSimContinuation.toTyped, resumeAfterCom,
        ProbComp.eval_bind, apply_ite ProbComp.eval, WordProverSystem.prover,
        WordUnlinkAdversary.toTyped, ProbComp.eval_map]
      refine simSpendAfterOpen_bind_congr S tag bound n pk cStar (sys.simulate n st.ck _)
        (fun pi => adv.finalizePre n i advSt (if cClient then note1 else note0).nf d cStar pi)
        (ProbComp.eval (pure false))
        (fun resp => ProbComp.eval (
          runSimPreLoopWord Com tag S bound sys nfGen preRounds challengeSpends adv
            ⟨n, st.ck, st.dummyNf, b, st.hop + 1, preRounds n - (i + 1),
              ⟨pk, ctx, if cClient then note0 else ⟨nfPrime, tPrime, resp.refund⟩,
                if cClient then ⟨nfPrime, tPrime, resp.refund⟩ else note1, resp.st, i + 1⟩⟩))
        (fun resp =>
          preLoopSim
            ⟨Com.openingCommitment n, nfGen n, tag n, S.toScheme n, bound n, sys.prover n,
              st.ck, st.dummyNf⟩
            (adv.toTyped (preRounds n) (challengeSpends n) n) pk ctx b (st.hop + 1)
            (preRounds n - (i + 1)) (Nat.sub_le _ _)
            (if cClient then note0 else ⟨nfPrime, tPrime, resp.refund⟩)
            (if cClient then ⟨nfPrime, tPrime, resp.refund⟩ else note1) resp.st)
        ?_ rfl
      intro rawResp _ _
      let resp := spendRespDecoder.decode rawResp
      have hsub : preRounds n - (preRounds n - (i + 1)) = i + 1 := by omega
      simpa only [hsub] using
        run_simPreLoopIterate_eq (preRounds := preRounds) (challengeSpends := challengeSpends)
          Com tag S bound sys nfGen adv n st.ck st.dummyNf pk ctx b
          (st.hop + 1) (preRounds n - (i + 1)) (Nat.sub_le _ _) _ _ resp.st
    · simp [resumeAfterComWord, hcont, resumePreWord, hi, WordSimContinuation.toTyped,
        resumeAfterCom]
  | chal v =>
    rcases v with ⟨pk, ctx, noteAct, balOther, refOther, advSt, d, nfPrime, tPrime, j⟩
    by_cases hj : j < challengeSpends n
    · simp only [resumeAfterComWord, hcont, resumeChalWord, hj, decide_true, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, WordSimContinuation.toTyped, resumeAfterCom,
        ProbComp.eval_bind, apply_ite ProbComp.eval, WordProverSystem.prover,
        WordUnlinkAdversary.toTyped, ProbComp.eval_map]
      refine simSpendAfterOpen_bind_congr S tag bound n pk cStar (sys.simulate n st.ck _)
        (fun pi => adv.finalizeChallenge n j advSt noteAct.nf d cStar pi)
        (ProbComp.eval (pure false))
        (fun resp => ProbComp.eval (
          runSimChalLoopWord preRounds Com tag S bound sys nfGen adv
            ⟨n, st.ck, st.dummyNf, st.hop + 1, challengeSpends n - (j + 1),
              ⟨pk, ctx, ⟨nfPrime, tPrime, resp.refund⟩,
                balOther + refOther - d, resp.refund, resp.st, j + 1⟩⟩))
        (fun resp =>
          challengeLoopSim
            ⟨Com.openingCommitment n, nfGen n, tag n, S.toScheme n, bound n, sys.prover n,
              st.ck, st.dummyNf⟩
            (adv.toTyped (preRounds n) (challengeSpends n) n) pk ctx (st.hop + 1)
            (challengeSpends n - (j + 1)) (Nat.sub_le _ _)
            ⟨nfPrime, tPrime, resp.refund⟩ (balOther + refOther - d) resp.refund resp.st)
        ?_ rfl
      intro rawResp _ _
      let resp := spendRespDecoder.decode rawResp
      have hsub : challengeSpends n - (challengeSpends n - (j + 1)) = j + 1 := by omega
      simpa only [hsub] using
        run_simChalLoopIterate_eq (preRounds := preRounds) (challengeSpends := challengeSpends)
          Com tag S bound sys nfGen adv n st.ck st.dummyNf pk ctx
          (st.hop + 1) (challengeSpends n - (j + 1)) (Nat.sub_le _ _) _ _ _ resp.st
    · simp [resumeAfterComWord, hcont, resumeChalWord, hj, WordSimContinuation.toTyped,
        resumeAfterCom]

end SimLoops

end Cslib.Crypto.AnonymousToken.Unlinkability
