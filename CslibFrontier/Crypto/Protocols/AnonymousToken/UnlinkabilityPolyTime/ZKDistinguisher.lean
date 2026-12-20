/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate


public import CslibFrontier.Crypto.Protocols.AnonymousToken.UnlinkabilityPolyTime.Encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Probabilistic.Oracle.Combinators
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.OptionMatch


/-!
# Uniform strict oracle-PPT ZK distinguisher `zkDistinguisherWord`

Certifies `zkDistinguisherWord`, its uniform strict oracle-PPT certificate
`isOraclePPT_zkDistinguisherWord`, and its exact law equivalence `eval_multiProofZKWordGame_eq`
against `multiProofZKRealGame` and `multiProofZKSimGame`.
-/

@[expose] public section

namespace Cslib.Crypto.AnonymousToken.Unlinkability

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

section ZKDistinguisher

/-- Loop state for the challenge-spend loop of `zkDistinguisherWord`. -/
structure WordZKChalState where
  /-- Issuer public signature verification key `pk`. -/
  pk : List Bool
  /-- Context `ctx`. -/
  ctx : List Bool
  /-- Active client note on challenge branch `b`. -/
  noteAct : ClientNote (List Bool) (List Bool) (List Bool) (List Bool)
  /-- Tracked balance on the opposite branch. -/
  balOther : ℕ
  /-- Tracked refund on the opposite branch. -/
  refOther : ℕ
  /-- Adversary state word `st`. -/
  st : List Bool
  /-- Challenge round index `j` (unary). -/
  j : ℕ

/-- Word encoding of `WordZKChalState`. -/
enc_structure encWordZKChalState : WordZKChalState where
  pk : encBits, ctx : encBits, noteAct : encClientNote, balOther : encNat, refOther : encNat,
  st : encBits, j : encUnary

attribute [fun_prop] encWordZKChalState_pk_polyTime encWordZKChalState_ctx_polyTime
  encWordZKChalState_noteAct_polyTime encWordZKChalState_balOther_polyTime
  encWordZKChalState_refOther_polyTime encWordZKChalState_st_polyTime
  encWordZKChalState_j_polyTime encWordZKChalState_mk_polyTime

/-- Captured initial inputs for the standalone challenge-spend loop of `zkDistinguisherWord`. -/
structure WordZKChalArgs where
  /-- Security parameter `n`. -/
  n : ℕ
  /-- Commitment key `ck`. -/
  ck : List Bool
  /-- Initial challenge loop state. -/
  init : WordZKChalState

/-- Word encoding of `WordZKChalArgs`. -/
enc_structure encWordZKChalArgs : WordZKChalArgs where
  n : encUnary, ck : encBits, init : encWordZKChalState

attribute [fun_prop] encWordZKChalArgs_n_polyTime encWordZKChalArgs_ck_polyTime
  encWordZKChalArgs_init_polyTime encWordZKChalArgs_mk_polyTime

/-- Loop state for the pre-challenge spend loop of `zkDistinguisherWord`. -/
structure WordZKPreState where
  /-- Issuer public signature verification key `pk`. -/
  pk : List Bool
  /-- Context `ctx`. -/
  ctx : List Bool
  /-- Client `0` note state. -/
  note0 : ClientNote (List Bool) (List Bool) (List Bool) (List Bool)
  /-- Client `1` note state. -/
  note1 : ClientNote (List Bool) (List Bool) (List Bool) (List Bool)
  /-- Adversary state word `st`. -/
  st : List Bool
  /-- Pre-challenge round index `i` (unary). -/
  i : ℕ

/-- Word encoding of `WordZKPreState`. -/
enc_structure encWordZKPreState : WordZKPreState where
  pk : encBits, ctx : encBits, note0 : encClientNote, note1 : encClientNote,
  st : encBits, i : encUnary

attribute [fun_prop] encWordZKPreState_pk_polyTime encWordZKPreState_ctx_polyTime
  encWordZKPreState_note0_polyTime encWordZKPreState_note1_polyTime
  encWordZKPreState_st_polyTime encWordZKPreState_i_polyTime encWordZKPreState_mk_polyTime

/-- Captured initial inputs for the standalone pre-challenge spend loop of `zkDistinguisherWord`. -/
structure WordZKPreArgs where
  /-- Security parameter `n`. -/
  n : ℕ
  /-- Commitment key `ck`. -/
  ck : List Bool
  /-- Challenge bit `b`. -/
  b : Bool
  /-- Initial pre-challenge loop state. -/
  init : WordZKPreState

/-- Word encoding of `WordZKPreArgs`. -/
enc_structure encWordZKPreArgs : WordZKPreArgs where
  n : encUnary, ck : encBits, b : encBool, init : encWordZKPreState

attribute [fun_prop] encWordZKPreArgs_n_polyTime encWordZKPreArgs_ck_polyTime
  encWordZKPreArgs_b_polyTime encWordZKPreArgs_init_polyTime encWordZKPreArgs_mk_polyTime

/-- Start the challenge loop on the selected client, keeping the opposite balance and refund. -/
def WordZKPreState.challengeState (ps : WordZKPreState) (b : Bool) : WordZKChalState :=
  if b then ⟨ps.pk, ps.ctx, ps.note1, ps.note0.bal, ps.note0.ref, ps.st, 0⟩
  else ⟨ps.pk, ps.ctx, ps.note0, ps.note1.bal, ps.note1.ref, ps.st, 0⟩

/-- Post-opening context for one step of `chalLoopStepBody`. -/
structure WordChalCtx where
  /-- Security parameter `n`. -/
  n : ℕ
  /-- Commitment key `ck`. -/
  ck : List Bool
  /-- Challenge loop state `cs`. -/
  cs : WordZKChalState
  /-- Spend debit amount. -/
  debit : ℕ
  /-- Saved adversary state after `chooseChallenge`. -/
  choiceSt : List Bool
  /-- Fresh spend nullifier `nf'`. -/
  nfPrime : List Bool
  /-- Fresh commitment opening `r'`. -/
  rPrime : List Bool
  /-- Remaining balance `t'`. -/
  tPrime : ℕ
  /-- Output commitment `c'`. -/
  cPrime : List Bool

/-- Word encoding of `WordChalCtx`. -/
enc_structure encWordChalCtx : WordChalCtx where
  n : encUnary, ck : encBits, cs : encWordZKChalState, debit : encNat, choiceSt : encBits,
  nfPrime : encBits, rPrime : encBits, tPrime : encNat, cPrime : encBits

attribute [fun_prop] encWordChalCtx_n_polyTime encWordChalCtx_ck_polyTime
  encWordChalCtx_cs_polyTime encWordChalCtx_debit_polyTime encWordChalCtx_choiceSt_polyTime
  encWordChalCtx_nfPrime_polyTime encWordChalCtx_rPrime_polyTime encWordChalCtx_tPrime_polyTime
  encWordChalCtx_cPrime_polyTime encWordChalCtx_mk_polyTime

/-- Finish a word-level ZK spend after its opening. An absent proof, an out-of-range refund or
an invalid issuer signature aborts the spend. Both phases verify the response against the spend
statement's key and change commitment, then pass the updated note and state to the continuation. -/
noncomputable def zkSpendAfterOpen {State : Type}
    (tag : ℕ → List Bool → ℕ → List Bool) (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (proofBound : ℕ → ℕ → ℕ) (n : ℕ) (ck : List Bool)
    (stmt : SpendStmt (List Bool) (List Bool) (List Bool) (List Bool))
    (wit : SpendWit (List Bool) (List Bool) (List Bool))
    (finComp : List Bool → ProbComp (List Bool))
    (mkNext : ClientNote (List Bool) (List Bool) (List Bool) (List Bool) → List Bool → State) :
    FunctionOracleComp Unit (Option State) := do
  let pi? ← queryProofWord proofBound n ck (.spend stmt) (.spend wit)
  match pi? with
  | none => return none
  | some pi =>
    let rawResp ← ProbOracleComp.sample (finComp pi)
    let resp := spendRespDecoder.decode rawResp
    if !(resp.refund < bound n && S.verify stmt.pk (tag n stmt.cPrime resp.refund) resp.sig) then
      return none
    else
      let note : ClientNote (List Bool) (List Bool) (List Bool) (List Bool) :=
        ⟨wit.nfPrime, wit.tPrime, wit.rPrime, stmt.cPrime, resp.refund, resp.sig⟩
      return some (mkNext note resp.st)

/-- Proof-query and finalization stage of one challenge-spend step in `zkDistinguisherWord`. -/
noncomputable def chalStepAfterOpen
    (tag : ℕ → List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (bound : ℕ → ℕ) (proofBound : ℕ → ℕ → ℕ) (adv : WordUnlinkAdversary)
    (ctx : WordChalCtx) : FunctionOracleComp Unit (Option WordZKChalState) :=
  zkSpendAfterOpen tag S bound proofBound ctx.n ctx.ck
    ⟨ctx.cs.pk, ctx.cs.ctx, ctx.cs.noteAct.nf, ctx.debit, ctx.cPrime⟩
    ⟨ctx.cs.noteAct.bal, ctx.cs.noteAct.r, ctx.cs.noteAct.ref, ctx.cs.noteAct.sig,
      ctx.nfPrime, ctx.tPrime, ctx.rPrime⟩
    (adv.finalizeChallenge ctx.n ctx.cs.j ctx.choiceSt ctx.cs.noteAct.nf ctx.debit ctx.cPrime)
    fun note st => ⟨ctx.cs.pk, ctx.cs.ctx, note,
      ctx.cs.balOther + ctx.cs.refOther - ctx.debit, note.ref, st, ctx.cs.j + 1⟩

/-- Body of one active challenge-spend iteration in `zkDistinguisherWord`. -/
noncomputable def chalLoopStepBody
    (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
    (tag : ℕ → List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (bound : ℕ → ℕ) (proofBound : ℕ → ℕ → ℕ) (adv : WordUnlinkAdversary)
    (n : ℕ) (ck : List Bool) (cs : WordZKChalState) :
    FunctionOracleComp Unit (Option WordZKChalState) := do
  let rawChoice ← ProbOracleComp.sample (adv.chooseChallenge n cs.j cs.st)
  if !(spendAdmissible (bound n) cs.noteAct.bal cs.noteAct.ref
        (challengeChoiceDecoder.decode rawChoice).debit &&
      spendAdmissible (bound n) cs.balOther cs.refOther
        (challengeChoiceDecoder.decode rawChoice).debit) then
    return none
  else
    let nfPrime ← ProbOracleComp.sample (nfGen n)
    let rPrime ← ProbOracleComp.sample (Com.openSample n)
    let choice := challengeChoiceDecoder.decode rawChoice
    let tPrime := cs.noteAct.bal + cs.noteAct.ref - choice.debit
    let cPrime := Com.eval n ck (encCommitMsg ⟨nfPrime, cs.ctx, tPrime⟩) rPrime
    chalStepAfterOpen tag S bound proofBound adv
      ⟨n, ck, cs, choice.debit, choice.st, nfPrime, rPrime, tPrime, cPrime⟩

/-- Option-lifted step for the challenge-spend loop of `zkDistinguisherWord`. -/
noncomputable def chalLoopStepWord
    (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
    (tag : ℕ → List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (bound : ℕ → ℕ) (proofBound : ℕ → ℕ → ℕ) (adv : WordUnlinkAdversary)
    (n : ℕ) (ck : List Bool) (state? : Option WordZKChalState) :
    FunctionOracleComp Unit (Option WordZKChalState) :=
  match state? with
  | none => pure none
  | some cs => chalLoopStepBody Com nfGen tag S bound proofBound adv n ck cs

/-- Standalone PPT challenge-spend loop of `zkDistinguisherWord`. -/
noncomputable def runChalLoopWord
    (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
    (tag : ℕ → List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (bound : ℕ → ℕ) (proofBound : ℕ → ℕ → ℕ) (challengeSpends : ℕ → ℕ)
    (adv : WordUnlinkAdversary) (args : WordZKChalArgs) : FunctionOracleComp Unit Bool := do
  let res? ← OracleComp.iterate (challengeSpends args.n)
    (chalLoopStepWord Com nfGen tag S bound proofBound adv args.n args.ck) (some args.init)
  match res? with
  | none => return false
  | some cs => ProbOracleComp.sample (adv.guess args.n cs.st)

/-- Post-opening context for one step of `preLoopStepBody`. -/
structure WordPreCtx where
  /-- Security parameter `n`. -/
  n : ℕ
  /-- Commitment key `ck`. -/
  ck : List Bool
  /-- Pre-challenge loop state `ps`. -/
  ps : WordZKPreState
  /-- Chosen client branch. -/
  cClient : Bool
  /-- Spend debit amount. -/
  debit : ℕ
  /-- Saved adversary state after `choosePre`. -/
  choiceSt : List Bool
  /-- Fresh spend nullifier `nf'`. -/
  nfPrime : List Bool
  /-- Fresh commitment opening `r'`. -/
  rPrime : List Bool
  /-- Remaining balance `t'`. -/
  tPrime : ℕ
  /-- Output commitment `c'`. -/
  cPrime : List Bool

/-- Word encoding of `WordPreCtx`. -/
enc_structure encWordPreCtx : WordPreCtx where
  n : encUnary, ck : encBits, ps : encWordZKPreState, cClient : encBool, debit : encNat,
  choiceSt : encBits, nfPrime : encBits, rPrime : encBits, tPrime : encNat, cPrime : encBits

attribute [fun_prop] encWordPreCtx_n_polyTime encWordPreCtx_ck_polyTime
  encWordPreCtx_ps_polyTime encWordPreCtx_cClient_polyTime encWordPreCtx_debit_polyTime
  encWordPreCtx_choiceSt_polyTime encWordPreCtx_nfPrime_polyTime encWordPreCtx_rPrime_polyTime
  encWordPreCtx_tPrime_polyTime encWordPreCtx_cPrime_polyTime encWordPreCtx_mk_polyTime

/-- Post-opening step of the word-level pre-challenge loop in `zkDistinguisherWord`. -/
noncomputable def preStepAfterOpen
    (tag : ℕ → List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (bound : ℕ → ℕ) (proofBound : ℕ → ℕ → ℕ) (adv : WordUnlinkAdversary)
    (ctx : WordPreCtx) : FunctionOracleComp Unit (Option WordZKPreState) :=
  let noteSel := if ctx.cClient then ctx.ps.note1 else ctx.ps.note0
  zkSpendAfterOpen tag S bound proofBound ctx.n ctx.ck
    ⟨ctx.ps.pk, ctx.ps.ctx, noteSel.nf, ctx.debit, ctx.cPrime⟩
    ⟨noteSel.bal, noteSel.r, noteSel.ref, noteSel.sig, ctx.nfPrime, ctx.tPrime, ctx.rPrime⟩
    (adv.finalizePre ctx.n ctx.ps.i ctx.choiceSt noteSel.nf ctx.debit ctx.cPrime) fun note st =>
      ⟨ctx.ps.pk, ctx.ps.ctx, if ctx.cClient then ctx.ps.note0 else note,
        if ctx.cClient then note else ctx.ps.note1, st, ctx.ps.i + 1⟩

/-- Pre-challenge spend loop body for `zkDistinguisherWord`. -/
noncomputable def preLoopStepBody
    (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
    (tag : ℕ → List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (bound : ℕ → ℕ) (proofBound : ℕ → ℕ → ℕ) (adv : WordUnlinkAdversary)
    (n : ℕ) (ck : List Bool) (ps : WordZKPreState) :
    FunctionOracleComp Unit (Option WordZKPreState) := do
  let rawChoice ← ProbOracleComp.sample (adv.choosePre n ps.i ps.st)
  if !spendAdmissible (bound n)
      (if (preSpendChoiceDecoder.decode rawChoice).client then ps.note1 else ps.note0).bal
      (if (preSpendChoiceDecoder.decode rawChoice).client then ps.note1 else ps.note0).ref
      (preSpendChoiceDecoder.decode rawChoice).debit then
    return none
  else
    let nfPrime ← ProbOracleComp.sample (nfGen n)
    let rPrime ← ProbOracleComp.sample (Com.openSample n)
    let choice := preSpendChoiceDecoder.decode rawChoice
    let noteSel := if choice.client then ps.note1 else ps.note0
    let tPrime := noteSel.bal + noteSel.ref - choice.debit
    let cPrime := Com.eval n ck (encCommitMsg ⟨nfPrime, ps.ctx, tPrime⟩) rPrime
    preStepAfterOpen tag S bound proofBound adv
      ⟨n, ck, ps, choice.client, choice.debit, choice.st, nfPrime, rPrime, tPrime, cPrime⟩

/-- Option-lifted pre-challenge loop step for `runPreAndChalLoopWord`. -/
noncomputable def preLoopStepWord
    (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
    (tag : ℕ → List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (bound : ℕ → ℕ) (proofBound : ℕ → ℕ → ℕ) (adv : WordUnlinkAdversary)
    (n : ℕ) (ck : List Bool) (state? : Option WordZKPreState) :
    FunctionOracleComp Unit (Option WordZKPreState) :=
  match state? with
  | none => pure none
  | some ps => preLoopStepBody Com nfGen tag S bound proofBound adv n ck ps

/-- Standalone PPT pre-challenge and challenge-spend loop of `zkDistinguisherWord`. -/
noncomputable def runPreAndChalLoopWord
    (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
    (tag : ℕ → List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (bound : ℕ → ℕ) (proofBound : ℕ → ℕ → ℕ)
    (preRounds challengeSpends : ℕ → ℕ) (adv : WordUnlinkAdversary)
    (args : WordZKPreArgs) : FunctionOracleComp Unit Bool := do
  let res? ← OracleComp.iterate (preRounds args.n)
    (preLoopStepWord Com nfGen tag S bound proofBound adv args.n args.ck) (some args.init)
  match res? with
  | none => return false
  | some ps =>
    runChalLoopWord Com nfGen tag S bound proofBound challengeSpends adv
      ⟨args.n, args.ck, ps.challengeState args.b⟩

/-- Context carried after both initial issuance proofs in `zkDistinguisherWord`. -/
structure WordZKPi1Ctx where
  /-- Security parameter `n`. -/
  n : ℕ
  /-- Commitment key `ck`. -/
  ck : List Bool
  /-- Challenge bit `b`. -/
  b : Bool
  /-- Issuer public key `pk`. -/
  pk : List Bool
  /-- Issuance context `ctx`. -/
  ctx : List Bool
  /-- Initial credit `t0`. -/
  t0 : ℕ
  /-- Initial credit `t1`. -/
  t1 : ℕ
  /-- Adversary state `st`. -/
  st : List Bool
  /-- Client 0 nullifier `nf0`. -/
  nf0 : List Bool
  /-- Client 0 opening `r0`. -/
  r0 : List Bool
  /-- Client 0 commitment `c0`. -/
  c0 : List Bool
  /-- Client 0 issuance proof `pi0`. -/
  pi0 : List Bool
  /-- Client 1 nullifier `nf1`. -/
  nf1 : List Bool
  /-- Client 1 opening `r1`. -/
  r1 : List Bool
  /-- Client 1 commitment `c1`. -/
  c1 : List Bool
  /-- Client 1 issuance proof `pi1`. -/
  pi1 : List Bool

/-- Word encoding of `WordZKPi1Ctx`. -/
enc_structure encWordZKPi1Ctx : WordZKPi1Ctx where
  n : encUnary, ck : encBits, b : encBool, pk : encBits, ctx : encBits, t0 : encNat, t1 : encNat,
  st : encBits, nf0 : encBits, r0 : encBits, c0 : encBits, pi0 : encBits, nf1 : encBits,
  r1 : encBits, c1 : encBits, pi1 : encBits

attribute [fun_prop] encWordZKPi1Ctx_n_polyTime encWordZKPi1Ctx_ck_polyTime
  encWordZKPi1Ctx_b_polyTime encWordZKPi1Ctx_pk_polyTime encWordZKPi1Ctx_ctx_polyTime
  encWordZKPi1Ctx_t0_polyTime encWordZKPi1Ctx_t1_polyTime encWordZKPi1Ctx_st_polyTime
  encWordZKPi1Ctx_nf0_polyTime encWordZKPi1Ctx_r0_polyTime encWordZKPi1Ctx_c0_polyTime
  encWordZKPi1Ctx_pi0_polyTime encWordZKPi1Ctx_nf1_polyTime encWordZKPi1Ctx_r1_polyTime
  encWordZKPi1Ctx_c1_polyTime encWordZKPi1Ctx_pi1_polyTime encWordZKPi1Ctx_mk_polyTime

/-- Issuance and loop continuation of `zkDistinguisherWord` after receiving `pi1`. -/
noncomputable def zkAfterPi1Word
    (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
    (tag : ℕ → List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (bound : ℕ → ℕ) (proofBound : ℕ → ℕ → ℕ)
    (preRounds challengeSpends : ℕ → ℕ) (adv : WordUnlinkAdversary)
    (u : WordZKPi1Ctx) : FunctionOracleComp Unit Bool := do
  let rawIss ← ProbOracleComp.sample (adv.issue u.n u.st u.c0 u.pi0 u.c1 u.pi1)
  let issResp := issueRespDecoder.decode rawIss
  if !(S.verify u.pk (tag u.n u.c0 0) issResp.s0 &&
      S.verify u.pk (tag u.n u.c1 0) issResp.s1) then
    return false
  else
    let note0 : ClientNote (List Bool) (List Bool) (List Bool) (List Bool) :=
      ⟨u.nf0, u.t0, u.r0, u.c0, 0, issResp.s0⟩
    let note1 : ClientNote (List Bool) (List Bool) (List Bool) (List Bool) :=
      ⟨u.nf1, u.t1, u.r1, u.c1, 0, issResp.s1⟩
    runPreAndChalLoopWord Com nfGen tag S bound proofBound preRounds challengeSpends adv
      ⟨u.n, u.ck, u.b, ⟨u.pk, u.ctx, note0, note1, issResp.st, 0⟩⟩

/-- Context carried after the first initial issuance proof in `zkDistinguisherWord`. -/
structure WordZKPi0Ctx where
  /-- Security parameter `n`. -/
  n : ℕ
  /-- Commitment key `ck`. -/
  ck : List Bool
  /-- Challenge bit `b`. -/
  b : Bool
  /-- Issuer public key `pk`. -/
  pk : List Bool
  /-- Issuance context `ctx`. -/
  ctx : List Bool
  /-- Initial credit `t0`. -/
  t0 : ℕ
  /-- Initial credit `t1`. -/
  t1 : ℕ
  /-- Adversary state `st`. -/
  st : List Bool
  /-- Client 0 nullifier `nf0`. -/
  nf0 : List Bool
  /-- Client 0 opening `r0`. -/
  r0 : List Bool
  /-- Client 0 commitment `c0`. -/
  c0 : List Bool
  /-- Client 0 issuance proof `pi0`. -/
  pi0 : List Bool

/-- Word encoding of `WordZKPi0Ctx`. -/
enc_structure encWordZKPi0Ctx : WordZKPi0Ctx where
  n : encUnary, ck : encBits, b : encBool, pk : encBits, ctx : encBits, t0 : encNat, t1 : encNat,
  st : encBits, nf0 : encBits, r0 : encBits, c0 : encBits, pi0 : encBits

attribute [fun_prop] encWordZKPi0Ctx_n_polyTime encWordZKPi0Ctx_ck_polyTime
  encWordZKPi0Ctx_b_polyTime encWordZKPi0Ctx_pk_polyTime encWordZKPi0Ctx_ctx_polyTime
  encWordZKPi0Ctx_t0_polyTime encWordZKPi0Ctx_t1_polyTime encWordZKPi0Ctx_st_polyTime
  encWordZKPi0Ctx_nf0_polyTime encWordZKPi0Ctx_r0_polyTime encWordZKPi0Ctx_c0_polyTime
  encWordZKPi0Ctx_pi0_polyTime encWordZKPi0Ctx_mk_polyTime

/-- Client-1 issuance proof and continuation of `zkDistinguisherWord` after `pi0`. -/
noncomputable def zkAfterPi0Word
    (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
    (tag : ℕ → List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (bound : ℕ → ℕ) (proofBound : ℕ → ℕ → ℕ)
    (preRounds challengeSpends : ℕ → ℕ) (adv : WordUnlinkAdversary)
    (u : WordZKPi0Ctx) : FunctionOracleComp Unit Bool := do
  let nf1 ← ProbOracleComp.sample (nfGen u.n)
  let r1 ← ProbOracleComp.sample (Com.openSample u.n)
  let c1 := Com.eval u.n u.ck (encCommitMsg ⟨nf1, u.ctx, u.t1⟩) r1
  let pi1? ← queryProofWord proofBound u.n u.ck
    (.issue ⟨u.ctx, c1, u.t1⟩) (.issue ⟨nf1, r1⟩)
  match pi1? with
  | none => return false
  | some pi1 =>
    zkAfterPi1Word Com nfGen tag S bound proofBound preRounds challengeSpends adv
      ⟨u.n, u.ck, u.b, u.pk, u.ctx, u.t0, u.t1, u.st, u.nf0, u.r0, u.c0, u.pi0, nf1, r1, c1, pi1⟩

/-- Unblinded inner body of `zkDistinguisherWord` returning the raw adversary guess `g` for `b`. -/
noncomputable def zkInnerWord
    (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
    (tag : ℕ → List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (bound : ℕ → ℕ) (proofBound : ℕ → ℕ → ℕ)
    (preRounds challengeSpends : ℕ → ℕ) (adv : WordUnlinkAdversary)
    (n : ℕ) (ck : List Bool) (b : Bool) : FunctionOracleComp Unit Bool := do
  let rawInit ← ProbOracleComp.sample (adv.init n ck)
  let initOut := initOutputDecoder.decode rawInit
  if !(0 < initOut.t0 && initOut.t0 < bound n && 0 < initOut.t1 && initOut.t1 < bound n) then
    return false
  else
    let nf0 ← ProbOracleComp.sample (nfGen n)
    let r0 ← ProbOracleComp.sample (Com.openSample n)
    let c0 := Com.eval n ck (encCommitMsg ⟨nf0, initOut.ctx, initOut.t0⟩) r0
    let pi0? ← queryProofWord proofBound n ck
      (.issue ⟨initOut.ctx, c0, initOut.t0⟩) (.issue ⟨nf0, r0⟩)
    match pi0? with
    | none => return false
    | some pi0 =>
      zkAfterPi0Word Com nfGen tag S bound proofBound preRounds challengeSpends adv
        ⟨n, ck, b, initOut.pk, initOut.ctx, initOut.t0, initOut.t1, initOut.st,
          nf0, r0, c0, pi0⟩

/-- Uniform strict oracle-PPT multi-instance ZK distinguisher realizing
`Unlinkability.zkDistinguisher`. -/
noncomputable def zkDistinguisherWord
    (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
    (tag : ℕ → List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (bound : ℕ → ℕ) (proofBound : ℕ → ℕ → ℕ)
    (preRounds challengeSpends : ℕ → ℕ) (adv : WordUnlinkAdversary)
    (n : ℕ) (ck : List Bool) : FunctionOracleComp Unit Bool :=
  ProbOracleComp.simulate
    (fun q => queryProofWord proofBound n ck q.stmt q.wit)
    (zkDistinguisher (Com.openingCommitment n) (nfGen n) (tag n) (S.toScheme n) (bound n)
      (adv.toTyped (preRounds n) (challengeSpends n) n) ck)

private abbrev WordNote := ClientNote (List Bool) (List Bool) (List Bool) (List Bool)

private abbrev WordProofSpec :=
  ProofSpec (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)

private noncomputable def zkSpendStepBody {State Choice : Type}
    (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
    (tag : ℕ → List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (bound : ℕ → ℕ) (proofBound : ℕ → ℕ → ℕ) (n : ℕ) (ck pk ctx : List Bool)
    (chooseComp : ProbComp (List Bool)) (decode : List Bool → Choice)
    (guard : Choice → Bool) (noteSel : Choice → WordNote) (debit : Choice → ℕ)
    (finComp : Choice → List Bool → List Bool → ProbComp (List Bool))
    (mkNext : Choice → WordNote → List Bool → State) :
    FunctionOracleComp Unit (Option State) := do
  let rawChoice ← ProbOracleComp.sample chooseComp
  if !guard (decode rawChoice) then
    return none
  else
    let nfPrime ← ProbOracleComp.sample (nfGen n)
    let rPrime ← ProbOracleComp.sample (Com.openSample n)
    zkSpendAfterOpen tag S bound proofBound n ck
      ⟨pk, ctx, (noteSel (decode rawChoice)).nf, debit (decode rawChoice),
        Com.eval n ck (encCommitMsg ⟨nfPrime, ctx,
          (noteSel (decode rawChoice)).bal + (noteSel (decode rawChoice)).ref -
            debit (decode rawChoice)⟩) rPrime⟩
      ⟨(noteSel (decode rawChoice)).bal, (noteSel (decode rawChoice)).r,
        (noteSel (decode rawChoice)).ref, (noteSel (decode rawChoice)).sig,
        nfPrime, (noteSel (decode rawChoice)).bal + (noteSel (decode rawChoice)).ref -
          debit (decode rawChoice), rPrime⟩
      (finComp (decode rawChoice) (Com.eval n ck (encCommitMsg ⟨nfPrime, ctx,
        (noteSel (decode rawChoice)).bal + (noteSel (decode rawChoice)).ref -
          debit (decode rawChoice)⟩) rPrime))
      (mkNext (decode rawChoice))

section LoopPPT

private def zkComL (ceval deval n ckLen nfL ctxLen bndBitsL openL : ℕ) : ℕ :=
  ceval * (2 * n + 2 * ckLen + 4 * nfL + 4 * ctxLen + 2 * bndBitsL + openL + 10) ^ deval

private def zkTagL (ctag dtag n comLen bndBitsL : ℕ) : ℕ :=
  ctag * (2 * n + 2 * comLen + bndBitsL + 4) ^ dtag

private def zkSigL (csig dsig n pkLen tagVal : ℕ) : ℕ :=
  csig * (2 * n + pkLen + tagVal + 2) ^ dsig

private def zkQMax (pkLen ctxLen nfCap bndBitsL comCap balCap openCap refCap sigCap
    nfL openL : ℕ) : ℕ :=
  4 * pkLen + 4 * ctxLen + 4 * nfCap + 4 * bndBitsL + 2 * comCap + 2 * balCap +
    2 * openCap + 2 * refCap + 2 * sigCap + 2 * nfL + 2 * bndBitsL + openL + 21

private def zkPiMax (cp dp n ckLen qMax : ℕ) : ℕ :=
  1 + cp * (2 * n + ckLen + qMax + 2) ^ dp

private def zkNoteMax (nfCap balCap openCap comCap refCap sigCap : ℕ) : ℕ :=
  2 * nfCap + 2 * balCap + 2 * openCap + 2 * comCap + 2 * refCap + sigCap + 5

private structure ZKLoopConsts where
  cnf : ℕ
  dnf : ℕ
  copen : ℕ
  dopen : ℕ
  cb : ℕ
  db : ℕ
  ceval : ℕ
  deval : ℕ
  ctag : ℕ
  dtag : ℕ
  csig : ℕ
  dsig : ℕ
  cp : ℕ
  dp : ℕ
  cg : ℕ
  dg : ℕ
  cr : ℕ
  dr : ℕ

private def ZKLoopConsts.nfL (k : ZKLoopConsts) (n : ℕ) : ℕ := k.cnf * (n + 1) ^ k.dnf

private def ZKLoopConsts.openL (k : ZKLoopConsts) (n : ℕ) : ℕ := k.copen * (n + 1) ^ k.dopen

private def ZKLoopConsts.bndBitsL (k : ZKLoopConsts) (n : ℕ) : ℕ := k.cb * (n + 1) ^ k.db

private def ZKLoopConsts.comL (k : ZKLoopConsts) (n ckLen ctxLen : ℕ) : ℕ :=
  zkComL k.ceval k.deval n ckLen (k.nfL n) ctxLen (k.bndBitsL n) (k.openL n)

private def ZKLoopConsts.tagL (k : ZKLoopConsts) (n comLen : ℕ) : ℕ :=
  zkTagL k.ctag k.dtag n comLen (k.bndBitsL n)

private def ZKLoopConsts.sigL (k : ZKLoopConsts) (n pkLen comLen : ℕ) : ℕ :=
  zkSigL k.csig k.dsig n pkLen (k.tagL n comLen)

private structure ZKLoopCaps where
  nfCap : ℕ
  openCap : ℕ
  comCap : ℕ
  sigCap : ℕ
  balCap : ℕ
  refCap : ℕ
  roundMax : ℕ
  qMax : ℕ
  piMax : ℕ
  stepMax : ℕ
  stMax : ℕ
  noteMax : ℕ

private structure ZKLoopCaps.NoteOk (caps : ZKLoopCaps)
    (note : ClientNote (List Bool) (List Bool) (List Bool) (List Bool)) : Prop where
  nf : note.nf.length ≤ caps.nfCap
  bal : (encNat note.bal).length ≤ caps.balCap
  opening : note.r.length ≤ caps.openCap
  com : note.com.length ≤ caps.comCap
  refund : (encNat note.ref).length ≤ caps.refCap
  sig : note.sig.length ≤ caps.sigCap

private structure ZKLoopCaps.HeaderOk (caps : ZKLoopCaps)
    (initPk initCtx : List Bool) (initStLen initRound idx : ℕ)
    (pk ctx st : List Bool) (round : ℕ) : Prop where
  pk : pk = initPk
  ctx : ctx = initCtx
  round : round = initRound + idx
  st : st.length ≤ initStLen + idx * caps.stepMax

private theorem ZKLoopCaps.HeaderOk.init {caps : ZKLoopCaps}
    {pk ctx st : List Bool} {initRound : ℕ} :
    caps.HeaderOk pk ctx st.length initRound 0 pk ctx st initRound :=
  ⟨rfl, rfl, (Nat.add_zero _).symm, by simp⟩

private def zkLoopCaps (k : ZKLoopConsts)
    (n ckLen pkLen ctxLen initStLen initRound nf0 open0 com0 sig0 bal0 ref0 : ℕ) :
    ZKLoopCaps :=
  let nfCap := max nf0 (k.nfL n)
  let openCap := max open0 (k.openL n)
  let comCap := max com0 (k.comL n ckLen ctxLen)
  let sigCap := max sig0 (k.sigL n pkLen comCap)
  let balCap := max bal0 (k.bndBitsL n)
  let refCap := max ref0 (k.bndBitsL n)
  let roundMax := initRound + k.cr * (n + 1) ^ k.dr
  let qMax := zkQMax pkLen ctxLen nfCap (k.bndBitsL n) comCap balCap openCap refCap sigCap
    (k.nfL n) (k.openL n)
  let piMax := zkPiMax k.cp k.dp n ckLen qMax
  let stepMax := spendStepMax k.cg k.dg n roundMax nfCap (k.bndBitsL n) comCap piMax
  let stMax := initStLen + k.cr * (n + 1) ^ k.dr * stepMax
  let noteMax := zkNoteMax nfCap balCap openCap comCap refCap sigCap
  ⟨nfCap, openCap, comCap, sigCap, balCap, refCap, roundMax, qMax, piMax, stepMax, stMax, noteMax⟩

private theorem ZKLoopCaps.NoteOk.length_le {k : ZKLoopConsts}
    {n ckLen pkLen ctxLen initStLen initRound nf0 open0 com0 sig0 bal0 ref0 : ℕ}
    {note : WordNote}
    (h : (zkLoopCaps k n ckLen pkLen ctxLen initStLen initRound nf0 open0 com0 sig0 bal0
      ref0).NoteOk note) :
    (encClientNote note).length ≤ (zkLoopCaps k n ckLen pkLen ctxLen initStLen initRound nf0
      open0 com0 sig0 bal0 ref0).noteMax := by
  obtain ⟨hnf, hbal, hopen, hcom, href, hsig⟩ := h
  dsimp only [zkLoopCaps] at hnf hbal hopen hcom href hsig ⊢
  enc_len [encClientNote_apply, zkNoteMax]

private abbrev zkChalCaps (k : ZKLoopConsts) (a : WordZKChalArgs) : ZKLoopCaps :=
  zkLoopCaps k a.n a.ck.length a.init.pk.length a.init.ctx.length a.init.st.length a.init.j
    a.init.noteAct.nf.length a.init.noteAct.r.length a.init.noteAct.com.length
    a.init.noteAct.sig.length
    (max (encNat a.init.noteAct.bal).length (encNat a.init.balOther).length)
    (max (encNat a.init.noteAct.ref).length (encNat a.init.refOther).length)

private abbrev zkPreCaps (k : ZKLoopConsts) (a : WordZKPreArgs) : ZKLoopCaps :=
  zkLoopCaps k a.n a.ck.length a.init.pk.length a.init.ctx.length a.init.st.length a.init.i
    (max a.init.note0.nf.length a.init.note1.nf.length)
    (max a.init.note0.r.length a.init.note1.r.length)
    (max a.init.note0.com.length a.init.note1.com.length)
    (max a.init.note0.sig.length a.init.note1.sig.length)
    (max (encNat a.init.note0.bal).length (encNat a.init.note1.bal).length)
    (max (encNat a.init.note0.ref).length (encNat a.init.note1.ref).length)

private theorem ZKLoopCaps.HeaderOk.round_le {k : ZKLoopConsts}
    {n ckLen initStLen initRound nf0 open0 com0 sig0 bal0 ref0 idx r round : ℕ}
    {initPk initCtx pk ctx st : List Bool}
    (h : (zkLoopCaps k n ckLen initPk.length initCtx.length initStLen initRound nf0 open0 com0 sig0
      bal0 ref0).HeaderOk initPk initCtx initStLen initRound idx pk ctx st round)
    (hidx : idx ≤ r) (hr : r ≤ k.cr * (n + 1) ^ k.dr) :
    round ≤ (zkLoopCaps k n ckLen initPk.length initCtx.length initStLen initRound nf0 open0 com0
      sig0 bal0 ref0).roundMax :=
  h.round.le.trans (Nat.add_le_add_left (hidx.trans hr) _)

private theorem ZKLoopCaps.HeaderOk.bounds_le {k : ZKLoopConsts}
    {n ckLen initStLen initRound nf0 open0 com0 sig0 bal0 ref0 idx r round : ℕ}
    {initPk initCtx pk ctx st : List Bool}
    (h : (zkLoopCaps k n ckLen initPk.length initCtx.length initStLen initRound nf0 open0 com0 sig0
      bal0 ref0).HeaderOk initPk initCtx initStLen initRound idx pk ctx st round)
    (hidx : idx ≤ r) (hr : r ≤ k.cr * (n + 1) ^ k.dr) :
    round ≤ (zkLoopCaps k n ckLen initPk.length initCtx.length initStLen initRound nf0 open0 com0
      sig0 bal0 ref0).roundMax ∧
    st.length ≤ (zkLoopCaps k n ckLen initPk.length initCtx.length initStLen initRound nf0 open0
      com0 sig0 bal0 ref0).stMax :=
  ⟨h.round_le hidx hr, h.st.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (hidx.trans hr)) _)⟩

private theorem poly_mono {c d a b : ℕ} (h : a ≤ b) : c * a ^ d ≤ c * b ^ d :=
  Nat.mul_le_mul_left c (Nat.pow_le_pow_left h d)

private theorem le_trans_poly {x c d a b : ℕ} (hx : x ≤ c * a ^ d) (h : a ≤ b) :
    x ≤ c * b ^ d :=
  hx.trans (poly_mono h)

/-- The five caps that enter the encoded state-size bounds of the two loops are polynomial-time. -/
private def ZKLoopCaps.StateBoundsPolyTime {γ : Type} (eg : γ ↪ List Bool)
    (caps : γ → ZKLoopCaps) : Prop :=
  ComputableInPolyTime (fun x => (caps x).balCap) eg encUnary ∧
  ComputableInPolyTime (fun x => (caps x).refCap) eg encUnary ∧
  ComputableInPolyTime (fun x => (caps x).roundMax) eg encUnary ∧
  ComputableInPolyTime (fun x => (caps x).stMax) eg encUnary ∧
  ComputableInPolyTime (fun x => (caps x).noteMax) eg encUnary

private theorem zkLoopCaps_poly {γ : Type} {eg : γ ↪ List Bool} (k : ZKLoopConsts)
    {n ckLen pkLen ctxLen initStLen initRound nf0 open0 com0 sig0 bal0 ref0 : γ → ℕ}
    (hn : ComputableInPolyTime n eg encUnary)
    (hck : ComputableInPolyTime ckLen eg encUnary)
    (hpk : ComputableInPolyTime pkLen eg encUnary)
    (hctx : ComputableInPolyTime ctxLen eg encUnary)
    (hst : ComputableInPolyTime initStLen eg encUnary)
    (hround0 : ComputableInPolyTime initRound eg encUnary)
    (hnf0 : ComputableInPolyTime nf0 eg encUnary)
    (hopen0 : ComputableInPolyTime open0 eg encUnary)
    (hcom0 : ComputableInPolyTime com0 eg encUnary)
    (hsig0 : ComputableInPolyTime sig0 eg encUnary)
    (hbal0 : ComputableInPolyTime bal0 eg encUnary)
    (href0 : ComputableInPolyTime ref0 eg encUnary) :
    let caps := fun x => zkLoopCaps k (n x) (ckLen x) (pkLen x) (ctxLen x) (initStLen x)
      (initRound x) (nf0 x) (open0 x) (com0 x) (sig0 x) (bal0 x) (ref0 x)
    ZKLoopCaps.StateBoundsPolyTime eg caps := by
  let nfCap x := max (nf0 x) (k.nfL (n x))
  let openCap x := max (open0 x) (k.openL (n x))
  let comCap x := max (com0 x) (k.comL (n x) (ckLen x) (ctxLen x))
  let sigCap x := max (sig0 x) (k.sigL (n x) (pkLen x) (comCap x))
  let balCap x := max (bal0 x) (k.bndBitsL (n x))
  let refCap x := max (ref0 x) (k.bndBitsL (n x))
  let roundMax x := initRound x + k.cr * (n x + 1) ^ k.dr
  let qMax x := zkQMax (pkLen x) (ctxLen x) (nfCap x) (k.bndBitsL (n x)) (comCap x) (balCap x)
    (openCap x) (refCap x) (sigCap x) (k.nfL (n x)) (k.openL (n x))
  let piMax x := zkPiMax k.cp k.dp (n x) (ckLen x) (qMax x)
  let stepMax x := spendStepMax k.cg k.dg (n x) (roundMax x) (nfCap x) (k.bndBitsL (n x))
    (comCap x) (piMax x)
  have hnfL : ComputableInPolyTime (fun x => k.nfL (n x)) eg encUnary := by
    dsimp only [ZKLoopConsts.nfL]; fun_prop
  have hopenL : ComputableInPolyTime (fun x => k.openL (n x)) eg encUnary := by
    dsimp only [ZKLoopConsts.openL]; fun_prop
  have hbndL : ComputableInPolyTime (fun x => k.bndBitsL (n x)) eg encUnary := by
    dsimp only [ZKLoopConsts.bndBitsL]; fun_prop
  have hnfCap : ComputableInPolyTime nfCap eg encUnary := by fun_prop
  have hopenCap : ComputableInPolyTime openCap eg encUnary := by fun_prop
  have hcomCap : ComputableInPolyTime comCap eg encUnary := by
    dsimp only [comCap, ZKLoopConsts.comL, zkComL]; fun_prop
  have hsigCap : ComputableInPolyTime sigCap eg encUnary := by
    dsimp only [sigCap, ZKLoopConsts.sigL, ZKLoopConsts.tagL, zkSigL, zkTagL]; fun_prop
  have hbalCap : ComputableInPolyTime balCap eg encUnary := by fun_prop
  have hrefCap : ComputableInPolyTime refCap eg encUnary := by fun_prop
  have hroundMax : ComputableInPolyTime roundMax eg encUnary := by fun_prop
  have hq : ComputableInPolyTime qMax eg encUnary := by dsimp only [qMax, zkQMax]; fun_prop
  have hpi : ComputableInPolyTime piMax eg encUnary := by dsimp only [piMax, zkPiMax]; fun_prop
  have hstep : ComputableInPolyTime stepMax eg encUnary := by
    dsimp only [stepMax, spendStepMax]; fun_prop
  have hstMax : ComputableInPolyTime (fun x => initStLen x + k.cr * (n x + 1) ^ k.dr * stepMax x)
      eg encUnary := by fun_prop
  have hnoteMax : ComputableInPolyTime
      (fun x => zkNoteMax (nfCap x) (balCap x) (openCap x) (comCap x) (refCap x) (sigCap x))
      eg encUnary := by dsimp only [zkNoteMax]; fun_prop
  exact ⟨hbalCap, hrefCap, hroundMax, hstMax, hnoteMax⟩

variable (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
  (tag : ℕ → List Bool → ℕ → List Bool) (S : WordSignatureScheme)
  (sigVerifyBound : ℕ → ℕ → ℕ) (bound : ℕ → ℕ) (proofBound : ℕ → ℕ → ℕ)
  (preRounds challengeSpends : ℕ → ℕ) (adv : WordUnlinkAdversary)

private structure ZKSpendPolyWitness where
  cnf : ℕ
  dnf : ℕ
  hnfLen : ∀ n x, x ∈ (ProbComp.eval (nfGen n)).support → x.length ≤ cnf * (n + 1) ^ dnf
  copen : ℕ
  dopen : ℕ
  hopenLen : ∀ n x, x ∈ (ProbComp.eval (Com.openSample n)).support →
    x.length ≤ copen * (n + 1) ^ dopen
  cb : ℕ
  db : ℕ
  hbLen : ∀ n, (encNat (bound n)).length ≤ cb * (n + 1) ^ db
  ceval : ℕ
  deval : ℕ
  hevalLen : ∀ n ck msg r, (Com.eval n ck msg r).length ≤
    ceval * (2 * n + 2 * ck.length + 2 * msg.length + r.length + 4) ^ deval
  ctag : ℕ
  dtag : ℕ
  htagLen : ∀ n c refund, (tag n c refund).length ≤
    ctag * (2 * n + 2 * c.length + (encNat refund).length + 3) ^ dtag
  csig : ℕ
  dsig : ℕ
  hsigLen : ∀ n L, sigVerifyBound n L ≤ csig * (2 * n + L + 2) ^ dsig
  cp : ℕ
  dp : ℕ
  hpLen : ∀ n L, proofBound n L ≤ cp * (2 * n + L + 2) ^ dp
  cg : ℕ
  dg : ℕ
  hpreGrow : ∀ n i st out, out ∈ (ProbComp.eval (adv.choosePre n i st)).support →
    (preSpendChoiceDecoder.decode out).st.length ≤ st.length + cg * (n + i + 1) ^ dg
  hfinPreGrow : ∀ n i st nf d c' pi out,
    out ∈ (ProbComp.eval (adv.finalizePre n i st nf d c' pi)).support →
      (spendRespDecoder.decode out).st.length ≤
        st.length + cg * (n + i + nf.length + (encNat d).length + c'.length + pi.length + 1) ^ dg
  hchgGrow : ∀ n j st out, out ∈ (ProbComp.eval (adv.chooseChallenge n j st)).support →
    (challengeChoiceDecoder.decode out).st.length ≤ st.length + cg * (n + j + 1) ^ dg
  hfinChgGrow : ∀ n j st nf d c' pi out,
    out ∈ (ProbComp.eval (adv.finalizeChallenge n j st nf d c' pi)).support →
      (spendRespDecoder.decode out).st.length ≤
        st.length + cg * (n + j + nf.length + (encNat d).length + c'.length + pi.length + 1) ^ dg

private def ZKSpendPolyWitness.toConsts
    {Com nfGen tag sigVerifyBound bound proofBound adv}
    (W : ZKSpendPolyWitness Com nfGen tag sigVerifyBound bound proofBound adv)
    (cr dr : ℕ) : ZKLoopConsts :=
  ⟨W.cnf, W.dnf, W.copen, W.dopen, W.cb, W.db, W.ceval, W.deval, W.ctag, W.dtag,
    W.csig, W.dsig, W.cp, W.dp, W.cg, W.dg, cr, dr⟩

section PPTCerts

variable
  (hnfGen : IsPPTOn encUnary encBits nfGen)
  (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
    encSecParamKeyBound encBits)
  (hsigVerifyPoly : ComputableInPolyTime (fun p : ℕ × ℕ => sigVerifyBound p.1 p.2)
    encNatPair encUnary)
  (hsigVerifyBound : ∀ n pk msg sig, S.verify pk msg sig = true →
    sig.length ≤ sigVerifyBound n (pk.length + msg.length))
  (hbound : ComputableInPolyTime bound encUnary encNat)
  (hproofBound : ComputableInPolyTime (fun p : ℕ × ℕ => proofBound p.1 p.2)
    encNatPair encUnary)
  (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
  (hchallengeSpends : ComputableInPolyTime challengeSpends encUnary encUnary)
  (hadv : adv.IsPPT)

include hnfGen htag hsigVerifyPoly hbound hproofBound hadv in
private theorem exists_zkSpendPolyWitness :
    Nonempty (ZKSpendPolyWitness Com nfGen tag sigVerifyBound bound proofBound adv) := by
  obtain ⟨cnf, dnf, hnfLen⟩ := hnfGen.length_le
  obtain ⟨copen, dopen, hopenLen⟩ := Com.openSample_ppt.length_le
  obtain ⟨cb, db, hbLen⟩ := hbound.polyBounded_length.exists_le
  obtain ⟨ceval, deval, hevalLen⟩ := Com.eval_polyTime.polyBounded_length.exists_le
  obtain ⟨ctag, dtag, htagLen⟩ := htag.polyBounded_length.exists_le
  obtain ⟨csig, dsig, hsigLen⟩ := hsigVerifyPoly.polyBounded_length.exists_le
  obtain ⟨cp, dp, hpLen⟩ := hproofBound.polyBounded_length.exists_le
  obtain ⟨cg, dg, hpreGrow, hfinPreGrow, hchgGrow, hfinChgGrow⟩ := hadv.exists_state_growth
  simp only [Prod.forall, encNatPair, encBits_apply, encUnary_apply, List.length_replicate,
    length_encProd] at hnfLen hopenLen hbLen hevalLen htagLen hsigLen hpLen
  exact ⟨⟨cnf, dnf, hnfLen, copen, dopen, hopenLen, cb, db, hbLen,
    ceval, deval, fun n ck msg r => le_trans_poly (hevalLen n ck msg r) (by omega),
    ctag, dtag, fun n c ref => le_trans_poly (htagLen n c ref) (by omega),
    csig, dsig, fun n L => le_trans_poly (hsigLen n L) (by omega),
    cp, dp, fun n L => le_trans_poly (hpLen n L) (by omega),
    cg, dg, hpreGrow, hfinPreGrow, hchgGrow, hfinChgGrow⟩⟩

private theorem zkSpend_step_noteOk_and_st_bounds
    {Com : WordOpeningCommitment} {nfGen : ℕ → ProbComp (List Bool)}
    {tag : ℕ → List Bool → ℕ → List Bool} {S : WordSignatureScheme}
    {sigVerifyBound : ℕ → ℕ → ℕ} {bound : ℕ → ℕ} {proofBound : ℕ → ℕ → ℕ}
    {adv : WordUnlinkAdversary}
    (W : ZKSpendPolyWitness Com nfGen tag sigVerifyBound bound proofBound adv)
    (hsigVerifyBound : ∀ n pk msg sig, S.verify pk msg sig = true →
      sig.length ≤ sigVerifyBound n (pk.length + msg.length))
    {cr dr n initStLen initRound nf0 open0 com0 sig0 bal0 ref0
      roundIdx idx refund debit : ℕ}
    {ck pk ctx initPk initCtx nfPrime rPrime pi st choiceSt respSt sig : List Bool}
    {note : WordNote}
    (hhead : (zkLoopCaps (W.toConsts cr dr) n ck.length initPk.length initCtx.length initStLen
      initRound nf0 open0 com0 sig0 bal0 ref0).HeaderOk initPk initCtx initStLen initRound
      idx pk ctx st roundIdx)
    (hnote : (zkLoopCaps (W.toConsts cr dr) n ck.length initPk.length initCtx.length initStLen
      initRound nf0 open0 com0 sig0 bal0 ref0).NoteOk note)
    (hnfP : nfPrime ∈ (ProbComp.eval (nfGen n)).support)
    (hrP : rPrime ∈ (ProbComp.eval (Com.openSample n)).support)
    (hadm : spendAdmissible (bound n) note.bal note.ref debit = true)
    (href_lt : refund < bound n)
    (hver : S.verify pk (tag n (Com.eval n ck
      (encCommitMsg ⟨nfPrime, ctx, note.bal + note.ref - debit⟩) rPrime) refund) sig = true)
    (hidx_le : idx ≤ cr * (n + 1) ^ dr)
    (hqpi : some pi ∈ (queryProofWord proofBound n ck
      (.spend ⟨pk, ctx, note.nf, debit,
        Com.eval n ck (encCommitMsg ⟨nfPrime, ctx, note.bal + note.ref - debit⟩) rPrime⟩)
      (.spend ⟨note.bal, note.r, note.ref, note.sig, nfPrime,
        note.bal + note.ref - debit, rPrime⟩)).support)
    (hchg : choiceSt.length ≤ st.length + W.cg * (n + roundIdx + 1) ^ W.dg)
    (hfin : respSt.length ≤ choiceSt.length +
      W.cg * (n + roundIdx + note.nf.length + (encNat debit).length +
        (Com.eval n ck (encCommitMsg ⟨nfPrime, ctx, note.bal + note.ref - debit⟩) rPrime).length +
        pi.length + 1) ^ W.dg) :
    let k := W.toConsts cr dr
    let caps := zkLoopCaps k n ck.length initPk.length initCtx.length initStLen initRound
      nf0 open0 com0 sig0 bal0 ref0
    let cPrime := Com.eval n ck (encCommitMsg ⟨nfPrime, ctx, note.bal + note.ref - debit⟩) rPrime
    caps.NoteOk ⟨nfPrime, note.bal + note.ref - debit, rPrime, cPrime, refund, sig⟩ ∧
    caps.HeaderOk initPk initCtx initStLen initRound (idx + 1) pk ctx respSt (roundIdx + 1) := by
  let k := W.toConsts cr dr
  let caps := zkLoopCaps k n ck.length initPk.length initCtx.length initStLen initRound
    nf0 open0 com0 sig0 bal0 ref0
  let tPrime := note.bal + note.ref - debit
  let cPrime := Com.eval n ck (encCommitMsg ⟨nfPrime, ctx, tPrime⟩) rPrime
  have hround_c : roundIdx ≤ caps.roundMax := hhead.round_le le_rfl hidx_le
  obtain ⟨hpk, hctx, hroundEq, hst_c⟩ :
      caps.HeaderOk initPk initCtx initStLen initRound idx pk ctx st roundIdx := hhead
  have hpkLen : pk.length = initPk.length := congrArg List.length hpk
  have hctxLen : ctx.length = initCtx.length := congrArg List.length hctx
  obtain ⟨hnf_c, hbal_c, hopen_c, -, href_c, hnoteSig_c⟩ : caps.NoteOk note := hnote
  have hnfP_raw := W.hnfLen n nfPrime hnfP
  have hrP_raw := W.hopenLen n rPrime hrP
  have htP : (encNat tPrime).length ≤ W.cb * (n + 1) ^ W.db :=
    (length_encNat_mono (of_decide_eq_true hadm).2.2.le).trans (W.hbLen n)
  have hdeb := (length_encNat_mono (of_decide_eq_true hadm).1.le).trans (W.hbLen n)
  have hrefB := (length_encNat_mono href_lt.le).trans (W.hbLen n)
  have hm := length_encCommitMsg_le nfPrime ctx tPrime
  have hcP : cPrime.length ≤ k.comL n ck.length initCtx.length :=
    le_trans_poly (W.hevalLen n ck _ rPrime) (by
      dsimp only [k, ZKLoopConsts.comL, zkComL, ZKLoopConsts.nfL, ZKLoopConsts.openL,
        ZKLoopConsts.bndBitsL, ZKSpendPolyWitness.toConsts]; omega)
  have hcP_c : cPrime.length ≤ caps.comCap := hcP.trans (le_max_right _ _)
  have htagL : (tag n cPrime refund).length ≤ k.tagL n caps.comCap :=
    le_trans_poly (W.htagLen n cPrime refund) (by
      dsimp only [k, ZKLoopConsts.tagL, zkTagL, ZKLoopConsts.bndBitsL,
        ZKSpendPolyWitness.toConsts]; omega)
  have hsigL : sig.length ≤ k.sigL n initPk.length caps.comCap :=
    le_trans_poly ((hsigVerifyBound n pk _ sig hver).trans
      (W.hsigLen n (pk.length + (tag n cPrime refund).length))) (by omega)
  let q : ProofQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
    ⟨.spend ⟨pk, ctx, note.nf, debit, cPrime⟩,
      .spend ⟨note.bal, note.r, note.ref, note.sig, nfPrime, tPrime, rPrime⟩⟩
  have hq : (encProofQuery q).length ≤ caps.qMax := by
    have hq0 := length_encProofQuery_le pk ctx note.nf debit cPrime note.bal note.r note.ref
      note.sig nfPrime tPrime rPrime
    change (encProofQuery q).length ≤ zkQMax initPk.length initCtx.length caps.nfCap
      (W.cb * (n + 1) ^ W.db) caps.comCap caps.balCap caps.openCap caps.refCap caps.sigCap
      (W.cnf * (n + 1) ^ W.dnf) (W.copen * (n + 1) ^ W.dopen)
    dsimp only [q, zkQMax]; omega
  have hpiL : pi.length ≤ caps.piMax := by
    change pi.length ≤ zkPiMax W.cp W.dp n ck.length caps.qMax
    exact (mem_support_queryProofWord_length_le proofBound n ck q.stmt q.wit pi hqpi).trans
      (Nat.add_le_add_left (le_trans_poly (W.hpLen n (ck.length + (encProofQuery q).length))
        (by omega)) 1)
  have hgrow1 : choiceSt.length ≤ st.length + W.cg * (n + caps.roundMax + 1) ^ W.dg :=
    hchg.trans (Nat.add_le_add_left (poly_mono (by omega)) _)
  have hgrow2 : respSt.length ≤ choiceSt.length + W.cg * (n + caps.roundMax + caps.nfCap +
      W.cb * (n + 1) ^ W.db + caps.comCap + caps.piMax + 1) ^ W.dg :=
    (show respSt.length ≤ choiceSt.length + W.cg * (n + roundIdx + note.nf.length +
      (encNat debit).length + cPrime.length + pi.length + 1) ^ W.dg from hfin).trans
      (Nat.add_le_add_left (poly_mono (by omega)) _)
  refine ⟨⟨hnfP_raw.trans (le_max_right _ _), htP.trans (le_max_right _ _),
    hrP_raw.trans (le_max_right _ _), hcP_c, hrefB.trans (le_max_right _ _),
    hsigL.trans (le_max_right _ _)⟩, ⟨hpk, hctx, by omega, ?_⟩⟩
  have hstep : respSt.length ≤ st.length + caps.stepMax := by
    change respSt.length ≤ st.length + spendStepMax W.cg W.dg n caps.roundMax caps.nfCap
      (W.cb * (n + 1) ^ W.db) caps.comCap caps.piMax
    dsimp only [spendStepMax]; omega
  exact (hstep.trans (Nat.add_le_add_right hst_c _)).trans_eq (by ring)

private theorem mem_support_zkSpendStep_some {State Choice : Type}
    (n : ℕ) (ck pk ctx : List Bool)
    (chooseComp : ProbComp (List Bool)) (decode : List Bool → Choice)
    (guard : Choice → Bool) (noteSel : Choice → WordNote) (debit : Choice → ℕ)
    (finComp : Choice → List Bool → List Bool → ProbComp (List Bool))
    (mkNext : Choice → WordNote → List Bool → State)
    {prog : FunctionOracleComp Unit (Option State)} {nextSt : State}
    (hstep : some nextSt ∈ prog.support)
    (hprog : prog = zkSpendStepBody Com nfGen tag S bound proofBound n ck pk ctx
      chooseComp decode guard noteSel debit finComp mkNext) :
    ∃ rawChoice nfPrime rPrime pi rawResp,
      let choice := decode rawChoice
      let note := noteSel choice
      let d := debit choice
      let tPrime := note.bal + note.ref - d
      let cPrime := Com.eval n ck (encCommitMsg ⟨nfPrime, ctx, tPrime⟩) rPrime
      let resp := spendRespDecoder.decode rawResp
      rawChoice ∈ (ProbComp.eval chooseComp).support ∧
      guard choice = true ∧
      nfPrime ∈ (ProbComp.eval (nfGen n)).support ∧
      rPrime ∈ (ProbComp.eval (Com.openSample n)).support ∧
      some pi ∈ (queryProofWord proofBound n ck
        (.spend ⟨pk, ctx, note.nf, d, cPrime⟩)
        (.spend ⟨note.bal, note.r, note.ref, note.sig, nfPrime, tPrime, rPrime⟩)).support ∧
      rawResp ∈ (ProbComp.eval (finComp choice cPrime pi)).support ∧
      resp.refund < bound n ∧
      S.verify pk (tag n cPrime resp.refund) resp.sig = true ∧
      nextSt = mkNext choice
        ⟨nfPrime, tPrime, rPrime, cPrime, resp.refund, resp.sig⟩ resp.st := by
  subst hprog
  simp only [zkSpendStepBody, OracleComp.supportWith_bind, Set.mem_iUnion, exists_prop] at hstep
  rcases hstep with ⟨rawChoice, hrawChoice, hrest⟩
  cases hguard : guard (decode rawChoice) with
  | false =>
    simp only [hguard, Bool.not_false, ↓reduceIte, OracleComp.supportWith_pure,
      Set.mem_singleton_iff, reduceCtorEq] at hrest
  | true =>
    simp only [hguard, Bool.not_true, Bool.false_eq_true, ↓reduceIte, zkSpendAfterOpen,
      OracleComp.supportWith_bind, Set.mem_iUnion, exists_prop] at hrest
    rcases hrest with ⟨nfPrime, hnfP, rPrime, hrP, pi?, hpi?, hfin⟩
    cases pi? with
    | none =>
      simp only [OracleComp.supportWith_pure, Set.mem_singleton_iff, reduceCtorEq] at hfin
    | some pi =>
      simp only [OracleComp.supportWith_bind, Set.mem_iUnion, exists_prop] at hfin
      rcases hfin with ⟨rawResp, hrawResp, hout⟩
      let choice := decode rawChoice
      let cPrime := Com.eval n ck
        (encCommitMsg ⟨nfPrime, ctx, (noteSel choice).bal + (noteSel choice).ref -
          debit choice⟩) rPrime
      let resp := spendRespDecoder.decode rawResp
      by_cases hok : resp.refund < bound n && S.verify pk (tag n cPrime resp.refund) resp.sig
      · dsimp only [choice, cPrime, resp] at hok hout
        simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          OracleComp.supportWith_pure, Set.mem_singleton_iff, Option.some.injEq] at hout
        have hok' := (Bool.and_eq_true _ _).mp hok
        exact ⟨rawChoice, nfPrime, rPrime, pi, rawResp, by simpa using hrawChoice, hguard,
          by simpa using hnfP, by simpa using hrP, hpi?, by simpa using hrawResp,
          of_decide_eq_true hok'.1, hok'.2, hout⟩
      · dsimp only [choice, cPrime, resp] at hok hout
        simp only [hok, Bool.not_false, ↓reduceIte, OracleComp.supportWith_pure,
          Set.mem_singleton_iff, reduceCtorEq] at hout

include hnfGen htag hsigVerifyPoly hbound hproofBound hadv in
private theorem isOraclePPTOn_zkLoopWord {Args State : Type}
    {encArgs : Args ↪ List Bool} {encState : State ↪ List Bool}
    {nFn : Args → ℕ} {ckFn : Args → List Bool} {rounds : ℕ → ℕ} {init : Args → State}
    {stepBody : ℕ → List Bool → State → FunctionOracleComp Unit (Option State)}
    {stepWord : Args → Option State → FunctionOracleComp Unit (Option State)}
    {finish : Args → State → FunctionOracleComp Unit Bool}
    {tailWord : Args → Option State → FunctionOracleComp Unit Bool}
    (hn : ComputableInPolyTime nFn encArgs encUnary)
    (hck : ComputableInPolyTime ckFn encArgs encBits)
    (hrounds : ComputableInPolyTime rounds encUnary encUnary)
    (hinit : ComputableInPolyTime init encArgs encState)
    (hstepBody : IsOraclePPTOn (encProd encParamInput encState) (encSilentOption encState)
      (fun p => stepBody p.1.1 p.1.2 p.2))
    (hstepNone : ∀ a, stepWord a none = pure none)
    (hstepSome : ∀ a s, stepWord a (some s) = stepBody (nFn a) (ckFn a) s)
    (hfinish : IsOraclePPTOn (encProd encArgs encState) encBool (fun p => finish p.1 p.2))
    (htailNone : ∀ a, tailWord a none = pure false)
    (htailSome : ∀ a s, tailWord a (some s) = finish a s)
    (capsOf : ZKLoopConsts → Args → ZKLoopCaps)
    (hcapsPoly : ∀ k, ZKLoopCaps.StateBoundsPolyTime encArgs (capsOf k))
    (stateSizeOf : (Args → ZKLoopCaps) → Args → ℕ)
    (hsizePoly : ∀ caps, ZKLoopCaps.StateBoundsPolyTime encArgs caps →
      ComputableInPolyTime (stateSizeOf caps) encArgs encUnary)
    (stateInv : ∀ (_W : ZKSpendPolyWitness Com nfGen tag sigVerifyBound bound proofBound adv)
      (_cr _dr : ℕ), Args → ℕ → State → Prop)
    (hbase : ∀ W cr dr a, stateInv W cr dr a 0 (init a))
    (hpres : ∀ W cr dr, (∀ m, rounds m ≤ cr * (m + 1) ^ dr) →
      ∀ a idx s, idx < rounds (nFn a) → stateInv W cr dr a idx s →
      ∀ nextSt, some nextSt ∈ (stepBody (nFn a) (ckFn a) s).support →
        stateInv W cr dr a (idx + 1) nextSt)
    (hboundSt : ∀ W cr dr, (∀ m, rounds m ≤ cr * (m + 1) ^ dr) →
      ∀ a idx s, idx ≤ rounds (nFn a) → stateInv W cr dr a idx s →
      (encState s).length ≤ stateSizeOf (capsOf (W.toConsts cr dr)) a) :
    IsOraclePPTOn encArgs encBool (fun a => do
      let res? ← OracleComp.iterate (rounds (nFn a)) (stepWord a) (some (init a))
      tailWord a res?) := by
  obtain ⟨W⟩ := exists_zkSpendPolyWitness Com nfGen tag sigVerifyBound bound proofBound adv
    hnfGen htag hsigVerifyPoly hbound hproofBound hadv
  obtain ⟨cr, dr, hrLen⟩ := hrounds.polyBounded_length.exists_le
  simp only [encUnary_apply, List.length_replicate] at hrLen
  let caps := capsOf (W.toConsts cr dr)
  let stateSize : Args → ℕ := fun a => stateSizeOf caps a + 1
  let inv : Args → ℕ → Option State → Prop := fun a idx s? =>
    Option.elim s? True (stateInv W cr dr a idx)
  have hstep : IsOraclePPTOn (encProd encArgs (encSilentOption encState))
      (encSilentOption encState) (fun p => stepWord p.1 p.2) :=
    IsOraclePPTOn.of_option_snd
      ((by fun_prop : IsOraclePPTOn encArgs (encSilentOption encState) fun _ => pure none).of_eq
        fun a => (hstepNone a).symm)
      ((hstepBody.preprocess (input := encProd encArgs encState)
        (prepare := fun p : Args × State => ((nFn p.1, ckFn p.1), p.2)) (by fun_prop)).of_eq
        fun p => (hstepSome p.1 p.2).symm)
  have hpresOpt : ∀ a idx st?, idx < rounds (nFn a) → inv a idx st? →
      ∀ next, next ∈ (stepWord a st?).support → inv a (idx + 1) next := by
    rintro a idx (_ | s) hi hs (_ | nextSt) hnext
    · trivial
    · rw [hstepNone] at hnext
      simp only [OracleComp.supportWith_pure, Set.mem_singleton_iff, reduceCtorEq] at hnext
    · trivial
    · rw [hstepSome] at hnext
      exact hpres W cr dr hrLen a idx s hi hs nextSt hnext
  have hsize : PolyBounded (fun a => (encArgs a).length) stateSize :=
    ComputableInPolyTime.polyBounded (input := encArgs) (by
      have := hsizePoly caps (hcapsPoly (W.toConsts cr dr))
      dsimp only [stateSize]
      fun_prop)
  have hboundOpt : ∀ a idx st?, idx ≤ rounds (nFn a) → inv a idx st? →
      (encSilentOption encState st?).length ≤ stateSize a := by
    rintro a idx (_ | s) hidx hs
    · simp [encSilentOption_none]
    · simpa [encSilentOption_some, stateSize] using
        Nat.add_le_add_right (hboundSt W cr dr hrLen a idx s hidx hs) 1
  have hloop := (IsOraclePPTOn.iterateWith_spec (initial := fun a => some (init a))
    (by fun_prop) (by fun_prop) hstep inv (hbase W cr dr) hpresOpt hsize hboundOpt).1
  exact hloop.bind_with (IsOraclePPTOn.of_option_snd
    ((by fun_prop : IsOraclePPTOn encArgs encBool fun _ => pure false).of_eq
      fun a => (htailNone a).symm)
    (hfinish.of_eq fun p => (htailSome p.1 p.2).symm))

include htag hbound hproofBound hadv in
private theorem isOraclePPTOn_chalStepAfterOpen :
    IsOraclePPTOn encWordChalCtx (encSilentOption encWordZKChalState)
      (chalStepAfterOpen tag S bound proofBound adv) := by
  unfold chalStepAfterOpen zkSpendAfterOpen
  refine IsOraclePPTOn.bind_with
    (isOraclePPTOn_queryProofWord hproofBound (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop)) ?_
  have := hadv.finalizeChallenge
  option_match_to_elim
  fun_prop

include hnfGen htag hbound hproofBound hadv in
private theorem isOraclePPTOn_chalLoopStepBody :
    IsOraclePPTOn (encProd encParamInput encWordZKChalState) (encSilentOption encWordZKChalState)
      (fun p => chalLoopStepBody Com nfGen tag S bound proofBound adv p.1.1 p.1.2 p.2) := by
  have hafter := isOraclePPTOn_chalStepAfterOpen tag S bound proofBound adv htag hbound
    hproofBound hadv
  have := hadv.chooseChallenge
  have := Com.openSample_ppt
  unfold chalLoopStepBody
  dsimp only
  fun_prop

include hnfGen htag hsigVerifyPoly hsigVerifyBound hbound hproofBound hchallengeSpends hadv in
private theorem isOraclePPTOn_runChalLoopWord :
    IsOraclePPTOn encWordZKChalArgs encBool
      (runChalLoopWord Com nfGen tag S bound proofBound challengeSpends adv) := by
  unfold runChalLoopWord
  refine isOraclePPTOn_zkLoopWord (encArgs := encWordZKChalArgs) (encState := encWordZKChalState)
    (nFn := fun a => a.n) (ckFn := fun a => a.ck) (init := fun a => a.init)
    (stepBody := chalLoopStepBody Com nfGen tag S bound proofBound adv)
    (stepWord := fun a => chalLoopStepWord Com nfGen tag S bound proofBound adv a.n a.ck)
    (finish := fun a cs => ProbOracleComp.sample (adv.guess a.n cs.st))
    Com nfGen tag sigVerifyBound bound proofBound adv
    hnfGen htag hsigVerifyPoly hbound hproofBound hadv (by fun_prop) (by fun_prop)
    hchallengeSpends (by fun_prop)
    (isOraclePPTOn_chalLoopStepBody Com nfGen tag S bound proofBound adv
      hnfGen htag hbound hproofBound hadv)
    (fun _ => rfl) (fun _ _ => rfl) (by have := hadv.guess; fun_prop)
    (fun _ => rfl) (fun _ _ => rfl) zkChalCaps
    (fun k => by refine zkLoopCaps_poly k ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> fun_prop)
    (fun caps a => 2 * a.init.pk.length + 2 * a.init.ctx.length + 2 * (caps a).noteMax +
      2 * (caps a).balCap + 2 * (caps a).refCap + 2 * (caps a).stMax + (caps a).roundMax + 6)
    (fun caps ⟨hbalCap, hrefCap, hroundMax, hstMax, hnoteMax⟩ => by fun_prop)
    (fun W cr dr a idx cs =>
      let caps := zkChalCaps (W.toConsts cr dr) a
      caps.HeaderOk a.init.pk a.init.ctx a.init.st.length a.init.j idx cs.pk cs.ctx cs.st cs.j ∧
      caps.NoteOk cs.noteAct ∧
      (encNat cs.balOther).length ≤ caps.balCap ∧ (encNat cs.refOther).length ≤ caps.refCap)
    ?_ ?_ ?_
  · intro _ _ _ _
    refine ⟨.init, ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_left _ _), le_max_left _ _,
      le_max_left _ _, (le_max_left _ _).trans (le_max_left _ _), le_max_left _ _⟩, ?_, ?_⟩
    all_goals exact (le_max_right _ _).trans (le_max_left _ _)
  · rintro W cr dr hcLen a idx cs hi ⟨hhead, hnote, _, _⟩ nextSt hnext
    obtain ⟨rawChoice, nfPrime, rPrime, pi, rawResp, hrawChoice, hadm, hnfP, hrP, hpi?,
      hrawR, href_lt, hver, rfl⟩ :=
      mem_support_zkSpendStep_some Com nfGen tag S bound proofBound a.n a.ck cs.pk cs.ctx
        (adv.chooseChallenge a.n cs.j cs.st) challengeChoiceDecoder.decode
        (fun c => spendAdmissible (bound a.n) cs.noteAct.bal cs.noteAct.ref c.debit &&
          spendAdmissible (bound a.n) cs.balOther cs.refOther c.debit)
        (fun _ => cs.noteAct) (fun c => c.debit)
        (fun c cPrime => adv.finalizeChallenge a.n cs.j c.st cs.noteAct.nf c.debit cPrime)
        (fun c note st => ⟨cs.pk, cs.ctx, note,
          cs.balOther + cs.refOther - c.debit, note.ref, st, cs.j + 1⟩)
        hnext rfl
    have hadmAct := (Bool.and_eq_true _ _).mp hadm
    have hbnd_balO :=
      (length_encNat_mono (of_decide_eq_true hadmAct.2).2.2.le).trans (W.hbLen a.n)
    obtain ⟨hnoteNext, hhead'⟩ := zkSpend_step_noteOk_and_st_bounds W hsigVerifyBound hhead hnote
      hnfP hrP hadmAct.1 href_lt hver (hi.le.trans (hcLen a.n)) hpi?
      (W.hchgGrow a.n cs.j cs.st rawChoice hrawChoice)
      (W.hfinChgGrow a.n cs.j _ cs.noteAct.nf _ _ pi rawResp hrawR)
    exact ⟨hhead', hnoteNext, hbnd_balO.trans (le_max_right _ _), hnoteNext.refund⟩
  · rintro W cr dr hcLen a idx cs hidx ⟨hhead, hnote, hbalO, hrefO⟩
    have ⟨_, _⟩ := hhead.bounds_le hidx (hcLen a.n)
    have := hnote.length_le
    dsimp only [zkChalCaps] at hbalO hrefO
    enc_len [encWordZKChalState_apply, zkChalCaps, hhead.pk, hhead.ctx]

include htag hbound hproofBound hadv in
private theorem isOraclePPTOn_preStepAfterOpen :
    IsOraclePPTOn encWordPreCtx (encSilentOption encWordZKPreState)
      (preStepAfterOpen tag S bound proofBound adv) := by
  unfold preStepAfterOpen zkSpendAfterOpen
  refine IsOraclePPTOn.bind_with
    (isOraclePPTOn_queryProofWord hproofBound (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop)) ?_
  have := hadv.finalizePre
  option_match_to_elim
  fun_prop

include hnfGen htag hbound hproofBound hadv in
private theorem isOraclePPTOn_preLoopStepBody :
    IsOraclePPTOn (encProd encParamInput encWordZKPreState) (encSilentOption encWordZKPreState)
      (fun p => preLoopStepBody Com nfGen tag S bound proofBound adv p.1.1 p.1.2 p.2) := by
  have hafter := isOraclePPTOn_preStepAfterOpen tag S bound proofBound adv htag hbound
    hproofBound hadv
  have := hadv.choosePre
  have := Com.openSample_ppt
  unfold preLoopStepBody
  dsimp only
  fun_prop

include hnfGen htag hsigVerifyPoly hsigVerifyBound hbound hproofBound hpreRounds
  hchallengeSpends hadv in
private theorem isOraclePPTOn_runPreAndChalLoopWord :
    IsOraclePPTOn encWordZKPreArgs encBool
      (runPreAndChalLoopWord Com nfGen tag S bound proofBound preRounds challengeSpends adv) := by
  have hchal := isOraclePPTOn_runChalLoopWord Com nfGen tag S sigVerifyBound bound proofBound
    challengeSpends adv hnfGen htag hsigVerifyPoly hsigVerifyBound hbound hproofBound
    hchallengeSpends hadv
  unfold runPreAndChalLoopWord
  refine isOraclePPTOn_zkLoopWord (encArgs := encWordZKPreArgs) (encState := encWordZKPreState)
    (nFn := fun a => a.n) (ckFn := fun a => a.ck) (init := fun a => a.init)
    (stepBody := preLoopStepBody Com nfGen tag S bound proofBound adv)
    (stepWord := fun a => preLoopStepWord Com nfGen tag S bound proofBound adv a.n a.ck)
    (finish := fun a ps => runChalLoopWord Com nfGen tag S bound proofBound challengeSpends adv
      ⟨a.n, a.ck, ps.challengeState a.b⟩)
    Com nfGen tag sigVerifyBound bound proofBound adv
    hnfGen htag hsigVerifyPoly hbound hproofBound hadv (by fun_prop) (by fun_prop)
    hpreRounds (by fun_prop)
    (isOraclePPTOn_preLoopStepBody Com nfGen tag S bound proofBound adv
      hnfGen htag hbound hproofBound hadv)
    (fun _ => rfl) (fun _ _ => rfl)
    (by dsimp only [WordZKPreState.challengeState]; fun_prop)
    (fun _ => rfl) (fun _ _ => rfl) zkPreCaps
    (fun k => by refine zkLoopCaps_poly k ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> fun_prop)
    (fun caps a => 2 * a.init.pk.length + 2 * a.init.ctx.length + 4 * (caps a).noteMax +
      2 * (caps a).stMax + (caps a).roundMax + 5)
    (fun caps ⟨_, _, hroundMax, hstMax, hnoteMax⟩ => by fun_prop)
    (fun W cr dr a idx ps =>
      let caps := zkPreCaps (W.toConsts cr dr) a
      caps.HeaderOk a.init.pk a.init.ctx a.init.st.length a.init.i idx ps.pk ps.ctx ps.st ps.i ∧
      caps.NoteOk ps.note0 ∧ caps.NoteOk ps.note1)
    ?_ ?_ ?_
  · intro _ _ _ _
    have hL {x y z : ℕ} : x ≤ max (max x y) z := (le_max_left _ _).trans (le_max_left _ _)
    have hR {x y z : ℕ} : y ≤ max (max x y) z := (le_max_right _ _).trans (le_max_left _ _)
    exact ⟨.init, ⟨hL, hL, hL, hL, hL, hL⟩, ⟨hR, hR, hR, hR, hR, hR⟩⟩
  · rintro W cr dr hrLen a idx ps hi ⟨hhead, hnote0, hnote1⟩ nextSt hnext
    let sel (c : PreSpendChoice (List Bool)) := if c.client then ps.note1 else ps.note0
    obtain ⟨rawChoice, nfPrime, rPrime, pi, rawResp, hrawChoice, hadm, hnfP, hrP, hpi?,
      hrawR, href_lt, hver, rfl⟩ :=
      mem_support_zkSpendStep_some Com nfGen tag S bound proofBound a.n a.ck ps.pk ps.ctx
        (adv.choosePre a.n ps.i ps.st) preSpendChoiceDecoder.decode
        (fun c => spendAdmissible (bound a.n) (sel c).bal (sel c).ref c.debit) sel
        (fun c => c.debit)
        (fun c cPrime => adv.finalizePre a.n ps.i c.st (sel c).nf c.debit cPrime)
        (fun c note st => ⟨ps.pk, ps.ctx, if c.client then ps.note0 else note,
          if c.client then note else ps.note1, st, ps.i + 1⟩)
        hnext rfl
    let choice := preSpendChoiceDecoder.decode rawChoice
    have hnoteSel : (zkPreCaps (W.toConsts cr dr) a).NoteOk (sel choice) :=
      if h : choice.client = true then by simpa only [sel, h, ↓reduceIte] using hnote1
      else by simpa only [sel, h, Bool.false_eq_true, ↓reduceIte] using hnote0
    obtain ⟨hnoteU, hhead'⟩ := zkSpend_step_noteOk_and_st_bounds W hsigVerifyBound hhead hnoteSel
      hnfP hrP hadm href_lt hver (hi.le.trans (hrLen a.n)) hpi?
      (W.hpreGrow a.n ps.i ps.st rawChoice hrawChoice)
      (W.hfinPreGrow a.n ps.i _ _ _ _ pi rawResp hrawR)
    cases hcl : choice.client
    · exact ⟨hhead', by simpa only [sel, choice, hcl, Bool.false_eq_true, ↓reduceIte] using hnoteU,
        hnote1⟩
    · exact ⟨hhead', hnote0, by simpa only [sel, choice, hcl, ↓reduceIte] using hnoteU⟩
  · rintro W cr dr hrLen a idx ps hidx ⟨hhead, hnote0, hnote1⟩
    have ⟨_, _⟩ := hhead.bounds_le hidx (hrLen a.n)
    have := hnote0.length_le
    have := hnote1.length_le
    enc_len [encWordZKPreState_apply, zkPreCaps, hhead.pk, hhead.ctx]

include hnfGen hproofBound in
private theorem isOraclePPTOn_issueProofStage {α : Type} {encIn : α ↪ List Bool}
    {nFn : α → ℕ} {ckFn ctxFn : α → List Bool} {tFn : α → ℕ}
    {tail : α → List Bool → List Bool → Option (List Bool) → FunctionOracleComp Unit Bool}
    {cont : α → List Bool → List Bool → List Bool → FunctionOracleComp Unit Bool}
    (hn : ComputableInPolyTime nFn encIn encUnary)
    (hck : ComputableInPolyTime ckFn encIn encBits)
    (hctx : ComputableInPolyTime ctxFn encIn encBits)
    (ht : ComputableInPolyTime tFn encIn encNat)
    (htailNone : ∀ a nf r, tail a nf r none = pure false)
    (htailSome : ∀ a nf r pi, tail a nf r (some pi) = cont a nf r pi)
    (hcont : IsOraclePPTOn
      (encProd (encProd (encProd encIn encBits) encBits) encBits) encBool
      (fun p => cont p.1.1.1 p.1.1.2 p.1.2 p.2)) :
    IsOraclePPTOn encIn encBool (fun a => do
      let nf ← ProbOracleComp.sample (nfGen (nFn a))
      let r ← ProbOracleComp.sample (Com.openSample (nFn a))
      let pi? ← queryProofWord proofBound (nFn a) (ckFn a)
        (.issue ⟨ctxFn a, Com.eval (nFn a) (ckFn a) (encCommitMsg ⟨nf, ctxFn a, tFn a⟩) r, tFn a⟩)
        (.issue ⟨nf, r⟩)
      tail a nf r pi?) := by
  have := Com.openSample_ppt
  refine IsOraclePPTOn.bind_with (middle := encBits) (by fun_prop) ?_
  refine IsOraclePPTOn.bind_with (middle := encBits) (by fun_prop) ?_
  refine IsOraclePPTOn.bind_with
    (isOraclePPTOn_queryProofWord hproofBound (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop)) ?_
  exact IsOraclePPTOn.of_option_snd
    ((by fun_prop : IsOraclePPTOn (encProd (encProd encIn encBits) encBits) encBool
      fun _ => pure false).of_eq fun p => (htailNone p.1.1 p.1.2 p.2).symm)
    (hcont.of_eq fun p => (htailSome p.1.1.1 p.1.1.2 p.1.2 p.2).symm)

include hnfGen htag hsigVerifyPoly hsigVerifyBound hbound hproofBound hpreRounds
  hchallengeSpends hadv in
private theorem isOraclePPTOn_zkAfterPi1Word :
    IsOraclePPTOn encWordZKPi1Ctx encBool
      (zkAfterPi1Word Com nfGen tag S bound proofBound preRounds challengeSpends adv) := by
  have hloop := isOraclePPTOn_runPreAndChalLoopWord Com nfGen tag S sigVerifyBound bound proofBound
    preRounds challengeSpends adv hnfGen htag hsigVerifyPoly hsigVerifyBound hbound hproofBound
    hpreRounds hchallengeSpends hadv
  have := hadv.issue
  unfold zkAfterPi1Word
  dsimp only
  fun_prop

include hnfGen htag hsigVerifyPoly hsigVerifyBound hbound hproofBound hpreRounds
  hchallengeSpends hadv in
private theorem isOraclePPTOn_zkAfterPi0Word :
    IsOraclePPTOn encWordZKPi0Ctx encBool
      (zkAfterPi0Word Com nfGen tag S bound proofBound preRounds challengeSpends adv) := by
  unfold zkAfterPi0Word
  exact isOraclePPTOn_issueProofStage Com nfGen proofBound hnfGen hproofBound
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (by
      have := isOraclePPTOn_zkAfterPi1Word Com nfGen tag S sigVerifyBound bound proofBound
        preRounds challengeSpends adv hnfGen htag hsigVerifyPoly hsigVerifyBound hbound hproofBound
        hpreRounds hchallengeSpends hadv
      fun_prop)

include hnfGen htag hsigVerifyPoly hsigVerifyBound hbound hproofBound hpreRounds
  hchallengeSpends hadv in
private theorem isOraclePPTOn_zkInnerWord :
    IsOraclePPTOn (encProd encParamInput encBool) encBool (fun p =>
      zkInnerWord Com nfGen tag S bound proofBound preRounds challengeSpends adv
        p.1.1 p.1.2 p.2) := by
  have := hadv.init
  unfold zkInnerWord
  refine IsOraclePPTOn.bind_with (middle := encBits) (by fun_prop) ?_
  refine IsOraclePPTOn.cond (by fun_prop) (by fun_prop) ?_
  exact isOraclePPTOn_issueProofStage Com nfGen proofBound hnfGen hproofBound
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (by
      have := isOraclePPTOn_zkAfterPi0Word Com nfGen tag S sigVerifyBound bound proofBound
        preRounds challengeSpends adv hnfGen htag hsigVerifyPoly hsigVerifyBound hbound hproofBound
        hpreRounds hchallengeSpends hadv
      fun_prop)

end PPTCerts

end LoopPPT

section LoopLaw

variable (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
  (tag : ℕ → List Bool → ℕ → List Bool) (S : WordSignatureScheme)
  (bound : ℕ → ℕ) (proofBound : ℕ → ℕ → ℕ)
  (preRounds challengeSpends : ℕ → ℕ) (adv : WordUnlinkAdversary)

private theorem runWith_optionLoopIterate_none {State SSt : Type}
    (step : Option State → FunctionOracleComp Unit (Option State))
    (hnone : step none = pure none)
    (tail : Option State → FunctionOracleComp Unit Bool)
    (htailNone : tail none = pure false) (rem : ℕ)
    (oracle : Unit × List Bool → StateT SSt PMF (List Bool)) (ost : SSt) :
    ProbOracleComp.runWith oracle (OracleComp.iterate rem step none >>= tail) ost =
      PMF.pure (false, ost) := by
  rw [OracleComp.iterate_eq_pure rem step none hnone, pure_bind, htailNone,
    ProbOracleComp.runWith_pure]

private theorem runWith_sample_decode_bind_congr {Choice SSt : Type}
    (handler : (q : ProofQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
        (List Bool)) → FunctionOracleComp Unit (Option (List Bool)))
    (sampleComp : ProbComp (List Bool)) (decode : List Bool → Choice)
    (kWord : List Bool → FunctionOracleComp Unit Bool)
    (kTyped : Choice → ProbOracleComp WordProofSpec Bool)
    (oracle : Unit × List Bool → StateT SSt PMF (List Bool)) (ost : SSt)
    (hk : ∀ raw ∈ (ProbComp.eval sampleComp).support,
      ProbOracleComp.runWith oracle (kWord raw) ost =
        ProbOracleComp.runWith oracle (ProbOracleComp.simulate handler (kTyped (decode raw))) ost) :
    ProbOracleComp.runWith oracle (ProbOracleComp.sample sampleComp >>= kWord) ost =
      ProbOracleComp.runWith oracle
        (ProbOracleComp.simulate handler (ProbOracleComp.sample (decode <$> sampleComp) >>= kTyped))
        ost := by
  simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, pmf_norm]
  exact Cslib.Probability.PMF.bind_congr_on_support _ _ _ hk

private theorem runWith_bind_zkSpendStep_congr {State Choice SSt : Type}
    (n : ℕ) (ck pk ctx : List Bool)
    (chooseComp : ProbComp (List Bool)) (decode : List Bool → Choice)
    (guard : Choice → Bool) (noteSel : Choice → WordNote) (debit : Choice → ℕ)
    (finComp : Choice → List Bool → List Bool → ProbComp (List Bool))
    (mkNext : Choice → WordNote → List Bool → State)
    (stepWord : Option State → FunctionOracleComp Unit (Option State))
    (hstepNone : stepWord none = pure none)
    (tailWord : Option State → FunctionOracleComp Unit Bool)
    (htailNone : tailWord none = pure false)
    (rem' : ℕ)
    (typedCont : Choice → WordNote → List Bool → ProbOracleComp WordProofSpec Bool)
    (piContTyped : Choice → List Bool → List Bool → Option (List Bool) →
      ProbOracleComp WordProofSpec Bool)
    (hpiNone : ∀ choice nfPrime rPrime, piContTyped choice nfPrime rPrime none = pure false)
    (hpiSome : ∀ choice nfPrime rPrime pi,
      let note := noteSel choice
      let tPrime := note.bal + note.ref - debit choice
      let cPrime := Com.eval n ck (encCommitMsg ⟨nfPrime, ctx, tPrime⟩) rPrime
      piContTyped choice nfPrime rPrime (some pi) = do
        let resp ← ProbOracleComp.sample (spendRespDecoder.decode <$> finComp choice cPrime pi)
        if !(resp.refund < bound n &&
            (S.toScheme n).verify pk (tag n cPrime resp.refund) resp.sig) then
          return false
        else
          typedCont choice ⟨nfPrime, tPrime, rPrime, cPrime, resp.refund, resp.sig⟩ resp.st)
    (oracle : Unit × List Bool → StateT SSt PMF (List Bool)) (ost : SSt)
    (hokWord : ∀ choice note st ost',
      ProbOracleComp.runWith oracle
        (OracleComp.iterate rem' stepWord (some (mkNext choice note st)) >>= tailWord) ost' =
      ProbOracleComp.runWith oracle
        (ProbOracleComp.simulate (fun q => queryProofWord proofBound n ck q.stmt q.wit)
          (typedCont choice note st)) ost') :
    ProbOracleComp.runWith oracle
      (zkSpendStepBody Com nfGen tag S bound proofBound n ck pk ctx chooseComp decode guard noteSel
          debit finComp mkNext >>= fun res? =>
        OracleComp.iterate rem' stepWord res? >>= tailWord) ost =
    ProbOracleComp.runWith oracle
      (ProbOracleComp.simulate (fun q => queryProofWord proofBound n ck q.stmt q.wit) do
        let choice ← ProbOracleComp.sample (decode <$> chooseComp)
        if !guard choice then
          return false
        else
          let nfPrime ← ProbOracleComp.sample (nfGen n)
          let rPrime ← ProbOracleComp.sample (Com.openSample n)
          let pi? ← ProbOracleComp.query (spec := WordProofSpec)
            ⟨.spend ⟨pk, ctx, (noteSel choice).nf, debit choice,
                Com.eval n ck (encCommitMsg ⟨nfPrime, ctx,
                  (noteSel choice).bal + (noteSel choice).ref - debit choice⟩) rPrime⟩,
             .spend ⟨(noteSel choice).bal, (noteSel choice).r, (noteSel choice).ref,
                (noteSel choice).sig, nfPrime,
                (noteSel choice).bal + (noteSel choice).ref - debit choice, rPrime⟩⟩
          piContTyped choice nfPrime rPrime pi?) ost := by
  have hrej (s : SSt) := runWith_optionLoopIterate_none stepWord hstepNone tailWord htailNone rem'
    oracle s
  dsimp only [zkSpendStepBody]
  rw [bind_assoc]
  refine runWith_sample_decode_bind_congr _ chooseComp decode _ _ oracle ost fun rawChoice _ => ?_
  cases hguard : guard (decode rawChoice) with
  | false =>
    simp only [Bool.not_false, ↓reduceIte, ProbOracleComp.simulate_pure,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, pmf_norm]
    rw [← ProbOracleComp.runWith_bind]
    exact hrej ost
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, zkSpendAfterOpen,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, ProbOracleComp.simulate_query,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, pmf_norm]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun nfPrime _ => ?_
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun rPrime _ => ?_
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pi?, ost'⟩ _ => ?_
    cases pi? with
    | none =>
      rw [hpiNone]
      simp only [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
      rw [← ProbOracleComp.runWith_bind]
      exact hrej ost'
    | some pi =>
      rw [hpiSome]
      simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, pmf_norm]
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun rawResp _ => ?_
      let choice := decode rawChoice
      let note := noteSel choice
      let cPrime := Com.eval n ck
        (encCommitMsg ⟨nfPrime, ctx, note.bal + note.ref - debit choice⟩) rPrime
      let resp := spendRespDecoder.decode rawResp
      by_cases hok : resp.refund < bound n && S.verify pk (tag n cPrime resp.refund) resp.sig
      · dsimp only [choice, note, cPrime, resp] at hok ⊢
        simp only [hok, WordSignatureScheme.toScheme_verify, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, ProbOracleComp.runWith_pure, pmf_norm]
        rw [← ProbOracleComp.runWith_bind]
        exact hokWord _ _ _ ost'
      · dsimp only [choice, note, cPrime, resp] at hok ⊢
        simp only [hok, WordSignatureScheme.toScheme_verify, Bool.not_false, ↓reduceIte,
          ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
        rw [← ProbOracleComp.runWith_bind]
        exact hrej ost'

private theorem runWith_bind_issueProof_congr {SSt : Type}
    (n : ℕ) (ck ctx : List Bool) (t : ℕ)
    (piContWord : List Bool → List Bool → Option (List Bool) → FunctionOracleComp Unit Bool)
    (piContTyped : List Bool → List Bool → Option (List Bool) →
      ProbOracleComp WordProofSpec Bool)
    (hnoneWord : ∀ nf r, piContWord nf r none = pure false)
    (hnoneTyped : ∀ nf r, piContTyped nf r none = pure false)
    (oracle : Unit × List Bool → StateT SSt PMF (List Bool)) (ost : SSt)
    (hsome : ∀ nf r pi ost',
      ProbOracleComp.runWith oracle (piContWord nf r (some pi)) ost' =
      ProbOracleComp.runWith oracle
        (ProbOracleComp.simulate (fun q => queryProofWord proofBound n ck q.stmt q.wit)
          (piContTyped nf r (some pi))) ost') :
    ProbOracleComp.runWith oracle (do
      let nf ← ProbOracleComp.sample (nfGen n)
      let r ← ProbOracleComp.sample (Com.openSample n)
      let pi? ← queryProofWord proofBound n ck
        (.issue ⟨ctx, Com.eval n ck (encCommitMsg ⟨nf, ctx, t⟩) r, t⟩) (.issue ⟨nf, r⟩)
      piContWord nf r pi?) ost =
    ProbOracleComp.runWith oracle
      (ProbOracleComp.simulate (fun q => queryProofWord proofBound n ck q.stmt q.wit) do
        let nf ← ProbOracleComp.sample (nfGen n)
        let r ← ProbOracleComp.sample (Com.openSample n)
        let pi? ← ProbOracleComp.query (spec := WordProofSpec)
          ⟨.issue ⟨ctx, Com.eval n ck (encCommitMsg ⟨nf, ctx, t⟩) r, t⟩, .issue ⟨nf, r⟩⟩
        piContTyped nf r pi?) ost := by
  simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
    ProbOracleComp.simulate_query, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    pmf_norm]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun nf _ => ?_
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun r _ => ?_
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pi?, ost'⟩ _ => ?_
  cases pi? with
  | none =>
    rw [hnoneWord, hnoneTyped]
    simp only [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure]
  | some pi => exact hsome nf r pi ost'

private theorem runWith_chalLoopIterate_eq {SSt : Type}
    (n : ℕ) (ck pk ctx : List Bool) (rem : ℕ)
    (hrem : rem ≤ challengeSpends n)
    (noteAct : ClientNote (List Bool) (List Bool) (List Bool) (List Bool))
    (balOther refOther : ℕ) (st : List Bool)
    (oracle : Unit × List Bool → StateT SSt PMF (List Bool)) (ost : SSt) :
    ProbOracleComp.runWith oracle
        (do
          let res? ← OracleComp.iterate rem
            (chalLoopStepWord Com nfGen tag S bound proofBound adv n ck)
            (some ⟨pk, ctx, noteAct, balOther, refOther, st, challengeSpends n - rem⟩)
          match res? with
          | none => return false
          | some cs => ProbOracleComp.sample (adv.guess n cs.st)) ost =
      ProbOracleComp.runWith oracle
        (ProbOracleComp.simulate (fun q => queryProofWord proofBound n ck q.stmt q.wit)
          (challengeLoopOracle (Com.openingCommitment n) (nfGen n) (tag n) (S.toScheme n)
            (bound n) (adv.toTyped (preRounds n) (challengeSpends n) n) ck pk ctx true
            rem hrem noteAct balOther refOther st)) ost := by
  induction rem generalizing noteAct balOther refOther st ost with
  | zero =>
    simp [challengeLoopOracle, ProbOracleComp.simulate_sample, WordUnlinkAdversary.toTyped]
  | succ rem' ih =>
    rw [OracleComp.iterate_succ_bind, bind_assoc]
    conv_lhs =>
      arg 2; arg 1
      dsimp only [chalLoopStepWord, chalLoopStepBody, chalStepAfterOpen]
    conv_rhs =>
      arg 2; arg 2
      dsimp only [challengeLoopOracle, WordUnlinkAdversary.toTyped,
        WordOpeningCommitment.openingCommitment]
      simp only [Bool.not_true, Bool.false_or]
    refine runWith_bind_zkSpendStep_congr Com nfGen tag S bound proofBound n ck pk ctx
      (adv.chooseChallenge n (challengeSpends n - (rem' + 1)) st) challengeChoiceDecoder.decode
      (fun choice => spendAdmissible (bound n) noteAct.bal noteAct.ref choice.debit &&
        spendAdmissible (bound n) balOther refOther choice.debit)
      (fun _ => noteAct) (fun choice => choice.debit)
      (fun choice cPrime =>
        adv.finalizeChallenge n (challengeSpends n - (rem' + 1)) choice.st noteAct.nf
          choice.debit cPrime)
      (fun choice note st' =>
        ⟨pk, ctx, note, balOther + refOther - choice.debit, note.ref, st',
          challengeSpends n - (rem' + 1) + 1⟩)
      (chalLoopStepWord Com nfGen tag S bound proofBound adv n ck) rfl
      (fun res? => match res? with
        | none => return false
        | some cs => ProbOracleComp.sample (adv.guess n cs.st))
      rfl rem'
      (fun choice note st' =>
        challengeLoopOracle (Com.openingCommitment n) (nfGen n) (tag n) (S.toScheme n)
          (bound n) (adv.toTyped (preRounds n) (challengeSpends n) n) ck pk ctx true rem'
          (by omega) note (balOther + refOther - choice.debit) note.ref st')
      _ (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) oracle ost
      fun choice note st' ost' => ?_
    have hsub : challengeSpends n - (rem' + 1) + 1 = challengeSpends n - rem' := by omega
    rw [hsub]
    exact ih (by omega) note _ _ st' ost'

private theorem runWith_preLoopIterate_eq {SSt : Type}
    (n : ℕ) (ck pk ctx : List Bool) (b : Bool) (rem : ℕ)
    (hrem : rem ≤ preRounds n)
    (note0 note1 : ClientNote (List Bool) (List Bool) (List Bool) (List Bool))
    (st : List Bool)
    (oracle : Unit × List Bool → StateT SSt PMF (List Bool)) (ost : SSt) :
    ProbOracleComp.runWith oracle
        (do
          let res? ← OracleComp.iterate rem
            (preLoopStepWord Com nfGen tag S bound proofBound adv n ck)
            (some ⟨pk, ctx, note0, note1, st, preRounds n - rem⟩)
          match res? with
          | none => return false
          | some ps =>
            runChalLoopWord Com nfGen tag S bound proofBound challengeSpends adv
              ⟨n, ck, ps.challengeState b⟩) ost =
      ProbOracleComp.runWith oracle
        (ProbOracleComp.simulate (fun q => queryProofWord proofBound n ck q.stmt q.wit)
          (preLoopOracle (Com.openingCommitment n) (nfGen n) (tag n) (S.toScheme n)
            (bound n) (adv.toTyped (preRounds n) (challengeSpends n) n) ck pk ctx true b
            rem hrem note0 note1 st)) ost := by
  induction rem generalizing note0 note1 st ost with
  | zero =>
    simp only [OracleComp.iterate_zero, pure_bind, preLoopOracle]
    cases b <;>
      simpa only [WordZKPreState.challengeState, Bool.false_eq_true, ↓reduceIte, Nat.sub_self,
          runChalLoopWord] using
        runWith_chalLoopIterate_eq Com nfGen tag S bound proofBound preRounds challengeSpends adv
          n ck pk ctx (challengeSpends n) (le_refl _) _ _ _ st oracle ost
  | succ rem' ih =>
    rw [OracleComp.iterate_succ_bind, bind_assoc]
    conv_lhs =>
      arg 2; arg 1
      dsimp only [preLoopStepWord, preLoopStepBody, preStepAfterOpen]
    conv_rhs =>
      arg 2; arg 2
      dsimp only [preLoopOracle, WordUnlinkAdversary.toTyped,
        WordOpeningCommitment.openingCommitment]
    refine runWith_bind_zkSpendStep_congr Com nfGen tag S bound proofBound n ck pk ctx
      (adv.choosePre n (preRounds n - (rem' + 1)) st) preSpendChoiceDecoder.decode
      (fun choice =>
        spendAdmissible (bound n) (if choice.client then note1 else note0).bal
          (if choice.client then note1 else note0).ref choice.debit)
      (fun choice => if choice.client then note1 else note0)
      (fun choice => choice.debit)
      (fun choice cPrime =>
        adv.finalizePre n (preRounds n - (rem' + 1)) choice.st
          (if choice.client then note1 else note0).nf choice.debit cPrime)
      (fun choice note st' =>
        ⟨pk, ctx, if choice.client then note0 else note,
          if choice.client then note else note1, st', preRounds n - (rem' + 1) + 1⟩)
      (preLoopStepWord Com nfGen tag S bound proofBound adv n ck) rfl
      (fun res? => match res? with
        | none => return false
        | some ps =>
          runChalLoopWord Com nfGen tag S bound proofBound challengeSpends adv
            ⟨n, ck, ps.challengeState b⟩)
      rfl rem'
      (fun choice note st' =>
        preLoopOracle (Com.openingCommitment n) (nfGen n) (tag n) (S.toScheme n)
          (bound n) (adv.toTyped (preRounds n) (challengeSpends n) n) ck pk ctx true b rem'
          (by omega) (if choice.client then note0 else note)
          (if choice.client then note else note1) st')
      _ (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) oracle ost
      fun choice note st' ost' => ?_
    have hsub : preRounds n - (rem' + 1) + 1 = preRounds n - rem' := by omega
    rw [hsub]
    exact ih (by omega) _ _ st' ost'

private theorem runWith_zkInnerWord_eq {SSt : Type}
    (n : ℕ) (ck : List Bool) (b : Bool)
    (oracle : Unit × List Bool → StateT SSt PMF (List Bool)) (ost : SSt) :
    ProbOracleComp.runWith oracle
        (zkInnerWord Com nfGen tag S bound proofBound preRounds challengeSpends adv n ck b) ost =
      ProbOracleComp.runWith oracle
        (ProbOracleComp.simulate (fun q => queryProofWord proofBound n ck q.stmt q.wit)
          (unlinkOracleProgram (Com.openingCommitment n) (nfGen n) (tag n) (S.toScheme n)
            (bound n) (adv.toTyped (preRounds n) (challengeSpends n) n) true b ck)) ost := by
  dsimp only [zkInnerWord, unlinkOracleProgram, WordUnlinkAdversary.toTyped,
    WordOpeningCommitment.openingCommitment]
  refine runWith_sample_decode_bind_congr _ _ initOutputDecoder.decode _ _ oracle ost
    fun rawInit _ => ?_
  let initOut := initOutputDecoder.decode rawInit
  by_cases hbounds :
      0 < initOut.t0 && initOut.t0 < bound n && 0 < initOut.t1 && initOut.t1 < bound n
  · dsimp only [initOut] at hbounds ⊢
    simp only [hbounds, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine runWith_bind_issueProof_congr Com nfGen proofBound n ck initOut.ctx initOut.t0
      _ _ (fun _ _ => rfl) (fun _ _ => rfl) oracle ost fun nf0 r0 pi0 ost0 => ?_
    dsimp only [zkAfterPi0Word]
    refine runWith_bind_issueProof_congr Com nfGen proofBound n ck initOut.ctx initOut.t1
      _ _ (fun _ _ => rfl) (fun _ _ => rfl) oracle ost0 fun nf1 r1 pi1 ost1 => ?_
    dsimp only [zkAfterPi1Word]
    refine runWith_sample_decode_bind_congr _ _ issueRespDecoder.decode _ _ oracle ost1
      fun rawIss _ => ?_
    let issResp := issueRespDecoder.decode rawIss
    let c0 := Com.eval n ck (encCommitMsg ⟨nf0, initOut.ctx, initOut.t0⟩) r0
    let c1 := Com.eval n ck (encCommitMsg ⟨nf1, initOut.ctx, initOut.t1⟩) r1
    by_cases hiss : S.verify initOut.pk (tag n c0 0) issResp.s0 &&
        S.verify initOut.pk (tag n c1 0) issResp.s1
    · dsimp only [initOut, issResp, c0, c1] at hiss ⊢
      simp only [hiss, WordSignatureScheme.toScheme_verify, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, runPreAndChalLoopWord]
      simpa only [Nat.sub_self, WordUnlinkAdversary.toTyped,
          WordOpeningCommitment.openingCommitment] using
        runWith_preLoopIterate_eq Com nfGen tag S bound proofBound preRounds challengeSpends adv
          n ck initOut.pk initOut.ctx b (preRounds n) (le_refl _)
          ⟨nf0, initOut.t0, r0, c0, 0, issResp.s0⟩ ⟨nf1, initOut.t1, r1, c1, 0, issResp.s1⟩
          issResp.st oracle ost1
    · dsimp only [initOut, issResp, c0, c1] at hiss ⊢
      simp only [hiss, WordSignatureScheme.toScheme_verify, Bool.not_false, ↓reduceIte,
        ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure]
  · dsimp only [initOut] at hbounds ⊢
    simp only [hbounds, Bool.not_false, ↓reduceIte, ProbOracleComp.simulate_pure,
      ProbOracleComp.runWith_pure]

end LoopLaw

/-- `zkDistinguisherWord` is uniform strict oracle PPT on `(n, ck)`. -/
theorem isOraclePPTOn_zkDistinguisherWord
    (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      encSecParamKeyBound encBits)
    (S : WordSignatureScheme)
    (sigVerifyBound : ℕ → ℕ → ℕ)
    (hsigVerifyPoly : ComputableInPolyTime (fun p : ℕ × ℕ => sigVerifyBound p.1 p.2)
      encNatPair encUnary)
    (hsigVerifyBound : ∀ n pk msg sig, S.verify pk msg sig = true →
      sig.length ≤ sigVerifyBound n (pk.length + msg.length))
    (bound : ℕ → ℕ) (hbound : ComputableInPolyTime bound encUnary encNat)
    (proofBound : ℕ → ℕ → ℕ)
    (hproofBound : ComputableInPolyTime (fun p : ℕ × ℕ => proofBound p.1 p.2)
      encNatPair encUnary)
    (preRounds challengeSpends : ℕ → ℕ)
    (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
    (hchallengeSpends : ComputableInPolyTime challengeSpends encUnary encUnary)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsOraclePPTOn encParamInput encBool (fun p =>
      zkDistinguisherWord Com nfGen tag S bound proofBound preRounds challengeSpends adv
        p.1 p.2) := by
  have hinner := isOraclePPTOn_zkInnerWord Com nfGen tag S sigVerifyBound bound proofBound
    preRounds challengeSpends adv hnfGen htag hsigVerifyPoly hsigVerifyBound hbound hproofBound
    hpreRounds hchallengeSpends hadv
  have := isPPTOn_uniform_bool encParamInput
  have hword : IsOraclePPTOn encParamInput encBool (fun p => do
      let b ← ProbOracleComp.sample (ProbComp.uniform Bool)
      let g ← zkInnerWord Com nfGen tag S bound proofBound preRounds challengeSpends adv p.1 p.2 b
      return decide (g = b)) := by
    fun_prop
  refine hword.congr fun ⟨n, ck⟩ _ oracle ost => ?_
  simp only [zkDistinguisherWord, zkDistinguisher, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_sample, ProbOracleComp.simulate_pure, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, pmf_norm]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun b _ => ?_
  rw [runWith_zkInnerWord_eq Com nfGen tag S bound proofBound preRounds challengeSpends adv
    n ck b oracle ost]

/-- `zkDistinguisherWord` is uniform strict oracle PPT (`IsOraclePPT encBool`). -/
theorem isOraclePPT_zkDistinguisherWord
    (Com : WordOpeningCommitment) (nfGen : ℕ → ProbComp (List Bool))
    (hnfGen : IsPPTOn encUnary encBits nfGen)
    (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      encSecParamKeyBound encBits)
    (S : WordSignatureScheme)
    (sigVerifyBound : ℕ → ℕ → ℕ)
    (hsigVerifyPoly : ComputableInPolyTime (fun p : ℕ × ℕ => sigVerifyBound p.1 p.2)
      encNatPair encUnary)
    (hsigVerifyBound : ∀ n pk msg sig, S.verify pk msg sig = true →
      sig.length ≤ sigVerifyBound n (pk.length + msg.length))
    (bound : ℕ → ℕ) (hbound : ComputableInPolyTime bound encUnary encNat)
    (proofBound : ℕ → ℕ → ℕ)
    (hproofBound : ComputableInPolyTime (fun p : ℕ × ℕ => proofBound p.1 p.2)
      encNatPair encUnary)
    (preRounds challengeSpends : ℕ → ℕ)
    (hpreRounds : ComputableInPolyTime preRounds encUnary encUnary)
    (hchallengeSpends : ComputableInPolyTime challengeSpends encUnary encUnary)
    (adv : WordUnlinkAdversary) (hadv : adv.IsPPT) :
    IsOraclePPT encBool
      (zkDistinguisherWord Com nfGen tag S bound proofBound preRounds challengeSpends adv) :=
  (isOraclePPTOn_zkDistinguisherWord Com nfGen hnfGen tag htag S sigVerifyBound
    hsigVerifyPoly hsigVerifyBound bound hbound proofBound hproofBound preRounds challengeSpends
    hpreRounds hchallengeSpends adv hadv).isOraclePPT

/-- Exact law equivalence between `multiProofZKWordGame` on `zkDistinguisherWord` and the typed
`multiProofZKRealGame` / `multiProofZKSimGame` on `Unlinkability.zkDistinguisher`. -/
theorem eval_multiProofZKWordGame_eq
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
    (preRounds challengeSpends : ℕ → ℕ) (adv : WordUnlinkAdversary)
    (isReal : Bool) (n : ℕ) :
    multiProofZKWordGame Com tag S bound sys
      (zkDistinguisherWord Com nfGen tag S bound proofBound preRounds challengeSpends adv)
      isReal n =
      if isReal then
        multiProofZKRealGame (Com.openingCommitment n) (tag n) (S.toScheme n) (bound n)
          (sys.prover n)
          (zkDistinguisher (Com.openingCommitment n) (nfGen n) (tag n) (S.toScheme n)
            (bound n) (adv.toTyped (preRounds n) (challengeSpends n) n))
      else
        multiProofZKSimGame (Com.openingCommitment n) (tag n) (S.toScheme n) (bound n)
          (sys.prover n)
          (zkDistinguisher (Com.openingCommitment n) (nfGen n) (tag n) (S.toScheme n)
            (bound n) (adv.toTyped (preRounds n) (challengeSpends n) n)) := by
  have hrun (ck : List Bool) :
      ProbComp.eval
        ((zkDistinguisherWord Com nfGen tag S bound proofBound preRounds challengeSpends adv n
            ck).run
          (proofFunctionOracle Com tag S bound sys isReal n ck)) =
      ProbComp.eval
        ((zkDistinguisher (Com.openingCommitment n) (nfGen n) (tag n) (S.toScheme n) (bound n)
          (adv.toTyped (preRounds n) (challengeSpends n) n) ck).run
          (if isReal then
            realProofOracle (Com.openingCommitment n) (tag n) (S.toScheme n) (bound n)
              (sys.prover n) ck
          else
            simProofOracle (Com.openingCommitment n) (tag n) (S.toScheme n) (bound n)
              (sys.prover n) ck)) := by
    rw [zkDistinguisherWord, ProbOracleComp.run_simulate, ProbOracleComp.eval_run,
      ProbOracleComp.eval_run]
    have horacle :
        (fun q : ProofQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
            (List Bool) =>
          ProbComp.eval ((queryProofWord proofBound n ck q.stmt q.wit).run
            (proofFunctionOracle Com tag S bound sys isReal n ck))) =
        (fun q => ProbComp.eval ((if isReal then
          realProofOracle (Com.openingCommitment n) (tag n) (S.toScheme n) (bound n)
            (sys.prover n) ck
        else
          simProofOracle (Com.openingCommitment n) (tag n) (S.toScheme n) (bound n)
            (sys.prover n) ck) q)) :=
      funext fun q => run_queryProofWord_proofFunctionOracle Com tag S bound sys proofBound
        hproofBoundP hproofBoundS hproofMono isReal n ck q.stmt q.wit
    rw [horacle]
  cases isReal <;>
    simp only [multiProofZKWordGame, multiProofZKRealGame, multiProofZKSimGame,
      Bool.false_eq_true, ↓reduceIte, pmf_norm] <;>
    exact Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ck _ => by
      simpa only [Bool.false_eq_true, ↓reduceIte] using hrun ck

end ZKDistinguisher

end Cslib.Crypto.AnonymousToken.Unlinkability
