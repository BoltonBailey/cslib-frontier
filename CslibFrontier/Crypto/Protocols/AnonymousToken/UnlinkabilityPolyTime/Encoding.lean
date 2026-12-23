/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate


public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Crypto.Computational.Commitment.Basic
public import CslibFrontier.Crypto.Computational.Encryption.Basic
public import CslibFrontier.Crypto.Computational.WordSignature
public import CslibFrontier.Crypto.Protocols.AnonymousToken.PolyTime
public import CslibFrontier.Crypto.Protocols.AnonymousToken.Unlinkability
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime.Init


/-!
# Word encodings, protocol interfaces, and helper bounds for unlinkability reductions

Provides total bit-string encodings and decoders (`CommitMsg`, `ProofQuery`, `SimContinuation`,
`WordSimContinuation`, `WordPauseResult`), the word-level protocol interfaces
(`WordOpeningCommitment`, `WordProverSystem`, `WordMultiProofZK`, `WordUnlinkAdversary`), and
shared polynomial-time / PPT branching helpers for
`Cslib.Crypto.AnonymousToken.UnlinkabilityPolyTime`.
-/

@[expose] public section

namespace Cslib.Crypto.AnonymousToken.Unlinkability

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. Word encodings, total decoders, and continuation representations -/

section Encodings

/-- Word encoding of a commitment message `(nf, ctx, bal)`. -/
dec_structure encCommitMsg commitMsgDecoder : CommitMsg (List Bool) (List Bool) where
  nf : Decoder.bits, ctx : Decoder.bits, bal : Decoder.nat

attribute [fun_prop] encCommitMsg_nf_polyTime encCommitMsg_ctx_polyTime
  encCommitMsg_bal_polyTime encCommitMsg_mk_polyTime

/-- Word encoding of an issuance proof statement `(ctx, c, t)`. -/
dec_structure encIssueStmt issueStmtDecoder : IssueStmt (List Bool) (List Bool) where
  ctx : Decoder.bits, c : Decoder.bits, t : Decoder.nat

attribute [fun_prop] encIssueStmt_ctx_polyTime encIssueStmt_c_polyTime
  encIssueStmt_t_polyTime encIssueStmt_mk_polyTime

/-- Word encoding of a spend proof statement `(pk, ctx, nf, d, c')`. -/
dec_structure encSpendStmt spendStmtDecoder :
    SpendStmt (List Bool) (List Bool) (List Bool) (List Bool) where
  pk : Decoder.bits, ctx : Decoder.bits, nf : Decoder.bits, d : Decoder.nat, cPrime : Decoder.bits

attribute [fun_prop] encSpendStmt_pk_polyTime encSpendStmt_ctx_polyTime
  encSpendStmt_nf_polyTime encSpendStmt_d_polyTime encSpendStmt_cPrime_polyTime
  encSpendStmt_mk_polyTime

/-- Equivalence identifying `ProofStatement` with a tagged sum of issuance and spend
statements. -/
def proofStatementEquivSum :
    ProofStatement (List Bool) (List Bool) (List Bool) (List Bool) ≃
      IssueStmt (List Bool) (List Bool) ⊕
        SpendStmt (List Bool) (List Bool) (List Bool) (List Bool) where
  toFun
    | .issue st => .inl st
    | .spend st => .inr st
  invFun
    | .inl st => .issue st
    | .inr st => .spend st
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- Word encoding of `ProofStatement`. -/
abbrev encProofStatement :
    ProofStatement (List Bool) (List Bool) (List Bool) (List Bool) ↪ List Bool :=
  encOfEquiv proofStatementEquivSum (encSum encIssueStmt encSpendStmt)

/-- Total decoder for `encProofStatement`. -/
def proofStatementDecoder : Decoder encProofStatement :=
  (Decoder.sum issueStmtDecoder spendStmtDecoder).map
    proofStatementEquivSum.symm proofStatementEquivSum
    proofStatementEquivSum.left_inv
    (fun s => by cases s <;> rfl)

/-- Polynomial-time constructor for `ProofStatement.issue`. -/
@[fun_prop]
theorem encProofStatement_issue_polyTime {α : Type} {encIn : α ↪ List Bool}
    {f : α → IssueStmt (List Bool) (List Bool)}
    (hf : ComputableInPolyTime f encIn encIssueStmt) :
    ComputableInPolyTime (fun a => ProofStatement.issue (f a)) encIn encProofStatement :=
  (ComputableInPolyTime.of_eq (f := proofStatementEquivSum.symm)
    (encIn := encSum encIssueStmt encSpendStmt) (encOut := encProofStatement)
    (fun s => by cases s <;> rfl)).comp
    ((ComputableInPolyTime.sumInl encIssueStmt encSpendStmt).comp hf)

/-- Polynomial-time constructor for `ProofStatement.spend`. -/
@[fun_prop]
theorem encProofStatement_spend_polyTime {α : Type} {encIn : α ↪ List Bool}
    {f : α → SpendStmt (List Bool) (List Bool) (List Bool) (List Bool)}
    (hf : ComputableInPolyTime f encIn encSpendStmt) :
    ComputableInPolyTime (fun a => ProofStatement.spend (f a)) encIn encProofStatement :=
  (ComputableInPolyTime.of_eq (f := proofStatementEquivSum.symm)
    (encIn := encSum encIssueStmt encSpendStmt) (encOut := encProofStatement)
    (fun s => by cases s <;> rfl)).comp
    ((ComputableInPolyTime.sumInr encIssueStmt encSpendStmt).comp hf)

/-- Word encoding of an issuance witness `(nf, r)`. -/
dec_structure encIssueWit issueWitDecoder : IssueWit (List Bool) (List Bool) where
  nf : Decoder.bits, r : Decoder.bits

attribute [fun_prop] encIssueWit_nf_polyTime encIssueWit_r_polyTime encIssueWit_mk_polyTime

/-- Word encoding of a spend witness `(t, r, x, s, nf', t', r')`. -/
dec_structure encSpendWit spendWitDecoder : SpendWit (List Bool) (List Bool) (List Bool) where
  t : Decoder.nat, r : Decoder.bits, x : Decoder.nat, s : Decoder.bits, nfPrime : Decoder.bits,
  tPrime : Decoder.nat, rPrime : Decoder.bits

attribute [fun_prop] encSpendWit_t_polyTime encSpendWit_r_polyTime encSpendWit_x_polyTime
  encSpendWit_s_polyTime encSpendWit_nfPrime_polyTime encSpendWit_tPrime_polyTime
  encSpendWit_rPrime_polyTime encSpendWit_mk_polyTime

/-- Equivalence identifying `ProofWitness` with a tagged sum of issuance and spend witnesses. -/
def proofWitnessEquivSum :
    ProofWitness (List Bool) (List Bool) (List Bool) ≃
      IssueWit (List Bool) (List Bool) ⊕ SpendWit (List Bool) (List Bool) (List Bool) where
  toFun
    | .issue w => .inl w
    | .spend w => .inr w
  invFun
    | .inl w => .issue w
    | .inr w => .spend w
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- Word encoding of `ProofWitness`. -/
abbrev encProofWitness : ProofWitness (List Bool) (List Bool) (List Bool) ↪ List Bool :=
  encOfEquiv proofWitnessEquivSum (encSum encIssueWit encSpendWit)

/-- Total decoder for `encProofWitness`. -/
def proofWitnessDecoder : Decoder encProofWitness :=
  (Decoder.sum issueWitDecoder spendWitDecoder).map
    proofWitnessEquivSum.symm proofWitnessEquivSum
    proofWitnessEquivSum.left_inv
    (fun s => by cases s <;> rfl)

/-- Polynomial-time constructor for `ProofWitness.issue`. -/
@[fun_prop]
theorem encProofWitness_issue_polyTime {α : Type} {encIn : α ↪ List Bool}
    {f : α → IssueWit (List Bool) (List Bool)}
    (hf : ComputableInPolyTime f encIn encIssueWit) :
    ComputableInPolyTime (fun a => ProofWitness.issue (f a)) encIn encProofWitness :=
  (ComputableInPolyTime.of_eq (f := proofWitnessEquivSum.symm)
    (encIn := encSum encIssueWit encSpendWit) (encOut := encProofWitness)
    (fun s => by cases s <;> rfl)).comp
    ((ComputableInPolyTime.sumInl encIssueWit encSpendWit).comp hf)

/-- Polynomial-time constructor for `ProofWitness.spend`. -/
@[fun_prop]
theorem encProofWitness_spend_polyTime {α : Type} {encIn : α ↪ List Bool}
    {f : α → SpendWit (List Bool) (List Bool) (List Bool)}
    (hf : ComputableInPolyTime f encIn encSpendWit) :
    ComputableInPolyTime (fun a => ProofWitness.spend (f a)) encIn encProofWitness :=
  (ComputableInPolyTime.of_eq (f := proofWitnessEquivSum.symm)
    (encIn := encSum encIssueWit encSpendWit) (encOut := encProofWitness)
    (fun s => by cases s <;> rfl)).comp
    ((ComputableInPolyTime.sumInr encIssueWit encSpendWit).comp hf)

/-- Word encoding of `ProofQuery`. -/
dec_structure encProofQuery proofQueryDecoder :
    ProofQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) where
  stmt : proofStatementDecoder, wit : proofWitnessDecoder

attribute [fun_prop] encProofQuery_stmt_polyTime encProofQuery_wit_polyTime
  encProofQuery_mk_polyTime

/-- Word encoding of `InitOutput`. -/
dec_structure encInitOutput initOutputDecoder : InitOutput (List Bool) (List Bool) (List Bool) where
  pk : Decoder.bits, ctx : Decoder.bits, t0 : Decoder.nat, t1 : Decoder.nat, st : Decoder.bits

attribute [fun_prop] encInitOutput_pk_polyTime encInitOutput_ctx_polyTime
  encInitOutput_t0_polyTime encInitOutput_t1_polyTime encInitOutput_st_polyTime
  encInitOutput_mk_polyTime

/-- Word encoding of `IssueResp`. -/
dec_structure encIssueResp issueRespDecoder : IssueResp (List Bool) (List Bool) where
  s0 : Decoder.bits, s1 : Decoder.bits, st : Decoder.bits

attribute [fun_prop] encIssueResp_s0_polyTime encIssueResp_s1_polyTime
  encIssueResp_st_polyTime encIssueResp_mk_polyTime

/-- Word encoding of `PreSpendChoice`. -/
dec_structure encPreSpendChoice preSpendChoiceDecoder : PreSpendChoice (List Bool) where
  client : Decoder.bool, debit : Decoder.nat, st : Decoder.bits

attribute [fun_prop] encPreSpendChoice_client_polyTime encPreSpendChoice_debit_polyTime
  encPreSpendChoice_st_polyTime encPreSpendChoice_mk_polyTime

/-- Word encoding of `SpendResp`. -/
dec_structure encSpendResp spendRespDecoder : SpendResp (List Bool) (List Bool) where
  refund : Decoder.nat, sig : Decoder.bits, st : Decoder.bits

attribute [fun_prop] encSpendResp_refund_polyTime encSpendResp_sig_polyTime
  encSpendResp_st_polyTime encSpendResp_mk_polyTime

/-- Word encoding of `ChallengeChoice`. -/
dec_structure encChallengeChoice challengeChoiceDecoder : ChallengeChoice (List Bool) where
  debit : Decoder.nat, st : Decoder.bits

attribute [fun_prop] encChallengeChoice_debit_polyTime encChallengeChoice_st_polyTime
  encChallengeChoice_mk_polyTime

/-- Word encoding of `ClientNote`. -/
enc_structure encClientNote : ClientNote (List Bool) (List Bool) (List Bool) (List Bool) where
  nf : encBits, bal : encNat, r : encBits, com : encBits, ref : encNat, sig : encBits

attribute [fun_prop] encClientNote_nf_polyTime encClientNote_bal_polyTime
  encClientNote_r_polyTime encClientNote_com_polyTime encClientNote_ref_polyTime
  encClientNote_sig_polyTime encClientNote_mk_polyTime

/-- Word encoding of `SimNote`. -/
dec_structure encSimNote simNoteDecoder : SimNote (List Bool) where
  nf : Decoder.bits, bal : Decoder.nat, ref : Decoder.nat

attribute [fun_prop] encSimNote_nf_polyTime encSimNote_bal_polyTime
  encSimNote_ref_polyTime encSimNote_mk_polyTime

/-- Branch continuation state paused immediately before client `0` initial issuance commitment. -/
structure WordContIssue0 where
  /-- Challenge bit selecting between the two challenged users. -/
  b : Bool
  /-- Malicious issuer verification key. -/
  pk : List Bool
  /-- Shared issuance and redemption context. -/
  ctx : List Bool
  /-- Initial balance committed for client `0`. -/
  t0 : ℕ
  /-- Initial balance committed for client `1`. -/
  t1 : ℕ
  /-- Adversary state carried out of `init`. -/
  st : List Bool
  /-- Nullifier sampled for client `0` prior to pausing. -/
  nf0 : List Bool

/-- Word encoding of `WordContIssue0`. -/
dec_structure encWordContIssue0 wordContIssue0Decoder : WordContIssue0 where
  b : Decoder.bool, pk : Decoder.bits, ctx : Decoder.bits, t0 : Decoder.nat, t1 : Decoder.nat,
  st : Decoder.bits, nf0 : Decoder.bits

attribute [fun_prop] encWordContIssue0_b_polyTime encWordContIssue0_pk_polyTime
  encWordContIssue0_ctx_polyTime encWordContIssue0_t0_polyTime encWordContIssue0_t1_polyTime
  encWordContIssue0_st_polyTime encWordContIssue0_nf0_polyTime encWordContIssue0_mk_polyTime

/-- Branch continuation state paused immediately before client `1` initial issuance commitment. -/
structure WordContIssue1 where
  /-- Challenge bit selecting between the two challenged users. -/
  b : Bool
  /-- Malicious issuer verification key. -/
  pk : List Bool
  /-- Shared issuance and redemption context. -/
  ctx : List Bool
  /-- Initial balance committed for client `0`. -/
  t0 : ℕ
  /-- Initial balance committed for client `1`. -/
  t1 : ℕ
  /-- Adversary state carried out of `init`. -/
  st : List Bool
  /-- Client `0` nullifier. -/
  nf0 : List Bool
  /-- Client `0` commitment emitted before pausing at client `1`. -/
  c0 : List Bool
  /-- Client `0` issuance proof emitted before pausing at client `1`. -/
  pi0 : List Bool
  /-- Nullifier sampled for client `1` prior to pausing. -/
  nf1 : List Bool

/-- Word encoding of `WordContIssue1`. -/
dec_structure encWordContIssue1 wordContIssue1Decoder : WordContIssue1 where
  b : Decoder.bool, pk : Decoder.bits, ctx : Decoder.bits, t0 : Decoder.nat, t1 : Decoder.nat,
  st : Decoder.bits, nf0 : Decoder.bits, c0 : Decoder.bits, pi0 : Decoder.bits, nf1 : Decoder.bits

attribute [fun_prop] encWordContIssue1_b_polyTime encWordContIssue1_pk_polyTime
  encWordContIssue1_ctx_polyTime encWordContIssue1_t0_polyTime encWordContIssue1_t1_polyTime
  encWordContIssue1_st_polyTime encWordContIssue1_nf0_polyTime encWordContIssue1_c0_polyTime
  encWordContIssue1_pi0_polyTime encWordContIssue1_nf1_polyTime encWordContIssue1_mk_polyTime

/-- Branch continuation state paused immediately before pre-challenge spend `i` commitment. -/
structure WordContPre where
  /-- Challenge bit selecting between the two challenged users. -/
  b : Bool
  /-- Malicious issuer verification key. -/
  pk : List Bool
  /-- Shared issuance and redemption context. -/
  ctx : List Bool
  /-- Current note held by client `0` prior to pre-challenge round `i`. -/
  note0 : SimNote (List Bool)
  /-- Current note held by client `1` prior to pre-challenge round `i`. -/
  note1 : SimNote (List Bool)
  /-- Client index chosen by the adversary for pre-challenge round `i`. -/
  cClient : Bool
  /-- Debit value chosen by the adversary for pre-challenge round `i`. -/
  d : ℕ
  /-- Adversary state returned from `choosePre` for round `i`. -/
  st : List Bool
  /-- Fresh nullifier sampled for the refreshed note in round `i`. -/
  nfPrime : List Bool
  /-- Remaining balance of the refreshed note in round `i`. -/
  tPrime : ℕ
  /-- Zero-based pre-challenge round index (unary-encoded). -/
  i : ℕ

/-- Word encoding of `WordContPre`. -/
dec_structure encWordContPre wordContPreDecoder : WordContPre where
  b : Decoder.bool, pk : Decoder.bits, ctx : Decoder.bits, note0 : simNoteDecoder,
  note1 : simNoteDecoder, cClient : Decoder.bool, d : Decoder.nat, st : Decoder.bits,
  nfPrime : Decoder.bits, tPrime : Decoder.nat, i : Decoder.unary

attribute [fun_prop] encWordContPre_b_polyTime encWordContPre_pk_polyTime
  encWordContPre_ctx_polyTime encWordContPre_note0_polyTime encWordContPre_note1_polyTime
  encWordContPre_cClient_polyTime encWordContPre_d_polyTime encWordContPre_st_polyTime
  encWordContPre_nfPrime_polyTime encWordContPre_tPrime_polyTime encWordContPre_i_polyTime
  encWordContPre_mk_polyTime

/-- Branch continuation state paused immediately before challenge spend `j` commitment. -/
structure WordContChal where
  /-- Malicious issuer verification key. -/
  pk : List Bool
  /-- Shared issuance and redemption context. -/
  ctx : List Bool
  /-- Current note held by the active challenge client prior to round `j`. -/
  noteAct : SimNote (List Bool)
  /-- Balance of the inactive challenge client prior to round `j`. -/
  balOther : ℕ
  /-- Previous refund value of the inactive challenge client prior to round `j`. -/
  refOther : ℕ
  /-- Adversary state returned from `chooseChallenge` for round `j`. -/
  st : List Bool
  /-- Debit value chosen by the adversary for challenge round `j`. -/
  d : ℕ
  /-- Fresh nullifier sampled for the refreshed active note in round `j`. -/
  nfPrime : List Bool
  /-- Remaining balance of the refreshed active note in round `j`. -/
  tPrime : ℕ
  /-- Zero-based challenge spend round index (unary-encoded). -/
  j : ℕ

/-- Word encoding of `WordContChal`. -/
dec_structure encWordContChal wordContChalDecoder : WordContChal where
  pk : Decoder.bits, ctx : Decoder.bits, noteAct : simNoteDecoder, balOther : Decoder.nat,
  refOther : Decoder.nat, st : Decoder.bits, d : Decoder.nat, nfPrime : Decoder.bits,
  tPrime : Decoder.nat, j : Decoder.unary

attribute [fun_prop] encWordContChal_pk_polyTime encWordContChal_ctx_polyTime
  encWordContChal_noteAct_polyTime encWordContChal_balOther_polyTime
  encWordContChal_refOther_polyTime encWordContChal_st_polyTime encWordContChal_d_polyTime
  encWordContChal_nfPrime_polyTime encWordContChal_tPrime_polyTime
  encWordContChal_j_polyTime encWordContChal_mk_polyTime

/-- Fixed-type word representation of `SimContinuation` without parameter-dependent proof
fields (`hi : i < preRounds`, `hj : j < challengeSpends`). -/
inductive WordSimContinuation where
  /-- Paused immediately before client `0` initial issuance commitment. -/
  | issue0 (state : WordContIssue0)
  /-- Paused immediately before client `1` initial issuance commitment. -/
  | issue1 (state : WordContIssue1)
  /-- Paused immediately before pre-challenge spend `i` commitment. -/
  | pre (state : WordContPre)
  /-- Paused immediately before challenge spend `j` commitment. -/
  | chal (state : WordContChal)
  /-- Execution already terminated with final output `res`. -/
  | done (res : Bool)

/-- Convert a typed `SimContinuation` to `WordSimContinuation`, forgetting index bounds. -/
def SimContinuation.toWord {preRounds challengeSpends : ℕ} :
    SimContinuation (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      preRounds challengeSpends → WordSimContinuation
  | .issue0 b pk ctx t0 t1 st nf0 => .issue0 ⟨b, pk, ctx, t0, t1, st, nf0⟩
  | .issue1 b pk ctx t0 t1 st nf0 c0 pi0 nf1 => .issue1 ⟨b, pk, ctx, t0, t1, st, nf0, c0, pi0, nf1⟩
  | .pre b pk ctx note0 note1 cClient d st nfPrime tPrime i _ =>
    .pre ⟨b, pk, ctx, note0, note1, cClient, d, st, nfPrime, tPrime, i⟩
  | .chal pk ctx noteAct balOther refOther st d nfPrime tPrime j _ =>
    .chal ⟨pk, ctx, noteAct, balOther, refOther, st, d, nfPrime, tPrime, j⟩
  | .done res => .done res

/-- Convert a `WordSimContinuation` back to a typed `SimContinuation` at `(preRounds,
challengeSpends)`, returning `.done false` if an index is out of range. -/
def WordSimContinuation.toTyped (preRounds challengeSpends : ℕ) :
    WordSimContinuation →
      SimContinuation (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
        preRounds challengeSpends
  | .issue0 v => .issue0 v.b v.pk v.ctx v.t0 v.t1 v.st v.nf0
  | .issue1 v => .issue1 v.b v.pk v.ctx v.t0 v.t1 v.st v.nf0 v.c0 v.pi0 v.nf1
  | .pre v =>
    if hi : v.i < preRounds then
      .pre v.b v.pk v.ctx v.note0 v.note1 v.cClient v.d v.st v.nfPrime v.tPrime v.i hi
    else
      .done false
  | .chal v =>
    if hj : v.j < challengeSpends then
      .chal v.pk v.ctx v.noteAct v.balOther v.refOther v.st v.d v.nfPrime v.tPrime v.j hj
    else
      .done false
  | .done res => .done res

/-- Left-inverse round-trip from typed `SimContinuation` via `WordSimContinuation`. -/
@[simp]
theorem SimContinuation.toWord_toTyped {preRounds challengeSpends : ℕ}
    (c : SimContinuation (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      preRounds challengeSpends) :
    c.toWord.toTyped preRounds challengeSpends = c := by
  cases c with
  | issue0 => rfl
  | issue1 => rfl
  | pre b pk ctx note0 note1 cClient d st nfPrime tPrime i hi =>
    simp [SimContinuation.toWord, WordSimContinuation.toTyped, hi]
  | chal pk ctx noteAct balOther refOther st d nfPrime tPrime j hj =>
    simp [SimContinuation.toWord, WordSimContinuation.toTyped, hj]
  | done => rfl

/-- Word encoding of `WordSimContinuation`. -/
dec_inductive encWordSimContinuation wordSimContinuationDecoder wordSimContEquiv :
    WordSimContinuation where
  | issue0 : wordContIssue0Decoder
  | issue1 : wordContIssue1Decoder
  | pre : wordContPreDecoder
  | chal : wordContChalDecoder
  | done : Decoder.bool

/-- Two-stage state preserved across `unlinkHidingReductionWord`. -/
structure WordUnlinkHidingState where
  /-- Commitment key `ck`. -/
  ck : List Bool
  /-- Sampled dummy nullifier used across dummy-message commitment slots. -/
  dummyNf : List Bool
  /-- Sampled challenge bit `b`. -/
  b : Bool
  /-- Sampled hybrid commitment slot `hop`. -/
  hop : ℕ
  /-- Resumable continuation immediately before commitment slot `hop`. -/
  cont : WordSimContinuation

/-- Word encoding of `WordUnlinkHidingState`. -/
dec_structure encWordUnlinkHidingState wordUnlinkHidingStateDecoder : WordUnlinkHidingState where
  ck : Decoder.bits, dummyNf : Decoder.bits, b : Decoder.bool, hop : Decoder.unary,
  cont : wordSimContinuationDecoder

attribute [fun_prop] encWordUnlinkHidingState_ck_polyTime
  encWordUnlinkHidingState_dummyNf_polyTime encWordUnlinkHidingState_b_polyTime
  encWordUnlinkHidingState_hop_polyTime encWordUnlinkHidingState_cont_polyTime
  encWordUnlinkHidingState_mk_polyTime

end Encodings

/-! ### 2. Word-level protocol interfaces and novel `WordMultiProofZK` assumption -/

section Interfaces

/-- Encoding of `(n, w₀, w₁, w₂)` for uniform polynomial-time commitment/proof evaluation. -/
abbrev encSecWordTriple : (ℕ × List Bool × List Bool × List Bool) ↪ List Bool :=
  encProd encUnary (encProd encBits (encProd encBits encBits))

/-- Encoding of a security-parameter, key, and bound triple `(n, ck, bound)`. -/
abbrev encSecParamKeyBound : (ℕ × List Bool × ℕ) ↪ List Bool :=
  encProd encUnary (encProd encBits encNat)

/-- Word-level opening commitment scheme with strict-PPT key generation and opening sampling
and plain polynomial-time deterministic commitment evaluation. -/
structure WordOpeningCommitment where
  /-- Key generation algorithm outputting a commitment key bit string. -/
  keyGen : ℕ → ProbComp (List Bool)
  /-- Opening-randomness sampler at security parameter `n`. -/
  openSample : ℕ → ProbComp (List Bool)
  /-- Deterministic commitment evaluation from `(n, ck, msgWord, r)`. -/
  eval : ℕ → List Bool → List Bool → List Bool → List Bool
  /-- Key generation is uniform strict PPT in unary `n`. -/
  keyGen_ppt : IsPPTOn encUnary encBits keyGen
  /-- Opening sampling is uniform strict PPT in unary `n`. -/
  openSample_ppt : IsPPTOn encUnary encBits openSample
  /-- Evaluation is computable in plain polynomial time. -/
  eval_polyTime : ComputableInPolyTime
    (fun ⟨n, ck, msg, r⟩ => eval n ck msg r)
    encSecWordTriple encBits

namespace WordOpeningCommitment

attribute [program_certificate] keyGen_ppt openSample_ppt eval_polyTime

/-- Curried composition certificate for `WordOpeningCommitment.eval`. -/
@[program_certificate, fun_prop]
theorem computableInPolyTime_eval_comp (Com : WordOpeningCommitment)
    {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ} {ck msg r : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hck : ComputableInPolyTime ck encIn encBits)
    (hmsg : ComputableInPolyTime msg encIn encBits)
    (hr : ComputableInPolyTime r encIn encBits) :
    ComputableInPolyTime (fun a => Com.eval (n a) (ck a) (msg a) (r a)) encIn encBits :=
  Com.eval_polyTime.comp (hn.prod (hck.prod (hmsg.prod hr)))

/-- Typed `OpeningCommitment` view at security parameter `n`, committing to `encCommitMsg m`. -/
def openingCommitment (Com : WordOpeningCommitment) (n : ℕ) :
    OpeningCommitment (List Bool) (CommitMsg (List Bool) (List Bool)) (List Bool) (List Bool) where
  keyGen := Com.keyGen n
  openSample := Com.openSample n
  eval ck m r := Com.eval n ck (encCommitMsg m) r

/-- Underlying `CommitmentScheme` over key type `ℕ × List Bool`, exposing `(n, ck)` via
`encProd encUnary encBits`. Every word is admissible (`ValidMessage _ _ := True`) so hiding
reductions need not filter malformed words, which requires `Com` to hide messages across arbitrary
word lengths (length-hiding). -/
noncomputable def toCommitmentScheme (Com : WordOpeningCommitment) :
    CommitmentScheme (ℕ × List Bool) where
  encodeKey := encProd encUnary encBits
  ValidMessage _ _ := True
  commitDist _ k msg :=
    (ProbComp.eval (Com.openSample k.1)).map fun r => (Com.eval k.1 k.2 msg r, r)
  verify k msg c r := decide (Com.eval k.1 k.2 msg r = c)
  validMessage_of_verify _ _ _ _ _ := trivial
  verify_of_mem_support _ k msg co _ hmem := by
    simp only [PMF.mem_support_map_iff] at hmem
    rcases hmem with ⟨r, _, hco⟩
    subst hco
    simp
  nontrivial_validMessage _ := ⟨[], [true], by decide, trivial, trivial⟩

/-- Setup key distribution for `Com.toCommitmentScheme`, pairing `n` with `ck ← Com.keyGen n`. -/
noncomputable def keyDist (Com : WordOpeningCommitment) (n : ℕ) :
    PMF (ℕ × List Bool) :=
  (ProbComp.eval (Com.keyGen n)).map (n, ·)

end WordOpeningCommitment

/-- Word-level prover/simulator pair for VOLE-ACT issuance and spend proofs. -/
structure WordProverSystem where
  /-- Honest prover algorithm taking `(n, ck, stmtWord, witWord)`. -/
  prove : ℕ → List Bool → List Bool → List Bool → ProbComp (List Bool)
  /-- Zero-knowledge simulator taking `(n, ck, stmtWord)`. -/
  simulate : ℕ → List Bool → List Bool → ProbComp (List Bool)
  /-- Honest proving is uniform strict PPT. -/
  prove_ppt : IsPPTOn
    encSecWordTriple encBits
    (fun ⟨n, ck, stmtWord, witWord⟩ => prove n ck stmtWord witWord)
  /-- Simulation is uniform strict PPT. -/
  simulate_ppt : IsPPTOn
    (encProd encUnary (encProd encBits encBits)) encBits
    (fun ⟨n, ck, stmtWord⟩ => simulate n ck stmtWord)

namespace WordProverSystem

attribute [program_certificate] prove_ppt simulate_ppt

/-- Typed `ProverSystem` view at security parameter `n`, encoding statements and witnesses via
`encProofStatement` and `encProofWitness`. -/
def prover (sys : WordProverSystem) (n : ℕ) :
    ProverSystem (List Bool) (List Bool) (List Bool) (List Bool)
      (List Bool) (List Bool) (List Bool) (List Bool) where
  prove ck stmt wit := sys.prove n ck (encProofStatement stmt) (encProofWitness wit)
  simulate ck stmt := sys.simulate n ck (encProofStatement stmt)

/-- Derive a polynomial-time proof-length bound `proofBound n L` covering every output supported
by either `sys.prove` or `sys.simulate` whenever `ck.length + stmtWord.length + witWord.length ≤ L`.
-/
theorem exists_proof_length_bound (sys : WordProverSystem) :
    ∃ proofBound : ℕ → ℕ → ℕ,
      ComputableInPolyTime (fun ⟨n, L⟩ => proofBound n L) encNatPair encUnary ∧
      (∀ n L₁ L₂, L₁ ≤ L₂ → proofBound n L₁ ≤ proofBound n L₂) ∧
      (∀ n ck stmtWord witWord pi,
        pi ∈ (ProbComp.eval (sys.prove n ck stmtWord witWord)).support →
          pi.length ≤ proofBound n (ck.length + stmtWord.length + witWord.length)) ∧
      (∀ n ck stmtWord pi,
        pi ∈ (ProbComp.eval (sys.simulate n ck stmtWord)).support →
          pi.length ≤ proofBound n (ck.length + stmtWord.length)) := by
  obtain ⟨cp, dp, hlenP⟩ := sys.prove_ppt.length_le
  obtain ⟨cs, ds, hlenS⟩ := sys.simulate_ppt.length_le
  have hbase : ComputableInPolyTime (fun p : ℕ × ℕ => 2 * p.1 + 2 * p.2) encNatPair encUnary :=
    ((ComputableInPolyTime.const 2).unary_mul' (ComputableInPolyTime.fst _ _)).unary_add'
      ((ComputableInPolyTime.const 2).unary_mul' (ComputableInPolyTime.snd _ _))
  have hpoly : ComputableInPolyTime
      (fun ⟨n, L⟩ => max (cp * (2 * n + 2 * L + 5) ^ dp) (cs * (2 * n + 2 * L + 3) ^ ds))
      encNatPair encUnary :=
    ComputableInPolyTime.unary_max.comp <|
      ((ComputableInPolyTime.const cp).unary_mul'
        ((ComputableInPolyTime.unary_pow dp).comp
          (hbase.unary_add' (ComputableInPolyTime.const 5)))).prod
      ((ComputableInPolyTime.const cs).unary_mul'
        ((ComputableInPolyTime.unary_pow ds).comp
          (hbase.unary_add' (ComputableInPolyTime.const 3))))
  refine ⟨fun n L => max (cp * (2 * n + 2 * L + 5) ^ dp) (cs * (2 * n + 2 * L + 3) ^ ds),
    hpoly, fun n L₁ L₂ hL => ?_, fun n ck stmtWord witWord pi hpi => ?_,
    fun n ck stmtWord pi hpi => ?_⟩
  · exact max_le_max
      (Nat.mul_le_mul_left cp (Nat.pow_le_pow_left (by omega) dp))
      (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (by omega) ds))
  · have h := hlenP (n, ck, stmtWord, witWord) pi hpi
    simp only [encBits_apply, encUnary_apply, List.length_replicate, length_encProd] at h
    have hle : cp * (2 * n + 1 + (2 * ck.length + 1 +
        (2 * stmtWord.length + 1 + witWord.length)) + 1) ^ dp ≤
        cp * (2 * n + 2 * (ck.length + stmtWord.length + witWord.length) + 5) ^ dp :=
      Nat.mul_le_mul_left cp (Nat.pow_le_pow_left (by omega) dp)
    exact (h.trans hle).trans (le_max_left _ _)
  · have h := hlenS (n, ck, stmtWord) pi hpi
    simp only [encBits_apply, encUnary_apply, List.length_replicate, length_encProd] at h
    have hle : cs * (2 * n + 1 + (2 * ck.length + 1 + stmtWord.length) + 1) ^ ds ≤
        cs * (2 * n + 2 * (ck.length + stmtWord.length) + 3) ^ ds :=
      Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (by omega) ds)
    exact (h.trans hle).trans (le_max_right _ _)

end WordProverSystem

/-- Word-level real/simulated proof oracle answering encoded `ProofQuery` requests with encoded
`Option Proof` replies. -/
def proofFunctionOracle (Com : WordOpeningCommitment)
    (tag : ℕ → List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (bound : ℕ → ℕ) (sys : WordProverSystem) (isReal : Bool) (n : ℕ) (ck : List Bool)
    (req : Unit × List Bool) : ProbComp (List Bool) :=
  let q := proofQueryDecoder.decode req.2
  if validStatement (Com.openingCommitment n) (tag n) (S.toScheme n) (bound n) ck q.stmt q.wit
  then
    let comp := if isReal then (sys.prover n).prove ck q.stmt q.wit
      else (sys.prover n).simulate ck q.stmt
    (fun pi => encSilentOption encBits (some pi)) <$> comp
  else
    pure (encSilentOption encBits none)

/-- Word-level multi-instance ZK distinguishing game for VOLE-ACT issuance and spend proofs. -/
noncomputable def multiProofZKWordGame (Com : WordOpeningCommitment)
    (tag : ℕ → List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (bound : ℕ → ℕ) (sys : WordProverSystem)
    (dist : ℕ → List Bool → FunctionOracleComp Unit Bool) (isReal : Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let ck ← Com.keyGen n
    (dist n ck).run (proofFunctionOracle Com tag S bound sys isReal n ck)

/-- **Word-level multi-instance computational zero knowledge** (`WordMultiProofZK`), **novel to
this library**: every uniform strict oracle-PPT distinguisher `dist` (`IsOraclePPT encBool dist`)
given unary `n` and `ck ← Com.keyGen n` has negligible distinguishing advantage between the real
proof oracle (`sys.prove`, when `validStatement` holds) and the simulated proof oracle
(`sys.simulate`, when `validStatement` holds) across polynomially many adaptive issuance/spend
proof queries, using the total query decoder `proofQueryDecoder` on oracle query words.

The `[VOLEACT2026]` draft's `#proof-status` section identifies proof-system zero knowledge and
commitment hiding as inputs to a future unlinkability proof and leaves the reduction open, without
stating a zero-knowledge definition or multi-instance assumption and without giving a random-oracle
programming argument. The adaptive, multi-instance, common-`ck` form here is novel to this library
and specializes the distinguisher class to uniform strict oracle-PPT Turing machines
`IsOraclePPT encBool` over total decoded `ProofQuery` words, checking validity against
`Com`, `tag`, `S`, and `bound` inside `proofFunctionOracle` rather than restricting distinguishers
syntactically to valid queries.

*Relation to standard assumptions.* Neither follows from nor implies auxiliary-input zero knowledge
(`[Goldreich1998Fragments]` Definition 4.3.8, pp. 151–152).

*Why it is plausible and interface limitation.* As an interface assumption, `WordMultiProofZK` is
non-vacuous and rules out trivial leaks: a constant-output prover/simulator pair satisfies it
unconditionally while a witness-leaking prover fails with advantage `1` (witnessed in the
AnonymousToken unlinkability test module), establishing the conditional unlinkability reduction.
Inherited from `ProverSystem.simulate`, `WordProverSystem.simulate` receives only the honest
`Com.keyGen n` output `ck` and has no trapdoor, setup generation, or programmable-oracle
interface; concrete proof systems whose simulator relies on trapdoor setup or programmable-oracle
access require extending this oracle-free interface.
-/
def WordMultiProofZK (Com : WordOpeningCommitment)
    (tag : ℕ → List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (bound : ℕ → ℕ) (sys : WordProverSystem) : Prop :=
  Game.Indistinguishable
    (fun dist n => multiProofZKWordGame Com tag S bound sys dist true n)
    (fun dist n => multiProofZKWordGame Com tag S bound sys dist false n)
    (IsOraclePPT encBool)

/-- Word-level adaptive malicious-issuer unlinkability adversary operating on bit strings across
parameterized round counts `preRounds n` and `challengeSpends n`. -/
structure WordUnlinkAdversary where
  /-- Setup choice word encoding `InitOutput`, given `(n, ck)`. -/
  init : ℕ → List Bool → ProbComp (List Bool)
  /-- Issuance response word encoding `IssueResp`, given `(n, st, c0, pi0, c1, pi1)`. -/
  issue : ℕ → List Bool → List Bool → List Bool → List Bool → List Bool → ProbComp (List Bool)
  /-- Pre-challenge spend choice word encoding `PreSpendChoice`, given `(n, i, st)`. -/
  choosePre : ℕ → ℕ → List Bool → ProbComp (List Bool)
  /-- Pre-challenge finalization word encoding `SpendResp`, given
  `(n, i, st, nf, d, c', pi)`. -/
  finalizePre : ℕ → ℕ → List Bool → List Bool → ℕ → List Bool → List Bool → ProbComp (List Bool)
  /-- Challenge spend choice word encoding `ChallengeChoice`, given `(n, j, st)`. -/
  chooseChallenge : ℕ → ℕ → List Bool → ProbComp (List Bool)
  /-- Challenge finalization word encoding `SpendResp`, given
  `(n, j, st, nf, d, c', pi)`. -/
  finalizeChallenge :
    ℕ → ℕ → List Bool → List Bool → ℕ → List Bool → List Bool → ProbComp (List Bool)
  /-- Final challenge-bit guess `b' : Bool`, given `(n, st)`. -/
  guess : ℕ → List Bool → ProbComp Bool

namespace WordUnlinkAdversary

/-- Uniform strict PPT certificate for a `WordUnlinkAdversary`, bundling uniform strict PPT
certificates for all seven stages together with an additive per-round state-word growth bound
supporting `preRounds n + challengeSpends n` adaptive loop iterations. -/
structure IsPPT (A : WordUnlinkAdversary) : Prop where
  /-- `init` is uniform strict PPT in `(n, ck)`. -/
  init : IsPPTOn encParamInput encBits fun ⟨n, ck⟩ => A.init n ck
  /-- `issue` is uniform strict PPT in `(n, st, c0, pi0, c1, pi1)`. -/
  issue : IsPPTOn
    (encProd encUnary (encProd encBits (encProd encBits (encProd encBits
      (encProd encBits encBits)))))
    encBits
    fun ⟨n, st, c0, pi0, c1, pi1⟩ => A.issue n st c0 pi0 c1 pi1
  /-- `choosePre` is uniform strict PPT in `(n, i, st)`. -/
  choosePre : IsPPTOn (encProd encUnary (encProd encUnary encBits)) encBits
    fun ⟨n, i, st⟩ => A.choosePre n i st
  /-- `finalizePre` is uniform strict PPT in `(n, i, st, nf, d, c', pi)`. -/
  finalizePre : IsPPTOn
    (encProd encUnary (encProd encUnary (encProd encBits (encProd encBits
      (encProd encNat (encProd encBits encBits))))))
    encBits
    fun ⟨n, i, st, nf, d, c', pi⟩ => A.finalizePre n i st nf d c' pi
  /-- `chooseChallenge` is uniform strict PPT in `(n, j, st)`. -/
  chooseChallenge : IsPPTOn (encProd encUnary (encProd encUnary encBits)) encBits
    fun ⟨n, j, st⟩ => A.chooseChallenge n j st
  /-- `finalizeChallenge` is uniform strict PPT in `(n, j, st, nf, d, c', pi)`. -/
  finalizeChallenge : IsPPTOn
    (encProd encUnary (encProd encUnary (encProd encBits (encProd encBits
      (encProd encNat (encProd encBits encBits))))))
    encBits
    fun ⟨n, j, st, nf, d, c', pi⟩ => A.finalizeChallenge n j st nf d c' pi
  /-- `guess` is uniform strict PPT in `(n, st)`. -/
  guess : IsPPTOn (encProd encUnary encBits) encBool fun ⟨n, st⟩ => A.guess n st
  /-- Additive per-round state growth bound independent of prior state length `st.length`. -/
  exists_state_growth : ∃ c g : ℕ,
    (∀ n i st out, out ∈ (ProbComp.eval (A.choosePre n i st)).support →
      (preSpendChoiceDecoder.decode out).st.length ≤ st.length + c * (n + i + 1) ^ g) ∧
    (∀ n i st nf d c' pi out,
      out ∈ (ProbComp.eval (A.finalizePre n i st nf d c' pi)).support →
        (spendRespDecoder.decode out).st.length ≤
          st.length + c * (n + i + nf.length + (encNat d).length + c'.length + pi.length + 1) ^ g) ∧
    (∀ n j st out, out ∈ (ProbComp.eval (A.chooseChallenge n j st)).support →
      (challengeChoiceDecoder.decode out).st.length ≤ st.length + c * (n + j + 1) ^ g) ∧
    (∀ n j st nf d c' pi out,
      out ∈ (ProbComp.eval (A.finalizeChallenge n j st nf d c' pi)).support →
        (spendRespDecoder.decode out).st.length ≤
          st.length + c * (n + j + nf.length + (encNat d).length + c'.length + pi.length + 1) ^ g)

attribute [program_certificate] IsPPT.init IsPPT.issue IsPPT.choosePre IsPPT.finalizePre
  IsPPT.chooseChallenge IsPPT.finalizeChallenge IsPPT.guess

/-- Interpret `A : WordUnlinkAdversary` as a typed `UnlinkAdversary` at security parameter `n` and
round counts `(preRounds, challengeSpends)` using the total stage decoders. -/
def toTyped (A : WordUnlinkAdversary) (preRounds challengeSpends n : ℕ) :
    UnlinkAdversary (List Bool) (List Bool) (List Bool) (List Bool)
      (List Bool) (List Bool) (List Bool) (List Bool) preRounds challengeSpends where
  init ck := initOutputDecoder.decode <$> A.init n ck
  issue st c0 pi0 c1 pi1 := issueRespDecoder.decode <$> A.issue n st c0 pi0 c1 pi1
  choosePre i st := preSpendChoiceDecoder.decode <$> A.choosePre n i.val st
  finalizePre i st nf d c' pi := spendRespDecoder.decode <$> A.finalizePre n i.val st nf d c' pi
  chooseChallenge j st := challengeChoiceDecoder.decode <$> A.chooseChallenge n j.val st
  finalizeChallenge j st nf d c' pi :=
    spendRespDecoder.decode <$> A.finalizeChallenge n j.val st nf d c' pi
  guess st := A.guess n st

end WordUnlinkAdversary

end Interfaces

/-! ### 3. Word-level ZK distinguisher `zkDistinguisherWord` -/

section Helpers

private theorem length_decode_option_bits_le {raw pi : List Bool}
    (h : (Decoder.option Decoder.bits).decode raw = some pi) :
    pi.length ≤ raw.length := by
  cases raw with
  | nil => simp [Decoder.option] at h
  | cons _ t =>
    simp only [Decoder.option, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      List.tail_cons, Option.some.injEq] at h
    subst h
    simp [Decoder.bits]

/-- Encoded bit-length bound for `encCommitMsg`. -/
theorem length_encCommitMsg_le (nf ctx : List Bool) (bal : ℕ) :
    (encCommitMsg ⟨nf, ctx, bal⟩).length ≤
      2 * nf.length + 2 * ctx.length + (encNat bal).length + 3 := by
  enc_len [encCommitMsg_apply]

/-- Encoded bit-length bound for a spend `ProofQuery` under `encProofQuery`. -/
theorem length_encProofQuery_le (pk ctx nf : List Bool)
    (d : ℕ) (cPrime : List Bool) (bal : ℕ) (r : List Bool) (ref : ℕ)
    (sig nfPrime : List Bool) (tPrime : ℕ) (rPrime : List Bool) :
    (encProofQuery ⟨.spend ⟨pk, ctx, nf, d, cPrime⟩,
        .spend ⟨bal, r, ref, sig, nfPrime, tPrime, rPrime⟩⟩).length ≤
      4 * pk.length + 4 * ctx.length + 4 * nf.length + 4 * (encNat d).length +
        2 * cPrime.length + 2 * (encNat bal).length + 2 * r.length + 2 * (encNat ref).length +
        2 * sig.length + 2 * nfPrime.length + 2 * (encNat tPrime).length + rPrime.length + 21 := by
  enc_len [encProofQuery_apply, encProofStatement, encProofWitness, encOfEquiv_apply,
    proofStatementEquivSum, proofWitnessEquivSum, Equiv.coe_fn_mk, encSpendStmt_apply,
    encSpendWit_apply]

/-- `spendAdmissible` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_spendAdmissible {γ : Type} {encG : γ ↪ List Bool}
    {bound bal ref d : γ → ℕ}
    (hb : ComputableInPolyTime bound encG encNat)
    (hbal : ComputableInPolyTime bal encG encNat)
    (href : ComputableInPolyTime ref encG encNat)
    (hd : ComputableInPolyTime d encG encNat) :
    ComputableInPolyTime (fun g => spendAdmissible (bound g) (bal g) (ref g) (d g)) encG
      encBool := by
  have hsum := hbal.binary_add' href
  have h1 := (hd.binary_lt' hb).bool_and'
    ((hd.binary_le' hsum).bool_and' ((hsum.binary_sub' hd).binary_lt' hb))
  exact h1.of_enc_eq fun g => by
    simp only [spendAdmissible, Bool.decide_and]

/-- Prefix-truncated `ProofQuery` function oracle query returning decoded `Option Proof`. -/
noncomputable def queryProofWord (proofBound : ℕ → ℕ → ℕ) (n : ℕ) (ck : List Bool)
    (stmt : ProofStatement (List Bool) (List Bool) (List Bool) (List Bool))
    (wit : ProofWitness (List Bool) (List Bool) (List Bool)) :
    FunctionOracleComp Unit (Option (List Bool)) := do
  let qWord := encProofQuery ⟨stmt, wit⟩
  let raw ← List.take (1 + proofBound n (ck.length + qWord.length)) <$>
    ProbOracleComp.query ((), qWord)
  return (Decoder.option Decoder.bits).decode raw

/-- Every proof returned by `queryProofWord` satisfies the truncation length bound. -/
theorem mem_support_queryProofWord_length_le (proofBound : ℕ → ℕ → ℕ) (n : ℕ)
    (ck : List Bool)
    (stmt : ProofStatement (List Bool) (List Bool) (List Bool) (List Bool))
    (wit : ProofWitness (List Bool) (List Bool) (List Bool)) (pi : List Bool)
    (hpi : some pi ∈ (queryProofWord proofBound n ck stmt wit).support) :
    pi.length ≤ 1 + proofBound n (ck.length + (encProofQuery ⟨stmt, wit⟩).length) := by
  simp only [queryProofWord, OracleComp.supportWith_bind, Set.mem_iUnion, exists_prop] at hpi
  obtain ⟨raw, hraw, hdec⟩ := hpi
  simp only [OracleComp.supportWith_pure, Set.mem_singleton_iff] at hdec
  obtain ⟨w, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hraw
  exact (length_decode_option_bits_le hdec.symm).trans (List.length_take_le _ _)

/-- `queryProofWord` is uniform strict oracle PPT in its caller input. -/
theorem isOraclePPTOn_queryProofWord {Caller : Type} {encIn : Caller ↪ List Bool}
    {proofBound : ℕ → ℕ → ℕ}
    (hproofBound : ComputableInPolyTime (fun p : ℕ × ℕ => proofBound p.1 p.2)
      encNatPair encUnary)
    {nFn : Caller → ℕ} {ckFn : Caller → List Bool}
    {stmtFn : Caller → ProofStatement (List Bool) (List Bool) (List Bool) (List Bool)}
    {witFn : Caller → ProofWitness (List Bool) (List Bool) (List Bool)}
    (hn : ComputableInPolyTime nFn encIn encUnary)
    (hck : ComputableInPolyTime ckFn encIn encBits)
    (hstmt : ComputableInPolyTime stmtFn encIn encProofStatement)
    (hwit : ComputableInPolyTime witFn encIn encProofWitness) :
    IsOraclePPTOn encIn (encSilentOption encBits)
      (fun a => queryProofWord proofBound (nFn a) (ckFn a) (stmtFn a) (witFn a)) := by
  have hq : ComputableInPolyTime (fun a => encProofQuery ⟨stmtFn a, witFn a⟩) encIn encBits :=
    (encProofQuery_mk_polyTime hstmt hwit).encoding_comp
  have hlen : ComputableInPolyTime
      (fun a =>
        1 + proofBound (nFn a) ((ckFn a).length + (encProofQuery ⟨stmtFn a, witFn a⟩).length))
      encIn encUnary :=
    (ComputableInPolyTime.const 1).unary_add'
      (hproofBound.comp (hn.prod
        ((ComputableInPolyTime.length_bits_comp hck).unary_add'
          (ComputableInPolyTime.length_bits_comp hq))))
  exact ((IsOraclePPTOn.query_take () hq hlen).map
    (Decoder.option Decoder.bits).computableInPolyTime).congr fun a _ oracle s => by
      simp only [queryProofWord, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.map, Function.comp_def,
        Prod.map, id_eq]

private theorem take_encOption_bits_decode {bound : ℕ} (pi : List Bool)
    (hlen : pi.length + 1 ≤ bound) :
    (Decoder.option Decoder.bits).decode ((encSilentOption encBits (some pi)).take bound) =
      some pi := by
  have htake : (encSilentOption encBits (some pi)).take bound =
    encSilentOption encBits (some pi) := by
    exact List.take_of_length_le hlen
  rw [htake]
  exact (Decoder.option Decoder.bits).decode_enc (some pi)

/-- Running `queryProofWord` against `proofFunctionOracle` matches `realProofOracle` /
`simProofOracle` whenever `proofBound` bounds supported proofs. -/
theorem run_queryProofWord_proofFunctionOracle
    (Com : WordOpeningCommitment) (tag : ℕ → List Bool → ℕ → List Bool)
    (S : WordSignatureScheme) (bound : ℕ → ℕ) (sys : WordProverSystem)
    (proofBound : ℕ → ℕ → ℕ)
    (hproofBoundP : ∀ n ck stmtWord witWord pi,
      pi ∈ (ProbComp.eval (sys.prove n ck stmtWord witWord)).support →
        pi.length ≤ proofBound n (ck.length + stmtWord.length + witWord.length))
    (hproofBoundS : ∀ n ck stmtWord pi,
      pi ∈ (ProbComp.eval (sys.simulate n ck stmtWord)).support →
        pi.length ≤ proofBound n (ck.length + stmtWord.length))
    (hproofMono : ∀ n L₁ L₂, L₁ ≤ L₂ → proofBound n L₁ ≤ proofBound n L₂)
    (isReal : Bool) (n : ℕ) (ck : List Bool)
    (stmt : ProofStatement (List Bool) (List Bool) (List Bool) (List Bool))
    (wit : ProofWitness (List Bool) (List Bool) (List Bool)) :
    ProbComp.eval ((queryProofWord proofBound n ck stmt wit).run
        (proofFunctionOracle Com tag S bound sys isReal n ck)) =
      ProbComp.eval ((if isReal then
        realProofOracle (Com.openingCommitment n) (tag n) (S.toScheme n) (bound n)
          (sys.prover n) ck
      else
        simProofOracle (Com.openingCommitment n) (tag n) (S.toScheme n) (bound n)
          (sys.prover n) ck) ⟨stmt, wit⟩) := by
  simp only [queryProofWord, ProbOracleComp.run_bind, ProbOracleComp.run_map,
    ProbOracleComp.run_query, ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_pure, PMF.bind_map, Function.comp_def, proofFunctionOracle,
    proofQueryDecoder.decode_enc]
  by_cases hval :
      validStatement (Com.openingCommitment n) (tag n) (S.toScheme n) (bound n) ck stmt wit
  · cases isReal
    · simp only [Bool.false_eq_true, ↓reduceIte, hval, simProofOracle, ProbComp.eval_map,
        PMF.map, PMF.bind_bind, Function.comp_apply, PMF.pure_bind]
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun pi hpi => ?_
      have hlen : pi.length ≤ proofBound n (ck.length + (encProofStatement stmt).length) :=
        hproofBoundS n ck (encProofStatement stmt) pi hpi
      have harg : ck.length + (encProofStatement stmt).length ≤
          ck.length + (encProofQuery ⟨stmt, wit⟩).length := by
        enc_len [encProofQuery_apply]
      rw [take_encOption_bits_decode pi (by
        have hm := hlen.trans (hproofMono n _ _ harg)
        omega)]
      rfl
    · simp only [↓reduceIte, hval, realProofOracle, ProbComp.eval_map, PMF.map,
        PMF.bind_bind, Function.comp_apply, PMF.pure_bind]
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun pi hpi => ?_
      have hlen : pi.length ≤ proofBound n
          (ck.length + (encProofStatement stmt).length + (encProofWitness wit).length) :=
        hproofBoundP n ck (encProofStatement stmt) (encProofWitness wit) pi hpi
      have harg : ck.length + (encProofStatement stmt).length + (encProofWitness wit).length ≤
          ck.length + (encProofQuery ⟨stmt, wit⟩).length := by
        enc_len [encProofQuery_apply]
      rw [take_encOption_bits_decode pi (by
        have hm := hlen.trans (hproofMono n _ _ harg)
        omega)]
      rfl
  · cases isReal <;>
      simp [hval, realProofOracle, simProofOracle, ProbComp.eval_pure, Decoder.option]

/-- Per-round additive adversary state growth bound for a spend round given commitment and
proof length caps. -/
def spendStepMax (cg dg n roundMax nfCap bndBitsL comMax piMax : ℕ) : ℕ :=
  cg * (n + roundMax + 1) ^ dg +
    cg * (n + roundMax + nfCap + bndBitsL + comMax + piMax + 1) ^ dg

end Helpers

section PauseTypes

/-- Word-level pause result returned by the simulator pause prefix (`runPauseWord`). -/
structure WordPauseResult where
  /-- Real note message submitted as left hiding challenge. -/
  msgReal : CommitMsg (List Bool) (List Bool)
  /-- Dummy note message submitted as right hiding challenge. -/
  msgDummy : CommitMsg (List Bool) (List Bool)
  /-- Word-level resumable continuation after receiving challenge commitment `cStar`. -/
  cont : WordSimContinuation

/-- Word encoding of `WordPauseResult`. -/
dec_structure encWordPauseResult wordPauseResultDecoder : WordPauseResult where
  msgReal : commitMsgDecoder, msgDummy : commitMsgDecoder, cont : wordSimContinuationDecoder

attribute [fun_prop] encWordPauseResult_msgReal_polyTime encWordPauseResult_msgDummy_polyTime
  encWordPauseResult_cont_polyTime encWordPauseResult_mk_polyTime

end PauseTypes

end Cslib.Crypto.AnonymousToken.Unlinkability
