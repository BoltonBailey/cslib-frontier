/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate


public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Sum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Crypto.Computational.Commitment.Basic
public import CslibFrontier.Crypto.Computational.Encryption.Basic
public import CslibFrontier.Crypto.Computational.WordSignature
public import CslibFrontier.Crypto.Protocols.AnonymousToken.PolyTime
public import CslibFrontier.Crypto.Protocols.AnonymousToken.Unlinkability
public import CslibFrontier.Languages.Probabilistic.UniformNat
-- `import all`: reads private `Unlinkability` definitions (`PauseResult`, `runPause`,
-- `resumeAfterCom`, `preLoopSim`, `challengeLoopSim`) for exact law equalities.
import all CslibFrontier.Crypto.Protocols.AnonymousToken.Unlinkability
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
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
enc_structure encCommitMsg : CommitMsg (List Bool) (List Bool) where
  nf : encBits, ctx : encBits, bal : encNat

attribute [fun_prop] encCommitMsg_nf_polyTime encCommitMsg_ctx_polyTime
  encCommitMsg_bal_polyTime encCommitMsg_mk_polyTime

/-- Total decoder for `encCommitMsg`. -/
def commitMsgDecoder : Decoder encCommitMsg :=
  (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits Decoder.nat)).map
    (fun (nf, ctx, bal) => ⟨nf, ctx, bal⟩)
    (fun m => (m.nf, m.ctx, m.bal))
    (fun _ => rfl)
    (fun (nf, ctx, bal) => (encCommitMsg_apply ⟨nf, ctx, bal⟩).symm)

/-- Word encoding of an issuance proof statement `(ctx, c, t)`. -/
enc_structure encIssueStmt : IssueStmt (List Bool) (List Bool) where
  ctx : encBits, c : encBits, t : encNat

attribute [fun_prop] encIssueStmt_ctx_polyTime encIssueStmt_c_polyTime
  encIssueStmt_t_polyTime encIssueStmt_mk_polyTime

/-- Total decoder for `encIssueStmt`. -/
def issueStmtDecoder : Decoder encIssueStmt :=
  (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits Decoder.nat)).map
    (fun (ctx, c, t) => ⟨ctx, c, t⟩)
    (fun st => (st.ctx, st.c, st.t))
    (fun _ => rfl)
    (fun (ctx, c, t) => (encIssueStmt_apply ⟨ctx, c, t⟩).symm)

/-- Word encoding of a spend proof statement `(pk, ctx, nf, d, c')`. -/
enc_structure encSpendStmt : SpendStmt (List Bool) (List Bool) (List Bool) (List Bool) where
  pk : encBits, ctx : encBits, nf : encBits, d : encNat, cPrime : encBits

attribute [fun_prop] encSpendStmt_pk_polyTime encSpendStmt_ctx_polyTime
  encSpendStmt_nf_polyTime encSpendStmt_d_polyTime encSpendStmt_cPrime_polyTime
  encSpendStmt_mk_polyTime

/-- Total decoder for `encSpendStmt`. -/
def spendStmtDecoder : Decoder encSpendStmt :=
  (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits
      (Decoder.pair Decoder.nat Decoder.bits)))).map
    (fun (pk, ctx, nf, d, cPrime) => ⟨pk, ctx, nf, d, cPrime⟩)
    (fun st => (st.pk, st.ctx, st.nf, st.d, st.cPrime))
    (fun _ => rfl)
    (fun (pk, ctx, nf, d, cPrime) => (encSpendStmt_apply ⟨pk, ctx, nf, d, cPrime⟩).symm)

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
enc_structure encIssueWit : IssueWit (List Bool) (List Bool) where
  nf : encBits, r : encBits

attribute [fun_prop] encIssueWit_nf_polyTime encIssueWit_r_polyTime encIssueWit_mk_polyTime

/-- Total decoder for `encIssueWit`. -/
def issueWitDecoder : Decoder encIssueWit :=
  (Decoder.pair Decoder.bits Decoder.bits).map
    (fun (nf, r) => ⟨nf, r⟩)
    (fun w => (w.nf, w.r))
    (fun _ => rfl)
    (fun (nf, r) => (encIssueWit_apply ⟨nf, r⟩).symm)

/-- Word encoding of a spend witness `(t, r, x, s, nf', t', r')`. -/
enc_structure encSpendWit : SpendWit (List Bool) (List Bool) (List Bool) where
  t : encNat, r : encBits, x : encNat, s : encBits, nfPrime : encBits, tPrime : encNat,
  rPrime : encBits

attribute [fun_prop] encSpendWit_t_polyTime encSpendWit_r_polyTime encSpendWit_x_polyTime
  encSpendWit_s_polyTime encSpendWit_nfPrime_polyTime encSpendWit_tPrime_polyTime
  encSpendWit_rPrime_polyTime encSpendWit_mk_polyTime

/-- Total decoder for `encSpendWit`. -/
def spendWitDecoder : Decoder encSpendWit :=
  (Decoder.pair Decoder.nat (Decoder.pair Decoder.bits (Decoder.pair Decoder.nat
      (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits (Decoder.pair Decoder.nat
        Decoder.bits)))))).map
    (fun (t, r, x, s, nfPrime, tPrime, rPrime) => ⟨t, r, x, s, nfPrime, tPrime, rPrime⟩)
    (fun w => (w.t, w.r, w.x, w.s, w.nfPrime, w.tPrime, w.rPrime))
    (fun _ => rfl)
    (fun (t, r, x, s, nfPrime, tPrime, rPrime) =>
      (encSpendWit_apply ⟨t, r, x, s, nfPrime, tPrime, rPrime⟩).symm)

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
enc_structure encProofQuery :
    ProofQuery (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) where
  stmt : encProofStatement, wit : encProofWitness

attribute [fun_prop] encProofQuery_stmt_polyTime encProofQuery_wit_polyTime
  encProofQuery_mk_polyTime

/-- Total decoder for `encProofQuery`. -/
def proofQueryDecoder : Decoder encProofQuery :=
  (Decoder.pair proofStatementDecoder proofWitnessDecoder).map
    (fun (stmt, wit) => ⟨stmt, wit⟩)
    (fun q => (q.stmt, q.wit))
    (fun _ => rfl)
    (fun (stmt, wit) => (encProofQuery_apply ⟨stmt, wit⟩).symm)

/-- Word encoding of `InitOutput`. -/
enc_structure encInitOutput : InitOutput (List Bool) (List Bool) (List Bool) where
  pk : encBits, ctx : encBits, t0 : encNat, t1 : encNat, st : encBits

attribute [fun_prop] encInitOutput_pk_polyTime encInitOutput_ctx_polyTime
  encInitOutput_t0_polyTime encInitOutput_t1_polyTime encInitOutput_st_polyTime
  encInitOutput_mk_polyTime

/-- Total decoder for `encInitOutput`. -/
def initOutputDecoder : Decoder encInitOutput :=
  (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits (Decoder.pair Decoder.nat
      (Decoder.pair Decoder.nat Decoder.bits)))).map
    (fun (pk, ctx, t0, t1, st) => ⟨pk, ctx, t0, t1, st⟩)
    (fun o => (o.pk, o.ctx, o.t0, o.t1, o.st))
    (fun _ => rfl)
    (fun (pk, ctx, t0, t1, st) => (encInitOutput_apply ⟨pk, ctx, t0, t1, st⟩).symm)

/-- Word encoding of `IssueResp`. -/
enc_structure encIssueResp : IssueResp (List Bool) (List Bool) where
  s0 : encBits, s1 : encBits, st : encBits

attribute [fun_prop] encIssueResp_s0_polyTime encIssueResp_s1_polyTime
  encIssueResp_st_polyTime encIssueResp_mk_polyTime

/-- Total decoder for `encIssueResp`. -/
def issueRespDecoder : Decoder encIssueResp :=
  (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits Decoder.bits)).map
    (fun (s0, s1, st) => ⟨s0, s1, st⟩)
    (fun r => (r.s0, r.s1, r.st))
    (fun _ => rfl)
    (fun (s0, s1, st) => (encIssueResp_apply ⟨s0, s1, st⟩).symm)

/-- Word encoding of `PreSpendChoice`. -/
enc_structure encPreSpendChoice : PreSpendChoice (List Bool) where
  client : encBool, debit : encNat, st : encBits

attribute [fun_prop] encPreSpendChoice_client_polyTime encPreSpendChoice_debit_polyTime
  encPreSpendChoice_st_polyTime encPreSpendChoice_mk_polyTime

/-- Total decoder for `encPreSpendChoice`. -/
def preSpendChoiceDecoder : Decoder encPreSpendChoice :=
  (Decoder.pair Decoder.bool (Decoder.pair Decoder.nat Decoder.bits)).map
    (fun (client, debit, st) => ⟨client, debit, st⟩)
    (fun c => (c.client, c.debit, c.st))
    (fun _ => rfl)
    (fun (client, debit, st) => (encPreSpendChoice_apply ⟨client, debit, st⟩).symm)

/-- Word encoding of `SpendResp`. -/
enc_structure encSpendResp : SpendResp (List Bool) (List Bool) where
  refund : encNat, sig : encBits, st : encBits

attribute [fun_prop] encSpendResp_refund_polyTime encSpendResp_sig_polyTime
  encSpendResp_st_polyTime encSpendResp_mk_polyTime

/-- Total decoder for `encSpendResp`. -/
def spendRespDecoder : Decoder encSpendResp :=
  (Decoder.pair Decoder.nat (Decoder.pair Decoder.bits Decoder.bits)).map
    (fun (refund, sig, st) => ⟨refund, sig, st⟩)
    (fun r => (r.refund, r.sig, r.st))
    (fun _ => rfl)
    (fun (refund, sig, st) => (encSpendResp_apply ⟨refund, sig, st⟩).symm)

/-- Word encoding of `ChallengeChoice`. -/
enc_structure encChallengeChoice : ChallengeChoice (List Bool) where
  debit : encNat, st : encBits

attribute [fun_prop] encChallengeChoice_debit_polyTime encChallengeChoice_st_polyTime
  encChallengeChoice_mk_polyTime

/-- Total decoder for `encChallengeChoice`. -/
def challengeChoiceDecoder : Decoder encChallengeChoice :=
  (Decoder.pair Decoder.nat Decoder.bits).map
    (fun (debit, st) => ⟨debit, st⟩)
    (fun c => (c.debit, c.st))
    (fun _ => rfl)
    (fun (debit, st) => (encChallengeChoice_apply ⟨debit, st⟩).symm)

/-- Word encoding of `ClientNote`. -/
enc_structure encClientNote : ClientNote (List Bool) (List Bool) (List Bool) (List Bool) where
  nf : encBits, bal : encNat, r : encBits, com : encBits, ref : encNat, sig : encBits

attribute [fun_prop] encClientNote_nf_polyTime encClientNote_bal_polyTime
  encClientNote_r_polyTime encClientNote_com_polyTime encClientNote_ref_polyTime
  encClientNote_sig_polyTime encClientNote_mk_polyTime

/-- Word encoding of `SimNote`. -/
enc_structure encSimNote : SimNote (List Bool) where
  nf : encBits, bal : encNat, ref : encNat

attribute [fun_prop] encSimNote_nf_polyTime encSimNote_bal_polyTime
  encSimNote_ref_polyTime encSimNote_mk_polyTime

/-- Total decoder for `encSimNote`. -/
def simNoteDecoder : Decoder encSimNote :=
  (Decoder.pair Decoder.bits (Decoder.pair Decoder.nat Decoder.nat)).map
    (fun (nf, bal, ref) => ⟨nf, bal, ref⟩)
    (fun n => (n.nf, n.bal, n.ref))
    (fun _ => rfl)
    (fun (nf, bal, ref) => (encSimNote_apply ⟨nf, bal, ref⟩).symm)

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
enc_structure encWordContIssue0 : WordContIssue0 where
  b : encBool, pk : encBits, ctx : encBits, t0 : encNat, t1 : encNat, st : encBits,
  nf0 : encBits

attribute [fun_prop] encWordContIssue0_b_polyTime encWordContIssue0_pk_polyTime
  encWordContIssue0_ctx_polyTime encWordContIssue0_t0_polyTime encWordContIssue0_t1_polyTime
  encWordContIssue0_st_polyTime encWordContIssue0_nf0_polyTime encWordContIssue0_mk_polyTime

/-- Total decoder for `encWordContIssue0`. -/
def wordContIssue0Decoder : Decoder encWordContIssue0 :=
  (Decoder.pair Decoder.bool (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits
    (Decoder.pair Decoder.nat (Decoder.pair Decoder.nat (Decoder.pair Decoder.bits
      Decoder.bits)))))).map
    (fun (b, pk, ctx, t0, t1, st, nf0) => ⟨b, pk, ctx, t0, t1, st, nf0⟩)
    (fun v => (v.b, v.pk, v.ctx, v.t0, v.t1, v.st, v.nf0))
    (fun _ => rfl)
    (fun (b, pk, ctx, t0, t1, st, nf0) =>
      (encWordContIssue0_apply ⟨b, pk, ctx, t0, t1, st, nf0⟩).symm)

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
enc_structure encWordContIssue1 : WordContIssue1 where
  b : encBool, pk : encBits, ctx : encBits, t0 : encNat, t1 : encNat, st : encBits,
  nf0 : encBits, c0 : encBits, pi0 : encBits, nf1 : encBits

attribute [fun_prop] encWordContIssue1_b_polyTime encWordContIssue1_pk_polyTime
  encWordContIssue1_ctx_polyTime encWordContIssue1_t0_polyTime encWordContIssue1_t1_polyTime
  encWordContIssue1_st_polyTime encWordContIssue1_nf0_polyTime encWordContIssue1_c0_polyTime
  encWordContIssue1_pi0_polyTime encWordContIssue1_nf1_polyTime encWordContIssue1_mk_polyTime

/-- Total decoder for `encWordContIssue1`. -/
def wordContIssue1Decoder : Decoder encWordContIssue1 :=
  (Decoder.pair Decoder.bool (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits
    (Decoder.pair Decoder.nat (Decoder.pair Decoder.nat (Decoder.pair Decoder.bits
      (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits
        (Decoder.pair Decoder.bits Decoder.bits))))))))).map
    (fun (b, pk, ctx, t0, t1, st, nf0, c0, pi0, nf1) => ⟨b, pk, ctx, t0, t1, st, nf0, c0, pi0, nf1⟩)
    (fun v => (v.b, v.pk, v.ctx, v.t0, v.t1, v.st, v.nf0, v.c0, v.pi0, v.nf1))
    (fun _ => rfl)
    (fun (b, pk, ctx, t0, t1, st, nf0, c0, pi0, nf1) =>
      (encWordContIssue1_apply ⟨b, pk, ctx, t0, t1, st, nf0, c0, pi0, nf1⟩).symm)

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
enc_structure encWordContPre : WordContPre where
  b : encBool, pk : encBits, ctx : encBits, note0 : encSimNote, note1 : encSimNote,
  cClient : encBool, d : encNat, st : encBits, nfPrime : encBits, tPrime : encNat, i : encUnary

attribute [fun_prop] encWordContPre_b_polyTime encWordContPre_pk_polyTime
  encWordContPre_ctx_polyTime encWordContPre_note0_polyTime encWordContPre_note1_polyTime
  encWordContPre_cClient_polyTime encWordContPre_d_polyTime encWordContPre_st_polyTime
  encWordContPre_nfPrime_polyTime encWordContPre_tPrime_polyTime encWordContPre_i_polyTime
  encWordContPre_mk_polyTime

/-- Total decoder for `encWordContPre`. -/
def wordContPreDecoder : Decoder encWordContPre :=
  (Decoder.pair Decoder.bool (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits
    (Decoder.pair simNoteDecoder (Decoder.pair simNoteDecoder (Decoder.pair Decoder.bool
      (Decoder.pair Decoder.nat (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits
        (Decoder.pair Decoder.nat Decoder.unary)))))))))).map
    (fun (b, pk, ctx, n0, n1, cClient, d, st, nfPrime, tPrime, i) =>
      ⟨b, pk, ctx, n0, n1, cClient, d, st, nfPrime, tPrime, i⟩)
    (fun v => (v.b, v.pk, v.ctx, v.note0, v.note1, v.cClient, v.d, v.st, v.nfPrime, v.tPrime, v.i))
    (fun _ => rfl)
    (fun (b, pk, ctx, n0, n1, cClient, d, st, nfPrime, tPrime, i) =>
      (encWordContPre_apply ⟨b, pk, ctx, n0, n1, cClient, d, st, nfPrime, tPrime, i⟩).symm)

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
enc_structure encWordContChal : WordContChal where
  pk : encBits, ctx : encBits, noteAct : encSimNote, balOther : encNat, refOther : encNat,
  st : encBits, d : encNat, nfPrime : encBits, tPrime : encNat, j : encUnary

attribute [fun_prop] encWordContChal_pk_polyTime encWordContChal_ctx_polyTime
  encWordContChal_noteAct_polyTime encWordContChal_balOther_polyTime
  encWordContChal_refOther_polyTime encWordContChal_st_polyTime encWordContChal_d_polyTime
  encWordContChal_nfPrime_polyTime encWordContChal_tPrime_polyTime
  encWordContChal_j_polyTime encWordContChal_mk_polyTime

/-- Total decoder for `encWordContChal`. -/
def wordContChalDecoder : Decoder encWordContChal :=
  (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits (Decoder.pair simNoteDecoder
    (Decoder.pair Decoder.nat (Decoder.pair Decoder.nat (Decoder.pair Decoder.bits
      (Decoder.pair Decoder.nat (Decoder.pair Decoder.bits
        (Decoder.pair Decoder.nat Decoder.unary))))))))).map
    (fun (pk, ctx, nAct, balO, refO, st, d, nfPrime, tPrime, j) =>
      ⟨pk, ctx, nAct, balO, refO, st, d, nfPrime, tPrime, j⟩)
    (fun v => (v.pk, v.ctx, v.noteAct, v.balOther, v.refOther, v.st, v.d, v.nfPrime, v.tPrime, v.j))
    (fun _ => rfl)
    (fun (pk, ctx, nAct, balO, refO, st, d, nfPrime, tPrime, j) =>
      (encWordContChal_apply ⟨pk, ctx, nAct, balO, refO, st, d, nfPrime, tPrime, j⟩).symm)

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

/-- Tagged sum representation of `WordSimContinuation`. -/
abbrev WordSimContSum :=
  WordContIssue0 ⊕ WordContIssue1 ⊕ WordContPre ⊕ WordContChal ⊕ Bool

/-- Equivalence between `WordSimContinuation` and `WordSimContSum`. -/
def wordSimContEquiv : WordSimContinuation ≃ WordSimContSum where
  toFun
    | .issue0 v => .inl v
    | .issue1 v => .inr (.inl v)
    | .pre v => .inr (.inr (.inl v))
    | .chal v => .inr (.inr (.inr (.inl v)))
    | .done res => .inr (.inr (.inr (.inr res)))
  invFun
    | .inl v => .issue0 v
    | .inr (.inl v) => .issue1 v
    | .inr (.inr (.inl v)) => .pre v
    | .inr (.inr (.inr (.inl v))) => .chal v
    | .inr (.inr (.inr (.inr res))) => .done res
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with x | x | x | x | x
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl

/-- Word encoding of `WordSimContinuation`. -/
abbrev encWordSimContinuation : WordSimContinuation ↪ List Bool :=
  encOfEquiv wordSimContEquiv
    (encSum encWordContIssue0 (encSum encWordContIssue1
      (encSum encWordContPre (encSum encWordContChal encBool))))

/-- Total decoder for `encWordSimContinuation`. -/
def wordSimContinuationDecoder : Decoder encWordSimContinuation :=
  (Decoder.sum wordContIssue0Decoder (Decoder.sum wordContIssue1Decoder
      (Decoder.sum wordContPreDecoder (Decoder.sum wordContChalDecoder Decoder.bool)))).map
    wordSimContEquiv.symm wordSimContEquiv wordSimContEquiv.left_inv
    (fun s => by rcases s with _ | _ | _ | _ | _ <;> rfl)

/-- Polynomial-time elimination of `WordSimContinuation` paired with a captured input. -/
theorem computableInPolyTime_wordSimContElimSnd {γ δ : Type}
    {eg : γ ↪ List Bool} {ed : δ ↪ List Bool}
    {onIssue0 : γ → WordContIssue0 → δ}
    {onIssue1 : γ → WordContIssue1 → δ}
    {onPre : γ → WordContPre → δ}
    {onChal : γ → WordContChal → δ}
    {onDone : γ → Bool → δ}
    (h0 : ComputableInPolyTime (fun p : γ × WordContIssue0 => onIssue0 p.1 p.2)
      (encPair eg encWordContIssue0) ed)
    (h1 : ComputableInPolyTime (fun p : γ × WordContIssue1 => onIssue1 p.1 p.2)
      (encPair eg encWordContIssue1) ed)
    (hpre : ComputableInPolyTime (fun p : γ × WordContPre => onPre p.1 p.2)
      (encPair eg encWordContPre) ed)
    (hchal : ComputableInPolyTime (fun p : γ × WordContChal => onChal p.1 p.2)
      (encPair eg encWordContChal) ed)
    (hdone : ComputableInPolyTime (fun p : γ × Bool => onDone p.1 p.2)
      (encPair eg encBool) ed) :
    ComputableInPolyTime
      (fun p : γ × WordSimContinuation =>
        match p.2 with
        | .issue0 v => onIssue0 p.1 v
        | .issue1 v => onIssue1 p.1 v
        | .pre v => onPre p.1 v
        | .chal v => onChal p.1 v
        | .done res => onDone p.1 res)
      (encPair eg encWordSimContinuation) ed := by
  have h3 := ComputableInPolyTime.sumElimSnd hchal hdone
  have h2 := ComputableInPolyTime.sumElimSnd
    (right := fun a => Sum.elim (onChal a) (onDone a)) hpre h3
  have h1' := ComputableInPolyTime.sumElimSnd
    (right := fun a => Sum.elim (onPre a) (Sum.elim (onChal a) (onDone a))) h1 h2
  have hS := ComputableInPolyTime.sumElimSnd
    (right := fun a => Sum.elim (onIssue1 a)
      (Sum.elim (onPre a) (Sum.elim (onChal a) (onDone a)))) h0 h1'
  have hconv :
      ComputableInPolyTime (fun p : γ × WordSimContinuation => (p.1, wordSimContEquiv p.2))
        (encPair eg encWordSimContinuation)
        (encPair eg (encSum encWordContIssue0 (encSum encWordContIssue1
          (encSum encWordContPre (encSum encWordContChal encBool))))) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  refine (hS.comp hconv).of_enc_eq fun p => ?_
  cases h : p.2 <;> simp [h, wordSimContEquiv]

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
enc_structure encWordUnlinkHidingState : WordUnlinkHidingState where
  ck : encBits, dummyNf : encBits, b : encBool, hop : encUnary, cont : encWordSimContinuation

attribute [fun_prop] encWordUnlinkHidingState_ck_polyTime
  encWordUnlinkHidingState_dummyNf_polyTime encWordUnlinkHidingState_b_polyTime
  encWordUnlinkHidingState_hop_polyTime encWordUnlinkHidingState_cont_polyTime
  encWordUnlinkHidingState_mk_polyTime

/-- Total decoder for `encWordUnlinkHidingState`. -/
def wordUnlinkHidingStateDecoder : Decoder encWordUnlinkHidingState :=
  (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits (Decoder.pair Decoder.bool
      (Decoder.pair Decoder.unary wordSimContinuationDecoder)))).map
    (fun (ck, dummyNf, b, hop, cont) => ⟨ck, dummyNf, b, hop, cont⟩)
    (fun s => (s.ck, s.dummyNf, s.b, s.hop, s.cont))
    (fun _ => rfl)
    (fun (ck, dummyNf, b, hop, cont) =>
      (encWordUnlinkHidingState_apply ⟨ck, dummyNf, b, hop, cont⟩).symm)

end Encodings

/-! ### 2. Word-level protocol interfaces and novel `WordMultiProofZK` assumption -/

section Interfaces

/-- Encoding of `(n, w₀, w₁, w₂)` for uniform polynomial-time commitment/proof evaluation. -/
abbrev encSecWordTriple : (ℕ × List Bool × List Bool × List Bool) ↪ List Bool :=
  encPair encUnary (encPair encBits (encPair encBits encBits))

/-- Encoding of a security-parameter, key, and bound triple `(n, ck, bound)`. -/
abbrev encSecParamKeyBound : (ℕ × List Bool × ℕ) ↪ List Bool :=
  encPair encUnary (encPair encBits encNat)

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

/-- Typed `OpeningCommitment` view at security parameter `n`, committing to `encCommitMsg m`. -/
def openingCommitment (Com : WordOpeningCommitment) (n : ℕ) :
    OpeningCommitment (List Bool) (CommitMsg (List Bool) (List Bool)) (List Bool) (List Bool) where
  keyGen := Com.keyGen n
  openSample := Com.openSample n
  eval ck m r := Com.eval n ck (encCommitMsg m) r

/-- Underlying `CommitmentScheme` over key type `ℕ × List Bool`, exposing `(n, ck)` via
`encPair encUnary encBits`. Every word is admissible (`ValidMessage _ _ := True`) so hiding
reductions need not filter malformed words, which requires `Com` to hide messages across arbitrary
word lengths (length-hiding). -/
noncomputable def toCommitmentScheme (Com : WordOpeningCommitment) :
    CommitmentScheme (ℕ × List Bool) where
  encodeKey := encPair encUnary encBits
  ValidMessage _ _ := True
  commitDist k msg := (ProbComp.eval (Com.openSample k.1)).map fun r => (Com.eval k.1 k.2 msg r, r)
  verify k msg c r := decide (Com.eval k.1 k.2 msg r = c)
  validMessage_of_verify _ _ _ _ _ := trivial
  verify_of_mem_support k msg co _ hmem := by
    simp only [PMF.mem_support_map_iff] at hmem
    rcases hmem with ⟨r, _, hco⟩
    subst hco
    simp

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
    (encPair encUnary (encPair encBits encBits)) encBits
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
  refine ⟨fun n L => max (cp * (2 * n + 2 * L + 5) ^ dp) (cs * (2 * n + 2 * L + 3) ^ ds),
    by fun_prop, fun n L₁ L₂ hL => ?_, fun n ck stmtWord witWord pi hpi => ?_,
    fun n ck stmtWord pi hpi => ?_⟩
  · exact max_le_max
      (Nat.mul_le_mul_left cp (Nat.pow_le_pow_left (by omega) dp))
      (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (by omega) ds))
  · have h := hlenP (n, ck, stmtWord, witWord) pi hpi
    simp only [encBits_apply, encUnary_apply, List.length_replicate, length_encPair] at h
    have hle : cp * (2 * n + 1 + (2 * ck.length + 1 +
        (2 * stmtWord.length + 1 + witWord.length)) + 1) ^ dp ≤
        cp * (2 * n + 2 * (ck.length + stmtWord.length + witWord.length) + 5) ^ dp :=
      Nat.mul_le_mul_left cp (Nat.pow_le_pow_left (by omega) dp)
    exact (h.trans hle).trans (le_max_left _ _)
  · have h := hlenS (n, ck, stmtWord) pi hpi
    simp only [encBits_apply, encUnary_apply, List.length_replicate, length_encPair] at h
    have hle : cs * (2 * n + 1 + (2 * ck.length + 1 + stmtWord.length) + 1) ^ ds ≤
        cs * (2 * n + 2 * (ck.length + stmtWord.length) + 3) ^ ds :=
      Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (by omega) ds)
    exact (h.trans hle).trans (le_max_right _ _)

end WordProverSystem

/-- Word-level real/simulated proof oracle answering encoded `ProofQuery` requests with encoded
`Option Proof` replies. -/
def proofWordOracle (Com : WordOpeningCommitment)
    (tag : ℕ → List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (bound : ℕ → ℕ) (sys : WordProverSystem) (isReal : Bool) (n : ℕ) (ck : List Bool)
    (req : Unit × List Bool) : ProbComp (List Bool) :=
  let q := proofQueryDecoder.decode req.2
  if validStatement (Com.openingCommitment n) (tag n) (S.toScheme n) (bound n) ck q.stmt q.wit
  then
    let comp := if isReal then (sys.prover n).prove ck q.stmt q.wit
      else (sys.prover n).simulate ck q.stmt
    (fun pi => encOption encBits (some pi)) <$> comp
  else
    pure (encOption encBits none)

/-- Word-level multi-instance ZK distinguishing game for VOLE-ACT issuance and spend proofs. -/
noncomputable def multiProofZKWordGame (Com : WordOpeningCommitment)
    (tag : ℕ → List Bool → ℕ → List Bool) (S : WordSignatureScheme)
    (bound : ℕ → ℕ) (sys : WordProverSystem)
    (dist : ℕ → List Bool → WordOracleComp Unit Bool) (isReal : Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let ck ← Com.keyGen n
    (dist n ck).run (proofWordOracle Com tag S bound sys isReal n ck)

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
`Com`, `tag`, `S`, and `bound` inside `proofWordOracle` rather than restricting distinguishers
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
    (encPair encUnary (encPair encBits (encPair encBits (encPair encBits
      (encPair encBits encBits)))))
    encBits
    fun ⟨n, st, c0, pi0, c1, pi1⟩ => A.issue n st c0 pi0 c1 pi1
  /-- `choosePre` is uniform strict PPT in `(n, i, st)`. -/
  choosePre : IsPPTOn (encPair encUnary (encPair encUnary encBits)) encBits
    fun ⟨n, i, st⟩ => A.choosePre n i st
  /-- `finalizePre` is uniform strict PPT in `(n, i, st, nf, d, c', pi)`. -/
  finalizePre : IsPPTOn
    (encPair encUnary (encPair encUnary (encPair encBits (encPair encBits
      (encPair encNat (encPair encBits encBits))))))
    encBits
    fun ⟨n, i, st, nf, d, c', pi⟩ => A.finalizePre n i st nf d c' pi
  /-- `chooseChallenge` is uniform strict PPT in `(n, j, st)`. -/
  chooseChallenge : IsPPTOn (encPair encUnary (encPair encUnary encBits)) encBits
    fun ⟨n, j, st⟩ => A.chooseChallenge n j st
  /-- `finalizeChallenge` is uniform strict PPT in `(n, j, st, nf, d, c', pi)`. -/
  finalizeChallenge : IsPPTOn
    (encPair encUnary (encPair encUnary (encPair encBits (encPair encBits
      (encPair encNat (encPair encBits encBits))))))
    encBits
    fun ⟨n, j, st, nf, d, c', pi⟩ => A.finalizeChallenge n j st nf d c' pi
  /-- `guess` is uniform strict PPT in `(n, st)`. -/
  guess : IsPPTOn (encPair encUnary encBits) encBool fun ⟨n, st⟩ => A.guess n st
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

private theorem length_encOption_none {α : Type} (e : α ↪ List Bool) :
    (encOption e none).length = 0 := rfl

private theorem length_encOption_some {α : Type} (e : α ↪ List Bool) (x : α) :
    (encOption e (some x)).length = (e x).length + 1 := rfl

private theorem length_encCommitMsg_le (nf ctx : List Bool) (bal : ℕ) :
    (encCommitMsg ⟨nf, ctx, bal⟩).length ≤
      2 * nf.length + 2 * ctx.length + (encNat bal).length + 3 := by
  simp only [encCommitMsg_apply, length_encPair, encBits_apply]
  omega

private theorem length_encProofQuery_le (pk ctx nf : List Bool)
    (d : ℕ) (cPrime : List Bool) (bal : ℕ) (r : List Bool) (ref : ℕ)
    (sig nfPrime : List Bool) (tPrime : ℕ) (rPrime : List Bool) :
    (encProofQuery ⟨.spend ⟨pk, ctx, nf, d, cPrime⟩,
        .spend ⟨bal, r, ref, sig, nfPrime, tPrime, rPrime⟩⟩).length ≤
      4 * pk.length + 4 * ctx.length + 4 * nf.length + 4 * (encNat d).length +
        2 * cPrime.length + 2 * (encNat bal).length + 2 * r.length + 2 * (encNat ref).length +
        2 * sig.length + 2 * nfPrime.length + 2 * (encNat tPrime).length + rPrime.length + 21 := by
  simp only [encProofQuery_apply, encProofStatement, encProofWitness, encOfEquiv_apply,
    proofStatementEquivSum, proofWitnessEquivSum, Equiv.coe_fn_mk, length_encSum, Sum.elim_inr,
    encSpendStmt_apply, encSpendWit_apply, length_encPair, encBits_apply]
  omega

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
  have h1 : ComputableInPolyTime (fun g =>
      decide (d g < bound g) &&
        (decide (d g ≤ bal g + ref g) && decide (bal g + ref g - d g < bound g))) encG encBool := by
    fun_prop
  exact h1.of_enc_eq fun g => by
    simp only [spendAdmissible, Bool.decide_and]

private theorem isOraclePPTOn_optionBranch {Caller α β : Type}
    {encIn : Caller ↪ List Bool} {encA : α ↪ List Bool} {encOut : β ↪ List Bool}
    (dflt : α) {opt : Caller → Option α}
    (hopt : ComputableInPolyTime opt encIn (encOption encA))
    {onNone : Caller → WordOracleComp Unit β}
    {onSome : Caller → α → WordOracleComp Unit β}
    (hNone : IsOraclePPTOn encIn encOut onNone)
    (hSome : IsOraclePPTOn (encPair encIn encA) encOut (fun p => onSome p.1 p.2)) :
    IsOraclePPTOn encIn encOut fun a => match opt a with
      | none => onNone a
      | some x => onSome a x := by
  have hcond : IsOraclePPTOn encIn encOut fun a =>
      if (opt a).isSome then onSome a ((opt a).getD dflt) else onNone a :=
    IsOraclePPTOn.cond (ComputableInPolyTime.optionIsSome hopt)
      (hSome.preprocess
        (ComputableInPolyTime.id'.prod
          (ComputableInPolyTime.optionGetDWithInput hopt (ComputableInPolyTime.const dflt))))
      hNone
  refine hcond.congr fun a State oracle s => ?_
  cases h : opt a <;> simp

private theorem isOraclePPTOn_optionPairBranch {Caller α β : Type}
    {encIn : Caller ↪ List Bool} {encA : α ↪ List Bool} {encOut : β ↪ List Bool}
    (dflt : α)
    {noneFn : Caller × Option α → WordOracleComp Unit β}
    {someFn : (Caller × Option α) × α → WordOracleComp Unit β}
    (hSome : IsOraclePPTOn (encPair (encPair encIn (encOption encA)) encA) encOut someFn)
    (hNone : IsOraclePPTOn (encPair encIn (encOption encA)) encOut noneFn)
    (branch : Caller → Option α → WordOracleComp Unit β)
    (hnone : ∀ c, branch c none = noneFn (c, none))
    (hsome : ∀ c x, branch c (some x) = someFn ((c, some x), x)) :
    IsOraclePPTOn (encPair encIn (encOption encA)) encOut (fun p => branch p.1 p.2) :=
  (isOraclePPTOn_optionBranch dflt (ComputableInPolyTime.snd encIn (encOption encA))
    (onNone := fun p => noneFn p) (onSome := fun p x => someFn (p, x))
    hNone hSome).congr fun p _ _ _ => by rcases p with ⟨c, (_ | val)⟩ <;> simp [hnone, hsome]

private theorem isPPTOn_optionBranch {Caller α β : Type}
    {encIn : Caller ↪ List Bool} {encA : α ↪ List Bool} {encOut : β ↪ List Bool}
    (dflt : α) {opt : Caller → Option α}
    (hopt : ComputableInPolyTime opt encIn (encOption encA))
    {onNone : Caller → ProbComp β} {onSome : Caller → α → ProbComp β}
    (hNone : IsPPTOn encIn encOut onNone)
    (hSome : IsPPTOn (encPair encIn encA) encOut (fun p => onSome p.1 p.2)) :
    IsPPTOn encIn encOut fun a => match opt a with
      | none => onNone a
      | some x => onSome a x := by
  have hcond : IsPPTOn encIn encOut fun a =>
      if (opt a).isSome then onSome a ((opt a).getD dflt) else onNone a :=
    IsPPTOn.cond (ComputableInPolyTime.optionIsSome hopt)
      (hSome.preprocess
        (ComputableInPolyTime.id'.prod
          (ComputableInPolyTime.optionGetDWithInput hopt (ComputableInPolyTime.const dflt))))
      hNone
  refine hcond.congr fun a => ?_
  cases h : opt a <;> simp

/-- Prefix-truncated `ProofQuery` word oracle query returning decoded `Option Proof`. -/
noncomputable def queryProofWord (proofBound : ℕ → ℕ → ℕ) (n : ℕ) (ck : List Bool)
    (stmt : ProofStatement (List Bool) (List Bool) (List Bool) (List Bool))
    (wit : ProofWitness (List Bool) (List Bool) (List Bool)) :
    WordOracleComp Unit (Option (List Bool)) := do
  let qWord := encProofQuery ⟨stmt, wit⟩
  let raw ← List.take (1 + proofBound n (ck.length + qWord.length)) <$>
    ProbOracleComp.query ((), qWord)
  return (Decoder.option Decoder.bits).decode raw

private theorem mem_support_queryProofWord_length_le (proofBound : ℕ → ℕ → ℕ) (n : ℕ)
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

private theorem isOraclePPTOn_queryProofWord {Caller : Type} {encIn : Caller ↪ List Bool}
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
    IsOraclePPTOn encIn (encOption encBits)
      (fun a => queryProofWord proofBound (nFn a) (ckFn a) (stmtFn a) (witFn a)) := by
  have hq : ComputableInPolyTime
      (fun a => encProofQuery ⟨stmtFn a, witFn a⟩) encIn encBits :=
    (ComputableInPolyTime.of_eq (f := encProofQuery) (encIn := encProofQuery)
      (encOut := encBits) fun _ => rfl).comp (encProofQuery_mk_polyTime hstmt hwit)
  have hsum : ComputableInPolyTime
      (fun a => (ckFn a).length + (encProofQuery ⟨stmtFn a, witFn a⟩).length) encIn encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.length_bits.comp hck)
      (ComputableInPolyTime.length_bits.comp hq)
  have hlim : ComputableInPolyTime
      (fun a => 1 + proofBound (nFn a) ((ckFn a).length +
        (encProofQuery ⟨stmtFn a, witFn a⟩).length))
      encIn encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1)
      (hproofBound.comp (hn.prod hsum))
  have htake : IsOraclePPTOn encIn encBits
      (fun a => List.take (1 + proofBound (nFn a) ((ckFn a).length +
        (encProofQuery ⟨stmtFn a, witFn a⟩).length)) <$>
        ProbOracleComp.query ((), encProofQuery ⟨stmtFn a, witFn a⟩)) :=
    IsOraclePPTOn.query_take () hq hlim
  exact htake.map_with
    ((Decoder.option Decoder.bits).computableInPolyTime.comp (ComputableInPolyTime.snd _ _))

private theorem take_encOption_bits_decode {bound : ℕ} (pi : List Bool)
    (hlen : pi.length + 1 ≤ bound) :
    (Decoder.option Decoder.bits).decode ((encOption encBits (some pi)).take bound) = some pi := by
  have htake : (encOption encBits (some pi)).take bound = encOption encBits (some pi) := by
    refine List.take_of_length_le ?_
    rw [length_encOption_some, encBits_apply]
    exact hlen
  rw [htake]
  exact (Decoder.option Decoder.bits).decode_enc (some pi)

private theorem run_queryProofWord_proofWordOracle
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
        (proofWordOracle Com tag S bound sys isReal n ck)) =
      ProbComp.eval ((if isReal then
        realProofOracle (Com.openingCommitment n) (tag n) (S.toScheme n) (bound n)
          (sys.prover n) ck
      else
        simProofOracle (Com.openingCommitment n) (tag n) (S.toScheme n) (bound n)
          (sys.prover n) ck) ⟨stmt, wit⟩) := by
  simp only [queryProofWord, ProbOracleComp.run_bind, ProbOracleComp.run_map,
    ProbOracleComp.run_query, ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_pure, PMF.bind_map, Function.comp_def, proofWordOracle,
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
        simp only [encProofQuery_apply, length_encPair]
        omega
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
        simp only [encProofQuery_apply, length_encPair]
        omega
      rw [take_encOption_bits_decode pi (by
        have hm := hlen.trans (hproofMono n _ _ harg)
        omega)]
      rfl
  · cases isReal <;>
      simp [hval, realProofOracle, simProofOracle, ProbComp.eval_pure, Decoder.option]

private theorem computableInPolyTime_encNatLen {γ : Type} {eg : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableInPolyTime f eg encNat) :
    ComputableInPolyTime (fun x => (encNat (f x)).length) eg encUnary :=
  ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.encoding_comp hf)

private theorem computableInPolyTime_spendRespReject {γ : Type} {encG : γ ↪ List Bool}
    {tag : ℕ → List Bool → ℕ → List Bool}
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      encSecParamKeyBound encBits)
    (S : WordSignatureScheme) {bound : ℕ → ℕ}
    (hbound : ComputableInPolyTime bound encUnary encNat)
    {n : γ → ℕ} {pk cPrime rawResp : γ → List Bool}
    (hn : ComputableInPolyTime n encG encUnary)
    (hpk : ComputableInPolyTime pk encG encBits)
    (hcPrime : ComputableInPolyTime cPrime encG encBits)
    (hraw : ComputableInPolyTime rawResp encG encBits) :
    ComputableInPolyTime (fun q =>
      let resp := spendRespDecoder.decode (rawResp q)
      !(resp.refund < bound (n q) &&
        S.verify (pk q) (tag (n q) (cPrime q) resp.refund) resp.sig)) encG encBool := by
  have hresp : ComputableInPolyTime (fun q => spendRespDecoder.decode (rawResp q)) encG
      encSpendResp :=
    spendRespDecoder.computableInPolyTime.comp hraw
  have href : ComputableInPolyTime (fun q => (spendRespDecoder.decode (rawResp q)).refund) encG
      encNat :=
    encSpendResp_refund_polyTime hresp
  have ht : ComputableInPolyTime
      (fun q => tag (n q) (cPrime q) (spendRespDecoder.decode (rawResp q)).refund) encG
      encBits :=
    htag.comp (hn.prod (hcPrime.prod href))
  have hlt : ComputableInPolyTime
      (fun q => decide ((spendRespDecoder.decode (rawResp q)).refund < bound (n q))) encG
      encBool :=
    ComputableInPolyTime.binary_lt' href (hbound.comp hn)
  have hver : ComputableInPolyTime
      (fun q => S.verify (pk q)
        (tag (n q) (cPrime q) (spendRespDecoder.decode (rawResp q)).refund)
        (spendRespDecoder.decode (rawResp q)).sig) encG encBool :=
    S.computableInPolyTime_verify_comp hpk ht (encSpendResp_sig_polyTime hresp)
  exact ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.bool_and.comp (hlt.prod hver))

private theorem isPPTOn_simulateIssue {γ : Type} {encG : γ ↪ List Bool}
    (sys : WordProverSystem) {n : γ → ℕ} {ck pk ctx : γ → List Bool} {t : γ → ℕ}
    (hn : ComputableInPolyTime n encG encUnary)
    (hck : ComputableInPolyTime ck encG encBits)
    (hpk : ComputableInPolyTime pk encG encBits)
    (hctx : ComputableInPolyTime ctx encG encBits)
    (ht : ComputableInPolyTime t encG encNat) :
    IsPPTOn encG encBits fun q =>
      sys.simulate (n q) (ck q) (encProofStatement (.issue ⟨pk q, ctx q, t q⟩)) := by
  have hstmt : ComputableInPolyTime
      (fun q => encProofStatement (.issue ⟨pk q, ctx q, t q⟩)) encG encBits :=
    (encProofStatement_issue_polyTime (encIssueStmt_mk_polyTime hpk hctx ht)).encoding_comp
  exact sys.simulate_ppt.preprocess (hn.prod (hck.prod hstmt))

private theorem length_encCommitMsg_ite_le {dummyNf nfPrime ctx : List Bool}
    {ctxLen nfCap bndBitsL tPrime : ℕ} (p : Prop) [Decidable p]
    (hctx : ctx.length = ctxLen) (hdn : dummyNf.length ≤ nfCap)
    (hnfP : nfPrime.length ≤ nfCap) (htP : (encNat tPrime).length ≤ bndBitsL) :
    (encCommitMsg (if p then ⟨dummyNf, ctx, 0⟩ else ⟨nfPrime, ctx, tPrime⟩)).length ≤
      2 * nfCap + 2 * ctxLen + bndBitsL + 4 := by
  split_ifs
  · have h1 := length_encCommitMsg_le dummyNf ctx 0
    have h0 : (encNat 0).length = 0 := by simp [encNat_apply]
    omega
  · have h1 := length_encCommitMsg_le nfPrime ctx tPrime
    omega

private def simComMax (ceval deval n ckLen nfCap ctxLen bndBitsL openL : ℕ) : ℕ :=
  ceval * (2 * n + 2 * ckLen + 4 * nfCap + 4 * ctxLen + 2 * bndBitsL + openL + 12) ^ deval

private def simQMax (pkLen ctxLen nfCap bndBitsL comMax : ℕ) : ℕ :=
  2 * pkLen + 2 * ctxLen + 2 * nfCap + 2 * bndBitsL + comMax + 14

private def simPiMax (cpi dpi n ckLen qMax : ℕ) : ℕ :=
  cpi * (2 * n + 2 * ckLen + 2 * qMax + 4) ^ dpi

private def simStepMax (cg dg n roundMax nfCap bndBitsL comMax piMax : ℕ) : ℕ :=
  cg * (n + roundMax + 1) ^ dg +
    cg * (n + roundMax + nfCap + bndBitsL + comMax + piMax + 1) ^ dg

private def simNoteMax (nfCap balCap refCap : ℕ) : ℕ :=
  2 * nfCap + 2 * balCap + refCap + 2

private theorem simComMax_poly {γ : Type} {eg : γ ↪ List Bool} (ceval deval : ℕ)
    {n ckLen nfCap ctxLen bndBitsL openL : γ → ℕ}
    (hn : ComputableInPolyTime n eg encUnary)
    (hck : ComputableInPolyTime ckLen eg encUnary)
    (hnf : ComputableInPolyTime nfCap eg encUnary)
    (hctx : ComputableInPolyTime ctxLen eg encUnary)
    (hb : ComputableInPolyTime bndBitsL eg encUnary)
    (hopen : ComputableInPolyTime openL eg encUnary) :
    ComputableInPolyTime
      (fun x => simComMax ceval deval (n x) (ckLen x) (nfCap x) (ctxLen x)
        (bndBitsL x) (openL x)) eg encUnary := by
  dsimp only [simComMax]; fun_prop

private theorem simStepMax_poly {γ : Type} {eg : γ ↪ List Bool}
    (ceval deval cpi dpi cg dg : ℕ)
    {n ckLen pkLen ctxLen roundMax nfCap bndBitsL openL : γ → ℕ}
    (hn : ComputableInPolyTime n eg encUnary)
    (hck : ComputableInPolyTime ckLen eg encUnary)
    (hpk : ComputableInPolyTime pkLen eg encUnary)
    (hctx : ComputableInPolyTime ctxLen eg encUnary)
    (hround : ComputableInPolyTime roundMax eg encUnary)
    (hnf : ComputableInPolyTime nfCap eg encUnary)
    (hb : ComputableInPolyTime bndBitsL eg encUnary)
    (hopen : ComputableInPolyTime openL eg encUnary) :
    let comF := fun x =>
      simComMax ceval deval (n x) (ckLen x) (nfCap x) (ctxLen x) (bndBitsL x) (openL x)
    let qF := fun x => simQMax (pkLen x) (ctxLen x) (nfCap x) (bndBitsL x) (comF x)
    let piF := fun x => simPiMax cpi dpi (n x) (ckLen x) (qF x)
    ComputableInPolyTime
      (fun x => simStepMax cg dg (n x) (roundMax x) (nfCap x) (bndBitsL x) (comF x) (piF x))
      eg encUnary := by
  have hcom := simComMax_poly ceval deval hn hck hnf hctx hb hopen
  dsimp only [simStepMax, simPiMax, simQMax]
  fun_prop

private theorem simStep_cPrime_stmt_pi_st_bounds
    {ceval deval cpi dpi cg dg n ckLen pkLen ctxLen nfCap bndBitsL openL roundMax
      idx initStLen roundIdx debit : ℕ}
    {ck pk ctx nf rPrime cPrime mPrime pi choiceSt respSt st : List Bool}
    (hevalBound : cPrime.length ≤
      ceval * ((encPair encUnary (encPair encBits (encPair encBits encBits))
        (n, ck, mPrime, rPrime)).length + 1) ^ deval)
    (hmLen : mPrime.length ≤ 2 * nfCap + 2 * ctxLen + bndBitsL + 4)
    (hrPLen : rPrime.length ≤ openL)
    (hck : ck.length = ckLen)
    (hpk : pk.length = pkLen)
    (hctx : ctx.length = ctxLen)
    (hnf : nf.length ≤ nfCap)
    (hdeb : (encNat debit).length ≤ bndBitsL)
    (hpiBound : pi.length ≤
      cpi * ((encPair encUnary (encPair encBits encBits)
        (n, ck, encProofStatement (.spend ⟨pk, ctx, nf, debit, cPrime⟩))).length + 1) ^ dpi)
    (hround : roundIdx ≤ roundMax)
    (hst : st.length ≤ initStLen + idx *
      simStepMax cg dg n roundMax nfCap bndBitsL
        (simComMax ceval deval n ckLen nfCap ctxLen bndBitsL openL)
        (simPiMax cpi dpi n ckLen
          (simQMax pkLen ctxLen nfCap bndBitsL
            (simComMax ceval deval n ckLen nfCap ctxLen bndBitsL openL))))
    (hchg : choiceSt.length ≤ st.length + cg * (n + roundIdx + 1) ^ dg)
    (hfin : respSt.length ≤ choiceSt.length +
      cg * (n + roundIdx + nf.length + (encNat debit).length +
        cPrime.length + pi.length + 1) ^ dg) :
    respSt.length ≤ initStLen + (idx + 1) *
      simStepMax cg dg n roundMax nfCap bndBitsL
        (simComMax ceval deval n ckLen nfCap ctxLen bndBitsL openL)
        (simPiMax cpi dpi n ckLen
          (simQMax pkLen ctxLen nfCap bndBitsL
            (simComMax ceval deval n ckLen nfCap ctxLen bndBitsL openL))) := by
  let comMax := simComMax ceval deval n ckLen nfCap ctxLen bndBitsL openL
  let qMax := simQMax pkLen ctxLen nfCap bndBitsL comMax
  let piMax := simPiMax cpi dpi n ckLen qMax
  let stepMax := simStepMax cg dg n roundMax nfCap bndBitsL comMax piMax
  have hcPrime : cPrime.length ≤ comMax := by
    have harg : (encPair encUnary (encPair encBits (encPair encBits encBits))
        (n, ck, mPrime, rPrime)).length + 1 ≤
        2 * n + 2 * ckLen + 4 * nfCap + 4 * ctxLen + 2 * bndBitsL + openL + 12 := by
      simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
      omega
    exact hevalBound.trans (Nat.mul_le_mul_left ceval (Nat.pow_le_pow_left harg deval))
  have hstmt : (encProofStatement (.spend ⟨pk, ctx, nf, debit, cPrime⟩)).length ≤ qMax := by
    simp only [encProofStatement, encOfEquiv_apply, proofStatementEquivSum,
      Equiv.coe_fn_mk, length_encSum, Sum.elim_inr, encSpendStmt_apply, length_encPair,
      encBits_apply]
    dsimp only [qMax, simQMax]
    omega
  have hpi : pi.length ≤ piMax := by
    have harg : (encPair encUnary (encPair encBits encBits)
        (n, ck, encProofStatement (.spend ⟨pk, ctx, nf, debit, cPrime⟩))).length + 1 ≤
        2 * n + 2 * ckLen + 2 * qMax + 4 := by
      simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
      omega
    exact hpiBound.trans (Nat.mul_le_mul_left cpi (Nat.pow_le_pow_left harg dpi))
  have hchgLe : choiceSt.length ≤ st.length + cg * (n + roundMax + 1) ^ dg :=
    hchg.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left cg (Nat.pow_le_pow_left (by omega) dg)) _)
  have hfinLe : respSt.length ≤ choiceSt.length +
      cg * (n + roundMax + nfCap + bndBitsL + comMax + piMax + 1) ^ dg :=
    hfin.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left cg (Nat.pow_le_pow_left (by omega) dg)) _)
  calc respSt.length ≤ st.length + stepMax := by dsimp only [stepMax, simStepMax]; omega
    _ ≤ (initStLen + idx * stepMax) + stepMax := Nat.add_le_add_right hst _
    _ = initStLen + (idx + 1) * stepMax := by ring

private theorem simStep_iteCommit_bounds
    {copen dopen cb db ceval deval cpi dpi cg dg n ckLen pkLen ctxLen nfCap openL
      roundMax idx initStLen roundIdx debit refund tPrime : ℕ}
    {ck pk ctx nf dummyNf nfPrime rPrime pi choiceSt respSt st : List Bool}
    {Com : WordOpeningCommitment} {bound : ℕ → ℕ}
    (p : Prop) [Decidable p]
    (hrP_raw : rPrime.length ≤ copen * ((encUnary n).length + 1) ^ dopen)
    (hopen_le : copen * (n + 1) ^ dopen ≤ openL)
    (hbnd_raw : (encNat (bound n)).length ≤ cb * ((encUnary n).length + 1) ^ db)
    (href_lt : refund < bound n)
    (hdn : dummyNf.length ≤ nfCap) (hnfP : nfPrime.length ≤ nfCap)
    (htP : (encNat tPrime).length ≤ cb * (n + 1) ^ db)
    (hdeb : (encNat debit).length ≤ cb * (n + 1) ^ db)
    (hck : ck.length = ckLen) (hpk : pk.length = pkLen) (hctx : ctx.length = ctxLen)
    (hnf : nf.length ≤ nfCap) (hround : roundIdx ≤ roundMax)
    (hst : st.length ≤ initStLen + idx *
      simStepMax cg dg n roundMax nfCap (cb * (n + 1) ^ db)
        (simComMax ceval deval n ckLen nfCap ctxLen (cb * (n + 1) ^ db) openL)
        (simPiMax cpi dpi n ckLen
          (simQMax pkLen ctxLen nfCap (cb * (n + 1) ^ db)
            (simComMax ceval deval n ckLen nfCap ctxLen (cb * (n + 1) ^ db) openL))))
    (hevalBound :
      (Com.eval n ck (encCommitMsg (if p then ⟨dummyNf, ctx, 0⟩
        else ⟨nfPrime, ctx, tPrime⟩)) rPrime).length ≤
      ceval * ((encPair encUnary (encPair encBits (encPair encBits encBits))
        (n, ck, encCommitMsg (if p then ⟨dummyNf, ctx, 0⟩ else ⟨nfPrime, ctx, tPrime⟩),
          rPrime)).length + 1) ^ deval)
    (hpiBound : pi.length ≤
      cpi * ((encPair encUnary (encPair encBits encBits)
        (n, ck, encProofStatement (.spend ⟨pk, ctx, nf, debit,
          Com.eval n ck (encCommitMsg (if p then ⟨dummyNf, ctx, 0⟩
            else ⟨nfPrime, ctx, tPrime⟩)) rPrime⟩))).length + 1) ^ dpi)
    (hchg : choiceSt.length ≤ st.length + cg * (n + roundIdx + 1) ^ dg)
    (hfin : respSt.length ≤ choiceSt.length +
      cg * (n + roundIdx + nf.length + (encNat debit).length +
        (Com.eval n ck (encCommitMsg (if p then ⟨dummyNf, ctx, 0⟩
          else ⟨nfPrime, ctx, tPrime⟩)) rPrime).length + pi.length + 1) ^ dg) :
    (encNat refund).length ≤ cb * (n + 1) ^ db ∧
    respSt.length ≤ initStLen + (idx + 1) *
      simStepMax cg dg n roundMax nfCap (cb * (n + 1) ^ db)
        (simComMax ceval deval n ckLen nfCap ctxLen (cb * (n + 1) ^ db) openL)
        (simPiMax cpi dpi n ckLen
          (simQMax pkLen ctxLen nfCap (cb * (n + 1) ^ db)
            (simComMax ceval deval n ckLen nfCap ctxLen (cb * (n + 1) ^ db) openL))) := by
  simp only [encUnary_apply, List.length_replicate] at hrP_raw hbnd_raw
  have hrP_len : rPrime.length ≤ openL := hrP_raw.trans hopen_le
  have href_len : (encNat refund).length ≤ cb * (n + 1) ^ db :=
    (length_encNat_mono href_lt.le).trans hbnd_raw
  have hmLen := length_encCommitMsg_ite_le p hctx hdn hnfP htP
  exact ⟨href_len, simStep_cPrime_stmt_pi_st_bounds hevalBound hmLen hrP_len hck hpk hctx hnf
    hdeb hpiBound hround hst hchg hfin⟩

private theorem isPPTOn_simAfterOpen {Ctx State : Type}
    {encCtx : Ctx ↪ List Bool} {encState : State ↪ List Bool}
    (tag : ℕ → List Bool → ℕ → List Bool)
    (htag : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => tag p.1 p.2.1 p.2.2)
      encSecParamKeyBound encBits)
    (S : WordSignatureScheme) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encNat)
    (sys : WordProverSystem)
    {nFn : Ctx → ℕ} {ckFn pkFn ctxFn nfFn cPrimeFn : Ctx → List Bool} {debFn : Ctx → ℕ}
    {finFn : Ctx → List Bool → ProbComp (List Bool)}
    {mkNext : Ctx → SpendResp (List Bool) (List Bool) → State}
    (hn : ComputableInPolyTime nFn encCtx encUnary)
    (hck : ComputableInPolyTime ckFn encCtx encBits)
    (hpk : ComputableInPolyTime pkFn encCtx encBits)
    (hctx : ComputableInPolyTime ctxFn encCtx encBits)
    (hnf : ComputableInPolyTime nfFn encCtx encBits)
    (hdeb : ComputableInPolyTime debFn encCtx encNat)
    (hcPrime : ComputableInPolyTime cPrimeFn encCtx encBits)
    (hfin : IsPPTOn (encPair encCtx encBits) encBits (fun p => finFn p.1 p.2))
    (hnext : ComputableInPolyTime
      (fun q : (Ctx × List Bool) × List Bool => mkNext q.1.1 (spendRespDecoder.decode q.2))
      (encPair (encPair encCtx encBits) encBits) encState) :
    IsPPTOn encCtx (encOption encState) fun c => do
      let stmtWord := encProofStatement (.spend ⟨pkFn c, ctxFn c, nfFn c, debFn c, cPrimeFn c⟩)
      let pi ← sys.simulate (nFn c) (ckFn c) stmtWord
      let rawResp ← finFn c pi
      let resp := spendRespDecoder.decode rawResp
      if !(resp.refund < bound (nFn c) &&
          S.verify (pkFn c) (tag (nFn c) (cPrimeFn c) resp.refund) resp.sig) then
        return none
      else
        return some (mkNext c resp) := by
  have hstmt : ComputableInPolyTime
      (fun c => encProofStatement (.spend ⟨pkFn c, ctxFn c, nfFn c, debFn c, cPrimeFn c⟩))
      encCtx encBits :=
    (encProofStatement_spend_polyTime
      (encSpendStmt_mk_polyTime hpk hctx hnf hdeb hcPrime)).encoding_comp
  have hpi : IsPPTOn encCtx encBits fun c =>
      sys.simulate (nFn c) (ckFn c)
        (encProofStatement (.spend ⟨pkFn c, ctxFn c, nfFn c, debFn c, cPrimeFn c⟩)) :=
    sys.simulate_ppt.preprocess (hn.prod (hck.prod hstmt))
  let E := encPair (encPair encCtx encBits) encBits
  have hcond : ComputableInPolyTime (fun q : (Ctx × List Bool) × List Bool =>
      let resp := spendRespDecoder.decode q.2
      !(resp.refund < bound (nFn q.1.1) &&
        S.verify (pkFn q.1.1) (tag (nFn q.1.1) (cPrimeFn q.1.1) resp.refund) resp.sig))
      E encBool :=
    computableInPolyTime_spendRespReject htag S hbound
      (hn.comp (ComputableInPolyTime.fst _ _).fst')
      (hpk.comp (ComputableInPolyTime.fst _ _).fst')
      (hcPrime.comp (ComputableInPolyTime.fst _ _).fst')
      (ComputableInPolyTime.snd _ _)
  have hsome : ComputableInPolyTime (fun q : (Ctx × List Bool) × List Bool =>
      some (mkNext q.1.1 (spendRespDecoder.decode q.2))) E (encOption encState) :=
    (ComputableInPolyTime.optionSome encState).comp hnext
  have hret : ComputableInPolyTime (fun q : (Ctx × List Bool) × List Bool =>
      let resp := spendRespDecoder.decode q.2
      if !(resp.refund < bound (nFn q.1.1) &&
          S.verify (pkFn q.1.1) (tag (nFn q.1.1) (cPrimeFn q.1.1) resp.refund) resp.sig) then
        none
      else
        some (mkNext q.1.1 resp)) E (encOption encState) :=
    (ComputableInPolyTime.ite hcond (ComputableInPolyTime.const none) hsome).of_enc_eq
      fun _ => by simp
  have htail := IsPPTOn.bind_pair hfin hret.isPPTOn
  exact (IsPPTOn.bind_pair hpi htail).congr fun c => by
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, apply_ite ProbComp.eval, apply_ite PMF.pure]

private theorem eval_ite_pure_option_bind {α β : Type} (c : Bool) (x : α)
    (f : Option α → PMF β) :
    (ProbComp.eval (if c then pure none else pure (some x))).bind f =
      if c then f none else f (some x) := by
  cases c <;> simp

private theorem simSpendAfterOpen_bind_congr
    (S : WordSignatureScheme) (tag : ℕ → List Bool → ℕ → List Bool)
    (bound : ℕ → ℕ) (n : ℕ) (pk cPrime : List Bool)
    (simComp : ProbComp (List Bool))
    (finWord : List Bool → ProbComp (List Bool))
    (errW : PMF Bool)
    (nextW : SpendResp (List Bool) (List Bool) → PMF Bool)
    (nextT : SpendResp (List Bool) (List Bool) → ProbComp Bool)
    (hnext : ∀ rawResp,
      (spendRespDecoder.decode rawResp).refund < bound n →
      S.verify pk (tag n cPrime (spendRespDecoder.decode rawResp).refund)
        (spendRespDecoder.decode rawResp).sig = true →
      nextW (spendRespDecoder.decode rawResp) =
        ProbComp.eval (nextT (spendRespDecoder.decode rawResp)))
    (herr : ProbComp.eval (pure false) = errW) :
    (ProbComp.eval simComp).bind (fun pi =>
      (ProbComp.eval (finWord pi)).bind (fun rawResp =>
        let resp := spendRespDecoder.decode rawResp
        if !(resp.refund < bound n && S.verify pk (tag n cPrime resp.refund) resp.sig) then
          errW
        else nextW resp)) =
    (ProbComp.eval simComp).bind (fun pi =>
      ((ProbComp.eval (finWord pi)).map spendRespDecoder.decode).bind (fun resp =>
        if !(resp.refund < bound n &&
            (S.toScheme n).verify pk (tag n cPrime resp.refund) resp.sig) then
          ProbComp.eval (pure false)
        else ProbComp.eval (nextT resp))) := by
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun pi _ => ?_
  simp only [PMF.bind_map, Function.comp_def]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun rawResp _ => ?_
  let resp := spendRespDecoder.decode rawResp
  by_cases hok : resp.refund < bound n && S.verify pk (tag n cPrime resp.refund) resp.sig
  · have hok' := (Bool.and_eq_true _ _).mp hok
    have href : resp.refund < bound n := of_decide_eq_true hok'.1
    have hsig : S.verify pk (tag n cPrime resp.refund) resp.sig = true := hok'.2
    dsimp only [resp] at hok ⊢
    simp only [hok, WordSignatureScheme.toScheme_verify, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte]
    exact hnext rawResp href hsig
  · have hokF : (resp.refund < bound n && S.verify pk (tag n cPrime resp.refund) resp.sig) =
        false := Bool.eq_false_iff.mpr hok
    dsimp only [resp] at hokF ⊢
    simp only [hokF, WordSignatureScheme.toScheme_verify, Bool.not_false, ↓reduceIte, herr]

end Helpers

section PauseTypes

private theorem isPPTOn_optionPairBranch {Caller α β : Type}
    {encIn : Caller ↪ List Bool} {encA : α ↪ List Bool} {encOut : β ↪ List Bool}
    (dflt : α)
    {noneFn : Caller × Option α → ProbComp β}
    {someFn : (Caller × Option α) × α → ProbComp β}
    (hSome : IsPPTOn (encPair (encPair encIn (encOption encA)) encA) encOut someFn)
    (hNone : IsPPTOn (encPair encIn (encOption encA)) encOut noneFn)
    (branch : Caller → Option α → ProbComp β)
    (hnone : ∀ c, branch c none = noneFn (c, none))
    (hsome : ∀ c x, branch c (some x) = someFn ((c, some x), x)) :
    IsPPTOn (encPair encIn (encOption encA)) encOut (fun p => branch p.1 p.2) :=
  (isPPTOn_optionBranch dflt (ComputableInPolyTime.snd encIn (encOption encA))
    (onNone := fun p => noneFn p) (onSome := fun p x => someFn (p, x))
    hNone hSome).congr fun p => by rcases p with ⟨c, (_ | val)⟩ <;> simp [hnone, hsome]

private theorem isPPTOn_sumPairBranch {Caller α β γ : Type}
    {encIn : Caller ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encOut : γ ↪ List Bool}
    (dfltA : α) (dfltB : β)
    {inlFn : Caller × α → ProbComp γ}
    {inrFn : Caller × β → ProbComp γ}
    (hInl : IsPPTOn (encPair encIn encA) encOut inlFn)
    (hInr : IsPPTOn (encPair encIn encB) encOut inrFn)
    (branch : Caller → α ⊕ β → ProbComp γ)
    (hinl : ∀ c x, branch c (.inl x) = inlFn (c, x))
    (hinr : ∀ c y, branch c (.inr y) = inrFn (c, y)) :
    IsPPTOn (encPair encIn (encSum encA encB)) encOut (fun p => branch p.1 p.2) := by
  have hisL : ComputableInPolyTime (fun p : Caller × (α ⊕ β) => p.2.isLeft)
      (encPair encIn (encSum encA encB)) encBool :=
    (ComputableInPolyTime.sumElimSnd
      (left := fun (_ : Caller) (_ : α) => true)
      (right := fun (_ : Caller) (_ : β) => false)
      (ComputableInPolyTime.const true)
      (ComputableInPolyTime.const false)).of_enc_eq fun p => by
      cases p.2 <;> rfl
  have hgetL : ComputableInPolyTime
      (fun p : Caller × (α ⊕ β) => Sum.elim (fun x => x) (fun _ => dfltA) p.2)
      (encPair encIn (encSum encA encB)) encA :=
    (ComputableInPolyTime.sumElimSnd
      (left := fun (_ : Caller) (x : α) => x)
      (right := fun (_ : Caller) (_ : β) => dfltA)
      (ComputableInPolyTime.snd encIn encA)
      (ComputableInPolyTime.const dfltA)).of_enc_eq fun p => by
      cases p.2 <;> rfl
  have hgetR : ComputableInPolyTime
      (fun p : Caller × (α ⊕ β) => Sum.elim (fun _ => dfltB) (fun y => y) p.2)
      (encPair encIn (encSum encA encB)) encB :=
    (ComputableInPolyTime.sumElimSnd
      (left := fun (_ : Caller) (_ : α) => dfltB)
      (right := fun (_ : Caller) (y : β) => y)
      (ComputableInPolyTime.const dfltB)
      (ComputableInPolyTime.snd encIn encB)).of_enc_eq fun p => by
      cases p.2 <;> rfl
  have hcond : IsPPTOn (encPair encIn (encSum encA encB)) encOut fun p =>
      if p.2.isLeft then inlFn (p.1, Sum.elim (fun x => x) (fun _ => dfltA) p.2)
      else inrFn (p.1, Sum.elim (fun _ => dfltB) (fun y => y) p.2) :=
    IsPPTOn.cond hisL
      (hInl.preprocess ((ComputableInPolyTime.fst encIn (encSum encA encB)).prod hgetL))
      (hInr.preprocess ((ComputableInPolyTime.fst encIn (encSum encA encB)).prod hgetR))
  exact hcond.congr fun p => by
    rcases p with ⟨c, (x | y)⟩ <;> simp [hinl, hinr]

private def dfltIssue0 : WordContIssue0 := ⟨false, [], [], 0, 0, [], []⟩

private def dfltIssue1 : WordContIssue1 := ⟨false, [], [], 0, 0, [], [], [], [], []⟩

private def dfltPre : WordContPre :=
  ⟨false, [], [], ⟨[], 0, 0⟩, ⟨[], 0, 0⟩, false, 0, [], [], 0, 0⟩

private def dfltChal : WordContChal :=
  ⟨[], [], ⟨[], 0, 0⟩, 0, 0, [], 0, [], 0, 0⟩

private theorem isPPTOn_wordSimContElimSnd {Caller γ : Type}
    {encC : Caller ↪ List Bool} {encG : γ ↪ List Bool}
    {onIssue0 : Caller × WordContIssue0 → ProbComp γ}
    {onIssue1 : Caller × WordContIssue1 → ProbComp γ}
    {onPre : Caller × WordContPre → ProbComp γ}
    {onChal : Caller × WordContChal → ProbComp γ}
    {onDone : Caller × Bool → ProbComp γ}
    (h0 : IsPPTOn (encPair encC encWordContIssue0) encG onIssue0)
    (h1 : IsPPTOn (encPair encC encWordContIssue1) encG onIssue1)
    (hpre : IsPPTOn (encPair encC encWordContPre) encG onPre)
    (hchal : IsPPTOn (encPair encC encWordContChal) encG onChal)
    (hdone : IsPPTOn (encPair encC encBool) encG onDone) :
    IsPPTOn (encPair encC encWordSimContinuation) encG fun p =>
      match p.2 with
      | .issue0 v => onIssue0 (p.1, v)
      | .issue1 v => onIssue1 (p.1, v)
      | .pre v => onPre (p.1, v)
      | .chal v => onChal (p.1, v)
      | .done res => onDone (p.1, res) := by
  let b3 : Caller → WordContChal ⊕ Bool → ProbComp γ :=
    fun c x => Sum.elim (fun v => onChal (c, v)) (fun v => onDone (c, v)) x
  have hb3 : IsPPTOn (encPair encC (encSum encWordContChal encBool)) encG fun p => b3 p.1 p.2 :=
    isPPTOn_sumPairBranch dfltChal false hchal hdone b3 (fun _ _ => rfl) (fun _ _ => rfl)
  let b2 : Caller → WordContPre ⊕ (WordContChal ⊕ Bool) → ProbComp γ :=
    fun c x => Sum.elim (fun v => onPre (c, v)) (b3 c) x
  have hb2 : IsPPTOn (encPair encC (encSum encWordContPre (encSum encWordContChal encBool))) encG
      fun p => b2 p.1 p.2 :=
    isPPTOn_sumPairBranch dfltPre (.inr false) hpre hb3 b2 (fun _ _ => rfl) (fun _ _ => rfl)
  let b1 : Caller → WordContIssue1 ⊕ (WordContPre ⊕ (WordContChal ⊕ Bool)) → ProbComp γ :=
    fun c x => Sum.elim (fun v => onIssue1 (c, v)) (b2 c) x
  have hb1 : IsPPTOn (encPair encC (encSum encWordContIssue1
      (encSum encWordContPre (encSum encWordContChal encBool)))) encG fun p => b1 p.1 p.2 :=
    isPPTOn_sumPairBranch dfltIssue1 (.inr (.inr false)) h1 hb2 b1
      (fun _ _ => rfl) (fun _ _ => rfl)
  let b0 : Caller → WordSimContSum → ProbComp γ :=
    fun c x => Sum.elim (fun v => onIssue0 (c, v)) (b1 c) x
  have hb0 : IsPPTOn (encPair encC (encSum encWordContIssue0 (encSum encWordContIssue1
      (encSum encWordContPre (encSum encWordContChal encBool))))) encG fun p => b0 p.1 p.2 :=
    isPPTOn_sumPairBranch dfltIssue0 (.inr (.inr (.inr false))) h0 hb1 b0
      (fun _ _ => rfl) (fun _ _ => rfl)
  have hprep : ComputableInPolyTime
      (fun p : Caller × WordSimContinuation => (p.1, wordSimContEquiv p.2))
      (encPair encC encWordSimContinuation)
      (encPair encC (encSum encWordContIssue0 (encSum encWordContIssue1
        (encSum encWordContPre (encSum encWordContChal encBool))))) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact (hb0.preprocess hprep).congr fun p => by
    cases p.2 <;> simp [wordSimContEquiv, b0, b1, b2, b3]

/-- Word-level pause result returned by `runPauseWord`. -/
structure WordPauseResult where
  /-- Real note message submitted as left hiding challenge. -/
  msgReal : CommitMsg (List Bool) (List Bool)
  /-- Dummy note message submitted as right hiding challenge. -/
  msgDummy : CommitMsg (List Bool) (List Bool)
  /-- Word-level resumable continuation after receiving challenge commitment `cStar`. -/
  cont : WordSimContinuation

/-- Word encoding of `WordPauseResult`. -/
enc_structure encWordPauseResult : WordPauseResult where
  msgReal : encCommitMsg, msgDummy : encCommitMsg, cont : encWordSimContinuation

attribute [fun_prop] encWordPauseResult_msgReal_polyTime encWordPauseResult_msgDummy_polyTime
  encWordPauseResult_cont_polyTime encWordPauseResult_mk_polyTime

/-- Total decoder for `encWordPauseResult`. -/
def wordPauseResultDecoder : Decoder encWordPauseResult :=
  (Decoder.pair commitMsgDecoder (Decoder.pair commitMsgDecoder wordSimContinuationDecoder)).map
    (fun (msgReal, msgDummy, cont) => ⟨msgReal, msgDummy, cont⟩)
    (fun r => (r.msgReal, r.msgDummy, r.cont))
    (fun _ => rfl)
    (fun (msgReal, msgDummy, cont) => (encWordPauseResult_apply ⟨msgReal, msgDummy, cont⟩).symm)

/-- Convert a `WordPauseResult` into its typed `PauseResult`. -/
private def WordPauseResult.toTyped (preRounds challengeSpends : ℕ) (r : WordPauseResult) :
    PauseResult (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      preRounds challengeSpends :=
  ⟨r.msgReal, r.msgDummy, r.cont.toTyped preRounds challengeSpends⟩


end PauseTypes

end Cslib.Crypto.AnonymousToken.Unlinkability
