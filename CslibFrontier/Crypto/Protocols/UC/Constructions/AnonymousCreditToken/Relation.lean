/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.ACTMQ
public import CslibFrontier.Crypto.Protocols.AnonymousToken.UnlinkabilityPolyTime.Encoding

/-!
# Canonical `fnizk` Relation for VOLE-ACT

Defines the VOLE-ACT relation configuration (`VOLEACTRelConfig`), the curried commitment helper
`actCom`, the canonical `fnizk` statement codec `(encActNIZKStmt, actNIZKStmtDecoder)` pairing the
session commitment key `ck` with `Unlinkability.encProofStatement`, and the canonical boolean
relation `actNIZKRel`. `actNIZKRel` checks canonical round-trip encoding of `(ck, stmt)` and `wit`
alongside `Unlinkability.validStatement` (`(V1)`–`(V4)` plus positive issuance range
`0 < T < maxCredit`) under `Conservation.wordTag`, and `actNIZKRel_to_conservation` extracts
accepted raw-word queries directly into `Conservation.acceptLocal` and `ACTMQ.requestInRange`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.VOLEACT.VOLEACTRelConfig`: relation configuration bundle
  (`com`, `sig`, `maxCredit`).
* `Cslib.Crypto.Protocols.UC.VOLEACT.actCom`: curried commitment evaluation
  `Com(nf, ctx, bal, r)` matching `Conservation.acceptLocal`.
* `Cslib.Crypto.Protocols.UC.VOLEACT.encActNIZKStmt`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.actNIZKStmtDecoder`: canonical `fnizk` statement codec.
* `Cslib.Crypto.Protocols.UC.VOLEACT.actNIZKRel`: canonical `fnizk` statement-witness relation.

## Interface lemmas

* `Cslib.Crypto.Protocols.UC.VOLEACT.actNIZKRel_issue_iff`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.actNIZKRel_spend_iff`: encoded issuance and spend
  unfoldings of `actNIZKRel`.

## Main results

* `Cslib.Crypto.Protocols.UC.VOLEACT.actNIZKRel_eq_true_iff`: exact canonical-round-trip
  characterization of `actNIZKRel`.
* `Cslib.Crypto.Protocols.UC.VOLEACT.actNIZKRel_to_conservation`: raw-word extraction from
  accepted `actNIZKRel` queries into `Conservation.acceptLocal` and `ACTMQ.requestInRange`.

## References

* [*VOLE-ACT*][VOLEACT2026], Protocol Specification (`#parameters`, `#tag`, `#issuance`,
  `#spending`).
-/

public section

namespace Cslib.Crypto.Protocols.UC.VOLEACT

open Cslib Cslib.Crypto
open Cslib.Crypto.AnonymousToken Cslib.Crypto.AnonymousToken.Unlinkability
open Turing.MultiTapeTM

/-! ### Relation configuration and canonical `fnizk` statement codec -/

/-- Relation configuration bundle for VOLE-ACT `fnizk` statement validation, pairing a word-level
opening commitment, an issuer signature scheme, and the strict `(V4)` credit upper bound. -/
structure VOLEACTRelConfig : Type where
  /-- Deterministic-evaluation word opening commitment (`Com(nf, ctx, t, r)`). -/
  com : WordOpeningCommitment
  /-- Issuer certification signature scheme (`S.keyGen`, `S.sign`, `S.verify`). -/
  sig : WordSignatureScheme
  /-- Strict `(V4)` credit, debit, and refund upper bound `< maxCredit κ`. -/
  maxCredit : ℕ → ℕ

/-- Commitment evaluation `Com(nf, ctx, bal, r)` under `(κ, ck)` matching
`WordOpeningCommitment.openingCommitment`, in the curried form expected by
`Conservation.acceptLocal`. -/
@[expose] def actCom (cfg : VOLEACTRelConfig) (κ : ℕ) (ck nf ctx : List Bool) (bal : ℕ)
    (r : List Bool) : List Bool :=
  cfg.com.eval κ ck (encCommitMsg ⟨nf, ctx, bal⟩) r

/-- Canonical word encoding of an `fnizk` statement `(ck, stmt)`, pairing the session commitment
key `ck` with `Unlinkability.encProofStatement`. -/
abbrev encActNIZKStmt :
    (List Bool × ProofStatement (List Bool) (List Bool) (List Bool) (List Bool)) ↪ List Bool :=
  encProd encBits encProofStatement

/-- Total decoder for `encActNIZKStmt`. -/
@[expose] def actNIZKStmtDecoder : Decoder encActNIZKStmt :=
  Decoder.pair Decoder.bits proofStatementDecoder

/-! ### Canonical `fnizk` relation -/

/-- Canonical boolean `fnizk` relation for VOLE-ACT issuance and spend proofs: checks that
`stmtWord` and `witWord` are canonical encodings of `(ck, stmt)` and `wit`, and that
`Unlinkability.validStatement` holds (`(V1)`–`(V4)` plus positive issuance range
`0 < T < cfg.maxCredit κ`) under `Conservation.wordTag`. -/
@[expose] def actNIZKRel (cfg : VOLEACTRelConfig) (κ : ℕ) (stmtWord witWord : List Bool) : Bool :=
  let p := actNIZKStmtDecoder.decode stmtWord
  let wit := proofWitnessDecoder.decode witWord
  decide (encActNIZKStmt p = stmtWord ∧ encProofWitness wit = witWord) &&
    Unlinkability.validStatement (cfg.com.openingCommitment κ)
      Conservation.wordTag (cfg.sig.toScheme κ) (cfg.maxCredit κ) p.1 p.2 wit

/-! ### Relation characterizations and raw-word extraction -/

/-- Exact characterization of `actNIZKRel`: acceptance holds iff `stmtWord` and `witWord` are
canonical encodings of `(ck, stmt)` and `wit` satisfying `Unlinkability.validStatement`. -/
theorem actNIZKRel_eq_true_iff (cfg : VOLEACTRelConfig) (κ : ℕ) (stmtWord witWord : List Bool) :
    actNIZKRel cfg κ stmtWord witWord = true ↔
      ∃ ck stmt wit,
        stmtWord = encActNIZKStmt (ck, stmt) ∧
        witWord = encProofWitness wit ∧
        Unlinkability.validStatement (cfg.com.openingCommitment κ)
          Conservation.wordTag (cfg.sig.toScheme κ) (cfg.maxCredit κ) ck stmt wit = true := by
  constructor
  · intro h
    simp only [actNIZKRel, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hs, hw⟩, hval⟩
    exact ⟨(actNIZKStmtDecoder.decode stmtWord).1, (actNIZKStmtDecoder.decode stmtWord).2,
      proofWitnessDecoder.decode witWord, hs.symm, hw.symm, hval⟩
  · rintro ⟨ck, stmt, wit, rfl, rfl, hval⟩
    simp only [actNIZKRel, actNIZKStmtDecoder.decode_enc, proofWitnessDecoder.decode_enc,
      and_self, decide_true, Bool.true_and, hval]

/-- Exact characterization of `actNIZKRel` on an encoded issuance statement and witness. -/
theorem actNIZKRel_issue_iff (cfg : VOLEACTRelConfig) (κ : ℕ) (ck ctx c nf r : List Bool)
    (amt : ℕ) :
    actNIZKRel cfg κ (encActNIZKStmt (ck, .issue ⟨ctx, c, amt⟩))
        (encProofWitness (.issue ⟨nf, r⟩)) = true ↔
      0 < amt ∧ amt < cfg.maxCredit κ ∧ actCom cfg κ ck nf ctx amt r = c := by
  simp only [actNIZKRel, actNIZKStmtDecoder.decode_enc, proofWitnessDecoder.decode_enc,
    and_self, decide_true, Bool.true_and, Unlinkability.validStatement,
    WordOpeningCommitment.openingCommitment, actCom, decide_eq_true_eq]

/-- Exact characterization of `actNIZKRel` on an encoded spend statement and witness
(`(V1)`–`(V4)`). -/
@[scoped grind =]
theorem actNIZKRel_spend_iff (cfg : VOLEACTRelConfig) (κ : ℕ)
    (ck pk ctx nf cPrime : List Bool) (debit : ℕ)
    (w : SpendWit (List Bool) (List Bool) (List Bool)) :
    actNIZKRel cfg κ (encActNIZKStmt (ck, .spend ⟨pk, ctx, nf, debit, cPrime⟩))
        (encProofWitness (.spend w)) = true ↔
      cfg.sig.verify pk (Conservation.wordTag (actCom cfg κ ck nf ctx w.t w.r) w.x) w.s = true ∧
      actCom cfg κ ck w.nfPrime ctx w.tPrime w.rPrime = cPrime ∧
      debit ≤ w.t + w.x ∧ w.tPrime = w.t + w.x - debit ∧
      w.t < cfg.maxCredit κ ∧ w.x < cfg.maxCredit κ ∧
      w.tPrime < cfg.maxCredit κ ∧ debit < cfg.maxCredit κ := by
  simp only [actNIZKRel, actNIZKStmtDecoder.decode_enc, proofWitnessDecoder.decode_enc,
    and_self, decide_true, Bool.true_and, Unlinkability.validStatement,
    WordOpeningCommitment.openingCommitment, WordSignatureScheme.toScheme_verify, actCom,
    Bool.and_eq_true, decide_eq_true_eq]

/-- Raw-word extraction corollary for `fnizk` consumers: any accepted `(stmtWord, witWord)` pair
decodes canonically to matching issuance or spend components whose `Conservation.Request` satisfies
both `Conservation.acceptLocal` and `ACTMQ.requestInRange` (for any key `pk` on issuance, and for
any in-range `refund < cfg.maxCredit κ` on spend). -/
theorem actNIZKRel_to_conservation (cfg : VOLEACTRelConfig) (κ : ℕ)
    (stmtWord witWord : List Bool) (h : actNIZKRel cfg κ stmtWord witWord = true) :
    (∃ ck st w,
      stmtWord = encActNIZKStmt (ck, .issue st) ∧
      witWord = encProofWitness (.issue w) ∧
      0 < st.t ∧
      ∀ pk,
        Conservation.acceptLocal (actCom cfg κ ck) Conservation.wordTag (cfg.sig.toScheme κ) pk
            (.issue ⟨st.ctx, st.t, st.c, w.nf, w.r⟩) = true ∧
          ACTMQ.requestInRange (Sig := List Bool) (cfg.maxCredit κ)
            (.issue ⟨st.ctx, st.t, st.c, w.nf, w.r⟩) = true) ∨
    (∃ ck st w,
      stmtWord = encActNIZKStmt (ck, .spend st) ∧
      witWord = encProofWitness (.spend w) ∧
      ∀ refund, refund < cfg.maxCredit κ →
        Conservation.acceptLocal (actCom cfg κ ck) Conservation.wordTag (cfg.sig.toScheme κ) st.pk
            (.spend
              { ctx := st.ctx, nullifier := st.nf, debit := st.d, refund := refund,
                changeCommitment := st.cPrime, oldCredit := w.t, oldOpening := w.r,
                oldRefund := w.x, signature := w.s, newNullifier := w.nfPrime,
                newCredit := w.tPrime, newOpening := w.rPrime }) = true ∧
          ACTMQ.requestInRange (cfg.maxCredit κ)
            (.spend
              { ctx := st.ctx, nullifier := st.nf, debit := st.d, refund := refund,
                changeCommitment := st.cPrime, oldCredit := w.t, oldOpening := w.r,
                oldRefund := w.x, signature := w.s, newNullifier := w.nfPrime,
                newCredit := w.tPrime, newOpening := w.rPrime }) = true) := by
  obtain ⟨ck, stmt, wit, rfl, rfl, hval⟩ := (actNIZKRel_eq_true_iff cfg κ stmtWord witWord).mp h
  cases stmt with
  | issue st =>
      cases wit with
      | issue w =>
          refine Or.inl ⟨ck, st, w, rfl, rfl, ?_, fun pk =>
            ACTMQ.validStatement_issue_to_conservation (cfg.com.openingCommitment κ)
              Conservation.wordTag (cfg.sig.toScheme κ) (cfg.maxCredit κ) ck pk st w hval⟩
          · have hpos := hval
            simp only [Unlinkability.validStatement, decide_eq_true_eq] at hpos
            exact hpos.1
      | spend _ => simp [Unlinkability.validStatement] at hval
  | spend st =>
      cases wit with
      | issue _ => simp [Unlinkability.validStatement] at hval
      | spend w =>
          exact Or.inr ⟨ck, st, w, rfl, rfl, fun refund href =>
            ACTMQ.validStatement_spend_to_conservation (cfg.com.openingCommitment κ)
              Conservation.wordTag (cfg.sig.toScheme κ) (cfg.maxCredit κ) ck st w refund hval
              href⟩

end Cslib.Crypto.Protocols.UC.VOLEACT
