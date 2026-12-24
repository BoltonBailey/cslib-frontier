/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.AnonymousCreditToken.Protocol
import CslibFrontier.Tactic.SuppCases

/-!
# Soundness Invariant and Concurrency/Replay Lemmas for `voleACTProtocol`

This module defines `VOLEACTState.Inv` for the VOLE-ACT hybrid/composed protocol machine of
`CslibFrontier/Crypto/Protocols/UC/Constructions/AnonymousCreditToken/Protocol.lean` and proves:

* initialization and per-activation invariant preservation (`VOLEACTState.Inv.init`,
  `voleACTOnInput_preserves_inv`, `voleACTOnNet_preserves_inv`) across all `fnizk` replies and
  private coin draws;
* `actNIZKRel` spend witness validity for admissible live wallet notes
  (`VOLEACTState.Inv.spend_witness_valid`);
* phase closure of `resolveSpentEntries` (`resolveSpentEntries_no_open_nullifier`) and
  `resolveRejectedEntries` (`resolveRejectedEntries_no_open_rejected`), plus handler-level
  interface lemmas for concurrent nullifier queuing, rejection duplicate-suppression and promotion,
  already-spent resolution, cached replay / conflict rejection, and rejected-spend replay
  suppression.

## Main definitions

* `Cslib.Crypto.Protocols.UC.VOLEACT.VOLEACTState.Inv`: wallet `(V4)`/opening/signature soundness,
  pending-entry validity, empty-wallet-before-PK, and `spentNullifiers.Nodup` invariant.

## Main results

* `Cslib.Crypto.Protocols.UC.VOLEACT.VOLEACTState.Inv.init`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.voleACTOnInput_preserves_inv`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.voleACTOnNet_preserves_inv`: `VOLEACTState.Inv` holds at
  initialization and is preserved across every party and network activation (for all `fnizk`
  replies and private coin outcomes).
* `Cslib.Crypto.Protocols.UC.VOLEACT.VOLEACTState.Inv.spend_witness_valid`: every admissible live
  wallet note produces an `actNIZKRel`-valid spend witness.
* `Cslib.Crypto.Protocols.UC.VOLEACT.resolveSpentEntries_no_open_nullifier`: after
  `resolveSpentEntries`, no entry in the resulting spend list remains open for
  `(record.ctx, record.nf)`.
* `Cslib.Crypto.Protocols.UC.VOLEACT.resolveRejectedEntries_no_open_rejected`: after
  `resolveRejectedEntries`, no entry in the resulting spend list remains open for the exact
  rejected tuple `rej = (ctx, nf, debit, changeCom)`.

## Interface lemmas

* `Cslib.Crypto.Protocols.UC.VOLEACT.voleACTOnInput_spendRefund_resolves_spent`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.voleACTOnInput_spendRefund_reject_promotes_queued`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.voleACTOnNet_issuerFinishVerifySpend_queues_concurrent`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.voleACTOnNet_issuerPollSpend_spent`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.voleACTOnNet_issuerPollSpend_rejected`: one-step handler
  unfolding specifications for already-spent resolution, rejection duplicate suppression and
  promotion, concurrent nullifier queuing, `issuerPollSpend` cached-reply replay / conflict
  rejection via `spentReplyFor`, and post-rejection replay suppression via `isRejectedSpend`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.VOLEACT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open Cslib.Crypto.AnonymousToken Cslib.Crypto.AnonymousToken.Unlinkability

/-! ### Wallet soundness, `(V4)` range, nullifier uniqueness, and handler preservation -/

/-- Structural soundness invariant on `VOLEACTState`: every live wallet note satisfies `(V4)` range
bounds, has a valid `actCom` opening, and carries a verified signature under `issuerPK`; every
pending client issuance/spend carries a valid commitment opening and `< maxCredit` credit; wallets
are empty while `issuerPK = none`; and `s.spentNullifiers` has no duplicates. -/
structure VOLEACTState.Inv (cfg : VOLEACTConfig) {n : ℕ} (s : VOLEACTState n) : Prop where
  /-- Every live wallet note satisfies `(V4)` bounds, valid commitment, and valid signature. -/
  wallet_ok : ∀ i, ∀ note ∈ s.wallets i,
    note.credit < cfg.maxCredit s.secParam ∧ note.refund < cfg.maxCredit s.secParam ∧
      actCom cfg.toVOLEACTRelConfig s.secParam s.ck note.nf note.ctx note.credit note.opening =
        note.com ∧
      ∀ pk, s.issuerPK = some pk →
        cfg.sig.verify pk (Conservation.wordTag note.com note.refund) note.sig = true
  /-- Pending client issuance entries hold positive `< maxCredit` amounts and valid openings. -/
  clientIssues_ok : ∀ e ∈ s.clientIssues,
    match e.phase with
    | .awaitProof _ ctx amt nf opening com =>
      1 ≤ amt ∧ amt < cfg.maxCredit s.secParam ∧
        actCom cfg.toVOLEACTRelConfig s.secParam s.ck nf ctx amt opening = com
    | .sentWire ctx amt nf opening com _ =>
      1 ≤ amt ∧ amt < cfg.maxCredit s.secParam ∧
        actCom cfg.toVOLEACTRelConfig s.secParam s.ck nf ctx amt opening = com
    | .deliveredWire ctx amt nf opening com =>
      1 ≤ amt ∧ amt < cfg.maxCredit s.secParam ∧
        actCom cfg.toVOLEACTRelConfig s.secParam s.ck nf ctx amt opening = com
    | .finalized _ => True
  /-- Pending client spend entries hold `< maxCredit` change credit and valid change openings. -/
  clientSpends_ok : ∀ e ∈ s.clientSpends,
    match e.phase with
    | .awaitProof _ _ ctx _ _ newNf newC newO newCom =>
      newC < cfg.maxCredit s.secParam ∧
        actCom cfg.toVOLEACTRelConfig s.secParam s.ck newNf ctx newC newO = newCom
    | .awaitReply _ _ ctx _ newNf newC newO newCom =>
      newC < cfg.maxCredit s.secParam ∧
        actCom cfg.toVOLEACTRelConfig s.secParam s.ck newNf ctx newC newO = newCom
    | .finalized _ => True
  /-- Wallets remain empty while no issuer public key is installed. -/
  pk_none_empty : s.issuerPK = none → ∀ i, s.wallets i = []
  /-- The issuer's recorded `(ctx, nf)` nullifier list has no duplicates. -/
  spent_nodup : s.spentNullifiers.Nodup

private theorem not_mem_spentNullifiers_of_findSpentRecord_eq_none {n : ℕ}
    {s : VOLEACTState n} {ctx nf : List Bool} (h : s.findSpentRecord ctx nf = none) :
    (ctx, nf) ∉ s.spentNullifiers := by
  simp only [VOLEACTState.spentNullifiers, List.mem_map, not_exists, not_and]
  intro r hr heq
  have hne := List.find?_eq_none.mp h r hr
  simp only [Prod.mk.injEq] at heq
  simp [heq.1, heq.2] at hne

/-- Every supported initial state of `voleACTInit` satisfies `VOLEACTState.Inv`. -/
theorem VOLEACTState.Inv.init (cfg : VOLEACTConfig) (n κ : ℕ) (C : Finset (Fin (n + 1)))
    {s : VOLEACTState n} (hs : s ∈ (ProbComp.eval (voleACTInit cfg n κ C)).support) :
    s.Inv cfg := by
  supp_cases hs [voleACTInit] with ⟨ck, -, hs⟩
  split_ifs at hs
  · supp_cases hs
    exact ⟨fun _ _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim,
      fun _ h => (List.not_mem_nil h).elim, fun _ _ => rfl, List.nodup_nil⟩
  · supp_cases hs
    exact ⟨fun _ _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim,
      fun _ h => (List.not_mem_nil h).elim, by simp, List.nodup_nil⟩

private theorem VOLEACTState.Inv.with_nonWallet {cfg : VOLEACTConfig} {n : ℕ}
    {s : VOLEACTState n} (hinv : s.Inv cfg) {an : AnonState n}
    {iss : List (IssuerIssueEntry n)} {sp : List IssuerSpendPhase} {seen : List ℕ}
    {rej : List RejectedSpend} :
    ({ s with
      anon := an, issuerIssues := iss, issuerSpends := sp,
      seenAnonHandles := seen, rejectedSpends := rej } : VOLEACTState n).Inv cfg :=
  ⟨hinv.wallet_ok, hinv.clientIssues_ok, hinv.clientSpends_ok, hinv.pk_none_empty, hinv.spent_nodup⟩

private theorem VOLEACTState.Inv.set_clientIssues {cfg : VOLEACTConfig} {n : ℕ}
    {s : VOLEACTState n} (hinv : s.Inv cfg) {reqId : ℕ} {eNew : ClientIssueEntry n}
    (heNew : match eNew.phase with
      | .awaitProof _ ctx amt nf opening com =>
        1 ≤ amt ∧ amt < cfg.maxCredit s.secParam ∧
          actCom cfg.toVOLEACTRelConfig s.secParam s.ck nf ctx amt opening = com
      | .sentWire ctx amt nf opening com _ =>
        1 ≤ amt ∧ amt < cfg.maxCredit s.secParam ∧
          actCom cfg.toVOLEACTRelConfig s.secParam s.ck nf ctx amt opening = com
      | .deliveredWire ctx amt nf opening com =>
        1 ≤ amt ∧ amt < cfg.maxCredit s.secParam ∧
          actCom cfg.toVOLEACTRelConfig s.secParam s.ck nf ctx amt opening = com
      | .finalized _ => True)
    {iss' : List (IssuerIssueEntry n)} :
    ({ s with clientIssues := s.clientIssues.set reqId eNew, issuerIssues := iss' }).Inv cfg :=
  ⟨hinv.wallet_ok,
    fun e he => (List.mem_or_eq_of_mem_set he).elim
      (hinv.clientIssues_ok e) (fun heq => heq ▸ heNew),
    hinv.clientSpends_ok, hinv.pk_none_empty, hinv.spent_nodup⟩

private theorem VOLEACTState.Inv.set_clientSpends {cfg : VOLEACTConfig} {n : ℕ}
    {s : VOLEACTState n} (hinv : s.Inv cfg) {sid : ℕ} {eNew : ClientSpendEntry n}
    (heNew : match eNew.phase with
      | .awaitProof _ _ ctx _ _ newNf newC newO newCom =>
        newC < cfg.maxCredit s.secParam ∧
          actCom cfg.toVOLEACTRelConfig s.secParam s.ck newNf ctx newC newO = newCom
      | .awaitReply _ _ ctx _ newNf newC newO newCom =>
        newC < cfg.maxCredit s.secParam ∧
          actCom cfg.toVOLEACTRelConfig s.secParam s.ck newNf ctx newC newO = newCom
      | .finalized _ => True)
    {an' : AnonState n} :
    ({ s with anon := an', clientSpends := s.clientSpends.set sid eNew }).Inv cfg :=
  ⟨hinv.wallet_ok, hinv.clientIssues_ok,
    fun e he => (List.mem_or_eq_of_mem_set he).elim
      (hinv.clientSpends_ok e) (fun heq => heq ▸ heNew),
    hinv.pk_none_empty, hinv.spent_nodup⟩

private theorem inv_wallet_update {cfg : VOLEACTConfig} {n : ℕ} {s : VOLEACTState n}
    (hinv : s.Inv cfg) {pk : List Bool} (hpk : s.issuerPK = some pk) (client : Fin (n + 1))
    {l : List VOLEACTNote}
    (hl : ∀ note ∈ l, note.credit < cfg.maxCredit s.secParam ∧
      note.refund < cfg.maxCredit s.secParam ∧
      actCom cfg.toVOLEACTRelConfig s.secParam s.ck note.nf note.ctx note.credit note.opening =
        note.com ∧
      cfg.sig.verify pk (Conservation.wordTag note.com note.refund) note.sig = true) :
    ∀ j note, note ∈ Function.update s.wallets client l j →
      note.credit < cfg.maxCredit s.secParam ∧ note.refund < cfg.maxCredit s.secParam ∧
        actCom cfg.toVOLEACTRelConfig s.secParam s.ck note.nf note.ctx note.credit note.opening =
          note.com ∧
        ∀ pk', s.issuerPK = some pk' →
          cfg.sig.verify pk' (Conservation.wordTag note.com note.refund) note.sig = true := by
  intro j note hnote
  rcases eq_or_ne j client with rfl | hne
  · rw [Function.update_self] at hnote
    obtain ⟨hc, hr, hco, hs⟩ := hl note hnote
    exact ⟨hc, hr, hco, fun pk' hpk' => by
      cases hpk.symm.trans hpk'
      exact hs⟩
  · rw [Function.update_of_ne hne] at hnote
    exact hinv.wallet_ok j note hnote

private theorem inv_settleClientIssue {cfg : VOLEACTConfig} {n : ℕ}
    {s : VOLEACTState n} (hinv : s.Inv cfg) (reqId : ℕ) (client : Fin (n + 1))
    (ctx : List Bool) (amt : ℕ) (nf opening com : List Bool) (sig? : Option (List Bool))
    (hamt : amt < cfg.maxCredit s.secParam)
    (hcom : actCom cfg.toVOLEACTRelConfig s.secParam s.ck nf ctx amt opening = com) :
    (settleClientIssue cfg s reqId client ctx amt nf opening com sig?).Inv cfg := by
  have hfin := hinv.set_clientIssues (reqId := reqId)
    (eNew := { client, phase := .finalized none }) trivial (iss' := s.issuerIssues)
  dsimp only [settleClientIssue]
  split
  · split_ifs with hv
    · refine ⟨inv_wallet_update hinv ‹_› client fun note hm => ?_,
        (hinv.set_clientIssues (reqId := reqId)
          (eNew := { client, phase := .finalized (some (2 * reqId)) }) trivial
          (iss' := s.issuerIssues)).clientIssues_ok,
        hinv.clientSpends_ok,
        (fun h => by cases ‹s.issuerPK = some _›.symm.trans h), hinv.spent_nodup⟩
      rcases List.mem_cons.mp hm with rfl | hmem
      · exact ⟨hamt, Nat.zero_lt_of_lt hamt, hcom, hv⟩
      · have hw := hinv.wallet_ok client note hmem
        exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2 _ ‹_›⟩
    · exact hfin
  · exact hfin

private theorem inv_settleClientSpend {cfg : VOLEACTConfig} {n : ℕ}
    {s : VOLEACTState n} (hinv : s.Inv cfg) (sid : ℕ) (client : Fin (n + 1)) (noteId : ℕ)
    (ctx newNf : List Bool) (newC : ℕ) (newO newCom : List Bool) (rep? : Option (ℕ × List Bool))
    (hc : newC < cfg.maxCredit s.secParam)
    (hcom : actCom cfg.toVOLEACTRelConfig s.secParam s.ck newNf ctx newC newO = newCom) :
    (settleClientSpend cfg s sid client noteId ctx newNf newC newO newCom rep?).Inv cfg := by
  have hfin := hinv.set_clientSpends (sid := sid)
    (eNew := { client, phase := .finalized none }) trivial (an' := s.anon)
  dsimp only [settleClientSpend]
  split
  · split_ifs with hv
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      refine ⟨inv_wallet_update hinv ‹_› client fun note hm => ?_,
        hinv.clientIssues_ok,
        (hinv.set_clientSpends (sid := sid)
          (eNew := { client, phase := .finalized (some ⟨2 * sid + 1, _⟩) }) trivial
          (an' := s.anon)).clientSpends_ok,
        (fun h => by cases ‹s.issuerPK = some _›.symm.trans h), hinv.spent_nodup⟩
      rcases (List.mem_or_eq_of_mem_set hm).symm with rfl | hmem
      · exact ⟨hc, hv.1, hcom, hv.2⟩
      · have hw := hinv.wallet_ok client note hmem
        exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2 _ ‹_›⟩
    · exact hfin
  · exact hfin

private theorem inv_of_pure_support {cfg : VOLEACTConfig} {n : ℕ} {α : Type}
    {spec : (Fin (n + 1) × NIZKInput) → Type} {a : α} {s' : VOLEACTState n}
    (hinv : s'.Inv cfg) {y : α × VOLEACTState n}
    (hy : y ∈ OracleComp.support (pure (a, s') : ProbOracleComp spec (α × VOLEACTState n))) :
    y.2.Inv cfg := by
  supp_cases hy
  exact hinv

private theorem inv_of_bind_support {cfg : VOLEACTConfig} {n : ℕ} {α β : Type}
    {spec : (Fin (n + 1) × NIZKInput) → Type}
    {p : ProbOracleComp spec α} {k : α → ProbOracleComp spec (β × VOLEACTState n)}
    (hk : ∀ a y, y ∈ OracleComp.support (k a) → y.2.Inv cfg)
    {y : β × VOLEACTState n} (hy : y ∈ OracleComp.support (p >>= k)) :
    y.2.Inv cfg := by
  supp_cases hy with ⟨a, -, ha⟩
  exact hk a y ha

private theorem inv_of_query_support {cfg : VOLEACTConfig} {n : ℕ} {α : Type}
    {q : Fin (n + 1) × NIZKInput}
    {k : partySpec (n + 1) NIZKInput NIZKOutput q → α × VOLEACTState n}
    (hk : ∀ out, (k out).2.Inv cfg) {y : α × VOLEACTState n}
    (hy : y ∈ OracleComp.support
      (ProbOracleComp.query (spec := partySpec (n + 1) NIZKInput NIZKOutput) q >>=
        fun out => pure (k out))) :
    y.2.Inv cfg :=
  inv_of_bind_support (fun out _ hy' => inv_of_pure_support (hk out) hy') hy

private theorem inv_onInput_issuer (cfg : VOLEACTConfig) {n : ℕ} (x : ACTInput)
    {s : VOLEACTState n} (hinv : s.Inv cfg) {y : Option (ACTOutput n) × VOLEACTState n}
    (hy : y ∈ OracleComp.support ((voleACTOnInput cfg 0 x).run s)) :
    y.2.Inv cfg := by
  cases x <;> dsimp only [voleACTOnInput, StateT.run] at hy <;> simp only [↓reduceIte] at hy
  all_goals repeat' (first
    | exact inv_of_pure_support hinv hy
    | exact inv_of_pure_support hinv.with_nonWallet hy
    | split at hy)
  · exact inv_of_bind_support (fun _ _ hy' => inv_of_pure_support hinv.with_nonWallet hy') hy
  · have hfresh := not_mem_spentNullifiers_of_findSpentRecord_eq_none ‹s.findSpentRecord _ _ = none›
    refine inv_of_bind_support (fun σ _ hy' => ?_) hy
    split_ifs at hy'
    · refine inv_of_pure_support ?_ hy'
      exact ⟨hinv.wallet_ok, hinv.clientIssues_ok, hinv.clientSpends_ok, hinv.pk_none_empty, by
        simpa only [VOLEACTState.spentNullifiers, List.map_cons] using
          List.nodup_cons.mpr ⟨hfresh, hinv.spent_nodup⟩⟩
    · exact inv_of_pure_support hinv hy'

private theorem inv_onInput_client (cfg : VOLEACTConfig) {n : ℕ} {i : Fin (n + 1)}
    (hi : i ≠ 0) (x : ACTInput) {s : VOLEACTState n} (hinv : s.Inv cfg)
    {y : Option (ACTOutput n) × VOLEACTState n}
    (hy : y ∈ OracleComp.support ((voleACTOnInput cfg i x).run s)) :
    y.2.Inv cfg := by
  cases x <;> dsimp only [voleACTOnInput, StateT.run] at hy <;> simp only [hi, ↓reduceIte] at hy
  all_goals repeat' (first
    | exact inv_of_pure_support hinv hy
    | split at hy)
  · have hg : (decide (_ ≤ cfg.ctxBound s.secParam) &&
        decide (1 ≤ _ ∧ _ < cfg.maxCredit s.secParam)) = true := ‹_›
    obtain ⟨_, hpos, hamt⟩ := by
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using hg
    refine inv_of_bind_support (fun nf _ hy1 =>
      inv_of_bind_support (fun r _ hy2 =>
        inv_of_query_support (fun out => ?_) hy2) hy1) hy
    split
    · refine ⟨hinv.wallet_ok, fun e he => (List.mem_append.mp he).elim
        (hinv.clientIssues_ok e) (fun heq => ?_),
        hinv.clientSpends_ok, hinv.pk_none_empty, hinv.spent_nodup⟩
      rw [List.mem_singleton] at heq
      subst heq
      exact ⟨hpos, hamt, rfl⟩
    · exact hinv
  · refine inv_of_bind_support (fun nf' _ hy1 =>
      inv_of_bind_support (fun r' _ hy2 =>
        inv_of_query_support (fun out => ?_) hy2) hy1) hy
    split
    · refine ⟨hinv.wallet_ok, hinv.clientIssues_ok,
        fun e he => (List.mem_append.mp he).elim (hinv.clientSpends_ok e) (fun heq => ?_),
        hinv.pk_none_empty, hinv.spent_nodup⟩
      rw [List.mem_singleton] at heq
      subst heq
      exact ⟨by grind [VOLEACTNote.canSpend], rfl⟩
    · exact hinv

/-- Handler-level invariant preservation for `voleACTOnInput`: every state in the support of any
party-port activation (across all `fnizk` replies and private coins) preserves `VOLEACTState.Inv`.
-/
theorem voleACTOnInput_preserves_inv (cfg : VOLEACTConfig) {n : ℕ} (i : Fin (n + 1))
    (x : ACTInput) {s : VOLEACTState n} (hinv : s.Inv cfg)
    {y : Option (ACTOutput n) × VOLEACTState n}
    (hy : y ∈ OracleComp.support ((voleACTOnInput cfg i x).run s)) :
    y.2.Inv cfg := by
  by_cases hi : i = 0
  · subst hi
    exact inv_onInput_issuer cfg x hinv hy
  · exact inv_onInput_client cfg hi x hinv hy

/-- Handler-level invariant preservation for `voleACTOnNet`: every state in the support of any
network activation preserves `VOLEACTState.Inv`. -/
theorem voleACTOnNet_preserves_inv (cfg : VOLEACTConfig) {n : ℕ} (q : ACTNetQ n)
    {s : VOLEACTState n} (hinv : s.Inv cfg)
    {y : ACTNetR n × VOLEACTState n}
    (hy : y ∈ OracleComp.support ((voleACTOnNet cfg q).run s)) :
    y.2.Inv cfg := by
  cases q with
  | setCorruptPK pk =>
    supp_cases hy [voleACTOnNet, StateT.run]
    split_ifs with hg
    · have hnone := Option.isNone_iff_eq_none.mp hg.2
      exact ⟨fun j note hm => by
          rw [hinv.pk_none_empty hnone j] at hm
          exact (List.not_mem_nil hm).elim,
        hinv.clientIssues_ok, hinv.clientSpends_ok, by simp, hinv.spent_nodup⟩
    · exact hinv
  | clientSendIssue reqId =>
    dsimp only [voleACTOnNet, StateT.run] at hy
    split at hy
    · have hok := hinv.clientIssues_ok _ (List.mem_of_getElem? ‹s.clientIssues[reqId]? = some _›)
      refine inv_of_query_support (fun out => ?_) hy
      split
      · exact hinv.set_clientIssues hok
      · exact hinv
    · exact inv_of_pure_support hinv hy
  | deliverIssueReq reqId =>
    dsimp only [voleACTOnNet, StateT.run] at hy
    repeat' (first | exact inv_of_pure_support hinv hy | split at hy)
    have hok := hinv.clientIssues_ok _ (List.mem_of_getElem? ‹s.clientIssues[reqId]? = some _›)
    refine inv_of_query_support (fun out => ?_) hy
    split
    · exact hinv.set_clientIssues hok
    · exact hinv
  | deliverIssueReply reqId idx cs =>
    supp_cases hy [voleACTOnNet, StateT.run]
    split
    · have hok := hinv.clientIssues_ok _ (List.mem_of_getElem? ‹s.clientIssues[reqId]? = some _›)
      split_ifs
      · exact inv_settleClientIssue hinv _ _ _ _ _ _ _ _ hok.2.1 hok.2.2
      · exact hinv
    · have hok := hinv.clientIssues_ok _ (List.mem_of_getElem? ‹s.clientIssues[reqId]? = some _›)
      repeat' (first
        | exact hinv
        | exact inv_settleClientIssue hinv _ _ _ _ _ _ _ _ hok.2.1 hok.2.2
        | split)
    · exact hinv
  | clientSendSpend sid =>
    dsimp only [voleACTOnNet, StateT.run] at hy
    split at hy
    · have hok := hinv.clientSpends_ok _ (List.mem_of_getElem? ‹s.clientSpends[sid]? = some _›)
      refine inv_of_query_support (fun out => ?_) hy
      repeat' (first
        | exact hinv
        | exact hinv.with_nonWallet
        | exact hinv.set_clientSpends hok
        | split)
    · exact inv_of_pure_support hinv hy
  | clientFinishSpend sid =>
    supp_cases hy [voleACTOnNet, StateT.run]
    split
    · have hok := hinv.clientSpends_ok _ (List.mem_of_getElem? ‹s.clientSpends[sid]? = some _›)
      split
      · exact inv_settleClientSpend hinv.with_nonWallet _ _ _ _ _ _ _ _ _ hok.1 hok.2
      · exact hinv.with_nonWallet
    · exact hinv
  | getParams | readIssueReply _ | anon _ | corruptIssueReq _ _ _ _ _
      | issuerFinishVerifyIssue _ | issuerPollSpend | issuerFinishVerifySpend _ =>
    dsimp only [voleACTOnNet, StateT.run] at hy
    repeat' (first
      | exact inv_of_pure_support hinv hy
      | exact inv_of_pure_support hinv.with_nonWallet hy
      | exact inv_of_query_support (fun out => by
          repeat' (first | exact hinv | exact hinv.with_nonWallet | split)) hy
      | split at hy)

/-- Every live wallet note in a `VOLEACTState.Inv` state that passes `VOLEACTNote.canSpend` yields
a valid `actNIZKRel` spend statement and witness for any fresh change nullifier and opening. -/
theorem VOLEACTState.Inv.spend_witness_valid {cfg : VOLEACTConfig} {n : ℕ} {s : VOLEACTState n}
    (hinv : s.Inv cfg) {i : Fin (n + 1)} {old : VOLEACTNote} (hold : old ∈ s.wallets i)
    {pk : List Bool} (hpk : s.issuerPK = some pk) {debit : ℕ}
    (hcan : old.canSpend (cfg.maxCredit s.secParam) debit = true)
    (nf' r' : List Bool) :
    let t' := old.balance - debit
    let c' := actCom cfg.toVOLEACTRelConfig s.secParam s.ck nf' old.ctx t' r'
    actNIZKRel cfg.toVOLEACTRelConfig s.secParam
      (encActNIZKStmt (s.ck, .spend ⟨pk, old.ctx, old.nf, debit, c'⟩))
      (encProofWitness (.spend ⟨old.credit, old.opening, old.refund, old.sig, nf', t', r'⟩)) =
        true := by
  obtain ⟨hcred, href, hcom, hsig⟩ := hinv.wallet_ok i old hold
  have hsig' := hsig pk hpk
  dsimp only
  grind [VOLEACTNote.canSpend, VOLEACTNote.balance]

/-! ### Concurrent nullifier queuing and phase closure -/

/-- After `resolveSpentEntries cfg record anon l`, no entry in the resulting spend list remains
open (`.verifying`, `.queued`, or `.pending`) for `(record.ctx, record.nf)`. -/
theorem resolveSpentEntries_no_open_nullifier (cfg : VOLEACTConfig) {n : ℕ}
    (record : SpentRecord) (anon : AnonState n) (l : List IssuerSpendPhase) :
    ∀ ph ∈ (resolveSpentEntries cfg record anon l).2,
      ∀ d, ph.openData? = some d → d.ctx ≠ record.ctx ∨ d.nf ≠ record.nf := by
  induction l generalizing anon with
  | nil => simp [resolveSpentEntries]
  | cons hd tl ih =>
    intro ph hm d hopen
    simp only [resolveSpentEntries, List.mem_cons] at hm
    rcases hm with rfl | htl
    · cases hd <;> grind [IssuerSpendPhase.openData?]
    · exact ih _ ph htl d hopen

/-- After `resolveRejectedEntries cfg rej anon l`, no entry in the resulting spend list remains
open (`.verifying`, `.queued`, or `.pending`) for the exact rejected tuple
`rej = (ctx, nf, debit, changeCom)`. -/
theorem resolveRejectedEntries_no_open_rejected (cfg : VOLEACTConfig) {n : ℕ}
    (rej : RejectedSpend) (anon : AnonState n) (l : List IssuerSpendPhase) :
    ∀ ph ∈ (resolveRejectedEntries cfg rej anon l).2,
      ∀ d, ph.openData? = some d →
        d.ctx ≠ rej.ctx ∨ d.nf ≠ rej.nf ∨ d.debit ≠ rej.debit ∨ d.changeCom ≠ rej.changeCom := by
  induction l generalizing anon with
  | nil => simp [resolveRejectedEntries]
  | cons hd tl ih =>
    intro ph hm d hopen
    simp only [resolveRejectedEntries, List.mem_cons] at hm
    rcases hm with rfl | htl
    · cases hd <;> grind [IssuerSpendPhase.openData?]
    · exact ih _ ph htl d hopen

/-! ### Interface lemmas -/

/-- When `spendRefund sid refund?` runs on a `.pending` spend whose `(ctx, nf)` already has a
recorded `SpentRecord`, it answers `d.hAnon` on `fanon` with
`spentReplyFor record d.debit d.changeCom` (replaying `(record.refund, record.sig)` on a match or
`none` on a conflict) and marks `sid` `.decided`. -/
theorem voleACTOnInput_spendRefund_resolves_spent (cfg : VOLEACTConfig) {n : ℕ}
    (s : VOLEACTState n) (sid : ℕ) (d : IssuerSpendData) (refund? : Option ℕ)
    (hpend : s.issuerSpends[sid]? = some (.pending d))
    {record : SpentRecord} (hfound : s.findSpentRecord d.ctx d.nf = some record) :
    let rep? := spentReplyFor record d.debit d.changeCom
    (voleACTOnInput cfg 0 (.spendRefund sid refund?)).run s =
      pure (none, { s with
        anon := (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0
          (.sendReply d.hAnon (encSpendRepWire rep?)) s.anon).2
        issuerSpends := s.issuerSpends.set sid (.decided (rep?.map Prod.fst)) }) := by
  simp only [voleACTOnInput, StateT.run, ↓reduceIte, hpend, hfound]

/-- When `spendRefund sid none` rejects a `.pending` spend for a fresh, non-rejected
`(d.ctx, d.nf, d.debit, d.changeCom)`, it answers `d.hAnon` on `fanon` with `encSpendRepWire none`,
marks `sid` `.decided none`, resolves all other open duplicates of that exact rejected tuple via
`resolveRejectedEntries`, records the rejected tuple in `rejectedSpends`, and promotes the first
remaining `.queued` spend for `(d.ctx, d.nf)` via `promoteQueuedNullifier`. -/
theorem voleACTOnInput_spendRefund_reject_promotes_queued (cfg : VOLEACTConfig) {n : ℕ}
    (s : VOLEACTState n) (sid : ℕ) (d : IssuerSpendData)
    (hpend : s.issuerSpends[sid]? = some (.pending d))
    (hfresh : s.findSpentRecord d.ctx d.nf = none)
    (hnotRej : s.isRejectedSpend d.ctx d.nf d.debit d.changeCom = false) :
    let anon₁ := (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0
      (.sendReply d.hAnon (encSpendRepWire none)) s.anon).2
    let rej : RejectedSpend :=
      { ctx := d.ctx, nf := d.nf, debit := d.debit, changeCom := d.changeCom }
    let res := resolveRejectedEntries cfg rej anon₁ (s.issuerSpends.set sid (.decided none))
    (voleACTOnInput cfg 0 (.spendRefund sid none)).run s =
      pure (none, { s with
        anon := res.1
        issuerSpends := promoteQueuedNullifier d.ctx d.nf res.2
        rejectedSpends := rej :: s.rejectedSpends }) := by
  simp only [voleACTOnInput, StateT.run, ↓reduceIte, hpend, hfresh, hnotRej, Bool.false_eq_true]

/-- When `issuerFinishVerifySpend sid` receives a `true` verification verdict for a fresh,
non-rejected `(d.ctx, d.nf, d.debit, d.changeCom)` that already has a `.pending` entry
(`s.hasPendingNullifier d.ctx d.nf = true`), it holds `sid` in `.queued` so the issuer sees at most
one `pendingSpend` per `(ctx, nf)`. -/
theorem voleACTOnNet_issuerFinishVerifySpend_queues_concurrent (cfg : VOLEACTConfig) {n : ℕ}
    (s : VOLEACTState n) (sid hVer : ℕ) (d : IssuerSpendData)
    (hver : s.issuerSpends[sid]? = some (.verifying hVer d))
    (hfresh : s.findSpentRecord d.ctx d.nf = none)
    (hnotRej : s.isRejectedSpend d.ctx d.nf d.debit d.changeCom = false)
    (hhas : s.hasPendingNullifier d.ctx d.nf = true) :
    (voleACTOnNet cfg (.issuerFinishVerifySpend sid)).run s =
      (ProbOracleComp.query (spec := partySpec (n + 1) NIZKInput NIZKOutput)
        (0, .pollVerify hVer) >>= fun out =>
        pure (match out with
          | some (.verified true) =>
            (.ack, { s with issuerSpends := s.issuerSpends.set sid (.queued d) })
          | some (.verified false) =>
            let anon' := (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0
              (.sendReply d.hAnon (encSpendRepWire none)) s.anon).2
            (.ack, { s with
              anon := anon', issuerSpends := s.issuerSpends.set sid (.decided none) })
          | _ => (.ack, s))) := by
  simp only [voleACTOnNet, StateT.run, hver, hfresh, hnotRej, Bool.false_eq_true, hhas, ↓reduceIte]
  rfl

/-- When `issuerPollSpend` reads an unseen `fanon` handle carrying a valid `SpendReqWire` whose
`(ctx, nf)` already has a recorded `SpentRecord`, it replies immediately on `fanon` with
`spentReplyFor record w.debit w.changeCom` (replaying `some (record.refund, record.sig)` when
`(debit, changeCom)` match or `none` on a conflicting double-spend) without modifying `issuerSpends`
or `spentLedger`. -/
theorem voleACTOnNet_issuerPollSpend_spent (cfg : VOLEACTConfig) {n : ℕ}
    (s : VOLEACTState n) (h0 : (0 : Fin (n + 1)) ∉ s.corrupt) {pk : List Bool}
    (hpk : s.issuerPK = some pk) {hAnon : ℕ} {w : SpendReqWire}
    (hpoll : s.anon.nextDeliveredReq = some (hAnon, encSpendReqWire w))
    (hunseen : hAnon ∉ s.seenAnonHandles)
    (hctx : w.ctx.length ≤ cfg.ctxBound s.secParam)
    (hdeb : w.debit < cfg.maxCredit s.secParam)
    {record : SpentRecord} (hfound : s.findSpentRecord w.ctx w.nf = some record) :
    (voleACTOnNet cfg .issuerPollSpend).run s =
      pure (.ack, { s with
        anon := (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0
          (.sendReply hAnon (encSpendRepWire (spentReplyFor record w.debit w.changeCom))) s.anon).2
        seenAnonHandles := hAnon :: s.seenAnonHandles }) := by
  have hnotc : s.seenAnonHandles.contains hAnon = false :=
    Bool.eq_false_iff.mpr fun hc => hunseen (List.contains_iff_mem.mp hc)
  have hdec : spendReqWireDecoder.decode (encSpendReqWire w) = w :=
    spendReqWireDecoder.decode_enc w
  simp only [voleACTOnNet, StateT.run, h0, hpk, fanonOnInput, hpoll, Option.map_some, hnotc,
    Bool.false_eq_true, hdec, hctx, hdeb, and_self, decide_true, hfound, not_false_eq_true,
    ↓reduceIte]

/-- When `issuerPollSpend` reads an unseen `fanon` handle carrying a valid `SpendReqWire` whose
`(ctx, nf)` is unspent (`findSpentRecord = none`) but whose exact `(ctx, nf, debit, changeCom)`
tuple was previously rejected (`isRejectedSpend = true`), it replies immediately on `fanon` with
`encSpendRepWire none` without invoking `fnizk` or appending to `issuerSpends`. -/
theorem voleACTOnNet_issuerPollSpend_rejected (cfg : VOLEACTConfig) {n : ℕ}
    (s : VOLEACTState n) (h0 : (0 : Fin (n + 1)) ∉ s.corrupt) {pk : List Bool}
    (hpk : s.issuerPK = some pk) {hAnon : ℕ} {w : SpendReqWire}
    (hpoll : s.anon.nextDeliveredReq = some (hAnon, encSpendReqWire w))
    (hunseen : hAnon ∉ s.seenAnonHandles)
    (hctx : w.ctx.length ≤ cfg.ctxBound s.secParam)
    (hdeb : w.debit < cfg.maxCredit s.secParam)
    (hfresh : s.findSpentRecord w.ctx w.nf = none)
    (hrej : s.isRejectedSpend w.ctx w.nf w.debit w.changeCom = true) :
    (voleACTOnNet cfg .issuerPollSpend).run s =
      pure (.ack, { s with
        anon := (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0
          (.sendReply hAnon (encSpendRepWire none)) s.anon).2
        seenAnonHandles := hAnon :: s.seenAnonHandles }) := by
  have hnotc : s.seenAnonHandles.contains hAnon = false :=
    Bool.eq_false_iff.mpr fun hc => hunseen (List.contains_iff_mem.mp hc)
  have hdec : spendReqWireDecoder.decode (encSpendReqWire w) = w :=
    spendReqWireDecoder.decode_enc w
  simp only [voleACTOnNet, StateT.run, h0, hpk, fanonOnInput, hpoll, Option.map_some, hnotc,
    Bool.false_eq_true, hdec, hctx, hdeb, and_self, decide_true, hfresh, hrej, not_false_eq_true,
    ↓reduceIte]

end Cslib.Crypto.Protocols.UC.VOLEACT
