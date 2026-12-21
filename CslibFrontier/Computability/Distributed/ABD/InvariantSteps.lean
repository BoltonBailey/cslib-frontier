/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.ABD.InvariantFrame

/-!
# Internal safety-invariant step proofs for the ABD protocol

This internal module proves transition preservation of `ABDGood` across client invocations,
replica `.query` / `.store` handling, Phase-1 `.queryResp` accumulation and quorum transition,
Phase-2 `.ack` accumulation and completion, and derives `reachable_abdGood`.

Downstream modules (`ABD.Liveness`, `ABD.Protocol`) import this module privately so `ABDGood`
stays hidden from external clients.

## Main results

* `Cslib.Distributed.ABD.reachable_abdGood`: every state reachable under `abdProtocol P V v₀ t`
  satisfies `∃ opTag, ABDGood v₀ t s opTag` when `2 * t < Fintype.card P`.
-/

public section

namespace Cslib.Distributed.ABD

open Cslib

section StepProofs

variable {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder P] [DecidableEq V]

attribute [local grind =] MsgWF PhaseValValid PrecTagOrder phase2Choice

/-- Specialization of `abdGood_step` to deliveries with `resp = none` keeping `history` and `opTag`
intact across the transition. -/
private lemma abdGood_deliver_same_opTag {v₀ : V} {t : ℕ}
    {s : State P (ABDState P V) (ABDMsg P V) V} {opTag : ℕ → Option (Tag P)}
    (hg : ABDGood v₀ t s opTag) {e : Envelope P (ABDMsg P V)}
    (nextSt : ABDState P V) (outMsgs : Multiset (P × ABDMsg P V))
    (hout : (abdProtocol P V v₀ t).onRecv e.dest (s.proc e.dest).state e.src e.body =
      ⟨nextSt, outMsgs, none⟩)
    (ad : ActorDelta v₀ t s e.dest nextSt (s.proc e.dest).pending (s.msgs.erase e) outMsgs
      s.history opTag) :
    ABDGood v₀ t ((abdProtocol P V v₀ t).doDeliver e s) opTag := by
  rw [(abdProtocol P V v₀ t).doDeliver_of_resp_eq_none hout]
  exact abdGood_step hg (HistDelta.unchanged hg e.dest) ad

/-- Shared preservation helper for deliveries that emit zero messages (`outMsgs = 0`, `resp = none`)
and update only `phase` at `e.dest` (leaving `repTag`, `repVal`, and `nextReqId` unchanged). -/
private lemma abdGood_deliver_phase_update {v₀ : V} {t : ℕ}
    {s : State P (ABDState P V) (ABDMsg P V) V} {opTag : ℕ → Option (Tag P)}
    (hg : ABDGood v₀ t s opTag) {e : Envelope P (ABDMsg P V)}
    (newPhase : ClientPhase P V)
    (hout : (abdProtocol P V v₀ t).onRecv e.dest (s.proc e.dest).state e.src e.body =
      ⟨{ (s.proc e.dest).state with phase := newPhase }, 0, none⟩)
    (hps_dest : ProcSync t s.history (s.proc e.dest).state.nextReqId
      (fun q => (Function.update s.proc e.dest
        ⟨{ (s.proc e.dest).state with phase := newPhase }, (s.proc e.dest).pending⟩ q).state.repTag)
      opTag e.dest (s.proc e.dest).pending newPhase)
    (hp1_dest : ∀ rId < (s.proc e.dest).state.nextReqId,
      (∀ knd resp bt bv, (s.proc e.dest).state.phase = .phase1 rId knd resp bt bv → False) →
      ∀ knd resp bt bv, newPhase = .phase1 rId knd resp bt bv → False)
    (hp2_dest : ∀ rId < (s.proc e.dest).state.nextReqId,
      (∀ knd resp bt bv, (s.proc e.dest).state.phase = .phase1 rId knd resp bt bv → False) →
      ∀ knd cT cV acks, newPhase = .phase2 rId knd cT cV acks →
        ∃ acks₀, (s.proc e.dest).state.phase = .phase2 rId knd cT cV acks₀)
    (hphase_val_dest : PhaseValValid v₀ s.history opTag newPhase)
    (hp1_dest_prec : ∀ pend rId knd resp' bt' bv',
      (s.proc e.dest).pending = some pend → newPhase = .phase1 rId knd resp' bt' bv' →
      ∀ a τ_a, prec s.history a pend.opId → opTag a = some τ_a →
      ∃ Q : Finset P, Fintype.card P - t ≤ Q.card ∧ (∀ q ∈ Q, τ_a ≤ (s.proc q).state.repTag) ∧
        (∀ q ∈ Q, ∀ rt rv,
          ⟨q, e.dest, .queryResp rId rt rv⟩ ∈
            s.msgs.erase e + (0 : Multiset _).map (tagSender e.dest) →
            τ_a ≤ rt) ∧
        (∀ q ∈ Q, q ∈ resp' → τ_a ≤ bt')) :
    ABDGood v₀ t ((abdProtocol P V v₀ t).doDeliver e s) opTag :=
  abdGood_deliver_same_opTag hg _ 0 hout
    ⟨le_rfl, fun _ => Multiset.mem_of_mem_erase, (by simp), hps_dest, le_rfl, hp1_dest, hp2_dest,
      (by simp), hg.val_valid.1 e.dest, hphase_val_dest, hp1_dest_prec⟩

/-- Preservation of `ABDGood` for any delivery with `resp = none` that leaves `phase` and
`nextReqId` at `e.dest` unchanged (stale messages and replica `.query` / `.store` handlers). -/
private lemma abdGood_deliver_keep_phase {v₀ : V} {t : ℕ}
    {s : State P (ABDState P V) (ABDMsg P V) V} {opTag : ℕ → Option (Tag P)}
    (hg : ABDGood v₀ t s opTag) {e : Envelope P (ABDMsg P V)}
    (nextSt : ABDState P V) (outMsgs : Multiset (P × ABDMsg P V))
    (hout : (abdProtocol P V v₀ t).onRecv e.dest (s.proc e.dest).state e.src e.body =
      ⟨nextSt, outMsgs, none⟩)
    (hphase_eq : nextSt.phase = (s.proc e.dest).state.phase)
    (hnext_eq : nextSt.nextReqId = (s.proc e.dest).state.nextReqId)
    (hout_wf : ∀ pm ∈ outMsgs, MsgWF v₀
      ⟨s.msgs.erase e + outMsgs.map (tagSender e.dest),
        Function.update s.proc e.dest ⟨nextSt, (s.proc e.dest).pending⟩, s.history, s.step + 1⟩
      opTag e.dest pm.1 pm.2)
    (hout_qresp : ∀ d rId rt rv,
      (d, .queryResp rId rt rv) ∈ outMsgs → (s.proc e.dest).state.repTag ≤ rt)
    (hrep_val_dest : TagValidVal v₀ s.history opTag nextSt.repTag nextSt.repVal) :
    ABDGood v₀ t ((abdProtocol P V v₀ t).doDeliver e s) opTag :=
  abdGood_deliver_same_opTag hg nextSt outMsgs hout
    ⟨repTag_le_of_onRecv_eq hout, fun _ => Multiset.mem_of_mem_erase, hout_qresp,
      hnext_eq.symm ▸ hphase_eq.symm ▸ procSync_transport le_rfl le_rfl
        (update_proc_repTag_le s.proc (repTag_le_of_onRecv_eq hout))
        (fun _ _ _ hc => ⟨hc, rfl, rfl, rfl, id⟩) (hg.proc_sync e.dest),
      hnext_eq.symm.le, (by grind), (by grind), hout_wf, hrep_val_dest,
      hphase_eq ▸ hg.val_valid.2.1 e.dest, fun _ _ _ _ _ _ hp1 hp2 _ _ hpr hτ =>
        prec_phase1_step_of_old hg (fun _ => Multiset.mem_of_mem_erase) hout_qresp
          hp1 (hphase_eq.symm.trans hp2) hpr hτ⟩

/-- Helper for a message delivery that leaves local states, `pending`, and `history` unchanged and
emits zero messages (stale or out-of-phase messages). -/
private lemma abdGood_deliver_noop {v₀ : V} {t : ℕ}
    {s : State P (ABDState P V) (ABDMsg P V) V} {opTag : ℕ → Option (Tag P)}
    (hg : ABDGood v₀ t s opTag) {e : Envelope P (ABDMsg P V)}
    (hnoop : abdOnRecv t e.dest (s.proc e.dest).state e.src e.body =
      ⟨(s.proc e.dest).state, 0, none⟩) :
    ABDGood v₀ t ((abdProtocol P V v₀ t).doDeliver e s) opTag :=
  abdGood_deliver_keep_phase hg _ 0 hnoop rfl rfl (by simp) (by simp) (hg.val_valid.1 e.dest)

/-- Helper preserving `ABDGood` when a replica handles `.query` or `.store`. -/
private lemma abdGood_deliver_replica {v₀ : V} {t : ℕ}
    {s : State P (ABDState P V) (ABDMsg P V) V} {opTag : ℕ → Option (Tag P)}
    (hg : ABDGood v₀ t s opTag) {src dest : P} {body : ABDMsg P V}
    (he : ⟨src, dest, body⟩ ∈ s.msgs)
    (hrep : (∃ reqId, body = .query reqId) ∨ (∃ reqId τ v, body = .store reqId τ v)) :
    ABDGood v₀ t ((abdProtocol P V v₀ t).doDeliver ⟨src, dest, body⟩ s) opTag := by
  have he_wf := hg.msg_wf _ he
  rcases hrep with ⟨reqId, rfl⟩ | ⟨reqId, inTag, inVal, rfl⟩
  · refine abdGood_deliver_keep_phase hg _
      {(src, .queryResp reqId (s.proc dest).state.repTag (s.proc dest).state.repVal)}
      rfl rfl rfl (fun pm hpm => by
        obtain rfl := Multiset.mem_singleton.mp hpm
        exact ⟨by grind, hg.val_valid.1 dest⟩)
      (fun _ _ _ _ hm =>
        (by simpa [Prod.mk.injEq] using hm : _ ∧ _ ∧ _ = _ ∧ _ = _).2.2.1 ▸ le_rfl)
      (hg.val_valid.1 dest)
  · obtain ⟨hreq, htv, hp1, hp2⟩ := he_wf
    let nextSt := if (s.proc dest).state.repTag < inTag then
      { (s.proc dest).state with repTag := inTag, repVal := inVal } else (s.proc dest).state
    refine abdGood_deliver_keep_phase hg nextSt {(src, .ack reqId)} rfl (by grind) (by grind)
      (fun pm hpm => ?_) (by simp) (by
        dsimp only [nextSt]
        split_ifs <;> first | exact htv | exact hg.val_valid.1 dest)
    obtain rfl := Multiset.mem_singleton.mp hpm
    refine ⟨by grind, fun k r bt bv hph => hp1 k r bt bv (by grind), fun k cT cV a hph => ?_⟩
    simpa [nextSt, abdOnRecv, (hp2 k cT cV a (by grind)).1] using
      abdOnRecv_store_le_repTag t dest (s.proc dest).state src reqId inTag inVal

omit [DecidableEq V] in
private lemma abdGood_invoke {v₀ : V} {t : ℕ} (h2t : 2 * t < Fintype.card P)
    {s : State P (ABDState P V) (ABDMsg P V) V} {opTag : ℕ → Option (Tag P)}
    (hg : ABDGood v₀ t s opTag) {caller : P} (kind : OpKind V)
    (hpend_none : (s.proc caller).pending = none) :
    ABDGood v₀ t ((abdProtocol P V v₀ t).doInvoke caller kind s) opTag := by
  let reqId := (s.proc caller).state.nextReqId
  let nextSt : ABDState P V :=
    { (s.proc caller).state with
      nextReqId := reqId + 1, phase := .phase1 reqId kind ∅ (initTag P) v₀ }
  let outMsgs : Multiset (P × ABDMsg P V) := broadcastAll P (.query reqId)
  rw [(abdProtocol P V v₀ t).doInvoke_of_resp_eq_none (nextSt := nextSt) (outMsgs := outMsgs) rfl]
  have hprec_to_new := (abdGood_prec_append hg ⟨caller, kind, s.step, .pending⟩ rfl rfl).2
  refine abdGood_step hg (HistDelta.appendPending hg caller kind hpend_none)
    ⟨le_rfl, fun _ hm => hm, (by simp [outMsgs, broadcastAll]), ?_, Nat.le_succ _,
      (by grind), (by grind),
      (fun pm hpm => by
        obtain ⟨q, rfl⟩ := by simpa [outMsgs, broadcastAll] using hpm
        grind),
      tagValidVal_mono (by simp)
        (fun i hi _ hτ => ⟨by simp [List.getElem_append_left hi], hτ⟩) (hg.val_valid.1 caller),
      Or.inl ⟨rfl, rfl⟩, ?_⟩
  · refine ⟨by simp, by simp, by simp, rfl, by simp, hg.tag_out _ le_rfl, Nat.lt_succ_self _,
      by simpa using (by omega : 0 < Fintype.card P - t), fun j hj hjne hjc => ?_⟩
    have hjl : j < s.history.length :=
      Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (by simpa using hj)) hjne
    rw [List.getElem_append_left hjl] at hjc
    have := (hg.hist_wf j hjl).2.2.2.2
    refine (hprec_to_new j).mpr ⟨hjl, ?_⟩
    cases hst : s.history[j].status with
    | doneRead _ _ | doneWrite _ => rfl
    | pending => grind
  · rintro _ _ _ _ _ _ ⟨⟩ ⟨⟩ a τ_a hprec hτ_a
    obtain ⟨hal, hcomp_a⟩ := (hprec_to_new a).mp hprec
    obtain ⟨Q, hQcard, hQtag⟩ := hg.completed_quorum a hal τ_a hcomp_a hτ_a
    exact ⟨Q, hQcard, hQtag, fun _ _ _ _ hmem => (Multiset.mem_add.mp hmem).elim
      (fun hold => absurd (hg.msg_wf _ hold).1 (Nat.lt_irrefl _))
      (fun hnew => nomatch (mem_map_tagSender_broadcastAll.mp hnew).2),
      fun _ _ hm => nomatch hm⟩

/-- Phase-1 quorum transition (`.phase1 → .phase2`): assigns `chosenTag` at `pend.opId`, checks
write-tag freshness across same-caller writes, and converts `prec_phase1` into `prec_tag` via
`quorum_inter_nonempty`. -/
private lemma abdGood_phase1_to_phase2 {v₀ : V} {t : ℕ}
    (h2t : 2 * t < Fintype.card P) {s : State P (ABDState P V) (ABDMsg P V) V}
    {opTag : ℕ → Option (Tag P)} (hg : ABDGood v₀ t s opTag)
    {src dest : P} {rId : ℕ} {rTag : Tag P} {rVal : V}
    {pend : PendingOp V} (hp_dest : (s.proc dest).pending = some pend)
    {kind : OpKind V} {responses : Finset P} {bestTag : Tag P} {bestVal : V}
    (hph_dest : (s.proc dest).state.phase = .phase1 rId kind responses bestTag bestVal)
    (hquorum : Fintype.card P - t ≤ (insert src responses).card)
    (hbestVal' : TagValidVal v₀ s.history opTag
      (if bestTag < rTag then rTag else bestTag)
      (if bestTag < rTag then rVal else bestVal))
    (hresp'_le : ∀ {Q : Finset P} {τ_a : Tag P},
      (∀ q ∈ Q, ∀ rt rv, ⟨q, dest, .queryResp rId rt rv⟩ ∈ s.msgs → τ_a ≤ rt) →
      (∀ q ∈ Q, q ∈ responses → τ_a ≤ bestTag) →
      ∀ q ∈ Q, q ∈ insert src responses →
        τ_a ≤ (if bestTag < rTag then rTag else bestTag)) :
    ∃ opTag', ABDGood v₀ t ((abdProtocol P V v₀ t).doDeliver
      ⟨src, dest, .queryResp rId rTag rVal⟩ s) opTag' := by
  obtain ⟨hi_pend, hc_pend, hk_pend, hpk_pend, hst_pend, htag_pend, hreq_lt, _, hprev_pend⟩ :=
    by simpa only [hph_dest, hp_dest] using hg.proc_sync dest
  let bestTag' := if bestTag < rTag then rTag else bestTag
  let cv := phase2Choice dest kind bestTag' (if bestTag < rTag then rVal else bestVal)
  let nextSt : ABDState P V := { (s.proc dest).state with phase := .phase2 rId kind cv.1 cv.2 ∅ }
  let outMsgs : Multiset (P × ABDMsg P V) := broadcastAll P (.store rId cv.1 cv.2)
  have hout : (abdProtocol P V v₀ t).onRecv dest (s.proc dest).state src
      (.queryResp rId rTag rVal) = ⟨nextSt, outMsgs, none⟩ := by
    cases kind <;> simp only [abdProtocol, abdOnRecv, hph_dest, ↓reduceIte, hquorum,
      bestTag', cv, phase2Choice, nextSt, outMsgs]
  have hprec_all_a (a : ℕ) (τ_a : Tag P) (hpr : prec s.history a pend.opId)
      (hτ_a : opTag a = some τ_a) : τ_a ≤ bestTag' := by
    obtain ⟨Q, hQcard, _, hQmsg, hQresp⟩ := hg.prec_phase1 dest pend rId kind responses
      bestTag bestVal hp_dest hph_dest a τ_a hpr hτ_a
    obtain ⟨hqQ, hqR'⟩ := Finset.mem_inter.mp
      (quorum_inter_nonempty h2t hQcard hquorum).choose_spec
    exact hresp'_le hQmsg hQresp _ hqQ hqR'
  have hhd := HistDelta.updateTag hg dest pend hi_pend hc_pend hst_pend htag_pend cv.1
    (fun v hk => by
      have hc_eq : cv.1 = nextWriteTag bestTag'.seq dest := by grind
      refine ⟨⟨bestTag'.seq, hc_eq⟩, fun k hk_lt vk hkw hτk => ?_⟩
      obtain ⟨_, hτk_eq⟩ := hg.write_unique.1 k hk_lt vk cv.1 hkw hτk
      have hwr : s.history[k].caller = dest := by
        simpa [nextWriteTag_writer] using congrArg Tag.writer (hτk_eq.symm.trans hc_eq)
      exact lt_irrefl cv.1 (hc_eq ▸ lt_nextWriteTag_of_seq_le (seq_le_of_le
        (hprec_all_a k cv.1 (hprev_pend k hk_lt (by grind) hwr) hτk)) dest))
    (fun a τ_a hpr hτ_a => by
      have hle := hprec_all_a a τ_a hpr hτ_a
      rw [hk_pend]
      cases kind
      · exact hle
      · exact lt_nextWriteTag_of_seq_le (seq_le_of_le hle) dest)
  have hchosen_valid : TagValidVal v₀ s.history
      (Function.update opTag pend.opId (some cv.1)) cv.1 cv.2 := by
    cases kind with
    | read => exact tagValidVal_mono le_rfl hhd.tv_pres hbestVal'
    | write _ => exact Or.inr ⟨pend.opId, hi_pend, hk_pend, Function.update_self ..⟩
  rw [(abdProtocol P V v₀ t).doDeliver_of_resp_eq_none hout]
  exact ⟨_, abdGood_step hg hhd
    ⟨repTag_le_of_onRecv_eq hout, fun _ => Multiset.mem_of_mem_erase,
      (by simp [outMsgs, broadcastAll]),
      hp_dest.symm ▸ ⟨hi_pend, hc_pend, hk_pend, hpk_pend, hst_pend, Function.update_self ..,
        hreq_lt, (by simpa using (by omega : 0 < Fintype.card P - t)), (by simp), hprev_pend⟩,
      le_rfl, (by grind), (by grind),
      (fun pm hpm => by
        obtain ⟨q, rfl⟩ := by simpa [outMsgs, broadcastAll] using hpm
        grind),
      tagValidVal_mono le_rfl hhd.tv_pres (hg.val_valid.1 dest), hchosen_valid, (by grind)⟩⟩

/-- Helper preserving `ABDGood` when a client receives `.queryResp`. -/
private lemma abdGood_deliver_queryResp {v₀ : V} {t : ℕ}
    (h2t : 2 * t < Fintype.card P) {s : State P (ABDState P V) (ABDMsg P V) V}
    {opTag : ℕ → Option (Tag P)} (hg : ABDGood v₀ t s opTag)
    {src dest : P} {rId : ℕ} {rTag : Tag P} {rVal : V}
    (he : ⟨src, dest, .queryResp rId rTag rVal⟩ ∈ s.msgs) :
    ∃ opTag', ABDGood v₀ t ((abdProtocol P V v₀ t).doDeliver
      ⟨src, dest, .queryResp rId rTag rVal⟩ s) opTag' := by
  have he_wf := hg.msg_wf _ he
  cases hph_dest : (s.proc dest).state.phase with
  | idle | phase2 _ _ _ _ _ =>
    exact ⟨opTag, abdGood_deliver_noop hg (by simp [abdOnRecv, hph_dest])⟩
  | phase1 reqId kind responses bestTag bestVal =>
    by_cases hmatch : rId = reqId
    · subst hmatch
      obtain ⟨pend, hp_dest⟩ := hg.pending_of_phase_ne_idle dest (by simp [hph_dest])
      let responses' := insert src responses
      let bestTag' := if bestTag < rTag then rTag else bestTag
      let bestVal' := if bestTag < rTag then rVal else bestVal
      have hbestVal' : TagValidVal v₀ s.history opTag bestTag' bestVal' :=
        if h : bestTag < rTag then by simpa [bestTag', bestVal', h] using he_wf.2
        else by simpa [bestTag', bestVal', h, hph_dest, PhaseValValid] using hg.val_valid.2.1 dest
      have hbest_le : bestTag ≤ bestTag' ∧ rTag ≤ bestTag' :=
        if h : bestTag < rTag then by simpa [bestTag', h] using h.le
        else by simpa [bestTag', h] using le_of_not_gt h
      have hresp'_le {Q : Finset P} {τ_a : Tag P}
          (hQm : ∀ q ∈ Q, ∀ rt rv, ⟨q, dest, .queryResp rId rt rv⟩ ∈ s.msgs → τ_a ≤ rt)
          (hQresp : ∀ q ∈ Q, q ∈ responses → τ_a ≤ bestTag)
          (q : P) (hq : q ∈ Q) (hqR' : q ∈ responses') : τ_a ≤ bestTag' :=
        (Finset.mem_insert.mp hqR').elim
          (fun h => (hQm src (h ▸ hq) rTag rVal he).trans hbest_le.2)
          (fun hqR => (hQresp q hq hqR).trans hbest_le.1)
      by_cases hquorum : Fintype.card P - t ≤ responses'.card
      · exact abdGood_phase1_to_phase2 h2t hg hp_dest hph_dest hquorum hbestVal' hresp'_le
      · obtain ⟨hi_pend, hc_pend, hk_pend, hpk_pend, hst_pend, htag_pend, hreq_lt, _, hprev_pend⟩ :=
          by simpa only [hph_dest, hp_dest] using hg.proc_sync dest
        refine ⟨opTag, abdGood_deliver_phase_update hg
          (.phase1 rId kind responses' bestTag' bestVal')
          (by simp [abdProtocol, abdOnRecv, hph_dest, responses', bestTag', bestVal', hquorum])
          (hp_dest.symm ▸ ⟨hi_pend, hc_pend, hk_pend, hpk_pend, hst_pend, htag_pend, hreq_lt,
            Nat.lt_of_not_le hquorum, hprev_pend⟩)
          (by grind) (by grind) hbestVal'
          fun _ _ _ _ _ _ hp1 hp2 a τ_a hpr hτ_a => ?_⟩
        cases hp_dest.symm.trans hp1
        cases hp2
        obtain ⟨Q, hQc, hQr, hQm, hQresp⟩ := hg.prec_phase1 dest pend rId kind responses
          bestTag bestVal hp_dest hph_dest a τ_a hpr hτ_a
        exact ⟨Q, hQc, hQr,
          fun q hq rt rv hm => hQm q hq rt rv (Multiset.mem_of_mem_erase (by simpa using hm)),
          hresp'_le hQm hQresp⟩
    · exact ⟨opTag, abdGood_deliver_noop hg (by simp [abdOnRecv, hph_dest, hmatch])⟩

/-- Helper preserving `ABDGood` when a client receives `.ack`. -/
private lemma abdGood_deliver_ack {v₀ : V} {t : ℕ}
    {s : State P (ABDState P V) (ABDMsg P V) V} {opTag : ℕ → Option (Tag P)}
    (hg : ABDGood v₀ t s opTag) {src dest : P} {rId : ℕ}
    (he : ⟨src, dest, .ack rId⟩ ∈ s.msgs) :
    ABDGood v₀ t ((abdProtocol P V v₀ t).doDeliver ⟨src, dest, .ack rId⟩ s) opTag := by
  cases hph_dest : (s.proc dest).state.phase with
  | idle | phase1 _ _ _ _ _ =>
    exact abdGood_deliver_noop hg (by simp [abdOnRecv, hph_dest])
  | phase2 reqId kind chosenTag chosenVal acks =>
    by_cases hmatch : rId = reqId
    · subst hmatch
      obtain ⟨pend, hp_dest⟩ := hg.pending_of_phase_ne_idle dest (by simp [hph_dest])
      obtain ⟨hi_pend, hc_pend, hk_pend, hpk_pend, hst_pend, htag_pend, hreq_lt, _,
        hacks_le, hprev_pend⟩ := by simpa only [hph_dest, hp_dest] using hg.proc_sync dest
      have he_wf := hg.msg_wf _ he
      let acks' := insert src acks
      have hacks'_le : ∀ q ∈ acks', chosenTag ≤ (s.proc q).state.repTag := fun q hq =>
        (Finset.mem_insert.mp hq).elim
          (fun h => h ▸ he_wf.2.2 kind chosenTag chosenVal acks hph_dest) (hacks_le q)
      have hchosen_valid : TagValidVal v₀ s.history opTag chosenTag chosenVal := by
        simpa only [hph_dest, PhaseValValid] using hg.val_valid.2.1 dest
      by_cases hquorum : Fintype.card P - t ≤ acks'.card
      · let outResp : OpResp V :=
          match kind with | .read => .readRet chosenVal | .write _ => .writeAck
        let stDone : OpStatus V :=
          match kind with | .read => .doneRead s.step chosenVal | .write _ => .doneWrite s.step
        have hmatch_comp : matchCompletion pend.kind (some outResp) s.step = some stDone := by
          rw [hpk_pend]
          cases kind <;> rfl
        have hout_step : (abdProtocol P V v₀ t).onRecv dest (s.proc dest).state src (.ack rId) =
            ⟨{ (s.proc dest).state with phase := .idle }, 0, some outResp⟩ := by
          cases kind <;> simp [abdProtocol, abdOnRecv, hph_dest, acks', hquorum, outResp]
        rw [(abdProtocol P V v₀ t).doDeliver_of_complete hout_step hp_dest hmatch_comp hi_pend]
        have hhd := HistDelta.complete hg dest pend hp_dest hi_pend hc_pend
          (hk_pend.trans hpk_pend.symm) hst_pend htag_pend outResp stDone hmatch_comp
          (by cases kind <;> rfl) (by cases kind <;> simp [stDone])
          (fun _ r hst => by
            cases kind <;> simp only [stDone, OpStatus.doneRead.injEq, reduceCtorEq] at hst
            exact hst.2 ▸ hchosen_valid)
          ⟨acks', hquorum, hacks'_le⟩
        exact abdGood_step hg hhd
          ⟨le_rfl, fun _ => Multiset.mem_of_mem_erase, (by simp), trivial, le_rfl, (by grind),
            (by grind), (by simp), tagValidVal_mono hhd.len_le hhd.tv_pres (hg.val_valid.1 dest),
            trivial, (by grind)⟩
      · exact abdGood_deliver_phase_update hg (.phase2 rId kind chosenTag chosenVal acks')
          (by simp [abdProtocol, abdOnRecv, hph_dest, acks', hquorum])
          (hp_dest.symm ▸ ⟨hi_pend, hc_pend, hk_pend, hpk_pend, hst_pend, htag_pend, hreq_lt,
            Nat.lt_of_not_le hquorum, fun q hq => (hacks'_le q hq).trans (update_proc_repTag_le
              s.proc (nextSt := { (s.proc dest).state with
                phase := .phase2 rId kind chosenTag chosenVal acks' })
              (newPend := some pend) le_rfl q), hprev_pend⟩)
          (by grind) (by grind) hchosen_valid (by grind)
    · exact abdGood_deliver_noop hg (by simp [abdOnRecv, hph_dest, hmatch])

/-- Every reachable state of `abdProtocol P V v₀ t` satisfies `ABDGood` for some tag map `opTag`
when `2 * t < Fintype.card P`. -/
theorem reachable_abdGood {v₀ : V} {t : ℕ} (h2t : 2 * t < Fintype.card P)
    {s : State P (ABDState P V) (ABDMsg P V) V} (hr : (abdProtocol P V v₀ t).Reachable s) :
    ∃ opTag, ABDGood v₀ t s opTag :=
  hr.elim fun _ hxl => LTS.mtrInv_of_trInv (lts := (abdProtocol P V v₀ t).lts)
    (p := fun st => ∃ opTag, ABDGood v₀ t st opTag) (fun _ a _ htr ⟨opTag, hg⟩ => by
      cases a with
      | stutter => exact ⟨opTag, htr ▸ hg⟩
      | invoke _ kind => exact ⟨opTag, htr.2 ▸ abdGood_invoke h2t hg kind htr.1⟩
      | deliver e =>
        obtain ⟨he, rfl⟩ := htr
        rcases e with ⟨_, _, _ | _ | _ | _⟩
        · exact ⟨opTag, abdGood_deliver_replica hg he (.inl ⟨_, rfl⟩)⟩
        · exact abdGood_deliver_queryResp h2t hg he
        · exact ⟨opTag, abdGood_deliver_replica hg he (.inr ⟨_, _, _, rfl⟩)⟩
        · exact ⟨opTag, abdGood_deliver_ack hg he⟩)
    _ _ _ hxl ⟨fun _ => none, abdGood_start⟩

end StepProofs

end Cslib.Distributed.ABD
