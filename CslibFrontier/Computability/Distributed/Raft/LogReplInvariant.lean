/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Raft.LogLemmas
public import CslibFrontier.Computability.Distributed.Raft.TermInvariant

/-!
# Internal Layer-2/3 Log, Replication, and Leader Completeness Invariant for Raft Safety

Internal inductive invariants `RaftLogInv` and `RaftReplInv`, direct commitment predicate
`TermCommitted`, and the strong-induction Leader Completeness theorem (`leaderCompleteness_of_inv`)
over the non-dropping shadow LTS; not re-exported by
`CslibFrontier.Computability.Distributed.Raft.Basic`.

## Main definitions

* `Cslib.Distributed.Raft.RaftLogInv`: Layer-2 invariant tracking `GoodLog`, term bounds, and
  `AppendEntries` request/reply consistency.
* `Cslib.Distributed.Raft.RaftReplInv`: Layer-3 invariant tracking prefix persistence on replicated
  servers and across voter snapshots up to overwriting by a higher-term leader.
* `Cslib.Distributed.Raft.TermCommitted`: shadow-history direct commitment of index `k` in term `t`.

## Main results

* `Cslib.Distributed.Raft.raftLogInv_init`, `Cslib.Distributed.Raft.raftLogInv_step`: inductive
  soundness of `RaftLogInv`.
* `Cslib.Distributed.Raft.raftReplInv_init`, `Cslib.Distributed.Raft.raftReplInv_step`: inductive
  soundness of `RaftReplInv`.
* `Cslib.Distributed.Raft.termCommitted_mono`: monotonicity of `TermCommitted` across `shadowStep`.
* `Cslib.Distributed.Raft.leaderCompleteness_of_inv`: strong induction proving that every
  majority-replicated current-term entry is present in the log of every leader of every strictly
  higher term.
-/

public section

namespace Cslib.Distributed.Raft

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]

/-- Layer 2 inductive invariant: `GoodLog` on all servers/leaders/candidates/voters, entry term
upper bounds, and `AppendEntries` request/reply consistency. -/
structure RaftLogInv (sh : RaftShadow P V) : Prop where
  /-- Every server log satisfies `GoodLog` with all entry terms `≤ currentTerm`. -/
  server_goodLog : ∀ p, GoodLog sh.leaderLog (sh.state.servers p).log ∧
    ∀ i e, logEntry? (sh.state.servers p).log i = some e →
      e.term ≤ (sh.state.servers p).currentTerm
  /-- Every leader log snapshot satisfies `GoodLog` with all entry terms `≤ t`. -/
  leader_goodLog : ∀ t L, sh.leaderLog t = some L → GoodLog sh.leaderLog L ∧
    ∀ i e, logEntry? L i = some e → e.term ≤ t
  /-- Every candidate log snapshot satisfies `GoodLog` with all entry terms `< t`. -/
  cand_goodLog : ∀ t c L, sh.candLog t c = some L → GoodLog sh.leaderLog L ∧
    ∀ i e, logEntry? L i = some e → e.term < t
  /-- Every voter log snapshot satisfies `GoodLog`. -/
  voter_goodLog : ∀ t v L, sh.voterLog t v = some L → GoodLog sh.leaderLog L
  /-- Every `AppendEntries` packet comes from an elected leader and carries a valid slice of its
  leader log. -/
  ae_msg_inv : ∀ t leader dst prevIdx prevTerm entries leaderCommit,
    RaftMsg.appendEntries t leader dst prevIdx prevTerm entries leaderCommit ∈ sh.state.msgs →
    sh.elected t = some leader ∧
      ∃ L, sh.leaderLog t = some L ∧ prevIdx + entries.length ≤ L.length ∧
        prevTerm = logTerm L prevIdx ∧ entries = (L.drop prevIdx).take entries.length
  /-- Every successful `AppendEntries` reply witnesses an elected leader, term bound at the
  follower, and bounded match index. -/
  ae_reply_inv : ∀ t f leader m,
    RaftMsg.appendEntriesReply t f leader true m ∈ sh.state.msgs →
    sh.elected t = some leader ∧ t ≤ (sh.state.servers f).currentTerm ∧
      ∃ L, sh.leaderLog t = some L ∧ m ≤ L.length

/-- Layer 3 inductive invariant: prefix persistence of current-term replicated entries on servers
and at vote time, up to overwriting by a higher-term leader. -/
structure RaftReplInv (sh : RaftShadow P V) : Prop where
  /-- Any server that holds or acknowledged a current-term leader entry at index `k` still has
  that prefix unless it observed a strictly higher-term leader lacking it. -/
  replicated_current : ∀ t p L k v,
    sh.elected t = some p → sh.leaderLog t = some L →
    1 ≤ k → k ≤ L.length → logTerm L k = t →
    (v = p ∨ ∃ m, k ≤ m ∧ RaftMsg.appendEntriesReply t v p true m ∈ sh.state.msgs) →
    HasPrefix (sh.state.servers v).log L k ∨
      ∃ tₘ Lₘ, t < tₘ ∧ tₘ ≤ (sh.state.servers v).currentTerm ∧
        sh.leaderLog tₘ = some Lₘ ∧ ¬ HasPrefix Lₘ L k
  /-- Any server that voted in term `t' > t` (while no leader of `t'` existed or in the winning
  quorum of `t'`) had the replicated prefix in its voter log snapshot unless some intermediate
  leader `t < tₘ < t'` lacked it. -/
  replicated_at_vote : ∀ t' v c Lv,
    sh.votedIn t' v = some c → (sh.elected t' = none ∨ v ∈ sh.leaderVotes t') →
    sh.voterLog t' v = some Lv →
    ∀ t p L k, t < t' → sh.elected t = some p → sh.leaderLog t = some L →
    1 ≤ k → k ≤ L.length → logTerm L k = t →
    (v = p ∨ ∃ m, k ≤ m ∧ RaftMsg.appendEntriesReply t v p true m ∈ sh.state.msgs) →
    HasPrefix Lv L k ∨
      ∃ tₘ Lₘ, t < tₘ ∧ tₘ < t' ∧ sh.leaderLog tₘ = some Lₘ ∧ ¬ HasPrefix Lₘ L k

/-- Direct commitment of 1-based index `k` in term `t` within shadow state `sh`. -/
@[expose] def TermCommitted (sh : RaftShadow P V) (t k : ℕ) : Prop :=
  ∃ p L, sh.elected t = some p ∧ sh.leaderLog t = some L ∧
    1 ≤ k ∧ k ≤ L.length ∧ logTerm L k = t ∧
    ∃ Q : Finset P, Fintype.card P < 2 * Q.card ∧
      ∀ q ∈ Q, q = p ∨ ∃ m, k ≤ m ∧
        RaftMsg.appendEntriesReply t q p true m ∈ sh.state.msgs

/-- `TermCommitted` is preserved across every enabled `shadowStep`. -/
theorem termCommitted_mono {sh : RaftShadow P V} (ht : RaftTermInv sh)
    {act : RaftAction P V} (hen : raftEnabled sh.state act) {t k : ℕ}
    (htc : TermCommitted sh t k) : TermCommitted (shadowStep sh act) t k := by
  obtain ⟨p, L, hel, hL, hk1, hkL, hkt, Q, hQ, hrep⟩ := htc
  obtain ⟨L', hL', ⟨r, rfl⟩⟩ := shadowStep_leaderLog_mono ht hen hL
  refine ⟨p, L ++ r, shadowStep_elected_mono ht hen hel, hL', hk1, by simp; omega, ?_,
    Q, hQ, fun q hq => (hrep q hq).imp id fun ⟨m, hm, hm'⟩ =>
      ⟨m, hm, shadowStep_msgs_sub sh act hm'⟩⟩
  rwa [logTerm_append_left hkL]

/-! ### Preservation of `RaftLogInv` -/

omit [Fintype P] [DecidableEq P] [DecidableEq V] in
/-- `RaftLogInv` holds in the initial shadow configuration. -/
theorem raftLogInv_init : RaftLogInv (shadowInit (P := P) (V := V)) where
  server_goodLog _ := ⟨⟨by simp [shadowInit, raftInitState, raftInitServer],
    by intro i j hi _ hj; simp [shadowInit, raftInitState, raftInitServer] at hj; omega,
    by simp [shadowInit, raftInitState, raftInitServer]⟩,
    by simp [shadowInit, raftInitState, raftInitServer]⟩
  leader_goodLog := by simp [shadowInit]
  cand_goodLog := by simp [shadowInit]
  voter_goodLog := by simp [shadowInit]
  ae_msg_inv := by simp [shadowInit, raftInitState]
  ae_reply_inv := by simp [shadowInit, raftInitState]

private lemma server_goodLog_step {sh : RaftShadow P V} (ht : RaftTermInv sh) (hl : RaftLogInv sh)
    {act : RaftAction P V} (hen : raftEnabled sh.state act) (q : P) :
    GoodLog (shadowStep sh act).leaderLog ((shadowStep sh act).state.servers q).log ∧
      ∀ i e, logEntry? ((shadowStep sh act).state.servers q).log i = some e →
        e.term ≤ ((shadowStep sh act).state.servers q).currentTerm := by
  have hext : ∀ t L, sh.leaderLog t = some L →
      ∃ L', (shadowStep sh act).leaderLog t = some L' ∧ L <+: L' :=
    fun _ _ hL => shadowStep_leaderLog_mono ht hen hL
  rcases shadowStep_log_eq_or sh act q with
    hlog | ⟨cmd, rfl, hlog⟩ | ⟨term, leader, pi, pt, es, lc, rfl, hle, hmat, hct, hlog⟩
  · rw [hlog]
    exact ⟨(hl.server_goodLog q).1.mono_leaderLog hext,
      fun i e he => le_trans ((hl.server_goodLog q).2 i e he) (shadowStep_currentTerm_le sh act q)⟩
  · rw [hlog]
    have hct : ((shadowStep sh (.clientRequest q cmd)).state.servers q).currentTerm =
        (sh.state.servers q).currentTerm := by
      rw [shadowStep_state]
      simp [raftStepCore, ServerState.clientRequestStep]
    rw [hct]
    exact goodLog_append_singleton ((hl.server_goodLog q).1.mono_leaderLog hext)
      (ht.leader_inv q hen).1 (hl.server_goodLog q).2 (by simp [shadowStep])
  · rw [hlog, hct]
    obtain ⟨_, L_ae, hL_ae, hlen_ae, hpt_ae, hent_ae⟩ :=
      hl.ae_msg_inv term leader q pi pt es lc hen.2
    obtain ⟨hdisj, _, hgood⟩ := (hl.server_goodLog q).1.mergeLog_dichotomy
      (hl.leader_goodLog term L_ae hL_ae).1 (hpt_ae ▸ hmat) hlen_ae hent_ae
    refine ⟨hgood, fun i e he => ?_⟩
    rcases hdisj with hm | hm
    · rw [hm] at he
      exact le_trans ((hl.server_goodLog q).2 i e he) hle
    · rw [hm] at he
      exact (hl.leader_goodLog term L_ae hL_ae).2 i e (by grind)

private lemma ae_msg_inv_step {sh : RaftShadow P V} (ht : RaftTermInv sh) (hl : RaftLogInv sh)
    {act : RaftAction P V} (hen : raftEnabled sh.state act)
    {t pi pt lc : ℕ} {l dst : P} {es : List (LogEntry V)}
    (hm : RaftMsg.appendEntries t l dst pi pt es lc ∈ (shadowStep sh act).state.msgs) :
    (shadowStep sh act).elected t = some l ∧
      ∃ L, (shadowStep sh act).leaderLog t = some L ∧ pi + es.length ≤ L.length ∧
        pt = logTerm L pi ∧ es = (L.drop pi).take es.length := by
  rcases shadowStep_mem_appendEntries hm with hold | ⟨count, rfl, rfl, hpi, rfl, rfl, _⟩
  · obtain ⟨h1, L, hL, hlen, hpt, hent⟩ := hl.ae_msg_inv t l dst pi pt es lc hold
    obtain ⟨L', hL', ⟨r, rfl⟩⟩ := shadowStep_leaderLog_mono ht hen hL
    refine ⟨shadowStep_elected_mono ht hen h1, L ++ r, hL', by grind, by grind, ?_⟩
    conv_lhs => rw [hent]
    rw [List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by simp; omega)]
  · obtain ⟨_, hel, hL, _⟩ := ht.leader_inv l hen.1
    refine ⟨hel, (sh.state.servers l).log, hL,
      by simp only [List.length_take, List.length_drop, hpi]; omega, rfl, ?_⟩
    rw [List.length_take, ← List.take_take, List.take_length]

private lemma ae_reply_inv_step {sh : RaftShadow P V} (ht : RaftTermInv sh) (hl : RaftLogInv sh)
    {act : RaftAction P V} (hen : raftEnabled sh.state act) {t m : ℕ} {f l : P}
    (hm : RaftMsg.appendEntriesReply t f l true m ∈ (shadowStep sh act).state.msgs) :
    (shadowStep sh act).elected t = some l ∧ t ≤ ((shadowStep sh act).state.servers f).currentTerm ∧
      ∃ L, (shadowStep sh act).leaderLog t = some L ∧ m ≤ L.length := by
  rcases shadowStep_mem_appendEntriesReply_true hm with hold | ⟨pi, pt, es, lc, rfl, hle, _, rfl⟩
  · obtain ⟨h1, h2, L, hL, hlen⟩ := hl.ae_reply_inv t f l m hold
    obtain ⟨L', hL', ⟨r, rfl⟩⟩ := shadowStep_leaderLog_mono ht hen hL
    exact ⟨shadowStep_elected_mono ht hen h1, le_trans h2 (shadowStep_currentTerm_le sh act f),
      L ++ r, hL', by grind⟩
  · obtain ⟨hel, L_ae, hL_ae, hlen_ae, _, _⟩ := hl.ae_msg_inv t l f pi pt es lc hen.2
    refine ⟨hel, ?_, L_ae, hL_ae, hlen_ae⟩
    rw [shadowStep_state]
    dsimp only [raftStepCore]
    simp only [↓reduceIte, recvAppendEntriesStep_def]
    split_ifs <;> exact (stepTermDown_term_ge _ _).2

private lemma cand_goodLog_step {sh : RaftShadow P V} (ht : RaftTermInv sh) (hl : RaftLogInv sh)
    {act : RaftAction P V} (hen : raftEnabled sh.state act) {t : ℕ} {c : P} {L : List (LogEntry V)}
    (hL : (shadowStep sh act).candLog t c = some L) :
    GoodLog (shadowStep sh act).leaderLog L ∧ ∀ i e, logEntry? L i = some e → e.term < t := by
  rcases shadowStep_candLog_eq sh act t c with hcl | ⟨rfl, rfl, hnew⟩
  · have hL' := hcl.symm.trans hL
    exact ⟨(hl.cand_goodLog t c L hL').1.mono_leaderLog
        (fun _ _ => shadowStep_leaderLog_mono ht hen),
      (hl.cand_goodLog t c L hL').2⟩
  · obtain rfl : (sh.state.servers c).log = L := Option.some.inj (hnew.symm.trans hL)
    exact ⟨(hl.server_goodLog c).1, fun i e he => by
      have := (hl.server_goodLog c).2 i e he
      omega⟩

private lemma voter_goodLog_step {sh : RaftShadow P V} (ht : RaftTermInv sh) (hl : RaftLogInv sh)
    {act : RaftAction P V} (hen : raftEnabled sh.state act) {t : ℕ} {v : P} {L : List (LogEntry V)}
    (hL : (shadowStep sh act).voterLog t v = some L) :
    GoodLog (shadowStep sh act).leaderLog L := by
  rcases shadowStep_vote_eq sh act t v with
    ⟨_, hvl⟩ | ⟨rfl, rfl, _, hnew⟩ | ⟨_, _, _, rfl, _, _, _, hnew⟩
  · exact (hl.voter_goodLog t v L (hvl.symm.trans hL)).mono_leaderLog
      (fun _ _ => shadowStep_leaderLog_mono ht hen)
  · obtain rfl : (sh.state.servers v).log = L := Option.some.inj (hnew.symm.trans hL)
    exact (hl.server_goodLog v).1
  · obtain rfl : (sh.state.servers v).log = L := Option.some.inj (hnew.symm.trans hL)
    exact (hl.server_goodLog v).1.mono_leaderLog (fun _ _ => shadowStep_leaderLog_mono ht hen)

/-- `RaftLogInv` is preserved across every enabled `shadowStep`. -/
theorem raftLogInv_step {sh : RaftShadow P V} (ht : RaftTermInv sh) (hl : RaftLogInv sh)
    {act : RaftAction P V} (hen : raftEnabled sh.state act) :
    RaftLogInv (shadowStep sh act) := by
  refine
    { server_goodLog := server_goodLog_step ht hl hen
      leader_goodLog := fun t L hL => ?_
      cand_goodLog := fun _ _ _ hL => cand_goodLog_step ht hl hen hL
      voter_goodLog := fun _ _ _ hL => voter_goodLog_step ht hl hen hL
      ae_msg_inv := fun _ _ _ _ _ _ _ hm => ae_msg_inv_step ht hl hen hm
      ae_reply_inv := fun _ _ _ _ hm => ae_reply_inv_step ht hl hen hm }
  rcases shadowStep_leaderLog_eq sh act t with
    hll | ⟨p, rfl, rfl, hnew⟩ | ⟨p, cmd, rfl, rfl, hnew⟩
  · have hL' := hll.symm.trans hL
    exact ⟨(hl.leader_goodLog t L hL').1.mono_leaderLog
      (fun _ _ => shadowStep_leaderLog_mono ht hen), (hl.leader_goodLog t L hL').2⟩
  · obtain rfl : (sh.state.servers p).log = L := Option.some.inj (hnew.symm.trans hL)
    exact ⟨(hl.server_goodLog p).1.mono_leaderLog
      (fun _ _ => shadowStep_leaderLog_mono ht hen), (hl.server_goodLog p).2⟩
  · obtain rfl : (sh.state.servers p).log ++ [⟨(sh.state.servers p).currentTerm, cmd⟩] = L :=
      Option.some.inj (hnew.symm.trans hL)
    exact goodLog_append_singleton
      ((hl.server_goodLog p).1.mono_leaderLog (fun _ _ => shadowStep_leaderLog_mono ht hen))
      (ht.leader_inv p hen).1 (hl.server_goodLog p).2 hnew

/-! ### Preservation of `RaftReplInv` and Leader Completeness -/

omit [Fintype P] [DecidableEq P] [DecidableEq V] in
/-- `RaftReplInv` holds in the initial shadow configuration. -/
theorem raftReplInv_init : RaftReplInv (shadowInit (P := P) (V := V)) where
  replicated_current := by simp [shadowInit]
  replicated_at_vote := by simp [shadowInit]

omit [DecidableEq V] in
private lemma hasPrefix_logTerm {L₁ L₂ : List (LogEntry V)} {k : ℕ} (h : HasPrefix L₁ L₂ k) :
    logTerm L₁ k = logTerm L₂ k := by
  have := congrArg (fun l => logTerm l k) h.2
  grind

private lemma missing_lift_clientRequest {sh : RaftShadow P V} (ht : RaftTermInv sh)
    {p : P} {cmd : V} (hen : (sh.state.servers p).role = .leader)
    {t k tm : ℕ} {L Lm : List (LogEntry V)}
    (hkt : logTerm L k = t) (htm : t < tm) (hLm : sh.leaderLog tm = some Lm)
    (hnot : ¬ HasPrefix Lm L k) :
    ∃ Lm', (shadowStep sh (.clientRequest p cmd)).leaderLog tm = some Lm' ∧
      ¬ HasPrefix Lm' L k := by
  set tp := (sh.state.servers p).currentTerm
  set L₀ := (sh.state.servers p).log
  by_cases hEq : tm = tp
  · subst hEq
    obtain rfl : Lm = L₀ := Option.some.inj (hLm.symm.trans (ht.leader_log hen))
    refine ⟨L₀ ++ [⟨tp, cmd⟩], by simp [shadowStep, tp, L₀], fun hnow => ?_⟩
    have hkl0 : k ≤ L₀.length := by
      have hle := hnow.1
      simp only [List.length_append, List.length_singleton] at hle
      rcases lt_or_eq_of_le hle with h | rfl
      · omega
      · have := congrArg (fun l => logTerm l (L₀.length + 1)) hnow.2
        simp only [logTerm_take_of_le (le_refl _),
          logTerm_eq_of_logEntry?_some (logEntry?_append_singleton_last L₀ _), hkt] at this
        omega
    exact hnot ⟨hkl0, by rw [← List.take_append_of_le_length hkl0]; exact hnow.2⟩
  · exact ⟨Lm, by simp [shadowStep, tp, hEq, hLm], hnot⟩

private lemma leaderLog_unchanged_of_ne_clientRequest {sh : RaftShadow P V} (ht : RaftTermInv sh)
    {act : RaftAction P V} (hen : raftEnabled sh.state act) {tm : ℕ} {Lm : List (LogEntry V)}
    (hLm : sh.leaderLog tm = some Lm) (hncr : ∀ p cmd, act ≠ .clientRequest p cmd) :
    (shadowStep sh act).leaderLog tm = some Lm := by
  rcases shadowStep_leaderLog_eq sh act tm with
    hll | ⟨q, rfl, rfl, _⟩ | ⟨p, cmd, rfl, _, _⟩
  · exact hll.trans hLm
  · obtain ⟨w, hw⟩ := ht.leaderLog_elected _ Lm hLm
    cases (becomeLeader_elected_none ht hen).symm.trans hw
  · exact absurd rfl (hncr p cmd)

private lemma shadowStep_missing_lift {sh : RaftShadow P V} (ht : RaftTermInv sh)
    {act : RaftAction P V} (hen : raftEnabled sh.state act)
    {t k tm : ℕ} {L Lm : List (LogEntry V)}
    (hkt : logTerm L k = t) (htm : t < tm) (hLm : sh.leaderLog tm = some Lm)
    (hnot : ¬ HasPrefix Lm L k) :
    ∃ Lm', (shadowStep sh act).leaderLog tm = some Lm' ∧ ¬ HasPrefix Lm' L k := by
  cases act with
  | clientRequest p cmd => exact missing_lift_clientRequest ht hen hkt htm hLm hnot
  | _ =>
    exact ⟨Lm, leaderLog_unchanged_of_ne_clientRequest ht hen hLm (by intro _ _ h; cases h), hnot⟩

omit [DecidableEq P] [DecidableEq V] in
private lemma becomeLeader_no_current_term_entry {sh : RaftShadow P V} (ht : RaftTermInv sh)
    (hl : RaftLogInv sh) {p : P} {k : ℕ}
    (hcand : (sh.state.servers p).role = .candidate)
    (hk1 : 1 ≤ k) (hkL : k ≤ (sh.state.servers p).log.length)
    (hkt : logTerm (sh.state.servers p).log k = (sh.state.servers p).currentTerm) : False := by
  obtain ⟨_, _, _, ⟨L₀, hL₀⟩, _⟩ := ht.cand_inv p hcand
  have hlogp := ht.candLog_eq hcand hL₀
  obtain ⟨e, he⟩ := logEntry?_isSome_of_bounds hk1 hkL
  have := (hl.cand_goodLog _ p L₀ hL₀).2 k e (hlogp ▸ he)
  have := logTerm_eq_of_logEntry?_some he
  omega

omit [DecidableEq P] [DecidableEq V] in
private lemma clientRequest_index_split {sh : RaftShadow P V} (ht : RaftTermInv sh)
    (hl : RaftLogInv sh) {p q v : P} {cmd : V} {k : ℕ}
    (hen : (sh.state.servers p).role = .leader)
    (hel : sh.elected (sh.state.servers p).currentTerm = some q)
    (hkL : k ≤ ((sh.state.servers p).log ++
      [LogEntry.mk (sh.state.servers p).currentTerm cmd]).length)
    (hkt : logTerm ((sh.state.servers p).log ++
      [LogEntry.mk (sh.state.servers p).currentTerm cmd]) k = (sh.state.servers p).currentTerm)
    (hro : v = q ∨ ∃ m, k ≤ m ∧
      RaftMsg.appendEntriesReply (sh.state.servers p).currentTerm v q true m ∈ sh.state.msgs) :
    q = p ∧ ((k ≤ (sh.state.servers p).log.length ∧
        logTerm (sh.state.servers p).log k = (sh.state.servers p).currentTerm) ∨
      (k = (sh.state.servers p).log.length + 1 ∧ v = p)) := by
  obtain rfl : q = p := Option.some.inj (hel.symm.trans (ht.leader_elected hen))
  simp only [List.length_append, List.length_singleton] at hkL
  rcases lt_or_eq_of_le hkL with hlt_k | rfl
  · exact ⟨rfl, Or.inl ⟨by omega, by rwa [logTerm_append_left (by omega)] at hkt⟩⟩
  · rcases hro with rfl | ⟨m, hm, hmem⟩
    · exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
    · obtain ⟨_, _, L₁, hL₁, hmL⟩ := hl.ae_reply_inv _ v q m hmem
      obtain rfl : L₁ = (sh.state.servers q).log :=
        Option.some.inj (hL₁.symm.trans (ht.leader_log hen))
      omega

omit [Fintype P] in
private lemma recvAppendEntries_accept_fields {sh : RaftShadow P V}
    {v q : P} {t pi pt lc : ℕ} {es : List (LogEntry V)}
    (hle : (sh.state.servers v).currentTerm ≤ t)
    (hmat : LogMatchAt (sh.state.servers v).log pi pt) :
    ((shadowStep sh (.recvAppendEntries v t q pi pt es lc)).state.servers v).currentTerm = t ∧
      ((shadowStep sh (.recvAppendEntries v t q pi pt es lc)).state.servers v).log =
        mergeLog (sh.state.servers v).log pi es := by
  have hnotlt : ¬ t < (stepTermDown (sh.state.servers v) t).currentTerm := by
    by_cases hlt : (sh.state.servers v).currentTerm < t
    · simp [stepTermDown, hlt]
    · simp [stepTermDown, hlt]; omega
  rw [shadowStep_state]
  dsimp only [raftStepCore]
  simp only [↓reduceIte, recvAppendEntriesStep_def, stepTermDown_log, hnotlt, hmat, ↓reduceIte]
  exact ⟨(stepTermDown_currentTerm_of_not_lt hnotlt).1, trivial⟩

omit [Fintype P] [DecidableEq P] [DecidableEq V] in
private lemma replicated_current_recvAE {sh : RaftShadow P V} (hl : RaftLogInv sh)
    (hr : RaftReplInv sh) {term pi pt lc t k : ℕ} {q : P}
    {es L : List (LogEntry V)} {p_v p_l : P}
    (hen : p_v ≠ p_l ∧ RaftMsg.appendEntries term p_l p_v pi pt es lc ∈ sh.state.msgs)
    (hel : sh.elected t = some q) (hL : sh.leaderLog t = some L)
    (hk1 : 1 ≤ k) (hkL : k ≤ L.length) (hkt : logTerm L k = t)
    (hle : (sh.state.servers p_v).currentTerm ≤ term)
    (hmat : LogMatchAt (sh.state.servers p_v).log pi pt)
    (hcases : (t = term ∧ q = p_l ∧ k ≤ pi + es.length) ∨
      (p_v = q ∨ ∃ m, k ≤ m ∧ RaftMsg.appendEntriesReply t p_v q true m ∈ sh.state.msgs)) :
    HasPrefix (mergeLog (sh.state.servers p_v).log pi es) L k ∨
      ∃ tₘ Lₘ, t < tₘ ∧ tₘ ≤ term ∧ sh.leaderLog tₘ = some Lₘ ∧ ¬ HasPrefix Lₘ L k := by
  obtain ⟨_, L_ae, hL_ae, hlen_ae, hpt_ae, hent_ae⟩ := hl.ae_msg_inv term p_l p_v pi pt es lc hen.2
  rcases hcases with ⟨rfl, rfl, hkm⟩ | hrep0
  · left
    obtain rfl : L = L_ae := Option.some.inj (hL.symm.trans hL_ae)
    obtain ⟨_, htk, _⟩ := (hl.server_goodLog p_v).1.mergeLog_dichotomy
      (hl.leader_goodLog t L hL_ae).1 (hpt_ae ▸ hmat) hlen_ae hent_ae
    exact hasPrefix_mono hkm ⟨by have := hmat.1; grind, htk⟩
  · rcases hr.replicated_current t q L k p_v hel hL hk1 hkL hkt hrep0
      with hp' | ⟨tm, Lm, h1, h2, h3, h4⟩
    · have ht_le : t ≤ term := by
        obtain ⟨e, he⟩ := logEntry?_isSome_of_bounds hk1 hp'.1
        have := hasPrefix_logTerm hp'
        have := (hl.server_goodLog p_v).2 k e he
        grind
      rcases eq_or_lt_of_le ht_le with rfl | hlt_term
      · left
        obtain rfl : L = L_ae := Option.some.inj (hL.symm.trans hL_ae)
        have hmp := mergeLog_preserves_common_prefix hmat.1 hent_ae hp'.1 hp'.2
        exact ⟨hmp.1, hmp.2.trans hp'.2⟩
      · by_cases hae : HasPrefix L_ae L k
        · left
          have hmp := mergeLog_preserves_common_prefix hmat.1 hent_ae hp'.1
            (hp'.2.trans hae.2.symm)
          exact ⟨hmp.1, hmp.2.trans hp'.2⟩
        · exact Or.inr ⟨term, L_ae, hlt_term, le_refl _, hL_ae, hae⟩
    · exact Or.inr ⟨tm, Lm, h1, le_trans h2 hle, h3, h4⟩

private lemma replDisj_transport {sh : RaftShadow P V} (ht : RaftTermInv sh)
    {act : RaftAction P V} (hen : raftEnabled sh.state act)
    {t k : ℕ} {L₁ L₁' L L' : List (LogEntry V)} {P_tm Q_tm : ℕ → Prop}
    (hkL : k ≤ L.length) (hkt : logTerm L k = t)
    (hpref₁ : L₁ <+: L₁') (hprefL : L <+: L')
    (hPQ : ∀ tm, P_tm tm → Q_tm tm)
    (h : HasPrefix L₁ L k ∨
      ∃ tₘ Lₘ, t < tₘ ∧ P_tm tₘ ∧ sh.leaderLog tₘ = some Lₘ ∧ ¬ HasPrefix Lₘ L k) :
    HasPrefix L₁' L' k ∨
      ∃ tₘ Lₘ, t < tₘ ∧ Q_tm tₘ ∧ (shadowStep sh act).leaderLog tₘ = some Lₘ ∧
        ¬ HasPrefix Lₘ L' k := by
  obtain ⟨r, rfl⟩ := hprefL
  have htk : (L ++ r).take k = L.take k := List.take_append_of_le_length hkL
  rcases h with hp' | ⟨tm, Lm, h1, h2, h3, h4⟩
  · have hp'' := hasPrefix_of_prefix hpref₁ hp'
    exact Or.inl ⟨hp''.1, hp''.2.trans htk.symm⟩
  · obtain ⟨Lm', hLm', hnot'⟩ := shadowStep_missing_lift ht hen hkt h1 h3 h4
    exact Or.inr ⟨tm, Lm', h1, hPQ tm h2, hLm', fun hx => hnot' ⟨hx.1, hx.2.trans htk⟩⟩

private lemma shadowStep_elected_leaderLog_old {sh : RaftShadow P V} (ht : RaftTermInv sh)
    (hl : RaftLogInv sh) {act : RaftAction P V} (hen : raftEnabled sh.state act)
    {t k : ℕ} {q : P} {L : List (LogEntry V)}
    (hel : (shadowStep sh act).elected t = some q)
    (hL : (shadowStep sh act).leaderLog t = some L)
    (hk1 : 1 ≤ k) (hkL : k ≤ L.length) (hkt : logTerm L k = t) :
    (sh.elected t = some q ∧ sh.leaderLog t = some L) ∨
      ∃ p cmd, act = .clientRequest p cmd ∧ t = (sh.state.servers p).currentTerm ∧
        L = (sh.state.servers p).log ++ [⟨t, cmd⟩] ∧ sh.elected t = some q := by
  have hel_old : ∀ hne : ∀ p, act = .becomeLeader p → t ≠ (sh.state.servers p).currentTerm,
      sh.elected t = some q := fun hne => by
    rcases shadowStep_election_eq sh act t with ⟨he, _⟩ | ⟨p, rfl, ht_eq, _, _⟩
    · exact he.symm.trans hel
    · exact absurd ht_eq (hne p rfl)
  rcases shadowStep_leaderLog_eq sh act t with
    hll | ⟨p, rfl, rfl, hnew⟩ | ⟨p, cmd, rfl, rfl, hnew⟩
  · have hL0 := hll.symm.trans hL
    refine Or.inl ⟨hel_old fun p hact ht_eq => ?_, hL0⟩
    subst hact
    obtain ⟨w, hw⟩ := ht.leaderLog_elected t L hL0
    cases (becomeLeader_elected_none ht hen).symm.trans (ht_eq ▸ hw)
  · obtain rfl : (sh.state.servers p).log = L := Option.some.inj (hnew.symm.trans hL)
    exact False.elim (becomeLeader_no_current_term_entry ht hl hen.1 hk1 hkL hkt)
  · exact Or.inr ⟨p, cmd, rfl, rfl, Option.some.inj (hL.symm.trans hnew),
      hel_old fun _ h => by cases h⟩

omit [Fintype P] in
private lemma shadowStep_rep_cases {sh : RaftShadow P V} {act : RaftAction P V}
    {t k : ℕ} {q v : P}
    (hrep : v = q ∨ ∃ m, k ≤ m ∧
      RaftMsg.appendEntriesReply t v q true m ∈ (shadowStep sh act).state.msgs) :
    (∃ pi pt es lc, act = .recvAppendEntries v t q pi pt es lc ∧
        (sh.state.servers v).currentTerm ≤ t ∧ LogMatchAt (sh.state.servers v).log pi pt ∧
        k ≤ pi + es.length) ∨
      (v = q ∨ ∃ m, k ≤ m ∧ RaftMsg.appendEntriesReply t v q true m ∈ sh.state.msgs) := by
  rcases hrep with rfl | ⟨m, hm, hmem⟩
  · exact Or.inr (Or.inl rfl)
  · rcases shadowStep_mem_appendEntriesReply_true hmem with
      hold | ⟨pi, pt, es, lc, rfl, hle, hmat, rfl⟩
    · exact Or.inr (Or.inr ⟨m, hm, hold⟩)
    · exact Or.inl ⟨pi, pt, es, lc, rfl, hle, hmat, hm⟩

private lemma recvRV_new_vote_repl {sh : RaftShadow P V} (ht : RaftTermInv sh)
    (hr : RaftReplInv sh) {tv t k : ℕ} {v cand q : P} {L : List (LogEntry V)} {idx lt : ℕ}
    (hgr : rvGrantPred (sh.state.servers v) tv cand idx lt) (hnone : sh.votedIn tv v = none)
    (hsel' : sh.elected tv = none ∨ v ∈ sh.leaderVotes tv)
    (hel' : sh.elected t = some q) (hL' : sh.leaderLog t = some L)
    (hk1 : 1 ≤ k) (hkL : k ≤ L.length) (hkt : logTerm L k = t)
    (hro : v = q ∨ ∃ m, k ≤ m ∧ RaftMsg.appendEntriesReply t v q true m ∈ sh.state.msgs) :
    HasPrefix (sh.state.servers v).log L k ∨
      ∃ tₘ Lₘ, t < tₘ ∧ tₘ < tv ∧
        (shadowStep sh (.recvRequestVote v tv cand idx lt)).leaderLog tₘ = some Lₘ ∧
        ¬ HasPrefix Lₘ L k := by
  rcases hr.replicated_current t q L k v hel' hL' hk1 hkL hkt hro
    with hp' | ⟨tm, Lm, h1', h2', h3', h4'⟩
  · exact Or.inl hp'
  · have := hgr.1
    have := (stepTermDown_term_ge (sh.state.servers v) tv).1
    have hne : tm ≠ tv := fun heq => by
      subst heq
      obtain ⟨w, hw⟩ := ht.leaderLog_elected tm Lm h3'
      rcases hsel' with hn | hmem
      · cases hn.symm.trans hw
      · obtain ⟨_, _, _, _, hvotes⟩ := ht.elected_inv tm w hw
        cases hnone.symm.trans (hvotes v hmem)
    rcases shadowStep_leaderLog_eq sh (.recvRequestVote v tv cand idx lt) tm with
      hll | ⟨_, h, _⟩ | ⟨_, _, h, _⟩
    · exact Or.inr ⟨tm, Lm, h1', by omega, hll.trans h3', h4'⟩
    · cases h
    · cases h

private lemma replicated_current_step {sh : RaftShadow P V} (ht : RaftTermInv sh)
    (hl : RaftLogInv sh) (hr : RaftReplInv sh) {act : RaftAction P V}
    (hen : raftEnabled sh.state act) {t k : ℕ} {q v : P} {L : List (LogEntry V)}
    (hel : (shadowStep sh act).elected t = some q)
    (hL : (shadowStep sh act).leaderLog t = some L)
    (hk1 : 1 ≤ k) (hkL : k ≤ L.length) (hkt : logTerm L k = t)
    (hrep : v = q ∨ ∃ m, k ≤ m ∧
      RaftMsg.appendEntriesReply t v q true m ∈ (shadowStep sh act).state.msgs) :
    HasPrefix ((shadowStep sh act).state.servers v).log L k ∨
      ∃ tₘ Lₘ, t < tₘ ∧ tₘ ≤ ((shadowStep sh act).state.servers v).currentTerm ∧
        (shadowStep sh act).leaderLog tₘ = some Lₘ ∧ ¬ HasPrefix Lₘ L k := by
  have hrep_cases := shadowStep_rep_cases hrep
  rcases shadowStep_elected_leaderLog_old ht hl hen hel hL hk1 hkL hkt with
    ⟨hel0, hL0⟩ | ⟨p, cmd, rfl, rfl, rfl, hel0⟩
  · rcases shadowStep_log_eq_or sh act v with
      hlog | ⟨cmd, rfl, hlog⟩ | ⟨term, leader, pi, pt, es, lc, rfl, hle, hmat, hct, hlog⟩
    · rcases hrep_cases with ⟨pi, pt, es, lc, rfl, hle, hmat, hkm⟩ | hro
      · obtain ⟨hstep_ct, hstep_log⟩ := recvAppendEntries_accept_fields hle hmat
        rw [hstep_log, hstep_ct]
        exact replicated_current_recvAE hl hr hen hel0 hL0 hk1 hkL hkt hle hmat
          (Or.inl ⟨rfl, rfl, hkm⟩)
      · exact replDisj_transport ht hen hkL hkt (hlog ▸ List.prefix_rfl) List.prefix_rfl
          (fun _ h => le_trans h (shadowStep_currentTerm_le sh act v))
          (hr.replicated_current t q L k v hel0 hL0 hk1 hkL hkt hro)
    · have hro := hrep_cases.resolve_left fun ⟨_, _, _, _, h, _⟩ => by cases h
      exact replDisj_transport ht hen hkL hkt (hlog ▸ List.prefix_append _ _) List.prefix_rfl
        (fun _ h => le_trans h (shadowStep_currentTerm_le sh _ v))
        (hr.replicated_current t q L k v hel0 hL0 hk1 hkL hkt hro)
    · rw [hlog, hct]
      refine replicated_current_recvAE hl hr hen hel0 hL0 hk1 hkL hkt hle hmat ?_
      rcases hrep_cases with ⟨_, _, _, _, hact, _, _, hkm⟩ | hro
      · cases hact
        exact Or.inl ⟨rfl, rfl, hkm⟩
      · exact Or.inr hro
  · have hro := hrep_cases.resolve_left fun ⟨_, _, _, _, h, _⟩ => by cases h
    by_cases hvp : v = p
    · subst hvp
      have hlog : ((shadowStep sh (.clientRequest v cmd)).state.servers v).log =
          (sh.state.servers v).log ++ [⟨(sh.state.servers v).currentTerm, cmd⟩] := by
        rw [shadowStep_state]
        simp [raftStepCore, ServerState.clientRequestStep]
      exact Or.inl ⟨hlog ▸ hkL, by rw [hlog]⟩
    · have hlog : ((shadowStep sh (.clientRequest p cmd)).state.servers v).log =
          (sh.state.servers v).log := by
        rw [shadowStep_state]
        simp [raftStepCore, hvp]
      obtain ⟨rfl, ⟨hkl0, hkt0⟩ | ⟨rfl, rfl⟩⟩ :=
        clientRequest_index_split ht hl hen hel0 hkL hkt hro
      · exact replDisj_transport ht hen hkl0 hkt0 (hlog ▸ List.prefix_rfl) (List.prefix_append _ _)
          (fun _ h => le_trans h (shadowStep_currentTerm_le sh _ v))
          (hr.replicated_current _ q _ k v hel0 (ht.leader_log hen) hk1 hkl0 hkt0 hro)
      · exact absurd rfl hvp

private lemma shadowStep_rep_old_of_votedIn {sh : RaftShadow P V} (ht : RaftTermInv sh)
    {act : RaftAction P V} {tv t k : ℕ} {v c q : P}
    (hvot : (shadowStep sh act).votedIn tv v = some c) (hlt : t < tv)
    (hrep : v = q ∨ ∃ m, k ≤ m ∧
      RaftMsg.appendEntriesReply t v q true m ∈ (shadowStep sh act).state.msgs) :
    v = q ∨ ∃ m, k ≤ m ∧ RaftMsg.appendEntriesReply t v q true m ∈ sh.state.msgs := by
  rcases hrep with rfl | ⟨m, hm, hmem⟩
  · exact Or.inl rfl
  · rcases shadowStep_mem_appendEntriesReply_true hmem with hold | ⟨_, _, _, _, rfl, hle, _, _⟩
    · exact Or.inr ⟨m, hm, hold⟩
    · have := ht.votedIn_term_le hvot
      omega

private lemma shadowStep_elected_or_votes_old {sh : RaftShadow P V} (ht : RaftTermInv sh)
    {act : RaftAction P V} (hen : raftEnabled sh.state act) {tv : ℕ} {v : P}
    (hsel : (shadowStep sh act).elected tv = none ∨ v ∈ (shadowStep sh act).leaderVotes tv) :
    sh.elected tv = none ∨ v ∈ sh.leaderVotes tv := by
  rcases shadowStep_election_eq sh act tv with ⟨he, hv⟩ | ⟨p, rfl, rfl, _, _⟩
  · exact he ▸ hv ▸ hsel
  · exact Or.inl (becomeLeader_elected_none ht hen)

private lemma replicated_at_vote_step {sh : RaftShadow P V} (ht : RaftTermInv sh)
    (hl : RaftLogInv sh) (hr : RaftReplInv sh) {act : RaftAction P V}
    (hen : raftEnabled sh.state act) {tv t k : ℕ} {v c q : P} {Lv L : List (LogEntry V)}
    (hvot : (shadowStep sh act).votedIn tv v = some c)
    (hsel : (shadowStep sh act).elected tv = none ∨ v ∈ (shadowStep sh act).leaderVotes tv)
    (hLv : (shadowStep sh act).voterLog tv v = some Lv)
    (hlt : t < tv) (hel : (shadowStep sh act).elected t = some q)
    (hL : (shadowStep sh act).leaderLog t = some L)
    (hk1 : 1 ≤ k) (hkL : k ≤ L.length) (hkt : logTerm L k = t)
    (hrep : v = q ∨ ∃ m, k ≤ m ∧
      RaftMsg.appendEntriesReply t v q true m ∈ (shadowStep sh act).state.msgs) :
    HasPrefix Lv L k ∨
      ∃ tₘ Lₘ, t < tₘ ∧ tₘ < tv ∧
        (shadowStep sh act).leaderLog tₘ = some Lₘ ∧ ¬ HasPrefix Lₘ L k := by
  have hro := shadowStep_rep_old_of_votedIn ht hvot hlt hrep
  have hsel' := shadowStep_elected_or_votes_old ht hen hsel
  rcases shadowStep_elected_leaderLog_old ht hl hen hel hL hk1 hkL hkt with
    ⟨hel0, hL0⟩ | ⟨p, cmd, rfl, rfl, rfl, hel0⟩
  · rcases shadowStep_vote_eq sh act tv v with
      ⟨hv, hvl⟩ | ⟨rfl, rfl, _, hnew⟩ | ⟨cand, idx, lt, rfl, hgr, hnone, _, hnew⟩
    · exact replDisj_transport ht hen hkL hkt List.prefix_rfl List.prefix_rfl (fun _ h => h)
        (hr.replicated_at_vote tv v c Lv (hv.symm.trans hvot) hsel' (hvl.symm.trans hLv) t q L k
          hlt hel0 hL0 hk1 hkL hkt hro)
    · obtain rfl : (sh.state.servers v).log = Lv := Option.some.inj (hnew.symm.trans hLv)
      exact replDisj_transport ht hen hkL hkt List.prefix_rfl List.prefix_rfl (fun _ h => by omega)
        (hr.replicated_current t q L k v hel0 hL0 hk1 hkL hkt hro)
    · obtain rfl : (sh.state.servers v).log = Lv := Option.some.inj (hnew.symm.trans hLv)
      exact recvRV_new_vote_repl ht hr hgr hnone hsel' hel0 hL0 hk1 hkL hkt hro
  · obtain ⟨rfl, ⟨hkl0, hkt0⟩ | ⟨rfl, rfl⟩⟩ :=
      clientRequest_index_split ht hl hen hel0 hkL hkt hro
    · exact replDisj_transport ht hen hkl0 hkt0 List.prefix_rfl (List.prefix_append _ _)
        (fun _ h => h)
        (hr.replicated_at_vote tv v c Lv hvot hsel' hLv _ q _ k hlt hel0 (ht.leader_log hen)
          hk1 hkl0 hkt0 hro)
    · have := ht.votedIn_term_le hvot
      omega

/-- `RaftReplInv` is preserved across every enabled `shadowStep`. -/
theorem raftReplInv_step {sh : RaftShadow P V} (ht : RaftTermInv sh) (hl : RaftLogInv sh)
    (hr : RaftReplInv sh) {act : RaftAction P V} (hen : raftEnabled sh.state act) :
    RaftReplInv (shadowStep sh act) where
  replicated_current _ _ _ _ _ hel hL hk1 hkL hkt hrep :=
    replicated_current_step ht hl hr hen hel hL hk1 hkL hkt hrep
  replicated_at_vote _ _ _ _ hvot hsel hLv _ _ _ _ hlt hel hL hk1 hkL hkt hrep :=
    replicated_at_vote_step ht hl hr hen hvot hsel hLv hlt hel hL hk1 hkL hkt hrep

omit [DecidableEq P] [DecidableEq V] in
/-- Strong-induction Leader Completeness over Layers 1–3: every current-term entry replicated on a
strict majority quorum in term `t` is present (with matching prefix) in the log of every leader for
every strictly higher term `t' > t`. -/
theorem leaderCompleteness_of_inv {sh : RaftShadow P V}
    (ht : RaftTermInv sh) (hl : RaftLogInv sh) (hr : RaftReplInv sh)
    {t k : ℕ} {p : P} {L : List (LogEntry V)}
    (helec : sh.elected t = some p) (hL : sh.leaderLog t = some L)
    (hk1 : 1 ≤ k) (hkL : k ≤ L.length) (hkt : logTerm L k = t)
    {Q₁ : Finset P} (hQ₁ : Fintype.card P < 2 * Q₁.card)
    (hrep : ∀ q ∈ Q₁, q = p ∨ ∃ m, k ≤ m ∧
      RaftMsg.appendEntriesReply t q p true m ∈ sh.state.msgs) :
    ∀ t' L', t < t' → sh.leaderLog t' = some L' → HasPrefix L' L k := by
  classical
  intro t'
  induction t' using Nat.strong_induction_on with
  | ind t' ih =>
    intro L' hlt hL'
    obtain ⟨q, hq_el⟩ := ht.leaderLog_elected t' L' hL'
    obtain ⟨_, _, ⟨L₀, L₁, hcand, hL₁, hpref₀⟩, hQ₂, hvotes⟩ := ht.elected_inv t' q hq_el
    obtain rfl : L₁ = L' := Option.some.inj (hL₁.symm.trans hL')
    suffices hL₀ : HasPrefix L₀ L k from hasPrefix_of_prefix hpref₀ hL₀
    obtain ⟨v, hv⟩ := majority_inter_nonempty hQ₁ hQ₂
    obtain ⟨hvQ₁, hvQ₂⟩ := Finset.mem_inter.mp hv
    have hvot := hvotes v hvQ₂
    obtain ⟨Lc, Lv, hLc, hLv, hutd⟩ := ht.voterLog_inv t' v q hvot
    have hLc_eq : Lc = L₀ := Option.some.inj (hLc.symm.trans hcand)
    subst Lc
    have hv_pref : HasPrefix Lv L k := by
      rcases hr.replicated_at_vote t' v q Lv hvot (Or.inr hvQ₂) hLv t p L k hlt helec hL hk1 hkL
          hkt (hrep v hvQ₁) with h | ⟨tm, Lm, h1, h2, h3, h4⟩
      · exact h
      · exact absurd (ih tm h2 Lm h1 h3) h4
    have hLv_last : t ≤ lastLogTerm Lv := by
      have hgt := (hl.voter_goodLog t' v Lv hLv).mono k Lv.length hk1 hv_pref.1 (le_refl _)
      simpa [lastLogTerm, (hasPrefix_logTerm hv_pref).trans hkt] using hgt
    obtain ⟨hL₀_good, hcand_lt⟩ := hl.cand_goodLog t' q L₀ hcand
    have hcase : t < lastLogTerm L₀ ∨ (lastLogTerm L₀ = t ∧ k ≤ L₀.length) := by
      rcases hutd with h | ⟨heq, hle⟩
      · exact Or.inl (lt_of_le_of_lt hLv_last h)
      · rcases lt_or_eq_of_le hLv_last with h | h
        · exact Or.inl (heq.symm ▸ h)
        · exact Or.inr ⟨heq.trans h.symm, le_trans hv_pref.1 hle⟩
    rcases hcase with hgt | ⟨heq_t, hk_le_L₀⟩
    · have hL₀_pos : 1 ≤ L₀.length := by cases L₀ <;> simp_all
      obtain ⟨e₀, he₀⟩ := logEntry?_isSome_of_bounds hL₀_pos (le_refl _)
      have he₀_t : e₀.term = lastLogTerm L₀ := (logTerm_eq_of_logEntry?_some he₀).symm
      obtain ⟨Lt, hLt, _, htk_t⟩ := hL₀_good.term_prefix L₀.length e₀ he₀
      have hLt_pref := ih e₀.term (hcand_lt _ _ he₀) Lt (by omega) hLt
      have hk_le : k ≤ L₀.length := by
        by_contra hlt_k
        have hmono := (hl.leader_goodLog e₀.term Lt hLt).1.mono L₀.length k hL₀_pos (by omega)
          hLt_pref.1
        have h1 : logTerm Lt L₀.length = e₀.term := by
          rw [← logTerm_take_of_le (le_refl _), ← htk_t, List.take_length,
            logTerm_eq_of_logEntry?_some he₀]
        have h2 : logTerm Lt k = t := (hasPrefix_logTerm hLt_pref).trans hkt
        omega
      exact ⟨hk_le, by
        simpa [List.take_take, Nat.min_eq_left hk_le, hLt_pref.2] using
          congrArg (List.take k) htk_t⟩
    · obtain ⟨e₀, he₀⟩ := logEntry?_isSome_of_bounds (le_trans hk1 hk_le_L₀) (le_refl _)
      have he₀_t : e₀.term = t := (logTerm_eq_of_logEntry?_some he₀).symm.trans heq_t
      obtain ⟨L₁', hL₁', _, htk₁⟩ := hL₀_good.term_prefix L₀.length e₀ he₀
      rw [he₀_t] at hL₁'
      obtain rfl : L₁' = L := Option.some.inj (hL₁'.symm.trans hL)
      exact ⟨hk_le_L₀, by
        simpa [List.take_take, Nat.min_eq_left hk_le_L₀] using congrArg (List.take k) htk₁⟩

end Cslib.Distributed.Raft
