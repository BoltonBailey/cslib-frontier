/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Raft.LogReplInvariant

/-!
# Internal Layer-4 Commit Invariant and Combined Safety Invariant for Raft

Internal Layer-4 commit invariant (`RaftCommitInv`), combined four-layer inductive invariant
(`RaftInvariant`), and two-state shadow simulation theorem (`two_state_shadows`) used by
`CslibFrontier.Computability.Distributed.Raft.Safety`; not re-exported by
`CslibFrontier.Computability.Distributed.Raft.Basic`.

## Main definitions

* `Cslib.Distributed.Raft.RaftCommitInv`: Layer-4 invariant tracking leader `matchIndex`
  justification, `commitIndex ≤ log.length`, local commit provenance, and `AppendEntries`
  `leaderCommit` provenance.
* `Cslib.Distributed.Raft.RaftInvariant`: bundled four-layer inductive safety invariant.

## Main results

* `Cslib.Distributed.Raft.raftInvariant_init`,
  `Cslib.Distributed.Raft.raftInvariant_of_mTr`: inductive soundness of `RaftInvariant`.
* `Cslib.Distributed.Raft.shadow_mTr_mono`,
  `Cslib.Distributed.Raft.shadow_mTr_leaderLog_suffix`,
  `Cslib.Distributed.Raft.two_state_shadows`: multi-step shadow monotonicity, leader-log suffix term
  invariance, and two-state reachable shadow lifting for the Raft safety theorems.
-/

public section

namespace Cslib.Distributed.Raft

open Cslib

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]

/-- Layer 4 inductive invariant: leader `matchIndex` soundness, `commitIndex ≤ log.length`, local
`commitIndex` provenance, and `AppendEntries.leaderCommit` provenance. -/
structure RaftCommitInv (sh : RaftShadow P V) : Prop where
  /-- Every positive `matchIndex` at a leader is either its own log length or witnessed by a
  successful current-term `AppendEntries` reply. -/
  matchIndex_inv : ∀ p q, (sh.state.servers p).role = .leader →
    1 ≤ (sh.state.servers p).matchIndex q →
    (q = p ∧ (sh.state.servers p).matchIndex p ≤ (sh.state.servers p).log.length) ∨
      ∃ m, (sh.state.servers p).matchIndex q ≤ m ∧
        RaftMsg.appendEntriesReply (sh.state.servers p).currentTerm q p true m ∈ sh.state.msgs
  /-- Every server's `commitIndex` never exceeds its log length. -/
  commit_le_len : ∀ p, (sh.state.servers p).commitIndex ≤ (sh.state.servers p).log.length
  /-- Every committed prefix `1 ≤ i ≤ commitIndex` on server `p` agrees with some committed leader
  log from a term `t_c ≤ p.currentTerm`. -/
  commit_source : ∀ p i, 1 ≤ i → i ≤ (sh.state.servers p).commitIndex →
    ∃ t_c k L_c, t_c ≤ (sh.state.servers p).currentTerm ∧ TermCommitted sh t_c k ∧
      i ≤ k ∧ sh.leaderLog t_c = some L_c ∧ (sh.state.servers p).log.take i = L_c.take i
  /-- Every `leaderCommit` advertised in an `AppendEntries` packet of term `t` agrees with some
  committed leader log from a term `t_c ≤ t`. -/
  ae_commit_source : ∀ t leader dst prevIdx prevTerm entries leaderCommit L,
    RaftMsg.appendEntries t leader dst prevIdx prevTerm entries leaderCommit ∈ sh.state.msgs →
    sh.leaderLog t = some L →
    ∀ i, 1 ≤ i → i ≤ leaderCommit →
    ∃ t_c k L_c, t_c ≤ t ∧ TermCommitted sh t_c k ∧ i ≤ k ∧
      sh.leaderLog t_c = some L_c ∧ L.take i = L_c.take i

/-- Combined four-layer inductive safety invariant over `RaftShadow`. -/
structure RaftInvariant (sh : RaftShadow P V) : Prop where
  /-- Layer 1: term, voting, candidate, and election uniqueness invariant. -/
  term : RaftTermInv sh
  /-- Layer 2: `GoodLog` and `AppendEntries` consistency invariant. -/
  log : RaftLogInv sh
  /-- Layer 3: replicated prefix persistence invariant. -/
  repl : RaftReplInv sh
  /-- Layer 4: `matchIndex` and `commitIndex` provenance invariant. -/
  commit : RaftCommitInv sh

omit [DecidableEq P] [DecidableEq V] in
private lemma raftCommitInv_init : RaftCommitInv (shadowInit (P := P) (V := V)) where
  matchIndex_inv := by simp [shadowInit, raftInitState, raftInitServer]
  commit_le_len := by simp [shadowInit, raftInitState, raftInitServer]
  commit_source := fun _ i hi1 hici => by
    simp [shadowInit, raftInitState, raftInitServer] at hici
    omega
  ae_commit_source := by simp [shadowInit, raftInitState]

private lemma matchIndex_inv_step {sh : RaftShadow P V} (hcm : RaftCommitInv sh)
    {act : RaftAction P V} (hen : raftEnabled sh.state act) {q r : P}
    (h1 : ((shadowStep sh act).state.servers q).role = .leader)
    (h2 : 1 ≤ ((shadowStep sh act).state.servers q).matchIndex r) :
    (r = q ∧ ((shadowStep sh act).state.servers q).matchIndex q ≤
        ((shadowStep sh act).state.servers q).log.length) ∨
      ∃ m, ((shadowStep sh act).state.servers q).matchIndex r ≤ m ∧
        RaftMsg.appendEntriesReply ((shadowStep sh act).state.servers q).currentTerm r q true m ∈
          (shadowStep sh act).state.msgs := by
  have hsub := shadowStep_msgs_sub sh act
  rcases shadowStep_role_leader_cases h1 with
    rfl | ⟨cmd, rfl, hrl0⟩ | ⟨term, f, succ, m, rfl, hrl0⟩ | ⟨hrl0, hct, hlog, hmi, _⟩
  · rw [shadowStep_state] at h2 ⊢
    dsimp only [raftStepCore, ServerState.becomeLeaderStep] at h2 ⊢
    simp only [↓reduceIte] at h2 ⊢
    split_ifs at h2 ⊢ with hrq
    · exact Or.inl ⟨hrq, le_refl _⟩
    · omega
  · rw [shadowStep_state] at h2 ⊢
    dsimp only [raftStepCore, ServerState.clientRequestStep] at h2 ⊢
    simp only [↓reduceIte] at h2 ⊢
    by_cases hrq : r = q
    · subst hrq
      exact Or.inl ⟨rfl, by simp⟩
    · simp only [hrq, ↓reduceIte] at h2 ⊢
      rcases hcm.matchIndex_inv q r hrl0 h2 with ⟨h', _⟩ | h'
      · exact absurd h' hrq
      · exact Or.inr h'
  · rw [shadowStep_state] at h1 h2 ⊢
    dsimp only [raftStepCore, ServerState.recvAppendEntriesReplyStep] at h1 h2 ⊢
    simp only [↓reduceIte] at h1 h2 ⊢
    split_ifs at h1 h2 ⊢ with hlt hcond hsucc
    · by_cases hr : r = f
      · subst hr
        rcases le_total ((sh.state.servers q).matchIndex r) m with hmax | hmax
        · simp only [↓reduceIte] at h2 ⊢
          rw [Nat.max_eq_right hmax]
          exact Or.inr ⟨m, le_refl _, hcond.1 ▸ hsucc ▸ hen⟩
        · simp only [↓reduceIte] at h2 ⊢
          rw [Nat.max_eq_left hmax] at h2 ⊢
          rcases hcm.matchIndex_inv q r hcond.2 h2 with ⟨rfl, hle⟩ | hm'
          · exact Or.inl ⟨rfl, by simp [hle]⟩
          · exact Or.inr hm'
      · simp only [hr, ↓reduceIte] at h2 ⊢
        rcases hcm.matchIndex_inv q r hcond.2 h2 with ⟨rfl, hle⟩ | ⟨m', hm', hm''⟩
        · exact Or.inl ⟨rfl, by simp [hr, hle]⟩
        · exact Or.inr ⟨m', hm', hm''⟩
    · exact hcm.matchIndex_inv q r hcond.2 h2
    · exact hcm.matchIndex_inv q r hrl0 h2
  · rw [hmi] at h2
    rw [hmi, hlog, hct]
    rcases hcm.matchIndex_inv q r hrl0 h2 with ⟨rfl, hle⟩ | ⟨m, hm, hmem⟩
    · exact Or.inl ⟨rfl, hle⟩
    · exact Or.inr ⟨m, hm, hsub hmem⟩

private lemma recvAppendEntries_commit_accept {sh : RaftShadow P V}
    (ht : RaftTermInv sh) (hl : RaftLogInv sh) (hr : RaftReplInv sh) (hcm : RaftCommitInv sh)
    {p : P} {term : ℕ} {leader : P} {prevIdx prevTerm : ℕ}
    {entries : List (LogEntry V)} {leaderCommit : ℕ}
    (hen : p ≠ leader ∧
      RaftMsg.appendEntries term leader p prevIdx prevTerm entries leaderCommit ∈ sh.state.msgs)
    (hle : (sh.state.servers p).currentTerm ≤ term)
    (hmat : LogMatchAt (sh.state.servers p).log prevIdx prevTerm) :
    let log' := mergeLog (sh.state.servers p).log prevIdx entries
    let matchIdx := prevIdx + entries.length
    let ci' := max (sh.state.servers p).commitIndex (min leaderCommit matchIdx)
    ci' ≤ log'.length ∧
      ∀ i, 1 ≤ i → i ≤ ci' →
        ∃ t_c k L_c, t_c ≤ term ∧
          TermCommitted (shadowStep sh (.recvAppendEntries p term leader prevIdx prevTerm entries
            leaderCommit)) t_c k ∧
          i ≤ k ∧ sh.leaderLog t_c = some L_c ∧ log'.take i = L_c.take i := by
  intro log' matchIdx ci'
  set sv := sh.state.servers p
  obtain ⟨_, L_ae, hL_ae, hlen_ae, hpt_ae, hent_ae⟩ :=
    hl.ae_msg_inv term leader p prevIdx prevTerm entries leaderCommit hen.2
  have hprev_src : ∀ i, 1 ≤ i → i ≤ sv.commitIndex →
      i ≤ log'.length ∧ ∃ t_c k L_c, t_c ≤ term ∧
        TermCommitted (shadowStep sh (.recvAppendEntries p term leader prevIdx prevTerm entries
          leaderCommit)) t_c k ∧
        i ≤ k ∧ sh.leaderLog t_c = some L_c ∧ log'.take i = L_c.take i := by
    intro i hi1 hici
    obtain ⟨t_c, k, L_c, htc_le, htc, hik, hLc, htk⟩ := hcm.commit_source p i hi1 hici
    have hLae_pref : L_ae.take i = L_c.take i := by
      rcases eq_or_lt_of_le (le_trans htc_le hle) with rfl | hlt_ae
      · have hEq : L_ae = L_c := Option.some.inj (hL_ae.symm.trans hLc)
        rw [hEq]
      · obtain ⟨p_c, L₁, hel_c, hL₁, hk1, hkL, hkt, Q₁, hQ₁, hrep₁⟩ := htc
        have : L₁ = L_c := Option.some.inj (hL₁.symm.trans hLc)
        subst this
        exact (hasPrefix_mono hik
          (leaderCompleteness_of_inv ht hl hr hel_c hLc hk1 hkL hkt hQ₁ hrep₁ term L_ae hlt_ae
            hL_ae)).2
    have hmp := mergeLog_preserves_common_prefix hmat.1 hent_ae
      (le_trans hici (hcm.commit_le_len p)) (htk.trans hLae_pref.symm)
    exact ⟨hmp.1, t_c, k, L_c, le_trans htc_le hle,
      termCommitted_mono ht (act := .recvAppendEntries p term leader prevIdx prevTerm entries
        leaderCommit) hen htc, hik, hLc, hmp.2.trans htk⟩
  have hci_le : ci' ≤ log'.length := by
    dsimp only [ci']
    rcases le_total sv.commitIndex (min leaderCommit matchIdx) with h | h
    · rw [Nat.max_eq_right h]
      have := hmat.1
      grind
    · rw [Nat.max_eq_left h]
      rcases Nat.eq_zero_or_pos sv.commitIndex with h0 | hpos
      · omega
      · exact (hprev_src sv.commitIndex hpos (le_refl _)).1
  refine ⟨hci_le, fun i hi1 hici => ?_⟩
  rcases le_or_gt i sv.commitIndex with h1 | h2
  · exact (hprev_src i hi1 h1).2
  · have him : i ≤ min leaderCommit matchIdx := by
      dsimp only [ci', sv] at hici h2
      omega
    obtain ⟨t_c, k, L_c, htc_le, htc, hik, hLc, htk⟩ :=
      hcm.ae_commit_source term leader p prevIdx prevTerm entries leaderCommit L_ae hen.2 hL_ae i
        hi1 (le_trans him (Nat.min_le_left _ _))
    obtain ⟨_, htake_m, _⟩ := (hl.server_goodLog p).1.mergeLog_dichotomy
      (hl.leader_goodLog term L_ae hL_ae).1 (hpt_ae ▸ hmat) hlen_ae hent_ae
    have htk_i : log'.take i = L_ae.take i := by
      have := congrArg (List.take i) htake_m
      simpa [log', matchIdx, List.take_take, Nat.min_eq_left (le_trans him (Nat.min_le_right _ _))]
        using this
    exact ⟨t_c, k, L_c, htc_le,
      termCommitted_mono ht (act := .recvAppendEntries p term leader prevIdx prevTerm entries
        leaderCommit) hen htc, hik, hLc, htk_i.trans htk⟩

private lemma commit_source_of_prefix {sh : RaftShadow P V}
    (ht : RaftTermInv sh) (hcm : RaftCommitInv sh)
    {act : RaftAction P V} (hen : raftEnabled sh.state act) {q : P}
    (hci : ((shadowStep sh act).state.servers q).commitIndex = (sh.state.servers q).commitIndex)
    (hpref : (sh.state.servers q).log <+: ((shadowStep sh act).state.servers q).log) :
    ((shadowStep sh act).state.servers q).commitIndex ≤
        ((shadowStep sh act).state.servers q).log.length ∧
      ∀ i, 1 ≤ i → i ≤ ((shadowStep sh act).state.servers q).commitIndex →
        ∃ t_c k L_c, t_c ≤ ((shadowStep sh act).state.servers q).currentTerm ∧
          TermCommitted (shadowStep sh act) t_c k ∧ i ≤ k ∧
          (shadowStep sh act).leaderLog t_c = some L_c ∧
          ((shadowStep sh act).state.servers q).log.take i = L_c.take i := by
  obtain ⟨r, hlog⟩ := hpref
  refine ⟨?_, fun i hi1 hici => ?_⟩
  · have := hcm.commit_le_len q
    rw [hci, ← hlog]
    simp
    omega
  rw [hci] at hici
  obtain ⟨t_c, k, L_c, h1, h2, h3, h4, h5⟩ := hcm.commit_source q i hi1 hici
  obtain ⟨L_c', hL_c', ⟨r', hr'⟩⟩ := shadowStep_leaderLog_mono ht hen h4
  have ⟨_, L₁, _, hL₁, _, hkL, _, _⟩ := h2
  obtain rfl : L₁ = L_c := Option.some.inj (hL₁.symm.trans h4)
  refine ⟨t_c, k, L_c', le_trans h1 (shadowStep_currentTerm_le sh act q),
    termCommitted_mono ht hen h2, h3, hL_c', ?_⟩
  rw [← hlog, ← hr', List.take_append_of_le_length (le_trans hici (hcm.commit_le_len q)), h5,
    List.take_append_of_le_length (le_trans h3 hkL)]

private lemma commit_source_step {sh : RaftShadow P V}
    (ht : RaftTermInv sh) (hl : RaftLogInv sh) (hr : RaftReplInv sh) (hcm : RaftCommitInv sh)
    {act : RaftAction P V} (hen : raftEnabled sh.state act) (q : P) :
    ((shadowStep sh act).state.servers q).commitIndex ≤
        ((shadowStep sh act).state.servers q).log.length ∧
      ∀ i, 1 ≤ i → i ≤ ((shadowStep sh act).state.servers q).commitIndex →
        ∃ t_c k L_c, t_c ≤ ((shadowStep sh act).state.servers q).currentTerm ∧
          TermCommitted (shadowStep sh act) t_c k ∧ i ≤ k ∧
          (shadowStep sh act).leaderLog t_c = some L_c ∧
          ((shadowStep sh act).state.servers q).log.take i = L_c.take i := by
  rcases shadowStep_commitIndex_eq_or sh act q with
    hci | ⟨k, rfl, hci⟩ | ⟨term, leader, pi, pt, es, lc, rfl, hle, hmat, hct, hci, hlog⟩
  · rcases shadowStep_log_eq_or sh act q with
      hlog | ⟨cmd, rfl, hlog⟩ | ⟨term, leader, pi, pt, es, lc, rfl, hle, hmat, hct, hlog⟩
    · exact commit_source_of_prefix ht hcm hen hci (hlog ▸ List.prefix_refl _)
    · exact commit_source_of_prefix ht hcm hen hci (hlog ▸ List.prefix_append _ _)
    · obtain ⟨hle', hsrc'⟩ := recvAppendEntries_commit_accept ht hl hr hcm hen hle hmat
      rw [hci, hlog, hct]
      exact ⟨le_trans (le_max_left _ _) hle',
        fun i hi1 hi => hsrc' i hi1 (le_trans hi (le_max_left _ _))⟩
  · obtain ⟨hlead, hlt_ci, hkL, hkt, hQ⟩ := hen
    obtain ⟨_, hel_q, hL_q, _⟩ := ht.leader_inv q hlead
    have htc_new : TermCommitted sh (sh.state.servers q).currentTerm k := by
      refine ⟨q, (sh.state.servers q).log, hel_q, hL_q, by omega, hkL, hkt rfl,
        Finset.univ.filter fun u => k ≤ (sh.state.servers q).matchIndex u, hQ, fun u hu => ?_⟩
      have huk : k ≤ (sh.state.servers q).matchIndex u := (Finset.mem_filter.mp hu).2
      rcases hcm.matchIndex_inv q u hlead (by omega) with ⟨rfl, _⟩ | ⟨m, hm, hmem⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨m, le_trans huk hm, hmem⟩
    have hlog : ((shadowStep sh (.advanceCommitIndex q k)).state.servers q).log =
        (sh.state.servers q).log := by
      rw [shadowStep_state]
      simp [raftStepCore]
    have hct : ((shadowStep sh (.advanceCommitIndex q k)).state.servers q).currentTerm =
        (sh.state.servers q).currentTerm := by
      rw [shadowStep_state]
      simp [raftStepCore]
    rw [hci, hlog, hct]
    exact ⟨hkL, fun i hi1 hici =>
      ⟨_, k, (sh.state.servers q).log, le_refl _, htc_new, hici, hL_q, rfl⟩⟩
  · rw [hci, hlog, hct]
    exact recvAppendEntries_commit_accept ht hl hr hcm hen hle hmat

private lemma ae_commit_source_step {sh : RaftShadow P V}
    (ht : RaftTermInv sh) (hl : RaftLogInv sh) (hcm : RaftCommitInv sh)
    {act : RaftAction P V} (hen : raftEnabled sh.state act)
    {t : ℕ} {l dst : P} {pi pt : ℕ} {es : List (LogEntry V)} {lc : ℕ} {L : List (LogEntry V)}
    (hm : RaftMsg.appendEntries t l dst pi pt es lc ∈ (shadowStep sh act).state.msgs)
    (hL : (shadowStep sh act).leaderLog t = some L)
    {i : ℕ} (hi1 : 1 ≤ i) (hilc : i ≤ lc) :
    ∃ t_c k L_c, t_c ≤ t ∧ TermCommitted (shadowStep sh act) t_c k ∧ i ≤ k ∧
      (shadowStep sh act).leaderLog t_c = some L_c ∧ L.take i = L_c.take i := by
  rcases shadowStep_mem_appendEntries hm with hold | ⟨_, rfl, rfl, _, _, _, rfl⟩
  · obtain ⟨_, L₀, hL₀, _, _, _⟩ := hl.ae_msg_inv t l dst pi pt es lc hold
    obtain ⟨t_c, k, L_c, h1, h2, h3, h4, h5⟩ :=
      hcm.ae_commit_source t l dst pi pt es lc L₀ hold hL₀ i hi1 hilc
    obtain ⟨L_c', hL_c', ⟨r_c, hr_c⟩⟩ := shadowStep_leaderLog_mono ht hen h4
    obtain ⟨L', hL', ⟨r, hr⟩⟩ := shadowStep_leaderLog_mono ht hen hL₀
    have hEq : L = L₀ ++ r := (Option.some.inj (hL.symm.trans hL')).trans hr.symm
    subst hEq
    have ⟨_, L₁, _, hL₁, _, hkL, _, _⟩ := h2
    have hEq1 : L₁ = L_c := Option.some.inj (hL₁.symm.trans h4)
    subst hEq1
    have hiL₀ : i ≤ L₀.length := by
      have := congrArg List.length h5
      simp [le_trans h3 hkL] at this
      omega
    refine ⟨t_c, k, L_c', h1, termCommitted_mono ht hen h2, h3, hL_c', ?_⟩
    rw [← hr_c, List.take_append_of_le_length hiL₀, h5,
      List.take_append_of_le_length (le_trans h3 hkL)]
  · have hEq : L = (sh.state.servers l).log :=
      Option.some.inj (hL.symm.trans (ht.leader_log hen.1))
    subst hEq
    obtain ⟨t_c, k, L_c, h1, h2, h3, h4, h5⟩ := hcm.commit_source l i hi1 hilc
    exact ⟨t_c, k, L_c, h1, termCommitted_mono ht hen h2, h3, h4, h5⟩

omit [DecidableEq P] [DecidableEq V] in
/-- The combined four-layer invariant holds in `shadowInit`. -/
theorem raftInvariant_init : RaftInvariant (shadowInit (P := P) (V := V)) :=
  ⟨raftTermInv_init, raftLogInv_init, raftReplInv_init, raftCommitInv_init⟩

private lemma raftInvariant_step {sh : RaftShadow P V} (hinv : RaftInvariant sh)
    {act : RaftAction P V} (hen : raftEnabled sh.state act) :
    RaftInvariant (shadowStep sh act) :=
  ⟨raftTermInv_step hinv.term hen,
   raftLogInv_step hinv.term hinv.log hen,
   raftReplInv_step hinv.term hinv.log hinv.repl hen,
   ⟨fun _ _ h1 h2 => matchIndex_inv_step hinv.commit hen h1 h2,
    fun q => (commit_source_step hinv.term hinv.log hinv.repl hinv.commit hen q).1,
    fun q => (commit_source_step hinv.term hinv.log hinv.repl hinv.commit hen q).2,
    fun _ _ _ _ _ _ _ _ hm hL _ hi1 hilc =>
      ae_commit_source_step hinv.term hinv.log hinv.commit hen hm hL hi1 hilc⟩⟩

/-- `RaftInvariant` holds at the end of every multi-step `shadowLts` execution starting from a state
satisfying `RaftInvariant`. -/
theorem raftInvariant_of_mTr {sh₀ sh : RaftShadow P V} {xl : List (RaftAction P V)}
    (hmtr : shadowLts.MTr sh₀ xl sh) (hinv : RaftInvariant sh₀) : RaftInvariant sh := by
  induction hmtr with
  | refl => exact hinv
  | stepL htr _ ih =>
    obtain ⟨hen, rfl⟩ := htr
    exact ih (raftInvariant_step hinv hen)

/-- Multi-step monotonicity of messages, elected leaders, leader logs, and `TermCommitted` along
`shadowLts` executions preserving `RaftInvariant`. -/
theorem shadow_mTr_mono {sh₁ sh₂ : RaftShadow P V} {xl : List (RaftAction P V)}
    (hmtr : shadowLts.MTr sh₁ xl sh₂) (hinv₁ : RaftInvariant sh₁) :
    sh₁.state.msgs ⊆ sh₂.state.msgs ∧
      (∀ t p, sh₁.elected t = some p → sh₂.elected t = some p) ∧
      (∀ t L, sh₁.leaderLog t = some L → ∃ L', sh₂.leaderLog t = some L' ∧ L <+: L') ∧
      (∀ t k, TermCommitted sh₁ t k → TermCommitted sh₂ t k) := by
  induction hmtr with
  | refl => exact ⟨Finset.Subset.rfl, fun _ _ h => h, fun _ L h => ⟨L, h, List.prefix_refl _⟩,
      fun _ _ h => h⟩
  | @stepL s₁ act _ _ _ htr _ ih =>
    obtain ⟨hen, rfl⟩ := htr
    obtain ⟨hm2, hel2, hL2, htc2⟩ := ih (raftInvariant_step hinv₁ hen)
    refine ⟨(shadowStep_msgs_sub s₁ act).trans hm2,
      fun t p hp => hel2 t p (shadowStep_elected_mono hinv₁.term hen hp),
      fun t L hL => ?_,
      fun t k htc => htc2 t k (termCommitted_mono hinv₁.term hen htc)⟩
    obtain ⟨L', hL', hp1⟩ := shadowStep_leaderLog_mono hinv₁.term hen hL
    obtain ⟨L'', hL'', hp2⟩ := hL2 t L' hL'
    exact ⟨L'', hL'', hp1.trans hp2⟩

/-- Along any `shadowLts` execution preserving `RaftInvariant`, every entry appended to
`leaderLog t` carries term `t`. -/
theorem shadow_mTr_leaderLog_suffix {sh₁ sh₂ : RaftShadow P V} {xl : List (RaftAction P V)}
    (hmtr : shadowLts.MTr sh₁ xl sh₂) (hinv₁ : RaftInvariant sh₁)
    {t : ℕ} {L : List (LogEntry V)} (hL : sh₁.leaderLog t = some L) :
    ∃ r, sh₂.leaderLog t = some (L ++ r) ∧ ∀ e ∈ r, e.term = t := by
  induction hmtr generalizing L with
  | refl => exact ⟨[], by simp [hL], by simp⟩
  | @stepL sh a _ _ _ htr _ ih =>
    obtain ⟨hen, rfl⟩ := htr
    have hstep : ∃ r₁, (shadowStep sh a).leaderLog t = some (L ++ r₁) ∧ ∀ e ∈ r₁, e.term = t := by
      rcases shadowStep_leaderLog_eq sh a t with
        hll | ⟨p, rfl, rfl, _⟩ | ⟨p, cmd, rfl, rfl, hnew⟩
      · exact ⟨[], by simp [hll, hL], by simp⟩
      · obtain ⟨q, hq⟩ := hinv₁.term.leaderLog_elected _ L hL
        cases (becomeLeader_elected_none hinv₁.term hen).symm.trans hq
      · obtain rfl := Option.some.inj (hL.symm.trans (hinv₁.term.leader_log hen))
        exact ⟨[⟨_, cmd⟩], hnew, by simp⟩
    obtain ⟨r₁, hL₁, hr₁⟩ := hstep
    obtain ⟨r₂, hL₂, hr₂⟩ := ih (raftInvariant_step hinv₁ hen) hL₁
    exact ⟨r₁ ++ r₂, by simpa [List.append_assoc] using hL₂,
      fun e he => (List.mem_append.mp he).elim (hr₁ e) (hr₂ e)⟩

/-- Lifts any two reachable states `s₁ ⟶* s₂` along a `raftLts` execution to shadow states
`sh₁, sh₂` satisfying `RaftInvariant` with matching server maps and monotone shadow history. -/
theorem two_state_shadows {s₁ s₂ : RaftState P V}
    (hr₁ : RaftReachable s₁) (hreach : raftLts.CanReach s₁ s₂) :
    ∃ sh₁ sh₂ : RaftShadow P V,
      RaftInvariant sh₁ ∧ RaftInvariant sh₂ ∧
      s₁.servers = sh₁.state.servers ∧ s₂.servers = sh₂.state.servers ∧
      sh₁.state.msgs ⊆ sh₂.state.msgs ∧
      (∀ t p, sh₁.elected t = some p → sh₂.elected t = some p) ∧
      (∀ t L, sh₁.leaderLog t = some L → ∃ L', sh₂.leaderLog t = some L' ∧ L <+: L') ∧
      (∀ t k, TermCommitted sh₁ t k → TermCommitted sh₂ t k) := by
  obtain ⟨xl₁, hmtr₁⟩ := hr₁
  obtain ⟨xl₂, hmtr₂⟩ := hreach
  have h1 := mTr_sim_shadow hmtr₁ shadowInit Finset.Subset.rfl rfl
  have hinv₁ : RaftInvariant (xl₁.foldl shadowStep shadowInit) :=
    raftInvariant_of_mTr h1.mtr raftInvariant_init
  have h2 := mTr_sim_shadow hmtr₂ (xl₁.foldl shadowStep shadowInit) h1.msgs_sub h1.servers_eq
  have hinv₂ : RaftInvariant (xl₂.foldl shadowStep (xl₁.foldl shadowStep shadowInit)) :=
    raftInvariant_of_mTr h2.mtr hinv₁
  obtain ⟨hm, hel, hL, htc⟩ := shadow_mTr_mono h2.mtr hinv₁
  exact ⟨_, _, hinv₁, hinv₂, h1.servers_eq, h2.servers_eq, hm, hel, hL, htc⟩

end Cslib.Distributed.Raft
