/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Raft.Defs
import CslibFrontier.Computability.Distributed.Raft.CoreInvariant

/-!
# Raft Safety Properties (Fixed-Cluster, Non-Recovery Model)

Proves all five Raft safety properties (Figure 3, p. 309; §§5.2-5.4.3, pp. 309-313 of
[OngaroOusterhout2014]) as fixed-cluster, non-recovery intermediate formalization steps over the
ghost-free
operational Raft LTS (`CslibFrontier.Computability.Distributed.Raft.Defs`), keeping the
non-dropping shadow simulation and four-layer stratified inductive invariant (`LogLemmas`, `Shadow`,
`TermInvariant`, `LogReplInvariant`, `CoreInvariant`) internal.

**Model scope (`#18797`):** Fixed finite cluster `[Fintype P]`; dynamic cluster membership
changes, log compaction/snapshots, and volatile-memory crash-recovery restarts remain open under
`#18797`. `.startElection` is enabled in all roles (including `.leader`), strictly strengthening
these safety theorems.

## Main results

* `Cslib.Distributed.Raft.mem_raftTraceMsgs_of_mem_msgs`: live packets in a trace belong to
  `raftTraceMsgs`.
* `Cslib.Distributed.Raft.raft_commitIndex_le_log_length`: every server's `commitIndex` is bounded
  by its log length in every reachable state.
* `Cslib.Distributed.Raft.raft_logEntry_term_le_currentTerm`: every log entry's term is bounded by
  its server's `currentTerm` in every reachable state.
* `Cslib.Distributed.Raft.raft_electionSafety`: **Election Safety** (Figure 3, p. 309; §5.2,
  pp. 309-310) — at most one leader can be elected in any given term along an execution.
* `Cslib.Distributed.Raft.raft_leaderAppendOnly`: **Leader Append-Only** (Figure 3, p. 309; §5.3,
  pp. 310-311) — a leader never overwrites or deletes entries in its own log while leading in a
  term.
* `Cslib.Distributed.Raft.raft_logMatching`: **Log Matching** (Figure 3, p. 309; §5.3, p. 311) —
  if two logs along an execution contain an entry with the same index and term, then they are
  identical up through that index.
* `Cslib.Distributed.Raft.raft_leaderCompleteness`: **Leader Completeness** (Figure 3, p. 309;
  §5.4.3, p. 313): if an entry is committed in term `t` at `s₁`, it is present in the log of every
  leader for every higher term `t' > t` at any state `s₂` along the same reachable execution
  (whether `s₁ ⟶* s₂` or `s₂ ⟶* s₁`).
* `Cslib.Distributed.Raft.raft_stateMachineSafety`: **State Machine Safety** (Figure 3, p. 309;
  §5.4.3, p. 313) — if a server has committed/applied a log entry at index `i`, no server ever
  commits/applies a different log entry at index `i`.

## References

* [D. Ongaro and J. Ousterhout, *In Search of an Understandable Consensus Algorithm*,
  USENIX ATC 2014][OngaroOusterhout2014], Figure 3 (p. 309) and §§5.2-5.4.3 (pp. 309-313)
-/

public section

namespace Cslib.Distributed.Raft

open Cslib

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]

/-- Every packet live in `s.msgs` along a valid Raft trace belongs to `raftTraceMsgs xl`. -/
theorem mem_raftTraceMsgs_of_mem_msgs {xl : List (RaftAction P V)} {s : RaftState P V}
    (hmtr : raftLts.MTr raftInitState xl s) {m : RaftMsg P V} (hm : m ∈ s.msgs) :
    m ∈ raftTraceMsgs xl := by
  have h := mTr_sim_shadow hmtr shadowInit Finset.Subset.rfl rfl
  have hst : (xl.foldl shadowStep shadowInit).state = xl.foldl (raftStepCore false) raftInitState :=
    h.state_eq
  rw [raftTraceMsgs, ← hst]
  exact h.msgs_sub hm

/-- In every reachable Raft state, each server's `commitIndex` is at most its log length. -/
theorem raft_commitIndex_le_log_length {s : RaftState P V} (hr : RaftReachable s) (p : P) :
    (s.servers p).commitIndex ≤ (s.servers p).log.length := by
  obtain ⟨sh, _, hinv, _, hs, _, _, _, _, _⟩ := two_state_shadows hr (LTS.CanReach.refl _ s)
  rw [hs]
  exact hinv.commit.commit_le_len p

/-- In every reachable Raft state, every entry in a server's log has term at most that server's
`currentTerm`. -/
theorem raft_logEntry_term_le_currentTerm {s : RaftState P V} (hr : RaftReachable s) (p : P)
    {i : ℕ} {e : LogEntry V} (he : logEntry? (s.servers p).log i = some e) :
    e.term ≤ (s.servers p).currentTerm := by
  obtain ⟨sh, _, hinv, _, hs, _, _, _, _, _⟩ := two_state_shadows hr (LTS.CanReach.refl _ s)
  rw [hs] at he ⊢
  exact (hinv.log.server_goodLog p).2 i e he

/-- **Election Safety** ([OngaroOusterhout2014], Figure 3, p. 309; §5.2, pp. 309-310): in the
fixed-cluster, non-recovery Raft LTS, at most one leader can be elected in any given term `t` along
any execution (holding across any two states `s₁ ⟶* s₂`, and in particular within a single
reachable state via `LTS.CanReach.refl`). -/
theorem raft_electionSafety {s₁ s₂ : RaftState P V}
    (hr₁ : RaftReachable s₁) (hreach : raftLts.CanReach s₁ s₂)
    {p q : P} {t : ℕ}
    (hp : (s₁.servers p).role = .leader ∧ (s₁.servers p).currentTerm = t)
    (hq : (s₂.servers q).role = .leader ∧ (s₂.servers q).currentTerm = t) :
    p = q := by
  obtain ⟨sh₁, sh₂, hinv₁, hinv₂, hs₁, hs₂, _, hel_mono, _, _⟩ := two_state_shadows hr₁ hreach
  rw [hs₁] at hp
  rw [hs₂] at hq
  have hp_el : sh₁.elected t = some p := hp.2 ▸ hinv₁.term.leader_elected hp.1
  have hq_el : sh₂.elected t = some q := hq.2 ▸ hinv₂.term.leader_elected hq.1
  exact Option.some.inj ((hel_mono t p hp_el).symm.trans hq_el)

/-- **Leader Append-Only** ([OngaroOusterhout2014], Figure 3, p. 309; §5.3, pp. 310-311): in the
fixed-cluster, non-recovery Raft LTS, a leader never overwrites or deletes entries in its log;
while server `p` leads in term `t` across any execution segment `s₁ ⟶* s₂`, its earlier log is a
prefix of its later log. -/
theorem raft_leaderAppendOnly {s₁ s₂ : RaftState P V}
    (hr₁ : RaftReachable s₁) (hreach : raftLts.CanReach s₁ s₂)
    {p : P} {t : ℕ}
    (hlead₁ : (s₁.servers p).role = .leader ∧ (s₁.servers p).currentTerm = t)
    (hlead₂ : (s₂.servers p).role = .leader ∧ (s₂.servers p).currentTerm = t) :
    (s₁.servers p).log <+: (s₂.servers p).log := by
  obtain ⟨sh₁, sh₂, hinv₁, hinv₂, hs₁, hs₂, _, _, hL_mono, _⟩ := two_state_shadows hr₁ hreach
  rw [hs₁] at hlead₁ ⊢
  rw [hs₂] at hlead₂ ⊢
  have hL₁ : sh₁.leaderLog t = some (sh₁.state.servers p).log :=
    hlead₁.2 ▸ hinv₁.term.leader_log hlead₁.1
  have hL₂ : sh₂.leaderLog t = some (sh₂.state.servers p).log :=
    hlead₂.2 ▸ hinv₂.term.leader_log hlead₂.1
  obtain ⟨L', hL', hpref⟩ := hL_mono t _ hL₁
  have hEq : L' = (sh₂.state.servers p).log := Option.some.inj (hL'.symm.trans hL₂)
  exact hEq ▸ hpref

/-- **Log Matching** ([OngaroOusterhout2014], Figure 3, p. 309; §5.3, p. 311): in the
fixed-cluster, non-recovery Raft LTS, if two logs (in any two states `s₁ ⟶* s₂` along a reachable
execution) contain an entry with the same 1-based index `i` and term, then the two logs are
identical in all entries up through index `i`. -/
theorem raft_logMatching {s₁ s₂ : RaftState P V}
    (hr₁ : RaftReachable s₁) (hreach : raftLts.CanReach s₁ s₂)
    {p q : P} {i : ℕ} {e₁ e₂ : LogEntry V}
    (h₁ : logEntry? (s₁.servers p).log i = some e₁)
    (h₂ : logEntry? (s₂.servers q).log i = some e₂)
    (hterm : e₁.term = e₂.term) :
    (s₁.servers p).log.take i = (s₂.servers q).log.take i := by
  obtain ⟨sh₁, sh₂, hinv₁, hinv₂, hs₁, hs₂, _, _, hL_mono, _⟩ := two_state_shadows hr₁ hreach
  rw [hs₁] at h₁ ⊢
  rw [hs₂] at h₂ ⊢
  have hg₁ : GoodLog sh₂.leaderLog (sh₁.state.servers p).log :=
    (hinv₁.log.server_goodLog p).1.mono_leaderLog hL_mono
  exact hg₁.logMatching (hinv₂.log.server_goodLog q).1 h₁ h₂ hterm

private lemma termCommitted_of_committedAt {xl : List (RaftAction P V)} {sh : RaftShadow P V}
    {s : RaftState P V} (hinv : RaftInvariant sh)
    (hserv : s.servers = sh.state.servers) (hmsgs : sh.state.msgs = raftTraceMsgs xl)
    {t i : ℕ} {e : LogEntry V} (hcomm : CommittedAt (raftTraceMsgs xl) s t i e) :
    ∃ k L, i ≤ k ∧ k ≤ L.length ∧ logTerm L k = t ∧ logEntry? L i = some e ∧
      sh.leaderLog t = some L ∧ TermCommitted sh t k := by
  obtain ⟨L, hL_role, hL_term, k, hik, hkL, hkt, ⟨Q, hQ, hrep⟩, he_i⟩ := hcomm
  rw [hserv] at hL_role hL_term hkL hkt he_i
  have hel := hL_term ▸ hinv.term.leader_elected hL_role
  have hLL := hL_term ▸ hinv.term.leader_log hL_role
  refine ⟨k, (sh.state.servers L).log, hik, hkL, hkt, he_i, hLL, L, _, hel, hLL,
    le_trans (logEntry?_some_pos he_i) hik, hkL, hkt, Q, hQ, fun v hv => ?_⟩
  exact (hrep v hv).imp id fun ⟨m, hm, hmem⟩ => ⟨m, hm, hmsgs.symm ▸ hmem⟩

/-- **Leader Completeness** ([OngaroOusterhout2014], Figure 3, p. 309; §5.4.3, p. 313): in
the fixed-cluster, non-recovery Raft LTS, for any two states `s₁` and `s₂` on a common reachable
execution (`xl₁ <+: xl₂ ∨ xl₂ <+: xl₁`), if a log entry `e` at 1-based index `i` is committed in
term `t` at `s₁` (`CommittedAt`, which requires the term-`t` leader to still be leading in term `t`
at `s₁`), then `e` is present at index `i` in the log of every leader `q` in every higher-numbered
term `t' > t` at `s₂` (covering both `s₁ ⟶* s₂` and `s₂ ⟶* s₁`, including when `q` steps down before
`s₁`). -/
theorem raft_leaderCompleteness {xl₁ xl₂ : List (RaftAction P V)} {s₁ s₂ : RaftState P V}
    (hmtr₁ : raftLts.MTr raftInitState xl₁ s₁)
    (hmtr₂ : raftLts.MTr raftInitState xl₂ s₂)
    (hord : xl₁ <+: xl₂ ∨ xl₂ <+: xl₁)
    {t t' i : ℕ} {e : LogEntry V}
    (hcomm : CommittedAt (raftTraceMsgs xl₁) s₁ t i e)
    {q : P}
    (hlead : (s₂.servers q).role = .leader ∧ (s₂.servers q).currentTerm = t')
    (hlt : t < t') :
    logEntry? (s₂.servers q).log i = some e := by
  have hcommon : ∃ (sh : RaftShadow P V) (k : ℕ) (L₀ Lₜ r : List (LogEntry V)),
      RaftInvariant sh ∧ i ≤ k ∧ k ≤ L₀.length ∧ logTerm L₀ k = t ∧ logEntry? L₀ i = some e ∧
      L₀ <+: Lₜ ∧ sh.leaderLog t = some Lₜ ∧ TermCommitted sh t k ∧
      sh.leaderLog t' = some ((s₂.servers q).log ++ r) ∧ ∀ e' ∈ r, e'.term = t' := by
    rcases hord with ⟨xl, rfl⟩ | ⟨xl, rfl⟩
    · obtain ⟨s₁', hm1', hm2'⟩ := hmtr₂.split
      obtain rfl := LTS.Deterministic.eq_of_mTr hmtr₁ hm1'
      have h1 := mTr_sim_shadow hmtr₁ shadowInit Finset.Subset.rfl rfl
      have hinv₁ := raftInvariant_of_mTr h1.mtr raftInvariant_init
      have h2 := mTr_sim_shadow hm2' _ h1.msgs_sub h1.servers_eq
      have hinv₂ := raftInvariant_of_mTr h2.mtr hinv₁
      obtain ⟨_, _, hL_mono, htc_mono⟩ := shadow_mTr_mono h2.mtr hinv₁
      obtain ⟨k, L₀, hik, hkL, hkt, he_i, hLL₁, htc₁⟩ :=
        termCommitted_of_committedAt hinv₁ h1.servers_eq (congrArg RaftState.msgs h1.state_eq) hcomm
      obtain ⟨Lₜ, hLL₂, hpref⟩ := hL_mono t L₀ hLL₁
      rw [h2.servers_eq] at hlead
      exact ⟨_, k, L₀, Lₜ, [], hinv₂, hik, hkL, hkt, he_i, hpref, hLL₂, htc_mono t k htc₁,
        by simpa [h2.servers_eq] using hlead.2 ▸ hinv₂.term.leader_log hlead.1, by simp⟩
    · obtain ⟨s₂', hm2', hm3'⟩ := hmtr₁.split
      obtain rfl := LTS.Deterministic.eq_of_mTr hmtr₂ hm2'
      have h2 := mTr_sim_shadow hmtr₂ shadowInit Finset.Subset.rfl rfl
      have hinv₂ := raftInvariant_of_mTr h2.mtr raftInvariant_init
      have h3 := mTr_sim_shadow hm3' _ h2.msgs_sub h2.servers_eq
      have hinv₁ := raftInvariant_of_mTr h3.mtr hinv₂
      have hsh₁_st : (xl.foldl shadowStep (xl₂.foldl shadowStep shadowInit)).state =
          (xl₂ ++ xl).foldl (raftStepCore false) raftInitState :=
        h3.state_eq.trans ((congrArg (fun st => xl.foldl (raftStepCore false) st) h2.state_eq).trans
          (List.foldl_append ..).symm)
      obtain ⟨k, L₀, hik, hkL, hkt, he_i, hLL₁, htc₁⟩ :=
        termCommitted_of_committedAt hinv₁ h3.servers_eq (congrArg RaftState.msgs hsh₁_st) hcomm
      have hLq₂ : (xl₂.foldl shadowStep shadowInit).leaderLog t' = some (s₂.servers q).log := by
        rw [h2.servers_eq] at hlead ⊢
        exact hlead.2 ▸ hinv₂.term.leader_log hlead.1
      obtain ⟨r, hLq₁, hr_term⟩ := shadow_mTr_leaderLog_suffix h3.mtr hinv₂ hLq₂
      exact ⟨_, k, L₀, L₀, r, hinv₁, hik, hkL, hkt, he_i, List.prefix_refl _, hLL₁, htc₁,
        hLq₁, hr_term⟩
  obtain ⟨sh, k, L₀, Lₜ, r, hinv, hik, hkL, hkt, he_i, ⟨s, rfl⟩, hLL,
    ⟨p, L', hel, hLL', hk1, hkL', hkt', Q, hQ, hrep⟩, hLq, hr_term⟩ := hcommon
  obtain rfl := Option.some.inj (hLL'.symm.trans hLL)
  have hp := leaderCompleteness_of_inv hinv.term hinv.log hinv.repl hel hLL hk1 hkL' hkt' hQ hrep
    t' _ hlt hLq
  have hk_le : k ≤ (s₂.servers q).log.length := by
    by_contra hlt_q
    have hlen : k ≤ (s₂.servers q).log.length + r.length := by simpa using hp.1
    cases k with
    | zero => omega
    | succ k' =>
      have hr_idx : k' - (s₂.servers q).log.length < r.length := by omega
      have hent : logEntry? ((s₂.servers q).log ++ r) (k' + 1) =
          some r[k' - (s₂.servers q).log.length] := by
        rw [logEntry?_succ, List.getElem?_append_right (by omega), List.getElem?_eq_getElem hr_idx]
      have ht_eq := (logTerm_eq_of_logEntry?_some hent).trans (hr_term _ (List.getElem_mem hr_idx))
      have ht_comm : logTerm ((s₂.servers q).log ++ r) (k' + 1) = t := by
        rw [← logTerm_take_of_le (le_refl _), hp.2, logTerm_take_of_le (le_refl _),
          logTerm_append_left hkL, hkt]
      omega
  rw [← logEntry?_append_left (le_trans hik hk_le), ← logEntry?_take_of_le hik, hp.2,
    logEntry?_take_of_le hik, logEntry?_append_left (le_trans hik hkL), he_i]

/-- **State Machine Safety** ([OngaroOusterhout2014], Figure 3, p. 309; §5.4.3, p. 313): in
the fixed-cluster, non-recovery Raft LTS, if server `p` has committed/applied entry `e₁` at
1-based index `i` in `s₁` (`AppliedAt`) and server `q` has committed/applied entry `e₂` at the same
index `i` in `s₂` along an execution `s₁ ⟶* s₂`, then `e₁ = e₂`. -/
theorem raft_stateMachineSafety {s₁ s₂ : RaftState P V}
    (hr₁ : RaftReachable s₁) (hreach : raftLts.CanReach s₁ s₂)
    {p q : P} {i : ℕ} {e₁ e₂ : LogEntry V}
    (h₁ : AppliedAt s₁ p i e₁) (h₂ : AppliedAt s₂ q i e₂) :
    e₁ = e₂ := by
  obtain ⟨sh₁, sh₂, hinv₁, hinv₂, hs₁, hs₂, _, _, hL_mono, htc_mono⟩ := two_state_shadows hr₁ hreach
  obtain ⟨hi1, hci1, hlog1⟩ := h₁
  obtain ⟨hi2, hci2, hlog2⟩ := h₂
  rw [hs₁] at hci1 hlog1
  rw [hs₂] at hci2 hlog2
  obtain ⟨t₁, k₁, L₁, _, htc₁, hik₁, hL₁, htk₁⟩ := hinv₁.commit.commit_source p i hi1 hci1
  obtain ⟨t₂, k₂, L₂, _, htc₂, hik₂, hL₂, htk₂⟩ := hinv₂.commit.commit_source q i hi2 hci2
  obtain ⟨L₁', hL₁', ⟨r, hr⟩⟩ := hL_mono t₁ L₁ hL₁
  have htc₁' := htc_mono t₁ k₁ htc₁
  have hle₁ : i ≤ L₁.length := by
    obtain ⟨_, L₀, _, hL₀, _, hkL, _, _⟩ := htc₁
    have hEq0 : L₀ = L₁ := Option.some.inj (hL₀.symm.trans hL₁)
    subst hEq0
    exact le_trans hik₁ hkL
  have he₁ : logEntry? L₁' i = some e₁ := by
    rw [← hr, logEntry?_append_left hle₁, ← logEntry?_take_of_le (le_refl i), ← htk₁,
      logEntry?_take_of_le (le_refl i), hlog1]
  have he₂ : logEntry? L₂ i = some e₂ := by
    rw [← logEntry?_take_of_le (le_refl i), ← htk₂, logEntry?_take_of_le (le_refl i), hlog2]
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · obtain ⟨p₁, L₁'', hel₁, hLL₁, hk1, hkL, hkt, Q₁, hQ₁, hrep₁⟩ := htc₁'
    have hEq1 : L₁'' = L₁' := Option.some.inj (hLL₁.symm.trans hL₁')
    subst L₁''
    have hp := leaderCompleteness_of_inv hinv₂.term hinv₂.log hinv₂.repl hel₁ hL₁' hk1 hkL hkt
      hQ₁ hrep₁ t₂ L₂ hlt hL₂
    have heq : logEntry? L₂ i = logEntry? L₁' i := by
      rw [← logEntry?_take_of_le hik₁, hp.2, logEntry?_take_of_le hik₁]
    exact Option.some.inj (he₁.symm.trans (heq.symm.trans he₂))
  · have hEq12 : L₁' = L₂ := Option.some.inj (hL₁'.symm.trans hL₂)
    subst hEq12
    exact Option.some.inj (he₁.symm.trans he₂)
  · obtain ⟨p₂, L₂'', hel₂, hLL₂, hk1, hkL, hkt, Q₂, hQ₂, hrep₂⟩ := htc₂
    have hEq2 : L₂'' = L₂ := Option.some.inj (hLL₂.symm.trans hL₂)
    subst L₂''
    have hp := leaderCompleteness_of_inv hinv₂.term hinv₂.log hinv₂.repl hel₂ hL₂ hk1 hkL hkt
      hQ₂ hrep₂ t₁ L₁' hgt hL₁'
    have heq : logEntry? L₁' i = logEntry? L₂ i := by
      rw [← logEntry?_take_of_le hik₂, hp.2, logEntry?_take_of_le hik₂]
    exact Option.some.inj (he₁.symm.trans (heq.trans he₂))

end Cslib.Distributed.Raft
