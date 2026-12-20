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

Proves all five Raft safety properties (Figure 3, §§5.2–5.4.3 of [OngaroOusterhout2014]; locators
not verified) as fixed-cluster, non-recovery intermediate formalization steps over the ghost-free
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
* `Cslib.Distributed.Raft.raft_electionSafety`: **Election Safety** (Figure 3, locator not
  verified) — at most one leader can be elected in any given term along an execution.
* `Cslib.Distributed.Raft.raft_leaderAppendOnly`: **Leader Append-Only** (Figure 3, locator not
  verified) — a leader never overwrites or deletes entries in its own log while leading in a term.
* `Cslib.Distributed.Raft.raft_logMatching`: **Log Matching** (Figure 3, locator not verified) —
  if two logs along an execution contain an entry with the same index and term, then they are
  identical up through that index.
* `Cslib.Distributed.Raft.raft_leaderCompleteness`: **Leader Completeness** (Figure 3, locator not
  verified) — if an entry is committed in term `t`, it is present in the log of every leader for
  all terms `t' > t`.
* `Cslib.Distributed.Raft.raft_stateMachineSafety`: **State Machine Safety** (Figure 3, locator
  not verified) — if a server has committed/applied a log entry at index `i`, no server ever
  commits/applies a different log entry at index `i`.

## References

* [D. Ongaro and J. Ousterhout, *In Search of an Understandable Consensus Algorithm*,
  USENIX ATC 2014][OngaroOusterhout2014] (internal section/figure locators not verified against
  primary text)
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

/-- **Election Safety** ([OngaroOusterhout2014], Figure 3, §5.2, locator not verified): in the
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

/-- **Leader Append-Only** ([OngaroOusterhout2014], Figure 3, §5.3, locator not verified): in the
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

/-- **Log Matching** ([OngaroOusterhout2014], Figure 3, §5.3, locator not verified): in the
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

/-- **Leader Completeness** ([OngaroOusterhout2014], Figure 3, §5.4.3, locator not verified): in
the fixed-cluster, non-recovery Raft LTS, if a log entry `e` at 1-based index `i` is committed in
term `t` (`CommittedAt`), then `e` is present at index `i` in the log of every leader elected in
every higher-numbered term `t' > t`. -/
theorem raft_leaderCompleteness {xl₁ xl₂ : List (RaftAction P V)} {s₁ s₂ : RaftState P V}
    (hmtr₁ : raftLts.MTr raftInitState xl₁ s₁)
    (hmtr₂ : raftLts.MTr s₁ xl₂ s₂)
    {t t' i : ℕ} {e : LogEntry V}
    (hcomm : CommittedAt (raftTraceMsgs xl₁) s₁ t i e)
    {q : P}
    (hlead : (s₂.servers q).role = .leader ∧ (s₂.servers q).currentTerm = t')
    (hlt : t < t') :
    logEntry? (s₂.servers q).log i = some e := by
  have h1 := mTr_sim_shadow hmtr₁ shadowInit Finset.Subset.rfl rfl
  set sh₁ := xl₁.foldl shadowStep shadowInit
  have hsh₁_st : sh₁.state = xl₁.foldl (raftStepCore false) raftInitState := h1.state_eq
  have hinv₁ : RaftInvariant sh₁ := raftInvariant_of_mTr h1.mtr raftInvariant_init
  have h2 := mTr_sim_shadow hmtr₂ sh₁ h1.msgs_sub h1.servers_eq
  set sh₂ := xl₂.foldl shadowStep sh₁
  have hinv₂ : RaftInvariant sh₂ := raftInvariant_of_mTr h2.mtr hinv₁
  obtain ⟨_, _, hL_mono, htc_mono⟩ := shadow_mTr_mono h2.mtr hinv₁
  obtain ⟨L, hL_role, hL_term, k, hik, hkL, hkt, ⟨Q, hQ, hrep⟩, he_i⟩ := hcomm
  rw [h1.servers_eq] at hL_role hL_term hkL hkt he_i
  have hel₁ : sh₁.elected t = some L := hL_term ▸ hinv₁.term.leader_elected hL_role
  have hLL₁ : sh₁.leaderLog t = some (sh₁.state.servers L).log :=
    hL_term ▸ hinv₁.term.leader_log hL_role
  have htc₁ : TermCommitted sh₁ t k := by
    refine ⟨L, (sh₁.state.servers L).log, hel₁, hLL₁, le_trans (logEntry?_some_pos he_i) hik,
      hkL, hkt, Q, hQ, fun v hv => ?_⟩
    exact (hrep v hv).imp id fun ⟨m, hm, hmem⟩ =>
      ⟨m, hm, by
        rw [raftTraceMsgs, ← hsh₁_st] at hmem
        exact hmem⟩
  obtain ⟨p₂, L₂, hel₂, hLL₂, hk1, hkL₂, hkt₂, Q₂, hQ₂, hrep₂⟩ := htc_mono t k htc₁
  rw [h2.servers_eq] at hlead ⊢
  have hLq : sh₂.leaderLog t' = some (sh₂.state.servers q).log :=
    hlead.2 ▸ hinv₂.term.leader_log hlead.1
  have hp := leaderCompleteness_of_inv hinv₂.term hinv₂.log hinv₂.repl hel₂ hLL₂ hk1 hkL₂ hkt₂
    hQ₂ hrep₂ t' (sh₂.state.servers q).log hlt hLq
  obtain ⟨L₂', hLL₂', ⟨r, hr⟩⟩ := hL_mono t _ hLL₁
  have hEq : L₂ = (sh₁.state.servers L).log ++ r :=
    (Option.some.inj (hLL₂.symm.trans hLL₂')).trans hr.symm
  subst hEq
  have hiL : i ≤ (sh₁.state.servers L).log.length := le_trans hik hkL
  rw [← logEntry?_take_of_le hik, hp.2, logEntry?_take_of_le hik, logEntry?_append_left hiL, he_i]

/-- **State Machine Safety** ([OngaroOusterhout2014], Figure 3, §5.4.3, locator not verified): in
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
