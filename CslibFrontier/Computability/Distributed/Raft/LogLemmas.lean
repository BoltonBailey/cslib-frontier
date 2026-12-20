/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Raft.Defs

/-!
# Internal Log Prefix and Merge Lemmas for Raft Safety

Internal structural log invariants (`HasPrefix`, `GoodLog`) and `mergeSuffix`/`mergeLog` prefix
preservation lemmas used by the Raft safety invariant modules; not re-exported by
`CslibFrontier.Computability.Distributed.Raft.Basic`.

## Main definitions

* `Cslib.Distributed.Raft.HasPrefix`: log prefix containment at a given 1-based length `k`.
* `Cslib.Distributed.Raft.GoodLog`: structural log well-formedness relative to a per-term leader
  log map (positive terms, monotone terms, and per-term leader-prefix agreement).

## Main results

* `Cslib.Distributed.Raft.mergeLog_preserves_common_prefix`: `mergeLog` never truncates or alters
  any prefix on which the follower log already agrees with the leader log.
* `Cslib.Distributed.Raft.GoodLog.mergeLog_dichotomy`: under `GoodLog`, `mergeLog` either leaves
  the follower log unchanged or replaces it with `L.take (prevIdx + entries.length)`, preserving
  `GoodLog` and agreeing with `L` up through `prevIdx + entries.length`.
* `Cslib.Distributed.Raft.goodLog_append_singleton`: appending a current-term entry preserves
  `GoodLog` and term upper bounds.
-/

public section

namespace Cslib.Distributed.Raft

/-- `HasPrefix l L k` holds when `l` has length at least `k` and agrees with `L` on its first
`k` entries. -/
@[expose] def HasPrefix {V : Type*} (l L : List (LogEntry V)) (k : ℕ) : Prop :=
  k ≤ l.length ∧ l.take k = L.take k

/-- Extending a log on the right preserves `HasPrefix`. -/
theorem hasPrefix_of_prefix {V : Type*} {l₁ l₂ L : List (LogEntry V)} {k : ℕ}
    (hp : l₁ <+: l₂) (h : HasPrefix l₁ L k) : HasPrefix l₂ L k := by
  obtain ⟨r, rfl⟩ := hp
  refine ⟨by simp only [List.length_append]; have := h.1; omega, ?_⟩
  rw [List.take_append_of_le_length h.1, h.2]

/-- `HasPrefix` is downward closed in the prefix length `k`. -/
theorem hasPrefix_mono {V : Type*} {l L : List (LogEntry V)} {i k : ℕ}
    (hik : i ≤ k) (h : HasPrefix l L k) : HasPrefix l L i := by
  refine ⟨le_trans hik h.1, ?_⟩
  have := congrArg (List.take i) h.2
  simpa [List.take_take, Nat.min_eq_left hik] using this

private lemma mergeSuffix_dichotomy {V : Type*} (existing incoming : List (LogEntry V))
    (hpt : ∀ r (h₁ : r < existing.length) (h₂ : r < incoming.length),
      existing[r].term = incoming[r].term → existing[r] = incoming[r]) :
    (mergeSuffix existing incoming = existing ∨ mergeSuffix existing incoming = incoming) ∧
      (mergeSuffix existing incoming).take incoming.length = incoming := by
  induction existing generalizing incoming with
  | nil => simp
  | cons e es ih =>
    cases incoming with
    | nil => simp
    | cons n ns =>
      dsimp only [mergeSuffix]
      split_ifs with ht
      · have hen : e = n := hpt 0 (by simp) (by simp) ht
        have hpt' : ∀ r (h₁ : r < es.length) (h₂ : r < ns.length),
            es[r].term = ns[r].term → es[r] = ns[r] :=
          fun r h₁ h₂ h => hpt (r + 1) (by simpa using h₁) (by simpa using h₂) h
        obtain ⟨hdisj, htake⟩ := ih ns hpt'
        refine ⟨hdisj.imp (fun h => by rw [h]) (fun h => by rw [h, hen]), ?_⟩
        simp [htake, hen]
      · exact ⟨Or.inr rfl, by simp⟩

private lemma mergeSuffix_preserves_prefix {V : Type*} (existing incoming : List (LogEntry V))
    {k : ℕ} (hk : k ≤ existing.length)
    (hagree : ∀ r (h₁ : r < existing.length) (h₂ : r < incoming.length), r < k →
      existing[r] = incoming[r]) :
    k ≤ (mergeSuffix existing incoming).length ∧
      (mergeSuffix existing incoming).take k = existing.take k := by
  induction existing generalizing incoming k with
  | nil =>
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    simp
  | cons e es ih =>
    cases k with
    | zero => simp
    | succ k' =>
      cases incoming with
      | nil => exact ⟨hk, rfl⟩
      | cons n ns =>
        have hen : e = n := hagree 0 (by simp) (by simp) (by omega)
        have hterm : e.term = n.term := congrArg LogEntry.term hen
        dsimp only [mergeSuffix]
        simp only [hterm, ↓reduceIte]
        have hrec := ih ns (k := k') (by simp at hk; omega) fun r h₁ h₂ hr =>
          hagree (r + 1) (by simpa using h₁) (by simpa using h₂) (by omega)
        exact ⟨by simp; omega, by simp [hrec.2]⟩

/-- Any prefix of length `i` on which `log` and `L` already agree is preserved verbatim by
`mergeLog log prevIdx entries` whenever `entries` is a slice of `L` starting at `prevIdx`. -/
theorem mergeLog_preserves_common_prefix {V : Type*}
    {log L entries : List (LogEntry V)} {prevIdx i : ℕ}
    (hprev : prevIdx ≤ log.length)
    (hent : entries = (L.drop prevIdx).take entries.length)
    (hi_log : i ≤ log.length)
    (hpref : log.take i = L.take i) :
    i ≤ (mergeLog log prevIdx entries).length ∧
      (mergeLog log prevIdx entries).take i = log.take i := by
  have hi_L : i ≤ L.length := by
    have := congrArg List.length hpref
    simp only [List.length_take, Nat.min_eq_left hi_log] at this
    omega
  by_cases hip : i ≤ prevIdx
  · have hlen_take : (log.take prevIdx).length = prevIdx := by simp [hprev]
    refine ⟨by simp [mergeLog, hlen_take]; omega, ?_⟩
    rw [mergeLog, List.take_append_of_le_length (by omega), List.take_take, Nat.min_eq_left hip]
  · have hlt_p : prevIdx < i := by omega
    have hpre_sub := mergeSuffix_preserves_prefix (log.drop prevIdx) entries (k := i - prevIdx)
      (by simp; omega) fun r h₁ h₂ hr => by
        have hidx : prevIdx + r < i := by omega
        have heq_log : (log.drop prevIdx)[r] = log[prevIdx + r]'(by omega) := List.getElem_drop
        have heq_ent : entries[r] = L[prevIdx + r]'(by omega) := by
          have : ((L.drop prevIdx).take entries.length)[r]'(by simp; omega) =
              L[prevIdx + r]'(by omega) := by simp
          exact (List.getElem_of_eq hent h₂).trans this
        have htake_eq := congrArg (fun l => l[prevIdx + r]?) hpref
        simp only [List.getElem?_take, hidx, ↓reduceIte,
          List.getElem?_eq_getElem (by omega : prevIdx + r < log.length),
          List.getElem?_eq_getElem (by omega : prevIdx + r < L.length),
          Option.some.injEq] at htake_eq
        rw [heq_log, heq_ent, htake_eq]
    have hlen_take : (log.take prevIdx).length = prevIdx := by simp [hprev]
    refine ⟨by simp [mergeLog, hlen_take]; omega, ?_⟩
    rw [mergeLog, List.take_append, hlen_take, List.take_take, Nat.min_eq_right (le_of_lt hlt_p),
      hpre_sub.2, ← List.take_add, Nat.add_sub_of_le (le_of_lt hlt_p)]

/-- Structural log invariant relative to a per-term leader log map `leaderLog`. -/
structure GoodLog {V : Type*} (leaderLog : ℕ → Option (List (LogEntry V)))
    (l : List (LogEntry V)) : Prop where
  /-- Every entry stored in `l` carries a strictly positive term. -/
  pos : ∀ i e, logEntry? l i = some e → 0 < e.term
  /-- Terms in `l` are non-decreasing with 1-based index. -/
  mono : ∀ i j, 1 ≤ i → i ≤ j → j ≤ l.length → logTerm l i ≤ logTerm l j
  /-- Every entry at index `i` with term `e.term` witnesses agreement with that term's leader log
  through index `i`. -/
  term_prefix : ∀ i e, logEntry? l i = some e →
    ∃ L, leaderLog e.term = some L ∧ i ≤ L.length ∧ l.take i = L.take i

/-- Two `GoodLog`s sharing the same term at 1-based index `i` agree on their entire prefix up
through `i`. -/
theorem GoodLog.logMatching {V : Type*} {ll : ℕ → Option (List (LogEntry V))}
    {l₁ l₂ : List (LogEntry V)} (hg₁ : GoodLog ll l₁) (hg₂ : GoodLog ll l₂)
    {i : ℕ} {e₁ e₂ : LogEntry V}
    (h₁ : logEntry? l₁ i = some e₁) (h₂ : logEntry? l₂ i = some e₂) (ht : e₁.term = e₂.term) :
    l₁.take i = l₂.take i := by
  obtain ⟨L₁, hL₁, _, ht₁⟩ := hg₁.term_prefix i e₁ h₁
  obtain ⟨L₂, hL₂, _, ht₂⟩ := hg₂.term_prefix i e₂ h₂
  rw [ht] at hL₁
  have : L₁ = L₂ := Option.some.inj (hL₁.symm.trans hL₂)
  rw [ht₁, this, ht₂]

/-- Taking any prefix preserves `GoodLog`. -/
theorem GoodLog.take {V : Type*} {ll : ℕ → Option (List (LogEntry V))}
    {l : List (LogEntry V)} (hg : GoodLog ll l) (n : ℕ) : GoodLog ll (l.take n) where
  pos i e h := hg.pos i e (by grind)
  mono i j hi hij hj := by
    have hjn : j ≤ n := by simp at hj; omega
    have hjl : j ≤ l.length := by simp at hj; omega
    have := hg.mono i j hi hij hjl
    grind
  term_prefix i e h := by
    have hle : i ≤ n := by grind
    obtain ⟨L, hL, hiL, htake⟩ := hg.term_prefix i e (by grind)
    exact ⟨L, hL, hiL, by rw [List.take_take, Nat.min_eq_left hle, htake]⟩

/-- Extending leader logs on the right preserves `GoodLog`. -/
theorem GoodLog.mono_leaderLog {V : Type*} {ll₁ ll₂ : ℕ → Option (List (LogEntry V))}
    {l : List (LogEntry V)} (hg : GoodLog ll₁ l)
    (hext : ∀ t L, ll₁ t = some L → ∃ L', ll₂ t = some L' ∧ L <+: L') : GoodLog ll₂ l where
  pos := hg.pos
  mono := hg.mono
  term_prefix i e h := by
    obtain ⟨L, hL, hiL, htake⟩ := hg.term_prefix i e h
    obtain ⟨L', hL', ⟨r, rfl⟩⟩ := hext e.term L hL
    exact ⟨L ++ r, hL', by simp; omega, by rw [htake, List.take_append_of_le_length hiL]⟩

/-- Under `GoodLog`, merging a matching `AppendEntries` slice either leaves `log` unchanged or
replaces it with `L.take (prevIdx + entries.length)`, agrees with `L` up through
`prevIdx + entries.length`, and preserves `GoodLog`. -/
theorem GoodLog.mergeLog_dichotomy {V : Type*} {ll : ℕ → Option (List (LogEntry V))}
    {log L entries : List (LogEntry V)} {prevIdx : ℕ}
    (hg_log : GoodLog ll log) (hg_L : GoodLog ll L)
    (hmatch : LogMatchAt log prevIdx (logTerm L prevIdx))
    (hlen : prevIdx + entries.length ≤ L.length)
    (hent : entries = (L.drop prevIdx).take entries.length) :
    (mergeLog log prevIdx entries = log ∨
      mergeLog log prevIdx entries = L.take (prevIdx + entries.length)) ∧
      (mergeLog log prevIdx entries).take (prevIdx + entries.length) =
        L.take (prevIdx + entries.length) ∧
      GoodLog ll (mergeLog log prevIdx entries) := by
  have hpref : log.take prevIdx = L.take prevIdx := by
    cases prevIdx with
    | zero => simp
    | succ k =>
      obtain ⟨e₁, he₁⟩ := logEntry?_isSome_of_bounds (by omega) hmatch.1
      obtain ⟨e₂, he₂⟩ := logEntry?_isSome_of_bounds (by omega) (by omega : k + 1 ≤ L.length)
      have ht : e₁.term = e₂.term := by
        have := hmatch.2
        grind
      exact hg_log.logMatching hg_L he₁ he₂ ht
  have hpt : ∀ r (h₁ : r < (log.drop prevIdx).length) (h₂ : r < entries.length),
      (log.drop prevIdx)[r].term = entries[r].term → (log.drop prevIdx)[r] = entries[r] := by
    intro r h₁ h₂ ht
    have hlog_idx : prevIdx + r < log.length := by simp at h₁; omega
    have hL_idx : prevIdx + r < L.length := by omega
    have he₁ : logEntry? log (prevIdx + r + 1) = some (log.drop prevIdx)[r] := by
      simp [List.getElem?_eq_getElem hlog_idx]
    have he₂ : logEntry? L (prevIdx + r + 1) = some entries[r] := by
      have hre : entries[r] = L[prevIdx + r] := by
        have : ((L.drop prevIdx).take entries.length)[r]'(by simp; omega) = L[prevIdx + r] := by
          simp
        exact (List.getElem_of_eq hent h₂).trans this
      simp [hre, List.getElem?_eq_getElem hL_idx]
    have htk := hg_log.logMatching hg_L he₁ he₂ ht
    have := take_eq_iff_logEntry?.mp htk (prevIdx + r + 1) (le_refl _)
    grind
  obtain ⟨hdisj, htake⟩ := mergeSuffix_dichotomy (log.drop prevIdx) entries hpt
  have hlen_take : (log.take prevIdx).length = prevIdx := by simp [hmatch.1]
  have hcomb : log.take prevIdx ++ entries = L.take (prevIdx + entries.length) := by
    conv_lhs => rw [hpref, hent]
    exact List.take_add.symm
  have hres : mergeLog log prevIdx entries = log ∨
      mergeLog log prevIdx entries = L.take (prevIdx + entries.length) :=
    hdisj.imp (fun h => by simp [mergeLog, h]) (fun h => by rw [mergeLog, h, hcomb])
  refine ⟨hres, ?_, ?_⟩
  · rw [mergeLog, List.take_append, hlen_take, Nat.add_sub_cancel_left, htake,
      List.take_take, Nat.min_eq_right (Nat.le_add_right _ _), hcomb]
  · rcases hres with h | h <;> rw [h]
    · exact hg_log
    · exact hg_L.take _

/-- Appending a fresh current-term entry preserves `GoodLog` and the term upper bound `≤ t`. -/
theorem goodLog_append_singleton {V : Type*} {ll : ℕ → Option (List (LogEntry V))}
    {L : List (LogEntry V)} {t : ℕ} {cmd : V}
    (hg : GoodLog ll L) (ht_pos : 0 < t)
    (hle : ∀ i e, logEntry? L i = some e → e.term ≤ t)
    (hLL : ll t = some (L ++ [⟨t, cmd⟩])) :
    GoodLog ll (L ++ [⟨t, cmd⟩]) ∧
      ∀ i e, logEntry? (L ++ [⟨t, cmd⟩]) i = some e → e.term ≤ t := by
  have hterm : ∀ i e, logEntry? (L ++ [⟨t, cmd⟩]) i = some e → e.term ≤ t := by
    intro i e he
    have hli : i ≤ L.length + 1 := by grind
    rcases lt_or_eq_of_le hli with hlt | rfl
    · exact hle i e (by grind)
    · grind
  refine ⟨⟨fun i e he => ?_, fun i j hi hij hj => ?_, fun i e he => ?_⟩, hterm⟩
  · have hli : i ≤ L.length + 1 := by grind
    rcases lt_or_eq_of_le hli with hlt | rfl
    · exact hg.pos i e (by grind)
    · grind
  · simp only [List.length_append, List.length_singleton] at hj
    rcases lt_or_eq_of_le hj with hlt | rfl
    · have := hg.mono i j hi hij (by omega)
      grind
    · rcases lt_or_eq_of_le hij with hilt | rfl
      · obtain ⟨e, he⟩ := logEntry?_isSome_of_bounds hi (by omega : i ≤ L.length)
        have := hle i e he
        have := logEntry?_append_singleton_last L ⟨t, cmd⟩
        grind
      · exact le_refl _
  · have hli : i ≤ L.length + 1 := by grind
    rcases lt_or_eq_of_le hli with hlt | rfl
    · obtain ⟨L₁, hL₁, hiL, htk⟩ := hg.term_prefix i e (by grind)
      exact ⟨L₁, hL₁, hiL, by rw [List.take_append_of_le_length (by omega), htk]⟩
    · have : e = ⟨t, cmd⟩ := by grind
      subst this
      exact ⟨L ++ [⟨t, cmd⟩], hLL, by simp, rfl⟩

end Cslib.Distributed.Raft
