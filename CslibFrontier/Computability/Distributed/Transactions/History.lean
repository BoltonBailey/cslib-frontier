/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import Mathlib.Data.Finset.Max

/-!
# Multi-Version Transactional Histories

This module defines the finite multi-version transactional history model used as an intermediate
formalization step toward Adya's generalized dependency-graph theory of isolation levels
([Adya1999], §3.1.2, pp. 35-36 and §3.1.4, pp. 40-43; [AdyaLiskovONeil2000], locator not
verified).

A `TxnHistory T K V` pairs:
* `events : List (TxnEvent T K V)`: a finite real-time trace of `read`, `write`, `commit`, and
  `abort` events indexed by position `ℕ`, yielding computable `Option ℕ` positions `startPos` and
  `commitPos` and the real-time precedence order `RealTimeOrder` (`commitPos t₁ < startPos t₂`),
* `verOrder : K → Version T → Version T → Prop`: a per-key strict version order (`≪`) with
  initial version `.init` minimal and total over committed writers of each key.

`TxnHistory.WellFormed` requires that no transaction emits events after committing or aborting
(which entails unique commit/abort events and mutual exclusion between committing and aborting),
that every read of `.written w` references a value written earlier by `w`, that all `.init` reads
of a key agree, and that `verOrder` is a strict order on versions that is minimal at `.init` and
total on committed writers of each key. Multiple writes by the same transaction to the same key
are permitted so that intermediate reads (`G1b`) are genuinely representable; `FinalWriteVal`
identifies a transaction's last write to a key, and `ReadYourOwnWrites` specifies intra-transaction
read-your-own-writes consistency. `WellFormed` intentionally keeps `ReadYourOwnWrites` separate so
that well-formed histories exhibiting stale or overwritten self-reads remain representable as
negative witnesses; the isolation levels (`IsReadCommitted`, `IsSnapshotIsolation`,
`IsSerializable`, `IsStrictSerializable`) and `IsS2PL` enforce `ReadYourOwnWrites`.

## Main definitions

* `Cslib.Distributed.Transactions.Version`: object version identifier (`.init` or `.written tx`).
* `Cslib.Distributed.Transactions.TxnEvent`: transactional trace event (`read`, `write`, `commit`,
  `abort`) with transaction projection `TxnEvent.tx`.
* `Cslib.Distributed.Transactions.TxnHistory`: multi-version transactional history bundling
  `events` and per-key `verOrder`.
* `Cslib.Distributed.Transactions.TxnHistory.Committed`,
  `Cslib.Distributed.Transactions.TxnHistory.Aborted`,
  `Cslib.Distributed.Transactions.TxnHistory.WritesKey`,
  `Cslib.Distributed.Transactions.TxnHistory.ReadsVersion`,
  `Cslib.Distributed.Transactions.TxnHistory.FinalWriteVal`,
  `Cslib.Distributed.Transactions.TxnHistory.ReadYourOwnWritesKey`,
  `Cslib.Distributed.Transactions.TxnHistory.ReadYourOwnWrites`: event-derived transactional
  predicates.
* `Cslib.Distributed.Transactions.TxnHistory.startPos`,
  `Cslib.Distributed.Transactions.TxnHistory.commitPos`,
  `Cslib.Distributed.Transactions.TxnHistory.RealTimeOrder`: real-time start/commit indices and
  strict non-overlapping transaction precedence.
* `Cslib.Distributed.Transactions.TxnHistory.WellFormed`: structural and version-order
  well-formedness predicate.

## Main results

* `Cslib.Distributed.Transactions.TxnHistory.WellFormed.not_committed_and_aborted`: no transaction
  both commits and aborts in a well-formed history.
* `Cslib.Distributed.Transactions.TxnHistory.WellFormed.commitPos_eq_some_iff`: exact equivalence
  between `commitPos` and `.commit` event positions.
* `Cslib.Distributed.Transactions.TxnHistory.WellFormed.commitPos_lt_of_verOrder_of_mono`:
  monotonicity converse lifting commit-order → version-order to version-order → commit-order.
* `Cslib.Distributed.Transactions.TxnHistory.startPos_le_commitPos`: every committed
  transaction starts no later than its commit position.
* `Cslib.Distributed.Transactions.TxnHistory.realTimeOrder_irrefl`,
  `Cslib.Distributed.Transactions.TxnHistory.realTimeOrder_trans`: `RealTimeOrder` is
  a strict partial order.
* `Cslib.Distributed.Transactions.TxnHistory.WritesKey.exists_finalWriteVal`,
  `Cslib.Distributed.Transactions.TxnHistory.FinalWriteVal.unique`: every writer of a key has a
  unique final written value.
* `Cslib.Distributed.Transactions.TxnHistory.ReadYourOwnWrites.of_check`: decidable checker bridge
  for intra-transaction read-your-own-writes consistency.

## References

* [A. Adya, *Weak Consistency: A Generalized Theory and Optimistic Implementations for
  Distributed Transactions*][Adya1999]
* [A. Adya, B. Liskov, P. O'Neil, *Generalized Isolation Level
  Definitions*][AdyaLiskovONeil2000]
-/

public section

namespace Cslib.Distributed.Transactions

/-! ### Versions, events, and histories -/

/-- A version identifier for a database key: either the initial state `.init` or the version
produced by transaction `tx`. -/
inductive Version (T : Type*) where
  /-- Initial database version prior to all transactions. -/
  | init
  /-- Version written by transaction `tx`. -/
  | written (tx : T)
  deriving @[expose] DecidableEq, Repr

/-- An atomic event in a multi-version transactional execution trace. -/
inductive TxnEvent (T K V : Type*) where
  /-- Transaction `tx` reads version `ver` of `key`, observing value `val`. -/
  | read (tx : T) (key : K) (ver : Version T) (val : V)
  /-- Transaction `tx` writes value `val` to `key`. -/
  | write (tx : T) (key : K) (val : V)
  /-- Transaction `tx` commits. -/
  | commit (tx : T)
  /-- Transaction `tx` aborts. -/
  | abort (tx : T)
  deriving @[expose] DecidableEq, Repr

/-- Transaction identifier that owns an event. -/
@[expose] def TxnEvent.tx {T K V : Type*} : TxnEvent T K V → T
  | .read tx _ _ _ => tx
  | .write tx _ _ => tx
  | .commit tx => tx
  | .abort tx => tx

@[simp, scoped grind =]
theorem TxnEvent.tx_read {T K V : Type*} (tx : T) (k : K) (ver : Version T) (v : V) :
    (TxnEvent.read tx k ver v).tx = tx := rfl

@[simp, scoped grind =]
theorem TxnEvent.tx_write {T K V : Type*} (tx : T) (k : K) (v : V) :
    (TxnEvent.write tx k v).tx = tx := rfl

@[simp, scoped grind =]
theorem TxnEvent.tx_commit {T K V : Type*} (tx : T) :
    (TxnEvent.commit tx : TxnEvent T K V).tx = tx := rfl

@[simp, scoped grind =]
theorem TxnEvent.tx_abort {T K V : Type*} (tx : T) :
    (TxnEvent.abort tx : TxnEvent T K V).tx = tx := rfl

/-- A multi-version transactional history consisting of a real-time event trace and a per-key
strict version order `verOrder` (`≪`). -/
structure TxnHistory (T K V : Type*) where
  /-- Real-time sequence of transaction operations. -/
  events : List (TxnEvent T K V)
  /-- Per-key strict version order (`x_i ≪ x_j`). -/
  verOrder : K → Version T → Version T → Prop

namespace TxnHistory

variable {T K V : Type*}

/-! ### Core event predicates -/

/-- Transaction `tx` commits in `H`. -/
@[expose] def Committed (H : TxnHistory T K V) (tx : T) : Prop :=
  ∃ i : ℕ, H.events[i]? = some (.commit tx)

/-- Transaction `tx` aborts in `H`. -/
@[expose] def Aborted (H : TxnHistory T K V) (tx : T) : Prop :=
  ∃ i : ℕ, H.events[i]? = some (.abort tx)

/-- Transaction `tx` writes key `k` at least once in `H`. -/
@[expose] def WritesKey (H : TxnHistory T K V) (tx : T) (k : K) : Prop :=
  ∃ (i : ℕ) (v : V), H.events[i]? = some (.write tx k v)

/-- Transaction `tx` reads version `ver` of key `k` in `H`. -/
@[expose] def ReadsVersion (H : TxnHistory T K V) (tx : T) (k : K) (ver : Version T) : Prop :=
  ∃ (i : ℕ) (v : V), H.events[i]? = some (.read tx k ver v)

/-- Value `v` is produced by transaction `tx`'s final (latest-indexed) write to key `k` in `H`. -/
@[expose] def FinalWriteVal (H : TxnHistory T K V) (tx : T) (k : K) (v : V) : Prop :=
  ∃ i : ℕ, H.events[i]? = some (.write tx k v) ∧
    ∀ (j : ℕ) (v' : V), H.events[j]? = some (.write tx k v') → j ≤ i

/-- **Per-key read-your-own-writes:** whenever a committed transaction `t` reads key `k` at
position `r` after having written `k` at an earlier position `w < r`, the read observes
`.written t` and the value written by `t`'s latest write to `k` prior to `r`. -/
@[expose] def ReadYourOwnWritesKey (H : TxnHistory T K V) (k : K) : Prop :=
  ∀ (t : T) (r w : ℕ) (ver : Version T) (v v_w : V),
    H.Committed t → H.events[r]? = some (.read t k ver v) →
    w < r → H.events[w]? = some (.write t k v_w) →
    ver = .written t ∧
      ∃ w', w ≤ w' ∧ w' < r ∧ H.events[w']? = some (.write t k v) ∧
        ∀ (w'' : ℕ) (v'' : V), w' < w'' → w'' < r → H.events[w'']? ≠ some (.write t k v'')

/-- **Read-your-own-writes:** every key `k` satisfies `ReadYourOwnWritesKey H k`. -/
@[expose] def ReadYourOwnWrites (H : TxnHistory T K V) : Prop :=
  ∀ k : K, H.ReadYourOwnWritesKey k

/-- Any `FinalWriteVal` witness implies `WritesKey`. -/
theorem FinalWriteVal.writesKey {H : TxnHistory T K V} {tx : T} {k : K} {v : V}
    (hf : H.FinalWriteVal tx k v) : H.WritesKey tx k :=
  let ⟨i, hi, _⟩ := hf
  ⟨i, v, hi⟩

/-- The final written value of `tx` on key `k` is unique. -/
theorem FinalWriteVal.unique {H : TxnHistory T K V} {tx : T} {k : K} {v₁ v₂ : V}
    (h₁ : H.FinalWriteVal tx k v₁) (h₂ : H.FinalWriteVal tx k v₂) : v₁ = v₂ := by
  rcases h₁ with ⟨i₁, hi₁, hmax₁⟩
  rcases h₂ with ⟨i₂, hi₂, hmax₂⟩
  have heq : i₁ = i₂ := Nat.le_antisymm (hmax₂ i₁ v₁ hi₁) (hmax₁ i₂ v₂ hi₂)
  subst heq
  rw [hi₁] at hi₂
  exact (TxnEvent.write.inj (Option.some.inj hi₂)).2.2

/-- Every transaction that writes key `k` has a final written value on `k`. -/
theorem WritesKey.exists_finalWriteVal {H : TxnHistory T K V} {tx : T} {k : K}
    (hw : H.WritesKey tx k) : ∃ v, H.FinalWriteVal tx k v := by
  classical
  let s : Finset ℕ :=
    (Finset.range H.events.length).filter fun i => ∃ v, H.events[i]? = some (TxnEvent.write tx k v)
  rcases hw with ⟨i₀, v₀, hi₀⟩
  have hi₀_lt : i₀ < H.events.length := by
    by_contra h
    rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hi₀
    cases hi₀
  have hne : s.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi₀_lt, v₀, hi₀⟩⟩
  obtain ⟨m, hm, hmax⟩ := s.exists_max_image id hne
  obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hm).2
  refine ⟨v, m, hv, fun j v' hj => ?_⟩
  have hj_lt : j < H.events.length := by
    by_contra h
    rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hj
    cases hj
  exact hmax j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, v', hj⟩)

/-! ### Real-time positions and precedence -/

/-- Position in `H.events` of the first event belonging to `tx`, or `none` if `tx` has no
events in `H`. -/
@[expose] def startPos [DecidableEq T] (H : TxnHistory T K V) (tx : T) : Option ℕ :=
  H.events.findIdx? (fun e => decide (e.tx = tx))

/-- Position in `H.events` of the `.commit tx` event, or `none` if `tx` does not commit. -/
@[expose] def commitPos [DecidableEq T] (H : TxnHistory T K V) (tx : T) : Option ℕ :=
  H.events.findIdx? (fun e => match e with | .commit t => decide (t = tx) | _ => false)

/-- **Real-time precedence** (`t₁ <_RT t₂`): transaction `t₁` commits strictly before transaction
`t₂` starts. -/
@[expose] def RealTimeOrder [DecidableEq T] (H : TxnHistory T K V) (t₁ t₂ : T) : Prop :=
  ∃ c₁ s₂, H.commitPos t₁ = some c₁ ∧ H.startPos t₂ = some s₂ ∧ c₁ < s₂

/-- Exact characterization of `startPos H tx = some s`. -/
@[scoped grind =]
theorem startPos_eq_some_iff [DecidableEq T] {H : TxnHistory T K V} {tx : T} {s : ℕ} :
    H.startPos tx = some s ↔
      (∃ e, H.events[s]? = some e ∧ e.tx = tx) ∧
      ∀ j < s, ∀ e, H.events[j]? = some e → e.tx ≠ tx := by
  unfold startPos
  rw [List.findIdx?_eq_some_iff_getElem]
  constructor
  · rintro ⟨hs, hsat, hprev⟩
    refine ⟨⟨H.events[s], List.getElem?_eq_getElem hs, of_decide_eq_true hsat⟩, ?_⟩
    intro j hj e he
    have hj_lt : j < H.events.length := Nat.lt_trans hj hs
    rw [List.getElem?_eq_getElem hj_lt, Option.some.injEq] at he
    subst he
    exact fun heq => hprev j hj (decide_eq_true heq)
  · rintro ⟨⟨e, he, hetx⟩, hprev⟩
    have hs : s < H.events.length := by
      by_contra h
      rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at he
      cases he
    refine ⟨hs, ?_, ?_⟩
    · rw [List.getElem?_eq_getElem hs, Option.some.injEq] at he
      simp [he, hetx]
    · intro j hj hsat
      exact hprev j hj H.events[j] (List.getElem?_eq_getElem (Nat.lt_trans hj hs))
        (of_decide_eq_true hsat)

/-- If `startPos H tx = some s`, then `s < H.events.length`. -/
theorem startPos_lt_length [DecidableEq T] {H : TxnHistory T K V} {tx : T} {s : ℕ}
    (hs : H.startPos tx = some s) : s < H.events.length := by
  obtain ⟨⟨e, he, _⟩, _⟩ := startPos_eq_some_iff.mp hs
  by_contra h
  rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at he
  cases he

scoped grind_pattern startPos_lt_length => H.startPos tx, some s

/-- Every event of `tx` occurs at or after `startPos H tx`. -/
theorem startPos_le_of_getElem? [DecidableEq T] {H : TxnHistory T K V} {tx : T} {s i : ℕ}
    {e : TxnEvent T K V} (hs : H.startPos tx = some s) (hi : H.events[i]? = some e)
    (hetx : e.tx = tx) : s ≤ i := by
  by_contra h
  exact (startPos_eq_some_iff.mp hs).2 i (Nat.lt_of_not_ge h) e hi hetx

/-- If `tx` has an event in `H.events`, then `startPos H tx` is `some s` with `s ≤ i`. -/
theorem exists_startPos_of_getElem? [DecidableEq T] {H : TxnHistory T K V} {tx : T} {i : ℕ}
    {e : TxnEvent T K V} (hi : H.events[i]? = some e) (hetx : e.tx = tx) :
    ∃ s, H.startPos tx = some s ∧ s ≤ i := by
  have hne : H.startPos tx ≠ none := by
    unfold startPos
    rw [ne_eq, List.findIdx?_eq_none_iff]
    intro hall
    exact absurd (decide_eq_true hetx) (by simpa using hall e (List.mem_of_getElem? hi))
  obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp hne
  exact ⟨s, hs, startPos_le_of_getElem? hs hi hetx⟩

/-- If `commitPos H tx = some c`, then `H.events[c]? = some (TxnEvent.commit tx)`. -/
theorem getElem?_of_commitPos [DecidableEq T] {H : TxnHistory T K V} {tx : T} {c : ℕ}
    (hc : H.commitPos tx = some c) : H.events[c]? = some (TxnEvent.commit tx) := by
  unfold commitPos at hc
  obtain ⟨hc_lt, hsat, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hc
  rw [List.getElem?_eq_getElem hc_lt]
  cases he : H.events[c] with
  | read _ _ _ _ | write _ _ _ | abort _ => simp [he] at hsat
  | commit t =>
    simp only [he, decide_eq_true_eq] at hsat
    subst hsat
    rfl

/-- If `commitPos H tx = some c`, then `c < H.events.length`. -/
theorem commitPos_lt_length [DecidableEq T] {H : TxnHistory T K V} {tx : T} {c : ℕ}
    (hc : H.commitPos tx = some c) : c < H.events.length := by
  have h := getElem?_of_commitPos hc
  by_contra hle
  rw [List.getElem?_eq_none (Nat.le_of_not_lt hle)] at h
  cases h

scoped grind_pattern commitPos_lt_length => H.commitPos tx, some c

/-- `commitPos` is injective on committed transactions. -/
theorem commitPos_inj [DecidableEq T] {H : TxnHistory T K V} {t₁ t₂ : T} {c : ℕ}
    (h₁ : H.commitPos t₁ = some c) (h₂ : H.commitPos t₂ = some c) : t₁ = t₂ := by
  have e₁ := getElem?_of_commitPos h₁
  have e₂ := getElem?_of_commitPos h₂
  rw [e₁] at e₂
  exact TxnEvent.commit.inj (Option.some.inj e₂)

/-- `commitPos H tx` is `some _` iff `H.Committed tx`. -/
@[simp, scoped grind =]
theorem commitPos_isSome_iff [DecidableEq T] {H : TxnHistory T K V} {tx : T} :
    (H.commitPos tx).isSome ↔ H.Committed tx := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h
    exact ⟨c, getElem?_of_commitPos hc⟩
  · rintro ⟨i, hi⟩
    rw [Option.isSome_iff_ne_none]
    unfold commitPos
    rw [ne_eq, List.findIdx?_eq_none_iff]
    intro hall
    have hmem := hall (TxnEvent.commit tx) (List.mem_of_getElem? hi)
    simp at hmem

/-- `∃ c, H.commitPos tx = some c` iff `H.Committed tx`. -/
@[scoped grind =_]
theorem exists_commitPos_iff [DecidableEq T] {H : TxnHistory T K V} {tx : T} :
    (∃ c, H.commitPos tx = some c) ↔ H.Committed tx := by
  rw [← Option.isSome_iff_exists, commitPos_isSome_iff]

/-- Every committed transaction has a `startPos` at or before its `commitPos`. -/
theorem exists_startPos_le_commitPos [DecidableEq T] {H : TxnHistory T K V} {tx : T} {c : ℕ}
    (hc : H.commitPos tx = some c) : ∃ s, H.startPos tx = some s ∧ s ≤ c :=
  exists_startPos_of_getElem? (getElem?_of_commitPos hc) rfl

/-- Every transaction's `startPos` is at or before its `commitPos`. -/
theorem startPos_le_commitPos [DecidableEq T] {H : TxnHistory T K V} {tx : T} {s c : ℕ}
    (hs : H.startPos tx = some s) (hc : H.commitPos tx = some c) : s ≤ c :=
  startPos_le_of_getElem? hs (getElem?_of_commitPos hc) rfl

/-- `RealTimeOrder` is irreflexive. -/
theorem realTimeOrder_irrefl [DecidableEq T] (H : TxnHistory T K V) (t : T) :
    ¬ H.RealTimeOrder t t := by
  rintro ⟨c, s, hc, hs, hcs⟩
  have := startPos_le_commitPos hs hc
  omega

/-- `RealTimeOrder` is transitive. -/
theorem realTimeOrder_trans [DecidableEq T] {H : TxnHistory T K V}
    {t₁ t₂ t₃ : T} (h₁₂ : H.RealTimeOrder t₁ t₂) (h₂₃ : H.RealTimeOrder t₂ t₃) :
    H.RealTimeOrder t₁ t₃ := by
  rcases h₁₂ with ⟨c₁, s₂, hc₁, hs₂, hlt₁⟩
  rcases h₂₃ with ⟨c₂, s₃, hc₂, hs₃, hlt₂⟩
  have hle : s₂ ≤ c₂ := startPos_le_commitPos hs₂ hc₂
  exact ⟨c₁, s₃, hc₁, hs₃, by omega⟩

/-- Commit rank mapping committed transactions to their `commitPos` and uncommitted transactions
to `H.events.length`, strictly increasing along `RealTimeOrder`. -/
@[expose] def commitRank [DecidableEq T] (H : TxnHistory T K V) (tx : T) : ℕ :=
  (H.commitPos tx).getD H.events.length

/-- `commitRank` of a committed transaction equals its `commitPos`. -/
theorem commitRank_of_commitPos [DecidableEq T] {H : TxnHistory T K V} {tx : T} {c : ℕ}
    (hc : H.commitPos tx = some c) : H.commitRank tx = c := by
  simp [commitRank, hc]

scoped grind_pattern commitRank_of_commitPos => H.commitPos tx, some c

/-- `commitRank` strictly increases along `RealTimeOrder`. -/
theorem commitRank_lt_of_realTimeOrder [DecidableEq T] {H : TxnHistory T K V} {t₁ t₂ : T}
    (hrt : H.RealTimeOrder t₁ t₂) : H.commitRank t₁ < H.commitRank t₂ := by
  rcases hrt with ⟨c₁, s₂, hc₁, hs₂, hlt⟩
  rw [commitRank_of_commitPos hc₁]
  cases hc₂ : H.commitPos t₂ with
  | none =>
    simp only [commitRank, hc₂, Option.getD_none]
    exact commitPos_lt_length hc₁
  | some c₂ =>
    rw [commitRank_of_commitPos hc₂]
    have hle := startPos_le_commitPos hs₂ hc₂
    omega

/-! ### Well-formed multi-version histories -/

/-- Well-formedness of a multi-version transactional history (intermediate step toward [Adya1999],
§3.1.2, pp. 35-36):
1. No transaction emits any event strictly after committing or aborting (which entails at most one
   commit/abort per transaction and disjointness of committed and aborted transactions).
2. Every read of `.written w` references a value written earlier by `w` to the same key.
3. All `.init` reads of the same key observe the same initial value.
4. For each key `k`, `verOrder k` is irreflexive and transitive, places `.init` strictly below
   every committed write version of `k` (with nothing below `.init`), and is total on distinct
   committed writers of `k`.

`WellFormed` intentionally leaves intra-transaction `ReadYourOwnWrites` as a separate predicate
(enforced by `IsReadCommitted`, `SnapshotIsolationWitness`, `IsSerializable`,
`IsStrictSerializable`, and `IsS2PL`) so that well-formed histories violating read-your-own-writes
remain representable as negative witnesses. -/
structure WellFormed (H : TxnHistory T K V) : Prop where
  /-- No event belonging to `tx` occurs strictly after a `.commit tx` event. -/
  no_event_after_commit :
    ∀ (i j : ℕ) (tx : T) (e : TxnEvent T K V),
      H.events[i]? = some (.commit tx) → H.events[j]? = some e → e.tx = tx → j ≤ i
  /-- No event belonging to `tx` occurs strictly after an `.abort tx` event. -/
  no_event_after_abort :
    ∀ (i j : ℕ) (tx : T) (e : TxnEvent T K V),
      H.events[i]? = some (.abort tx) → H.events[j]? = some e → e.tx = tx → j ≤ i
  /-- Every read of `.written w` reads a value written earlier by `w` to that key. -/
  read_written_valid :
    ∀ (i : ℕ) (tx : T) (k : K) (w : T) (v : V),
      H.events[i]? = some (.read tx k (.written w) v) →
      ∃ j : ℕ, j < i ∧ H.events[j]? = some (.write w k v)
  /-- All `.init` reads of the same key return the same value. -/
  read_init_consistent :
    ∀ (i j : ℕ) (t₁ t₂ : T) (k : K) (v₁ v₂ : V),
      H.events[i]? = some (.read t₁ k .init v₁) →
      H.events[j]? = some (.read t₂ k .init v₂) → v₁ = v₂
  /-- Per-key version order is irreflexive. -/
  verOrder_irrefl : ∀ k v, ¬ H.verOrder k v v
  /-- Per-key version order is transitive. -/
  verOrder_trans : ∀ k u v w, H.verOrder k u v → H.verOrder k v w → H.verOrder k u w
  /-- `.init` precedes every committed writer's version of `k`. -/
  verOrder_init_lt : ∀ k tx, H.Committed tx → H.WritesKey tx k → H.verOrder k .init (.written tx)
  /-- No version precedes `.init`. -/
  verOrder_not_lt_init : ∀ k v, ¬ H.verOrder k v .init
  /-- Per-key version order is total on distinct committed writers of `k`. -/
  verOrder_total :
    ∀ k t₁ t₂, H.Committed t₁ → H.WritesKey t₁ k → H.Committed t₂ → H.WritesKey t₂ k →
      t₁ ≠ t₂ → H.verOrder k (.written t₁) (.written t₂) ∨ H.verOrder k (.written t₂) (.written t₁)

namespace WellFormed

/-- A transaction commits at most once in a well-formed history. -/
theorem commit_unique {H : TxnHistory T K V} (hwf : H.WellFormed) {i j : ℕ} {tx : T}
    (hi : H.events[i]? = some (TxnEvent.commit tx))
    (hj : H.events[j]? = some (TxnEvent.commit tx)) : i = j :=
  Nat.le_antisymm (hwf.no_event_after_commit j i tx (.commit tx) hj hi rfl)
    (hwf.no_event_after_commit i j tx (.commit tx) hi hj rfl)

/-- A transaction aborts at most once in a well-formed history. -/
theorem abort_unique {H : TxnHistory T K V} (hwf : H.WellFormed) {i j : ℕ} {tx : T}
    (hi : H.events[i]? = some (TxnEvent.abort tx))
    (hj : H.events[j]? = some (TxnEvent.abort tx)) : i = j :=
  Nat.le_antisymm (hwf.no_event_after_abort j i tx (.abort tx) hj hi rfl)
    (hwf.no_event_after_abort i j tx (.abort tx) hi hj rfl)

/-- No transaction both commits and aborts in a well-formed history. -/
theorem not_committed_and_aborted {H : TxnHistory T K V} (hwf : H.WellFormed) {tx : T}
    (hc : H.Committed tx) (ha : H.Aborted tx) : False := by
  rcases hc with ⟨i, hi⟩
  rcases ha with ⟨j, hj⟩
  have hij : i = j :=
    Nat.le_antisymm (hwf.no_event_after_abort j i tx (.commit tx) hj hi rfl)
      (hwf.no_event_after_commit i j tx (.abort tx) hi hj rfl)
  subst hij
  rw [hi] at hj
  cases hj

/-- In a well-formed history, `commitPos H tx = some c` iff `H.events[c]? = some (.commit tx)`. -/
@[scoped grind =]
theorem commitPos_eq_some_iff [DecidableEq T] {H : TxnHistory T K V} (hwf : H.WellFormed)
    {tx : T} {c : ℕ} :
    H.commitPos tx = some c ↔ H.events[c]? = some (TxnEvent.commit tx) := by
  constructor
  · exact getElem?_of_commitPos
  · intro hc
    obtain ⟨c', hc'⟩ := exists_commitPos_iff.mpr ⟨c, hc⟩
    rwa [hwf.commit_unique (getElem?_of_commitPos hc') hc] at hc'

/-- In a well-formed history, every event of `tx` occurs at or before `commitPos H tx`. -/
theorem le_commitPos_of_getElem? [DecidableEq T] {H : TxnHistory T K V} (hwf : H.WellFormed)
    {tx : T} {c i : ℕ} {e : TxnEvent T K V} (hc : H.commitPos tx = some c)
    (hi : H.events[i]? = some e) (hetx : e.tx = tx) : i ≤ c :=
  hwf.no_event_after_commit c i tx e (getElem?_of_commitPos hc) hi hetx

/-- In a well-formed history, every non-commit event of `tx` occurs strictly before
`commitPos H tx`. -/
theorem lt_commitPos_of_ne_commit [DecidableEq T] {H : TxnHistory T K V} (hwf : H.WellFormed)
    {tx : T} {c i : ℕ} {e : TxnEvent T K V} (hc : H.commitPos tx = some c)
    (hi : H.events[i]? = some e) (hetx : e.tx = tx) (hne : e ≠ .commit tx) : i < c := by
  have hle := hwf.le_commitPos_of_getElem? hc hi hetx
  refine Nat.lt_of_le_of_ne hle fun heq => ?_
  subst heq
  rw [getElem?_of_commitPos hc] at hi
  exact hne (Option.some.inj hi).symm

/-- Reading `.written w` on `k` implies `WritesKey H w k`. -/
theorem writesKey_of_read_written {H : TxnHistory T K V} (hwf : H.WellFormed) {i : ℕ}
    {tx w : T} {k : K} {v : V} (hr : H.events[i]? = some (TxnEvent.read tx k (.written w) v)) :
    H.WritesKey w k := by
  obtain ⟨j, _, hj⟩ := hwf.read_written_valid i tx k w v hr
  exact ⟨j, v, hj⟩

/-- `verOrder` is asymmetric in a well-formed history. -/
theorem verOrder_asymm {H : TxnHistory T K V} (hwf : H.WellFormed) {k : K} {u v : Version T}
    (huv : H.verOrder k u v) : ¬ H.verOrder k v u :=
  fun hvu => hwf.verOrder_irrefl k u (hwf.verOrder_trans k u v u huv hvu)

/-- If commit order implies per-key version order on committed writers, then conversely per-key
version order on committed writers implies strict commit order. -/
theorem commitPos_lt_of_verOrder_of_mono [DecidableEq T] {H : TxnHistory T K V}
    (hwf : H.WellFormed) {k : K} {t₁ t₂ : T} {c₁ c₂ : ℕ}
    (hc₁ : H.commitPos t₁ = some c₁) (hc₂ : H.commitPos t₂ = some c₂)
    (hmono : c₂ < c₁ → H.verOrder k (.written t₂) (.written t₁))
    (hord : H.verOrder k (.written t₁) (.written t₂)) : c₁ < c₂ := by
  rcases Nat.lt_trichotomy c₁ c₂ with hlt | heq | hgt
  · exact hlt
  · subst heq
    have : t₁ = t₂ := commitPos_inj hc₁ hc₂
    subst this
    exact (hwf.verOrder_irrefl k (.written t₁) hord).elim
  · exact (hwf.verOrder_asymm hord (hmono hgt)).elim

end WellFormed

/-! ### Decidable finite-trace well-formedness checker -/

/-- Canonical rank on `Version (Fin n)`: `.init ↦ 0` and `.written t ↦ t.val + 1`. -/
@[expose] def finVerRank {n : ℕ} : Version (Fin n) → ℕ
  | .init => 0
  | .written t => t.val + 1

/-- Canonical per-key strict total version order on `Version (Fin n)` induced by `finVerRank`. -/
@[expose] def finVerOrder {n : ℕ} (_ : K) (u v : Version (Fin n)) : Prop :=
  finVerRank u < finVerRank v

/-- Decidable Boolean checker for the four trace well-formedness invariants on a finite event
list `ev`. -/
@[expose] def checkTraceWF [DecidableEq T] [DecidableEq K] [DecidableEq V]
    (ev : List (TxnEvent T K V)) : Bool :=
  (List.range ev.length).all fun i =>
    match ev[i]? with
    | some (.commit tx) =>
      (List.range ev.length).all fun j =>
        match ev[j]? with
        | some e => if e.tx == tx then decide (j ≤ i) else true
        | none => true
    | some (.abort tx) =>
      (List.range ev.length).all fun j =>
        match ev[j]? with
        | some e => if e.tx == tx then decide (j ≤ i) else true
        | none => true
    | some (.read _ k (.written w) v) =>
      (List.range i).any fun j => ev[j]? == some (.write w k v)
    | some (.read _ k .init v₁) =>
      (List.range ev.length).all fun j =>
        match ev[j]? with
        | some (.read _ k' .init v₂) => if k' == k then v₁ == v₂ else true
        | _ => true
    | _ => true

/-- Any finite `Fin n`-indexed trace passing `checkTraceWF` paired with `finVerOrder` is
`WellFormed`. -/
theorem WellFormed.of_checkTraceWF_fin {n : ℕ} [DecidableEq K] [DecidableEq V]
    {ev : List (TxnEvent (Fin n) K V)} (hchk : checkTraceWF ev = true) :
    (TxnHistory.mk ev finVerOrder).WellFormed := by
  have hall := List.all_eq_true.mp hchk
  refine ⟨?_, ?_, ?_, ?_, fun _ _ => Nat.lt_irrefl _, fun _ _ _ _ => Nat.lt_trans,
    fun _ _ _ _ => Nat.zero_lt_succ _, fun _ _ => Nat.not_lt_zero _, ?_⟩
  · intro i j tx e hi hj htx
    have hi' := hall i (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hi).1)
    simp only [hi] at hi'
    have hj' := List.all_eq_true.mp hi' j (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hj).1)
    simp only [hj, htx, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hj'
    exact hj'
  · intro i j tx e hi hj htx
    have hi' := hall i (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hi).1)
    simp only [hi] at hi'
    have hj' := List.all_eq_true.mp hi' j (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hj).1)
    simp only [hj, htx, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hj'
    exact hj'
  · intro i tx k w v hi
    have hi' := hall i (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hi).1)
    simp only [hi] at hi'
    obtain ⟨j, hjmem, hjeq⟩ := List.any_eq_true.mp hi'
    exact ⟨j, List.mem_range.mp hjmem, eq_of_beq hjeq⟩
  · intro i j t₁ t₂ k v₁ v₂ hi hj
    have hi' := hall i (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hi).1)
    simp only [hi] at hi'
    have hj' := List.all_eq_true.mp hi' j (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hj).1)
    simp only [hj, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hj'
    exact hj'
  · intro _ t₁ t₂ _ _ _ _ hne
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact Or.inl (Nat.succ_lt_succ h)
    · exact Or.inr (Nat.succ_lt_succ h)

/-- Decidable Boolean checker for intra-transaction `ReadYourOwnWrites` on a finite event list. -/
@[expose] def checkReadYourOwnWrites [DecidableEq T] [DecidableEq K] [DecidableEq V]
    (ev : List (TxnEvent T K V)) : Bool :=
  (List.range ev.length).all fun r =>
    match ev[r]? with
    | some (.read t k ver v) =>
      (List.range r).all fun w =>
        match ev[w]? with
        | some (.write tw kw _) =>
          if tw == t && kw == k then
            decide (ver = .written t) &&
            (List.range r).any fun w' =>
              decide (w ≤ w') && (ev[w']? == some (.write t k v)) &&
              (List.range r).all fun w'' =>
                if w' < w'' then
                  match ev[w'']? with
                  | some (.write tw'' kw'' _) => !(tw'' == t && kw'' == k)
                  | _ => true
                else true
          else true
        | _ => true
    | _ => true

/-- Any finite trace passing `checkReadYourOwnWrites` satisfies `ReadYourOwnWrites`. -/
theorem ReadYourOwnWrites.of_check [DecidableEq T] [DecidableEq K] [DecidableEq V]
    {H : TxnHistory T K V} (hchk : checkReadYourOwnWrites H.events = true) :
    H.ReadYourOwnWrites := by
  intro k t r w ver v v_w _ hr hwr hw
  have hr' := List.all_eq_true.mp hchk r (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hr).1)
  simp only [hr] at hr'
  have hw' := List.all_eq_true.mp hr' w (List.mem_range.mpr hwr)
  simp only [hw, beq_self_eq_true, Bool.and_self, ↓reduceIte, Bool.and_eq_true,
    decide_eq_true_eq] at hw'
  obtain ⟨w', hw'_mem, hw'_cond⟩ := List.any_eq_true.mp hw'.2
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw'_cond
  refine ⟨hw'.1, w', hw'_cond.1.1, List.mem_range.mp hw'_mem, hw'_cond.1.2,
    fun w'' v'' hw'lt hw''lt hev => ?_⟩
  have hm := List.all_eq_true.mp hw'_cond.2 w'' (List.mem_range.mpr hw''lt)
  simp only [hw'lt, ↓reduceIte, hev, beq_self_eq_true, Bool.and_self, Bool.not_true,
    Bool.false_eq_true] at hm

end TxnHistory

end Cslib.Distributed.Transactions
