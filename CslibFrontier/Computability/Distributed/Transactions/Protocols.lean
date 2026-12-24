/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Transactions.AdyaDSG
public import CslibFrontier.Computability.Distributed.AtomicCommit.TwoPhaseCommit.Defs
import CslibFrontier.Computability.Distributed.AtomicCommit.TwoPhaseCommit.Correctness
import CslibFrontier.Foundations.Relation.Acyclic
import Mathlib.Data.Finset.Max

/-!
# Snapshot Isolation Dangerous-Structure Corollary, Strong Strict 2PL, and Fail-Stop 2PC + S2PL

This module provides intermediate formalization steps (pending primary-source verification for the
cited concurrency-control papers; locators not verified for [FeketeEtAl2005],
[CahillRohmFekete2009], and the locking sections of [Gray1978]) built on the item-level Adya DSG
hierarchy (`CslibFrontier.Computability.Distributed.Transactions.AdyaDSG`) and the fail-stop
register-state Two-Phase Commit (`2PC`) step
(`CslibFrontier.Computability.Distributed.AtomicCommit.TwoPhaseCommit`, tracking #7289):

1. **Dangerous-Structure Theorem (`si_cycle_has_consecutive_rw`) & Dangerous-Structure-Freedom
   Corollary (`IsSnapshotIsolation.isSerializable_of_not_hasDangerousStructure`):**
   In any well-formed `IsSnapshotIsolation` history `H`, every direct `WWEdge` or `WREdge`
   satisfies `commitPos t₁ < snapPos t₂ ≤ commitPos t₂`, whereas every direct `RWEdge` satisfies
   `snapPos t₁ < commitPos t₂`. Taking the earliest-committing transaction `t₃` in any `DSGEdge`
   cycle forces its two incoming cycle edges to form a **dangerous structure**
   (`HasDangerousStructure H`) — two consecutive direct anti-dependency edges
   `t₁ —rw→ t₂ —rw→ t₃` with `commitPos t₃ < commitPos t₂` and `commitPos t₃ ≤ commitPos t₁`,
   which under any `SnapshotIsolationWitness` are automatically concurrent
   (`SnapshotIsolationWitness.dangerousStructure_concurrent`; intermediate step toward
   [FeketeEtAl2005] and [CahillRohmFekete2009], locators not verified). Because
   `HasDangerousStructure` includes the commit-order guard `c₃ < c₂ ∧ c₃ ≤ c₁`, strictly serial
   traces with consecutive `rw` edges do not trigger it, and any Snapshot Isolation history
   satisfying `¬ HasDangerousStructure H` is item-level Serializable
   (`IsSnapshotIsolation.isSerializable_of_not_hasDangerousStructure`). This is only the
   dangerous-structure-freedom corollary, not full Serializable Snapshot Isolation protocol
   correctness: SIREAD locks, `inConflict`/`outConflict` flags, and the runtime abort rule proving
   `¬ HasDangerousStructure H` remain unformalized.
2. **Strong Strict / Rigorous Two-Phase Locking (`IsS2PL`, `s2pl_implies_strictSerializable`):**
   `IsS2PL` models **Strong Strict / Rigorous Two-Phase Locking** (`SS2PL` / Rigorous `2PL`), in
   which *both* shared read locks and exclusive write locks are held until commit (stronger than
   classical Strict `2PL`, which only holds exclusive write locks until commit and may release
   shared read locks earlier), together with intra-transaction `ReadYourOwnWrites`, lock-handover
   version order, and committed latest-version reads (intermediate step toward locking theory in
   [Gray1978], locking sections locator not verified). Every `DSGEdge` strictly increases
   `commitPos` and respects `RealTimeOrder`, establishing item-level `IsStrictSerializable H`.
3. **Global-Commit-Coupled `2PC` + Per-Shard `SS2PL` Interface Step (`LocalShardS2PL`,
   `DistributedTwoPCS2PL`, `nonempty_distributedTwoPCS2PL_iff_isS2PL`,
   `isStrictSerializable_of_globalCommitCoupledShardSS2PL`):**
   This section is an intermediate global-commit-coupled interface step that falls short of
   interleaved multi-shard `2PC` + `SS2PL` composition (tracking #7289; not crash-recovery log
   replay and not an interleaved lock-release / `recvVerdict` composition). Over a finite shard
   type `Shard`, `DistributedTwoPCS2PL` attaches an independent static `TwoPCReachable` snapshot
   from `twoPCStart Shard` to each transaction (resetting `alive = Finset.univ` per transaction,
   leaving `H.Aborted` and `votes` uncoupled from `twoPCState`, and encoding no lock-release or
   `recvVerdict` timestamps in `H`), while five fields of `LocalShardS2PL` are
   `shardOf k = s →`-guarded copies of global `IsS2PL` against `H.commitPos` / `H.Committed` and
   the sixth directly assumes `∀ c_w, H.commitPos w = some c_w → c_w < r`. Consequently, for any
   `[Nonempty Shard]`, `Nonempty (DistributedTwoPCS2PL Shard H) ↔ IsS2PL H`
   (`nonempty_distributedTwoPCS2PL_iff_isS2PL`), and
   `isStrictSerializable_of_globalCommitCoupledShardSS2PL` factors directly through
   `DistributedTwoPCS2PL.toIsS2PL` and `s2pl_implies_strictSerializable`.

## Main definitions

* `Cslib.Distributed.Transactions.HasDangerousStructure`: existence of two consecutive direct
  anti-dependency edges `t₁ —rw→ t₂ —rw→ t₃` with commit-order guard `c₃ < c₂ ∧ c₃ ≤ c₁`.
* `Cslib.Distributed.Transactions.IsS2PL`: Strong Strict / Rigorous Two-Phase Locking protocol
  predicate on a multi-version history.
* `Cslib.Distributed.Transactions.LocalShardS2PL`: global-commit-coupled per-shard `SS2PL`
  interface predicate (not an interleaved lock-release / `recvVerdict` model) guarding global
  `IsS2PL` clauses on `shardOf k = s` and gating reads on
  `(twoPCState w).decision s = some .commit`.
* `Cslib.Distributed.Transactions.DistributedTwoPCS2PL`: global-commit-coupled interface pairing
  `LocalShardS2PL` with static per-transaction `TwoPCReachable` snapshots (not interleaved
  multi-shard `2PC` + `SS2PL` composition; logically equivalent to `IsS2PL H` when `Shard` is
  nonempty).

## Main results

* `Cslib.Distributed.Transactions.SnapshotIsolationWitness.dangerousStructure_concurrent`: every
  `HasDangerousStructure` under a `SnapshotIsolationWitness` consists of two concurrent `rw` pairs.
* `Cslib.Distributed.Transactions.si_cycle_has_consecutive_rw`: every `G2-item` cycle in a
  well-formed Snapshot Isolation history satisfies `HasDangerousStructure`.
* `IsSnapshotIsolation.isSerializable_of_not_hasDangerousStructure`: dangerous-structure-freedom
  corollary showing Snapshot Isolation with `¬ HasDangerousStructure H` implies item-level
  `IsSerializable H` (not full SSI protocol correctness).
* `Cslib.Distributed.Transactions.s2pl_implies_strictSerializable`: every well-formed `IsS2PL`
  history satisfies `IsStrictSerializable`.
* `Cslib.Distributed.Transactions.DistributedTwoPCS2PL.uniformAgreement`,
  `Cslib.Distributed.Transactions.DistributedTwoPCS2PL.not_committed_of_vote_no`: direct atomic
  commitment guarantees inherited from `Cslib.Distributed.AtomicCommit.TwoPhaseCommit`.
* `Cslib.Distributed.Transactions.nonempty_distributedTwoPCS2PL_iff_isS2PL`: exact collapse
  characterization showing `Nonempty (DistributedTwoPCS2PL Shard H) ↔ IsS2PL H` for any nonempty
  finite shard type `Shard`.
* `Cslib.Distributed.Transactions.isStrictSerializable_of_globalCommitCoupledShardSS2PL`:
  intermediate global-commit-coupled interface step deriving `IsStrictSerializable H` from
  `DistributedTwoPCS2PL Shard H` via `toIsS2PL` and `s2pl_implies_strictSerializable`.

## References

* [A. Fekete, D. Liarokapis, E. O'Neil, P. O'Neil, D. Shasha, *Making Snapshot Isolation
  Serializable*][FeketeEtAl2005]
* [M. J. Cahill, U. Röhm, A. D. Fekete, *Serializable Isolation for Snapshot
  Databases*][CahillRohmFekete2009]
* [J. Gray, *Notes on Data Base Operating Systems*][Gray1978]
-/

public section

namespace Cslib.Distributed.Transactions

open Relation Cslib.ForMathlib.Relation TxnHistory Cslib.Distributed.AtomicCommit

variable {T K V : Type*}

/-! ### 1. Snapshot Isolation Dangerous-Structure Theorem and Corollary -/

/-- A **dangerous structure** (intermediate step toward [FeketeEtAl2005] and
[CahillRohmFekete2009], locators not verified): two consecutive direct anti-dependency (`rw`) edges
`t₁ —rw→ t₂ —rw→ t₃` whose third transaction `t₃` commits strictly before `t₂` and no later than
`t₁` (`c₃ < c₂ ∧ c₃ ≤ c₁`; note `t₁ = t₃` is possible in a 2-cycle such as Write-Skew, while
strictly serial chains `c₁ < c₂ < c₃` are excluded). -/
@[expose] def HasDangerousStructure [DecidableEq T] (H : TxnHistory T K V) : Prop :=
  ∃ t₁ t₂ t₃ c₁ c₂ c₃,
    RWEdge H t₁ t₂ ∧ RWEdge H t₂ t₃ ∧
    H.commitPos t₁ = some c₁ ∧ H.commitPos t₂ = some c₂ ∧ H.commitPos t₃ = some c₃ ∧
    c₃ < c₂ ∧ c₃ ≤ c₁

/-- Under any `SnapshotIsolationWitness`, every `HasDangerousStructure` exhibits two concurrent
anti-dependency pairs: `snapPos t₁ < c₂`, `snapPos t₂ < c₁`, `snapPos t₂ < c₃`, and
`snapPos t₃ < c₂`. -/
theorem SnapshotIsolationWitness.dangerousStructure_concurrent [DecidableEq T]
    {H : TxnHistory T K V} {snapPos : T → ℕ} (hsw : SnapshotIsolationWitness H snapPos)
    (hwf : H.WellFormed) (hd : HasDangerousStructure H) :
    ∃ t₁ t₂ t₃ c₁ c₂ c₃,
      RWEdge H t₁ t₂ ∧ RWEdge H t₂ t₃ ∧
      H.commitPos t₁ = some c₁ ∧ H.commitPos t₂ = some c₂ ∧ H.commitPos t₃ = some c₃ ∧
      c₃ < c₂ ∧ c₃ ≤ c₁ ∧
      snapPos t₁ < c₂ ∧ snapPos t₂ < c₁ ∧ snapPos t₂ < c₃ ∧ snapPos t₃ < c₂ := by
  obtain ⟨t₁, t₂, t₃, c₁, c₂, c₃, h₁₂, h₂₃, hc₁, hc₂, hc₃, hlt₃₂, hle₃₁⟩ := hd
  obtain ⟨c₂', hc₂', hsnap₁⟩ := hsw.snapPos_lt_commitPos_of_rw hwf h₁₂
  obtain ⟨c₃', hc₃', hsnap₂⟩ := hsw.snapPos_lt_commitPos_of_rw hwf h₂₃
  rw [hc₂, Option.some.injEq] at hc₂'
  rw [hc₃, Option.some.injEq] at hc₃'
  have hsnap₃ : snapPos t₃ ≤ c₃ := hsw.snap_le_commit hwf hc₃
  exact ⟨t₁, t₂, t₃, c₁, c₂, c₃, h₁₂, h₂₃, hc₁, hc₂, hc₃, hlt₃₂, hle₃₁,
    by omega, by omega, by omega, by omega⟩

/-- In any nonempty closed chain `(c : Cycle α).Chain r`, every element `x ∈ c` has a predecessor
`y ∈ c` with `r y x`. -/
private theorem exists_pred_of_cycle_chain {α : Type*} {r : α → α → Prop}
    {c : List α} (hch : (c : Cycle α).Chain r) {x : α} (hx : x ∈ c) :
    ∃ y ∈ c, r y x := by
  cases c with
  | nil => cases hx
  | cons a l =>
    have hchain : ((a :: l) ++ [a]).IsChain r := by
      rw [List.cons_append]
      rwa [Cycle.chain_coe_cons] at hch
    have hget := List.isChain_iff_getElem.mp hchain
    rcases List.mem_cons.mp hx with hxa | hxl
    · subst hxa
      have hlen : l.length < (x :: l).length := by simp
      have hlen2 : l.length + 1 < ((x :: l) ++ [x]).length := by simp
      refine ⟨(x :: l)[l.length]'hlen, List.getElem_mem _, ?_⟩
      have hrel := hget l.length hlen2
      have hl1 : ((x :: l) ++ [x])[l.length]'(Nat.lt_of_succ_lt hlen2) = (x :: l)[l.length]'hlen :=
        List.getElem_append_left hlen
      have hl2 : ((x :: l) ++ [x])[l.length + 1]'hlen2 = x := by simp
      rwa [hl1, hl2] at hrel
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hxl
      have hk1 : k < (a :: l).length := Nat.lt_succ_of_lt hk
      have hk2 : k + 1 < ((a :: l) ++ [a]).length := by
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      refine ⟨(a :: l)[k]'hk1, List.getElem_mem _, ?_⟩
      have hrel := hget k hk2
      have hl1 : ((a :: l) ++ [a])[k]'(Nat.lt_of_succ_lt hk2) = (a :: l)[k]'hk1 :=
        List.getElem_append_left hk1
      have hl2 : ((a :: l) ++ [a])[k + 1]'hk2 = l[k] := by
        rw [List.getElem_append_left (Nat.succ_lt_succ hk)]
        rfl
      rwa [hl1, hl2] at hrel

/-- **Dangerous-Structure Theorem** (intermediate step toward [FeketeEtAl2005] and
[CahillRohmFekete2009], locators not verified): any `G2-item` cycle (equivalently any `DSGEdge`
cycle, since Snapshot Isolation forbids `G1c`) in a well-formed `IsSnapshotIsolation` history
satisfies `HasDangerousStructure H` — two consecutive direct anti-dependency edges
`t₁ —rw→ t₂ —rw→ t₃` whose third transaction `t₃` commits strictly before `t₂` and no later than
`t₁`. -/
theorem si_cycle_has_consecutive_rw [DecidableEq T] {H : TxnHistory T K V}
    (hwf : H.WellFormed) (hsi : IsSnapshotIsolation H) (hcyc : HasG2Item H) :
    HasDangerousStructure H := by
  rcases hsi with ⟨snapPos, hsw⟩
  obtain ⟨t₀, ht₀⟩ := hcyc.exists_dsgCycle
  obtain ⟨c, ht₀c, hch⟩ := exists_cycle_chain_of_transGen ht₀
  have hS_ne : c.toFinset.Nonempty := ⟨t₀, List.mem_toFinset.mpr ht₀c⟩
  obtain ⟨t₃, ht₃S, hmin⟩ := c.toFinset.exists_min_image H.commitRank hS_ne
  have ht₃ : t₃ ∈ c := List.mem_toFinset.mp ht₃S
  obtain ⟨t₂, ht₂, h₂₃⟩ := exists_pred_of_cycle_chain hch ht₃
  obtain ⟨t₁, ht₁, h₁₂⟩ := exists_pred_of_cycle_chain hch ht₂
  obtain ⟨c₁, hc₁⟩ := exists_commitPos_iff.mpr h₁₂.committed_and_ne.1
  obtain ⟨hcom₂, hcom₃, hne₂₃⟩ := h₂₃.committed_and_ne
  obtain ⟨c₂, hc₂⟩ := exists_commitPos_iff.mpr hcom₂
  obtain ⟨c₃, hc₃⟩ := exists_commitPos_iff.mpr hcom₃
  have hle₂ : c₃ ≤ c₂ := by
    simpa [commitRank_of_commitPos hc₃, commitRank_of_commitPos hc₂] using
      hmin t₂ (List.mem_toFinset.mpr ht₂)
  have hle₁ : c₃ ≤ c₁ := by
    simpa [commitRank_of_commitPos hc₃, commitRank_of_commitPos hc₁] using
      hmin t₁ (List.mem_toFinset.mpr ht₁)
  have hrw₂₃ : RWEdge H t₂ t₃ := by
    rcases dsgEdge_iff_ww_wr_or_rw.mp h₂₃ with hww_wr | hrw
    · obtain ⟨c₂', c₃', hc₂', hc₃', hlt⟩ := hsw.commitPos_lt_commitPos_of_ww_wr hwf hww_wr
      rw [hc₂, Option.some.injEq] at hc₂'
      rw [hc₃, Option.some.injEq] at hc₃'
      omega
    · exact hrw
  have hlt₃₂ : c₃ < c₂ := Nat.lt_of_le_of_ne hle₂ fun heq =>
    hne₂₃ (commitPos_inj hc₂ (heq ▸ hc₃))
  obtain ⟨c₃', hc₃', hsnap₂⟩ := hsw.snapPos_lt_commitPos_of_rw hwf hrw₂₃
  rw [hc₃, Option.some.injEq] at hc₃'
  have hrw₁₂ : RWEdge H t₁ t₂ := by
    rcases dsgEdge_iff_ww_wr_or_rw.mp h₁₂ with hww_wr | hrw
    · obtain ⟨c₁', _, hc₁', _, hlt, _⟩ := hsw.commitPos_lt_snapPos_of_ww_wr hwf hww_wr
      rw [hc₁, Option.some.injEq] at hc₁'
      omega
    · exact hrw
  exact ⟨t₁, t₂, t₃, c₁, c₂, c₃, hrw₁₂, hrw₂₃, hc₁, hc₂, hc₃, hlt₃₂, hle₁⟩

/-- **Dangerous-Structure-Freedom Corollary** (not full Serializable Snapshot Isolation protocol
correctness, since SIREAD locks, `inConflict`/`outConflict` flags, and the runtime abort rule
proving `¬ HasDangerousStructure H` remain unformalized; intermediate step toward
[CahillRohmFekete2009] and [FeketeEtAl2005], locators not verified): any well-formed Snapshot
Isolation history with no dangerous structure (`¬ HasDangerousStructure H`) is item-level
Serializable. -/
theorem IsSnapshotIsolation.isSerializable_of_not_hasDangerousStructure [DecidableEq T]
    {H : TxnHistory T K V} (hsi : IsSnapshotIsolation H) (hwf : H.WellFormed)
    (hno : ¬ HasDangerousStructure H) : IsSerializable H := by
  have ⟨hryow, hno1a, hnoUnc, hno1b, hno1c⟩ := hsi.toReadCommitted hwf
  exact ⟨hryow, hno1a, hnoUnc, hno1b, hno1c,
    fun hcyc => hno (si_cycle_has_consecutive_rw hwf hsi hcyc)⟩

/-! ### 2. Strong Strict / Rigorous Two-Phase Locking (`IsS2PL`) -/

/-- **Strong Strict / Rigorous Two-Phase Locking (`SS2PL` / Rigorous `2PL`)** (intermediate step
toward locking theory in [Gray1978], locking sections locator not verified): transactions acquire
shared read locks before reads and exclusive write locks before writes and hold *both* read and
write locks until commit (stronger than classical Strict `2PL`, which only holds exclusive write
locks until commit):
* distinct committed writers of key `k` have disjoint `[writePos, commitPos]` lock intervals,
* distinct committed readers and writers of key `k` have disjoint `[readPos, commitPos]` and
  `[writePos, commitPos]` lock intervals,
* committed transactions satisfy intra-transaction `ReadYourOwnWrites`,
* per-key version order respects exclusive-lock handover (`c₁ < w₂ → .written t₁ ≪ .written t₂`),
* every non-self read by a committed transaction sees a committed writer whose commit occurred
  strictly before the read with its final write value, and observes the latest committed version
  of `k` prior to the read. -/
structure IsS2PL [DecidableEq T] (H : TxnHistory T K V) : Prop where
  /-- Exclusive write locks are mutually exclusive until commit. -/
  ww_lock_disjoint :
    ∀ (k : K) (t₁ t₂ : T) (w₁ w₂ : ℕ) (v₁ v₂ : V) (c₁ c₂ : ℕ),
      t₁ ≠ t₂ →
      H.events[w₁]? = some (.write t₁ k v₁) → H.events[w₂]? = some (.write t₂ k v₂) →
      H.commitPos t₁ = some c₁ → H.commitPos t₂ = some c₂ →
      c₁ < w₂ ∨ c₂ < w₁
  /-- Shared read locks and exclusive write locks are mutually exclusive until commit. -/
  rw_lock_disjoint :
    ∀ (k : K) (t₁ t₂ : T) (r₁ w₂ : ℕ) (ver : Version T) (v₁ v₂ : V) (c₁ c₂ : ℕ),
      t₁ ≠ t₂ →
      H.events[r₁]? = some (.read t₁ k ver v₁) → H.events[w₂]? = some (.write t₂ k v₂) →
      H.commitPos t₁ = some c₁ → H.commitPos t₂ = some c₂ →
      c₁ < w₂ ∨ c₂ < r₁
  /-- Intra-transaction read-your-own-writes consistency. -/
  read_own_write : H.ReadYourOwnWrites
  /-- Version order respects exclusive write-lock handover. -/
  verOrder_of_lock_handover :
    ∀ (k : K) (t₁ t₂ : T) (w₂ : ℕ) (v₂ : V) (c₁ : ℕ),
      H.WritesKey t₁ k → H.commitPos t₁ = some c₁ →
      H.events[w₂]? = some (.write t₂ k v₂) → H.Committed t₂ →
      c₁ < w₂ → H.verOrder k (.written t₁) (.written t₂)
  /-- Non-self reads by committed transactions observe a writer committed strictly before the read
  with its final value (no dirty or intermediate reads). -/
  read_from_committed :
    ∀ (t : T) (r : ℕ) (k : K) (w : T) (v : V),
      H.Committed t → H.events[r]? = some (.read t k (.written w) v) → w ≠ t →
      ∃ c_w, H.commitPos w = some c_w ∧ c_w < r ∧ H.FinalWriteVal w k v
  /-- Non-self reads observe the latest version of `k` committed strictly before the read. -/
  read_latest :
    ∀ (t : T) (r : ℕ) (k : K) (ver : Version T) (v : V) (w : T) (c_w : ℕ),
      H.Committed t → H.events[r]? = some (.read t k ver v) → ver ≠ .written t →
      H.WritesKey w k → H.commitPos w = some c_w → c_w < r →
      ¬ H.verOrder k ver (.written w)

namespace IsS2PL

variable [DecidableEq T] {H : TxnHistory T K V}

/-- Under `IsS2PL`, commit order implies per-key version order on committed writers. -/
theorem verOrder_of_commitPos_lt (hs2pl : IsS2PL H) (hwf : H.WellFormed)
    {k : K} {t₁ t₂ : T} {c₁ c₂ : ℕ}
    (hw₁ : H.WritesKey t₁ k) (hw₂ : H.WritesKey t₂ k)
    (hc₁ : H.commitPos t₁ = some c₁) (hc₂ : H.commitPos t₂ = some c₂)
    (hlt : c₁ < c₂) : H.verOrder k (.written t₁) (.written t₂) := by
  have hne : t₁ ≠ t₂ := fun h => by
    subst h
    rw [hc₁, Option.some.injEq] at hc₂
    omega
  rcases hw₁ with ⟨w₁, v₁, hw₁'⟩
  rcases hw₂ with ⟨w₂, v₂, hw₂'⟩
  have hle₁ : w₁ ≤ c₁ := hwf.le_commitPos_of_getElem? hc₁ hw₁' rfl
  rcases hs2pl.ww_lock_disjoint k t₁ t₂ w₁ w₂ v₁ v₂ c₁ c₂ hne hw₁' hw₂' hc₁ hc₂ with h | h
  · exact hs2pl.verOrder_of_lock_handover k t₁ t₂ w₂ v₂ c₁ ⟨w₁, v₁, hw₁'⟩ hc₁ hw₂'
      (exists_commitPos_iff.mp ⟨c₂, hc₂⟩) h
  · omega

/-- Under `IsS2PL`, per-key version order on committed writers implies commit order. -/
theorem commitPos_lt_of_verOrder (hs2pl : IsS2PL H) (hwf : H.WellFormed)
    {k : K} {t₁ t₂ : T} {c₁ c₂ : ℕ}
    (hw₁ : H.WritesKey t₁ k) (hw₂ : H.WritesKey t₂ k)
    (hc₁ : H.commitPos t₁ = some c₁) (hc₂ : H.commitPos t₂ = some c₂)
    (hord : H.verOrder k (.written t₁) (.written t₂)) : c₁ < c₂ :=
  hwf.commitPos_lt_of_verOrder_of_mono hc₁ hc₂
    (hs2pl.verOrder_of_commitPos_lt hwf hw₂ hw₁ hc₂ hc₁) hord

/-- Under `IsS2PL`, every `DSGEdge H t₁ t₂` strictly increases `commitPos`. -/
theorem commitPos_lt_of_dsgEdge (hs2pl : IsS2PL H) (hwf : H.WellFormed)
    {t₁ t₂ : T} (he : DSGEdge H t₁ t₂) :
    ∃ c₁ c₂, H.commitPos t₁ = some c₁ ∧ H.commitPos t₂ = some c₂ ∧ c₁ < c₂ := by
  rcases he with ⟨hcom₁, hcom₂, _, k, hw₁, hw₂, himm⟩ |
      ⟨_, hcom₂, hne, k, _, r, v, hr⟩ |
      ⟨hcom₁, hcom₂, hne, k, ver, ⟨r₁, v₁, hr₁⟩, ⟨w₂, v₂, hw₂⟩, himm⟩
  · obtain ⟨c₁, hc₁⟩ := exists_commitPos_iff.mpr hcom₁
    obtain ⟨c₂, hc₂⟩ := exists_commitPos_iff.mpr hcom₂
    exact ⟨c₁, c₂, hc₁, hc₂, hs2pl.commitPos_lt_of_verOrder hwf hw₁ hw₂ hc₁ hc₂ himm.1⟩
  · obtain ⟨c₁, hc₁, hlt, _⟩ := hs2pl.read_from_committed t₂ r k t₁ v hcom₂ hr hne
    obtain ⟨c₂, hc₂⟩ := exists_commitPos_iff.mpr hcom₂
    have hle : r ≤ c₂ := hwf.le_commitPos_of_getElem? hc₂ hr rfl
    exact ⟨c₁, c₂, hc₁, hc₂, by omega⟩
  · obtain ⟨c₁, hc₁⟩ := exists_commitPos_iff.mpr hcom₁
    obtain ⟨c₂, hc₂⟩ := exists_commitPos_iff.mpr hcom₂
    refine ⟨c₁, c₂, hc₁, hc₂, ?_⟩
    by_cases hself : ver = .written t₁
    · subst hself
      exact hs2pl.commitPos_lt_of_verOrder hwf (hwf.writesKey_of_read_written hr₁)
        ⟨w₂, v₂, hw₂⟩ hc₁ hc₂ himm.1
    · rcases hs2pl.rw_lock_disjoint k t₁ t₂ r₁ w₂ ver v₁ v₂ c₁ c₂ hne hr₁ hw₂ hc₁ hc₂ with h | h
      · have hle : w₂ ≤ c₂ := hwf.le_commitPos_of_getElem? hc₂ hw₂ rfl
        omega
      · exact (hs2pl.read_latest t₁ r₁ k ver v₁ t₂ c₂ hcom₁ hr₁ hself ⟨w₂, v₂, hw₂⟩ hc₂ h
          himm.1).elim

end IsS2PL

/-- **Strong Strict / Rigorous `2PL` (`IsS2PL`) implies item-level Strict Serializability**
(intermediate step toward locking theory in [Gray1978], locking sections locator not verified):
in any well-formed `IsS2PL` history, `ReadYourOwnWrites` holds, `G1a`, uncommitted reads, and `G1b`
cannot occur, and `commitRank` strictly increases along every edge of `DSGEdge ∪ RealTimeOrder`. -/
theorem s2pl_implies_strictSerializable [DecidableEq T] {H : TxnHistory T K V}
    (hwf : H.WellFormed) (hs2pl : IsS2PL H) : IsStrictSerializable H := by
  have ⟨hno1a, hnoUnc, hno1b⟩ :=
    noDirtyOrIntermediateReads_of_read_from_committed hwf hs2pl.read_from_committed
  refine ⟨hs2pl.read_own_write, hno1a, hnoUnc, hno1b,
    acyclic_of_rank (f := H.commitRank) fun t₁ t₂ he => ?_⟩
  rcases he with hdsg | hrt
  · obtain ⟨c₁, c₂, hc₁, hc₂, hlt⟩ := hs2pl.commitPos_lt_of_dsgEdge hwf hdsg
    rw [commitRank_of_commitPos hc₁, commitRank_of_commitPos hc₂]
    exact hlt
  · exact commitRank_lt_of_realTimeOrder hrt

/-! ### 3. Global-Commit-Coupled `2PC` + Per-Shard `SS2PL` Interface Step -/

/-- Global-commit-coupled per-shard `SS2PL` interface predicate (an intermediate interface step
that falls short of interleaved multi-shard `2PC` + `SS2PL` composition; no lock-release or
`recvVerdict` timestamps are modeled in `H`):
* Five of the six fields (`ww_lock_disjoint`, `rw_lock_disjoint`, `local_read_own_write`,
  `verOrder_of_lock_handover`, `local_read_latest`) are `shardOf k = s →`-guarded copies of the
  corresponding global `IsS2PL` clauses evaluated directly against `H.commitPos` and `H.Committed`.
* The sixth field (`local_read_from_shard_committed`) pairs
  `(twoPCState w).decision s = some .commit` with the direct global-commit ordering hypothesis
  `∀ c_w, H.commitPos w = some c_w → c_w < r` and `H.FinalWriteVal w k v`.

Consequently, combining `LocalShardS2PL` across shards with static per-transaction `TwoPCReachable`
snapshots in `DistributedTwoPCS2PL` is logically equivalent to global `IsS2PL H` whenever `Shard`
is nonempty (`nonempty_distributedTwoPCS2PL_iff_isS2PL`). -/
structure LocalShardS2PL {Shard : Type*} [DecidableEq T] (H : TxnHistory T K V)
    (shardOf : K → Shard) (twoPCState : T → TwoPCState Shard) (s : Shard) : Prop where
  /-- Exclusive write locks on shard `s` are held until commit and mutually exclusive. -/
  ww_lock_disjoint :
    ∀ (k : K) (t₁ t₂ : T) (w₁ w₂ : ℕ) (v₁ v₂ : V) (c₁ c₂ : ℕ),
      shardOf k = s → t₁ ≠ t₂ →
      H.events[w₁]? = some (.write t₁ k v₁) → H.events[w₂]? = some (.write t₂ k v₂) →
      H.commitPos t₁ = some c₁ → H.commitPos t₂ = some c₂ →
      c₁ < w₂ ∨ c₂ < w₁
  /-- Shared read locks and exclusive write locks on shard `s` are mutually exclusive until
  commit. -/
  rw_lock_disjoint :
    ∀ (k : K) (t₁ t₂ : T) (r₁ w₂ : ℕ) (ver : Version T) (v₁ v₂ : V) (c₁ c₂ : ℕ),
      shardOf k = s → t₁ ≠ t₂ →
      H.events[r₁]? = some (.read t₁ k ver v₁) → H.events[w₂]? = some (.write t₂ k v₂) →
      H.commitPos t₁ = some c₁ → H.commitPos t₂ = some c₂ →
      c₁ < w₂ ∨ c₂ < r₁
  /-- Intra-transaction read-your-own-writes consistency on keys owned by shard `s`. -/
  local_read_own_write : ∀ k : K, shardOf k = s → H.ReadYourOwnWritesKey k
  /-- Per-key version order on shard `s` respects write-lock handover. -/
  verOrder_of_lock_handover :
    ∀ (k : K) (t₁ t₂ : T) (w₂ : ℕ) (v₂ : V) (c₁ : ℕ),
      shardOf k = s →
      H.WritesKey t₁ k → H.commitPos t₁ = some c₁ →
      H.events[w₂]? = some (.write t₂ k v₂) → H.Committed t₂ →
      c₁ < w₂ → H.verOrder k (.written t₁) (.written t₂)
  /-- Global-commit-coupled read visibility on shard `s`: a committed transaction reading
  `.written w` (`w ≠ t`) on a key of shard `s` requires `(twoPCState w).decision s = some .commit`,
  directly assumes `∀ c_w, H.commitPos w = some c_w → c_w < r`, and observes
  `H.FinalWriteVal w k v`. -/
  local_read_from_shard_committed :
    ∀ (t : T) (r : ℕ) (k : K) (w : T) (v : V),
      shardOf k = s → H.Committed t →
      H.events[r]? = some (.read t k (.written w) v) → w ≠ t →
      (twoPCState w).decision s = some .commit ∧
        (∀ c_w, H.commitPos w = some c_w → c_w < r) ∧ H.FinalWriteVal w k v
  /-- Non-self reads on shard `s` observe the latest committed version prior to `r`. -/
  local_read_latest :
    ∀ (t : T) (r : ℕ) (k : K) (ver : Version T) (v : V) (w : T) (c_w : ℕ),
      shardOf k = s → H.Committed t →
      H.events[r]? = some (.read t k ver v) → ver ≠ .written t →
      H.WritesKey w k → H.commitPos w = some c_w → c_w < r →
      ¬ H.verOrder k ver (.written w)

/-- Global-commit-coupled `2PC` + per-shard `SS2PL` interface step (falls short of interleaved
multi-shard `2PC` + `SS2PL` composition; tracking #7289, not crash-recovery log replay).

Over a finite shard type `Shard`, this structure attaches an un-interleaved static `TwoPCReachable`
snapshot `twoPCState t` from `twoPCStart Shard` to each transaction `t` (resetting
`alive = Finset.univ` per transaction, leaving `H.Aborted` and `votes` uncoupled from `twoPCState`,
and recording no lock-release or `recvVerdict` timestamps in `H`), couples `H.Committed t` to
`(twoPCState t).decision (coord t) = some .commit`, and asks for `LocalShardS2PL` on each shard.
For any nonempty finite `Shard`, `Nonempty (DistributedTwoPCS2PL Shard H) ↔ IsS2PL H`
(`nonempty_distributedTwoPCS2PL_iff_isS2PL`). -/
structure DistributedTwoPCS2PL (Shard : Type*) [DecidableEq Shard] [Fintype Shard]
    [DecidableEq T] (H : TxnHistory T K V) where
  /-- Key-to-shard partition map. -/
  shardOf : K → Shard
  /-- Designated `2PC` coordinator shard for each transaction. -/
  coord : T → Shard
  /-- Initial `2PC` shard vote profile for each transaction (uncoupled from `H.Aborted`). -/
  votes : T → Shard → Vote
  /-- Independent static per-transaction `2PC` protocol snapshot (each starting from
  `twoPCStart Shard` with `alive = Finset.univ`). -/
  twoPCState : T → TwoPCState Shard
  /-- Each transaction's static `2PC` snapshot is reachable in `twoPCLts` from
  `twoPCStart Shard`. -/
  twoPC_reachable : ∀ t, TwoPCReachable (coord t) (votes t) (twoPCState t)
  /-- Global transaction commitment in `H` coincides with coordinator `.commit` in `twoPCState`. -/
  committed_iff_coord_commit :
    ∀ t, H.Committed t ↔ (twoPCState t).decision (coord t) = some .commit
  /-- Every shard satisfies the global-commit-coupled `LocalShardS2PL` predicate. -/
  shard_s2pl : ∀ s : Shard, LocalShardS2PL H shardOf twoPCState s

namespace DistributedTwoPCS2PL

variable {Shard : Type*} [DecidableEq Shard] [Fintype Shard] [DecidableEq T]
  {H : TxnHistory T K V}

/-- Every transaction's `2PC` instance satisfies `UniformAgreement` (`AC1`), directly inherited
from `Cslib.Distributed.AtomicCommit.twoPC_agreement_failStop`. -/
theorem uniformAgreement (cfg : DistributedTwoPCS2PL Shard H) (t : T) :
    UniformAgreement (cfg.twoPCState t).decision :=
  twoPC_agreement_failStop (cfg.twoPC_reachable t)

/-- If any shard votes `.no` for transaction `t`, then `t` cannot commit globally (directly
inherited from `Cslib.Distributed.AtomicCommit.twoPC_abort_of_vote_no_failStop`). -/
theorem not_committed_of_vote_no (cfg : DistributedTwoPCS2PL Shard H) {t : T}
    (hno : ∃ s, cfg.votes t s = .no) : ¬ H.Committed t := by
  intro hcom
  exact twoPC_abort_of_vote_no_failStop (cfg.twoPC_reachable t) hno (cfg.coord t)
    ((cfg.committed_iff_coord_commit t).mp hcom)

/-- Intermediate global-commit-coupled interface step (not an interleaved multi-shard `2PC` +
`SS2PL` composition): combining `twoPC_coord_committed_of_committed_failStop` with the
global-`commitPos` fields of `LocalShardS2PL` recovers global `IsS2PL H`. See
`nonempty_distributedTwoPCS2PL_iff_isS2PL` for the exact converse when `Shard` is nonempty. -/
theorem toIsS2PL (cfg : DistributedTwoPCS2PL Shard H) : IsS2PL H where
  ww_lock_disjoint k t₁ t₂ w₁ w₂ v₁ v₂ c₁ c₂ :=
    (cfg.shard_s2pl (cfg.shardOf k)).ww_lock_disjoint k t₁ t₂ w₁ w₂ v₁ v₂ c₁ c₂ rfl
  rw_lock_disjoint k t₁ t₂ r₁ w₂ ver v₁ v₂ c₁ c₂ :=
    (cfg.shard_s2pl (cfg.shardOf k)).rw_lock_disjoint k t₁ t₂ r₁ w₂ ver v₁ v₂ c₁ c₂ rfl
  read_own_write k :=
    (cfg.shard_s2pl (cfg.shardOf k)).local_read_own_write k rfl
  verOrder_of_lock_handover k t₁ t₂ w₂ v₂ c₁ :=
    (cfg.shard_s2pl (cfg.shardOf k)).verOrder_of_lock_handover k t₁ t₂ w₂ v₂ c₁ rfl
  read_from_committed t r k w v hcom hr hne := by
    obtain ⟨hshard, hlt, hfin⟩ :=
      (cfg.shard_s2pl (cfg.shardOf k)).local_read_from_shard_committed t r k w v rfl hcom hr hne
    have hcoord : (cfg.twoPCState w).decision (cfg.coord w) = some .commit :=
      twoPC_coord_committed_of_committed_failStop (cfg.twoPC_reachable w) hshard
    have hw_com : H.Committed w := (cfg.committed_iff_coord_commit w).mpr hcoord
    obtain ⟨c_w, hc_w⟩ := exists_commitPos_iff.mpr hw_com
    exact ⟨c_w, hc_w, hlt c_w hc_w, hfin⟩
  read_latest t r k ver v w c_w :=
    (cfg.shard_s2pl (cfg.shardOf k)).local_read_latest t r k ver v w c_w rfl

end DistributedTwoPCS2PL

/-- Exact collapse characterization of the global-commit-coupled `DistributedTwoPCS2PL` interface:
for any nonempty finite shard type `Shard`, `Nonempty (DistributedTwoPCS2PL Shard H)` is logically
equivalent to global `IsS2PL H`.

In particular, `DistributedTwoPCS2PL` imposes no constraint on `H` beyond single-history
`IsS2PL H`: given `IsS2PL H`, every committed transaction can be paired with a fault-free
all-`.yes` committing `2PC` snapshot (`twoPC_failureFree_commit_failStop`) and every uncommitted
transaction with `twoPCStart Shard` (resetting `alive = Finset.univ` per transaction and leaving
`H.Aborted` and `votes` uncoupled). -/
theorem nonempty_distributedTwoPCS2PL_iff_isS2PL {Shard : Type*} [DecidableEq Shard]
    [Fintype Shard] [Nonempty Shard] [DecidableEq T] {H : TxnHistory T K V} :
    Nonempty (DistributedTwoPCS2PL Shard H) ↔ IsS2PL H := by
  classical
  refine ⟨fun ⟨cfg⟩ => cfg.toIsS2PL, fun hs2pl => ?_⟩
  let s₀ : Shard := Classical.arbitrary Shard
  obtain ⟨trCom, stCom, -, hmtrCom, hallCom, -, -⟩ :=
    twoPC_failureFree_commit_failStop (P := Shard) (votes := fun _ => .yes) s₀ (fun _ => rfl)
  refine ⟨{
    shardOf := fun _ => s₀
    coord := fun _ => s₀
    votes := fun _ _ => .yes
    twoPCState := fun t => if H.Committed t then stCom else twoPCStart Shard
    twoPC_reachable := fun t => by
      split_ifs
      · exact ⟨trCom, hmtrCom⟩
      · exact ⟨[], .refl⟩
    committed_iff_coord_commit := fun t => by
      split_ifs with hcom
      · exact iff_of_true hcom (hallCom s₀)
      · exact iff_of_false hcom (by simp [twoPCStart, TwoPCState.decision])
    shard_s2pl := fun s => {
      ww_lock_disjoint := fun k t₁ t₂ w₁ w₂ v₁ v₂ c₁ c₂ _ =>
        hs2pl.ww_lock_disjoint k t₁ t₂ w₁ w₂ v₁ v₂ c₁ c₂
      rw_lock_disjoint := fun k t₁ t₂ r₁ w₂ ver v₁ v₂ c₁ c₂ _ =>
        hs2pl.rw_lock_disjoint k t₁ t₂ r₁ w₂ ver v₁ v₂ c₁ c₂
      local_read_own_write := fun k _ => hs2pl.read_own_write k
      verOrder_of_lock_handover := fun k t₁ t₂ w₂ v₂ c₁ _ =>
        hs2pl.verOrder_of_lock_handover k t₁ t₂ w₂ v₂ c₁
      local_read_from_shard_committed := fun t r k w v _ hcom hr hne => by
        obtain ⟨c_w, hc_w, hlt, hfin⟩ := hs2pl.read_from_committed t r k w v hcom hr hne
        have hw : H.Committed w := exists_commitPos_iff.mp ⟨c_w, hc_w⟩
        refine ⟨?_, fun c_w' hc_w' => ?_, hfin⟩
        · simp only [hw, ↓reduceIte]
          exact hallCom s
        · rw [hc_w, Option.some.injEq] at hc_w'
          exact hc_w' ▸ hlt
      local_read_latest := fun t r k ver v w c_w _ =>
        hs2pl.read_latest t r k ver v w c_w } }⟩

/-- Intermediate global-commit-coupled interface step (not an interleaved multi-shard `2PC` +
`SS2PL` composition and not crash-recovery log replay; tracking #7289): if `H` is well-formed and
admits a global-commit-coupled `DistributedTwoPCS2PL Shard H` witness (logically equivalent to
`IsS2PL H` for nonempty `Shard` by `nonempty_distributedTwoPCS2PL_iff_isS2PL`), then `H` satisfies
item-level `IsStrictSerializable H` via `DistributedTwoPCS2PL.toIsS2PL` and
`s2pl_implies_strictSerializable`. -/
theorem isStrictSerializable_of_globalCommitCoupledShardSS2PL {Shard : Type*} [DecidableEq Shard]
    [Fintype Shard] [DecidableEq T] {H : TxnHistory T K V}
    (hwf : H.WellFormed) (cfg : DistributedTwoPCS2PL Shard H) :
    IsStrictSerializable H :=
  s2pl_implies_strictSerializable hwf cfg.toIsS2PL

end Cslib.Distributed.Transactions
