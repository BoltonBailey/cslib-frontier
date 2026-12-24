/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Distributed.Transactions.Basic
import CslibFrontier.Foundations.Semantics.LTS.PartialStep

/-! Concrete kernel-checked witnesses for `Cslib.Distributed.Transactions`:
1. Executable `decide` checks of `checkTraceWF`, `checkReadYourOwnWrites`, `startPos`, and
   `commitPos` on the four separation counterexamples (`lostUpdateHistory`, `writeSkewHistory`,
   `readOnlyAnomalyHistory`, `nonStrictSerializableHistory`), plus instantiation of
   `si_cycle_has_consecutive_rw` and `SnapshotIsolationWitness.dangerousStructure_concurrent` on
   Write-Skew.
2. Non-vacuity and boundary witnesses for `HasG0` (dirty write cycle), `HasG1a` (aborted read),
   `HasUncommittedRead` on an incomplete history, `HasG1b` (intermediate read), and
   intra-transaction `ReadYourOwnWrites` violations (both stale `.init` self-read and overwritten
   self-write) refuting `IsReadCommitted`, `IsSnapshotIsolation`, `IsSerializable`,
   `IsStrictSerializable`, and `IsS2PL` while remaining `WellFormed`.
3. Concrete dangerous-structure-free Snapshot Isolation traces (including a strictly serial
   3-transaction chain with two consecutive direct `RWEdge`s that does not trigger
   `HasDangerousStructure`) discharging item-level `IsSerializable` via
   `IsSnapshotIsolation.isSerializable_of_not_hasDangerousStructure`.
4. Concrete 2-shard, 3-transaction global-commit-coupled `DistributedTwoPCS2PL` trace with
   `LTS.foldlM_eq_some_iff_mTr`-verified `TwoPCReachable` snapshots, exercising
   `DistributedTwoPCS2PL.uniformAgreement`, `DistributedTwoPCS2PL.not_committed_of_vote_no`,
   `DistributedTwoPCS2PL.toIsS2PL`, `isStrictSerializable_of_globalCommitCoupledShardSS2PL`,
   `nonempty_distributedTwoPCS2PL_iff_isS2PL`, and a crash-resurrection / uncoupled-abort
   boundary witness. -/
set_option linter.privateModule false

namespace CslibFrontierTests.Distributed.Transactions

open Cslib Relation Cslib.Distributed.AtomicCommit Cslib.Distributed.Transactions
open Cslib.Distributed.Transactions.TxnHistory

/-! ### 1. Separation counterexamples and executable trace checks -/

example :
    checkTraceWF lostUpdateHistory.events = true ∧
    checkReadYourOwnWrites lostUpdateHistory.events = true ∧
    lostUpdateHistory.startPos 0 = some 0 ∧
    lostUpdateHistory.commitPos 0 = some 3 ∧
    lostUpdateHistory.commitPos 1 = some 5 ∧
    checkTraceWF writeSkewHistory.events = true ∧
    checkReadYourOwnWrites writeSkewHistory.events = true ∧
    writeSkewHistory.commitPos 0 = some 6 ∧
    writeSkewHistory.commitPos 1 = some 7 ∧
    checkTraceWF readOnlyAnomalyHistory.events = true ∧
    checkReadYourOwnWrites readOnlyAnomalyHistory.events = true ∧
    readOnlyAnomalyHistory.startPos 2 = some 5 ∧
    readOnlyAnomalyHistory.commitPos 0 = some 4 ∧
    readOnlyAnomalyHistory.commitPos 2 = some 7 ∧
    readOnlyAnomalyHistory.commitPos 1 = some 9 ∧
    checkTraceWF nonStrictSerializableHistory.events = true ∧
    checkReadYourOwnWrites nonStrictSerializableHistory.events = true ∧
    nonStrictSerializableHistory.commitPos 0 = some 1 ∧
    nonStrictSerializableHistory.startPos 1 = some 2 := by
  decide

example : HasDangerousStructure writeSkewHistory := by
  obtain ⟨h01, h10⟩ := writeSkewHistory_rw_cycle
  exact si_cycle_has_consecutive_rw writeSkewHistory_wellFormed
    writeSkewHistory_snapshotIsolation
    ⟨0, 1, h01, TransGen.single (Or.inr (Or.inr h10))⟩

example :
    RWEdge writeSkewHistory 0 1 ∧ RWEdge writeSkewHistory 1 0 ∧
    writeSkewHistory.commitPos 0 = some 6 ∧ writeSkewHistory.commitPos 1 = some 7 ∧
    ∀ snapPos, SnapshotIsolationWitness writeSkewHistory snapPos →
      ∃ t₁ t₂ t₃ c₁ c₂ c₃,
        RWEdge writeSkewHistory t₁ t₂ ∧ RWEdge writeSkewHistory t₂ t₃ ∧
        writeSkewHistory.commitPos t₁ = some c₁ ∧
        writeSkewHistory.commitPos t₂ = some c₂ ∧
        writeSkewHistory.commitPos t₃ = some c₃ ∧
        c₃ < c₂ ∧ c₃ ≤ c₁ ∧
        snapPos t₁ < c₂ ∧ snapPos t₂ < c₁ ∧ snapPos t₂ < c₃ ∧ snapPos t₃ < c₂ := by
  obtain ⟨h01, h10⟩ := writeSkewHistory_rw_cycle
  have hds : HasDangerousStructure writeSkewHistory :=
    ⟨0, 1, 0, 6, 7, 6, h01, h10, by decide, by decide, by decide, by omega, by omega⟩
  exact ⟨h01, h10, by decide, by decide,
    fun _ hsw => hsw.dangerousStructure_concurrent writeSkewHistory_wellFormed hds⟩

/-! ### 2. Non-vacuity and boundary witnesses (`G0`, `G1a`, uncommitted reads, `G1b`, RYOW) -/

example :
    checkTraceWF dirtyWriteHistory.events = true ∧
    dirtyWriteHistory.WellFormed ∧
    HasG0 dirtyWriteHistory ∧
    HasG1c dirtyWriteHistory ∧
    ¬ HasG2Item dirtyWriteHistory ∧
    ¬ IsReadUncommitted dirtyWriteHistory ∧
    ¬ IsSerializable dirtyWriteHistory := by
  have hg1c := hasG0_imp_hasG1c dirtyWriteHistory_hasG0
  exact ⟨by decide, dirtyWriteHistory_wellFormed, dirtyWriteHistory_hasG0, hg1c,
    dirtyWriteHistory_not_hasG2Item, fun hru => hru dirtyWriteHistory_hasG0,
    fun ⟨_, _, _, _, hno1c, _⟩ => hno1c hg1c⟩

private def abortedReadHistory : TxnHistory (Fin 2) (Fin 1) ℕ where
  events :=
    [ .write 0 0 1,
      .read 1 0 (.written 0) 1,
      .abort 0,
      .commit 1 ]
  verOrder := finVerOrder

example :
    abortedReadHistory.WellFormed ∧ HasG1a abortedReadHistory ∧
      ¬ IsReadCommitted abortedReadHistory := by
  have hg1a : HasG1a abortedReadHistory := ⟨0, 1, 0, ⟨3, rfl⟩, ⟨2, rfl⟩, ⟨1, 1, rfl⟩⟩
  exact ⟨WellFormed.of_checkTraceWF_fin (by decide), hg1a, fun hrc => hrc.2.1 hg1a⟩

/-- Incomplete-history dirty read: transaction `0` writes and neither commits nor aborts while
committed transaction `1` reads `0`'s write. Refutes `IsReadCommitted`, `IsSerializable`, and
`IsStrictSerializable` via `HasUncommittedRead` even though `HasG1a` is false. -/
private def incompleteDirtyReadHistory : TxnHistory (Fin 2) (Fin 1) ℕ where
  events :=
    [ .write 0 0 1,
      .read 1 0 (.written 0) 1,
      .commit 1 ]
  verOrder := finVerOrder

example :
    incompleteDirtyReadHistory.WellFormed ∧
      ¬ HasG1a incompleteDirtyReadHistory ∧
      HasUncommittedRead incompleteDirtyReadHistory ∧
      ¬ IsReadCommitted incompleteDirtyReadHistory ∧
      ¬ IsSerializable incompleteDirtyReadHistory ∧
      ¬ IsStrictSerializable incompleteDirtyReadHistory := by
  have hnc0 : ¬ incompleteDirtyReadHistory.Committed 0 := by
    intro h
    obtain ⟨c, hc⟩ := exists_commitPos_iff.mpr h
    have hnone : incompleteDirtyReadHistory.commitPos 0 = none := by decide
    rw [hnone] at hc
    cases hc
  have hnoG1a : ¬ HasG1a incompleteDirtyReadHistory := by
    rintro ⟨t₁, _, _, _, ⟨i, hi⟩, _⟩
    have hno : incompleteDirtyReadHistory.events.all
        (fun e => match e with | .abort _ => false | _ => true) = true := by decide
    have hm := List.all_eq_true.mp hno (.abort t₁) (List.mem_of_getElem? hi)
    simp at hm
  have hunc : HasUncommittedRead incompleteDirtyReadHistory :=
    ⟨0, 1, 0, ⟨2, rfl⟩, hnc0, ⟨1, 1, rfl⟩⟩
  exact ⟨WellFormed.of_checkTraceWF_fin (by decide), hnoG1a, hunc,
    fun hrc => hrc.2.2.1 hunc, fun hser => hser.2.2.1 hunc, fun hss => hss.2.2.1 hunc⟩

private def intermediateReadHistory : TxnHistory (Fin 2) (Fin 1) ℕ where
  events :=
    [ .write 0 0 1,
      .read 1 0 (.written 0) 1,
      .write 0 0 2,
      .commit 0,
      .commit 1 ]
  verOrder := finVerOrder

example :
    intermediateReadHistory.WellFormed ∧ HasG1b intermediateReadHistory ∧
      ¬ IsReadCommitted intermediateReadHistory := by
  have hg1b : HasG1b intermediateReadHistory :=
    ⟨0, 1, 0, 1, 1, ⟨4, rfl⟩, by decide, rfl, Or.inr ⟨2, 2, by omega, rfl⟩⟩
  exact ⟨WellFormed.of_checkTraceWF_fin (by decide), hg1b,
    fun ⟨_, _, _, hno1b, _⟩ => hno1b hg1b⟩

/-- Intra-transaction read-your-own-writes violation (stale `.init` self-read): transaction `0`
writes `1` to key `0` and subsequently reads `.init` (`0`) on the same key before committing.
Well-formed yet rejected by `IsReadCommitted`, `IsSnapshotIsolation`, `IsSerializable`,
`IsStrictSerializable`, and `IsS2PL`. -/
private def staleSelfReadHistory : TxnHistory (Fin 1) (Fin 1) ℕ where
  events :=
    [ .write 0 0 1,
      .read 0 0 .init 0,
      .commit 0 ]
  verOrder := finVerOrder

example :
    staleSelfReadHistory.WellFormed ∧
      checkReadYourOwnWrites staleSelfReadHistory.events = false ∧
      ¬ staleSelfReadHistory.ReadYourOwnWrites ∧
      ¬ IsReadCommitted staleSelfReadHistory ∧
      ¬ IsSnapshotIsolation staleSelfReadHistory ∧
      ¬ IsSerializable staleSelfReadHistory ∧
      ¬ IsStrictSerializable staleSelfReadHistory ∧
      ¬ IsS2PL staleSelfReadHistory := by
  have hnoRYOW : ¬ staleSelfReadHistory.ReadYourOwnWrites := by
    intro hryow
    have h := (hryow 0 0 1 0 .init 0 1 ⟨2, rfl⟩ rfl (by omega) rfl).1
    cases h
  exact ⟨WellFormed.of_checkTraceWF_fin (by decide), by decide, hnoRYOW,
    fun hrc => hnoRYOW hrc.1,
    fun ⟨_, hsw⟩ => hnoRYOW hsw.read_own_write,
    fun hser => hnoRYOW hser.1,
    fun hss => hnoRYOW hss.1,
    fun hs2pl => hnoRYOW hs2pl.read_own_write⟩

/-- Intra-transaction read-your-own-writes violation (overwritten self-write): transaction `0`
writes `1`, overwrites key `0` with `2`, and then reads `.written 0` with stale value `1` before
committing. Well-formed yet rejected by `IsReadCommitted`, `IsSnapshotIsolation`, `IsSerializable`,
`IsStrictSerializable`, and `IsS2PL`. -/
private def overwrittenSelfReadHistory : TxnHistory (Fin 1) (Fin 1) ℕ where
  events :=
    [ .write 0 0 1,
      .write 0 0 2,
      .read 0 0 (.written 0) 1,
      .commit 0 ]
  verOrder := finVerOrder

example :
    overwrittenSelfReadHistory.WellFormed ∧
      checkReadYourOwnWrites overwrittenSelfReadHistory.events = false ∧
      ¬ overwrittenSelfReadHistory.ReadYourOwnWrites ∧
      ¬ IsReadCommitted overwrittenSelfReadHistory ∧
      ¬ IsSnapshotIsolation overwrittenSelfReadHistory ∧
      ¬ IsSerializable overwrittenSelfReadHistory ∧
      ¬ IsStrictSerializable overwrittenSelfReadHistory ∧
      ¬ IsS2PL overwrittenSelfReadHistory := by
  have hnoRYOW : ¬ overwrittenSelfReadHistory.ReadYourOwnWrites := by
    intro hryow
    obtain ⟨_, w', _, hw'lt, hw'ev, hlatest⟩ :=
      hryow 0 0 2 0 (.written 0) 1 1 ⟨3, rfl⟩ rfl (by omega) rfl
    match w' with
    | 0 => exact hlatest 1 2 (by omega) (by omega) rfl
    | 1 => cases hw'ev
    | _ + 2 => omega
  exact ⟨WellFormed.of_checkTraceWF_fin (by decide), by decide, hnoRYOW,
    fun hrc => hnoRYOW hrc.1,
    fun ⟨_, hsw⟩ => hnoRYOW hsw.read_own_write,
    fun hser => hnoRYOW hser.1,
    fun hss => hnoRYOW hss.1,
    fun hs2pl => hnoRYOW hs2pl.read_own_write⟩

/-! ### 3. Dangerous-structure-free Snapshot Isolation traces -/

private def ssiHistory : TxnHistory (Fin 2) (Fin 2) ℕ where
  events :=
    [ .read 1 0 .init 1,
      .write 0 0 2,
      .commit 0,
      .write 1 1 3,
      .commit 1 ]
  verOrder := finVerOrder

private theorem ssiHistory_snapshotIsolation : IsSnapshotIsolation ssiHistory := by
  have hdisj : ∀ {t₁ t₂ : Fin 2} {k : Fin 2}, t₁ ≠ t₂ →
      ssiHistory.WritesKey t₁ k → ssiHistory.WritesKey t₂ k → False := by
    intro t₁ t₂ k hne ⟨_, v₁, hi⟩ ⟨_, v₂, hj⟩
    have hchk : ssiHistory.events.all (fun e₁ => ssiHistory.events.all fun e₂ =>
        match e₁, e₂ with
        | .write a k₁ _, .write b k₂ _ => if k₁ == k₂ then decide (a = b) else true
        | _, _ => true) = true := by decide
    have h1 := List.all_eq_true.mp hchk (.write t₁ k v₁) (List.mem_of_getElem? hi)
    have h2 := List.all_eq_true.mp h1 (.write t₂ k v₂) (List.mem_of_getElem? hj)
    simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at h2
    exact hne h2
  let snap : Fin 2 → ℕ
    | 0 => 1
    | 1 => 0
  refine ⟨snap, ⟨?_, ?_, ReadYourOwnWrites.of_check (by decide), ?_, ?_, ?_, ?_⟩⟩
  · intro t _
    match t with
    | 0 => exact ⟨.write 0 0 2, rfl, rfl⟩
    | 1 => exact ⟨.read 1 0 .init 1, rfl, rfl⟩
  · intro t i e _ hi htx
    have hchk : (List.range ssiHistory.events.length).all (fun j =>
        match ssiHistory.events[j]? with
        | some ev => decide (snap ev.tx ≤ j)
        | none => true) = true := by decide
    have hm := List.all_eq_true.mp hchk i (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hi).1)
    simp only [hi, htx, decide_eq_true_eq] at hm
    exact hm
  · intro k t₁ t₂ c₁ c₂ hw₁ hw₂ hc₁ hc₂ hlt
    have hne : t₁ ≠ t₂ := fun h => by
      subst h
      rw [hc₁] at hc₂
      cases hc₂
      omega
    exact (hdisj hne hw₁ hw₂).elim
  · intro t r k w v _ hr _
    have hno : ssiHistory.events.all
        (fun e => match e with | .read _ _ (.written _) _ => false | _ => true) = true := by
      decide
    have hm := List.all_eq_true.mp hno (.read t k (.written w) v) (List.mem_of_getElem? hr)
    simp at hm
  · intro t r k ver v w c_w _ _ _ _ hc_w hlt
    match w with
    | 0 =>
      have hc0 : ssiHistory.commitPos 0 = some 2 := by decide
      rw [hc0, Option.some.injEq] at hc_w
      match t with
      | 0 | 1 =>
        simp only [snap] at hlt
        omega
    | 1 =>
      have hc1 : ssiHistory.commitPos 1 = some 4 := by decide
      rw [hc1, Option.some.injEq] at hc_w
      match t with
      | 0 | 1 =>
        simp only [snap] at hlt
        omega
  · intro k t₁ t₂ _ _ hne hw₁ hw₂ _ _
    exact (hdisj hne hw₁ hw₂).elim

example :
    ssiHistory.WellFormed ∧ IsSnapshotIsolation ssiHistory ∧
      RWEdge ssiHistory 1 0 ∧ ¬ HasDangerousStructure ssiHistory ∧
      IsSerializable ssiHistory := by
  have hwf : ssiHistory.WellFormed := WellFormed.of_checkTraceWF_fin (by decide)
  have himm10 : ImmediateNextVersion ssiHistory 0 .init 0 := by
    refine ⟨Nat.zero_lt_succ 0, fun m _ _ _ h₂ => ?_⟩
    change m.val + 1 < 1 at h₂
    omega
  have hrw10 : RWEdge ssiHistory 1 0 :=
    ⟨⟨4, rfl⟩, ⟨2, rfl⟩, by decide, 0, .init, ⟨0, 1, rfl⟩, ⟨1, 2, rfl⟩, himm10⟩
  have hnoDang : ¬ HasDangerousStructure ssiHistory := by
    rintro ⟨t₁, t₂, _, _, _, _, ⟨_, _, hne₁₂, k₁, ver₁, ⟨_, v₁, hr₁⟩, _⟩,
        ⟨_, _, _, k₂, ver₂, ⟨_, v₂, hr₂⟩, _⟩, _⟩
    have honly : ssiHistory.events.all
        (fun e => match e with | .read tx _ _ _ => decide (tx = 1) | _ => true) = true := by
      decide
    have ht₁ : t₁ = 1 := by
      simpa using List.all_eq_true.mp honly (.read t₁ k₁ ver₁ v₁) (List.mem_of_getElem? hr₁)
    have ht₂ : t₂ = 1 := by
      simpa using List.all_eq_true.mp honly (.read t₂ k₂ ver₂ v₂) (List.mem_of_getElem? hr₂)
    exact hne₁₂ (ht₁.trans ht₂.symm)
  exact ⟨hwf, ssiHistory_snapshotIsolation, hrw10, hnoDang,
    ssiHistory_snapshotIsolation.isSerializable_of_not_hasDangerousStructure hwf hnoDang⟩

/-- Concurrent blind writes on the same key with overlapping execution intervals `[0, 2]` and
`[1, 3]`: well-formed, yet rejected by `IsSnapshotIsolation` because `snap_le_event` pins
`snapPos 0 ≤ 0` and `snapPos 1 ≤ 1`, violating First-Committer-Wins. -/
private def concurrentBlindWriteHistory : TxnHistory (Fin 2) (Fin 1) ℕ where
  events :=
    [ .write 0 0 1,
      .write 1 0 2,
      .commit 0,
      .commit 1 ]
  verOrder := finVerOrder

/-- Pre-snapshot write observing a concurrent commit: transaction `1` writes key `0` at index `0`
before `0` starts (`1`) or commits (`4`), then reads `0`'s committed write on key `1` at index `5`.
Well-formed, yet rejected by `IsSnapshotIsolation` because `snap_le_event` forces `snapPos 1 ≤ 0`,
forbidding the read of `0` (committed at `4`). -/
private def preSnapshotWriteHistory : TxnHistory (Fin 2) (Fin 2) ℕ where
  events :=
    [ .write 1 0 10,
      .read 0 0 .init 0,
      .write 0 0 20,
      .write 0 1 20,
      .commit 0,
      .read 1 1 (.written 0) 20,
      .commit 1 ]
  verOrder := finVerOrder

example :
    concurrentBlindWriteHistory.WellFormed ∧ ¬ IsSnapshotIsolation concurrentBlindWriteHistory ∧
      preSnapshotWriteHistory.WellFormed ∧ ¬ IsSnapshotIsolation preSnapshotWriteHistory := by
  refine ⟨WellFormed.of_checkTraceWF_fin (by decide), ?_,
    WellFormed.of_checkTraceWF_fin (by decide), ?_⟩
  · rintro ⟨snapPos, hsw⟩
    have h0 : snapPos 0 ≤ 0 := hsw.snap_le_event 0 0 (.write 0 0 1) ⟨2, rfl⟩ rfl rfl
    have h1 : snapPos 1 ≤ 1 := hsw.snap_le_event 1 1 (.write 1 0 2) ⟨3, rfl⟩ rfl rfl
    rcases hsw.firstCommitterWins 0 0 1 2 3 (by decide) ⟨0, 1, rfl⟩ ⟨1, 2, rfl⟩
      (by decide) (by decide) with h | h <;> omega
  · rintro ⟨snapPos, hsw⟩
    have h1 : snapPos 1 ≤ 0 := hsw.snap_le_event 1 0 (.write 1 0 10) ⟨6, rfl⟩ rfl rfl
    obtain ⟨c₀, _, hlt, _⟩ :=
      hsw.read_from_committed 1 5 1 0 20 ⟨6, rfl⟩ rfl (by decide)
    omega

/-- Strictly serial 3-transaction trace (`0 ; 1 ; 2`) exhibiting two consecutive direct `RWEdge`s
(`0 —rw→ 1 —rw→ 2`) with `commitPos 0 < commitPos 1 < commitPos 2`: excluded from
`HasDangerousStructure` by the commit-order guard `c₃ < c₂`, so
`IsSnapshotIsolation.isSerializable_of_not_hasDangerousStructure` applies directly. -/
private def serialRWChainHistory : TxnHistory (Fin 3) (Fin 2) ℕ where
  events :=
    [ .read 0 0 .init 0,
      .commit 0,
      .write 1 0 1,
      .read 1 1 .init 0,
      .commit 1,
      .write 2 1 1,
      .commit 2 ]
  verOrder := finVerOrder

private theorem serialRWChain_disjoint {t₁ t₂ : Fin 3} {k : Fin 2} (hne : t₁ ≠ t₂)
    (hw₁ : serialRWChainHistory.WritesKey t₁ k) (hw₂ : serialRWChainHistory.WritesKey t₂ k) :
    False := by
  rcases hw₁ with ⟨_, v₁, hi⟩
  rcases hw₂ with ⟨_, v₂, hj⟩
  have hchk : serialRWChainHistory.events.all (fun e₁ => serialRWChainHistory.events.all fun e₂ =>
      match e₁, e₂ with
      | .write a k₁ _, .write b k₂ _ => if k₁ == k₂ then decide (a = b) else true
      | _, _ => true) = true := by decide
  have h1 := List.all_eq_true.mp hchk (.write t₁ k v₁) (List.mem_of_getElem? hi)
  have h2 := List.all_eq_true.mp h1 (.write t₂ k v₂) (List.mem_of_getElem? hj)
  simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at h2
  exact hne h2

private theorem serialRWChain_snapshotIsolation : IsSnapshotIsolation serialRWChainHistory := by
  let snap : Fin 3 → ℕ
    | 0 => 0
    | 1 => 2
    | 2 => 5
  refine ⟨snap, ⟨?_, ?_, ReadYourOwnWrites.of_check (by decide), ?_, ?_, ?_, ?_⟩⟩
  · intro t _
    match t with
    | 0 => exact ⟨.read 0 0 .init 0, rfl, rfl⟩
    | 1 => exact ⟨.write 1 0 1, rfl, rfl⟩
    | 2 => exact ⟨.write 2 1 1, rfl, rfl⟩
  · intro t i e _ hi htx
    have hchk : (List.range serialRWChainHistory.events.length).all (fun j =>
        match serialRWChainHistory.events[j]? with
        | some ev => decide (snap ev.tx ≤ j)
        | none => true) = true := by decide
    have hm := List.all_eq_true.mp hchk i (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hi).1)
    simp only [hi, htx, decide_eq_true_eq] at hm
    exact hm
  · intro k t₁ t₂ c₁ c₂ hw₁ hw₂ hc₁ hc₂ hlt
    have hne : t₁ ≠ t₂ := fun h => by
      subst h
      rw [hc₁] at hc₂
      cases hc₂
      omega
    exact (serialRWChain_disjoint hne hw₁ hw₂).elim
  · intro t r k w v _ hr _
    have hno : serialRWChainHistory.events.all
        (fun e => match e with | .read _ _ (.written _) _ => false | _ => true) = true := by
      decide
    have hm := List.all_eq_true.mp hno (.read t k (.written w) v) (List.mem_of_getElem? hr)
    simp at hm
  · intro t r k ver v w c_w _ hr _ ⟨j, v', hj⟩ hc_w hlt
    have hchk : (List.range serialRWChainHistory.events.length).all (fun ri =>
        match serialRWChainHistory.events[ri]? with
        | some (.read tx key _ _) =>
          (List.range serialRWChainHistory.events.length).all fun wi =>
            match serialRWChainHistory.events[wi]? with
            | some (.write wr kw _) =>
              if kw == key then
                match serialRWChainHistory.commitPos wr with
                | some cw => decide (¬ cw < snap tx)
                | none => true
              else true
            | _ => true
        | _ => true) = true := by decide
    have hm := List.all_eq_true.mp hchk r (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hr).1)
    simp only [hr] at hm
    have hm' := List.all_eq_true.mp hm j (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hj).1)
    simp only [hj, beq_self_eq_true, ↓reduceIte, hc_w, decide_eq_true_eq] at hm'
    exact (hm' hlt).elim
  · intro k t₁ t₂ _ _ hne hw₁ hw₂ _ _
    exact (serialRWChain_disjoint hne hw₁ hw₂).elim

example :
    serialRWChainHistory.WellFormed ∧
      IsSnapshotIsolation serialRWChainHistory ∧
      RWEdge serialRWChainHistory 0 1 ∧
      RWEdge serialRWChainHistory 1 2 ∧
      ¬ HasDangerousStructure serialRWChainHistory ∧
      IsSerializable serialRWChainHistory := by
  have hwf : serialRWChainHistory.WellFormed := WellFormed.of_checkTraceWF_fin (by decide)
  have himm01 : ImmediateNextVersion serialRWChainHistory 0 .init 1 := by
    refine ⟨Nat.zero_lt_succ 1, fun m _ hwm _ hlt => ?_⟩
    have hm : m = 1 := by
      by_contra hne
      exact serialRWChain_disjoint hne hwm ⟨2, 1, rfl⟩
    subst hm
    exact Nat.lt_irrefl _ hlt
  have himm12 : ImmediateNextVersion serialRWChainHistory 1 .init 2 := by
    refine ⟨Nat.zero_lt_succ 2, fun m _ hwm _ hlt => ?_⟩
    have hm : m = 2 := by
      by_contra hne
      exact serialRWChain_disjoint hne hwm ⟨5, 1, rfl⟩
    subst hm
    exact Nat.lt_irrefl _ hlt
  have hrw01 : RWEdge serialRWChainHistory 0 1 :=
    ⟨⟨1, rfl⟩, ⟨4, rfl⟩, by decide, 0, .init, ⟨0, 0, rfl⟩, ⟨2, 1, rfl⟩, himm01⟩
  have hrw12 : RWEdge serialRWChainHistory 1 2 :=
    ⟨⟨4, rfl⟩, ⟨6, rfl⟩, by decide, 1, .init, ⟨3, 0, rfl⟩, ⟨5, 1, rfl⟩, himm12⟩
  have hnoDang : ¬ HasDangerousStructure serialRWChainHistory := by
    rintro ⟨_, t₂, t₃, _, c₂, c₃, _, ⟨_, _, _, k, ver, ⟨_, v₁, hr⟩, ⟨_, v₂, hw⟩, _⟩, _, hc₂, hc₃,
      hlt₃₂, _⟩
    have hchk : serialRWChainHistory.events.all (fun e₁ => serialRWChainHistory.events.all fun e₂ =>
        match e₁, e₂ with
        | .read a k₁ _ _, .write b k₂ _ => if k₁ == k₂ then decide (a.val < b.val) else true
        | _, _ => true) = true := by decide
    have h1 := List.all_eq_true.mp hchk (.read t₂ k ver v₁) (List.mem_of_getElem? hr)
    have h2 := List.all_eq_true.mp h1 (.write t₃ k v₂) (List.mem_of_getElem? hw)
    simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at h2
    have hmono : ∀ a b : Fin 3, a.val < b.val →
        serialRWChainHistory.commitRank a < serialRWChainHistory.commitRank b := by decide
    have hlt₂₃ := hmono t₂ t₃ h2
    rw [commitRank_of_commitPos hc₂, commitRank_of_commitPos hc₃] at hlt₂₃
    omega
  exact ⟨hwf, serialRWChain_snapshotIsolation, hrw01, hrw12, hnoDang,
    serialRWChain_snapshotIsolation.isSerializable_of_not_hasDangerousStructure hwf hnoDang⟩

/-! ### 4. Global-commit-coupled `DistributedTwoPCS2PL` trace and interface boundary witnesses -/

private def trCommit2 : List (TwoPCAction (Fin 2)) :=
  [ .sendRequests, .recvRequest 1, .recvVote 1 .yes, .coordCommit, .recvVerdict 1 .commit ]

private def trAbort2 : List (TwoPCAction (Fin 2)) :=
  [ .sendRequests, .recvRequest 1, .recvVote 1 .no, .coordAbort ]

private def votesOf : Fin 3 → Fin 2 → Vote
  | 0, _ => .yes
  | 1, _ => .yes
  | 2, 0 => .yes
  | 2, 1 => .no

private def stateOf : Fin 3 → TwoPCState (Fin 2)
  | 0 => (trCommit2.foldlM (twoPCStep? (0 : Fin 2) (votesOf 0)) (twoPCStart (Fin 2))).getD
      (twoPCStart (Fin 2))
  | 1 => (trCommit2.foldlM (twoPCStep? (0 : Fin 2) (votesOf 1)) (twoPCStart (Fin 2))).getD
      (twoPCStart (Fin 2))
  | 2 => (trAbort2.foldlM (twoPCStep? (0 : Fin 2) (votesOf 2)) (twoPCStart (Fin 2))).getD
      (twoPCStart (Fin 2))

private def twoPCS2PLHistory : TxnHistory (Fin 3) (Fin 2) ℕ where
  events :=
    [ .write 0 0 10,
      .write 0 1 20,
      .commit 0,
      .read 1 0 (.written 0) 10,
      .read 1 1 (.written 0) 20,
      .write 1 0 30,
      .commit 1,
      .write 2 1 99,
      .abort 2 ]
  verOrder := finVerOrder

private theorem twoPCS2PL_handover (k : Fin 2) (t₁ t₂ : Fin 3) (w₂ : ℕ) (v₂ : ℕ) (c₁ : ℕ)
    (hc₁ : twoPCS2PLHistory.commitPos t₁ = some c₁)
    (hw₂ : twoPCS2PLHistory.events[w₂]? = some (.write t₂ k v₂))
    (hcom₂ : twoPCS2PLHistory.Committed t₂) (hlt : c₁ < w₂) :
    twoPCS2PLHistory.verOrder k (.written t₁) (.written t₂) := by
  have hwf : twoPCS2PLHistory.WellFormed := WellFormed.of_checkTraceWF_fin (by decide)
  have hchk : (List.range twoPCS2PLHistory.events.length).all (fun i =>
      match twoPCS2PLHistory.events[i]? with
      | some (.write b _ _) =>
        match twoPCS2PLHistory.commitPos b with
        | some _ => decide (b = 0 ∨ b = 1)
        | none => true
      | _ => true) = true := by decide
  obtain ⟨c₂, hc₂⟩ := exists_commitPos_iff.mpr hcom₂
  have h1 := List.all_eq_true.mp hchk w₂ (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hw₂).1)
  simp only [hw₂, hc₂, decide_eq_true_eq] at h1
  have hc0 : twoPCS2PLHistory.commitPos 0 = some 2 := by decide
  have hc1 : twoPCS2PLHistory.commitPos 1 = some 6 := by decide
  match t₁ with
  | 0 =>
    rw [hc0, Option.some.injEq] at hc₁
    rcases h1 with rfl | rfl
    · have := hwf.lt_commitPos_of_ne_commit hc0 hw₂ rfl (fun h => by cases h)
      omega
    · exact Nat.succ_lt_succ (by decide)
  | 1 =>
    rw [hc1, Option.some.injEq] at hc₁
    have hw_le : w₂ ≤ 6 := by
      rcases h1 with rfl | rfl
      · exact Nat.le_trans (hwf.le_commitPos_of_getElem? hc0 hw₂ rfl) (by decide)
      · exact hwf.le_commitPos_of_getElem? hc1 hw₂ rfl
    omega
  | 2 =>
    have hc2 : twoPCS2PLHistory.commitPos 2 = none := by decide
    rw [hc2] at hc₁
    cases hc₁

private theorem twoPCS2PL_read_from_committed (s : Fin 2) (t : Fin 3) (r : ℕ) (k : Fin 2)
    (w : Fin 3) (v : ℕ) (hsk : k = s)
    (hr : twoPCS2PLHistory.events[r]? = some (.read t k (.written w) v)) :
    (stateOf w).decision s = some .commit ∧
      (∀ c_w, twoPCS2PLHistory.commitPos w = some c_w → c_w < r) ∧
      twoPCS2PLHistory.FinalWriteVal w k v := by
  have hchk : (List.range twoPCS2PLHistory.events.length).all (fun i =>
      match twoPCS2PLHistory.events[i]? with
      | some (.read tx key (.written wr) val) =>
        decide (tx = 1 ∧ wr = 0 ∧ ((i = 3 ∧ key = 0 ∧ val = 10) ∨ (i = 4 ∧ key = 1 ∧ val = 20)))
      | _ => true) = true := by decide
  have hm := List.all_eq_true.mp hchk r (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hr).1)
  simp only [hr, decide_eq_true_eq] at hm
  have hc0 : twoPCS2PLHistory.commitPos 0 = some 2 := by decide
  rcases hm with ⟨rfl, rfl, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
  · subst hsk
    refine ⟨by decide, fun c_w hc_w => ?_, 0, rfl, fun j v' hj => ?_⟩
    · rw [hc0, Option.some.injEq] at hc_w
      omega
    · have hfin : (List.range twoPCS2PLHistory.events.length).all (fun i =>
          match twoPCS2PLHistory.events[i]? with
          | some (.write 0 0 _) => decide (i ≤ 0)
          | _ => true) = true := by decide
      have hm' :=
        List.all_eq_true.mp hfin j (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hj).1)
      simp only [hj, decide_eq_true_eq] at hm'
      exact hm'
  · subst hsk
    refine ⟨by decide, fun c_w hc_w => ?_, 1, rfl, fun j v' hj => ?_⟩
    · rw [hc0, Option.some.injEq] at hc_w
      omega
    · have hfin : (List.range twoPCS2PLHistory.events.length).all (fun i =>
          match twoPCS2PLHistory.events[i]? with
          | some (.write 0 1 _) => decide (i ≤ 1)
          | _ => true) = true := by decide
      have hm' :=
        List.all_eq_true.mp hfin j (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hj).1)
      simp only [hj, decide_eq_true_eq] at hm'
      exact hm'

private theorem twoPCS2PL_localShard (s : Fin 2) :
    LocalShardS2PL twoPCS2PLHistory id stateOf s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k t₁ t₂ w₁ w₂ v₁ v₂ c₁ c₂ _ hne hw₁ hw₂ hc₁ hc₂
    have hchk : (List.range twoPCS2PLHistory.events.length).all (fun i =>
        (List.range twoPCS2PLHistory.events.length).all fun j =>
          match twoPCS2PLHistory.events[i]?, twoPCS2PLHistory.events[j]? with
          | some (.write a k₁ _), some (.write b k₂ _) =>
            if a == b then true else if k₁ == k₂ then
              match twoPCS2PLHistory.commitPos a, twoPCS2PLHistory.commitPos b with
              | some ca, some cb => decide (ca < j ∨ cb < i)
              | _, _ => true
            else true
          | _, _ => true) = true := by decide
    have h1 := List.all_eq_true.mp hchk w₁ (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hw₁).1)
    have h2 := List.all_eq_true.mp h1 w₂ (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hw₂).1)
    simp only [hw₁, hw₂, beq_iff_eq, hne, ↓reduceIte, hc₁, hc₂, decide_eq_true_eq] at h2
    exact h2
  · intro k t₁ t₂ r₁ w₂ ver v₁ v₂ c₁ c₂ _ hne hr₁ hw₂ hc₁ hc₂
    have hchk : (List.range twoPCS2PLHistory.events.length).all (fun i =>
        (List.range twoPCS2PLHistory.events.length).all fun j =>
          match twoPCS2PLHistory.events[i]?, twoPCS2PLHistory.events[j]? with
          | some (.read a k₁ _ _), some (.write b k₂ _) =>
            if a == b then true else if k₁ == k₂ then
              match twoPCS2PLHistory.commitPos a, twoPCS2PLHistory.commitPos b with
              | some ca, some cb => decide (ca < j ∨ cb < i)
              | _, _ => true
            else true
          | _, _ => true) = true := by decide
    have h1 := List.all_eq_true.mp hchk r₁ (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hr₁).1)
    have h2 := List.all_eq_true.mp h1 w₂ (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hw₂).1)
    simp only [hr₁, hw₂, beq_iff_eq, hne, ↓reduceIte, hc₁, hc₂, decide_eq_true_eq] at h2
    exact h2
  · intro k _
    exact ReadYourOwnWrites.of_check (H := twoPCS2PLHistory) (by decide) k
  · intro k t₁ t₂ w₂ v₂ c₁ _ _ hc₁ hw₂ hcom₂ hlt
    exact twoPCS2PL_handover k t₁ t₂ w₂ v₂ c₁ hc₁ hw₂ hcom₂ hlt
  · intro t r k w v hsk _ hr _
    exact twoPCS2PL_read_from_committed s t r k w v hsk hr
  · intro t r k ver v w c_w _ _ hr _ _ hc_w hlt
    have hchk : (List.range twoPCS2PLHistory.events.length).all (fun i =>
        match twoPCS2PLHistory.events[i]? with
        | some (.read _ _ version _) => decide (version = .written 0 ∧ i ≤ 4)
        | _ => true) = true := by decide
    have hm := List.all_eq_true.mp hchk r (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hr).1)
    simp only [hr, decide_eq_true_eq] at hm
    rcases hm with ⟨rfl, hr_le⟩
    match w with
    | 0 => exact Nat.lt_irrefl _
    | 1 =>
      have hc1 : twoPCS2PLHistory.commitPos 1 = some 6 := by decide
      rw [hc1, Option.some.injEq] at hc_w
      omega
    | 2 =>
      have hc2 : twoPCS2PLHistory.commitPos 2 = none := by decide
      rw [hc2] at hc_w
      cases hc_w

example :
    twoPCS2PLHistory.WellFormed ∧
    (∀ t : Fin 3, UniformAgreement (stateOf t).decision) ∧
    IsS2PL twoPCS2PLHistory ∧
    IsStrictSerializable twoPCS2PLHistory ∧
    ¬ twoPCS2PLHistory.Committed 2 := by
  have hwf : twoPCS2PLHistory.WellFormed := WellFormed.of_checkTraceWF_fin (by decide)
  let cfg : DistributedTwoPCS2PL (Fin 2) twoPCS2PLHistory :=
    { shardOf := id
      coord := fun _ => 0
      votes := votesOf
      twoPCState := stateOf
      twoPC_reachable := fun t => by
        match t with
        | 0 =>
          exact ⟨trCommit2, (LTS.foldlM_eq_some_iff_mTr (twoPCStep? (0 : Fin 2) (votesOf 0))
            (twoPCStart (Fin 2)) (stateOf 0) trCommit2).mp rfl⟩
        | 1 =>
          exact ⟨trCommit2, (LTS.foldlM_eq_some_iff_mTr (twoPCStep? (0 : Fin 2) (votesOf 1))
            (twoPCStart (Fin 2)) (stateOf 1) trCommit2).mp rfl⟩
        | 2 =>
          exact ⟨trAbort2, (LTS.foldlM_eq_some_iff_mTr (twoPCStep? (0 : Fin 2) (votesOf 2))
            (twoPCStart (Fin 2)) (stateOf 2) trAbort2).mp rfl⟩
      committed_iff_coord_commit := fun t => by
        match t with
        | 0 => exact ⟨fun _ => by decide, fun _ => ⟨2, rfl⟩⟩
        | 1 => exact ⟨fun _ => by decide, fun _ => ⟨6, rfl⟩⟩
        | 2 =>
          refine ⟨fun h => ?_, fun h => ?_⟩
          · obtain ⟨c, hc⟩ := exists_commitPos_iff.mpr h
            have hc2 : twoPCS2PLHistory.commitPos 2 = none := by decide
            rw [hc2] at hc
            cases hc
          · have hab : (stateOf 2).decision 0 = some .abort := by decide
            rw [hab] at h
            cases h
      shard_s2pl := twoPCS2PL_localShard }
  exact ⟨hwf, fun t => cfg.uniformAgreement t, cfg.toIsS2PL,
    isStrictSerializable_of_globalCommitCoupledShardSS2PL hwf cfg,
    cfg.not_committed_of_vote_no ⟨1, rfl⟩⟩

private def trCommitCrash1 : List (TwoPCAction (Fin 2)) :=
  trCommit2 ++ [.crash 1]

private def crashResurrectStateOf : Fin 3 → TwoPCState (Fin 2)
  | 0 => (trCommitCrash1.foldlM (twoPCStep? (0 : Fin 2) (fun _ => .yes))
      (twoPCStart (Fin 2))).getD (twoPCStart (Fin 2))
  | 1 => (trCommit2.foldlM (twoPCStep? (0 : Fin 2) (fun _ => .yes))
      (twoPCStart (Fin 2))).getD (twoPCStart (Fin 2))
  | 2 => twoPCStart (Fin 2)

/-- Interface-boundary witness for `DistributedTwoPCS2PL`:
1. `nonempty_distributedTwoPCS2PL_iff_isS2PL` collapses `Nonempty (DistributedTwoPCS2PL (Fin 2) H)`
   to `IsS2PL H`.
2. Because `twoPCState` attaches independent per-transaction snapshots from `twoPCStart (Fin 2)`
   without coupling `H.Aborted` or `votes`, `DistributedTwoPCS2PL` admits a witness on
   `twoPCS2PLHistory` where shard `1` crashes during transaction `0` yet is resurrected (`alive`)
   for transaction `1`, while aborted transaction `2` has all-`.yes` votes and undecided `.init`
   coordinator state. -/
example :
    (Nonempty (DistributedTwoPCS2PL (Fin 2) twoPCS2PLHistory) ↔ IsS2PL twoPCS2PLHistory) ∧
    ∃ cfg : DistributedTwoPCS2PL (Fin 2) twoPCS2PLHistory,
      (1 : Fin 2) ∉ (cfg.twoPCState 0).alive ∧
      (1 : Fin 2) ∈ (cfg.twoPCState 1).alive ∧
      twoPCS2PLHistory.Aborted 2 ∧
      (∀ s, cfg.votes 2 s = .yes) ∧
      (cfg.twoPCState 2).decision 0 = none := by
  have hdec0 : ∀ s : Fin 2, (crashResurrectStateOf 0).decision s = some .commit := by decide
  let cfg : DistributedTwoPCS2PL (Fin 2) twoPCS2PLHistory :=
    { shardOf := id
      coord := fun _ => 0
      votes := fun _ _ => .yes
      twoPCState := crashResurrectStateOf
      twoPC_reachable := fun t => by
        match t with
        | 0 =>
          exact ⟨trCommitCrash1, (LTS.foldlM_eq_some_iff_mTr
            (twoPCStep? (0 : Fin 2) (fun _ => .yes)) (twoPCStart (Fin 2))
            (crashResurrectStateOf 0) trCommitCrash1).mp rfl⟩
        | 1 =>
          exact ⟨trCommit2, (LTS.foldlM_eq_some_iff_mTr
            (twoPCStep? (0 : Fin 2) (fun _ => .yes)) (twoPCStart (Fin 2))
            (crashResurrectStateOf 1) trCommit2).mp rfl⟩
        | 2 => exact ⟨[], .refl⟩
      committed_iff_coord_commit := fun t => by
        match t with
        | 0 => exact ⟨fun _ => hdec0 0, fun _ => ⟨2, rfl⟩⟩
        | 1 => exact ⟨fun _ => by decide, fun _ => ⟨6, rfl⟩⟩
        | 2 =>
          refine ⟨fun h => ?_, fun h => by simp [crashResurrectStateOf, twoPCStart,
            TwoPCState.decision] at h⟩
          obtain ⟨c, hc⟩ := exists_commitPos_iff.mpr h
          have hc2 : twoPCS2PLHistory.commitPos 2 = none := by decide
          rw [hc2] at hc
          cases hc
      shard_s2pl := fun s =>
        { ww_lock_disjoint := (twoPCS2PL_localShard s).ww_lock_disjoint
          rw_lock_disjoint := (twoPCS2PL_localShard s).rw_lock_disjoint
          local_read_own_write := (twoPCS2PL_localShard s).local_read_own_write
          verOrder_of_lock_handover := (twoPCS2PL_localShard s).verOrder_of_lock_handover
          local_read_from_shard_committed := fun t r k w v hsk _ hr _ => by
            obtain ⟨_, hlt, hfin⟩ := twoPCS2PL_read_from_committed s t r k w v hsk hr
            have hchk : (List.range twoPCS2PLHistory.events.length).all (fun i =>
                match twoPCS2PLHistory.events[i]? with
                | some (.read _ _ (.written wr) _) => decide (wr = 0)
                | _ => true) = true := by decide
            have hm := List.all_eq_true.mp hchk r
              (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hr).1)
            simp only [hr, decide_eq_true_eq] at hm
            subst hm
            exact ⟨hdec0 s, hlt, hfin⟩
          local_read_latest := (twoPCS2PL_localShard s).local_read_latest } }
  exact ⟨nonempty_distributedTwoPCS2PL_iff_isS2PL, cfg,
    (show (1 : Fin 2) ∉ (crashResurrectStateOf 0).alive by decide),
    (show (1 : Fin 2) ∈ (crashResurrectStateOf 1).alive by decide),
    ⟨8, rfl⟩, fun _ => rfl, rfl⟩

end CslibFrontierTests.Distributed.Transactions
