/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Transactions.AdyaDSG
import CslibFrontier.Foundations.Relation.Acyclic

/-!
# Strict Isolation Hierarchy Separations and Concrete Anomalies

This module constructs explicit finite well-formed multi-version histories establishing strict
separations across the item-level transactional isolation hierarchy as an intermediate
formalization step ([BerensonEtAl1995], §4.1-§4.2 pp. 6-9, Table 4 p. 10; [Adya1999],
§3.2 pp. 46-53 & §4.1 p. 69; [FeketeEtAl2005], locator not verified):

1. **Dirty Write (`G0` / `G1c` without `G2-item`):** `dirtyWriteHistory` exhibits a pure
   write-write cycle (`0 —ww→ 1 —ww→ 0`, so `HasG0` and `HasG1c`) with no read events and hence
   `¬ HasG2Item`, refuting `IsSerializable` via `G1c` (`exists_g1c_not_hasG2Item`).
2. **Lost Update (`P4` / `G-single`):** `lostUpdateHistory` satisfies `IsReadCommitted` yet
   exhibits a direct `G-single` cycle (`0 —ww→ 1 —rw→ 0`), refuting `IsSnapshotIsolation`
   (`exists_readCommitted_not_snapshotIsolation`).
3. **Write-Skew (`A5B` / `G2-item`):** `writeSkewHistory` is a 2-transaction, 2-key history with
   explicitly disjoint write sets satisfying `IsSnapshotIsolation` while exhibiting the direct
   2-cycle `0 —rw→ 1 —rw→ 0`, refuting item-level `IsSerializable`
   (`exists_snapshotIsolation_not_serializable_writeSkew`).
4. **Fekete Read-Only Anomaly:** `readOnlyAnomalyHistory` is a 3-transaction, 2-key history under
   `IsSnapshotIsolation` whose transaction `2` is purely read-only (`∀ k, ¬ WritesKey 2 k`) yet
   participates in the direct 3-cycle `0 —wr→ 2 —rw→ 1 —rw→ 0`, refuting item-level
   `IsSerializable` (`exists_snapshotIsolation_readOnlyAnomaly`).
5. **Stale Read After Real-Time Commit:** `nonStrictSerializableHistory` satisfies item-level
   `IsSerializable` (acyclic `DSGEdge`) yet has a 2-cycle `0 —RT→ 1 —rw→ 0` in `StrictDSGEdge`,
   refuting `IsStrictSerializable` (`exists_serializable_not_strictSerializable`).

## Main definitions

* `Cslib.Distributed.Transactions.dirtyWriteHistory`: 2-transaction, 2-key pure write-write cycle
  witness (`G0` / `G1c` without `G2-item`).
* `Cslib.Distributed.Transactions.lostUpdateHistory`: 2-transaction, 1-key Lost Update witness.
* `Cslib.Distributed.Transactions.writeSkewHistory`: 2-transaction, 2-key Write-Skew witness.
* `Cslib.Distributed.Transactions.readOnlyAnomalyHistory`: 3-transaction, 2-key Read-Only
  Anomaly witness.
* `Cslib.Distributed.Transactions.nonStrictSerializableHistory`: 2-transaction, 1-key
  item-level Serializable but non-Strict-Serializable witness.

## Main results

* `Cslib.Distributed.Transactions.exists_g1c_not_hasG2Item`: a pure write-write `G1c` cycle does
  not exhibit `HasG2Item`, yet still violates `IsSerializable`.
* `Cslib.Distributed.Transactions.exists_readCommitted_not_snapshotIsolation`: Read Committed
  does not imply Snapshot Isolation.
* `Cslib.Distributed.Transactions.exists_snapshotIsolation_not_serializable_writeSkew`: Snapshot
  Isolation does not imply item-level Serializability (via Write-Skew with disjoint write sets).
* `Cslib.Distributed.Transactions.exists_snapshotIsolation_readOnlyAnomaly`: Snapshot Isolation
  admits a non-serializable cycle involving a read-only transaction.
* `Cslib.Distributed.Transactions.exists_serializable_not_strictSerializable`: item-level
  Serializability does not imply Strict Serializability.

## References

* [A. Adya, *Weak Consistency: A Generalized Theory and Optimistic Implementations for
  Distributed Transactions*][Adya1999]
* [H. Berenson, P. Bernstein, J. Gray, J. Melton, E. O'Neil, P. O'Neil, *A Critique of ANSI SQL
  Isolation Levels*][BerensonEtAl1995]
* [A. Fekete, D. Liarokapis, E. O'Neil, P. O'Neil, D. Shasha, *Making Snapshot Isolation
  Serializable*][FeketeEtAl2005]
-/

public section

namespace Cslib.Distributed.Transactions

open Relation Cslib.ForMathlib.Relation TxnHistory

/-! ### Shared finite-trace elimination helpers -/

private theorem not_hasG1a_of_all {T K V : Type*} {H : TxnHistory T K V}
    (h : H.events.all (fun e => match e with | .abort _ => false | _ => true) = true) :
    ¬ HasG1a H := by
  rintro ⟨t₁, _, _, _, ⟨i, hi⟩, _⟩
  have hm := List.all_eq_true.mp h (.abort t₁) (List.mem_of_getElem? hi)
  simp at hm

private theorem not_hasUncommittedRead_of_all {T K V : Type*} {H : TxnHistory T K V}
    (h : H.events.all (fun e => match e with | .read _ _ (.written _) _ => false | _ => true) =
      true) :
    ¬ HasUncommittedRead H := by
  rintro ⟨t₁, t₂, k, _, _, _, v, hr⟩
  have hm := List.all_eq_true.mp h (.read t₂ k (.written t₁) v) (List.mem_of_getElem? hr)
  simp at hm

private theorem not_hasG1b_of_all {T K V : Type*} {H : TxnHistory T K V}
    (h : H.events.all (fun e => match e with | .read _ _ (.written _) _ => false | _ => true) =
      true) :
    ¬ HasG1b H := by
  rintro ⟨t₁, t₂, k, v, r, _, _, hr, _⟩
  have hm := List.all_eq_true.mp h (.read t₂ k (.written t₁) v) (List.mem_of_getElem? hr)
  simp at hm

private theorem not_wr_of_all {T K V : Type*} {H : TxnHistory T K V}
    (h : H.events.all (fun e => match e with | .read _ _ (.written _) _ => false | _ => true) =
      true)
    {t₁ t₂ : T} : ¬ WREdge H t₁ t₂ := by
  rintro ⟨_, _, _, k, _, i, v, hi⟩
  have hm := List.all_eq_true.mp h (.read t₂ k (.written t₁) v) (List.mem_of_getElem? hi)
  simp at hm

private def checkDisjointWrites {T K V : Type*} [DecidableEq T] [DecidableEq K]
    (ev : List (TxnEvent T K V)) : Bool :=
  ev.all fun e₁ => ev.all fun e₂ =>
    match e₁, e₂ with
    | .write t₁ k₁ _, .write t₂ k₂ _ => if decide (k₁ = k₂) then decide (t₁ = t₂) else true
    | _, _ => true

private theorem disjoint_writes_of_all {T K V : Type*} [DecidableEq T] [DecidableEq K]
    {H : TxnHistory T K V} (h : checkDisjointWrites H.events = true)
    {t₁ t₂ : T} {k : K} (hne : t₁ ≠ t₂)
    (hw₁ : H.WritesKey t₁ k) (hw₂ : H.WritesKey t₂ k) : False := by
  rcases hw₁ with ⟨_, v₁, hi⟩
  rcases hw₂ with ⟨_, v₂, hj⟩
  have h1 := List.all_eq_true.mp h (.write t₁ k v₁) (List.mem_of_getElem? hi)
  have h2 := List.all_eq_true.mp h1 (.write t₂ k v₂) (List.mem_of_getElem? hj)
  simp only [decide_true, ↓reduceIte, decide_eq_true_eq] at h2
  exact hne h2

private theorem immediateNextVersion_fin_succ {n : ℕ} {K V : Type*}
    {ev : List (TxnEvent (Fin n) K V)} {k : K} {u : Version (Fin n)} {t₂ : Fin n}
    (h : finVerRank u + 1 = finVerRank (.written t₂)) :
    ImmediateNextVersion (TxnHistory.mk ev finVerOrder) k u t₂ := by
  refine ⟨?_, fun m _ _ h₁ h₂ => ?_⟩
  · change finVerRank u < finVerRank (.written t₂)
    omega
  · change finVerRank u < finVerRank (.written m) at h₁
    change finVerRank (.written m) < finVerRank (.written t₂) at h₂
    omega

private theorem immediateNextVersion_of_disjoint {n : ℕ} {K V : Type*}
    {ev : List (TxnEvent (Fin n) K V)} {k : K} {u : Version (Fin n)} {t₂ : Fin n}
    (hord : finVerRank u < finVerRank (.written t₂))
    (hdisj : ∀ {m : Fin n}, m ≠ t₂ →
      (TxnHistory.mk ev finVerOrder).WritesKey m k →
      (TxnHistory.mk ev finVerOrder).WritesKey t₂ k → False)
    (hw₂ : (TxnHistory.mk ev finVerOrder).WritesKey t₂ k) :
    ImmediateNextVersion (TxnHistory.mk ev finVerOrder) k u t₂ := by
  refine ⟨hord, fun m _ hwm _ hlt => ?_⟩
  have hmeq : m = t₂ := by
    by_contra hne
    exact hdisj hne hwm hw₂
  subst hmeq
  exact Nat.lt_irrefl _ hlt

/-- Shared decidable checker discharging `IsSnapshotIsolation` for a finite `Fin n`-indexed
history with `finVerOrder` and pairwise disjoint write sets. -/
private theorem snapshotIsolation_of_disjoint_check {n m : ℕ}
    {ev : List (TxnEvent (Fin n) (Fin m) ℕ)} (snap : Fin n → ℕ)
    (howner : ∀ t : Fin n, (TxnHistory.mk ev finVerOrder).Committed t →
      ∃ e, ev[snap t]? = some e ∧ e.tx = t)
    (hdisj : checkDisjointWrites ev = true)
    (hle : (List.range ev.length).all (fun i =>
      match ev[i]? with
      | some (.read tx _ _ _) => decide (snap tx ≤ i)
      | _ => true) = true)
    (hryow : checkReadYourOwnWrites ev = true)
    (hread : ∀ (t : Fin n) (r : ℕ) (k : Fin m) (w : Fin n) (v : ℕ),
      (TxnHistory.mk ev finVerOrder).Committed t →
      ev[r]? = some (.read t k (.written w) v) → w ≠ t →
      ∃ c_w, (TxnHistory.mk ev finVerOrder).commitPos w = some c_w ∧
        c_w < snap t ∧ (TxnHistory.mk ev finVerOrder).FinalWriteVal w k v)
    (hlatest : (List.range ev.length).all (fun r =>
      match ev[r]? with
      | some (.read t k ver _) =>
        if ver == .written t then true else
          (List.range ev.length).all fun j =>
            match ev[j]? with
            | some (.write w kw _) =>
              if kw == k then
                match (TxnHistory.mk ev finVerOrder).commitPos w with
                | some cw =>
                  if cw < snap t then decide (¬ finVerRank ver < finVerRank (.written w)) else true
                | none => true
              else true
            | _ => true
      | _ => true) = true) :
    IsSnapshotIsolation (TxnHistory.mk ev finVerOrder) := by
  refine ⟨snap, ⟨howner, ?_, ReadYourOwnWrites.of_check hryow, ?_, hread, ?_, ?_⟩⟩
  · intro t r k ver v _ hr
    have hm := List.all_eq_true.mp hle r (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hr).1)
    simp only [hr, decide_eq_true_eq] at hm
    exact hm
  · intro k t₁ t₂ c₁ c₂ hw₁ hw₂ hc₁ hc₂ hlt
    have hne : t₁ ≠ t₂ := fun h => by
      subst h
      rw [hc₁] at hc₂
      cases hc₂
      omega
    exact (disjoint_writes_of_all (H := TxnHistory.mk ev finVerOrder) hdisj hne hw₁ hw₂).elim
  · intro t r k ver v w c_w _ hr hself ⟨j, v', hj⟩ hc_w hlt
    have hm :=
      List.all_eq_true.mp hlatest r (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hr).1)
    simp only [hr, beq_iff_eq, hself, ↓reduceIte] at hm
    have hm' :=
      List.all_eq_true.mp hm j (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hj).1)
    simp only [hj, ↓reduceIte, hc_w, hlt, decide_eq_true_eq] at hm'
    exact hm'
  · intro k t₁ t₂ _ _ hne hw₁ hw₂ _ _
    exact (disjoint_writes_of_all (H := TxnHistory.mk ev finVerOrder) hdisj hne hw₁ hw₂).elim

/-! ### 0. Dirty Write (`G0` / `G1c`): pure write-write cycle without `G2-item` -/

/-- Per-key version rank for `dirtyWriteHistory`: key `0` orders `.written 0 ≪ .written 1` while
key `1` orders `.written 1 ≪ .written 0`. -/
@[expose] def dirtyWriteVerRank : Fin 2 → Version (Fin 2) → ℕ
  | _, .init => 0
  | 0, .written t => t.val + 1
  | 1, .written t => 2 - t.val

/-- Dirty Write (`G0` / `G1c`) history (intermediate step toward [Adya1999], §3.2.1 p. 46, §3.2.2
p. 49, §3.2.4 p. 52) on 2 transactions and 2 keys with no read events: `0` and `1` both write keys
`0` and `1` with opposing version orders (`0 —ww→ 1` on key `0` and `1 —ww→ 0` on key `1`),
exhibiting `HasG0` and `HasG1c` while exhibiting no `RWEdge` and hence `¬ HasG2Item`. -/
@[expose] def dirtyWriteHistory : TxnHistory (Fin 2) (Fin 2) ℕ where
  events :=
    [ .write 0 0 1,
      .write 1 0 2,
      .write 1 1 2,
      .write 0 1 1,
      .commit 0,
      .commit 1 ]
  verOrder k u v := dirtyWriteVerRank k u < dirtyWriteVerRank k v

/-- `dirtyWriteHistory` is well-formed. -/
theorem dirtyWriteHistory_wellFormed : dirtyWriteHistory.WellFormed := by
  have htr := WellFormed.of_checkTraceWF_fin (ev := dirtyWriteHistory.events) (by decide)
  refine ⟨htr.no_event_after_commit, htr.no_event_after_abort, htr.read_written_valid,
    htr.read_init_consistent, fun _ _ => Nat.lt_irrefl _, fun _ _ _ _ => Nat.lt_trans,
    fun k t _ _ => ?_, fun _ _ => Nat.not_lt_zero _, fun k t₁ t₂ _ _ _ _ hne => ?_⟩
  · match k with
    | 0 => exact Nat.zero_lt_succ _
    | 1 => exact Nat.sub_pos_of_lt t.isLt
  · exact Nat.lt_or_gt_of_ne (by
      match k with
      | 0 | 1 => dsimp [dirtyWriteVerRank]; omega)

/-- `dirtyWriteHistory` exhibits a pure write-write cycle `0 —ww→ 1 —ww→ 0` (`HasG0`). -/
theorem dirtyWriteHistory_hasG0 : HasG0 dirtyWriteHistory := by
  have himm01 : ImmediateNextVersion dirtyWriteHistory 0 (.written 0) 1 := by
    refine ⟨Nat.lt_succ_self 1, fun m _ _ h₁ h₂ => ?_⟩
    change 1 < m.val + 1 at h₁
    change m.val + 1 < 2 at h₂
    omega
  have himm10 : ImmediateNextVersion dirtyWriteHistory 1 (.written 1) 0 := by
    refine ⟨Nat.lt_succ_self 1, fun m _ _ h₁ h₂ => ?_⟩
    change 1 < 2 - m.val at h₁
    change 2 - m.val < 2 at h₂
    omega
  have hww01 : WWEdge dirtyWriteHistory 0 1 :=
    ⟨⟨4, rfl⟩, ⟨5, rfl⟩, by decide, 0, ⟨0, 1, rfl⟩, ⟨1, 2, rfl⟩, himm01⟩
  have hww10 : WWEdge dirtyWriteHistory 1 0 :=
    ⟨⟨5, rfl⟩, ⟨4, rfl⟩, by decide, 1, ⟨2, 2, rfl⟩, ⟨3, 1, rfl⟩, himm10⟩
  exact ⟨0, TransGen.head hww01 (TransGen.single hww10)⟩

/-- `dirtyWriteHistory` has no read events and therefore does not exhibit `HasG2Item`. -/
theorem dirtyWriteHistory_not_hasG2Item : ¬ HasG2Item dirtyWriteHistory := by
  rintro ⟨t₁, _, ⟨_, _, _, k, ver, ⟨_, v, hr⟩, _⟩, _⟩
  have hno : dirtyWriteHistory.events.all
      (fun e => match e with | .read _ _ _ _ => false | _ => true) = true := by decide
  have hm := List.all_eq_true.mp hno (.read t₁ k ver v) (List.mem_of_getElem? hr)
  cases hm

/-- **Strict separation (`G1c ⊄ G2-item`):** there exists a finite well-formed history exhibiting a
pure write-write cycle (`HasG0`, hence `HasG1c`) that has no `RWEdge` and therefore does not
exhibit `HasG2Item`, yet still violates `IsSerializable` (intermediate step toward [Adya1999],
§3.2.1 p. 46, §3.2.2 p. 49, §3.2.4 p. 52). -/
theorem exists_g1c_not_hasG2Item :
    ∃ H : TxnHistory (Fin 2) (Fin 2) ℕ,
      H.WellFormed ∧ HasG0 H ∧ HasG1c H ∧ ¬ HasG2Item H ∧ ¬ IsSerializable H :=
  have hg1c : HasG1c dirtyWriteHistory := hasG0_imp_hasG1c dirtyWriteHistory_hasG0
  ⟨dirtyWriteHistory, dirtyWriteHistory_wellFormed, dirtyWriteHistory_hasG0, hg1c,
    dirtyWriteHistory_not_hasG2Item, fun ⟨_, _, _, _, hno1c, _⟩ => hno1c hg1c⟩

/-! ### 1. Lost Update (`P4`): Read Committed but not Snapshot Isolation -/

/-- Lost Update (`P4`) history on 2 transactions and 1 key: both transactions read `.init` (`0`),
then `0` writes `1` and commits, then `1` writes `2` and commits. -/
@[expose] def lostUpdateHistory : TxnHistory (Fin 2) (Fin 1) ℕ where
  events :=
    [ .read 0 0 .init 0,
      .read 1 0 .init 0,
      .write 0 0 1,
      .commit 0,
      .write 1 0 2,
      .commit 1 ]
  verOrder := finVerOrder

/-- `lostUpdateHistory` is well-formed. -/
theorem lostUpdateHistory_wellFormed : lostUpdateHistory.WellFormed :=
  WellFormed.of_checkTraceWF_fin (by decide)

/-- `lostUpdateHistory` satisfies Read Committed. -/
theorem lostUpdateHistory_readCommitted : IsReadCommitted lostUpdateHistory := by
  refine ⟨ReadYourOwnWrites.of_check (by decide), not_hasG1a_of_all (by decide),
    not_hasUncommittedRead_of_all (by decide), not_hasG1b_of_all (by decide), ?_⟩
  rw [not_hasG1c_iff_acyclic]
  refine acyclic_of_rank (f := Fin.val) fun t₁ t₂ he => ?_
  rcases he with ⟨_, _, _, _, _, _, himm⟩ | hwr
  · exact Nat.succ_lt_succ_iff.mp himm.1
  · exact (not_wr_of_all (by decide) hwr).elim

/-- `lostUpdateHistory` exhibits a direct `G-single` cycle (`0 —ww→ 1 —rw→ 0`). -/
theorem lostUpdateHistory_hasGSingle : HasGSingle lostUpdateHistory := by
  have hcom0 : lostUpdateHistory.Committed 0 := ⟨3, rfl⟩
  have hcom1 : lostUpdateHistory.Committed 1 := ⟨5, rfl⟩
  have hrw : RWEdge lostUpdateHistory 1 0 :=
    ⟨hcom1, hcom0, by decide, 0, .init, ⟨1, 0, rfl⟩, ⟨2, 1, rfl⟩,
      immediateNextVersion_fin_succ rfl⟩
  have hww : WWEdge lostUpdateHistory 0 1 :=
    ⟨hcom0, hcom1, by decide, 0, ⟨2, 1, rfl⟩, ⟨4, 2, rfl⟩,
      immediateNextVersion_fin_succ rfl⟩
  exact ⟨1, 0, hrw, TransGen.single (Or.inl hww)⟩

/-- **Strict separation (`Read Committed ⊄ Snapshot Isolation`):** there exists a finite
well-formed history satisfying `IsReadCommitted` that violates `IsSnapshotIsolation` (intermediate
step toward [BerensonEtAl1995], §4.1-§4.2, pp. 6-8; [Adya1999], §3.2.2, pp. 47-49). -/
theorem exists_readCommitted_not_snapshotIsolation :
    ∃ H : TxnHistory (Fin 2) (Fin 1) ℕ,
      H.WellFormed ∧ IsReadCommitted H ∧ ¬ IsSnapshotIsolation H :=
  ⟨lostUpdateHistory, lostUpdateHistory_wellFormed, lostUpdateHistory_readCommitted,
    fun hsi => hsi.toNoGSingle lostUpdateHistory_wellFormed lostUpdateHistory_hasGSingle⟩

/-! ### 2. Write-Skew (`A5B`): Snapshot Isolation but not Serializable -/

/-- Write-Skew history (intermediate step toward [BerensonEtAl1995], §4.2, A5B Write Skew, p. 8;
Table 4, p. 10) on 2 transactions and 2 keys: `0` reads `x=1, y=1` and writes `x=0`; `1` reads
`x=1, y=1` and writes `y=0`. Their write sets are disjoint, so Snapshot Isolation admits the
execution, yet `0 —rw→ 1 —rw→ 0` forms a direct DSG cycle. -/
@[expose] def writeSkewHistory : TxnHistory (Fin 2) (Fin 2) ℕ where
  events :=
    [ .read 0 0 .init 1,
      .read 1 0 .init 1,
      .read 0 1 .init 1,
      .read 1 1 .init 1,
      .write 0 0 0,
      .write 1 1 0,
      .commit 0,
      .commit 1 ]
  verOrder := finVerOrder

/-- `writeSkewHistory` is well-formed. -/
theorem writeSkewHistory_wellFormed : writeSkewHistory.WellFormed :=
  WellFormed.of_checkTraceWF_fin (by decide)

/-- Transactions `0` and `1` have disjoint write sets in `writeSkewHistory`. -/
theorem writeSkewHistory_disjoint_writes {t₁ t₂ : Fin 2} {k : Fin 2}
    (hne : t₁ ≠ t₂) (hw₁ : writeSkewHistory.WritesKey t₁ k)
    (hw₂ : writeSkewHistory.WritesKey t₂ k) : False :=
  disjoint_writes_of_all (by decide) hne hw₁ hw₂

/-- `writeSkewHistory` satisfies operational Snapshot Isolation. -/
theorem writeSkewHistory_snapshotIsolation : IsSnapshotIsolation writeSkewHistory := by
  refine snapshotIsolation_of_disjoint_check (fun t : Fin 2 => t.val) ?_ (by decide) (by decide)
    (by decide) ?_ (by decide)
  · intro t _
    match t with
    | ⟨0, _⟩ => exact ⟨.read 0 0 .init 1, rfl, rfl⟩
    | ⟨1, _⟩ => exact ⟨.read 1 0 .init 1, rfl, rfl⟩
  · intro t r k w v _ hr _
    have hno : writeSkewHistory.events.all
        (fun e => match e with | .read _ _ (.written _) _ => false | _ => true) = true := by
      decide
    have hm := List.all_eq_true.mp hno (.read t k (.written w) v) (List.mem_of_getElem? hr)
    cases hm

/-- `writeSkewHistory` exhibits the direct 2-cycle `0 —rw→ 1 —rw→ 0`. -/
theorem writeSkewHistory_rw_cycle :
    RWEdge writeSkewHistory 0 1 ∧ RWEdge writeSkewHistory 1 0 := by
  have hcom0 : writeSkewHistory.Committed 0 := ⟨6, rfl⟩
  have hcom1 : writeSkewHistory.Committed 1 := ⟨7, rfl⟩
  have himm01 : ImmediateNextVersion writeSkewHistory 1 .init 1 :=
    immediateNextVersion_of_disjoint (Nat.zero_lt_succ 1)
      (fun hne => writeSkewHistory_disjoint_writes hne) ⟨5, 0, rfl⟩
  exact
    ⟨⟨hcom0, hcom1, by decide, 1, .init, ⟨2, 1, rfl⟩, ⟨5, 0, rfl⟩, himm01⟩,
     ⟨hcom1, hcom0, by decide, 0, .init, ⟨1, 1, rfl⟩, ⟨4, 0, rfl⟩,
        immediateNextVersion_fin_succ rfl⟩⟩

/-- **Strict separation (`Snapshot Isolation ⊄ item-level Serializability` via Write-Skew)**
(intermediate step toward [BerensonEtAl1995], §4.2, A5B Write Skew, p. 8; Table 4, p. 10): there
exists a finite well-formed 2-transaction, 2-key history with disjoint write sets satisfying
`IsSnapshotIsolation` while exhibiting a direct 2-cycle `0 —rw→ 1 —rw→ 0`, refuting
`IsSerializable`. -/
theorem exists_snapshotIsolation_not_serializable_writeSkew :
    ∃ H : TxnHistory (Fin 2) (Fin 2) ℕ,
      H.WellFormed ∧ IsSnapshotIsolation H ∧
      (∀ k, ¬ (H.WritesKey 0 k ∧ H.WritesKey 1 k)) ∧
      RWEdge H 0 1 ∧ RWEdge H 1 0 ∧ ¬ IsSerializable H := by
  obtain ⟨h01, h10⟩ := writeSkewHistory_rw_cycle
  refine ⟨writeSkewHistory, writeSkewHistory_wellFormed, writeSkewHistory_snapshotIsolation,
    fun _ ⟨hw₀, hw₁⟩ => writeSkewHistory_disjoint_writes (by decide) hw₀ hw₁,
    h01, h10, fun ⟨_, _, _, _, _, h2item⟩ =>
      h2item ⟨0, 1, h01, TransGen.single (Or.inr (Or.inr h10))⟩⟩

/-! ### 3. Fekete Read-Only Anomaly under Snapshot Isolation -/

/-- Fekete Read-Only Anomaly history (intermediate step toward [FeketeEtAl2005], locator not
verified) on 3 transactions (`0 = T₁`, `1 = T₂`, `2 = T_ro`) and 2 keys (`0 = x`, `1 = y`): `T₁`
updates `y` and commits; concurrent `T₂` reads initial `x, y` and later updates `x`; read-only
`T_ro` starts between the two commits, reading initial `x` and `T₁`'s `y`, creating the direct
cycle `0 —wr→ 2 —rw→ 1 —rw→ 0`. -/
@[expose] def readOnlyAnomalyHistory : TxnHistory (Fin 3) (Fin 2) ℕ where
  events :=
    [ .read 0 1 .init 0,
      .read 1 0 .init 0,
      .read 1 1 .init 0,
      .write 0 1 20,
      .commit 0,
      .read 2 0 .init 0,
      .read 2 1 (.written 0) 20,
      .commit 2,
      .write 1 0 11,
      .commit 1 ]
  verOrder := finVerOrder

/-- `readOnlyAnomalyHistory` is well-formed. -/
theorem readOnlyAnomalyHistory_wellFormed : readOnlyAnomalyHistory.WellFormed :=
  WellFormed.of_checkTraceWF_fin (by decide)

/-- Transaction `2` is read-only in `readOnlyAnomalyHistory`. -/
theorem readOnlyAnomalyHistory_readOnly (k : Fin 2) :
    ¬ readOnlyAnomalyHistory.WritesKey 2 k := by
  rintro ⟨_, v, hi⟩
  have hno : readOnlyAnomalyHistory.events.all
      (fun e => match e with | .write 2 _ _ => false | _ => true) = true := by decide
  have hm := List.all_eq_true.mp hno (.write 2 k v) (List.mem_of_getElem? hi)
  simp at hm

/-- `readOnlyAnomalyHistory` satisfies operational Snapshot Isolation. -/
theorem readOnlyAnomalyHistory_snapshotIsolation : IsSnapshotIsolation readOnlyAnomalyHistory := by
  let snap : Fin 3 → ℕ
    | 0 => 0
    | 1 => 1
    | 2 => 5
  refine snapshotIsolation_of_disjoint_check snap ?_ (by decide) (by decide) (by decide) ?_
    (by decide)
  · intro t _
    match t with
    | ⟨0, _⟩ => exact ⟨.read 0 1 .init 0, rfl, rfl⟩
    | ⟨1, _⟩ => exact ⟨.read 1 0 .init 0, rfl, rfl⟩
    | ⟨2, _⟩ => exact ⟨.read 2 0 .init 0, rfl, rfl⟩
  · intro t r k w v _ hr _
    have hchk : readOnlyAnomalyHistory.events.all (fun e =>
        match e with
        | .read tx key (.written wr) val => decide (tx = 2 ∧ key = 1 ∧ wr = 0 ∧ val = 20)
        | _ => true) = true := by decide
    have hm := List.all_eq_true.mp hchk (.read t k (.written w) v) (List.mem_of_getElem? hr)
    simp only [decide_eq_true_eq] at hm
    rcases hm with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨4, by decide, by decide, 3, rfl, fun j v' hj => ?_⟩
    have hfin : (List.range readOnlyAnomalyHistory.events.length).all (fun i =>
        match readOnlyAnomalyHistory.events[i]? with
        | some (.write 0 1 _) => decide (i ≤ 3)
        | _ => true) = true := by decide
    have hj' : readOnlyAnomalyHistory.events[j]? = some (.write 0 1 v') := hj
    have hm' := List.all_eq_true.mp hfin j (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hj').1)
    simp only [hj', decide_eq_true_eq] at hm'
    exact hm'

/-- **Fekete Read-Only Anomaly under Snapshot Isolation** (intermediate step toward
[FeketeEtAl2005], locator not verified): there exists a finite well-formed 3-transaction Snapshot
Isolation history containing a committed read-only transaction `t_ro` that participates in a direct
`G2-item` DSG cycle, refuting `IsSerializable`. -/
theorem exists_snapshotIsolation_readOnlyAnomaly :
    ∃ (H : TxnHistory (Fin 3) (Fin 2) ℕ) (t_ro : Fin 3),
      H.WellFormed ∧ IsSnapshotIsolation H ∧
      H.Committed t_ro ∧ (∀ k, ¬ H.WritesKey t_ro k) ∧
      TransGen (DSGEdge H) t_ro t_ro ∧ ¬ IsSerializable H := by
  have hcom0 : readOnlyAnomalyHistory.Committed 0 := ⟨4, rfl⟩
  have hcom1 : readOnlyAnomalyHistory.Committed 1 := ⟨9, rfl⟩
  have hcom2 : readOnlyAnomalyHistory.Committed 2 := ⟨7, rfl⟩
  have hwr02 : WREdge readOnlyAnomalyHistory 0 2 :=
    ⟨hcom0, hcom2, by decide, 1, ⟨3, 20, rfl⟩, ⟨6, 20, rfl⟩⟩
  have himm21 : ImmediateNextVersion readOnlyAnomalyHistory 0 .init 1 :=
    immediateNextVersion_of_disjoint (Nat.zero_lt_succ 1)
      (fun hne => disjoint_writes_of_all (H := readOnlyAnomalyHistory) (by decide) hne) ⟨8, 11, rfl⟩
  have hrw21 : RWEdge readOnlyAnomalyHistory 2 1 :=
    ⟨hcom2, hcom1, by decide, 0, .init, ⟨5, 0, rfl⟩, ⟨8, 11, rfl⟩, himm21⟩
  have hrw10 : RWEdge readOnlyAnomalyHistory 1 0 :=
    ⟨hcom1, hcom0, by decide, 1, .init, ⟨2, 0, rfl⟩, ⟨3, 20, rfl⟩,
      immediateNextVersion_fin_succ rfl⟩
  have hpath12 : TransGen (DSGEdge readOnlyAnomalyHistory) 1 2 :=
    TransGen.head (Or.inr (Or.inr hrw10)) (TransGen.single (Or.inr (Or.inl hwr02)))
  have hcyc : TransGen (DSGEdge readOnlyAnomalyHistory) 2 2 :=
    TransGen.head (Or.inr (Or.inr hrw21)) hpath12
  exact ⟨readOnlyAnomalyHistory, 2, readOnlyAnomalyHistory_wellFormed,
    readOnlyAnomalyHistory_snapshotIsolation, hcom2, readOnlyAnomalyHistory_readOnly,
    hcyc, fun ⟨_, _, _, _, _, h2item⟩ => h2item ⟨2, 1, hrw21, hpath12⟩⟩

/-! ### 4. Serializable but not Strict Serializable -/

/-- Stale-read history on 2 transactions and 1 key: `0` writes `x=1` and commits before `1` starts,
yet `1` reads the initial version `.init` (`0`). Its DSG contains only `1 —rw→ 0` (acyclic),
while `DSGEdge ∪ RealTimeOrder` has the 2-cycle `0 —RT→ 1 —rw→ 0`. -/
@[expose] def nonStrictSerializableHistory : TxnHistory (Fin 2) (Fin 1) ℕ where
  events :=
    [ .write 0 0 1,
      .commit 0,
      .read 1 0 .init 0,
      .commit 1 ]
  verOrder := finVerOrder

/-- `nonStrictSerializableHistory` is well-formed. -/
theorem nonStrictSerializableHistory_wellFormed : nonStrictSerializableHistory.WellFormed :=
  WellFormed.of_checkTraceWF_fin (by decide)

/-- `nonStrictSerializableHistory` is item-level Serializable (`DSGEdge` has only `1 → 0`). -/
theorem nonStrictSerializableHistory_serializable :
    IsSerializable nonStrictSerializableHistory := by
  refine isSerializable_iff_acyclic.mpr ⟨ReadYourOwnWrites.of_check (by decide),
    not_hasG1a_of_all (by decide), not_hasUncommittedRead_of_all (by decide),
    not_hasG1b_of_all (by decide), ?_⟩
  refine acyclic_of_rank (f := fun t : Fin 2 => 1 - t.val) fun t₁ t₂ he => ?_
  rcases he with ⟨_, _, hne, k, hw₁, hw₂, _⟩ | hwr | ⟨_, _, _, k, ver, hr, hw, _⟩
  · exact (disjoint_writes_of_all (by decide) hne hw₁ hw₂).elim
  · exact (not_wr_of_all (by decide) hwr).elim
  · rcases hr with ⟨i, v₁, hi⟩
    rcases hw with ⟨j, v₂, hj⟩
    have h1 : t₁ = 1 := by
      have hall : nonStrictSerializableHistory.events.all
          (fun e => match e with | .read tx _ _ _ => decide (tx = 1) | _ => true) = true := by
        decide
      simpa using List.all_eq_true.mp hall (.read t₁ k ver v₁) (List.mem_of_getElem? hi)
    have h2 : t₂ = 0 := by
      have hall : nonStrictSerializableHistory.events.all
          (fun e => match e with | .write tx _ _ => decide (tx = 0) | _ => true) = true := by
        decide
      simpa using List.all_eq_true.mp hall (.write t₂ k v₂) (List.mem_of_getElem? hj)
    subst h1
    subst h2
    decide

/-- **Strict separation (`item-level Serializability ⊄ Strict Serializability`):** there exists a
finite well-formed history satisfying `IsSerializable` whose `DSGEdge ∪ RealTimeOrder` has a cycle,
refuting `IsStrictSerializable`. -/
theorem exists_serializable_not_strictSerializable :
    ∃ H : TxnHistory (Fin 2) (Fin 1) ℕ,
      H.WellFormed ∧ IsSerializable H ∧ ¬ IsStrictSerializable H := by
  have hrt : nonStrictSerializableHistory.RealTimeOrder 0 1 :=
    ⟨1, 2, by decide, by decide, by omega⟩
  have hrw : RWEdge nonStrictSerializableHistory 1 0 :=
    ⟨⟨3, rfl⟩, ⟨1, rfl⟩, by decide, 0, .init, ⟨2, 0, rfl⟩, ⟨0, 1, rfl⟩,
      immediateNextVersion_fin_succ rfl⟩
  refine ⟨nonStrictSerializableHistory, nonStrictSerializableHistory_wellFormed,
    nonStrictSerializableHistory_serializable, fun ⟨_, _, _, _, hacyc⟩ => ?_⟩
  exact hacyc.irrefl 0
    (TransGen.head (Or.inr hrt) (TransGen.single (Or.inl (Or.inr (Or.inr hrw)))))

end Cslib.Distributed.Transactions
