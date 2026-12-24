/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Transactions.History
public import Cslib.Foundations.Relation.Defs
public import Mathlib.Logic.Relation
import CslibFrontier.Foundations.Relation.Acyclic

/-!
# Adya Direct Serialization Graph (DSG) and Transactional Isolation Hierarchy

This module provides an intermediate formalization step toward Adya's generalized dependency-graph
(DSG) framework for transactional isolation levels ([Adya1999], Ch. 3-4: §3.1.4 pp. 40-43,
§3.2 pp. 46-53, §4.1 p. 69, §4.3.1 pp. 80-82, Fig. 4-16 p. 93; [AdyaLiskovONeil2000], locator not
verified) together with Berenson et al.'s operational Snapshot Isolation specification
([BerensonEtAl1995], §4.2, pp. 7-9).

## Scope and model conventions

* **Well-formedness precondition (`H.WellFormed`):** The isolation predicates
  (`IsReadUncommitted`, `IsReadCommitted`, `IsSnapshotIsolation`, `IsSerializable`,
  `IsStrictSerializable`) do not bundle `H.WellFormed`; callers must supply `H.WellFormed`
  alongside them when stating or invoking hierarchy implications and protocol soundness theorems.
  Conversely, `H.ReadYourOwnWrites` is kept separate from `TxnHistory.WellFormed` and enforced
  directly by `IsReadCommitted`, `SnapshotIsolationWitness`, `IsSerializable`, and
  `IsStrictSerializable`.
* **Direct immediate-successor DSG edges:** The three Adya item-level dependency relations
  `WWEdge`, `WREdge`, and `RWEdge` relate distinct committed transactions (`t₁ ≠ t₂`). Both
  `WWEdge` and `RWEdge` use immediate version succession (`ImmediateNextVersion`) among committed
  writers of key `k`, matching direct DSG dependencies rather than transitive version jumps.
* **Item-level scope (`G2-item`, not full predicate-level `PL-3`):** Predicate-level dependencies
  (phantom reads, predicate `G2`) are outside this item-level module. Accordingly, `IsSerializable`
  formalizes item-level serializability
  (`H.ReadYourOwnWrites ∧ ¬ HasG1a ∧ ¬ HasUncommittedRead ∧ ¬ HasG1b ∧ ¬ HasG1c ∧ ¬ HasG2Item`,
  corresponding to Adya's item-only `PL-2.99` / `G1 + G2-item`-free level with intra-transaction
  read-your-own-writes rather than full predicate-level `PL-3`), which is equivalent to requiring
  `ReadYourOwnWrites` and forbidding `G1a`, uncommitted reads, `G1b`, and all `DSGEdge` cycles
  (`isSerializable_iff_acyclic`). `IsStrictSerializable` additionally requires acyclicity of
  `DSGEdge ∪ RealTimeOrder`.
* **Incomplete histories (`HasUncommittedRead`) and `ReadYourOwnWrites`:** Because
  `TxnHistory.WellFormed` permits incomplete (in-flight) transactions that neither commit nor abort
  and does not force intra-transaction read-your-own-writes, `IsReadCommitted`, `IsSerializable`,
  and `IsStrictSerializable` require `H.ReadYourOwnWrites` and forbid both aborted reads (`HasG1a`)
  and reads from any non-committed transaction (`HasUncommittedRead`).
* **Operational Snapshot Isolation (`IsSnapshotIsolation`):** Specified via a snapshot-position
  witness `SnapshotIsolationWitness H snapPos` requiring: each committed transaction takes its
  snapshot at its first event position (one of its own event positions at or before all of its
  events, including reads, writes, and commit), satisfies intra-transaction `ReadYourOwnWrites`,
  observes for non-self reads the latest committed version strictly before its snapshot (with its
  final write value), has version order agreeing with commit order, and satisfies
  **First-Committer-Wins** (no overlapping `[snapPos, commitPos]` intervals for distinct committed
  writers of the same key).

## Main definitions

* `Cslib.Distributed.Transactions.ImmediateNextVersion`: immediate succession among committed
  writers in `H.verOrder k`.
* `Cslib.Distributed.Transactions.WWEdge`, `Cslib.Distributed.Transactions.WREdge`,
  `Cslib.Distributed.Transactions.RWEdge`, `Cslib.Distributed.Transactions.WW_WREdge`,
  `Cslib.Distributed.Transactions.DSGEdge`, `Cslib.Distributed.Transactions.StrictDSGEdge`: direct
  write-write, write-read, anti-dependency, combined DSG, and strict-DSG relations.
* `Cslib.Distributed.Transactions.HasG0`, `Cslib.Distributed.Transactions.HasG1a`,
  `Cslib.Distributed.Transactions.HasUncommittedRead`, `Cslib.Distributed.Transactions.HasG1b`,
  `Cslib.Distributed.Transactions.HasG1c`, `Cslib.Distributed.Transactions.HasGSingle`,
  `Cslib.Distributed.Transactions.HasG2Item`: item-level isolation phenomena.
* `Cslib.Distributed.Transactions.IsReadUncommitted`,
  `Cslib.Distributed.Transactions.IsReadCommitted`,
  `Cslib.Distributed.Transactions.SnapshotIsolationWitness`,
  `Cslib.Distributed.Transactions.IsSnapshotIsolation`,
  `Cslib.Distributed.Transactions.IsSerializable`,
  `Cslib.Distributed.Transactions.IsStrictSerializable`: isolation level predicates.

## Main results

* `Cslib.Distributed.Transactions.hasG1c_or_hasG2Item_iff_exists_dsgCycle`,
  `Cslib.Distributed.Transactions.not_hasG1c_and_not_hasG2Item_iff_acyclic`: exact equivalence
  between forbidding both `G1c` and `G2-item` and acyclicity of `DSGEdge`.
* `Cslib.Distributed.Transactions.isSerializable_iff_acyclic`: item-level Serializability
  (`PL-2.99`) is equivalent to `ReadYourOwnWrites` plus forbidding `G1a`, uncommitted reads, `G1b`,
  and all `DSGEdge` cycles.
* `Cslib.Distributed.Transactions.noDirtyOrIntermediateReads_of_read_from_committed`: shared
  elimination of `HasG1a`, `HasUncommittedRead`, and `HasG1b` from committed-read visibility.
* `Cslib.Distributed.Transactions.IsStrictSerializable.toSerializable`: Strict Serializability
  implies item-level Serializability.
* `Cslib.Distributed.Transactions.IsSerializable.toReadCommitted`: item-level Serializability
  implies Read Committed.
* `Cslib.Distributed.Transactions.IsSnapshotIsolation.toReadCommitted`: operational Snapshot
  Isolation satisfies `ReadYourOwnWrites` and forbids `G1a`, uncommitted reads, `G1b`, and `G1c`
  (`IsReadCommitted`).
* `Cslib.Distributed.Transactions.IsSnapshotIsolation.toNoGSingle`: operational Snapshot
  Isolation forbids every single-anti-dependency cycle (`G-single`).
* `Cslib.Distributed.Transactions.IsReadCommitted.toReadUncommitted`: Read Committed implies Read
  Uncommitted (`¬ G0`).

## References

* [A. Adya, *Weak Consistency: A Generalized Theory and Optimistic Implementations for
  Distributed Transactions*][Adya1999]
* [A. Adya, B. Liskov, P. O'Neil, *Generalized Isolation Level
  Definitions*][AdyaLiskovONeil2000]
* [H. Berenson, P. Bernstein, J. Gray, J. Melton, E. O'Neil, P. O'Neil, *A Critique of ANSI SQL
  Isolation Levels*][BerensonEtAl1995]
-/

public section

namespace Cslib.Distributed.Transactions

open Relation Cslib.ForMathlib.Relation

variable {T K V : Type*}

/-! ### Adya Direct Serialization Graph (DSG) edges -/

/-- Version `.written t₂` is the immediate successor of version `u` among committed writers of key
`k` in `H.verOrder k`: `u ≪_k .written t₂` and no committed writer `m` of `k` lies strictly
between `u` and `.written t₂`. -/
@[expose] def ImmediateNextVersion (H : TxnHistory T K V) (k : K) (u : Version T) (t₂ : T) :
    Prop :=
  H.verOrder k u (.written t₂) ∧
    ∀ m, H.Committed m → H.WritesKey m k → H.verOrder k u (.written m) →
      ¬ H.verOrder k (.written m) (.written t₂)

/-- **Direct Write-Write dependency (`T₁ —ww→ T₂`)** (intermediate step toward [Adya1999], §3.1.4,
Definition 5, p. 42): distinct committed transactions `t₁` and `t₂` both write key `k` with
`.written t₂` immediately succeeding `.written t₁` among committed writers of `k`. -/
@[expose] def WWEdge (H : TxnHistory T K V) (t₁ t₂ : T) : Prop :=
  H.Committed t₁ ∧ H.Committed t₂ ∧ t₁ ≠ t₂ ∧
    ∃ k, H.WritesKey t₁ k ∧ H.WritesKey t₂ k ∧ ImmediateNextVersion H k (.written t₁) t₂

/-- **Direct Write-Read dependency (`T₁ —wr→ T₂`)** (intermediate step toward [Adya1999], §3.1.4,
Definition 2, p. 40): distinct committed transactions `t₁` and `t₂` where `t₁` writes `k` and
`t₂` reads `.written t₁` of `k`. -/
@[expose] def WREdge (H : TxnHistory T K V) (t₁ t₂ : T) : Prop :=
  H.Committed t₁ ∧ H.Committed t₂ ∧ t₁ ≠ t₂ ∧
    ∃ k, H.WritesKey t₁ k ∧ H.ReadsVersion t₂ k (.written t₁)

/-- **Direct Read-Write anti-dependency (`T₁ —rw→ T₂`)** (intermediate step toward [Adya1999],
§3.1.4, Definition 4, p. 41): distinct committed transactions `t₁` and `t₂` where `t₁` reads version
`ver` of `k`, `t₂` writes `k`, and `.written t₂` immediately succeeds `ver` among committed writers
of `k`. -/
@[expose] def RWEdge (H : TxnHistory T K V) (t₁ t₂ : T) : Prop :=
  H.Committed t₁ ∧ H.Committed t₂ ∧ t₁ ≠ t₂ ∧
    ∃ k ver, H.ReadsVersion t₁ k ver ∧ H.WritesKey t₂ k ∧ ImmediateNextVersion H k ver t₂

/-- Combined `ww ∪ wr` dependency edge (used for `G1c` and `G-single`). -/
@[expose, nolint defsWithUnderscore] def WW_WREdge (H : TxnHistory T K V) (t₁ t₂ : T) : Prop :=
  WWEdge H t₁ t₂ ∨ WREdge H t₁ t₂

/-- Direct Serialization Graph edge (`ww ∪ wr ∪ rw`) (intermediate step toward [Adya1999], §3.1.4,
Definition 8, p. 43). -/
@[expose] def DSGEdge (H : TxnHistory T K V) (t₁ t₂ : T) : Prop :=
  WWEdge H t₁ t₂ ∨ WREdge H t₁ t₂ ∨ RWEdge H t₁ t₂

/-- Combined DSG and real-time precedence edge (`DSGEdge ∪ RealTimeOrder`) for item-level Strict
Serializability. -/
@[expose] def StrictDSGEdge [DecidableEq T] (H : TxnHistory T K V) (t₁ t₂ : T) : Prop :=
  DSGEdge H t₁ t₂ ∨ H.RealTimeOrder t₁ t₂

/-- Every `WW_WREdge` is a `DSGEdge`. -/
theorem WW_WREdge.toDSGEdge {H : TxnHistory T K V} {t₁ t₂ : T} (h : WW_WREdge H t₁ t₂) :
    DSGEdge H t₁ t₂ :=
  h.elim Or.inl (fun hwr => Or.inr (Or.inl hwr))

/-- A `DSGEdge` is either a `WW_WREdge` or an `RWEdge`. -/
theorem dsgEdge_iff_ww_wr_or_rw {H : TxnHistory T K V} {t₁ t₂ : T} :
    DSGEdge H t₁ t₂ ↔ WW_WREdge H t₁ t₂ ∨ RWEdge H t₁ t₂ := by
  simp only [DSGEdge, WW_WREdge]
  tauto

/-- Every `DSGEdge` connects two distinct committed transactions. -/
theorem DSGEdge.committed_and_ne {H : TxnHistory T K V} {t₁ t₂ : T} (h : DSGEdge H t₁ t₂) :
    H.Committed t₁ ∧ H.Committed t₂ ∧ t₁ ≠ t₂ := by
  rcases h with ⟨h₁, h₂, hne, _⟩ | ⟨h₁, h₂, hne, _⟩ | ⟨h₁, h₂, hne, _⟩ <;> exact ⟨h₁, h₂, hne⟩

/-! ### Adya generalized phenomena -/

/-- **Phenomenon `G0` (Write Cycles / Dirty Writes)** (intermediate step toward [Adya1999], §3.2.1,
Phenomenon G0, p. 46): a directed cycle of `WWEdge` dependencies. -/
@[expose] def HasG0 (H : TxnHistory T K V) : Prop :=
  ∃ t, TransGen (WWEdge H) t t

/-- **Phenomenon `G1a` (Aborted Reads)** (intermediate step toward [Adya1999], §3.2.2, Phenomenon
G1a, p. 48): a committed transaction reads a version written by an aborted transaction. -/
@[expose] def HasG1a (H : TxnHistory T K V) : Prop :=
  ∃ t₁ t₂ k, H.Committed t₂ ∧ H.Aborted t₁ ∧ H.ReadsVersion t₂ k (.written t₁)

/-- **Uncommitted Reads** (dirty-read guard for incomplete finite histories): a committed
transaction reads a version written by a transaction that never commits (covering both aborted
writers `HasG1a` and in-flight writers that neither commit nor abort). -/
@[expose] def HasUncommittedRead (H : TxnHistory T K V) : Prop :=
  ∃ t₁ t₂ k, H.Committed t₂ ∧ ¬ H.Committed t₁ ∧ H.ReadsVersion t₂ k (.written t₁)

/-- In a well-formed history, every aborted read (`HasG1a`) is an uncommitted read. -/
theorem HasG1a.toHasUncommittedRead {H : TxnHistory T K V} (hwf : H.WellFormed) (h : HasG1a H) :
    HasUncommittedRead H :=
  let ⟨t₁, t₂, k, hc₂, ha₁, hr⟩ := h
  ⟨t₁, t₂, k, hc₂, fun hc₁ => hwf.not_committed_and_aborted hc₁ ha₁, hr⟩

/-- **Phenomenon `G1b` (Intermediate Reads)** (intermediate step toward [Adya1999], §3.2.2,
Phenomenon G1b, p. 48): a committed transaction `t₂` reads a version of `k` written by another
transaction
`t₁ ≠ t₂` that is not `t₁`'s final modification of `k` (either the observed value differs from
`t₁`'s final write value, or `t₁` performs a subsequent write to `k` after the read). -/
@[expose] def HasG1b (H : TxnHistory T K V) : Prop :=
  ∃ (t₁ t₂ : T) (k : K) (v : V) (r : ℕ),
    H.Committed t₂ ∧ t₁ ≠ t₂ ∧ H.events[r]? = some (.read t₂ k (.written t₁) v) ∧
      (¬ H.FinalWriteVal t₁ k v ∨
        ∃ (w : ℕ) (v' : V), r < w ∧ H.events[w]? = some (.write t₁ k v'))

/-- **Phenomenon `G1c` (Circular Information Flow)** (intermediate step toward [Adya1999], §3.2.2,
Phenomenon G1c, p. 49): a directed cycle of `WWEdge ∪ WREdge` dependencies. -/
@[expose] def HasG1c (H : TxnHistory T K V) : Prop :=
  ∃ t, TransGen (WW_WREdge H) t t

/-- **Phenomenon `G-single` (Single Anti-dependency Cycles)** (intermediate step toward
[Adya1999], §4.1, Phenomenon G-single, p. 69): a DSG cycle containing exactly one `RWEdge` and one
or more `WW`/`WR` edges. -/
@[expose] def HasGSingle (H : TxnHistory T K V) : Prop :=
  ∃ t₁ t₂, RWEdge H t₁ t₂ ∧ TransGen (WW_WREdge H) t₂ t₁

/-- **Phenomenon `G2-item` (Item Anti-dependency Cycles)** (intermediate step toward [Adya1999],
§3.2.4, Phenomenon G2-item, p. 52): a directed cycle in the item-level Direct Serialization Graph
`DSGEdge` containing one or more item-anti-dependency (`RWEdge`) edges. Pure `ww`/`wr` cycles
(`HasG1c`) do not exhibit `HasG2Item`. -/
@[expose] def HasG2Item (H : TxnHistory T K V) : Prop :=
  ∃ t₁ t₂, RWEdge H t₁ t₂ ∧ TransGen (DSGEdge H) t₂ t₁

/-- Absence of `G0` is equivalent to acyclicity of `WWEdge`. -/
@[simp]
theorem not_hasG0_iff_acyclic {H : TxnHistory T K V} :
    ¬ HasG0 H ↔ Acyclic (WWEdge H) :=
  ⟨fun h => ⟨fun t ht => h ⟨t, ht⟩⟩, fun h ⟨t, ht⟩ => h.irrefl t ht⟩

/-- Absence of `G1c` is equivalent to acyclicity of `WW_WREdge`. -/
@[simp]
theorem not_hasG1c_iff_acyclic {H : TxnHistory T K V} :
    ¬ HasG1c H ↔ Acyclic (WW_WREdge H) :=
  ⟨fun h => ⟨fun t ht => h ⟨t, ht⟩⟩, fun h ⟨t, ht⟩ => h.irrefl t ht⟩

/-- Every `G2-item` anti-dependency cycle yields a directed cycle in `DSGEdge`. -/
theorem HasG2Item.exists_dsgCycle {H : TxnHistory T K V} (h : HasG2Item H) :
    ∃ t, TransGen (DSGEdge H) t t :=
  let ⟨t₁, _, hrw, hpath⟩ := h
  ⟨t₁, TransGen.head (Or.inr (Or.inr hrw)) hpath⟩

/-- Every nonempty `DSGEdge` walk either consists solely of `WW_WREdge` steps or traverses at least
one `RWEdge`. -/
private theorem transGen_dsgEdge_ww_wr_or_rw {H : TxnHistory T K V} {a b : T}
    (h : TransGen (DSGEdge H) a b) :
    TransGen (WW_WREdge H) a b ∨
      ∃ x y, ReflTransGen (DSGEdge H) a x ∧ RWEdge H x y ∧ ReflTransGen (DSGEdge H) y b := by
  induction h with
  | single hab =>
    rcases dsgEdge_iff_ww_wr_or_rw.mp hab with hww_wr | hrw
    · exact Or.inl (TransGen.single hww_wr)
    · exact Or.inr ⟨a, _, ReflTransGen.refl, hrw, ReflTransGen.refl⟩
  | @tail u v hab hbc ih =>
    rcases ih with hww_wr | ⟨x, y, hax, hrw, hyu⟩
    · rcases dsgEdge_iff_ww_wr_or_rw.mp hbc with hbc' | hrw
      · exact Or.inl (hww_wr.tail hbc')
      · exact Or.inr ⟨u, v, hab.to_reflTransGen, hrw, ReflTransGen.refl⟩
    · exact Or.inr ⟨x, y, hax, hrw, hyu.tail hbc⟩

/-- A directed cycle in `DSGEdge` exists iff the history exhibits either `G1c` (a pure `ww`/`wr`
cycle) or `G2-item` (a cycle containing at least one `rw` anti-dependency edge) ([Adya1999],
§3.2.2 p. 49 & §3.2.4 p. 52). -/
theorem hasG1c_or_hasG2Item_iff_exists_dsgCycle {H : TxnHistory T K V} :
    HasG1c H ∨ HasG2Item H ↔ ∃ t, TransGen (DSGEdge H) t t := by
  constructor
  · rintro (⟨t, ht⟩ | h2)
    · exact ⟨t, TransGen.mono (fun _ _ => WW_WREdge.toDSGEdge) t t ht⟩
    · exact h2.exists_dsgCycle
  · rintro ⟨t, ht⟩
    rcases transGen_dsgEdge_ww_wr_or_rw ht with hww_wr | ⟨x, y, htx, hrw, hyt⟩
    · exact Or.inl ⟨t, hww_wr⟩
    · rcases ReflTransGen.cases_head (hyt.trans htx) with heq | ⟨_, hyz, hzx⟩
      · exact (hrw.2.2.1 heq.symm).elim
      · exact Or.inr ⟨x, y, hrw, TransGen.head' hyz hzx⟩

/-- Forbidding both `G1c` and `G2-item` is equivalent to acyclicity of `DSGEdge` ([Adya1999],
§3.2.4, pp. 52-53). -/
theorem not_hasG1c_and_not_hasG2Item_iff_acyclic {H : TxnHistory T K V} :
    (¬ HasG1c H ∧ ¬ HasG2Item H) ↔ Acyclic (DSGEdge H) := by
  rw [← not_or, hasG1c_or_hasG2Item_iff_exists_dsgCycle]
  exact ⟨fun h => ⟨fun t ht => h ⟨t, ht⟩⟩, fun h ⟨t, ht⟩ => h.irrefl t ht⟩

/-- Every `G0` cycle is a `G1c` cycle. -/
theorem hasG0_imp_hasG1c {H : TxnHistory T K V} (h : HasG0 H) : HasG1c H :=
  let ⟨t, ht⟩ := h
  ⟨t, TransGen.mono (fun _ _ => Or.inl) t t ht⟩

/-- Every `G-single` cycle is a `G2-item` cycle ([Adya1999], §3.2.4 p. 52 & §4.1 p. 69). -/
theorem hasGSingle_imp_hasG2Item {H : TxnHistory T K V} (h : HasGSingle H) : HasG2Item H :=
  let ⟨t₁, t₂, hrw, hpath⟩ := h
  ⟨t₁, t₂, hrw, TransGen.mono (fun _ _ => WW_WREdge.toDSGEdge) t₂ t₁ hpath⟩

/-- Shared dirty-read and intermediate-read elimination: if every non-self read by a committed
transaction observes a writer committed strictly before the read with its final written value, then
`H` has no `G1a` (aborted reads), no `HasUncommittedRead`, and no `G1b` (intermediate reads). -/
theorem noDirtyOrIntermediateReads_of_read_from_committed [DecidableEq T]
    {H : TxnHistory T K V} (hwf : H.WellFormed)
    (hread : ∀ (t : T) (r : ℕ) (k : K) (w : T) (v : V),
      H.Committed t → H.events[r]? = some (.read t k (.written w) v) → w ≠ t →
      ∃ c_w, H.commitPos w = some c_w ∧ c_w < r ∧ H.FinalWriteVal w k v) :
    ¬ HasG1a H ∧ ¬ HasUncommittedRead H ∧ ¬ HasG1b H := by
  have hnoUnc : ¬ HasUncommittedRead H := by
    rintro ⟨t₁, t₂, k, hcom₂, hnc₁, r, v, hr⟩
    by_cases heq : t₁ = t₂
    · exact hnc₁ (heq ▸ hcom₂)
    · obtain ⟨c₁, hc₁, _, _⟩ := hread t₂ r k t₁ v hcom₂ hr heq
      exact hnc₁ (TxnHistory.exists_commitPos_iff.mp ⟨c₁, hc₁⟩)
  refine ⟨fun hg1a => hnoUnc (hg1a.toHasUncommittedRead hwf), hnoUnc, ?_⟩
  rintro ⟨t₁, t₂, k, v, r, hcom₂, hne, hr, hnotFinal | ⟨w, v', hrw, hwEv⟩⟩
  · obtain ⟨_, _, _, hfin⟩ := hread t₂ r k t₁ v hcom₂ hr hne
    exact hnotFinal hfin
  · obtain ⟨c₁, hc₁, hlt, _⟩ := hread t₂ r k t₁ v hcom₂ hr hne
    have hwc : w ≤ c₁ := hwf.le_commitPos_of_getElem? hc₁ hwEv rfl
    omega

/-! ### Isolation levels -/

/-- **Read Uncommitted (`PL-1`)** (intermediate step toward [Adya1999], §3.2.1, PL-1, p. 46):
forbids write cycles (`G0`). -/
@[expose] def IsReadUncommitted (H : TxnHistory T K V) : Prop :=
  ¬ HasG0 H

/-- **Read Committed (`PL-2`)** (intermediate step toward [Adya1999], §3.2.2, PL-2, pp. 47-49):
requires intra-transaction `ReadYourOwnWrites` and forbids aborted reads (`G1a`), uncommitted reads
on incomplete histories (`HasUncommittedRead`), intermediate reads (`G1b`), and circular
information flow (`G1c`). -/
@[expose] def IsReadCommitted (H : TxnHistory T K V) : Prop :=
  H.ReadYourOwnWrites ∧ ¬ HasG1a H ∧ ¬ HasUncommittedRead H ∧ ¬ HasG1b H ∧ ¬ HasG1c H

/-- Operational **Snapshot Isolation** witness (intermediate step toward [BerensonEtAl1995], §4.2,
p. 7; [FeketeEtAl2005], locator not verified) certifying that `snapPos : T → ℕ` assigns each
committed transaction a snapshot cut satisfying intra-transaction `ReadYourOwnWrites`, committed
snapshot reads, commit-ordered versions, and First-Committer-Wins. -/
structure SnapshotIsolationWitness [DecidableEq T] (H : TxnHistory T K V)
    (snapPos : T → ℕ) : Prop where
  /-- Each committed transaction's snapshot occurs at one of its own event positions (ensuring
  `snapPos t ≤ commitPos t` and `snapPos t ≠ commitPos t'` for `t ≠ t'`). -/
  snap_owner : ∀ t, H.Committed t → ∃ e, H.events[snapPos t]? = some e ∧ e.tx = t
  /-- Every event of a committed transaction (read, write, commit, or abort) occurs at or after its
  snapshot position. Together with `snap_owner`, this pins `snapPos t` to `t`'s start position. -/
  snap_le_event :
    ∀ (t : T) (i : ℕ) (e : TxnEvent T K V),
      H.Committed t → H.events[i]? = some e → e.tx = t → snapPos t ≤ i
  /-- Intra-transaction read-your-own-writes consistency. -/
  read_own_write : H.ReadYourOwnWrites
  /-- Per-key version order agrees with commit order on committed writers. -/
  verOrder_of_commitPos_lt :
    ∀ k t₁ t₂ c₁ c₂,
      H.WritesKey t₁ k → H.WritesKey t₂ k →
      H.commitPos t₁ = some c₁ → H.commitPos t₂ = some c₂ →
      c₁ < c₂ → H.verOrder k (.written t₁) (.written t₂)
  /-- Non-self reads of `.written w` observe a writer `w` committed strictly before `snapPos t`
  with its final write value. -/
  read_from_committed :
    ∀ (t : T) (r : ℕ) (k : K) (w : T) (v : V),
      H.Committed t → H.events[r]? = some (.read t k (.written w) v) → w ≠ t →
      ∃ c_w, H.commitPos w = some c_w ∧ c_w < snapPos t ∧ H.FinalWriteVal w k v
  /-- Non-self reads observe the latest version of `k` committed strictly before `snapPos t`. -/
  read_latest :
    ∀ (t : T) (r : ℕ) (k : K) (ver : Version T) (v : V) (w : T) (c_w : ℕ),
      H.Committed t → H.events[r]? = some (.read t k ver v) → ver ≠ .written t →
      H.WritesKey w k → H.commitPos w = some c_w → c_w < snapPos t →
      ¬ H.verOrder k ver (.written w)
  /-- **First-Committer-Wins (FCW):** no two distinct committed writers of the same key have
  overlapping `[snapPos, commitPos]` intervals. -/
  firstCommitterWins :
    ∀ k t₁ t₂ c₁ c₂,
      t₁ ≠ t₂ → H.WritesKey t₁ k → H.WritesKey t₂ k →
      H.commitPos t₁ = some c₁ → H.commitPos t₂ = some c₂ →
      c₁ < snapPos t₂ ∨ c₂ < snapPos t₁

/-- **Snapshot Isolation (`SI`)** (intermediate step toward [BerensonEtAl1995], §4.2, p. 7): there
exists a snapshot position assignment `snapPos` satisfying `SnapshotIsolationWitness H snapPos`. -/
@[expose] def IsSnapshotIsolation [DecidableEq T] (H : TxnHistory T K V) : Prop :=
  ∃ snapPos : T → ℕ, SnapshotIsolationWitness H snapPos

/-- **Item-level Serializability (`PL-2.99` / item-only `G1 + G2-item`-free)** (intermediate step
toward [Adya1999], §3.2.4, PL-2.99, pp. 52-53; Figure 3-6, p. 53): requires intra-transaction
`ReadYourOwnWrites` and forbids aborted reads (`G1a`), uncommitted reads, intermediate reads
(`G1b`), circular information flow (`G1c`), and item anti-dependency cycles (`G2-item`), which is
equivalent to `ReadYourOwnWrites` together with forbidding `G1a`, uncommitted reads, `G1b`, and
all `DSGEdge` cycles (`isSerializable_iff_acyclic`). Predicate-level phantom cycles (`G2` of full
`PL-3`) are out of scope of this item-level history model. -/
@[expose] def IsSerializable (H : TxnHistory T K V) : Prop :=
  H.ReadYourOwnWrites ∧ ¬ HasG1a H ∧ ¬ HasUncommittedRead H ∧ ¬ HasG1b H ∧ ¬ HasG1c H ∧
    ¬ HasG2Item H

/-- Item-level Serializability (`PL-2.99`: `G1 + G2-item`-free plus `ReadYourOwnWrites` and no
uncommitted reads) is equivalent to `ReadYourOwnWrites` together with forbidding `G1a`, uncommitted
reads, `G1b`, and all `DSGEdge` cycles ([Adya1999], §3.2.4, pp. 52-53). -/
theorem isSerializable_iff_acyclic {H : TxnHistory T K V} :
    IsSerializable H ↔
      H.ReadYourOwnWrites ∧ ¬ HasG1a H ∧ ¬ HasUncommittedRead H ∧ ¬ HasG1b H ∧
        Acyclic (DSGEdge H) := by
  simp only [IsSerializable, not_hasG1c_and_not_hasG2Item_iff_acyclic]

/-- **Item-level Strict Serializability** (item-level serializability respecting real-time order):
requires `ReadYourOwnWrites` and forbids `G1a`, uncommitted reads, `G1b`, and any cycle in
`DSGEdge ∪ RealTimeOrder`. -/
@[expose] def IsStrictSerializable [DecidableEq T] (H : TxnHistory T K V) : Prop :=
  H.ReadYourOwnWrites ∧ ¬ HasG1a H ∧ ¬ HasUncommittedRead H ∧ ¬ HasG1b H ∧
    Acyclic (StrictDSGEdge H)

/-! ### Snapshot Isolation edge-ordering lemmas -/

namespace SnapshotIsolationWitness

variable [DecidableEq T] {H : TxnHistory T K V} {snapPos : T → ℕ}

/-- Every read by a committed transaction occurs at or after its snapshot position. -/
theorem snap_le_read (hsi : SnapshotIsolationWitness H snapPos)
    (t : T) (r : ℕ) (k : K) (ver : Version T) (v : V)
    (hcom : H.Committed t) (hr : H.events[r]? = some (.read t k ver v)) : snapPos t ≤ r :=
  hsi.snap_le_event t r (.read t k ver v) hcom hr rfl

/-- Every committed transaction satisfies `snapPos t ≤ c` where `commitPos t = some c`. -/
theorem snap_le_commit (hsi : SnapshotIsolationWitness H snapPos) (hwf : H.WellFormed)
    {t : T} {c : ℕ} (hc : H.commitPos t = some c) : snapPos t ≤ c := by
  obtain ⟨e, he, hetx⟩ := hsi.snap_owner t (TxnHistory.exists_commitPos_iff.mp ⟨c, hc⟩)
  exact hwf.le_commitPos_of_getElem? hc he hetx

/-- Distinct committed transactions cannot have `snapPos t₁ = commitPos t₂`. -/
theorem snap_ne_commit_of_ne (hsi : SnapshotIsolationWitness H snapPos)
    {t₁ t₂ : T} {c₂ : ℕ} (hcom₁ : H.Committed t₁) (hc₂ : H.commitPos t₂ = some c₂)
    (hne : t₁ ≠ t₂) : snapPos t₁ ≠ c₂ := by
  intro heq
  obtain ⟨e, he, hetx⟩ := hsi.snap_owner t₁ hcom₁
  rw [heq, TxnHistory.getElem?_of_commitPos hc₂, Option.some.injEq] at he
  subst he
  exact hne hetx.symm

/-- Under Snapshot Isolation, per-key version order on committed writers implies commit order. -/
theorem commitPos_lt_of_verOrder (hsi : SnapshotIsolationWitness H snapPos) (hwf : H.WellFormed)
    {k : K} {t₁ t₂ : T} {c₁ c₂ : ℕ}
    (hw₁ : H.WritesKey t₁ k) (hw₂ : H.WritesKey t₂ k)
    (hc₁ : H.commitPos t₁ = some c₁) (hc₂ : H.commitPos t₂ = some c₂)
    (hord : H.verOrder k (.written t₁) (.written t₂)) : c₁ < c₂ :=
  hwf.commitPos_lt_of_verOrder_of_mono hc₁ hc₂
    (hsi.verOrder_of_commitPos_lt k t₂ t₁ c₂ c₁ hw₂ hw₁ hc₂ hc₁) hord

/-- Every `WWEdge` under Snapshot Isolation satisfies `commitPos t₁ < snapPos t₂ ≤ commitPos t₂`. -/
theorem commitPos_lt_snapPos_of_ww (hsi : SnapshotIsolationWitness H snapPos) (hwf : H.WellFormed)
    {t₁ t₂ : T} (hww : WWEdge H t₁ t₂) :
    ∃ c₁ c₂, H.commitPos t₁ = some c₁ ∧ H.commitPos t₂ = some c₂ ∧
      c₁ < snapPos t₂ ∧ snapPos t₂ ≤ c₂ := by
  rcases hww with ⟨hcom₁, hcom₂, hne, k, hw₁, hw₂, himm⟩
  obtain ⟨c₁, hc₁⟩ := TxnHistory.exists_commitPos_iff.mpr hcom₁
  obtain ⟨c₂, hc₂⟩ := TxnHistory.exists_commitPos_iff.mpr hcom₂
  have hlt : c₁ < c₂ := hsi.commitPos_lt_of_verOrder hwf hw₁ hw₂ hc₁ hc₂ himm.1
  have hs₁ : snapPos t₁ ≤ c₁ := hsi.snap_le_commit hwf hc₁
  have hs₂ : snapPos t₂ ≤ c₂ := hsi.snap_le_commit hwf hc₂
  rcases hsi.firstCommitterWins k t₁ t₂ c₁ c₂ hne hw₁ hw₂ hc₁ hc₂ with h | h
  · exact ⟨c₁, c₂, hc₁, hc₂, h, hs₂⟩
  · omega

/-- Every `WREdge` under Snapshot Isolation satisfies `commitPos t₁ < snapPos t₂ ≤ commitPos t₂`. -/
theorem commitPos_lt_snapPos_of_wr (hsi : SnapshotIsolationWitness H snapPos) (hwf : H.WellFormed)
    {t₁ t₂ : T} (hwr : WREdge H t₁ t₂) :
    ∃ c₁ c₂, H.commitPos t₁ = some c₁ ∧ H.commitPos t₂ = some c₂ ∧
      c₁ < snapPos t₂ ∧ snapPos t₂ ≤ c₂ := by
  rcases hwr with ⟨_, hcom₂, hne, k, _, r, v, hr⟩
  obtain ⟨c₁, hc₁, hlt, _⟩ := hsi.read_from_committed t₂ r k t₁ v hcom₂ hr hne
  obtain ⟨c₂, hc₂⟩ := TxnHistory.exists_commitPos_iff.mpr hcom₂
  exact ⟨c₁, c₂, hc₁, hc₂, hlt, hsi.snap_le_commit hwf hc₂⟩

/-- Every `WW_WREdge` under Snapshot Isolation satisfies
`commitPos t₁ < snapPos t₂ ≤ commitPos t₂`. -/
theorem commitPos_lt_snapPos_of_ww_wr (hsi : SnapshotIsolationWitness H snapPos)
    (hwf : H.WellFormed) {t₁ t₂ : T} (he : WW_WREdge H t₁ t₂) :
    ∃ c₁ c₂, H.commitPos t₁ = some c₁ ∧ H.commitPos t₂ = some c₂ ∧
      c₁ < snapPos t₂ ∧ snapPos t₂ ≤ c₂ :=
  he.elim (hsi.commitPos_lt_snapPos_of_ww hwf) (hsi.commitPos_lt_snapPos_of_wr hwf)

/-- Every `WW_WREdge` under Snapshot Isolation strictly increases `commitPos`. -/
theorem commitPos_lt_commitPos_of_ww_wr (hsi : SnapshotIsolationWitness H snapPos)
    (hwf : H.WellFormed) {t₁ t₂ : T} (he : WW_WREdge H t₁ t₂) :
    ∃ c₁ c₂, H.commitPos t₁ = some c₁ ∧ H.commitPos t₂ = some c₂ ∧ c₁ < c₂ := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hlt, hle⟩ := hsi.commitPos_lt_snapPos_of_ww_wr hwf he
  exact ⟨c₁, c₂, hc₁, hc₂, Nat.lt_of_lt_of_le hlt hle⟩

/-- Every `RWEdge` under Snapshot Isolation satisfies `snapPos t₁ < commitPos t₂`. -/
theorem snapPos_lt_commitPos_of_rw (hsi : SnapshotIsolationWitness H snapPos) (hwf : H.WellFormed)
    {t₁ t₂ : T} (hrw : RWEdge H t₁ t₂) :
    ∃ c₂, H.commitPos t₂ = some c₂ ∧ snapPos t₁ < c₂ := by
  rcases hrw with ⟨hcom₁, hcom₂, hne, k, ver, ⟨r, v, hr⟩, hw₂, himm⟩
  obtain ⟨c₂, hc₂⟩ := TxnHistory.exists_commitPos_iff.mpr hcom₂
  refine ⟨c₂, hc₂, ?_⟩
  by_cases hself : ver = .written t₁
  · subst hself
    obtain ⟨c₁, hc₁⟩ := TxnHistory.exists_commitPos_iff.mpr hcom₁
    have hw₁ : H.WritesKey t₁ k := hwf.writesKey_of_read_written hr
    have hlt := hsi.commitPos_lt_of_verOrder hwf hw₁ hw₂ hc₁ hc₂ himm.1
    have hs₁ := hsi.snap_le_commit hwf hc₁
    omega
  · have hge : snapPos t₁ ≤ c₂ := by
      by_contra hlt
      exact hsi.read_latest t₁ r k ver v t₂ c₂ hcom₁ hr hself hw₂ hc₂ (Nat.lt_of_not_ge hlt) himm.1
    exact Nat.lt_of_le_of_ne hge (hsi.snap_ne_commit_of_ne hcom₁ hc₂ hne)

/-- Along any nonempty `WW_WREdge` path `t₁ —(ww|wr)+→ t₂`, `commitPos t₁ < snapPos t₂`. -/
theorem commitPos_lt_snapPos_of_transGen_ww_wr (hsi : SnapshotIsolationWitness H snapPos)
    (hwf : H.WellFormed) {t₁ t₂ : T} (hp : TransGen (WW_WREdge H) t₁ t₂) :
    ∃ c₁, H.commitPos t₁ = some c₁ ∧ c₁ < snapPos t₂ := by
  induction hp with
  | single he =>
    obtain ⟨c₁, _, hc₁, _, hlt, _⟩ := hsi.commitPos_lt_snapPos_of_ww_wr hwf he
    exact ⟨c₁, hc₁, hlt⟩
  | @tail b c _ hbc ih =>
    obtain ⟨c₁, hc₁, hlt₁⟩ := ih
    obtain ⟨cb, _, hcb, _, hlt₂, _⟩ := hsi.commitPos_lt_snapPos_of_ww_wr hwf hbc
    have hsb : snapPos b ≤ cb := hsi.snap_le_commit hwf hcb
    exact ⟨c₁, hc₁, by omega⟩

end SnapshotIsolationWitness

/-! ### Complete isolation hierarchy inclusion theorems -/

/-- **Item-level Strict Serializability implies item-level Serializability.** -/
theorem IsStrictSerializable.toSerializable [DecidableEq T] {H : TxnHistory T K V}
    (h : IsStrictSerializable H) : IsSerializable H := by
  rcases h with ⟨hryow, h1a, hunc, h1b, hacyc⟩
  refine isSerializable_iff_acyclic.mpr ⟨hryow, h1a, hunc, h1b, ⟨fun t ht => ?_⟩⟩
  exact hacyc.irrefl t (TransGen.mono (fun _ _ => Or.inl) t t ht)

/-- **Item-level Serializability implies Read Committed** (intermediate step toward [Adya1999],
§3.2.4-§3.2.5, pp. 52-53). -/
theorem IsSerializable.toReadCommitted {H : TxnHistory T K V} (h : IsSerializable H) :
    IsReadCommitted H :=
  let ⟨hryow, h1a, hunc, h1b, hg1c, _⟩ := h
  ⟨hryow, h1a, hunc, h1b, hg1c⟩

/-- **Read Committed implies Read Uncommitted** (intermediate step toward [Adya1999],
§3.2.1-§3.2.2, pp. 46-49). -/
theorem IsReadCommitted.toReadUncommitted {H : TxnHistory T K V} (h : IsReadCommitted H) :
    IsReadUncommitted H :=
  let ⟨_, _, _, _, hg1c⟩ := h
  fun hg0 => hg1c (hasG0_imp_hasG1c hg0)

/-- **Operational Snapshot Isolation implies Read Committed (`ReadYourOwnWrites`, `G1`-free, and
uncommitted-read-free)** (intermediate step toward [Adya1999], §3.2.2, pp. 47-49;
[BerensonEtAl1995], §4.2, Remark 8, p. 8). -/
theorem IsSnapshotIsolation.toReadCommitted [DecidableEq T] {H : TxnHistory T K V}
    (hsi : IsSnapshotIsolation H) (hwf : H.WellFormed) : IsReadCommitted H := by
  rcases hsi with ⟨snapPos, hw⟩
  have ⟨hno1a, hnoUnc, hno1b⟩ := noDirtyOrIntermediateReads_of_read_from_committed hwf
    fun t r k w v hcom hr hne => by
      obtain ⟨c_w, hc_w, hlt, hfin⟩ := hw.read_from_committed t r k w v hcom hr hne
      have hsr : snapPos t ≤ r := hw.snap_le_read t r k (.written w) v hcom hr
      exact ⟨c_w, hc_w, Nat.lt_of_lt_of_le hlt hsr, hfin⟩
  refine ⟨hw.read_own_write, hno1a, hnoUnc, hno1b, ?_⟩
  rw [not_hasG1c_iff_acyclic]
  refine acyclic_of_rank (f := H.commitRank) fun t₁ t₂ he => ?_
  obtain ⟨c₁, c₂, hc₁, hc₂, hlt⟩ := hw.commitPos_lt_commitPos_of_ww_wr hwf he
  rw [TxnHistory.commitRank_of_commitPos hc₁, TxnHistory.commitRank_of_commitPos hc₂]
  exact hlt

/-- **Operational Snapshot Isolation forbids `G-single`** (single anti-dependency cycles;
intermediate step toward [Adya1999], §4.1, p. 69, §4.3.1, pp. 80-82, & Figure 4-16, p. 93;
[AdyaLiskovONeil2000], locator not verified). -/
theorem IsSnapshotIsolation.toNoGSingle [DecidableEq T] {H : TxnHistory T K V}
    (hsi : IsSnapshotIsolation H) (hwf : H.WellFormed) : ¬ HasGSingle H := by
  rcases hsi with ⟨snapPos, hw⟩
  rintro ⟨t₁, t₂, hrw, hpath⟩
  obtain ⟨c₂, hc₂, hlt₁⟩ := hw.snapPos_lt_commitPos_of_rw hwf hrw
  obtain ⟨c₂', hc₂', hlt₂⟩ := hw.commitPos_lt_snapPos_of_transGen_ww_wr hwf hpath
  rw [hc₂, Option.some.injEq] at hc₂'
  omega

end Cslib.Distributed.Transactions
