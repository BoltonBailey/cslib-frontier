/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.BallsToSlots.Spec
public import CslibFrontier.DataStructure.Dictionary.Dynamic.Spec
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.ConcHelpers

/-!
# Generic Two-Tier Sharded Epoch Trajectories and `(Seed 0, Seed 1)` Bridge

Pure combinatorial trajectory semantics for a two-tier sharded dynamic dictionary (bounded-capacity
primary tier `cap` per shard `i : ι` backed by a LIFO overflow queue per shard) driven by
`Cslib.DataStructure.Dictionary.Dynamic.Op U` and `Dynamic.spec`, together with the KickTree
`(Seed 0, Seed 1)` coordinate bridge `cubbyPairOfSeeds01`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.ShardedTrajState`, `stepShardedTraj`,
  `runShardedTrajAux`, `runShardedTraj`, `ShardedInitSpec`: generic per-shard primary-tier
  `BallsToSlots.Op` log, LIFO overflow queue, step/fold transitions, and epoch-initial partition
  invariant over an arbitrary shard type `ι`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.cubbyPairOfSeeds01`: `(Seed 0, Seed 1)`
  deterministic `(fac, cLocal)` cubby coordinate pair.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.shardedInitSpec_empty`,
  `runShardedTraj_props`: empty initialization and full pointwise trajectory invariant across all
  `Dynamic.Op U` sequences (`query`, primary `insert`, overwrite, overflow spill, primary `delete`
  with LIFO refill, overflow `delete`, and absent `delete`).
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.encodeKey_cubbyPair_eq_cubbyPairOfSeeds01`:
  projection identity relating `encodeKey` to `cubbyPairOfSeeds01`.

## Interface lemmas

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.runShardedTraj_nil`,
  `runShardedTrajAux_append`, `runShardedTraj_append_singleton`:
  trajectory composition `simp` lemmas.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.DataStructure
open Cslib.DataStructure.Dictionary
open Finset

/-! ### Section 1: Generic two-tier sharded trajectory and invariant -/

/-- Per-shard primary operation log and LIFO overflow queue for a two-tier sharded dictionary. -/
structure ShardedTrajState (ι : Type*) (U : ℕ) : Type _ where
  /-- Primary-tier `BallsToSlots.Op (Fin U)` sequence executed on shard `i`. -/
  primaryOps : ι → List (BallsToSlots.Op (Fin U))
  /-- Current LIFO overflow queue of keys spilled from shard `i`. -/
  overflowQueue : ι → List (Fin U)

/-- Single-step pure transition of `ShardedTrajState` under shard map `shardOf : Fin U → ι` and
initial primary sets `initPrimary : ι → Finset (Fin U)`. -/
@[expose] def stepShardedTraj {ι : Type*} [DecidableEq ι] {U : ℕ}
    (cap : ℕ) (shardOf : Fin U → ι) (initPrimary : ι → Finset (Fin U))
    (M : Dictionary.State U) (st : ShardedTrajState ι U) (op : Dynamic.Op U) :
    ShardedTrajState ι U :=
  match op with
  | .query _ => st
  | .insert u _ =>
    if (M u).isSome then st
    else
      let i := shardOf u
      let pres := BallsToSlots.activeSetFrom (initPrimary i) (st.primaryOps i)
      if #pres < cap then
        { primaryOps := Function.update st.primaryOps i
            (st.primaryOps i ++ [BallsToSlots.Op.insert u])
          overflowQueue := st.overflowQueue }
      else
        { primaryOps := st.primaryOps
          overflowQueue := Function.update st.overflowQueue i (u :: st.overflowQueue i) }
  | .delete u =>
    if (M u).isNone then st
    else
      let i := shardOf u
      let pres := BallsToSlots.activeSetFrom (initPrimary i) (st.primaryOps i)
      if u ∈ pres then
        match st.overflowQueue i with
        | [] =>
          { primaryOps := Function.update st.primaryOps i
              (st.primaryOps i ++ [BallsToSlots.Op.delete u])
            overflowQueue := st.overflowQueue }
        | u₂ :: qRest =>
          { primaryOps := Function.update st.primaryOps i
              (st.primaryOps i ++ [BallsToSlots.Op.delete u, BallsToSlots.Op.insert u₂])
            overflowQueue := Function.update st.overflowQueue i qRest }
      else
        { primaryOps := st.primaryOps
          overflowQueue := Function.update st.overflowQueue i ((st.overflowQueue i).erase u) }

/-- Auxiliary fold running `stepShardedTraj` across a dynamic operation list from `(M, st)`. -/
@[expose] def runShardedTrajAux {ι : Type*} [DecidableEq ι] {U : ℕ}
    (cap : ℕ) (shardOf : Fin U → ι) (initPrimary : ι → Finset (Fin U)) :
    Dictionary.State U → ShardedTrajState ι U → List (Dynamic.Op U) → ShardedTrajState ι U
  | _, st, [] => st
  | M, st, op :: ops =>
    runShardedTrajAux cap shardOf initPrimary (Dynamic.step M op).1
      (stepShardedTraj cap shardOf initPrimary M st op) ops

/-- Full sharded trajectory state after executing `ops` from `(M₀, initPrimary, initOverflow)`. -/
@[expose] def runShardedTraj {ι : Type*} [DecidableEq ι] {U : ℕ}
    (cap : ℕ) (shardOf : Fin U → ι) (initPrimary : ι → Finset (Fin U))
    (initOverflow : ι → List (Fin U)) (M₀ : Dictionary.State U) (ops : List (Dynamic.Op U)) :
    ShardedTrajState ι U :=
  runShardedTrajAux cap shardOf initPrimary M₀ ⟨fun _ => [], initOverflow⟩ ops

@[simp] theorem runShardedTraj_nil {ι : Type*} [DecidableEq ι] {U : ℕ}
    (cap : ℕ) (shardOf : Fin U → ι) (initPrimary : ι → Finset (Fin U))
    (initOverflow : ι → List (Fin U)) (M₀ : Dictionary.State U) :
    runShardedTraj cap shardOf initPrimary initOverflow M₀ [] = ⟨fun _ => [], initOverflow⟩ :=
  rfl

/-- Composition law for `runShardedTrajAux` over list concatenation. -/
theorem runShardedTrajAux_append {ι : Type*} [DecidableEq ι] {U : ℕ} (V n_max : ℕ)
    (cap : ℕ) (shardOf : Fin U → ι) (initPrimary : ι → Finset (Fin U))
    (M : Dictionary.State U) (st : ShardedTrajState ι U) (ops₁ ops₂ : List (Dynamic.Op U)) :
    runShardedTrajAux cap shardOf initPrimary M st (ops₁ ++ ops₂) =
      runShardedTrajAux cap shardOf initPrimary ((Dynamic.spec U V n_max).run M ops₁).1
        (runShardedTrajAux cap shardOf initPrimary M st ops₁) ops₂ := by
  induction ops₁ generalizing M st with
  | nil => rfl
  | cons _ _ ih => exact ih _ _

/-- Single-step append unfolding for `runShardedTraj`. -/
theorem runShardedTraj_append_singleton {ι : Type*} [DecidableEq ι] {U : ℕ} (V n_max : ℕ)
    (cap : ℕ) (shardOf : Fin U → ι) (initPrimary : ι → Finset (Fin U))
    (initOverflow : ι → List (Fin U)) (M₀ : Dictionary.State U)
    (ops : List (Dynamic.Op U)) (op : Dynamic.Op U) :
    runShardedTraj cap shardOf initPrimary initOverflow M₀ (ops ++ [op]) =
      stepShardedTraj cap shardOf initPrimary ((Dynamic.spec U V n_max).run M₀ ops).1
        (runShardedTraj cap shardOf initPrimary initOverflow M₀ ops) op :=
  runShardedTrajAux_append V n_max cap shardOf initPrimary M₀ ⟨fun _ => [], initOverflow⟩ ops [op]

/-- Pointwise epoch-initial primary/overflow partition invariant on a shard domain `P : ι → Prop`.
-/
structure ShardedInitSpec {ι : Type*} [DecidableEq ι] {U : ℕ} (cap : ℕ) (P : ι → Prop)
    (shardOf : Fin U → ι) (M₀ : Dictionary.State U)
    (initPrimary : ι → Finset (Fin U)) (initOverflow : ι → List (Fin U)) : Prop where
  /-- Each admissible shard's initial primary set has size at most `cap`. -/
  card_initPrimary_le : ∀ i, P i → #(initPrimary i) ≤ cap
  /-- Each admissible shard's initial overflow queue is duplicate-free. -/
  nodup_initOverflow : ∀ i, P i → (initOverflow i).Nodup
  /-- Initial primary and overflow keys in shard `i` are disjoint. -/
  disj_init : ∀ i, P i → Disjoint (initPrimary i) (initOverflow i).toFinset
  /-- Initial primary and overflow keys partition `{y ∈ dom M₀ | shardOf y = i}`. -/
  union_init : ∀ i, P i →
    initPrimary i ∪ (initOverflow i).toFinset =
      (Dictionary.dom M₀).filter fun y => shardOf y = i
  /-- Whenever `initOverflow i` is nonempty, `initPrimary i` fills all `cap` slots. -/
  full_of_initOverflow : ∀ i, P i → initOverflow i ≠ [] → #(initPrimary i) = cap

/-- `ShardedInitSpec` holds trivially for `Dictionary.empty U` with empty sets and queues. -/
theorem shardedInitSpec_empty {ι : Type*} [DecidableEq ι] {U : ℕ} (cap : ℕ) (P : ι → Prop)
    (shardOf : Fin U → ι) :
    ShardedInitSpec cap P shardOf (Dictionary.empty U) (fun _ => ∅) (fun _ => []) :=
  ⟨by simp, by simp, by simp, by simp, by simp⟩

private def ShardInv {ι : Type*} [DecidableEq ι] {U : ℕ} (V n_max cap : ℕ)
    (shardOf : Fin U → ι) (M₀ : Dictionary.State U) (initPrimary : ι → Finset (Fin U))
    (ops : List (Dynamic.Op U)) (st : ShardedTrajState ι U) (i : ι) : Prop :=
  let pres := BallsToSlots.activeSetFrom (initPrimary i) (st.primaryOps i)
  let M := ((Dynamic.spec U V n_max).run M₀ ops).1
  BallsToSlots.ValidOpSeqFrom cap (initPrimary i) (st.primaryOps i) ∧
    #pres ≤ cap ∧
    (st.overflowQueue i).Nodup ∧
    Disjoint pres (st.overflowQueue i).toFinset ∧
    pres ∪ (st.overflowQueue i).toFinset = (Dictionary.dom M).filter (fun y => shardOf y = i) ∧
    (st.overflowQueue i ≠ [] → #pres = cap) ∧
    BallsToSlots.opsBalls (st.primaryOps i) ⊆
      (Dictionary.dom M₀ ∪ Dynamic.updateOpsKeys ops).filter (fun y => shardOf y = i)

private theorem shardInv_of_append {ι : Type*} [DecidableEq ι] {U V n_max cap : ℕ}
    {shardOf : Fin U → ι} {M₀ : Dictionary.State U} {initPrimary : ι → Finset (Fin U)}
    {ops : List (Dynamic.Op U)} {op : Dynamic.Op U} {st st' : ShardedTrajState ι U} {i : ι}
    (addOps : List (BallsToSlots.Op (Fin U))) (q' : List (Fin U))
    (hinv : ShardInv V n_max cap shardOf M₀ initPrimary ops st i)
    (hp : st'.primaryOps i = st.primaryOps i ++ addOps)
    (hq : st'.overflowQueue i = q')
    (hval' : BallsToSlots.ValidOpSeqFrom cap
      (BallsToSlots.activeSetFrom (initPrimary i) (st.primaryOps i)) addOps)
    (hnd' : q'.Nodup)
    (hdisj' : Disjoint (BallsToSlots.activeSetFrom
      (BallsToSlots.activeSetFrom (initPrimary i) (st.primaryOps i)) addOps) q'.toFinset)
    (hunion' : BallsToSlots.activeSetFrom
      (BallsToSlots.activeSetFrom (initPrimary i) (st.primaryOps i)) addOps ∪ q'.toFinset =
      (Dictionary.dom (Dynamic.step ((Dynamic.spec U V n_max).run M₀ ops).1 op).1).filter
        (fun y => shardOf y = i))
    (hfull' : q' ≠ [] → #(BallsToSlots.activeSetFrom
      (BallsToSlots.activeSetFrom (initPrimary i) (st.primaryOps i)) addOps) = cap)
    (hballs' : BallsToSlots.opsBalls addOps ⊆
      (Dictionary.dom M₀ ∪ Dynamic.updateOpsKeys (ops ++ [op])).filter (fun y => shardOf y = i)) :
    ShardInv V n_max cap shardOf M₀ initPrimary (ops ++ [op]) st' i := by
  simp only [ShardInv, hp, hq, BallsToSlots.validOpSeqFrom_append,
    BallsToSlots.activeSetFrom_append, BallsToSlots.opsBalls_append]
  refine ⟨⟨hinv.1, hval'⟩, BallsToSlots.card_activeSetFrom_le hinv.2.1 hval', hnd', hdisj',
    (StateTransitionSpec.run_fst_append_singleton (D := Dynamic.spec U V n_max) ..).symm ▸ hunion',
    hfull', union_subset (hinv.2.2.2.2.2.2.trans (filter_subset_filter _
      (union_subset_union Subset.rfl ?_))) hballs'⟩
  rw [Dynamic.updateOpsKeys_append_singleton]
  split_ifs <;> simp [subset_insert]

private theorem shardInv_unchanged_of_dom {ι : Type*} [DecidableEq ι] {U : ℕ}
    {V n_max cap : ℕ} {shardOf : Fin U → ι} {M₀ : Dictionary.State U}
    {initPrimary : ι → Finset (Fin U)} {ops : List (Dynamic.Op U)} {op : Dynamic.Op U}
    {st st' : ShardedTrajState ι U} {i : ι}
    (hinv : ShardInv V n_max cap shardOf M₀ initPrimary ops st i)
    (hp : st'.primaryOps i = st.primaryOps i)
    (hq : st'.overflowQueue i = st.overflowQueue i)
    (hdom : ∀ y, shardOf y = i →
      (y ∈ Dictionary.dom (Dynamic.step ((Dynamic.spec U V n_max).run M₀ ops).1 op).1 ↔
        y ∈ Dictionary.dom ((Dynamic.spec U V n_max).run M₀ ops).1)) :
    ShardInv V n_max cap shardOf M₀ initPrimary (ops ++ [op]) st' i :=
  shardInv_of_append [] (st.overflowQueue i) hinv (by simp [hp]) hq trivial hinv.2.2.1
    hinv.2.2.2.1 (hinv.2.2.2.2.1.trans (Finset.ext fun y => by
      simpa only [mem_filter] using and_congr_left fun hy => (hdom y hy).symm))
    hinv.2.2.2.2.2.1 (empty_subset _)

private theorem shardInv_insert_same {ι : Type*} [DecidableEq ι] {U : ℕ}
    {V n_max cap : ℕ} {shardOf : Fin U → ι} {M₀ : Dictionary.State U}
    {initPrimary : ι → Finset (Fin U)} {ops : List (Dynamic.Op U)}
    {st : ShardedTrajState ι U} {u : Fin U} {v : ℕ}
    (hinv : ShardInv V n_max cap shardOf M₀ initPrimary ops st (shardOf u)) :
    ShardInv V n_max cap shardOf M₀ initPrimary (ops ++ [.insert u v])
      (stepShardedTraj cap shardOf initPrimary ((Dynamic.spec U V n_max).run M₀ ops).1 st
        (.insert u v))
      (shardOf u) := by
  have ⟨_, hcard, hnd, hdisj, hunion, hfull, _⟩ := hinv
  simp only [stepShardedTraj]
  split_ifs with hMu hlt
  · exact shardInv_unchanged_of_dom hinv rfl rfl fun _ _ => by simp [dom_insert_of_isSome hMu]
  · have hq_nil : st.overflowQueue (shardOf u) = [] := by_contra fun hne => hlt.ne (hfull hne)
    exact shardInv_of_append [.insert u] [] hinv (by simp) hq_nil ⟨Or.inl hlt, trivial⟩ .nil
      (by simp) (by simpa [dom_insert, filter_insert, hq_nil] using congrArg (insert u) hunion)
      (by simp) (by simp [BallsToSlots.opsBalls, Dynamic.Op.isUpdate, Dynamic.Op.key])
  · have hu_nu := hunion.symm ▸
      show u ∉ _ from fun h => mem_dom_iff_isSome.not.mpr hMu (mem_filter.mp h).1
    exact shardInv_of_append [] (u :: st.overflowQueue (shardOf u)) hinv (by simp) (by simp)
      trivial (List.nodup_cons.mpr ⟨by grind [List.mem_toFinset], hnd⟩)
      (by simpa [disjoint_insert_right] using ⟨by grind, hdisj⟩)
      (by simpa [dom_insert, filter_insert, union_insert] using congrArg (insert u) hunion)
      (fun _ => le_antisymm hcard (not_lt.mp hlt)) (empty_subset _)

private theorem shardInv_delete_same {ι : Type*} [DecidableEq ι] {U : ℕ}
    {V n_max cap : ℕ} {shardOf : Fin U → ι} {M₀ : Dictionary.State U}
    {initPrimary : ι → Finset (Fin U)} {ops : List (Dynamic.Op U)}
    {st : ShardedTrajState ι U} {u : Fin U}
    (hinv : ShardInv V n_max cap shardOf M₀ initPrimary ops st (shardOf u)) :
    ShardInv V n_max cap shardOf M₀ initPrimary (ops ++ [.delete u])
      (stepShardedTraj cap shardOf initPrimary ((Dynamic.spec U V n_max).run M₀ ops).1 st
        (.delete u))
      (shardOf u) := by
  have ⟨_, hcard, hnd, hdisj, hunion, hfull, _⟩ := hinv
  simp only [stepShardedTraj]
  split_ifs with hMu hu_pres
  · exact shardInv_unchanged_of_dom hinv rfl rfl fun _ _ => by
      simp [Dynamic.dom_delete_of_eq_none (Option.isNone_iff_eq_none.mp hMu)]
  · cases hq : st.overflowQueue (shardOf u) with
    | nil =>
      exact shardInv_of_append [.delete u] [] hinv (by simp) hq ⟨trivial, trivial⟩ .nil (by simp)
        (by simpa [Dynamic.dom_delete, filter_erase, hq] using congrArg (·.erase u) hunion)
        (by simp) (by simp [BallsToSlots.opsBalls, Dynamic.Op.isUpdate, Dynamic.Op.key])
    | cons u₂ qRest =>
      have hnd' := List.nodup_cons.mp (hq ▸ hnd)
      have hu₂_q : u₂ ∈ (st.overflowQueue (shardOf u)).toFinset := by simp [hq]
      refine shardInv_of_append [.delete u, .insert u₂] qRest hinv (by simp) (by simp)
        ⟨trivial, Or.inl ((card_erase_lt_of_mem hu_pres).trans_le hcard), trivial⟩ hnd'.2
        (disjoint_insert_left.mpr ⟨by simp [hnd'.1],
          hdisj.mono (erase_subset _ _) (by simp [hq, subset_insert])⟩)
        ?_ (fun _ => by
          simpa [card_insert_of_notMem (disjoint_right.mp (hdisj.mono_left (erase_subset _ _))
            hu₂_q), card_erase_add_one hu_pres] using hfull (by simp [hq])) ?_
      · have hu_nq := disjoint_left.mp hdisj hu_pres
        ext y
        simp [filter_erase, ← hunion, hq] at hu_nq ⊢
        grind
      · obtain ⟨hu₂_M, hfc₂⟩ := mem_filter.mp (hunion ▸ mem_union_right _ hu₂_q)
        have hu₂_sub := Dynamic.dom_run_subset M₀ ops hu₂_M
        simp [BallsToSlots.opsBalls, insert_subset_iff, Dynamic.Op.isUpdate, Dynamic.Op.key,
          hfc₂] at hu₂_sub ⊢
        grind
  · refine shardInv_of_append [] ((st.overflowQueue (shardOf u)).erase u) hinv (by simp) (by simp)
      trivial (hnd.erase u)
      (hdisj.mono_right (by simpa [subset_iff] using fun _ => List.mem_of_mem_erase))
      ?_ (fun hne => hfull fun hnil => hne (by simp [hnil])) (empty_subset _)
    ext y
    simp [filter_erase, ← hunion, hnd.mem_erase_iff]
    grind

private theorem shardInv_step {ι : Type*} [DecidableEq ι] {U : ℕ}
    {V n_max cap : ℕ} {shardOf : Fin U → ι} {M₀ : Dictionary.State U}
    {initPrimary : ι → Finset (Fin U)} {ops : List (Dynamic.Op U)}
    {st : ShardedTrajState ι U} {op : Dynamic.Op U} {i : ι}
    (hinv : ShardInv V n_max cap shardOf M₀ initPrimary ops st i) :
    ShardInv V n_max cap shardOf M₀ initPrimary (ops ++ [op])
      (stepShardedTraj cap shardOf initPrimary ((Dynamic.spec U V n_max).run M₀ ops).1 st op)
      i := by
  cases op with
  | query _ => exact shardInv_unchanged_of_dom hinv rfl rfl fun _ _ => Iff.rfl
  | insert u _ =>
    rcases eq_or_ne (shardOf u) i with rfl | hne
    · exact shardInv_insert_same hinv
    · dsimp only [stepShardedTraj]
      split_ifs <;> exact shardInv_unchanged_of_dom hinv (by simp [hne.symm]) (by simp [hne.symm])
        fun y hy => by simp [dom_insert, show y ≠ u from fun h => hne (h ▸ hy)]
  | delete u =>
    rcases eq_or_ne (shardOf u) i with rfl | hne
    · exact shardInv_delete_same hinv
    · dsimp only [stepShardedTraj]
      split_ifs <;> cases st.overflowQueue (shardOf u) <;>
        exact shardInv_unchanged_of_dom hinv (by simp [hne.symm]) (by simp [hne.symm])
          fun y hy => by simp [Dynamic.dom_delete, show y ≠ u from fun h => hne (h ▸ hy)]

/-- **Pure combinatorial trajectory invariant for `runShardedTraj`**: from any `ShardedInitSpec`,
for every shard `i` satisfying `P i` and every `ops : List (Dynamic.Op U)`, `runShardedTraj`
maintains `ValidOpSeqFrom cap`, `#pres ≤ cap`, `Nodup` on `overflowQueue i`, disjointness and exact
partition of `{y ∈ dom ((Dynamic.spec U V n_max).run M₀ ops).1 | shardOf y = i}`, full primary
occupancy whenever `overflowQueue i ≠ []`, and
`opsBalls (st.primaryOps i) ⊆ {y ∈ dom M₀ ∪ Dynamic.updateOpsKeys ops | shardOf y = i}`. -/
theorem runShardedTraj_props {ι : Type*} [DecidableEq ι] {U V n_max : ℕ}
    {cap : ℕ} {P : ι → Prop} {shardOf : Fin U → ι} {M₀ : Dictionary.State U}
    {initPrimary : ι → Finset (Fin U)} {initOverflow : ι → List (Fin U)}
    (hinit : ShardedInitSpec cap P shardOf M₀ initPrimary initOverflow)
    (ops : List (Dynamic.Op U)) {i : ι} (hi : P i) :
    let st := runShardedTraj cap shardOf initPrimary initOverflow M₀ ops
    let M := ((Dynamic.spec U V n_max).run M₀ ops).1
    let pres := BallsToSlots.activeSetFrom (initPrimary i) (st.primaryOps i)
    BallsToSlots.ValidOpSeqFrom cap (initPrimary i) (st.primaryOps i) ∧
      #pres ≤ cap ∧
      (st.overflowQueue i).Nodup ∧
      Disjoint pres (st.overflowQueue i).toFinset ∧
      pres ∪ (st.overflowQueue i).toFinset = (Dictionary.dom M).filter (fun y => shardOf y = i) ∧
      (st.overflowQueue i ≠ [] → #pres = cap) ∧
      BallsToSlots.opsBalls (st.primaryOps i) ⊆
        (Dictionary.dom M₀ ∪ Dynamic.updateOpsKeys ops).filter (fun y => shardOf y = i) := by
  induction ops using List.reverseRecOn with
  | nil => exact ⟨trivial, hinit.card_initPrimary_le i hi, hinit.nodup_initOverflow i hi,
      hinit.disj_init i hi, hinit.union_init i hi, hinit.full_of_initOverflow i hi, empty_subset _⟩
  | append_singleton init op ih =>
    simpa only [ShardInv, runShardedTraj_append_singleton V n_max] using shardInv_step ih

/-! ### Section 3: KickTree `(Seed 0, Seed 1)` coordinate bridge -/

/-- Deterministic `(facility, localCubby)` assignment determined solely by `(Seed 0, Seed 1)`. -/
@[expose] def cubbyPairOfSeeds01 {c U n_max : ℕ}
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max)
    (s0 s1 : SingleKickSeed c U n_max) (u : Fin U) : ℕ × ℕ :=
  (facOfSeed0 hs5 s0 u, cLoc01Seed hs5 s0 s1 u)

/-- `encodeKey`'s `(fac, cLocal)` pair equals `cubbyPairOfSeeds01 hs5 (θ 0) (θ 1) u`. -/
theorem encodeKey_cubbyPair_eq_cubbyPairOfSeeds01 {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max) (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max)
    (θ : KickSeedPrefix c U n_max 32) (u : Fin U) :
    ((encodeKey c U n_max θ u).fac, (encodeKey c U n_max θ u).cLocal) =
      cubbyPairOfSeeds01 hs5 (θ 0) (θ 1) u :=
  Prod.ext (encodeKey_fac_eq_facOfSeed0 hs5 θ u) (encodeKey_cLocal_eq_cLoc01Seed hth θ u)

end Cslib.DataStructure.Dictionary.WordRAM.KickTree

end
