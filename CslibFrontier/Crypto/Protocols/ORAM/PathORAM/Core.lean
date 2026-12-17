/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import Cslib.Probability.PMF
public import CslibFrontier.Crypto.Protocols.ORAM.PathORAM.Tree
public import CslibFrontier.Init

import CslibFrontier.Probability.PMF.Subsingleton
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Tactic.UniformRelabel

/-!
# Path ORAM Protocol, Invariants, Correctness, and Access-Pattern Obliviousness

Protocol state, greedy bottom-up path eviction (`evictPath`), single-step and multi-step execution
for both capacity-`Z` Path ORAM (`pathORAMStep`, `oramRun (some Z)`) and infinite-bucket ORAM
(`oramRun none`), invariant preservation (`pathORAM_invariant_preserved`), functional correctness
(`pathORAM_correct`), and exact physical leaf-index uniformity
(`pathORAM_accessPattern_oblivious`), following [StefanovEtAl2013] / [StefanovEtAl2018]
(`arXiv:1202.5150v3` §3, Fig. 1 p. 7, and §3.6 p. 8).

## Main definitions

* `Cslib.Crypto.Protocols.ORAM.PathORAM.Block`, `ORAMOp`, `PathORAMState`: protocol data types.
* `Cslib.Crypto.Protocols.ORAM.PathORAM.ORAMInvariant`, `PathORAMInvariant`: bucket-capacity,
  uniqueness, and path-placement invariants relative to logical memory.
* `Cslib.Crypto.Protocols.ORAM.PathORAM.oramStep`, `pathORAMStep`, `oramRun`: deterministic step
  and multi-step execution parameterized by fresh leaf choices.
* `Cslib.Crypto.Protocols.ORAM.PathORAM.initInfState`: initial infinite-bucket tree placement.
* `Cslib.Crypto.Protocols.ORAM.PathORAM.PosMapTraceResult`, `posMapTrace`,
  `AdaptiveAddrSchedule`, `AdaptiveAddrSchedule.tail`, `adaptivePosMapTrace`: pure non-adaptive
  and adaptive position-map leaf traces, exported together with `oramRun_correct`,
  `oramRun_posMap_eq_posMapTrace`, `posMapTrace_pmf_eq`, and `adaptivePosMapTrace_pmf_eq`.

## Main results

* `Cslib.Crypto.Protocols.ORAM.PathORAM.pathORAM_invariant_preserved`: every `pathORAMStep`
  returns the current logical value and preserves `PathORAMInvariant`.
* `Cslib.Crypto.Protocols.ORAM.PathORAM.pathORAM_correct`: multi-step functional correctness
  against sequential memory evaluation `evalMem`.
* `Cslib.Crypto.Protocols.ORAM.PathORAM.pathORAMInvariant_stash_length_ge`: structural capacity
  lower bound `N ≤ st.stash.length + Z * (2 ^ (L + 1) - 1)` under `PathORAMInvariant`.
* `Cslib.Crypto.Protocols.ORAM.PathORAM.adaptivePosMapTrace_pmf_eq`: original generalization of
  `posMapTrace_pmf_eq` showing that under a uniform initial position map and independent uniform
  fresh leaves, the joint law of `(accesses, finalPosMap)` produced by the pure position-map trace
  `adaptivePosMapTrace` is independent uniform across any deterministic adaptive address schedule
  `AdaptiveAddrSchedule`.
* `Cslib.Crypto.Protocols.ORAM.PathORAM.pathORAM_accessPattern_oblivious`: under a uniform initial
  position map and independent uniform fresh leaves, non-adaptive `q`-step physical leaf-index
  access sequences of `pathORAMRunDist` are distributed as `uniformOfFintype (Fin q → Fin (2 ^ L))`
  (`arXiv:1202.5150v3` §3.6, p. 8).

## Scope

* **Initialization**: `arXiv:1202.5150v3` §3.4 (p. 6) and §5 (p. 10) initialize an empty server
  tree and empty stash and lazily insert blocks on first access with default value `0`. Here
  `initInfState` pre-populates all `N` logical blocks at their mapped leaves (and
  `initPathORAMState` in `PostProcess` post-processes them, which may begin with a nonempty stash
  when `N` exceeds capacity), maintaining `ORAMInvariant.count_eq_one` from step `0`.
* **Access-pattern obliviousness**: `pathORAM_accessPattern_oblivious` formalizes the exact
  leaf-index uniformity step of `arXiv:1202.5150v3` §3.6 (p. 8, `Pr(p) = (1 / 2^L)^q` for a
  fixed non-adaptive operation sequence `ops`). Full §3.6 ORAM security (Def. 1) additionally
  requires dummy-padding buckets to size `Z` under randomized encryption (buckets here store
  unencrypted, unpadded `List (Block N Val)` and are excluded from `.accesses`) together with the
  exponential stash-overflow bound (Theorem 1).

## References

* [StefanovEtAl2013] Emil Stefanov, Marten van Dijk, Elaine Shi, Christopher W. Fletcher,
  Ling Ren, Xiangyao Yu, Srinivas Devadas, *Path ORAM: An Extremely Simple Oblivious RAM
  Protocol*, ACM CCS 2013, pp. 299–310.
* [StefanovEtAl2018] Emil Stefanov, Marten van Dijk, Elaine Shi, T.-H. Hubert Chan,
  Christopher W. Fletcher, Ling Ren, Xiangyao Yu, Srinivas Devadas, *Path ORAM: An Extremely
  Simple Oblivious RAM Protocol*, J. ACM 65(4), Art. 18, 2018 (`arXiv:1202.5150v3` §3).
-/

public section

namespace Cslib.Crypto.Protocols.ORAM.PathORAM

open scoped BigOperators
open Cslib.Probability.PMF
  (uniformOfFintype eq_of_subsingleton uniformOfFintype_fin_succ)

/-! ### Protocol Records and Operations -/

/-- A stored block pairing a logical address in `Fin N` with its payload value. -/
structure Block (N : ℕ) (Val : Type*) where
  /-- Logical block address. -/
  addr : Fin N
  /-- Block payload value. -/
  val : Val

/-- A single ORAM access operation: read (`writeVal = none`) or write (`writeVal = some v`). -/
structure ORAMOp (N : ℕ) (Val : Type*) where
  /-- Target logical block address. -/
  addr : Fin N
  /-- Optional replacement value (`none` for read, `some v` for write). -/
  writeVal : Option Val

/-- State of a Path ORAM instance with tree depth `L` and `N` logical blocks of type `Val`. -/
structure PathORAMState (L N : ℕ) (Val : Type*) where
  /-- Client-side position map sending each logical address to a leaf in `Fin (2 ^ L)`. -/
  posMap : Fin N → Fin (2 ^ L)
  /-- Server-side binary tree of buckets. -/
  tree : PathNode L → List (Block N Val)
  /-- Client-side stash holding blocks that did not fit into buckets along accessed paths. -/
  stash : List (Block N Val)

/-- Accumulator threaded through bottom-up path eviction (`evictStep` / `evictPath`). -/
structure EvictState (L N : ℕ) (Val : Type*) where
  /-- Unplaced pool of blocks remaining to be placed at higher levels or kept in the stash. -/
  pool : List (Block N Val)
  /-- Partially reconstructed server tree. -/
  tree : PathNode L → List (Block N Val)

/-- Output of a single `oramStep`: the read value and updated ORAM state. -/
structure StepResult (L N : ℕ) (Val : Type*) where
  /-- Logical value read before any write takes effect. -/
  outVal : Val
  /-- Updated ORAM state after path eviction. -/
  state : PathORAMState L N Val

/-- Output of a `q`-step execution `oramRun`: leaf accesses, read values, and final state. -/
structure RunResult (L N q : ℕ) (Val : Type*) where
  /-- Physical leaf path accessed at each step. -/
  accesses : Fin q → Fin (2 ^ L)
  /-- Logical value returned at each step. -/
  outputs : Fin q → Val
  /-- Final ORAM state after all `q` steps. -/
  finalState : PathORAMState L N Val

/-- Output of sequential logical memory evaluation `evalMem`. -/
structure EvalResult (N q : ℕ) (Val : Type*) where
  /-- Logical value read at each step before any write. -/
  outputs : Fin q → Val
  /-- Final logical memory state after all `q` operations. -/
  finalMem : Fin N → Val

/-- Output of the pure position-map trace `posMapTrace`. -/
@[ext]
structure PosMapTraceResult (L N q : ℕ) where
  /-- Physical leaf path accessed at each step. -/
  accesses : Fin q → Fin (2 ^ L)
  /-- Final position map after all `q` steps. -/
  finalPosMap : Fin N → Fin (2 ^ L)

/-- Capacity-`cap` and uniqueness/path-placement invariant relative to logical memory `mem`. -/
structure ORAMInvariant {L N : ℕ} {Val : Type*}
    (cap : Option ℕ) (mem : Fin N → Val) (st : PathORAMState L N Val) : Prop where
  /-- Every bucket has length at most `Z` when `cap = some Z`. -/
  bucket_le : ∀ Z, cap = some Z → ∀ v, (st.tree v).length ≤ Z
  /-- Every logical address `a` appears exactly once across the stash and all tree buckets. -/
  count_eq_one : ∀ a,
    st.stash.countP (fun b => b.addr == a) +
      ∑ v : PathNode L, (st.tree v).countP (fun b => b.addr == a) = 1
  /-- Every block in the stash carries the current logical value `mem b.addr`. -/
  stash_mem : ∀ b ∈ st.stash, b.val = mem b.addr
  /-- Every block in bucket `v` lies on its mapped path and carries `mem b.addr`. -/
  tree_mem : ∀ v, ∀ b ∈ st.tree v, onPath (st.posMap b.addr) v = true ∧ b.val = mem b.addr

/-- Capacity-`Z` Path ORAM invariant relative to logical memory `mem`. -/
@[expose] def PathORAMInvariant {L N : ℕ} {Val : Type*}
    (Z : ℕ) (mem : Fin N → Val) (st : PathORAMState L N Val) : Prop :=
  ORAMInvariant (some Z) mem st

/-- Block `a` is currently stored in the bucket at `v`. -/
@[expose] def inBucket {L N : ℕ} {Val : Type*} (st : PathORAMState L N Val)
    (a : Fin N) (v : PathNode L) : Prop :=
  ∃ b ∈ st.tree v, b.addr = a

/-- Block `a` is currently stored in the client stash. -/
@[expose] def inStash {L N : ℕ} {Val : Type*} (st : PathORAMState L N Val) (a : Fin N) : Prop :=
  ∃ b ∈ st.stash, b.addr = a

/-- Single node step in greedy bottom-up eviction along `path(oldLeaf)`. -/
@[expose] def evictStep {L N : ℕ} {Val : Type*}
    (cap : Option ℕ) (oldLeaf : Fin (2 ^ L)) (posMap' : Fin N → Fin (2 ^ L))
    (ℓ : Fin (L + 1)) (acc : EvictState L N Val) : EvictState L N Val :=
  let v := pathNode oldLeaf ℓ
  let part := acc.pool.partition (fun b => onPath (posMap' b.addr) v)
  { pool := (match cap with | some Z => part.1.drop Z | none => []) ++ part.2
    tree := fun u =>
      if u = v then
        match cap with
        | some Z => part.1.take Z
        | none => part.1
      else acc.tree u }

/-- Greedy bottom-up eviction along `path(oldLeaf)`, optionally capping each bucket at `cap`. -/
@[expose] def evictPath {L N : ℕ} {Val : Type*}
    (cap : Option ℕ) (oldLeaf : Fin (2 ^ L)) (posMap' : Fin N → Fin (2 ^ L))
    (pool : List (Block N Val)) (tree : PathNode L → List (Block N Val)) :
    EvictState L N Val :=
  (List.finRange (L + 1)).foldr (evictStep cap oldLeaf posMap') ⟨pool, tree⟩

/-- Single Path ORAM (or `∞`-ORAM when `cap = none`) step (`arXiv:1202.5150v3` Fig. 1, p. 7). -/
@[expose] def oramStep {L N : ℕ} {Val : Type*} [Inhabited Val]
    (cap : Option ℕ) (st : PathORAMState L N Val)
    (op : ORAMOp N Val) (newLeaf : Fin (2 ^ L)) : StepResult L N Val :=
  let oldLeaf := st.posMap op.addr
  let posMap' := Function.update st.posMap op.addr newLeaf
  let pool₀ := st.stash ++ ((List.finRange (L + 1)).map fun ℓ =>
    st.tree (pathNode oldLeaf ℓ)).flatten
  let outVal := ((pool₀.find? (fun b => b.addr == op.addr)).map Block.val).getD default
  let pool₁ := pool₀.map (fun b =>
    if b.addr == op.addr then ⟨op.addr, op.writeVal.getD outVal⟩ else b)
  let ev := evictPath cap oldLeaf posMap' pool₁
    (fun v => if onPath oldLeaf v then [] else st.tree v)
  ⟨outVal, ⟨posMap', ev.tree, ev.pool⟩⟩

/-- Single `Z`-Path ORAM step. -/
@[expose] def pathORAMStep {L N : ℕ} {Val : Type*} [Inhabited Val]
    (Z : ℕ) (st : PathORAMState L N Val) (op : ORAMOp N Val)
    (newLeaf : Fin (2 ^ L)) : StepResult L N Val :=
  oramStep (some Z) st op newLeaf

/-- Multi-step execution of `oramStep` over a sequence of operations and fresh leaves. -/
@[expose] def oramRun {L N : ℕ} {Val : Type*} [Inhabited Val] (cap : Option ℕ) :
    ∀ {q : ℕ}, PathORAMState L N Val → (Fin q → ORAMOp N Val) → (Fin q → Fin (2 ^ L)) →
      RunResult L N q Val
  | 0, st, _, _ => ⟨Fin.elim0, Fin.elim0, st⟩
  | _ + 1, st, ops, fresh =>
    let p0 := st.posMap (ops 0).addr
    let step0 := oramStep cap st (ops 0) (fresh 0)
    let rest := oramRun cap step0.state (fun i => ops i.succ) (fun i => fresh i.succ)
    ⟨Fin.cons p0 rest.accesses, Fin.cons step0.outVal rest.outputs, rest.finalState⟩

/-- Sequential logical memory evaluation for an operation sequence `ops`. -/
@[expose] def evalMem {N : ℕ} {Val : Type*} :
    ∀ {q : ℕ}, (Fin N → Val) → (Fin q → ORAMOp N Val) → EvalResult N q Val
  | 0, mem, _ => ⟨Fin.elim0, mem⟩
  | _ + 1, mem, ops =>
    let out0 := mem (ops 0).addr
    let rest := evalMem (Function.update mem (ops 0).addr ((ops 0).writeVal.getD out0))
      (fun i => ops i.succ)
    ⟨Fin.cons out0 rest.outputs, rest.finalMem⟩

/-- Initial infinite-bucket state placing each block `a` at its leaf `leafNode L (posMap₀ a)`. -/
@[expose] def initInfState {L N : ℕ} {Val : Type*}
    (posMap₀ : Fin N → Fin (2 ^ L)) (mem₀ : Fin N → Val) : PathORAMState L N Val where
  posMap := posMap₀
  stash := []
  tree := fun v =>
    if h : v.level.val = L then
      (List.finRange N).filterMap fun a =>
        if posMap₀ a = ⟨v.index.val, by simpa [h] using v.index.isLt⟩ then
          some ⟨a, mem₀ a⟩
        else
          none
    else
      []

/-- Pure position-map trace recording accessed leaves and final position map. -/
@[expose] def posMapTrace {L N : ℕ} :
    ∀ {q : ℕ}, (Fin q → Fin N) → (Fin N → Fin (2 ^ L)) → (Fin q → Fin (2 ^ L)) →
      PosMapTraceResult L N q
  | 0, _, pm, _ => ⟨Fin.elim0, pm⟩
  | _ + 1, addrs, pm, fresh =>
    let rest := posMapTrace (fun i => addrs i.succ)
      (Function.update pm (addrs 0) (fresh 0)) (fun i => fresh i.succ)
    ⟨Fin.cons (pm (addrs 0)) rest.accesses, rest.finalPosMap⟩

/-- Deterministic adaptive `q`-step logical-address schedule: step `k` chooses the next block
address in `Fin N` as an arbitrary function of the `k` previously accessed leaves
`Fin k.val → Fin (2 ^ L)`. -/
abbrev AdaptiveAddrSchedule (L N q : ℕ) :=
  (k : Fin q) → (Fin k.val → Fin (2 ^ L)) → Fin N

/-- Residual `q`-step adaptive address schedule obtained after observing the first leaf `p₀`. -/
@[expose] def AdaptiveAddrSchedule.tail {L N q : ℕ}
    (sched : AdaptiveAddrSchedule L N (q + 1)) (p₀ : Fin (2 ^ L)) :
    AdaptiveAddrSchedule L N q :=
  fun j ps => sched j.succ (Fin.cons p₀ ps)

/-- Deterministic adaptive position-map trace recording accessed leaves and final position map when
each step's logical address depends arbitrarily on prior leaf accesses. -/
@[expose] def adaptivePosMapTrace {L N : ℕ} :
    ∀ {q : ℕ}, AdaptiveAddrSchedule L N q → (Fin N → Fin (2 ^ L)) → (Fin q → Fin (2 ^ L)) →
      PosMapTraceResult L N q
  | 0, _, pm, _ => ⟨Fin.elim0, pm⟩
  | _ + 1, sched, pm, fresh =>
    let a₀ := sched 0 Fin.elim0
    let p₀ := pm a₀
    let rest := adaptivePosMapTrace (sched.tail p₀) (Function.update pm a₀ (fresh 0))
      (fun i => fresh i.succ)
    ⟨Fin.cons p₀ rest.accesses, rest.finalPosMap⟩

private lemma posMapTrace_eq_adaptivePosMapTrace {L N : ℕ} :
    ∀ {q : ℕ} (addrs : Fin q → Fin N) (pm : Fin N → Fin (2 ^ L)) (fresh : Fin q → Fin (2 ^ L)),
      posMapTrace addrs pm fresh = adaptivePosMapTrace (fun k _ => addrs k) pm fresh
  | 0, _, _, _ => rfl
  | _ + 1, addrs, pm, fresh => by
    simp only [posMapTrace, adaptivePosMapTrace]
    rw [posMapTrace_eq_adaptivePosMapTrace (fun i => addrs i.succ)]
    rfl

/-! ### List and Count Helpers -/

private lemma countP_partition {α : Type*} (p q : α → Bool) (l : List α) :
    l.countP q = (l.partition p).1.countP q + (l.partition p).2.countP q := by
  rw [List.partition_eq_filter_filter]
  induction l with
  | nil => simp
  | cons a _ ih =>
    by_cases hp : p a = true <;> by_cases hq : q a = true <;> simp [hp, hq, ih] <;> omega

private lemma mem_partition_iff {α : Type*} (p : α → Bool) (l : List α) (x : α) :
    (x ∈ (l.partition p).1 ↔ x ∈ l ∧ p x = true) ∧
      (x ∈ (l.partition p).2 ↔ x ∈ l ∧ p x = false) := by
  simp [List.partition_eq_filter_filter, List.mem_filter]

private lemma countP_filterMap_leaf {L N : ℕ} {Val : Type*} (pm₀ : Fin N → Fin (2 ^ L))
    (mem₀ : Fin N → Val) (i : Fin (2 ^ L)) (a : Fin N) :
    ∀ l : List (Fin N), l.Nodup →
      ((l.filterMap fun b => if pm₀ b = i then some (Block.mk b (mem₀ b)) else none).countP
        (fun blk => blk.addr == a)) =
      if a ∈ l ∧ pm₀ a = i then 1 else 0
  | [], _ => by simp
  | b :: t, hnd => by
    obtain ⟨hnt, hnd'⟩ := List.nodup_cons.mp hnd
    have ih := countP_filterMap_leaf pm₀ mem₀ i a t hnd'
    by_cases hpm : pm₀ b = i <;> by_cases hba : b = a
    · subst hba
      simp [hpm, hnt, ih]
    · simp [hpm, Ne.symm hba, beq_false_of_ne hba, ih]
    · subst hba
      simp [hpm, hnt, ih]
    · simp [hpm, Ne.symm hba, ih]

/-- List length decomposes as the sum of per-address counts. -/
theorem length_eq_sum_countP {N : ℕ} {Val : Type*} (l : List (Block N Val)) :
    l.length = ∑ a : Fin N, l.countP (fun b => b.addr == a) := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [List.countP_cons, Finset.sum_add_distrib, ih, Nat.add_comm]

/-- Under `ORAMInvariant`, every logical block resides in the stash or some bucket. -/
theorem oramInv_exists_loc {L N : ℕ} {Val : Type*} {cap : Option ℕ} {mem : Fin N → Val}
    {st : PathORAMState L N Val} (hinv : ORAMInvariant cap mem st) (a : Fin N) :
    inStash st a ∨ ∃ v, inBucket st a v := by
  have h1 := hinv.count_eq_one a
  by_cases hs : 0 < st.stash.countP (fun b => b.addr == a)
  · obtain ⟨b, hb, hba⟩ := List.countP_pos_iff.mp hs
    exact Or.inl ⟨b, hb, by simpa using hba⟩
  · rw [Nat.eq_zero_of_not_pos hs, zero_add] at h1
    have hsum_ne : ∑ u : PathNode L, (st.tree u).countP (fun b => b.addr == a) ≠ 0 := by
      rw [h1]
      omega
    obtain ⟨v, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    obtain ⟨b, hb, hba⟩ := List.countP_pos_iff.mp (Nat.pos_of_ne_zero hne)
    exact Or.inr ⟨v, b, hb, by simpa using hba⟩

/-- Under `ORAMInvariant`, a block cannot simultaneously appear in the stash and a tree bucket. -/
theorem oramInv_not_stash_and_bucket {L N : ℕ} {Val : Type*} {cap : Option ℕ}
    {mem : Fin N → Val} {st : PathORAMState L N Val} (hinv : ORAMInvariant cap mem st)
    {a : Fin N} {v : PathNode L} (hs : inStash st a) (hb : inBucket st a v) : False := by
  rcases hs with ⟨b₁, hb₁, rfl⟩
  rcases hb with ⟨b₂, hb₂, hb₂a⟩
  have h1 := (List.countP_pos_iff (p := fun b : Block N Val => b.addr == b₁.addr)
    (l := st.stash)).mpr ⟨b₁, hb₁, by simp⟩
  have h2 := (List.countP_pos_iff (p := fun b : Block N Val => b.addr == b₁.addr)
    (l := st.tree v)).mpr ⟨b₂, hb₂, by simp [hb₂a]⟩
  have hle := Finset.single_le_sum (f := fun u : PathNode L =>
    (st.tree u).countP (fun b => b.addr == b₁.addr)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  have huniq := hinv.count_eq_one b₁.addr
  omega

/-- Under `ORAMInvariant`, each block appears in at most one tree bucket. -/
theorem oramInv_bucket_eq {L N : ℕ} {Val : Type*} {cap : Option ℕ} {mem : Fin N → Val}
    {st : PathORAMState L N Val} (hinv : ORAMInvariant cap mem st) {a : Fin N} {u v : PathNode L}
    (hu : inBucket st a u) (hv : inBucket st a v) : u = v := by
  by_contra hne
  rcases hu with ⟨b₁, hb₁, hb₁a⟩
  rcases hv with ⟨b₂, hb₂, hb₂a⟩
  have h1 := (List.countP_pos_iff (p := fun b : Block N Val => b.addr == a)
    (l := st.tree u)).mpr ⟨b₁, hb₁, by simp [hb₁a]⟩
  have h2 := (List.countP_pos_iff (p := fun b : Block N Val => b.addr == a)
    (l := st.tree v)).mpr ⟨b₂, hb₂, by simp [hb₂a]⟩
  have hsum : (st.tree u).countP (fun b => b.addr == a) +
      (st.tree v).countP (fun b => b.addr == a) ≤
      ∑ w : PathNode L, (st.tree w).countP (fun b => b.addr == a) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
    exact Nat.add_le_add_left (Finset.single_le_sum (f := fun w : PathNode L =>
      (st.tree w).countP (fun b => b.addr == a)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_erase.mpr ⟨fun hc => hne hc.symm, Finset.mem_univ v⟩)) _
  have huniq := hinv.count_eq_one a
  omega

/-! ### Path Eviction Specification -/

private abbrev evFold {L N : ℕ} {Val : Type*} (cap : Option ℕ) (oldLeaf : Fin (2 ^ L))
    (pm' : Fin N → Fin (2 ^ L)) (ℓs : List (Fin (L + 1))) (pool : List (Block N Val))
    (tree : PathNode L → List (Block N Val)) : EvictState L N Val :=
  ℓs.foldr (evictStep cap oldLeaf pm') ⟨pool, tree⟩

/-- Specification satisfied by bottom-up path eviction `evictPath`. -/
structure EvictSpec {L N : ℕ} {Val : Type*} (cap : Option ℕ) (oldLeaf : Fin (2 ^ L))
    (pm' : Fin N → Fin (2 ^ L)) (ℓs : List (Fin (L + 1))) (pool : List (Block N Val))
    (tree : PathNode L → List (Block N Val)) (res : EvictState L N Val) : Prop where
  /-- Nodes outside `ℓs` on `oldLeaf`'s path are untouched. -/
  out : ∀ u, (∀ ℓ ∈ ℓs, u ≠ pathNode oldLeaf ℓ) → res.tree u = tree u
  /-- Every bucket along `ℓs` has length at most `Z` when `cap = some Z`. -/
  cap_le : ∀ Z, cap = some Z → ∀ ℓ ∈ ℓs, (res.tree (pathNode oldLeaf ℓ)).length ≤ Z
  /-- When `cap = none`, remaining pool blocks cannot lie on any processed node. -/
  none_out : cap = none → ∀ b ∈ res.pool, ∀ ℓ ∈ ℓs, onPath (pm' b.addr) (pathNode oldLeaf ℓ) = false
  /-- Every block placed into a bucket on `ℓs` is eligible for that node under `pm'`. -/
  onPath_bucket : ∀ ℓ ∈ ℓs, ∀ b ∈ res.tree (pathNode oldLeaf ℓ),
    onPath (pm' b.addr) (pathNode oldLeaf ℓ) = true
  /-- Every remaining pool block came from the input `pool`. -/
  src_pool : ∀ b ∈ res.pool, b ∈ pool
  /-- Every block placed into a processed bucket came from the input `pool`. -/
  src_bucket : ∀ ℓ ∈ ℓs, ∀ b ∈ res.tree (pathNode oldLeaf ℓ), b ∈ pool
  /-- Total per-address counts across pool and tree are preserved. -/
  count_preserved : ∀ a : Fin N,
    res.pool.countP (fun b => b.addr == a) +
      ∑ v : PathNode L, (res.tree v).countP (fun b => b.addr == a) =
    pool.countP (fun b => b.addr == a) +
      ∑ v : PathNode L, (tree v).countP (fun b => b.addr == a)
  /-- Under `cap = some Z`, any eligible block that bypassed level `ℓ` leaves level `ℓ` full. -/
  bypass_full : ∀ Z, cap = some Z → ∀ (b : Block N Val) (ℓ), ℓ ∈ ℓs →
    onPath (pm' b.addr) (pathNode oldLeaf ℓ) = true →
    (b ∈ res.pool ∨ ∃ ℓ' ∈ ℓs, ℓ'.val < ℓ.val ∧ b ∈ res.tree (pathNode oldLeaf ℓ')) →
    (res.tree (pathNode oldLeaf ℓ)).length = Z
  /-- Under `cap = none`, each placed block lands at the deepest eligible level in `ℓs`. -/
  deepest_none : cap = none → ∀ (b : Block N Val) (ℓ'), ℓ' ∈ ℓs →
    b ∈ res.tree (pathNode oldLeaf ℓ') →
    ∀ ℓ ∈ ℓs, onPath (pm' b.addr) (pathNode oldLeaf ℓ) = true → ℓ.val ≤ ℓ'.val

private lemma evictStep_mem_pool {L N : ℕ} {Val : Type*} (cap : Option ℕ)
    (oldLeaf : Fin (2 ^ L)) (pm' : Fin N → Fin (2 ^ L)) (ℓ : Fin (L + 1))
    (acc : EvictState L N Val) {b : Block N Val}
    (hb : b ∈ (evictStep cap oldLeaf pm' ℓ acc).pool) : b ∈ acc.pool := by
  dsimp only [evictStep] at hb
  rcases List.mem_append.mp hb with h1 | h2
  · rcases cap with _ | Z
    · cases h1
    · exact ((mem_partition_iff _ acc.pool b).1.mp (List.mem_of_mem_drop h1)).1
  · exact ((mem_partition_iff _ acc.pool b).2.mp h2).1

private lemma evictStep_count_preserved {L N : ℕ} {Val : Type*} (cap : Option ℕ)
    (oldLeaf : Fin (2 ^ L)) (pm' : Fin N → Fin (2 ^ L)) (ℓ : Fin (L + 1))
    (acc : EvictState L N Val) (hempty : acc.tree (pathNode oldLeaf ℓ) = []) (a : Fin N) :
    (evictStep cap oldLeaf pm' ℓ acc).pool.countP (fun b => b.addr == a) +
      ∑ u : PathNode L, ((evictStep cap oldLeaf pm' ℓ acc).tree u).countP (fun b => b.addr == a) =
    acc.pool.countP (fun b => b.addr == a) +
      ∑ u : PathNode L, (acc.tree u).countP (fun b => b.addr == a) := by
  set v := pathNode oldLeaf ℓ
  set part := acc.pool.partition (fun b => onPath (pm' b.addr) v)
  set keep := match cap with | some Z => part.1.take Z | none => part.1
  set ov := match cap with | some Z => part.1.drop Z | none => []
  have hsplit : acc.pool.countP (fun b => b.addr == a) =
      keep.countP (fun b => b.addr == a) + (ov ++ part.2).countP (fun b => b.addr == a) := by
    rw [countP_partition (fun b => onPath (pm' b.addr) v) _ acc.pool, List.countP_append]
    rcases cap with _ | Z
    · simp [keep, ov, part]
    · have htd := congrArg (List.countP (fun b : Block N Val => b.addr == a))
        (List.take_append_drop Z part.1)
      rw [List.countP_append] at htd
      simp only [keep, ov]
      dsimp only [part] at htd ⊢
      omega
  have hsum : ∑ u : PathNode L, (if u = v then keep else acc.tree u).countP (fun b => b.addr == a) =
      keep.countP (fun b => b.addr == a) + ∑ u, (acc.tree u).countP (fun b => b.addr == a) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
    conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
    rw [hempty]
    simp only [↓reduceIte, List.countP_nil, zero_add]
    congr 1
    exact Finset.sum_congr rfl fun u hu => congrArg (List.countP _)
      (ite_eq_right_iff.mpr fun h => absurd h (Finset.mem_erase.mp hu).1)
  change (ov ++ part.2).countP (fun b => b.addr == a) +
    ∑ u, (if u = v then keep else acc.tree u).countP (fun b => b.addr == a) = _
  rw [hsum, hsplit]
  omega

private lemma evictStep_head_bypass {L N : ℕ} {Val : Type*} (Z : ℕ)
    (oldLeaf : Fin (2 ^ L)) (pm' : Fin N → Fin (2 ^ L)) (ℓ : Fin (L + 1))
    (acc : EvictState L N Val) {b : Block N Val}
    (hon : onPath (pm' b.addr) (pathNode oldLeaf ℓ) = true)
    (hb : b ∈ (evictStep (some Z) oldLeaf pm' ℓ acc).pool) :
    ((evictStep (some Z) oldLeaf pm' ℓ acc).tree (pathNode oldLeaf ℓ)).length = Z := by
  dsimp only [evictStep] at hb ⊢
  simp only [↓reduceIte]
  set part := acc.pool.partition (fun x => onPath (pm' x.addr) (pathNode oldLeaf ℓ))
  have hdrop : b ∈ part.1.drop Z := by
    rcases List.mem_append.mp hb with h1 | h2
    · exact h1
    · rw [((mem_partition_iff _ acc.pool b).2.mp h2).2] at hon
      cases hon
  have hlen : Z ≤ part.1.length := by
    by_contra hlt
    rw [List.drop_eq_nil_of_le (by omega)] at hdrop
    simp at hdrop
  rw [List.length_take, Nat.min_eq_left hlen]

private lemma evictList_spec {L N : ℕ} {Val : Type*} (cap : Option ℕ) (oldLeaf : Fin (2 ^ L))
    (pm' : Fin N → Fin (2 ^ L)) :
    ∀ (ℓs : List (Fin (L + 1))), ℓs.Nodup → ℓs.Pairwise (fun a b => a.val < b.val) →
      ∀ (pool : List (Block N Val)) (tree : PathNode L → List (Block N Val)),
      (∀ ℓ ∈ ℓs, tree (pathNode oldLeaf ℓ) = []) →
      EvictSpec cap oldLeaf pm' ℓs pool tree (evFold cap oldLeaf pm' ℓs pool tree)
  | [], _, _, _, _, _ =>
    ⟨fun _ _ => rfl, by simp, by simp, by simp, fun _ h => h, by simp, fun _ => rfl, by simp,
      by simp⟩
  | ℓ :: rest, hnd, hpw, pool, tree, hempty => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨hpw_a, hpw'⟩ := List.pairwise_cons.mp hpw
    have ih := evictList_spec cap oldLeaf pm' rest hnd' hpw' pool tree fun ℓ' hℓ' =>
      hempty ℓ' (List.mem_cons_of_mem _ hℓ')
    set v := pathNode oldLeaf ℓ
    set acc := evFold cap oldLeaf pm' rest pool tree
    set part := acc.pool.partition (fun b => onPath (pm' b.addr) v)
    set keep := match cap with | some Z => part.1.take Z | none => part.1
    have hv_not : ∀ ℓ' ∈ rest, v ≠ pathNode oldLeaf ℓ' := fun ℓ' hℓ' heq => by
      apply hnot
      have hlev := congrArg PathNode.level heq
      dsimp only [v, pathNode] at hlev
      rwa [hlev]
    have hev_v : (evFold cap oldLeaf pm' (ℓ :: rest) pool tree).tree v = keep :=
      ite_eq_left_iff.mpr fun h => absurd rfl h
    have hev_r : ∀ ℓ' ∈ rest, (evFold cap oldLeaf pm' (ℓ :: rest) pool tree).tree
        (pathNode oldLeaf ℓ') = acc.tree (pathNode oldLeaf ℓ') :=
      fun ℓ' hℓ' => ite_eq_right_iff.mpr fun h => absurd h (hv_not ℓ' hℓ').symm
    have hkeep_el : ∀ b ∈ keep, b ∈ part.1 := fun b hb => by
      rcases cap with _ | Z
      · exact hb
      · exact List.mem_of_mem_take hb
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu
      exact (ite_eq_right_iff.mpr fun h => absurd h (hu ℓ List.mem_cons_self)).trans
        (ih.out u fun ℓ' hℓ' => hu ℓ' (List.mem_cons_of_mem _ hℓ'))
    · intro Z hcap ℓ' hℓ'
      rcases List.mem_cons.mp hℓ' with rfl | hℓ'
      · rw [hev_v]
        cases hcap
        exact List.length_take_le Z part.1
      · rw [hev_r ℓ' hℓ']
        exact ih.cap_le Z hcap ℓ' hℓ'
    · intro hcap b hb ℓ' hℓ'
      subst hcap
      have hb' := (mem_partition_iff (fun x => onPath (pm' x.addr) v) acc.pool b).2.mp
        (by simpa only [evFold, List.foldr_cons, evictStep, List.nil_append] using hb)
      rcases List.mem_cons.mp hℓ' with rfl | hℓ'
      · exact hb'.2
      · exact ih.none_out rfl b hb'.1 ℓ' hℓ'
    · intro ℓ' hℓ' b hb
      rcases List.mem_cons.mp hℓ' with rfl | hℓ'
      · rw [hev_v] at hb
        exact ((mem_partition_iff _ acc.pool b).1.mp (hkeep_el _ hb)).2
      · rw [hev_r ℓ' hℓ'] at hb
        exact ih.onPath_bucket ℓ' hℓ' b hb
    · intro b hb
      exact ih.src_pool b (evictStep_mem_pool cap oldLeaf pm' ℓ acc hb)
    · intro ℓ' hℓ' b hb
      rcases List.mem_cons.mp hℓ' with rfl | hℓ'
      · rw [hev_v] at hb
        exact ih.src_pool b ((mem_partition_iff _ acc.pool b).1.mp (hkeep_el _ hb)).1
      · rw [hev_r ℓ' hℓ'] at hb
        exact ih.src_bucket ℓ' hℓ' b hb
    · intro a
      have htrv : acc.tree v = [] := (ih.out v hv_not).trans (hempty ℓ List.mem_cons_self)
      exact (evictStep_count_preserved cap oldLeaf pm' ℓ acc htrv a).trans (ih.count_preserved a)
    · intro Z hcap b ℓ' hℓ' hon hby
      rcases List.mem_cons.mp hℓ' with hEq | hℓ'_r
      · subst hEq
        subst hcap
        have hbpool : b ∈ (evictStep (some Z) oldLeaf pm' ℓ' acc).pool :=
          hby.elim id fun ⟨ℓ'', hℓ'', hlt, _⟩ => by
            rcases List.mem_cons.mp hℓ'' with hEq'' | hr
            · subst hEq''
              omega
            · have := hpw_a ℓ'' hr
              omega
        exact evictStep_head_bypass Z oldLeaf pm' ℓ' acc hon hbpool
      · rw [hev_r ℓ' hℓ'_r]
        refine ih.bypass_full Z hcap b ℓ' hℓ'_r hon ?_
        rcases hby with hb1 | ⟨ℓ'', hℓ'', hlt, hb2⟩
        · exact Or.inl (evictStep_mem_pool cap oldLeaf pm' ℓ acc hb1)
        · rcases List.mem_cons.mp hℓ'' with rfl | hℓ''_r
          · rw [hev_v] at hb2
            exact Or.inl ((mem_partition_iff _ acc.pool b).1.mp (hkeep_el _ hb2)).1
          · rw [hev_r ℓ'' hℓ''_r] at hb2
            exact Or.inr ⟨ℓ'', hℓ''_r, hlt, hb2⟩
    · intro hcap b ℓ' hℓ' hb ℓ₀ hℓ₀ hon
      rcases List.mem_cons.mp hℓ' with rfl | hℓ'_r
      · rw [hev_v] at hb
        have hb_acc := ((mem_partition_iff _ acc.pool b).1.mp (hkeep_el _ hb)).1
        rcases List.mem_cons.mp hℓ₀ with rfl | hℓ₀_r
        · exact le_rfl
        · exact absurd hon (by simp [ih.none_out hcap b hb_acc ℓ₀ hℓ₀_r])
      · rw [hev_r ℓ' hℓ'_r] at hb
        rcases List.mem_cons.mp hℓ₀ with rfl | hℓ₀_r
        · exact le_of_lt (hpw_a ℓ' hℓ'_r)
        · exact ih.deepest_none hcap b ℓ' hℓ'_r hb ℓ₀ hℓ₀_r hon

/-- Specification of path eviction `evictPath`. -/
theorem evictPath_spec {L N : ℕ} {Val : Type*} (cap : Option ℕ) (oldLeaf : Fin (2 ^ L))
    (pm' : Fin N → Fin (2 ^ L)) (pool : List (Block N Val))
    (tree : PathNode L → List (Block N Val))
    (hempty : ∀ ℓ : Fin (L + 1), tree (pathNode oldLeaf ℓ) = []) :
    EvictSpec cap oldLeaf pm' (List.finRange (L + 1)) pool tree
      (evictPath cap oldLeaf pm' pool tree) :=
  evictList_spec cap oldLeaf pm' (List.finRange (L + 1)) (List.nodup_finRange _)
    ((List.pairwise_lt_finRange _).imp fun h => h) pool tree fun ℓ _ => hempty ℓ

/-! ### Invariant Preservation and Functional Correctness -/

private lemma path_nodes_sum {L : ℕ} (oldLeaf : Fin (2 ^ L)) (f : PathNode L → ℕ) :
    ∑ ℓ : Fin (L + 1), f (pathNode oldLeaf ℓ) =
      ∑ v : PathNode L, if onPath oldLeaf v then f v else 0 := by
  symm
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun v _ => v.level) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro u hu v hv hlev
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, onPath, decide_eq_true_eq] at hu hv
    have hidx : u.index.val = v.index.val := by
      rw [hu, hv, hlev]
    exact PathNode.ext hlev hidx
  · intro ℓ _
    exact ⟨pathNode oldLeaf ℓ, by simp, rfl⟩
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    congr 1
    exact eq_pathNode_of_onPath hv

/-- Nodes off the accessed path are unchanged by `oramStep`. -/
theorem oramStep_out {L N : ℕ} {Val : Type*} [Inhabited Val] (cap : Option ℕ)
    (st : PathORAMState L N Val) (op : ORAMOp N Val) (newLeaf : Fin (2 ^ L))
    {v : PathNode L} (hv : onPath (st.posMap op.addr) v = false) :
    (oramStep cap st op newLeaf).state.tree v = st.tree v := by
  dsimp only [oramStep]
  rw [(evictPath_spec cap _ _ _ _ fun ℓ => by simp).out v
    (fun ℓ _ heq => by
      subst heq
      simp at hv)]
  simp [hv]

/-- Blocks remaining on the accessed path or stash after `oramStep` came from the stash or the
accessed path before the step. -/
theorem oramStep_src {L N : ℕ} {Val : Type*} [Inhabited Val] (cap : Option ℕ)
    (st : PathORAMState L N Val) (op : ORAMOp N Val) (newLeaf : Fin (2 ^ L))
    {b : Block N Val}
    (hb : b ∈ (oramStep cap st op newLeaf).state.stash ∨
      ∃ u, onPath (st.posMap op.addr) u = true ∧ b ∈ (oramStep cap st op newLeaf).state.tree u) :
    inStash st b.addr ∨ ∃ u0, onPath (st.posMap op.addr) u0 = true ∧ inBucket st b.addr u0 := by
  set oldLeaf := st.posMap op.addr
  set raw := st.stash ++ ((List.finRange (L + 1)).map fun ℓ => st.tree (pathNode oldLeaf ℓ)).flatten
  let hev := evictPath_spec (Val := Val) cap oldLeaf (Function.update st.posMap op.addr newLeaf)
    (raw.map fun q => if q.addr == op.addr then
      ⟨op.addr, op.writeVal.getD (((raw.find? (fun x => x.addr == op.addr)).map Block.val).getD
        default)⟩ else q)
    (fun u => if onPath oldLeaf u then [] else st.tree u) (fun ℓ => by simp)
  have hmap : ∃ q ∈ raw, (if q.addr == op.addr then
      ⟨op.addr, op.writeVal.getD (((raw.find? (fun x => x.addr == op.addr)).map Block.val).getD
        default)⟩ else q) = b := by
    dsimp only [oramStep] at hb
    exact hb.elim (fun h => List.mem_map.mp (hev.src_pool b h)) fun ⟨u, hon, h⟩ =>
      List.mem_map.mp (hev.src_bucket u.level (List.mem_finRange _) b
        (by rwa [eq_pathNode_of_onPath hon] at h))
  obtain ⟨q, hq, hqb⟩ := hmap
  have hqa : q.addr = b.addr := by
    by_cases h : q.addr = op.addr <;>
      simp only [beq_iff_eq, h, ↓reduceIte] at hqb <;> rw [← hqb]
    exact h
  rcases List.mem_append.mp hq with hqs | hqf
  · exact Or.inl ⟨q, hqs, hqa⟩
  · rw [List.mem_flatten] at hqf
    obtain ⟨bkt, hbkt, hqbkt⟩ := hqf
    rw [List.mem_map] at hbkt
    obtain ⟨ℓ, _, rfl⟩ := hbkt
    exact Or.inr ⟨pathNode oldLeaf ℓ, by simp, q, hqbkt, hqa⟩

private lemma readPathPool_count {L N : ℕ} {Val : Type*} (st : PathORAMState L N Val)
    (oldLeaf : Fin (2 ^ L)) (a : Fin N) :
    let pool₀ := st.stash ++
      ((List.finRange (L + 1)).map fun ℓ => st.tree (pathNode oldLeaf ℓ)).flatten
    pool₀.countP (fun b => b.addr == a) +
      ∑ v : PathNode L, (if onPath oldLeaf v then [] else st.tree v).countP (fun b => b.addr == a) =
    st.stash.countP (fun b => b.addr == a) +
      ∑ v : PathNode L, (st.tree v).countP (fun b => b.addr == a) := by
  dsimp only
  rw [List.countP_append, List.countP_flatten, List.map_map, ← Fin.sum_univ_def]
  dsimp only [Function.comp_def]
  rw [path_nodes_sum oldLeaf (fun v => (st.tree v).countP (fun b => b.addr == a)), add_assoc,
    ← Finset.sum_add_distrib]
  exact congrArg (st.stash.countP (fun b => b.addr == a) + ·)
    (Finset.sum_congr rfl fun v _ => by cases onPath oldLeaf v <;> simp)

private lemma readPathPool_mem_and_out {L N : ℕ} {Val : Type*} [Inhabited Val]
    {cap : Option ℕ} {mem : Fin N → Val} {st : PathORAMState L N Val}
    (hinv : ORAMInvariant cap mem st) (addr : Fin N) :
    let oldLeaf := st.posMap addr
    let pool₀ := st.stash ++
      ((List.finRange (L + 1)).map fun ℓ => st.tree (pathNode oldLeaf ℓ)).flatten
    (∀ b ∈ pool₀, b.val = mem b.addr) ∧
    (((pool₀.find? (fun b => b.addr == addr)).map Block.val).getD default = mem addr) := by
  set oldLeaf := st.posMap addr
  set pool₀ := st.stash ++
    ((List.finRange (L + 1)).map fun ℓ => st.tree (pathNode oldLeaf ℓ)).flatten
  have hmem : ∀ b ∈ pool₀, b.val = mem b.addr := fun b hb => by
    rcases List.mem_append.mp hb with hbst | hbfl
    · exact hinv.stash_mem b hbst
    · rw [List.mem_flatten] at hbfl
      obtain ⟨bkt, hbkt, hbb⟩ := hbfl
      rw [List.mem_map] at hbkt
      obtain ⟨ℓ, _, rfl⟩ := hbkt
      exact (hinv.tree_mem _ b hbb).2
  have h0 : ∀ v : PathNode L,
      (if onPath oldLeaf v then ([] : List (Block N Val)) else st.tree v).countP
        (fun b => b.addr == addr) = 0 := fun v => by
    by_cases hv : onPath oldLeaf v = true
    · simp [hv]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      by_contra hpos
      obtain ⟨b, hb, hba⟩ := List.countP_pos_iff.mp (Nat.pos_of_ne_zero hpos)
      exact hv (by simpa [show b.addr = addr by simpa using hba] using (hinv.tree_mem v b hb).1)
  have h1 := readPathPool_count st oldLeaf addr
  simp only [h0, Finset.sum_const_zero, add_zero] at h1
  have hcnt : pool₀.countP (fun b => b.addr == addr) = 1 := h1.trans (hinv.count_eq_one addr)
  have hsome : (pool₀.find? (fun b => b.addr == addr)).isSome :=
    List.find?_isSome.mpr (List.countP_pos_iff.mp (by omega))
  obtain ⟨b₀, hfind⟩ := Option.isSome_iff_exists.mp hsome
  refine ⟨hmem, ?_⟩
  rw [hfind]
  simp [hmem b₀ (List.mem_of_find?_eq_some hfind),
    show b₀.addr = addr by simpa using List.find?_some hfind]

/-- Every `oramStep` returns `mem op.addr`, preserves `ORAMInvariant`, and leaves the stash empty
when `cap = none`. -/
theorem oramStep_invariant_preserved {L N : ℕ} {Val : Type*} [Inhabited Val]
    {cap : Option ℕ} {mem : Fin N → Val} {st : PathORAMState L N Val}
    (hinv : ORAMInvariant cap mem st) (op : ORAMOp N Val) (newLeaf : Fin (2 ^ L)) :
    let res := oramStep cap st op newLeaf
    let mem' := Function.update mem op.addr (op.writeVal.getD (mem op.addr))
    res.outVal = mem op.addr ∧ ORAMInvariant cap mem' res.state ∧
      (cap = none → res.state.stash = []) := by
  dsimp only [oramStep]
  set oldLeaf := st.posMap op.addr
  set posMap' := Function.update st.posMap op.addr newLeaf
  set pool₀ := st.stash ++
    ((List.finRange (L + 1)).map fun ℓ => st.tree (pathNode oldLeaf ℓ)).flatten
  obtain ⟨hpool₀_mem, hout⟩ := readPathPool_mem_and_out hinv op.addr
  set outVal := ((pool₀.find? (fun b => b.addr == op.addr)).map Block.val).getD default
  set pool₁ := pool₀.map (fun b =>
    if b.addr == op.addr then ⟨op.addr, op.writeVal.getD outVal⟩ else b)
  set mem' := Function.update mem op.addr (op.writeVal.getD (mem op.addr))
  have hpool₁_mem : ∀ b ∈ pool₁, b.val = mem' b.addr := fun b hb => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
    by_cases hqa : q.addr = op.addr
    · simp [hqa, mem', hout]
    · simp only [beq_iff_eq, hqa, ↓reduceIte, mem']
      rw [Function.update_of_ne hqa]
      exact hpool₀_mem q hq
  have hpool₁_cnt : ∀ a : Fin N,
      pool₁.countP (fun b => b.addr == a) = pool₀.countP (fun b => b.addr == a) := fun a => by
    simp only [pool₁, List.countP_map]
    congr 1
    funext q
    simp only [Function.comp_apply, beq_iff_eq]
    split_ifs with h <;> simp [h]
  set cleared : PathNode L → List (Block N Val) :=
    fun v => if onPath oldLeaf v then [] else st.tree v
  have hev := evictPath_spec cap oldLeaf posMap' pool₁ cleared (fun ℓ => by simp [cleared])
  have houtTree : ∀ v, onPath oldLeaf v = false →
      (evictPath cap oldLeaf posMap' pool₁ cleared).tree v = st.tree v := fun v hv =>
    oramStep_out cap st op newLeaf hv
  refine ⟨hout, ⟨?_, fun a => by
      rw [hev.count_preserved a, hpool₁_cnt a, readPathPool_count, hinv.count_eq_one a],
    fun b hb => hpool₁_mem b (hev.src_pool b hb), ?_⟩, ?_⟩
  · intro Z hcap v
    by_cases hv : onPath oldLeaf v = true
    · rw [eq_pathNode_of_onPath hv]
      exact hev.cap_le Z hcap v.level (List.mem_finRange _)
    · dsimp only
      rw [houtTree v (Bool.eq_false_iff.mpr hv)]
      exact hinv.bucket_le Z hcap v
  · intro v b hb
    by_cases hv : onPath oldLeaf v = true
    · rw [eq_pathNode_of_onPath hv] at hb ⊢
      exact ⟨hev.onPath_bucket v.level (List.mem_finRange _) b hb,
        hpool₁_mem b (hev.src_bucket v.level (List.mem_finRange _) b hb)⟩
    · dsimp only at hb
      rw [houtTree v (Bool.eq_false_iff.mpr hv)] at hb
      have hne : b.addr ≠ op.addr := fun hba =>
        hv (by simpa [oldLeaf, hba] using (hinv.tree_mem v b hb).1)
      exact ⟨by simpa [posMap', Function.update_of_ne hne] using (hinv.tree_mem v b hb).1,
        by simpa [mem', Function.update_of_ne hne] using (hinv.tree_mem v b hb).2⟩
  · intro hcap
    refine List.eq_nil_iff_forall_not_mem.mpr fun b hb => ?_
    have hf := hev.none_out hcap b hb 0 (List.mem_finRange 0)
    have hrt : pathNode oldLeaf 0 = rootNode L :=
      PathNode.ext rfl (by simp [pathNode, leafAncestor, rootNode])
    rw [hrt, onPath_rootNode] at hf
    cases hf

/-- **Invariant preservation**: every `pathORAMStep` preserves `PathORAMInvariant` and returns
the current logical memory value `mem op.addr`. -/
theorem pathORAM_invariant_preserved {L N Z : ℕ} {Val : Type*} [Inhabited Val]
    {mem : Fin N → Val} {st : PathORAMState L N Val} (hinv : PathORAMInvariant Z mem st)
    (op : ORAMOp N Val) (newLeaf : Fin (2 ^ L)) :
    let res := pathORAMStep Z st op newLeaf
    let mem' := Function.update mem op.addr (op.writeVal.getD (mem op.addr))
    res.outVal = mem op.addr ∧ PathORAMInvariant Z mem' res.state :=
  let ⟨hout, hinv', _⟩ := oramStep_invariant_preserved hinv op newLeaf
  ⟨hout, hinv'⟩

/-- Multi-step correctness and invariant preservation for `oramRun`. -/
theorem oramRun_correct {L N q : ℕ} {Val : Type*} [Inhabited Val]
    {cap : Option ℕ} {mem₀ : Fin N → Val} {st₀ : PathORAMState L N Val}
    (hinv : ORAMInvariant cap mem₀ st₀)
    (ops : Fin q → ORAMOp N Val) (fresh : Fin q → Fin (2 ^ L)) :
    let res := oramRun cap st₀ ops fresh
    let eval := evalMem mem₀ ops
    res.outputs = eval.outputs ∧ ORAMInvariant cap eval.finalMem res.finalState ∧
      (q > 0 → cap = none → res.finalState.stash = []) := by
  induction q generalizing mem₀ st₀ with
  | zero =>
    exact ⟨funext fun i => Fin.elim0 i, hinv, fun h => by omega⟩
  | succ q ih =>
    dsimp only [oramRun, evalMem]
    obtain ⟨hout, hinv1, hst1⟩ := oramStep_invariant_preserved hinv (ops 0) (fresh 0)
    obtain ⟨houts, hinvF, hstF⟩ := ih hinv1 (fun i => ops i.succ) (fun i => fresh i.succ)
    refine ⟨funext (Fin.cases (by simp [hout]) fun j => by simp [houts]), hinvF, fun _ hcap => ?_⟩
    cases q with
    | zero => exact hst1 hcap
    | succ q' => exact hstF (Nat.succ_pos q') hcap

/-- **Correctness of Path ORAM**: over any sequence of `q` read/write operations `ops` and
any fresh leaf sequence `fresh`, every step returns the exact sequential memory value and
preserves `PathORAMInvariant`. -/
theorem pathORAM_correct {L N Z q : ℕ} {Val : Type*} [Inhabited Val]
    {mem₀ : Fin N → Val} {st₀ : PathORAMState L N Val} (hinv : PathORAMInvariant Z mem₀ st₀)
    (ops : Fin q → ORAMOp N Val) (fresh : Fin q → Fin (2 ^ L)) :
    let res := oramRun (some Z) st₀ ops fresh
    let eval := evalMem mem₀ ops
    res.outputs = eval.outputs ∧ PathORAMInvariant Z eval.finalMem res.finalState :=
  let ⟨houts, hinvF, _⟩ := oramRun_correct hinv ops fresh
  ⟨houts, hinvF⟩

/-- **Structural capacity invariant**: under `PathORAMInvariant Z mem st`, all `N` logical blocks
are partitioned between `st.stash` and the `2 ^ (L + 1) - 1` capacity-`Z` tree buckets, forcing
`N ≤ st.stash.length + Z * (2 ^ (L + 1) - 1)`. -/
theorem pathORAMInvariant_stash_length_ge {L N Z : ℕ} {Val : Type*} {mem : Fin N → Val}
    {st : PathORAMState L N Val} (hinv : PathORAMInvariant Z mem st) :
    N ≤ st.stash.length + Z * (2 ^ (L + 1) - 1) := by
  have hsum_eq : st.stash.length + ∑ v : PathNode L, (st.tree v).length = N := by
    rw [length_eq_sum_countP]
    simp_rw [length_eq_sum_countP]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    simp_rw [hinv.count_eq_one]
    simp
  have htree_le : ∑ v : PathNode L, (st.tree v).length ≤ Z * (2 ^ (L + 1) - 1) := by
    calc ∑ v : PathNode L, (st.tree v).length
        ≤ ∑ _ : PathNode L, Z := Finset.sum_le_sum fun v _ => hinv.bucket_le Z rfl v
      _ = Fintype.card (PathNode L) * Z := by simp
      _ = Z * (2 ^ (L + 1) - 1) := by rw [card_pathNode, mul_comm]
  omega

/-- `initInfState pm₀ mem₀` satisfies the infinite-bucket invariant `ORAMInvariant none mem₀`. -/
theorem initInfState_invariant {L N : ℕ} {Val : Type*}
    (pm₀ : Fin N → Fin (2 ^ L)) (mem₀ : Fin N → Val) :
    ORAMInvariant (L := L) (N := N) none mem₀ (initInfState pm₀ mem₀) := by
  refine ⟨(fun _ h => nomatch h), ?_, (fun _ h => nomatch h), ?_⟩
  · intro a
    rw [show (initInfState pm₀ mem₀).stash = [] from rfl, List.countP_nil, zero_add]
    have hv : ∀ v : PathNode L, ((initInfState pm₀ mem₀).tree v).countP (fun b => b.addr == a) =
        if v = leafNode L (pm₀ a) then 1 else 0 := fun v => by
      by_cases hL : v.level.val = L
      · simp only [initInfState, hL, ↓reduceDIte]
        rw [countP_filterMap_leaf pm₀ mem₀ ⟨v.index.val, by simpa [hL] using v.index.isLt⟩ a
          (List.finRange N) (List.nodup_finRange N)]
        by_cases hveq : v = leafNode L (pm₀ a)
        · subst hveq
          simp [leafNode]
        · have hne : pm₀ a ≠ ⟨v.index.val, by simpa [hL] using v.index.isLt⟩ := fun heq => by
            apply hveq
            exact PathNode.ext (Fin.ext hL) (by simpa [leafNode] using (congrArg Fin.val heq).symm)
          simp [hveq, hne]
      · simp only [initInfState, hL, ↓reduceDIte, List.countP_nil]
        exact (ite_eq_right_iff.mpr fun h => by
          subst h
          simp [leafNode] at hL).symm
    simp only [hv]
    rw [Finset.sum_eq_single (leafNode L (pm₀ a))
      (fun _ _ hb => ite_eq_right_iff.mpr fun h => absurd h hb)
      (fun h => absurd (Finset.mem_univ _) h)]
    simp
  · intro v b hb
    by_cases hL : v.level.val = L
    · simp only [initInfState, hL, ↓reduceDIte, List.mem_filterMap] at hb
      obtain ⟨a, _, hfb⟩ := hb
      by_cases hpm : pm₀ a = ⟨v.index.val, by simpa [hL] using v.index.isLt⟩
      · simp only [hpm, ↓reduceIte, Option.some.injEq] at hfb
        rw [← hfb]
        refine ⟨?_, rfl⟩
        simp only [onPath, leafAncestor, decide_eq_true_eq, Fin.ext_iff, hL, Nat.sub_self,
          pow_zero, Nat.div_one]
        exact (congrArg Fin.val hpm).symm
      · simp [hpm] at hfb
    · simp [initInfState, hL] at hb

/-! ### Access-Pattern Obliviousness -/

/-- The accessed leaves and final position map of `oramRun` depend only on the address sequence,
initial position map, and fresh leaves. -/
theorem oramRun_posMap_eq_posMapTrace {L N q : ℕ} {Val : Type*} [Inhabited Val]
    (cap : Option ℕ) (st : PathORAMState L N Val)
    (ops : Fin q → ORAMOp N Val) (fresh : Fin q → Fin (2 ^ L)) :
    PosMapTraceResult.mk (oramRun cap st ops fresh).accesses
      (oramRun cap st ops fresh).finalState.posMap =
      posMapTrace (fun i => (ops i).addr) st.posMap fresh := by
  induction q generalizing st with
  | zero => rfl
  | succ q ih =>
    dsimp only [oramRun, posMapTrace]
    have ih' := ih (oramStep cap st (ops 0) (fresh 0)).state
      (fun i => ops i.succ) (fun i => fresh i.succ)
    exact PosMapTraceResult.ext
      (funext (Fin.cases rfl fun j => congrFun (congrArg PosMapTraceResult.accesses ih') j))
      (funext fun i => congrFun (congrArg PosMapTraceResult.finalPosMap ih') i)

private def stepPosMapEquiv (L N : ℕ) (a : Fin N) :
    (Fin N → Fin (2 ^ L)) × Fin (2 ^ L) ≃ Fin (2 ^ L) × (Fin N → Fin (2 ^ L)) where
  toFun p := (p.1 a, Function.update p.1 a p.2)
  invFun q := (Function.update q.2 a q.1, q.2 a)
  left_inv p := Prod.ext (funext fun x => by by_cases hx : x = a <;> simp [hx]) (by simp)
  right_inv q := Prod.ext (by simp) (funext fun x => by by_cases hx : x = a <;> simp [hx])

/-- Under a uniform initial position map and independent uniform fresh leaves, the joint law of
`adaptivePosMapTrace sched pm₀ fresh` is independent uniform leaf accesses paired with a uniform
final position map, generalizing non-adaptive `posMapTrace` to arbitrary deterministic adaptive
address schedules. -/
theorem adaptivePosMapTrace_pmf_eq {L N q : ℕ} (sched : AdaptiveAddrSchedule L N q) :
    (do
      let pm₀ ← uniformOfFintype (Fin N → Fin (2 ^ L))
      let fresh ← uniformOfFintype (Fin q → Fin (2 ^ L))
      pure (adaptivePosMapTrace sched pm₀ fresh)) =
    (do
      let ps ← uniformOfFintype (Fin q → Fin (2 ^ L))
      let pm ← uniformOfFintype (Fin N → Fin (2 ^ L))
      pure (PosMapTraceResult.mk ps pm)) := by
  induction q with
  | zero =>
    have h0 : uniformOfFintype (Fin 0 → Fin (2 ^ L)) = PMF.pure Fin.elim0 :=
      eq_of_subsingleton _ _
    simp only [adaptivePosMapTrace, h0, PMF.pure_bind, Bind.bind, Pure.pure]
  | succ q ih =>
    calc (do
            let pm₀ ← uniformOfFintype (Fin N → Fin (2 ^ L))
            let fresh ← uniformOfFintype (Fin (q + 1) → Fin (2 ^ L))
            pure (adaptivePosMapTrace sched pm₀ fresh))
        = (uniformOfFintype (Fin N → Fin (2 ^ L))).bind fun pm₀ =>
            (uniformOfFintype (Fin (2 ^ L))).bind fun f₀ =>
              (uniformOfFintype (Fin q → Fin (2 ^ L))).map fun vr =>
                let a₀ := sched 0 Fin.elim0
                let r := adaptivePosMapTrace (sched.tail (pm₀ a₀))
                  (Function.update pm₀ a₀ f₀) vr
                PosMapTraceResult.mk (Fin.cons (pm₀ a₀) r.accesses) r.finalPosMap := by
          congr 1
          funext pm₀
          change (uniformOfFintype (Fin (q + 1) → Fin (2 ^ L))).bind _ = _
          rw [uniformOfFintype_fin_succ, PMF.bind_bind]
          simp_rw [PMF.bind_map]
          simp only [Function.comp_def, Fin.cons_zero, Fin.cons_succ, adaptivePosMapTrace]
          rfl
      _ = (uniformOfFintype (Fin (2 ^ L))).bind fun p₀ =>
            (uniformOfFintype (Fin N → Fin (2 ^ L))).bind fun pm₁ =>
              (uniformOfFintype (Fin q → Fin (2 ^ L))).map fun vr =>
                let r := adaptivePosMapTrace (sched.tail p₀) pm₁ vr
                PosMapTraceResult.mk (Fin.cons p₀ r.accesses) r.finalPosMap := by
          relabel_uniform (stepPosMapEquiv L N (sched 0 Fin.elim0))
      _ = (uniformOfFintype (Fin (2 ^ L))).bind fun p₀ =>
            (uniformOfFintype (Fin q → Fin (2 ^ L))).bind fun ps =>
              (uniformOfFintype (Fin N → Fin (2 ^ L))).map fun pm =>
                PosMapTraceResult.mk (Fin.cons p₀ ps) pm := by
          congr 1
          funext p₀
          have ih' := congrArg
            (PMF.map fun r : PosMapTraceResult L N q =>
              PosMapTraceResult.mk (Fin.cons p₀ r.accesses) r.finalPosMap)
            (ih (sched.tail p₀))
          simpa [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] using ih'
      _ = (do
            let ps ← uniformOfFintype (Fin (q + 1) → Fin (2 ^ L))
            let pm ← uniformOfFintype (Fin N → Fin (2 ^ L))
            pure (PosMapTraceResult.mk ps pm)) := by
          symm
          change (uniformOfFintype (Fin (q + 1) → Fin (2 ^ L))).bind _ = _
          rw [uniformOfFintype_fin_succ, PMF.bind_bind]
          simp_rw [PMF.bind_map]
          simp only [Function.comp_def]
          rfl

/-- Under a uniform initial position map and uniform fresh leaves, the joint law of the `q`-step
access trace and final position map is independent and uniform. -/
theorem posMapTrace_pmf_eq {L N q : ℕ} (addrs : Fin q → Fin N) :
    (do
      let pm₀ ← uniformOfFintype (Fin N → Fin (2 ^ L))
      let fresh ← uniformOfFintype (Fin q → Fin (2 ^ L))
      pure (posMapTrace addrs pm₀ fresh)) =
    (do
      let ps ← uniformOfFintype (Fin q → Fin (2 ^ L))
      let pm ← uniformOfFintype (Fin N → Fin (2 ^ L))
      pure (PosMapTraceResult.mk ps pm)) := by
  simp only [posMapTrace_eq_adaptivePosMapTrace]
  exact adaptivePosMapTrace_pmf_eq (fun k _ => addrs k)

/-- **Access-pattern leaf-index uniformity** (`arXiv:1202.5150v3` §3.6, p. 8): starting from a
uniform initial `posMap` and drawing independent uniform fresh leaves at each step, the `q`-step
physical leaf-index sequence for any fixed non-adaptive operation sequence `ops` has law
`uniformOfFintype (Fin q → Fin (2 ^ L))`, independent of `ops`. (Full §3.6 ORAM security also
requires dummy-padding buckets under randomized encryption and the stash-overflow tail bound.) -/
theorem pathORAM_accessPattern_oblivious {L N Z q : ℕ} {Val : Type*} [Inhabited Val]
    (tree₀ : (Fin N → Fin (2 ^ L)) → PathNode L → List (Block N Val))
    (stash₀ : (Fin N → Fin (2 ^ L)) → List (Block N Val)) (ops : Fin q → ORAMOp N Val) :
    (do
      let pm₀ ← uniformOfFintype (Fin N → Fin (2 ^ L))
      let fresh ← uniformOfFintype (Fin q → Fin (2 ^ L))
      pure (oramRun (some Z) ⟨pm₀, tree₀ pm₀, stash₀ pm₀⟩ ops fresh).accesses) =
      uniformOfFintype (Fin q → Fin (2 ^ L)) := by
  have h1 : ∀ pm₀ fresh, (oramRun (some Z) ⟨pm₀, tree₀ pm₀, stash₀ pm₀⟩ ops fresh).accesses =
      (posMapTrace (fun i => (ops i).addr) pm₀ fresh).accesses := fun pm₀ fresh =>
    congrArg PosMapTraceResult.accesses
      (oramRun_posMap_eq_posMapTrace (some Z) ⟨pm₀, tree₀ pm₀, stash₀ pm₀⟩ ops fresh)
  have h2 := congrArg (PMF.map PosMapTraceResult.accesses)
    (posMapTrace_pmf_eq (L := L) (fun i => (ops i).addr))
  simp only [h1]
  simpa [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, PMF.bind_const] using h2

end Cslib.Crypto.Protocols.ORAM.PathORAM
