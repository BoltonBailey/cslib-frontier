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
  and multi-step execution parameterized by fresh leaf choices; compiled execution uses proved
  `@[csimp]` materialized `Vector` implementations (`evictPathImpl`, `oramStepImpl`, `oramRunImpl`)
  so tree and position-map lookups keep `O(1)` closure depth across arbitrary step counts.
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

private def nodeIdx {L : ℕ} (v : PathNode L) : Fin (2 ^ (L + 1) - 1) :=
  ⟨2 ^ v.level.val - 1 + v.index.val, by
    have h1 : 1 ≤ 2 ^ v.level.val := Nat.one_le_two_pow
    have h2 : 2 ^ (v.level.val + 1) ≤ 2 ^ (L + 1) :=
      Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (Nat.lt_succ_iff.mp v.level.isLt))
    have h3 : v.index.val < 2 ^ v.level.val := v.index.isLt
    rw [pow_succ'] at h2
    omega⟩

private def nodeOfIdx {L : ℕ} (k : Fin (2 ^ (L + 1) - 1)) : PathNode L :=
  let ℓ := Nat.log2 (k.val + 1)
  have hle : 2 ^ ℓ ≤ k.val + 1 := Nat.log2_self_le (Nat.succ_ne_zero _)
  have hlt : k.val + 1 < 2 ^ (ℓ + 1) := Nat.lt_log2_self
  have hpow2 : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := pow_succ' 2 ℓ
  have hℓ : ℓ < L + 1 := by
    by_contra hge
    have hpow : 2 ^ (L + 1) ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hge)
    have hpos : 1 ≤ 2 ^ (L + 1) := Nat.one_le_two_pow
    omega
  have hidx : k.val + 1 - 2 ^ ℓ < 2 ^ ℓ := by omega
  ⟨⟨ℓ, hℓ⟩, ⟨k.val + 1 - 2 ^ ℓ, hidx⟩⟩

private theorem nodeOfIdx_nodeIdx {L : ℕ} (v : PathNode L) : nodeOfIdx (nodeIdx v) = v := by
  have h1 : 1 ≤ 2 ^ v.level.val := Nat.one_le_two_pow
  have hval : (nodeIdx v).val + 1 = 2 ^ v.level.val + v.index.val := by
    simp only [nodeIdx]
    omega
  have hlog : Nat.log2 ((nodeIdx v).val + 1) = v.level.val := by
    have hle : v.level.val ≤ Nat.log2 ((nodeIdx v).val + 1) :=
      (Nat.le_log2 (Nat.succ_ne_zero _)).mpr (by omega)
    have hlt : Nat.log2 ((nodeIdx v).val + 1) < v.level.val + 1 :=
      (Nat.log2_lt (Nat.succ_ne_zero _)).mpr (by
        have hi := v.index.isLt
        have hp2 : 2 ^ (v.level.val + 1) = 2 * 2 ^ v.level.val := pow_succ' 2 _
        omega)
    omega
  refine PathNode.ext (Fin.ext hlog) ?_
  change (nodeIdx v).val + 1 - 2 ^ Nat.log2 ((nodeIdx v).val + 1) = v.index.val
  rw [hlog, hval]
  omega

private def treeToVec {L N : ℕ} {Val : Type*} (tree : PathNode L → List (Block N Val)) :
    Vector (List (Block N Val)) (2 ^ (L + 1) - 1) :=
  Vector.ofFn fun k => tree (nodeOfIdx k)

private def vecToTree {L N : ℕ} {Val : Type*}
    (vec : Vector (List (Block N Val)) (2 ^ (L + 1) - 1)) (v : PathNode L) :
    List (Block N Val) :=
  vec[(nodeIdx v).val]

private theorem vecToTree_treeToVec {L N : ℕ} {Val : Type*}
    (tree : PathNode L → List (Block N Val)) :
    vecToTree (treeToVec tree) = tree := by
  funext v
  simp only [vecToTree, treeToVec, Vector.getElem_ofFn, Fin.eta, nodeOfIdx_nodeIdx]

private theorem vecToTree_set {L N : ℕ} {Val : Type*}
    (vec : Vector (List (Block N Val)) (2 ^ (L + 1) - 1)) (v : PathNode L)
    (b : List (Block N Val)) (u : PathNode L) :
    vecToTree (vec.set (nodeIdx v).val b) u = if u = v then b else vecToTree vec u := by
  by_cases h : u = v
  · subst h
    simp only [vecToTree, Vector.getElem_set_self, ↓reduceIte]
  · have hne : (nodeIdx v).val ≠ (nodeIdx u).val := fun heq =>
      h ((nodeOfIdx_nodeIdx u).symm.trans (congrArg nodeOfIdx (Fin.ext heq.symm) |>.trans
        (nodeOfIdx_nodeIdx v)))
    simp only [vecToTree, h, ↓reduceIte,
      Vector.getElem_set_ne (nodeIdx v).isLt (nodeIdx u).isLt hne]

private def evictStepVec {L N : ℕ} {Val : Type*}
    (cap : Option ℕ) (oldLeaf : Fin (2 ^ L)) (posMap' : Fin N → Fin (2 ^ L))
    (ℓ : Fin (L + 1))
    (acc : List (Block N Val) × Vector (List (Block N Val)) (2 ^ (L + 1) - 1)) :
    List (Block N Val) × Vector (List (Block N Val)) (2 ^ (L + 1) - 1) :=
  let v := pathNode oldLeaf ℓ
  let part := acc.1.partition (fun b => onPath (posMap' b.addr) v)
  let pool' := (match cap with | some Z => part.1.drop Z | none => []) ++ part.2
  let bkt := match cap with | some Z => part.1.take Z | none => part.1
  (pool', acc.2.set (nodeIdx v).val bkt)

private def toEvictState {L N : ℕ} {Val : Type*}
    (p : List (Block N Val) × Vector (List (Block N Val)) (2 ^ (L + 1) - 1)) :
    EvictState L N Val :=
  ⟨p.1, vecToTree p.2⟩

private theorem toEvictState_evictStepVec {L N : ℕ} {Val : Type*}
    (cap : Option ℕ) (oldLeaf : Fin (2 ^ L)) (posMap' : Fin N → Fin (2 ^ L))
    (ℓ : Fin (L + 1))
    (acc : List (Block N Val) × Vector (List (Block N Val)) (2 ^ (L + 1) - 1)) :
    toEvictState (evictStepVec cap oldLeaf posMap' ℓ acc) =
      evictStep cap oldLeaf posMap' ℓ (toEvictState acc) := by
  simp only [toEvictState, evictStepVec, evictStep]
  congr 1
  funext u
  exact vecToTree_set acc.2 (pathNode oldLeaf ℓ) _ u

private theorem toEvictState_foldr_evictStepVec {L N : ℕ} {Val : Type*}
    (cap : Option ℕ) (oldLeaf : Fin (2 ^ L)) (posMap' : Fin N → Fin (2 ^ L))
    (ℓs : List (Fin (L + 1)))
    (init : List (Block N Val) × Vector (List (Block N Val)) (2 ^ (L + 1) - 1)) :
    toEvictState (ℓs.foldr (evictStepVec cap oldLeaf posMap') init) =
      ℓs.foldr (evictStep cap oldLeaf posMap') (toEvictState init) := by
  induction ℓs with
  | nil => rfl
  | cons ℓ rest ih =>
    simp only [List.foldr_cons, toEvictState_evictStepVec, ih]

/-- Compiler implementation of `evictPath` updating a materialized bucket vector in place so each
node lookup takes constant time without stacking conditional closures. -/
def evictPathImpl {L N : ℕ} {Val : Type*}
    (cap : Option ℕ) (oldLeaf : Fin (2 ^ L)) (posMap' : Fin N → Fin (2 ^ L))
    (pool : List (Block N Val)) (tree : PathNode L → List (Block N Val)) :
    EvictState L N Val :=
  let (pool', vec') := (List.finRange (L + 1)).foldr (evictStepVec cap oldLeaf posMap')
    (pool, treeToVec tree)
  ⟨pool', vecToTree vec'⟩

/-- Proved compiler replacement of `evictPath` by `evictPathImpl`. -/
@[csimp] theorem evictPath_eq_evictPathImpl : @evictPath = @evictPathImpl := by
  funext L N Val cap oldLeaf posMap' pool tree
  change evictPath cap oldLeaf posMap' pool tree =
    toEvictState ((List.finRange (L + 1)).foldr (evictStepVec cap oldLeaf posMap')
      (pool, treeToVec tree))
  rw [toEvictState_foldr_evictStepVec, toEvictState, vecToTree_treeToVec, evictPath]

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

private theorem evictFold_pool_eq {L N : ℕ} {Val : Type*}
    (cap : Option ℕ) (oldLeaf : Fin (2 ^ L)) (pm' : Fin N → Fin (2 ^ L))
    (ℓs : List (Fin (L + 1))) (pool : List (Block N Val))
    (t₁ t₂ : PathNode L → List (Block N Val)) :
    (ℓs.foldr (evictStep cap oldLeaf pm') ⟨pool, t₁⟩).pool =
      (ℓs.foldr (evictStep cap oldLeaf pm') ⟨pool, t₂⟩).pool := by
  induction ℓs with
  | nil => rfl
  | cons ℓ rest ih =>
    simp only [List.foldr_cons, evictStep, ih]

private theorem evictFold_tree_eq {L N : ℕ} {Val : Type*}
    (cap : Option ℕ) (oldLeaf : Fin (2 ^ L)) (pm' : Fin N → Fin (2 ^ L))
    (ℓs : List (Fin (L + 1))) (pool : List (Block N Val))
    (t₁ t₂ : PathNode L → List (Block N Val)) (u : PathNode L)
    (hu : (∃ ℓ ∈ ℓs, u = pathNode oldLeaf ℓ) ∨ t₁ u = t₂ u) :
    (ℓs.foldr (evictStep cap oldLeaf pm') ⟨pool, t₁⟩).tree u =
      (ℓs.foldr (evictStep cap oldLeaf pm') ⟨pool, t₂⟩).tree u := by
  induction ℓs with
  | nil =>
    rcases hu with ⟨_, h, _⟩ | h
    · cases h
    · exact h
  | cons ℓ rest ih =>
    simp only [List.foldr_cons, evictStep]
    by_cases huv : u = pathNode oldLeaf ℓ
    · simp only [huv, ↓reduceIte, evictFold_pool_eq cap oldLeaf pm' rest pool t₁ t₂]
    · simp only [huv, ↓reduceIte]
      apply ih
      rcases hu with ⟨ℓ', hℓ', rfl⟩ | h
      · rcases List.mem_cons.mp hℓ' with rfl | hmem
        · exact absurd rfl huv
        · exact Or.inl ⟨ℓ', hmem, rfl⟩
      · exact Or.inr h

private theorem evictPath_clear_eq {L N : ℕ} {Val : Type*}
    (cap : Option ℕ) (oldLeaf : Fin (2 ^ L)) (pm' : Fin N → Fin (2 ^ L))
    (pool : List (Block N Val)) (tree : PathNode L → List (Block N Val)) :
    evictPath cap oldLeaf pm' pool (fun v => if onPath oldLeaf v then [] else tree v) =
      evictPath cap oldLeaf pm' pool tree := by
  cases h1 : evictPath cap oldLeaf pm' pool (fun v => if onPath oldLeaf v then [] else tree v)
  cases h2 : evictPath cap oldLeaf pm' pool tree
  have hp : (evictPath cap oldLeaf pm' pool
      (fun v => if onPath oldLeaf v then [] else tree v)).pool =
      (evictPath cap oldLeaf pm' pool tree).pool :=
    evictFold_pool_eq cap oldLeaf pm' (List.finRange (L + 1)) pool _ tree
  have ht : (evictPath cap oldLeaf pm' pool
      (fun v => if onPath oldLeaf v then [] else tree v)).tree =
      (evictPath cap oldLeaf pm' pool tree).tree := by
    funext u
    apply evictFold_tree_eq
    by_cases hon : onPath oldLeaf u = true
    · exact Or.inl ⟨u.level, List.mem_finRange _, eq_pathNode_of_onPath hon⟩
    · exact Or.inr (by simp [hon])
  rw [h1, h2] at hp ht
  exact congrArg₂ EvictState.mk hp ht

private def oramStepVec {L N : ℕ} {Val : Type*} [Inhabited Val]
    (cap : Option ℕ)
    (pmVec : Vector (Fin (2 ^ L)) N)
    (treeVec : Vector (List (Block N Val)) (2 ^ (L + 1) - 1))
    (stash : List (Block N Val))
    (op : ORAMOp N Val) (newLeaf : Fin (2 ^ L)) :
    Val × Vector (Fin (2 ^ L)) N × Vector (List (Block N Val)) (2 ^ (L + 1) - 1) ×
      List (Block N Val) :=
  let oldLeaf := pmVec[op.addr.val]
  let pmVec' := pmVec.set op.addr.val newLeaf
  let pool₀ := stash ++ ((List.finRange (L + 1)).map fun ℓ =>
    treeVec[(nodeIdx (pathNode oldLeaf ℓ)).val]).flatten
  let outVal := ((pool₀.find? (fun b => b.addr == op.addr)).map Block.val).getD default
  let pool₁ := pool₀.map (fun b =>
    if b.addr == op.addr then ⟨op.addr, op.writeVal.getD outVal⟩ else b)
  let (stash', treeVec') :=
    (List.finRange (L + 1)).foldr (evictStepVec cap oldLeaf fun a => pmVec'[a.val])
      (pool₁, treeVec)
  (outVal, pmVec', treeVec', stash')

private theorem getElem_set_eq_update {N : ℕ} {α : Type*}
    (vec : Vector α N) (a : Fin N) (v : α) :
    (fun x : Fin N => (vec.set a.val v)[x.val]) =
      Function.update (fun x : Fin N => vec[x.val]) a v := by
  funext x
  by_cases h : x = a
  · subst h
    simp
  · have hne : a.val ≠ x.val := fun heq => h (Fin.ext heq.symm)
    simp [Function.update_of_ne h, Vector.getElem_set_ne a.isLt x.isLt hne]

private theorem oramStepVec_spec {L N : ℕ} {Val : Type*} [Inhabited Val]
    (cap : Option ℕ)
    (pmVec : Vector (Fin (2 ^ L)) N)
    (treeVec : Vector (List (Block N Val)) (2 ^ (L + 1) - 1))
    (stash : List (Block N Val))
    (op : ORAMOp N Val) (newLeaf : Fin (2 ^ L)) :
    let r := oramStepVec cap pmVec treeVec stash op newLeaf
    StepResult.mk r.1 ⟨fun a => r.2.1[a.val], vecToTree r.2.2.1, r.2.2.2⟩ =
      oramStep cap ⟨fun a => pmVec[a.val], vecToTree treeVec, stash⟩ op newLeaf := by
  dsimp only [oramStepVec, oramStep]
  set oldLeaf := pmVec[op.addr.val]
  set pmVec' := pmVec.set op.addr.val newLeaf
  set pool₀ := stash ++ ((List.finRange (L + 1)).map fun ℓ =>
    treeVec[(nodeIdx (pathNode oldLeaf ℓ)).val]).flatten
  set outVal := ((pool₀.find? (fun b => b.addr == op.addr)).map Block.val).getD default
  set pool₁ := pool₀.map (fun b =>
    if b.addr == op.addr then ⟨op.addr, op.writeVal.getD outVal⟩ else b)
  have hpm : (fun a : Fin N => pmVec'[a.val]) =
      Function.update (fun a : Fin N => pmVec[a.val]) op.addr newLeaf :=
    getElem_set_eq_update pmVec op.addr newLeaf
  have hev : toEvictState ((List.finRange (L + 1)).foldr
      (evictStepVec cap oldLeaf fun a => pmVec'[a.val]) (pool₁, treeVec)) =
      evictPath cap oldLeaf (fun a => pmVec'[a.val]) pool₁
        (fun v => if onPath oldLeaf v then [] else vecToTree treeVec v) := by
    rw [toEvictState_foldr_evictStepVec, toEvictState, ← evictPath, evictPath_clear_eq]
  rw [← hpm]
  change StepResult.mk outVal
      ⟨fun a => pmVec'[a.val],
       (toEvictState ((List.finRange (L + 1)).foldr
         (evictStepVec cap oldLeaf fun a => pmVec'[a.val]) (pool₁, treeVec))).tree,
       (toEvictState ((List.finRange (L + 1)).foldr
         (evictStepVec cap oldLeaf fun a => pmVec'[a.val]) (pool₁, treeVec))).pool⟩ = _
  rw [hev]
  rfl

/-- Compiler implementation of `oramStep` materializing `posMap` and `tree` into flat `Vector`
tables so repeated steps keep `O(1)` closure depth. -/
def oramStepImpl {L N : ℕ} {Val : Type*} [Inhabited Val]
    (cap : Option ℕ) (st : PathORAMState L N Val)
    (op : ORAMOp N Val) (newLeaf : Fin (2 ^ L)) : StepResult L N Val :=
  let (outVal, pmVec', treeVec', stash') :=
    oramStepVec cap (Vector.ofFn st.posMap) (treeToVec st.tree) st.stash op newLeaf
  ⟨outVal, ⟨fun a => pmVec'[a.val], vecToTree treeVec', stash'⟩⟩

/-- Proved compiler replacement of `oramStep` by `oramStepImpl`. -/
@[csimp] theorem oramStep_eq_oramStepImpl : @oramStep = @oramStepImpl := by
  funext L N Val _ cap st op newLeaf
  have h := oramStepVec_spec cap (Vector.ofFn st.posMap) (treeToVec st.tree) st.stash op newLeaf
  have hpm : (fun a : Fin N => (Vector.ofFn st.posMap)[a.val]) = st.posMap :=
    funext fun a => by simp
  simpa only [oramStepImpl, hpm, vecToTree_treeToVec] using h.symm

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

private def oramRunVec {L N q : ℕ} {Val : Type*} [Inhabited Val] (cap : Option ℕ)
    (ops : Fin q → ORAMOp N Val) (fresh : Fin q → Fin (2 ^ L)) :
    ∀ (m k : ℕ), k + m = q →
      Vector (Fin (2 ^ L)) N → Vector (List (Block N Val)) (2 ^ (L + 1) - 1) →
      List (Block N Val) →
      Vector (Fin (2 ^ L)) k → Vector Val k →
      RunResult L N q Val
  | 0, k, hkm, pmVec, treeVec, stash, accVec, outVec =>
    ⟨fun j => accVec[j.val]'(by omega), fun j => outVec[j.val]'(by omega),
      ⟨fun a => pmVec[a.val], vecToTree treeVec, stash⟩⟩
  | m + 1, k, hkm, pmVec, treeVec, stash, accVec, outVec =>
    let i : Fin q := ⟨k, by omega⟩
    let op := ops i
    let p := pmVec[op.addr.val]
    let (outVal, pmVec', treeVec', stash') :=
      oramStepVec cap pmVec treeVec stash op (fresh i)
    oramRunVec cap ops fresh m (k + 1) (by omega) pmVec' treeVec' stash'
      (accVec.push p) (outVec.push outVal)

private theorem push_cons_eq {q m k : ℕ} {α : Type*} (hkm : k + (m + 1) = q)
    (v : Vector α k) (x : α) (f : Fin m → α) (j : Fin q) :
    (if hj : j.val < k + 1 then (v.push x)[j.val] else f ⟨j.val - (k + 1), by omega⟩) =
      if hj : j.val < k then v[j.val]
      else (Fin.cons x f : Fin (m + 1) → α) ⟨j.val - k, by omega⟩ := by
  by_cases hlt : j.val < k
  · simp [hlt, show j.val < k + 1 by omega]
  · by_cases heq : j.val = k
    · have h0 : (⟨j.val - k, by omega⟩ : Fin (m + 1)) = 0 := Fin.ext (by simp [heq])
      rw [dite_eq_left (by omega), dite_eq_right hlt, Vector.getElem_push, dite_eq_right hlt, h0,
        Fin.cons_zero]
    · have hge : ¬ j.val < k + 1 := by omega
      have hsub : (⟨j.val - k, by omega⟩ : Fin (m + 1)) =
          (⟨j.val - (k + 1), by omega⟩ : Fin m).succ := Fin.ext (by simp; omega)
      simp only [hlt, hge, ↓reduceDIte, hsub, Fin.cons_succ]

private theorem oramRunVec_spec {L N q : ℕ} {Val : Type*} [Inhabited Val] (cap : Option ℕ)
    (ops : Fin q → ORAMOp N Val) (fresh : Fin q → Fin (2 ^ L)) :
    ∀ (m k : ℕ) (hkm : k + m = q)
      (pmVec : Vector (Fin (2 ^ L)) N)
      (treeVec : Vector (List (Block N Val)) (2 ^ (L + 1) - 1))
      (stash : List (Block N Val))
      (accVec : Vector (Fin (2 ^ L)) k) (outVec : Vector Val k),
      let res := oramRun cap ⟨fun a => pmVec[a.val], vecToTree treeVec, stash⟩
        (fun j : Fin m => ops ⟨k + j.val, by omega⟩)
        (fun j : Fin m => fresh ⟨k + j.val, by omega⟩)
      oramRunVec cap ops fresh m k hkm pmVec treeVec stash accVec outVec =
        ⟨fun j => if hj : j.val < k then accVec[j.val] else res.accesses ⟨j.val - k, by omega⟩,
         fun j => if hj : j.val < k then outVec[j.val] else res.outputs ⟨j.val - k, by omega⟩,
         res.finalState⟩
  | 0, k, hkm, pmVec, treeVec, stash, accVec, outVec => by
    refine congrArg₂ (fun a o => RunResult.mk a o _) ?_ ?_ <;>
      (funext j; simp [show j.val < k by omega])
  | m + 1, k, hkm, pmVec, treeVec, stash, accVec, outVec => by
    dsimp only [oramRunVec, oramRun]
    set i : Fin q := ⟨k, by omega⟩
    set r := oramStepVec cap pmVec treeVec stash (ops i) (fresh i)
    have hstep : StepResult.mk r.1 ⟨fun a => r.2.1[a.val], vecToTree r.2.2.1, r.2.2.2⟩ =
        oramStep cap ⟨fun a => pmVec[a.val], vecToTree treeVec, stash⟩ (ops i) (fresh i) :=
      oramStepVec_spec cap pmVec treeVec stash (ops i) (fresh i)
    have hst : (⟨fun a => r.2.1[a.val], vecToTree r.2.2.1, r.2.2.2⟩ : PathORAMState L N Val) =
        (oramStep cap ⟨fun a => pmVec[a.val], vecToTree treeVec, stash⟩ (ops i) (fresh i)).state :=
      congrArg StepResult.state hstep
    have hout : r.1 =
        (oramStep cap ⟨fun a => pmVec[a.val], vecToTree treeVec, stash⟩ (ops i) (fresh i)).outVal :=
      congrArg StepResult.outVal hstep
    have hih := oramRunVec_spec cap ops fresh m (k + 1) (by omega)
      r.2.1 r.2.2.1 r.2.2.2 (accVec.push pmVec[(ops i).addr.val]) (outVec.push r.1)
    rw [hih]
    have hrest : oramRun cap ⟨fun a => r.2.1[a.val], vecToTree r.2.2.1, r.2.2.2⟩
        (fun j : Fin m => ops ⟨k + 1 + j.val, by omega⟩)
        (fun j : Fin m => fresh ⟨k + 1 + j.val, by omega⟩) =
        oramRun cap
          (oramStep cap ⟨fun a => pmVec[a.val], vecToTree treeVec, stash⟩ (ops i) (fresh i)).state
          (fun j : Fin m => ops ⟨k + j.succ.val, by omega⟩)
          (fun j : Fin m => fresh ⟨k + j.succ.val, by omega⟩) := by
      rw [hst]
      congr 1 <;> (funext j; congr 1; apply Fin.ext; dsimp only [Fin.val_succ]; omega)
    rw [hrest]
    refine congrArg₂ (fun a o => RunResult.mk a o _) ?_ ?_
    · exact funext fun j => push_cons_eq hkm accVec pmVec[(ops i).addr.val] _ j
    · exact funext fun j => hout ▸ push_cons_eq hkm outVec r.1 _ j

/-- Compiler implementation of `oramRun` materializing `posMap` and `tree` once at entry and
updating buckets and output arrays in place across all `q` steps. -/
def oramRunImpl {L N : ℕ} {Val : Type*} [Inhabited Val] (cap : Option ℕ)
    {q : ℕ} (st : PathORAMState L N Val) (ops : Fin q → ORAMOp N Val)
    (fresh : Fin q → Fin (2 ^ L)) : RunResult L N q Val :=
  oramRunVec cap ops fresh q 0 (Nat.zero_add q)
    (Vector.ofFn st.posMap) (treeToVec st.tree) st.stash
    (Vector.emptyWithCapacity q) (Vector.emptyWithCapacity q)

/-- Proved compiler replacement of `oramRun` by `oramRunImpl`. -/
@[csimp] theorem oramRun_eq_oramRunImpl : @oramRun = @oramRunImpl := by
  funext L N Val _ cap q st ops fresh
  have h := oramRunVec_spec cap ops fresh q 0 (Nat.zero_add q)
    (Vector.ofFn st.posMap) (treeToVec st.tree) st.stash
    (Vector.emptyWithCapacity q) (Vector.emptyWithCapacity q)
  have hpm : (fun a : Fin N => (Vector.ofFn st.posMap)[a.val]) = st.posMap :=
    funext fun a => by simp
  have hops : (fun j : Fin q => ops ⟨0 + j.val, by omega⟩) = ops :=
    funext fun j => congrArg ops (Fin.ext (Nat.zero_add j.val))
  have hfr : (fun j : Fin q => fresh ⟨0 + j.val, by omega⟩) = fresh :=
    funext fun j => congrArg fresh (Fin.ext (Nat.zero_add j.val))
  rw [oramRunImpl, h]
  simp only [hpm, vecToTree_treeToVec, hops, hfr, Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero,
    Fin.eta]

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
    simp only [posMapTrace, adaptivePosMapTrace,
      posMapTrace_eq_adaptivePosMapTrace (fun i => addrs i.succ)]
    rfl

/-! ### List and Count Helpers -/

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
  · exact Or.inl (by simpa [inStash, List.countP_pos_iff] using hs)
  · obtain ⟨v, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
      (f := fun u : PathNode L => (st.tree u).countP (fun b => b.addr == a)) (by omega)
    exact Or.inr ⟨v, by simpa [inBucket, List.countP_pos_iff] using Nat.pos_of_ne_zero hne⟩

/-- Under `ORAMInvariant`, a block cannot simultaneously appear in the stash and a tree bucket. -/
theorem oramInv_not_stash_and_bucket {L N : ℕ} {Val : Type*} {cap : Option ℕ}
    {mem : Fin N → Val} {st : PathORAMState L N Val} (hinv : ORAMInvariant cap mem st)
    {a : Fin N} {v : PathNode L} (hs : inStash st a) (hb : inBucket st a v) : False := by
  have h1 : 0 < st.stash.countP (fun b => b.addr == a) := by
    simpa [inStash, List.countP_pos_iff] using hs
  have h2 : 0 < (st.tree v).countP (fun b => b.addr == a) := by
    simpa [inBucket, List.countP_pos_iff] using hb
  have := Finset.single_le_sum (f := fun u : PathNode L => (st.tree u).countP (·.addr == a))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  have := hinv.count_eq_one a
  omega

/-- Under `ORAMInvariant`, each block appears in at most one tree bucket. -/
theorem oramInv_bucket_eq {L N : ℕ} {Val : Type*} {cap : Option ℕ} {mem : Fin N → Val}
    {st : PathORAMState L N Val} (hinv : ORAMInvariant cap mem st) {a : Fin N} {u v : PathNode L}
    (hu : inBucket st a u) (hv : inBucket st a v) : u = v := by
  by_contra hne
  have h1 : 0 < (st.tree u).countP (fun b => b.addr == a) := by
    simpa [inBucket, List.countP_pos_iff] using hu
  have h2 : 0 < (st.tree v).countP (fun b => b.addr == a) := by
    simpa [inBucket, List.countP_pos_iff] using hv
  have hle : (st.tree u).countP (fun b => b.addr == a) + (st.tree v).countP (fun b => b.addr == a) ≤
      ∑ w : PathNode L, (st.tree w).countP (fun b => b.addr == a) := by
    simpa [Finset.sum_pair hne] using Finset.sum_le_univ_sum_of_nonneg (s := {u, v})
      (f := fun w : PathNode L => (st.tree w).countP (fun b => b.addr == a)) fun _ => Nat.zero_le _
  have := hinv.count_eq_one a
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
    set ov := match cap with | some Z => part.1.drop Z | none => []
    have hpart : part = (acc.pool.filter (fun b => onPath (pm' b.addr) v),
        acc.pool.filter (not ∘ fun b => onPath (pm' b.addr) v)) := List.partition_eq_filter_filter
    have hko : keep ++ ov = part.1 := by
      cases cap <;> [exact List.append_nil _; exact List.take_append_drop _ _]
    have hkeep : ∀ b ∈ keep, b ∈ acc.pool ∧ onPath (pm' b.addr) v = true := fun b hb => by
      simpa [hpart] using (hko ▸ List.mem_append_left ov hb : b ∈ part.1)
    have hpool : ∀ b ∈ ov ++ part.2, b ∈ acc.pool := fun b hb => (List.mem_append.mp hb).elim
      (fun h =>
        (by simpa [hpart] using (hko ▸ List.mem_append_right keep h : b ∈ part.1) : _ ∧ _).1)
      (fun h => (by simpa [hpart] using h : _ ∧ _).1)
    have hv_not : ∀ ℓ' ∈ rest, v ≠ pathNode oldLeaf ℓ' := fun ℓ' hℓ' h =>
      hnot ((show ℓ = ℓ' from congrArg PathNode.level h) ▸ hℓ')
    have hev_v : (evFold cap oldLeaf pm' (ℓ :: rest) pool tree).tree (pathNode oldLeaf ℓ) = keep :=
      ite_eq_left_iff.mpr fun h => absurd rfl h
    have hev_r : ∀ ℓ' ∈ rest, (evFold cap oldLeaf pm' (ℓ :: rest) pool tree).tree
        (pathNode oldLeaf ℓ') = acc.tree (pathNode oldLeaf ℓ') :=
      fun ℓ' hℓ' => ite_eq_right_iff.mpr fun h => absurd h (hv_not ℓ' hℓ').symm
    refine ⟨fun u hu => (ite_eq_right_iff.mpr fun h => absurd h (hu ℓ List.mem_cons_self)).trans
        (ih.out u fun ℓ' hℓ' => hu ℓ' (List.mem_cons_of_mem _ hℓ')),
      fun Z hcap ℓ' hℓ' => (List.mem_cons.mp hℓ').elim (fun h => by
          subst h hcap
          exact hev_v ▸ List.length_take_le Z part.1)
        (fun h => hev_r ℓ' h ▸ ih.cap_le Z hcap ℓ' h),
      fun hcap b hb ℓ' hℓ' => by
        subst hcap
        have hb' : b ∈ acc.pool ∧ onPath (pm' b.addr) v = false := by
          simpa [evFold, evictStep, hpart] using hb
        exact (List.mem_cons.mp hℓ').elim (· ▸ hb'.2) (ih.none_out rfl b hb'.1 ℓ'),
      fun ℓ' hℓ' b hb => (List.mem_cons.mp hℓ').elim
        (fun h => h.symm ▸ (hkeep b (hev_v ▸ h ▸ hb)).2)
        (fun h => ih.onPath_bucket ℓ' h b (hev_r ℓ' h ▸ hb)),
      fun b hb => ih.src_pool b (hpool b hb),
      fun ℓ' hℓ' b hb => (List.mem_cons.mp hℓ').elim
        (fun h => ih.src_pool b (hkeep b (hev_v ▸ h ▸ hb)).1)
        (fun h => ih.src_bucket ℓ' h b (hev_r ℓ' h ▸ hb)),
      fun a => ?_, ?_,
      fun hcap b ℓ' hℓ' hb ℓ₀ hℓ₀ hon => (List.mem_cons.mp hℓ').elim
        (fun h => (List.mem_cons.mp hℓ₀).elim (fun h₀ => h ▸ h₀ ▸ le_rfl) fun h₀ =>
          absurd hon (by simp [ih.none_out hcap b (hkeep b (hev_v ▸ h ▸ hb)).1 ℓ₀ h₀]))
        (fun h => (List.mem_cons.mp hℓ₀).elim (· ▸ le_of_lt (hpw_a ℓ' h))
          (ih.deepest_none hcap b ℓ' h (hev_r ℓ' h ▸ hb) ℓ₀ · hon))⟩
    · have htrv : acc.tree v = [] := (ih.out v hv_not).trans (hempty ℓ List.mem_cons_self)
      have hfl (l : List (Block N Val)) : (l.filter (fun b => onPath (pm' b.addr) v)).countP
          (fun b => b.addr == a) + (l.filter (not ∘ fun b => onPath (pm' b.addr) v)).countP
          (fun b => b.addr == a) = l.countP (fun b => b.addr == a) := by
        induction l with
        | nil => rfl
        | cons x _ ihx =>
          cases hp : onPath (pm' x.addr) v <;> cases hq : x.addr == a <;>
            simp [hp, hq, ihx] <;> omega
      have hcnt := congrArg (List.countP (fun b => b.addr == a)) hko
      have hsum : ∑ u : PathNode L, (if u = v then keep else acc.tree u).countP (·.addr == a) =
          keep.countP (fun b => b.addr == a) + ∑ u, (acc.tree u).countP (fun b => b.addr == a) := by
        rw [show keep.countP (fun b => b.addr == a) = ∑ u : PathNode L,
          if u = v then keep.countP (fun b => b.addr == a) else 0 by simp, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ => by split_ifs <;> simp_all
      change (ov ++ part.2).countP _ + ∑ u, (if u = v then keep else acc.tree u).countP _ = _
      have := hfl acc.pool
      have := ih.count_preserved a
      simp only [List.countP_append, hpart] at hcnt ⊢
      omega
    · rintro Z rfl b ℓ' hℓ' hon hby
      rcases List.mem_cons.mp hℓ' with rfl | hℓ'_r
      · have hbp : b ∈ ov ++ part.2 := hby.elim id fun ⟨ℓ'', hℓ'', hlt, _⟩ =>
          False.elim ((List.mem_cons.mp hℓ'').elim (fun h => Nat.lt_irrefl _ (h ▸ hlt))
            fun hr => Nat.lt_asymm hlt (hpw_a ℓ'' hr))
        have hpos := List.length_pos_of_mem ((List.mem_append.mp hbp).resolve_right fun h => by
          simp [hpart, v, hon] at h)
        rw [hev_v]
        simp only [ov, keep, List.length_drop, List.length_take] at hpos ⊢
        omega
      · rw [hev_r ℓ' hℓ'_r]
        exact ih.bypass_full Z rfl b ℓ' hℓ'_r hon (hby.elim (Or.inl ∘ hpool b)
          fun ⟨ℓ'', hℓ'', hlt, hb2⟩ => (List.mem_cons.mp hℓ'').elim
            (fun h => Or.inl (hkeep b (hev_v ▸ h ▸ hb2)).1)
            (fun h => Or.inr ⟨ℓ'', h, hlt, hev_r ℓ'' h ▸ hb2⟩))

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
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun v _ => v.level) (fun _ _ => Finset.mem_univ _)
    (fun u hu v hv h => (eq_pathNode_of_onPath (Finset.mem_filter.mp hu).2).trans
      (h ▸ (eq_pathNode_of_onPath (Finset.mem_filter.mp hv).2).symm))
    (fun ℓ _ => ⟨pathNode oldLeaf ℓ, by simp, rfl⟩)
    (fun v hv => congrArg f (eq_pathNode_of_onPath (Finset.mem_filter.mp hv).2))

/-- Nodes off the accessed path are unchanged by `oramStep`. -/
theorem oramStep_out {L N : ℕ} {Val : Type*} [Inhabited Val] (cap : Option ℕ)
    (st : PathORAMState L N Val) (op : ORAMOp N Val) (newLeaf : Fin (2 ^ L))
    {v : PathNode L} (hv : onPath (st.posMap op.addr) v = false) :
    (oramStep cap st op newLeaf).state.tree v = st.tree v := by
  dsimp only [oramStep]
  rw [(evictPath_spec cap _ _ _ _ fun _ => by simp).out v fun ℓ _ h => by simp [h] at hv]
  simp [hv]

/-- Blocks remaining on the accessed path or stash after `oramStep` came from the stash or the
accessed path before the step. -/
theorem oramStep_src {L N : ℕ} {Val : Type*} [Inhabited Val] (cap : Option ℕ)
    (st : PathORAMState L N Val) (op : ORAMOp N Val) (newLeaf : Fin (2 ^ L))
    {b : Block N Val}
    (hb : b ∈ (oramStep cap st op newLeaf).state.stash ∨
      ∃ u, onPath (st.posMap op.addr) u = true ∧ b ∈ (oramStep cap st op newLeaf).state.tree u) :
    inStash st b.addr ∨ ∃ u0, onPath (st.posMap op.addr) u0 = true ∧ inBucket st b.addr u0 := by
  dsimp only [oramStep] at hb
  obtain ⟨q, hq, hqb⟩ := List.mem_map.mp <| hb.elim
    ((evictPath_spec (Val := Val) cap _ _ _ _ fun _ => by simp).src_pool b)
    fun ⟨u, hu, h⟩ => (evictPath_spec (Val := Val) cap _ _ _ _ fun _ => by simp).src_bucket
      u.level (List.mem_finRange _) b (eq_pathNode_of_onPath hu ▸ h)
  have hqa : q.addr = b.addr := by
    split_ifs at hqb with h
    · exact (by simpa using h : q.addr = op.addr).trans (congrArg Block.addr hqb)
    · exact congrArg Block.addr hqb
  exact (List.mem_append.mp hq).elim (fun h => Or.inl ⟨q, h, hqa⟩) fun h => by
    simp only [List.mem_flatten, List.mem_map, List.mem_finRange, true_and] at h
    obtain ⟨_, ⟨ℓ, rfl⟩, hqbkt⟩ := h
    exact Or.inr ⟨pathNode (st.posMap op.addr) ℓ, onPath_pathNode _ _, q, hqbkt, hqa⟩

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
  simp only [Function.comp_apply]
  rw [path_nodes_sum oldLeaf (fun v => (st.tree v).countP (fun b => b.addr == a)),
    add_assoc, ← Finset.sum_add_distrib]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun v _ => by cases onPath oldLeaf v <;> simp)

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
  have hpool₀_mem : ∀ b ∈ pool₀, b.val = mem b.addr := fun b hb => by
    simp only [pool₀, List.mem_append, List.mem_flatten, List.mem_map, List.mem_finRange,
      true_and] at hb
    exact hb.elim (hinv.stash_mem b) fun ⟨_, ⟨_, rfl⟩, h⟩ => (hinv.tree_mem _ b h).2
  have hout : ((pool₀.find? (fun b => b.addr == op.addr)).map Block.val).getD default =
      mem op.addr := by
    have hex : ∃ b ∈ pool₀, (b.addr == op.addr) = true := (oramInv_exists_loc hinv op.addr).elim
      (fun ⟨b, hb, hba⟩ => ⟨b, List.mem_append_left _ hb, by simp [hba]⟩)
      fun ⟨v, b, hb, hba⟩ => ⟨b, List.mem_append_right _ <| List.mem_flatten.mpr
        ⟨st.tree v, List.mem_map.mpr ⟨v.level, List.mem_finRange _, congrArg st.tree
          (eq_pathNode_of_onPath (by simpa [oldLeaf, hba] using (hinv.tree_mem v b hb).1)).symm⟩,
          hb⟩, by simp [hba]⟩
    obtain ⟨b₀, hfind⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
    simpa [hfind, show b₀.addr = op.addr by simpa using List.find?_some hfind] using
      hpool₀_mem b₀ (List.mem_of_find?_eq_some hfind)
  set pool₁ := pool₀.map (fun b => if b.addr == op.addr then
    ⟨op.addr, op.writeVal.getD (((pool₀.find? (fun b => b.addr == op.addr)).map Block.val).getD
      default)⟩ else b)
  set mem' := Function.update mem op.addr (op.writeVal.getD (mem op.addr))
  have hpool₁_mem : ∀ b ∈ pool₁, b.val = mem' b.addr := fun b hb => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
    by_cases h : q.addr = op.addr <;> simp [mem', hout, h, Function.update_of_ne, hpool₀_mem q hq]
  have hpool₁_cnt (a : Fin N) :
      pool₁.countP (fun b => b.addr == a) = pool₀.countP (fun b => b.addr == a) := by
    rw [List.countP_map]
    exact congrArg (List.countP · pool₀)
      (funext fun q => by by_cases h : q.addr = op.addr <;> simp [h])
  have hev := evictPath_spec cap oldLeaf posMap' pool₁
    (fun v => if onPath oldLeaf v then [] else st.tree v) fun _ => by simp
  refine ⟨hout, ⟨fun Z hcap v => if hv : onPath oldLeaf v = true then
      eq_pathNode_of_onPath hv ▸ hev.cap_le Z hcap v.level (List.mem_finRange _) else
      (oramStep_out cap st op newLeaf (Bool.eq_false_iff.mpr hv)).symm ▸ hinv.bucket_le Z hcap v,
    fun a => by rw [hev.count_preserved a, hpool₁_cnt a, readPathPool_count, hinv.count_eq_one a],
    fun b hb => hpool₁_mem b (hev.src_pool b hb), fun v b hb => ?_⟩,
    fun hcap => List.eq_nil_iff_forall_not_mem.mpr fun b hb => by
      simpa [show pathNode oldLeaf 0 = rootNode L from
        PathNode.ext rfl (by simp [pathNode, leafAncestor, rootNode]), onPath_rootNode] using
        hev.none_out hcap b hb 0 (List.mem_finRange 0)⟩
  by_cases hv : onPath oldLeaf v = true
  · rw [eq_pathNode_of_onPath hv] at hb ⊢
    exact ⟨hev.onPath_bucket v.level (List.mem_finRange _) b hb,
      hpool₁_mem b (hev.src_bucket v.level (List.mem_finRange _) b hb)⟩
  · dsimp only at hb ⊢
    rw [hev.out v fun ℓ _ h => by simp [h] at hv, ite_eq_right_iff.mpr fun h => absurd h hv] at hb
    have hne : b.addr ≠ op.addr := fun hba =>
      hv (by simpa [oldLeaf, hba] using (hinv.tree_mem v b hb).1)
    simpa [posMap', mem', Function.update_of_ne hne] using hinv.tree_mem v b hb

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
  | zero => exact ⟨funext fun i => Fin.elim0 i, hinv, fun h => by omega⟩
  | succ q ih =>
    obtain ⟨hout, hinv1, hst1⟩ := oramStep_invariant_preserved hinv (ops 0) (fresh 0)
    obtain ⟨houts, hinvF, hstF⟩ := ih hinv1 (fun i => ops i.succ) (fun i => fresh i.succ)
    exact ⟨funext (Fin.cases hout fun j => congrFun houts j), hinvF, fun _ hcap =>
      match q with | 0 => hst1 hcap | _ + 1 => hstF (Nat.succ_pos _) hcap⟩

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
  have hsum : st.stash.length + ∑ v : PathNode L, (st.tree v).length = N := by
    simp_rw [length_eq_sum_countP]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    simp [hinv.count_eq_one]
  have htree : ∑ v : PathNode L, (st.tree v).length ≤ Z * (2 ^ (L + 1) - 1) := by
    simpa [card_pathNode, mul_comm] using
      Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hinv.bucket_le Z rfl v
  omega

/-- `initInfState pm₀ mem₀` satisfies the infinite-bucket invariant `ORAMInvariant none mem₀`. -/
theorem initInfState_invariant {L N : ℕ} {Val : Type*}
    (pm₀ : Fin N → Fin (2 ^ L)) (mem₀ : Fin N → Val) :
    ORAMInvariant (L := L) (N := N) none mem₀ (initInfState pm₀ mem₀) := by
  have hmem : ∀ v b, b ∈ (initInfState pm₀ mem₀).tree v →
      v = leafNode L (pm₀ b.addr) ∧ b.val = mem₀ b.addr := fun v b hb => by
    simp only [initInfState] at hb
    split_ifs at hb with hL
    · obtain ⟨a, _, hfb⟩ := List.mem_filterMap.mp hb
      split_ifs at hfb with hpm
      exact Option.some.inj hfb ▸ ⟨PathNode.ext (Fin.ext hL) (congrArg Fin.val hpm).symm, rfl⟩
    · cases hb
  refine ⟨(fun _ h => nomatch h), fun a => ?_, (fun _ h => nomatch h), fun v b hb =>
    let ⟨hv, hval⟩ := hmem v b hb; ⟨hv ▸ onPath_leafNode _, hval⟩⟩
  simp only [initInfState, List.countP_nil, zero_add]
  rw [Finset.sum_eq_single (leafNode L (pm₀ a))
    (fun v _ hne => List.countP_eq_zero.mpr fun b hb => by
      simpa using fun (hba : b.addr = a) => hne (hba ▸ (hmem v b hb).1))
    (fun h => absurd (Finset.mem_univ _) h)]
  have htree : (initInfState pm₀ mem₀).tree (leafNode L (pm₀ a)) =
      (List.finRange N).filterMap fun b =>
        if pm₀ b = pm₀ a then some (Block.mk b (mem₀ b)) else none := by
    simp [initInfState, leafNode]
  have hlen (l : List (Fin N)) : (l.filterMap fun b =>
      if pm₀ b = pm₀ a then some (Block.mk b (mem₀ b)) else none).countP
      (fun blk => blk.addr == a) = l.count a := by
    induction l with
    | nil => rfl
    | cons x _ ih => by_cases hpm : pm₀ x = pm₀ a <;> by_cases hxa : x = a <;> simp_all
  change ((initInfState pm₀ mem₀).tree (leafNode L (pm₀ a))).countP (fun b => b.addr == a) = 1
  rw [htree, hlen, List.count_eq_one_of_mem (List.nodup_finRange N) (List.mem_finRange a)]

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
    have hpm := congrArg PosMapTraceResult.finalPosMap ih'
    exact PosMapTraceResult.ext
      (funext (Fin.cases rfl fun j => congrFun (congrArg PosMapTraceResult.accesses ih') j)) hpm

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
    simp only [adaptivePosMapTrace, eq_of_subsingleton (uniformOfFintype (Fin 0 → Fin (2 ^ L)))
      (PMF.pure Fin.elim0), PMF.pure_bind, Bind.bind, Pure.pure]
  | succ q ih =>
    simp only [Bind.bind, Pure.pure, uniformOfFintype_fin_succ, PMF.bind_bind, PMF.bind_map,
      Function.comp_def, Fin.cons_zero, Fin.cons_succ, adaptivePosMapTrace]
    have hih : ∀ p₀, (uniformOfFintype (Fin N → Fin (2 ^ L))).bind (fun pm₁ =>
        (uniformOfFintype (Fin q → Fin (2 ^ L))).bind fun vr =>
          PMF.pure (PosMapTraceResult.mk
            (Fin.cons p₀ (adaptivePosMapTrace (sched.tail p₀) pm₁ vr).accesses)
            (adaptivePosMapTrace (sched.tail p₀) pm₁ vr).finalPosMap)) =
        (uniformOfFintype (Fin q → Fin (2 ^ L))).bind fun ps =>
          (uniformOfFintype (Fin N → Fin (2 ^ L))).bind fun pm =>
            PMF.pure (PosMapTraceResult.mk (Fin.cons p₀ ps) pm) := fun p₀ => by
      simpa [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] using
        congrArg (PMF.map fun r : PosMapTraceResult L N q =>
          PosMapTraceResult.mk (Fin.cons p₀ r.accesses) r.finalPosMap) (ih (sched.tail p₀))
    simp_rw [← hih]
    relabel_uniform (stepPosMapEquiv L N (sched 0 Fin.elim0))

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
  simpa [h1, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, PMF.bind_const] using
    congrArg (PMF.map PosMapTraceResult.accesses)
      (posMapTrace_pmf_eq (L := L) (fun i => (ops i).addr))

end Cslib.Crypto.Protocols.ORAM.PathORAM
