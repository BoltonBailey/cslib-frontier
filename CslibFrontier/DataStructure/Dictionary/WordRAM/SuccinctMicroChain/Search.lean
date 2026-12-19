/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctMicroChain.Access
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctMicroChain.Chain
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg

/-!
# Phase 1 Micro-Chain Search (`searchMicroChainProg`) in `Memory.Prog`

This module implements and verifies Phase 1 micro-bucket chain traversal over `LocalMeta` in
`Memory.Prog`:
* `microStepProg`: single traversal step reading `lmNext`, resolving the physical slot via
  `resolveIndexedSlotProg`, and comparing `quotAt` against `q_target`;
* `microLoopProg`: `boundedWhile` loop over a micro-bucket chain with ghost cutoff
  `effBucketCap n_max`;
* `searchMicroChainProg`: reads `lmHead b m` and runs `microLoopProg`, running in `O(1 + |L|)`
  memory accesses (`≤ 2 + 8 * L.length`) and certified via `Realizes .exact`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.microStepGenProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.microStepProg`: single step of Phase 1
  micro-chain search.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.MicroStepPre`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.MicroStepGenPre`: named `Prop`-valued step
  precondition structure and parameter-free wrapper.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.microLoopGenGuard`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.microLoopGuard`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.microLoopGenProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.microLoopProg`: native loop guard and bounded
  while loop for Phase 1 traversal.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.searchMicroChainGenProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.searchMicroChainProg`: entry point for Phase 1
  micro-chain search.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.SearchMicroChainPre`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.SearchMicroChainGenPre`: named `Prop`-valued
  precondition structure and parameter-free wrapper for `searchMicroChainProg`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.realizes_microStepGen`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.realizes_microLoopGen`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.realizes_searchMicroChainGen`: `Realizes .exact`
  certificates for the step, loop, and full search programs.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.boundedWhile_microStep_spec`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.searchMicroChainProg_spec`: functional
  correctness, `whileSafe` loop safety, state invariance, and `≤ 2 + 8 * L.length` memory cost.

## Implementation notes

* `MicroStepPre` and `SearchMicroChainPre` are `Prop`-valued structures with named fields, replacing
  positional conjunction chains in `realizes_microStepGen`, `realizes_searchMicroChainGen`, and
  downstream search/query/delete certificates.
* The loop terminates cleanly on either a quotient match (writing cursor `0` and `found = 1`) or
  the chain tail (`next_ptr = 0`), so the ghost fuel `effBucketCap n_max` is never exhausted along
  any valid `IsDLChain` (`L.length ≤ effBucketCap n_max`).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.Succinct

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-! ## Section 1: Accumulator / context projections and `microStepProg` -/

/-- 1-based cursor pointer `ptr` in a Phase 1 micro-chain accumulator
`(((ptr, found), j_found), phys_found)`. -/
abbrev microAccPtr (acc : ((ℕ × ℕ) × ℕ) × ℕ) : ℕ := acc.1.1.1

@[simp]
theorem microAccPtr_mk (ptr found j_found phys_found : ℕ) :
    microAccPtr (((ptr, found), j_found), phys_found) = ptr :=
  rfl

/-- Status pair `(ptr, found)` in a Phase 1 micro-chain accumulator / result
`(((ptr, found), j_found), phys_found)`. -/
abbrev microAccStatus (acc : ((ℕ × ℕ) × ℕ) × ℕ) : ℕ × ℕ := acc.1.1

/-- Matched slot index `j_found` in a Phase 1 micro-chain accumulator / result
`(((ptr, found), j_found), phys_found)`. -/
abbrev microAccIdx (acc : ((ℕ × ℕ) × ℕ) × ℕ) : ℕ := acc.1.2

/-- Dictionary parameters `dp` in a parameter-free Phase 1 loop input
`(((dp, ((base, b), q_target)), z0), extra)`. -/
abbrev microLoopCtxParams {β : Type}
    (x : ((DictParams × ((ℕ × ℕ) × ℕ)) × ℕ) × β) : DictParams := x.1.1.1

/-- Bucket location `(base, b)` in a parameter-free Phase 1 step input
`(((dp, ((base, b), q_target)), z0), extra)`. -/
abbrev microStepGenLoc {β : Type}
    (x : ((DictParams × ((ℕ × ℕ) × ℕ)) × ℕ) × β) : ℕ × ℕ := x.1.1.2.1

/-- Base address `base` in a parameter-free Phase 1 step input
`(((dp, ((base, b), q_target)), z0), extra)`. -/
abbrev microStepGenBase {β : Type}
    (x : ((DictParams × ((ℕ × ℕ) × ℕ)) × ℕ) × β) : ℕ := x.1.1.2.1.1

/-- Target quotient `q_target` in a parameter-free Phase 1 step input
`(((dp, ((base, b), q_target)), z0), extra)`. -/
abbrev microStepGenQuot {β : Type}
    (x : ((DictParams × ((ℕ × ℕ) × ℕ)) × ℕ) × β) : ℕ := x.1.1.2.2

/-- Query tuple `((base, b), q_target)` in a specialized Phase 1 step/loop input
`((((base, b), q_target), z0), extra)`. -/
abbrev microStepQuery {β : Type}
    (x : (((ℕ × ℕ) × ℕ) × ℕ) × β) : (ℕ × ℕ) × ℕ := x.1.1

/-- Sentinel word `z0` in a specialized Phase 1 step/loop input
`((((base, b), q_target), z0), extra)`. -/
abbrev microStepTag {β : Type}
    (x : (((ℕ × ℕ) × ℕ) × ℕ) × β) : ℕ := x.1.2

/-- Base address `base` in a specialized Phase 1 step input
`((((base, b), q_target), z0), extra)`. -/
abbrev microStepBase {β : Type}
    (x : (((ℕ × ℕ) × ℕ) × ℕ) × β) : ℕ := x.1.1.1.1

/-- Bucket index `b` in a specialized Phase 1 step input
`((((base, b), q_target), z0), extra)`. -/
abbrev microStepBucket {β : Type}
    (x : (((ℕ × ℕ) × ℕ) × ℕ) × β) : ℕ := x.1.1.1.2

/-- Target quotient `q_target` in a specialized Phase 1 step input
`((((base, b), q_target), z0), extra)`. -/
abbrev microStepQuot {β : Type}
    (x : (((ℕ × ℕ) × ℕ) × ℕ) × β) : ℕ := x.1.1.2

/-- 1-based cursor pointer `ptr` inside the accumulator of a Phase 1 step input
`(env, (((ptr, found), j_found), phys_found))`. -/
abbrev microStepPtr {α : Type} (x : α × (((ℕ × ℕ) × ℕ) × ℕ)) : ℕ := x.2.1.1.1

/-- Previously recorded match index `j_found` inside the accumulator of a Phase 1 step input
`(env, (((ptr, found), j_found), phys_found))`. -/
abbrev microStepMatchIdx {α : Type} (x : α × (((ℕ × ℕ) × ℕ) × ℕ)) : ℕ := x.2.1.2

/-- Previously recorded physical slot `phys_found` inside the accumulator of a Phase 1 step input
`(env, (((ptr, found), j_found), phys_found))`. -/
abbrev microStepPhys {α : Type} (x : α × (((ℕ × ℕ) × ℕ) × ℕ)) : ℕ := x.2.2

/-- Parameter-free single step of Phase 1 micro-chain traversal:
given `dp = microLoopCtxParams x`, `(base, b) = microStepGenLoc x`,
`q_target = microStepGenQuot x`, and accumulator pointer `ptr = microStepPtr x` with `0 < ptr`,
inspects `j = ptr - 1`, resolves its physical slot `phys`, reads `quotAt phys`, and either stops
with `(((0, 1), j), phys)` on match or advances to `next_ptr`. -/
@[expose]
def microStepGenProg
    (x : ((DictParams × ((ℕ × ℕ) × ℕ)) × ℕ) × (((ℕ × ℕ) × ℕ) × ℕ)) :
    Memory.Prog (((ℕ × ℕ) × ℕ) × ℕ) :=
  let dp := microLoopCtxParams x
  do
    let j ← pure (microStepPtr x - 1)
    let next_ptr ← readLMNextGenProg (dp, (microStepGenLoc x, j))
    let phys ← resolveIndexedSlotGenProg (dp, (microStepGenLoc x, j))
    let q_val ← readQuotGenProg (dp, (microStepGenBase x, phys))
    let z0 ← pure 0
    let one ← pure 1
    if q_val = microStepGenQuot x then
      return (((z0, one), j), phys)
    else
      return (((next_ptr, z0), microStepMatchIdx x), microStepPhys x)

/-- Single step of Phase 1 micro-chain traversal:
given `x.1 = (((base, b), q_target), z0)` and `x.2 = (((ptr, found), j_found), phys_found)`
with `0 < ptr`, inspects `j = ptr - 1`, resolves its physical slot `phys`, reads `quotAt phys`,
and either stops with `(((0, 1), j), phys)` on match or advances to `next_ptr`. -/
@[expose]
def microStepProg (U V w n_max h_space : ℕ)
    (x : (((ℕ × ℕ) × ℕ) × ℕ) × (((ℕ × ℕ) × ℕ) × ℕ)) :
    Memory.Prog (((ℕ × ℕ) × ℕ) × ℕ) :=
  microStepGenProg (((mkDictParams U V w n_max h_space, microStepQuery x), microStepTag x), x.2)

@[simp]
theorem microStepGenProg_mk (U V w n_max h_space : ℕ)
    (d1 : (ℕ × ℕ) × ℕ) (z0 : ℕ) (a : ((ℕ × ℕ) × ℕ) × ℕ) :
    microStepGenProg (((mkDictParams U V w n_max h_space, d1), z0), a) =
      microStepProg U V w n_max h_space ((d1, z0), a) :=
  rfl

theorem clientState_microStepProg (U V w n_max h_space : ℕ)
    (x : (((ℕ × ℕ) × ℕ) × ℕ) × (((ℕ × ℕ) × ℕ) × ℕ)) (s : Memory.State) :
    (Memory.spec 0).clientState s (microStepProg U V w n_max h_space x) = s := by
  simp only [microStepProg, microStepGenProg, microLoopCtxParams, microStepGenLoc,
    microStepGenBase, microStepGenQuot, microStepPtr,
    microStepMatchIdx, microStepPhys, readLMNextGenProg_mk, resolveIndexedSlotGenProg_mk,
    readQuotGenProg_mk, pure_bind]
  rw [StateTransitionSpec.clientState_bind, clientState_readLMNextProg,
    StateTransitionSpec.clientState_bind, clientState_resolveIndexedSlotProg,
    StateTransitionSpec.clientState_bind, clientState_readQuotProg]
  split_ifs <;> rfl

theorem memoryCost_microStepGenProg_pos
    (x : ((DictParams × ((ℕ × ℕ) × ℕ)) × ℕ) × (((ℕ × ℕ) × ℕ) × ℕ)) (s : Memory.State) :
    1 ≤ memoryCost (microStepGenProg x) s := by
  have hnext : 1 ≤ memoryCost
      (readLMNextGenProg (microLoopCtxParams x, (microStepGenLoc x, microStepPtr x - 1))) s := by
    unfold readLMNextGenProg readLMMod4GenProg
    simp only [pure_bind]
    split_ifs <;> simp [readLMGenProg, readPackedGenProg]
  prog_cost [microStepGenProg]

theorem memoryCost_microStepProg_le (U V w n_max h_space : ℕ)
    (x : (((ℕ × ℕ) × ℕ) × ℕ) × (((ℕ × ℕ) × ℕ) × ℕ)) (s : Memory.State) :
    memoryCost (microStepProg U V w n_max h_space x) s ≤ 8 := by
  rcases x with ⟨⟨⟨⟨base, b⟩, q_target⟩, z0⟩, ⟨⟨⟨ptr, found⟩, j_found⟩, phys_found⟩⟩
  have hres := memoryCost_resolveIndexedSlotProg_le (U := U) (V := V) (w := w)
    (n_max := n_max) (h_space := h_space) ((base, b), ptr - 1)
    ((Memory.spec 0).clientState s (readLMNextProg U V w n_max h_space ((base, b), ptr - 1)))
  prog_cost [microStepProg, microStepGenProg, microLoopCtxParams, microStepGenLoc,
    microStepGenBase, microStepGenQuot, microStepQuery, microStepPtr,
    microStepMatchIdx, microStepPhys, readLMNextGenProg_mk, resolveIndexedSlotGenProg_mk,
    readQuotGenProg_mk, memoryCost_readLMNextProg, memoryCost_readQuotProg]

theorem clientResult_microStepProg {U V w n_max h_space : ℕ}
    {x : (((ℕ × ℕ) × ℕ) × ℕ) × (((ℕ × ℕ) × ℕ) × ℕ)} (s : Memory.State)
    (hinv : SlotStoreInv n_max (gmAt (microStepBase x) U V w n_max h_space s.mem))
    (hb : microStepBucket x < numBuckets n_max)
    (hj_bc : microStepPtr x - 1 <
      bCount n_max (gmAt (microStepBase x) U V w n_max h_space s.mem) (microStepBucket x))
    (hj_cap : microStepPtr x - 1 < effBucketCap n_max) :
    (Memory.spec 0).clientResult s (microStepProg U V w n_max h_space x) =
      let j := microStepPtr x - 1
      let next_ptr := lmNext n_max
        (lmAt (microStepBase x) U V w n_max h_space s.mem) (microStepBucket x) j
      let phys := slotOf n_max
        (gmAt (microStepBase x) U V w n_max h_space s.mem) (microStepBucket x) j
      let q_val := quotAt (microStepBase x) U w n_max h_space s.mem phys
      if q_val = microStepQuot x then (((0, 1), j), phys)
      else (((next_ptr, 0), microStepMatchIdx x), microStepPhys x) := by
  rcases x with ⟨⟨⟨⟨base, b⟩, q_target⟩, z0⟩, ⟨⟨⟨ptr, found⟩, j_found⟩, phys_found⟩⟩
  dsimp only [microStepBase, microStepBucket, microStepQuot, microStepPtr,
    microStepMatchIdx, microStepPhys] at *
  have hphys : slotOf n_max (gmAt base U V w n_max h_space s.mem) b (ptr - 1) < n_max :=
    (slotOf_lt_and_injective hinv).1 b hb (ptr - 1) hj_bc
  simp only [microStepProg, microStepGenProg, microLoopCtxParams, microStepGenLoc,
    microStepGenBase, microStepGenQuot, microStepPtr,
    microStepMatchIdx, microStepPhys, readLMNextGenProg_mk, resolveIndexedSlotGenProg_mk,
    readQuotGenProg_mk, pure_bind]
  rw [StateTransitionSpec.clientResult_bind, clientState_readLMNextProg,
    clientResult_readLMNextProg _ hb hj_cap,
    StateTransitionSpec.clientResult_bind, clientState_resolveIndexedSlotProg,
    clientResult_resolveIndexedSlotProg ((base, b), ptr - 1) s hinv hb hj_bc hj_cap,
    StateTransitionSpec.clientResult_bind, clientState_readQuotProg,
    clientResult_readQuotProg s hphys]
  split_ifs <;> rfl

/-- Step precondition for `microStepProg` in `Realizes`. -/
structure MicroStepPre (U V w₀ n_max h_space w : ℕ)
    (x : (((ℕ × ℕ) × ℕ) × ℕ) × (((ℕ × ℕ) × ℕ) × ℕ)) (s : Memory.State) : Prop where
  /-- The dictionary parameter block and base address satisfy the Word-RAM envelope. -/
  env : DictEnvGen w (mkDictParams U V w₀ n_max h_space) (microStepBase x)
  /-- The bucket index is in range. -/
  bucket_lt : microStepBucket x < numBuckets n_max
  /-- The 1-based cursor pointer is positive (the loop has not reached the chain end). -/
  ptr_pos : 0 < microStepPtr x
  /-- The 0-based cursor slot index is within the indexed bucket prefix. -/
  slot_lt_cap : microStepPtr x - 1 < effBucketCap n_max
  /-- The 0-based cursor slot index is within the active bucket count. -/
  slot_lt_bCount :
    microStepPtr x - 1 <
      bCount n_max (gmAt (microStepBase x) U V w₀ n_max h_space s.mem) (microStepBucket x)
  /-- The `GlobalMeta` slot store satisfies `SlotStoreInv`. -/
  slotStoreInv : SlotStoreInv n_max (gmAt (microStepBase x) U V w₀ n_max h_space s.mem)

/-- Parameter-free step precondition for `microStepGenProg`. -/
@[expose]
def MicroStepGenPre (w : ℕ) :
    ((DictParams × ((ℕ × ℕ) × ℕ)) × ℕ) × (((ℕ × ℕ) × ℕ) × ℕ) → Memory.State → Prop
  | (((dp, d1), z0), a), s =>
    DictEnvGen w dp (dictArgBase d1) ∧
    MicroStepPre (dpU dp) (dpV dp) (dpW dp) (dpNMax dp) (dpHSpace dp) w ((d1, z0), a) s

@[simp]
theorem microStepGenPre_mk (U V w₀ n_max h_space w : ℕ)
    (d1 : (ℕ × ℕ) × ℕ) (z0 : ℕ) (a : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    MicroStepGenPre w (((mkDictParams U V w₀ n_max h_space, d1), z0), a) s ↔
      MicroStepPre U V w₀ n_max h_space w ((d1, z0), a) s :=
  ⟨fun h => h.2, fun h => ⟨h.env, h⟩⟩

theorem realizes_microStepGen :
    Realizes .exact microStepGenProg
      (WordEncoding.encode (α := ((DictParams × ((ℕ × ℕ) × ℕ)) × ℕ) × (((ℕ × ℕ) × ℕ) × ℕ)))
      (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      MicroStepGenPre
      (fun _ _ => 0) := by
  unfold microStepGenProg
  realizeDictWith [microStepGenPre_mk, readLMNextGenProg_mk,
    lmReadBase, lmReadBucket, lmReadIdx, microLoopCtxParams, microStepGenLoc,
    microStepGenBase, microStepGenQuot, microStepBase, microStepBucket,
    microStepPtr, microStepMatchIdx, microStepPhys] using
    [realizes_readLMNextGen, realizes_resolveIndexedSlotGen, realizes_readQuotGen]
    cases ⟨⟨⟨dp, d1⟩, z0⟩, a⟩ from h.1
  all_goals
    obtain ⟨hdenv, hb, hptr, hcap, hbc, hinv⟩ := h
    dsimp only [microStepBase, microStepBucket, microStepPtr] at hdenv hb hptr hcap hbc hinv
    try rw [clientState_readLMNextProg]
  all_goals first
    | exact hdenv
    | exact hb
    | exact hcap
    | exact hbc
    | exact hinv
    | omega
    | (rw [clientResult_resolveIndexedSlotProg (d1.1, microAccPtr a - 1) s hinv hb hbc hcap]
       exact (slotOf_lt_and_injective hinv).1 _ hb _ hbc)
    | exact fits_const_of_dictEnv hdenv (by decide)

/-! ## Section 2: `microLoopProg` and chain traversal induction -/

/-- Native loop guard for `microLoopGenProg`: tests `d.2 < microAccPtr a` (`z0 < ptr`). -/
@[expose]
def microLoopGenGuard (d : (DictParams × ((ℕ × ℕ) × ℕ)) × ℕ) (a : ((ℕ × ℕ) × ℕ) × ℕ) : Prop :=
  test (Cond.lt (39 : Fin 44) (40 : Fin 44))
    ((appendWords (WordEncoding.encode (α := (DictParams × ((ℕ × ℕ) × ℕ)) × ℕ))
      (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))) (d, a))

instance (d : (DictParams × ((ℕ × ℕ) × ℕ)) × ℕ) (a : ((ℕ × ℕ) × ℕ) × ℕ) :
    Decidable (microLoopGenGuard d a) := by
  unfold microLoopGenGuard
  infer_instance

@[simp]
theorem microLoopGenGuard_iff (d : (DictParams × ((ℕ × ℕ) × ℕ)) × ℕ) (a : ((ℕ × ℕ) × ℕ) × ℕ) :
    microLoopGenGuard d a ↔ d.2 < microAccPtr a :=
  Iff.rfl

/-- Native loop guard for `microLoopProg`: tests `d.2 < microAccPtr a` (`z0 < ptr`). -/
@[expose]
def microLoopGuard (d : ((ℕ × ℕ) × ℕ) × ℕ) (a : ((ℕ × ℕ) × ℕ) × ℕ) : Prop :=
  test (Cond.lt (3 : Fin 8) (4 : Fin 8))
    ((appendWords (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))) (d, a))

instance (d : ((ℕ × ℕ) × ℕ) × ℕ) (a : ((ℕ × ℕ) × ℕ) × ℕ) : Decidable (microLoopGuard d a) := by
  unfold microLoopGuard
  infer_instance

@[simp]
theorem microLoopGuard_iff (d : ((ℕ × ℕ) × ℕ) × ℕ) (a : ((ℕ × ℕ) × ℕ) × ℕ) :
    microLoopGuard d a ↔ d.2 < microAccPtr a :=
  Iff.rfl

/-- Parameter-free Phase 1 bounded while loop over a micro-bucket chain with ghost cutoff
`effBucketCap (dpNMax (microLoopCtxParams x))`. -/
@[expose]
def microLoopGenProg
    (x : ((DictParams × ((ℕ × ℕ) × ℕ)) × ℕ) × (((ℕ × ℕ) × ℕ) × ℕ)) :
    Memory.Prog (((ℕ × ℕ) × ℕ) × ℕ) :=
  boundedWhile microLoopGenGuard microStepGenProg x.1
    (effBucketCap (dpNMax (microLoopCtxParams x))) x.2

/-- Phase 1 bounded while loop over a micro-bucket chain with ghost cutoff `effBucketCap n_max`. -/
@[expose]
def microLoopProg (U V w n_max h_space : ℕ)
    (x : (((ℕ × ℕ) × ℕ) × ℕ) × (((ℕ × ℕ) × ℕ) × ℕ)) :
    Memory.Prog (((ℕ × ℕ) × ℕ) × ℕ) :=
  microLoopGenProg (((mkDictParams U V w n_max h_space, microStepQuery x), microStepTag x), x.2)

theorem boundedWhile_microStepGenProg_mk (U V w n_max h_space : ℕ)
    (d1 : (ℕ × ℕ) × ℕ) (z0 : ℕ) (k : ℕ) (a : ((ℕ × ℕ) × ℕ) × ℕ) :
    boundedWhile microLoopGenGuard microStepGenProg
      ((mkDictParams U V w n_max h_space, d1), z0) k a =
    boundedWhile microLoopGuard (microStepProg U V w n_max h_space)
      (d1, z0) k a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    simp only [boundedWhile, microLoopGenGuard_iff, microLoopGuard_iff, microStepGenProg_mk]
    split_ifs
    · exact congrArg (Bind.bind _) (funext ih)
    · rfl

@[simp]
theorem microLoopGenProg_mk (U V w n_max h_space : ℕ)
    (d1 : (ℕ × ℕ) × ℕ) (z0 : ℕ) (a : ((ℕ × ℕ) × ℕ) × ℕ) :
    microLoopGenProg (((mkDictParams U V w n_max h_space, d1), z0), a) =
      microLoopProg U V w n_max h_space ((d1, z0), a) :=
  rfl

@[simp]
theorem whileSafe_microStepGenProg_mk (U V w₀ n_max h_space w : ℕ)
    (d1 : (ℕ × ℕ) × ℕ) (z0 : ℕ) (k : ℕ) (a : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    whileSafe microLoopGenGuard microStepGenProg MicroStepGenPre w
      ((mkDictParams U V w₀ n_max h_space, d1), z0) k a s ↔
    whileSafe microLoopGuard (microStepProg U V w₀ n_max h_space)
      (MicroStepPre U V w₀ n_max h_space) w (d1, z0) k a s := by
  induction k generalizing a s with
  | zero => simp [whileSafe]
  | succ k ih =>
    simp only [whileSafe, microLoopGenGuard_iff, microLoopGuard_iff,
      microStepGenPre_mk, microStepGenProg_mk]
    split_ifs
    · exact and_congr_right fun _ => ih _ _
    · exact Iff.rfl

theorem realizes_microLoopGen :
    Realizes .exact microLoopGenProg
      (WordEncoding.encode (α := ((DictParams × ((ℕ × ℕ) × ℕ)) × ℕ) × (((ℕ × ℕ) × ℕ) × ℕ)))
      (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      (fun w x s => whileSafe microLoopGenGuard microStepGenProg
        MicroStepGenPre w x.1 (effBucketCap (dpNMax (microLoopCtxParams x))) x.2 s)
      (fun _ _ => 0) :=
  Realizes.while₀
    (WordEncoding.encode (α := (DictParams × ((ℕ × ℕ) × ℕ)) × ℕ))
    (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
    (Cond.lt (39 : Fin 44) (40 : Fin 44))
    (fun d => effBucketCap (dpNMax (microLoopCtxParams d)))
    realizes_microStepGen
    memoryCost_microStepGenProg_pos

/-- Structural induction lemma for `boundedWhile microLoopGuard (microStepProg ...)` along a
valid doubly-linked chain suffix `L`. -/
theorem boundedWhile_microStep_spec {U V w₀ n_max h_space w base b q_target prev_ptr : ℕ}
    {L : List ℕ} {n ptr found j_found phys_found : ℕ} {s : Memory.State}
    (henv : DictEnvGen w (mkDictParams U V w₀ n_max h_space) base)
    (hb : b < numBuckets n_max)
    (hinv : SlotStoreInv n_max (gmAt base U V w₀ n_max h_space s.mem))
    (hchain : IsDLChainAux n_max prev_ptr
      (lmPrev n_max (lmAt base U V w₀ n_max h_space s.mem) b)
      (lmNext n_max (lmAt base U V w₀ n_max h_space s.mem) b) L)
    (hc_lt : ∀ j ∈ L, j < bCount n_max (gmAt base U V w₀ n_max h_space s.mem) b)
    (hn : L.length ≤ n)
    (hptr : ptr = (L.head?.map (· + 1)).getD 0) :
    let d := (((base, b), q_target), 0)
    let a := (((ptr, found), j_found), phys_found)
    let prog := boundedWhile microLoopGuard (microStepProg U V w₀ n_max h_space) d n a
    (Memory.spec 0).clientState s prog = s ∧
    memoryCost prog s ≤ 8 * L.length ∧
    whileSafe microLoopGuard (microStepProg U V w₀ n_max h_space)
      (MicroStepPre U V w₀ n_max h_space) w d n a s ∧
    (let res := (Memory.spec 0).clientResult s prog
     if ∃ j ∈ L, quotAt base U w₀ n_max h_space s.mem
         (slotOf n_max (gmAt base U V w₀ n_max h_space s.mem) b j) = q_target then
       microAccStatus res = (0, 1) ∧ microAccIdx res ∈ L ∧
       quotAt base U w₀ n_max h_space s.mem
         (slotOf n_max (gmAt base U V w₀ n_max h_space s.mem) b (microAccIdx res)) = q_target ∧
       res.2 = slotOf n_max (gmAt base U V w₀ n_max h_space s.mem) b (microAccIdx res)
     else
       microAccStatus res = (0, if L = [] then found else 0)) := by
  induction L generalizing n prev_ptr ptr found j_found phys_found with
  | nil =>
    intro d a prog
    simp only [List.head?_nil, Option.map_none, Option.getD_none] at hptr
    subst hptr
    have hprog : prog = pure a := by
      rcases n with _ | n' <;> simp [prog, boundedWhile, d, a]
    have hws : whileSafe microLoopGuard (microStepProg U V w₀ n_max h_space)
        (MicroStepPre U V w₀ n_max h_space) w d n a s := by
      rcases n with _ | n' <;> simp [whileSafe, d, a]
    rw [hprog]
    refine ⟨rfl, by simp, hws, ?_⟩
    simp only [List.not_mem_nil, false_and, exists_false, ↓reduceIte]
    rfl
  | cons j rest ih =>
    intro d a prog
    rcases n with _ | n'
    · simp at hn
    · simp only [List.head?_cons, Option.map_some, Option.getD_some] at hptr
      subst hptr
      have hg : microLoopGuard d a := by simp [d, a]
      rcases hchain with ⟨hj_cap, _, _, hnj, hrest⟩
      have hj_c := hc_lt j List.mem_cons_self
      have hpre : MicroStepPre U V w₀ n_max h_space w (d, a) s :=
        ⟨henv, hb, by simp [microStepPtr, a], by simpa [microStepPtr, a] using hj_cap,
          by simpa [microStepPtr, a] using hj_c, hinv⟩
      -- Unfold one step of `boundedWhile` and evaluate `microStepProg`.
      have hstep_res := clientResult_microStepProg s (x := (d, a)) hinv hb
        (by simpa [microStepPtr, a] using hj_c) (by simpa [microStepPtr, a] using hj_cap)
      simp only [d, a, microStepBase, microStepBucket, microStepQuot, microStepPtr,
        microStepMatchIdx, microStepPhys, Nat.add_sub_cancel] at hstep_res
      have hstep_state := clientState_microStepProg U V w₀ n_max h_space (d, a) s
      have hstep_cost := memoryCost_microStepProg_le U V w₀ n_max h_space (d, a) s
      unfold prog boundedWhile
      rw [ite_eq_left hg, StateTransitionSpec.clientState_bind,
        StateTransitionSpec.clientResult_bind, memoryCost_bind_of_clientState_eq hstep_state,
        hstep_state]
      simp only [whileSafe, hg, ↓reduceIte, hstep_state]
      by_cases hmatch : quotAt base U w₀ n_max h_space s.mem
          (slotOf n_max (gmAt base U V w₀ n_max h_space s.mem) b j) = q_target
      · -- Match at `j`: the step sets cursor `0`, so the remaining loop exits immediately.
        let a' := (((0, 1), j), slotOf n_max (gmAt base U V w₀ n_max h_space s.mem) b j)
        have hbw_nil : boundedWhile microLoopGuard (microStepProg U V w₀ n_max h_space) d n' a' =
            pure a' := by
          rcases n' with _ | m' <;> simp [boundedWhile, d, a']
        rw [hstep_res, ite_eq_left hmatch, hbw_nil]
        refine ⟨rfl, ?_, ⟨hpre, by rcases n' with _ | m' <;> simp [whileSafe, d]⟩, ?_⟩
        · simp only [memoryCost_pure, List.length_cons]
          omega
        · rw [ite_eq_left ⟨j, List.mem_cons_self, hmatch⟩]
          exact ⟨rfl, List.mem_cons_self, hmatch, rfl⟩
      · -- Mismatch at `j`: advance to `next_ptr` and invoke the induction hypothesis on `rest`.
        obtain ⟨hih_st, hih_cost, hih_safe, hih_res⟩ :=
          ih hrest (fun x hx => hc_lt x (List.mem_cons_of_mem j hx))
            (Nat.le_of_succ_le_succ hn) hnj (found := 0) (j_found := j_found)
            (phys_found := phys_found)
        rw [hstep_res, ite_eq_right hmatch]
        refine ⟨hih_st, ?_, ⟨hpre, hih_safe⟩, ?_⟩
        · dsimp only [d] at hstep_cost ⊢
          simp only [List.length_cons]
          omega
        · dsimp only [d] at hih_res ⊢
          by_cases hex_rest : ∃ x ∈ rest, quotAt base U w₀ n_max h_space s.mem
              (slotOf n_max (gmAt base U V w₀ n_max h_space s.mem) b x) = q_target
          · obtain ⟨x, hx, hqx⟩ := hex_rest
            rw [ite_eq_left ⟨x, hx, hqx⟩] at hih_res
            obtain ⟨hst_res, hmem_res, hq_res, hp_res⟩ := hih_res
            rw [ite_eq_left ⟨x, List.mem_cons_of_mem j hx, hqx⟩]
            exact ⟨hst_res, List.mem_cons_of_mem j hmem_res, hq_res, hp_res⟩
          · rw [ite_eq_right hex_rest] at hih_res
            rw [ite_eq_right (by simp [hmatch, hex_rest]), ite_eq_right (List.cons_ne_nil j rest)]
            split_ifs at hih_res <;> exact hih_res

/-! ## Section 3: `searchMicroChainProg` specification and `Realizes` certificate -/

/-- Parameter-free Phase 1 micro-chain search `searchMicroChainGenProg`:
reads `h0 = lmHead b m` (`d = (dp, (((base, b), q_target), m))`) and runs `microLoopGenProg`
from `h0`. -/
@[expose]
def searchMicroChainGenProg
    (d : DictParams × (((ℕ × ℕ) × ℕ) × ℕ)) : Memory.Prog (((ℕ × ℕ) × ℕ) × ℕ) := do
  let h0 ← readLMHeadGenProg (d.1, (lmWriteLoc d, lmWriteVal d))
  let z0 ← pure 0
  microLoopGenProg (((d.1, lmWriteHeadArg d), z0), (((h0, z0), z0), z0))

/-- Phase 1 micro-chain search `searchMicroChainProg`:
reads `h0 = lmHead b m` (`d = (((base, b), q_target), m)`) and runs `microLoopProg` from `h0`. -/
@[expose]
def searchMicroChainProg (U V w n_max h_space : ℕ)
    (d : ((ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog (((ℕ × ℕ) × ℕ) × ℕ) :=
  searchMicroChainGenProg (mkDictParams U V w n_max h_space, d)

@[simp]
theorem searchMicroChainGenProg_mk (U V w n_max h_space : ℕ)
    (d : ((ℕ × ℕ) × ℕ) × ℕ) :
    searchMicroChainGenProg (mkDictParams U V w n_max h_space, d) =
      searchMicroChainProg U V w n_max h_space d :=
  rfl

/-- Precondition for `searchMicroChainProg`: `d = (((base, b), q_target), m)` with a valid
doubly-linked micro-bucket chain `L` at `(b, m)` whose slots are all `< bCount b`. -/
structure SearchMicroChainPre (U V w₀ n_max h_space w : ℕ)
    (d : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) : Prop where
  /-- The dictionary parameter block and base address satisfy the Word-RAM envelope. -/
  env : DictEnvGen w (mkDictParams U V w₀ n_max h_space) (lmEntryBase d)
  /-- The bucket index is in range. -/
  bucket_lt : lmEntryBucket d < numBuckets n_max
  /-- The micro-bucket index is in range. -/
  micro_lt : d.2 < numMicroPerBucket n_max
  /-- The `GlobalMeta` slot store satisfies `SlotStoreInv`. -/
  slotStoreInv : SlotStoreInv n_max (gmAt (lmEntryBase d) U V w₀ n_max h_space s.mem)
  /-- There exists a valid doubly-linked chain `L` at `(b, m)` with all slots `< bCount b`. -/
  chain_exists :
    ∃ L : List ℕ,
      IsDLChain n_max
        (lmHead n_max (lmAt (lmEntryBase d) U V w₀ n_max h_space s.mem) (lmEntryBucket d) d.2)
        (lmPrev n_max (lmAt (lmEntryBase d) U V w₀ n_max h_space s.mem) (lmEntryBucket d))
        (lmNext n_max (lmAt (lmEntryBase d) U V w₀ n_max h_space s.mem) (lmEntryBucket d)) L ∧
      ∀ j ∈ L, j < bCount n_max (gmAt (lmEntryBase d) U V w₀ n_max h_space s.mem) (lmEntryBucket d)

/-- Parameter-free precondition for `searchMicroChainGenProg`. -/
@[expose]
def SearchMicroChainGenPre (w : ℕ)
    (d : DictParams × (((ℕ × ℕ) × ℕ) × ℕ)) (s : Memory.State) : Prop :=
  DictEnvGen w d.1 (lmWriteBase d) ∧
  SearchMicroChainPre (dpU d.1) (dpV d.1) (dpW d.1) (dpNMax d.1) (dpHSpace d.1) w d.2 s

@[simp]
theorem searchMicroChainGenPre_mk (U V w₀ n_max h_space w : ℕ)
    (d : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    SearchMicroChainGenPre w (mkDictParams U V w₀ n_max h_space, d) s ↔
      SearchMicroChainPre U V w₀ n_max h_space w d s :=
  ⟨fun h => h.2, fun h => ⟨h.env, h⟩⟩

theorem searchMicroChainProg_spec {U V w₀ n_max h_space w : ℕ}
    {d : ((ℕ × ℕ) × ℕ) × ℕ} {s : Memory.State} {L : List ℕ}
    (henv : DictEnvGen w (mkDictParams U V w₀ n_max h_space) (lmEntryBase d))
    (hb : lmEntryBucket d < numBuckets n_max)
    (hm : d.2 < numMicroPerBucket n_max)
    (hinv : SlotStoreInv n_max (gmAt (lmEntryBase d) U V w₀ n_max h_space s.mem))
    (hchain : IsDLChain n_max
      (lmHead n_max (lmAt (lmEntryBase d) U V w₀ n_max h_space s.mem) (lmEntryBucket d) d.2)
      (lmPrev n_max (lmAt (lmEntryBase d) U V w₀ n_max h_space s.mem) (lmEntryBucket d))
      (lmNext n_max (lmAt (lmEntryBase d) U V w₀ n_max h_space s.mem) (lmEntryBucket d)) L)
    (hc_lt : ∀ j ∈ L,
      j < bCount n_max (gmAt (lmEntryBase d) U V w₀ n_max h_space s.mem) (lmEntryBucket d)) :
    let prog := searchMicroChainProg U V w₀ n_max h_space d
    let base := lmEntryBase d
    let b := lmEntryBucket d
    let q_target := lmEntryIdx d
    (Memory.spec 0).clientState s prog = s ∧
    memoryCost prog s ≤ 2 + 8 * L.length ∧
    whileSafe microLoopGuard (microStepProg U V w₀ n_max h_space)
      (MicroStepPre U V w₀ n_max h_space) w
      (d.1, 0) (effBucketCap n_max)
      (((lmHead n_max (lmAt base U V w₀ n_max h_space s.mem) b d.2, 0), 0), 0) s ∧
    (let res := (Memory.spec 0).clientResult s prog
     if ∃ j ∈ L, quotAt base U w₀ n_max h_space s.mem
         (slotOf n_max (gmAt base U V w₀ n_max h_space s.mem) b j) = q_target then
       microAccStatus res = (0, 1) ∧ microAccIdx res ∈ L ∧
       quotAt base U w₀ n_max h_space s.mem
         (slotOf n_max (gmAt base U V w₀ n_max h_space s.mem) b (microAccIdx res)) = q_target ∧
       res.2 = slotOf n_max (gmAt base U V w₀ n_max h_space s.mem) b (microAccIdx res)
     else
       microAccStatus res = (0, 0)) := by
  rcases d with ⟨⟨⟨base, b⟩, q_target⟩, m⟩
  dsimp only [lmEntryBase, lmEntryBucket, lmEntryIdx, microAccStatus, microAccIdx] at *
  obtain ⟨hbw_st, hbw_cost, hbw_safe, hbw_res⟩ := boundedWhile_microStep_spec (q_target := q_target)
    (found := 0) (j_found := 0) (phys_found := 0)
    henv hb hinv hchain.aux hc_lt hchain.length_le hchain.head_eq
  have hprog : searchMicroChainProg U V w₀ n_max h_space (((base, b), q_target), m) =
      (readLMHeadProg U V w₀ n_max h_space ((base, b), m) >>= fun h0 =>
        boundedWhile microLoopGuard (microStepProg U V w₀ n_max h_space)
          (((base, b), q_target), 0) (effBucketCap n_max) (((h0, 0), 0), 0)) := by
    simp only [searchMicroChainProg, searchMicroChainGenProg, lmWriteLoc, lmWriteVal,
      lmWriteHeadArg, readLMHeadGenProg_mk, microLoopGenProg, microLoopCtxParams, p_nMax_mk,
      boundedWhile_microStepGenProg_mk, pure_bind]
  refine ⟨?_, ?_, hbw_safe, ?_⟩
  · rw [hprog, StateTransitionSpec.clientState_bind, clientState_readLMHeadProg,
      clientResult_readLMHeadProg _ hb hm]
    exact hbw_st
  · rw [hprog, ← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, memoryCost_readLMHeadProg,
      clientState_readLMHeadProg, clientResult_readLMHeadProg _ hb hm]
    omega
  · dsimp only [microAccStatus, microAccIdx] at hbw_res
    simp only [ite_self] at hbw_res
    rw [hprog, StateTransitionSpec.clientResult_bind, clientState_readLMHeadProg,
      clientResult_readLMHeadProg _ hb hm]
    exact hbw_res

theorem realizes_searchMicroChainGen :
    Realizes .exact searchMicroChainGenProg
      (WordEncoding.encode (α := DictParams × (((ℕ × ℕ) × ℕ) × ℕ)))
      (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      SearchMicroChainGenPre
      (fun _ _ => 0) := by
  realizeDictWith [searchMicroChainGenPre_mk,
    readLMHeadGenProg_mk, microLoopGenProg_mk, whileSafe_microStepGenProg_mk,
    lmReadBase, lmReadBucket, lmReadIdx, lmWriteBase, lmWriteLoc, lmWriteVal,
    lmWriteHeadArg, lmEntryBase, lmEntryBucket, lmEntryIdx, microLoopCtxParams] using
    [realizes_readLMHeadGen, realizes_microLoopGen]
  · exact h.env
  · exact h.bucket_lt
  · exact h.micro_lt
  · rw [clientState_readLMHeadProg, clientResult_readLMHeadProg _ h.bucket_lt h.micro_lt]
    obtain ⟨L, hchain, hc_lt⟩ := h.chain_exists
    obtain ⟨_, _, hsafe, _⟩ :=
      searchMicroChainProg_spec h.env h.bucket_lt h.micro_lt h.slotStoreInv hchain hc_lt
    exact hsafe

end Cslib.DataStructure.Dictionary.WordRAM.Succinct
