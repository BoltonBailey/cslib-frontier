/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctMicroChain
import CslibFrontier.Tactic.ValidProg

/-!
# Succinct Dictionary Bucket Search and Query in `Memory.Prog` via `realize`

This module implements Phase 2 overflow search (`ovfStepProg`, `ovfLoopProg`, `searchOverflowProg`,
built on `gmResolveOvfStepProg` and `gmInitOvfSearchProg` from `SuccinctGmOps`), the combined
two-phase bucket search (`searchBucketProg`), and the dictionary lookup body (`queryBodyProg`) in
the `Memory.Prog` monad, certifying each via `Realizes .exact` and the `realize` tactic.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.ovfStepProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.ovfLoopProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.searchOverflowProg`: Phase 2 overflow scan over
  `j ∈ [effBucketCap n_max, bCount n_max gm b)`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.searchBucketProg`: combined two-phase bucket
  search (`searchMicroChainProg` followed by `searchOverflowProg`).
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.queryBodyProg`: `Memory.Prog` lookup body
  returning `Option ℕ`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.searchOverflowProg_spec`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.realizes_searchOverflowGen`: specification and
  `Realizes` certificate for `searchOverflowProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.searchBucketProg_spec`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.realizes_searchBucketGen`: specification and
  `Realizes` certificate for `searchBucketProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.queryBodyProg_spec`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.realizes_queryBodyGen`: specification and
  `Realizes` certificate for `queryBodyProg`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.Succinct

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-! ## Section 1: Phase 2 Overflow Search (`ovfStepProg`, `ovfLoopProg`, `searchOverflowProg`) -/

/-- Dictionary parameters `x.1.1` in a parameter-free step input `((dp, arg), state)`. -/
abbrev ovfGenParams {α β : Type} (x : (DictParams × α) × β) : DictParams := x.1.1

/-- Base address `d.1.1` in a bucket-prefixed input `((base, b), extra)`. -/
abbrev ovfBucketBase {α : Type} (d : (ℕ × ℕ) × α) : ℕ := d.1.1

/-- Bucket index `d.1.2` in a bucket-prefixed input `((base, b), extra)`. -/
abbrev ovfBucketIdx {α : Type} (d : (ℕ × ℕ) × α) : ℕ := d.1.2

/-- Base address `base` in a query-prefixed input `(((base, b), q_target), extra)`. -/
abbrev ovfQueryBase {α : Type} (x : ((ℕ × ℕ) × ℕ) × α) : ℕ := x.1.1.1

/-- Bucket index `b` in a query-prefixed input `(((base, b), q_target), extra)`. -/
abbrev ovfQueryBucket {α : Type} (x : ((ℕ × ℕ) × ℕ) × α) : ℕ := x.1.1.2

/-- Target quotient `q_target` in a query-prefixed input `(((base, b), q_target), extra)`. -/
abbrev ovfQueryQuot {α : Type} (x : ((ℕ × ℕ) × ℕ) × α) : ℕ := x.1.2

/-- Cursor `(j, p_cur)` in an overflow-search accumulator
`((((j, p_cur), found), j_found), phys_found)`. -/
abbrev ovfAccCursor (acc : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ) : ℕ × ℕ := acc.1.1.1

/-- Current logical slot index `j` in an overflow-search accumulator. -/
abbrev ovfAccSlotIdx (acc : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ) : ℕ := acc.1.1.1.1

/-- Current slab pointer `p_cur` in an overflow-search accumulator. -/
abbrev ovfAccSlabPtr (acc : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ) : ℕ := acc.1.1.1.2

/-- Found flag `found` in an overflow-search accumulator. -/
abbrev ovfAccFound (acc : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ) : ℕ := acc.1.1.2

/-- Matched logical slot index `j_found` in an overflow-search accumulator. -/
abbrev ovfAccMatchIdx (acc : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ) : ℕ := acc.1.2

/-- Matched physical slot `phys_found` in an overflow-search accumulator. -/
abbrev ovfAccPhys (acc : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ) : ℕ := acc.2

/-- Base address `base` in a parameter-free overflow-search step input
`((dp, ((base, b), q_target)), acc)`. -/
abbrev ovfStepGenBase {β : Type} (x : (DictParams × ((ℕ × ℕ) × ℕ)) × β) : ℕ := x.1.2.1.1

/-- Bucket index `b` in a parameter-free overflow-search step input
`((dp, ((base, b), q_target)), acc)`. -/
abbrev ovfStepGenBucket {β : Type} (x : (DictParams × ((ℕ × ℕ) × ℕ)) × β) : ℕ := x.1.2.1.2

/-- Target quotient `q_target` in a parameter-free overflow-search step input
`((dp, ((base, b), q_target)), acc)`. -/
abbrev ovfStepGenQuot {β : Type} (x : (DictParams × ((ℕ × ℕ) × ℕ)) × β) : ℕ := x.1.2.2

/-- Parameter-free step of Phase 2 overflow search (`x = ((dp, ((base, b), q_target)),
((((j, p_cur), found), j_found), phys_found))`). -/
@[expose] def ovfStepGenProg
    (x : (DictParams × ((ℕ × ℕ) × ℕ)) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) :
    Memory.Prog ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) :=
  let dp := ovfGenParams x
  let acc := x.2
  do
    let pair ← gmResolveOvfStepProg
      (((dpToGmParams dp, ovfStepGenBase x), ovfStepGenBucket x), ovfAccCursor acc)
    let q_val ← readQuotGenProg (dp, (ovfStepGenBase x, pair.1))
    let j1 ← pure (ovfAccSlotIdx acc + 1)
    let z0 ← pure 0
    if ovfAccFound acc = z0 then
      if q_val = ovfStepGenQuot x then do
        let z1 ← pure 1
        pure ((((j1, pair.2), z1), ovfAccSlotIdx acc), pair.1)
      else
        pure ((((j1, pair.2), z0), ovfAccMatchIdx acc), ovfAccPhys acc)
    else
      pure ((((j1, pair.2), ovfAccFound acc), ovfAccMatchIdx acc), ovfAccPhys acc)

/-- One step of Phase 2 overflow search (`x = (((base, b), q_target), ((((j, p_cur), found),
j_found), phys_found))`). Resolves `(phys, p_next) ← gmResolveOvfStepProg` and reads `q_val` at
`phys`, recording the first matching slot `(1, j, phys)` when `found = 0 ∧ q_val = q_target`. -/
@[expose] def ovfStepProg (U V w n_max h_space : ℕ)
    (x : ((ℕ × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) :
    Memory.Prog ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) :=
  ovfStepGenProg ((mkDictParams U V w n_max h_space, x.1), x.2)

@[simp]
theorem ovfStepGenProg_mk (U V w n_max h_space : ℕ)
    (x1 : (ℕ × ℕ) × ℕ) (x2 : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ) :
    ovfStepGenProg ((mkDictParams U V w n_max h_space, x1), x2) =
      ovfStepProg U V w n_max h_space (x1, x2) := rfl

theorem memoryCost_ovfStepGenProg_pos
    (x : (DictParams × ((ℕ × ℕ) × ℕ)) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) (s : Memory.State) :
    1 ≤ memoryCost (ovfStepGenProg x) s := by
  have := memoryCost_gmResolveOvfStepProg_pos
    (((dpToGmParams (ovfGenParams x), ovfStepGenBase x), ovfStepGenBucket x), ovfAccCursor x.2) s
  prog_cost [ovfStepGenProg]

theorem clientState_ovfStepProg (U V w n_max h_space : ℕ)
    (x : ((ℕ × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) (s : Memory.State) :
    (Memory.spec 0).clientState s (ovfStepProg U V w n_max h_space x) = s := by
  simp only [ovfStepProg, ovfStepGenProg, ovfGenParams, ovfStepGenBase, ovfStepGenBucket,
    ovfStepGenQuot, ovfAccCursor, ovfAccSlotIdx, ovfAccFound, ovfAccMatchIdx, ovfAccPhys,
    succinct_param_simps, readQuotGenProg_mk, pure_bind]
  rw [StateTransitionSpec.clientState_bind, clientState_gmResolveOvfStepProg,
    StateTransitionSpec.clientState_bind, clientState_readQuotProg]
  split_ifs <;> exact StateTransitionSpec.clientState_pure ..

theorem memoryCost_ovfStepProg_le (U V w n_max h_space : ℕ)
    (x : ((ℕ × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) (s : Memory.State) :
    memoryCost (ovfStepProg U V w n_max h_space x) s ≤ 6 := by
  have := memoryCost_gmResolveOvfStepProg_le
    (((mkGmParams w n_max (offGM U V w n_max h_space), x.1.1.1), x.1.1.2),
      ovfAccCursor x.2) s
  prog_cost [ovfStepProg, ovfStepGenProg, ovfGenParams, ovfStepGenBase, ovfStepGenBucket,
    ovfStepGenQuot, ovfQueryBase, ovfQueryBucket, succinct_param_simps, readQuotGenProg_mk,
    clientState_gmResolveOvfStepProg, memoryCost_readQuotProg]

/-- Precondition for `ovfStepProg`. -/
@[expose] def OvfStepPre (U V w₀ n_max h_space w : ℕ)
    (x : ((ℕ × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) (s : Memory.State) : Prop :=
  let base := ovfQueryBase x
  let b := ovfQueryBucket x
  let j := ovfAccSlotIdx x.2
  let p_cur := ovfAccSlabPtr x.2
  let gm := gmAt base U V w₀ n_max h_space s.mem
  DictEnvGen w (mkDictParams U V w₀ n_max h_space) base ∧
  b < numBuckets n_max ∧
  j < bCount n_max gm b ∧
  SlotStoreInv n_max gm ∧
  (j < gm (gmQIdx b) * slabSize n_max →
    p_cur = slabPtrOf n_max gm b (j / slabSize n_max)) ∧
  0 < bucketBits n_max

/-- Parameter-free precondition for `ovfStepGenProg`. -/
@[expose] def OvfStepGenPre (w : ℕ) :
    (DictParams × ((ℕ × ℕ) × ℕ)) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) → Memory.State → Prop
  | ((dp, d1), acc), s =>
    DictEnvGen w dp (dictArgBase d1) ∧
    OvfStepPre (dpU dp) (dpV dp) (dpW dp) (dpNMax dp) (dpHSpace dp) w (d1, acc) s

@[simp]
theorem ovfStepGenPre_mk (U V w₀ n_max h_space w : ℕ)
    (x1 : (ℕ × ℕ) × ℕ) (x2 : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    OvfStepGenPre w ((mkDictParams U V w₀ n_max h_space, x1), x2) s ↔
      OvfStepPre U V w₀ n_max h_space w (x1, x2) s :=
  ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

theorem clientResult_ovfStepProg {U V w n_max h_space : ℕ}
    {x : ((ℕ × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)} (s : Memory.State)
    (hb_pos : 0 < bucketBits n_max)
    (hb : ovfQueryBucket x < numBuckets n_max)
    (hj_bc : ovfAccSlotIdx x.2 <
      bCount n_max (gmAt (ovfQueryBase x) U V w n_max h_space s.mem) (ovfQueryBucket x))
    (hinv : SlotStoreInv n_max (gmAt (ovfQueryBase x) U V w n_max h_space s.mem))
    (hp : ovfAccSlotIdx x.2 <
        gmAt (ovfQueryBase x) U V w n_max h_space s.mem (gmQIdx (ovfQueryBucket x)) *
          slabSize n_max →
      ovfAccSlabPtr x.2 = slabPtrOf n_max (gmAt (ovfQueryBase x) U V w n_max h_space s.mem)
        (ovfQueryBucket x) (ovfAccSlotIdx x.2 / slabSize n_max)) :
    let gm := gmAt (ovfQueryBase x) U V w n_max h_space s.mem
    let pair := (Memory.spec 0).clientResult s
      (gmResolveOvfStepProg
        (((mkGmParams w n_max (offGM U V w n_max h_space), ovfQueryBase x), ovfQueryBucket x),
          ovfAccCursor x.2))
    let phys := slotOf n_max gm (ovfQueryBucket x) (ovfAccSlotIdx x.2)
    let q_val := quotAt (ovfQueryBase x) U w n_max h_space s.mem phys
    (Memory.spec 0).clientResult s (ovfStepProg U V w n_max h_space x) =
      (if ovfAccFound x.2 = 0 then
        if q_val = ovfQueryQuot x then
          ((((ovfAccSlotIdx x.2 + 1, pair.2), 1), ovfAccSlotIdx x.2), phys)
        else
          ((((ovfAccSlotIdx x.2 + 1, pair.2), 0), ovfAccMatchIdx x.2), ovfAccPhys x.2)
       else
         ((((ovfAccSlotIdx x.2 + 1, pair.2), ovfAccFound x.2), ovfAccMatchIdx x.2),
           ovfAccPhys x.2)) ∧
    (ovfAccSlotIdx x.2 + 1 < gm (gmQIdx (ovfQueryBucket x)) * slabSize n_max →
      pair.2 = slabPtrOf n_max gm (ovfQueryBucket x)
        ((ovfAccSlotIdx x.2 + 1) / slabSize n_max)) := by
  intro gm pair phys q_val
  dsimp only [gm, pair, phys, q_val, ovfQueryBase, ovfQueryBucket, ovfQueryQuot,
    ovfAccCursor, ovfAccSlotIdx, ovfAccSlabPtr, ovfAccFound, ovfAccMatchIdx, ovfAccPhys] at *
  have hres := clientResult_gmResolveOvfStepProg (off := offGM U V w n_max h_space)
    (base := x.1.1.1) (b := x.1.1.2) (j := x.2.1.1.1.1) (p_cur := x.2.1.1.1.2)
    s hb_pos hb hj_bc hinv hp
  have hphys_lt : slotOf n_max (gmAt x.1.1.1 U V w n_max h_space s.mem) x.1.1.2 x.2.1.1.1.1 <
      n_max := (slotOf_lt_and_injective hinv).1 x.1.1.2 hb x.2.1.1.1.1 hj_bc
  simp only [ovfStepProg, ovfStepGenProg, ovfGenParams, ovfStepGenBase, ovfStepGenBucket,
    ovfStepGenQuot, ovfAccCursor, ovfAccSlotIdx, ovfAccFound, ovfAccMatchIdx, ovfAccPhys,
    succinct_param_simps, readQuotGenProg_mk, pure_bind]
  rw [StateTransitionSpec.clientResult_bind, clientState_gmResolveOvfStepProg,
    StateTransitionSpec.clientResult_bind, clientState_readQuotProg]
  rw [show ((Memory.spec 0).clientResult s
      (gmResolveOvfStepProg
        (((mkGmParams w n_max (offGM U V w n_max h_space), x.1.1.1), x.1.1.2), x.2.1.1.1))).1 =
      slotOf n_max (gmAt x.1.1.1 U V w n_max h_space s.mem) x.1.1.2 x.2.1.1.1.1 from hres.1,
    clientResult_readQuotProg s hphys_lt]
  refine ⟨?_, hres.2⟩
  split_ifs <;> exact StateTransitionSpec.clientResult_pure ..

theorem realizes_ovfStepGen :
    Realizes .exact ovfStepGenProg
      (WordEncoding.encode (α := (DictParams × ((ℕ × ℕ) × ℕ)) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)))
      (WordEncoding.encode (α := (((ℕ × ℕ) × ℕ) × ℕ) × ℕ))
      OvfStepGenPre
      (fun _ _ => 0) := by
  realizeDictWith [ovfStepGenPre_mk, OvfStepPre, ovfStepGenProg_mk,
    ovfGenParams, ovfStepGenBase, ovfStepGenBucket, ovfStepGenQuot,
    ovfQueryBase, ovfQueryBucket, ovfQueryQuot, ovfAccCursor, ovfAccSlotIdx, ovfAccSlabPtr,
    ovfAccFound, ovfAccMatchIdx, ovfAccPhys]
    using [realizesBounded_gmResolveOvfStep.toRealizes, realizes_readQuotGen]
    cases ⟨⟨dp, d1⟩, d2⟩ from h.1
  all_goals have hb_pos : 0 < bucketBits n_max := h.2.2.2.2.2
  · exact ⟨h.1.toGmEnv, hb_pos, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  · exact h.1
  · rw [(clientResult_gmResolveOvfStepProg (off := offGM U V w₀ n_max h_space)
      (base := d1.1.1) (b := d1.1.2) (j := d2.1.1.1.1) (p_cur := d2.1.1.1.2) s
      hb_pos h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1).1]
    exact (slotOf_lt_and_injective h.2.2.2.1).1 d1.1.2 h.2.1 d2.1.1.1.1 h.2.2.1
  · have hbc := bCount_le_n_max h.2.2.2.1 d1.1.2
    have := h.2.2.1
    exact fits_of_le_max_n_one h.1 (by omega)
  · exact fits_const_of_dictEnv h.1 (by decide)

/-- Loop context `d.1.1` in an overflow-loop input `((ctx, acc), fuel)`. -/
abbrev ovfLoopCtx {α β : Type} (d : (α × β) × ℕ) : α := d.1.1

/-- Initial accumulator `d.1.2` in an overflow-loop input `((ctx, acc), fuel)`. -/
abbrev ovfLoopAcc {α β : Type} (d : (α × β) × ℕ) : β := d.1.2

/-- Parameter-free wrapper for `iterate ovfStepGenProg` matching `Realizes.iterate₀`. -/
@[expose] def ovfLoopGenProg
    (d : ((DictParams × ((ℕ × ℕ) × ℕ)) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) × ℕ) :
    Memory.Prog ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) :=
  iterate ovfStepGenProg (ovfLoopCtx d) d.2 (ovfLoopAcc d)

/-- Wrapper for `iterate (ovfStepProg ...)` matching `Realizes.iterate₀`. -/
@[expose] def ovfLoopProg (U V w n_max h_space : ℕ)
    (d : (((ℕ × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) × ℕ) :
    Memory.Prog ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) :=
  iterate (ovfStepProg U V w n_max h_space) (ovfLoopCtx d) d.2 (ovfLoopAcc d)

@[simp]
theorem iterate_ovfStepGenProg_mk (U V w n_max h_space : ℕ)
    (ctx : (ℕ × ℕ) × ℕ) (m : ℕ) (acc : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ) :
    iterate ovfStepGenProg (mkDictParams U V w n_max h_space, ctx) m acc =
      iterate (ovfStepProg U V w n_max h_space) ctx m acc :=
  iterate_congr (fun a => ovfStepGenProg_mk U V w n_max h_space ctx a) m acc

@[simp]
theorem ovfLoopGenProg_mk (U V w n_max h_space : ℕ)
    (ctx : (ℕ × ℕ) × ℕ) (acc : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ) (m : ℕ) :
    ovfLoopGenProg (((mkDictParams U V w n_max h_space, ctx), acc), m) =
      ovfLoopProg U V w n_max h_space ((ctx, acc), m) :=
  iterate_ovfStepGenProg_mk U V w n_max h_space ctx m acc

@[simp]
theorem iterationSafe_ovfStepGenProg_mk (U V w₀ n_max h_space w : ℕ)
    (ctx : (ℕ × ℕ) × ℕ) (m : ℕ) (acc : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    iterationSafe ovfStepGenProg OvfStepGenPre w
      (mkDictParams U V w₀ n_max h_space, ctx) m acc s ↔
    iterationSafe (ovfStepProg U V w₀ n_max h_space) (OvfStepPre U V w₀ n_max h_space)
      w ctx m acc s :=
  iterationSafe_congr (fun a => ovfStepGenProg_mk U V w₀ n_max h_space ctx a)
    (fun a t => ovfStepGenPre_mk U V w₀ n_max h_space w ctx a t) m acc s

theorem realizes_ovfLoopGen :
    Realizes .exact ovfLoopGenProg
      (WordEncoding.encode (α := ((DictParams × ((ℕ × ℕ) × ℕ)) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) × ℕ))
      (WordEncoding.encode (α := (((ℕ × ℕ) × ℕ) × ℕ) × ℕ))
      (fun w d s =>
        iterationSafe ovfStepGenProg OvfStepGenPre w (ovfLoopCtx d) d.2 (ovfLoopAcc d) s)
      (fun _ _ => 0) :=
  Realizes.iterate₀
    (WordEncoding.encode (α := DictParams × ((ℕ × ℕ) × ℕ)))
    (WordEncoding.encode (α := (((ℕ × ℕ) × ℕ) × ℕ) × ℕ))
    realizes_ovfStepGen
    memoryCost_ovfStepGenProg_pos

open Classical in
/-- Structural induction lemma for `iterate (ovfStepProg ...)` over `m` overflow slots
`j .. j + m - 1`. -/
theorem iterate_ovfStepProg_spec {U V w₀ n_max h_space w base b q_target : ℕ} {s : Memory.State}
    (hb_pos : 0 < bucketBits n_max)
    (henv : DictEnvGen w (mkDictParams U V w₀ n_max h_space) base)
    (hb : b < numBuckets n_max)
    (hinv : SlotStoreInv n_max (gmAt base U V w₀ n_max h_space s.mem)) :
    ∀ m j p_cur found j_found phys_found,
      j + m ≤ bCount n_max (gmAt base U V w₀ n_max h_space s.mem) b →
      (j < gmAt base U V w₀ n_max h_space s.mem (gmQIdx b) * slabSize n_max →
        p_cur = slabPtrOf n_max (gmAt base U V w₀ n_max h_space s.mem) b (j / slabSize n_max)) →
      let prog := iterate (ovfStepProg U V w₀ n_max h_space) ((base, b), q_target) m
        ((((j, p_cur), found), j_found), phys_found)
      (Memory.spec 0).clientState s prog = s ∧
      memoryCost prog s ≤ 6 * m ∧
      iterationSafe (ovfStepProg U V w₀ n_max h_space)
        (OvfStepPre U V w₀ n_max h_space) w ((base, b), q_target) m
        ((((j, p_cur), found), j_found), phys_found) s ∧
      (let res := (Memory.spec 0).clientResult s prog
       if found = 0 then
         if ∃ k, j ≤ k ∧ k < j + m ∧
             quotAt base U w₀ n_max h_space s.mem
               (slotOf n_max (gmAt base U V w₀ n_max h_space s.mem) b k) = q_target then
           ovfAccFound res = 1 ∧ j ≤ ovfAccMatchIdx res ∧ ovfAccMatchIdx res < j + m ∧
           quotAt base U w₀ n_max h_space s.mem
             (slotOf n_max (gmAt base U V w₀ n_max h_space s.mem) b (ovfAccMatchIdx res)) =
             q_target ∧
           res.2 = slotOf n_max (gmAt base U V w₀ n_max h_space s.mem) b (ovfAccMatchIdx res)
         else
           ovfAccFound res = 0
       else
         ovfAccFound res = found ∧ ovfAccMatchIdx res = j_found ∧ res.2 = phys_found) := by
  intro m
  induction m with
  | zero =>
    intro j p_cur found j_found phys_found _ _ prog
    refine ⟨rfl, by simp [prog, iterate], trivial, ?_⟩
    dsimp only [prog, iterate, StateTransitionSpec.clientResult, StateTransitionSpec.runClient]
    split_ifs with hf hex
    · obtain ⟨k, hk1, hk2, _⟩ := hex; omega
    · exact hf
    · exact ⟨rfl, rfl, rfl⟩
  | succ m ih =>
    intro j p_cur found j_found phys_found hjm hp prog
    dsimp only [prog] at *
    have hj_bc : j < bCount n_max (gmAt base U V w₀ n_max h_space s.mem) b := by omega
    have hpre : OvfStepPre U V w₀ n_max h_space w
        (((base, b), q_target), ((((j, p_cur), found), j_found), phys_found)) s :=
      ⟨henv, hb, hj_bc, hinv, hp, hb_pos⟩
    obtain ⟨hstep_res, hp_next⟩ :=
      clientResult_ovfStepProg
        (x := (((base, b), q_target), ((((j, p_cur), found), j_found), phys_found)))
        s hb_pos hb hj_bc hinv hp
    dsimp only [ovfQueryBase, ovfQueryBucket, ovfQueryQuot, ovfAccCursor,
      ovfAccSlotIdx, ovfAccFound, ovfAccMatchIdx, ovfAccPhys] at hstep_res hp_next
    have hstep_st := clientState_ovfStepProg U V w₀ n_max h_space
      (((base, b), q_target), ((((j, p_cur), found), j_found), phys_found)) s
    have hstep_cost := memoryCost_ovfStepProg_le U V w₀ n_max h_space
      (((base, b), q_target), ((((j, p_cur), found), j_found), phys_found)) s
    set pair := (Memory.spec 0).clientResult s
      (gmResolveOvfStepProg (((mkGmParams w₀ n_max (offGM U V w₀ n_max h_space), base), b),
        (j, p_cur)))
    set phys := slotOf n_max (gmAt base U V w₀ n_max h_space s.mem) b j
    set q_val := quotAt base U w₀ n_max h_space s.mem phys
    have hjm' : (j + 1) + m ≤ bCount n_max (gmAt base U V w₀ n_max h_space s.mem) b := by omega
    unfold iterate
    rw [iterationSafe, StateTransitionSpec.clientState_bind, StateTransitionSpec.clientResult_bind,
      memoryCost_bind_of_clientState_eq hstep_st, hstep_st, hstep_res]
    by_cases hf0 : found = 0
    · by_cases hmatch : q_val = q_target
      · rw [ite_eq_left hf0, ite_eq_left hmatch]
        have hih := ih (j + 1) pair.2 1 j phys hjm' hp_next
        refine ⟨hih.1, by have := hih.2.1; omega, ⟨hpre, hih.2.2.1⟩, ?_⟩
        have hih_res := hih.2.2.2
        rw [ite_eq_right (by decide : (1 : ℕ) ≠ 0)] at hih_res
        rw [ite_eq_left hf0, ite_eq_left ⟨j, le_rfl, by omega, hmatch⟩]
        exact ⟨hih_res.1, by rw [hih_res.2.1], by rw [hih_res.2.1]; omega,
          by rw [hih_res.2.1]; exact hmatch, by rw [hih_res.2.1, hih_res.2.2]⟩
      · rw [ite_eq_left hf0, ite_eq_right hmatch]
        have hih := ih (j + 1) pair.2 0 j_found phys_found hjm' hp_next
        refine ⟨hih.1, by have := hih.2.1; omega, ⟨hpre, hih.2.2.1⟩, ?_⟩
        have hih_res := hih.2.2.2
        rw [ite_eq_left rfl] at hih_res
        rw [ite_eq_left hf0]
        split_ifs at hih_res with hex'
        · obtain ⟨k, hk1, hk2, hqk⟩ := hex'
          split_ifs with hex
          · exact ⟨hih_res.1, by omega, by omega, hih_res.2.2.2.1, hih_res.2.2.2.2⟩
          · exact (hex ⟨k, by omega, by omega, hqk⟩).elim
        · rw [ite_eq_right fun ⟨k, hk1, hk2, hqk⟩ =>
            (eq_or_lt_of_le hk1).elim (fun h => hmatch (by rwa [← h] at hqk))
              (fun hlt => hex' ⟨k, by omega, by omega, hqk⟩)]
          exact hih_res
    · rw [ite_eq_right hf0]
      have hih := ih (j + 1) pair.2 found j_found phys_found hjm' hp_next
      exact ⟨hih.1, by have := hih.2.1; omega, ⟨hpre, hih.2.2.1⟩,
        by simpa only [ite_eq_right hf0] using hih.2.2.2⟩

/-- Base address `base` in a parameter-free overflow-search call
`(dp, ((base, b), q_target))`. -/
abbrev ovfSearchBase (d : DictParams × ((ℕ × ℕ) × ℕ)) : ℕ := d.2.1.1

/-- Bucket index `b` in a parameter-free overflow-search call
`(dp, ((base, b), q_target))`. -/
abbrev ovfSearchBucket (d : DictParams × ((ℕ × ℕ) × ℕ)) : ℕ := d.2.1.2

/-- Found flag (`1` if matched, `0` otherwise) in a search result `((found, j_found), phys)`. -/
abbrev ovfSearchFound (res : (ℕ × ℕ) × ℕ) : ℕ := res.1.1

/-- Matched bucket-local slot index `j_found` in a search result `((found, j_found), phys)`. -/
abbrev ovfSearchIdx (res : (ℕ × ℕ) × ℕ) : ℕ := res.1.2

/-- Parameter-free Phase 2 overflow search `searchOverflowGenProg`: scans overflow slots
`j ∈ [effBucketCap n_max, bCount n_max gm b)` in bucket `b = ovfSearchBucket d` for
quotient `q_target = d.2.2`, returning `((found, j_found), phys_found)`. -/
@[expose] def searchOverflowGenProg (d : DictParams × ((ℕ × ℕ) × ℕ)) :
    Memory.Prog ((ℕ × ℕ) × ℕ) :=
  if dpBucketBits d.1 = 0 then do
    let z0 ← pure 0
    pure ((z0, z0), z0)
  else do
    let init ← gmInitOvfSearchProg ((dpToGmParams d.1, ovfSearchBase d), ovfSearchBucket d)
    let j0 ← pure (dpMinCap d.1)
    let z0 ← pure 0
    let res ← ovfLoopGenProg
      (((d.1, d.2), ((((j0, init.1), z0), z0), z0)), init.2)
    pure ((ovfAccFound res, ovfAccMatchIdx res), res.2)

/-- Phase 2 overflow search `searchOverflowProg`: scans overflow slots
`j ∈ [effBucketCap n_max, bCount n_max gm b)` in bucket `b = d.1.2` for quotient `q_target = d.2`,
returning `((found, j_found), phys_found)`. -/
@[expose] def searchOverflowProg (U V w n_max h_space : ℕ) (d : (ℕ × ℕ) × ℕ) :
    Memory.Prog ((ℕ × ℕ) × ℕ) :=
  searchOverflowGenProg (mkDictParams U V w n_max h_space, d)

@[simp]
theorem searchOverflowGenProg_mk (U V w n_max h_space : ℕ) (d : (ℕ × ℕ) × ℕ) :
    searchOverflowGenProg (mkDictParams U V w n_max h_space, d) =
      searchOverflowProg U V w n_max h_space d := rfl

/-- Precondition for `searchOverflowProg` (`d = ((base, b), q_target)`). -/
@[expose] def SearchOverflowPre (U V w₀ n_max h_space w : ℕ)
    (d : (ℕ × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let base := ovfBucketBase d
  let b := ovfBucketIdx d
  DictEnvGen w (mkDictParams U V w₀ n_max h_space) base ∧
  b < numBuckets n_max ∧
  SlotStoreInv n_max (gmAt base U V w₀ n_max h_space s.mem)

/-- Parameter-free precondition for `searchOverflowGenProg`. -/
@[expose] def SearchOverflowGenPre (w : ℕ)
    (d : DictParams × ((ℕ × ℕ) × ℕ)) (s : Memory.State) : Prop :=
  DictEnvGen w d.1 (ovfSearchBase d) ∧
  SearchOverflowPre (dpU d.1) (dpV d.1) (dpW d.1) (dpNMax d.1) (dpHSpace d.1) w d.2 s

@[simp]
theorem searchOverflowGenPre_mk (U V w₀ n_max h_space w : ℕ)
    (d : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    SearchOverflowGenPre w (mkDictParams U V w₀ n_max h_space, d) s ↔
      SearchOverflowPre U V w₀ n_max h_space w d s :=
  ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

open Classical in
theorem searchOverflowProg_spec {U V w₀ n_max h_space w : ℕ}
    {d : (ℕ × ℕ) × ℕ} {s : Memory.State}
    (henv : DictEnvGen w (mkDictParams U V w₀ n_max h_space) (ovfBucketBase d))
    (hb : ovfBucketIdx d < numBuckets n_max)
    (hinv : SlotStoreInv n_max (gmAt (ovfBucketBase d) U V w₀ n_max h_space s.mem)) :
    let gm := gmAt (ovfBucketBase d) U V w₀ n_max h_space s.mem
    let prog := searchOverflowProg U V w₀ n_max h_space d
    (Memory.spec 0).clientState s prog = s ∧
    memoryCost prog s ≤ 8 + 6 * (bCount n_max gm (ovfBucketIdx d) - effBucketCap n_max) ∧
    (0 < bucketBits n_max →
      let init := (Memory.spec 0).clientResult s
        (gmInitOvfSearchProg
          ((mkGmParams w₀ n_max (offGM U V w₀ n_max h_space), ovfBucketBase d), ovfBucketIdx d))
      iterationSafe (ovfStepProg U V w₀ n_max h_space)
        (OvfStepPre U V w₀ n_max h_space) w d init.2
        ((((min n_max (effBucketCap n_max), init.1), 0), 0), 0) s) ∧
    (let res := (Memory.spec 0).clientResult s prog
     if ∃ j, effBucketCap n_max ≤ j ∧ j < bCount n_max gm (ovfBucketIdx d) ∧
         quotAt (ovfBucketBase d) U w₀ n_max h_space s.mem
           (slotOf n_max gm (ovfBucketIdx d) j) = d.2 then
       ovfSearchFound res = 1 ∧
       effBucketCap n_max ≤ ovfSearchIdx res ∧
       ovfSearchIdx res < bCount n_max gm (ovfBucketIdx d) ∧
       quotAt (ovfBucketBase d) U w₀ n_max h_space s.mem
         (slotOf n_max gm (ovfBucketIdx d) (ovfSearchIdx res)) = d.2 ∧
       res.2 = slotOf n_max gm (ovfBucketIdx d) (ovfSearchIdx res)
     else
       ovfSearchFound res = 0) := by
  intro gm prog
  dsimp only [gm, prog, ovfBucketBase, ovfBucketIdx, ovfSearchFound, ovfSearchIdx] at *
  have hbc_le := bCount_le_n_max hinv d.1.2
  have hno_of (hle : bCount n_max (gmAt d.1.1 U V w₀ n_max h_space s.mem) d.1.2 ≤
      effBucketCap n_max) : ¬∃ j, effBucketCap n_max ≤ j ∧
      j < bCount n_max (gmAt d.1.1 U V w₀ n_max h_space s.mem) d.1.2 ∧
      quotAt d.1.1 U w₀ n_max h_space s.mem
        (slotOf n_max (gmAt d.1.1 U V w₀ n_max h_space s.mem) d.1.2 j) = d.2 :=
    fun ⟨_, hj1, hj2, _⟩ => by omega
  rcases Nat.eq_zero_or_pos (bucketBits n_max) with hb0 | hb_pos
  · have hlt_cap := lt_effBucketCap_of_bucketBits_eq_zero hb0
    simp only [searchOverflowProg, searchOverflowGenProg, p_bucketBits_mk, hb0, ↓reduceIte,
      pure_bind, memoryCost_pure]
    rw [StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_pure,
      ite_eq_right (hno_of (by omega))]
    exact ⟨rfl, by omega, fun h => by omega, rfl⟩
  · simp only [searchOverflowProg, searchOverflowGenProg, succinct_param_simps,
      ovfSearchBase, ovfSearchBucket, ovfLoopGenProg_mk, ovfAccFound, ovfAccMatchIdx,
      pure_bind, ovfLoopProg, ite_eq_right (Nat.ne_of_gt hb_pos)]
    rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientResult_bind,
      memoryCost_bind_of_clientState_eq (clientState_gmInitOvfSearchProg ..),
      clientState_gmInitOvfSearchProg]
    have hinit := clientResult_gmInitOvfSearchProg (off := offGM U V w₀ n_max h_space)
      (base := d.1.1) (b := d.1.2) s hb_pos hb hinv
    rw [gmSliceAt_dict_eq] at hinit
    have hcost_init := memoryCost_gmInitOvfSearchProg_le
      ((mkGmParams w₀ n_max (offGM U V w₀ n_max h_space), d.1.1), d.1.2) s
    set init := (Memory.spec 0).clientResult s
      (gmInitOvfSearchProg ((mkGmParams w₀ n_max (offGM U V w₀ n_max h_space), d.1.1), d.1.2))
    dsimp only at hinit
    by_cases hovf : effBucketCap n_max <
        bCount n_max (gmAt d.1.1 U V w₀ n_max h_space s.mem) d.1.2
    · have hjm_eq : effBucketCap n_max + init.2 =
          bCount n_max (gmAt d.1.1 U V w₀ n_max h_space s.mem) d.1.2 := by rw [hinit.1]; omega
      have hloop := iterate_ovfStepProg_spec (q_target := d.2) hb_pos henv hb hinv
        init.2 (effBucketCap n_max) init.1 0 0 0 hjm_eq.le (hinit.2 hovf)
      dsimp only [Prod.mk.eta] at hloop
      rw [show min n_max (effBucketCap n_max) = effBucketCap n_max by omega,
        StateTransitionSpec.clientState_bind, hloop.1, StateTransitionSpec.clientResult_bind,
        memoryCost_bind_of_clientState_eq hloop.1, StateTransitionSpec.clientState_pure,
        StateTransitionSpec.clientResult_pure]
      dsimp only
      have hres := hloop.2.2.2; rw [ite_eq_left rfl, hjm_eq] at hres
      dsimp only [ovfAccFound, ovfAccMatchIdx] at hres
      have hlc := hloop.2.1; rw [hinit.1] at hlc
      exact ⟨rfl, by simp only [memoryCost_pure]; omega, fun _ => hloop.2.2.1, hres⟩
    · rw [show init.2 = 0 by rw [hinit.1]; omega, iterate,
        ite_eq_right (hno_of (Nat.le_of_not_lt hovf))]
      simp only [pure_bind, memoryCost_pure]
      rw [StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_pure]
      exact ⟨rfl, by omega, fun _ => trivial, rfl⟩

theorem realizes_searchOverflowGen :
    Realizes .exact searchOverflowGenProg
      (WordEncoding.encode (α := DictParams × ((ℕ × ℕ) × ℕ)))
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      SearchOverflowGenPre
      (fun _ _ => 0) := by
  have hinit := realizesBounded_gmInitOvfSearch.toRealizes
  have hloop := realizes_ovfLoopGen
  realizeDictWith [searchOverflowGenPre_mk, SearchOverflowPre,
    ovfLoopGenProg_mk, iterationSafe_ovfStepGenProg_mk,
    ovfBucketBase, ovfBucketIdx, ovfLoopCtx, ovfLoopAcc,
    ovfSearchBase, ovfSearchBucket, ovfAccFound, ovfAccMatchIdx]
  · exact h.1.toGmEnv
  · exact Nat.pos_of_ne_zero hc
  · exact h.2.1
  · exact h.2.2
  · rw [clientState_gmInitOvfSearchProg]
    exact (searchOverflowProg_spec h.1 h.2.1 h.2.2).2.2.1 (Nat.pos_of_ne_zero hc)

/-! ## Section 3: Combined Two-Phase Bucket Search (`searchBucketProg`) and `queryBodyProg` -/

/-- Found flag (`1` if matched) in a `searchMicroChainProg` result
`(((ptr, found), j_found), phys_found)`. -/
abbrev microSearchFound (res : ((ℕ × ℕ) × ℕ) × ℕ) : ℕ := res.1.1.2

/-- Matched logical slot index `j_found` in a `searchMicroChainProg` result. -/
abbrev microSearchIdx (res : ((ℕ × ℕ) × ℕ) × ℕ) : ℕ := res.1.2

/-- Query prefix `((base, b), q_target)` in a parameter-free bucket-search call
`(dp, (((base, b), q_target), m))`. -/
abbrev searchBucketGenQuery (d : DictParams × (((ℕ × ℕ) × ℕ) × ℕ)) : (ℕ × ℕ) × ℕ := d.2.1

/-- Parameter-free two-phase bucket search `searchBucketGenProg`
(`d = (dp, (((base, b), q_target), m))`):
first searches the micro-bucket chain `(b, m)` via `searchMicroChainGenProg`; if not found,
searches any overflow slots `j ∈ [effBucketCap n_max, bCount n_max gm b)` via
`searchOverflowGenProg`. Returns `((found, j_found), phys_found)`. -/
@[expose] def searchBucketGenProg
    (d : DictParams × (((ℕ × ℕ) × ℕ) × ℕ)) : Memory.Prog ((ℕ × ℕ) × ℕ) := do
  let res1 ← searchMicroChainGenProg d
  let z1 ← pure 1
  if microSearchFound res1 = z1 then
    pure ((z1, microSearchIdx res1), res1.2)
  else
    searchOverflowGenProg (d.1, searchBucketGenQuery d)

/-- Two-phase bucket search `searchBucketProg` (`d = (((base, b), q_target), m)`):
first searches the micro-bucket chain `(b, m)` via `searchMicroChainProg`; if not found,
searches any overflow slots `j ∈ [effBucketCap n_max, bCount n_max gm b)` via
`searchOverflowProg`. Returns `((found, j_found), phys_found)`. -/
@[expose] def searchBucketProg (U V w n_max h_space : ℕ)
    (d : ((ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog ((ℕ × ℕ) × ℕ) :=
  searchBucketGenProg (mkDictParams U V w n_max h_space, d)

@[simp]
theorem searchBucketGenProg_mk (U V w n_max h_space : ℕ)
    (d : ((ℕ × ℕ) × ℕ) × ℕ) :
    searchBucketGenProg (mkDictParams U V w n_max h_space, d) =
      searchBucketProg U V w n_max h_space d := rfl

open Classical in
theorem searchBucketProg_spec {U V w₀ n_max h_space w : ℕ}
    {d : ((ℕ × ℕ) × ℕ) × ℕ} {s : Memory.State} {L : List ℕ}
    (henv : DictEnvGen w (mkDictParams U V w₀ n_max h_space) (ovfQueryBase d))
    (hb : ovfQueryBucket d < numBuckets n_max)
    (hm : d.2 < numMicroPerBucket n_max)
    (hinv : SlotStoreInv n_max (gmAt (ovfQueryBase d) U V w₀ n_max h_space s.mem))
    (hchain : IsDLChain n_max
      (lmHead n_max (lmAt (ovfQueryBase d) U V w₀ n_max h_space s.mem) (ovfQueryBucket d) d.2)
      (lmPrev n_max (lmAt (ovfQueryBase d) U V w₀ n_max h_space s.mem) (ovfQueryBucket d))
      (lmNext n_max (lmAt (ovfQueryBase d) U V w₀ n_max h_space s.mem) (ovfQueryBucket d)) L)
    (hc_lt : ∀ j ∈ L,
      j < bCount n_max (gmAt (ovfQueryBase d) U V w₀ n_max h_space s.mem) (ovfQueryBucket d)) :
    let gm := gmAt (ovfQueryBase d) U V w₀ n_max h_space s.mem
    let prog := searchBucketProg U V w₀ n_max h_space d
    (Memory.spec 0).clientState s prog = s ∧
    memoryCost prog s ≤
      10 + 8 * L.length + 6 * (bCount n_max gm (ovfQueryBucket d) - effBucketCap n_max) ∧
    (let res := (Memory.spec 0).clientResult s prog
     if (∃ j ∈ L, quotAt (ovfQueryBase d) U w₀ n_max h_space s.mem
           (slotOf n_max gm (ovfQueryBucket d) j) = ovfQueryQuot d) ∨
        (∃ j, effBucketCap n_max ≤ j ∧ j < bCount n_max gm (ovfQueryBucket d) ∧
          quotAt (ovfQueryBase d) U w₀ n_max h_space s.mem
            (slotOf n_max gm (ovfQueryBucket d) j) = ovfQueryQuot d) then
       ovfSearchFound res = 1 ∧
       ovfSearchIdx res < bCount n_max gm (ovfQueryBucket d) ∧
       (ovfSearchIdx res ∈ L ∨ effBucketCap n_max ≤ ovfSearchIdx res) ∧
       quotAt (ovfQueryBase d) U w₀ n_max h_space s.mem
         (slotOf n_max gm (ovfQueryBucket d) (ovfSearchIdx res)) = ovfQueryQuot d ∧
       res.2 = slotOf n_max gm (ovfQueryBucket d) (ovfSearchIdx res)
     else
       ovfSearchFound res = 0) := by
  intro gm prog
  dsimp only [gm, prog, ovfQueryBase, ovfQueryBucket, ovfQueryQuot,
    ovfSearchFound, ovfSearchIdx] at *
  have h1 := searchMicroChainProg_spec henv hb hm hinv hchain hc_lt
  have h2 := searchOverflowProg_spec (d := d.1) henv hb hinv
  dsimp only [lmEntryBase, lmEntryBucket, lmEntryIdx, microAccStatus, microAccIdx,
    ovfBucketBase, ovfBucketIdx, ovfSearchFound, ovfSearchIdx] at h1 h2
  simp only [searchBucketProg, searchBucketGenProg, searchBucketGenQuery,
    searchMicroChainGenProg_mk, searchOverflowGenProg_mk, microSearchFound, microSearchIdx,
    pure_bind]
  rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientResult_bind,
    memoryCost_bind_of_clientState_eq h1.1, h1.1]
  set res1 := (Memory.spec 0).clientResult s (searchMicroChainProg U V w₀ n_max h_space d)
  have hres1 := h1.2.2.2
  split_ifs at hres1 with hex1
  · rw [ite_eq_left (by rw [hres1.1] : res1.1.1.2 = 1), ite_eq_left (Or.inl hex1),
      StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_pure]
    dsimp only
    exact ⟨rfl, by have := h1.2.1; simp only [memoryCost_pure]; omega, rfl,
      hc_lt _ hres1.2.1, Or.inl hres1.2.1, hres1.2.2.1, hres1.2.2.2⟩
  · rw [ite_eq_right (by rw [hres1]; decide : res1.1.1.2 ≠ 1)]
    refine ⟨h2.1, by have := h1.2.1; have := h2.2.1; omega, ?_⟩
    have hres2 := h2.2.2.2
    split_ifs at hres2 with hex2
    · rw [ite_eq_left (Or.inr hex2)]
      exact ⟨hres2.1, hres2.2.2.1, Or.inr hres2.2.1, hres2.2.2.2.1, hres2.2.2.2.2⟩
    · rw [ite_eq_right (not_or.mpr ⟨hex1, hex2⟩)]
      exact hres2

theorem realizes_searchBucketGen :
    Realizes .exact searchBucketGenProg
      (WordEncoding.encode (α := DictParams × (((ℕ × ℕ) × ℕ) × ℕ)))
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      SearchMicroChainGenPre
      (fun _ _ => 0) := by
  have hm := realizes_searchMicroChainGen
  have ho := realizes_searchOverflowGen
  realizeDictWith [searchMicroChainGenPre_mk, lmEntryBase, lmEntryBucket,
    searchMicroChainGenProg_mk, searchOverflowGenPre_mk, SearchOverflowPre,
    searchOverflowGenProg_mk, microSearchFound, microSearchIdx, searchBucketGenQuery]
  · exact h
  · exact fits_const_of_dictEnv h.env (by decide)
  · obtain ⟨L, hchain, hc_lt⟩ := h.chain_exists
    rw [(searchMicroChainProg_spec h.env h.bucket_lt h.micro_lt h.slotStoreInv hchain hc_lt).1]
    exact ⟨h.env, h.bucket_lt, h.slotStoreInv⟩

/-- Parameter-free dictionary lookup body `queryBodyGenProg`
(`d = (dp, (((base, b), q_target), m))`):
calls `searchBucketGenProg` and, if found (`ovfSearchFound res = 1`), reads and returns `some v`
from `Values` at physical slot `res.2`, otherwise returns `none`. -/
@[expose] def queryBodyGenProg
    (d : DictParams × (((ℕ × ℕ) × ℕ) × ℕ)) : Memory.Prog (Option ℕ) := do
  let res ← searchBucketGenProg d
  let z1 ← pure 1
  if ovfSearchFound res = z1 then do
    let v ← readValGenProg (d.1, (ovfQueryBase d.2, res.2))
    pure (some v)
  else
    pure none

/-- Dictionary lookup body `queryBodyProg` (`d = (((base, b), q_target), m)`):
calls `searchBucketProg` and, if found (`ovfSearchFound res = 1`), reads and returns `some v`
from `Values` at physical slot `res.2`, otherwise returns `none`. -/
@[expose] def queryBodyProg (U V w n_max h_space : ℕ)
    (d : ((ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog (Option ℕ) :=
  queryBodyGenProg (mkDictParams U V w n_max h_space, d)

@[simp]
theorem queryBodyGenProg_mk (U V w n_max h_space : ℕ)
    (d : ((ℕ × ℕ) × ℕ) × ℕ) :
    queryBodyGenProg (mkDictParams U V w n_max h_space, d) =
      queryBodyProg U V w n_max h_space d := rfl

open Classical in
theorem queryBodyProg_spec {U V w₀ n_max h_space w : ℕ}
    {d : ((ℕ × ℕ) × ℕ) × ℕ} {s : Memory.State} {L : List ℕ}
    (henv : DictEnvGen w (mkDictParams U V w₀ n_max h_space) (ovfQueryBase d))
    (hb : ovfQueryBucket d < numBuckets n_max)
    (hm : d.2 < numMicroPerBucket n_max)
    (hinv : SlotStoreInv n_max (gmAt (ovfQueryBase d) U V w₀ n_max h_space s.mem))
    (hchain : IsDLChain n_max
      (lmHead n_max (lmAt (ovfQueryBase d) U V w₀ n_max h_space s.mem) (ovfQueryBucket d) d.2)
      (lmPrev n_max (lmAt (ovfQueryBase d) U V w₀ n_max h_space s.mem) (ovfQueryBucket d))
      (lmNext n_max (lmAt (ovfQueryBase d) U V w₀ n_max h_space s.mem) (ovfQueryBucket d)) L)
    (hc_lt : ∀ j ∈ L,
      j < bCount n_max (gmAt (ovfQueryBase d) U V w₀ n_max h_space s.mem) (ovfQueryBucket d)) :
    let gm := gmAt (ovfQueryBase d) U V w₀ n_max h_space s.mem
    let prog := queryBodyProg U V w₀ n_max h_space d
    (Memory.spec 0).clientState s prog = s ∧
    memoryCost prog s ≤
      12 + 8 * L.length + 6 * (bCount n_max gm (ovfQueryBucket d) - effBucketCap n_max) ∧
    (let res := (Memory.spec 0).clientResult s prog
     if (∃ j ∈ L, quotAt (ovfQueryBase d) U w₀ n_max h_space s.mem
           (slotOf n_max gm (ovfQueryBucket d) j) = ovfQueryQuot d) ∨
        (∃ j, effBucketCap n_max ≤ j ∧ j < bCount n_max gm (ovfQueryBucket d) ∧
          quotAt (ovfQueryBase d) U w₀ n_max h_space s.mem
            (slotOf n_max gm (ovfQueryBucket d) j) = ovfQueryQuot d) then
       ∃ j < bCount n_max gm (ovfQueryBucket d),
         quotAt (ovfQueryBase d) U w₀ n_max h_space s.mem
           (slotOf n_max gm (ovfQueryBucket d) j) = ovfQueryQuot d ∧
         res = some (valAt (ovfQueryBase d) U V w₀ n_max h_space s.mem
           (slotOf n_max gm (ovfQueryBucket d) j))
     else
       res = none) := by
  intro gm prog
  dsimp only [gm, prog, ovfQueryBase, ovfQueryBucket, ovfQueryQuot] at *
  have hsb := searchBucketProg_spec henv hb hm hinv hchain hc_lt
  dsimp only [ovfQueryBase, ovfQueryBucket, ovfQueryQuot, ovfSearchFound, ovfSearchIdx] at hsb
  simp only [queryBodyProg, queryBodyGenProg, searchBucketGenProg_mk, readValGenProg_mk,
    ovfSearchFound, ovfQueryBase, pure_bind]
  rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientResult_bind,
    memoryCost_bind_of_clientState_eq hsb.1, hsb.1]
  set res := (Memory.spec 0).clientResult s (searchBucketProg U V w₀ n_max h_space d)
  have hsb_res := hsb.2.2
  split_ifs at hsb_res with hex
  · have hphys_lt : (slotOf n_max (gmAt d.1.1.1 U V w₀ n_max h_space s.mem) d.1.1.2 res.1.2) <
        n_max := (slotOf_lt_and_injective hinv).1 d.1.1.2 hb res.1.2 hsb_res.2.1
    rw [ite_eq_left hsb_res.1, ite_eq_left hex, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientResult_bind,
      memoryCost_bind_of_clientState_eq (clientState_readValProg ..),
      clientState_readValProg, memoryCost_readValProg, hsb_res.2.2.2.2,
      clientResult_readValProg s hphys_lt, StateTransitionSpec.clientState_pure,
      StateTransitionSpec.clientResult_pure]
    exact ⟨rfl, by have := hsb.2.1; simp only [memoryCost_pure]; omega,
      res.1.2, hsb_res.2.1, hsb_res.2.2.2.1, rfl⟩
  · rw [ite_eq_right (by omega : res.1.1 ≠ 1), ite_eq_right hex,
      StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_pure]
    exact ⟨rfl, by have := hsb.2.1; simp only [memoryCost_pure]; omega, rfl⟩

theorem realizes_queryBodyGen :
    Realizes .exact queryBodyGenProg
      (WordEncoding.encode (α := DictParams × (((ℕ × ℕ) × ℕ) × ℕ)))
      (WordEncoding.encode (α := Option ℕ))
      SearchMicroChainGenPre
      (fun _ _ => 0) := by
  realizeDictWith [searchMicroChainGenPre_mk, searchBucketGenProg_mk,
    ovfSearchFound, ovfQueryBase] using
    [realizes_searchBucketGen, realizes_readValGen]
  · exact h
  · exact fits_const_of_dictEnv h.env (by decide)
  · exact h.env
  · obtain ⟨L, hchain, hc_lt⟩ := h.chain_exists
    have hspec :=
      (searchBucketProg_spec h.env h.bucket_lt h.micro_lt h.slotStoreInv hchain hc_lt).2.2
    dsimp only [ovfQueryBase, ovfQueryBucket, ovfQueryQuot, ovfSearchFound,
      ovfSearchIdx] at hspec
    split_ifs at hspec
    · rw [hspec.2.2.2.2]
      exact (slotOf_lt_and_injective h.slotStoreInv).1 d.1.1.2 h.bucket_lt _ hspec.2.1
    · omega
  · exact fits_const_of_dictEnv h.env (by decide)

end Cslib.DataStructure.Dictionary.WordRAM.Succinct
