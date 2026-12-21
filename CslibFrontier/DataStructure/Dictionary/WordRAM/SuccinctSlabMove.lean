/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctSlabPool
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.WramOmega

/-!
# Slab Promotion Loop in `Memory.Prog`

This module implements the `K`-step (`K = slabSize n_max`) slab promotion (`promoteStepProg`,
`promoteLoopProg`, and `promoteSlabProg`) in `Memory.Prog`, proves that it preserves
`SlotStoreInv`, `bCount`, and all logical `(quotAt, valAt)` entries via `slotOf`, and certifies
its Word-RAM realization via `realize` and `Realizes.iterate₀`. Slab demotion (`demoteSlabProg`)
is implemented in `CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctSlabDemote`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.promoteStepProg`: single step
  `k < slabSize n_max` of slab promotion.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.promoteLoopProg`: `K`-step iteration of
  `promoteStepProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.promoteSlabProg`: complete slab promotion
  (`promoteLoopProg` followed by `gmPushSlabProg`).
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.PromoteSlabInv`: entry invariant for
  `promoteSlabProg` (`gm (gmRIdx b) = 2 * slabSize n_max`).

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.promoteStepProg_effect`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.realizes_promoteStepGen`: single-step invariant
  preservation and `Realizes` certificate for `promoteStepProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.promoteSlabProg_effect`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.realizes_promoteSlabGen`: full-slab promotion
  invariant preservation, `O(K)` `memoryCost`, and `Realizes` certificate for `promoteSlabProg`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.Succinct

open Cslib.WordRAM Cslib.WordRAM.ExactLog Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.WordRAM Cslib.DataStructure.WordRAM.Randomized
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Finset
open Function (update_self update_of_ne)
open Cslib.DataStructure.StateTransitionSpec
  (clientState_bind clientState_pure clientResult_bind clientResult_pure)

/-! ## Section 1: Single step of slab promotion (`promoteStepProg`) -/

/-- Parameter-free single step `k < slabSize n_max` of slab promotion for
`x = ((dp, (base, b)), k)`. -/
@[expose]
def promoteStepGenProg : (DictParams × (ℕ × ℕ)) × ℕ → Memory.Prog ℕ :=
  fun ((dp, (base, b)), k) => do
  let u := dpSlabSizeSubOne dp - k
  let r_top := dpSlabSize dp + u
  let t_u ← readGMGenProg (dp, (base, dpGmTailPtrBase dp + (b * dpTailCap dp + u)))
  let t_top ← readGMGenProg (dp, (base, dpGmTailPtrBase dp + (b * dpTailCap dp + r_top)))
  let p_new ← readGMGenProg (dp, (base, 0))
  let g_u := dpNMaxSubOne dp - t_u
  let g_top := dpNMaxSubOne dp - t_top
  let g_slab := p_new * dpSlabSize dp + k
  let q_u ← readQuotGenProg (dp, (base, g_u))
  let v_u ← readValGenProg (dp, (base, g_u))
  let q_top ← readQuotGenProg (dp, (base, g_top))
  let v_top ← readValGenProg (dp, (base, g_top))
  writeQuotGenProg (dp, ((base, g_u), q_top))
  writeValGenProg (dp, ((base, g_u), v_top))
  removeLastTailItemGenProg (dp, (base, b))
  writeQuotGenProg (dp, ((base, g_slab), q_u))
  let _ ← writeValGenProg (dp, ((base, g_slab), v_u))
  pure (k + 1)

/-- One step `k < slabSize n_max` of slab promotion for `x = ((base, b), k)`:
1. Reads the payload `(q_u, v_u)` at low tail item `u = (slabSize n_max - 1) - k` and the payload
   `(q_top, v_top)` at the last tail item `r_top = slabSize n_max + u = gm (gmRIdx b) - 1`.
2. Copies `(q_top, v_top)` into tail item `u`.
3. Calls `removeLastTailItemProg (base, b)` to compact and remove tail item `r_top`.
4. Writes `(q_u, v_u)` into physical slab slot `gm 0 * slabSize n_max + k` and returns `k + 1`. -/
@[expose]
def promoteStepProg (U V w n_max h_space : ℕ) (x : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ :=
  promoteStepGenProg ((mkDictParams U V w n_max h_space, x.1), x.2)

@[simp] theorem promoteStepGenProg_mk (U V w n_max h_space : ℕ) (d1 : ℕ × ℕ) (d2 : ℕ) :
    promoteStepGenProg ((mkDictParams U V w n_max h_space, d1), d2) =
      promoteStepProg U V w n_max h_space (d1, d2) := by
  rfl

@[simp]
theorem memoryCost_promoteStepProg (U V w n_max h_space : ℕ) (x : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (promoteStepProg U V w n_max h_space x) s = 66 := by
  simp [promoteStepProg, promoteStepGenProg, succinct_param_simps, -bind_pure_comp,
    ← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, readGMGenProg_mk, readQuotGenProg_mk,
    readValGenProg_mk, writeQuotGenProg_mk, writeValGenProg_mk, removeLastTailItemGenProg_mk]

theorem one_le_memoryCost_promoteStepGenProg (x : (DictParams × (ℕ × ℕ)) × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (promoteStepGenProg x) s := by
  simp only [promoteStepGenProg, readGMGenProg, readPackedGenProg, ← PFunctor.FreeM.bind_eq_bind,
    memoryCost_bind, memoryCost_readPackedProg]
  omega

/-- Pure state invariant for step `k` (`k < slabSize n_max`) of `promoteStepProg`. -/
@[expose]
def PromoteStepInv (U V w₀ n_max h_space base b k : ℕ) (s : Memory.State) : Prop :=
  let gm := gmAt base U V w₀ n_max h_space s.mem
  b < numBuckets n_max ∧
  k < slabSize n_max ∧
  TailBijection n_max gm (fun b' => gm (gmRIdx b')) (gm 1) ∧
  SlabBijection n_max gm (fun b' => gm (gmQIdx b')) (gm 0) ∧
  gm (gmRIdx b) = 2 * slabSize n_max - k ∧
  gm 0 * slabSize n_max + k + gm 1 ≤ n_max

/-- Precondition for `promoteStepProg` in `Realizes`. -/
@[expose]
def PromoteStepPre (U V w₀ n_max h_space w base b k : ℕ) (s : Memory.State) : Prop :=
  DictEnvGen w (mkDictParams U V w₀ n_max h_space) base ∧
  PromoteStepInv U V w₀ n_max h_space base b k s ∧
  0 < bucketBits n_max

/-- Parameter-free precondition for `promoteStepGenProg`. -/
@[expose]
def PromoteStepGenPre (w : ℕ) : (DictParams × (ℕ × ℕ)) × ℕ → Memory.State → Prop :=
  fun ((dp, (base, b)), k) s =>
  DictEnvGen w dp base ∧
  PromoteStepPre (dpU dp) (dpV dp) (dpW dp) (dpNMax dp) (dpHSpace dp) w base b k s

@[simp] theorem promoteStepGenPre_mk (U V w₀ n_max h_space w : ℕ) (d1 : ℕ × ℕ) (d2 : ℕ)
    (s : Memory.State) :
    PromoteStepGenPre w ((mkDictParams U V w₀ n_max h_space, d1), d2) s ↔
      PromoteStepPre U V w₀ n_max h_space w d1.1 d1.2 d2 s :=
  ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- Array payload invariant at iteration `k ≤ slabSize n_max` of the slab-promotion loop. -/
structure PromoteArrInv {α : Type*} (n_max b : ℕ) (gm₀ : ℕ → ℕ) (arr₀ : ℕ → α)
    (k : ℕ) (gm : ℕ → ℕ) (arr : ℕ → α) : Prop where
  other_bucket : ∀ b' < numBuckets n_max, b' ≠ b → ∀ j < bCount n_max gm₀ b',
    arr (slotOf n_max gm b' j) = arr₀ (slotOf n_max gm₀ b' j)
  same_slabs : ∀ j < gm₀ (gmQIdx b) * slabSize n_max,
    arr (slotOf n_max gm b j) = arr₀ (slotOf n_max gm₀ b j)
  low_tail : ∀ u < slabSize n_max - k,
    arr (slotOf n_max gm b (gm₀ (gmQIdx b) * slabSize n_max + u)) =
      arr₀ (slotOf n_max gm₀ b (gm₀ (gmQIdx b) * slabSize n_max + u))
  high_tail : ∀ u < slabSize n_max - k,
    arr (slotOf n_max gm b (gm₀ (gmQIdx b) * slabSize n_max + (slabSize n_max + u))) =
      arr₀ (slotOf n_max gm₀ b (gm₀ (gmQIdx b) * slabSize n_max + (slabSize n_max + u)))
  shifted_tail : ∀ u, slabSize n_max - k ≤ u → u < slabSize n_max →
    arr (slotOf n_max gm b (gm₀ (gmQIdx b) * slabSize n_max + u)) =
      arr₀ (slotOf n_max gm₀ b (gm₀ (gmQIdx b) * slabSize n_max + (slabSize n_max + u)))
  new_slab : ∀ k' < k,
    arr (gm₀ 0 * slabSize n_max + k') =
      arr₀ (slotOf n_max gm₀ b (gm₀ (gmQIdx b) * slabSize n_max + (slabSize n_max - 1 - k')))

/-- Loop invariant at step `k ≤ slabSize n_max` of `promoteLoopProg`. -/
structure PromoteLoopInv (U V w₀ n_max h_space base b : ℕ) (s₀ : Memory.State)
    (k : ℕ) (s : Memory.State) : Prop where
  b_lt : b < numBuckets n_max
  k_le : k ≤ slabSize n_max
  frontier_eq : s.frontier = s₀.frontier
  mem_out : ∀ a, ¬(base + offQuot h_space ≤ a ∧
    a < base + totalSpace U V w₀ n_max h_space) → s.mem a = s₀.mem a
  lm_eq : lmAt base U V w₀ n_max h_space s.mem = lmAt base U V w₀ n_max h_space s₀.mem
  tail_bij : TailBijection n_max (gmAt base U V w₀ n_max h_space s.mem)
    (fun b' => gmAt base U V w₀ n_max h_space s.mem (gmRIdx b'))
    (gmAt base U V w₀ n_max h_space s.mem 1)
  slab_bij : SlabBijection n_max (gmAt base U V w₀ n_max h_space s.mem)
    (fun b' => gmAt base U V w₀ n_max h_space s.mem (gmQIdx b'))
    (gmAt base U V w₀ n_max h_space s.mem 0)
  gm0_eq : gmAt base U V w₀ n_max h_space s.mem 0 = gmAt base U V w₀ n_max h_space s₀.mem 0
  gm1_eq : gmAt base U V w₀ n_max h_space s.mem 1 + k = gmAt base U V w₀ n_max h_space s₀.mem 1
  rb_eq : gmAt base U V w₀ n_max h_space s.mem (gmRIdx b) = 2 * slabSize n_max - k
  r_other : ∀ b' < numBuckets n_max, b' ≠ b →
    gmAt base U V w₀ n_max h_space s.mem (gmRIdx b') =
      gmAt base U V w₀ n_max h_space s₀.mem (gmRIdx b')
  q_eq : ∀ b' < numBuckets n_max,
    gmAt base U V w₀ n_max h_space s.mem (gmQIdx b') =
      gmAt base U V w₀ n_max h_space s₀.mem (gmQIdx b')
  tot_le : gmAt base U V w₀ n_max h_space s.mem 0 * slabSize n_max + k +
    gmAt base U V w₀ n_max h_space s.mem 1 ≤ n_max
  quot_inv : PromoteArrInv n_max b (gmAt base U V w₀ n_max h_space s₀.mem)
    (quotAt base U w₀ n_max h_space s₀.mem) k
    (gmAt base U V w₀ n_max h_space s.mem) (quotAt base U w₀ n_max h_space s.mem)
  val_inv : PromoteArrInv n_max b (gmAt base U V w₀ n_max h_space s₀.mem)
    (valAt base U V w₀ n_max h_space s₀.mem) k
    (gmAt base U V w₀ n_max h_space s.mem) (valAt base U V w₀ n_max h_space s.mem)

/-- Parameter-free wrapper for `iterate promoteStepGenProg` with signature
`(((dp, (base, b)), k), m) → Memory.Prog ℕ` matching `Realizes.iterate₀`. -/
def promoteLoopGenProg : ((DictParams × (ℕ × ℕ)) × ℕ) × ℕ → Memory.Prog ℕ := fun ((ctx, k), m) =>
  iterate promoteStepGenProg ctx m k

/-- Wrapper for `iterate (promoteStepProg U V w n_max h_space)` with signature
`(((base, b), k), m) → Memory.Prog ℕ` matching `Realizes.iterate₀`. -/
@[expose]
def promoteLoopProg (U V w n_max h_space : ℕ) : ((ℕ × ℕ) × ℕ) × ℕ → Memory.Prog ℕ :=
  fun ((ctx, k), m) => iterate (promoteStepProg U V w n_max h_space) ctx m k

/-- Parameter-free `Memory.Prog` operation promoting `K = slabSize n_max` tail items of bucket
`b = d.2.2` at `base = d.2.1` into a new full slab. -/
@[expose]
def promoteSlabGenProg (d : DictParams × (ℕ × ℕ)) : Memory.Prog Unit := do
  let _ ← promoteLoopGenProg ((d, 0), dpSlabSize d.1)
  gmPushSlabProg ((dpToGmParams d.1, dictReadBase d), dictReadIdx d)

/-- `Memory.Prog` operation promoting `K = slabSize n_max` tail items of bucket `b = d.2` at
`base = d.1` (`gm (gmRIdx b) = 2 * K`) into a new full slab via `promoteLoopProg` followed by
`gmPushSlabProg`. -/
@[expose]
def promoteSlabProg (U V w n_max h_space : ℕ) (d : ℕ × ℕ) : Memory.Prog Unit :=
  promoteSlabGenProg (mkDictParams U V w n_max h_space, d)

/-- Pure entry invariant for `promoteSlabProg`. -/
@[expose]
def PromoteSlabInv (U V w₀ n_max h_space base b : ℕ) (s : Memory.State) : Prop :=
  let gm := gmAt base U V w₀ n_max h_space s.mem
  b < numBuckets n_max ∧
  TailBijection n_max gm (fun b' => gm (gmRIdx b')) (gm 1) ∧
  SlabBijection n_max gm (fun b' => gm (gmQIdx b')) (gm 0) ∧
  gm (gmRIdx b) = 2 * slabSize n_max ∧
  (∀ b' < numBuckets n_max, b' ≠ b →
    gm (gmRIdx b') < tailCapPerBucket n_max ∧
    (0 < gm (gmQIdx b') → 1 ≤ gm (gmRIdx b'))) ∧
  gm 0 * slabSize n_max + gm 1 ≤ n_max

/-- Precondition for `promoteSlabProg` in `Realizes`. -/
@[expose]
def PromoteSlabPre (U V w₀ n_max h_space w base b : ℕ) (s : Memory.State) : Prop :=
  DictEnvGen w (mkDictParams U V w₀ n_max h_space) base ∧
  PromoteSlabInv U V w₀ n_max h_space base b s ∧
  0 < bucketBits n_max

/-- Parameter-free precondition for `promoteSlabGenProg`. -/
@[expose]
def PromoteSlabGenPre (w : ℕ) : DictParams × (ℕ × ℕ) → Memory.State → Prop :=
  fun (dp, (base, b)) s =>
  DictEnvGen w dp base ∧
  PromoteSlabPre (dpU dp) (dpV dp) (dpW dp) (dpNMax dp) (dpHSpace dp) w base b s

/-- Index and capacity bounds for one step of slab promotion, shared by
`promoteStepProg_effect` and `promoteStep_bounds`. -/
private theorem promoteStep_index_bounds {U V w n_max h_space base b k : ℕ}
    {s : Memory.State} (hb_pos : 0 < bucketBits n_max)
    (hpre : PromoteStepInv U V w n_max h_space base b k s) :
    let gm := gmAt base U V w n_max h_space s.mem
    let u := (slabSize n_max - 1) - k
    let r_top := slabSize n_max + u
    let t_u := gm (gmTailPtrIdx n_max b u)
    let t_top := gm (gmTailPtrIdx n_max b r_top)
    r_top < tailCapPerBucket n_max ∧
    gmTailPtrIdx n_max b u < globalMetaLen n_max ∧
    gmTailPtrIdx n_max b r_top < globalMetaLen n_max ∧
    0 < globalMetaLen n_max ∧
    t_u ≤ n_max - 1 ∧
    t_top ≤ n_max - 1 ∧
    (n_max - 1) - t_u < n_max ∧
    (n_max - 1) - t_top < n_max ∧
    gm 0 * slabSize n_max + k < n_max ∧
    1 ≤ gm (gmRIdx b) ∧
    k + 1 ≤ max n_max 1 := by
  rcases hpre with ⟨hb, hk_lt, htail, -, hrb_eq, htot⟩
  have hTcap : tailCapPerBucket n_max = 2 * slabSize n_max := by
    simp only [tailCapPerBucket, Nat.ne_of_gt hb_pos, ↓reduceIte]
  have := slabSize_pos n_max
  have := r_le_ntails_of_tailBijection htail hb
  have := htail.ptr_lt b hb (slabSize n_max - 1 - k) (by omega)
  have := htail.ptr_lt b hb (slabSize n_max + (slabSize n_max - 1 - k)) (by omega)
  exact ⟨by omega, gmTailPtrIdx_lt hb_pos hb (by omega), gmTailPtrIdx_lt hb_pos hb (by omega),
    by wram_omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Under `PromoteStepInv U V w n_max h_space base b k s` (`k < slabSize n_max`,
`gm (gmRIdx b) = 2 * slabSize n_max - k`), `promoteStepProg` returns `k + 1` in `memoryCost = 66`
(`memoryCost_promoteStepProg`). It preserves `frontier`, `lmAt`, and memory outside
`[base + offQuot h_space, base + totalSpace U V w n_max h_space)`. It moves tail item
`u = (slabSize n_max - 1) - k` of bucket `b` to physical slab slot `gm 0 * slabSize n_max + k`,
compacts the last tail item `r_top = slabSize n_max + u` into `u`, and updates `gmAt` to
`gmRemoveTail n_max gm b`. -/
theorem promoteStepProg_effect {U V w n_max h_space base b k : ℕ}
    (hw : 0 < w) (hb_pos : 0 < bucketBits n_max)
    (s : Memory.State)
    (hpre : PromoteStepInv U V w n_max h_space base b k s) :
    let gm := gmAt base U V w n_max h_space s.mem
    let qA := quotAt base U w n_max h_space s.mem
    let vA := valAt base U V w n_max h_space s.mem
    let u := (slabSize n_max - 1) - k
    let r_top := slabSize n_max + u
    let g_u := (n_max - 1) - gm (gmTailPtrIdx n_max b u)
    let g_top := (n_max - 1) - gm (gmTailPtrIdx n_max b r_top)
    let g_del := (n_max - 1) - gm (gmTailPtrIdx n_max b (gm (gmRIdx b) - 1))
    let g_last := (n_max - 1) - (gm 1 - 1)
    let g_slab := gm 0 * slabSize n_max + k
    let s' := (Memory.spec 0).clientState s
      (promoteStepProg U V w n_max h_space ((base, b), k))
    (Memory.spec 0).clientResult s
      (promoteStepProg U V w n_max h_space ((base, b), k)) = k + 1 ∧
    s'.frontier = s.frontier ∧
    (∀ a, ¬(base + offQuot h_space ≤ a ∧
        a < base + totalSpace U V w n_max h_space) → s'.mem a = s.mem a) ∧
    quotAt base U w n_max h_space s'.mem =
      Function.update
        (Function.update (Function.update qA g_u (qA g_top))
          g_del (Function.update qA g_u (qA g_top) g_last))
        g_slab (qA g_u) ∧
    valAt base U V w n_max h_space s'.mem =
      Function.update
        (Function.update (Function.update vA g_u (vA g_top))
          g_del (Function.update vA g_u (vA g_top) g_last))
        g_slab (vA g_u) ∧
    lmAt base U V w n_max h_space s'.mem = lmAt base U V w n_max h_space s.mem ∧
    gmAt base U V w n_max h_space s'.mem = gmRemoveTail n_max gm b := by
  intro gm qA vA u r_top g_u g_top g_del g_last g_slab s'
  obtain ⟨-, hptr_u_lt, hptr_top_lt, h0_lt, -, -, hgu_lt, hgtop_lt, hgslab_lt, hr_pos, -⟩ :=
    promoteStep_index_bounds hb_pos hpre
  rcases hpre with ⟨hb, -, htail, -, -, -⟩
  set s₁ := (Memory.spec 0).clientState s
    (writeQuotProg U w n_max h_space ((base, g_u), qA g_top))
  have hq1 := @writeQuotProg_effect U V _ _ h_space base g_u (qA g_top) hw hgu_lt (quotAt_lt ..) s
  set s₂ := (Memory.spec 0).clientState s₁
    (writeValProg U V w n_max h_space ((base, g_u), vA g_top))
  have hv1 := @writeValProg_effect U V _ _ h_space base g_u (vA g_top) hw hgu_lt (valAt_lt ..) s₁
  have hgm2 : gmAt base U V w n_max h_space s₂.mem = gm := hv1.2.2.2.2.2.trans hq1.2.2.2.2.2
  set s₃ := (Memory.spec 0).clientState s₂ (removeLastTailItemProg U V w n_max h_space (base, b))
  have hrem := @removeLastTailItemProg_effect U V _ _ h_space base b hw hb_pos hb s₂
    (by rwa [hgm2]) (by rwa [hgm2])
  set s₄ := (Memory.spec 0).clientState s₃
    (writeQuotProg U w n_max h_space ((base, g_slab), qA g_u))
  have hq2 := @writeQuotProg_effect U V _ _ h_space base g_slab (qA g_u) hw hgslab_lt
    (quotAt_lt ..) s₃
  have hv2 := @writeValProg_effect U V _ _ h_space base g_slab (vA g_u) hw hgslab_lt
    (valAt_lt ..) s₄
  refine ⟨by simp only [promoteStepProg, promoteStepGenProg, clientResult_bind, clientResult_pure],
    ?_⟩
  have hs' : s' = (Memory.spec 0).clientState s₄
      (writeValProg U V w n_max h_space ((base, g_slab), vA g_u)) := by
    dsimp only [gmTailPtrIdx, gmTailPtrFlatIdx] at hptr_u_lt hptr_top_lt hgu_lt hgtop_lt
    simp only [s', promoteStepProg, promoteStepGenProg, succinct_param_simps, readGMGenProg_mk,
      readQuotGenProg_mk, readValGenProg_mk, writeQuotGenProg_mk, writeValGenProg_mk,
      removeLastTailItemGenProg_mk, StateTransitionSpec.clientState_bind, clientState_readGMProg,
      clientState_readQuotProg, clientState_readValProg, clientState_pure]
    rw [clientResult_readGMProg s hptr_u_lt, clientResult_readGMProg s hptr_top_lt,
      clientResult_readGMProg s h0_lt, clientResult_readQuotProg s hgu_lt,
      clientResult_readQuotProg s hgtop_lt, clientResult_readValProg s hgu_lt,
      clientResult_readValProg s hgtop_lt]
    rfl
  rw [hs']
  exact ⟨by rw [hv2.1, hq2.1, hrem.1, hv1.1, hq1.1],
    fun a ha => by rw [hv2.2.1 a (by wram_omega [ha]), hq2.2.1 a (by wram_omega [ha]),
      hrem.2.1 a ha, hv1.2.1 a (by wram_omega [ha]), hq1.2.1 a (by wram_omega [ha])],
    by rw [hv2.2.2.1, hq2.2.2.1, hrem.2.2.1, hgm2, hv1.2.2.1, hq1.2.2.1],
    by rw [hv2.2.2.2.1, hq2.2.2.2.1, hrem.2.2.2.1, hgm2, hv1.2.2.2.1, hq1.2.2.2.1],
    by rw [hv2.2.2.2.2.1, hq2.2.2.2.2.1, hrem.2.2.2.2.1, hv1.2.2.2.2.1, hq1.2.2.2.2.1],
    by rw [hv2.2.2.2.2.2, hq2.2.2.2.2.2, hrem.2.2.2.2.2, hgm2]⟩

/-- Bounds for the reads and writes of `promoteStepProg`, stated on the results of its reads,
together with the precondition of its `removeLastTailItemProg` call; shared by
`realizes_promoteStepGen` and `validProg_promoteStep`. -/
theorem promoteStep_bounds {U V w₀ n_max h_space base b k : ℕ}
    {s : Memory.State} (hw : 0 < w₀)
    (h : PromoteStepInv U V w₀ n_max h_space base b k s ∧ 0 < bucketBits n_max) :
    let u := (slabSize n_max - 1) - k
    let r_top := slabSize n_max + u
    let ptr_u_idx := gmTailPtrBase n_max + (b * tailCapPerBucket n_max + u)
    let ptr_top_idx := gmTailPtrBase n_max + (b * tailCapPerBucket n_max + r_top)
    let t_u := (Memory.spec 0).clientResult s (readGMProg U V w₀ n_max h_space (base, ptr_u_idx))
    let s1 := (Memory.spec 0).clientState s (readGMProg U V w₀ n_max h_space (base, ptr_u_idx))
    let t_top := (Memory.spec 0).clientResult s1
      (readGMProg U V w₀ n_max h_space (base, ptr_top_idx))
    let s2 := (Memory.spec 0).clientState s1
      (readGMProg U V w₀ n_max h_space (base, ptr_top_idx))
    let p_new := (Memory.spec 0).clientResult s2 (readGMProg U V w₀ n_max h_space (base, 0))
    let g_u := (n_max - 1) - t_u
    let g_top := (n_max - 1) - t_top
    let g_slab := p_new * slabSize n_max + k
    let q_top := (Memory.spec 0).clientResult s (readQuotProg U w₀ n_max h_space (base, g_top))
    let v_top := (Memory.spec 0).clientResult s (readValProg U V w₀ n_max h_space (base, g_top))
    let s_wq := (Memory.spec 0).clientState s
      (writeQuotProg U w₀ n_max h_space ((base, g_u), q_top))
    let s_wv := (Memory.spec 0).clientState s_wq
      (writeValProg U V w₀ n_max h_space ((base, g_u), v_top))
    k ≤ slabSize n_max - 1 ∧
    r_top ≤ tailCapPerBucket n_max ∧
    ptr_u_idx < globalMetaLen n_max ∧
    ptr_top_idx < globalMetaLen n_max ∧
    0 < globalMetaLen n_max ∧
    t_u ≤ n_max - 1 ∧
    t_top ≤ n_max - 1 ∧
    g_u < n_max ∧
    g_top < n_max ∧
    g_slab < n_max ∧
    TailBijection n_max (gmAt base U V w₀ n_max h_space s_wv.mem)
      (fun b' => gmAt base U V w₀ n_max h_space s_wv.mem (gmRIdx b'))
      (gmAt base U V w₀ n_max h_space s_wv.mem 1) ∧
    1 ≤ gmAt base U V w₀ n_max h_space s_wv.mem (gmRIdx b) ∧
    k + 1 ≤ max n_max 1 := by
  obtain ⟨hr_top_cap, hptr_u_lt, hptr_top_lt, h0_lt, htu_le, httop_le, hgu_lt, hgtop_lt,
    hgslab_lt, hr_pos, hk1⟩ := promoteStep_index_bounds h.2 h.1
  dsimp only [gmTailPtrIdx, gmTailPtrFlatIdx]
    at hptr_u_lt hptr_top_lt htu_le httop_le hgu_lt hgtop_lt
  simp only [clientState_readGMProg, clientResult_readGMProg s hptr_u_lt,
    clientResult_readGMProg s hptr_top_lt, clientResult_readGMProg s h0_lt]
  obtain ⟨-, -, -, -, -, hg1⟩ := @writeQuotProg_effect U V _ _ h_space base _ _ hw hgu_lt
    ((clientResult_readQuotProg s hgtop_lt).trans_lt (quotAt_lt ..)) s
  obtain ⟨-, -, -, -, -, hg2⟩ := @writeValProg_effect U V _ _ h_space base _ _ hw hgu_lt
    ((clientResult_readValProg s hgtop_lt).trans_lt (valAt_lt ..)) _
  have hgm_wv := hg2.trans hg1
  exact ⟨Nat.le_sub_one_of_lt h.1.2.1, hr_top_cap.le, hptr_u_lt, hptr_top_lt, h0_lt, htu_le,
    httop_le, hgu_lt, hgtop_lt, hgslab_lt, hgm_wv.symm ▸ h.1.2.2.1, hgm_wv.symm ▸ hr_pos, hk1⟩

theorem realizes_promoteStepGen :
    Realizes .exact promoteStepGenProg
      (WordEncoding.encode (α := (DictParams × (ℕ × ℕ)) × ℕ)) (WordEncoding.encode (α := ℕ))
      PromoteStepGenPre
      (fun _ _ => 0) := by
  realizeDictWith [promoteStepGenPre_mk, removeLastTailItemGenPre_mk] using
    [realizes_readGMGen, realizes_readQuotGen, realizes_writeQuotGen, realizes_readValGen,
      realizes_writeValGen, realizes_removeLastTailItemGen] cases ⟨⟨dp, base, b⟩, k⟩ from h.1
  all_goals
    obtain ⟨hdict, hinv, hbp⟩ := h
    obtain ⟨hk, -, hpu, hpt, h0, htu, httop, hgu, hgtop, hgslab, htail', hr1, hk1⟩ :=
      promoteStep_bounds hw ⟨hinv, hbp⟩
    first | dictSide | exact ⟨hdict, htail', hinv.1, hr1, hbp⟩
          | exact fits_of_le_max_n_one hdict (hgslab.le.trans (le_max_left n_max 1))
          | exact fits_of_le_max_n_one hdict hk1

/-! ## Section 2: `PromoteArrInv`, `PromoteLoopInv`, and `promoteSlabProg` -/

theorem promoteArrInv_zero {α : Type*} (n_max b : ℕ) (gm₀ : ℕ → ℕ) (arr₀ : ℕ → α) :
    PromoteArrInv n_max b gm₀ arr₀ 0 gm₀ arr₀ := by
  refine ⟨fun _ _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun u h1 h2 => by omega, fun k' hk' => by omega⟩

private theorem slotOf_tail_add {n_max b' q r : ℕ} {gm : ℕ → ℕ}
    (hb0 : bucketBits n_max ≠ 0) (hq : gm (gmQIdx b') = q) :
    slotOf n_max gm b' (q * slabSize n_max + r) = n_max - 1 - gm (gmTailPtrIdx n_max b' r) := by
  simp only [slotOf, hb0, hq, show ¬(q * slabSize n_max + r < q * slabSize n_max) by omega,
    ↓reduceIte, Nat.add_sub_cancel_left]

private theorem slotOf_slab_lt_nslabs_mul {n_max b' j : ℕ} {gm : ℕ → ℕ}
    (hb0 : bucketBits n_max ≠ 0) (hb' : b' < numBuckets n_max)
    (hslab : SlabBijection n_max gm (fun c => gm (gmQIdx c)) (gm 0))
    (hj : j < gm (gmQIdx b') * slabSize n_max) :
    slotOf n_max gm b' j < gm 0 * slabSize n_max := by
  simp only [slotOf, hb0, hj, ↓reduceIte]
  have := hslab.ptr_lt b' hb' (j / slabSize n_max) (by stride_omega [slabSize_pos n_max])
  stride_omega [slabSize_pos n_max]

theorem promoteArrInv_step {α : Type*} {n_max b k : ℕ} {gm₀ gm : ℕ → ℕ} {arr₀ arr : ℕ → α}
    (hb_pos : 0 < bucketBits n_max) (hb : b < numBuckets n_max) (hk : k < slabSize n_max)
    (htail : TailBijection n_max gm (fun b' => gm (gmRIdx b')) (gm 1))
    (hslab : SlabBijection n_max gm (fun b' => gm (gmQIdx b')) (gm 0))
    (h0 : gm 0 = gm₀ 0)
    (hq : ∀ b' < numBuckets n_max, gm (gmQIdx b') = gm₀ (gmQIdx b'))
    (hr_other : ∀ b' < numBuckets n_max, b' ≠ b → gm (gmRIdx b') = gm₀ (gmRIdx b'))
    (hr_b : gm (gmRIdx b) = 2 * slabSize n_max - k)
    (htot : gm 0 * slabSize n_max + k + gm 1 ≤ n_max)
    (harr : PromoteArrInv n_max b gm₀ arr₀ k gm arr) :
    let u := (slabSize n_max - 1) - k
    let r_top := slabSize n_max + u
    let g_u := (n_max - 1) - gm (gmTailPtrIdx n_max b u)
    let g_top := (n_max - 1) - gm (gmTailPtrIdx n_max b r_top)
    let g_del := (n_max - 1) - gm (gmTailPtrIdx n_max b (gm (gmRIdx b) - 1))
    let g_last := (n_max - 1) - (gm 1 - 1)
    let g_slab := gm 0 * slabSize n_max + k
    let arr₁ := Function.update arr g_u (arr g_top)
    let arr₂ := Function.update arr₁ g_del (arr₁ g_last)
    let arr₃ := Function.update arr₂ g_slab (arr g_u)
    PromoteArrInv n_max b gm₀ arr₀ (k + 1) (gmRemoveTail n_max gm b) arr₃ := by
  intro u r_top g_u g_top g_del g_last g_slab arr₁ arr₂ arr₃
  have hb0 : bucketBits n_max ≠ 0 := by omega
  have hr_pos : 1 ≤ gm (gmRIdx b) := by omega
  obtain ⟨h0', h1', hrb', hro', hq', -⟩ := gmRemoveTail_preserves_nonTail hb hr_pos htail
  obtain ⟨hupd, hlow⟩ := update_slotOf_gmRemoveTail arr₁ hb_pos hb hr_pos htail hslab (by omega)
  have htail' := tailBijection_gmRemoveTail hb hr_pos htail
  have hsl := (slabBijection_gmRemoveTail hb hr_pos htail hslab).2
  set gm' := gmRemoveTail n_max gm b
  have htu_lt_gm1 := htail.ptr_lt b hb u (by omega)
  have hgu : g_u = _ := (slotOf_tail_add hb0 (hq b hb)).symm
  have h3 {b' j} (hb' : b' < numBuckets n_max) (hj : j < bCount n_max gm' b') :
      arr₃ (slotOf n_max gm' b' j) = arr₁ (slotOf n_max gm b' j) :=
    (update_of_ne (by
      simp only [bCount, hb0, hb', ↓reduceIte] at hj
      by_cases hs : j < gm' (gmQIdx b') * slabSize n_max
      · exact Nat.ne_of_lt ((h0' ▸ slotOf_slab_lt_nslabs_mul hb0 hb' hsl hs).trans_le (by omega))
      · have := htail'.ptr_lt b' hb' (j - gm' (gmQIdx b') * slabSize n_max) (by omega)
        simp only [slotOf, hb0, hs, ↓reduceIte, g_slab, h1'] at this ⊢; omega) ..).trans
      (hupd b' hb' j hj)
  have hbc : bCount n_max gm' b = gm₀ (gmQIdx b) * slabSize n_max + (2 * slabSize n_max - k - 1) :=
    by simp only [bCount, hb0, hb, ↓reduceIte, hq' b hb, hrb', hq b hb, hr_b]
  have ha {b' j} (hb' : b' < numBuckets n_max) (hj : j < bCount n_max gm' b')
      (hne : b' ≠ b ∨ j ≠ gm₀ (gmQIdx b) * slabSize n_max + u) :
      arr₃ (slotOf n_max gm' b' j) = arr (slotOf n_max gm b' j) :=
    (h3 hb' hj).trans (update_of_ne (fun heq => by
      simp only [bCount, hb0, hb', ↓reduceIte, hq' b' hb'] at hj
      by_cases hs : j < gm (gmQIdx b') * slabSize n_max
      · exact absurd heq (Nat.ne_of_lt
          ((slotOf_slab_lt_nslabs_mul hb0 hb' hslab hs).trans_le (by omega)))
      · simp only [slotOf, hb0, hs, ↓reduceIte, g_u] at heq
        set r' := j - gm (gmQIdx b') * slabSize n_max
        have hr' : r' < gm (gmRIdx b') := lt_of_lt_of_le (by omega)
          (if h : b' = b then h ▸ hrb'.le.trans (Nat.sub_le _ _) else (hro' b' hb' h).le)
        have := htail.ptr_lt b' hb' r' hr'
        have hown := (htail.owner_ptr b' hb' r' hr').symm.trans
          ((by omega : gm (gmTailPtrIdx n_max b' r') = gm (gmTailPtrIdx n_max b u)) ▸
            htail.owner_ptr b hb u (by omega))
        obtain ⟨rfl, hr_eq⟩ := flat_descriptor_inj (hr'.trans_le (htail.r_le b' hb'))
          ((by omega : u < gm (gmRIdx b)).trans_le (htail.r_le b hb)) hown
        simp only [r', hq b' hb'] at hs hr_eq; omega) ..)
  refine ⟨fun b' hb' hne j hj => (ha hb' (by
      simpa only [bCount, hb0, hb', ↓reduceIte, hq' b' hb', hro' b' hb' hne, hq b' hb',
        hr_other b' hb' hne] using hj) (Or.inl hne)).trans (harr.other_bucket b' hb' hne j hj),
    fun j hj => (ha hb (by omega) (Or.inr (by omega))).trans (harr.same_slabs j hj),
    fun u' hu' => (ha hb (by omega) (Or.inr (by omega))).trans (harr.low_tail u' (by omega)),
    fun u' hu' => (ha hb (by omega) (Or.inr (by omega))).trans (harr.high_tail u' (by omega)),
    fun u' hu'_ge hu'_lt => if heq : u' = u then heq ▸ (h3 hb (by omega)).trans (by
        simpa only [arr₁, ← hgu, update_self, g_top, r_top, ← slotOf_tail_add hb0 (hq b hb)]
          using harr.high_tail u (by omega))
      else (ha hb (by omega) (Or.inr (by omega))).trans (harr.shifted_tail u' (by omega) hu'_lt),
    fun k' hk' => if heq : k' = k then heq ▸ by
        simpa only [arr₃, g_slab, h0, update_self, hgu] using harr.low_tail u (by omega)
      else by
        dsimp only [arr₃, arr₂]
        rw [update_of_ne (by simp only [g_slab, h0]; omega), hlow _ (by simp only [← h0]; omega)]
        dsimp only [arr₁]
        rw [update_of_ne (by simp only [g_u, ← h0]; omega)]
        exact harr.new_slab k' (by omega)⟩

theorem promoteStepInv_of_loopInv {U V w₀ n_max h_space base b k : ℕ} {s₀ s : Memory.State}
    (hinv : PromoteLoopInv U V w₀ n_max h_space base b s₀ k s) (hk : k < slabSize n_max) :
    PromoteStepInv U V w₀ n_max h_space base b k s :=
  ⟨hinv.b_lt, hk, hinv.tail_bij, hinv.slab_bij, hinv.rb_eq, hinv.tot_le⟩

theorem promoteLoopInv_step {U V w₀ n_max h_space base b k : ℕ} {s₀ s : Memory.State}
    (hw : 0 < w₀) (hb_pos : 0 < bucketBits n_max)
    (hinv : PromoteLoopInv U V w₀ n_max h_space base b s₀ k s) (hk : k < slabSize n_max) :
    let s' := (Memory.spec 0).clientState s
      (promoteStepProg U V w₀ n_max h_space ((base, b), k))
    (Memory.spec 0).clientResult s
      (promoteStepProg U V w₀ n_max h_space ((base, b), k)) = k + 1 ∧
    PromoteLoopInv U V w₀ n_max h_space base b s₀ (k + 1) s' := by
  obtain ⟨hres, hf, hout, hq, hv, hl, hgm⟩ :=
    promoteStepProg_effect hw hb_pos s (promoteStepInv_of_loopInv hinv hk)
  have hr_pos : 1 ≤ gmAt base U V w₀ n_max h_space s.mem (gmRIdx b) := hinv.rb_eq ▸ by omega
  obtain ⟨h0, h1, hr, hro, hq', -⟩ := gmRemoveTail_preserves_nonTail hinv.b_lt hr_pos hinv.tail_bij
  have := r_le_ntails_of_tailBijection hinv.tail_bij hinv.b_lt
  have harr_step {arr₀ arr : ℕ → ℕ} :=
    promoteArrInv_step (arr₀ := arr₀) (arr := arr) hb_pos hinv.b_lt hk
      hinv.tail_bij hinv.slab_bij hinv.gm0_eq hinv.q_eq hinv.r_other hinv.rb_eq hinv.tot_le
  exact ⟨hres, ⟨hinv.b_lt, by omega, hf.trans hinv.frontier_eq,
    fun a ha => (hout a ha).trans (hinv.mem_out a ha),
    hl.trans hinv.lm_eq, hgm.symm ▸ tailBijection_gmRemoveTail hinv.b_lt hr_pos hinv.tail_bij,
    hgm.symm ▸ (slabBijection_gmRemoveTail hinv.b_lt hr_pos hinv.tail_bij hinv.slab_bij).2,
    by simp only [hgm, h0, hinv.gm0_eq], by simp only [hgm, h1]; grind [hinv.gm1_eq],
    by simp only [hgm, hr, hinv.rb_eq]; omega,
    fun b' hb' hne => by simp only [hgm, hro b' hb' hne, hinv.r_other b' hb' hne],
    fun b' hb' => by simp only [hgm, hq' b' hb', hinv.q_eq b' hb'],
    by simp only [hgm, h0, h1]; grind [hinv.tot_le],
    hgm.symm ▸ hq.symm ▸ harr_step hinv.quot_inv, hgm.symm ▸ hv.symm ▸ harr_step hinv.val_inv⟩⟩

theorem iterate_promoteStepProg_spec {U V w₀ n_max h_space w base b : ℕ} {s₀ : Memory.State}
    (hw : 0 < w₀) (hb_pos : 0 < bucketBits n_max) :
    ∀ m k (s : Memory.State),
      k + m ≤ slabSize n_max →
      PromoteLoopInv U V w₀ n_max h_space base b s₀ k s →
      PromoteLoopInv U V w₀ n_max h_space base b s₀ (k + m)
        ((Memory.spec 0).clientState s
          (iterate (promoteStepProg U V w₀ n_max h_space) (base, b) m k)) ∧
      memoryCost (iterate (promoteStepProg U V w₀ n_max h_space) (base, b) m k) s = 66 * m ∧
      (DictEnvGen w (mkDictParams U V w₀ n_max h_space) base →
        iterationSafe (promoteStepProg U V w₀ n_max h_space)
          (fun w ((base, b), k) s => PromoteStepPre U V w₀ n_max h_space w base b k s)
          w (base, b) m k s) := by
  intro m
  induction m with
  | zero => exact fun _ _ _ hinv => ⟨hinv, rfl, fun _ => trivial⟩
  | succ m ih =>
    intro k s hkm hinv
    obtain ⟨hres, hinv'⟩ := promoteLoopInv_step hw hb_pos hinv (by omega)
    obtain ⟨hfinal, hcost, hsafe⟩ := ih (k + 1) _ (by omega) hinv'
    exact ⟨by
        simpa only [iterate, clientState_bind, hres, Nat.add_succ, ← Nat.succ_add] using hfinal,
      by simp only [iterate, ← PFunctor.FreeM.bind_eq_bind, memoryCost_bind,
        memoryCost_promoteStepProg, hres, hcost]; omega,
      fun hdenv => by
        simpa only [iterationSafe, hres] using
          ⟨⟨hdenv, promoteStepInv_of_loopInv hinv (by omega), hb_pos⟩, hsafe hdenv⟩⟩

@[simp] theorem iterate_promoteStepGenProg_mk (U V w n_max h_space : ℕ)
    (d : ℕ × ℕ) (m k : ℕ) :
    iterate promoteStepGenProg (mkDictParams U V w n_max h_space, d) m k =
      iterate (promoteStepProg U V w n_max h_space) d m k :=
  iterate_congr (fun a => promoteStepGenProg_mk U V w n_max h_space d a) m k

@[simp] theorem promoteLoopGenProg_mk (U V w n_max h_space : ℕ)
    (d1 : ℕ × ℕ) (d2 d3 : ℕ) :
    promoteLoopGenProg (((mkDictParams U V w n_max h_space, d1), d2), d3) =
      promoteLoopProg U V w n_max h_space ((d1, d2), d3) :=
  iterate_promoteStepGenProg_mk U V w n_max h_space d1 d3 d2

@[simp] theorem iterationSafe_promoteStepGenProg_mk (U V w₀ n_max h_space w : ℕ)
    (d : ℕ × ℕ) (m k : ℕ) (s : Memory.State) :
    iterationSafe promoteStepGenProg PromoteStepGenPre w
        (mkDictParams U V w₀ n_max h_space, d) m k s ↔
      iterationSafe (promoteStepProg U V w₀ n_max h_space)
        (fun w ((base, b), k) s => PromoteStepPre U V w₀ n_max h_space w base b k s)
        w d m k s :=
  iterationSafe_congr (fun a => promoteStepGenProg_mk U V w₀ n_max h_space d a)
    (fun a t => promoteStepGenPre_mk U V w₀ n_max h_space w d a t) m k s

theorem realizes_promoteLoopGen :
    Realizes .exact promoteLoopGenProg
      (WordEncoding.encode (α := ((DictParams × (ℕ × ℕ)) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w ((ctx, k), m) s =>
        iterationSafe promoteStepGenProg PromoteStepGenPre w ctx m k s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ (WordEncoding.encode (α := DictParams × (ℕ × ℕ)))
    (WordEncoding.encode (α := ℕ))
    realizes_promoteStepGen
    one_le_memoryCost_promoteStepGenProg

@[simp] theorem promoteSlabGenProg_mk (U V w n_max h_space : ℕ) (d : ℕ × ℕ) :
    promoteSlabGenProg (mkDictParams U V w n_max h_space, d) =
      promoteSlabProg U V w n_max h_space d := by
  rfl

@[simp] theorem promoteSlabGenPre_mk (U V w₀ n_max h_space w : ℕ) (d : ℕ × ℕ) (s : Memory.State) :
    PromoteSlabGenPre w (mkDictParams U V w₀ n_max h_space, d) s ↔
      PromoteSlabPre U V w₀ n_max h_space w d.1 d.2 s :=
  ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

theorem promoteLoopInv_zero {U V w₀ n_max h_space base b : ℕ} {s₀ : Memory.State}
    (hpre : PromoteSlabInv U V w₀ n_max h_space base b s₀) :
    PromoteLoopInv U V w₀ n_max h_space base b s₀ 0 s₀ := by
  rcases hpre with ⟨hb, htail, hslab, hrb, _, htot⟩
  refine ⟨hb, Nat.zero_le _, rfl, fun _ _ => rfl, rfl, htail, hslab, rfl,
    Nat.add_zero _, by omega, fun _ _ _ => rfl, fun _ _ => rfl, by omega,
    promoteArrInv_zero _ _ _ _, promoteArrInv_zero _ _ _ _⟩

theorem slotOf_gmPushSlab_preserve {α : Type*} {n_max b : ℕ} {gm₀ gm : ℕ → ℕ} {arr₀ arr : ℕ → α}
    (hb_pos : 0 < bucketBits n_max) (hb : b < numBuckets n_max)
    (htail : TailBijection n_max gm (fun b' => gm (gmRIdx b')) (gm 1))
    (hslab : SlabBijection n_max gm (fun b' => gm (gmQIdx b')) (gm 0))
    (h0 : gm 0 = gm₀ 0)
    (hq : ∀ b' < numBuckets n_max, gm (gmQIdx b') = gm₀ (gmQIdx b'))
    (hr_other : ∀ b' < numBuckets n_max, b' ≠ b → gm (gmRIdx b') = gm₀ (gmRIdx b'))
    (hr_b : gm (gmRIdx b) = slabSize n_max)
    (_hr0_b : gm₀ (gmRIdx b) = 2 * slabSize n_max)
    (htot : (gm 0 + 1) * slabSize n_max + gm 1 ≤ n_max)
    (harr : PromoteArrInv n_max b gm₀ arr₀ (slabSize n_max) gm arr) :
    ∀ b' < numBuckets n_max, ∀ j < bCount n_max (gmPushSlab n_max gm b) b',
      arr (slotOf n_max (gmPushSlab n_max gm b) b' j) = arr₀ (slotOf n_max gm₀ b' j) := by
  have hb0 : bucketBits n_max ≠ 0 := by omega
  have hK_pos := slabSize_pos n_max
  have hf := gmPushSlab_fields gm hb
  have hp_lt := nslabs_lt_maxFullSlabs_of_mul_le hb_pos (Nat.le_of_add_right_le htot)
  have hptr := (slabBijection_gmPushSlab hb hp_lt hslab).1
  set gm' := gmPushSlab n_max gm b
  have htail_ptr {b' r : ℕ} (hb' : b' < numBuckets n_max) (hr : r < tailCapPerBucket n_max) :=
    have := mul_tailCapPerBucket_add_lt_maxTailItems hb' hr
    hf.2.2.2.1 (gmTailPtrIdx n_max b' r) (by wram_omega) (by wram_omega)
  have hq_push {b' : ℕ} (hb' : b' < numBuckets n_max) :
      gm' (gmQIdx b') = if b' = b then gm₀ (gmQIdx b) + 1 else gm₀ (gmQIdx b') := by
    grind [hf.2.2.2.2.1 b' hb', hq b' hb']
  intro b' hb' j hj
  simp only [bCount, hb0, hb', ↓reduceIte, hq_push hb', hf.2.2.1 b' hb'] at hj
  by_cases hbeq : b' = b
  · subst b'
    simp only [↓reduceIte, hr_b] at hj
    conv_lhs => simp only [slotOf, hb0, ↓reduceIte, hq_push hb]
    split_ifs with hj_slab
    · by_cases hj_old : j < gm₀ (gmQIdx b) * slabSize n_max
      · have hne_q : j / slabSize n_max ≠ gm (gmQIdx b) := by simp only [hq b hb]; stride_omega
        have hj_div : j / slabSize n_max < gm' (gmQIdx b) := by
          simp only [hq_push hb, ↓reduceIte]; exact Nat.div_lt_of_lt_mul (Nat.mul_comm .. ▸ hj_slab)
        rw [hptr b hb _ hj_div, ite_eq_right (fun h => hne_q h.2), ← harr.same_slabs j hj_old]
        simp only [slotOf, hb0, hq b hb, hj_old, ↓reduceIte]
      · have hj_div : j / slabSize n_max < gm' (gmQIdx b) := by
          simp only [hq_push hb, ↓reduceIte]; exact Nat.div_lt_of_lt_mul (Nat.mul_comm .. ▸ hj_slab)
        rw [hptr b hb _ hj_div, ite_eq_left ⟨rfl, by simp only [hq b hb]; stride_omega⟩, h0,
          harr.new_slab (slabSize n_max - 1 - j % slabSize n_max) (by stride_omega)]
        exact congrArg (fun x => arr₀ (slotOf n_max gm₀ b x)) (by stride_omega)
    · rw [htail_ptr hb (by simp only [tailCapPerBucket, hb0, ↓reduceIte]; omega),
        ← slotOf_tail_add hb0 (hq b hb), harr.shifted_tail _ (by omega) (by omega)]
      exact congrArg (fun x => arr₀ (slotOf n_max gm₀ b x)) (by stride_omega)
  · simp only [hbeq, ↓reduceIte, hr_other b' hb' hbeq] at hj
    rw [← harr.other_bucket b' hb' hbeq j (by simpa only [bCount, hb0, hb', ↓reduceIte] using hj)]
    congr 1
    simp only [slotOf, hb0, ↓reduceIte, hq_push hb', hbeq, hq b' hb']
    split_ifs with hj_slab
    · have hj_div : j / slabSize n_max < gm' (gmQIdx b') := by
        simp only [hq_push hb', hbeq, ↓reduceIte]
        exact Nat.div_lt_of_lt_mul (Nat.mul_comm .. ▸ hj_slab)
      rw [hptr b' hb' _ hj_div, ite_eq_right (fun h => hbeq h.1)]
    · rw [htail_ptr hb'
        (lt_of_lt_of_le (by simp only [hr_other b' hb' hbeq]; omega) (htail.r_le b' hb'))]

/-- Under `PromoteSlabInv U V w n_max h_space base b s` (`gm (gmRIdx b) = 2 * slabSize n_max`),
`promoteSlabProg` runs in `memoryCost ≤ 66 * slabSize n_max + 38` and preserves `frontier`, `lmAt`,
and memory outside `[base + offQuot h_space, base + totalSpace U V w n_max h_space)`. It restores
`SlotStoreInv n_max gm'` with `gm' (gmQIdx b) = gm₀ (gmQIdx b) + 1`,
`gm' (gmRIdx b) = slabSize n_max`, and unchanged `(gmQIdx b', gmRIdx b')` for `b' ≠ b`. It also
preserves `bCount` and every logical `(quotAt, valAt)` entry at `slotOf` across all buckets. -/
theorem promoteSlabProg_effect {U V w n_max h_space base b : ℕ}
    (hw : 0 < w) (hb_pos : 0 < bucketBits n_max)
    (s : Memory.State)
    (hpre : PromoteSlabInv U V w n_max h_space base b s) :
    let gm₀ := gmAt base U V w n_max h_space s.mem
    let s' := (Memory.spec 0).clientState s (promoteSlabProg U V w n_max h_space (base, b))
    let gm' := gmAt base U V w n_max h_space s'.mem
    s'.frontier = s.frontier ∧
    (∀ a, ¬(base + offQuot h_space ≤ a ∧
        a < base + totalSpace U V w n_max h_space) → s'.mem a = s.mem a) ∧
    lmAt base U V w n_max h_space s'.mem = lmAt base U V w n_max h_space s.mem ∧
    SlotStoreInv n_max gm' ∧
    gm' (gmQIdx b) = gm₀ (gmQIdx b) + 1 ∧
    gm' (gmRIdx b) = slabSize n_max ∧
    (∀ b' < numBuckets n_max, b' ≠ b →
      gm' (gmQIdx b') = gm₀ (gmQIdx b') ∧ gm' (gmRIdx b') = gm₀ (gmRIdx b')) ∧
    (∀ b' < numBuckets n_max, bCount n_max gm' b' = bCount n_max gm₀ b') ∧
    (∀ b' < numBuckets n_max, ∀ j < bCount n_max gm' b',
      quotAt base U w n_max h_space s'.mem (slotOf n_max gm' b' j) =
        quotAt base U w n_max h_space s.mem (slotOf n_max gm₀ b' j) ∧
      valAt base U V w n_max h_space s'.mem (slotOf n_max gm' b' j) =
        valAt base U V w n_max h_space s.mem (slotOf n_max gm₀ b' j)) ∧
    memoryCost (promoteSlabProg U V w n_max h_space (base, b)) s ≤
      66 * slabSize n_max + 38 := by
  intro gm₀ s' gm'
  have hb := hpre.1
  have hb0 : bucketBits n_max ≠ 0 := by omega
  have hK_pos := slabSize_pos n_max
  obtain ⟨hloopK, hcost_loop, -⟩ := iterate_promoteStepProg_spec (w := w) hw hb_pos
    (slabSize n_max) 0 s (by omega) (promoteLoopInv_zero hpre)
  rw [Nat.zero_add] at hloopK
  generalize hs₁ : (Memory.spec 0).clientState s
    (iterate (promoteStepProg U V w n_max h_space) (base, b) (slabSize n_max) 0) = s₁ at hloopK
  let gm₁ := gmAt base U V w n_max h_space s₁.mem
  let gp := mkGmParams w n_max (offGM U V w n_max h_space)
  have htot_push : (gm₁ 0 + 1) * slabSize n_max + gm₁ 1 ≤ n_max := by stride_omega [hloopK.tot_le]
  have hp_lt1 := nslabs_lt_maxFullSlabs_of_mul_le hb_pos (Nat.le_of_add_right_le htot_push)
  obtain ⟨hfr_push, hgm_push⟩ := gmPushSlabProg_effect (off := offGM U V w n_max h_space)
    hw hb_pos hb s₁ hloopK.slab_bij hp_lt1
  have he_push := hfr_push.toGmFrame.effect hw hgm_push
  have hst : s' = (Memory.spec 0).clientState s₁ (gmPushSlabProg ((gp, base), b)) := by
    simp only [s', gp, promoteSlabProg, promoteSlabGenProg, succinct_param_simps,
      promoteLoopGenProg_mk, promoteLoopProg, clientState_bind, hs₁]
  have hgm'_eq : gm' = gmPushSlab n_max gm₁ b :=
    (congrArg (gmAt base U V w n_max h_space ∘ Memory.State.mem) hst).trans he_push.2.2.2.2.2
  obtain ⟨hf0, hf1, hfr, -, hfq, -⟩ := gmPushSlab_fields gm₁ hb
  have hgm_at := congrFun hgm'_eq
  have hqb : gm' (gmQIdx b) = gm₀ (gmQIdx b) + 1 := by
    simp only [hgm_at, hfq b hb, ↓reduceIte, gm₁, gm₀, hloopK.q_eq b hb]
  have hrb : gm' (gmRIdx b) = slabSize n_max := by
    simp only [hgm_at, hfr b hb, gm₁, hloopK.rb_eq]; omega
  have hother b' (hb' : b' < numBuckets n_max) (hne : b' ≠ b) :
      gm' (gmQIdx b') = gm₀ (gmQIdx b') ∧ gm' (gmRIdx b') = gm₀ (gmRIdx b') :=
    ⟨(hgm_at _).trans ((hfq b' hb').trans ((ite_eq_right hne).trans (hloopK.q_eq b' hb'))),
     (hgm_at _).trans ((hfr b' hb').trans (hloopK.r_other b' hb' hne))⟩
  have hpres_arr {arr₀ arr : ℕ → ℕ} := slotOf_gmPushSlab_preserve (arr₀ := arr₀) (arr := arr)
    hb_pos hb hloopK.tail_bij hloopK.slab_bij hloopK.gm0_eq hloopK.q_eq hloopK.r_other
    (by grind [hloopK.rb_eq]) hpre.2.2.2.1 htot_push
  exact ⟨by rw [hst, he_push.1, hloopK.frontier_eq],
    fun a ha => by rw [hst, he_push.2.1 a (by wram_omega [ha]), hloopK.mem_out a ha],
    by rw [hst, he_push.2.2.2.2.1, hloopK.lm_eq],
    ⟨fun _ => by omega, fun _ => hgm'_eq ▸ tailBijection_gmPushSlab hb hloopK.tail_bij,
      fun _ => hgm'_eq ▸ (slabBijection_gmPushSlab hb hp_lt1 hloopK.slab_bij).2,
      fun _ b' hb' => if hbeq : b' = b then hbeq ▸ by
          simp only [hrb, tailCapPerBucket, hb0, ↓reduceIte]; omega
        else by grind [hpre.2.2.2.2.1 b' hb' hbeq, hother b' hb' hbeq],
      by simpa only [hgm'_eq, hf0, hf1] using fun _ => htot_push⟩,
    hqb, hrb, hother,
    fun b' hb' => by
      simp only [bCount, hb0, hb', ↓reduceIte]
      exact if hbeq : b' = b then hbeq ▸ by simp only [hqb, hrb, gm₀, hpre.2.2.2.1]; stride_omega
        else by grind [hother b' hb' hbeq],
    fun b' hb' j hj => by
      rw [hst, he_push.2.2.1, he_push.2.2.2.1, hgm'_eq]
      exact ⟨hpres_arr hloopK.quot_inv b' hb' j (hgm'_eq ▸ hj),
        hpres_arr hloopK.val_inv b' hb' j (hgm'_eq ▸ hj)⟩,
    by
      have := memoryCost_gmPushSlabProg_le ((mkGmParams w n_max (offGM U V w n_max h_space),
        base), b) s₁
      simp only [promoteSlabProg, promoteSlabGenProg, succinct_param_simps,
        promoteLoopGenProg_mk, promoteLoopProg, ← PFunctor.FreeM.bind_eq_bind,
        memoryCost_bind, hcost_loop, hs₁]; omega⟩

theorem realizes_promoteSlabGen :
    Realizes .exact promoteSlabGenProg
      (WordEncoding.encode (α := DictParams × (ℕ × ℕ))) (WordEncoding.encode (α := Unit))
      PromoteSlabGenPre
      (fun _ _ => 0) := by
  realizeDictWith [promoteSlabGenPre_mk, iterationSafe_promoteStepGenProg_mk, promoteLoopGenProg_mk]
    using [realizes_promoteLoopGen, realizesBounded_gmPushSlab.toRealizes]
  · exact (iterate_promoteStepProg_spec hw h.2.2 (slabSize n_max) 0 s (by omega)
      (promoteLoopInv_zero h.2.1)).2.2 h.1
  · rcases d with ⟨base, b⟩
    have hloopK := (iterate_promoteStepProg_spec (w := w) hw h.2.2 (slabSize n_max) 0 s (by omega)
      (promoteLoopInv_zero h.2.1)).1
    rw [Nat.zero_add] at hloopK
    refine ⟨h.1.toGmEnv, hloopK.slab_bij, h.2.1.1, nslabs_lt_maxFullSlabs_of_mul_le h.2.2 ?_, h.2.2⟩
    have htot := hloopK.tot_le
    simp only [succinct_param_simps, gmSliceAt_dict_eq, promoteLoopProg] at htot ⊢; stride_omega

end Cslib.DataStructure.Dictionary.WordRAM.Succinct
