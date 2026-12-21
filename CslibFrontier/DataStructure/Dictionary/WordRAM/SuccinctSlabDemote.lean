/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctSlabMove
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.WramOmega

/-!
# `Memory.Prog` Slab Demotion Loop (`demoteStepProg`, `demoteLoopProg`, `demoteSlabProg`)

This module implements the `K = slabSize n_max`-step slab-demotion loop for the fixed-capacity
succinct dictionary using `Memory.Prog`, `iterate`, and the `realize` tactic (`Realizes.iterate₀`).
When a bucket `b` has `gm (gmRIdx b) = 0` tail items and `1 ≤ gm (gmQIdx b)` full slabs after
removing its last tail item, `demoteSlabProg` moves the `K` items from the top slab
`p_del = gm (gmSlabTopIdx b)` into the tail of bucket `b`, compacts the physical slab pool by
copying the `K` items of `p_last = gm 0 - 1` into `p_del`, and pops the top slab descriptor via
`gmPopSlabProg`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.demoteStepProg`: single step `k < slabSize n_max`
  of slab demotion.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.demoteLoopProg`: `K`-step iteration of
  `demoteStepProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.demoteSlabProg`: complete slab demotion
  (`demoteLoopProg` followed by `gmPopSlabProg`).
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.DemoteSlabInv`: entry invariant for
  `demoteSlabProg` (`gm (gmRIdx b) = 0 ∧ 0 < gm (gmQIdx b)`).

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.demoteStepProg_effect`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.realizes_demoteStepGen`: single-step invariant
  preservation and `Realizes` certificate for `demoteStepProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.demoteSlabProg_effect`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.realizes_demoteSlabGen`: full-slab demotion
  invariant preservation, `O(K)` `memoryCost`, and `Realizes` certificate for `demoteSlabProg`.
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
open Cslib.DataStructure.StateTransitionSpec
  (clientState_bind clientState_pure clientResult_bind clientResult_pure)

/-! ## Section 1: Single step `demoteStepProg` -/

/-- Parameter-free single step `k < slabSize n_max` of slab demotion for
`x = ((dp, (base, b)), k)`. -/
@[expose]
def demoteStepGenProg : (DictParams × (ℕ × ℕ)) × ℕ → Memory.Prog ℕ := fun ((dp, (base, b)), k) => do
  let u := dpSlabSizeSubOne dp - k
  let p_del ← readGMGenProg (dp, (base, 4 + 3 * b + 2))
  let n_slabs ← readGMGenProg (dp, (base, 0))
  let p_last := n_slabs - 1
  let g_del := p_del * dpSlabSize dp + u
  let g_last := p_last * dpSlabSize dp + u
  let q_del ← readQuotGenProg (dp, (base, g_del))
  let v_del ← readValGenProg (dp, (base, g_del))
  let q_last ← readQuotGenProg (dp, (base, g_last))
  let v_last ← readValGenProg (dp, (base, g_last))
  let t_new ← appendTailItemGenProg (dp, (base, b))
  let g_tail := dpNMaxSubOne dp - t_new
  writeQuotGenProg (dp, ((base, g_del), q_last))
  writeValGenProg (dp, ((base, g_del), v_last))
  writeQuotGenProg (dp, ((base, g_tail), q_del))
  let _ ← writeValGenProg (dp, ((base, g_tail), v_del))
  pure (k + 1)

/-- One iteration (`0 ≤ k < slabSize n_max`) of the slab-demotion loop for bucket `b = x.1.2`
at `base = x.1.1` with loop index `k = x.2`.
For `u = (slabSize n_max - 1) - k`, `p_del = gm (gmSlabTopIdx b)`, and `p_last = gm 0 - 1`:
1. Reads `(q_del, v_del)` at `g_del = p_del * slabSize n_max + u` and `(q_last, v_last)` at
   `g_last = p_last * slabSize n_max + u`.
2. Appends a new tail item `t_new = gm 1` to bucket `b` (`g_tail = (n_max - 1) - t_new`).
3. Writes `(q_last, v_last)` to `g_del` first, and `(q_del, v_del)` to `g_tail` second,
   then returns `k + 1`. -/
@[expose]
def demoteStepProg (U V w n_max h_space : ℕ) (x : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ :=
  demoteStepGenProg ((mkDictParams U V w n_max h_space, x.1), x.2)

@[simp] theorem demoteStepGenProg_mk (U V w n_max h_space : ℕ) (d1 : ℕ × ℕ) (d2 : ℕ) :
    demoteStepGenProg ((mkDictParams U V w n_max h_space, d1), d2) =
      demoteStepProg U V w n_max h_space (d1, d2) := by
  rfl

@[simp]
theorem memoryCost_demoteStepProg (U V w n_max h_space : ℕ) (x : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (demoteStepProg U V w n_max h_space x) s = 48 := by
  simp [demoteStepProg, demoteStepGenProg, succinct_param_simps, -bind_pure_comp,
    ← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, readGMGenProg_mk, readQuotGenProg_mk,
    readValGenProg_mk, writeQuotGenProg_mk, writeValGenProg_mk, appendTailItemGenProg_mk]

theorem one_le_memoryCost_demoteStepGenProg (x : (DictParams × (ℕ × ℕ)) × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (demoteStepGenProg x) s := by
  simp only [demoteStepGenProg, readGMGenProg, readPackedGenProg, ← PFunctor.FreeM.bind_eq_bind,
    memoryCost_bind, memoryCost_readPackedProg]
  omega

/-- Pure state invariant for step `k` (`k < slabSize n_max`) of `demoteStepProg`. -/
@[expose]
def DemoteStepInv (U V w₀ n_max h_space base b k : ℕ) (s : Memory.State) : Prop :=
  let gm := gmAt base U V w₀ n_max h_space s.mem
  b < numBuckets n_max ∧
  k < slabSize n_max ∧
  TailBijection n_max gm (fun b' => gm (gmRIdx b')) (gm 1) ∧
  SlabBijection n_max gm (fun b' => gm (gmQIdx b')) (gm 0) ∧
  gm (gmRIdx b) = k ∧
  1 ≤ gm (gmQIdx b) ∧
  (gm 0 - 1) * slabSize n_max + (slabSize n_max - k) + gm 1 ≤ n_max

/-- Precondition for `demoteStepProg` in `Realizes`. -/
@[expose]
def DemoteStepPre (U V w₀ n_max h_space w base b k : ℕ) (s : Memory.State) : Prop :=
  DictEnvGen w (mkDictParams U V w₀ n_max h_space) base ∧
  DemoteStepInv U V w₀ n_max h_space base b k s ∧
  0 < bucketBits n_max

/-- Parameter-free precondition for `demoteStepGenProg`. -/
@[expose]
def DemoteStepGenPre (w : ℕ) : (DictParams × (ℕ × ℕ)) × ℕ → Memory.State → Prop :=
  fun ((dp, (base, b)), k) s =>
  DictEnvGen w dp base ∧
  DemoteStepPre (dpU dp) (dpV dp) (dpW dp) (dpNMax dp) (dpHSpace dp) w base b k s

@[simp] theorem demoteStepGenPre_mk (U V w₀ n_max h_space w : ℕ) (d1 : ℕ × ℕ) (d2 : ℕ)
    (s : Memory.State) :
    DemoteStepGenPre w ((mkDictParams U V w₀ n_max h_space, d1), d2) s ↔
      DemoteStepPre U V w₀ n_max h_space w d1.1 d1.2 d2 s :=
  ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- Index and capacity bounds for one step of slab demotion, shared by `demoteStep_bounds` and
`demoteStepProg_effect`. -/
private theorem demoteStep_index_bounds {U V w n_max h_space base b k : ℕ} {s : Memory.State}
    (hb_pos : 0 < bucketBits n_max) (hpre : DemoteStepInv U V w n_max h_space base b k s) :
    let gm := gmAt base U V w n_max h_space s.mem
    let u := (slabSize n_max - 1) - k
    4 + 3 * b + 2 < globalMetaLen n_max ∧ 0 < globalMetaLen n_max ∧
    gm (gmRIdx b) < tailCapPerBucket n_max ∧ 1 ≤ gm 0 ∧
    gm (gmSlabTopIdx b) * slabSize n_max + u < n_max ∧
    (gm 0 - 1) * slabSize n_max + u < n_max ∧
    gm 1 ≤ n_max - 1 ∧ (n_max - 1) - gm 1 < n_max ∧ k + 1 ≤ max n_max 1 := by
  rcases hpre with ⟨hb, hk, -, hslab, hrb, hqb_pos, htot⟩
  have hK_pos := slabSize_pos n_max
  have hK_le := slabSize_le_max_n_one n_max
  have hp_del_lt := hslab.top_lt hb (by omega)
  exact ⟨gmSlabTopIdx_lt hb_pos hb, by wram_omega,
    by simp only [tailCapPerBucket, Nat.ne_of_gt hb_pos, ↓reduceIte, hrb]; omega,
    by omega, by stride_omega, by omega, by omega, by omega, by omega⟩

/-- Bounds for the reads and writes of `demoteStepProg`, stated on the results of its reads,
together with the precondition (apart from `DictEnvGen`) of its `appendTailItemProg` call; shared
by `realizes_demoteStepGen` and `validProg_demoteStep`. -/
theorem demoteStep_bounds {U V w₀ n_max h_space base b k : ℕ}
    {s : Memory.State}
    (hw : 0 < w₀)
    (h : DemoteStepInv U V w₀ n_max h_space base b k s ∧ 0 < bucketBits n_max) :
    let u := (slabSize n_max - 1) - k
    let e_pdel := (Memory.spec 0).clientResult s
      (readGMProg U V w₀ n_max h_space (base, 4 + 3 * b + 2))
    let s1 := (Memory.spec 0).clientState s
      (readGMProg U V w₀ n_max h_space (base, 4 + 3 * b + 2))
    let e_nslabs := (Memory.spec 0).clientResult s1
      (readGMProg U V w₀ n_max h_space (base, 0))
    let s2 := (Memory.spec 0).clientState s1
      (readGMProg U V w₀ n_max h_space (base, 0))
    let e_plast := e_nslabs - 1
    let g_del := e_pdel * slabSize n_max + u
    let g_last := e_plast * slabSize n_max + u
    let s3 := (Memory.spec 0).clientState s2
      (readQuotProg U w₀ n_max h_space (base, g_del))
    let s4 := (Memory.spec 0).clientState s3
      (readValProg U V w₀ n_max h_space (base, g_del))
    let s5 := (Memory.spec 0).clientState s4
      (readQuotProg U w₀ n_max h_space (base, g_last))
    let s6 := (Memory.spec 0).clientState s5
      (readValProg U V w₀ n_max h_space (base, g_last))
    let e_tnew := (Memory.spec 0).clientResult s6
      (appendTailItemProg U V w₀ n_max h_space (base, b))
    let g_tail := (n_max - 1) - e_tnew
    k ≤ slabSize n_max - 1 ∧
    4 + 3 * b + 2 < globalMetaLen n_max ∧
    0 < globalMetaLen n_max ∧
    1 ≤ e_nslabs ∧
    g_del < n_max ∧
    g_last < n_max ∧
    (TailBijection n_max (gmAt base U V w₀ n_max h_space s6.mem)
        (fun b' => gmAt base U V w₀ n_max h_space s6.mem (gmRIdx b'))
        (gmAt base U V w₀ n_max h_space s6.mem 1) ∧
      b < numBuckets n_max ∧
      gmAt base U V w₀ n_max h_space s6.mem (gmRIdx b) < tailCapPerBucket n_max ∧
      0 < bucketBits n_max) ∧
    e_tnew ≤ n_max - 1 ∧
    g_tail < n_max ∧
    k + 1 ≤ max n_max 1 := by
  obtain ⟨htop_lt, h0_lt, hr_cap, h0_pos, hg_del, hg_last, ht_le, hg_tail, hk1⟩ :=
    demoteStep_index_bounds h.2 h.1
  rcases h with ⟨⟨hb, hk, htail, -⟩, hb_pos⟩
  have hetnew :=
    (@appendTailItemProg_effect U V _ _ h_space base b hw hb_pos hb s htail hr_cap).1
  simp only [clientState_readGMProg, clientState_readQuotProg, clientState_readValProg,
    clientResult_readGMProg s htop_lt, clientResult_readGMProg s h0_lt, hetnew]
  exact ⟨by omega, htop_lt, h0_lt, h0_pos, hg_del, hg_last, ⟨htail, hb, hr_cap, hb_pos⟩,
    ht_le, hg_tail, hk1⟩

/-- Under `DemoteStepInv U V w n_max h_space base b k s` (`k < slabSize n_max`,
`gm (gmRIdx b) = k`, `1 ≤ gm (gmQIdx b)`), `demoteStepProg` returns `k + 1` in `memoryCost = 48`
(`memoryCost_demoteStepProg`). It preserves `frontier`, `lmAt`, and memory outside
`[base + offQuot h_space, base + totalSpace U V w n_max h_space)`. It copies entry
`u = (slabSize n_max - 1) - k` of the last full slab `p_last = gm 0 - 1` into `p_del =
gm (gmSlabTopIdx b)`, moves the old entry of `p_del` into the new tail slot
`g_tail = (n_max - 1) - gm 1`, and updates `gmAt` to `gmAppendTail n_max gm b`. -/
theorem demoteStepProg_effect {U V w n_max h_space base b k : ℕ}
    (hw : 0 < w) (hb_pos : 0 < bucketBits n_max)
    (s : Memory.State)
    (hpre : DemoteStepInv U V w n_max h_space base b k s) :
    let gm := gmAt base U V w n_max h_space s.mem
    let qA := quotAt base U w n_max h_space s.mem
    let vA := valAt base U V w n_max h_space s.mem
    let u := (slabSize n_max - 1) - k
    let p_del := gm (gmSlabTopIdx b)
    let p_last := gm 0 - 1
    let g_del := p_del * slabSize n_max + u
    let g_last := p_last * slabSize n_max + u
    let g_tail := (n_max - 1) - gm 1
    let s' := (Memory.spec 0).clientState s
      (demoteStepProg U V w n_max h_space ((base, b), k))
    (Memory.spec 0).clientResult s
      (demoteStepProg U V w n_max h_space ((base, b), k)) = k + 1 ∧
    s'.frontier = s.frontier ∧
    (∀ a, ¬(base + offQuot h_space ≤ a ∧
        a < base + totalSpace U V w n_max h_space) → s'.mem a = s.mem a) ∧
    quotAt base U w n_max h_space s'.mem =
      Function.update (Function.update qA g_del (qA g_last)) g_tail (qA g_del) ∧
    valAt base U V w n_max h_space s'.mem =
      Function.update (Function.update vA g_del (vA g_last)) g_tail (vA g_del) ∧
    lmAt base U V w n_max h_space s'.mem = lmAt base U V w n_max h_space s.mem ∧
    gmAt base U V w n_max h_space s'.mem = gmAppendTail n_max gm b := by
  intro gm qA vA u p_del p_last g_del g_last g_tail s'
  obtain ⟨htop_lt, h0_lt, hr_cap, -, hg_del, hg_last, -, hg_tail, -⟩ :=
    demoteStep_index_bounds hb_pos hpre
  rcases hpre with ⟨hb, -, htail, -⟩
  set s₁ := (Memory.spec 0).clientState s (appendTailItemProg U V w n_max h_space (base, b))
  have happ := @appendTailItemProg_effect U V _ _ h_space base b hw hb_pos hb s htail hr_cap
  set s₂ := (Memory.spec 0).clientState s₁
    (writeQuotProg U w n_max h_space ((base, g_del), qA g_last))
  have hq1 := @writeQuotProg_effect U V _ _ h_space base g_del (qA g_last) hw hg_del
    (quotAt_lt ..) s₁
  set s₃ := (Memory.spec 0).clientState s₂
    (writeValProg U V w n_max h_space ((base, g_del), vA g_last))
  have hv1 := @writeValProg_effect U V _ _ h_space base g_del (vA g_last) hw hg_del
    (valAt_lt ..) s₂
  set s₄ := (Memory.spec 0).clientState s₃
    (writeQuotProg U w n_max h_space ((base, g_tail), qA g_del))
  have hq2 := @writeQuotProg_effect U V _ _ h_space base g_tail (qA g_del) hw hg_tail
    (quotAt_lt ..) s₃
  have hv2 := @writeValProg_effect U V _ _ h_space base g_tail (vA g_del) hw hg_tail
    (valAt_lt ..) s₄
  refine ⟨by simp only [demoteStepProg, demoteStepGenProg, clientResult_bind, clientResult_pure],
    ?_⟩
  have hs' : s' = (Memory.spec 0).clientState s₄
      (writeValProg U V w n_max h_space ((base, g_tail), vA g_del)) := by
    dsimp only [gmSlabTopIdx] at htop_lt hg_del hg_last
    simp only [s', demoteStepProg, demoteStepGenProg, succinct_param_simps, readGMGenProg_mk,
      readQuotGenProg_mk, readValGenProg_mk, writeQuotGenProg_mk, writeValGenProg_mk,
      appendTailItemGenProg_mk, StateTransitionSpec.clientState_bind, clientState_readGMProg,
      clientState_readQuotProg, clientState_readValProg, clientState_pure]
    rw [clientResult_readGMProg s htop_lt, clientResult_readGMProg s h0_lt,
      clientResult_readQuotProg s hg_del, clientResult_readQuotProg s hg_last,
      clientResult_readValProg s hg_del, clientResult_readValProg s hg_last, happ.1]
    rfl
  rw [hs']
  exact ⟨by rw [hv2.1, hq2.1, hv1.1, hq1.1, happ.2.1],
    fun a ha => by rw [hv2.2.1 a (by wram_omega [ha]), hq2.2.1 a (by wram_omega [ha]),
      hv1.2.1 a (by wram_omega [ha]), hq1.2.1 a (by wram_omega [ha]),
      happ.2.2.1 a (by wram_omega [ha])],
    by rw [hv2.2.2.1, hq2.2.2.1, hv1.2.2.1, hq1.2.2.1, happ.2.2.2.1],
    by rw [hv2.2.2.2.1, hq2.2.2.2.1, hv1.2.2.2.1, hq1.2.2.2.1, happ.2.2.2.2.1],
    by rw [hv2.2.2.2.2.1, hq2.2.2.2.2.1, hv1.2.2.2.2.1, hq1.2.2.2.2.1, happ.2.2.2.2.2.1],
    by rw [hv2.2.2.2.2.2, hq2.2.2.2.2.2, hv1.2.2.2.2.2, hq1.2.2.2.2.2, happ.2.2.2.2.2.2]⟩

theorem realizes_demoteStepGen :
    Realizes .exact demoteStepGenProg
      (WordEncoding.encode (α := (DictParams × (ℕ × ℕ)) × ℕ)) (WordEncoding.encode (α := ℕ))
      DemoteStepGenPre
      (fun _ _ => 0) := by
  realizeDictWith [demoteStepGenPre_mk, appendTailItemGenPre_mk, appendTailItemGenProg_mk] using
    [realizes_readGMGen, realizes_readQuotGen, realizes_writeQuotGen, realizes_readValGen,
      realizes_writeValGen, realizes_appendTailItemGen] cases ⟨⟨dp, d1⟩, d2⟩ from h.1
  all_goals
    obtain ⟨hk_le, htop_lt, h0_lt, hnslabs, hgdel, hglast, happ, htnew, hgtail, hk1_le⟩ :=
      demoteStep_bounds hw h.2
    first | exact h.1 | dictSide | exact ⟨h.1, happ⟩
          | exact fits_of_le_globalMetaLen h.1 h.2.2 htop_lt.le
          | exact fits_of_le_max_n_one h.1 (hgdel.le.trans (le_max_left n_max 1))
          | exact fits_of_le_max_n_one h.1 (hglast.le.trans (le_max_left n_max 1))
          | exact fits_of_le_max_n_one h.1 hk1_le

/-! ## Section 2: `DemoteArrInv`, `DemoteLoopInv`, and `demoteSlabProg` -/

/-- Array payload invariant at iteration `k ≤ slabSize n_max` of the slab-demotion loop. -/
structure DemoteArrInv {α : Type*} (n_max b : ℕ) (gm₀ : ℕ → ℕ) (arr₀ : ℕ → α)
    (k : ℕ) (gm : ℕ → ℕ) (arr : ℕ → α) : Prop where
  other_slabs : ∀ p < gm₀ 0 - 1, p ≠ gm₀ (gmSlabTopIdx b) → ∀ u < slabSize n_max,
    arr (p * slabSize n_max + u) = arr₀ (p * slabSize n_max + u)
  other_tails : ∀ t < gm₀ 1,
    arr ((n_max - 1) - t) = arr₀ ((n_max - 1) - t)
  rem_del : ∀ u < slabSize n_max - k,
    arr (gm₀ (gmSlabTopIdx b) * slabSize n_max + u) =
      arr₀ (gm₀ (gmSlabTopIdx b) * slabSize n_max + u)
  rem_last : ∀ u < slabSize n_max - k,
    arr ((gm₀ 0 - 1) * slabSize n_max + u) = arr₀ ((gm₀ 0 - 1) * slabSize n_max + u)
  moved_last : gm₀ (gmSlabTopIdx b) < gm₀ 0 - 1 →
    ∀ u, slabSize n_max - k ≤ u → u < slabSize n_max →
      arr (gm₀ (gmSlabTopIdx b) * slabSize n_max + u) =
        arr₀ ((gm₀ 0 - 1) * slabSize n_max + u)
  demoted_tail : ∀ r < k,
    arr ((n_max - 1) - gm (gmTailPtrIdx n_max b r)) =
      arr₀ (gm₀ (gmSlabTopIdx b) * slabSize n_max + (slabSize n_max - 1 - r))

theorem demoteArrInv_zero {α : Type*} (n_max b : ℕ) (gm₀ : ℕ → ℕ) (arr₀ : ℕ → α) :
    DemoteArrInv n_max b gm₀ arr₀ 0 gm₀ arr₀ := by
  refine ⟨fun _ _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ u h1 h2 => by omega, fun r hr => by omega⟩

theorem demoteArrInv_step {α : Type*} {n_max b k : ℕ} {gm₀ gm : ℕ → ℕ} {arr₀ arr : ℕ → α}
    (hb_pos : 0 < bucketBits n_max) (hb : b < numBuckets n_max)
    (hk : k < slabSize n_max)
    (htail : TailBijection n_max gm (fun b' => gm (gmRIdx b')) (gm 1))
    (hslab : SlabBijection n_max gm (fun b' => gm (gmQIdx b')) (gm 0))
    (h0 : gm 0 = gm₀ 0)
    (h1_ge : gm₀ 1 ≤ gm 1)
    (htop_b : gm (gmSlabTopIdx b) = gm₀ (gmSlabTopIdx b))
    (hr_b : gm (gmRIdx b) = k)
    (hqb_pos : 1 ≤ gm (gmQIdx b))
    (htot : (gm 0 - 1) * slabSize n_max + (slabSize n_max - k) + gm 1 ≤ n_max)
    (harr : DemoteArrInv n_max b gm₀ arr₀ k gm arr) :
    let u_k := (slabSize n_max - 1) - k
    let g_del := gm (gmSlabTopIdx b) * slabSize n_max + u_k
    let g_last := (gm 0 - 1) * slabSize n_max + u_k
    let g_tail := (n_max - 1) - gm 1
    let arr' := Function.update (Function.update arr g_del (arr g_last)) g_tail (arr g_del)
    DemoteArrInv n_max b gm₀ arr₀ (k + 1) (gmAppendTail n_max gm b) arr' := by
  intro u_k g_del g_last g_tail arr'
  have hb0 : bucketBits n_max ≠ 0 := by omega
  have hK_pos := slabSize_pos n_max
  have hp_del_lt := hslab.top_lt hb (by omega)
  have hr_cap : gm (gmRIdx b) < tailCapPerBucket n_max := by
    simp only [tailCapPerBucket, hb0, ↓reduceIte, hr_b]; omega
  have hnt_lt := ntails_lt_maxTailItems_of_r_lt hb hr_cap htail
  obtain ⟨hptr_val, -⟩ := gmAppendTail_tail gm hb hr_cap hnt_lt
  have hg_del_le_last : g_del ≤ g_last := by dsimp only [g_del, g_last]; stride_omega
  have hg_last_le_tail : g_last ≤ g_tail := by omega
  refine ⟨fun p hp hp_ne u hu => by
      update_simp [arr', g_tail, g_del, h0, htop_b] using harr.other_slabs p hp hp_ne u hu,
    fun t ht => by update_simp [arr', g_tail, g_del] using harr.other_tails t ht,
    fun u hu => by update_simp [arr', g_tail, g_del, htop_b] using harr.rem_del u (by omega),
    fun u hu => by
      have hne : (gm₀ 0 - 1) * slabSize n_max + u ≠ g_del := by
        dsimp only [g_del, u_k]; rw [← h0]
        by_cases hp : gm (gmSlabTopIdx b) = gm 0 - 1
        · rw [hp]; omega
        · have := Nat.mul_le_mul_right (slabSize n_max)
            (show gm (gmSlabTopIdx b) + 1 ≤ gm 0 - 1 by omega)
          rw [Nat.add_one_mul] at this; omega
      update_simp [arr', g_tail, hne, h0] using harr.rem_last u (by omega),
    fun hp_lt_last u hu_ge hu_lt => if hueq : u = u_k then hueq ▸ by
        have hrl : arr g_last = arr₀ ((gm₀ 0 - 1) * slabSize n_max + u_k) := by
          simpa only [g_last, h0] using harr.rem_last u_k (by omega)
        update_simp [arr', g_tail, g_del, h0, htop_b] using hrl
      else by
        update_simp [arr', g_tail, g_del, h0, htop_b] using
          harr.moved_last hp_lt_last u (by omega) hu_lt,
    fun r hr => ?_⟩
  have hrc : r < tailCapPerBucket n_max := by simp only [tailCapPerBucket, hb0, ↓reduceIte]; omega
  rw [gmTailPtrIdx, hptr_val _ (mul_tailCapPerBucket_add_lt_maxTailItems hb hrc)]
  by_cases hreq : r = k
  · rw [hreq, hr_b, ite_eq_left rfl]
    have hrd : arr g_del = arr₀ (gm₀ (gmSlabTopIdx b) * slabSize n_max + u_k) := by
      simpa only [g_del, htop_b] using harr.rem_del u_k (by omega)
    update_simp [arr', g_tail] using hrd
  · rw [ite_eq_right (by omega), ← gmTailPtrIdx]
    have ht_r_lt := htail.ptr_lt b hb r (by omega)
    update_simp [arr', g_tail, g_del] using harr.demoted_tail r (by omega)

/-- Full loop invariant for `k ≤ slabSize n_max` iterations of `demoteStepProg` starting from
`s₀`. -/
structure DemoteLoopInv (U V w₀ n_max h_space base b : ℕ) (s₀ : Memory.State)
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
  gm1_eq : gmAt base U V w₀ n_max h_space s.mem 1 = gmAt base U V w₀ n_max h_space s₀.mem 1 + k
  rb_eq : gmAt base U V w₀ n_max h_space s.mem (gmRIdx b) = k
  qb_pos : 1 ≤ gmAt base U V w₀ n_max h_space s.mem (gmQIdx b)
  top_b_eq : gmAt base U V w₀ n_max h_space s.mem (gmSlabTopIdx b) =
    gmAt base U V w₀ n_max h_space s₀.mem (gmSlabTopIdx b)
  r_other : ∀ b' < numBuckets n_max, b' ≠ b →
    gmAt base U V w₀ n_max h_space s.mem (gmRIdx b') =
      gmAt base U V w₀ n_max h_space s₀.mem (gmRIdx b')
  q_eq : ∀ b' < numBuckets n_max,
    gmAt base U V w₀ n_max h_space s.mem (gmQIdx b') =
      gmAt base U V w₀ n_max h_space s₀.mem (gmQIdx b')
  slabPtr_eq : ∀ b' s_idx,
    slabPtrOf n_max (gmAt base U V w₀ n_max h_space s.mem) b' s_idx =
      slabPtrOf n_max (gmAt base U V w₀ n_max h_space s₀.mem) b' s_idx
  tail_other : ∀ b' < numBuckets n_max, b' ≠ b →
    ∀ r < gmAt base U V w₀ n_max h_space s₀.mem (gmRIdx b'),
      gmAt base U V w₀ n_max h_space s.mem (gmTailPtrIdx n_max b' r) =
        gmAt base U V w₀ n_max h_space s₀.mem (gmTailPtrIdx n_max b' r)
  tot_le : (gmAt base U V w₀ n_max h_space s.mem 0 - 1) * slabSize n_max +
    (slabSize n_max - k) + gmAt base U V w₀ n_max h_space s.mem 1 ≤ n_max
  quot_inv : DemoteArrInv n_max b
    (gmAt base U V w₀ n_max h_space s₀.mem) (quotAt base U w₀ n_max h_space s₀.mem)
    k (gmAt base U V w₀ n_max h_space s.mem) (quotAt base U w₀ n_max h_space s.mem)
  val_inv : DemoteArrInv n_max b
    (gmAt base U V w₀ n_max h_space s₀.mem) (valAt base U V w₀ n_max h_space s₀.mem)
    k (gmAt base U V w₀ n_max h_space s.mem) (valAt base U V w₀ n_max h_space s.mem)

theorem demoteLoopInv_to_stepInv {U V w₀ n_max h_space base b k : ℕ}
    {s₀ s : Memory.State}
    (hloop : DemoteLoopInv U V w₀ n_max h_space base b s₀ k s)
    (hk : k < slabSize n_max) :
    DemoteStepInv U V w₀ n_max h_space base b k s :=
  ⟨hloop.b_lt, hk, hloop.tail_bij, hloop.slab_bij, hloop.rb_eq, hloop.qb_pos, hloop.tot_le⟩

theorem demoteLoopInv_step {U V w₀ n_max h_space base b k : ℕ}
    {s₀ s : Memory.State}
    (hw : 0 < w₀) (hb_pos : 0 < bucketBits n_max)
    (hloop : DemoteLoopInv U V w₀ n_max h_space base b s₀ k s)
    (hk : k < slabSize n_max) :
    let s' := (Memory.spec 0).clientState s
      (demoteStepProg U V w₀ n_max h_space ((base, b), k))
    (Memory.spec 0).clientResult s
      (demoteStepProg U V w₀ n_max h_space ((base, b), k)) = k + 1 ∧
    DemoteLoopInv U V w₀ n_max h_space base b s₀ (k + 1) s' := by
  obtain ⟨hres, hf, hout, hq, hv, hl, hgm⟩ :=
    demoteStepProg_effect hw hb_pos s (demoteLoopInv_to_stepInv hloop hk)
  have hr_cap : gmAt base U V w₀ n_max h_space s.mem (gmRIdx b) < tailCapPerBucket n_max := by
    simp only [tailCapPerBucket, Nat.ne_of_gt hb_pos, ↓reduceIte, hloop.rb_eq]; omega
  have ht_cap := ntails_lt_maxTailItems_of_r_lt hloop.b_lt hr_cap hloop.tail_bij
  obtain ⟨h0', h1', hrb', hr_other', hq', htop', -⟩ :=
    gmAppendTail_preserves_nonTail _ hloop.b_lt hr_cap ht_cap
  have hptr_val := (gmAppendTail_tail _ hloop.b_lt hr_cap ht_cap).1
  obtain ⟨hptr_slab, hslab'⟩ := slabBijection_gmAppendTail hloop.b_lt hr_cap ht_cap hloop.slab_bij
  have harr_step {arr₀ arr : ℕ → ℕ} :=
    demoteArrInv_step (arr₀ := arr₀) (arr := arr) hb_pos hloop.b_lt hk hloop.tail_bij
      hloop.slab_bij hloop.gm0_eq (by grind [hloop.gm1_eq]) hloop.top_b_eq hloop.rb_eq
      hloop.qb_pos hloop.tot_le
  refine ⟨hres, hloop.b_lt, by omega, hf.trans hloop.frontier_eq,
    fun a ha => (hout a ha).trans (hloop.mem_out a ha), hl.trans hloop.lm_eq,
    hgm.symm ▸ tailBijection_gmAppendTail hloop.b_lt hr_cap ht_cap hloop.tail_bij,
    hgm.symm ▸ hslab', by rw [hgm, h0', hloop.gm0_eq],
    by rw [hgm, h1', hloop.gm1_eq]; omega, by rw [hgm, hrb', hloop.rb_eq],
    (congrFun hgm _).trans (hq' b hloop.b_lt) ▸ hloop.qb_pos,
    by rw [hgm, htop' b hloop.b_lt, hloop.top_b_eq],
    fun b' hb' hne => by rw [hgm, hr_other' b' hb' hne, hloop.r_other b' hb' hne],
    fun b' hb' => by rw [hgm, hq' b' hb', hloop.q_eq b' hb'],
    fun b' s_idx => by rw [hgm, hptr_slab, hloop.slabPtr_eq],
    fun b' hb' hne r hr => ?_, by rw [hgm, h0', h1']; grind [hloop.tot_le],
    hgm.symm ▸ hq.symm ▸ harr_step hloop.quot_inv, hgm.symm ▸ hv.symm ▸ harr_step hloop.val_inv⟩
  have hr_cap' := lt_of_lt_of_le (hloop.r_other b' hb' hne ▸ hr) (hloop.tail_bij.r_le b' hb')
  simpa only [hgm, gmTailPtrIdx, hptr_val _ (mul_tailCapPerBucket_add_lt_maxTailItems hb' hr_cap'),
    ite_eq_right fun heq => hne (flat_descriptor_inj hr_cap' hr_cap heq).1] using
    hloop.tail_other b' hb' hne r hr

/-- Parameter-free `Memory.Prog` loop executing `n` iterations of `demoteStepGenProg` starting
from index `k`: `d = (((dp, (base, b)), k), n)`. -/
def demoteLoopGenProg : ((DictParams × (ℕ × ℕ)) × ℕ) × ℕ → Memory.Prog ℕ := fun ((ctx, k), m) =>
  iterate demoteStepGenProg ctx m k

/-- `Memory.Prog` loop executing `n` iterations of `demoteStepProg` starting from index `k`:
`d = (((base, b), k), n)`. -/
@[expose]
def demoteLoopProg (U V w n_max h_space : ℕ) : ((ℕ × ℕ) × ℕ) × ℕ → Memory.Prog ℕ :=
  fun ((ctx, k), m) => iterate (demoteStepProg U V w n_max h_space) ctx m k

@[simp] theorem iterate_demoteStepGenProg_mk (U V w n_max h_space : ℕ)
    (d : ℕ × ℕ) (m k : ℕ) :
    iterate demoteStepGenProg (mkDictParams U V w n_max h_space, d) m k =
      iterate (demoteStepProg U V w n_max h_space) d m k :=
  iterate_congr (fun a => demoteStepGenProg_mk U V w n_max h_space d a) m k

@[simp] theorem demoteLoopGenProg_mk (U V w n_max h_space : ℕ)
    (d1 : ℕ × ℕ) (d2 d3 : ℕ) :
    demoteLoopGenProg (((mkDictParams U V w n_max h_space, d1), d2), d3) =
      demoteLoopProg U V w n_max h_space ((d1, d2), d3) :=
  iterate_demoteStepGenProg_mk U V w n_max h_space d1 d3 d2

@[simp] theorem iterationSafe_demoteStepGenProg_mk (U V w₀ n_max h_space w : ℕ)
    (d : ℕ × ℕ) (m k : ℕ) (s : Memory.State) :
    iterationSafe demoteStepGenProg DemoteStepGenPre w
        (mkDictParams U V w₀ n_max h_space, d) m k s ↔
      iterationSafe (demoteStepProg U V w₀ n_max h_space)
        (fun w ((base, b), k) s => DemoteStepPre U V w₀ n_max h_space w base b k s)
        w d m k s :=
  iterationSafe_congr (fun a => demoteStepGenProg_mk U V w₀ n_max h_space d a)
    (fun a t => demoteStepGenPre_mk U V w₀ n_max h_space w d a t) m k s

theorem iterate_demoteStepProg_spec {U V w₀ n_max h_space base b w : ℕ} {s₀ : Memory.State}
    (hw : 0 < w₀) (hb_pos : 0 < bucketBits n_max)
    (n k : ℕ) (s : Memory.State)
    (hnk : k + n ≤ slabSize n_max)
    (hloop : DemoteLoopInv U V w₀ n_max h_space base b s₀ k s) :
    let prog := iterate (demoteStepProg U V w₀ n_max h_space) (base, b) n k
    DemoteLoopInv U V w₀ n_max h_space base b s₀ (k + n)
      ((Memory.spec 0).clientState s prog) ∧
    memoryCost prog s = 48 * n ∧
    (DictEnvGen w (mkDictParams U V w₀ n_max h_space) base →
      iterationSafe (demoteStepProg U V w₀ n_max h_space)
        (fun w ((base, b), k) s => DemoteStepPre U V w₀ n_max h_space w base b k s)
        w (base, b) n k s) := by
  induction n generalizing k s with
  | zero =>
    exact ⟨by simpa only [iterate, clientState_pure, Nat.add_zero] using hloop, rfl,
      fun _ => trivial⟩
  | succ n ih =>
    have hk : k < slabSize n_max := by omega
    obtain ⟨hres, hloop'⟩ := demoteLoopInv_step hw hb_pos hloop hk
    obtain ⟨hfinal, hcost', hsafe'⟩ := ih (k + 1) _ (by omega) hloop'
    exact ⟨by
        simpa only [iterate, clientState_bind, hres, Nat.add_succ, ← Nat.succ_add] using hfinal,
      by simp only [iterate, ← PFunctor.FreeM.bind_eq_bind, memoryCost_bind,
        memoryCost_demoteStepProg, hres, hcost']; omega,
      fun hdict => by
        simpa only [iterationSafe, hres] using
          ⟨⟨hdict, demoteLoopInv_to_stepInv hloop hk, hb_pos⟩, hsafe' hdict⟩⟩

theorem realizes_demoteLoopGen :
    Realizes .exact demoteLoopGenProg
      (WordEncoding.encode (α := ((DictParams × (ℕ × ℕ)) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w ((ctx, k), m) s =>
        iterationSafe demoteStepGenProg DemoteStepGenPre w ctx m k s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ (WordEncoding.encode (α := DictParams × (ℕ × ℕ)))
    (WordEncoding.encode (α := ℕ))
    realizes_demoteStepGen
    one_le_memoryCost_demoteStepGenProg

/-- Parameter-free `Memory.Prog` operation demoting the top full slab of bucket `b = d.2.2` at
`base = d.2.1` into `K = slabSize n_max` tail items. -/
@[expose]
def demoteSlabGenProg (d : DictParams × (ℕ × ℕ)) : Memory.Prog Unit := do
  let _ ← demoteLoopGenProg ((d, 0), dpSlabSize d.1)
  gmPopSlabGenProg d

/-- `Memory.Prog` operation demoting the top full slab of bucket `b = d.2` at `base = d.1`
(`gm (gmRIdx b) = 0`, `1 ≤ gm (gmQIdx b)`) into `K = slabSize n_max` tail items via
`demoteLoopProg` followed by `gmPopSlabProg`. -/
@[expose]
def demoteSlabProg (U V w n_max h_space : ℕ) (d : ℕ × ℕ) : Memory.Prog Unit :=
  demoteSlabGenProg (mkDictParams U V w n_max h_space, d)

@[simp] theorem demoteSlabGenProg_mk (U V w n_max h_space : ℕ) (d : ℕ × ℕ) :
    demoteSlabGenProg (mkDictParams U V w n_max h_space, d) =
      demoteSlabProg U V w n_max h_space d := by
  rfl

/-- Pure entry invariant for `demoteSlabProg`. -/
@[expose]
def DemoteSlabInv (U V w₀ n_max h_space base b : ℕ) (s : Memory.State) : Prop :=
  let gm := gmAt base U V w₀ n_max h_space s.mem
  b < numBuckets n_max ∧
  TailBijection n_max gm (fun b' => gm (gmRIdx b')) (gm 1) ∧
  SlabBijection n_max gm (fun b' => gm (gmQIdx b')) (gm 0) ∧
  gm (gmRIdx b) = 0 ∧
  1 ≤ gm (gmQIdx b) ∧
  (∀ b' < numBuckets n_max, b' ≠ b →
    gm (gmRIdx b') < tailCapPerBucket n_max ∧
    (0 < gm (gmQIdx b') → 1 ≤ gm (gmRIdx b'))) ∧
  gm 0 * slabSize n_max + gm 1 ≤ n_max

/-- Precondition for `demoteSlabProg` in `Realizes`. -/
@[expose]
def DemoteSlabPre (U V w₀ n_max h_space w base b : ℕ) (s : Memory.State) : Prop :=
  DictEnvGen w (mkDictParams U V w₀ n_max h_space) base ∧
  DemoteSlabInv U V w₀ n_max h_space base b s ∧
  0 < bucketBits n_max

/-- Parameter-free precondition for `demoteSlabGenProg`. -/
@[expose]
def DemoteSlabGenPre (w : ℕ) : DictParams × (ℕ × ℕ) → Memory.State → Prop :=
  fun (dp, (base, b)) s =>
  DictEnvGen w dp base ∧
  DemoteSlabPre (dpU dp) (dpV dp) (dpW dp) (dpNMax dp) (dpHSpace dp) w base b s

@[simp] theorem demoteSlabGenPre_mk (U V w₀ n_max h_space w : ℕ) (d : ℕ × ℕ) (s : Memory.State) :
    DemoteSlabGenPre w (mkDictParams U V w₀ n_max h_space, d) s ↔
      DemoteSlabPre U V w₀ n_max h_space w d.1 d.2 s :=
  ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

theorem demoteLoopInv_zero {U V w₀ n_max h_space base b : ℕ} {s₀ : Memory.State}
    (hpre : DemoteSlabInv U V w₀ n_max h_space base b s₀) :
    DemoteLoopInv U V w₀ n_max h_space base b s₀ 0 s₀ := by
  rcases hpre with ⟨hb, htail, hslab, hrb, hqb_pos, _, htot⟩
  have hp_del_lt := hslab.top_lt hb (by omega)
  have h0_pos : 1 ≤ gmAt base U V w₀ n_max h_space s₀.mem 0 := by omega
  refine ⟨hb, Nat.zero_le _, rfl, fun _ _ => rfl, rfl, htail, hslab, rfl, (Nat.add_zero _).symm,
    hrb, hqb_pos, rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl,
    by simpa only [Nat.sub_zero, ← Nat.add_one_mul, Nat.sub_add_cancel h0_pos] using htot,
    demoteArrInv_zero _ _ _ _, demoteArrInv_zero _ _ _ _⟩

theorem slotOf_gmPopSlab_preserve {α : Type*} {n_max b : ℕ} {gm₀ gm : ℕ → ℕ} {arr₀ arr : ℕ → α}
    (hb_pos : 0 < bucketBits n_max) (hb : b < numBuckets n_max)
    (htail₀ : TailBijection n_max gm₀ (fun b' => gm₀ (gmRIdx b')) (gm₀ 1))
    (_htail : TailBijection n_max gm (fun b' => gm (gmRIdx b')) (gm 1))
    (hslab₀ : SlabBijection n_max gm₀ (fun b' => gm₀ (gmQIdx b')) (gm₀ 0))
    (hslab : SlabBijection n_max gm (fun b' => gm (gmQIdx b')) (gm 0))
    (h0 : gm 0 = gm₀ 0)
    (hq : ∀ b' < numBuckets n_max, gm (gmQIdx b') = gm₀ (gmQIdx b'))
    (htop_b : gm (gmSlabTopIdx b) = gm₀ (gmSlabTopIdx b))
    (hr_other : ∀ b' < numBuckets n_max, b' ≠ b → gm (gmRIdx b') = gm₀ (gmRIdx b'))
    (hr_b : gm (gmRIdx b) = slabSize n_max)
    (_hr0_b : gm₀ (gmRIdx b) = 0)
    (hqb_pos : 1 ≤ gm₀ (gmQIdx b))
    (hslabPtr : ∀ b' s_idx, slabPtrOf n_max gm b' s_idx = slabPtrOf n_max gm₀ b' s_idx)
    (htail_other : ∀ b' < numBuckets n_max, b' ≠ b → ∀ r < gm₀ (gmRIdx b'),
      gm (gmTailPtrIdx n_max b' r) = gm₀ (gmTailPtrIdx n_max b' r))
    (harr : DemoteArrInv n_max b gm₀ arr₀ (slabSize n_max) gm arr) :
    ∀ b' < numBuckets n_max, ∀ j < bCount n_max (gmPopSlab n_max gm b) b',
      arr (slotOf n_max (gmPopSlab n_max gm b) b' j) = arr₀ (slotOf n_max gm₀ b' j) := by
  have hb0 : bucketBits n_max ≠ 0 := by omega
  have hK_pos := slabSize_pos n_max
  obtain ⟨-, -, hfr, hfq, hftail⟩ := gmPopSlab_preserves_tail hb hslab
  have hptr := (slabBijection_gmPopSlab hb (hq b hb ▸ hqb_pos) hslab).1
  have htop_eq0 := hslab₀.top_eq b hb (gm₀ (gmQIdx b) - 1) (by omega) (by omega)
  have hp_del_lt0 := hslab₀.top_lt hb (by omega)
  set gm' := gmPopSlab n_max gm b
  have hq_pop {b'} (hb' : b' < numBuckets n_max) :
      gm' (gmQIdx b') = if b' = b then gm₀ (gmQIdx b) - 1 else gm₀ (gmQIdx b') := by
    grind [hfq b' hb', hq b hb, hq b' hb']
  intro b' hb' j hj
  simp only [bCount, hb0, ↓reduceIte, hb'] at hj
  simp only [slotOf, hb0, ↓reduceIte]
  by_cases hj_slab : j < gm' (gmQIdx b') * slabSize n_max <;>
    by_cases hj_slab0 : j < gm₀ (gmQIdx b') * slabSize n_max <;>
    simp only [hj_slab, hj_slab0, ↓reduceIte]
  · set s := j / slabSize n_max
    have hs_lt : s < gm' (gmQIdx b') := Nat.div_lt_of_lt_mul (Nat.mul_comm .. ▸ hj_slab)
    have hs_lt0 : s < gm₀ (gmQIdx b') := Nat.div_lt_of_lt_mul (Nat.mul_comm .. ▸ hj_slab0)
    have hp_ne_del : slabPtrOf n_max gm₀ b' s ≠ gm₀ (gmSlabTopIdx b) := fun _ => by
      grind [hslab₀.ownerB_ptr b' hb' s hs_lt0, hslab₀.ownerS_ptr b' hb' s hs_lt0,
        hslab₀.ownerB_ptr b hb (gm₀ (gmQIdx b) - 1) (by omega),
        hslab₀.ownerS_ptr b hb (gm₀ (gmQIdx b) - 1) (by omega), hq_pop hb']
    rw [hptr b' hb' s hs_lt, hslabPtr, h0, htop_b]
    split_ifs with hp_last
    · exact hp_last ▸ harr.moved_last (by grind) _ (by omega) (by stride_omega)
    · exact harr.other_slabs _ (by have := hslab₀.ptr_lt b' hb' s hs_lt0; omega) hp_ne_del _
        (by stride_omega)
  · exact absurd hj_slab
      (not_lt.mpr ((Nat.mul_le_mul_right (slabSize n_max) (by grind [hq_pop hb'])).trans
        (le_of_not_gt hj_slab0)))
  · have hbeq : b' = b := by grind [hq_pop hb']
    subst b'
    simp only [hq_pop hb, ↓reduceIte, hfr b hb, hr_b] at hj_slab hj ⊢
    have hrc : j - (gm₀ (gmQIdx b) - 1) * slabSize n_max < tailCapPerBucket n_max := by
      simp only [tailCapPerBucket, hb0, ↓reduceIte]; omega
    have := mul_tailCapPerBucket_add_lt_maxTailItems hb hrc
    rw [hftail _ (by wram_omega) (by wram_omega), harr.demoted_tail _ (by omega), htop_eq0,
      show j / slabSize n_max = gm₀ (gmQIdx b) - 1 by stride_omega,
      show j % slabSize n_max = j - (gm₀ (gmQIdx b) - 1) * slabSize n_max by stride_omega]
  · have hne : b' ≠ b := fun hbeq => by
      simp only [hbeq, hq_pop hb, ↓reduceIte, hfr b hb, hr_b] at hj hj_slab hj_slab0
      stride_omega
    simp only [hq_pop hb', hne, ↓reduceIte, hfr b' hb', hr_other b' hb' hne] at hj_slab hj ⊢
    have hrc : j - gm₀ (gmQIdx b') * slabSize n_max < gm₀ (gmRIdx b') := by omega
    have := mul_tailCapPerBucket_add_lt_maxTailItems hb' (hrc.trans_le (htail₀.r_le b' hb'))
    rw [hftail _ (by wram_omega) (by wram_omega), htail_other b' hb' hne _ (by omega)]
    exact harr.other_tails _ (htail₀.ptr_lt b' hb' _ (by omega))

/-- Under `DemoteSlabInv U V w n_max h_space base b s` (`gm (gmRIdx b) = 0` and
`1 ≤ gm (gmQIdx b)`), `demoteSlabProg` runs in `memoryCost ≤ 48 * slabSize n_max + 68` and preserves
`frontier`, `lmAt`, and memory outside
`[base + offQuot h_space, base + totalSpace U V w n_max h_space)`. It restores
`SlotStoreInv n_max gm'` with `gm' (gmQIdx b) = gm₀ (gmQIdx b) - 1`,
`gm' (gmRIdx b) = slabSize n_max`, and unchanged `(gmQIdx b', gmRIdx b')` for `b' ≠ b`. It also
preserves `bCount` and every logical `(quotAt, valAt)` entry at `slotOf` across all buckets. -/
theorem demoteSlabProg_effect {U V w n_max h_space base b : ℕ}
    (hw : 0 < w) (hb_pos : 0 < bucketBits n_max)
    (s : Memory.State)
    (hpre : DemoteSlabInv U V w n_max h_space base b s) :
    let gm₀ := gmAt base U V w n_max h_space s.mem
    let s' := (Memory.spec 0).clientState s (demoteSlabProg U V w n_max h_space (base, b))
    let gm' := gmAt base U V w n_max h_space s'.mem
    s'.frontier = s.frontier ∧
    (∀ a, ¬(base + offQuot h_space ≤ a ∧
        a < base + totalSpace U V w n_max h_space) → s'.mem a = s.mem a) ∧
    lmAt base U V w n_max h_space s'.mem = lmAt base U V w n_max h_space s.mem ∧
    SlotStoreInv n_max gm' ∧
    gm' (gmQIdx b) = gm₀ (gmQIdx b) - 1 ∧
    gm' (gmRIdx b) = slabSize n_max ∧
    (∀ b' < numBuckets n_max, b' ≠ b →
      gm' (gmQIdx b') = gm₀ (gmQIdx b') ∧ gm' (gmRIdx b') = gm₀ (gmRIdx b')) ∧
    (∀ b' < numBuckets n_max, bCount n_max gm' b' = bCount n_max gm₀ b') ∧
    (∀ b' < numBuckets n_max, ∀ j < bCount n_max gm' b',
      quotAt base U w n_max h_space s'.mem (slotOf n_max gm' b' j) =
        quotAt base U w n_max h_space s.mem (slotOf n_max gm₀ b' j) ∧
      valAt base U V w n_max h_space s'.mem (slotOf n_max gm' b' j) =
        valAt base U V w n_max h_space s.mem (slotOf n_max gm₀ b' j)) ∧
    memoryCost (demoteSlabProg U V w n_max h_space (base, b)) s ≤
      48 * slabSize n_max + 68 := by
  intro gm₀ s' gm'
  have hb0 : bucketBits n_max ≠ 0 := by omega
  have hK_pos := slabSize_pos n_max
  obtain ⟨hloopK, hcost_loop, -⟩ := iterate_demoteStepProg_spec (w := w) hw hb_pos
    (slabSize n_max) 0 s (by omega) (demoteLoopInv_zero hpre)
  rw [Nat.zero_add] at hloopK
  rcases hpre with ⟨hb, htail₀, hslab₀, hrb₀, hqb₀, hother₀, -⟩
  generalize hs₁ : (Memory.spec 0).clientState s
    (iterate (demoteStepProg U V w n_max h_space) (base, b) (slabSize n_max) 0) = s₁ at hloopK
  obtain ⟨hf_pop, hout_pop, hq_pop, hv_pop, hl_pop, hgm_pop⟩ :=
    @gmPopSlabProg_effect U V _ _ h_space base b hw hb_pos hb s₁ hloopK.slab_bij hloopK.qb_pos
  have hst : s' = (Memory.spec 0).clientState s₁ (gmPopSlabProg U V w n_max h_space (base, b)) := by
    simp only [s', demoteSlabProg, demoteSlabGenProg, p_slabSize_mk, demoteLoopGenProg_mk,
      gmPopSlabGenProg_mk, demoteLoopProg, clientState_bind, hs₁]
  have hgm'_eq : gm' = gmPopSlab n_max (gmAt base U V w n_max h_space s₁.mem) b :=
    (congrArg (gmAt base U V w n_max h_space ∘ Memory.State.mem) hst).trans hgm_pop
  obtain ⟨hf0, hf1, hfr, hfq, -⟩ := gmPopSlab_preserves_tail hb hloopK.slab_bij
  have hgm_at := congrFun hgm'_eq
  have hqb : gm' (gmQIdx b) = gm₀ (gmQIdx b) - 1 := by
    rw [hgm_at, hfq b hb, ite_eq_left rfl, hloopK.q_eq b hb]
  have hrb : gm' (gmRIdx b) = slabSize n_max := (hgm_at _).trans ((hfr b hb).trans hloopK.rb_eq)
  have hother b' (hb' : b' < numBuckets n_max) (hne : b' ≠ b) :
      gm' (gmQIdx b') = gm₀ (gmQIdx b') ∧ gm' (gmRIdx b') = gm₀ (gmRIdx b') :=
    ⟨(hgm_at _).trans ((hfq b' hb').trans ((ite_eq_right hne).trans (hloopK.q_eq b' hb'))),
     (hgm_at _).trans ((hfr b' hb').trans (hloopK.r_other b' hb' hne))⟩
  have hslot {arr₀ arr : ℕ → ℕ} := slotOf_gmPopSlab_preserve (arr₀ := arr₀) (arr := arr)
    hb_pos hb htail₀ hloopK.tail_bij hslab₀ hloopK.slab_bij hloopK.gm0_eq hloopK.q_eq
    hloopK.top_b_eq hloopK.r_other hloopK.rb_eq hrb₀ hqb₀ hloopK.slabPtr_eq hloopK.tail_other
  exact ⟨by rw [hst, hf_pop, hloopK.frontier_eq],
    fun a ha => by rw [hst, hout_pop a (by wram_omega [ha]), hloopK.mem_out a ha],
    by rw [hst, hl_pop, hloopK.lm_eq],
    ⟨fun _ => by omega,
      fun _ => hgm'_eq ▸ tailBijection_gmPopSlab hb hloopK.slab_bij hloopK.tail_bij,
      fun _ => hgm'_eq ▸ (slabBijection_gmPopSlab hb hloopK.qb_pos hloopK.slab_bij).2,
      fun _ b' hb' => if hbeq : b' = b then hbeq ▸ by
          simp only [hrb, tailCapPerBucket, hb0, ↓reduceIte]; omega
        else by grind [hother b' hb' hbeq, hother₀ b' hb' hbeq],
      fun _ => by simp only [hgm'_eq]; grind [hloopK.tot_le]⟩,
    hqb, hrb, hother,
    fun b' hb' => by
      simp only [bCount, hb0, ↓reduceIte, hb']
      exact if hbeq : b' = b then hbeq ▸ by
          rw [hqb, hrb, ← Nat.add_one_mul, Nat.sub_add_cancel hqb₀]
          simp only [gm₀, hrb₀, Nat.add_zero]
        else by grind [hother b' hb' hbeq],
    fun b' hb' j hj => by
      rw [hst, hq_pop, hv_pop, hgm'_eq]
      exact ⟨hslot hloopK.quot_inv b' hb' j (hgm'_eq ▸ hj),
        hslot hloopK.val_inv b' hb' j (hgm'_eq ▸ hj)⟩,
    by
      have := memoryCost_gmPopSlabProg_le U V w n_max h_space (base, b) s₁
      simp only [demoteSlabProg, demoteSlabGenProg, p_slabSize_mk, demoteLoopGenProg_mk,
        gmPopSlabGenProg_mk, demoteLoopProg, ← PFunctor.FreeM.bind_eq_bind,
        memoryCost_bind, hcost_loop, hs₁]; omega⟩

theorem realizes_demoteSlabGen :
    Realizes .exact demoteSlabGenProg
      (WordEncoding.encode (α := DictParams × (ℕ × ℕ))) (WordEncoding.encode (α := Unit))
      DemoteSlabGenPre
      (fun _ _ => 0) := by
  realizeDictWith [demoteSlabGenPre_mk, iterationSafe_demoteStepGenProg_mk, demoteLoopGenProg_mk,
    gmPopSlabGenPre_mk, gmPopSlabGenProg_mk] using [realizes_demoteLoopGen, realizes_gmPopSlabGen]
  · exact (iterate_demoteStepProg_spec hw h.2.2 (slabSize n_max) 0 s (by omega)
      (demoteLoopInv_zero h.2.1)).2.2 h.1
  · rcases d with ⟨base, b⟩
    have hloopK := (iterate_demoteStepProg_spec (w := w) hw h.2.2 (slabSize n_max) 0 s (by omega)
      (demoteLoopInv_zero h.2.1)).1
    rw [Nat.zero_add] at hloopK
    exact ⟨h.1, hloopK.slab_bij, h.2.1.1, hloopK.qb_pos, h.2.2⟩

end Cslib.DataStructure.Dictionary.WordRAM.Succinct
