/-
Copyright (c) 2026 Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpSmallCsrProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.Internal
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.WramOmega

/-!
# Certified `initFastGenProg` (`emptyFastState n_max` Initializer)

This module implements and certifies `initFastGenProg`, initializing
`FastMemRep base c U V w n_max (emptyFastState n_max)` in `initFastCostWhp n_max` memory operations
inside `whpSpace c U V w n_max` words.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.initFastCostWhp`, `initFastGenProg`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_initFastGen`, `initFastGenProg_spec`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.StateTransitionSpec (clientState_bind clientResult_bind)
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.Dynamic (logLogFactor one_le_logLogFactor)
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

attribute [local simp] clientResult_pure_whp clientState_pure_whp
attribute [local wram_arith] offBktMeta offLocState offPermAct offValWhp offQuotWhp offHashFp
  offHashBkt maxTrieNodesWhp hdrMode hdrPoolFreeTop hdrRebStage hdrBuf0NodeAlloc hdrBuf1NodeAlloc

/-! ## Section 2: `initFastGenProg` (`emptyFastState n_max` Initializer) -/

/-- Exact `memoryCost` of `initFastGenProg` (`O(n_max)` deterministic operations). -/
@[expose] def initFastCostWhp (n_max : ℕ) : ℕ :=
  4 * numBucketsWhp n_max + 4 * poolSizeWhp n_max + 5

/-- Compact 7-word runtime bundle for `initFastGenProg`:
`(((base, w), (M, poolSize)), ((gBits, offBm), offPs))`. -/
private abbrev InitFastRt : Type :=
  ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)

private def ifrBase (rt : InitFastRt) : ℕ := rt.1.1.1
private def ifrW (rt : InitFastRt) : ℕ := rt.1.1.2
private def ifrM (rt : InitFastRt) : ℕ := rt.1.2.1
private def ifrPoolSize (rt : InitFastRt) : ℕ := rt.1.2.2
private def ifrGBits (rt : InitFastRt) : ℕ := rt.2.1.1
private def ifrOffBm (rt : InitFastRt) : ℕ := rt.2.1.2
private def ifrOffPs (rt : InitFastRt) : ℕ := rt.2.2

/-- Construct `InitFastRt` for `(c, U, V, w, n_max, base)`. -/
private def mkInitFastRt (c U V w n_max base : ℕ) : InitFastRt :=
  (((base, w), (numBucketsWhp n_max, poolSizeWhp n_max)),
   ((globalPtrBits n_max, offBktMeta c U V w n_max), offPoolFreeStack c U V w n_max))

/-- Parameter-free `InitFastRt` envelope. -/
private def InitFastRtEnv (w : ℕ) (rt : InitFastRt) : Prop :=
  ∃ c U V w₀ n_max, WhpLargeEnv c U V w₀ n_max w (ifrBase rt) ∧
    rt = mkInitFastRt c U V w₀ n_max (ifrBase rt)

@[irreducible] private def mkInitFastRtGenProg : WhpCoreParams × ℕ → Memory.Prog InitFastRt
  | (cp, base_in) => do
    let base ← pure base_in
    let w ← pure (wpW cp)
    let M ← pure (wpM cp)
    let ps ← pure (wpPoolSize cp)
    let gBits ← pure (wpGlobalPtrBits cp)
    let offBm ← pure (wpOffBktMeta cp)
    let offPs ← pure (wpOffPoolFreeStack cp)
    pure (((base, w), (M, ps)), ((gBits, offBm), offPs))

private theorem realizes_mkInitFastRtGen :
    Realizes .exact mkInitFastRtGenProg
      (WordEncoding.encode (α := WhpCoreParams × ℕ))
      (WordEncoding.encode (α := InitFastRt))
      (fun w d _ => WhpLargeEnvGen w d.1 d.2)
      (fun _ _ => 0) := by
  unfold mkInitFastRtGenProg
  realize

private theorem mkInitFastRtGenProg_spec {c U V w n_max base : ℕ}
    (hth : whpThreshold c ≤ n_max) (s : Memory.State) :
    let prog := mkInitFastRtGenProg (mkWhpCoreParams c U V w n_max, base)
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog = mkInitFastRt c U V w n_max base ∧
    memoryCost prog s = 0 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  dsimp only
  unfold mkInitFastRtGenProg
  simp only [wp_large_w hth, wp_large_M hth, wp_large_poolSize hth,
    wp_large_globalPtrBits hth, wp_large_offBktMeta hth, wp_large_offPoolFreeStack hth,
    pure_bind]
  exact ⟨rfl, rfl, rfl, validProg_pure _⟩

/-- Step writing `overmarsRole b := 1` at `16 * b + 4` in `offBktMeta` (`d = ((rt, b), ())`). -/
@[irreducible] private def initOmRoleBodyProg : (InitFastRt × ℕ) × Unit → Memory.Prog Unit
  | ((rt, b_in), ()) => do
    let b ← pure b_in
    let one_v ← pure 1
    let idx ← pure (16 * b + 4)
    writePackedGenProg ((((ifrBase rt, ifrOffBm rt), (ifrGBits rt, ifrW rt)), idx), one_v)

private theorem memoryCost_initOmRoleBody (d : (InitFastRt × ℕ) × Unit) (s : Memory.State) :
    memoryCost (initOmRoleBodyProg d) s = 4 := by
  rcases d with ⟨⟨rt, b⟩, ⟨⟩⟩
  unfold initOmRoleBodyProg
  simp only [pure_bind, memoryCost_writePackedGen]

private def InitOmRoleBodyPre (w : ℕ) (d : (InitFastRt × ℕ) × Unit) (_s : Memory.State) : Prop :=
  InitFastRtEnv w d.1.1 ∧ d.1.2 < ifrM d.1.1

private theorem realizes_initOmRoleBody :
    Realizes .exact initOmRoleBodyProg
      (WordEncoding.encode (α := (InitFastRt × ℕ) × Unit))
      (WordEncoding.encode (α := Unit))
      InitOmRoleBodyPre
      (fun _ _ => 0) := by
  unfold initOmRoleBodyProg
  realize [realizes_writePackedGen]
  all_goals (
    rcases d with ⟨⟨rt, b⟩, ⟨⟩⟩
    dsimp only [InitOmRoleBodyPre] at h
    obtain ⟨⟨c, U, V, w₀, n_max, henv, heq_rt⟩, hb_lt⟩ := h
    have hw_eq := henv.2.2.1; subst hw_eq
    generalize ifrBase rt = base at henv heq_rt
    subst heq_rt
    have hth := henv.2.2.2.1
    have h16M := sixteen_mul_numBuckets_le_n_max hth
    have hseg := (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.2.1
    have hgk := globalPtrBits_le_w henv.2.2.2.2.1 henv.2.2.2.2.2.1
    dsimp only [mkInitFastRt, ifrBase, ifrW, ifrM, ifrGBits, ifrOffBm] at hb_lt ⊢
    first
    | exact henv.fits_const (by decide)
    | exact henv.fits_of_le_n_max (by omega)
    | exact henv.packed_safe_of_le hgk (by omega : 16 * b + 4 < 16 * numBucketsWhp n_max) hseg
  )

/-- From zeroed `offBktMeta`, the `initOmRoleBodyProg` fold sets `overmarsRole b := 1` for every
bucket in `4 * numBucketsWhp n_max` charges, writing only inside `offBktMeta`. -/
private theorem initOmRoleLoop_spec {c U V w n_max base : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) (s : Memory.State)
    (hz : ∀ idx < 16 * numBucketsWhp n_max,
      readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s.mem idx = 0) :
    let M := numBucketsWhp n_max
    let prog := forRangeFoldProg initOmRoleBodyProg (mkInitFastRt c U V w n_max base) M ()
    let s' := (Memory.spec 0).clientState s prog
    s'.frontier = s.frontier ∧
    memoryCost prog s = 4 * M ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    (∀ idx < 16 * M,
      readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s'.mem idx =
        if idx % 16 = 4 ∧ idx / 16 < M then 1 else 0) ∧
    (∀ a, (a < base + offBktMeta c U V w n_max ∨ base + offFbStart c U V w n_max ≤ a) →
      s'.mem a = s.mem a) := by
  intro M
  have hw := henv.2.1
  have hbm_b : base + offBktMeta c U V w n_max +
      packedWords (16 * M) (globalPtrBits n_max) w ≤ base + largeSpaceWhp c U V w n_max := by
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.2.1 _
  have hbm_end : offBktMeta c U V w n_max +
      packedWords (16 * M) (globalPtrBits n_max) w = offFbStart c U V w n_max := rfl
  have hgk := globalPtrBits_le_w henv.2.2.2.2.1 henv.2.2.2.2.2.1
  have h1_lt : 1 < 2 ^ globalPtrBits n_max :=
    Nat.one_lt_two_pow (globalPtrBits_pos_of_large henv.2.2.2.1).ne'
  set rt := mkInitFastRt c U V w n_max base
  have hstep : ∀ b < M, ∀ t : Memory.State,
      CostBoundedStep w (base + largeSpaceWhp c U V w n_max) t (initOmRoleBodyProg ((rt, b), ()))
        { mem := writePacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w t.mem
            (16 * b + 4) 1, frontier := t.frontier } () 4 := fun b hb t => by
    unfold initOmRoleBodyProg
    simp only [pure_bind]
    exact CostBoundedStep.writePackedGen hw hgk (by omega : 16 * b + 4 < 16 * M) hbm_b
  obtain ⟨-, hvp, hf, hbm, hout⟩ := validProg_forRangeFold_of_inv (n := M)
    (safe := InitOmRoleBodyPre) (F := base + largeSpaceWhp c U V w n_max) (env := rt) (init := ())
    (fun k _ t => t.frontier = s.frontier ∧
      (∀ idx < 16 * M, readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w
        t.mem idx = if idx % 16 = 4 ∧ idx / 16 < k then 1 else 0) ∧
      ∀ a, (a < base + offBktMeta c U V w n_max ∨ base + offFbStart c U V w n_max ≤ a) →
        t.mem a = s.mem a)
    ⟨rfl, fun idx hidx => by rw [hz idx hidx, ite_eq_right (by omega)], fun _ _ => rfl⟩
    fun b hb _ t ⟨hf, hbm, hout⟩ => by
      rw [(hstep b hb t).clientState_eq]
      refine ⟨⟨⟨c, U, V, w, n_max, henv, rfl⟩, hb⟩, (hstep b hb t).validProg, hf,
        fun idx hidx => ?_, fun a ha => ?_⟩
      · rw [readPacked_writePacked_update hw h1_lt
          (f := fun idx => if idx % 16 = 4 ∧ idx / 16 < b then 1 else 0) (hbm idx hidx)]
        simp only [Function.update_apply]
        have hdm := Nat.div_add_mod idx 16
        split_ifs <;> omega
      · rw [← hout a ha]; exact writePacked_outside hw _ (by omega : 16 * b + 4 < 16 * M) _
          (by omega)
  exact ⟨hf, memoryCost_forRangeFoldProg_eq (fun _ _ _ => memoryCost_initOmRoleBody _ _) M () s,
    hvp, hbm, hout⟩

/-- Step writing `poolFreeStack j := j` in `offPoolFreeStack` (`d = ((rt, j), ())`). -/
@[irreducible] private def initFreeStackBodyProg : (InitFastRt × ℕ) × Unit → Memory.Prog Unit
  | ((rt, j_in), ()) => do
    let j ← pure j_in
    writePackedGenProg ((((ifrBase rt, ifrOffPs rt), (ifrGBits rt, ifrW rt)), j), j)

private theorem memoryCost_initFreeStackBody (d : (InitFastRt × ℕ) × Unit) (s : Memory.State) :
    memoryCost (initFreeStackBodyProg d) s = 4 := by
  rcases d with ⟨⟨rt, j⟩, ⟨⟩⟩
  unfold initFreeStackBodyProg
  simp only [pure_bind, memoryCost_writePackedGen]

private def InitFreeStackBodyPre (w : ℕ) (d : (InitFastRt × ℕ) × Unit) (_s : Memory.State) : Prop :=
  InitFastRtEnv w d.1.1 ∧ d.1.2 < ifrPoolSize d.1.1

private theorem realizes_initFreeStackBody :
    Realizes .exact initFreeStackBodyProg
      (WordEncoding.encode (α := (InitFastRt × ℕ) × Unit))
      (WordEncoding.encode (α := Unit))
      InitFreeStackBodyPre
      (fun _ _ => 0) := by
  unfold initFreeStackBodyProg
  realize [realizes_writePackedGen]
  rcases d with ⟨⟨rt, j⟩, ⟨⟩⟩
  dsimp only [InitFreeStackBodyPre] at h
  obtain ⟨⟨c, U, V, w₀, n_max, henv, heq_rt⟩, hj_lt⟩ := h
  have hw_eq := henv.2.2.1; subst hw_eq
  generalize ifrBase rt = base at henv heq_rt
  subst heq_rt
  have hseg := (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.2.2.2.2.1
  have hgk := globalPtrBits_le_w henv.2.2.2.2.1 henv.2.2.2.2.2.1
  dsimp only [mkInitFastRt, ifrBase, ifrW, ifrPoolSize, ifrGBits, ifrOffPs] at hj_lt ⊢
  exact henv.packed_safe_of_le hgk hj_lt hseg

/-- From zeroed `offPoolFreeStack`, the `initFreeStackBodyProg` fold sets `poolFreeStack j := j`
for every pool slot in `4 * poolSizeWhp n_max` charges, writing only inside `offPoolFreeStack`. -/
private theorem initFreeStackLoop_spec {c U V w n_max base : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) (s : Memory.State)
    (hz : ∀ idx < poolSizeWhp n_max,
      readPacked (base + offPoolFreeStack c U V w n_max) (globalPtrBits n_max) w s.mem idx = 0) :
    let ps := poolSizeWhp n_max
    let prog := forRangeFoldProg initFreeStackBodyProg (mkInitFastRt c U V w n_max base) ps ()
    let s' := (Memory.spec 0).clientState s prog
    s'.frontier = s.frontier ∧
    memoryCost prog s = 4 * ps ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    (∀ idx < ps,
      readPacked (base + offPoolFreeStack c U V w n_max) (globalPtrBits n_max) w s'.mem idx =
        idx) ∧
    (∀ a, (a < base + offPoolFreeStack c U V w n_max ∨
        base + offPoolOwner c U V w n_max ≤ a) → s'.mem a = s.mem a) := by
  intro ps
  have hw := henv.2.1
  have hps_le : ps ≤ n_max := Nat.sub_le _ _
  have hps_b : base + offPoolFreeStack c U V w n_max +
      packedWords ps (globalPtrBits n_max) w ≤ base + largeSpaceWhp c U V w n_max := by
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.2.2.2.2.1 _
  have hps_end : offPoolFreeStack c U V w n_max +
      packedWords ps (globalPtrBits n_max) w = offPoolOwner c U V w n_max := rfl
  have hgk := globalPtrBits_le_w henv.2.2.2.2.1 henv.2.2.2.2.2.1
  set rt := mkInitFastRt c U V w n_max base
  have hstep : ∀ j < ps, ∀ t : Memory.State,
      CostBoundedStep w (base + largeSpaceWhp c U V w n_max) t (initFreeStackBodyProg ((rt, j), ()))
        { mem := writePacked (base + offPoolFreeStack c U V w n_max) (globalPtrBits n_max) w
            t.mem j j, frontier := t.frontier } () 4 := fun j hj t => by
    unfold initFreeStackBodyProg
    simp only [pure_bind]
    exact CostBoundedStep.writePackedGen hw hgk hj hps_b
  obtain ⟨-, hvp, hf, hps_r, hout⟩ := validProg_forRangeFold_of_inv (n := ps)
    (safe := InitFreeStackBodyPre) (F := base + largeSpaceWhp c U V w n_max) (env := rt)
    (init := ())
    (fun k _ t => t.frontier = s.frontier ∧
      (∀ idx < ps, readPacked (base + offPoolFreeStack c U V w n_max) (globalPtrBits n_max) w
        t.mem idx = if idx < k then idx else 0) ∧
      ∀ a, (a < base + offPoolFreeStack c U V w n_max ∨ base + offPoolOwner c U V w n_max ≤ a) →
        t.mem a = s.mem a)
    ⟨rfl, fun idx hidx => by rw [hz idx hidx, ite_eq_right (Nat.not_lt_zero _)], fun _ _ => rfl⟩
    fun j hj _ t ⟨hf, hps, hout⟩ => by
      rw [(hstep j hj t).clientState_eq]
      refine ⟨⟨⟨c, U, V, w, n_max, henv, rfl⟩, hj⟩, (hstep j hj t).validProg, hf,
        fun idx hidx => ?_, fun a ha => ?_⟩
      · rw [readPacked_writePacked_update hw
          (lt_two_pow_globalPtrBits_of_le_n_max (hj.le.trans hps_le))
          (f := fun idx => if idx < j then idx else 0) (hps idx hidx)]
        simp only [Function.update_apply]
        split_ifs <;> omega
      · rw [← hout a ha]; exact writePacked_outside hw _ hj _ (by omega)
  exact ⟨hf, memoryCost_forRangeFoldProg_eq (fun _ _ _ => memoryCost_initFreeStackBody _ _) ps () s,
    hvp, fun idx hidx => (hps_r idx hidx).trans (ite_eq_left hidx), hout⟩

/-- Write the five non-zero initial fast-state header words (`d = (base, poolSize)`). -/
@[irreducible] private def initFastHdrsProg : ℕ × ℕ → Memory.Prog Unit
  | (base_in, ps_in) => do
    let base ← pure base_in
    let ps ← pure ps_in
    let one_v ← pure 1
    let five_v ← pure 5
    let a1 ← pure (base + hdrPoolFreeTop)
    let a4 ← pure (base + hdrRebStage)
    let a12 ← pure (base + hdrBuf0NodeAlloc)
    let a14 ← pure (base + hdrBuf1NodeAlloc)
    Memory.write base one_v
    Memory.write a1 ps
    Memory.write a4 five_v
    Memory.write a12 one_v
    Memory.write a14 one_v

private theorem realizes_initFastHdrs :
    Realizes .exact initFastHdrsProg
      (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w (base, _) _ => 3 ≤ w ∧ Fits w (base + 32))
      (fun _ _ => 0) := by
  unfold initFastHdrsProg
  realize
  all_goals (
    rcases d with ⟨base, ps⟩
    obtain ⟨hw3, hfit32⟩ := h
    first
    | fits
    | exact hfit32.of_le (by wram_omega)
  )

/-- On a zeroed header block `[base, base + 32)`, `initFastHdrsProg` writes the header words
`1, ps, 5, 1, 1` at offsets `0, 1, 4, 12, 14` in five charges and changes nothing else. -/
private theorem initFastHdrsProg_step {w F base ps : ℕ}
    (h32 : base + 32 ≤ F) (hw3 : 3 ≤ w) (hps_fit : Fits w ps) (s : Memory.State)
    (hz : ∀ off < 32, s.mem (base + off) = 0) :
    (∀ t, memoryCost (initFastHdrsProg (base, ps)) t = 5) ∧
    ∃ m, CostBoundedStep w F s (initFastHdrsProg (base, ps))
        { mem := m, frontier := s.frontier } () 5 ∧
      (∀ off < 32, m (base + off) =
        if off = 1 then ps else if off = 4 then 5
        else if off = 0 ∨ off = 12 ∨ off = 14 then 1 else 0) ∧
      ∀ a, (a < base ∨ base + 32 ≤ a) → m a = s.mem a := by
  have ha : ∀ off < 32, base + off < F := fun _ _ => by omega
  unfold initFastHdrsProg
  simp only [pure_bind]
  refine ⟨fun _ => rfl, _, CostBoundedStep.mono
    ((CostBoundedStep.memWrite (by omega : base < F) (by fits)).bind <|
      (CostBoundedStep.memWrite (ha hdrPoolFreeTop (by decide)) hps_fit).bind <|
      (CostBoundedStep.memWrite (ha hdrRebStage (by decide)) (by fits)).bind <|
      (CostBoundedStep.memWrite (ha hdrBuf0NodeAlloc (by decide)) (by fits)).bind <|
      CostBoundedStep.memWrite (ha hdrBuf1NodeAlloc (by decide)) (by fits)) le_rfl,
    fun off hoff => ?_, fun a ha => ?_⟩ <;>
  simp only [Function.update_apply, hdrPoolFreeTop, hdrRebStage, hdrBuf0NodeAlloc,
    hdrBuf1NodeAlloc] <;>
  split_ifs <;> first | omega | exact hz off hoff

/-- Initialize `emptyFastState n_max` at `base` (`d = (cp, base)`). -/
@[irreducible] def initFastGenProg : WhpCoreParams × ℕ → Memory.Prog Unit
  | d => do
    let rt ← mkInitFastRtGenProg d
    forRangeFoldProg initOmRoleBodyProg rt (ifrM rt) ()
    forRangeFoldProg initFreeStackBodyProg rt (ifrPoolSize rt) ()
    initFastHdrsProg (ifrBase rt, ifrPoolSize rt)

theorem realizes_initFastGen :
    Realizes .exact initFastGenProg
      (WordEncoding.encode (α := WhpCoreParams × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => WhpLargeEnvGen w d.1 d.2)
      (fun _ _ => 0) := by
  have hOm := realizes_forRangeFoldProg realizes_initOmRoleBody fun d s =>
    (memoryCost_initOmRoleBody d s).symm ▸ Nat.succ_le_succ (Nat.zero_le 3)
  have hFs := realizes_forRangeFoldProg realizes_initFreeStackBody fun d s =>
    (memoryCost_initFreeStackBody d s).symm ▸ Nat.succ_le_succ (Nat.zero_le 3)
  unfold initFastGenProg
  realize [realizes_mkInitFastRtGen, hOm, hFs, realizes_initFastHdrs]
  all_goals (
    rcases d with ⟨cp, base⟩
    obtain ⟨c, U, V, w₀, n_max, henv, rfl⟩ := h
    obtain rfl := henv.2.2.1
    have hth := henv.2.2.2.1
    have hw3 := WhpLargeEnv.three_le_w henv
    have h32_sp : 32 ≤ largeSpaceWhp c U V w n_max := by wram_omega
    obtain ⟨hmk_st, hmk_res, _, _⟩ := mkInitFastRtGenProg_spec (c := c) (U := U) (V := V)
      (w := w) (n_max := n_max) (base := base) hth s
    simp only [hmk_st, hmk_res] at *
    try dsimp only [mkInitFastRt, ifrBase, ifrM, ifrPoolSize] at *
    first
    | exact ⟨c, U, V, w, n_max, henv, rfl⟩
    | exact forRangeFoldSafe_of_inv (fun _ _ _ => True) trivial fun k hk _ _ _ =>
        ⟨⟨⟨c, U, V, w, n_max, henv, rfl⟩, hk⟩, trivial⟩
    | exact hw3
    | exact henv.fits_largeSpace.of_le (by omega)
  )

/-- Exact specification of `initFastGenProg`: starting from zeroed headers `[base, base + 32)` and
zeroed body `[base + offQuotWhp c w n_max, base + largeSpaceWhp c U V w n_max)` with
`SeedWhpMemRep` on `[base + 32, base + offQuotWhp c w n_max)`, establishes `FastMemRep` for
`emptyFastState n_max` in `initFastCostWhp n_max` deterministic memory operations. -/
theorem initFastGenProg_spec {c U V w n_max base : ℕ} {θ : SeedWhp c U n_max}
    {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hz_hdr : ∀ a, base ≤ a → a < base + 32 → s.mem a = 0)
    (hz_body : ∀ a, base + offQuotWhp c w n_max ≤ a →
      a < base + largeSpaceWhp c U V w n_max → s.mem a = 0) :
    let prog := initFastGenProg (mkWhpCoreParams c U V w n_max, base)
    let s' := (Memory.spec 0).clientState s prog
    SeedWhpMemRep base c U w n_max θ s'.mem ∧
    FastMemRep base c U V w n_max (emptyFastState n_max) s'.mem ∧
    s'.frontier = s.frontier ∧
    memoryCost prog s = initFastCostWhp n_max ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    (∀ a, (a < base ∨ base + largeSpaceWhp c U V w n_max ≤ a) → s'.mem a = s.mem a) := by
  have hw := henv.2.1
  obtain ⟨hq_end, hv_end, _, hls_end, _, _, hbp_end, _, hpo_end, _, _, _, htc0_end, htc1_end,
    htm0_end, htm1_end, _, _⟩ := WhpLargeEnv.seg_end_le c U V w n_max
  have hch := largeOffsetChain c U V w n_max
  set rt := mkInitFastRt c U V w n_max base
  have hmk := mkInitFastRtGenProg_spec (c := c) (U := U) (V := V) (w := w) (n_max := n_max)
    (base := base) henv.2.2.2.1 s
  -- The run: two loops fill the bucket-metadata and pool-free-stack tables of the zeroed body,
  -- then the header words are written.
  set p1 := forRangeFoldProg initOmRoleBodyProg rt (numBucketsWhp n_max) ()
  set p2 := forRangeFoldProg initFreeStackBodyProg rt (poolSizeWhp n_max) ()
  obtain ⟨hf1, hmc1, hvp1, hbm1, hout1⟩ :=
    initOmRoleLoop_spec henv s fun idx (hidx : idx < 16 * numBucketsWhp n_max) =>
      readPacked_eq_zero_of_zero_range hw hidx fun a ha1 ha2 => hz_body a (by omega) (by omega)
  set s1 := (Memory.spec 0).clientState s p1
  obtain ⟨hf2, hmc2, hvp2, hps2, hout2⟩ :=
    initFreeStackLoop_spec henv s1 fun idx (hidx : idx < poolSizeWhp n_max) =>
      readPacked_eq_zero_of_zero_range hw hidx fun a ha1 ha2 =>
        (hout1 a (Or.inr (by omega))).trans (hz_body a (by omega) (by omega))
  set s2 := (Memory.spec 0).clientState s1 p2
  obtain ⟨hmc3, m, h3, hhdr, hkeep⟩ := initFastHdrsProg_step
    (F := base + largeSpaceWhp c U V w n_max) (base := base) (ps := poolSizeWhp n_max) (by omega)
    (WhpLargeEnv.three_le_w henv) (henv.fits_of_le_n_max (Nat.sub_le _ _)) s2 fun off hoff =>
      (hout2 _ (Or.inl (by omega))).trans
        ((hout1 _ (Or.inl (by omega))).trans (hz_hdr _ (by omega) (by omega)))
  obtain ⟨hst, -, -, hvp⟩ : CostBoundedStep w (base + largeSpaceWhp c U V w n_max) s
      (initFastGenProg (mkWhpCoreParams c U V w n_max, base))
      { mem := m, frontier := s2.frontier } () (0 + (4 * numBucketsWhp n_max +
        (4 * poolSizeWhp n_max + 5))) := by
    unfold initFastGenProg
    exact (CostBoundedStep.of hmk).bind <|
      (⟨rfl, rfl, hmc1.le, hvp1⟩ : CostBoundedStep _ _ s p1 s1 _ _).bind <|
      (⟨rfl, rfl, hmc2.le, hvp2⟩ : CostBoundedStep _ _ s1 p2 s2 _ _).bind h3
  -- Outside the header block and the two filled tables, the memory is the initial one.
  have hm : ∀ a, (a < base ∨ base + 32 ≤ a) →
      (a < base + offBktMeta c U V w n_max ∨ base + offFbStart c U V w n_max ≤ a) →
      (a < base + offPoolFreeStack c U V w n_max ∨ base + offPoolOwner c U V w n_max ≤ a) →
      m a = s.mem a := fun a h0 h1 h2 => (hkeep a h0).trans ((hout2 a h2).trans (hout1 a h1))
  -- So every other packed table of the body reads `0`.
  have rz : ∀ {off k N idx}, idx < N → offQuotWhp c w n_max ≤ off ∧
      off + packedWords N k w ≤ largeSpaceWhp c U V w n_max ∧
      (off + packedWords N k w ≤ offBktMeta c U V w n_max ∨ offFbStart c U V w n_max ≤ off) ∧
      (off + packedWords N k w ≤ offPoolFreeStack c U V w n_max ∨
        offPoolOwner c U V w n_max ≤ off) →
      readPacked (base + off) k w m idx = 0 := fun hidx hoff =>
    readPacked_eq_zero_of_zero_range hw hidx fun a ha1 ha2 =>
      (hm a (by omega) (by omega) (by omega)).trans (hz_body a (by omega) (by omega))
  have hbm : ∀ idx < 16 * numBucketsWhp n_max,
      readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w m idx =
        if idx % 16 = 4 ∧ idx / 16 < numBucketsWhp n_max then 1 else 0 := fun idx hidx =>
    (readPacked_congr hw (fun a ⟨ha1, ha2⟩ => (hkeep a (Or.inr (by omega))).trans
      (hout2 a (Or.inl (by omega)))) hidx).trans (hbm1 idx hidx)
  have hps : ∀ j < poolSizeWhp n_max,
      readPacked (base + offPoolFreeStack c U V w n_max) (globalPtrBits n_max) w m j = j :=
    fun j hj => (readPacked_congr hw (fun a ⟨ha1, ha2⟩ => hkeep a (Or.inr (by omega))) hj).trans
      (hps2 j hj)
  have hmt_pos : 1 ≤ maxTrieNodesWhp c n_max := by wram_omega
  have hbuf : ∀ ep, ep = 0 ∨ ep = 1 → BufTrieMemRep base c U V w n_max ep emptyBufTrie m := by
    rintro ep (rfl | rfl) <;> dsimp only [BufTrieMemRep, emptyBufTrie] <;>
      simp only [Nat.one_ne_zero, ↓reduceIte] <;>
      exact ⟨hmt_pos, Nat.zero_le _, hhdr _ (by decide), hhdr _ (by decide),
        fun u hu ch hch => rz (show u * 2 ^ bCharWhp n_max + ch < trieChildEntriesWhp c n_max from
          mul_add_lt_mul_bound hu hch) (by omega), fun u h1 hlt => by omega,
        fun u hu => ⟨rz (show 4 * u + 2 < 6 * maxTrieNodesWhp c n_max by omega) (by omega),
          fun h => absurd rfl h⟩, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  dsimp only
  rw [hst]
  refine ⟨SeedWhpMemRep.congr_hash hw
      (fun a ha1 ha2 => (hm a (by omega) (by omega) (by omega)).symm) hseed, ?_,
    hf2.trans hf1, ?_, hvp, fun a ha => hm a (by omega) (by omega) (by omega)⟩
  · dsimp only [emptyFastState]
    refine ⟨⟨Nat.zero_le _, hhdr _ (by decide), hhdr _ (by decide), hhdr _ (by decide),
      hhdr _ (by decide), hhdr _ (by decide), hhdr _ (by decide), hhdr _ (by decide),
      hhdr _ (by decide), hhdr _ (by decide), hhdr _ (by decide), hhdr _ (by decide),
      hhdr _ (by decide)⟩, fun b hb => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨fun i hi => ⟨rz hi (by omega), rz hi (by omega)⟩,
      fun b hb loc hloc => rz (mul_add_lt_mul_bound hb hloc) (by omega),
      fun b hb k hk => rz (mul_add_lt_mul_bound hb hk) (by omega),
      fun j hj => ⟨(hps j hj).trans (ite_eq_left hj).symm, rz hj (by omega)⟩,
      fun sIdx hsIdx => ⟨Nat.zero_le _, ?_, ?_, fun _ h => absurd h (Nat.not_lt_zero _)⟩,
      hbuf 0 (.inl rfl), hbuf 1 (.inr rfl), fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩
    -- The remaining entries are bucket-metadata words: `overmarsRole` is `1`, the rest `0`.
    all_goals
      rw [hbm _ (by omega)]
      split_ifs <;> (first | rfl | omega)
  · unfold initFastGenProg
    simp only [memoryCost_bind', hmk.1, hmk.2.1, hmk.2.2.1]
    dsimp only [mkInitFastRt, ifrBase, ifrM, ifrPoolSize, p1, p2, s1, s2, rt] at hmc1 hmc2 hmc3 ⊢
    rw [hmc1, hmc2, hmc3, initFastCostWhp]
    omega


end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp
