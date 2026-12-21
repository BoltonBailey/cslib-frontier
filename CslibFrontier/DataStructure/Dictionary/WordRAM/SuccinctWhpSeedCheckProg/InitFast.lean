/-
Copyright (c) 2026 Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpSmallCsrProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.Frame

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
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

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
  simp only [mkInitFastRtGenProg, wp_large_w hth, wp_large_M hth, wp_large_poolSize hth,
    wp_large_globalPtrBits hth, wp_large_offBktMeta hth, wp_large_offPoolFreeStack hth, pure_bind]
  exact ⟨rfl, rfl, rfl, validProg_pure _⟩

/-- Shared `forRangeFoldProg` certification for loops writing one `globalPtrBits`-wide packed word
per iteration across a zeroed segment `[off, offEnd)` in `4 * N` memory operations. -/
private theorem initPackedLoop_spec {c U V w n_max base : ℕ}
    (off N M_arr : ℕ)
    (body : (InitFastRt × ℕ) × Unit → Memory.Prog Unit)
    (idxFn valFn : ℕ → ℕ) (inv : ℕ → ℕ → ℕ)
    (henv : WhpLargeEnv c U V w n_max w base) (s : Memory.State)
    (hz : ∀ a, base + off ≤ a → a < base + (off + packedWords M_arr (globalPtrBits n_max) w) →
      s.mem a = 0)
    (hval_lt : ∀ k < N, valFn k < 2 ^ globalPtrBits n_max)
    (hbody : ∀ k, body ((mkInitFastRt c U V w n_max base, k), ()) =
      writePackedGenProg ((((base, off), (globalPtrBits n_max, w)), idxFn k), valFn k))
    (hidx_lt : ∀ k < N, idxFn k < M_arr := by exact fun _ _ => by omega)
    (hseg : off + packedWords M_arr (globalPtrBits n_max) w ≤ largeSpaceWhp c U V w n_max := by
      omega)
    (hinv0 : ∀ idx, inv 0 idx = 0 := by exact fun _ => by grind)
    (hupd : ∀ k < N, ∀ idx < M_arr,
      Function.update (inv k) (idxFn k) (valFn k) idx = inv (k + 1) idx := by
      exact fun _ _ _ _ => by grind) :
    let prog := forRangeFoldProg body (mkInitFastRt c U V w n_max base) N ()
    let s' := (Memory.spec 0).clientState s prog
    CostBoundedStep w (base + largeSpaceWhp c U V w n_max) s prog s' () (4 * N) ∧
    memoryCost prog s = 4 * N ∧
    s'.frontier = s.frontier ∧
    (∀ idx < M_arr, readPacked (base + off) (globalPtrBits n_max) w s'.mem idx = inv N idx) ∧
    (∀ a, (a < base + off ∨ base + (off + packedWords M_arr (globalPtrBits n_max) w) ≤ a) →
      s'.mem a = s.mem a) := by
  have hw := henv.2.1
  have hgk := globalPtrBits_le_w henv.2.2.2.2.1 henv.2.2.2.2.2.1
  have hmc := memoryCost_forRangeFoldProg_eq (body := body) (env := mkInitFastRt c U V w n_max base)
    (fun k _ t => by rw [hbody k, memoryCost_writePackedGen]) N () s
  obtain ⟨-, hvp, hf, hr, hout⟩ := validProg_forRangeFold_of_inv (w := w) (n := N) (body := body)
    (safe := fun _ _ _ => True) (F := base + largeSpaceWhp c U V w n_max)
    (env := mkInitFastRt c U V w n_max base) (init := ())
    (fun k _ t => t.frontier = s.frontier ∧
      (∀ idx < M_arr, readPacked (base + off) (globalPtrBits n_max) w t.mem idx = inv k idx) ∧
      ∀ a, (a < base + off ∨ base + (off + packedWords M_arr (globalPtrBits n_max) w) ≤ a) →
        t.mem a = s.mem a)
    ⟨rfl, fun idx hidx => (readPacked_eq_zero_of_zero_range hw hidx fun a _ _ =>
      hz a (by omega) (by omega)).trans (hinv0 idx).symm, fun _ _ => rfl⟩
    fun k hk ⟨⟩ t ⟨hf, hcur, hout⟩ => by
      rw [hbody k, clientState_writePackedGen]
      exact ⟨trivial, validProg_writePacked hw hgk (hidx_lt k hk) (by omega), hf,
        fun idx hidx => (readPacked_writePacked_update hw (hval_lt k hk) (hcur idx hidx)).trans
          (hupd k hk idx hidx),
        fun a ha => (writePacked_outside hw _ (hidx_lt k hk) _ (by omega)).trans (hout a ha)⟩
  exact ⟨⟨rfl, rfl, hmc.le, hvp⟩, hmc, hf, hr, hout⟩

/-- Step writing `overmarsRole b := 1` at `16 * b + 4` in `offBktMeta` (`d = ((rt, b), ())`). -/
@[irreducible] private def initOmRoleBodyProg : (InitFastRt × ℕ) × Unit → Memory.Prog Unit
  | ((rt, b_in), ()) => do
    let b ← pure b_in
    let one_v ← pure 1
    let idx ← pure (16 * b + 4)
    writePackedGenProg ((((ifrBase rt, ifrOffBm rt), (ifrGBits rt, ifrW rt)), idx), one_v)

private theorem initOmRoleBodyProg_eq (rt : InitFastRt) (b : ℕ) :
    initOmRoleBodyProg ((rt, b), ()) =
      writePackedGenProg
        ((((ifrBase rt, ifrOffBm rt), (ifrGBits rt, ifrW rt)), 16 * b + 4), 1) := by
  simp only [initOmRoleBodyProg, pure_bind]

private def InitOmRoleBodyPre (w : ℕ) (d : (InitFastRt × ℕ) × Unit) (_s : Memory.State) : Prop :=
  InitFastRtEnv w d.1.1 ∧ d.1.2 < ifrM d.1.1

private theorem realizes_initOmRoleBody :
    Realizes .exact initOmRoleBodyProg
      (WordEncoding.encode (α := (InitFastRt × ℕ) × Unit))
      (WordEncoding.encode (α := Unit))
      InitOmRoleBodyPre
      (fun _ _ => 0) := by
  unfold initOmRoleBodyProg
  realize [realizes_writePackedGen] cases ⟨⟨rt, b⟩, ⟨⟩⟩
  all_goals
    obtain ⟨⟨c, U, V, _, n_max, henv, heq⟩, hb_lt⟩ := h
    obtain rfl := henv.2.2.1
    generalize ifrBase rt = base at henv heq
    subst heq
    have := sixteen_mul_numBuckets_le_n_max henv.2.2.2.1
    dsimp only [mkInitFastRt, ifrBase, ifrW, ifrM, ifrGBits, ifrOffBm] at hb_lt ⊢
    first
    | exact henv.fits_const (by decide) | exact henv.fits_of_le_n_max (by omega)
    | exact henv.packed_safe_of_le (globalPtrBits_le_w henv.2.2.2.2.1 henv.2.2.2.2.2.1)
        (by omega : 16 * b + 4 < 16 * numBucketsWhp n_max)
        (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.2.1

/-- Step writing `poolFreeStack j := j` in `offPoolFreeStack` (`d = ((rt, j), ())`). -/
@[irreducible] private def initFreeStackBodyProg : (InitFastRt × ℕ) × Unit → Memory.Prog Unit
  | ((rt, j_in), ()) => do
    let j ← pure j_in
    writePackedGenProg ((((ifrBase rt, ifrOffPs rt), (ifrGBits rt, ifrW rt)), j), j)

private theorem initFreeStackBodyProg_eq (rt : InitFastRt) (j : ℕ) :
    initFreeStackBodyProg ((rt, j), ()) =
      writePackedGenProg ((((ifrBase rt, ifrOffPs rt), (ifrGBits rt, ifrW rt)), j), j) := by
  simp only [initFreeStackBodyProg, pure_bind]

private def InitFreeStackBodyPre (w : ℕ) (d : (InitFastRt × ℕ) × Unit) (_s : Memory.State) : Prop :=
  InitFastRtEnv w d.1.1 ∧ d.1.2 < ifrPoolSize d.1.1

private theorem realizes_initFreeStackBody :
    Realizes .exact initFreeStackBodyProg
      (WordEncoding.encode (α := (InitFastRt × ℕ) × Unit))
      (WordEncoding.encode (α := Unit))
      InitFreeStackBodyPre
      (fun _ _ => 0) := by
  unfold initFreeStackBodyProg
  realize [realizes_writePackedGen] cases ⟨⟨rt, j⟩, ⟨⟩⟩
  obtain ⟨⟨c, U, V, _, n_max, henv, heq⟩, hj_lt⟩ := h
  obtain rfl := henv.2.2.1
  generalize ifrBase rt = base at henv heq
  subst heq
  dsimp only [mkInitFastRt, ifrBase, ifrW, ifrPoolSize, ifrGBits, ifrOffPs] at hj_lt ⊢
  exact henv.packed_safe_of_le (globalPtrBits_le_w henv.2.2.2.2.1 henv.2.2.2.2.2.1) hj_lt
    (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.2.2.2.2.1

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

/-- On a zeroed header block `[base, base + 32)`, `initFastHdrsProg` writes the header words
`1, poolSizeWhp n_max, 5, 1, 1` at offsets `0, 1, 4, 12, 14` in five charges and changes nothing
else. -/
private theorem initFastHdrsProg_step {c U V w n_max base : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) (s : Memory.State)
    (hz : ∀ off < 32, s.mem (base + off) = 0) :
    (∀ t, memoryCost (initFastHdrsProg (base, poolSizeWhp n_max)) t = 5) ∧
    ∃ m, CostBoundedStep w (base + largeSpaceWhp c U V w n_max) s
        (initFastHdrsProg (base, poolSizeWhp n_max))
        { mem := m, frontier := s.frontier } () 5 ∧
      (∀ off < 32, m (base + off) =
        if off = 1 then poolSizeWhp n_max else if off = 4 then 5
        else if off = 0 ∨ off = 12 ∨ off = 14 then 1 else 0) ∧
      ∀ a, (a < base ∨ base + 32 ≤ a) → m a = s.mem a := by
  have ha (off : ℕ) (h : off < 32 := by decide) :=
    Nat.add_lt_add_left (h.trans_le (headerWords_le_largeSpaceWhp c U V w n_max)) base
  simp only [initFastHdrsProg, pure_bind]
  refine ⟨fun _ => rfl, _, CostBoundedStep.mono
    ((CostBoundedStep.memWrite (ha 0) (henv.fits_const (by decide))).bind <|
      (CostBoundedStep.memWrite (ha hdrPoolFreeTop)
        (henv.fits_of_le_n_max (Nat.sub_le _ _))).bind <|
      (CostBoundedStep.memWrite (ha hdrRebStage) (henv.fits_const (by decide))).bind <|
      (CostBoundedStep.memWrite (ha hdrBuf0NodeAlloc) (henv.fits_const (by decide))).bind <|
      CostBoundedStep.memWrite (ha hdrBuf1NodeAlloc) (henv.fits_const (by decide))) le_rfl,
    fun off hoff => ?_, fun a ha => ?_⟩ <;>
  simp only [Function.update_apply, hdrPoolFreeTop, hdrRebStage, hdrBuf0NodeAlloc,
    hdrBuf1NodeAlloc] <;>
  split_ifs <;> first | rfl | omega | exact hz off hoff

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
  unfold initFastGenProg initFastHdrsProg
  realize [realizes_mkInitFastRtGen,
    realizes_forRangeFoldProg realizes_initOmRoleBody
      (fun ⟨⟨_, _⟩, ⟨⟩⟩ _ => by simp [initOmRoleBodyProg_eq, memoryCost_writePackedGen]),
    realizes_forRangeFoldProg realizes_initFreeStackBody
      (fun ⟨⟨_, _⟩, ⟨⟩⟩ _ => by simp [initFreeStackBodyProg_eq, memoryCost_writePackedGen])]
    cases ⟨cp, base⟩
  all_goals
    obtain ⟨c, U, V, _, n_max, henv, rfl⟩ := h
    obtain rfl := henv.2.2.1
    have hmk := mkInitFastRtGenProg_spec (U := U) (V := V) (w := w) (base := base) henv.2.2.2.1 s
    simp only [hmk.1, hmk.2.1, mkInitFastRt, ifrBase, ifrM, ifrPoolSize] at *
    first
    | exact henv.fits_const (by decide) | exact henv.fits_hdr_addr (by decide)
    | exact forRangeFoldSafe_of_inv (fun _ _ _ => True) trivial fun _ hk _ _ _ =>
        ⟨⟨⟨c, U, V, w, n_max, henv, rfl⟩, hk⟩, trivial⟩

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
  have hch := largeOffsetChain c U V w n_max
  set rt := mkInitFastRt c U V w n_max base
  have hmk := mkInitFastRtGenProg_spec (U := U) (V := V) (w := w) (base := base) henv.2.2.2.1 s
  obtain ⟨h1, hmc1, hf1, hbm1, hout1⟩ := initPackedLoop_spec (offBktMeta c U V w n_max)
    (numBucketsWhp n_max) (16 * numBucketsWhp n_max) initOmRoleBodyProg (fun b => 16 * b + 4)
    (fun _ => 1) (fun k idx => if idx % 16 = 4 ∧ idx / 16 < k then 1 else 0) henv s
    (fun a _ _ => hz_body a (by omega) (by omega))
    (fun _ _ => Nat.one_lt_two_pow (globalPtrBits_pos_of_large henv.2.2.2.1).ne')
    (initOmRoleBodyProg_eq rt)
  set s1 := (Memory.spec 0).clientState s
    (forRangeFoldProg initOmRoleBodyProg rt (numBucketsWhp n_max) ())
  obtain ⟨h2, hmc2, hf2, hps2, hout2⟩ := initPackedLoop_spec (offPoolFreeStack c U V w n_max)
    (poolSizeWhp n_max) (poolSizeWhp n_max) initFreeStackBodyProg (fun j => j) (fun j => j)
    (fun k idx => if idx < k then idx else 0) henv s1
    (fun a _ _ => (hout1 a (Or.inr (by omega))).trans (hz_body a (by omega) (by omega)))
    (fun _ hk => lt_two_pow_globalPtrBits_of_le_n_max (hk.le.trans (Nat.sub_le _ _)))
    (initFreeStackBodyProg_eq rt)
  set s2 := (Memory.spec 0).clientState s1
    (forRangeFoldProg initFreeStackBodyProg rt (poolSizeWhp n_max) ())
  obtain ⟨hmc3, m, h3, hhdr, hkeep⟩ := initFastHdrsProg_step henv s2 fun off hoff =>
    (hout2 _ (Or.inl (by omega))).trans
      ((hout1 _ (Or.inl (by omega))).trans (hz_hdr _ (by omega) (by omega)))
  have hrun : CostBoundedStep w (base + largeSpaceWhp c U V w n_max) s
      (initFastGenProg (mkWhpCoreParams c U V w n_max, base))
      { mem := m, frontier := s2.frontier } ()
      (0 + (4 * numBucketsWhp n_max + (4 * poolSizeWhp n_max + 5))) := by
    unfold initFastGenProg
    exact (CostBoundedStep.of hmk).bind (h1.bind (h2.bind h3))
  have hm (a : ℕ) (h0 : a < base ∨ base + 32 ≤ a := by omega)
      (h1 : a < base + offBktMeta c U V w n_max ∨
        base + offFbStart c U V w n_max ≤ a := by omega)
      (h2 : a < base + offPoolFreeStack c U V w n_max ∨
        base + offPoolOwner c U V w n_max ≤ a := by omega) :=
    (hkeep a h0).trans ((hout2 a (by omega)).trans (hout1 a (by omega)))
  have rz {off k N idx : ℕ} (hidx : idx < N)
      (hoff : ∀ a, base + off ≤ a → a < base + off + packedWords N k w → m a = 0 := by
        exact fun a _ _ => (hm a).trans (hz_body a (by omega) (by omega))) :=
    readPacked_eq_zero_of_zero_range hw hidx hoff
  have hbm (idx : ℕ) (hidx : idx < 16 * numBucketsWhp n_max) :=
    (readPacked_congr hw (fun a _ =>
      (hkeep a (Or.inr (by omega))).trans (hout2 a (Or.inl (by omega)))) hidx).trans
      (hbm1 idx hidx)
  have hh (k : ℕ) (hk : k < 32 := by decide) := hhdr k hk
  have hbuf {ep : ℕ} (hep : ep = 0 ∨ ep = 1) :
      BufTrieMemRep base c U V w n_max ep emptyBufTrie m := by
    rcases hep with rfl | rfl <;>
      simp only [BufTrieMemRep, emptyBufTrie, Nat.one_ne_zero, ↓reduceIte] <;>
      exact ⟨Nat.le_add_left 1 _, Nat.zero_le _, hh _, hh _,
        fun u hu ch hch => rz (show u * 2 ^ bCharWhp n_max + ch < trieChildEntriesWhp c n_max from
          mul_add_lt_mul_bound hu hch), fun _ h1 hlt => by omega,
        fun u hu => ⟨rz (show 4 * u + 2 < 6 * maxTrieNodesWhp c n_max from
          Nat.lt_of_lt_of_le (by omega)
            (Nat.le_mul_of_pos_right 6 (Nat.le_add_left 1 _))), by simp⟩, by simp⟩
  dsimp only
  rw [hrun.clientState_eq]
  refine ⟨SeedWhpMemRep.congr_hash hw (fun a _ _ => (hm a).symm) hseed, ?_, hf2.trans hf1, by
      simp only [initFastGenProg, memoryCost_bind', hmk.1, hmk.2.1, hmk.2.2.1, hmc3,
        initFastCostWhp, mkInitFastRt, ifrBase, ifrM, ifrPoolSize, s1, rt] at hmc1 hmc2 ⊢
      omega, hrun.validProg, fun a _ => hm a⟩
  refine ⟨⟨Nat.zero_le _, hh 0, hh 1, hh 2, hh 3, hh 4, hh 5, hh 6, hh 7, hh 8, hh 9, hh 10,
      hh 11⟩, fun b hb => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨fun _ hi => ⟨rz hi, rz hi⟩, fun _ hb _ hloc => rz (mul_add_lt_mul_bound hb hloc),
    fun _ hb _ hk => rz (mul_add_lt_mul_bound hb hk),
    fun j hj => ⟨(readPacked_congr hw (fun a _ => hkeep a (Or.inr (by omega))) hj).trans
      (hps2 j hj), rz hj⟩,
    fun sIdx hsIdx => ⟨Nat.zero_le _, ?_, ?_, by simp [emptyFastState, zeroBTreeSlice]⟩,
    hbuf (.inl rfl), hbuf (.inr rfl), by simp [emptyFastState]⟩⟩
  all_goals
    rw [hbm _ (by omega)]
    simp only [emptyFastState, zeroBTreeSlice]
    split_ifs <;> omega


end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp
