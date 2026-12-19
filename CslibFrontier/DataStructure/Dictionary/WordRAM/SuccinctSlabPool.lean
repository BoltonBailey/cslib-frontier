/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctSlabBijection
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.ValidProg
import CslibFrontier.Tactic.WramOmega

/-!
# `Memory.Prog` Slab-Stack Metadata Operations (`gmPushSlabProg`, `gmPopSlabProg`)

This module defines the `Memory.Prog` operations that push and pop full-slab descriptors in
`GlobalMeta` (`gmPushSlabProg`, `gmUnlinkTopSlabProg`, `gmCompactSlabProg`, `gmPopSlabProg`),
proves their exact pure effects (`gmPushSlab`, `gmUnlinkTopSlab`, `gmCompactSlab`, `gmPopSlab`),
and certifies them via the `realize` tactic.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.gmPushSlabProg`: `Memory.Prog` operation
  allocating `p_new = gm 0` as the new top slab of bucket `b`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.gmUnlinkTopSlabProg`: `Memory.Prog` operation
  unlinking the top slab of bucket `b`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.gmCompactSlabProg`: `Memory.Prog` operation
  compacting `p_last = gm 0 - 1` into `p_del`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.gmPopSlabProg`: `Memory.Prog` operation popping
  the top slab of bucket `b` and compacting the slab pool.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.gmPushSlabProg_effect`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.realizesBounded_gmPushSlab`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.validProg_gmPushSlab`: slice-polymorphic effect,
  `RealizesBounded`, and `ValidProg` certificates for `gmPushSlabProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.gmUnlinkTopSlabProg_effect`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.gmCompactSlabProg_effect`: effects of the two
  stages of `gmPopSlabProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.gmPopSlabProg_effect`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.realizes_gmPopSlabGen`: effect and `Realizes`
  certificate for `gmPopSlabProg`.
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

/-! ## Section 1: Conditional `writeGMProg` helpers -/

theorem gmFrame_writeGMProg_ite {U V w n_max h_space base idx val : ℕ}
    (P : Prop) [Decidable P] (hw : 0 < w) (hidx : P → idx < globalMetaLen n_max)
    (s : Memory.State) :
    GmFrame U V w n_max h_space base s ((Memory.spec 0).clientState s
      (if P then writeGMProg U V w n_max h_space ((base, idx), val) else pure () :
        Memory.Prog Unit)) := by
  split_ifs with hP
  · exact gmFrame_writeGMProg hw (hidx hP) s
  · exact GmFrame.refl s

theorem gmAt_writeGMProg_ite {U V w n_max h_space base idx val : ℕ}
    (P : Prop) [Decidable P] (hw : 0 < w)
    (hidx : P → idx < globalMetaLen n_max) (hval : P → val < 2 ^ globalPtrBits n_max)
    (s : Memory.State) :
    gmAt base U V w n_max h_space ((Memory.spec 0).clientState s
        (if P then writeGMProg U V w n_max h_space ((base, idx), val) else pure () :
          Memory.Prog Unit)).mem =
      if P then Function.update (gmAt base U V w n_max h_space s.mem) idx val
      else gmAt base U V w n_max h_space s.mem := by
  split_ifs with hP
  · exact gmAt_writeGMProg hw (hidx hP) (hval hP) s
  · rfl

theorem writeGMProg_ite_effect {U V w n_max h_space base idx val : ℕ}
    (P : Prop) [Decidable P] (hw : 0 < w)
    (hidx : P → idx < globalMetaLen n_max) (hval : P → val < 2 ^ globalPtrBits n_max)
    (s : Memory.State) :
    let prog : Memory.Prog Unit :=
      if P then writeGMProg U V w n_max h_space ((base, idx), val) else pure ()
    let s' := (Memory.spec 0).clientState s prog
    s'.frontier = s.frontier ∧
    (∀ a, ¬(base + offGM U V w n_max h_space ≤ a ∧
        a < base + totalSpace U V w n_max h_space) → s'.mem a = s.mem a) ∧
    quotAt base U w n_max h_space s'.mem = quotAt base U w n_max h_space s.mem ∧
    valAt base U V w n_max h_space s'.mem = valAt base U V w n_max h_space s.mem ∧
    lmAt base U V w n_max h_space s'.mem = lmAt base U V w n_max h_space s.mem ∧
    gmAt base U V w n_max h_space s'.mem =
      if P then Function.update (gmAt base U V w n_max h_space s.mem) idx val
      else gmAt base U V w n_max h_space s.mem :=
  (gmFrame_writeGMProg_ite P hw hidx s).effect hw (gmAt_writeGMProg_ite P hw hidx hval s)

-- Replace the entire conditional before normalizing packed parameter projections. Reducing only
-- its proposition can leave the hidden decision instance stuck on `dpDirSlabs` at the
-- transparency used by `rw` and `split_ifs`.
private theorem ite_dirSlabs_mk {α : Sort*} (U V w n_max h_space q : ℕ) (t e : α) :
    (if q < dpDirSlabs (mkDictParams U V w n_max h_space) then t else e) =
      (if q < dirSlabsPerBucket n_max then t else e) := rfl

private theorem gmSlabMeta_lt {n_max p : ℕ} (hb_pos : 0 < bucketBits n_max)
    (hp : p < maxFullSlabs n_max) :
    gmSlabMetaBase n_max + 4 * p < globalMetaLen n_max ∧
    gmSlabMetaBase n_max + 4 * p + 1 < globalMetaLen n_max ∧
    gmSlabMetaBase n_max + 4 * p + 2 < globalMetaLen n_max ∧
    gmSlabMetaBase n_max + 4 * p + 3 < globalMetaLen n_max :=
  ⟨gmSlabOwnerBIdx_lt hb_pos hp, gmSlabOwnerSIdx_lt hb_pos hp,
    gmSlabBelowIdx_lt hb_pos hp, gmSlabAboveIdx_lt hb_pos hp⟩

private theorem gmSlabMeta_ge (n_max p : ℕ) :
    gmSlabMetaBase n_max ≤ gmSlabOwnerBIdx n_max p ∧
    gmSlabMetaBase n_max ≤ gmSlabOwnerSIdx n_max p ∧
    gmSlabMetaBase n_max ≤ gmSlabBelowIdx n_max p ∧
    gmSlabMetaBase n_max ≤ gmSlabAboveIdx n_max p := by
  unfold gmSlabOwnerBIdx gmSlabOwnerSIdx gmSlabBelowIdx gmSlabAboveIdx
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem readGM_eq {U V w n_max h_space base idx : ℕ} (s : Memory.State)
    (hidx : idx < globalMetaLen n_max) (val : ℕ)
    (hval : gmAt base U V w n_max h_space s.mem idx = val) :
    (Memory.spec 0).clientResult s (readGMProg U V w n_max h_space (base, idx)) = val :=
  (clientResult_readGMProg s hidx).trans hval

/-! ## Section 2: Slice-polymorphic `gmPushSlabProg` (`GmParams`) -/

attribute [local valid_prog] validProg_pure validProg_bind validProg_ite
  validProg_readGmSlice validProg_writeGmSlice clientState_readGmSliceProg

/-- Slice-polymorphic `Memory.Prog` operation allocating a new full slab `p_new = gm 0` as the new
top slab `s_new = gm (gmQIdx b)` of bucket `b` in the `GlobalMeta` slice `(gp, base)`. -/
@[expose]
def gmPushSlabProg : (GmParams × ℕ) × ℕ → Memory.Prog Unit
  | ((gp, base), b) => do
    let q_b ← readGmSliceProg ((gp, base), 4 + 3 * b)
    let p_new ← readGmSliceProg ((gp, base), 0)
    let top_old ← readGmSliceProg ((gp, base), 4 + 3 * b + 2)
    writeGmSliceProg (((gp, base), gp.gmSlabMetaBase + 4 * p_new), b)
    writeGmSliceProg (((gp, base), gp.gmSlabMetaBase + 4 * p_new + 1), q_b)
    writeGmSliceProg (((gp, base), gp.gmSlabMetaBase + 4 * p_new + 2), top_old)
    (if 0 < q_b then
      writeGmSliceProg (((gp, base), gp.gmSlabMetaBase + 4 * top_old + 3), p_new)
    else pure ()) >>= fun _ => do
    (if q_b < gp.dirSlabs then
      writeGmSliceProg (((gp, base), gp.gmSlabDirBase + b * gp.dirSlabs + q_b), p_new)
    else pure ()) >>= fun _ => do
    writeGmSliceProg (((gp, base), 4 + 3 * b + 2), p_new)
    writeGmSliceProg (((gp, base), 4 + 3 * b), q_b + 1)
    writeGmSliceProg (((gp, base), 0), p_new + 1)

theorem memoryCost_gmPushSlabProg_le (d : (GmParams × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (gmPushSlabProg d) s ≤ 38 := by
  rcases d with ⟨⟨gp, base⟩, b⟩
  dsimp only [gmPushSlabProg]
  simp only [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, memoryCost_readGmSliceProg,
    memoryCost_writeGmSliceProg]
  split_ifs <;> simp only [memoryCost_writeGmSliceProg, memoryCost_pure] <;> omega

/-- Precondition for slice-polymorphic `gmPushSlabProg`. -/
@[expose]
def GmPushSlabPre (w : ℕ) : (GmParams × ℕ) × ℕ → Memory.State → Prop
  | ((gp, base), b), s =>
    let gm := gmSliceAt (base + gp.offGM) gp.nMax gp.w s.mem
    GmEnv w gp base ∧
    SlabBijection gp.nMax gm (fun b' => gm (gmQIdx b')) (gm 0) ∧
    b < numBuckets gp.nMax ∧
    gm 0 < maxFullSlabs gp.nMax ∧
    0 < bucketBits gp.nMax

/-- Under `SlabBijection` and `gm 0 < maxFullSlabs N` (`b < numBuckets N`), `gmPushSlabProg` runs
in `memoryCost ≤ 38` (`memoryCost_gmPushSlabProg_le`), satisfies `GmSliceFrame`, and updates
`gmSliceAt` to `gmPushSlab N gm b`. -/
theorem gmPushSlabProg_effect {w N off base b : ℕ}
    (hw : 0 < w) (hb_pos : 0 < bucketBits N) (hb : b < numBuckets N)
    (s : Memory.State)
    (hslab : SlabBijection N (gmSliceAt (base + off) N w s.mem)
      (fun b' => gmSliceAt (base + off) N w s.mem (gmQIdx b'))
      (gmSliceAt (base + off) N w s.mem 0))
    (hp_lt : gmSliceAt (base + off) N w s.mem 0 < maxFullSlabs N) :
    let s' := (Memory.spec 0).clientState s (gmPushSlabProg ((mkGmParams w N off, base), b))
    GmSliceFrame (base + off) N w s s' ∧
    gmSliceAt (base + off) N w s'.mem =
      gmPushSlab N (gmSliceAt (base + off) N w s.mem) b := by
  intro s'
  set gm := gmSliceAt (base + off) N w s.mem
  set q_b := gm (gmQIdx b)
  set p_new := gm 0
  set top_old := gm (gmSlabTopIdx b)
  have hq_idx_lt : 4 + 3 * b < globalMetaLen N := gmQIdx_lt hb_pos hb
  have h0_lt := zero_lt_globalMetaLen N
  have htop_idx_lt : 4 + 3 * b + 2 < globalMetaLen N := gmSlabTopIdx_lt hb_pos hb
  obtain ⟨hownB_lt, hownS_lt, hbel_lt, -⟩ := gmSlabMeta_lt hb_pos hp_lt
  have habv_lt : 0 < q_b → gmSlabMetaBase N + 4 * top_old + 3 < globalMetaLen N :=
    fun hq_pos => gmSlabAboveIdx_lt hb_pos ((hslab.top_lt hb hq_pos).trans hp_lt)
  have hdir_lt : q_b < dirSlabsPerBucket N →
      gmSlabDirBase N + b * dirSlabsPerBucket N + q_b < globalMetaLen N :=
    fun hdir => gmSlabDirIdx_lt hb_pos hb hdir
  have hmax_le := maxFullSlabs_le N
  have hq_le_p := q_le_nslabs_of_slabBijection hslab hb
  have hb_val_lt : b < 2 ^ globalPtrBits N :=
    lt_two_pow_globalPtrBits_of_le_globalMetaLen hb_pos (by omega)
  have hq1_val_lt : q_b + 1 < 2 ^ globalPtrBits N :=
    lt_two_pow_globalPtrBits_of_le_n_max (by omega)
  have hp1_val_lt : p_new + 1 < 2 ^ globalPtrBits N :=
    lt_two_pow_globalPtrBits_of_le_n_max (by omega)
  dsimp +instances only [s', gmPushSlabProg, succinct_param_simps]
  have hq_rd : (Memory.spec 0).clientResult s
      (readGmSliceProg ((mkGmParams w N off, base), 4 + 3 * b)) = q_b :=
    clientResult_readGmSliceProg s hq_idx_lt
  have h0_rd : (Memory.spec 0).clientResult s
      (readGmSliceProg ((mkGmParams w N off, base), 0)) = p_new :=
    clientResult_readGmSliceProg s h0_lt
  have htop_rd : (Memory.spec 0).clientResult s
      (readGmSliceProg ((mkGmParams w N off, base), 4 + 3 * b + 2)) = top_old :=
    clientResult_readGmSliceProg s htop_idx_lt
  rw [StateTransitionSpec.clientState_bind, clientState_readGmSliceProg, hq_rd,
    StateTransitionSpec.clientState_bind, clientState_readGmSliceProg, h0_rd,
    StateTransitionSpec.clientState_bind, clientState_readGmSliceProg, htop_rd]
  repeat rw [StateTransitionSpec.clientState_bind]
  refine ⟨?_, ?_⟩
  · exact gmSliceFrame_writeGmSliceProg hw hownB_lt s
      |>.trans (gmSliceFrame_writeGmSliceProg hw hownS_lt _)
      |>.trans (gmSliceFrame_writeGmSliceProg hw hbel_lt _)
      |>.trans (gmSliceFrame_writeGmSliceProg_ite _ hw habv_lt _)
      |>.trans (gmSliceFrame_writeGmSliceProg_ite _ hw hdir_lt _)
      |>.trans (gmSliceFrame_writeGmSliceProg hw htop_idx_lt _)
      |>.trans (gmSliceFrame_writeGmSliceProg hw hq_idx_lt _)
      |>.trans (gmSliceFrame_writeGmSliceProg hw h0_lt _)
  · rw [gmSliceAt_writeGmSliceProg hw h0_lt hp1_val_lt,
      gmSliceAt_writeGmSliceProg hw hq_idx_lt hq1_val_lt,
      gmSliceAt_writeGmSliceProg hw htop_idx_lt (gmSliceAt_lt ..),
      gmSliceAt_writeGmSliceProg_ite _ hw hdir_lt (fun _ => gmSliceAt_lt ..),
      gmSliceAt_writeGmSliceProg_ite _ hw habv_lt (fun _ => gmSliceAt_lt ..),
      gmSliceAt_writeGmSliceProg hw hbel_lt (gmSliceAt_lt ..),
      gmSliceAt_writeGmSliceProg hw hownS_lt (gmSliceAt_lt ..),
      gmSliceAt_writeGmSliceProg hw hownB_lt hb_val_lt]
    rfl

/-- Bounds for the reads and writes of `gmPushSlabProg`, stated on the results of its reads;
shared by `realizesBounded_gmPushSlab` and `validProg_gmPushSlab`. -/
private theorem gmPushSlab_bounds {w N off base b : ℕ} {s : Memory.State}
    (hb_pos : 0 < bucketBits N) (hb : b < numBuckets N)
    (hslab : SlabBijection N (gmSliceAt (base + off) N w s.mem)
      (fun b' => gmSliceAt (base + off) N w s.mem (gmQIdx b'))
      (gmSliceAt (base + off) N w s.mem 0))
    (hp_lt : gmSliceAt (base + off) N w s.mem 0 < maxFullSlabs N) :
    let gp := mkGmParams w N off
    let e_qb := (Memory.spec 0).clientResult s (readGmSliceProg ((gp, base), 4 + 3 * b))
    let s1 := (Memory.spec 0).clientState s (readGmSliceProg ((gp, base), 4 + 3 * b))
    let e_pnew := (Memory.spec 0).clientResult s1 (readGmSliceProg ((gp, base), 0))
    let s2 := (Memory.spec 0).clientState s1 (readGmSliceProg ((gp, base), 0))
    let e_top := (Memory.spec 0).clientResult s2 (readGmSliceProg ((gp, base), 4 + 3 * b + 2))
    4 + 3 * b < globalMetaLen N ∧
    0 < globalMetaLen N ∧
    4 + 3 * b + 2 < globalMetaLen N ∧
    gmSlabMetaBase N + 4 * e_pnew < globalMetaLen N ∧
    gmSlabMetaBase N + 4 * e_pnew + 1 < globalMetaLen N ∧
    gmSlabMetaBase N + 4 * e_pnew + 2 < globalMetaLen N ∧
    (0 < e_qb → gmSlabMetaBase N + 4 * e_top + 3 < globalMetaLen N) ∧
    (e_qb < dirSlabsPerBucket N →
      gmSlabDirBase N + b * dirSlabsPerBucket N + e_qb < globalMetaLen N) ∧
    e_qb + 1 ≤ N ∧
    e_pnew + 1 ≤ N := by
  have hq_idx_lt : 4 + 3 * b < globalMetaLen N := gmQIdx_lt hb_pos hb
  have h0_lt := zero_lt_globalMetaLen N
  have htop_idx_lt : 4 + 3 * b + 2 < globalMetaLen N := gmSlabTopIdx_lt hb_pos hb
  intro gp e_qb s1 e_pnew s2 e_top
  have heqb : e_qb = gmSliceAt (base + off) N w s.mem (gmQIdx b) :=
    clientResult_readGmSliceProg s hq_idx_lt
  have hepnew : e_pnew = gmSliceAt (base + off) N w s.mem 0 :=
    clientResult_readGmSliceProg s h0_lt
  have hetop : e_top = gmSliceAt (base + off) N w s.mem (gmSlabTopIdx b) :=
    clientResult_readGmSliceProg s htop_idx_lt
  obtain ⟨hownB_lt, hownS_lt, hbel_lt, -⟩ := gmSlabMeta_lt hb_pos hp_lt
  have hq_le_p := q_le_nslabs_of_slabBijection hslab hb
  have hmax_le := maxFullSlabs_le N
  rw [heqb, hepnew, hetop]
  exact ⟨hq_idx_lt, h0_lt, htop_idx_lt, hownB_lt, hownS_lt, hbel_lt,
    fun hq_pos => gmSlabAboveIdx_lt hb_pos ((hslab.top_lt hb hq_pos).trans hp_lt),
    gmSlabDirIdx_lt hb_pos hb, by omega, by omega⟩

theorem realizesBounded_gmPushSlab :
    RealizesBounded .exact gmPushSlabProg
      (WordEncoding.encode (α := (GmParams × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      GmPushSlabPre (fun _ _ => 0) := by
  have hrgm := realizesBounded_readGmSlice
  have hwgm := realizesBounded_writeGmSlice
  unfold gmPushSlabProg
  realize
  all_goals
    rcases d with ⟨⟨gp, base⟩, b⟩
    obtain ⟨⟨N, off, hw, hN, rfl, hfit⟩, hslab, hb, hp_lt, hb_pos⟩ := h
    have henv' : GmEnv w (mkGmParams w N off) base := ⟨N, off, hw, hN, rfl, hfit⟩
    obtain ⟨hq, h0, htop, hownB, hownS, hbel, habv, hdir, hq_le, hp_le⟩ :=
      gmPushSlab_bounds hb_pos hb hslab hp_lt
    simp only [succinct_param_simps] at *
    gmSide hw hN

theorem validProg_gmPushSlab {w N off base b : ℕ} {s : Memory.State}
    (hw : 0 < w) (hN : N < 2 ^ w) (hb_pos : 0 < bucketBits N) (hb : b < numBuckets N)
    (hslab : SlabBijection N (gmSliceAt (base + off) N w s.mem)
      (fun b' => gmSliceAt (base + off) N w s.mem (gmQIdx b'))
      (gmSliceAt (base + off) N w s.mem 0))
    (hp_lt : gmSliceAt (base + off) N w s.mem 0 < maxFullSlabs N) :
    ValidProg w (gmFrontier base off N w) s (gmPushSlabProg ((mkGmParams w N off, base), b)) := by
  obtain ⟨hq, h0, htop, hownB, hownS, hbel, habv, hdir, -, -⟩ :=
    gmPushSlab_bounds hb_pos hb hslab hp_lt
  dsimp +instances only [gmPushSlabProg, succinct_param_simps]
  valid_prog

/-! ## Section 3: `gmUnlinkTopSlabProg`, `gmCompactSlabProg`, `gmPopSlabProg` -/

/-- Parameter-free `Memory.Prog` operation unlinking the top slab of bucket `b = d.2.2` at
`base = d.2.1`. -/
@[expose]
def gmUnlinkTopSlabGenProg : DictParams × (ℕ × ℕ) → Memory.Prog ℕ := fun (dp, (base, b)) => do
  let q_b ← readGMGenProg (dp, (base, 4 + 3 * b))
  let p_del ← readGMGenProg (dp, (base, 4 + 3 * b + 2))
  let bel_del ← readGMGenProg (dp, (base, dpGmSlabMetaBase dp + 4 * p_del + 2))
  writeGMGenProg (dp, ((base, 4 + 3 * b + 2), bel_del))
  let _ ← writeGMGenProg (dp, ((base, 4 + 3 * b), q_b - 1))
  pure p_del

/-- `Memory.Prog` operation unlinking the top slab of bucket `b = d.2` at `base = d.1` and
returning its physical slab index `p_del = gm (gmSlabTopIdx b)`. -/
@[expose]
def gmUnlinkTopSlabProg (U V w n_max h_space : ℕ) (d : ℕ × ℕ) : Memory.Prog ℕ :=
  gmUnlinkTopSlabGenProg (mkDictParams U V w n_max h_space, d)

@[simp] theorem gmUnlinkTopSlabGenProg_mk (U V w n_max h_space : ℕ) (d : ℕ × ℕ) :
    gmUnlinkTopSlabGenProg (mkDictParams U V w n_max h_space, d) =
      gmUnlinkTopSlabProg U V w n_max h_space d := rfl

@[simp]
theorem memoryCost_gmUnlinkTopSlabProg (U V w n_max h_space : ℕ) (d : ℕ × ℕ) (s : Memory.State) :
    memoryCost (gmUnlinkTopSlabProg U V w n_max h_space d) s = 14 := by
  simp [gmUnlinkTopSlabProg, -bind_pure_comp, ← PFunctor.FreeM.bind_eq_bind, memoryCost_bind,
    gmUnlinkTopSlabGenProg]

/-- Precondition for `gmUnlinkTopSlabProg` and `gmPopSlabProg`. -/
@[expose]
def GmPopSlabPre (U V w₀ n_max h_space w base b : ℕ) (s : Memory.State) : Prop :=
  DictEnvGen w (mkDictParams U V w₀ n_max h_space) base ∧
  SlabBijection n_max (gmAt base U V w₀ n_max h_space s.mem)
    (fun b' => gmAt base U V w₀ n_max h_space s.mem (gmQIdx b'))
    (gmAt base U V w₀ n_max h_space s.mem 0) ∧
  b < numBuckets n_max ∧
  1 ≤ gmAt base U V w₀ n_max h_space s.mem (gmQIdx b) ∧
  0 < bucketBits n_max

/-- Parameter-free precondition for `gmUnlinkTopSlabGenProg` and `gmPopSlabGenProg`. -/
@[expose]
def GmPopSlabGenPre (w : ℕ) : DictParams × (ℕ × ℕ) → Memory.State → Prop := fun (dp, (base, b)) s =>
  DictEnvGen w dp base ∧
  GmPopSlabPre (dpU dp) (dpV dp) (dpW dp) (dpNMax dp) (dpHSpace dp) w base b s

@[simp] theorem gmPopSlabGenPre_mk (U V w₀ n_max h_space w : ℕ) (d : ℕ × ℕ) (s : Memory.State) :
    GmPopSlabGenPre w (mkDictParams U V w₀ n_max h_space, d) s ↔
      GmPopSlabPre U V w₀ n_max h_space w d.1 d.2 s :=
  ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

theorem gmUnlinkTopSlabProg_effect {U V w n_max h_space base b : ℕ}
    (hw : 0 < w) (hb_pos : 0 < bucketBits n_max) (hb : b < numBuckets n_max)
    (s : Memory.State)
    (hslab : SlabBijection n_max (gmAt base U V w n_max h_space s.mem)
      (fun b' => gmAt base U V w n_max h_space s.mem (gmQIdx b'))
      (gmAt base U V w n_max h_space s.mem 0))
    (hq_pos : 1 ≤ gmAt base U V w n_max h_space s.mem (gmQIdx b)) :
    let s' := (Memory.spec 0).clientState s (gmUnlinkTopSlabProg U V w n_max h_space (base, b))
    (Memory.spec 0).clientResult s (gmUnlinkTopSlabProg U V w n_max h_space (base, b)) =
      gmAt base U V w n_max h_space s.mem (gmSlabTopIdx b) ∧
    s'.frontier = s.frontier ∧
    (∀ a, ¬(base + offGM U V w n_max h_space ≤ a ∧
        a < base + totalSpace U V w n_max h_space) → s'.mem a = s.mem a) ∧
    quotAt base U w n_max h_space s'.mem = quotAt base U w n_max h_space s.mem ∧
    valAt base U V w n_max h_space s'.mem = valAt base U V w n_max h_space s.mem ∧
    lmAt base U V w n_max h_space s'.mem = lmAt base U V w n_max h_space s.mem ∧
    gmAt base U V w n_max h_space s'.mem =
      gmUnlinkTopSlab n_max (gmAt base U V w n_max h_space s.mem) b := by
  intro s'
  set gm := gmAt base U V w n_max h_space s.mem
  set q_b := gm (gmQIdx b)
  set p_del := gm (gmSlabTopIdx b)
  have hq_idx_lt : 4 + 3 * b < globalMetaLen n_max := gmQIdx_lt hb_pos hb
  have htop_idx_lt : 4 + 3 * b + 2 < globalMetaLen n_max := gmSlabTopIdx_lt hb_pos hb
  have hbel_idx_lt : gmSlabMetaBase n_max + 4 * p_del + 2 < globalMetaLen n_max :=
    gmSlabBelowIdx_lt hb_pos (lt_of_lt_of_le (hslab.top_lt hb hq_pos) hslab.nslabs_le)
  have hq1_val_lt : q_b - 1 < 2 ^ globalPtrBits n_max :=
    lt_of_le_of_lt (Nat.sub_le _ _) (gmAt_lt ..)
  simp only [s', gmUnlinkTopSlabProg, gmUnlinkTopSlabGenProg, readGMGenProg_mk, writeGMGenProg_mk,
    p_gmSlabMetaBase_mk]
  rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind,
    clientState_readGMProg, readGM_eq s hq_idx_lt q_b rfl,
    StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind,
    clientState_readGMProg, readGM_eq s htop_idx_lt p_del rfl,
    StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind,
    clientState_readGMProg, clientResult_readGMProg s hbel_idx_lt]
  repeat rw [StateTransitionSpec.clientState_bind]
  rw [StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_bind,
    StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
  refine ⟨rfl, GmFrame.effect hw
    ((gmFrame_writeGMProg hw htop_idx_lt s).trans (gmFrame_writeGMProg hw hq_idx_lt _)) ?_⟩
  rw [gmAt_writeGMProg hw hq_idx_lt hq1_val_lt, gmAt_writeGMProg hw htop_idx_lt (gmAt_lt ..)]
  rfl

/-- Bounds for the reads and writes of `gmUnlinkTopSlabProg`, stated on the results of its reads;
shared by `realizes_gmUnlinkTopSlabGen` and `validProg_gmUnlinkTopSlab`. -/
theorem gmUnlinkTopSlab_bounds {U V w₀ n_max h_space : ℕ} {d : ℕ × ℕ} {s : Memory.State}
    (h : SlabBijection n_max (gmAt d.1 U V w₀ n_max h_space s.mem)
        (fun b' => gmAt d.1 U V w₀ n_max h_space s.mem (gmQIdx b'))
        (gmAt d.1 U V w₀ n_max h_space s.mem 0) ∧
      d.2 < numBuckets n_max ∧
      1 ≤ gmAt d.1 U V w₀ n_max h_space s.mem (gmQIdx d.2) ∧
      0 < bucketBits n_max) :
    let e_qb := (Memory.spec 0).clientResult s (readGMProg U V w₀ n_max h_space (d.1, 4 + 3 * d.2))
    let s1 := (Memory.spec 0).clientState s (readGMProg U V w₀ n_max h_space (d.1, 4 + 3 * d.2))
    let e_pdel := (Memory.spec 0).clientResult s1
      (readGMProg U V w₀ n_max h_space (d.1, 4 + 3 * d.2 + 2))
    4 + 3 * d.2 < globalMetaLen n_max ∧
    4 + 3 * d.2 + 2 < globalMetaLen n_max ∧
    gmSlabMetaBase n_max + 4 * e_pdel + 2 < globalMetaLen n_max ∧
    1 ≤ e_qb := by
  rcases h with ⟨hslab, hb, hq_pos, hb_pos⟩
  set gm := gmAt d.1 U V w₀ n_max h_space s.mem
  have hq_idx_lt : 4 + 3 * d.2 < globalMetaLen n_max := gmQIdx_lt hb_pos hb
  have htop_idx_lt : 4 + 3 * d.2 + 2 < globalMetaLen n_max := gmSlabTopIdx_lt hb_pos hb
  intro e_qb s1 e_pdel
  have heqb : e_qb = gm (gmQIdx d.2) := clientResult_readGMProg s hq_idx_lt
  have hepdel : e_pdel = gm (gmSlabTopIdx d.2) := clientResult_readGMProg s htop_idx_lt
  have hp_del_cap := lt_of_lt_of_le (hslab.top_lt hb hq_pos) hslab.nslabs_le
  rw [hepdel, heqb]
  exact ⟨hq_idx_lt, htop_idx_lt, gmSlabBelowIdx_lt hb_pos hp_del_cap, hq_pos⟩

theorem realizes_gmUnlinkTopSlabGen :
    Realizes .exact gmUnlinkTopSlabGenProg
      (WordEncoding.encode (α := DictParams × (ℕ × ℕ))) (WordEncoding.encode (α := ℕ))
      GmPopSlabGenPre
      (fun _ _ => 0) := by
  realizeDictWith [gmPopSlabGenPre_mk] using [realizes_readGMGen, realizes_writeGMGen]
  all_goals
    obtain ⟨hdict, hslab, hb, hq_pos, hb_pos⟩ := h
    obtain ⟨hq, htop, hbel, hq_le⟩ :=
      gmUnlinkTopSlab_bounds (V := V) (h_space := h_space) ⟨hslab, hb, hq_pos, hb_pos⟩
    dictSide

/-- Pure first half of `gmCompactSlab` when `p_del < p_last`: updates the directory and top pointer
of `b_last`. -/
@[expose]
def gmRelinkMovedSlab (n_max : ℕ) (gmA : ℕ → ℕ) (p_del p_last : ℕ) : ℕ → ℕ :=
  let b_last := gmA (gmSlabOwnerBIdx n_max p_last)
  let s_last := gmA (gmSlabOwnerSIdx n_max p_last)
  let q_last := gmA (gmQIdx b_last)
  let gm₁ := if s_last < dirSlabsPerBucket n_max then
    Function.update gmA (gmSlabDirIdx n_max b_last s_last) p_del else gmA
  if s_last + 1 = q_last then
    Function.update gm₁ (gmSlabTopIdx b_last) p_del else gm₁

/-- Pure second half of `gmCompactSlab` when `p_del < p_last`: updates the neighbor links of
`bel_last` and `abv_last` and copies the 4 metadata fields of `p_last` into `p_del`. -/
@[expose]
def gmLinkMovedNeighbors (n_max : ℕ) (gm₂ : ℕ → ℕ) (p_del p_last : ℕ) : ℕ → ℕ :=
  let b_last := gm₂ (gmSlabOwnerBIdx n_max p_last)
  let s_last := gm₂ (gmSlabOwnerSIdx n_max p_last)
  let bel_last := gm₂ (gmSlabBelowIdx n_max p_last)
  let abv_last := gm₂ (gmSlabAboveIdx n_max p_last)
  let q_last := gm₂ (gmQIdx b_last)
  let gm₃ := if 0 < s_last then
    Function.update gm₂ (gmSlabAboveIdx n_max bel_last) p_del else gm₂
  let gm₄ := if s_last + 1 < q_last then
    Function.update gm₃ (gmSlabBelowIdx n_max abv_last) p_del else gm₃
  Function.update
    (Function.update
      (Function.update
        (Function.update gm₄ (gmSlabOwnerBIdx n_max p_del) b_last)
        (gmSlabOwnerSIdx n_max p_del) s_last)
      (gmSlabBelowIdx n_max p_del) bel_last)
    (gmSlabAboveIdx n_max p_del) abv_last

theorem gmRelinkMovedSlab_preserves_meta {n_max : ℕ} (gmA : ℕ → ℕ) {p_del p_last : ℕ}
    (hb_last : gmA (gmSlabOwnerBIdx n_max p_last) < numBuckets n_max) :
    let gm₂ := gmRelinkMovedSlab n_max gmA p_del p_last
    gm₂ 0 = gmA 0 ∧
    gm₂ (gmQIdx (gmA (gmSlabOwnerBIdx n_max p_last))) =
      gmA (gmQIdx (gmA (gmSlabOwnerBIdx n_max p_last))) ∧
    (∀ idx, gmSlabMetaBase n_max ≤ idx → gm₂ idx = gmA idx) := by
  dsimp only
  set b₀ := gmA (gmSlabOwnerBIdx n_max p_last)
  set s₀ := gmA (gmSlabOwnerSIdx n_max p_last)
  have hpres (idx : ℕ) (ht : idx ≠ gmSlabTopIdx b₀)
      (hd : s₀ < dirSlabsPerBucket n_max → idx ≠ gmSlabDirIdx n_max b₀ s₀) :
      gmRelinkMovedSlab n_max gmA p_del p_last idx = gmA idx := by
    dsimp only [gmRelinkMovedSlab, b₀, s₀]
    split_ifs with _ h2 h2
    · exact (Function.update_of_ne ht p_del _).trans (Function.update_of_ne (hd h2) p_del gmA)
    · exact Function.update_of_ne ht p_del gmA
    · exact Function.update_of_ne (hd h2) p_del gmA
    · rfl
  simp only [gmQIdx, gmSlabTopIdx, gmSlabDirIdx, gmSlabMetaBase, gmTailOwnerBase, gmTailPtrBase,
    gmSlabDirBase] at hpres ⊢
  exact ⟨hpres 0 (by omega) fun _ => by omega, hpres _ (by omega) fun _ => by omega,
    fun idx hidx => hpres idx (by omega) fun _ => by stride_omega⟩

theorem gmCompactSlab_eq_parts {n_max : ℕ} (gmA : ℕ → ℕ) {p_del : ℕ}
    (hlt : p_del < gmA 0 - 1)
    (hb_last : gmA (gmSlabOwnerBIdx n_max (gmA 0 - 1)) < numBuckets n_max) :
    Function.update
      (gmLinkMovedNeighbors n_max
        (gmRelinkMovedSlab n_max gmA p_del (gmA 0 - 1)) p_del (gmA 0 - 1))
      0 (gmA 0 - 1) = gmCompactSlab n_max gmA p_del := by
  rcases gmRelinkMovedSlab_preserves_meta gmA (p_del := p_del) hb_last with ⟨_, hpQ, hpGe⟩
  obtain ⟨hB, hS, hBel, hAbv⟩ := gmSlabMeta_ge n_max (gmA 0 - 1)
  unfold gmLinkMovedNeighbors gmCompactSlab
  dsimp only
  rw [ite_eq_left hlt, hpGe _ hB, hpGe _ hS, hpGe _ hBel, hpGe _ hAbv, hpQ]
  rfl

/-- Parameter-free `Memory.Prog` helper performing `gmRelinkMovedSlab` for
`d = (dp, ((base, p_del), p_last))`. -/
@[expose]
def gmRelinkMovedSlabGenProg : DictParams × ((ℕ × ℕ) × ℕ) → Memory.Prog Unit :=
  fun (dp, ((base, p_del), p_last)) => do
  let b_last ← readGMGenProg (dp, (base, dpGmSlabMetaBase dp + 4 * p_last))
  let s_last ← readGMGenProg (dp, (base, dpGmSlabMetaBase dp + 4 * p_last + 1))
  let q_last ← readGMGenProg (dp, (base, 4 + 3 * b_last))
  (if s_last < dpDirSlabs dp then
    writeGMGenProg (dp, ((base, dpGmSlabDirBase dp + b_last * dpDirSlabs dp + s_last), p_del))
  else pure ()) >>= fun _ => do
    if s_last + 1 = q_last then
      writeGMGenProg (dp, ((base, 4 + 3 * b_last + 2), p_del))
    else pure ()

/-- `Memory.Prog` helper performing `gmRelinkMovedSlab` for `d = ((base, p_del), p_last)`. -/
@[expose]
def gmRelinkMovedSlabProg (U V w n_max h_space : ℕ) (d : (ℕ × ℕ) × ℕ) : Memory.Prog Unit :=
  gmRelinkMovedSlabGenProg (mkDictParams U V w n_max h_space, d)

@[simp] theorem gmRelinkMovedSlabGenProg_mk (U V w n_max h_space : ℕ) (d : (ℕ × ℕ) × ℕ) :
    gmRelinkMovedSlabGenProg (mkDictParams U V w n_max h_space, d) =
      gmRelinkMovedSlabProg U V w n_max h_space d := rfl

theorem memoryCost_gmRelinkMovedSlabProg_le (U V w n_max h_space : ℕ) (d : (ℕ × ℕ) × ℕ)
    (s : Memory.State) :
    memoryCost (gmRelinkMovedSlabProg U V w n_max h_space d) s ≤ 14 := by
  dsimp only [gmRelinkMovedSlabProg, gmRelinkMovedSlabGenProg]
  simp only [ite_dirSlabs_mk]
  simp only [readGMGenProg_mk, writeGMGenProg_mk, p_gmSlabMetaBase_mk, p_dirSlabs_mk,
    p_gmSlabDirBase_mk, ← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, memoryCost_readGMProg]
  split_ifs <;> (simp only [memoryCost_writeGMProg, memoryCost_pure]) <;> omega

/-- Pure bounds invariant for `gmRelinkMovedSlabProg` and `gmLinkMovedNeighborsProg`. -/
@[expose]
def GmMovedSlabInv (U V w₀ n_max h_space base p_del p_last : ℕ) (s : Memory.State) : Prop :=
  let gm := gmAt base U V w₀ n_max h_space s.mem
  let b_last := gm (gmSlabOwnerBIdx n_max p_last)
  let s_last := gm (gmSlabOwnerSIdx n_max p_last)
  let bel_last := gm (gmSlabBelowIdx n_max p_last)
  let abv_last := gm (gmSlabAboveIdx n_max p_last)
  let q_last := gm (gmQIdx b_last)
  p_del < maxFullSlabs n_max ∧
  p_last < maxFullSlabs n_max ∧
  b_last < numBuckets n_max ∧
  s_last + 1 ≤ n_max ∧
  (0 < s_last → bel_last < maxFullSlabs n_max) ∧
  (s_last + 1 < q_last → abv_last < maxFullSlabs n_max) ∧
  0 < bucketBits n_max

/-- Precondition for `gmRelinkMovedSlabProg` and `gmLinkMovedNeighborsProg`. -/
@[expose]
def GmMovedSlabPre (U V w₀ n_max h_space w base p_del p_last : ℕ) (s : Memory.State) : Prop :=
  DictEnvGen w (mkDictParams U V w₀ n_max h_space) base ∧
  GmMovedSlabInv U V w₀ n_max h_space base p_del p_last s

/-- Parameter-free precondition for `gmRelinkMovedSlabGenProg` and `gmLinkMovedNeighborsGenProg`. -/
@[expose]
def GmMovedSlabGenPre (w : ℕ) : DictParams × ((ℕ × ℕ) × ℕ) → Memory.State → Prop :=
  fun (dp, ((base, p_del), p_last)) s =>
  DictEnvGen w dp base ∧
  GmMovedSlabInv (dpU dp) (dpV dp) (dpW dp) (dpNMax dp) (dpHSpace dp) base p_del p_last s

@[simp] theorem gmMovedSlabGenPre_mk (U V w₀ n_max h_space w : ℕ) (d : (ℕ × ℕ) × ℕ)
    (s : Memory.State) :
    GmMovedSlabGenPre w (mkDictParams U V w₀ n_max h_space, d) s ↔
      GmMovedSlabPre U V w₀ n_max h_space w (dictArgBase d) (dictArgIdx d) d.2 s := Iff.rfl

theorem gmRelinkMovedSlabProg_effect {U V w n_max h_space base p_del p_last : ℕ}
    (hw : 0 < w) (hb_pos : 0 < bucketBits n_max)
    (s : Memory.State)
    (hpre : GmMovedSlabInv U V w n_max h_space base p_del p_last s) :
    let s' := (Memory.spec 0).clientState s
      (gmRelinkMovedSlabProg U V w n_max h_space ((base, p_del), p_last))
    s'.frontier = s.frontier ∧
    (∀ a, ¬(base + offGM U V w n_max h_space ≤ a ∧
        a < base + totalSpace U V w n_max h_space) → s'.mem a = s.mem a) ∧
    quotAt base U w n_max h_space s'.mem = quotAt base U w n_max h_space s.mem ∧
    valAt base U V w n_max h_space s'.mem = valAt base U V w n_max h_space s.mem ∧
    lmAt base U V w n_max h_space s'.mem = lmAt base U V w n_max h_space s.mem ∧
    gmAt base U V w n_max h_space s'.mem =
      gmRelinkMovedSlab n_max (gmAt base U V w n_max h_space s.mem) p_del p_last := by
  intro s'
  rcases hpre with ⟨hp_del_cap, hp_last_cap, hb_last, _, _, _⟩
  set gm := gmAt base U V w n_max h_space s.mem
  set b_last := gm (gmSlabOwnerBIdx n_max p_last)
  set s_last := gm (gmSlabOwnerSIdx n_max p_last)
  set q_last := gm (gmQIdx b_last)
  obtain ⟨hownB_last_lt, hownS_last_lt, -, -⟩ := gmSlabMeta_lt hb_pos hp_last_cap
  have hq_last_lt : 4 + 3 * b_last < globalMetaLen n_max := gmQIdx_lt hb_pos hb_last
  have hdir_lt : s_last < dirSlabsPerBucket n_max →
      gmSlabDirBase n_max + b_last * dirSlabsPerBucket n_max + s_last < globalMetaLen n_max :=
    fun hdir => gmSlabDirIdx_lt hb_pos hb_last hdir
  have htop_lt : s_last + 1 = q_last → 4 + 3 * b_last + 2 < globalMetaLen n_max :=
    fun _ => gmSlabTopIdx_lt hb_pos hb_last
  have hmax_le := maxFullSlabs_le n_max
  have hp_del_val_lt : p_del < 2 ^ globalPtrBits n_max :=
    lt_two_pow_globalPtrBits_of_le_n_max (by omega)
  dsimp only [s', gmRelinkMovedSlabProg, gmRelinkMovedSlabGenProg]
  simp only [ite_dirSlabs_mk]
  simp only [readGMGenProg_mk, writeGMGenProg_mk,
    p_gmSlabMetaBase_mk, p_dirSlabs_mk, p_gmSlabDirBase_mk]
  rw [StateTransitionSpec.clientState_bind, clientState_readGMProg,
    readGM_eq s hownB_last_lt b_last rfl,
    StateTransitionSpec.clientState_bind, clientState_readGMProg,
    readGM_eq s hownS_last_lt s_last rfl,
    StateTransitionSpec.clientState_bind, clientState_readGMProg,
    readGM_eq s hq_last_lt q_last rfl,
    StateTransitionSpec.clientState_bind]
  refine GmFrame.effect hw
    ((gmFrame_writeGMProg_ite _ hw hdir_lt s).trans (gmFrame_writeGMProg_ite _ hw htop_lt _)) ?_
  rw [gmAt_writeGMProg_ite _ hw htop_lt (fun _ => hp_del_val_lt),
    gmAt_writeGMProg_ite _ hw hdir_lt (fun _ => hp_del_val_lt)]
  rfl

/-- Bounds for the reads and writes of `gmRelinkMovedSlabProg`, stated on the results of its
reads; shared by `realizes_gmRelinkMovedSlabGen` and `validProg_gmRelinkMovedSlab`. -/
theorem gmRelinkMovedSlab_bounds {U V w₀ n_max h_space base p_del p_last : ℕ}
    {s : Memory.State} (hb_pos : 0 < bucketBits n_max)
    (h : GmMovedSlabInv U V w₀ n_max h_space base p_del p_last s) :
    let e_blast := (Memory.spec 0).clientResult s
      (readGMProg U V w₀ n_max h_space (base, gmSlabMetaBase n_max + 4 * p_last))
    let s1 := (Memory.spec 0).clientState s
      (readGMProg U V w₀ n_max h_space (base, gmSlabMetaBase n_max + 4 * p_last))
    let e_slast := (Memory.spec 0).clientResult s1
      (readGMProg U V w₀ n_max h_space (base, gmSlabMetaBase n_max + 4 * p_last + 1))
    let s2 := (Memory.spec 0).clientState s1
      (readGMProg U V w₀ n_max h_space (base, gmSlabMetaBase n_max + 4 * p_last + 1))
    let e_qlast := (Memory.spec 0).clientResult s2
      (readGMProg U V w₀ n_max h_space (base, 4 + 3 * e_blast))
    gmSlabMetaBase n_max + 4 * p_last < globalMetaLen n_max ∧
    gmSlabMetaBase n_max + 4 * p_last + 1 < globalMetaLen n_max ∧
    4 + 3 * e_blast < globalMetaLen n_max ∧
    (e_slast < dirSlabsPerBucket n_max →
      gmSlabDirBase n_max + e_blast * dirSlabsPerBucket n_max + e_slast < globalMetaLen n_max) ∧
    e_slast + 1 ≤ n_max ∧
    (e_slast + 1 = e_qlast → 4 + 3 * e_blast + 2 < globalMetaLen n_max) := by
  rcases h with ⟨_, hp_last_cap, hb_last, hs_le, _⟩
  set gm := gmAt base U V w₀ n_max h_space s.mem
  obtain ⟨hownB_lt, hownS_lt, -, -⟩ := gmSlabMeta_lt hb_pos hp_last_cap
  intro e_blast s1 e_slast s2 e_qlast
  have heblast : e_blast = gm (gmSlabOwnerBIdx n_max p_last) := clientResult_readGMProg s hownB_lt
  have heslast : e_slast = gm (gmSlabOwnerSIdx n_max p_last) := clientResult_readGMProg s hownS_lt
  rw [heblast, heslast]
  exact ⟨hownB_lt, hownS_lt, gmQIdx_lt hb_pos hb_last, gmSlabDirIdx_lt hb_pos hb_last,
    hs_le, fun _ => gmSlabTopIdx_lt hb_pos hb_last⟩

theorem realizes_gmRelinkMovedSlabGen :
    Realizes .exact gmRelinkMovedSlabGenProg
      (WordEncoding.encode (α := DictParams × ((ℕ × ℕ) × ℕ))) (WordEncoding.encode (α := Unit))
      GmMovedSlabGenPre
      (fun _ _ => 0) := by
  realizeDictWith [gmMovedSlabGenPre_mk] using [realizes_readGMGen, realizes_writeGMGen]
  all_goals
    obtain ⟨hdict, hinv⟩ := h
    obtain ⟨-, -, -, -, -, -, hb_pos⟩ := id hinv
    obtain ⟨hlast0, hlast1, hq, hdir, hs_next, htop⟩ := gmRelinkMovedSlab_bounds hb_pos hinv
    dictSide

/-- Parameter-free `Memory.Prog` helper performing `gmLinkMovedNeighbors` for
`d = (dp, ((base, p_del), p_last))`. -/
@[expose]
def gmLinkMovedNeighborsGenProg : DictParams × ((ℕ × ℕ) × ℕ) → Memory.Prog Unit :=
  fun (dp, ((base, p_del), p_last)) => do
  let b_last ← readGMGenProg (dp, (base, dpGmSlabMetaBase dp + 4 * p_last))
  let s_last ← readGMGenProg (dp, (base, dpGmSlabMetaBase dp + 4 * p_last + 1))
  let bel_last ← readGMGenProg (dp, (base, dpGmSlabMetaBase dp + 4 * p_last + 2))
  let abv_last ← readGMGenProg (dp, (base, dpGmSlabMetaBase dp + 4 * p_last + 3))
  let q_last ← readGMGenProg (dp, (base, 4 + 3 * b_last))
  (if 0 < s_last then
    writeGMGenProg (dp, ((base, dpGmSlabMetaBase dp + 4 * bel_last + 3), p_del))
  else pure ()) >>= fun _ => do
    (if s_last + 1 < q_last then
      writeGMGenProg (dp, ((base, dpGmSlabMetaBase dp + 4 * abv_last + 2), p_del))
    else pure ()) >>= fun _ => do
      writeGMGenProg (dp, ((base, dpGmSlabMetaBase dp + 4 * p_del), b_last))
      writeGMGenProg (dp, ((base, dpGmSlabMetaBase dp + 4 * p_del + 1), s_last))
      writeGMGenProg (dp, ((base, dpGmSlabMetaBase dp + 4 * p_del + 2), bel_last))
      writeGMGenProg (dp, ((base, dpGmSlabMetaBase dp + 4 * p_del + 3), abv_last))

/-- `Memory.Prog` helper performing `gmLinkMovedNeighbors` for `d = ((base, p_del), p_last)`. -/
@[expose]
def gmLinkMovedNeighborsProg (U V w n_max h_space : ℕ) (d : (ℕ × ℕ) × ℕ) : Memory.Prog Unit :=
  gmLinkMovedNeighborsGenProg (mkDictParams U V w n_max h_space, d)

@[simp] theorem gmLinkMovedNeighborsGenProg_mk (U V w n_max h_space : ℕ) (d : (ℕ × ℕ) × ℕ) :
    gmLinkMovedNeighborsGenProg (mkDictParams U V w n_max h_space, d) =
      gmLinkMovedNeighborsProg U V w n_max h_space d := rfl

theorem memoryCost_gmLinkMovedNeighborsProg_le (U V w n_max h_space : ℕ) (d : (ℕ × ℕ) × ℕ)
    (s : Memory.State) :
    memoryCost (gmLinkMovedNeighborsProg U V w n_max h_space d) s ≤ 34 := by
  simp only [gmLinkMovedNeighborsProg, gmLinkMovedNeighborsGenProg, readGMGenProg_mk,
    writeGMGenProg_mk, p_gmSlabMetaBase_mk, ← PFunctor.FreeM.bind_eq_bind, memoryCost_bind,
    memoryCost_readGMProg, memoryCost_writeGMProg]
  split_ifs <;> (simp only [memoryCost_writeGMProg, memoryCost_pure]) <;> omega

theorem gmLinkMovedNeighborsProg_effect {U V w n_max h_space base p_del p_last : ℕ}
    (hw : 0 < w) (hb_pos : 0 < bucketBits n_max)
    (s : Memory.State)
    (hpre : GmMovedSlabInv U V w n_max h_space base p_del p_last s) :
    let s' := (Memory.spec 0).clientState s
      (gmLinkMovedNeighborsProg U V w n_max h_space ((base, p_del), p_last))
    s'.frontier = s.frontier ∧
    (∀ a, ¬(base + offGM U V w n_max h_space ≤ a ∧
        a < base + totalSpace U V w n_max h_space) → s'.mem a = s.mem a) ∧
    quotAt base U w n_max h_space s'.mem = quotAt base U w n_max h_space s.mem ∧
    valAt base U V w n_max h_space s'.mem = valAt base U V w n_max h_space s.mem ∧
    lmAt base U V w n_max h_space s'.mem = lmAt base U V w n_max h_space s.mem ∧
    gmAt base U V w n_max h_space s'.mem =
      gmLinkMovedNeighbors n_max (gmAt base U V w n_max h_space s.mem) p_del p_last := by
  intro s'
  rcases hpre with ⟨hp_del_cap, hp_last_cap, hb_last, _, hbel_cap, habv_cap, _⟩
  set gm := gmAt base U V w n_max h_space s.mem
  set b_last := gm (gmSlabOwnerBIdx n_max p_last)
  set s_last := gm (gmSlabOwnerSIdx n_max p_last)
  set bel_last := gm (gmSlabBelowIdx n_max p_last)
  set abv_last := gm (gmSlabAboveIdx n_max p_last)
  set q_last := gm (gmQIdx b_last)
  obtain ⟨hownB_last_lt, hownS_last_lt, hbel_last_lt, habv_last_lt⟩ :=
    gmSlabMeta_lt hb_pos hp_last_cap
  obtain ⟨hownB_del_lt, hownS_del_lt, hbel_del_lt, habv_del_lt⟩ :=
    gmSlabMeta_lt hb_pos hp_del_cap
  have hq_last_lt : 4 + 3 * b_last < globalMetaLen n_max := gmQIdx_lt hb_pos hb_last
  have habv_bel_lt : 0 < s_last →
      gmSlabMetaBase n_max + 4 * bel_last + 3 < globalMetaLen n_max :=
    fun hs => gmSlabAboveIdx_lt hb_pos (hbel_cap hs)
  have hbel_abv_lt : s_last + 1 < q_last →
      gmSlabMetaBase n_max + 4 * abv_last + 2 < globalMetaLen n_max :=
    fun hs => gmSlabBelowIdx_lt hb_pos (habv_cap hs)
  have hmax_le := maxFullSlabs_le n_max
  have hp_del_val_lt : p_del < 2 ^ globalPtrBits n_max :=
    lt_two_pow_globalPtrBits_of_le_n_max (by omega)
  simp only [s', gmLinkMovedNeighborsProg, gmLinkMovedNeighborsGenProg, readGMGenProg_mk,
    writeGMGenProg_mk, p_gmSlabMetaBase_mk]
  rw [StateTransitionSpec.clientState_bind, clientState_readGMProg,
    readGM_eq s hownB_last_lt b_last rfl,
    StateTransitionSpec.clientState_bind, clientState_readGMProg,
    readGM_eq s hownS_last_lt s_last rfl,
    StateTransitionSpec.clientState_bind, clientState_readGMProg,
    readGM_eq s hbel_last_lt bel_last rfl,
    StateTransitionSpec.clientState_bind, clientState_readGMProg,
    readGM_eq s habv_last_lt abv_last rfl,
    StateTransitionSpec.clientState_bind, clientState_readGMProg,
    readGM_eq s hq_last_lt q_last rfl]
  repeat rw [StateTransitionSpec.clientState_bind]
  refine GmFrame.effect hw ?_ ?_
  · exact gmFrame_writeGMProg_ite _ hw habv_bel_lt s
      |>.trans (gmFrame_writeGMProg_ite _ hw hbel_abv_lt _)
      |>.trans (gmFrame_writeGMProg hw hownB_del_lt _)
      |>.trans (gmFrame_writeGMProg hw hownS_del_lt _)
      |>.trans (gmFrame_writeGMProg hw hbel_del_lt _)
      |>.trans (gmFrame_writeGMProg hw habv_del_lt _)
  · rw [gmAt_writeGMProg hw habv_del_lt (gmAt_lt ..), gmAt_writeGMProg hw hbel_del_lt (gmAt_lt ..),
      gmAt_writeGMProg hw hownS_del_lt (gmAt_lt ..), gmAt_writeGMProg hw hownB_del_lt (gmAt_lt ..),
      gmAt_writeGMProg_ite _ hw hbel_abv_lt (fun _ => hp_del_val_lt),
      gmAt_writeGMProg_ite _ hw habv_bel_lt (fun _ => hp_del_val_lt)]
    rfl

/-- Bounds for the reads and writes of `gmLinkMovedNeighborsProg`, stated on the results of its
reads; shared by `realizes_gmLinkMovedNeighborsGen` and `validProg_gmLinkMovedNeighbors`. -/
theorem gmLinkMovedNeighbors_bounds {U V w₀ n_max h_space base p_del p_last : ℕ}
    {s : Memory.State} (hb_pos : 0 < bucketBits n_max)
    (h : GmMovedSlabInv U V w₀ n_max h_space base p_del p_last s) :
    let e_blast := (Memory.spec 0).clientResult s
      (readGMProg U V w₀ n_max h_space (base, gmSlabMetaBase n_max + 4 * p_last))
    let s1 := (Memory.spec 0).clientState s
      (readGMProg U V w₀ n_max h_space (base, gmSlabMetaBase n_max + 4 * p_last))
    let e_slast := (Memory.spec 0).clientResult s1
      (readGMProg U V w₀ n_max h_space (base, gmSlabMetaBase n_max + 4 * p_last + 1))
    let s2 := (Memory.spec 0).clientState s1
      (readGMProg U V w₀ n_max h_space (base, gmSlabMetaBase n_max + 4 * p_last + 1))
    let e_bellast := (Memory.spec 0).clientResult s2
      (readGMProg U V w₀ n_max h_space (base, gmSlabMetaBase n_max + 4 * p_last + 2))
    let s3 := (Memory.spec 0).clientState s2
      (readGMProg U V w₀ n_max h_space (base, gmSlabMetaBase n_max + 4 * p_last + 2))
    let e_abvlast := (Memory.spec 0).clientResult s3
      (readGMProg U V w₀ n_max h_space (base, gmSlabMetaBase n_max + 4 * p_last + 3))
    let s4 := (Memory.spec 0).clientState s3
      (readGMProg U V w₀ n_max h_space (base, gmSlabMetaBase n_max + 4 * p_last + 3))
    let e_qlast := (Memory.spec 0).clientResult s4
      (readGMProg U V w₀ n_max h_space (base, 4 + 3 * e_blast))
    gmSlabMetaBase n_max + 4 * p_last < globalMetaLen n_max ∧
    gmSlabMetaBase n_max + 4 * p_last + 1 < globalMetaLen n_max ∧
    gmSlabMetaBase n_max + 4 * p_last + 2 < globalMetaLen n_max ∧
    gmSlabMetaBase n_max + 4 * p_last + 3 < globalMetaLen n_max ∧
    4 + 3 * e_blast < globalMetaLen n_max ∧
    (0 < e_slast → gmSlabMetaBase n_max + 4 * e_bellast + 3 < globalMetaLen n_max) ∧
    e_slast + 1 ≤ n_max ∧
    (e_slast + 1 < e_qlast → gmSlabMetaBase n_max + 4 * e_abvlast + 2 < globalMetaLen n_max) ∧
    gmSlabMetaBase n_max + 4 * p_del < globalMetaLen n_max ∧
    gmSlabMetaBase n_max + 4 * p_del + 1 < globalMetaLen n_max ∧
    gmSlabMetaBase n_max + 4 * p_del + 2 < globalMetaLen n_max ∧
    gmSlabMetaBase n_max + 4 * p_del + 3 < globalMetaLen n_max := by
  rcases h with ⟨hp_del_cap, hp_last_cap, hb_last, hs_le, hbel_cap, habv_cap, _⟩
  set gm := gmAt base U V w₀ n_max h_space s.mem
  obtain ⟨hownB_lt, hownS_lt, hbel_lt, habv_lt⟩ := gmSlabMeta_lt hb_pos hp_last_cap
  obtain ⟨hdel0, hdel1, hdel2, hdel3⟩ := gmSlabMeta_lt hb_pos hp_del_cap
  intro e_blast s1 e_slast s2 e_bellast s3 e_abvlast s4 e_qlast
  have heblast : e_blast = gm (gmSlabOwnerBIdx n_max p_last) := clientResult_readGMProg s hownB_lt
  have heslast : e_slast = gm (gmSlabOwnerSIdx n_max p_last) := clientResult_readGMProg s hownS_lt
  have hebellast : e_bellast = gm (gmSlabBelowIdx n_max p_last) := clientResult_readGMProg s hbel_lt
  have heabvlast : e_abvlast = gm (gmSlabAboveIdx n_max p_last) := clientResult_readGMProg s habv_lt
  have hq_lt : 4 + 3 * gm (gmSlabOwnerBIdx n_max p_last) < globalMetaLen n_max :=
    gmQIdx_lt hb_pos hb_last
  have heqlast : e_qlast = gm (gmQIdx (gm (gmSlabOwnerBIdx n_max p_last))) := by
    dsimp only [e_qlast]; rw [heblast]; exact clientResult_readGMProg s hq_lt
  rw [heblast, heslast, hebellast, heabvlast, heqlast]
  exact ⟨hownB_lt, hownS_lt, hbel_lt, habv_lt, hq_lt,
    fun hs => gmSlabAboveIdx_lt hb_pos (hbel_cap hs), hs_le,
    fun hs => gmSlabBelowIdx_lt hb_pos (habv_cap hs), hdel0, hdel1, hdel2, hdel3⟩

theorem realizes_gmLinkMovedNeighborsGen :
    Realizes .exact gmLinkMovedNeighborsGenProg
      (WordEncoding.encode (α := DictParams × ((ℕ × ℕ) × ℕ))) (WordEncoding.encode (α := Unit))
      GmMovedSlabGenPre
      (fun _ _ => 0) := by
  realizeDictWith [gmMovedSlabGenPre_mk] using [realizes_readGMGen, realizes_writeGMGen]
  all_goals
    obtain ⟨hdict, hinv⟩ := h
    obtain ⟨-, -, -, -, -, -, hb_pos⟩ := id hinv
    obtain ⟨hlast0, hlast1, hlast2, hlast3, hq, hbelow, hs_next, habove,
      hdel0, hdel1, hdel2, hdel3⟩ := gmLinkMovedNeighbors_bounds hb_pos hinv
    dictSide

/-- Parameter-free `Memory.Prog` operation compacting the slab pool by relocating the metadata of
`p_last = gm 0 - 1` into `p_del = d.2.2` (when `p_del < p_last`) and decrementing `gm 0`. -/
@[expose]
def gmCompactSlabGenProg : DictParams × (ℕ × ℕ) → Memory.Prog Unit := fun (dp, (base, p_del)) => do
  let n_slabs ← readGMGenProg (dp, (base, 0))
  let p_last := n_slabs - 1
  if p_del < p_last then
    gmRelinkMovedSlabGenProg (dp, ((base, p_del), p_last))
    gmLinkMovedNeighborsGenProg (dp, ((base, p_del), p_last))
    writeGMGenProg (dp, ((base, 0), p_last))
  else
    writeGMGenProg (dp, ((base, 0), p_last))

/-- `Memory.Prog` operation compacting the slab pool by relocating the metadata of
`p_last = gm 0 - 1` into `p_del = d.2` (when `p_del < p_last`) and decrementing `gm 0`. -/
@[expose]
def gmCompactSlabProg (U V w n_max h_space : ℕ) (d : ℕ × ℕ) : Memory.Prog Unit :=
  gmCompactSlabGenProg (mkDictParams U V w n_max h_space, d)

@[simp] theorem gmCompactSlabGenProg_mk (U V w n_max h_space : ℕ) (d : ℕ × ℕ) :
    gmCompactSlabGenProg (mkDictParams U V w n_max h_space, d) =
      gmCompactSlabProg U V w n_max h_space d := rfl

theorem memoryCost_gmCompactSlabProg_le (U V w n_max h_space : ℕ) (d : ℕ × ℕ) (s : Memory.State) :
    memoryCost (gmCompactSlabProg U V w n_max h_space d) s ≤ 54 := by
  simp only [gmCompactSlabProg, gmCompactSlabGenProg, readGMGenProg_mk,
    gmRelinkMovedSlabGenProg_mk, gmLinkMovedNeighborsGenProg_mk, writeGMGenProg_mk]
  rw [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, memoryCost_readGMProg]
  split_ifs with hlt
  · simp only [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, memoryCost_writeGMProg]
    exact (Nat.add_le_add_left (Nat.add_le_add
      (memoryCost_gmRelinkMovedSlabProg_le _ _ _ _ _ _ _)
      (Nat.add_le_add_right (memoryCost_gmLinkMovedNeighborsProg_le _ _ _ _ _ _ _) _)) _).trans
      (by decide)
  · rw [memoryCost_writeGMProg]; omega

/-- Pure bounds invariant for `gmCompactSlabProg`. -/
@[expose]
def GmCompactSlabInv (U V w₀ n_max h_space base p_del : ℕ) (s : Memory.State) : Prop :=
  let gm := gmAt base U V w₀ n_max h_space s.mem
  let p_last := gm 0 - 1
  1 ≤ gm 0 ∧
  gm 0 ≤ maxFullSlabs n_max ∧
  p_del < gm 0 ∧
  (p_del < p_last → GmMovedSlabInv U V w₀ n_max h_space base p_del p_last s)

/-- Precondition for `gmCompactSlabProg`. -/
@[expose]
def GmCompactSlabPre (U V w₀ n_max h_space w base p_del : ℕ) (s : Memory.State) : Prop :=
  let gm := gmAt base U V w₀ n_max h_space s.mem
  let p_last := gm 0 - 1
  DictEnvGen w (mkDictParams U V w₀ n_max h_space) base ∧
  1 ≤ gm 0 ∧
  gm 0 ≤ maxFullSlabs n_max ∧
  p_del < gm 0 ∧
  (p_del < p_last → GmMovedSlabPre U V w₀ n_max h_space w base p_del p_last s)

/-- Parameter-free precondition for `gmCompactSlabGenProg`. -/
@[expose]
def GmCompactSlabGenPre (w : ℕ) : DictParams × (ℕ × ℕ) → Memory.State → Prop :=
  fun (dp, (base, p_del)) s =>
  DictEnvGen w dp base ∧
  GmCompactSlabPre (dpU dp) (dpV dp) (dpW dp) (dpNMax dp) (dpHSpace dp) w base p_del s

@[simp] theorem gmCompactSlabGenPre_mk (U V w₀ n_max h_space w : ℕ) (d : ℕ × ℕ)
    (s : Memory.State) :
    GmCompactSlabGenPre w (mkDictParams U V w₀ n_max h_space, d) s ↔
      GmCompactSlabPre U V w₀ n_max h_space w d.1 d.2 s :=
  ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

theorem gmMovedSlabInv_after_relink {U V w₀ n_max h_space base p_del p_last : ℕ}
    {s : Memory.State} (hw : 0 < w₀) (hb_pos : 0 < bucketBits n_max)
    (hinv : GmMovedSlabInv U V w₀ n_max h_space base p_del p_last s) :
    GmMovedSlabInv U V w₀ n_max h_space base p_del p_last
      ((Memory.spec 0).clientState s
        (gmRelinkMovedSlabProg U V w₀ n_max h_space ((base, p_del), p_last))) := by
  obtain ⟨_, _, _, _, _, hgm⟩ := gmRelinkMovedSlabProg_effect hw hb_pos s hinv
  rcases hinv with ⟨hp_del_cap, hp_last_cap, hb_last, hs_le, hbel_cap, habv_cap, _⟩
  rcases gmRelinkMovedSlab_preserves_meta
    (gmAt base U V w₀ n_max h_space s.mem) (p_del := p_del) hb_last with ⟨_, hpQ, hpGe⟩
  obtain ⟨hB, hS, hBel, hAbv⟩ := gmSlabMeta_ge n_max p_last
  unfold GmMovedSlabInv
  dsimp only
  rw [hgm, hpGe _ hB, hpGe _ hS, hpGe _ hBel, hpGe _ hAbv, hpQ]
  exact ⟨hp_del_cap, hp_last_cap, hb_last, hs_le, hbel_cap, habv_cap, hb_pos⟩

theorem gmMovedSlabPre_after_relink {U V w₀ n_max h_space w base p_del p_last : ℕ}
    {s : Memory.State} (hw : 0 < w₀)
    (hpre : GmMovedSlabPre U V w₀ n_max h_space w base p_del p_last s) :
    GmMovedSlabPre U V w₀ n_max h_space w base p_del p_last
      ((Memory.spec 0).clientState s
        (gmRelinkMovedSlabProg U V w₀ n_max h_space ((base, p_del), p_last))) :=
  ⟨hpre.1, gmMovedSlabInv_after_relink hw hpre.2.2.2.2.2.2.2 hpre.2⟩

theorem gmCompactSlabProg_effect {U V w n_max h_space base p_del : ℕ}
    (hw : 0 < w) (hb_pos : 0 < bucketBits n_max)
    (s : Memory.State)
    (hpre : GmCompactSlabInv U V w n_max h_space base p_del s) :
    let s' := (Memory.spec 0).clientState s (gmCompactSlabProg U V w n_max h_space (base, p_del))
    s'.frontier = s.frontier ∧
    (∀ a, ¬(base + offGM U V w n_max h_space ≤ a ∧
        a < base + totalSpace U V w n_max h_space) → s'.mem a = s.mem a) ∧
    quotAt base U w n_max h_space s'.mem = quotAt base U w n_max h_space s.mem ∧
    valAt base U V w n_max h_space s'.mem = valAt base U V w n_max h_space s.mem ∧
    lmAt base U V w n_max h_space s'.mem = lmAt base U V w n_max h_space s.mem ∧
    gmAt base U V w n_max h_space s'.mem =
      gmCompactSlab n_max (gmAt base U V w n_max h_space s.mem) p_del := by
  intro s'
  rcases hpre with ⟨h0_pos, h0_le, _, hcond⟩
  set gm := gmAt base U V w n_max h_space s.mem
  set p_last := gm 0 - 1
  have h0_lt := zero_lt_globalMetaLen n_max
  have hmax_le := maxFullSlabs_le n_max
  have hp_last_val_lt : p_last < 2 ^ globalPtrBits n_max :=
    lt_two_pow_globalPtrBits_of_le_n_max (by omega)
  simp only [s', gmCompactSlabProg, gmCompactSlabGenProg, readGMGenProg_mk,
    gmRelinkMovedSlabGenProg_mk, gmLinkMovedNeighborsGenProg_mk, writeGMGenProg_mk]
  have hres : (Memory.spec 0).clientResult s (readGMProg U V w n_max h_space (base, 0)) - 1 =
      p_last := by rw [clientResult_readGMProg s h0_lt]
  rw [StateTransitionSpec.clientState_bind, clientState_readGMProg, hres]
  by_cases hlt : p_del < p_last
  · have hm1 := hcond hlt
    obtain ⟨hf1, hout1, -, -, -, hg1⟩ := gmRelinkMovedSlabProg_effect hw hb_pos s hm1
    obtain ⟨hf2, hout2, -, -, -, hg2⟩ :=
      gmLinkMovedNeighborsProg_effect hw hb_pos _ (gmMovedSlabInv_after_relink hw hb_pos hm1)
    rw [ite_eq_left hlt, StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind]
    refine GmFrame.effect hw ((GmFrame.mk hf1 hout1).trans ⟨hf2, hout2⟩
      |>.trans (gmFrame_writeGMProg hw h0_lt _)) ?_
    rw [gmAt_writeGMProg hw h0_lt hp_last_val_lt, hg2, hg1]
    exact gmCompactSlab_eq_parts gm hlt hm1.2.2.1
  · rw [ite_eq_right hlt]
    refine GmFrame.effect hw (gmFrame_writeGMProg hw h0_lt s) ?_
    unfold gmCompactSlab
    rw [ite_eq_right hlt, gmAt_writeGMProg hw h0_lt hp_last_val_lt]

theorem realizes_gmCompactSlabGen :
    Realizes .exact gmCompactSlabGenProg
      (WordEncoding.encode (α := DictParams × (ℕ × ℕ))) (WordEncoding.encode (α := Unit))
      GmCompactSlabGenPre
      (fun _ _ => 0) := by
  realizeDictWith [gmCompactSlabGenPre_mk, gmMovedSlabGenPre_mk,
    gmRelinkMovedSlabGenProg_mk, gmLinkMovedNeighborsGenProg_mk] using
    [realizes_readGMGen, realizes_writeGMGen, realizes_gmRelinkMovedSlabGen,
      realizes_gmLinkMovedNeighborsGen]
  all_goals try exact h.1
  all_goals try exact zero_lt_globalMetaLen n_max
  all_goals rw [clientResult_readGMProg s (zero_lt_globalMetaLen n_max)] at *
  all_goals try exact h.2.1
  · exact h.2.2.2.2 hc
  · exact gmMovedSlabPre_after_relink hw (h.2.2.2.2 hc)

/-- Parameter-free `Memory.Prog` operation popping the top slab of bucket `b = d.2.2` at
`base = d.2.1` and compacting the physical slab pool. -/
@[expose]
def gmPopSlabGenProg : DictParams × (ℕ × ℕ) → Memory.Prog Unit := fun (dp, (base, b)) => do
  let p_del ← gmUnlinkTopSlabGenProg (dp, (base, b))
  gmCompactSlabGenProg (dp, (base, p_del))

/-- `Memory.Prog` operation popping the top slab of bucket `b = d.2` at `base = d.1` and compacting
the physical slab pool. -/
@[expose]
def gmPopSlabProg (U V w n_max h_space : ℕ) (d : ℕ × ℕ) : Memory.Prog Unit :=
  gmPopSlabGenProg (mkDictParams U V w n_max h_space, d)

@[simp] theorem gmPopSlabGenProg_mk (U V w n_max h_space : ℕ) (d : ℕ × ℕ) :
    gmPopSlabGenProg (mkDictParams U V w n_max h_space, d) =
      gmPopSlabProg U V w n_max h_space d := rfl

theorem memoryCost_gmPopSlabProg_le (U V w n_max h_space : ℕ) (d : ℕ × ℕ) (s : Memory.State) :
    memoryCost (gmPopSlabProg U V w n_max h_space d) s ≤ 68 := by
  simp only [gmPopSlabProg, gmPopSlabGenProg, gmUnlinkTopSlabGenProg_mk, gmCompactSlabGenProg_mk]
  rw [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, memoryCost_gmUnlinkTopSlabProg]
  exact (Nat.add_le_add_left (memoryCost_gmCompactSlabProg_le _ _ _ _ _ _ _) _).trans (by decide)

/-- Pure slab-compaction bounds after unlinking bucket `b`'s top slab from a `SlabBijection`. -/
theorem gmUnlinkTopSlab_compactBounds {n_max b : ℕ} {gm : ℕ → ℕ}
    (hb_pos : 0 < bucketBits n_max) (hb : b < numBuckets n_max)
    (hslab : SlabBijection n_max gm (fun b' => gm (gmQIdx b')) (gm 0))
    (hq_pos : 1 ≤ gm (gmQIdx b)) :
    let p_del := gm (gmSlabTopIdx b)
    let gm' := gmUnlinkTopSlab n_max gm b
    let p_last := gm' 0 - 1
    let b_last := gm' (gmSlabOwnerBIdx n_max p_last)
    let s_last := gm' (gmSlabOwnerSIdx n_max p_last)
    let bel_last := gm' (gmSlabBelowIdx n_max p_last)
    let abv_last := gm' (gmSlabAboveIdx n_max p_last)
    let q_last := gm' (gmQIdx b_last)
    1 ≤ gm' 0 ∧ gm' 0 ≤ maxFullSlabs n_max ∧ p_del < gm' 0 ∧
    (p_del < p_last →
      p_del < maxFullSlabs n_max ∧
      p_last < maxFullSlabs n_max ∧
      b_last < numBuckets n_max ∧
      s_last + 1 ≤ n_max ∧
      (0 < s_last → bel_last < maxFullSlabs n_max) ∧
      (s_last + 1 < q_last → abv_last < maxFullSlabs n_max) ∧
      0 < bucketBits n_max) := by
  intro p_del gm'
  rcases gmUnlinkTopSlab_fields gm hb with ⟨hu0, _, _, huQ, _, huGe, _⟩
  have hdir_le : gmSlabDirBase n_max ≤ gmSlabMetaBase n_max := by wram_omega
  obtain ⟨hB, hS, hBel, hAbv⟩ := gmSlabMeta_ge n_max (gm 0 - 1)
  have hp_del_lt : p_del < gm 0 := hslab.top_lt hb hq_pos
  dsimp only [gm']
  rw [hu0]
  refine ⟨by omega, hslab.nslabs_le, hp_del_lt, fun _ => ?_⟩
  rw [huGe _ (hdir_le.trans hB), huGe _ (hdir_le.trans hS),
    huGe _ (hdir_le.trans hBel), huGe _ (hdir_le.trans hAbv)]
  obtain ⟨hb_last, hs_last, hptr_last⟩ := hslab.owner_valid (gm 0 - 1) (by omega)
  have hq_last_le : gm (gmQIdx (gm (gmSlabOwnerBIdx n_max (gm 0 - 1)))) ≤ gm 0 :=
    q_le_nslabs_of_slabBijection hslab hb_last
  have hmax_le : maxFullSlabs n_max ≤ n_max := maxFullSlabs_le n_max
  refine ⟨lt_of_lt_of_le hp_del_lt hslab.nslabs_le,
    lt_of_lt_of_le (by omega : gm 0 - 1 < gm 0) hslab.nslabs_le,
    hb_last, by have := hslab.nslabs_le; omega, ?_, ?_, hb_pos⟩
  · intro hs_pos
    rw [← hptr_last, hslab.below_eq _ hb_last _ hs_last hs_pos]
    exact hslab.ptr_lt_maxFullSlabs hb_last (by omega)
  · intro hs_lt_q
    rw [huQ _ hb_last] at hs_lt_q
    have hs1_lt : gm (gmSlabOwnerSIdx n_max (gm 0 - 1)) + 1 <
        gm (gmQIdx (gm (gmSlabOwnerBIdx n_max (gm 0 - 1)))) := by
      split_ifs at hs_lt_q with hbeq
      · rw [hbeq]; omega
      · exact hs_lt_q
    rw [← hptr_last, hslab.above_eq _ hb_last _ hs_last hs1_lt]
    exact hslab.ptr_lt_maxFullSlabs hb_last hs1_lt

theorem gmCompactSlabInv_of_slabBijection {U V w₀ n_max h_space base b : ℕ}
    (hw : 0 < w₀) (hb_pos : 0 < bucketBits n_max) (hb : b < numBuckets n_max)
    (s : Memory.State)
    (hslab : SlabBijection n_max (gmAt base U V w₀ n_max h_space s.mem)
      (fun b' => gmAt base U V w₀ n_max h_space s.mem (gmQIdx b'))
      (gmAt base U V w₀ n_max h_space s.mem 0))
    (hq_pos : 1 ≤ gmAt base U V w₀ n_max h_space s.mem (gmQIdx b)) :
    GmCompactSlabInv U V w₀ n_max h_space base
      ((Memory.spec 0).clientResult s (gmUnlinkTopSlabProg U V w₀ n_max h_space (base, b)))
      ((Memory.spec 0).clientState s (gmUnlinkTopSlabProg U V w₀ n_max h_space (base, b))) := by
  obtain ⟨hres, _, _, _, _, _, hgm⟩ :=
    gmUnlinkTopSlabProg_effect (U := U) (V := V) (h_space := h_space) hw hb_pos hb s hslab hq_pos
  unfold GmCompactSlabInv GmMovedSlabInv
  dsimp only
  rw [hres, hgm]
  exact gmUnlinkTopSlab_compactBounds hb_pos hb hslab hq_pos

theorem gmCompactSlabPre_of_gmPopSlabPre {U V w₀ n_max h_space w base b : ℕ} {s : Memory.State}
    (hw : 0 < w₀)
    (h : GmPopSlabPre U V w₀ n_max h_space w base b s) :
    GmCompactSlabPre U V w₀ n_max h_space w base
      ((Memory.spec 0).clientResult s (gmUnlinkTopSlabProg U V w₀ n_max h_space (base, b)))
      ((Memory.spec 0).clientState s (gmUnlinkTopSlabProg U V w₀ n_max h_space (base, b))) := by
  rcases h with ⟨hdict, hslab, hb, hq_pos, hb_pos⟩
  rcases gmCompactSlabInv_of_slabBijection hw hb_pos hb s hslab hq_pos with ⟨h1, h2, h3, h4⟩
  exact ⟨hdict, h1, h2, h3, fun hlt => ⟨hdict, h4 hlt⟩⟩

/-- Under `SlabBijection` and `1 ≤ gm (gmQIdx b)` (`b < numBuckets n_max`), `gmPopSlabProg` runs in
`memoryCost ≤ 68` (`memoryCost_gmPopSlabProg_le`) and preserves `frontier`, `quotAt`, `valAt`,
`lmAt`, and memory outside
`[base + offGM U V w n_max h_space, base + totalSpace U V w n_max h_space)`. It updates `gmAt` to
`gmPopSlab n_max gm b`, unlinking the top slab `p_del` of bucket `b` and compacting
`p_last = gm 0 - 1` into `p_del`. -/
theorem gmPopSlabProg_effect {U V w n_max h_space base b : ℕ}
    (hw : 0 < w) (hb_pos : 0 < bucketBits n_max) (hb : b < numBuckets n_max)
    (s : Memory.State)
    (hslab : SlabBijection n_max (gmAt base U V w n_max h_space s.mem)
      (fun b' => gmAt base U V w n_max h_space s.mem (gmQIdx b'))
      (gmAt base U V w n_max h_space s.mem 0))
    (hq_pos : 1 ≤ gmAt base U V w n_max h_space s.mem (gmQIdx b)) :
    let s' := (Memory.spec 0).clientState s (gmPopSlabProg U V w n_max h_space (base, b))
    s'.frontier = s.frontier ∧
    (∀ a, ¬(base + offGM U V w n_max h_space ≤ a ∧
        a < base + totalSpace U V w n_max h_space) → s'.mem a = s.mem a) ∧
    quotAt base U w n_max h_space s'.mem = quotAt base U w n_max h_space s.mem ∧
    valAt base U V w n_max h_space s'.mem = valAt base U V w n_max h_space s.mem ∧
    lmAt base U V w n_max h_space s'.mem = lmAt base U V w n_max h_space s.mem ∧
    gmAt base U V w n_max h_space s'.mem =
      gmPopSlab n_max (gmAt base U V w n_max h_space s.mem) b := by
  intro s'
  obtain ⟨hres, hf1, hout1, -, -, -, hg1⟩ :=
    gmUnlinkTopSlabProg_effect (U := U) (V := V) (h_space := h_space) hw hb_pos hb s hslab hq_pos
  obtain ⟨hf2, hout2, -, -, -, hg2⟩ := gmCompactSlabProg_effect hw hb_pos _
    (gmCompactSlabInv_of_slabBijection hw hb_pos hb s hslab hq_pos)
  simp only [s', gmPopSlabProg, gmPopSlabGenProg, gmUnlinkTopSlabGenProg_mk,
    gmCompactSlabGenProg_mk]
  rw [StateTransitionSpec.clientState_bind]
  refine GmFrame.effect hw ((GmFrame.mk hf1 hout1).trans ⟨hf2, hout2⟩) ?_
  rw [hg2, hg1, hres]
  rfl

theorem realizes_gmPopSlabGen :
    Realizes .exact gmPopSlabGenProg
      (WordEncoding.encode (α := DictParams × (ℕ × ℕ))) (WordEncoding.encode (α := Unit))
      GmPopSlabGenPre
      (fun _ _ => 0) := by
  unfold gmPopSlabGenProg
  realizeDictWith [gmPopSlabGenPre_mk, gmCompactSlabGenPre_mk, gmUnlinkTopSlabGenProg_mk]
    using [realizes_gmUnlinkTopSlabGen, realizes_gmCompactSlabGen]
  · exact h
  · exact gmCompactSlabPre_of_gmPopSlabPre hw h

end Cslib.DataStructure.Dictionary.WordRAM.Succinct
