/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.HeaderBkt
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.LocPoolArrays
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.SliceBuf
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.SlotArrays
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastOpProg.Bounds

/-!
# Fast Insertion Slot Allocation & Write Primitives

Low-level mutating primitives for fresh fast insertions: backyard slot pop/binding, `(q, v)` slot
writes, and collision vs. direct insertion commit steps.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.fastInsertAllocGenProg`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.insWriteQVAtGenProg`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.insFinishCollisionGenProg`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.insFinishDirectGenProg`

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.fastInsertAllocGenProg_fastStep`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.insWriteQVAtGenProg_fastStep`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.insFinishCollisionGenProg_fastStep`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.insFinishDirectGenProg_fastStep`
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.StateTransitionSpec (clientResult_bind)
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

private theorem fastStep_seq {c U V w n_max base C₁ C₂ C : ℕ} {θ : SeedWhp c U n_max}
    {fs₁ fs₂ : FastState} {s : Memory.State} {p₁ p₂ : Memory.Prog Unit}
    (h₁ : memoryCost p₁ s ≤ C₁ ∧ ValidProg w (base + largeSpaceWhp c U V w n_max) s p₁ ∧
      FastStateStep base c U V w n_max θ fs₁ s ((Memory.spec 0).clientState s p₁))
    (h₂ : memoryCost p₂ ((Memory.spec 0).clientState s p₁) ≤ C₂ ∧
      ValidProg w (base + largeSpaceWhp c U V w n_max) ((Memory.spec 0).clientState s p₁) p₂ ∧
      FastStateStep base c U V w n_max θ fs₂ ((Memory.spec 0).clientState s p₁)
        ((Memory.spec 0).clientState ((Memory.spec 0).clientState s p₁) p₂))
    (hC : C₁ + C₂ ≤ C := by omega) :
    memoryCost (p₁ >>= fun _ => p₂) s ≤ C ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s (p₁ >>= fun _ => p₂) ∧
    FastStateStep base c U V w n_max θ fs₂ s
      ((Memory.spec 0).clientState s (p₁ >>= fun _ => p₂)) :=
  CostBoundedStep.elim (.bind ⟨rfl, rfl, h₁.1, h₁.2.1⟩ ⟨rfl, rfl, h₂.1, h₂.2.1⟩) hC
    (h₁.2.2.trans h₂.2.2)

private theorem fastStep_read_bind {α : Type} {c U V w n_max base C₁ C₂ C : ℕ}
    {θ : SeedWhp c U n_max} {fs' : FastState} {s : Memory.State} {p₁ : Memory.Prog α}
    {p₂ : α → Memory.Prog Unit} {a : α}
    (h₁ : (Memory.spec 0).clientState s p₁ = s ∧ (Memory.spec 0).clientResult s p₁ = a ∧
      memoryCost p₁ s ≤ C₁ ∧ ValidProg w (base + largeSpaceWhp c U V w n_max) s p₁)
    (h₂ : memoryCost (p₂ a) s ≤ C₂ ∧ ValidProg w (base + largeSpaceWhp c U V w n_max) s (p₂ a) ∧
      FastStateStep base c U V w n_max θ fs' s ((Memory.spec 0).clientState s (p₂ a)))
    (hC : C₁ + C₂ ≤ C := by omega) :
    memoryCost (p₁ >>= p₂) s ≤ C ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s (p₁ >>= p₂) ∧
    FastStateStep base c U V w n_max θ fs' s ((Memory.spec 0).clientState s (p₁ >>= p₂)) :=
  CostBoundedStep.elim (.bind ⟨h₁.1, h₁.2.1, h₁.2.2.1, h₁.2.2.2⟩ ⟨rfl, rfl, h₂.1, h₂.2.1⟩) hC
    h₂.2.2

private theorem fastStep_readHdr {c U V w n_max base hdrOff v C₂ C : ℕ}
    {θ : SeedWhp c U n_max} {fs' : FastState} {s : Memory.State}
    {p₂ : ℕ → Memory.Prog Unit} (hoff : hdrOff < 32) (hv : s.mem (base + hdrOff) = v)
    (h₂ : memoryCost (p₂ v) s ≤ C₂ ∧ ValidProg w (base + largeSpaceWhp c U V w n_max) s (p₂ v) ∧
      FastStateStep base c U V w n_max θ fs' s ((Memory.spec 0).clientState s (p₂ v)))
    (hC : 1 + C₂ ≤ C := by omega) :
    memoryCost (readHdrProg (base, hdrOff) >>= p₂) s ≤ C ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s (readHdrProg (base, hdrOff) >>= p₂) ∧
    FastStateStep base c U V w n_max θ fs' s
      ((Memory.spec 0).clientState s (readHdrProg (base, hdrOff) >>= p₂)) :=
  let h1 := readHdrProg_large_spec c U V w n_max hoff (base := base) (s := s)
  fastStep_read_bind ⟨h1.1, h1.2.1.trans hv, h1.2.2.1.le, h1.2.2.2⟩ h₂ hC
/-- Pop one free slot from `poolFreeStack[poolFreeTop - 1]` and decrement `poolFreeTop`. -/
@[irreducible] private def insPopFreeSlotGenProg :
    WhpCoreParams × ℕ → Memory.Prog ℕ
  | (cp, base) => do
    let z1 ← pure 1
    let top ← readHdrProg (base, hdrPoolFreeTop)
    let top' ← pure (top - z1)
    let pSlot ← readPoolFreeStackGenProg ((cp, base), top')
    writeHdrProg ((base, hdrPoolFreeTop), top')
    pure pSlot

/-- Bind backyard slot `pSlot` to `(b, k)` in `backPtr` and `poolOwner`. -/
@[irreducible] private def insBindBackSlotGenProg :
    (((WhpCoreParams × ℕ) × ℕ) × ℕ) × ℕ → Memory.Prog Unit
  | ((((cp, base), b), k), pSlot) => do
    writeBackPtrGenProg ((((cp, base), b), k), pSlot)
    let enc ← pure (b * wpCapBack cp + k)
    writePoolOwnerGenProg (((cp, base), pSlot), enc)

/-- Allocate backyard slot at `(b, X)` when `capFrontWhp ≤ X` (`d = (((cp, base), b), X)`). -/
@[irreducible] def fastInsertAllocGenProg :
    ((WhpCoreParams × ℕ) × ℕ) × ℕ → Memory.Prog Unit
  | (((cp, base), b), X) => do
    let cf ← pure (wpCapFront cp)
    if cf ≤ X then
      let k ← pure (X - cf)
      let pSlot ← insPopFreeSlotGenProg (cp, base)
      insBindBackSlotGenProg ((((cp, base), b), k), pSlot)
    else
      pure ()

theorem realizes_fastInsertAllocGen :
    Realizes .exact fastInsertAllocGenProg
      (WordEncoding.encode (α := ((WhpCoreParams × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w (((cp, base), b), X) s =>
        ∃ (c U V w₀ n_max : ℕ) (fs : FastState),
          WhpLargeEnv c U V w₀ n_max w base ∧
          cp = mkWhpCoreParams c U V w₀ n_max ∧
          FastMemRep base c U V w₀ n_max fs s.mem ∧
          b < numBucketsWhp n_max ∧
          X < totalLocalCoordsWhp n_max ∧
          (capFrontWhp n_max ≤ X →
            0 < fs.poolFreeTop ∧
            fs.poolFreeTop ≤ poolSizeWhp n_max ∧
            fs.poolFreeStack (fs.poolFreeTop - 1) < poolSizeWhp n_max))
      (fun _ _ => 0) := by
  unfold fastInsertAllocGenProg insPopFreeSlotGenProg insBindBackSlotGenProg
  realize [realizes_readHdr, realizes_readPoolFreeStackGen, realizes_writeHdr,
    realizes_writeBackPtrGen, realizes_writePoolOwnerGen] cases ⟨⟨⟨cp, base⟩, b⟩, X⟩
  all_goals
    obtain ⟨c, U, V, _, n_max, fs, henv, rfl, hrep, hb, hX_tl, hcf_fn⟩ := h
    rcases henv.2.2 with ⟨rfl, hth, -⟩
    simp only [wp_large_capFront hth, wp_large_capBack hth, wp_large_M hth,
      wp_large_poolSize hth] at *
    first
    | exact henv.fits_const (by decide) | exact henv.fits_hdr_addr (by decide)
    | exact ⟨c, U, V, w, n_max, henv, rfl⟩ | exact hb | exact Nat.le_of_not_lt hc
    | exact Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hc) hX_tl
    | exact henv.fits_of_le_n_max ((mul_add_lt_mul_bound hb
        (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hc) hX_tl)).le.trans
        (large_index_bounds hth).1)
    | (obtain ⟨hpos, hle_ps, hp_lt⟩ := hcf_fn (Nat.le_of_not_lt hc)
       have ht := readHdrProg_spec (w := 0) (Nat.lt_succ_self (base + hdrPoolFreeTop)) (s := s)
       first
       | rw [ht.2.1, hrep.header.poolFreeTop]
         omega
       | have hp := readPoolFreeStackGenProg_spec henv (j := fs.poolFreeTop - 1) (by omega)
           hrep (s := s)
         simpa only [pure_bind, clientResult_bind, ht.1, ht.2.1, hrep.header.poolFreeTop, hp.1,
           hp.2.1, clientResult_pure_whp] using hp_lt)

theorem fastInsertAllocGenProg_fastStep {c U V w n_max base b X : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hb : b < numBucketsWhp n_max) (hX_tl : X < totalLocalCoordsWhp n_max)
    (hcf_fn : capFrontWhp n_max ≤ X →
      0 < fs.poolFreeTop ∧
      fs.poolFreeTop ≤ poolSizeWhp n_max ∧
      fs.poolFreeStack (fs.poolFreeTop - 1) < poolSizeWhp n_max)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem) :
    let prog := fastInsertAllocGenProg (((mkWhpCoreParams c U V w n_max, base), b), X)
    let s' := (Memory.spec 0).clientState s prog
    memoryCost prog s ≤ 12 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    FastStateStep base c U V w n_max θ (fastInsertAlloc n_max b X fs) s s' := by
  have hth := henv.2.2.2.1
  simp only [fastInsertAllocGenProg, fastInsertAlloc, insPopFreeSlotGenProg,
    insBindBackSlotGenProg, wp_large_capFront hth, wp_large_capBack hth, pure_bind, bind_assoc]
  split_ifs with hcf
  · obtain ⟨hpos, hle_ps, hp_lt⟩ := hcf_fn hcf
    have hk : X - capFrontWhp n_max < capBackWhp n_max := Nat.sub_lt_left_of_lt_add hcf hX_tl
    have hp := readPoolFreeStackGenProg_spec henv (j := fs.poolFreeTop - 1) (by omega) hrep (s := s)
    have hwh := writeHdrProg_fastStep (hdrOff := hdrPoolFreeTop) henv (by decide)
      (henv.fits_of_le_n_max
        ((Nat.sub_le _ _).trans (hle_ps.trans (large_index_bounds hth).2.2.2.1)))
      (by simp [hdrPoolFreeTop]) hseed hrep (val := fs.poolFreeTop - 1)
    have hwb := writeBackPtrGenProg_fastStep henv hb hk
      (pSlot := fs.poolFreeStack (fs.poolFreeTop - 1))
      (hp_lt.le.trans (large_index_bounds hth).2.2.2.1) hwh.2.2.2.1 hwh.2.2.2.2.1
    have hwo := writePoolOwnerGenProg_fastStep henv hp_lt
      ((mul_add_lt_mul_bound hb hk).le.trans (large_index_bounds hth).1) hwb.2.2.2.1 hwb.2.2.2.2.1
    exact fastStep_readHdr (by decide) hrep.header.poolFreeTop
      (fastStep_read_bind ⟨hp.1, hp.2.1, hp.2.2.1.le, hp.2.2.2⟩
        (fastStep_seq ⟨hwh.1.le, hwh.2⟩
          (fastStep_seq ⟨hwb.1.le, hwb.2⟩ ⟨hwo.1.le, hwo.2⟩ le_rfl) le_rfl) le_rfl)
  · exact ⟨by simp, validProg_pure _, FastStateStep.refl hseed hrep⟩

/-- Write `(q_val, v_val)` at `physSlot b X` (`d = ((((cp, base), b), X), (q_val, v_val))`). -/
@[irreducible] def insWriteQVAtGenProg :
    (((WhpCoreParams × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) → Memory.Prog Unit
  | ((((cp, base), b), X), (q_val, v_val)) => do
    let p_new ← physSlotGenProg (((cp, base), b), X)
    writeQuotGenProg (((cp, base), p_new), q_val)
    writeValGenProg (((cp, base), p_new), v_val)

theorem realizes_insWriteQVAtGen :
    Realizes .exact insWriteQVAtGenProg
      (WordEncoding.encode (α := (((WhpCoreParams × ℕ) × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w ((((cp, base), b), X), (q_val, _)) s =>
        ∃ (c U V w₀ n_max : ℕ) (θ : SeedWhp c U n_max) (fs : FastState),
          WhpLargeEnv c U V w₀ n_max w base ∧
          cp = mkWhpCoreParams c U V w₀ n_max ∧
          SeedWhpMemRep base c U w₀ n_max θ s.mem ∧
          FastMemRep base c U V w₀ n_max fs s.mem ∧
          b < numBucketsWhp n_max ∧
          X < totalLocalCoordsWhp n_max ∧
          (capFrontWhp n_max ≤ X → fs.backPtr b (X - capFrontWhp n_max) < poolSizeWhp n_max) ∧
          q_val < 2 ^ quotBitsWhp U n_max)
      (fun _ _ => 0) := by
  unfold insWriteQVAtGenProg
  realize [realizes_physSlotGen, realizes_writeQuotGen, realizes_writeValGen]
    cases ⟨⟨⟨⟨cp, base⟩, b⟩, X⟩, ⟨q_val, v_val⟩⟩
  all_goals
    obtain ⟨c, U, V, _, n_max, θ, fs, henv, rfl, hseed, hrep, hb, hX_tl, hbp, hq_lt⟩ := h
    rcases henv.2.2 with ⟨rfl, hth, -⟩
    first
    | exact ⟨c, U, V, w, n_max, fs, henv, rfl, hrep, hb, hX_tl, hbp⟩
    | exact ⟨c, U, V, w, n_max, henv, rfl⟩
    | (obtain ⟨_, hps_res, hps_lt, _, _⟩ := physSlotGenProg_spec henv hb hX_tl hbp hrep (s := s)
       rwa [hps_res, wp_large_nMax hth])

theorem insWriteQVAtGenProg_fastStep {c U V w n_max base b X q_val v_val : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hb : b < numBucketsWhp n_max) (hX_tl : X < totalLocalCoordsWhp n_max)
    (hbp : capFrontWhp n_max ≤ X → fs.backPtr b (X - capFrontWhp n_max) < poolSizeWhp n_max)
    (hq_lt : q_val < 2 ^ quotBitsWhp U n_max)
    (hv_lt : v_val < 2 ^ valBits V)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem) :
    let prog := insWriteQVAtGenProg
      ((((mkWhpCoreParams c U V w n_max, base), b), X), (q_val, v_val))
    let s' := (Memory.spec 0).clientState s prog
    let p_new := fs.physSlot n_max b X
    memoryCost prog s ≤ 10 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    FastStateStep base c U V w n_max θ
      { fs with
        quotArr := Function.update fs.quotArr p_new q_val
        valArr := Function.update fs.valArr p_new v_val } s s' := by
  obtain ⟨hps_st, hps_res, hps_lt, hps_mc, hps_vp⟩ :=
    physSlotGenProg_spec henv hb hX_tl hbp hrep (s := s)
  have h1 := writeQuotGenProg_fastStep henv hps_lt hq_lt hseed hrep
  have h2 := writeValGenProg_fastStep henv hps_lt hv_lt h1.2.2.2.1 h1.2.2.2.2.1
  simpa only [insWriteQVAtGenProg] using fastStep_read_bind ⟨hps_st, hps_res, hps_mc, hps_vp⟩
    (fastStep_seq ⟨h1.1.le, h1.2⟩ ⟨h2.1.le, h2.2⟩ le_rfl)

/-- Set `bktCount b := X + 1` and `locState b X := tag` (`d = ((((cp, base), b), X), tag)`). -/
@[irreducible] private def insWriteCntLocGenProg :
    (((WhpCoreParams × ℕ) × ℕ) × ℕ) × ℕ → Memory.Prog Unit
  | ((((cp, base), b), X), tag) => do
    let z0 ← pure 0
    let z1 ← pure 1
    let X1 ← pure (X + z1)
    writeBktFieldGenProg ((((cp, base), b), z0), X1)
    writeFastLocGenProg ((((cp, base), b), X), tag)

private theorem realizes_insWriteCntLocGen :
    Realizes .exact insWriteCntLocGenProg
      (WordEncoding.encode (α := (((WhpCoreParams × ℕ) × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w ((((cp, base), b), X), _) _ =>
        ∃ c U V w₀ n_max, WhpLargeEnv c U V w₀ n_max w base ∧
          cp = mkWhpCoreParams c U V w₀ n_max ∧
          b < numBucketsWhp n_max ∧ X < totalLocalCoordsWhp n_max)
      (fun _ _ => 0) := by
  unfold insWriteCntLocGenProg
  realize [realizes_writeBktFieldGen, realizes_writeFastLocGen] cases ⟨⟨⟨⟨cp, base⟩, b⟩, X⟩, tag⟩
  all_goals
    obtain ⟨c, U, V, _, n_max, henv, rfl, hb, hX_tl⟩ := h
    rcases henv.2.2 with ⟨rfl, hth, -⟩
    first
    | exact henv.fits_const (by decide) | exact ⟨c, U, V, w, n_max, henv, rfl⟩
    | exact wp_large_M hth ▸ hb | exact wp_large_totalLoc hth ▸ hX_tl
    | exact henv.fits_of_le_n_max ((Nat.succ_le_of_lt hX_tl).trans ((Nat.le_mul_of_pos_left _
        (by decide)).trans ((Nat.le_add_right _ 32).trans (large_index_bounds hth).2.2.1)))

private theorem insWriteCntLocGenProg_fastStep {c U V w n_max base b X tag : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hb : b < numBucketsWhp n_max) (hX_tl : X < totalLocalCoordsWhp n_max)
    (htag : tag < 4)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem) :
    let prog := insWriteCntLocGenProg ((((mkWhpCoreParams c U V w n_max, base), b), X), tag)
    let s' := (Memory.spec 0).clientState s prog
    memoryCost prog s ≤ 8 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    FastStateStep base c U V w n_max θ
      { fs with
        bktCount := Function.update fs.bktCount b (X + 1)
        locState := Function.update fs.locState b
          (Function.update (fs.locState b) X tag) } s s' := by
  have := (large_index_bounds henv.2.2.2.1).2.2.1
  have h1 := writeBktFieldGenProg_fastStep henv hb (by decide : 0 < 10)
    (by omega : X + 1 ≤ n_max) hseed hrep
  dsimp only [setBktField] at h1
  have h2 := writeFastLocGenProg_fastStep henv hb hX_tl htag h1.2.2.2.1 h1.2.2.2.2.1
  simpa only [insWriteCntLocGenProg, pure_bind] using fastStep_seq ⟨h1.1.le, h1.2⟩ ⟨h2.1.le, h2.2⟩

/-- Increment `liveInsCount b` by `1` (`d = ((cp, base), b)`). -/
@[irreducible] private def insIncLiveInsGenProg :
    (WhpCoreParams × ℕ) × ℕ → Memory.Prog Unit
  | ((cp, base), b) => do
    let z1 ← pure 1
    let f3 ← pure 3
    let lic ← readBktFieldGenProg (((cp, base), b), f3)
    let lic1 ← pure (lic + z1)
    writeBktFieldGenProg ((((cp, base), b), f3), lic1)

/-- Finish collision insertion (`hasFpCollision = true`): write `bktCount`, `locState := 2 + curEp`,
and insert `(b, X)` into `buf curEp` (`d = ((((cp, base), b), X), rKey)`). -/
@[irreducible] def insFinishCollisionGenProg :
    (((WhpCoreParams × ℕ) × ℕ) × ℕ) × ℕ → Memory.Prog Unit
  | ((((cp, base), b), X), rKey) => do
    let z2 ← pure 2
    let ep ← readHdrProg (base, hdrCurEp)
    let tag ← pure (z2 + ep)
    insWriteCntLocGenProg ((((cp, base), b), X), tag)
    bufInsertGenProg ((((cp, base), ep), rKey), (b, X))

theorem realizes_insFinishCollisionGen :
    Realizes .exact insFinishCollisionGenProg
      (WordEncoding.encode (α := (((WhpCoreParams × ℕ) × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w ((((cp, base), b), X), _) s =>
        ∃ (c U V w₀ n_max : ℕ) (θ : SeedWhp c U n_max) (fs : FastState)
            (curMap : ℕ → Option (ℕ × ℕ)),
          WhpLargeEnv c U V w₀ n_max w base ∧
          cp = mkWhpCoreParams c U V w₀ n_max ∧
          SeedWhpMemRep base c U w₀ n_max θ s.mem ∧
          FastMemRep base c U V w₀ n_max fs s.mem ∧
          (fs.curEp = 0 ∨ fs.curEp = 1) ∧
          b < numBucketsWhp n_max ∧
          X < totalLocalCoordsWhp n_max ∧
          (fs.buf fs.curEp).nodeAlloc + cTabWhp c ≤ maxTrieNodesWhp c n_max ∧
          (fs.buf fs.curEp).itemAlloc < qEpochWhp n_max ∧
          ValidBufTrie (cTabWhp c) (bCharWhp n_max) (fs.buf fs.curEp) curMap)
      (fun _ _ => 0) := by
  unfold insFinishCollisionGenProg
  realize [realizes_readHdr, realizes_insWriteCntLocGen, realizes_bufInsertGen]
    cases ⟨⟨⟨⟨cp, base⟩, b⟩, X⟩, rKey⟩
  all_goals
    obtain ⟨c, U, V, _, n_max, θ, fs, curMap, henv, rfl, hseed, hrep, hce, hb, hX_tl,
      hna_cap, hia_cap, hv_cur⟩ := h
    rcases henv.2.2 with ⟨rfl, hth, -⟩
    first
    | exact henv.fits_const (by decide) | exact henv.fits_hdr_addr (by decide)
    | exact ⟨c, U, V, w, n_max, henv, rfl, hb, hX_tl⟩
    | (have hep := readHdrProg_spec (w := 0) (Nat.lt_succ_self (base + hdrCurEp)) (s := s)
       simp only [hep.1, hep.2.1, hrep.header.curEp]
       first
       | exact henv.fits_const (by omega)
       | exact ⟨c, U, V, w, n_max, _, curMap, henv, rfl, hce,
           FastMemRep.buf_rep hce (insWriteCntLocGenProg_fastStep henv hb hX_tl
             (by omega : 2 + fs.curEp < 4) hseed hrep).2.2.2.2.1,
           hv_cur, hna_cap, hia_cap, hb, hX_tl⟩)

/-- Finish direct insertion (`hasFpCollision = false`): write `bktCount`, `locState := 1`, insert
`(fp, X)` into `slices lIdx`, and increment `liveInsCount b`. -/
@[irreducible] def insFinishDirectGenProg :
    (((WhpCoreParams × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) → Memory.Prog Unit
  | ((((cp, base), b), X), (fp, lIdx)) => do
    let z1 ← pure 1
    insWriteCntLocGenProg ((((cp, base), b), X), z1)
    btreeInsertGenProg ((((cp, base), lIdx), fp), X)
    insIncLiveInsGenProg ((cp, base), b)

theorem realizes_insFinishDirectGen :
    Realizes .exact insFinishDirectGenProg
      (WordEncoding.encode (α := (((WhpCoreParams × ℕ) × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w ((((cp, base), b), X), (fp, lIdx)) s =>
        ∃ (c U V w₀ n_max : ℕ) (θ : SeedWhp c U n_max) (fs : FastState) (lm : ℕ → Option ℕ),
          WhpLargeEnv c U V w₀ n_max w base ∧
          cp = mkWhpCoreParams c U V w₀ n_max ∧
          SeedWhpMemRep base c U w₀ n_max θ s.mem ∧
          FastMemRep base c U V w₀ n_max fs s.mem ∧
          b < numBucketsWhp n_max ∧
          X < totalLocalCoordsWhp n_max ∧
          lIdx = fs.liveSliceIdx b ∧
          lIdx < 3 * numBucketsWhp n_max ∧
          fp < 2 ^ fpBitsWhp n_max ∧
          fs.liveInsCount b ≤ 8 * (slabScale n_max) ^ 12 ∧
          ValidWhpSlice n_max (fs.liveInsCount b) (fs.slices lIdx) lm)
      (fun _ _ => 0) := by
  unfold insFinishDirectGenProg insIncLiveInsGenProg
  realize [realizes_insWriteCntLocGen, realizes_btreeInsertGen, realizes_readBktFieldGen,
    realizes_writeBktFieldGen] cases ⟨⟨⟨⟨cp, base⟩, b⟩, X⟩, ⟨fp, lIdx⟩⟩
  all_goals
    obtain ⟨c, U, V, _, n_max, θ, fs, lm, henv, rfl, hseed, hrep, hb, hX_tl, rfl,
      hlIdx, hfp_lt, hlic, hv_l⟩ := h
    rcases henv.2.2 with ⟨rfl, hth, -⟩
    first
    | exact henv.fits_const (by decide) | exact ⟨c, U, V, w, n_max, henv, rfl⟩
    | exact ⟨c, U, V, w, n_max, henv, rfl, hb, hX_tl⟩ | exact wp_large_M hth ▸ hb
    | (have hval_X := loc_lt_two_pow_valLaneBits hX_tl
       have hwc := insWriteCntLocGenProg_fastStep henv hb hX_tl (by decide : 1 < 4) hseed hrep
       first
       | exact ⟨c, U, V, w, n_max, fs.liveInsCount b, _, lm,
           henv, rfl, hlIdx, hlic, FastMemRep.slice_rep hlIdx hwc.2.2.2.2.1, hv_l, hfp_lt, hval_X⟩
       | (have hbi := btreeInsertGenProg_fastStep henv hlIdx hlic
            hwc.2.2.2.1 hwc.2.2.2.2.1 hv_l hfp_lt hval_X
          exact (readBktFieldGenProg_spec henv hb (by decide : 3 < 10) hbi.2.2.2.2.1).2.1.symm ▸
            henv.fits_of_le_n_max
              (Nat.succ_le_of_lt (hlic.trans_lt (large_bounds_lt_n_max hth).2.2.2.1))))

theorem insFinishCollisionGenProg_fastStep {c U V w n_max base b X rKey : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {curMap : ℕ → Option (ℕ × ℕ)} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hce : fs.curEp = 0 ∨ fs.curEp = 1)
    (hb : b < numBucketsWhp n_max) (hX_tl : X < totalLocalCoordsWhp n_max)
    (hna_cap : (fs.buf fs.curEp).nodeAlloc + cTabWhp c ≤ maxTrieNodesWhp c n_max)
    (hia_cap : (fs.buf fs.curEp).itemAlloc < qEpochWhp n_max)
    (hv_cur : ValidBufTrie (cTabWhp c) (bCharWhp n_max) (fs.buf fs.curEp) curMap)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem) :
    let prog := insFinishCollisionGenProg
      ((((mkWhpCoreParams c U V w n_max, base), b), X), rKey)
    let s' := (Memory.spec 0).clientState s prog
    let ep := fs.curEp
    let tr' := bufInsert (cTabWhp c) (bCharWhp n_max) (fs.buf ep) rKey b X
    memoryCost prog s ≤ 20 * cTabWhp c + 33 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    FastStateStep base c U V w n_max θ
      { fs with
        bktCount := Function.update fs.bktCount b (X + 1)
        locState := Function.update fs.locState b
          (Function.update (fs.locState b) X (2 + ep))
        buf := Function.update fs.buf ep tr' } s s' := by
  have h1 := insWriteCntLocGenProg_fastStep henv hb hX_tl (by omega : 2 + fs.curEp < 4) hseed hrep
  have h2 := bufInsertGenProg_fastStep henv hce h1.2.2.2.1 h1.2.2.2.2.1 hv_cur
    hna_cap hia_cap hb hX_tl (rKey := rKey)
  simpa only [insFinishCollisionGenProg, pure_bind] using fastStep_readHdr (by decide)
    hrep.header.curEp (fastStep_seq h1 h2 le_rfl)

theorem insFinishDirectGenProg_fastStep {c U V w n_max base b X fp lIdx : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {lm : ℕ → Option ℕ} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hb : b < numBucketsWhp n_max) (hX_tl : X < totalLocalCoordsWhp n_max)
    (hlIdx_eq : lIdx = fs.liveSliceIdx b)
    (hlIdx : lIdx < 3 * numBucketsWhp n_max)
    (hfp_lt : fp < 2 ^ fpBitsWhp n_max)
    (hlic : fs.liveInsCount b ≤ 8 * (slabScale n_max) ^ 12)
    (hv_l : ValidWhpSlice n_max (fs.liveInsCount b) (fs.slices lIdx) lm)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem) :
    let prog := insFinishDirectGenProg
      ((((mkWhpCoreParams c U V w n_max, base), b), X), (fp, lIdx))
    let s' := (Memory.spec 0).clientState s prog
    let sl' := btreeInsert (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
      (fs.slices lIdx) fp X
    memoryCost prog s ≤ 2440 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    FastStateStep base c U V w n_max θ
      { fs with
        bktCount := Function.update fs.bktCount b (X + 1)
        locState := Function.update fs.locState b (Function.update (fs.locState b) X 1)
        slices := Function.update fs.slices lIdx sl'
        liveInsCount := Function.update fs.liveInsCount b (fs.liveInsCount b + 1) } s s' := by
  subst hlIdx_eq
  have h1 := insWriteCntLocGenProg_fastStep henv hb hX_tl (by decide : 1 < 4) hseed hrep
  have h2 := btreeInsertGenProg_fastStep henv hlIdx hlic h1.2.2.2.1 h1.2.2.2.2.1 hv_l hfp_lt
    (loc_lt_two_pow_valLaneBits hX_tl)
  have hr := readBktFieldGenProg_spec henv hb (by decide : 3 < 10) h2.2.2.2.2.1
  have hw := writeBktFieldGenProg_fastStep henv hb (by decide : 3 < 10)
    (Nat.succ_le_of_lt (hlic.trans_lt (large_bounds_lt_n_max henv.2.2.2.1).2.2.2.1))
    h2.2.2.2.1 h2.2.2.2.2.1
  dsimp only [getBktField, setBktField] at hr hw
  simpa only [insFinishDirectGenProg, insIncLiveInsGenProg, pure_bind] using fastStep_seq h1
    (fastStep_seq h2 (fastStep_read_bind ⟨hr.1, hr.2.1, hr.2.2.1.le, hr.2.2.2⟩ ⟨hw.1.le, hw.2⟩
      le_rfl) le_rfl)

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
