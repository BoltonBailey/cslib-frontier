/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolSteps.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolSteps.ActStep
import CslibFrontier.Foundations.Logic.Function.UpdateKernel
import CslibFrontier.Tactic.UpdateSimp

/-!
# Top-Boundary Swap and Cleaning Preservation for `BlockPoolState`

All definitions and theorems in this module are **original**. They prove `CoreValid` and live
logical-coordinate lookup preservation across `BlockPoolState.commitTopSwap`,
`BlockPoolState.topSwapStepOne`, and `BlockPoolState.topCleanOne`.

## Main definitions

* `BlockPoolState.CommitTopSwapFrame`: named frame of preserved fields and
  `Equiv.swap topSwapSrc topSwapDst`-transposed block metadata tables for `commitTopSwap`.
* `BlockPoolState.TopCleanStartSwapSpec`: named startup specification when `topCleanOne` opens a
  new top-boundary swap moving the committed slab at `bFull - 2` to `unresStack findTopSwapIdx`.

## Main results

* `BlockPoolState.CoreValid.commitTopSwap_fields_and_unres`: `commitTopSwap` satisfies
  `CommitTopSwapFrame`.
* `BlockPoolState.CoreValid.topSwapStepOne_spec`: advancing or committing an active top-boundary
  swap satisfies `StepPreserves`.
* `BlockPoolState.CoreValid.topClean_startSwap_spec`: starting a top-boundary swap on a committed
  slab at `bFull - 2` satisfies `TopCleanStartSwapSpec`.
* `BlockPoolState.CoreValid.topCleanOne_spec`: executing one top-boundary cleaning step (assuming
  `actCode b = K → q b < maxSlabs` for every `b < M`) satisfies `StepPreserves`.

## Implementation notes

During an active top-boundary swap (`topSwapAct = 1`), `effBlk` swaps `topSwapSrc` and
`topSwapDst` on all offsets `< topSwapCur`. Each intermediate `topSwapStepOne` tick emits one
physical swap at offset `topSwapCur` and increments `topSwapCur`. On the final tick
(`topSwapCur + 1 = K`), `commitTopSwap` absorbs the full `Equiv.swap topSwapSrc topSwapDst`
transposition into all block metadata tables (`blkTag`, `blkMeta1`, `blkMeta2`, `unresStack`,
`tbPhysBlk`, `slabOf`, `actBlk`) and clears `topSwapAct` to `0`. Packaging the startup step as
`TopCleanStartSwapSpec` eliminates long positional projection chains in downstream metadata
programs.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 4–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.DataStructure
open Cslib.DataStructure.WordRAM.Resizable
open Finset
open Cslib.ForMathlib.Function (update_update_apply_of_ne)

namespace BlockPoolState

/-- Named frame of all preserved fields and `Equiv.swap topSwapSrc topSwapDst`-transposed block
metadata tables from `bp` to `bp' = bp.commitTopSwap`. -/
structure CommitTopSwapFrame (bp bp' : BlockPoolState) : Prop where
  /-- Bucket count `M` is preserved. -/
  M : bp'.M = bp.M
  /-- Slab size `K` is preserved. -/
  K : bp'.K = bp.K
  /-- Per-bucket slab capacity `maxSlabs` is preserved. -/
  maxSlabs : bp'.maxSlabs = bp.maxSlabs
  /-- Live slot count `nSide` is preserved. -/
  nSide : bp'.nSide = bp.nSide
  /-- Committed slab count map `q` is preserved. -/
  q : bp'.q = bp.q
  /-- Tail length map `r` is preserved. -/
  r : bp'.r = bp.r
  /-- Tail ring head map `head` is preserved. -/
  head : bp'.head = bp.head
  /-- Active job code map `actCode` is preserved. -/
  actCode : bp'.actCode = bp.actCode
  /-- Tail ring directory `tailRing` is preserved. -/
  tailRing : bp'.tailRing = bp.tailRing
  /-- Unreserved stack length `unresLen` is preserved. -/
  unresLen : bp'.unresLen = bp.unresLen
  /-- Tail-block ID high-water mark `tbHighWater` is preserved. -/
  tbHighWater : bp'.tbHighWater = bp.tbHighWater
  /-- Free tail-block stack pointer `freeTbTop` is preserved. -/
  freeTbTop : bp'.freeTbTop = bp.freeTbTop
  /-- Free tail-block stack `freeTbStack` is preserved. -/
  freeTbStack : bp'.freeTbStack = bp.freeTbStack
  /-- Tail owner bucket map `tailOwnerBkt` is preserved. -/
  tailOwnerBkt : bp'.tailOwnerBkt = bp.tailOwnerBkt
  /-- Tail owner ring slot map `tailOwnerRing` is preserved. -/
  tailOwnerRing : bp'.tailOwnerRing = bp.tailOwnerRing
  /-- Top-boundary swap active flag is cleared to `0`. -/
  topSwapAct : bp'.topSwapAct = 0
  /-- Block tags are permuted by `Equiv.swap topSwapSrc topSwapDst`. -/
  blkTag : ∀ P, bp'.blkTag P = bp.blkTag (Equiv.swap bp.topSwapSrc bp.topSwapDst P)
  /-- First block metadata is permuted by `Equiv.swap topSwapSrc topSwapDst`. -/
  blkMeta1 : ∀ P, bp'.blkMeta1 P = bp.blkMeta1 (Equiv.swap bp.topSwapSrc bp.topSwapDst P)
  /-- Second block metadata is permuted by `Equiv.swap topSwapSrc topSwapDst`. -/
  blkMeta2 : ∀ P, bp'.blkMeta2 P = bp.blkMeta2 (Equiv.swap bp.topSwapSrc bp.topSwapDst P)
  /-- Unreserved stack entries are permuted by `Equiv.swap topSwapSrc topSwapDst`. -/
  unresStack : ∀ i < bp.unresLen,
    bp'.unresStack i = Equiv.swap bp.topSwapSrc bp.topSwapDst (bp.unresStack i)

/-- Startup specification when `topCleanOne` opens a new top-boundary swap moving the committed
slab `bp.bFull - 2` to the unreserved block `bp.unresStack bp.findTopSwapIdx`. -/
structure TopCleanStartSwapSpec (bp : BlockPoolState) : Prop where
  /-- The selected unreserved-stack index lies below `bp.unresLen`. -/
  idx_lt : bp.findTopSwapIdx < bp.unresLen
  /-- The destination block is a full block `< bp.bFull`. -/
  dst_lt : bp.unresStack bp.findTopSwapIdx < bp.bFull
  /-- The destination block stays at least three blocks below `bp.bFull`. -/
  dst_add_three_le : bp.unresStack bp.findTopSwapIdx + 3 ≤ bp.bFull
  /-- The destination block is initially unreserved (`blkTag = 0`). -/
  dst_blkTag : bp.blkTag (bp.unresStack bp.findTopSwapIdx) = 0
  /-- The started swap state satisfies `CoreValid`. -/
  coreValid : (bp.startTopSwap (bp.bFull - 2) (bp.unresStack bp.findTopSwapIdx)).CoreValid
  /-- Starting the top-boundary swap preserves every `toPhys` coordinate. -/
  toPhys : ∀ b' loc',
    (bp.startTopSwap (bp.bFull - 2) (bp.unresStack bp.findTopSwapIdx)).toPhys b' loc' =
      bp.toPhys b' loc'
  /-- The started swap state activates `topSwapAct = 1`. -/
  topSwapAct :
    (bp.startTopSwap (bp.bFull - 2) (bp.unresStack bp.findTopSwapIdx)).topSwapAct = 1
  /-- The started swap state sets `topSwapSrc = bp.bFull - 2`. -/
  topSwapSrc :
    (bp.startTopSwap (bp.bFull - 2) (bp.unresStack bp.findTopSwapIdx)).topSwapSrc = bp.bFull - 2
  /-- The started swap state sets `topSwapDst = bp.unresStack bp.findTopSwapIdx`. -/
  topSwapDst :
    (bp.startTopSwap (bp.bFull - 2) (bp.unresStack bp.findTopSwapIdx)).topSwapDst =
      bp.unresStack bp.findTopSwapIdx
  /-- The started swap state initializes `topSwapCur = 0`. -/
  topSwapCur :
    (bp.startTopSwap (bp.bFull - 2) (bp.unresStack bp.findTopSwapIdx)).topSwapCur = 0
  /-- `topCleanOne` equals one `topSwapStepOne` from the started swap state. -/
  topCleanOne_eq :
    bp.topCleanOne =
      (bp.startTopSwap (bp.bFull - 2) (bp.unresStack bp.findTopSwapIdx)).topSwapStepOne

section CommitTopSwap

variable {bp bp' : BlockPoolState}

private theorem CommitTopSwapFrame.bFull (hf : CommitTopSwapFrame bp bp') :
    bp'.bFull = bp.bFull := by
  unfold BlockPoolState.bFull
  rw [hf.nSide, hf.K]

private theorem CommitTopSwapFrame.actCur (hf : CommitTopSwapFrame bp bp') (b : ℕ) :
    bp'.actCur b = bp.actCur b :=
  actCur_of_eq hf.K (congrFun hf.actCode b)

private theorem swap_mem_iff {s : Set ℕ} {S D : ℕ} (hS : S ∈ s) (hD : D ∈ s) (P : ℕ) :
    Equiv.swap S D P ∈ s ↔ P ∈ s :=
  ⟨fun h => Equiv.swap_apply_self S D P ▸ (Equiv.bijOn_swap hS hD).mapsTo h,
    fun h => (Equiv.bijOn_swap hS hD).mapsTo h⟩

private theorem update_inv_swap_single (f key : ℕ → ℕ) (S D : ℕ) {i : ℕ}
    (hkey_D : f (key D) = D) (hinv : key (f i) = i) (hneS : f i ≠ S) :
    Function.update f (key D) S i = Equiv.swap S D (f i) := by
  by_cases hiD : i = key D
  · subst hiD
    rw [Function.update_self, hkey_D]
    exact (Equiv.swap_apply_right S D).symm
  · rw [Function.update_of_ne hiD]
    have hneD : f i ≠ D := fun h => hiD (hinv.symm.trans (by rw [h]))
    exact (Equiv.swap_apply_of_ne_of_ne hneS hneD).symm

private theorem update_inv_swap_double (f key : ℕ → ℕ) (S D : ℕ) {i : ℕ}
    (hkey_D : f (key D) = D) (hkey_S : f (key S) = S) (hinv : key (f i) = i) :
    Function.update (Function.update f (key D) S) (key S) D i = Equiv.swap S D (f i) := by
  by_cases hiS : i = key S
  · subst hiS
    rw [Function.update_self, hkey_S]
    exact (Equiv.swap_apply_left S D).symm
  · update_simp using update_inv_swap_single f key S D hkey_D hinv
      (fun h => hiS (hinv.symm.trans (by rw [h])))

/-- `commitTopSwap` preserves non-swap state fields and permutes `blkTag`, `blkMeta1`, `blkMeta2`,
and `unresStack` by `Equiv.swap topSwapSrc topSwapDst`. -/
theorem CoreValid.commitTopSwap_fields_and_unres (hv : bp.CoreValid) (ha1 : bp.topSwapAct = 1) :
    CommitTopSwapFrame bp bp.commitTopSwap := by
  obtain ⟨_, hS_lt, hD_lt, hD_tag0, _⟩ := hv.topSwap_valid ha1
  set S := bp.topSwapSrc
  set D := bp.topSwapDst
  obtain ⟨_, hposD_eq⟩ := hv.unres_bwd D hD_lt hD_tag0
  have hbt' : ∀ P, bp.commitTopSwap.blkTag P = bp.blkTag (Equiv.swap S D P) := fun P => by
    unfold commitTopSwap
    dsimp only
    split_ifs <;> exact hD_tag0 ▸ congrFun (Equiv.comp_swap_eq_update S D bp.blkTag).symm P
  have hm1' : ∀ P, bp.commitTopSwap.blkMeta1 P = bp.blkMeta1 (Equiv.swap S D P) := fun P => by
    unfold commitTopSwap
    dsimp only
    split_ifs <;> exact congrFun (Equiv.comp_swap_eq_update S D bp.blkMeta1).symm P
  have hm2' : ∀ P, bp.commitTopSwap.blkMeta2 P = bp.blkMeta2 (Equiv.swap S D P) := fun P => by
    unfold commitTopSwap
    dsimp only
    split_ifs <;> exact congrFun (Equiv.comp_swap_eq_update S D bp.blkMeta2).symm P
  have huS : ∀ i < bp.unresLen,
      bp.commitTopSwap.unresStack i = Equiv.swap S D (bp.unresStack i) := fun i hi => by
    obtain ⟨_, ht0, hm1i⟩ := hv.unres_fwd i hi
    unfold commitTopSwap
    dsimp only
    split_ifs with hS0
    · exact update_inv_swap_double bp.unresStack bp.blkMeta1 S D hposD_eq
        (hv.unres_bwd S hS_lt hS0).2 hm1i
    · exact update_inv_swap_single bp.unresStack bp.blkMeta1 S D hposD_eq hm1i
        (fun h => hS0 (by change bp.blkTag S = 0; rwa [← h]))
    · exact update_inv_swap_single bp.unresStack bp.blkMeta1 S D hposD_eq hm1i
        (fun h => hS0 (by change bp.blkTag S = 0; rwa [← h]))
  generalize hcs : bp.commitTopSwap = bp' at hbt' hm1' hm2' huS ⊢
  unfold commitTopSwap at hcs
  dsimp only at hcs
  split_ifs at hcs <;> subst hcs <;>
    exact
      { M := rfl, K := rfl, maxSlabs := rfl, nSide := rfl, q := rfl, r := rfl, head := rfl,
        actCode := rfl, tailRing := rfl, unresLen := rfl, tbHighWater := rfl, freeTbTop := rfl,
        freeTbStack := rfl, tailOwnerBkt := rfl, tailOwnerRing := rfl, topSwapAct := rfl,
        blkTag := hbt', blkMeta1 := hm1', blkMeta2 := hm2', unresStack := huS }

private theorem CoreValid.commitTopSwap_tbPhysBlk (hv : bp.CoreValid) (ha1 : bp.topSwapAct = 1) :
    (∀ P ≤ bp.bFull, (bp.blkTag P = 0 ∨ bp.blkTag P = 2) →
      bp.commitTopSwap.tbPhysBlk (bp.blkMeta2 P) = Equiv.swap bp.topSwapSrc bp.topSwapDst P) ∧
    bp.commitTopSwap.TbAllocInv := by
  obtain ⟨_, hS_lt, hD_lt, hD_tag0, _⟩ := hv.topSwap_valid ha1
  set S := bp.topSwapSrc
  set D := bp.topSwapDst
  set τ := Equiv.swap S D
  obtain ⟨_, htbD_eq⟩ := hv.tbAlloc.tb_fwd D hD_lt.le (Or.inl hD_tag0)
  have htb : ∀ P ≤ bp.bFull, (bp.blkTag P = 0 ∨ bp.blkTag P = 2) →
      bp.commitTopSwap.tbPhysBlk (bp.blkMeta2 P) = τ P := fun P hP ht => by
    obtain ⟨_, htb_P⟩ := hv.tbAlloc.tb_fwd P hP ht
    have hinv : bp.blkMeta2 (bp.tbPhysBlk (bp.blkMeta2 P)) = bp.blkMeta2 P :=
      congrArg bp.blkMeta2 htb_P
    unfold commitTopSwap
    dsimp only
    split_ifs with hS0 hS1
    · exact (update_inv_swap_double bp.tbPhysBlk bp.blkMeta2 S D htbD_eq
        (hv.tbAlloc.tb_fwd S hS_lt.le (Or.inl hS0)).2 hinv).trans (congrArg τ htb_P)
    · exact (update_inv_swap_single bp.tbPhysBlk bp.blkMeta2 S D htbD_eq hinv fun h => by
        have : bp.blkTag P = 1 := (htb_P ▸ h).symm ▸ hS1
        omega).trans (congrArg τ htb_P)
    · have hS2 : bp.blkTag S = 2 := by
        have := hv.blkTag_lt S hS_lt
        dsimp only [S] at *
        omega
      exact (update_inv_swap_double bp.tbPhysBlk bp.blkMeta2 S D htbD_eq
        (hv.tbAlloc.tb_fwd S hS_lt.le (Or.inr hS2)).2 hinv).trans (congrArg τ htb_P)
  have hf := hv.commitTopSwap_fields_and_unres ha1
  have hBf := hf.bFull
  have hτ_le : ∀ P, τ P ≤ bp.bFull ↔ P ≤ bp.bFull :=
    swap_mem_iff (s := Set.Iic bp.bFull) hS_lt.le hD_lt.le
  exact ⟨htb,
    { freeTb_inj := by simpa only [hf.freeTbTop, hf.freeTbStack] using hv.tbAlloc.freeTb_inj
      tbHighWater_le_max := by
        simpa only [hf.tbHighWater, hf.M] using hv.tbAlloc.tbHighWater_le_max
      tb_fwd := fun P hP ht =>
        have hP' := (hτ_le P).mpr (hBf ▸ hP)
        have ht' := hf.blkTag P ▸ ht
        ⟨hf.blkMeta2 P ▸ hf.tbHighWater.symm ▸ (hv.tbAlloc.tb_fwd _ hP' ht').1,
         by rw [hf.blkMeta2, htb _ hP' ht', Equiv.swap_apply_self]⟩
      freeTb_valid := fun i hi =>
        have ⟨hfs_lt, hfs_ne⟩ := hv.tbAlloc.freeTb_valid i (hf.freeTbTop ▸ hi)
        ⟨by simpa only [hf.freeTbStack, hf.tbHighWater] using hfs_lt, fun P hP ht => by
          rw [hf.blkMeta2, hf.freeTbStack]
          exact hfs_ne _ ((hτ_le P).mpr (hBf ▸ hP)) (hf.blkTag P ▸ ht)⟩
      tbHighWater_supply := by
        rw [hf.tbHighWater, hf.freeTbTop, hBf, Finset.card_equiv τ
          (t := (Finset.range (bp.bFull + 1)).filter
            (fun P => bp.blkTag P = 0 ∨ bp.blkTag P = 2))
          fun P => by
            simp only [τ, S, D, mem_filter, mem_range, Nat.lt_succ_iff, hf.blkTag, hτ_le]]
        exact hv.tbAlloc.tbHighWater_supply }⟩

private theorem CoreValid.commitTopSwap_owner_maps (hv : bp.CoreValid) (ha1 : bp.topSwapAct = 1) :
    (∀ b < bp.M, ∀ vp < bp.q b,
      bp.commitTopSwap.slabOf b vp = Equiv.swap bp.topSwapSrc bp.topSwapDst (bp.slabOf b vp)) ∧
    (∀ b < bp.M, bp.actCode b ≠ 0 →
      bp.commitTopSwap.actBlk b = Equiv.swap bp.topSwapSrc bp.topSwapDst (bp.actBlk b)) := by
  obtain ⟨_, hS_lt, _, hD_tag0, _⟩ := hv.topSwap_valid ha1
  set S := bp.topSwapSrc
  set D := bp.topSwapDst
  have hslab_ne (hS1 : bp.blkTag S ≠ 1) b (hb : b < bp.M) vp (hvp : vp < bp.q b) :
      bp.slabOf b vp = Equiv.swap S D (bp.slabOf b vp) :=
    have h1 := (hv.slab_fwd b hb vp hvp).2.1
    (Equiv.swap_apply_of_ne_of_ne (fun h => hS1 (by rwa [← h])) (fun h => by grind)).symm
  have hact_ne (hS2 : bp.blkTag S ≠ 2) b (hb : b < bp.M) (hne : bp.actCode b ≠ 0) :
      bp.actBlk b = Equiv.swap S D (bp.actBlk b) :=
    have h1 := (hv.act_fwd b hb hne).2.1
    (Equiv.swap_apply_of_ne_of_ne (fun h => hS2 (by rwa [← h])) (fun h => by grind)).symm
  unfold commitTopSwap
  dsimp only
  split_ifs with ht0 ht1
  · exact ⟨hslab_ne (by dsimp only [S]; omega), hact_ne (by dsimp only [S]; omega)⟩
  · obtain ⟨_, _, hslS⟩ := hv.slab_bwd S hS_lt ht1
    refine ⟨fun b hb vp hvp => ?_, hact_ne (by dsimp only [S]; omega)⟩
    obtain ⟨_, hs1, hm1, hm2⟩ := hv.slab_fwd b hb vp hvp
    dsimp only
    by_cases hS : b = bp.blkMeta1 bp.topSwapSrc ∧ vp = bp.blkMeta2 bp.topSwapSrc
    · obtain ⟨rfl, rfl⟩ := hS
      rw [Function.update_self, Function.update_self]
      exact (Equiv.swap_apply_left S D).symm.trans (congrArg (Equiv.swap S D) hslS.symm)
    · rw [update_update_apply_of_ne hS]
      exact (Equiv.swap_apply_of_ne_of_ne
        (fun h => hS ⟨hm1.symm.trans (congrArg bp.blkMeta1 h),
          hm2.symm.trans (congrArg bp.blkMeta2 h)⟩)
        (fun h => by grind)).symm
  · have ht2 : bp.blkTag S = 2 := by
      have := hv.blkTag_lt S hS_lt
      dsimp only [S] at *
      omega
    obtain ⟨_, _, hacS⟩ := hv.act_bwd S hS_lt ht2
    refine ⟨hslab_ne ht1, fun b hb hne => ?_⟩
    obtain ⟨_, ha2, hm1⟩ := hv.act_fwd b hb hne
    simpa only [Equiv.swap_comm] using
      update_inv_swap_single bp.actBlk bp.blkMeta1 D S hacS hm1 (fun h => by grind)

/-- `commitTopSwap` preserves `CoreValid` whenever a top-swap job is active. -/
theorem CoreValid.commitTopSwap_coreValid (hv : bp.CoreValid) (ha1 : bp.topSwapAct = 1) :
    bp.commitTopSwap.CoreValid := by
  obtain ⟨_, hS_lt, hD_lt, _, _⟩ := hv.topSwap_valid ha1
  set τ := Equiv.swap bp.topSwapSrc bp.topSwapDst
  have hτ_inv : ∀ P, τ (τ P) = P := Equiv.swap_apply_self _ _
  have hτ_lt : ∀ P, τ P < bp.bFull ↔ P < bp.bFull :=
    swap_mem_iff (s := Set.Iio bp.bFull) hS_lt hD_lt
  have hτ_le : ∀ P, τ P ≤ bp.bFull ↔ P ≤ bp.bFull :=
    swap_mem_iff (s := Set.Iic bp.bFull) hS_lt.le hD_lt.le
  have hf := hv.commitTopSwap_fields_and_unres ha1
  obtain ⟨htb, htb_inv⟩ := hv.commitTopSwap_tbPhysBlk ha1
  obtain ⟨hsl, hab⟩ := hv.commitTopSwap_owner_maps ha1
  have hBf := hf.bFull
  have hrem : bp.commitTopSwap.rem = bp.rem := by simp only [rem, hf.nSide, hf.K]
  have hacur := hf.actCur
  exact
    { M_pos := hf.M.symm ▸ hv.M_pos
      K_ge := hf.K.symm ▸ hv.K_ge
      tbAlloc := htb_inv
      topSwap_act_le := hf.topSwapAct ▸ Nat.zero_le 1
      topSwap_valid := fun h => absurd (hf.topSwapAct.symm.trans h) (by decide)
      bkt_bounds := fun b hb => by
        rw [hf.q, hf.maxSlabs, hf.r, hf.K, hf.head, hf.actCode, hacur]
        exact hv.bkt_bounds b (hf.M ▸ hb)
      blkTag_lt := fun P hP => hf.blkTag P ▸ hv.blkTag_lt _ ((hτ_lt P).mpr (hBf ▸ hP))
      blkTag_top := by
        rw [hBf, hf.blkTag,
          Equiv.swap_apply_of_ne_of_ne (ne_of_lt hS_lt).symm (ne_of_lt hD_lt).symm]
        exact hv.blkTag_top
      unres_fwd := fun i hi => by
        rw [hf.unresStack i (hf.unresLen ▸ hi), hBf, hf.blkTag, hf.blkMeta1, hτ_lt, hτ_inv]
        exact hv.unres_fwd i (hf.unresLen ▸ hi)
      unres_bwd := fun P hP ht => by
        obtain ⟨a1, a2⟩ := hv.unres_bwd _ ((hτ_lt P).mpr (hBf ▸ hP)) (hf.blkTag P ▸ ht)
        exact ⟨by simpa only [hf.blkMeta1, hf.unresLen] using a1,
          by rw [hf.blkMeta1, hf.unresStack _ a1, a2, hτ_inv]⟩
      slab_fwd := fun b hb vp hvp => by
        rw [hsl b (hf.M ▸ hb) vp (hf.q ▸ hvp), hBf, hf.blkTag, hf.blkMeta1, hf.blkMeta2,
          hτ_lt, hτ_inv]
        exact hv.slab_fwd b (hf.M ▸ hb) vp (hf.q ▸ hvp)
      slab_bwd := fun P hP ht => by
        obtain ⟨a1, a2, a3⟩ := hv.slab_bwd _ ((hτ_lt P).mpr (hBf ▸ hP)) (hf.blkTag P ▸ ht)
        exact ⟨by simpa only [hf.M, hf.blkMeta1] using a1,
          by simpa only [hf.blkMeta1, hf.blkMeta2, hf.q] using a2,
          by rw [hf.blkMeta1, hf.blkMeta2, hsl _ a1 _ a2, a3, hτ_inv]⟩
      act_fwd := fun b hb hne => by
        rw [hab b (hf.M ▸ hb) (hf.actCode ▸ hne), hBf, hf.blkTag, hf.blkMeta1, hτ_lt, hτ_inv]
        exact hv.act_fwd b (hf.M ▸ hb) (hf.actCode ▸ hne)
      act_bwd := fun P hP ht => by
        obtain ⟨a1, a2, a3⟩ := hv.act_bwd _ ((hτ_lt P).mpr (hBf ▸ hP)) (hf.blkTag P ▸ ht)
        exact ⟨by simpa only [hf.M, hf.blkMeta1] using a1,
          by simpa only [hf.blkMeta1, hf.actCode] using a2,
          by rw [hf.blkMeta1, hab _ a1 a2, a3, hτ_inv]⟩
      tail_fwd := fun b hb k hge hlt => by
        obtain ⟨ht_lt, hP_le, hm2_eq, hkind, hob_eq, hor_eq⟩ :=
          hv.tail_fwd b (hf.M ▸ hb) k (hacur b ▸ hge) (hf.r ▸ hlt)
        have htb_t : bp.commitTopSwap.tbPhysBlk
            (bp.tailRing b ((bp.head b + k) % (6 * bp.K)) / bp.K) =
            τ (bp.tbPhysBlk (bp.tailRing b ((bp.head b + k) % (6 * bp.K)) / bp.K)) := by
          have h := htb _ hP_le (hkind.imp And.left fun ⟨_, ht2, _⟩ => ht2)
          rwa [hm2_eq] at h
        dsimp only
        rw [hf.M, hf.K, hBf, hrem, hf.head, hf.tailRing, hf.tailOwnerBkt, hf.tailOwnerRing,
          htb_t, hτ_le, hf.blkTag, hf.blkMeta1, hf.blkMeta2, hτ_inv, hτ_lt, hacur]
        exact ⟨ht_lt, hP_le, hm2_eq, hkind, hob_eq, hor_eq⟩
      tail_bwd := fun P hP off hoff hdom hor' => by
        rw [hBf, hrem] at hdom
        rw [hf.blkTag, hf.blkMeta1, hacur] at hor'
        dsimp only
        rw [hf.M, hf.K, hf.r, hf.head, hf.tailRing, hf.tailOwnerBkt, hf.tailOwnerRing,
          hf.blkMeta2, hacur]
        exact hv.tail_bwd _ ((hτ_le P).mpr (hBf ▸ hP)) off (hf.K ▸ hoff) (by rwa [hτ_lt]) hor' }

private theorem CoreValid.commitTopSwap_toPhys (hv : bp.CoreValid) (ha1 : bp.topSwapAct = 1) :
    bp.commitTopSwap.nSide = bp.nSide ∧
    (∀ b', bp.commitTopSwap.bktCount b' = bp.bktCount b') ∧
    (∀ b' < bp.M, ∀ loc' < bp.bktCount b',
      bp.commitTopSwap.toPhys b' loc' =
        ({ bp with topSwapCur := bp.K } : BlockPoolState).toPhys b' loc') := by
  have hf := hv.commitTopSwap_fields_and_unres ha1
  obtain ⟨htb, _⟩ := hv.commitTopSwap_tbPhysBlk ha1
  obtain ⟨hsl, hab⟩ := hv.commitTopSwap_owner_maps ha1
  have hK_pos := hv.K_pos
  have heff' : ∀ P o, bp.commitTopSwap.effBlk P o = P := fun P o => by
    simp [effBlk, hf.topSwapAct]
  have heff_f : ∀ P o, o < bp.K → ({ bp with topSwapCur := bp.K } : BlockPoolState).effBlk P o =
      Equiv.swap bp.topSwapSrc bp.topSwapDst P := fun P o ho => by simp [effBlk, ha1, ho]
  refine ⟨hf.nSide, fun _ => by simp only [bktCount, hf.q, hf.K, hf.r], fun b' hb' loc' hloc' => ?_⟩
  unfold toPhys
  dsimp only
  rw [hf.q, hf.K, hf.actCur,
    show ({ bp with topSwapCur := bp.K } : BlockPoolState).actCur b' = bp.actCur b' from rfl,
    hf.head, hf.tailRing]
  by_cases h1 : loc' < bp.q b' * bp.K
  · rw [ite_eq_left h1, ite_eq_left h1, heff', heff_f _ _ (Nat.mod_lt loc' hK_pos),
      hsl b' hb' (loc' / bp.K) ((Nat.div_lt_iff_lt_mul hK_pos).mpr h1)]
  · rw [ite_eq_right h1, ite_eq_right h1]
    set k := loc' - bp.q b' * bp.K
    by_cases h2 : k < bp.actCur b'
    · have hkK : k < bp.K := h2.trans_le (actCur_le_K (hv.bkt_bounds b' hb').2.2.2.1)
      rw [ite_eq_left h2, ite_eq_left h2, heff', heff_f _ _ hkK,
        hab b' hb' (actCode_ne_zero_of_lt_actCur h2)]
    · rw [ite_eq_right h2, ite_eq_right h2]
      have hk_lt_r : k < bp.r b' := by
        unfold bktCount at hloc'
        omega
      obtain ⟨_, hP_le, hm2_eq, hkind, _, _⟩ :=
        hv.tail_fwd b' hb' k (Nat.le_of_not_lt h2) hk_lt_r
      have htb_t := htb _ hP_le (hkind.imp And.left fun ⟨_, ht2, _⟩ => ht2)
      rw [hm2_eq] at htb_t
      unfold physOfTail
      dsimp only
      rw [hf.K, heff', heff_f _ _ (Nat.mod_lt _ hK_pos), htb_t]

end CommitTopSwap

section TopSwapAndClean

variable {bp : BlockPoolState}

private theorem CoreValid.topSwap_mid_toPhys (hv : bp.CoreValid)
    (ha1 : bp.topSwapAct = 1) {α : Type*} (arr : ℕ → α)
    {b' loc' : ℕ} (hb' : b' < bp.M) :
    PhysSwap.apply ⟨bp.topSwapSrc * bp.K + bp.topSwapCur, bp.topSwapDst * bp.K + bp.topSwapCur⟩
      arr (({ bp with topSwapCur := bp.topSwapCur + 1 } : BlockPoolState).toPhys b' loc') =
      arr (bp.toPhys b' loc') := by
  have hK := hv.K_pos
  obtain ⟨hcur_lt, _, _, _, _⟩ := hv.topSwap_valid ha1
  set bp' : BlockPoolState := { bp with topSwapCur := bp.topSwapCur + 1 }
  have hstep : ∀ P off, off < bp.K →
      PhysSwap.apply ⟨bp.topSwapSrc * bp.K + bp.topSwapCur, bp.topSwapDst * bp.K + bp.topSwapCur⟩
        arr (bp'.effBlk P off * bp.K + off) = arr (bp.effBlk P off * bp.K + off) :=
    fun P off hoff =>
      PhysSwap.apply_effBlock_slot bp.effBlk bp'.effBlk arr hoff hcur_lt
        (by simp [effBlk])
        (by simp [effBlk, bp', ha1, Equiv.swap_apply_def])
        (fun ho => by simp only [effBlk, bp', show off < bp.topSwapCur + 1 ↔
          off < bp.topSwapCur by omega])
  unfold toPhys physOfTail
  change PhysSwap.apply _ arr (if loc' < bp.q b' * bp.K then bp'.effBlk _ _ * bp.K + _
    else if loc' - bp.q b' * bp.K < bp.actCur b' then bp'.effBlk _ _ * bp.K + _
    else bp'.effBlk _ _ * bp.K + _) =
    arr (if loc' < bp.q b' * bp.K then _
      else if loc' - bp.q b' * bp.K < bp.actCur b' then _ else _)
  split_ifs with h1 h2
  · exact hstep _ _ (Nat.mod_lt loc' hK)
  · exact hstep _ _ (h2.trans_le (actCur_le_K (hv.bkt_bounds b' hb').2.2.2.1))
  · exact hstep _ _ (Nat.mod_lt _ hK)

/-- `topSwapStepOne` preserves `CoreValid`, `nSide`, `bktCount`, swap index bounds `< nSide`, and
every live `(b', loc')` lookup across `applySwaps osw.toList`. -/
theorem CoreValid.topSwapStepOne_spec.{u} (hv : bp.CoreValid) :
    StepPreserves.{u} bp bp.topSwapStepOne.1 bp.topSwapStepOne.2 := by
  have hn := bp.nSide_eq
  unfold topSwapStepOne
  by_cases ha0 : bp.topSwapAct = 0
  · rw [ite_eq_left ha0]
    exact .refl hv
  · rw [ite_eq_right ha0]
    have ha1 : bp.topSwapAct = 1 := by
      have := hv.topSwap_act_le
      omega
    obtain ⟨hcur_lt, hS_lt, hD_lt, hD_tag0, hSD⟩ := hv.topSwap_valid ha1
    have hsw_lt : ∀ sw : PhysSwap, some ⟨bp.topSwapSrc * bp.K + bp.topSwapCur,
        bp.topSwapDst * bp.K + bp.topSwapCur⟩ = some sw →
        sw.p₁ < bp.nSide ∧ sw.p₂ < bp.nSide := fun sw h => by
      injection h with he
      rw [← he]
      exact ⟨(Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt hS_lt hcur_lt).trans_le (by omega),
        (Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt hD_lt hcur_lt).trans_le (by omega)⟩
    split_ifs with hmid
    · exact
        { coreValid := { hv with tbAlloc := { hv.tbAlloc with }
                                 topSwap_valid := fun _ => ⟨hmid, hS_lt, hD_lt, hD_tag0, hSD⟩ }
          nSide := rfl, bktCount := fun _ => rfl, swap_lt := hsw_lt
          toPhys_applySwaps := fun arr b' loc' hb' _ => by
            simp only [Option.toList_some, applySwaps_cons, applySwaps_nil]
            exact hv.topSwap_mid_toPhys ha1 arr hb' }
    · obtain ⟨hn', hbc', htp_c⟩ := hv.commitTopSwap_toPhys ha1
      have hcur_eq : ({ bp with topSwapCur := bp.K } : BlockPoolState) =
          { bp with topSwapCur := bp.topSwapCur + 1 } := by
        congr 1
        omega
      exact
        { coreValid := hv.commitTopSwap_coreValid ha1
          nSide := hn', bktCount := hbc', swap_lt := hsw_lt
          toPhys_applySwaps := fun arr b' loc' hb' hloc' => by
            simp only [Option.toList_some, applySwaps_cons, applySwaps_nil]
            rw [htp_c b' hb' loc' hloc', hcur_eq]
            exact hv.topSwap_mid_toPhys ha1 arr hb' }

/-- Shared top-clean startup step: when `2 ≤ bFull`, `topSwapAct ≠ 1`, `blkTag (bFull - 2)` is
neither `0` nor `2` (a committed slab), and `3 ≤ unresLen`, `findTopSwapIdx` selects an unreserved
block `D` with `D + 3 ≤ bFull`, `startTopSwap (bFull - 2) D` satisfies `CoreValid` and preserves
`toPhys`, and `topCleanOne` equals `(startTopSwap (bFull - 2) D).topSwapStepOne`. -/
theorem CoreValid.topClean_startSwap_spec (hv : bp.CoreValid)
    (hge2 : 2 ≤ bp.bFull) (ha1 : bp.topSwapAct ≠ 1) (ht0 : bp.blkTag (bp.bFull - 2) ≠ 0)
    (ht2 : bp.blkTag (bp.bFull - 2) ≠ 2) (h3 : 3 ≤ bp.unresLen) :
    TopCleanStartSwapSpec bp := by
  obtain ⟨_, hidx_lt, hD_add3⟩ := hv.findTopSwapIdx_spec h3
  obtain ⟨hD_lt, hD_tag0, _⟩ := hv.unres_fwd bp.findTopSwapIdx hidx_lt
  obtain ⟨hv_s, htp_s⟩ :=
    hv.startTopSwap_coreValid (S := bp.bFull - 2) ha1 (by omega) hD_lt hD_tag0 (by omega)
  exact
    { idx_lt := hidx_lt, dst_lt := hD_lt, dst_add_three_le := hD_add3, dst_blkTag := hD_tag0
      coreValid := hv_s, toPhys := htp_s
      topSwapAct := rfl, topSwapSrc := rfl, topSwapDst := rfl, topSwapCur := rfl
      topCleanOne_eq := by
        unfold topCleanOne
        rw [ite_eq_right (not_lt.mpr hge2)]
        dsimp only
        rw [ite_eq_right ha1, ite_eq_right ht0, ite_eq_right ht2, ite_eq_left h3] }

/-- `topCleanOne` preserves `CoreValid`, `nSide`, `bktCount`, swap index bounds `< nSide`, and every
live `(b', loc')` lookup across `applySwaps osw.toList`. -/
theorem CoreValid.topCleanOne_spec.{u} (hv : bp.CoreValid)
    (hprom_q : ∀ b < bp.M, bp.actCode b = bp.K → bp.q b < bp.maxSlabs) :
    StepPreserves.{u} bp bp.topCleanOne.1 bp.topCleanOne.2 := by
  unfold topCleanOne
  dsimp only
  split_ifs with hlt2 ha1 hcond ht0 ht2 h3
  · exact .refl hv
  · exact hv.topSwapStepOne_spec
  · exact .refl hv
  · exact .refl hv
  · obtain ⟨hb_m, _, _⟩ := hv.act_bwd (bp.bFull - 2) (by omega) ht2
    exact hv.actStepOne_spec hb_m (hprom_q _ hb_m)
  · have hs := hv.topClean_startSwap_spec (by omega) ha1 ht0 ht2 h3
    have hspec := hs.coreValid.topSwapStepOne_spec.{u}
    exact
      { coreValid := hspec.coreValid, nSide := hspec.nSide, bktCount := hspec.bktCount
        swap_lt := hspec.swap_lt
        toPhys_applySwaps := fun arr b' loc' hb' hloc' =>
          (hspec.toPhys_applySwaps arr b' loc' hb' hloc').trans (congrArg arr (hs.toPhys b' loc')) }
  · exact .refl hv

end TopSwapAndClean

end BlockPoolState

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
