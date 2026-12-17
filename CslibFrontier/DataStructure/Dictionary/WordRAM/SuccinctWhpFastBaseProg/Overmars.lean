/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpHashProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.SliceBuf
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.HeaderBkt
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.Internal
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.SlotArrays
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpPermHealProg.LocState
import CslibFrontier.Tactic.Realize

/-!
# Per-Bucket Overmars Shadow B+-Tree Rebuild (`overmarsStepGenProg`)

This module implements the compact `BktMetaRt` descriptor and the worst-case `O_c(1)` per-bucket
Overmars shadow B+-tree rebuild subroutine (`overmarsStepGenProg`) on `FastMemRep`, certified
over `Basis.exact` with zero local work via `realize` and `Realizes.iterate₀`:

1. `BktMetaRt`, `mkBktMetaRt`, `mkBktMetaRtProg`, `BktMetaBucketEnv`, `setOvermarsActRtProg`:
   4-word runtime descriptor for packed `bktMeta` multi-field updates.
2. Activation, 16-coordinate bounded-fuel shadow-tree scan (`overmarsScanLoopGenProg`), and
   role-swap completion combined in `overmarsStepGenProg`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.BktMetaRt`, `mkBktMetaRt`,
  `mkBktMetaRtProg`, `BktMetaBucketEnv`, `setOvermarsActRtProg`, `OvermarsBucketStepBounds`,
  `OvermarsStepPre`, `overmarsStepGenProg`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_mkBktMetaRt`,
  `mkBktMetaRtProg_spec`, `realizes_setOvermarsActRt`, `setOvermarsActRtProg_fastStep`,
  `OvermarsBucketStepBounds.of_core_and_pre`, `realizes_overmarsStepGen`,
  `overmarsStepGenProg_fastStep`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.StateTransitionSpec (clientState_bind clientResult_bind)
open Cslib.DataStructure.WordRAM
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.Dynamic
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

attribute [local simp] clientResult_pure_whp clientState_pure_whp

/-! ### Bundled fast-step specifications -/

private structure StepSpec {α : Type} (base c U V w n_max : ℕ) (θ : SeedWhp c U n_max)
    (fs' : FastState) (s : Memory.State) (p : Memory.Prog α) (C : ℕ) : Prop where
  cost : memoryCost p s = C
  valid : ValidProg w (base + largeSpaceWhp c U V w n_max) s p
  step : FastStateStep base c U V w n_max θ fs' s ((Memory.spec 0).clientState s p)

private theorem StepSpec.of {α : Type} {base c U V w n_max C : ℕ} {θ : SeedWhp c U n_max}
    {fs' : FastState} {s : Memory.State} {p : Memory.Prog α}
    (h : memoryCost p s = C ∧ ValidProg w (base + largeSpaceWhp c U V w n_max) s p ∧
      FastStateStep base c U V w n_max θ fs' s ((Memory.spec 0).clientState s p)) :
    StepSpec base c U V w n_max θ fs' s p C := ⟨h.1, h.2.1, h.2.2⟩

private theorem StepSpec.of_le {α : Type} {base c U V w n_max C : ℕ} {θ : SeedWhp c U n_max}
    {fs' : FastState} {s : Memory.State} {p : Memory.Prog α}
    (h : memoryCost p s ≤ C ∧ ValidProg w (base + largeSpaceWhp c U V w n_max) s p ∧
      FastStateStep base c U V w n_max θ fs' s ((Memory.spec 0).clientState s p)) :
    StepSpec base c U V w n_max θ fs' s p (memoryCost p s) := ⟨rfl, h.2.1, h.2.2⟩

private theorem StepSpec.toAnd {α : Type} {base c U V w n_max C C' : ℕ}
    {θ : SeedWhp c U n_max} {fs' : FastState} {s : Memory.State} {p : Memory.Prog α}
    (h : StepSpec base c U V w n_max θ fs' s p C) (hC : C = C') :
    memoryCost p s = C' ∧ ValidProg w (base + largeSpaceWhp c U V w n_max) s p ∧
      FastStateStep base c U V w n_max θ fs' s ((Memory.spec 0).clientState s p) :=
  ⟨hC ▸ h.cost, h.valid, h.step⟩

private theorem StepSpec.toAnd_le {α : Type} {base c U V w n_max C C' : ℕ}
    {θ : SeedWhp c U n_max} {fs' : FastState} {s : Memory.State} {p : Memory.Prog α}
    (h : StepSpec base c U V w n_max θ fs' s p C) (hC : C ≤ C') :
    memoryCost p s ≤ C' ∧ ValidProg w (base + largeSpaceWhp c U V w n_max) s p ∧
      FastStateStep base c U V w n_max θ fs' s ((Memory.spec 0).clientState s p) :=
  ⟨h.cost ▸ hC, h.valid, h.step⟩

private theorem StepSpec.toAnd_le_and {α : Type} {base c U V w n_max C C' : ℕ}
    {θ : SeedWhp c U n_max} {fs' : FastState} {s : Memory.State} {p : Memory.Prog α} {P : Prop}
    (h : StepSpec base c U V w n_max θ fs' s p C) (hC : C ≤ C') (hP : P) :
    memoryCost p s ≤ C' ∧ ValidProg w (base + largeSpaceWhp c U V w n_max) s p ∧
      FastStateStep base c U V w n_max θ fs' s ((Memory.spec 0).clientState s p) ∧ P :=
  ⟨h.cost ▸ hC, h.valid, h.step, hP⟩

private theorem StepSpec.pure {α : Type} {base c U V w n_max : ℕ} {θ : SeedWhp c U n_max}
    {fs : FastState} {s : Memory.State} (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem) (a : α) :
    StepSpec base c U V w n_max θ fs s (pure a) 0 :=
  ⟨rfl, validProg_pure a, FastStateStep.refl hseed hrep⟩

private theorem StepSpec.bind {α β : Type} {base c U V w n_max C₁ C₂ : ℕ}
    {θ : SeedWhp c U n_max} {fs₁ fs₂ : FastState} {s : Memory.State}
    {m : Memory.Prog α} {k : α → Memory.Prog β}
    (hm : StepSpec base c U V w n_max θ fs₁ s m C₁)
    (hk : StepSpec base c U V w n_max θ fs₂ ((Memory.spec 0).clientState s m)
      (k ((Memory.spec 0).clientResult s m)) C₂) :
    StepSpec base c U V w n_max θ fs₂ s (m >>= k) (C₁ + C₂) :=
  ⟨by rw [memoryCost_bind', hm.cost, hk.cost], validProg_bind hm.valid hk.valid,
    by rw [clientState_bind]; exact hm.step.trans hk.step⟩

private theorem ExactReadSpec.thenStep {α β : Type} {base c U V w n_max C₁ C₂ : ℕ}
    {θ : SeedWhp c U n_max} {fs' : FastState} {s : Memory.State}
    {m : Memory.Prog α} {k : α → Memory.Prog β} {a : α}
    (hm : ExactReadSpec w (base + largeSpaceWhp c U V w n_max) s m a C₁)
    (hk : StepSpec base c U V w n_max θ fs' s (k a) C₂) :
    StepSpec base c U V w n_max θ fs' s (m >>= k) (C₁ + C₂) :=
  ⟨(hm.bind_eq k).2.2.1.trans (congrArg _ hk.cost), (hm.bind_eq k).2.2.2 hk.valid,
    (hm.bind_eq k).1.symm ▸ hk.step⟩

private theorem StepSpec.if_pos {α : Type} {base c U V w n_max C : ℕ} {θ : SeedWhp c U n_max}
    {fs' : FastState} {s : Memory.State} {q : Prop} [Decidable q] {p₁ p₂ : Memory.Prog α}
    (hq : q) (h : StepSpec base c U V w n_max θ fs' s p₁ C) :
    StepSpec base c U V w n_max θ fs' s (if q then p₁ else p₂) C := by rwa [ite_eq_left hq]

private theorem StepSpec.if_neg {α : Type} {base c U V w n_max C : ℕ} {θ : SeedWhp c U n_max}
    {fs' : FastState} {s : Memory.State} {q : Prop} [Decidable q] {p₁ p₂ : Memory.Prog α}
    (hq : ¬q) (h : StepSpec base c U V w n_max θ fs' s p₂ C) :
    StepSpec base c U V w n_max θ fs' s (if q then p₁ else p₂) C := by rwa [ite_eq_right hq]

/-! ## Section 1: `BktMetaRt` Descriptor and Compact Bucket-Metadata Substeps -/

/-- Compact 4-word runtime descriptor `((base, offBktMeta), (globalPtrBits, w))` for `bktMeta`
packed-array accesses, keeping `realize` elaboration independent of `WhpCoreParams` width. -/
abbrev BktMetaRt : Type := (ℕ × ℕ) × (ℕ × ℕ)

/-- Construct the 4-word `BktMetaRt` descriptor for `(c, U, V, w, n_max, base)`. -/
@[expose] def mkBktMetaRt (c U V w n_max base : ℕ) : BktMetaRt :=
  ((base, offBktMeta c U V w n_max), (globalPtrBits n_max, w))

/-- Project `BktMetaRt` from `(cp, base)` in zero memory steps. -/
@[irreducible] def mkBktMetaRtProg : WhpCoreParams × ℕ → Memory.Prog BktMetaRt
  | (cp, base) => do
    let off ← pure (wpOffBktMeta cp)
    let g ← pure (wpGlobalPtrBits cp)
    let ww ← pure (wpW cp)
    pure ((base, off), (g, ww))

theorem realizes_mkBktMetaRt :
    Realizes .exact mkBktMetaRtProg
      (WordEncoding.encode (α := WhpCoreParams × ℕ))
      (WordEncoding.encode (α := BktMetaRt))
      (fun _ _ _ => True)
      (fun _ _ => 0) := by
  unfold mkBktMetaRtProg
  realize

theorem mkBktMetaRtProg_spec {c U V w n_max base : ℕ}
    (hth : whpThreshold c ≤ n_max) (s : Memory.State) :
    let prog := mkBktMetaRtProg (mkWhpCoreParams c U V w n_max, base)
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog = mkBktMetaRt c U V w n_max base ∧
    memoryCost prog s = 0 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  unfold mkBktMetaRtProg
  simp only [wp_large_offBktMeta hth, wp_large_globalPtrBits hth, wp_large_w hth, pure_bind]
  exact ⟨rfl, rfl, rfl, validProg_pure _⟩

/-- Existential admissibility predicate for `(bm, b)` on `bktMeta`. -/
@[expose] def BktMetaBucketEnv (w : ℕ) (bm : BktMetaRt) (b : ℕ) : Prop :=
  ∃ c U V w₀ n_max base,
    WhpLargeEnv c U V w₀ n_max w base ∧
    bm = mkBktMetaRt c U V w₀ n_max base ∧
    b < numBucketsWhp n_max

private theorem readPacked_mkBktMetaRt_eq {c U V w n_max base b : ℕ}
    (hth : whpThreshold c ≤ n_max) (f : ℕ) :
    readPackedGenProg (mkBktMetaRt c U V w n_max base, 16 * b + f) =
      readBktFieldGenProg (((mkWhpCoreParams c U V w n_max, base), b), f) := by
  unfold readBktFieldGenProg
  simp only [pure_bind, wp_large_offBktMeta hth, wp_large_globalPtrBits hth, wp_large_w hth,
    mkBktMetaRt]

private theorem writePacked_mkBktMetaRt_eq {c U V w n_max base b : ℕ}
    (hth : whpThreshold c ≤ n_max) (f v : ℕ) :
    writePackedGenProg ((mkBktMetaRt c U V w n_max base, 16 * b + f), v) =
      writeBktFieldGenProg ((((mkWhpCoreParams c U V w n_max, base), b), f), v) := by
  unfold writeBktFieldGenProg
  simp only [pure_bind, wp_large_offBktMeta hth, wp_large_globalPtrBits hth, wp_large_w hth,
    mkBktMetaRt]

/-- Compact 7-word runtime descriptor `(bm, ((offLocState, totalLocalCoords), overmarsThresh))`
for Overmars activation, scan preparation, and role-swap completion. -/
private abbrev OvermarsRt : Type := BktMetaRt × ((ℕ × ℕ) × ℕ)

private def mkOvermarsRt (c U V w n_max base : ℕ) : OvermarsRt :=
  (mkBktMetaRt c U V w n_max base,
    ((offLocState c U V w n_max, totalLocalCoordsWhp n_max), 5 * (slabScale n_max) ^ 12))

/-- Project `OvermarsRt` from `(cp, base)` in zero memory steps. -/
@[irreducible] private def mkOvermarsRtProg : WhpCoreParams × ℕ → Memory.Prog OvermarsRt
  | (cp, base) => do
    let off ← pure (wpOffBktMeta cp)
    let g ← pure (wpGlobalPtrBits cp)
    let ww ← pure (wpW cp)
    let offLoc ← pure (wpOffLocState cp)
    let totLoc ← pure (wpTotalLoc cp)
    let thresh ← pure (wpOvermarsThresh cp)
    pure (((base, off), (g, ww)), ((offLoc, totLoc), thresh))

private theorem realizes_mkOvermarsRt :
    Realizes .exact mkOvermarsRtProg
      (WordEncoding.encode (α := WhpCoreParams × ℕ)) (WordEncoding.encode (α := OvermarsRt))
      (fun _ _ _ => True) (fun _ _ => 0) := by
  unfold mkOvermarsRtProg; realize

private theorem mkOvermarsRtProg_spec {c U V w n_max base : ℕ}
    (hth : whpThreshold c ≤ n_max) (s : Memory.State) :
    let prog := mkOvermarsRtProg (mkWhpCoreParams c U V w n_max, base)
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog = mkOvermarsRt c U V w n_max base ∧
    memoryCost prog s = 0 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  unfold mkOvermarsRtProg
  simp only [wp_large_offBktMeta hth, wp_large_globalPtrBits hth, wp_large_w hth,
    wp_large_offLocState hth, wp_large_totalLoc hth, wp_large_overmarsThresh hth, pure_bind]
  exact ⟨rfl, rfl, rfl, validProg_pure _⟩

/-- Set `(overmarsActive b, overmarsCursor b, overmarsInsCount b) := (actVal, 0, 0)` on `BktMetaRt`
(`d = ((bm, b), actVal)`). -/
@[irreducible] def setOvermarsActRtProg : (BktMetaRt × ℕ) × ℕ → Memory.Prog Unit
  | ((bm, b), actVal) => do
    let z0 ← pure 0
    let i5 ← pure (16 * b + 5)
    let i6 ← pure (16 * b + 6)
    let i7 ← pure (16 * b + 7)
    writePackedGenProg ((bm, i5), actVal)
    writePackedGenProg ((bm, i6), z0)
    writePackedGenProg ((bm, i7), z0)

theorem realizes_setOvermarsActRt :
    Realizes .exact setOvermarsActRtProg
      (WordEncoding.encode (α := (BktMetaRt × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w ((bm, b), _) _ => BktMetaBucketEnv w bm b)
      (fun _ _ => 0) := by
  unfold setOvermarsActRtProg
  realize [realizes_writePackedGen]
  all_goals (
    rcases d with ⟨⟨bm, b⟩, actVal⟩
    obtain ⟨c, U, V, w₀, n_max, base, henv, rfl, hb⟩ := h
    obtain rfl := henv.2.2.1
    have h16M := sixteen_mul_numBuckets_le_n_max henv.2.2.2.1
    dsimp only [mkBktMetaRt] at *
    first
    | exact henv.fits_of_le_n_max (by omega)
    | exact henv.bktMeta_safe (by omega)
  )

theorem setOvermarsActRtProg_fastStep {c U V w n_max base b actVal : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hb : b < numBucketsWhp n_max) (hact_le : actVal ≤ n_max)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem) :
    let prog := setOvermarsActRtProg ((mkBktMetaRt c U V w n_max base, b), actVal)
    let s' := (Memory.spec 0).clientState s prog
    memoryCost prog s = 12 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    FastStateStep base c U V w n_max θ
      { fs with
        overmarsActive := Function.update fs.overmarsActive b actVal
        overmarsCursor := Function.update fs.overmarsCursor b 0
        overmarsInsCount := Function.update fs.overmarsInsCount b 0 } s s' := by
  have h1 := StepSpec.of
    (writeBktFieldGenProg_fastStep henv hb (by decide : 5 < 10) hact_le hseed hrep (s := s))
  have h2 := StepSpec.of (writeBktFieldGenProg_fastStep henv hb (by decide : 6 < 10)
    (Nat.zero_le n_max) h1.step.2.1 h1.step.2.2.1)
  have h3 := StepSpec.of (writeBktFieldGenProg_fastStep henv hb (by decide : 7 < 10)
    (Nat.zero_le n_max) h2.step.2.1 h2.step.2.2.1)
  dsimp only
  unfold setOvermarsActRtProg
  simp only [pure_bind, writePacked_mkBktMetaRt_eq henv.2.2.2.1]
  exact StepSpec.toAnd (h1.bind (h2.bind h3)) rfl

/-- Swap `liveRole b` and `overmarsRole b` and set `liveInsCount b := overmarsInsCount b` on
`BktMetaRt` (`d = (bm, b)`). -/
@[irreducible] private def overmarsSwapRolesRtProg : BktMetaRt × ℕ → Memory.Prog Unit
  | (bm, b) => do
    let i2 ← pure (16 * b + 2)
    let i3 ← pure (16 * b + 3)
    let i4 ← pure (16 * b + 4)
    let i7 ← pure (16 * b + 7)
    let oldLive ← readPackedGenProg (bm, i2)
    let oldOm ← readPackedGenProg (bm, i4)
    let omIns ← readPackedGenProg (bm, i7)
    writePackedGenProg ((bm, i2), oldOm)
    writePackedGenProg ((bm, i4), oldLive)
    writePackedGenProg ((bm, i3), omIns)

private theorem realizes_overmarsSwapRolesRt :
    Realizes .exact overmarsSwapRolesRtProg
      (WordEncoding.encode (α := BktMetaRt × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (bm, b) _ => BktMetaBucketEnv w bm b) (fun _ _ => 0) := by
  unfold overmarsSwapRolesRtProg
  realize [realizes_readPackedGen, realizes_writePackedGen]
  all_goals (
    rcases d with ⟨bm, b⟩
    obtain ⟨c, U, V, w₀, n_max, base, henv, rfl, hb⟩ := h
    obtain rfl := henv.2.2.1
    have h16M := sixteen_mul_numBuckets_le_n_max henv.2.2.2.1
    dsimp only [mkBktMetaRt] at *
    first
    | exact henv.fits_of_le_n_max (by omega)
    | exact henv.bktMeta_safe (by omega)
  )

private theorem overmarsSwapRolesRtProg_fastStep {c U V w n_max base b : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hb : b < numBucketsWhp n_max)
    (hlr : fs.liveRole b ≤ n_max) (hor : fs.overmarsRole b ≤ n_max)
    (hins : fs.overmarsInsCount b ≤ n_max)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem) :
    let prog := overmarsSwapRolesRtProg (mkBktMetaRt c U V w n_max base, b)
    let s' := (Memory.spec 0).clientState s prog
    memoryCost prog s = 18 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    FastStateStep base c U V w n_max θ
      { fs with
        liveRole := Function.update fs.liveRole b (fs.overmarsRole b)
        overmarsRole := Function.update fs.overmarsRole b (fs.liveRole b)
        liveInsCount := Function.update fs.liveInsCount b (fs.overmarsInsCount b) } s s' := by
  have hw1 := StepSpec.of
    (writeBktFieldGenProg_fastStep henv hb (by decide : 2 < 10) hor hseed hrep (s := s))
  have hw2 := StepSpec.of (writeBktFieldGenProg_fastStep henv hb (by decide : 4 < 10) hlr
    hw1.step.2.1 hw1.step.2.2.1)
  have hw3 := StepSpec.of (writeBktFieldGenProg_fastStep henv hb (by decide : 3 < 10) hins
    hw2.step.2.1 hw2.step.2.2.1)
  dsimp only
  unfold overmarsSwapRolesRtProg
  simp only [pure_bind, readPacked_mkBktMetaRt_eq henv.2.2.2.1,
    writePacked_mkBktMetaRt_eq henv.2.2.2.1]
  exact StepSpec.toAnd
    (ExactReadSpec.thenStep (.of (readBktFieldGenProg_spec henv hb (by decide : 2 < 10) hrep)) <|
      ExactReadSpec.thenStep (.of (readBktFieldGenProg_spec henv hb (by decide : 4 < 10) hrep)) <|
      ExactReadSpec.thenStep (.of (readBktFieldGenProg_spec henv hb (by decide : 7 < 10) hrep)) <|
      hw1.bind (hw2.bind hw3)) rfl

/-- Compact `BktMetaRt` activation check and metadata update (`d = ((bm, b), thresh)`):
returns `(newAct, (needReset, omIdx))`. -/
@[irreducible] private def overmarsActivateRtProg :
    (BktMetaRt × ℕ) × ℕ → Memory.Prog (ℕ × (ℕ × ℕ))
  | ((bm, b), thresh) => do
    let z0 ← pure 0
    let z1 ← pure 1
    let i5 ← pure (16 * b + 5)
    let i3 ← pure (16 * b + 3)
    let act ← readPackedGenProg (bm, i5)
    let lic ← readPackedGenProg (bm, i3)
    if act = z0 ∧ thresh ≤ lic then do
      let i4 ← pure (16 * b + 4)
      let omRole ← readPackedGenProg (bm, i4)
      let omIdx ← pure (3 * b + omRole)
      setOvermarsActRtProg ((bm, b), z1)
      pure (z1, (z1, omIdx))
    else
      pure (act, (z0, z0))

private theorem realizes_overmarsActivateRt :
    Realizes .exact overmarsActivateRtProg
      (WordEncoding.encode (α := (BktMetaRt × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w ((bm, b), _) s =>
        ∃ (c U V w₀ n_max base : ℕ) (fs : FastState),
          WhpLargeEnv c U V w₀ n_max w base ∧
          bm = mkBktMetaRt c U V w₀ n_max base ∧
          FastMemRep base c U V w₀ n_max fs s.mem ∧
          b < numBucketsWhp n_max ∧
          fs.overmarsRole b < 3)
      (fun _ _ => 0) := by
  unfold overmarsActivateRtProg
  realize [realizes_readPackedGen, realizes_setOvermarsActRt]
  all_goals (
    rcases d with ⟨⟨bm, b⟩, thresh⟩
    dsimp only at h
    obtain ⟨c, U, V, w₀, n_max, base, fs, henv, rfl, hrep, hb, hor⟩ := h
    obtain rfl := henv.2.2.1
    have hth := henv.2.2.2.1
    have h16M := sixteen_mul_numBuckets_le_n_max hth
    have h3M := (large_index_bounds hth).2.2.2.2.1
    have hor_r := (hrep.bucket b hb).overmarsRole
    clear hrep hwords hmem
    try dsimp only [mkBktMetaRt]
    try repeat rw [clientState_readPackedGen]
    try rw [clientResult_readPackedGen, hor_r]
    first
    | exact henv.fits_const (by decide)
    | exact henv.fits_of_le_n_max (by omega)
    | exact henv.bktMeta_safe (by omega)
    | exact ⟨c, U, V, w, n_max, base, henv, rfl, hb⟩
  )

private theorem overmarsActivateRtProg_fastStep {c U V w n_max base b : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hb : b < numBucketsWhp n_max)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem) :
    let prog := overmarsActivateRtProg
      ((mkBktMetaRt c U V w n_max base, b), 5 * (slabScale n_max) ^ 12)
    let s' := (Memory.spec 0).clientState s prog
    let trig := fs.overmarsActive b = 0 ∧ 5 * (slabScale n_max) ^ 12 ≤ fs.liveInsCount b
    let fs0 : FastState :=
      if trig then
        { fs with
          overmarsActive := Function.update fs.overmarsActive b 1
          overmarsCursor := Function.update fs.overmarsCursor b 0
          overmarsInsCount := Function.update fs.overmarsInsCount b 0 }
      else fs
    (Memory.spec 0).clientResult s prog =
      (if trig then (1, (1, fs.overmarsSliceIdx b)) else (fs.overmarsActive b, (0, 0))) ∧
    memoryCost prog s ≤ 18 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    FastStateStep base c U V w n_max θ fs0 s s' := by
  have hth := henv.2.2.2.1
  have hn1 : 1 ≤ n_max := by have := four_le_of_whpThreshold_le hth; omega
  have h5 := ExactReadSpec.of (readBktFieldGenProg_spec henv hb (by decide : 5 < 10) hrep (s := s))
  have h3 := ExactReadSpec.of (readBktFieldGenProg_spec henv hb (by decide : 3 < 10) hrep (s := s))
  have h4 := ExactReadSpec.of (readBktFieldGenProg_spec henv hb (by decide : 4 < 10) hrep (s := s))
  simp only [getBktField] at h5 h3 h4
  dsimp only
  unfold overmarsActivateRtProg
  simp only [pure_bind, readPacked_mkBktMetaRt_eq hth]
  by_cases htrig : fs.overmarsActive b = 0 ∧ 5 * (slabScale n_max) ^ 12 ≤ fs.liveInsCount b
  · rw [ite_eq_left htrig, ite_eq_left htrig]
    have hsa := StepSpec.of (setOvermarsActRtProg_fastStep henv hb hn1 hseed hrep (s := s))
    refine ⟨?_, StepSpec.toAnd_le (h5.thenStep <| h3.thenStep <| .if_pos htrig <| h4.thenStep <|
      hsa.bind (.pure hsa.step.2.1 hsa.step.2.2.1 (1, (1, fs.overmarsSliceIdx b)))) (by omega)⟩
    rw [(h5.bind_eq _).2.1, (h3.bind_eq _).2.1, ite_eq_left htrig, (h4.bind_eq _).2.1,
      clientResult_bind]; rfl
  · rw [ite_eq_right htrig, ite_eq_right htrig]
    refine ⟨?_, StepSpec.toAnd_le (h5.thenStep <| h3.thenStep <| .if_neg htrig <|
      .pure hseed hrep (fs.overmarsActive b, (0, 0))) (by omega)⟩
    rw [(h5.bind_eq _).2.1, (h3.bind_eq _).2.1, ite_eq_right htrig]; rfl

/-! ## Section 2: Compact Scan Preparation, Coordinate Scan Step, and Scan Loop -/

/-- Evaluate `inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs.locState b loc)` using compact
descriptors (`d = ((bm, (offLoc, totLoc)), (b, loc))`), returning `1` or `0` without mutation. -/
@[irreducible] private def checkCoordInLiveRtProg :
    (BktMetaRt × (ℕ × ℕ)) × (ℕ × ℕ) → Memory.Prog ℕ
  | ((bm, (offLoc, totLoc)), (b, loc)) => do
    let base ← pure bm.1.1
    let stg ← readHdrProg (base, hdrRebStage)
    let oldEp ← readOldEpProg base
    let i8 ← pure (16 * b + 8)
    let doneB ← readPackedGenProg (bm, i8)
    let st ← readLocStateGenProg (((base, offLoc), (totLoc, bm.2.2)), (b, loc))
    inLiveTreeProg ((stg, oldEp), (doneB, st))

private theorem realizes_checkCoordInLiveRt :
    Realizes .exact checkCoordInLiveRtProg
      (WordEncoding.encode (α := (BktMetaRt × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w ((bm, (offLoc, totLoc)), (b, loc)) s =>
        ∃ (c U V w₀ n_max base : ℕ) (fs : FastState),
          WhpLargeEnv c U V w₀ n_max w base ∧
          bm = mkBktMetaRt c U V w₀ n_max base ∧
          offLoc = offLocState c U V w₀ n_max ∧
          totLoc = totalLocalCoordsWhp n_max ∧
          FastMemRep base c U V w₀ n_max fs s.mem ∧
          (fs.curEp = 0 ∨ fs.curEp = 1) ∧
          b < numBucketsWhp n_max ∧
          loc < totalLocalCoordsWhp n_max)
      (fun _ _ => 0) := by
  unfold checkCoordInLiveRtProg
  realize [realizes_readHdr, realizes_readOldEp, realizes_readPackedGen,
    realizes_readLocStateGen, realizes_inLiveTree]
  all_goals (
    rcases d with ⟨⟨bm, offLoc, totLoc⟩, b, loc⟩
    dsimp only at h
    obtain ⟨c, U, V, w₀, n_max, base, fs, henv, rfl, rfl, rfl, hrep, hce_or, hb, hloc⟩ := h
    obtain rfl := henv.2.2.1
    have hth := henv.2.2.2.1
    have h16M := sixteen_mul_numBuckets_le_n_max hth
    have hlog_w := henv.log_lt_w
    have hlog_ge := log_ge_mul_ell hth
    have hell := one_le_logLogFactor n_max
    have h2tl := (large_index_bounds hth).2.2.1
    have hseg := (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.1
    have hw2 : 2 ≤ w := by linarith [le_bMinWhp c, bMinWhp_le_log hth, hlog_w]
    have h32_sp := headerWords_le_largeSpaceWhp c U V w n_max
    obtain ⟨hst_st, _, _, _⟩ := readHdrProg_large_spec c U V w n_max
      (base := base) (hdrOff := hdrRebStage) (s := s) (by decide)
    obtain ⟨hro_st, hro_res, _, _⟩ := readOldEpProg_spec (w := w)
      (F := base + largeSpaceWhp c U V w n_max)
      (by dsimp [hdrCurEp]; omega) hce_or hrep.header.curEp (s := s)
    obtain ⟨hlc_st, _, _, _⟩ := readLocStateGenProg_spec henv hb hloc (s := s)
    have hold_le1 : fs.oldEp ≤ 1 := by rcases hce_or with h0 | h1 <;> simp [FastState.oldEp, *]
    clear hrep hwords hmem
    try dsimp only [mkBktMetaRt, ReadLocStatePre]
    try repeat rw [hst_st]
    try repeat rw [hro_res]
    first
    | exact henv.fits_const (by decide)
    | exact henv.fits_hdr_addr (by decide)
    | exact hw2
    | exact henv.fits_of_le_n_max (by omega)
    | exact henv.bktMeta_safe (by omega)
    | exact ⟨numBucketsWhp n_max, rfl, by omega, henv.fits_of_le_n_max (by omega),
        hb, hloc, henv.fits_largeSpace.of_le (by omega)⟩
    | exact hold_le1
  )

private theorem checkCoordInLiveRtProg_spec {c U V w n_max base b loc : ℕ}
    {fs : FastState} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hrep : FastMemRep base c U V w n_max fs s.mem)
    (hce_or : fs.curEp = 0 ∨ fs.curEp = 1)
    (hb : b < numBucketsWhp n_max) (hloc : loc < totalLocalCoordsWhp n_max) :
    let prog := checkCoordInLiveRtProg
      ((mkBktMetaRt c U V w n_max base, (offLocState c U V w n_max, totalLocalCoordsWhp n_max)),
        (b, loc))
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog =
      (if inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs.locState b loc) then 1 else 0) ∧
    memoryCost prog s = 6 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  have hst := readHdrProg_large_spec c U V w n_max
    (base := base) (hdrOff := hdrRebStage) (s := s) (by decide)
  rw [hrep.header.rebStage] at hst
  have hlc := readLocStateGenProg_spec henv hb hloc (s := s)
  have hlc' : ExactReadSpec w (base + largeSpaceWhp c U V w n_max) s
      (readLocStateGenProg
        (((base, offLocState c U V w n_max), (totalLocalCoordsWhp n_max, w)), (b, loc)))
      (fs.locState b loc) 2 :=
    ⟨hlc.1, hlc.2.1.trans (hrep.arrays.locState b hb loc hloc), hlc.2.2.1, hlc.2.2.2⟩
  dsimp only
  unfold checkCoordInLiveRtProg
  simp only [pure_bind, readPacked_mkBktMetaRt_eq henv.2.2.2.1]
  dsimp only [mkBktMetaRt]
  exact ExactReadSpec.toAnd ((ExactReadSpec.of hst).bind <|
    .bind (.of (readOldEpProg_spec (Nat.add_lt_add_left
      ((by decide : hdrCurEp < 32).trans_le (headerWords_le_largeSpaceWhp c U V w n_max)) base)
      hce_or hrep.header.curEp)) <|
    .bind (.of (readBktFieldGenProg_spec henv hb (by decide : 8 < 10) hrep)) <|
    .bind hlc' <| .of inLiveTreeProg_spec) rfl rfl

/-- Compact 7-word preparation for one Overmars scan step (`d = ((bm, locInfo), b)`):
reads `(cur, cnt)` and checks whether `cur` is live; if so, returns
`(1, ((cur, salt), (omIdx, omIns)))` without mutating memory; otherwise increments `cur` and
returns `(0, ((0, 0), (0, 0)))`. -/
@[irreducible] private def overmarsScanPrepareRtProg :
    (BktMetaRt × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × ((ℕ × ℕ) × (ℕ × ℕ)))
  | ((bm, locInfo), b) => do
    let z0 ← pure 0
    let z1 ← pure 1
    let i6 ← pure (16 * b + 6)
    let i0 ← pure (16 * b + 0)
    let cur ← readPackedGenProg (bm, i6)
    let cnt ← readPackedGenProg (bm, i0)
    let isLive ←
      if cur < cnt then checkCoordInLiveRtProg ((bm, locInfo), (b, cur))
      else pure z0
    if isLive = z1 then do
      let i1 ← pure (16 * b + 1)
      let i4 ← pure (16 * b + 4)
      let i7 ← pure (16 * b + 7)
      let salt ← readPackedGenProg (bm, i1)
      let omRole ← readPackedGenProg (bm, i4)
      let omIns ← readPackedGenProg (bm, i7)
      let omIdx ← pure (3 * b + omRole)
      pure (z1, ((cur, salt), (omIdx, omIns)))
    else do
      let cur1 ← pure (cur + z1)
      writePackedGenProg ((bm, i6), cur1)
      pure (z0, ((z0, z0), (z0, z0)))

private theorem memoryCost_overmarsScanPrepareRtProg_pos
    (d : (BktMetaRt × (ℕ × ℕ)) × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (overmarsScanPrepareRtProg d) s := by
  rcases d with ⟨⟨bm, locInfo⟩, b⟩
  unfold overmarsScanPrepareRtProg
  simp only [pure_bind, ← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, memoryCost_readPackedGen]
  omega

private def OvermarsScanPreparePre (w : ℕ) (d : (BktMetaRt × (ℕ × ℕ)) × ℕ)
    (s : Memory.State) : Prop :=
  let ((bm, (offLoc, totLoc)), b) := d
  ∃ (c U V w₀ n_max base : ℕ) (fs : FastState),
    WhpLargeEnv c U V w₀ n_max w base ∧
    bm = mkBktMetaRt c U V w₀ n_max base ∧
    offLoc = offLocState c U V w₀ n_max ∧
    totLoc = totalLocalCoordsWhp n_max ∧
    FastMemRep base c U V w₀ n_max fs s.mem ∧
    b < numBucketsWhp n_max ∧
    (fs.curEp = 0 ∨ fs.curEp = 1) ∧
    fs.overmarsRole b < 3 ∧
    fs.bktCount b ≤ totalLocalCoordsWhp n_max ∧
    fs.overmarsCursor b < n_max

private theorem realizes_overmarsScanPrepareRt :
    Realizes .exact overmarsScanPrepareRtProg
      (WordEncoding.encode (α := (BktMetaRt × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ × ((ℕ × ℕ) × (ℕ × ℕ))))
      OvermarsScanPreparePre
      (fun _ _ => 0) := by
  unfold overmarsScanPrepareRtProg
  realize [realizes_readPackedGen, realizes_checkCoordInLiveRt, realizes_writePackedGen]
  all_goals (
    rcases d with ⟨⟨bm, offLoc, totLoc⟩, b⟩
    dsimp only [OvermarsScanPreparePre] at h
    obtain ⟨c, U, V, w₀, n_max, base, fs, henv, rfl, rfl, rfl, hrep, hb, hce_or, hor,
      hcnt_le, hcur_n⟩ := h
    obtain rfl := henv.2.2.1
    have hth := henv.2.2.2.1
    have h16M := sixteen_mul_numBuckets_le_n_max hth
    have h3M := (large_index_bounds hth).2.2.2.2.1
    have hbm := hrep.bucket b hb
    have hcnt_r := hbm.bktCount
    dsimp only [Nat.add_zero] at hcnt_r
    have hor_r := hbm.overmarsRole
    have hcur_r := hbm.overmarsCursor
    clear hbm hwords hmem
    try dsimp only [mkBktMetaRt]
    try repeat rw [clientState_readPackedGen]
    try repeat rw [clientResult_readPackedGen]
    try rw [hor_r]
    try rw [hcur_r]
    first
    | exact henv.fits_const (by decide)
    | exact henv.fits_of_le_n_max (by omega)
    | exact henv.bktMeta_safe (by omega)
    | (have hcur_tot : fs.overmarsCursor b < totalLocalCoordsWhp n_max := by
         dsimp only [mkBktMetaRt] at hc
         rw [clientState_readPackedGen, clientResult_readPackedGen, clientResult_readPackedGen,
           hcur_r, hcnt_r] at hc
         exact hc.trans_le hcnt_le
       exact ⟨c, U, V, w, n_max, base, fs, henv, rfl, rfl, rfl, hrep, hce_or, hb, hcur_tot⟩)
    | (have hcur_tot : fs.overmarsCursor b < totalLocalCoordsWhp n_max := by
         rename_i hcur_raw
         dsimp only [mkBktMetaRt] at hcur_raw
         rw [clientState_readPackedGen, clientResult_readPackedGen, clientResult_readPackedGen,
           hcur_r, hcnt_r] at hcur_raw
         exact hcur_raw.trans_le hcnt_le
       have hcl_st := (checkCoordInLiveRtProg_spec henv hrep hce_or hb hcur_tot (s := s)).1
       dsimp only [mkBktMetaRt] at hcl_st
       rw [hcl_st, hor_r]
       exact henv.fits_of_le_n_max (by omega))
  )

private theorem overmarsScanPrepareRtProg_spec {c U V w n_max base b : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hb : b < numBucketsWhp n_max) (hce_or : fs.curEp = 0 ∨ fs.curEp = 1)
    (hcnt_le : fs.bktCount b ≤ totalLocalCoordsWhp n_max) (hcur_n : fs.overmarsCursor b < n_max)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem) :
    let prog := overmarsScanPrepareRtProg
      ((mkBktMetaRt c U V w n_max base, (offLocState c U V w n_max, totalLocalCoordsWhp n_max)), b)
    let cur := fs.overmarsCursor b
    let live := cur < fs.bktCount b ∧
      inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs.locState b cur) = true
    let s' := (Memory.spec 0).clientState s prog
    (Memory.spec 0).clientResult s prog =
      (if live then
        (1, ((cur, fs.bktSalt b), (fs.overmarsSliceIdx b, fs.overmarsInsCount b)))
       else (0, ((0, 0), (0, 0)))) ∧
    (live → s' = s) ∧ memoryCost prog s ≤ 16 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    FastStateStep base c U V w n_max θ
      (if live then fs else
        { fs with overmarsCursor := Function.update fs.overmarsCursor b (cur + 1) })
      s s' := by
  have hth := henv.2.2.2.1
  let rd i (hi : i < 10) := ExactReadSpec.of (readBktFieldGenProg_spec henv hb hi hrep (s := s))
  have h6 := rd 6 (by decide)
  have h0 := rd 0 (by decide)
  simp only [getBktField] at h6 h0
  set cur := fs.overmarsCursor b
  have hw6 := StepSpec.of (writeBktFieldGenProg_fastStep henv hb (by decide : 6 < 10)
    (by omega : cur + 1 ≤ n_max) hseed hrep (s := s))
  dsimp only
  unfold overmarsScanPrepareRtProg
  simp only [pure_bind, readPacked_mkBktMetaRt_eq hth, writePacked_mkBktMetaRt_eq hth]
  by_cases hcur_lt : cur < fs.bktCount b
  · have hcl := ExactReadSpec.of
      (checkCoordInLiveRtProg_spec henv hrep hce_or hb (hcur_lt.trans_le hcnt_le) (s := s))
    by_cases hinL : inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs.locState b cur) = true
    · have hlive : cur < fs.bktCount b ∧
          inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs.locState b cur) = true :=
        ⟨hcur_lt, hinL⟩
      rw [ite_eq_left hlive, ite_eq_left hlive]
      have h1 := rd 1 (by decide)
      have h4 := rd 4 (by decide)
      have h7 := rd 7 (by decide)
      simp only [getBktField] at h1 h4 h7
      refine ⟨?_, ?_, StepSpec.toAnd_le (h6.thenStep <| h0.thenStep <| .if_pos hcur_lt <|
        hcl.thenStep <| .if_pos (ite_eq_left hinL) <| h1.thenStep <| h4.thenStep <|
        h7.thenStep <| .pure hseed hrep _) (by omega)⟩
      · rw [(h6.bind_eq _).2.1, (h0.bind_eq _).2.1, ite_eq_left hcur_lt, (hcl.bind_eq _).2.1,
          ite_eq_left (ite_eq_left hinL), (h1.bind_eq _).2.1, (h4.bind_eq _).2.1,
          (h7.bind_eq _).2.1]; rfl
      · intro _
        rw [(h6.bind_eq _).1, (h0.bind_eq _).1, ite_eq_left hcur_lt, (hcl.bind_eq _).1,
          ite_eq_left (ite_eq_left hinL), (h1.bind_eq _).1, (h4.bind_eq _).1,
          (h7.bind_eq _).1]; rfl
    · have hnlive : ¬(cur < fs.bktCount b ∧
          inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs.locState b cur) = true) :=
        fun h => hinL h.2
      have hne1 : (if inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs.locState b cur) = true
          then 1 else 0) ≠ 1 := by rw [ite_eq_right hinL]; decide
      rw [ite_eq_right hnlive, ite_eq_right hnlive]
      refine ⟨?_, fun h => absurd h hnlive, StepSpec.toAnd_le (h6.thenStep <| h0.thenStep <|
        .if_pos hcur_lt <| hcl.thenStep <| .if_neg hne1 <|
        hw6.bind (.pure hw6.step.2.1 hw6.step.2.2.1 (0, ((0, 0), (0, 0))))) (by omega)⟩
      rw [(h6.bind_eq _).2.1, (h0.bind_eq _).2.1, ite_eq_left hcur_lt, (hcl.bind_eq _).2.1,
        ite_eq_right hne1, clientResult_bind]; rfl
  · have hnlive : ¬(cur < fs.bktCount b ∧
        inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs.locState b cur) = true) :=
      fun h => hcur_lt h.1
    rw [ite_eq_right hnlive, ite_eq_right hnlive]
    refine ⟨?_, fun h => absurd h hnlive, StepSpec.toAnd_le (h6.thenStep <| h0.thenStep <|
      .if_neg hcur_lt <| .if_neg (by decide : ¬(0 = 1)) <|
      hw6.bind (.pure hw6.step.2.1 hw6.step.2.2.1 (0, ((0, 0), (0, 0))))) (by omega)⟩
    rw [(h6.bind_eq _).2.1, (h0.bind_eq _).2.1, ite_eq_right hcur_lt,
      ite_eq_right (by decide : ¬(0 = 1)), clientResult_bind]; rfl

/-- Write `(overmarsCursor b, overmarsInsCount b) := (cur + 1, omIns + 1)` via `BktMetaRt`. -/
@[irreducible] private def overmarsIncCurInsRtProg :
    ((BktMetaRt × ℕ) × ℕ) × ℕ → Memory.Prog Unit
  | (((bm, b), cur), omIns) => do
    let z1 ← pure 1
    let i6 ← pure (16 * b + 6)
    let i7 ← pure (16 * b + 7)
    let cur1 ← pure (cur + z1)
    let omIns1 ← pure (omIns + z1)
    writePackedGenProg ((bm, i6), cur1)
    writePackedGenProg ((bm, i7), omIns1)

private theorem realizes_overmarsIncCurInsRt :
    Realizes .exact overmarsIncCurInsRtProg
      (WordEncoding.encode (α := ((BktMetaRt × ℕ) × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (((bm, b), cur), omIns) _ =>
        BktMetaBucketEnv w bm b ∧ Fits w (cur + 1) ∧ Fits w (omIns + 1)) (fun _ _ => 0) := by
  unfold overmarsIncCurInsRtProg
  realize [realizes_writePackedGen]
  all_goals (
    rcases d with ⟨⟨⟨bm, b⟩, cur⟩, omIns⟩
    obtain ⟨⟨c, U, V, w₀, n_max, base, henv, rfl, hb⟩, hcur1, hins1⟩ := h
    obtain rfl := henv.2.2.1
    have h16M := sixteen_mul_numBuckets_le_n_max henv.2.2.2.1
    dsimp only [mkBktMetaRt] at *
    first
    | exact henv.fits_const (by decide)
    | exact henv.fits_of_le_n_max (by omega)
    | exact hcur1
    | exact hins1
    | exact henv.bktMeta_safe (by omega)
  )

private theorem overmarsIncCurInsRtProg_fastStep {c U V w n_max base b cur omIns : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hb : b < numBucketsWhp n_max) (hcur_le : cur + 1 ≤ n_max) (hins_le : omIns + 1 ≤ n_max)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem) :
    let prog := overmarsIncCurInsRtProg (((mkBktMetaRt c U V w n_max base, b), cur), omIns)
    let s' := (Memory.spec 0).clientState s prog
    memoryCost prog s = 8 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    FastStateStep base c U V w n_max θ
      { fs with
        overmarsCursor := Function.update fs.overmarsCursor b (cur + 1)
        overmarsInsCount := Function.update fs.overmarsInsCount b (omIns + 1) } s s' := by
  have h1 := StepSpec.of
    (writeBktFieldGenProg_fastStep henv hb (by decide : 6 < 10) hcur_le hseed hrep (s := s))
  have h2 := StepSpec.of (writeBktFieldGenProg_fastStep henv hb (by decide : 7 < 10) hins_le
    h1.step.2.1 h1.step.2.2.1)
  dsimp only
  unfold overmarsIncCurInsRtProg
  simp only [pure_bind, writePacked_mkBktMetaRt_eq henv.2.2.2.1]
  exact StepSpec.toAnd (h1.bind h2) rfl

/-- Compact scan-loop environment `(((wp, base), (bm, (offLoc, totLoc))), b)`. -/
private abbrev OvermarsScanEnv : Type := ((WhpParams × ℕ) × (BktMetaRt × (ℕ × ℕ))) × ℕ

/-- Precondition for one Overmars scan step (`p = (env, ())`). -/
private def OvermarsScanOnePre (w : ℕ) (p : OvermarsScanEnv × Unit)
    (s : Memory.State) : Prop :=
  let (((wp, base), (bm, (offLoc, totLoc))), b) := p.1
  ∃ (c U V w₀ n_max : ℕ) (θ : SeedWhp c U n_max) (fs : FastState) (omMap : ℕ → Option ℕ),
    WhpLargeEnv c U V w₀ n_max w base ∧
    wp = mkWhpParams c U V w₀ n_max ∧
    bm = mkBktMetaRt c U V w₀ n_max base ∧
    offLoc = offLocState c U V w₀ n_max ∧
    totLoc = totalLocalCoordsWhp n_max ∧
    SeedWhpMemRep base c U w₀ n_max θ s.mem ∧
    FastMemRep base c U V w₀ n_max fs s.mem ∧
    b < numBucketsWhp n_max ∧
    (fs.curEp = 0 ∨ fs.curEp = 1) ∧
    fs.overmarsRole b < 3 ∧
    fs.bktCount b ≤ totalLocalCoordsWhp n_max ∧
    fs.overmarsCursor b < n_max ∧
    fs.overmarsInsCount b < 8 * (slabScale n_max) ^ 12 ∧
    (∀ i < n_max, fs.quotArr i < 2 ^ quotBitsWhp U n_max) ∧
    (∀ k < fs.bktCount b - capFrontWhp n_max, fs.backPtr b k < poolSizeWhp n_max) ∧
    ValidWhpSlice n_max (fs.overmarsInsCount b) (fs.slices (fs.overmarsSliceIdx b)) omMap

/-- Single coordinate scan step `overmarsScanOneProg` (`p = (env, ())`). -/
private def overmarsScanOneProg : OvermarsScanEnv × Unit → Memory.Prog Unit
  | ((((wp, base), (bm, locInfo)), b), _) => do
    let prep ← overmarsScanPrepareRtProg ((bm, locInfo), b)
    if prep.1 = 1 then do
      let fp ← fpAtGenProg ((((wp, base), prep.2.1.2), b), prep.2.1.1)
      btreeInsertGenProg ((((wp.1, base), prep.2.2.1), fp), prep.2.1.1)
      overmarsIncCurInsRtProg (((bm, b), prep.2.1.1), prep.2.2.2)
    else
      pure ()

private theorem memoryCost_overmarsScanOneProg_pos (p : OvermarsScanEnv × Unit)
    (s : Memory.State) :
    1 ≤ memoryCost (overmarsScanOneProg p) s := by
  rcases p with ⟨⟨⟨⟨wp, base⟩, ⟨bm, locInfo⟩⟩, b⟩, ⟨⟩⟩
  unfold overmarsScanOneProg
  simp only [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind]
  have := memoryCost_overmarsScanPrepareRtProg_pos ((bm, locInfo), b) s
  omega

/-- Pre-packed proof obligations for `realizes_overmarsScanOne`, avoiding repeated elaboration
across `realize` subgoals. -/
private theorem overmarsScanOne_realize_goals {w : ℕ} {d : OvermarsScanEnv × Unit}
    {s : Memory.State} (h : OvermarsScanOnePre w d s) :
    let (((wp, base), (bm, locInfo)), b) := d.1
    let prepProg := overmarsScanPrepareRtProg ((bm, locInfo), b)
    let prep := (Memory.spec 0).clientResult s prepProg
    let s1 := (Memory.spec 0).clientState s prepProg
    let fpProg := fpAtGenProg ((((wp, base), prep.2.1.2), b), prep.2.1.1)
    let fp := (Memory.spec 0).clientResult s1 fpProg
    let s2 := (Memory.spec 0).clientState s1 fpProg
    OvermarsScanPreparePre w ((bm, locInfo), b) s ∧
    Fits w 1 ∧
    (prep.1 = 1 →
      CoordHashPre w (((wp, base), b), prep.2.1.1) s1 ∧
      BTreeModGenPre w ((((wp.1, base), prep.2.2.1), fp), prep.2.1.1) s2 ∧
      BktMetaBucketEnv w bm b ∧ Fits w (prep.2.1.1 + 1) ∧ Fits w (prep.2.2.2 + 1)) := by
  rcases d with ⟨⟨⟨⟨wp, base⟩, bm, offLoc, totLoc⟩, b⟩, ⟨⟩⟩
  obtain ⟨c, U, V, w₀, n_max, θ, fs, omMap, henv, rfl, rfl, rfl, rfl, hseed, hrep, hb, hce_or,
    hor, hcnt_le, hcur_n, hins_lt, hq_all, hbp_v, hv_om⟩ := h
  obtain rfl := henv.2.2.1
  have hth := henv.2.2.2.1
  have hcp_eq : (mkWhpParams c U V w n_max).1 = mkWhpCoreParams c U V w n_max := by
    simp [mkWhpParams, Nat.not_lt.mpr hth]
  refine ⟨⟨c, U, V, w, n_max, base, fs, henv, rfl, rfl, rfl, hrep, hb, hce_or, hor, hcnt_le,
      hcur_n⟩, henv.fits_const (by decide), fun hflag => ?_⟩
  obtain ⟨hpr_res, hpr_st, _, _, _⟩ :=
    overmarsScanPrepareRtProg_spec henv hb hce_or hcnt_le hcur_n hseed hrep (s := s)
  dsimp only at hpr_res hpr_st hflag ⊢
  have hlive : fs.overmarsCursor b < fs.bktCount b ∧
      inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b)
        (fs.locState b (fs.overmarsCursor b)) = true := by
    by_contra hnl
    rw [ite_eq_right hnl] at hpr_res
    rw [hpr_res] at hflag
    omega
  rw [ite_eq_left hlive] at hpr_res
  have hs1 : (Memory.spec 0).clientState s _ = s := hpr_st hlive
  rw [hpr_res, hs1]
  have hcur_tot : fs.overmarsCursor b < totalLocalCoordsWhp n_max := hlive.1.trans_le hcnt_le
  have hbp_cur : capFrontWhp n_max ≤ fs.overmarsCursor b →
      fs.backPtr b (fs.overmarsCursor b - capFrontWhp n_max) < poolSizeWhp n_max :=
    fun hcf => hbp_v _ (by omega)
  have hcur_val : fs.overmarsCursor b < 2 ^ valLaneBitsWhp n_max := by
    have htl3 := totalLocalCoordsWhp_le_three_mul (n_max := n_max)
    rw [two_pow_valLaneBitsWhp]; omega
  have h8L12_n : 8 * (slabScale n_max) ^ 12 ≤ n_max :=
    (Nat.mul_le_mul_right _ (by linarith [(large_bounds_lt_n_max hth).1])).trans
      (numBucketsWhp_mul_scale_pow12_le hth)
  have homIdx : fs.overmarsSliceIdx b < 3 * numBucketsWhp n_max := by
    unfold FastState.overmarsSliceIdx; omega
  obtain ⟨hfp_st, hfp_res, _, _⟩ :=
    fpAtGenProg_spec henv hseed hrep hb hcur_tot hbp_cur (salt := fs.bktSalt b) (s := s)
  rw [hfp_st, hfp_res, hcp_eq]
  dsimp only
  exact ⟨⟨c, U, V, w, n_max, θ, fs, henv, rfl, hseed, hrep, hq_all, hb, hcur_tot, hbp_cur⟩,
    ⟨c, U, V, w, n_max, fs.overmarsInsCount b, fs.slices (fs.overmarsSliceIdx b), omMap,
      henv, rfl, homIdx, hins_lt.le, hrep.slice_rep homIdx, hv_om,
      fpAt_lt θ fs (fs.bktSalt b) b (fs.overmarsCursor b), hcur_val⟩,
    ⟨c, U, V, w, n_max, base, henv, rfl, hb⟩,
    henv.fits_of_le_n_max (by omega),
    henv.fits_of_le_n_max (by omega)⟩

private theorem realizes_overmarsScanOne :
    Realizes .exact overmarsScanOneProg
      (WordEncoding.encode (α := OvermarsScanEnv × Unit))
      (WordEncoding.encode (α := Unit)) OvermarsScanOnePre (fun _ _ => 0) := by
  unfold overmarsScanOneProg
  realize [realizes_overmarsScanPrepareRt, realizes_fpAtGen, realizes_btreeInsertGen,
    realizes_overmarsIncCurInsRt]
  · exact (overmarsScanOne_realize_goals h).1
  · exact (overmarsScanOne_realize_goals h).2.1
  · exact ((overmarsScanOne_realize_goals h).2.2 hc).1
  · exact ((overmarsScanOne_realize_goals h).2.2 hc).2.1
  · exact ((overmarsScanOne_realize_goals h).2.2 hc).2.2.1
  · exact ((overmarsScanOne_realize_goals h).2.2 hc).2.2.2.1
  · exact ((overmarsScanOne_realize_goals h).2.2 hc).2.2.2.2

private theorem overmarsScanOneProg_fastStep {c U V w n_max base b : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {omMap : ℕ → Option ℕ} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hb : b < numBucketsWhp n_max)
    (hce_or : fs.curEp = 0 ∨ fs.curEp = 1)
    (hor : fs.overmarsRole b < 3)
    (hcnt_le : fs.bktCount b ≤ totalLocalCoordsWhp n_max)
    (hcur_n : fs.overmarsCursor b < n_max)
    (hins_lt : fs.overmarsInsCount b < 8 * (slabScale n_max) ^ 12)
    (hbp_v : ∀ k < fs.bktCount b - capFrontWhp n_max, fs.backPtr b k < poolSizeWhp n_max)
    (hv_om : ValidWhpSlice n_max (fs.overmarsInsCount b) (fs.slices (fs.overmarsSliceIdx b)) omMap)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem) :
    let rt := mkOvermarsRt c U V w n_max base
    let prog := overmarsScanOneProg ((((mkWhpParams c U V w n_max, base), (rt.1, rt.2.1)), b), ())
    let s' := (Memory.spec 0).clientState s prog
    let fs1 := overmarsScanSteps c U n_max θ b 1 fs
    memoryCost prog s ≤ 2 * hashEvalCostWhp c + 2454 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    FastStateStep base c U V w n_max θ fs1 s s' ∧
    fs1.curEp = fs.curEp ∧
    fs1.overmarsRole b = fs.overmarsRole b ∧
    fs1.bktCount b = fs.bktCount b ∧
    fs1.quotArr = fs.quotArr ∧
    fs1.backPtr = fs.backPtr ∧
    fs1.overmarsCursor b = fs.overmarsCursor b + 1 ∧
    fs1.overmarsInsCount b ≤ fs.overmarsInsCount b + 1 ∧
    ∃ omMap1, ValidWhpSlice n_max (fs1.overmarsInsCount b)
      (fs1.slices (fs1.overmarsSliceIdx b)) omMap1 := by
  have hth := henv.2.2.2.1
  have hwp1 : (mkWhpParams c U V w n_max).1 = mkWhpCoreParams c U V w n_max := by
    simp [mkWhpParams, Nat.not_lt.mpr hth]
  have h8L12_n : 8 * (slabScale n_max) ^ 12 ≤ n_max :=
    (Nat.mul_le_mul_right _ (by linarith [(large_bounds_lt_n_max hth).1])).trans
      (numBucketsWhp_mul_scale_pow12_le hth)
  set cur := fs.overmarsCursor b
  obtain ⟨hpr_res, hpr_st, hpr_mc, hpr_vp, hpr_step⟩ :=
    overmarsScanPrepareRtProg_spec henv hb hce_or hcnt_le hcur_n hseed hrep (s := s)
  dsimp only [mkOvermarsRt]
  unfold overmarsScanOneProg
  simp only [hwp1]
  dsimp only [overmarsScanSteps]
  by_cases hlive : cur < fs.bktCount b ∧
      inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs.locState b cur) = true
  · rw [ite_eq_left hlive] at hpr_res hpr_step ⊢
    have hcur_tot : cur < totalLocalCoordsWhp n_max := hlive.1.trans_le hcnt_le
    have hcur_val : cur < 2 ^ valLaneBitsWhp n_max := by
      have htl3 := totalLocalCoordsWhp_le_three_mul (n_max := n_max)
      rw [two_pow_valLaneBitsWhp]; omega
    have hfp := fpAtGenProg_spec henv hseed hrep hb hcur_tot
      (fun hcf => hbp_v _ (by omega)) (salt := fs.bktSalt b) (s := s)
    have homIdx : fs.overmarsSliceIdx b < 3 * numBucketsWhp n_max := by
      unfold FastState.overmarsSliceIdx; omega
    have hbi := btreeInsertGenProg_fastStep henv homIdx hins_lt.le hseed hrep hv_om
      (fpAt_lt θ fs (fs.bktSalt b) b cur) hcur_val (s := s)
    have hbi' := StepSpec.of_le hbi
    have hwc := StepSpec.of (overmarsIncCurInsRtProg_fastStep henv hb
      (by omega : cur + 1 ≤ n_max) (by omega : fs.overmarsInsCount b + 1 ≤ n_max)
      hbi'.step.2.1 hbi'.step.2.2.1)
    have hv_om1 := (hv_om.insert_spec hth hins_lt.le
      (fpAt_lt θ fs (fs.bktSalt b) b cur) hcur_val).2
    have hpr_read : ExactReadSpec w (base + largeSpaceWhp c U V w n_max) s _ _ _ :=
      ⟨hpr_st hlive, hpr_res, rfl, hpr_vp⟩
    exact StepSpec.toAnd_le_and (hpr_read.thenStep <| .if_pos rfl <|
      ExactReadSpec.thenStep ⟨hfp.1, hfp.2.1, rfl, hfp.2.2.2⟩ (hbi'.bind hwc))
      (by
        have hfp_mc := hfp.2.2.1; have hbi_mc := hbi.1
        dsimp only [cur] at hfp_mc hbi_mc ⊢; omega)
      ⟨rfl, rfl, rfl, rfl, rfl, Function.update_self _ _ _, (Function.update_self _ _ _).le,
        _, by simpa only [FastState.overmarsSliceIdx, Function.update_self] using hv_om1⟩
  · rw [ite_eq_right hlive] at hpr_res hpr_step ⊢
    have hpr_s := StepSpec.of_le ⟨hpr_mc, hpr_vp, hpr_step⟩
    exact StepSpec.toAnd_le_and (hpr_s.bind (by
      rw [hpr_res]
      exact StepSpec.if_neg (by decide : ¬(0 = 1)) (.pure hpr_s.step.2.1 hpr_s.step.2.2.1 ())))
      (by omega)
      ⟨rfl, rfl, rfl, rfl, rfl, Function.update_self _ _ _, Nat.le_succ _, omMap, hv_om⟩

@[irreducible] private def overmarsScanLoopGenProg (p : (OvermarsScanEnv × Unit) × ℕ) :
    Memory.Prog Unit :=
  iterate overmarsScanOneProg p.1.1 p.2 p.1.2

private theorem realizes_overmarsScanLoopGen :
    Realizes .exact overmarsScanLoopGenProg
      (WordEncoding.encode (α := (OvermarsScanEnv × Unit) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w ((d, u), fuel) s =>
        iterationSafe overmarsScanOneProg OvermarsScanOnePre w d fuel u s)
      (fun _ _ => 0) := by
  unfold overmarsScanLoopGenProg
  exact Realizes.iterate₀ (WordEncoding.encode (α := OvermarsScanEnv))
    (WordEncoding.encode (α := Unit)) realizes_overmarsScanOne memoryCost_overmarsScanOneProg_pos

private theorem overmarsScanLoopGenProg_spec {c U V w n_max base b : ℕ}
    {θ : SeedWhp c U n_max}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hb : b < numBucketsWhp n_max) :
    let rt := mkOvermarsRt c U V w n_max base
    let d0 : OvermarsScanEnv := (((mkWhpParams c U V w n_max, base), (rt.1, rt.2.1)), b)
    ∀ rem (fs : FastState) (omMap : ℕ → Option ℕ) (s : Memory.State),
      (fs.curEp = 0 ∨ fs.curEp = 1) →
      fs.overmarsRole b < 3 →
      fs.bktCount b ≤ totalLocalCoordsWhp n_max →
      fs.overmarsCursor b + rem ≤ n_max →
      fs.overmarsInsCount b + rem ≤ 8 * (slabScale n_max) ^ 12 →
      (∀ i < n_max, fs.quotArr i < 2 ^ quotBitsWhp U n_max) →
      (∀ k < fs.bktCount b - capFrontWhp n_max, fs.backPtr b k < poolSizeWhp n_max) →
      ValidWhpSlice n_max (fs.overmarsInsCount b) (fs.slices (fs.overmarsSliceIdx b)) omMap →
      SeedWhpMemRep base c U w n_max θ s.mem →
      FastMemRep base c U V w n_max fs s.mem →
      let prog := overmarsScanLoopGenProg ((d0, ()), rem)
      let s' := (Memory.spec 0).clientState s prog
      let fs' := overmarsScanSteps c U n_max θ b rem fs
      iterationSafe overmarsScanOneProg OvermarsScanOnePre w d0 rem () s ∧
      memoryCost prog s ≤ rem * (2 * hashEvalCostWhp c + 2454) ∧
      ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
      FastStateStep base c U V w n_max θ fs' s s' := by
  intro rt d0 rem
  induction rem with
  | zero =>
    intro fs omMap s _ _ _ _ _ _ _ _ hseed hrep
    unfold overmarsScanLoopGenProg
    exact ⟨trivial, Nat.zero_le _, validProg_pure _, FastStateStep.refl hseed hrep⟩
  | succ rem ih =>
    intro fs omMap s hce hor hcnt hcur_n hins_ub hq_all hbp_v hv_om hseed hrep
    have hpre1 : OvermarsScanOnePre w (d0, ()) s :=
      ⟨c, U, V, w, n_max, θ, fs, omMap, henv, rfl, rfl, rfl, rfl, hseed, hrep, hb, hce, hor,
        hcnt, by omega, by omega, hq_all, hbp_v, hv_om⟩
    obtain ⟨hmc1, hvp1, hstep1, hce1, hor1, hcnt1, hq1, hbp1, hcur1, hins1, omMap1, hv_om1⟩ :=
      overmarsScanOneProg_fastStep henv hb hce hor hcnt (by omega) (by omega) hbp_v hv_om
        hseed hrep (s := s)
    set s1 := (Memory.spec 0).clientState s (overmarsScanOneProg (d0, ()))
    set fs1 := overmarsScanSteps c U n_max θ b 1 fs
    obtain ⟨hsafe_r, hmc_r, hvp_r, hstep_r⟩ :=
      ih fs1 omMap1 s1 (hce1 ▸ hce) (hor1 ▸ hor) (hcnt1 ▸ hcnt)
        (by omega) (by omega) (fun i hi => hq1 ▸ hq_all i hi)
        (fun k hk => hbp1 ▸ hbp_v k (hcnt1 ▸ hk)) hv_om1 hstep1.2.1 hstep1.2.2.1
    dsimp only
    unfold overmarsScanLoopGenProg at hmc_r hvp_r hstep_r ⊢
    dsimp only [iterate] at hmc_r hvp_r hstep_r ⊢
    rw [clientState_bind]
    refine ⟨⟨hpre1, ?_⟩, ?_, validProg_bind hvp1 hvp_r, hstep1.trans hstep_r⟩
    · rw [clientState_width, clientResult_width]; exact hsafe_r
    · simp only [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind]
      calc memoryCost (overmarsScanOneProg (d0, ())) s +
            memoryCost (iterate overmarsScanOneProg d0 rem ()) s1
          ≤ (2 * hashEvalCostWhp c + 2454) + rem * (2 * hashEvalCostWhp c + 2454) :=
            Nat.add_le_add hmc1 hmc_r
        _ = (rem + 1) * (2 * hashEvalCostWhp c + 2454) := by ring

/-! ## Section 3: Compact Role-Swap Completion and Full `overmarsStepGenProg` -/

/-- Role-swap completion substep of `overmarsStep` on `BktMetaRt` (`d = (bm, b)`). -/
@[irreducible] private def overmarsFinishSwapRtProg : BktMetaRt × ℕ → Memory.Prog Unit
  | (bm, b) => do
    let z0 ← pure 0
    let i0 ← pure (16 * b + 0)
    let i6 ← pure (16 * b + 6)
    let cnt ← readPackedGenProg (bm, i0)
    let cur ← readPackedGenProg (bm, i6)
    if cnt ≤ cur then do
      overmarsSwapRolesRtProg (bm, b)
      setOvermarsActRtProg ((bm, b), z0)
    else
      pure ()

private theorem realizes_overmarsFinishSwapRt :
    Realizes .exact overmarsFinishSwapRtProg
      (WordEncoding.encode (α := BktMetaRt × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (bm, b) _ => BktMetaBucketEnv w bm b) (fun _ _ => 0) := by
  unfold overmarsFinishSwapRtProg
  realize [realizes_readPackedGen, realizes_overmarsSwapRolesRt, realizes_setOvermarsActRt]
  all_goals (
    rcases d with ⟨bm, b⟩
    obtain ⟨c, U, V, w₀, n_max, base, henv, rfl, hb⟩ := h
    obtain rfl := henv.2.2.1
    have h16M := sixteen_mul_numBuckets_le_n_max henv.2.2.2.1
    dsimp only [mkBktMetaRt] at *
    first
    | exact henv.fits_of_le_n_max (by omega)
    | exact henv.bktMeta_safe (by omega)
    | exact ⟨c, U, V, w, n_max, base, henv, rfl, hb⟩
  )

private theorem overmarsFinishSwapRtProg_fastStep {c U V w n_max base b : ℕ}
    {θ : SeedWhp c U n_max} {fs1 : FastState} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hb : b < numBucketsWhp n_max)
    (hlr : fs1.liveRole b ≤ n_max) (hor : fs1.overmarsRole b ≤ n_max)
    (hins : fs1.overmarsInsCount b ≤ n_max)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs1 s.mem) :
    let prog := overmarsFinishSwapRtProg (mkBktMetaRt c U V w n_max base, b)
    let s' := (Memory.spec 0).clientState s prog
    let fs2 : FastState :=
      if fs1.bktCount b ≤ fs1.overmarsCursor b then
        let oldLive := fs1.liveRole b
        let oldOm := fs1.overmarsRole b
        { fs1 with
          liveRole := Function.update fs1.liveRole b oldOm
          overmarsRole := Function.update fs1.overmarsRole b oldLive
          liveInsCount := Function.update fs1.liveInsCount b (fs1.overmarsInsCount b)
          overmarsActive := Function.update fs1.overmarsActive b 0
          overmarsCursor := Function.update fs1.overmarsCursor b 0
          overmarsInsCount := Function.update fs1.overmarsInsCount b 0 }
      else fs1
    memoryCost prog s ≤ 34 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    FastStateStep base c U V w n_max θ fs2 s s' := by
  have h0 := ExactReadSpec.of (readBktFieldGenProg_spec henv hb (by decide : 0 < 10) hrep (s := s))
  have h6 := ExactReadSpec.of (readBktFieldGenProg_spec henv hb (by decide : 6 < 10) hrep (s := s))
  dsimp only
  unfold overmarsFinishSwapRtProg
  simp only [pure_bind, readPacked_mkBktMetaRt_eq henv.2.2.2.1]
  by_cases hcond : fs1.bktCount b ≤ fs1.overmarsCursor b
  · rw [ite_eq_left hcond]
    have hsr := StepSpec.of
      (overmarsSwapRolesRtProg_fastStep henv hb hlr hor hins hseed hrep (s := s))
    have hsa := StepSpec.of (setOvermarsActRtProg_fastStep henv hb (Nat.zero_le n_max)
      hsr.step.2.1 hsr.step.2.2.1)
    exact StepSpec.toAnd_le (h0.thenStep <| h6.thenStep <| .if_pos hcond (hsr.bind hsa)) (by omega)
  · rw [ite_eq_right hcond]
    exact StepSpec.toAnd_le (h0.thenStep <| h6.thenStep <| .if_neg hcond (.pure hseed hrep ()))
      (by omega)

/-- Activation stage of `overmarsStep` on `WhpCoreParams`: computes `OvermarsRt`, updates
activation metadata, conditionally resets the Overmars B+-tree slice, and returns
`(newAct, (bm, (offLocState, totalLocalCoords)))`. -/
@[irreducible] private def overmarsActivateStageProg :
    (WhpCoreParams × ℕ) × ℕ → Memory.Prog (ℕ × (BktMetaRt × (ℕ × ℕ)))
  | ((cp, base), b) => do
    let rt ← mkOvermarsRtProg (cp, base)
    let actRes ← overmarsActivateRtProg ((rt.1, b), rt.2.2)
    if actRes.2.1 = 1 then
      resetBTreeSliceGenProg ((cp, base), actRes.2.2)
    else
      pure ()
    pure (actRes.1, (rt.1, rt.2.1))

private def OvermarsActivateStagePre (w : ℕ) (d : (WhpCoreParams × ℕ) × ℕ)
    (s : Memory.State) : Prop :=
  let ((cp, base), b) := d
  ∃ (c U V w₀ n_max : ℕ) (θ : SeedWhp c U n_max) (fs : FastState),
    WhpLargeEnv c U V w₀ n_max w base ∧
    cp = mkWhpCoreParams c U V w₀ n_max ∧
    SeedWhpMemRep base c U w₀ n_max θ s.mem ∧
    FastMemRep base c U V w₀ n_max fs s.mem ∧
    b < numBucketsWhp n_max ∧
    fs.overmarsRole b < 3

/-- Combined fast-step specification for `overmarsActivateStageProg`. -/
private theorem overmarsActivateStageProg_fastStep {c U V w n_max base b : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hb : b < numBucketsWhp n_max) (hor : fs.overmarsRole b < 3)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem) :
    let prog := overmarsActivateStageProg ((mkWhpCoreParams c U V w n_max, base), b)
    let s' := (Memory.spec 0).clientState s prog
    let rt := mkOvermarsRt c U V w n_max base
    (Memory.spec 0).clientResult s prog =
      ((overmarsAfterActivate n_max b fs).overmarsActive b, (rt.1, rt.2.1)) ∧
    memoryCost prog s ≤ 26 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    FastStateStep base c U V w n_max θ (overmarsAfterActivate n_max b fs) s s' := by
  have hth := henv.2.2.2.1
  have homIdx : fs.overmarsSliceIdx b < 3 * numBucketsWhp n_max := by
    unfold FastState.overmarsSliceIdx; omega
  have hrt := ExactReadSpec.of
    (mkOvermarsRtProg_spec (c := c) (U := U) (V := V) (w := w) (n_max := n_max) (base := base)
      hth s)
  obtain ⟨hact_res, hact_mc, hact_vp, hact_step⟩ :=
    overmarsActivateRtProg_fastStep henv hb hseed hrep (s := s)
  dsimp only [mkOvermarsRt] at hrt ⊢
  unfold overmarsActivateStageProg overmarsAfterActivate
  by_cases htrig : fs.overmarsActive b = 0 ∧ 5 * (slabScale n_max) ^ 12 ≤ fs.liveInsCount b
  · rw [ite_eq_left htrig] at hact_res hact_step ⊢
    have hact_s := StepSpec.of_le ⟨hact_mc, hact_vp, hact_step⟩
    have hrs := StepSpec.of
      (resetBTreeSliceGenProg_fastStep henv homIdx hact_s.step.2.1 hact_s.step.2.2.1)
    refine ⟨?_, StepSpec.toAnd_le (hrt.thenStep <| hact_s.bind (by
      rw [hact_res]
      exact StepSpec.if_pos rfl (hrs.bind (.pure hrs.step.2.1 hrs.step.2.2.1 _)))) (by omega)⟩
    rw [(hrt.bind_eq _).2.1, clientResult_bind, hact_res, ite_eq_left rfl, clientResult_bind]
    simp only [clientResult_pure_whp, Function.update_self]
  · rw [ite_eq_right htrig] at hact_res hact_step ⊢
    have hact_s := StepSpec.of_le ⟨hact_mc, hact_vp, hact_step⟩
    refine ⟨?_, StepSpec.toAnd_le (hrt.thenStep <| hact_s.bind (by
      rw [hact_res]
      exact StepSpec.if_neg (by decide : ¬(0 = 1))
        (.pure hact_s.step.2.1 hact_s.step.2.2.1 _))) (by omega)⟩
    rw [(hrt.bind_eq _).2.1, clientResult_bind, hact_res, ite_eq_right (by decide : ¬(0 = 1))]
    rfl

private theorem overmarsActivateStage_realize_goals {w base b : ℕ} {cp : WhpCoreParams}
    {s : Memory.State} (h : OvermarsActivateStagePre w ((cp, base), b) s) :
    let rtProg := mkOvermarsRtProg (cp, base)
    let rt := (Memory.spec 0).clientResult s rtProg
    let s0 := (Memory.spec 0).clientState s rtProg
    let actProg := overmarsActivateRtProg ((rt.1, b), rt.2.2)
    let actRes := (Memory.spec 0).clientResult s0 actProg
    (∃ (c U V w₀ n_max base' : ℕ) (fs : FastState),
      WhpLargeEnv c U V w₀ n_max w base' ∧ rt.1 = mkBktMetaRt c U V w₀ n_max base' ∧
      FastMemRep base' c U V w₀ n_max fs s0.mem ∧ b < numBucketsWhp n_max ∧
      fs.overmarsRole b < 3) ∧
    Fits w 1 ∧
    (actRes.2.1 = 1 → WhpLargeEnvGen w cp base ∧ actRes.2.2 < 3 * wpM cp) := by
  obtain ⟨c, U, V, w₀, n_max, θ, fs, henv, rfl, hseed, hrep, hb, hor⟩ := h
  obtain rfl := henv.2.2.1
  have hth := henv.2.2.2.1
  obtain ⟨hrt_st, hrt_res, _, _⟩ :=
    mkOvermarsRtProg_spec (c := c) (U := U) (V := V) (w := w) (n_max := n_max) (base := base) hth s
  obtain ⟨hact_res, _, _, _⟩ := overmarsActivateRtProg_fastStep henv hb hseed hrep (s := s)
  dsimp only
  simp only [hrt_st, hrt_res, mkOvermarsRt]
  refine ⟨⟨c, U, V, w, n_max, base, fs, henv, rfl, hrep, hb, hor⟩, henv.fits_const (by decide),
    fun hr => ⟨⟨c, U, V, w, n_max, henv, rfl⟩, ?_⟩⟩
  rw [wp_large_M hth]
  by_cases htrig : fs.overmarsActive b = 0 ∧ 5 * (slabScale n_max) ^ 12 ≤ fs.liveInsCount b
  · rw [ite_eq_left htrig] at hact_res
    rw [hact_res]; dsimp only [FastState.overmarsSliceIdx]; omega
  · rw [ite_eq_right htrig] at hact_res
    rw [hact_res] at hr; dsimp only at hr; omega

private theorem realizes_overmarsActivateStage :
    Realizes .exact overmarsActivateStageProg
      (WordEncoding.encode (α := (WhpCoreParams × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ × (BktMetaRt × (ℕ × ℕ))))
      OvermarsActivateStagePre (fun _ _ => 0) := by
  unfold overmarsActivateStageProg
  realize [realizes_mkOvermarsRt, realizes_overmarsActivateRt, realizes_resetBTreeSliceGen]
  · rcases d with ⟨⟨cp, base⟩, b⟩; exact (overmarsActivateStage_realize_goals h).1
  · rcases d with ⟨⟨cp, base⟩, b⟩; exact (overmarsActivateStage_realize_goals h).2.1
  · rcases d with ⟨⟨cp, base⟩, b⟩; exact ((overmarsActivateStage_realize_goals h).2.2 hc).1
  · rcases d with ⟨⟨cp, base⟩, b⟩; exact ((overmarsActivateStage_realize_goals h).2.2 hc).2

/-- Complete `overmarsStep` `Memory.Prog` subroutine (`d = ((wp, base), b)`). -/
@[irreducible] def overmarsStepGenProg : (WhpParams × ℕ) × ℕ → Memory.Prog Unit
  | ((wp, base), b) => do
    let (active, rest) ← overmarsActivateStageProg ((wp.1, base), b)
    if active = 1 then do
      overmarsScanLoopGenProg (((((wp, base), rest), b), ()), 16)
      overmarsFinishSwapRtProg (rest.1, b)
    else
      pure ()

/-- Minimal structural bounds on `fs` sufficient to execute `overmarsStepGenProg` safely on
bucket `b`. -/
@[expose] def OvermarsBucketStepBounds (U n_max b : ℕ) (fs : FastState) : Prop :=
  b < numBucketsWhp n_max ∧
  (fs.curEp = 0 ∨ fs.curEp = 1) ∧
  fs.liveRole b < 3 ∧
  fs.overmarsRole b < 3 ∧
  fs.bktCount b ≤ totalLocalCoordsWhp n_max ∧
  (∀ i < n_max, fs.quotArr i < 2 ^ quotBitsWhp U n_max) ∧
  (∀ k < fs.bktCount b - capFrontWhp n_max, fs.backPtr b k < poolSizeWhp n_max) ∧
  ((overmarsAfterActivate n_max b fs).overmarsActive b = 1 →
    (overmarsAfterActivate n_max b fs).overmarsCursor b + 16 ≤ n_max ∧
    (overmarsAfterActivate n_max b fs).overmarsInsCount b + 16 ≤ 8 * (slabScale n_max) ^ 12 ∧
    ∃ omMap0, ValidWhpSlice n_max ((overmarsAfterActivate n_max b fs).overmarsInsCount b)
      ((overmarsAfterActivate n_max b fs).slices
        ((overmarsAfterActivate n_max b fs).overmarsSliceIdx b)) omMap0)

/-- `CoreFastInv` + `PreOvermarsBucketInv` immediately yield `OvermarsBucketStepBounds`. -/
theorem OvermarsBucketStepBounds.of_core_and_pre {c U V n_max b : ℕ} {θ : SeedWhp c U n_max}
    {fs : FastState} {dict : State U}
    (hc : CoreFastInv c U V n_max θ fs dict) (hb : b < numBucketsWhp n_max)
    (hom : PreOvermarsBucketInv c U n_max θ fs b) :
    OvermarsBucketStepBounds U n_max b fs := by
  have h2tl := (large_index_bounds hc.hth).2.2.1
  have hL12 : 4096 ≤ (slabScale n_max) ^ 12 := by
    calc 4096 = 2 ^ 12 := by decide
      _ ≤ (slabScale n_max) ^ 12 := Nat.pow_le_pow_left (two_le_slabScale n_max) 12
  have hcnt_tl := hc.bktCount_le b hb
  have hcnt_3L : fs.bktCount b ≤ 3 * (slabScale n_max) ^ 12 :=
    hcnt_tl.trans totalLocalCoordsWhp_le_three_mul
  refine ⟨hb, hc.curEp_or, (hc.roles_valid b hb).1, (hc.roles_valid b hb).2.1,
    hcnt_tl, fun i _ => (hc.qv_global i).1,
    fun k hk => (hc.backPtr_valid b hb k hk).1, ?_⟩
  unfold overmarsAfterActivate
  intro ha1
  rcases hom with ⟨ha0, _⟩ | ⟨ha_act, _, hcur_le, _, hins_le, omMap0, hv0, _⟩
  · by_cases htrig : 5 * (slabScale n_max) ^ 12 ≤ fs.liveInsCount b
    · simp only [ha0, htrig, and_self, ↓reduceIte, FastState.overmarsSliceIdx,
        Function.update_self]
      exact ⟨by omega, by omega, ⟨fun _ => none, validWhpSlice_zero _ 0 _⟩⟩
    · simp only [htrig, and_false, ↓reduceIte, ha0] at ha1; omega
  · rw [ite_eq_right (by omega)]
    exact ⟨by omega, by omega, ⟨omMap0, hv0⟩⟩

/-- Precondition for `overmarsStepGenProg`. -/
@[expose] def OvermarsStepPre (w : ℕ) : (WhpParams × ℕ) × ℕ → Memory.State → Prop
  | ((wp, base), b), s =>
    ∃ (c U V w₀ n_max : ℕ) (θ : SeedWhp c U n_max) (fs : FastState),
      WhpLargeEnv c U V w₀ n_max w base ∧
      wp = mkWhpParams c U V w₀ n_max ∧
      SeedWhpMemRep base c U w₀ n_max θ s.mem ∧
      FastMemRep base c U V w₀ n_max fs s.mem ∧
      OvermarsBucketStepBounds U n_max b fs

private theorem overmarsAfterActivate_preserves (n_max b : ℕ) (fs : FastState) :
    let fs0 := overmarsAfterActivate n_max b fs
    fs0.curEp = fs.curEp ∧ fs0.overmarsRole b = fs.overmarsRole b ∧
    fs0.liveRole b = fs.liveRole b ∧ fs0.bktCount b = fs.bktCount b ∧
    fs0.quotArr = fs.quotArr ∧ fs0.backPtr = fs.backPtr := by
  unfold overmarsAfterActivate
  split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem overmarsScanSteps_roles_and_ins (c U n_max : ℕ) (θ : SeedWhp c U n_max) (b : ℕ) :
    ∀ k (st : FastState),
      (overmarsScanSteps c U n_max θ b k st).liveRole b = st.liveRole b ∧
      (overmarsScanSteps c U n_max θ b k st).overmarsRole b = st.overmarsRole b ∧
      (overmarsScanSteps c U n_max θ b k st).overmarsInsCount b ≤ st.overmarsInsCount b + k := by
  intro k
  induction k with
  | zero => exact fun st => ⟨rfl, rfl, Nat.le_add_right _ _⟩
  | succ k ih =>
    intro st
    dsimp only [overmarsScanSteps]
    split <;> obtain ⟨r1, r2, r3⟩ := ih _ <;> refine ⟨r1, r2, ?_⟩ <;> dsimp only at r3
    · rw [Function.update_self] at r3
      omega
    · omega

/-- Pre-packed proof obligations for `realizes_overmarsStepGen`. -/
private theorem overmarsStep_realize_goals {w base b : ℕ} {wp : WhpParams} {s : Memory.State}
    (h : OvermarsStepPre w ((wp, base), b) s) :
    let actProg := overmarsActivateStageProg ((wp.1, base), b)
    let st := (Memory.spec 0).clientResult s actProg
    let s1 := (Memory.spec 0).clientState s actProg
    OvermarsActivateStagePre w ((wp.1, base), b) s ∧
    Fits w 1 ∧
    (st.1 = 1 →
      Fits w 16 ∧
      iterationSafe overmarsScanOneProg OvermarsScanOnePre w (((wp, base), st.2), b) 16 () s1 ∧
      BktMetaBucketEnv w st.2.1 b) := by
  obtain ⟨c, U, V, w₀, n_max, θ, fs, henv, rfl, hseed, hrep,
    ⟨hb, hce_or, _, hor, hcnt_le, hq_all, hbp_v, hscan16⟩⟩ := h
  obtain rfl := henv.2.2.1
  have hth := henv.2.2.2.1
  have hcp_eq : (mkWhpParams c U V w n_max).1 = mkWhpCoreParams c U V w n_max := by
    simp [mkWhpParams, Nat.not_lt.mpr hth]
  obtain ⟨hst_res, _, _, hst_step⟩ :=
    overmarsActivateStageProg_fastStep henv hb hor hseed hrep (s := s)
  dsimp only
  simp only [hcp_eq]
  refine ⟨⟨c, U, V, w, n_max, θ, fs, henv, rfl, hseed, hrep, hb, hor⟩,
    henv.fits_const (by decide), fun ha1 => ?_⟩
  rw [hst_res] at ha1 ⊢
  obtain ⟨hcur16, hins16, omMap0, hv0⟩ := hscan16 ha1
  obtain ⟨hce0, hor0, _, hcnt0, hq0, hbp0⟩ := overmarsAfterActivate_preserves n_max b fs
  refine ⟨henv.fits_const (by decide), ?_, ⟨c, U, V, w, n_max, base, henv, rfl, hb⟩⟩
  exact (overmarsScanLoopGenProg_spec henv hb 16 (overmarsAfterActivate n_max b fs) omMap0 _
    (hce0 ▸ hce_or) (hor0 ▸ hor) (hcnt0 ▸ hcnt_le) hcur16 hins16
    (fun i hi => hq0 ▸ hq_all i hi) (fun k hk => hbp0 ▸ hbp_v k (hcnt0 ▸ hk))
    hv0 hst_step.2.1 hst_step.2.2.1).1

theorem realizes_overmarsStepGen :
    Realizes .exact overmarsStepGenProg
      (WordEncoding.encode (α := (WhpParams × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      OvermarsStepPre
      (fun _ _ => 0) := by
  unfold overmarsStepGenProg
  realize [realizes_overmarsActivateStage, realizes_overmarsScanLoopGen,
    realizes_overmarsFinishSwapRt]
  · rcases d with ⟨⟨wp, base⟩, b⟩; exact (overmarsStep_realize_goals h).1
  · rcases d with ⟨⟨wp, base⟩, b⟩; exact (overmarsStep_realize_goals h).2.1
  · rcases d with ⟨⟨wp, base⟩, b⟩; exact ((overmarsStep_realize_goals h).2.2 hc).1
  · rcases d with ⟨⟨wp, base⟩, b⟩; exact ((overmarsStep_realize_goals h).2.2 hc).2.1
  · rcases d with ⟨⟨wp, base⟩, b⟩; exact ((overmarsStep_realize_goals h).2.2 hc).2.2

private theorem overmarsStep_eq (c U n_max : ℕ) (θ : SeedWhp c U n_max) (b : ℕ)
    (fs : FastState) :
    overmarsStep c U n_max θ b fs =
      let fs0 := overmarsAfterActivate n_max b fs
      if fs0.overmarsActive b = 1 then
        let fs1 := overmarsScanSteps c U n_max θ b 16 fs0
        if fs1.bktCount b ≤ fs1.overmarsCursor b then
          { fs1 with
            liveRole := Function.update fs1.liveRole b (fs1.overmarsRole b)
            overmarsRole := Function.update fs1.overmarsRole b (fs1.liveRole b)
            liveInsCount := Function.update fs1.liveInsCount b (fs1.overmarsInsCount b)
            overmarsActive := Function.update fs1.overmarsActive b 0
            overmarsCursor := Function.update fs1.overmarsCursor b 0
            overmarsInsCount := Function.update fs1.overmarsInsCount b 0 }
        else fs1
      else fs0 := by
  unfold overmarsStep overmarsAfterActivate
  rfl

theorem overmarsStepGenProg_fastStep {c U V w n_max base b : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hbnds : OvermarsBucketStepBounds U n_max b fs)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem) :
    let prog := overmarsStepGenProg ((mkWhpParams c U V w n_max, base), b)
    let s' := (Memory.spec 0).clientState s prog
    memoryCost prog s ≤ 32 * hashEvalCostWhp c + 39326 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    FastStateStep base c U V w n_max θ (overmarsStep c U n_max θ b fs) s s' := by
  have hth := henv.2.2.2.1
  have hwp1 : (mkWhpParams c U V w n_max).1 = mkWhpCoreParams c U V w n_max := by
    simp [mkWhpParams, Nat.not_lt.mpr hth]
  have hn4 := four_le_of_whpThreshold_le hth
  have h8L12_n : 8 * (slabScale n_max) ^ 12 ≤ n_max :=
    (Nat.mul_le_mul_right _ (by linarith [(large_bounds_lt_n_max hth).1])).trans
      (numBucketsWhp_mul_scale_pow12_le hth)
  rcases hbnds with ⟨hb, hce_or, hlr, hor, hcnt_le, hq_all, hbp_v, hscan16⟩
  obtain ⟨hst_res, hst_mc, hst_vp, hst_step⟩ :=
    overmarsActivateStageProg_fastStep henv hb hor hseed hrep (s := s)
  have hst := StepSpec.of_le ⟨hst_mc, hst_vp, hst_step⟩
  unfold overmarsStepGenProg
  rw [overmarsStep_eq]
  generalize hk16_eq : (16 : ℕ) = k16
  have hk16 : k16 ≤ 16 := hk16_eq ▸ le_rfl
  clear hk16_eq
  dsimp only
  simp only [hwp1]
  by_cases ha1 : (overmarsAfterActivate n_max b fs).overmarsActive b = 1
  · rw [ite_eq_left ha1]
    obtain ⟨hcur16, hins16, omMap0, hv0⟩ := hscan16 ha1
    obtain ⟨hce0, hor0, hlr0, hcnt0, hq0, hbp0⟩ := overmarsAfterActivate_preserves n_max b fs
    obtain ⟨_, hsl_mc, hsl_vp, hsl_step⟩ :=
      overmarsScanLoopGenProg_spec henv hb k16 (overmarsAfterActivate n_max b fs) omMap0 _
        (hce0 ▸ hce_or) (hor0 ▸ hor) (hcnt0 ▸ hcnt_le)
        (by omega) (by omega) (fun i hi => hq0 ▸ hq_all i hi)
        (fun k' hk' => hbp0 ▸ hbp_v k' (hcnt0 ▸ hk'))
        hv0 hst.step.2.1 hst.step.2.2.1
    obtain ⟨r1, r2, r3⟩ :=
      overmarsScanSteps_roles_and_ins c U n_max θ b k16 (overmarsAfterActivate n_max b fs)
    have hfs := overmarsFinishSwapRtProg_fastStep henv hb (by rw [r1]; omega)
      (by rw [r2]; omega) (by omega) hsl_step.2.1 hsl_step.2.2.1
    exact StepSpec.toAnd_le (hst.bind (by
      rw [hst_res]
      exact StepSpec.if_pos ha1 <|
        (StepSpec.of_le ⟨hsl_mc, hsl_vp, hsl_step⟩).bind (.of_le hfs))) (by
        have hfs1 := hfs.1
        dsimp only [mkOvermarsRt] at hsl_mc hfs1 ⊢
        have := Nat.mul_le_mul_right (2 * hashEvalCostWhp c + 2454) hk16
        omega)
  · rw [ite_eq_right ha1]
    exact StepSpec.toAnd_le (hst.bind (by
      rw [hst_res]
      exact StepSpec.if_neg ha1 <| .pure hst.step.2.1 hst.step.2.2.1 ())) (by omega)

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
