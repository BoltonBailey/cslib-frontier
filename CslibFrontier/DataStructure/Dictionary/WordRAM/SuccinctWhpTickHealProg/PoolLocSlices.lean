/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpTickHealProg.HealRt
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctStepSpec
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.Internal
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpPermHealProg.LocState
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpPermHealProg.ScanBucket
import CslibFrontier.Tactic.Realize

/-!
# Pool Ownership, Free-Stack, `locState`, and Slice-Reset Loops for `csrToFastGenProg`

This internal module implements Phases D1, D2, D3, and E1 of `csrToFastGenProg`:
* **`fillPoolOwnerLoopProg`** (Phase D1): populates `offPoolOwner[poolIdx]` via
  `scanBucketLoopProg` over `offBktMeta[2 * x]`.
* **`fillFreeStackLoopProg`** (Phase D2): populates `offPoolFreeStack[j]` with unallocated backyard
  indices `totalBack + j`.
* **`fillLocStateOuterLoopProg`** (Phase D3): initializes per-bucket 2-bit `offLocState` entries to
  `1` on `[0, cnt)` and `0` on `[cnt, totalLoc)`.
* **`resetAllSlicesLoopProg`** (Phase E1): resets all `3 * M` SWAR B+-tree slices to
  `zeroBTreeSlice` while preserving odd `offBktMeta` entries.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.fillPoolOwnerLoopProg`,
  `fillFreeStackLoopProg`, `fillLocStateOuterLoopProg`, `resetAllSlicesLoopProg`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_fillPoolOwnerLoop`,
  `fillPoolOwnerLoop_safe`, `fillPoolOwnerLoop_spec`.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_fillFreeStackLoop`,
  `fillFreeStackLoop_safe`, `fillFreeStackLoop_spec`.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_fillLocStateOuterLoop`,
  `fillLocStateOuterLoop_safe`, `fillLocStateOuterLoop_spec`.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_resetAllSlicesLoop`,
  `resetAllSlicesLoop_safe`, `resetAllSlicesLoop_spec`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.StateTransitionSpec (clientState_bind clientResult_bind)
open Cslib.DataStructure.WordRAM
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

/-! ## Phase D1: `fillPoolOwnerLoopProg` (populate `offPoolOwner[poolIdx]`) -/

/-- Single pool-slot step of `fillPoolOwnerLoopProg`. -/
@[irreducible] def fillPoolOwnerStepProg : (HealRt × ℕ) × ℕ → Memory.Prog ℕ
  | ((rt, tb_in), pid_in) => do
    let totalBack ← pure tb_in
    let poolIdx ← pure pid_in
    let zero_v ← pure 0
    let one_v ← pure 1
    let two_v ← pure 2
    let p1 ← pure (poolIdx + one_v)
    if poolIdx < totalBack then
      let sb ← scanBucketLoopProg
        (((((hlBase rt, hlOffBm rt), (hlGBits rt, hlW rt)), (two_v, poolIdx)), (zero_v, zero_v)),
         hlM rt)
      let b ← pure sb.2
      if b < hlM rt then
        let idxBm ← pure (2 * b)
        let bp_b ← readPackedGenProg (((hlBase rt, hlOffBm rt), (hlGBits rt, hlW rt)), idxBm)
        if bp_b ≤ poolIdx then
          let k ← pure (poolIdx - bp_b)
          if k < hlCB rt then
            let enc ← pure (b * hlCB rt + k)
            writePackedGenProg ((((hlBase rt, hlOffPo rt), (hlGBits rt, hlW rt)), poolIdx), enc)
            pure p1
          else
            writePackedGenProg
              ((((hlBase rt, hlOffPo rt), (hlGBits rt, hlW rt)), poolIdx), zero_v)
            pure p1
        else
          writePackedGenProg ((((hlBase rt, hlOffPo rt), (hlGBits rt, hlW rt)), poolIdx), zero_v)
          pure p1
      else
        writePackedGenProg ((((hlBase rt, hlOffPo rt), (hlGBits rt, hlW rt)), poolIdx), zero_v)
        pure p1
    else
      writePackedGenProg ((((hlBase rt, hlOffPo rt), (hlGBits rt, hlW rt)), poolIdx), zero_v)
      pure p1

private theorem memoryCost_fillPoolOwnerStep_pos (d : (HealRt × ℕ) × ℕ) (s : Memory.State) :
    0 < memoryCost (fillPoolOwnerStepProg d) s := by
  rcases d with ⟨⟨rt, tb⟩, pid⟩
  unfold fillPoolOwnerStepProg
  simp only [pure_bind]
  repeat (any_goals first | split_ifs | simp only [memoryCost_bind', memoryCost_writePackedGen])
  all_goals omega

/-- Precondition for `fillPoolOwnerStepProg`. -/
@[expose] def FillPoolOwnerPre (w : ℕ) : (HealRt × ℕ) × ℕ → Memory.State → Prop
  | ((rt, _totalBack), p), _s => HealRtEnvGen w rt ∧ p < hlPoolSize rt

private theorem realizes_fillPoolOwnerStep :
    Realizes .exact fillPoolOwnerStepProg
      (WordEncoding.encode (α := (HealRt × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      FillPoolOwnerPre
      (fun _ _ => 0) := by
  unfold fillPoolOwnerStepProg
  realize [realizes_scanBucketLoop, realizes_readPackedGen, realizes_writePackedGen]
    cases ⟨⟨rt, totalBack⟩, poolIdx⟩
  all_goals (
    obtain ⟨⟨c, U, V, w₀, n_max, henv, heq_rt⟩, hp_lt⟩ := h
    obtain rfl := henv.2.2.1
    generalize hlBase rt = base at henv heq_rt
    subst heq_rt
    obtain ⟨_, h16M, hMcb, hps_le, _, _, _, hgk⟩ := hl_bounds henv
    obtain ⟨hsb_sf, hsb_st, _, _⟩ :=
      scanBucketLoop_invariant (target := poolIdx) henv (Or.inr ⟨rfl, rfl⟩) (s := s)
    dsimp only [mkHealRt, hlBase, hlW, hlM, hlCB, hlPoolSize, hlGBits, hlOffBm, hlOffPo] at *
    simp only [hsb_st] at *
    first
    | exact henv.fits_const (by decide)
    | omega
    | exact henv.fits_of_le_n_max (by omega)
    | exact henv.fits_of_le_n_max
        ((mul_add_lt_mul_bound (by assumption) (by assumption)).le.trans hMcb)
    | exact to_true_exists (henv.bktMeta_safe (idx := 2 * _) (by omega))
    | exact henv.packed_safe_true hgk hp_lt
        (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.2.2.2.2.2.1)

/-- Loop populating `offPoolOwner`. -/
@[irreducible] def fillPoolOwnerLoopProg :
    ((HealRt × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | ((cfg, p₀), rem) => iterate fillPoolOwnerStepProg cfg rem p₀

/-- `Realizes .exact` certificate for `fillPoolOwnerLoopProg`. -/
theorem realizes_fillPoolOwnerLoop :
    Realizes .exact fillPoolOwnerLoopProg
      (WordEncoding.encode (α := ((HealRt × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w ((cfg, p₀), rem) s =>
        iterationSafe fillPoolOwnerStepProg FillPoolOwnerPre w cfg rem p₀ s)
      (fun _ _ => 0) := by
  unfold fillPoolOwnerLoopProg
  exact Realizes.iterate₀ (WordEncoding.encode (α := HealRt × ℕ)) (WordEncoding.encode (α := ℕ))
    realizes_fillPoolOwnerStep memoryCost_fillPoolOwnerStep_pos

/-- Loop-safety invariant for `fillPoolOwnerLoopProg`. -/
theorem fillPoolOwnerLoop_safe {c U V w n_max base totalBack : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) :
    let rt := mkHealRt c U V w n_max base
    ∀ rem p₀ (s : Memory.State),
      p₀ + rem ≤ poolSizeWhp n_max →
      iterationSafe fillPoolOwnerStepProg FillPoolOwnerPre w (rt, totalBack) rem p₀ s :=
  iterationSafe_of_stateless_step fillPoolOwnerStepProg FillPoolOwnerPre
    (fun _ hp _ => ⟨⟨c, U, V, w, n_max, henv, rfl⟩, hp⟩)
    (fun _ _ _ => by
      unfold fillPoolOwnerStepProg
      simp only [pure_bind]
      repeat (first | split_ifs | rw [clientResult_bind])
      all_goals rfl)

/-- Exact memory specification of `fillPoolOwnerLoopProg`. -/
theorem fillPoolOwnerLoop_spec {c U V w n_max base : ℕ} {fbStart : ℕ → ℕ}
    {s₀ : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hback_cb : ∀ b < numBucketsWhp n_max,
      (fbStart (b + 1) - fbStart b) - capFrontWhp n_max < capBackWhp n_max)
    (hbp_mem : ∀ x ≤ numBucketsWhp n_max,
      readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s₀.mem (2 * x) =
        buildBackPrefix (numBucketsWhp n_max) (capFrontWhp n_max) fbStart x) :
    let rt := mkHealRt c U V w n_max base
    let M := numBucketsWhp n_max
    let cf := capFrontWhp n_max
    let cb := capBackWhp n_max
    let bp := buildBackPrefix M cf fbStart
    let findOwner : ℕ → ℕ := fun poolIdx =>
      let b := csrBucketOfIdx bp poolIdx M
      let k := poolIdx - bp b
      if poolIdx < bp M then b * cb + k else 0
    ∀ rem p₀ (s : Memory.State),
      p₀ + rem ≤ poolSizeWhp n_max →
      (∀ idx < p₀,
        readPacked (base + offPoolOwner c U V w n_max) (globalPtrBits n_max) w s.mem idx =
          findOwner idx) →
      (∀ a, (a < base + offPoolOwner c U V w n_max ∨ base + offBtMeta c U V w n_max ≤ a) →
        s.mem a = s₀.mem a) →
      let prog := fillPoolOwnerLoopProg (((rt, bp M), p₀), rem)
      let s' := (Memory.spec 0).clientState s prog
      s'.frontier = s.frontier ∧
      ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
      (∀ idx < p₀ + rem,
        readPacked (base + offPoolOwner c U V w n_max) (globalPtrBits n_max) w s'.mem idx =
          findOwner idx) ∧
      (∀ a, (a < base + offPoolOwner c U V w n_max ∨ base + offBtMeta c U V w n_max ≤ a) →
        s'.mem a = s₀.mem a) := by
  intro rt M cf cb bp findOwner rem p₀ s hle hprev hout
  have hw := henv.2.1
  have hch := largeOffsetChain c U V w n_max
  obtain ⟨_, _, hMcb, _, _, _, _, hgk⟩ := hl_bounds henv
  obtain ⟨hbm_b, -, -, -⟩ := WhpLargeEnv.bktMeta_fbStart_seg c U V w n_max base
  have hpo_b := seg_add_le (base := base) (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.2.2.2.2.2.1
  obtain ⟨hbp0, hbp_adj, _, _⟩ := backPrefix_spec M cf fbStart
  unfold fillPoolOwnerLoopProg
  obtain ⟨-, hvp, hp_eq, hprev', hout', hfr'⟩ := validProg_iterate_of_inv (w := w)
    (F := base + largeSpaceWhp c U V w n_max) (body := fillPoolOwnerStepProg) (d := (rt, bp M))
    (n := rem) (safe := fun _ _ _ => True) (a := p₀) (s := s)
    (fun k p t => p = p₀ + k ∧
      (∀ idx < p, readPacked (base + offPoolOwner c U V w n_max) (globalPtrBits n_max) w t.mem idx =
        findOwner idx) ∧
      (∀ a, (a < base + offPoolOwner c U V w n_max ∨ base + offBtMeta c U V w n_max ≤ a) →
        t.mem a = s₀.mem a) ∧ t.frontier = s.frontier)
    (fun k hk p t ⟨hp, hprev, hout, hfr⟩ => by
      have hp_lt : p < poolSizeWhp n_max := by omega
      have hM_pos : 0 < M := Nat.two_pow_pos _
      have hbp_s (x : ℕ) (hx : x ≤ M) :
          readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w t.mem (2 * x) =
            bp x :=
        (readPacked_congr hw (hidx := show 2 * x < 16 * numBucketsWhp n_max by omega)
          (fun a ⟨_, ha2⟩ => hout a (Or.inl (by omega)))).trans (hbp_mem x hx)
      have hbk_spec (hlt : p < bp M) : csrBucketOfIdx bp p M < M ∧ bp (csrBucketOfIdx bp p M) ≤ p ∧
          p - bp (csrBucketOfIdx bp p M) < cb := by
        obtain ⟨hb_i, hlo_i, _⟩ := csrBucketOfIdx_spec hbp0
          (fun b hb => le_of_le_of_eq (Nat.le_add_right _ _) (hbp_adj b hb).symm) M le_rfl p hlt
        have := hbp_adj _ hb_i
        have := hback_cb _ hb_i
        dsimp only [bp, cf, cb] at *
        exact ⟨hb_i, hlo_i, by omega⟩
      have hs1 : StepSpec w (base + largeSpaceWhp c U V w n_max) t
          (fillPoolOwnerStepProg ((rt, bp M), p))
          { mem := writePacked (base + offPoolOwner c U V w n_max) (globalPtrBits n_max) w t.mem
              p (findOwner p), frontier := t.frontier } (p + 1) := by
        unfold fillPoolOwnerStepProg
        simp only [rt, mkHealRt, hlBase, hlW, hlM, hlCB, hlGBits, hlOffBm, hlOffPo, pure_bind,
          findOwner]
        split_ifs with hlt
        · obtain ⟨_, hsb_st, hsb_res, hsb_vp⟩ :=
            scanBucketLoop_invariant (target := p) henv (Or.inr ⟨rfl, rfl⟩) (s := t)
          obtain ⟨hb_i, hlo_i, hk_cb⟩ := hbk_spec hlt
          refine StepSpec.bind
            ⟨hsb_st, hsb_res.trans (by rw [csrBucketOfIdx_congr hbp_s]), hsb_vp⟩ ?_
          simp only [show csrBucketOfIdx bp p M < numBucketsWhp n_max from hb_i, ↓reduceIte]
          refine (StepSpec.readPackedGen_eq hw (by omega) hbm_b (hbp_s _ hb_i.le)).bind ?_
          simp only [hlo_i, show _ < capBackWhp n_max from hk_cb, ↓reduceIte]
          exact (StepSpec.writePackedGen hw hgk hp_lt hpo_b).bind (StepSpec.pure _ _)
        · exact (StepSpec.writePackedGen hw hgk hp_lt hpo_b).bind (StepSpec.pure _ _)
      rw [hs1.state_eq, hs1.result_eq]
      refine ⟨trivial, hs1.valid, by omega, fun idx hidx => ?_,
        fun a ha => (writePacked_outside hw _ hp_lt _ (by omega)).trans (hout a ha), hfr⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | rfl
      · exact (readPacked_writePacked_of_ne hw _ (by omega) _).trans (hprev idx hlt)
      · exact readPacked_writePacked_self _ _ _ _ _ (by
          dsimp only [findOwner]
          split_ifs with hlt
          · exact lt_two_pow_globalPtrBits_of_le_n_max
              ((mul_add_lt_mul_bound (hbk_spec hlt).1 (hbk_spec hlt).2.2).le.trans hMcb)
          · exact Nat.two_pow_pos _))
    ⟨rfl, hprev, hout, rfl⟩
  exact ⟨hfr', hvp, fun idx hidx => hprev' idx (by omega), hout'⟩

/-! ## Phase D2: `fillFreeStackLoopProg` (populate `offPoolFreeStack[j]`) -/

/-- Single stack-slot step of `fillFreeStackLoopProg`. -/
@[irreducible] def fillFreeStackStepProg :
    (HealRt × (ℕ × ℕ)) × ℕ → Memory.Prog ℕ
  | ((rt, (tb_in, ft_in)), j_in) => do
    let totalBack ← pure tb_in
    let freeTop ← pure ft_in
    let j ← pure j_in
    let zero_v ← pure 0
    let one_v ← pure 1
    let j1 ← pure (j + one_v)
    if j < freeTop then
      if totalBack ≤ hlNMax rt then
        let remN ← pure (hlNMax rt - totalBack)
        if j ≤ remN then
          let v ← pure (totalBack + j)
          writePackedGenProg ((((hlBase rt, hlOffPs rt), (hlGBits rt, hlW rt)), j), v)
          pure j1
        else
          writePackedGenProg ((((hlBase rt, hlOffPs rt), (hlGBits rt, hlW rt)), j), zero_v)
          pure j1
      else
        writePackedGenProg ((((hlBase rt, hlOffPs rt), (hlGBits rt, hlW rt)), j), zero_v)
        pure j1
    else
      writePackedGenProg ((((hlBase rt, hlOffPs rt), (hlGBits rt, hlW rt)), j), zero_v)
      pure j1

private theorem memoryCost_fillFreeStackStep_pos
    (d : (HealRt × (ℕ × ℕ)) × ℕ) (s : Memory.State) :
    0 < memoryCost (fillFreeStackStepProg d) s := by
  rcases d with ⟨⟨rt, tb, ft⟩, j⟩
  unfold fillFreeStackStepProg
  simp only [pure_bind, ← PFunctor.FreeM.bind_eq_bind]
  split_ifs <;> simp only [memoryCost_bind, memoryCost_writePackedGen] <;> omega

/-- Precondition for `fillFreeStackStepProg`. -/
@[expose] def FillFreeStackPre (w : ℕ) : (HealRt × (ℕ × ℕ)) × ℕ → Memory.State → Prop
  | ((rt, _bounds), j), _s => HealRtEnvGen w rt ∧ j < hlPoolSize rt

private theorem realizes_fillFreeStackStep :
    Realizes .exact fillFreeStackStepProg
      (WordEncoding.encode (α := (HealRt × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ))
      FillFreeStackPre
      (fun _ _ => 0) := by
  unfold fillFreeStackStepProg
  realize [realizes_writePackedGen] cases ⟨⟨rt, tb, ft⟩, j⟩
  all_goals (
    obtain ⟨⟨c, U, V, w₀, n_max, henv, heq_rt⟩, hj_lt⟩ := h
    obtain rfl := henv.2.2.1
    generalize hlBase rt = base at henv heq_rt
    subst heq_rt
    obtain ⟨_, _, _, hps_le, _, _, _, hgk⟩ := hl_bounds henv
    dsimp only [mkHealRt, hlBase, hlW, hlNMax, hlPoolSize, hlGBits, hlOffPs] at *
    first
    | exact henv.fits_const (by decide)
    | omega
    | exact henv.fits_of_le_n_max (by omega)
    | exact henv.packed_safe_of_le hgk hj_lt (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.2.2.2.2.1)

/-- Loop populating `offPoolFreeStack`. -/
@[irreducible] def fillFreeStackLoopProg :
    ((HealRt × (ℕ × ℕ)) × ℕ) × ℕ → Memory.Prog ℕ
  | ((cfg, j₀), rem) => iterate fillFreeStackStepProg cfg rem j₀

/-- `Realizes .exact` certificate for `fillFreeStackLoopProg`. -/
theorem realizes_fillFreeStackLoop :
    Realizes .exact fillFreeStackLoopProg
      (WordEncoding.encode (α := ((HealRt × (ℕ × ℕ)) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w ((cfg, j₀), rem) s =>
        iterationSafe fillFreeStackStepProg FillFreeStackPre w cfg rem j₀ s)
      (fun _ _ => 0) := by
  unfold fillFreeStackLoopProg
  exact Realizes.iterate₀ (WordEncoding.encode (α := HealRt × (ℕ × ℕ)))
    (WordEncoding.encode (α := ℕ)) realizes_fillFreeStackStep memoryCost_fillFreeStackStep_pos

/-- Loop-safety invariant for `fillFreeStackLoopProg`. -/
theorem fillFreeStackLoop_safe {c U V w n_max base tb ft : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) :
    let rt := mkHealRt c U V w n_max base
    ∀ rem j₀ (s : Memory.State),
      j₀ + rem ≤ poolSizeWhp n_max →
      iterationSafe fillFreeStackStepProg FillFreeStackPre w (rt, (tb, ft)) rem j₀ s :=
  iterationSafe_of_stateless_step fillFreeStackStepProg FillFreeStackPre
    (fun _ hj _ => ⟨⟨c, U, V, w, n_max, henv, rfl⟩, hj⟩)
    (fun _ _ _ => by
      unfold fillFreeStackStepProg
      simp only [pure_bind]
      split_ifs <;> simp only [clientResult_bind, StateTransitionSpec.clientResult_pure])

/-- Exact memory specification of `fillFreeStackLoopProg`. -/
theorem fillFreeStackLoop_spec {c U V w n_max base totalBack : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base)
    (htb_le : totalBack ≤ poolSizeWhp n_max) :
    let rt := mkHealRt c U V w n_max base
    let ps := poolSizeWhp n_max
    let freeTop := ps - totalBack
    ∀ rem j₀ (s : Memory.State),
      j₀ + rem ≤ ps →
      (∀ idx < j₀,
        readPacked (base + offPoolFreeStack c U V w n_max) (globalPtrBits n_max) w s.mem idx =
          if idx < freeTop then totalBack + idx else 0) →
      let prog := fillFreeStackLoopProg (((rt, (totalBack, freeTop)), j₀), rem)
      let s' := (Memory.spec 0).clientState s prog
      s'.frontier = s.frontier ∧
      ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
      (∀ idx < j₀ + rem,
        readPacked (base + offPoolFreeStack c U V w n_max) (globalPtrBits n_max) w s'.mem idx =
          if idx < freeTop then totalBack + idx else 0) ∧
      (∀ a, (a < base + offPoolFreeStack c U V w n_max ∨
          base + offPoolOwner c U V w n_max ≤ a) → s'.mem a = s.mem a) := by
  intro rt ps freeTop rem j₀ s hle hprev
  have hw := henv.2.1
  have hch := largeOffsetChain c U V w n_max
  obtain ⟨_, _, _, hps_le, _, _, _, hgk⟩ := hl_bounds henv
  have hps_b := seg_add_le (base := base) (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.2.2.2.2.1
  unfold fillFreeStackLoopProg
  obtain ⟨-, hvp, hj_eq, hprev', hout', hfr'⟩ := validProg_iterate_of_inv (w := w)
    (F := base + largeSpaceWhp c U V w n_max) (body := fillFreeStackStepProg)
    (d := (rt, (totalBack, freeTop))) (n := rem) (safe := fun _ _ _ => True) (a := j₀) (s := s)
    (fun k j t => j = j₀ + k ∧
      (∀ idx < j, readPacked (base + offPoolFreeStack c U V w n_max) (globalPtrBits n_max) w t.mem
        idx = if idx < freeTop then totalBack + idx else 0) ∧
      (∀ a, (a < base + offPoolFreeStack c U V w n_max ∨ base + offPoolOwner c U V w n_max ≤ a) →
        t.mem a = s.mem a) ∧ t.frontier = s.frontier)
    (fun k hk j t ⟨hj, hprev, hout, hfr⟩ => by
      have hj_lt : j < ps := by omega
      have hs1 : StepSpec w (base + largeSpaceWhp c U V w n_max) t
          (fillFreeStackStepProg ((rt, (totalBack, freeTop)), j))
          { mem := writePacked (base + offPoolFreeStack c U V w n_max) (globalPtrBits n_max) w t.mem
              j (if j < freeTop then totalBack + j else 0), frontier := t.frontier } (j + 1) := by
        unfold fillFreeStackStepProg
        simp only [rt, mkHealRt, hlBase, hlW, hlNMax, hlGBits, hlOffPs, pure_bind]
        split_ifs <;> first | omega |
          exact (StepSpec.writePackedGen hw hgk hj_lt hps_b).bind (StepSpec.pure _ _)
      rw [hs1.state_eq, hs1.result_eq]
      refine ⟨trivial, hs1.valid, by omega, fun idx hidx => ?_,
        fun a ha => (writePacked_outside hw _ (show j < poolSizeWhp n_max from hj_lt) _
          (by omega)).trans (hout a ha), hfr⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | rfl
      · exact (readPacked_writePacked_of_ne hw _ (by omega) _).trans (hprev idx hlt)
      · exact readPacked_writePacked_self _ _ _ _ _ (by
          split_ifs <;> exact lt_two_pow_globalPtrBits_of_le_n_max (by omega)))
    ⟨rfl, hprev, fun _ _ => rfl, rfl⟩
  exact ⟨hfr', hvp, fun idx hidx => hprev' idx (by omega), hout'⟩

/-! ## Phase D3: `fillLocStateOuterLoopProg` (populate `offLocState`) -/

@[irreducible] private def fillLocStateInnerBodyProg :
    ((HealRt × (ℕ × ℕ)) × ℕ) × Unit → Memory.Prog Unit
  | (((rt, (b_in, cnt_in)), loc_in), ()) => do
    let _ ← Memory.read (hlBase rt)
    let b ← pure b_in
    let cnt ← pure cnt_in
    let loc ← pure loc_in
    let zero_v ← pure 0
    let one_v ← pure 1
    if loc < cnt then
      writeLocStateGenProg
        ((((hlBase rt, hlOffLs rt), (hlTotalLoc rt, hlW rt)), (b, loc)), one_v)
    else
      writeLocStateGenProg
        ((((hlBase rt, hlOffLs rt), (hlTotalLoc rt, hlW rt)), (b, loc)), zero_v)

private theorem memoryCost_fillLocStateInnerBody_pos
    (d : ((HealRt × (ℕ × ℕ)) × ℕ) × Unit) (s : Memory.State) :
    1 ≤ memoryCost (fillLocStateInnerBodyProg d) s := by
  rcases d with ⟨⟨⟨rt, b, cnt⟩, loc⟩, ⟨⟩⟩
  unfold fillLocStateInnerBodyProg
  simp only [pure_bind, ← PFunctor.FreeM.bind_eq_bind, memoryCost_bind]
  exact Nat.le_add_right 1 _

private def FillLocStateInnerPre (w : ℕ)
    (d : ((HealRt × (ℕ × ℕ)) × ℕ) × Unit) (_s : Memory.State) : Prop :=
  HealRtEnvGen w d.1.1.1 ∧ d.1.1.2.1 < hlM d.1.1.1 ∧ d.1.2 < hlTotalLoc d.1.1.1

private theorem realizes_fillLocStateInnerBody :
    Realizes .exact fillLocStateInnerBodyProg
      (WordEncoding.encode (α := ((HealRt × (ℕ × ℕ)) × ℕ) × Unit))
      (WordEncoding.encode (α := Unit))
      FillLocStateInnerPre
      (fun _ _ => 0) := by
  unfold fillLocStateInnerBodyProg
  realize [realizes_writeLocStateGen] cases ⟨⟨⟨rt, b, cnt⟩, loc⟩, ⟨⟩⟩
  all_goals (
    obtain ⟨⟨c, U, V, w₀, n_max, henv, heq_rt⟩, hb_lt, hloc_lt⟩ := h
    obtain rfl := henv.2.2.1
    generalize hlBase rt = base at henv heq_rt
    subst heq_rt
    obtain ⟨_, _, _, _, h2T, _, hw3, _⟩ := hl_bounds henv
    dsimp only [mkHealRt, hlBase, hlW, hlM, hlTotalLoc, hlOffLs] at *
    first
    | exact henv.fits_const (by decide)
    | exact ⟨numBucketsWhp n_max, rfl, hw3, h2T.trans (henv.fits_of_le_n_max le_rfl), hb_lt,
        hloc_lt, henv.fits_largeSpace.of_le
          (seg_add_le (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.1)⟩)

private theorem fillLocStateInnerLoop_spec {c U V w n_max base b cnt : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hb : b < numBucketsWhp n_max) (s : Memory.State) :
    let rt := mkHealRt c U V w n_max base
    let M := numBucketsWhp n_max
    let totalLoc := totalLocalCoordsWhp n_max
    let prog := forRangeFoldProg fillLocStateInnerBodyProg (rt, (b, cnt)) totalLoc ()
    let s' := (Memory.spec 0).clientState s prog
    s'.frontier = s.frontier ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    (∀ loc < totalLoc,
      readPacked (base + offLocState c U V w n_max) 2 w s'.mem (b * totalLoc + loc) =
        if loc < cnt then 1 else 0) ∧
    (∀ b' < M, b' ≠ b → ∀ loc < totalLoc,
      readPacked (base + offLocState c U V w n_max) 2 w s'.mem (b' * totalLoc + loc) =
        readPacked (base + offLocState c U V w n_max) 2 w s.mem (b' * totalLoc + loc)) ∧
    (∀ a, (a < base + offLocState c U V w n_max ∨ base + offBktMeta c U V w n_max ≤ a) →
      s'.mem a = s.mem a) := by
  intro rt M totalLoc
  have hw := henv.2.1
  have hch := largeOffsetChain c U V w n_max
  have hbase_lt : base < base + largeSpaceWhp c U V w n_max :=
    Nat.lt_add_of_pos_right
      (lt_of_lt_of_le (by decide) (headerWords_le_largeSpaceWhp c U V w n_max))
  obtain ⟨-, hvp, hprev', hoth', hout', hfr'⟩ := validProg_forRangeFold_of_inv (w := w)
    (safe := fun _ _ _ => True) (F := base + largeSpaceWhp c U V w n_max)
    (body := fillLocStateInnerBodyProg) (env := (rt, (b, cnt))) (n := totalLoc) (init := ())
      (s := s)
    (fun k _ t => (∀ loc < k, readPacked (base + offLocState c U V w n_max) 2 w t.mem
        (b * totalLoc + loc) = if loc < cnt then 1 else 0) ∧
      (∀ b' < M, b' ≠ b → ∀ loc < totalLoc, readPacked (base + offLocState c U V w n_max) 2 w t.mem
        (b' * totalLoc + loc) = readPacked (base + offLocState c U V w n_max) 2 w s.mem
        (b' * totalLoc + loc)) ∧
      (∀ a, (a < base + offLocState c U V w n_max ∨ base + offBktMeta c U V w n_max ≤ a) →
        t.mem a = s.mem a) ∧ t.frontier = s.frontier)
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ _ => rfl, fun _ _ => rfl, rfl⟩
    fun l hl_lt _ t ⟨hprev, hoth, hout, hfr⟩ => by
      have hidx := mul_add_lt_mul_bound hb hl_lt
      obtain ⟨hwl_st, _, hwl_vp⟩ := writeLocStateGenProg_spec (b := b) (loc := l)
        (val := if l < cnt then 1 else 0) henv hb hl_lt (s := t)
      have hs1 : StepSpec w (base + largeSpaceWhp c U V w n_max) t
          (fillLocStateInnerBodyProg (((rt, (b, cnt)), l), ()))
          { mem := writePacked (base + offLocState c U V w n_max) 2 w t.mem (b * totalLoc + l)
              (if l < cnt then 1 else 0), frontier := t.frontier } () := by
        unfold fillLocStateInnerBodyProg
        simp only [rt, mkHealRt, hlBase, hlW, hlTotalLoc, hlOffLs, pure_bind]
        refine (StepSpec.read hbase_lt).bind ?_
        split_ifs with hlc <;> simpa only [hlc, ↓reduceIte] using StepSpec.mk hwl_st rfl hwl_vp
      rw [hs1.state_eq]
      refine ⟨trivial, hs1.valid, fun loc hloc => ?_, fun b' hb' hne loc hloc => ?_, fun a ha => ?_,
        hfr⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hloc with hlt | rfl
        · exact (readPacked_writePacked_of_ne hw _ (by omega) _).trans (hprev loc hlt)
        · exact readPacked_writePacked_self _ _ _ _ _ (by split_ifs <;> decide)
      · exact (readPacked_writePacked_of_ne hw _ (fun heq => by
          rcases lt_or_gt_of_ne hne with h | h <;>
            have := le_of_eq_of_le (Nat.succ_mul _ _).symm (Nat.mul_le_mul_right totalLoc h) <;>
            omega) _).trans (hoth b' hb' hne loc hloc)
      · exact (writePacked_outside hw _ (show b * totalLocalCoordsWhp n_max + l <
          numBucketsWhp n_max * totalLocalCoordsWhp n_max from hidx) _ (by omega)).trans (hout a ha)
  exact ⟨hfr', hvp, hprev', hoth', hout'⟩

/-- Single bucket step of `fillLocStateOuterLoopProg`. -/
@[irreducible] def fillLocStateOuterStepProg : HealRt × ℕ → Memory.Prog ℕ
  | (rt, b_in) => do
    let b ← pure b_in
    let zero_v ← pure 0
    let one_v ← pure 1
    let b1 ← pure (b + one_v)
    let lo ← readPackedGenProg (((hlBase rt, hlOffFb rt), (hlGBits rt, hlW rt)), b)
    let hi ← readPackedGenProg (((hlBase rt, hlOffFb rt), (hlGBits rt, hlW rt)), b1)
    if lo ≤ hi then
      let cnt ← pure (hi - lo)
      forRangeFoldProg fillLocStateInnerBodyProg (rt, (b, cnt)) (hlTotalLoc rt) ()
      pure b1
    else
      forRangeFoldProg fillLocStateInnerBodyProg (rt, (b, zero_v)) (hlTotalLoc rt) ()
      pure b1

private theorem memoryCost_fillLocStateOuterStep_pos (d : HealRt × ℕ) (s : Memory.State) :
    0 < memoryCost (fillLocStateOuterStepProg d) s := by
  rcases d with ⟨rt, b⟩
  unfold fillLocStateOuterStepProg
  simp only [pure_bind, memoryCost_bind', memoryCost_readPackedGen]
  omega

private theorem realizes_fillLocStateOuterStep :
    Realizes .exact fillLocStateOuterStepProg
      (WordEncoding.encode (α := HealRt × ℕ))
      (WordEncoding.encode (α := ℕ))
      HealBktStepPre
      (fun _ _ => 0) := by
  unfold fillLocStateOuterStepProg
  realize [realizes_readPackedGen,
    realizes_forRangeFoldProg realizes_fillLocStateInnerBody memoryCost_fillLocStateInnerBody_pos]
    cases ⟨rt, b⟩
  all_goals (
    obtain ⟨⟨c, U, V, w₀, n_max, henv, heq_rt⟩, hb_lt⟩ := h
    obtain rfl := henv.2.2.1
    generalize hlBase rt = base at henv heq_rt
    subst heq_rt
    obtain ⟨hM_lt, _, _, _, _, _, _, hgk⟩ := hl_bounds henv
    have hseg := (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.2.2.1
    dsimp only [mkHealRt, hlBase, hlW, hlM, hlTotalLoc, hlGBits, hlOffFb] at *
    try simp only [clientState_readPackedGen] at *
    first
    | exact henv.fits_const (by decide)
    | omega
    | exact henv.fits_of_le_n_max (by omega)
    | exact henv.packed_safe_true hgk (idx := b) (by omega) hseg
    | exact henv.packed_safe_true hgk (idx := b + 1) (by omega) hseg
    | exact forRangeFoldSafe_of_inv (fun _ _ _ => True) trivial fun _ hk _ _ _ =>
        ⟨⟨⟨c, U, V, w, n_max, henv, rfl⟩, hb_lt, hk⟩, trivial⟩)

/-- Outer bucket loop populating `offLocState`. -/
@[irreducible] def fillLocStateOuterLoopProg : (HealRt × ℕ) × ℕ → Memory.Prog ℕ
  | ((rt, b₀), rem) => iterate fillLocStateOuterStepProg rt rem b₀

/-- `Realizes .exact` certificate for `fillLocStateOuterLoopProg`. -/
theorem realizes_fillLocStateOuterLoop :
    Realizes .exact fillLocStateOuterLoopProg
      (WordEncoding.encode (α := (HealRt × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w ((rt, b₀), rem) s =>
        iterationSafe fillLocStateOuterStepProg HealBktStepPre w rt rem b₀ s)
      (fun _ _ => 0) := by
  unfold fillLocStateOuterLoopProg
  exact Realizes.iterate₀ (WordEncoding.encode (α := HealRt)) (WordEncoding.encode (α := ℕ))
    realizes_fillLocStateOuterStep memoryCost_fillLocStateOuterStep_pos

/-- Loop-safety invariant for `fillLocStateOuterLoopProg`. -/
theorem fillLocStateOuterLoop_safe {c U V w n_max base : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) :
    let rt := mkHealRt c U V w n_max base
    ∀ rem b₀ (s : Memory.State),
      b₀ + rem ≤ numBucketsWhp n_max →
      iterationSafe fillLocStateOuterStepProg HealBktStepPre w rt rem b₀ s :=
  iterationSafe_of_stateless_step fillLocStateOuterStepProg HealBktStepPre
    (fun _ hb _ => ⟨⟨c, U, V, w, n_max, henv, rfl⟩, hb⟩)
    (fun _ _ _ => by
      unfold fillLocStateOuterStepProg
      simp only [pure_bind, clientResult_bind]
      split_ifs <;> simp only [clientResult_bind, StateTransitionSpec.clientResult_pure])

/-- Exact memory specification of `fillLocStateOuterLoopProg`. -/
theorem fillLocStateOuterLoop_spec {c U V w n_max base : ℕ} {fbStart : ℕ → ℕ}
    {s₀ : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hfb_adj : ∀ b < numBucketsWhp n_max, fbStart b ≤ fbStart (b + 1))
    (hfb_mem : ∀ x ≤ numBucketsWhp n_max,
      readPacked (base + offFbStart c U V w n_max) (globalPtrBits n_max) w s₀.mem x = fbStart x) :
    let rt := mkHealRt c U V w n_max base
    let M := numBucketsWhp n_max
    let totalLoc := totalLocalCoordsWhp n_max
    ∀ rem b₀ (s : Memory.State),
      b₀ + rem ≤ M →
      (∀ b < b₀, ∀ loc < totalLoc,
        readPacked (base + offLocState c U V w n_max) 2 w s.mem (b * totalLoc + loc) =
          if loc < fbStart (b + 1) - fbStart b then 1 else 0) →
      (∀ a, (a < base + offLocState c U V w n_max ∨ base + offBktMeta c U V w n_max ≤ a) →
        s.mem a = s₀.mem a) →
      let prog := fillLocStateOuterLoopProg ((rt, b₀), rem)
      let s' := (Memory.spec 0).clientState s prog
      s'.frontier = s.frontier ∧
      ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
      (∀ b < b₀ + rem, ∀ loc < totalLoc,
        readPacked (base + offLocState c U V w n_max) 2 w s'.mem (b * totalLoc + loc) =
          if loc < fbStart (b + 1) - fbStart b then 1 else 0) ∧
      (∀ a, (a < base + offLocState c U V w n_max ∨ base + offBktMeta c U V w n_max ≤ a) →
        s'.mem a = s₀.mem a) := by
  intro rt M totalLoc rem b₀ s hle hprev hout
  have hw := henv.2.1
  have hch := largeOffsetChain c U V w n_max
  obtain ⟨-, hfb_b, -, -⟩ := WhpLargeEnv.bktMeta_fbStart_seg c U V w n_max base
  unfold fillLocStateOuterLoopProg
  obtain ⟨-, hvp, hb_eq, hprev', hout', hfr'⟩ := validProg_iterate_of_inv (w := w)
    (F := base + largeSpaceWhp c U V w n_max) (body := fillLocStateOuterStepProg) (d := rt)
    (n := rem) (safe := fun _ _ _ => True) (a := b₀) (s := s)
    (fun k b t => b = b₀ + k ∧
      (∀ b' < b, ∀ loc < totalLoc, readPacked (base + offLocState c U V w n_max) 2 w t.mem
        (b' * totalLoc + loc) = if loc < fbStart (b' + 1) - fbStart b' then 1 else 0) ∧
      (∀ a, (a < base + offLocState c U V w n_max ∨ base + offBktMeta c U V w n_max ≤ a) →
        t.mem a = s₀.mem a) ∧ t.frontier = s.frontier)
    (fun k hk b t ⟨hb, hprev, hout, hfr⟩ => by
      have hb_lt : b < M := by omega
      have hfb_s (x : ℕ) (hx : x ≤ M) :
          readPacked (base + offFbStart c U V w n_max) (globalPtrBits n_max) w t.mem x =
            fbStart x :=
        (readPacked_congr hw (fun a ⟨ha1, _⟩ => hout a (Or.inr (by omega)))
          (Nat.lt_succ_of_le hx)).trans (hfb_mem x hx)
      obtain ⟨hin_f, hin_vp, hin_l, hin_oth, hin_out⟩ :=
        fillLocStateInnerLoop_spec (b := b) (cnt := fbStart (b + 1) - fbStart b) henv hb_lt t
      have hs1 : StepSpec w (base + largeSpaceWhp c U V w n_max) t
          (fillLocStateOuterStepProg (rt, b))
          ((Memory.spec 0).clientState t (forRangeFoldProg fillLocStateInnerBodyProg
            (rt, (b, fbStart (b + 1) - fbStart b)) totalLoc ())) (b + 1) := by
        unfold fillLocStateOuterStepProg
        simp only [rt, mkHealRt, hlBase, hlW, hlTotalLoc, hlGBits, hlOffFb, pure_bind]
        refine (StepSpec.readPackedGen_eq hw (by omega) hfb_b (hfb_s b hb_lt.le)).bind
          ((StepSpec.readPackedGen_eq hw (by omega) hfb_b (hfb_s (b + 1) hb_lt)).bind ?_)
        simp only [hfb_adj b hb_lt, ↓reduceIte]
        exact StepSpec.bind ⟨rfl, rfl, hin_vp⟩ (StepSpec.pure _ _)
      rw [hs1.state_eq, hs1.result_eq]
      refine ⟨trivial, hs1.valid, by omega, fun b' hb' loc hloc => ?_,
        fun a ha => (hin_out a ha).trans (hout a ha), hin_f.trans hfr⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hb' with hlt | rfl
      · exact (hin_oth b' (hlt.trans hb_lt) (by omega) loc hloc).trans (hprev b' hlt loc hloc)
      · exact hin_l loc hloc)
    ⟨rfl, hprev, hout, rfl⟩
  exact ⟨hfr', hvp, fun b' hb' loc hloc => hprev' b' (by omega) loc hloc, hout'⟩

/-! ## Phase E1: `resetAllSlicesLoopProg` (reset all `3 * M` slices to `zeroBTreeSlice`) -/

/-- Single slice step of `resetAllSlicesLoopProg`. -/
@[irreducible] def resetAllSlicesStepProg :
    (WhpCoreParams × ℕ) × ℕ → Memory.Prog ℕ
  | ((cp, base_in), sIdx_in) => do
    let base ← pure base_in
    let sIdx ← pure sIdx_in
    let one_v ← pure 1
    resetBTreeSliceGenProg ((cp, base), sIdx)
    pure (sIdx + one_v)

private theorem memoryCost_resetAllSlicesStep_pos
    (d : (WhpCoreParams × ℕ) × ℕ) (s : Memory.State) :
    0 < memoryCost (resetAllSlicesStepProg d) s := by
  rcases d with ⟨⟨cp, base⟩, sIdx⟩
  unfold resetAllSlicesStepProg resetBTreeSliceGenProg writePackedGenProg
  simp only [pure_bind, ← PFunctor.FreeM.bind_eq_bind, memoryCost_bind]
  exact Nat.zero_lt_succ _

/-- Precondition for `resetAllSlicesStepProg`. -/
@[expose] def ResetAllSlicesPre (w : ℕ) : (WhpCoreParams × ℕ) × ℕ → Memory.State → Prop
  | ((cp, base), sIdx), _s => WhpLargeEnvGen w cp base ∧ sIdx < 3 * wpM cp

private theorem realizes_resetAllSlicesStep :
    Realizes .exact resetAllSlicesStepProg
      (WordEncoding.encode (α := (WhpCoreParams × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      ResetAllSlicesPre
      (fun _ _ => 0) := by
  unfold resetAllSlicesStepProg
  realize [realizes_resetBTreeSliceGen] cases ⟨⟨cp, base⟩, sIdx⟩
  all_goals (
    obtain ⟨⟨c, U, V, w₀, n_max, henv, rfl⟩, hsIdx⟩ := h
    obtain rfl := henv.2.2.1
    have h16M := sixteen_mul_numBuckets_le_n_max henv.2.2.2.1
    simp only [wp_large_M henv.2.2.2.1] at hsIdx
    first
    | exact henv.fits_const (by decide)
    | exact henv.fits_of_le_n_max (by omega))

/-- Loop resetting all `3 * M` slices to `zeroBTreeSlice`. -/
@[irreducible] def resetAllSlicesLoopProg :
    ((WhpCoreParams × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | ((cfg, s₀), rem) => iterate resetAllSlicesStepProg cfg rem s₀

/-- `Realizes .exact` certificate for `resetAllSlicesLoopProg`. -/
theorem realizes_resetAllSlicesLoop :
    Realizes .exact resetAllSlicesLoopProg
      (WordEncoding.encode (α := ((WhpCoreParams × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w ((cfg, s₀), rem) s =>
        iterationSafe resetAllSlicesStepProg ResetAllSlicesPre w cfg rem s₀ s)
      (fun _ _ => 0) := by
  unfold resetAllSlicesLoopProg
  exact Realizes.iterate₀ (WordEncoding.encode (α := WhpCoreParams × ℕ))
    (WordEncoding.encode (α := ℕ)) realizes_resetAllSlicesStep memoryCost_resetAllSlicesStep_pos

/-- Loop-safety invariant for `resetAllSlicesLoopProg`. -/
theorem resetAllSlicesLoop_safe {c U V w n_max base : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) :
    let cp := mkWhpCoreParams c U V w n_max
    ∀ rem s₀ (s : Memory.State),
      s₀ + rem ≤ 3 * numBucketsWhp n_max →
      iterationSafe resetAllSlicesStepProg ResetAllSlicesPre w (cp, base) rem s₀ s :=
  iterationSafe_of_stateless_step resetAllSlicesStepProg ResetAllSlicesPre
    (fun _ hs _ => ⟨⟨c, U, V, w, n_max, henv, rfl⟩, (wp_large_M henv.2.2.2.1).symm ▸ hs⟩)
    (fun _ _ _ => by
      unfold resetAllSlicesStepProg
      simp only [pure_bind, clientResult_bind, StateTransitionSpec.clientResult_pure])

/-- Exact memory specification of `resetAllSlicesLoopProg`. -/
theorem resetAllSlicesLoop_spec {c U V w n_max base : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) :
    let cp := mkWhpCoreParams c U V w n_max
    let M := numBucketsWhp n_max
    ∀ rem s₀ (s : Memory.State),
      s₀ + rem ≤ 3 * M →
      (∀ sIdx < s₀, BTreeSliceMemRep base c U V w n_max sIdx zeroBTreeSlice s.mem) →
      let prog := resetAllSlicesLoopProg (((cp, base), s₀), rem)
      let s' := (Memory.spec 0).clientState s prog
      s'.frontier = s.frontier ∧
      ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
      (∀ sIdx < s₀ + rem, BTreeSliceMemRep base c U V w n_max sIdx zeroBTreeSlice s'.mem) ∧
      (∀ idx < 16 * M, idx % 16 = 1 →
        readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s'.mem idx =
          readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s.mem idx) ∧
      (∀ a, (a < base + offBktMeta c U V w n_max ∨ base + offFbStart c U V w n_max ≤ a) →
        s'.mem a = s.mem a) := by
  intro cp M rem s₀ s hle hprev
  unfold resetAllSlicesLoopProg
  obtain ⟨-, hvp, hi_eq, hrep', hbm', hout', hfr'⟩ := validProg_iterate_of_inv (w := w)
    (F := base + largeSpaceWhp c U V w n_max) (body := resetAllSlicesStepProg) (d := (cp, base))
    (n := rem) (safe := fun _ _ _ => True) (a := s₀) (s := s)
    (fun k i t => i = s₀ + k ∧
      (∀ sIdx < i, BTreeSliceMemRep base c U V w n_max sIdx zeroBTreeSlice t.mem) ∧
      (∀ idx < 16 * M, idx % 16 = 1 → readPacked (base + offBktMeta c U V w n_max)
        (globalPtrBits n_max) w t.mem idx =
        readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s.mem idx) ∧
      (∀ a, (a < base + offBktMeta c U V w n_max ∨ base + offFbStart c U V w n_max ≤ a) →
        t.mem a = s.mem a) ∧ t.frontier = s.frontier)
    (fun k hk i t ⟨hi, hprev, hbm, hout, hfr⟩ => by
      obtain ⟨hfr1, _, hvp1, hrep1, hoth1, hbm1, hout1⟩ :=
        resetBTreeSliceGenProg_spec (c := c) (U := U) (V := V) (w := w) (n_max := n_max)
          (base := base) (sIdx := i) henv.2.2.2.1 henv.2.1 henv.2.2.2.2.1 henv.2.2.2.2.2.1
          (by omega) (s := t)
      unfold resetAllSlicesStepProg
      simp only [pure_bind, clientState_bind, clientResult_bind,
        StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_pure]
      refine ⟨trivial, validProg_bind hvp1 (validProg_pure _), by omega, fun sIdx hsIdx => ?_,
        fun idx hidx hmod => (hbm1 idx hidx (by omega) (by omega)).trans (hbm idx hidx hmod),
        fun a ha => (hout1 a ha).trans (hout a ha), hfr1.trans hfr⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hsIdx with hlt | rfl
      · exact hoth1 sIdx (by omega) (by omega) zeroBTreeSlice (hprev sIdx hlt)
      · exact hrep1)
    ⟨rfl, hprev, fun _ _ _ => rfl, fun _ _ => rfl, rfl⟩
  exact ⟨hfr', hvp, fun sIdx hsIdx => hrep' sIdx (by omega), hbm', hout'⟩

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
