/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpPermHealProg.PermEval
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpTickHealProg.HealRt
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctStepSpec
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.Internal
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.WramOmega

/-!
# Backyard Prefix, Pointer Table, and Target-Permutation Specs for `csrToFastGenProg`

This internal module implements Phases A, B, and C's target evaluator of `csrToFastGenProg`:
* **`bpPrefixLoopProg`** (Phase A): computes `buildBackPrefix` into the even slots
  `offBktMeta[2 * x]` (`x ≤ M`), preserving candidate salts in odd slots `offBktMeta[16 * b + 1]`.
* **`fillBackPtrOuterLoopProg`** (Phase B): populates `offBackPtr[b * cb + k]` from `offFbStart`
  and `offBktMeta[2 * b]`.
* **`csrPermute_eval_spec`** (Phase C helper): certifies `permEvalActDestProg` at `mode = 2` for
  the in-place `permuteByTargetProg` compaction from CSR slots to front-yard/backyard locations.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.bpPrefixLoopProg`,
  `fillBackPtrOuterLoopProg`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_bpPrefixLoop`,
  `bpPrefixLoop_safe`, `bpPrefixLoop_spec`.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_fillBackPtrOuterLoop`,
  `fillBackPtrOuterLoop_safe`, `fillBackPtrOuterLoop_spec`, `csrPermute_eval_spec`.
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

attribute [local wram_arith] offBackAux offBackPtr offFbStart offBktMeta

/-! ## Phase A: `bpPrefixLoopProg` (`buildBackPrefix` into even slots `offBktMeta[2 * x]`) -/

/-- Single bucket step of `bpPrefixLoopProg`. -/
@[irreducible] def bpPrefixStepProg : HealRt × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (rt, (b_in, acc_in)) => do
    let b ← pure b_in
    let acc ← pure acc_in
    let one_v ← pure 1
    let b1 ← pure (b + one_v)
    let lo ← readPackedGenProg (((hlBase rt, hlOffFb rt), (hlGBits rt, hlW rt)), b)
    let hi ← readPackedGenProg (((hlBase rt, hlOffFb rt), (hlGBits rt, hlW rt)), b1)
    let idxOut ← pure (2 * b1)
    if lo ≤ hi then
      let xb ← pure (hi - lo)
      if hlCF rt ≤ xb then
        let exc ← pure (xb - hlCF rt)
        if acc ≤ hlNMax rt then
          let remN ← pure (hlNMax rt - acc)
          if exc ≤ remN then
            let acc1 ← pure (acc + exc)
            writePackedGenProg ((((hlBase rt, hlOffBm rt), (hlGBits rt, hlW rt)), idxOut), acc1)
            pure (b1, acc1)
          else
            writePackedGenProg
              ((((hlBase rt, hlOffBm rt), (hlGBits rt, hlW rt)), idxOut), hlNMax rt)
            pure (b1, hlNMax rt)
        else
          writePackedGenProg ((((hlBase rt, hlOffBm rt), (hlGBits rt, hlW rt)), idxOut), hlNMax rt)
          pure (b1, hlNMax rt)
      else
        writePackedGenProg ((((hlBase rt, hlOffBm rt), (hlGBits rt, hlW rt)), idxOut), acc)
        pure (b1, acc)
    else
      writePackedGenProg ((((hlBase rt, hlOffBm rt), (hlGBits rt, hlW rt)), idxOut), acc)
      pure (b1, acc)

private theorem memoryCost_bpPrefixStep_pos (d : HealRt × (ℕ × ℕ)) (s : Memory.State) :
    0 < memoryCost (bpPrefixStepProg d) s := by
  rcases d with ⟨rt, b, acc⟩
  unfold bpPrefixStepProg
  simp only [pure_bind, memoryCost_bind', memoryCost_readPackedGen]; omega

/-- Precondition for `bpPrefixStepProg`. -/
@[expose] def BpPrefixStepPre (w : ℕ) : HealRt × (ℕ × ℕ) → Memory.State → Prop
  | (rt, (b, _acc)), _s => HealRtEnvGen w rt ∧ b < hlM rt

private theorem realizes_bpPrefixStep :
    Realizes .exact bpPrefixStepProg
      (WordEncoding.encode (α := HealRt × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      BpPrefixStepPre
      (fun _ _ => 0) := by
  unfold bpPrefixStepProg
  realize [realizes_readPackedGen, realizes_writePackedGen] cases ⟨rt, ⟨b, acc⟩⟩
  all_goals
    obtain ⟨⟨c, U, V, w₀, n_max, henv, heq_rt⟩, hb_lt⟩ := h
    obtain rfl := henv.2.2.1
    generalize hlBase rt = base at henv heq_rt
    subst heq_rt
    obtain ⟨hM_lt, h16M, _, _, _, _, _, hgk⟩ := hl_bounds henv
    dsimp only [mkHealRt, hlBase, hlW, hlNMax, hlM, hlCF, hlGBits, hlOffBm, hlOffFb] at *
    try simp only [clientState_readPackedGen] at *
    first
    | exact henv.fits_const (by decide) | omega | exact henv.fits_of_le_n_max (by omega)
    | exact henv.packed_safe_true hgk (by omega) (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.2.2.1
    | exact to_true_exists (henv.bktMeta_safe (idx := 2 * (b + 1)) (by omega))

/-- Loop writing `buildBackPrefix` into `offBktMeta[2 * x]` across `rem` buckets. -/
@[irreducible] def bpPrefixLoopProg : (HealRt × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((rt, acc), rem) => iterate bpPrefixStepProg rt rem acc

/-- `Realizes .exact` certificate for `bpPrefixLoopProg`. -/
theorem realizes_bpPrefixLoop :
    Realizes .exact bpPrefixLoopProg
      (WordEncoding.encode (α := (HealRt × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w ((rt, acc), rem) s =>
        iterationSafe bpPrefixStepProg BpPrefixStepPre w rt rem acc s)
      (fun _ _ => 0) := by
  unfold bpPrefixLoopProg
  exact Realizes.iterate₀ (WordEncoding.encode (α := HealRt)) (WordEncoding.encode (α := ℕ × ℕ))
    realizes_bpPrefixStep memoryCost_bpPrefixStep_pos

/-- Loop-safety invariant for `bpPrefixLoopProg`. -/
theorem bpPrefixLoop_safe {c U V w n_max base : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) :
    let rt := mkHealRt c U V w n_max base
    ∀ rem b₀ acc₀ (s : Memory.State),
      b₀ + rem ≤ numBucketsWhp n_max →
      iterationSafe bpPrefixStepProg BpPrefixStepPre w rt rem (b₀, acc₀) s := by
  intro rt rem b₀ acc₀ s hle
  refine iterationSafe_of_stepInv _ _ _ _ (fun j p _ => p.1 + j ≤ numBucketsWhp n_max)
    (fun j ⟨b, acc⟩ t h => ⟨⟨⟨c, U, V, w, n_max, henv, rfl⟩, by simp only [rt, hlM_mk]; omega⟩,
      ?_⟩) hle
  unfold bpPrefixStepProg
  simp only [pure_bind, clientResult_bind]
  split_ifs <;> simp only [clientResult_bind, StateTransitionSpec.clientResult_pure] <;> omega

/-- Exact memory specification of `bpPrefixLoopProg`. -/
theorem bpPrefixLoop_spec {c U V w n_max base : ℕ} {fbStart : ℕ → ℕ}
    {s₀ : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hfb_adj : ∀ b < numBucketsWhp n_max, fbStart b ≤ fbStart (b + 1))
    (hbp_le : buildBackPrefix (numBucketsWhp n_max) (capFrontWhp n_max) fbStart
      (numBucketsWhp n_max) ≤ n_max)
    (hfb_mem : ∀ x ≤ numBucketsWhp n_max,
      readPacked (base + offFbStart c U V w n_max) (globalPtrBits n_max) w s₀.mem x = fbStart x) :
    let rt := mkHealRt c U V w n_max base
    let M := numBucketsWhp n_max
    let bp := buildBackPrefix M (capFrontWhp n_max) fbStart
    ∀ rem b₀ (s : Memory.State),
      b₀ + rem ≤ M →
      (∀ x ≤ b₀,
        readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s.mem (2 * x) =
          bp x) →
      (∀ idx < 16 * M, idx % 2 = 1 →
        readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s.mem idx =
          readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s₀.mem idx) →
      (∀ a, (a < base + offBktMeta c U V w n_max ∨ base + offFbStart c U V w n_max ≤ a) →
        s.mem a = s₀.mem a) →
      let prog := bpPrefixLoopProg ((rt, (b₀, bp b₀)), rem)
      let s' := (Memory.spec 0).clientState s prog
      s'.frontier = s.frontier ∧
      ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
      (∀ x ≤ b₀ + rem,
        readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s'.mem (2 * x) =
          bp x) ∧
      (∀ idx < 16 * M, idx % 2 = 1 →
        readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s'.mem idx =
          readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s₀.mem idx) ∧
      (∀ a, (a < base + offBktMeta c U V w n_max ∨ base + offFbStart c U V w n_max ≤ a) →
        s'.mem a = s₀.mem a) := by
  intro rt M bp rem b₀ s hle hev hodd hout
  have hw := henv.2.1
  have hgk := (hl_bounds henv).2.2.2.2.2.2.2
  obtain ⟨hbm_b, hfb_b, _, _⟩ := WhpLargeEnv.bktMeta_fbStart_seg c U V w n_max base
  obtain ⟨_, hbp_adj, _, hbp_mono⟩ := backPrefix_spec M (capFrontWhp n_max) fbStart
  let bm := base + offBktMeta c U V w n_max
  let g := globalPtrBits n_max
  let F := base + largeSpaceWhp c U V w n_max
  unfold bpPrefixLoopProg
  obtain ⟨-, hvp, -, hev', hodd', hout', hfr'⟩ := validProg_iterate_of_inv (w := w)
    (F := F) (body := bpPrefixStepProg) (d := rt) (n := rem)
    (safe := fun _ _ _ => True) (a := (b₀, bp b₀)) (s := s)
    (fun k p t => p = (b₀ + k, bp (b₀ + k)) ∧
      (∀ x ≤ b₀ + k, readPacked bm g w t.mem (2 * x) = bp x) ∧
      (∀ idx < 16 * M, idx % 2 = 1 → readPacked bm g w t.mem idx = readPacked bm g w s₀.mem idx) ∧
      (∀ a, (a < bm ∨ base + offFbStart c U V w n_max ≤ a) → t.mem a = s₀.mem a) ∧
      t.frontier = s.frontier)
    (fun k hk p t ⟨hp, hev, hodd, hout, hfr⟩ => by
      subst hp
      set b := b₀ + k
      have hb_lt : b < M := by omega
      have hfb_s (x : ℕ) (hx : x ≤ M) := (readPacked_congr hw
        (fun a ⟨ha1, _⟩ => hout a (Or.inr ha1)) (Nat.lt_succ_of_le hx)).trans (hfb_mem x hx)
      have hbp1_eq : bp (b + 1) = bp b + (fbStart (b + 1) - fbStart b - capFrontWhp n_max) :=
        hbp_adj b hb_lt
      have hbp1_le : bp (b + 1) ≤ n_max := (hbp_mono (b + 1) M hb_lt le_rfl).trans hbp_le
      have hidx_ev : 2 * (b + 1) < 16 * M := by omega
      have hs1 : StepSpec w F t (bpPrefixStepProg (rt, (b, bp b)))
          ⟨writePacked bm g w t.mem (2 * (b + 1)) (bp (b + 1)), t.frontier⟩
          (b + 1, bp (b + 1)) := by
        simp only [bpPrefixStepProg, rt, mkHealRt, hlBase, hlW, hlNMax, hlCF, hlGBits, hlOffBm,
          hlOffFb, pure_bind]
        refine (StepSpec.readPackedGen_eq hw (by omega) hfb_b (hfb_s b hb_lt.le)).bind <|
          (StepSpec.readPackedGen_eq hw (by omega) hfb_b (hfb_s (b + 1) hb_lt)).bind ?_
        simp only [hfb_adj b hb_lt, ↓reduceIte]
        split_ifs
        all_goals first
          | omega
          | simpa only [← hbp1_eq] using
              (StepSpec.writePackedGen hw hgk hidx_ev hbm_b).bind (.pure _ (b + 1, bp (b + 1)))
          | simpa only [show bp (b + 1) = bp b by omega] using
              (StepSpec.writePackedGen hw hgk hidx_ev hbm_b).bind (.pure _ (b + 1, bp b))
      refine ⟨trivial, hs1.valid, ?_⟩
      rw [hs1.state_eq, hs1.result_eq]
      refine ⟨by grind, fun x hx => ?_, fun idx hidx hmod =>
          (readPacked_writePacked_of_ne hw _ (by omega) _).trans (hodd idx hidx hmod),
        fun a ha => (writePacked_outside hw _ hidx_ev _ (by wram_omega)).trans (hout a ha), hfr⟩
      rcases eq_or_lt_of_le hx with rfl | hlt
      · exact readPacked_writePacked_self _ _ _ _ _ (lt_two_pow_globalPtrBits_of_le_n_max hbp1_le)
      · exact (readPacked_writePacked_of_ne hw _ (by omega) _).trans (hev x (by omega)))
    ⟨rfl, hev, hodd, hout, rfl⟩
  exact ⟨hfr', hvp, hev', hodd', hout'⟩

/-! ## Phase B: `fillBackPtrOuterLoopProg` (populate `offBackPtr[b * cb + k]`) -/

private def fillBackPtrInnerBodyProg :
    ((HealRt × (ℕ × (ℕ × ℕ))) × ℕ) × Unit → Memory.Prog Unit
  | (((rt, (b_in, (remBack_in, bpb_in))), k_in), ()) => do
    let b ← pure b_in
    let remBack ← pure remBack_in
    let bp_b ← pure bpb_in
    let k ← pure k_in
    let zero_v ← pure 0
    let idx ← pure (b * hlCB rt + k)
    if k < remBack then
      if bp_b ≤ hlNMax rt then
        let remN ← pure (hlNMax rt - bp_b)
        if k ≤ remN then
          let v ← pure (bp_b + k)
          writePackedGenProg ((((hlBase rt, hlOffBp rt), (hlGBits rt, hlW rt)), idx), v)
        else
          writePackedGenProg ((((hlBase rt, hlOffBp rt), (hlGBits rt, hlW rt)), idx), zero_v)
      else
        writePackedGenProg ((((hlBase rt, hlOffBp rt), (hlGBits rt, hlW rt)), idx), zero_v)
    else
      writePackedGenProg ((((hlBase rt, hlOffBp rt), (hlGBits rt, hlW rt)), idx), zero_v)

private theorem memoryCost_fillBackPtrInnerBody_pos
    (d : ((HealRt × (ℕ × (ℕ × ℕ))) × ℕ) × Unit) (s : Memory.State) :
    1 ≤ memoryCost (fillBackPtrInnerBodyProg d) s := by
  rcases d with ⟨⟨⟨rt, b, remBack, bp_b⟩, k⟩, ⟨⟩⟩
  unfold fillBackPtrInnerBodyProg
  simp only [pure_bind]
  split_ifs <;> simp only [memoryCost_writePackedGen] <;> omega

private def FillBackPtrInnerPre (w : ℕ)
    (d : ((HealRt × (ℕ × (ℕ × ℕ))) × ℕ) × Unit) (_s : Memory.State) : Prop :=
  HealRtEnvGen w d.1.1.1 ∧ d.1.1.2.1 < hlM d.1.1.1 ∧ d.1.2 < hlCB d.1.1.1

private theorem realizes_fillBackPtrInnerBody :
    Realizes .exact fillBackPtrInnerBodyProg
      (WordEncoding.encode (α := ((HealRt × (ℕ × (ℕ × ℕ))) × ℕ) × Unit))
      (WordEncoding.encode (α := Unit))
      FillBackPtrInnerPre
      (fun _ _ => 0) := by
  unfold fillBackPtrInnerBodyProg
  realize [realizes_writePackedGen] cases ⟨⟨⟨rt, ⟨b, ⟨remBack, bp_b⟩⟩⟩, k⟩, ⟨⟩⟩
  all_goals
    obtain ⟨⟨c, U, V, w₀, n_max, henv, heq_rt⟩, hb_lt, hk_lt⟩ := h
    obtain rfl := henv.2.2.1
    generalize hlBase rt = base at henv heq_rt
    subst heq_rt
    obtain ⟨_, _, hMcb, _, _, _, _, hgk⟩ := hl_bounds henv
    dsimp only [mkHealRt, hlBase, hlW, hlNMax, hlM, hlCB, hlGBits, hlOffBp] at *
    have hidx := mul_add_lt_mul_bound hb_lt hk_lt
    first
    | omega | exact henv.fits_of_le_n_max (by omega)
    | exact henv.packed_safe_of_le hgk hidx (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.2.2.2.1

private theorem fillBackPtrInnerLoop_spec {c U V w n_max base b remBack bp_b : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hb : b < numBucketsWhp n_max)
    (hsum_le : bp_b + remBack ≤ n_max) (s : Memory.State) :
    let rt := mkHealRt c U V w n_max base
    let M := numBucketsWhp n_max
    let cb := capBackWhp n_max
    let prog := forRangeFoldProg fillBackPtrInnerBodyProg (rt, (b, (remBack, bp_b))) cb ()
    let s' := (Memory.spec 0).clientState s prog
    s'.frontier = s.frontier ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    (∀ k < cb,
      readPacked (base + offBackPtr c U V w n_max) (globalPtrBits n_max) w s'.mem
        (b * cb + k) = if k < remBack then bp_b + k else 0) ∧
    (∀ b' < M, b' ≠ b → ∀ k < cb,
      readPacked (base + offBackPtr c U V w n_max) (globalPtrBits n_max) w s'.mem
        (b' * cb + k) =
        readPacked (base + offBackPtr c U V w n_max) (globalPtrBits n_max) w s.mem
          (b' * cb + k)) ∧
    (∀ a, (a < base + offBackPtr c U V w n_max ∨ base + offBackAux c U V w n_max ≤ a) →
      s'.mem a = s.mem a) := by
  intro rt M cb
  have hw := henv.2.1
  let bpAddr := base + offBackPtr c U V w n_max
  let g := globalPtrBits n_max
  obtain ⟨-, hvp, hprev, hoth, hout, hfr⟩ := validProg_forRangeFold_of_inv (w := w)
    (safe := fun _ _ _ => True) (F := base + largeSpaceWhp c U V w n_max)
    (body := fillBackPtrInnerBodyProg) (env := (rt, (b, (remBack, bp_b)))) (n := cb) (init := ())
    (s := s) (fun k _ t =>
      (∀ j < k, readPacked bpAddr g w t.mem (b * cb + j) = if j < remBack then bp_b + j else 0) ∧
      (∀ b' < M, b' ≠ b → ∀ j < cb,
        readPacked bpAddr g w t.mem (b' * cb + j) = readPacked bpAddr g w s.mem (b' * cb + j)) ∧
      (∀ a, (a < bpAddr ∨ base + offBackAux c U V w n_max ≤ a) → t.mem a = s.mem a) ∧
      t.frontier = s.frontier)
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ _ => rfl, fun _ _ => rfl, rfl⟩
    fun k hk ⟨⟩ t ⟨hprev, hoth, hout, hfr⟩ => by
      have hidx := mul_add_lt_mul_bound hb hk
      have hs1 : StepSpec w (base + largeSpaceWhp c U V w n_max) t
          (fillBackPtrInnerBodyProg (((rt, (b, (remBack, bp_b))), k), ()))
          ⟨writePacked bpAddr g w t.mem (b * cb + k) (if k < remBack then bp_b + k else 0),
            t.frontier⟩ () := by
        simp only [fillBackPtrInnerBodyProg, rt, mkHealRt, hlBase, hlW, hlNMax, hlCB, hlGBits,
          hlOffBp, pure_bind]
        split_ifs
        all_goals first
          | omega
          | exact StepSpec.writePackedGen hw (hl_bounds henv).2.2.2.2.2.2.2 hidx
              (seg_add_le (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.2.2.2.1)
      refine ⟨trivial, hs1.valid, ?_⟩
      rw [hs1.state_eq]
      refine ⟨fun j hj => ?_, fun b' hb' hne j hj =>
          (readPacked_writePacked_of_ne hw _ (by stride_omega) _).trans (hoth b' hb' hne j hj),
        fun a ha => (writePacked_outside hw _ hidx _ (by wram_omega)).trans (hout a ha), hfr⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact (readPacked_writePacked_of_ne hw _ (by omega) _).trans (hprev j hlt)
      · exact readPacked_writePacked_self _ _ _ _ _
          (by split_ifs <;> exact lt_two_pow_globalPtrBits_of_le_n_max (by omega))
  exact ⟨hfr, hvp, hprev, hoth, hout⟩

/-- Single bucket step of `fillBackPtrOuterLoopProg`. -/
@[irreducible] def fillBackPtrOuterStepProg : HealRt × ℕ → Memory.Prog ℕ
  | (rt, b_in) => do
    let b ← pure b_in
    let zero_v ← pure 0
    let one_v ← pure 1
    let b1 ← pure (b + one_v)
    let lo ← readPackedGenProg (((hlBase rt, hlOffFb rt), (hlGBits rt, hlW rt)), b)
    let hi ← readPackedGenProg (((hlBase rt, hlOffFb rt), (hlGBits rt, hlW rt)), b1)
    let idxBm ← pure (2 * b)
    let bp_b ← readPackedGenProg (((hlBase rt, hlOffBm rt), (hlGBits rt, hlW rt)), idxBm)
    if lo ≤ hi then
      let cnt ← pure (hi - lo)
      if hlCF rt ≤ cnt then
        let remBack ← pure (cnt - hlCF rt)
        forRangeFoldProg fillBackPtrInnerBodyProg (rt, (b, (remBack, bp_b))) (hlCB rt) ()
        pure b1
      else
        forRangeFoldProg fillBackPtrInnerBodyProg (rt, (b, (zero_v, bp_b))) (hlCB rt) ()
        pure b1
    else
      forRangeFoldProg fillBackPtrInnerBodyProg (rt, (b, (zero_v, bp_b))) (hlCB rt) ()
      pure b1

private theorem memoryCost_fillBackPtrOuterStep_pos (d : HealRt × ℕ) (s : Memory.State) :
    0 < memoryCost (fillBackPtrOuterStepProg d) s := by
  rcases d with ⟨rt, b⟩
  unfold fillBackPtrOuterStepProg
  simp only [pure_bind, memoryCost_bind', memoryCost_readPackedGen]; omega

private theorem realizes_fillBackPtrOuterStep :
    Realizes .exact fillBackPtrOuterStepProg
      (WordEncoding.encode (α := HealRt × ℕ))
      (WordEncoding.encode (α := ℕ))
      HealBktStepPre
      (fun _ _ => 0) := by
  unfold fillBackPtrOuterStepProg
  realize [realizes_readPackedGen, realizes_forRangeFoldProg realizes_fillBackPtrInnerBody
      memoryCost_fillBackPtrInnerBody_pos] cases ⟨rt, b⟩
  all_goals
    obtain ⟨⟨c, U, V, w₀, n_max, henv, heq_rt⟩, hb_lt⟩ := h
    obtain rfl := henv.2.2.1
    generalize hlBase rt = base at henv heq_rt
    subst heq_rt
    obtain ⟨hM_lt, h16M, _, _, _, _, _, hgk⟩ := hl_bounds henv
    dsimp only [mkHealRt, hlBase, hlW, hlM, hlCF, hlCB, hlGBits, hlOffBm, hlOffFb] at *
    try simp only [clientState_readPackedGen] at *
    first
    | exact henv.fits_const (by decide) | omega | exact henv.fits_of_le_n_max (by omega)
    | exact henv.packed_safe_true hgk (by omega) (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.2.2.1
    | exact to_true_exists (henv.bktMeta_safe (idx := 2 * b) (by omega))
    | exact forRangeFoldSafe_of_inv (fun _ _ _ => True) trivial fun k hk _ _ _ =>
        ⟨⟨⟨c, U, V, w, n_max, henv, rfl⟩, hb_lt, hk⟩, trivial⟩

/-- Outer bucket loop populating `offBackPtr`. -/
@[irreducible] def fillBackPtrOuterLoopProg : (HealRt × ℕ) × ℕ → Memory.Prog ℕ
  | ((rt, b₀), rem) => iterate fillBackPtrOuterStepProg rt rem b₀

/-- `Realizes .exact` certificate for `fillBackPtrOuterLoopProg`. -/
theorem realizes_fillBackPtrOuterLoop :
    Realizes .exact fillBackPtrOuterLoopProg
      (WordEncoding.encode (α := (HealRt × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w ((rt, b₀), rem) s =>
        iterationSafe fillBackPtrOuterStepProg HealBktStepPre w rt rem b₀ s)
      (fun _ _ => 0) := by
  unfold fillBackPtrOuterLoopProg
  exact Realizes.iterate₀ (WordEncoding.encode (α := HealRt)) (WordEncoding.encode (α := ℕ))
    realizes_fillBackPtrOuterStep memoryCost_fillBackPtrOuterStep_pos

/-- Loop-safety invariant for `fillBackPtrOuterLoopProg`. -/
theorem fillBackPtrOuterLoop_safe {c U V w n_max base : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) :
    let rt := mkHealRt c U V w n_max base
    ∀ rem b₀ (s : Memory.State),
      b₀ + rem ≤ numBucketsWhp n_max →
      iterationSafe fillBackPtrOuterStepProg HealBktStepPre w rt rem b₀ s :=
  iterationSafe_of_stateless_step fillBackPtrOuterStepProg HealBktStepPre
    (fun _ hb _ => ⟨⟨c, U, V, w, n_max, henv, rfl⟩, hb⟩)
    (fun _ _ _ => by
      unfold fillBackPtrOuterStepProg
      simp only [pure_bind, clientResult_bind, clientState_readPackedGen]
      split_ifs <;> simp only [clientResult_bind, StateTransitionSpec.clientResult_pure])

/-- Exact memory specification of `fillBackPtrOuterLoopProg`. -/
theorem fillBackPtrOuterLoop_spec {c U V w n_max base : ℕ} {fbStart : ℕ → ℕ}
    {s₀ : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hfb_adj : ∀ b < numBucketsWhp n_max, fbStart b ≤ fbStart (b + 1))
    (hbp_le : buildBackPrefix (numBucketsWhp n_max) (capFrontWhp n_max) fbStart
      (numBucketsWhp n_max) ≤ n_max)
    (hfb_mem : ∀ x ≤ numBucketsWhp n_max,
      readPacked (base + offFbStart c U V w n_max) (globalPtrBits n_max) w s₀.mem x = fbStart x)
    (hbp_mem : ∀ x ≤ numBucketsWhp n_max,
      readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s₀.mem (2 * x) =
        buildBackPrefix (numBucketsWhp n_max) (capFrontWhp n_max) fbStart x) :
    let rt := mkHealRt c U V w n_max base
    let M := numBucketsWhp n_max
    let cf := capFrontWhp n_max
    let cb := capBackWhp n_max
    let bp := buildBackPrefix M cf fbStart
    ∀ rem b₀ (s : Memory.State),
      b₀ + rem ≤ M →
      (∀ b < b₀, ∀ k < cb,
        readPacked (base + offBackPtr c U V w n_max) (globalPtrBits n_max) w s.mem
          (b * cb + k) = if k < (fbStart (b + 1) - fbStart b) - cf then bp b + k else 0) →
      (∀ a, (a < base + offBackPtr c U V w n_max ∨ base + offBackAux c U V w n_max ≤ a) →
        s.mem a = s₀.mem a) →
      let prog := fillBackPtrOuterLoopProg ((rt, b₀), rem)
      let s' := (Memory.spec 0).clientState s prog
      s'.frontier = s.frontier ∧
      ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
      (∀ b < b₀ + rem, ∀ k < cb,
        readPacked (base + offBackPtr c U V w n_max) (globalPtrBits n_max) w s'.mem
          (b * cb + k) = if k < (fbStart (b + 1) - fbStart b) - cf then bp b + k else 0) ∧
      (∀ a, (a < base + offBackPtr c U V w n_max ∨ base + offBackAux c U V w n_max ≤ a) →
        s'.mem a = s₀.mem a) := by
  intro rt M cf cb bp rem b₀ s hle hprev hout
  have hw := henv.2.1
  obtain ⟨hbm_b, hfb_b, _, _⟩ := WhpLargeEnv.bktMeta_fbStart_seg c U V w n_max base
  obtain ⟨_, hbp_adj, _, hbp_mono⟩ := backPrefix_spec M cf fbStart
  unfold fillBackPtrOuterLoopProg
  obtain ⟨-, hvp, hb_eq, hprev', hout', hfr'⟩ := validProg_iterate_of_inv (w := w)
    (F := base + largeSpaceWhp c U V w n_max) (body := fillBackPtrOuterStepProg) (d := rt)
    (n := rem) (safe := fun _ _ _ => True) (a := b₀) (s := s)
    (fun k b t => b = b₀ + k ∧
      (∀ b' < b, ∀ j < cb,
        readPacked (base + offBackPtr c U V w n_max) (globalPtrBits n_max) w t.mem (b' * cb + j) =
          if j < (fbStart (b' + 1) - fbStart b') - cf then bp b' + j else 0) ∧
      (∀ a, (a < base + offBackPtr c U V w n_max ∨ base + offBackAux c U V w n_max ≤ a) →
        t.mem a = s₀.mem a) ∧ t.frontier = s.frontier)
    (fun k hk b t ⟨hb, hprev, hout, hfr⟩ => by
      have hb_lt : b < M := by omega
      have hfb_s (x : ℕ) (hx : x ≤ M) := (readPacked_congr hw (hidx := show x < M + 1 by omega)
        fun a ⟨_, ha2⟩ => hout a (Or.inl (by wram_omega))).trans (hfb_mem x hx)
      have hbp_s := (readPacked_congr hw (hidx := show 2 * b < 16 * M by omega)
        fun a ⟨_, ha2⟩ => hout a (Or.inl (by wram_omega))).trans (hbp_mem b hb_lt.le)
      set remBack := (fbStart (b + 1) - fbStart b) - cf
      have hsum_le : bp b + remBack ≤ n_max :=
        (hbp_adj b hb_lt).symm.le.trans ((hbp_mono (b + 1) M hb_lt le_rfl).trans hbp_le)
      obtain ⟨hin_f, hin_vp, hin_k, hin_oth, hin_out⟩ := fillBackPtrInnerLoop_spec
        (b := b) (remBack := remBack) (bp_b := bp b) henv hb_lt hsum_le t
      set inProg := forRangeFoldProg fillBackPtrInnerBodyProg (rt, (b, (remBack, bp b))) cb ()
      have hs1 : StepSpec w (base + largeSpaceWhp c U V w n_max) t
          (fillBackPtrOuterStepProg (rt, b)) ((Memory.spec 0).clientState t inProg) (b + 1) := by
        simp only [fillBackPtrOuterStepProg, rt, mkHealRt, hlBase, hlW, hlCF, hlCB, hlGBits,
          hlOffBm, hlOffFb, pure_bind] at hin_vp ⊢
        refine (StepSpec.readPackedGen_eq hw (by omega) hfb_b (hfb_s b hb_lt.le)).bind <|
          (StepSpec.readPackedGen_eq hw (by omega) hfb_b (hfb_s (b + 1) hb_lt)).bind <|
          (StepSpec.readPackedGen_eq hw (by omega) hbm_b hbp_s).bind ?_
        simp only [hfb_adj b hb_lt, ↓reduceIte]
        split_ifs with hcf
        · exact StepSpec.bind ⟨rfl, rfl, hin_vp⟩ (.pure _ (b + 1))
        · have hrem0 : remBack = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hcf)
          simp only [inProg, hrem0, rt, mkHealRt, cb] at hin_vp ⊢
          exact StepSpec.bind ⟨rfl, rfl, hin_vp⟩ (.pure _ (b + 1))
      refine ⟨trivial, hs1.valid, ?_⟩
      rw [hs1.state_eq, hs1.result_eq]
      refine ⟨by omega, fun b' hb' j hj => ?_, fun a ha => (hin_out a ha).trans (hout a ha),
        hin_f.trans hfr⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hb' with hlt | rfl
      · exact (hin_oth b' (hlt.trans hb_lt) (by omega) j hj).trans (hprev b' hlt j hj)
      · exact hin_k j hj)
    ⟨rfl, hprev, hout, rfl⟩
  exact ⟨hfr', hvp, fun b' hb' => hprev' b' (by omega), hout'⟩

/-! ## Phase C Target-Evaluator Specification (`permEvalActDestProg` at `mode = 2`) -/

/-- Exact target-slot specification of `permEvalActDestProg` at `mode = 2` for `csrToFast`. -/
theorem csrPermute_eval_spec {c U V w n_max base : ℕ} {csr : CsrState}
    {s₀ : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hfb0 : csr.fbStart 0 = 0)
    (hfb_adj : ∀ b < numBucketsWhp n_max, csr.fbStart b ≤ csr.fbStart (b + 1))
    (hback_cb : ∀ b < numBucketsWhp n_max,
      (csr.fbStart (b + 1) - csr.fbStart b) - capFrontWhp n_max < capBackWhp n_max)
    (hbp_ps : buildBackPrefix (numBucketsWhp n_max) (capFrontWhp n_max) csr.fbStart
      (numBucketsWhp n_max) ≤ poolSizeWhp n_max)
    (hfb_mem : ∀ x ≤ numBucketsWhp n_max,
      readPacked (base + offFbStart c U V w n_max) (globalPtrBits n_max) w s₀.mem x = csr.fbStart x)
    (hbp_mem : ∀ b < numBucketsWhp n_max, ∀ k < capBackWhp n_max,
      readPacked (base + offBackPtr c U V w n_max) (globalPtrBits n_max) w s₀.mem
        (b * capBackWhp n_max + k) =
        if k < (csr.fbStart (b + 1) - csr.fbStart b) - capFrontWhp n_max then
          buildBackPrefix (numBucketsWhp n_max) (capFrontWhp n_max) csr.fbStart b + k
        else 0) :
    let M := numBucketsWhp n_max
    let cf := capFrontWhp n_max
    let bp := buildBackPrefix M cf csr.fbStart
    let bktCnt : ℕ → ℕ := fun b => if b < M then csr.fbStart (b + 1) - csr.fbStart b else 0
    let backPtr : ℕ → ℕ → ℕ := fun b k =>
      if b < M ∧ k < bktCnt b - cf then bp b + k else 0
    let act₀ : ℕ → Bool := fun i => decide (i < csr.fbStart M)
    let dest : ℕ → ℕ := fun i =>
      let b := csrBucketOfIdx csr.fbStart i M
      let loc := i - csr.fbStart b
      if loc < cf then b * cf + loc
      else M * cf + backPtr b (loc - cf)
    ∀ x < n_max, ∀ s' : Memory.State,
      (∀ a, (a < base + offQuotWhp c w n_max ∨ base + offLocState c U V w n_max ≤ a) →
        s'.mem a = s₀.mem a) →
      ((Memory.spec 0).clientResult s'
        (permEvalActDestProg ((mkPermRt c U V w n_max base, 2), x))).1 =
          (if act₀ x then 1 else 0) ∧
      (act₀ x = true →
        ((Memory.spec 0).clientResult s'
          (permEvalActDestProg ((mkPermRt c U V w n_max base, 2), x))).2 = dest x ∧
        dest x < n_max) := by
  intro M cf bp bktCnt backPtr act₀ dest x _ s' hout
  have hw := henv.2.1
  have hMcf_le : numBucketsWhp n_max * capFrontWhp n_max ≤ n_max :=
    (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (Nat.mul_div_le _ _)
  have ⟨hls_fb, hls_bp⟩ : offLocState c U V w n_max ≤ offFbStart c U V w n_max ∧
      offLocState c U V w n_max ≤ offBackPtr c U V w n_max := ⟨by wram_omega, by wram_omega⟩
  have hfb_s' (z : ℕ) (hz : z ≤ numBucketsWhp n_max) := (readPacked_congr hw
    (fun a ⟨ha1, _⟩ => hout a (Or.inr (by omega))) (Nat.lt_succ_of_le hz)).trans (hfb_mem z hz)
  have hbp_s' (b : ℕ) (hb : b < numBucketsWhp n_max) (k : ℕ) (hk : k < capBackWhp n_max) :
      readPacked (base + offBackPtr c U V w n_max) (globalPtrBits n_max) w s'.mem
        (b * capBackWhp n_max + k) = backPtr b k := by
    rw [readPacked_congr hw (fun a ⟨ha1, _⟩ => hout a (Or.inr (by omega)))
      (mul_add_lt_mul_bound hb hk), hbp_mem b hb k hk]
    simp [backPtr, bktCnt, M, cf, bp, hb]
  obtain ⟨_, hbp_adj, _, hbp_mono⟩ := backPrefix_spec M cf csr.fbStart
  rw [clientResult_permEvalActDestProg_of_ne_one henv (by decide) s']
  dsimp only [act₀, dest, M, cf]
  by_cases hxN : x < csr.fbStart (numBucketsWhp n_max)
  · obtain ⟨hb_x, hlo_x, hhi_x⟩ := csrBucketOfIdx_spec hfb0 hfb_adj _ le_rfl x hxN
    simp only [hfb_s' _ le_rfl, csrBucketOfIdx_congr hfb_s', hxN, decide_true, ↓reduceIte]
    set b_x := csrBucketOfIdx csr.fbStart x (numBucketsWhp n_max)
    simp only [hfb_s' b_x hb_x.le, hb_x, not_lt.mpr hlo_x, ↓reduceIte]
    by_cases hcf : x - csr.fbStart b_x < capFrontWhp n_max
    · simpa only [hcf, ↓reduceIte, true_and, true_implies] using
        (mul_add_lt_mul_bound hb_x hcf).trans_le hMcf_le
    · have hk_rem : x - csr.fbStart b_x - capFrontWhp n_max <
          (csr.fbStart (b_x + 1) - csr.fbStart b_x) - capFrontWhp n_max := by omega
      have hk_cb := hk_rem.trans (hback_cb b_x hb_x)
      have hbp_lt_ps : backPtr b_x (x - csr.fbStart b_x - capFrontWhp n_max) <
          poolSizeWhp n_max := by
        simp only [backPtr, bktCnt, bp, M, cf, hb_x, hk_rem, and_self, ↓reduceIte]
        exact (Nat.add_lt_add_left hk_rem _).trans_le <|
          (hbp_adj b_x hb_x).symm.le.trans ((hbp_mono (b_x + 1) M hb_x le_rfl).trans hbp_ps)
      simp only [hcf, hk_cb, hbp_s' b_x hb_x _ hk_cb, hbp_lt_ps, ↓reduceIte, true_and, true_implies]
      exact Nat.lt_sub_iff_add_lt'.mp hbp_lt_ps
  · simp [hfb_s' _ le_rfl, hxN]

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
