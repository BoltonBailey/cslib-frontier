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

/-!
# Final Bucket Metadata, Trie-Child Zeroing, and Header Finalization for `csrToFastGenProg`

This internal module implements Phases F and G of `csrToFastGenProg`:
* **`fillFinalBktMetaLoopProg`** (Phase F): writes final per-bucket scalar fields `0` and `2..9`
  in `offBktMeta` while preserving candidate salts at `16 * b + 1` and B+-tree root/alloc metadata
  at `16 * b + 10..15`.
* **`zeroTrieChildrenLoopProg`** (Phase G1): clears both epoch buffer tries' child arrays
  `offTrieChild0` and `offTrieChild1`.
* **`writeHealHdrsAndTrieMetaProg`** (Phase G2): clears root `nodeActive` flags in `offTrieMeta0`
  and `offTrieMeta1` and writes the fast-mode header words `base .. base + 15`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.fillFinalBktMetaLoopProg`,
  `zeroTrieChildrenLoopProg`, `writeHealHdrsAndTrieMetaProg`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_fillFinalBktMetaLoop`,
  `fillFinalBktMetaLoop_safe`, `fillFinalBktMetaLoop_spec`.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_zeroTrieChildrenLoop`,
  `zeroTrieChildrenLoop_safe`, `zeroTrieChildrenLoop_spec`.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_writeHealHdrsAndTrieMeta`,
  `writeHealHdrsAndTrieMetaProg_spec`.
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

/-! ## Phase F: `fillFinalBktMetaLoopProg` (write final bucket scalar fields `0, 2..9`) -/

@[irreducible] private def clampBktCntProg : (ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((lo, hi), n_max) => do
    let zero_v ← pure 0
    if lo ≤ hi then
      let d_cnt ← pure (hi - lo)
      if d_cnt ≤ n_max then pure d_cnt else pure zero_v
    else pure zero_v

private theorem realizes_clampBktCnt :
    Realizes .exact clampBktCntProg
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w _ _ => 0 < w) (fun _ _ => 0) := by
  unfold clampBktCntProg
  realize
  exact Nat.le_of_not_lt hc

/-- Single bucket step of `fillFinalBktMetaLoopProg`. -/
@[irreducible] def fillFinalBktMetaStepProg : HealRt × ℕ → Memory.Prog ℕ
  | (rt, b_in) => do
    let b ← pure b_in; let zero_v ← pure 0; let one_v ← pure 1; let b1 ← pure (b + one_v)
    let lo ← readPackedGenProg (((hlBase rt, hlOffFb rt), (hlGBits rt, hlW rt)), b)
    let hi ← readPackedGenProg (((hlBase rt, hlOffFb rt), (hlGBits rt, hlW rt)), b1)
    let cnt_v ← clampBktCntProg ((lo, hi), hlNMax rt)
    let i0 ← pure (16 * b); let i2 ← pure (16 * b + 2); let i3 ← pure (16 * b + 3)
    let i4 ← pure (16 * b + 4); let i5 ← pure (16 * b + 5); let i6 ← pure (16 * b + 6)
    let i7 ← pure (16 * b + 7); let i8 ← pure (16 * b + 8); let i9 ← pure (16 * b + 9)
    writePackedGenProg ((((hlBase rt, hlOffBm rt), (hlGBits rt, hlW rt)), i2), zero_v)
    writePackedGenProg ((((hlBase rt, hlOffBm rt), (hlGBits rt, hlW rt)), i4), one_v)
    writePackedGenProg ((((hlBase rt, hlOffBm rt), (hlGBits rt, hlW rt)), i5), zero_v)
    writePackedGenProg ((((hlBase rt, hlOffBm rt), (hlGBits rt, hlW rt)), i6), zero_v)
    writePackedGenProg ((((hlBase rt, hlOffBm rt), (hlGBits rt, hlW rt)), i7), zero_v)
    writePackedGenProg ((((hlBase rt, hlOffBm rt), (hlGBits rt, hlW rt)), i8), zero_v)
    writePackedGenProg ((((hlBase rt, hlOffBm rt), (hlGBits rt, hlW rt)), i9), zero_v)
    writePackedGenProg ((((hlBase rt, hlOffBm rt), (hlGBits rt, hlW rt)), i0), cnt_v)
    writePackedGenProg ((((hlBase rt, hlOffBm rt), (hlGBits rt, hlW rt)), i3), cnt_v)
    pure b1

private theorem memoryCost_fillFinalBktMetaStep_pos (d : HealRt × ℕ) (s : Memory.State) :
    0 < memoryCost (fillFinalBktMetaStepProg d) s := by
  rcases d with ⟨rt, b⟩
  unfold fillFinalBktMetaStepProg
  simp only [pure_bind, memoryCost_bind', memoryCost_readPackedGen]; omega

private theorem realizes_fillFinalBktMetaStep :
    Realizes .exact fillFinalBktMetaStepProg
      (WordEncoding.encode (α := HealRt × ℕ)) (WordEncoding.encode (α := ℕ))
      HealBktStepPre (fun _ _ => 0) := by
  unfold fillFinalBktMetaStepProg
  realize [realizes_readPackedGen, realizes_clampBktCnt, realizes_writePackedGen] cases ⟨rt, b⟩
  all_goals
    obtain ⟨⟨c, U, V, w₀, n_max, henv, heq_rt⟩, hb_lt⟩ := h
    obtain rfl := henv.2.2.1
    generalize hlBase rt = base at henv heq_rt
    subst heq_rt
    obtain ⟨hM_lt, h16M, _, _, _, _, _, hgk⟩ := hl_bounds henv
    dsimp only [mkHealRt, hlBase, hlW, hlM, hlGBits, hlOffBm, hlOffFb] at *
    first
    | exact henv.2.1 | exact henv.fits_const (by decide) | exact henv.fits_of_le_n_max (by omega)
    | exact henv.packed_safe_of_le hgk (by omega) (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.2.2.1
    | exact henv.bktMeta_safe (by omega)

/-- Loop writing final bucket scalar metadata across `rem` buckets. -/
@[irreducible] def fillFinalBktMetaLoopProg : (HealRt × ℕ) × ℕ → Memory.Prog ℕ
  | ((rt, b₀), rem) => iterate fillFinalBktMetaStepProg rt rem b₀

/-- `Realizes .exact` certificate for `fillFinalBktMetaLoopProg`. -/
theorem realizes_fillFinalBktMetaLoop :
    Realizes .exact fillFinalBktMetaLoopProg
      (WordEncoding.encode (α := (HealRt × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w ((rt, b₀), rem) s =>
        iterationSafe fillFinalBktMetaStepProg HealBktStepPre w rt rem b₀ s) (fun _ _ => 0) := by
  unfold fillFinalBktMetaLoopProg
  exact Realizes.iterate₀ (WordEncoding.encode (α := HealRt)) (WordEncoding.encode (α := ℕ))
    realizes_fillFinalBktMetaStep memoryCost_fillFinalBktMetaStep_pos

/-- Loop-safety invariant for `fillFinalBktMetaLoopProg`. -/
theorem fillFinalBktMetaLoop_safe {c U V w n_max base : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) :
    let rt := mkHealRt c U V w n_max base
    ∀ rem b₀ (s : Memory.State),
      b₀ + rem ≤ numBucketsWhp n_max →
      iterationSafe fillFinalBktMetaStepProg HealBktStepPre w rt rem b₀ s :=
  iterationSafe_of_stateless_step fillFinalBktMetaStepProg HealBktStepPre
    (fun _ hb _ => ⟨⟨c, U, V, w, n_max, henv, rfl⟩, hb⟩)
    (fun _ _ _ => by
      unfold fillFinalBktMetaStepProg
      simp only [pure_bind, clientResult_bind, StateTransitionSpec.clientResult_pure])

private def bktMeta9Mem (base bm gBits w : ℕ) (m : ℕ → ℕ) (b cnt : ℕ) : ℕ → ℕ :=
  let wp := writePacked (base + bm) gBits w
  wp (wp (wp (wp (wp (wp (wp (wp (wp m
    (16 * b + 2) 0) (16 * b + 4) 1) (16 * b + 5) 0) (16 * b + 6) 0)
    (16 * b + 7) 0) (16 * b + 8) 0) (16 * b + 9) 0) (16 * b) cnt) (16 * b + 3) cnt

private abbrev BktMetaInit (base bm gBits w : ℕ) (m : ℕ → ℕ) (b cnt : ℕ) : Prop :=
  let r := readPacked (base + bm) gBits w m
  r (16 * b + 0) = cnt ∧ r (16 * b + 2) = 0 ∧ r (16 * b + 3) = cnt ∧
  r (16 * b + 4) = 1 ∧ r (16 * b + 5) = 0 ∧ r (16 * b + 6) = 0 ∧
  r (16 * b + 7) = 0 ∧ r (16 * b + 8) = 0 ∧ r (16 * b + 9) = 0

private theorem bktMeta9_mem_spec {base bm gBits w M b cnt : ℕ} {m : ℕ → ℕ}
    (hw : 0 < w) (hb_lt : b < M)
    (h0_pow : 0 < 2 ^ gBits) (h1_pow : 1 < 2 ^ gBits) (hcnt_pow : cnt < 2 ^ gBits) :
    let m1 := bktMeta9Mem base bm gBits w m b cnt
    BktMetaInit base bm gBits w m1 b cnt ∧
    (∀ idx, (∀ r < 10, r ≠ 1 → idx ≠ 16 * b + r) →
      readPacked (base + bm) gBits w m1 idx = readPacked (base + bm) gBits w m idx) ∧
    (∀ a, (a < base + bm ∨ base + bm + packedWords (16 * M) gBits w ≤ a) → m1 a = m a) := by
  have rwp {m' i j v} (hv : v < 2 ^ gBits) :
      readPacked (base + bm) gBits w (writePacked (base + bm) gBits w m' i v) j =
        if j = i then v else readPacked (base + bm) gBits w m' j := by
    by_cases h : j = i <;>
      simp [h, readPacked_writePacked_self, readPacked_writePacked_of_ne, hw, hv]
  refine ⟨by simp only [BktMetaInit, bktMeta9Mem, rwp hcnt_pow, rwp h0_pow, rwp h1_pow]; grind,
    fun idx hidx => by
      simp only [bktMeta9Mem, rwp hcnt_pow, rwp h0_pow, rwp h1_pow]
      have hne (r : ℕ) (hr : r < 10 := by decide) (hr1 : r ≠ 1 := by decide) : idx ≠ 16 * b + r :=
        hidx r hr hr1
      simp only [hne 3, hne 9, hne 8, hne 7, hne 6, hne 5, hne 4, hne 2,
        show idx ≠ 16 * b by simpa using hne 0, ↓reduceIte],
    fun a ha => by
      dsimp only [bktMeta9Mem]
      repeat rw [writePacked_outside hw _ (by omega : _ < 16 * M) _ (by omega)]⟩

/-- Exact memory specification of `fillFinalBktMetaLoopProg`. -/
theorem fillFinalBktMetaLoop_spec {c U V w n_max base : ℕ} {fbStart : ℕ → ℕ}
    {s₀ : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hfb_adj : ∀ b < numBucketsWhp n_max,
      fbStart b ≤ fbStart (b + 1) ∧ fbStart (b + 1) - fbStart b ≤ n_max)
    (hfb_mem : ∀ x ≤ numBucketsWhp n_max,
      readPacked (base + offFbStart c U V w n_max) (globalPtrBits n_max) w s₀.mem x = fbStart x) :
    let rt := mkHealRt c U V w n_max base
    let M := numBucketsWhp n_max
    let gBits := globalPtrBits n_max
    let bm := offBktMeta c U V w n_max
    ∀ rem b₀ (s : Memory.State),
      b₀ + rem ≤ M →
      (∀ b < b₀,
        let cnt := fbStart (b + 1) - fbStart b
        readPacked (base + bm) gBits w s.mem (16 * b + 0) = cnt ∧
        readPacked (base + bm) gBits w s.mem (16 * b + 2) = 0 ∧
        readPacked (base + bm) gBits w s.mem (16 * b + 3) = cnt ∧
        readPacked (base + bm) gBits w s.mem (16 * b + 4) = 1 ∧
        readPacked (base + bm) gBits w s.mem (16 * b + 5) = 0 ∧
        readPacked (base + bm) gBits w s.mem (16 * b + 6) = 0 ∧
        readPacked (base + bm) gBits w s.mem (16 * b + 7) = 0 ∧
        readPacked (base + bm) gBits w s.mem (16 * b + 8) = 0 ∧
        readPacked (base + bm) gBits w s.mem (16 * b + 9) = 0) →
      (∀ idx < 16 * M, (idx % 16 = 1 ∨ 10 ≤ idx % 16) →
        readPacked (base + bm) gBits w s.mem idx = readPacked (base + bm) gBits w s₀.mem idx) →
      (∀ a, (a < base + bm ∨ base + offFbStart c U V w n_max ≤ a) → s.mem a = s₀.mem a) →
      let prog := fillFinalBktMetaLoopProg ((rt, b₀), rem)
      let s' := (Memory.spec 0).clientState s prog
      s'.frontier = s.frontier ∧
      ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
      (∀ b < b₀ + rem,
        let cnt := fbStart (b + 1) - fbStart b
        readPacked (base + bm) gBits w s'.mem (16 * b + 0) = cnt ∧
        readPacked (base + bm) gBits w s'.mem (16 * b + 2) = 0 ∧
        readPacked (base + bm) gBits w s'.mem (16 * b + 3) = cnt ∧
        readPacked (base + bm) gBits w s'.mem (16 * b + 4) = 1 ∧
        readPacked (base + bm) gBits w s'.mem (16 * b + 5) = 0 ∧
        readPacked (base + bm) gBits w s'.mem (16 * b + 6) = 0 ∧
        readPacked (base + bm) gBits w s'.mem (16 * b + 7) = 0 ∧
        readPacked (base + bm) gBits w s'.mem (16 * b + 8) = 0 ∧
        readPacked (base + bm) gBits w s'.mem (16 * b + 9) = 0) ∧
      (∀ idx < 16 * M, (idx % 16 = 1 ∨ 10 ≤ idx % 16) →
        readPacked (base + bm) gBits w s'.mem idx = readPacked (base + bm) gBits w s₀.mem idx) ∧
      (∀ a, (a < base + bm ∨ base + offFbStart c U V w n_max ≤ a) → s'.mem a = s₀.mem a) := by
  intro rt M gBits bm rem b₀ s hle hprev hkeep hout
  have hw := henv.2.1
  obtain ⟨_, _, _, _, _, _, _, hgk⟩ := hl_bounds henv
  obtain ⟨hbm_b, hfb_b, _, _⟩ := WhpLargeEnv.bktMeta_fbStart_seg c U V w n_max base
  have hbm_end : bm + packedWords (16 * M) gBits w = offFbStart c U V w n_max := rfl
  have h1_pow : 1 < 2 ^ gBits := Nat.one_lt_two_pow (globalPtrBits_pos_of_large henv.2.2.2.1).ne'
  unfold fillFinalBktMetaLoopProg
  obtain ⟨-, hvp, hb_eq, hprev', hkeep', hout', hfr'⟩ := validProg_iterate_of_inv (w := w)
    (F := base + largeSpaceWhp c U V w n_max) (body := fillFinalBktMetaStepProg) (d := rt)
    (n := rem) (safe := fun _ _ _ => True) (a := b₀) (s := s)
    (fun k b t => b = b₀ + k ∧
      (∀ b' < b, BktMetaInit base bm gBits w t.mem b' (fbStart (b' + 1) - fbStart b')) ∧
      (∀ idx < 16 * M, (idx % 16 = 1 ∨ 10 ≤ idx % 16) →
        readPacked (base + bm) gBits w t.mem idx = readPacked (base + bm) gBits w s₀.mem idx) ∧
      (∀ a, (a < base + bm ∨ base + offFbStart c U V w n_max ≤ a) → t.mem a = s₀.mem a) ∧
      t.frontier = s.frontier)
    (fun k hk b t ⟨hb, hprev, hkeep, hout, hfr⟩ => by
      have hb_lt : b < M := by omega
      have hfb_s (x : ℕ) (hx : x ≤ M) := (readPacked_congr hw
        (fun a ⟨ha1, _⟩ => hout a (Or.inr ha1)) (Nat.lt_succ_of_le hx)).trans (hfb_mem x hx)
      obtain ⟨hlo_hi, hcnt_le⟩ := hfb_adj b hb_lt
      set m1 := bktMeta9Mem base bm gBits w t.mem b (fbStart (b + 1) - fbStart b)
      have hs1 : StepSpec w (base + largeSpaceWhp c U V w n_max) t
          (fillFinalBktMetaStepProg (rt, b)) ⟨m1, t.frontier⟩ (b + 1) := by
        simp only [fillFinalBktMetaStepProg, rt, mkHealRt, hlBase, hlW, hlNMax, hlGBits, hlOffBm,
          hlOffFb, pure_bind]
        refine (StepSpec.readPackedGen_eq hw (by omega) hfb_b (hfb_s b hb_lt.le)).bind <|
          (StepSpec.readPackedGen_eq hw (by omega) hfb_b (hfb_s (b + 1) hb_lt)).bind ?_
        simp only [clampBktCntProg, pure_bind, hlo_hi, hcnt_le, ↓reduceIte]
        repeat refine (StepSpec.writePackedGen (N := 16 * M) hw hgk (by omega) hbm_b).bind ?_
        dsimp only [m1, bktMeta9Mem, bm, gBits]
        exact .pure _ _
      obtain ⟨hself_m1, hne_m1, hout_m1⟩ := bktMeta9_mem_spec (base := base) (bm := bm)
        (m := t.mem) hw hb_lt (Nat.two_pow_pos _) h1_pow
        (lt_two_pow_globalPtrBits_of_le_n_max hcnt_le)
      refine ⟨trivial, hs1.valid, ?_⟩
      rw [hs1.state_eq, hs1.result_eq]
      refine ⟨by omega, fun b' hb' => ?_, fun idx hidx hmod =>
          (hne_m1 idx fun r hr hr1 => by omega).trans (hkeep idx hidx hmod),
        fun a ha => (hout_m1 a (by omega)).trans (hout a ha), hfr⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hb' with hlt | rfl
      · simpa (disch := decide) only [BktMetaInit,
          show ∀ r < 10, readPacked (base + bm) gBits w m1 (16 * b' + r) =
            readPacked (base + bm) gBits w t.mem (16 * b' + r) from
            fun r hr => hne_m1 _ fun r' hr' _ => by omega] using hprev b' hlt
      · exact hself_m1)
    ⟨rfl, hprev, hkeep, hout, rfl⟩
  exact ⟨hfr', hvp, fun b' hb' => hprev' b' (by omega), hkeep', hout'⟩

/-! ## Phase G: `zeroTrieChildrenLoopProg` and `writeHealHdrsAndTrieMetaProg` -/

/-- Single index step of `zeroTrieChildrenLoopProg`. -/
@[irreducible] def zeroTrieChildrenStepProg : (HealRt × (ℕ × ℕ)) × ℕ → Memory.Prog ℕ
  | ((rt, (tc0_in, tc1_in)), idx_in) => do
    let tc0 ← pure tc0_in; let tc1 ← pure tc1_in; let idx ← pure idx_in
    let zero_v ← pure 0; let one_v ← pure 1
    writePackedGenProg ((((hlBase rt, tc0), (hlGBits rt, hlW rt)), idx), zero_v)
    writePackedGenProg ((((hlBase rt, tc1), (hlGBits rt, hlW rt)), idx), zero_v)
    pure (idx + one_v)

private theorem memoryCost_zeroTrieChildrenStep_pos
    (d : (HealRt × (ℕ × ℕ)) × ℕ) (s : Memory.State) :
    0 < memoryCost (zeroTrieChildrenStepProg d) s := by
  rcases d with ⟨⟨rt, tc0, tc1⟩, idx⟩
  unfold zeroTrieChildrenStepProg
  simp only [pure_bind, memoryCost_bind', memoryCost_writePackedGen]; omega

/-- Precondition for `zeroTrieChildrenStepProg`. -/
@[expose] def ZeroTrieChildrenPre (w : ℕ) : (HealRt × (ℕ × ℕ)) × ℕ → Memory.State → Prop
  | ((rt, (tc0, tc1)), idx), _s =>
    ∃ c U V w₀ n_max,
      WhpLargeEnv c U V w₀ n_max w (hlBase rt) ∧ rt = mkHealRt c U V w₀ n_max (hlBase rt) ∧
      tc0 = offTrieChild0 c U V w₀ n_max ∧ tc1 = offTrieChild1 c U V w₀ n_max ∧
      idx < trieChildEntriesWhp c n_max

private theorem realizes_zeroTrieChildrenStep :
    Realizes .exact zeroTrieChildrenStepProg
      (WordEncoding.encode (α := (HealRt × (ℕ × ℕ)) × ℕ)) (WordEncoding.encode (α := ℕ))
      ZeroTrieChildrenPre (fun _ _ => 0) := by
  unfold zeroTrieChildrenStepProg
  realize [realizes_writePackedGen] cases ⟨⟨rt, ⟨tc0, tc1⟩⟩, idx⟩
  all_goals
    obtain ⟨c, U, V, w₀, n_max, henv, heq_rt, rfl, rfl, hidx_lt⟩ := h
    obtain rfl := henv.2.2.1
    generalize hlBase rt = base at henv heq_rt
    subst heq_rt
    obtain ⟨_, _, _, _, _, htc_le, _, hgk⟩ := hl_bounds henv
    have hseg := WhpLargeEnv.seg_end_le c U V w n_max
    dsimp only [mkHealRt, hlBase, hlW, hlGBits] at *
    first
    | exact henv.fits_const (by decide) | exact henv.fits_of_le_n_max (by omega)
    | exact henv.packed_safe_of_le hgk hidx_lt hseg.2.2.2.2.2.2.2.2.2.2.2.2.1
    | exact henv.packed_safe_of_le hgk hidx_lt hseg.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Loop zeroing `offTrieChild0` and `offTrieChild1`. -/
@[irreducible] def zeroTrieChildrenLoopProg :
    ((HealRt × (ℕ × ℕ)) × ℕ) × ℕ → Memory.Prog ℕ
  | ((cfg, i₀), rem) => iterate zeroTrieChildrenStepProg cfg rem i₀

/-- `Realizes .exact` certificate for `zeroTrieChildrenLoopProg`. -/
theorem realizes_zeroTrieChildrenLoop :
    Realizes .exact zeroTrieChildrenLoopProg
      (WordEncoding.encode (α := ((HealRt × (ℕ × ℕ)) × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w ((cfg, i₀), rem) s =>
        iterationSafe zeroTrieChildrenStepProg ZeroTrieChildrenPre w cfg rem i₀ s)
      (fun _ _ => 0) := by
  unfold zeroTrieChildrenLoopProg
  exact Realizes.iterate₀ (WordEncoding.encode (α := HealRt × (ℕ × ℕ)))
    (WordEncoding.encode (α := ℕ)) realizes_zeroTrieChildrenStep memoryCost_zeroTrieChildrenStep_pos

/-- Loop-safety invariant for `zeroTrieChildrenLoopProg`. -/
theorem zeroTrieChildrenLoop_safe {c U V w n_max base : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) :
    let rt := mkHealRt c U V w n_max base
    let tc0 := offTrieChild0 c U V w n_max
    let tc1 := offTrieChild1 c U V w n_max
    ∀ rem i₀ (s : Memory.State),
      i₀ + rem ≤ trieChildEntriesWhp c n_max →
      iterationSafe zeroTrieChildrenStepProg ZeroTrieChildrenPre w (rt, (tc0, tc1)) rem i₀ s :=
  iterationSafe_of_stateless_step zeroTrieChildrenStepProg ZeroTrieChildrenPre
    (fun _ hi _ => ⟨c, U, V, w, n_max, henv, rfl, rfl, rfl, hi⟩)
    (fun _ _ _ => by
      unfold zeroTrieChildrenStepProg
      simp only [pure_bind, clientResult_bind, StateTransitionSpec.clientResult_pure])

/-- Exact memory specification of `zeroTrieChildrenLoopProg`. -/
theorem zeroTrieChildrenLoop_spec {c U V w n_max base : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) :
    let rt := mkHealRt c U V w n_max base
    let tc0 := offTrieChild0 c U V w n_max
    let tc1 := offTrieChild1 c U V w n_max
    let tce := trieChildEntriesWhp c n_max
    let gBits := globalPtrBits n_max
    ∀ rem i₀ (s : Memory.State),
      i₀ + rem ≤ tce →
      (∀ idx < i₀,
        readPacked (base + tc0) gBits w s.mem idx = 0 ∧
        readPacked (base + tc1) gBits w s.mem idx = 0) →
      let prog := zeroTrieChildrenLoopProg (((rt, (tc0, tc1)), i₀), rem)
      let s' := (Memory.spec 0).clientState s prog
      s'.frontier = s.frontier ∧
      ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
      (∀ idx < i₀ + rem,
        readPacked (base + tc0) gBits w s'.mem idx = 0 ∧
        readPacked (base + tc1) gBits w s'.mem idx = 0) ∧
      (∀ a, (a < base + tc0 ∨ base + offTrieMeta0 c U V w n_max ≤ a) → s'.mem a = s.mem a) := by
  intro rt tc0 tc1 tce gBits rem i₀ s hle hprev
  have hw := henv.2.1
  obtain ⟨_, _, _, _, _, _, _, hgk⟩ := hl_bounds henv
  have hseg := WhpLargeEnv.seg_end_le c U V w n_max
  have htc0_end : tc0 + packedWords tce gBits w = tc1 := rfl
  have htc1_end : tc1 + packedWords tce gBits w = offTrieMeta0 c U V w n_max := rfl
  unfold zeroTrieChildrenLoopProg
  obtain ⟨-, hvp, hi_eq, hprev', hout', hfr'⟩ := validProg_iterate_of_inv (w := w)
    (F := base + largeSpaceWhp c U V w n_max) (body := zeroTrieChildrenStepProg)
    (d := (rt, (tc0, tc1))) (n := rem) (safe := fun _ _ _ => True) (a := i₀) (s := s)
    (fun k i t => i = i₀ + k ∧
      (∀ idx < i, readPacked (base + tc0) gBits w t.mem idx = 0 ∧
        readPacked (base + tc1) gBits w t.mem idx = 0) ∧
      (∀ a, (a < base + tc0 ∨ base + offTrieMeta0 c U V w n_max ≤ a) → t.mem a = s.mem a) ∧
      t.frontier = s.frontier)
    (fun k hk i t ⟨hi, hprev, hout, hfr⟩ => by
      have hi_lt : i < tce := by omega
      have hs1 : StepSpec w (base + largeSpaceWhp c U V w n_max) t
          (zeroTrieChildrenStepProg ((rt, (tc0, tc1)), i))
          ⟨writePacked (base + tc1) gBits w (writePacked (base + tc0) gBits w t.mem i 0) i 0,
            t.frontier⟩ (i + 1) := by
        simp only [zeroTrieChildrenStepProg, rt, mkHealRt, hlBase, hlW, hlGBits, pure_bind]
        exact (StepSpec.writePackedGen hw hgk hi_lt
            (seg_add_le (base := base) hseg.2.2.2.2.2.2.2.2.2.2.2.2.1)).bind <|
          (StepSpec.writePackedGen hw hgk hi_lt
            (seg_add_le (base := base) hseg.2.2.2.2.2.2.2.2.2.2.2.2.2.1)).bind (.pure _ _)
      refine ⟨trivial, hs1.valid, ?_⟩
      rw [hs1.state_eq, hs1.result_eq]
      dsimp only
      refine ⟨by omega, fun idx hidx => ?_, fun a ha => by
        rw [writePacked_outside hw _ hi_lt _ (by omega),
          writePacked_outside hw _ hi_lt _ (by omega), hout a ha], hfr⟩
      rw [readPacked_writePacked_disjoint (N_r := tce) hw (by omega) hi_lt (Or.inl (by omega))]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | rfl
      · exact ⟨(readPacked_writePacked_of_ne hw _ (by omega) _).trans (hprev idx hlt).1,
          (readPacked_writePacked_of_ne hw _ (by omega) _).trans
            ((readPacked_writePacked_disjoint (N_r := tce) hw (by omega) hi_lt
              (Or.inr (by omega))).trans (hprev idx hlt).2)⟩
      · simp only [readPacked_writePacked_self _ _ _ _ _ (Nat.two_pow_pos _), and_self])
    ⟨rfl, hprev, fun _ _ => rfl, rfl⟩
  exact ⟨hfr', hvp, fun idx hidx => hprev' idx (by omega), hout'⟩

/-- Compact 2-word subroutine writing the 16 fast-mode header words at `base .. base + 15`. -/
@[irreducible] private def writeHealHdrs16Prog : ℕ × ℕ → Memory.Prog Unit
  | (base, freeTop) => do
    let zero_v ← pure 0; let one_v ← pure 1; let five_v ← pure 5
    let a1 ← pure (base + 1); let a2 ← pure (base + 2); let a3 ← pure (base + 3)
    let a4 ← pure (base + 4); let a5 ← pure (base + 5); let a6 ← pure (base + 6)
    let a7 ← pure (base + 7); let a8 ← pure (base + 8); let a9 ← pure (base + 9)
    let a10 ← pure (base + 10); let a11 ← pure (base + 11); let a12 ← pure (base + 12)
    let a13 ← pure (base + 13); let a14 ← pure (base + 14); let a15 ← pure (base + 15)
    Memory.write base one_v; Memory.write a1 freeTop; Memory.write a2 zero_v; Memory.write a3 zero_v
    Memory.write a4 five_v; Memory.write a5 zero_v; Memory.write a6 zero_v; Memory.write a7 zero_v
    Memory.write a8 zero_v; Memory.write a9 zero_v; Memory.write a10 zero_v; Memory.write a11 zero_v
    Memory.write a12 one_v; Memory.write a13 zero_v; Memory.write a14 one_v; Memory.write a15 zero_v

private theorem realizes_writeHealHdrs16 :
    Realizes .exact writeHealHdrs16Prog
      (WordEncoding.encode (α := ℕ × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (base, _) _ => 3 ≤ w ∧ Fits w (base + 15)) (fun _ _ => 0) := by
  unfold writeHealHdrs16Prog
  realize cases ⟨base, freeTop⟩
  all_goals
    have hpow8 : 8 ≤ 2 ^ w :=
      (by decide : 8 = 2 ^ 3).le.trans (Nat.pow_le_pow_right (by decide) h.1)
    first | exact Nat.lt_of_lt_of_le (by decide) hpow8 | exact Nat.lt_of_le_of_lt (by omega) h.2

/-- Clear root `nodeActive` flags in `offTrieMeta0`/`offTrieMeta1` and write the 16 fast-mode
header words at `base .. base + 15`. -/
@[irreducible] def writeHealHdrsAndTrieMetaProg :
    (HealRt × (ℕ × ℕ)) × ℕ → Memory.Prog Unit
  | ((rt, (tm0_in, tm1_in)), freeTop_in) => do
    let base ← pure (hlBase rt)
    let tm0 ← pure tm0_in; let tm1 ← pure tm1_in; let freeTop ← pure freeTop_in
    let zero_v ← pure 0; let two_v ← pure 2
    writePackedGenProg ((((base, tm0), (hlGBits rt, hlW rt)), two_v), zero_v)
    writePackedGenProg ((((base, tm1), (hlGBits rt, hlW rt)), two_v), zero_v)
    writeHealHdrs16Prog (base, freeTop)

/-- Precondition for `writeHealHdrsAndTrieMetaProg`. -/
@[expose] def WriteHealHdrsPre (w : ℕ) :
    (HealRt × (ℕ × ℕ)) × ℕ → Memory.State → Prop
  | ((rt, (tm0, tm1)), _freeTop), _s =>
    ∃ c U V w₀ n_max,
      WhpLargeEnv c U V w₀ n_max w (hlBase rt) ∧ rt = mkHealRt c U V w₀ n_max (hlBase rt) ∧
      tm0 = offTrieMeta0 c U V w₀ n_max ∧ tm1 = offTrieMeta1 c U V w₀ n_max

/-- `Realizes .exact` certificate for `writeHealHdrsAndTrieMetaProg`. -/
theorem realizes_writeHealHdrsAndTrieMeta :
    Realizes .exact writeHealHdrsAndTrieMetaProg
      (WordEncoding.encode (α := (HealRt × (ℕ × ℕ)) × ℕ)) (WordEncoding.encode (α := Unit))
      WriteHealHdrsPre (fun _ _ => 0) := by
  unfold writeHealHdrsAndTrieMetaProg
  realize [realizes_writePackedGen, realizes_writeHealHdrs16] cases ⟨⟨rt, ⟨tm0, tm1⟩⟩, freeTop⟩
  all_goals
    obtain ⟨c, U, V, w₀, n_max, henv, heq_rt, rfl, rfl⟩ := h
    obtain rfl := henv.2.2.1
    generalize hlBase rt = base at henv heq_rt
    subst heq_rt
    obtain ⟨_, _, _, _, _, _, hw3, hgk⟩ := hl_bounds henv
    have h2_lt : 2 < 6 * maxTrieNodesWhp c n_max := by dsimp only [maxTrieNodesWhp]; omega
    have hseg := WhpLargeEnv.seg_end_le c U V w n_max
    dsimp only [mkHealRt, hlBase, hlW, hlGBits] at *
    first
    | exact hw3 | exact henv.fits_const (by decide)
    | exact henv.fits_hdr_addr (off := 15) (by decide)
    | exact henv.packed_safe_of_le hgk h2_lt hseg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    | exact henv.packed_safe_of_le hgk h2_lt hseg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Exact memory specification of `writeHealHdrsAndTrieMetaProg`. -/
theorem writeHealHdrsAndTrieMetaProg_spec {c U V w n_max base freeTop : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hft_fit : Fits w freeTop) (s : Memory.State) :
    let rt := mkHealRt c U V w n_max base
    let tm0 := offTrieMeta0 c U V w n_max
    let tm1 := offTrieMeta1 c U V w n_max
    let gBits := globalPtrBits n_max
    let prog := writeHealHdrsAndTrieMetaProg ((rt, (tm0, tm1)), freeTop)
    let s' := (Memory.spec 0).clientState s prog
    s'.frontier = s.frontier ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    s'.mem (base + hdrMode) = 1 ∧
    s'.mem (base + hdrPoolFreeTop) = freeTop ∧
    s'.mem (base + hdrCurEp) = 0 ∧
    s'.mem (base + hdrEpochClock) = 0 ∧
    s'.mem (base + hdrRebStage) = 5 ∧
    s'.mem (base + hdrStageCursor) = 0 ∧
    s'.mem (base + hdrDirtyCount) = 0 ∧
    s'.mem (base + hdrDirtyIdx) = 0 ∧
    s'.mem (base + hdrRebCandSalt) = 0 ∧
    s'.mem (base + hdrRebScanCursor) = 0 ∧
    s'.mem (base + hdrRebInsCount) = 0 ∧
    s'.mem (base + hdrRebCollision) = 0 ∧
    s'.mem (base + hdrBuf0NodeAlloc) = 1 ∧
    s'.mem (base + hdrBuf0ItemAlloc) = 0 ∧
    s'.mem (base + hdrBuf1NodeAlloc) = 1 ∧
    s'.mem (base + hdrBuf1ItemAlloc) = 0 ∧
    readPacked (base + tm0) gBits w s'.mem 2 = 0 ∧
    readPacked (base + tm1) gBits w s'.mem 2 = 0 ∧
    (∀ a, (a < base ∨ (base + 16 ≤ a ∧ a < base + tm0) ∨
        base + offTrieItems0 c U V w n_max ≤ a) → s'.mem a = s.mem a) := by
  intro rt tm0 tm1 gBits
  have hw := henv.2.1
  obtain ⟨_, _, _, _, _, _, hw3, hgk⟩ := hl_bounds henv
  have h2_lt : 2 < 6 * maxTrieNodesWhp c n_max := by dsimp only [maxTrieNodesWhp]; omega
  have hseg := WhpLargeEnv.seg_end_le c U V w n_max
  have ⟨htm0_end, htm1_end⟩ : tm0 + packedWords (6 * maxTrieNodesWhp c n_max) gBits w = tm1 ∧
      tm1 + packedWords (6 * maxTrieNodesWhp c n_max) gBits w = offTrieItems0 c U V w n_max :=
    ⟨rfl, rfl⟩
  have h32_tm0 : 32 ≤ tm0 := by
    have := largeOffsetChain c U V w n_max
    dsimp only [tm0, offHashBkt] at *; omega
  have h32_sp := headerWords_le_largeSpaceWhp c U V w n_max
  set m_tm1 := writePacked (base + tm1) gBits w (writePacked (base + tm0) gBits w s.mem 2 0) 2 0
  let vs : List ℕ := [1, freeTop, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0]
  have h16 : writeHealHdrs16Prog (base, freeTop) = Block.writeList base vs := by
    simp only [writeHealHdrs16Prog, vs, pure_bind, Block.writeList_cons, Block.writeList_nil,
      show (fun _ : Unit => (pure () : Memory.Prog Unit)) = pure from rfl, bind_pure,
      Nat.add_assoc, Nat.reduceAdd]
  have hpow8 : 8 ≤ 2 ^ w := (by decide : 8 = 2 ^ 3).le.trans (Nat.pow_le_pow_right (by decide) hw3)
  set s16 := (Memory.spec 0).clientState ⟨m_tm1, s.frontier⟩ (Block.writeList base vs)
  have hm (k : ℕ) (hk : k < 16 := by decide) : s16.mem (base + k) = vs[k]'hk :=
    Block.holdsList_writeList 0 base vs ⟨m_tm1, s.frontier⟩ ⟨k, hk⟩
  have hm_ge16 (a : ℕ) (ha : a < base ∨ base + 16 ≤ a) : s16.mem a = m_tm1 a := by
    simp only [s16, ← h16, writeHealHdrs16Prog, pure_bind, clientState_bind, clientState_write]
    repeat rw [Function.update_of_ne (by omega)]
  have hstep : StepSpec w (base + largeSpaceWhp c U V w n_max) s
      (writeHealHdrsAndTrieMetaProg ((rt, (tm0, tm1)), freeTop)) s16 () := by
    simp only [writeHealHdrsAndTrieMetaProg, rt, mkHealRt, hlBase, hlW, hlGBits, pure_bind, h16]
    exact (StepSpec.writePackedGen hw hgk h2_lt
        (seg_add_le hseg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)).bind <|
      (StepSpec.writePackedGen hw hgk h2_lt
        (seg_add_le hseg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)).bind
        ⟨rfl, rfl, fun ⟨_, hf⟩ => Block.validHistory_writeList w base vs _
          (by dsimp only [vs, List.length] at hf ⊢; omega)
          fun v hv => by
            simp only [vs, List.mem_cons, List.not_mem_nil, or_false] at hv
            grind [Fits]⟩
  refine ⟨hstep.state_eq ▸ Block.clientState_writeList_frontier 0 base vs _, hstep.valid, ?_⟩
  rw [hstep.state_eq]
  refine ⟨hm 0, hm 1, hm 2, hm 3, hm 4, hm 5, hm 6, hm 7, hm 8, hm 9, hm 10, hm 11, hm 12, hm 13,
    hm 14, hm 15,
    (readPacked_congr hw (fun a ⟨ha1, _⟩ => hm_ge16 a (Or.inr (by omega))) h2_lt).trans <|
      (readPacked_writePacked_disjoint hw h2_lt h2_lt (Or.inl (by omega))).trans
        (readPacked_writePacked_self _ _ _ _ _ (Nat.two_pow_pos _)),
    (readPacked_congr hw (fun a ⟨ha1, _⟩ => hm_ge16 a (Or.inr (by omega))) h2_lt).trans
      (readPacked_writePacked_self _ _ _ _ _ (Nat.two_pow_pos _)),
    fun a ha => by
      rw [hm_ge16 a (by omega)]
      dsimp only [m_tm1]
      rw [writePacked_outside hw _ h2_lt _ (by omega), writePacked_outside hw _ h2_lt _ (by omega)]⟩

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
