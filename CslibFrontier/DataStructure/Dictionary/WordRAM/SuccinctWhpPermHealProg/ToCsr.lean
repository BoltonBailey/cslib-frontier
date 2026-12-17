/-
Copyright (c) 2026 Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.Frame
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpSmallCsrProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpPermHealProg.Internal
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpPermHealProg.Permute
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.WramOmega

/-!
# Certified `fastToCsrGenProg` (`FastMemRep → CsrMemRep`)

This module implements and certifies `fastToCsrGenProg`, which transitions a large-regime
`FastMemRep` into `CsrMemRep` in place via `permuteByTargetProg`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.fastToCsrGenProg`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_fastToCsrGen`,
  `fastToCsrGenProg_spec`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Finset
open scoped BigOperators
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

attribute [local wram_arith] offPoolOwner offPoolFreeStack offBackAux offQuotWhp offHashFp
  offHashBkt

/-! ## Section 3: `fastToCsrGenProg` (`FastMemRep → CsrMemRep`) -/

/-- Step computing `fbStart[b + 1] := acc + bktCount[b]` (`d = ((prt, b), acc)`). -/
@[irreducible] private def fbPrefixBodyProg (d : (PermRt × ℕ) × ℕ) : Memory.Prog ℕ := do
  let prt := d.1.1
  let b ← pure d.1.2
  let acc ← pure d.2
  let base ← pure (prBase prt)
  let w ← pure (prW prt)
  let nMax ← pure (prNMax prt)
  let gBits ← pure (prGBits prt)
  let offBm ← pure (prOffBktMeta prt)
  let offFb ← pure (prOffFbStart prt)
  let one_v ← pure 1
  let idxCnt ← pure (16 * b)
  let cnt ← readPackedGenProg (((base, offBm), (gBits, w)), idxCnt)
  let acc1 ←
    if acc < nMax then
      let rem ← pure (nMax - acc)
      if rem < cnt then pure nMax else pure (acc + cnt)
    else pure nMax
  let b1 ← pure (b + one_v)
  writePackedGenProg ((((base, offFb), (gBits, w)), b1), acc1)
  pure acc1

private theorem memoryCost_fbPrefixBody_pos (d : (PermRt × ℕ) × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (fbPrefixBodyProg d) s := by
  unfold fbPrefixBodyProg
  simp only [pure_bind, ← PFunctor.FreeM.bind_eq_bind, memoryCost_bind]
  change 1 ≤ 2 + _
  omega

/-- Precondition for `fbPrefixBodyProg`. -/
private def FbPrefixBodyPre (w : ℕ) (d : (PermRt × ℕ) × ℕ) (_s : Memory.State) : Prop :=
  PermRtEnvGen w d.1.1 ∧ d.1.2 < prM d.1.1

private theorem realizes_fbPrefixBody :
    Realizes .exact fbPrefixBodyProg
      (WordEncoding.encode (α := (PermRt × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      FbPrefixBodyPre
      (fun _ _ => 0) := by
  unfold fbPrefixBodyProg
  have hcs : ∀ y s', (Memory.spec 0).clientState s' (readPackedGenProg y) = s' := fun _ _ => rfl
  realize [realizes_readPackedGen, realizes_writePackedGen]
  all_goals (
    rcases d with ⟨⟨prt, b⟩, acc⟩
    clear hwords hmem
    dsimp only [FbPrefixBodyPre] at h
    obtain ⟨⟨c, U, V, w₀, n_max, henv, heq_prt⟩, hb_lt⟩ := h
    have hw_eq := henv.2.2.1
    subst hw_eq
    generalize prBase prt = base at henv heq_prt
    subst heq_prt
    obtain ⟨hM_lt, hM1_le, h16M, _, _, _, _, _, _⟩ := perm_bounds henv
    dsimp only [mkPermRt, prBase, prW, prNMax, prM, prGBits, prOffBktMeta, prOffFbStart] at *
    simp only [hcs] at *
    first
    | exact henv.fits_const (by decide)
    | omega
    | exact henv.fits_of_le_n_max (by omega)
    | (apply to_true_exists (w := w); refine henv.bktMeta_safe ?_; omega)
    | (apply to_true_exists (w := w); refine henv.fbStart_safe ?_; omega)
  )

/-- Convert `FastMemRep` in place to `CsrMemRep` (`d = (cp, base)`). -/
@[irreducible] def fastToCsrGenProg (d : WhpCoreParams × ℕ) : Memory.Prog Unit := do
  let prt ← mkPermRtGenProg d
  let zero_v ← pure 0
  let one_v ← pure 1
  let two_v ← pure 2
  writePackedGenProg ((((prBase prt, prOffFbStart prt), (prGBits prt, prW prt)), zero_v), zero_v)
  let _ ← forRangeFoldProg fbPrefixBodyProg prt (prM prt) zero_v
  permuteByTargetProg (prt, one_v)
  Memory.write (prBase prt) two_v

theorem realizes_fastToCsrGen :
    Realizes .exact fastToCsrGenProg
      (WordEncoding.encode (α := WhpCoreParams × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => WhpLargeEnvGen w d.1 d.2)
      (fun _ _ => 0) := by
  have hFb := realizes_forRangeFoldProg realizes_fbPrefixBody memoryCost_fbPrefixBody_pos
  unfold fastToCsrGenProg
  realize [realizes_mkPermRtGen, realizes_writePackedGen, hFb, realizes_permuteByTarget]
  all_goals (
    rcases d with ⟨cp, base⟩
    clear hwords hmem
    obtain ⟨c, U, V, w₀, n_max, henv, rfl⟩ := h
    have hw_eq := henv.2.2.1
    subst hw_eq
    have hth := henv.2.2.2.1
    obtain ⟨hmk_st, hmk_res, _, _⟩ := mkPermRtGenProg_spec (c := c) (U := U) (V := V)
      (w := w) (n_max := n_max) (base := base) hth s
    simp only [hmk_st, hmk_res] at *
    try dsimp only [mkPermRt, prBase, prW, prM, prGBits, prOffFbStart] at *
    first
    | exact henv.fits_const (by decide)
    | (have := henv.fits_hdr_addr (off := 0) (by decide); simpa using this)
    | exact henv.fbStart_safe (idx := 0) (by positivity)
    | exact forRangeFoldSafe_of_inv (fun _ _ _ => True) trivial fun k hk _ _ _ =>
        ⟨⟨⟨c, U, V, w, n_max, henv, rfl⟩, hk⟩, trivial⟩
    | exact ⟨c, U, V, w, n_max, henv, rfl⟩
  )

private theorem fbPrefixLoop_spec {c U V w n_max base : ℕ} {bktCount : ℕ → ℕ} {s₀ : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hbm : ∀ b < numBucketsWhp n_max,
      readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s₀.mem (16 * b) =
        bktCount b)
    (hsum_le : ∀ b ≤ numBucketsWhp n_max, buildFbStart (numBucketsWhp n_max) bktCount b ≤ n_max) :
    let M := numBucketsWhp n_max
    let fb := buildFbStart M bktCount
    let prt := mkPermRt c U V w n_max base
    ∀ s : Memory.State,
      readPacked (base + offFbStart c U V w n_max) (globalPtrBits n_max) w s.mem 0 = fb 0 →
      (∀ a, (a < base + offFbStart c U V w n_max ∨ base + offBackPtr c U V w n_max ≤ a) →
        s.mem a = s₀.mem a) →
      let prog := forRangeFoldProg fbPrefixBodyProg prt M (fb 0)
      let s' := (Memory.spec 0).clientState s prog
      (∀ x ≤ M,
        readPacked (base + offFbStart c U V w n_max) (globalPtrBits n_max) w s'.mem x = fb x) ∧
      (∀ a, (a < base + offFbStart c U V w n_max ∨ base + offBackPtr c U V w n_max ≤ a) →
        s'.mem a = s₀.mem a) ∧
      s'.frontier = s.frontier ∧
      ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  intro M fb prt s hfb hout
  have hw := henv.2.1
  obtain ⟨_, _, h16M, _, _, _, _, _, hg_w⟩ := perm_bounds henv
  obtain ⟨hbm_b, hfb_b, hbm_end, hfb_end⟩ := WhpLargeEnv.bktMeta_fbStart_seg c U V w n_max base
  obtain ⟨-, hvp, -, hfb', hout', hfr⟩ := validProg_forRangeFold_of_inv (w := w)
    (safe := fun _ _ _ => True)
    (F := base + largeSpaceWhp c U V w n_max) (body := fbPrefixBodyProg) (env := prt) (n := M)
    (init := fb 0) (s := s)
    (fun k acc t => acc = fb k ∧
      (∀ x ≤ k, readPacked (base + offFbStart c U V w n_max) (globalPtrBits n_max) w t.mem x =
        fb x) ∧
      (∀ a, (a < base + offFbStart c U V w n_max ∨ base + offBackPtr c U V w n_max ≤ a) →
        t.mem a = s₀.mem a) ∧
      t.frontier = s.frontier)
    ⟨rfl, fun x hx => by rwa [Nat.le_zero.1 hx], hout, rfl⟩
    fun b₀ hb_lt _ t ⟨hp, hfb, hout, hfr⟩ => by
      subst hp
      have hfb_next_eq : fb (b₀ + 1) = fb b₀ + bktCount b₀ := by
        dsimp only [fb, buildFbStart]
        simp [hb_lt]
      have hfb1_le : fb (b₀ + 1) ≤ n_max := hsum_le (b₀ + 1) hb_lt
      have hle : fb b₀ + bktCount b₀ ≤ n_max := hfb_next_eq ▸ hfb1_le
      have hcnt_s : readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w t.mem
          (16 * b₀) = bktCount b₀ := by
        rw [readPacked_congr hw (hidx := show 16 * b₀ < 16 * numBucketsWhp n_max by omega)
          (fun a ⟨ha1, ha2⟩ => hout a (Or.inl (by omega)))]
        exact hbm b₀ hb_lt
      have hstep : CostBoundedStep w (base + largeSpaceWhp c U V w n_max) t
          (fbPrefixBodyProg ((prt, b₀), fb b₀))
          { mem := writePacked (base + offFbStart c U V w n_max) (globalPtrBits n_max) w t.mem
              (b₀ + 1) (fb (b₀ + 1))
            frontier := t.frontier } (fb (b₀ + 1)) (2 + (4 + 0)) := by
        unfold fbPrefixBodyProg
        dsimp only [prt, mkPermRt, prBase, prW, prNMax, prGBits, prOffBktMeta, prOffFbStart]
        simp only [pure_bind]
        have hwr := (CostBoundedStep.writePackedGen (s := t) (v := fb (b₀ + 1)) hw hg_w
          (show b₀ + 1 < numBucketsWhp n_max + 1 by omega) hfb_b).bind
          (g := fun _ => pure (fb (b₀ + 1))) (.pure _ _)
        refine (CostBoundedStep.readPackedGen hw (by omega) hbm_b hcnt_s).bind ?_
        split_ifs
        · omega
        · rwa [← hfb_next_eq]
        · have hn : fb (b₀ + 1) = n_max := by omega
          rw [hn] at hwr ⊢
          exact hwr
      rw [hstep.clientState_eq, hstep.clientResult_eq]
      dsimp only
      refine ⟨trivial, hstep.validProg, rfl, fun x hx => ?_, fun a ha => ?_, hfr⟩
      · rcases eq_or_ne x (b₀ + 1) with rfl | hne
        · exact readPacked_writePacked_self _ _ _ _ _ (lt_two_pow_globalPtrBits_of_le_n_max hfb1_le)
        · exact (readPacked_writePacked_of_ne hw t.mem hne _).trans (hfb x (by omega))
      · exact (writePacked_outside hw _ (by omega : b₀ + 1 < numBucketsWhp n_max + 1) _
            (by omega)).trans (hout a ha)
  exact ⟨hfb', hout', hfr, hvp⟩

/-- Exact specification of `fastToCsrGenProg`: converts any valid `FastMemRep` into `CsrMemRep` for
`fastToCsr n_max fs` while preserving `SeedWhpMemRep` and leaving memory outside
`[base, base + largeSpaceWhp c U V w n_max)` untouched. -/
theorem fastToCsrGenProg_spec {c U V w n_max base : ℕ} {θ : SeedWhp c U n_max}
    {fs : FastState} {dict : Dictionary.State U} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem)
    (hv : ValidFastState c U V n_max θ fs dict) :
    let prog := fastToCsrGenProg (mkWhpCoreParams c U V w n_max, base)
    let s' := (Memory.spec 0).clientState s prog
    SeedWhpMemRep base c U w n_max θ s'.mem ∧
    CsrMemRep base c U V w n_max (fastToCsr n_max fs) s'.mem ∧
    s'.frontier = s.frontier ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    (∀ a, (a < base ∨ base + largeSpaceWhp c U V w n_max ≤ a) → s'.mem a = s.mem a) := by
  have hw := henv.2.1
  obtain ⟨_, _, _, _, _, _, _, _, hg_w⟩ := perm_bounds henv
  have hseg := WhpLargeEnv.seg_end_le c U V w n_max
  obtain ⟨-, hfb_adj, -, hfb_mono⟩ := buildFbStart_spec (numBucketsWhp n_max) fs.bktCount
  set M := numBucketsWhp n_max
  set fb := buildFbStart M fs.bktCount
  set prt := mkPermRt c U V w n_max base
  have hfb_le_n (x : ℕ) (hx : x ≤ M) : fb x ≤ n_max :=
    (hfb_mono x M hx le_rfl).trans hv.fastToCsr_spec.1.2.2.1
  obtain ⟨_, hfb_b, hbm_end, hfb_end⟩ := WhpLargeEnv.bktMeta_fbStart_seg c U V w n_max base
  have hls_end : offLocState c U V w n_max +
      packedWords (M * totalLocalCoordsWhp n_max) 2 w = offBktMeta c U V w n_max := rfl
  have hpo_ge : offBackPtr c U V w n_max ≤ offPoolOwner c U V w n_max := by wram_omega
  have hdisj := perm_seg_disjoint c U V w n_max
  have hrep_qv := hrep.arrays.slot
  have hrep_bp := hrep.arrays.backPtr
  have hrep_pool := hrep.arrays.pool
  set s0 : Memory.State :=
    { mem := writePacked (base + offFbStart c U V w n_max) (globalPtrBits n_max) w s.mem 0 0
      frontier := s.frontier }
  have hbm_rep (b : ℕ) (hb : b < M) : readPacked (base + offBktMeta c U V w n_max)
      (globalPtrBits n_max) w s.mem (16 * b) = fs.bktCount b := by
    simpa only [Nat.add_zero] using (hrep.bucket b hb).bktCount
  obtain ⟨hfb_all, hout_fb, hf_fb, hvp_fb⟩ := fbPrefixLoop_spec henv hbm_rep hfb_le_n s0
    (readPacked_writePacked_self _ _ _ _ _ (Nat.two_pow_pos _))
    (fun a ha => writePacked_outside hw _ (show 0 < numBucketsWhp n_max + 1 by omega) _ (by omega))
  set s_fb := (Memory.spec 0).clientState s0 (forRangeFoldProg fbPrefixBodyProg prt M (fb 0))
  have hq_sfb (i : ℕ) (hi : i < n_max) :=
    And.intro ((readPacked_congr hw (fun a ⟨_, _⟩ => hout_fb a (Or.inl (by omega))) hi).trans
      (hrep_qv i hi).1) (hv.qv_global i).1
  have hv_sfb (i : ℕ) (hi : i < n_max) :=
    And.intro ((readPacked_congr hw (fun a ⟨_, _⟩ => hout_fb a (Or.inl (by omega))) hi).trans
      (hrep_qv i hi).2)
      ((hv.qv_global i).2.trans_le (max_le (Nat.le_pow_clog Nat.one_lt_two V) Nat.one_le_two_pow))
  have heval : ∀ x < n_max, ∀ s' : Memory.State,
      (∀ a, (a < base + offQuotWhp c w n_max ∨ base + offLocState c U V w n_max ≤ a) →
        s'.mem a = s_fb.mem a) →
      ((Memory.spec 0).clientResult s' (permEvalActDestProg ((prt, 1), x))).1 =
          (if fastToCsrAct n_max fs x then 1 else 0) ∧
      (fastToCsrAct n_max fs x = true →
        ((Memory.spec 0).clientResult s' (permEvalActDestProg ((prt, 1), x))).2 =
          fastToCsrDest n_max fs x ∧ fastToCsrDest n_max fs x < n_max) := by
    intro x _ s' hout'
    have hs' (a : ℕ) (h1 : base + offLocState c U V w n_max ≤ a)
        (h2 : a < base + offFbStart c U V w n_max ∨ base + offBackPtr c U V w n_max ≤ a) :
        s'.mem a = s.mem a := (hout' a (Or.inr h1)).trans (hout_fb a h2)
    have hres := clientResult_permEvalActDestProg_one (x := x) (s := s')
      (fun b hb => (readPacked_congr hw (fun a ⟨_, _⟩ => hs' a (by omega) (Or.inl (by omega)))
        (show 16 * b < 16 * numBucketsWhp n_max by omega)).trans (hbm_rep b hb))
      (fun b hb => (readPacked_congr hw (fun a ⟨_, _⟩ => hout' a (Or.inr (by omega)))
        (show b < numBucketsWhp n_max + 1 by omega)).trans (hfb_all b hb.le))
      (fun b hb k hk => (readPacked_congr hw (fun a ⟨h1, _⟩ => hs' a (by omega) (Or.inr h1))
        (mul_add_lt_mul_bound hb hk)).trans (hrep_bp b hb k hk))
      (fun j hj => (readPacked_congr hw (fun a ⟨_, _⟩ => hs' a (by omega) (Or.inr (by omega)))
        hj).trans (hrep_pool j hj).2)
      (fun b hb => hfb_adj b hb ▸ hfb_le_n (b + 1) hb)
    obtain ⟨_, _, hpe, hlt⟩ := permEvalActDestProg_step (mode := 1) (x := x) henv (s := s')
    dsimp only [prt]
    rw [hpe.clientResult_eq] at hres ⊢
    rw [hres] at hlt ⊢
    by_cases ha : fastToCsrAct n_max fs x = true
    · simp only [ha, ↓reduceIte] at hlt ⊢
      exact ⟨trivial, fun _ => ⟨trivial, hlt⟩⟩
    · simp only [ha, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, False.elim⟩
  obtain ⟨hp_qv, hp_out, hp_f, hp_vp⟩ :=
    permuteByTargetProg_spec (mode := 1) henv hq_sfb hv_sfb heval
  set s_p := (Memory.spec 0).clientState s_fb (permuteByTargetProg (prt, 1))
  have h32_q : 32 ≤ offQuotWhp c w n_max := by wram_omega
  obtain ⟨_, hrun⟩ : ∃ C, CostBoundedStep w (base + largeSpaceWhp c U V w n_max) s
      (fastToCsrGenProg (mkWhpCoreParams c U V w n_max, base))
      { mem := Function.update s_p.mem base 2, frontier := s_p.frontier } () C := by
    simp only [fastToCsrGenProg, pure_bind]
    exact ⟨_, (CostBoundedStep.of (mkPermRtGenProg_spec (c := c) (U := U) (V := V) (w := w)
        (n_max := n_max) (base := base) henv.2.2.2.1 s)).bind <|
      (CostBoundedStep.writePackedGen hw hg_w (Nat.succ_pos _) hfb_b).bind <|
      (CostBoundedStep.mk rfl rfl le_rfl hvp_fb).bind <|
      (CostBoundedStep.mk rfl rfl le_rfl hp_vp).bind <|
      .memWrite (Nat.lt_add_of_pos_right (by have := hseg.1; omega)) (henv.fits_const (by decide))⟩
  have hframe (a : ℕ) (ha : a ≠ base) (hout : a < base + offQuotWhp c w n_max ∨
      base + offBackPtr c U V w n_max ≤ a ∧ base + offLocState c U V w n_max ≤ a) :
      Function.update s_p.mem base 2 a = s.mem a := by
    rw [Function.update_of_ne ha]
    exact hout.elim (fun h => (hp_out a (Or.inl h)).trans (hout_fb a (Or.inl (by omega))))
      fun ⟨h1, h2⟩ => (hp_out a (Or.inr h2)).trans (hout_fb a (Or.inr h1))
  dsimp only
  rw [hrun.clientState_eq]
  refine ⟨SeedWhpMemRep.congr_hash hw (fun a ha1 ha2 => (hframe a (by wram_omega)
    (Or.inl ha2)).symm) hseed, ⟨by simp [hdrMode], fun b hb => ?_, fun i hi => ?_⟩,
    hp_f.trans hf_fb, hrun.validProg, fun a ha => ?_⟩
  · rw [readPacked_update_outside hw (Nat.lt_succ_of_le hb) (Or.inl (by omega)),
      readPacked_congr hw (fun a ⟨_, _⟩ => hp_out a (Or.inr (by omega))) (Nat.lt_succ_of_le hb)]
    exact hfb_all b hb
  · rw [readPacked_update_outside hw hi (Or.inl (by omega)),
      readPacked_update_outside hw hi (Or.inl (by omega))]
    exact hp_qv i hi
  · have := hseg.2.2.2.1
    have := hseg.2.2.2.2.2.2.1
    exact hframe a (by omega) (by omega)


end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp
