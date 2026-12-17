/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpSeedCheckProg.SeedCheck
import CslibFrontier.Computability.WordRAM.Realization.SubSatProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctStepSpec
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpPermHealProg.Permute
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpTickHealProg.PrefixBackPtr
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpTickHealProg.PoolLocSlices
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpTickHealProg.BucketRebuild
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpTickHealProg.MetaFinalize
import CslibFrontier.Tactic.Realize

/-!
# In-Place `csrToFastGenProg` and `trySelfHealGenProg` Subroutines for `SuccinctWhp`

This internal module composes the parallel array/slice phase loops into:
* **`csrToFastGenProg`**: converts `CsrMemRep` in place into `FastMemRep` for
  `csrToFast c U n_max θ csr salts` when `GoodSeedOnState` holds and candidate salts occupy
  `offBktMeta[16 * b + 1]`.
* **`trySelfHealGenProg`**: chains `checkGoodSeedOnStateGenProg` with `csrToFastGenProg`,
  refining `trySelfHeal c U n_max θ csr` into `WhpMemRep`.

* **`csrToFastGenProg`** and **`trySelfHealGenProg`**, remaining completely decoupled from
  `SuccinctWhpFastOpProg` and `SuccinctWhpEpochTickProg`, while the four underlying array/slice
  phase modules remain decoupled from `SuccinctWhpSeedCheckProg.SeedCheck` and
  `SuccinctWhpFastBaseProg` as well.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.csrToFastGenProg`, `trySelfHealGenProg`,
  `TrySelfHealPre`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_trySelfHealGen`,
  `trySelfHealGenProg_spec`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

/-- Bundled `StepSpec`, frontier preservation, and memory frame outside `S`. -/
private structure FrameStep {α : Type} (w F : ℕ) (S : Set ℕ) (s : Memory.State)
    (prog : Memory.Prog α) (s' : Memory.State) (r : α) : Prop where
  step : StepSpec w F s prog s' r
  frontier : s'.frontier = s.frontier
  frame : ∀ a, a ∉ S → s'.mem a = s.mem a

section FrameStep
variable {α β : Type} {w F : ℕ} {S S₁ S₂ : Set ℕ} {s s' s₁ s₂ : Memory.State}
  {p f : Memory.Prog α} {g : α → Memory.Prog β} {q : Memory.Prog β} {x : α} {y : β}

private abbrev FrameStep.dst (_ : FrameStep w F S s p s' x) : Memory.State := s'

private theorem FrameStep.bind (hf : FrameStep w F S₁ s f s₁ x)
    (hg : FrameStep w F S₂ s₁ (g x) s₂ y) : FrameStep w F (S₁ ∪ S₂) s (f >>= g) s₂ y :=
  ⟨hf.step.bind hg.step, hg.frontier.trans hf.frontier,
    fun a ha => (hg.frame a fun h => ha (Or.inr h)).trans (hf.frame a fun h => ha (Or.inl h))⟩

private theorem FrameStep.seq (hf : FrameStep w F S₁ s f s₁ x) (hg : FrameStep w F S₂ s₁ q s₂ y) :
    FrameStep w F (S₁ ∪ S₂) s (f >>= fun _ => q) s₂ y := hf.bind hg

private theorem FrameStep.bind_readOnly (hf : StepSpec w F s f s x)
    (hg : FrameStep w F S s (g x) s' y) : FrameStep w F S s (f >>= g) s' y :=
  ⟨hf.bind hg.step, hg.frontier, hg.frame⟩

private theorem stepSpec_mkHealRt {c U V w n_max base : ℕ}
    (hth : whpThreshold c ≤ n_max) (s : Memory.State) :
    StepSpec w (base + largeSpaceWhp c U V w n_max) s
      (mkHealRtGenProg (mkWhpCoreParams c U V w n_max, base)) s
      (mkHealRt c U V w n_max base) :=
  let h := mkHealRtGenProg_spec hth s
  ⟨h.1, h.2.1, h.2.2⟩

private theorem FrameStep.mono (h : FrameStep w F S₁ s p s' x)
    (hS : S₁ ⊆ S₂ := by intro a ha; simp only [Set.mem_union, Set.mem_Ico] at ha ⊢; omega) :
    FrameStep w F S₂ s p s' x :=
  ⟨h.step, h.frontier, fun a ha => h.frame a fun h1 => ha (hS h1)⟩

private theorem FrameStep.mk_Ico {lo hi : ℕ}
    (hfr : ((Memory.spec 0).clientState s p).frontier = s.frontier) (hvp : ValidProg w F s p)
    (hout : ∀ a, (a < lo ∨ hi ≤ a) → ((Memory.spec 0).clientState s p).mem a = s.mem a) :
    FrameStep w F (Set.Ico lo hi) s p
      ((Memory.spec 0).clientState s p) ((Memory.spec 0).clientResult s p) :=
  ⟨⟨rfl, rfl, hvp⟩, hfr, fun a ha => hout a (by simp only [Set.mem_Ico] at ha; omega)⟩

private theorem FrameStep.of_Ico {lo hi : ℕ} {P : Prop}
    (h : ((Memory.spec 0).clientState s p).frontier = s.frontier ∧ ValidProg w F s p ∧ P ∧
      ∀ a, (a < lo ∨ hi ≤ a) → ((Memory.spec 0).clientState s p).mem a = s.mem a) :
    FrameStep w F (Set.Ico lo hi) s p
      ((Memory.spec 0).clientState s p) ((Memory.spec 0).clientResult s p) ∧ P :=
  ⟨mk_Ico h.1 h.2.1 h.2.2.2, h.2.2.1⟩

private theorem FrameStep.of_Ico_pair {lo hi : ℕ} {P Q : Prop}
    (h : ((Memory.spec 0).clientState s p).frontier = s.frontier ∧ ValidProg w F s p ∧ P ∧ Q ∧
      ∀ a, (a < lo ∨ hi ≤ a) → ((Memory.spec 0).clientState s p).mem a = s.mem a) :
    FrameStep w F (Set.Ico lo hi) s p
      ((Memory.spec 0).clientState s p) ((Memory.spec 0).clientResult s p) ∧ P ∧ Q :=
  ⟨mk_Ico h.1 h.2.1 h.2.2.2.2, h.2.2.1, h.2.2.2.1⟩

private theorem FrameStep.of_Ico₂ {lo₁ hi₁ lo₂ hi₂ : ℕ}
    (hfr : ((Memory.spec 0).clientState s p).frontier = s.frontier) (hvp : ValidProg w F s p)
    (hout : ∀ a, (a < lo₁ ∨ (hi₁ ≤ a ∧ a < lo₂) ∨ hi₂ ≤ a) →
      ((Memory.spec 0).clientState s p).mem a = s.mem a) :
    FrameStep w F (Set.Ico lo₁ hi₁ ∪ Set.Ico lo₂ hi₂) s p
      ((Memory.spec 0).clientState s p) ((Memory.spec 0).clientResult s p) :=
  ⟨⟨rfl, rfl, hvp⟩, hfr,
    fun a ha => hout a (by simp only [Set.mem_union, Set.mem_Ico] at ha; omega)⟩

private theorem FrameStep.readPacked_eq {base N k idx val : ℕ}
    (h : FrameStep w F S s p s' x) (hw : 0 < w) (hidx : idx < N)
    (hr : readPacked base k w s.mem idx = val)
    (hdisj : ∀ a, base ≤ a → a < base + packedWords N k w → a ∉ S := by
      intro a h1 h2
      simp only [Set.mem_union, Set.mem_Ico, ↓reduceIte, Nat.one_ne_zero] at h1 h2 ⊢; omega) :
    readPacked base k w s'.mem idx = val :=
  (readPacked_congr hw (fun a ⟨h1, h2⟩ => h.frame a (hdisj a h1 h2)) hidx).trans hr
end FrameStep

/-! ## Section 1: `csrToFastGenProg` (`CsrMemRep → FastMemRep`) -/

@[irreducible] private def csrToFastPart1aProg (d : WhpCoreParams × ℕ) : Memory.Prog ℕ := do
  let cp := d.1
  let base ← pure d.2
  let rt ← mkHealRtGenProg (cp, base)
  let prt ← mkPermRtGenProg (cp, base)
  let zero_v ← pure 0
  let two_v ← pure 2
  let _ ← writePackedGenProg ((((hlBase rt, hlOffBm rt), (hlGBits rt, hlW rt)), zero_v), zero_v)
  let _ ← bpPrefixLoopProg ((rt, (zero_v, zero_v)), hlM rt)
  let idxM2 ← pure (2 * hlM rt)
  let totalBack ← readPackedGenProg (((hlBase rt, hlOffBm rt), (hlGBits rt, hlW rt)), idxM2)
  let _ ← fillBackPtrOuterLoopProg ((rt, zero_v), hlM rt)
  let _ ← permuteByTargetProg (prt, two_v)
  pure totalBack

@[irreducible] private def csrToFastPart1bProg (d : (WhpCoreParams × ℕ) × ℕ) :
    Memory.Prog ℕ := do
  let cp := d.1.1
  let base ← pure d.1.2
  let totalBack ← pure d.2
  let rt ← mkHealRtGenProg (cp, base)
  let zero_v ← pure 0
  let freeTop ← subSatProg (hlPoolSize rt, totalBack)
  let _ ← fillPoolOwnerLoopProg (((rt, totalBack), zero_v), hlPoolSize rt)
  let _ ← fillFreeStackLoopProg (((rt, (totalBack, freeTop)), zero_v), hlPoolSize rt)
  let _ ← fillLocStateOuterLoopProg ((rt, zero_v), hlM rt)
  let threeM ← pure (3 * hlM rt)
  let _ ← resetAllSlicesLoopProg (((cp, base), zero_v), threeM)
  pure freeTop

@[irreducible] private def csrToFastPart1Prog (d : WhpCoreParams × ℕ) : Memory.Prog ℕ := do
  let cp := d.1
  let base ← pure d.2
  let totalBack ← csrToFastPart1aProg (cp, base)
  csrToFastPart1bProg ((cp, base), totalBack)

/-- Convert `CsrMemRep` in place to `FastMemRep` for `csrToFast c U n_max θ csr salts` when
`GoodSeedOnState` holds and `salts b` is stored at `offBktMeta[16 * b + 1]` (`d = (wp, base)`). -/
@[irreducible] def csrToFastGenProg : WhpParams × ℕ → Memory.Prog Unit
  | (wp, base_in) => do
    let base ← pure base_in
    let cp := wp.1
    let freeTop ← csrToFastPart1Prog (cp, base)
    let rt ← mkHealRtGenProg (cp, base)
    let hrt ← mkHashRtGenProg (wp, base)
    let zero_v ← pure 0
    let _ ← buildAllBucketsOuterLoopProg ((((cp, base), (rt, hrt)), zero_v), hlM rt)
    let _ ← fillFinalBktMetaLoopProg ((rt, zero_v), hlM rt)
    let _ ← zeroTrieChildrenLoopProg
      (((rt, (wpOffTrieChild0 cp, wpOffTrieChild1 cp)), zero_v), hlTcEntries rt)
    writeHealHdrsAndTrieMetaProg ((rt, (wpOffTrieMeta0 cp, wpOffTrieMeta1 cp)), freeTop)

/-- Phases A–E1 of `csrToFastGenProg`, i.e. `csrToFastPart1Prog` (backyard prefix sums, back
pointers, the in-place permutation, pool owner and free stack, local-state bits, zeroed slices),
stated against the fields of `fs = csrToFast c U n_max θ csr salts`. -/
private theorem csrToFastPart1_spec {c U V w n_max base : ℕ}
    {θ : SeedWhp c U n_max} {csr : CsrState} {dict : Dictionary.State U} {salts : ℕ → ℕ}
    {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : CsrMemRep base c U V w n_max csr s.mem)
    (hcsr : ValidCsrState U V n_max (bktHash c U n_max θ.bkt) csr dict)
    (hqv : ∀ p, csr.qArr p < 2 ^ quotBitsWhp U n_max ∧ csr.vArr p < max V 1)
    (hgood : GoodSeedOnState c U n_max θ dict)
    (hsalts_mem : ∀ b < numBucketsWhp n_max,
      readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s.mem (16 * b + 1) =
        salts b) :
    let fs := csrToFast c U n_max θ csr salts
    ∃ s₁ : Memory.State,
      FrameStep w (base + largeSpaceWhp c U V w n_max)
        (Set.Ico (base + offQuotWhp c w n_max) (base + offBtMeta c U V w n_max))
        s (csrToFastPart1Prog (mkWhpCoreParams c U V w n_max, base)) s₁ fs.poolFreeTop ∧
      SeedWhpMemRep base c U w n_max θ s₁.mem ∧
      (∀ x ≤ numBucketsWhp n_max, readPacked (base + offFbStart c U V w n_max)
        (globalPtrBits n_max) w s₁.mem x = csr.fbStart x) ∧
      (∀ i < n_max,
        readPacked (base + offQuotWhp c w n_max) (quotBitsWhp U n_max) w s₁.mem i = fs.quotArr i ∧
        readPacked (base + offValWhp c U w n_max) (valBits V) w s₁.mem i = fs.valArr i) ∧
      (∀ b < numBucketsWhp n_max, ∀ loc < totalLocalCoordsWhp n_max,
        readPacked (base + offLocState c U V w n_max) 2 w s₁.mem
          (b * totalLocalCoordsWhp n_max + loc) = fs.locState b loc) ∧
      (∀ b < numBucketsWhp n_max, ∀ k < capBackWhp n_max,
        readPacked (base + offBackPtr c U V w n_max) (globalPtrBits n_max) w s₁.mem
          (b * capBackWhp n_max + k) = fs.backPtr b k) ∧
      (∀ j < poolSizeWhp n_max,
        readPacked (base + offPoolFreeStack c U V w n_max) (globalPtrBits n_max) w s₁.mem j =
          fs.poolFreeStack j ∧
        readPacked (base + offPoolOwner c U V w n_max) (globalPtrBits n_max) w s₁.mem j =
          fs.poolOwner j) ∧
      (∀ sIdx < 3 * numBucketsWhp n_max,
        BTreeSliceMemRep base c U V w n_max sIdx zeroBTreeSlice s₁.mem) ∧
      (∀ b < numBucketsWhp n_max, readPacked (base + offBktMeta c U V w n_max)
        (globalPtrBits n_max) w s₁.mem (16 * b + 1) = salts b) := by
  intro fs
  have hw := henv.2.1; have hth := henv.2.2.2.1
  obtain ⟨-, -, -, -, -, -, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -⟩ :=
    largeOffsetChain c U V w n_max
  have := (WhpLargeEnv.seg_end_le c U V w n_max).2.2.2.2.2.1
  obtain ⟨_, h16M, _, hps_le, _, _, _, hgk⟩ := hl_bounds henv
  obtain ⟨hbnd_good, htb_le⟩ := csrToFast_bounds_of_good hth hcsr hgood
  have hM_pos : 0 < numBucketsWhp n_max := Nat.two_pow_pos _
  set bp := buildBackPrefix (numBucketsWhp n_max) (capFrontWhp n_max) csr.fbStart
  -- Phase 0 + A: zero `offBktMeta[0]` and fill even entries with `bp`
  have h_w0 := FrameStep.mk_Ico (F := base + largeSpaceWhp c U V w n_max)
    (lo := base + offBktMeta c U V w n_max) (hi := base + offFbStart c U V w n_max) rfl
    (validProg_writePacked (base := base) (offset := offBktMeta c U V w n_max)
      (k := globalPtrBits n_max) (idx := 0) (val := 0) (s := s)
      hw hgk (show 0 < 16 * numBucketsWhp n_max by omega) (by omega))
    fun _ _ => writePacked_outside hw _ (show 0 < 16 * numBucketsWhp n_max by omega) _ (by omega)
  obtain ⟨h_bp, hbp_ev, hbp_odd⟩ := FrameStep.of_Ico_pair <|
    bpPrefixLoop_spec (s₀ := h_w0.dst) henv hcsr.2.1 (htb_le.trans hps_le)
      (fun x hx => h_w0.readPacked_eq hw (Nat.lt_add_one_of_le hx) (hrep.2.1 x hx))
      (numBucketsWhp n_max) 0 h_w0.dst (by omega)
      (fun x hx => by
        rw [Nat.le_zero.mp hx]; exact readPacked_writePacked_self _ _ _ _ _ (Nat.two_pow_pos _))
      (fun _ _ _ => rfl) (fun _ _ => rfl)
  rw [Nat.zero_add] at hbp_ev
  have h_s_bp := h_w0.seq h_bp
  -- Phase B: back pointers
  obtain ⟨h_fbp, hfbp_k⟩ := FrameStep.of_Ico <|
    fillBackPtrOuterLoop_spec (s₀ := h_bp.dst) henv hcsr.2.1 (htb_le.trans hps_le)
      (fun x hx => h_s_bp.readPacked_eq hw (Nat.lt_add_one_of_le hx) (hrep.2.1 x hx)) hbp_ev
      (numBucketsWhp n_max) 0 h_bp.dst (by omega) (by simp) (fun _ _ => rfl)
  have h_s_fbp := h_s_bp.seq h_fbp
  -- Phase C: in-place permutation of `quotArr` and `valArr`
  obtain ⟨hpt_qv, hout_pt, hfr_pt, hvp_pt⟩ :=
    permuteByTargetProg_spec (mode := 2) (s := h_fbp.dst) henv
      (fun i hi => ⟨h_s_fbp.readPacked_eq hw hi (hrep.2.2 i hi).1, (hqv i).1⟩)
      (fun i hi => ⟨h_s_fbp.readPacked_eq hw hi (hrep.2.2 i hi).2,
        (hqv i).2.trans_le (max_le (Nat.le_pow_clog Nat.one_lt_two V) Nat.one_le_two_pow)⟩)
      (csrPermute_eval_spec (s₀ := h_fbp.dst) henv hcsr.1 hcsr.2.1 (fun b hb => (hbnd_good b hb).1)
        htb_le (fun x hx => h_s_fbp.readPacked_eq hw (Nat.lt_add_one_of_le hx) (hrep.2.1 x hx))
        (by simpa only [Nat.zero_add] using hfbp_k))
  have h_pt := FrameStep.mk_Ico hfr_pt hvp_pt hout_pt
  have h_bp_pt := h_fbp.seq h_pt
  -- Phase D1–E1: pool owners, free stack, local-state bits, zeroed slices
  obtain ⟨h_po, hpo_j⟩ := FrameStep.of_Ico <|
    fillPoolOwnerLoop_spec (s₀ := h_pt.dst) henv (fun b hb => (hbnd_good b hb).1)
      (fun x hx => h_bp_pt.readPacked_eq hw (show 2 * x < 16 * numBucketsWhp n_max by omega)
        (hbp_ev x hx))
      (poolSizeWhp n_max) 0 h_pt.dst (by omega) (by simp) (fun _ _ => rfl)
  obtain ⟨h_fs, hfs_j⟩ := FrameStep.of_Ico <|
    fillFreeStackLoop_spec (totalBack := bp (numBucketsWhp n_max)) henv htb_le
      (poolSizeWhp n_max) 0 h_po.dst (by omega) (by simp)
  obtain ⟨h_ls, hls_loc⟩ := FrameStep.of_Ico <|
    fillLocStateOuterLoop_spec (s₀ := h_fs.dst) henv hcsr.2.1
      (fun x hx => (h_s_fbp.seq (h_pt.seq (h_po.seq h_fs))).readPacked_eq hw
        (Nat.lt_add_one_of_le hx) (hrep.2.1 x hx))
      (numBucketsWhp n_max) 0 h_fs.dst (by omega) (by simp) (fun _ _ => rfl)
  obtain ⟨h_ras, hras_sl, hras_salt⟩ := FrameStep.of_Ico_pair <|
    resetAllSlicesLoop_spec henv (3 * numBucketsWhp n_max) 0 h_ls.dst (by omega) (by simp)
  simp only [Nat.zero_add] at hfbp_k hpo_j hfs_j hls_loc hras_sl
  have h_fs_ras := h_ls.seq
    ⟨h_ras.step.bind (g := fun _ => pure fs.poolFreeTop) (StepSpec.pure _ _),
      h_ras.frontier, h_ras.frame⟩
  have h_po_ras := h_fs.seq h_fs_ras
  have h_pt_ras := h_po.seq h_po_ras
  have h1 : FrameStep w (base + largeSpaceWhp c U V w n_max)
      (Set.Ico (base + offQuotWhp c w n_max) (base + offBtMeta c U V w n_max)) s
      (csrToFastPart1Prog (mkWhpCoreParams c U V w n_max, base)) h_ras.dst fs.poolFreeTop := by
    unfold csrToFastPart1Prog csrToFastPart1aProg csrToFastPart1bProg
    simp only [pure_bind, bind_assoc]
    refine FrameStep.bind_readOnly (stepSpec_mkHealRt hth s) <|
      FrameStep.bind_readOnly (let h := mkPermRtGenProg_spec hth s; ⟨h.1, h.2.1, h.2.2.2⟩) ?_
    simp only [hlBase_mk, hlW_mk, hlM_mk, hlGBits_mk, hlOffBm_mk]
    exact (h_w0.seq <| h_bp.seq <| FrameStep.bind_readOnly
      (StepSpec.readPackedGen_eq (N := 16 * numBucketsWhp n_max) hw (by omega) (by omega)
        (hbp_ev _ le_rfl)) <| h_fbp.seq <| h_pt.seq <|
      FrameStep.bind_readOnly (stepSpec_mkHealRt hth h_pt.dst) <| by
        simp only [hlM_mk, hlPoolSize_mk]
        exact FrameStep.bind_readOnly
          ⟨clientState_subSatProg .., clientResult_subSatProg ..,
            fun _ => validHistory_subSatProg ..⟩ h_pt_ras).mono
  refine ⟨h_ras.dst, h1,
    SeedWhpMemRep.congr_hash hw (fun a _ _ => (h1.frame a (by simp only [Set.mem_Ico]; omega)).symm)
      hseed,
    fun x hx => (h_s_fbp.seq (h_pt.seq h_pt_ras)).readPacked_eq hw (Nat.lt_add_one_of_le hx)
      (hrep.2.1 x hx),
    fun i hi => ⟨h_pt_ras.readPacked_eq hw hi (hpt_qv i hi).1,
      h_pt_ras.readPacked_eq hw hi (hpt_qv i hi).2⟩,
    fun b hb loc hloc => by
      simpa only [fs, csrToFast, hb, true_and, ↓reduceIte] using
        h_ras.readPacked_eq hw (mul_add_lt_mul_bound hb hloc) (hls_loc b hb loc hloc),
    fun b hb k hk => by
      simpa only [fs, csrToFast, hb, true_and, ↓reduceIte] using
        (h_pt.seq h_pt_ras).readPacked_eq hw (mul_add_lt_mul_bound hb hk) (hfbp_k b hb k hk),
    fun j hj => ⟨h_fs_ras.readPacked_eq hw hj (hfs_j j hj),
      h_po_ras.readPacked_eq hw hj (hpo_j j hj)⟩,
    hras_sl, fun b hb => ?_⟩
  have hidx : 16 * b + 1 < 16 * numBucketsWhp n_max := by omega
  rw [hras_salt _ hidx (by omega)]
  exact (h_bp_pt.seq (h_po.seq (h_fs.seq h_ls))).readPacked_eq hw hidx
    ((hbp_odd _ hidx (by omega)).trans
      ((readPacked_writePacked_of_ne hw _ (by omega) 0).trans (hsalts_mem b hb)))

private def CsrToFastPart1Pre (w : ℕ) (d : WhpCoreParams × ℕ) (_s : Memory.State) : Prop :=
  WhpLargeEnvGen w d.1 d.2

private theorem realizes_csrToFastPart1a :
    Realizes .exact csrToFastPart1aProg
      (WordEncoding.encode (α := WhpCoreParams × ℕ))
      (WordEncoding.encode (α := ℕ))
      CsrToFastPart1Pre
      (fun _ _ => 0) := by
  unfold csrToFastPart1aProg
  realize [realizes_mkHealRtGen, realizes_mkPermRtGen, realizes_readPackedGen,
    realizes_writePackedGen, realizes_bpPrefixLoop, realizes_fillBackPtrOuterLoop,
    realizes_permuteByTarget]
  all_goals (
    rcases d with ⟨cp, base⟩
    obtain ⟨c, U, V, _, n_max, henv, rfl⟩ := h
    rcases henv.2.2.1 with rfl
    have hth := henv.2.2.2.1
    have hM_pos : 0 < numBucketsWhp n_max := Nat.two_pow_pos _
    obtain ⟨hM_lt, h16M, _, _, _, _, _, _⟩ := hl_bounds henv
    have hmr := mkHealRtGenProg_spec (c := c) (U := U) (V := V) (w := w) (n_max := n_max)
      (base := base) hth s
    have hmp := mkPermRtGenProg_spec (c := c) (U := U) (V := V) (w := w) (n_max := n_max)
      (base := base) hth s
    simp only [hmr.1, hmr.2.1, hmp.1, hmp.2.1,
      hlBase_mk, hlW_mk, hlM_mk, hlGBits_mk, hlOffBm_mk, Prod.mk.eta] at *
    first
    | exact henv.fits_const (by decide)
    | exact henv.fits_of_le_n_max (by omega)
    | exact ⟨c, U, V, w, n_max, henv, rfl⟩
    | exact to_true_exists (henv.bktMeta_safe (idx := 0) (by omega))
    | exact to_true_exists (henv.bktMeta_safe (idx := 2 * numBucketsWhp n_max) (by omega))
    | exact bpPrefixLoop_safe henv (numBucketsWhp n_max) 0 0 _ (by omega)
    | exact fillBackPtrOuterLoop_safe henv (numBucketsWhp n_max) 0 _ (by omega)
  )

private theorem realizes_csrToFastPart1b :
    Realizes .exact csrToFastPart1bProg
      (WordEncoding.encode (α := (WhpCoreParams × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => WhpLargeEnvGen w d.1.1 d.1.2)
      (fun _ _ => 0) := by
  unfold csrToFastPart1bProg
  realize [realizes_mkHealRtGen, realizesBounded_subSat.toRealizes, realizes_fillPoolOwnerLoop,
    realizes_fillFreeStackLoop, realizes_fillLocStateOuterLoop, realizes_resetAllSlicesLoop]
  all_goals (
    rcases d with ⟨⟨cp, base⟩, tb⟩
    obtain ⟨c, U, V, _, n_max, henv, rfl⟩ := h
    rcases henv.2.2.1 with rfl
    have hth := henv.2.2.2.1
    obtain ⟨_, h16M, _, _, _, _, _, _⟩ := hl_bounds henv
    have hmr := mkHealRtGenProg_spec (c := c) (U := U) (V := V) (w := w) (n_max := n_max)
      (base := base) hth s
    simp only [hmr.1, hmr.2.1, hlM_mk, hlPoolSize_mk, Prod.mk.eta] at *
    first
    | exact henv.fits_of_le_n_max (by omega)
    | exact ⟨c, U, V, w, n_max, henv, rfl⟩
    | exact fillPoolOwnerLoop_safe henv (poolSizeWhp n_max) 0 _ (by omega)
    | exact fillFreeStackLoop_safe henv (poolSizeWhp n_max) 0 _ (by omega)
    | exact fillLocStateOuterLoop_safe henv (numBucketsWhp n_max) 0 _ (by omega)
    | exact resetAllSlicesLoop_safe henv (3 * numBucketsWhp n_max) 0 _ (by omega)
  )

private theorem realizes_csrToFastPart1 :
    Realizes .exact csrToFastPart1Prog
      (WordEncoding.encode (α := WhpCoreParams × ℕ))
      (WordEncoding.encode (α := ℕ))
      CsrToFastPart1Pre
      (fun _ _ => 0) := by
  unfold csrToFastPart1Prog
  realize [realizes_csrToFastPart1a, realizes_csrToFastPart1b]
  all_goals
    rcases d with ⟨cp, base⟩
    exact h

/-- Precondition for `csrToFastGenProg` (`d = (wp, base)`). -/
@[expose] def CsrToFastPre (w : ℕ) (d : WhpParams × ℕ) (s : Memory.State) : Prop :=
  ∃ (c U V w₀ n_max : ℕ) (θ : SeedWhp c U n_max) (csr : CsrState) (dict : Dictionary.State U)
      (salts : ℕ → ℕ),
    WhpLargeEnv c U V w₀ n_max w d.2 ∧
    d.1 = mkWhpParams c U V w₀ n_max ∧
    SeedWhpMemRep d.2 c U w₀ n_max θ s.mem ∧
    CsrMemRep d.2 c U V w₀ n_max csr s.mem ∧
    ValidCsrState U V n_max (bktHash c U n_max θ.bkt) csr dict ∧
    (∀ p, csr.qArr p < 2 ^ quotBitsWhp U n_max ∧ csr.vArr p < max V 1) ∧
    GoodSeedOnState c U n_max θ dict ∧
    (∀ b < numBucketsWhp n_max,
      readPacked (d.2 + offBktMeta c U V w₀ n_max) (globalPtrBits n_max) w s.mem (16 * b + 1) =
        salts b)

/-- `Realizes .exact` certificate for `csrToFastGenProg`. -/
theorem realizes_csrToFastGen :
    Realizes .exact csrToFastGenProg
      (WordEncoding.encode (α := WhpParams × ℕ))
      (WordEncoding.encode (α := Unit))
      CsrToFastPre
      (fun _ _ => 0) := by
  unfold csrToFastGenProg
  realize [realizes_csrToFastPart1, realizes_mkHealRtGen, realizes_mkHashRtGen,
    realizes_buildAllBucketsOuterLoop, realizes_fillFinalBktMetaLoop,
    realizes_zeroTrieChildrenLoop, realizes_writeHealHdrsAndTrieMeta]
  all_goals (
    rcases d with ⟨wp, base⟩
    obtain ⟨c, U, V, _, n_max, θ, csr, dict, salts, henv, rfl, hseed, hrep, hcsr, hqv, hgood,
      hsalts_mem⟩ := h
    rcases henv.2.2.1 with rfl
    have hth := henv.2.2.2.1
    have hwp1 : (mkWhpParams c U V w n_max).1 = mkWhpCoreParams c U V w n_max := by
      unfold mkWhpParams; split <;> rfl
    obtain ⟨s_ras, hp1, hseed_ras, -, -, -, -, -, hras_sl, -⟩ :=
      csrToFastPart1_spec henv hseed hrep hcsr hqv hgood hsalts_mem
    have hmr := mkHealRtGenProg_spec (c := c) (U := U) (V := V) (w := w) (n_max := n_max)
      (base := base) hth s_ras
    have hmh := mkHashRtGenProg_spec (c := c) (U := U) (V := V) (w := w) (n_max := n_max)
      (base := base) hth s_ras
    simp only [hwp1] at *
    simp only [hp1.step.state_eq, hp1.step.result_eq, hmr.1, hmr.2.1, hmh.1, hmh.2.1, Prod.mk.eta,
      wp_large_offTrieChild0 hth, wp_large_offTrieChild1 hth,
      wp_large_offTrieMeta0 hth, wp_large_offTrieMeta1 hth, mkHealRt, hlM, hlTcEntries] at *
    first
    | exact ⟨c, U, V, w, n_max, henv, rfl⟩
    | exact buildAllBucketsOuterLoop_safe henv (numBucketsWhp n_max) 0 _ (by omega) hseed_ras
        (fun sIdx hsIdx _ => hras_sl sIdx hsIdx)
    | exact fillFinalBktMetaLoop_safe henv (numBucketsWhp n_max) 0 _ (by omega)
    | exact zeroTrieChildrenLoop_safe henv (trieChildEntriesWhp c n_max) 0 _ (by omega)
    | exact ⟨c, U, V, w, n_max, henv, rfl, rfl, rfl⟩
  )

/-- Exact specification of `csrToFastGenProg`: refines `csrToFast c U n_max θ csr salts` into
`FastMemRep` while preserving `SeedWhpMemRep`, `frontier`, and caller memory outside
`[base, base + largeSpaceWhp c U V w n_max)`. -/
theorem csrToFastGenProg_spec {c U V w n_max base : ℕ}
    {θ : SeedWhp c U n_max} {csr : CsrState} {dict : Dictionary.State U} {salts : ℕ → ℕ}
    {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : CsrMemRep base c U V w n_max csr s.mem)
    (hcsr : ValidCsrState U V n_max (bktHash c U n_max θ.bkt) csr dict)
    (hqv : ∀ p, csr.qArr p < 2 ^ quotBitsWhp U n_max ∧ csr.vArr p < max V 1)
    (hgood : GoodSeedOnState c U n_max θ dict)
    (hsalts_mem : ∀ b < numBucketsWhp n_max,
      readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s.mem (16 * b + 1) =
        salts b) :
    let prog := csrToFastGenProg (mkWhpParams c U V w n_max, base)
    let s' := (Memory.spec 0).clientState s prog
    SeedWhpMemRep base c U w n_max θ s'.mem ∧
    FastMemRep base c U V w n_max (csrToFast c U n_max θ csr salts) s'.mem ∧
    s'.frontier = s.frontier ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    (∀ a, (a < base ∨ base + largeSpaceWhp c U V w n_max ≤ a) → s'.mem a = s.mem a) := by
  have hw := henv.2.1; have hth := henv.2.2.2.1
  obtain ⟨_, -, -, -, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    largeOffsetChain c U V w n_max
  obtain ⟨_, h16M, _, hps_le, _, _, _, _⟩ := hl_bounds henv
  obtain ⟨hbnd_good, _⟩ := csrToFast_bounds_of_good hth hcsr hgood
  obtain ⟨_, hbp_adj, _, hbp_mono⟩ := backPrefix_spec (numBucketsWhp n_max) (capFrontWhp n_max)
    csr.fbStart
  set fs := csrToFast c U n_max θ csr salts with hfs
  -- Phases A–E1: `csrToFastPart1Prog`
  obtain ⟨s_ras, hp1, hseed_ras, hfb_ras, hqv_ras, hls_ras, hbp_ras, hpool_ras, hras_sl,
    hsalts_ras⟩ := csrToFastPart1_spec henv hseed hrep hcsr hqv hgood hsalts_mem
  -- Phase E2: `buildAllBucketsOuterLoopProg`
  have hbp_ps : ∀ b < numBucketsWhp n_max,
      ∀ k < (csr.fbStart (b + 1) - csr.fbStart b) - capFrontWhp n_max,
        fs.backPtr b k < poolSizeWhp n_max := fun b hb k hk => by
    simp only [fs, csrToFast, hb, true_and, ↓reduceIte, hk]
    have := hbp_mono (b + 1) _ hb le_rfl; have := hbp_adj b hb; omega
  obtain ⟨hfr_bab, hvp_bab, hbab_sl, hbab_salts, hout_bab⟩ :=
    buildAllBucketsOuterLoop_spec (salts := salts) (s₀ := s_ras)
      henv hcsr.2.1 hbnd_good hbp_ps hseed_ras hfb_ras (fun i hi => (hqv_ras i hi).1) hbp_ras
      (numBucketsWhp n_max) 0 s_ras (by omega)
      (fun sIdx hsIdx => by simp only [Nat.not_lt_zero, ↓reduceIte]; exact hras_sl sIdx hsIdx)
      hsalts_ras (fun _ _ => rfl)
  have h_bab := FrameStep.of_Ico₂ hfr_bab hvp_bab hout_bab
  -- Phase F: `fillFinalBktMetaLoopProg`
  obtain ⟨h_ffm, hffm_bm, hffm_keep⟩ := FrameStep.of_Ico_pair <|
    fillFinalBktMetaLoop_spec (s₀ := h_bab.dst) henv
      (fun b hb => ⟨hcsr.2.1 b hb, Nat.sub_le_of_le_add
        ((fbStart_mono_of_adj hcsr.2.1 (b + 1) _ hb le_rfl).trans hcsr.2.2.1 |>.trans
          (Nat.le_add_right _ _))⟩)
      (fun x hx => h_bab.readPacked_eq hw (Nat.lt_add_one_of_le hx) (hfb_ras x hx))
      (numBucketsWhp n_max) 0 h_bab.dst (by omega) (by simp) (fun _ _ _ => rfl) (fun _ _ => rfl)
  -- Phase G1–G2: `zeroTrieChildrenLoopProg` and `writeHealHdrsAndTrieMetaProg`
  obtain ⟨h_ztc, hztc_ch⟩ := FrameStep.of_Ico <|
    zeroTrieChildrenLoop_spec henv (trieChildEntriesWhp c n_max) 0 h_ffm.dst (by omega) (by simp)
  obtain ⟨hfr_whd, hvp_whd, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11,
    hm12, hm13, hm14, hm15, htm0_2, htm1_2, hout_whd⟩ :=
    writeHealHdrsAndTrieMetaProg_spec (freeTop := fs.poolFreeTop) henv
      (henv.fits_of_le_n_max ((Nat.sub_le _ _).trans hps_le)) h_ztc.dst
  have h_whd := FrameStep.of_Ico₂ hfr_whd hvp_whd hout_whd
  simp only [Nat.zero_add] at hbab_sl hffm_bm hztc_ch
  have h_ffm_fin := h_ztc.seq h_whd
  have h_ras_fin := h_bab.seq (h_ffm.seq h_ffm_fin)
  have htot : FrameStep w (base + largeSpaceWhp c U V w n_max)
      (Set.Ico base (base + largeSpaceWhp c U V w n_max)) s
      (csrToFastGenProg (mkWhpParams c U V w n_max, base)) h_whd.dst () := by
    unfold csrToFastGenProg
    simp only [pure_bind, show (mkWhpParams c U V w n_max).1 = mkWhpCoreParams c U V w n_max from
      congrArg Prod.fst (ite_eq_right (Nat.not_lt.mpr hth))]
    exact (hp1.bind <| FrameStep.bind_readOnly (stepSpec_mkHealRt hth s_ras) <|
      FrameStep.bind_readOnly
        (let h := mkHashRtGenProg_spec hth s_ras; ⟨h.1, h.2.1, h.2.2.2⟩) <| by
      dsimp only [mkHealRt, hlM, hlTcEntries] at h_ras_fin ⊢
      simp only [wp_large_offTrieChild0 hth, wp_large_offTrieChild1 hth,
        wp_large_offTrieMeta0 hth, wp_large_offTrieMeta1 hth]
      exact h_ras_fin).mono
  dsimp only; rw [htot.step.state_eq]
  refine ⟨SeedWhpMemRep.congr_hash hw
      (fun a _ _ => (h_ras_fin.frame a (by simp only [Set.mem_union, Set.mem_Ico]; omega)).symm)
      hseed_ras,
    ?_, htot.frontier, htot.step.valid,
    fun a ha => htot.frame a (by simp only [Set.mem_Ico]; omega)⟩
  refine ⟨⟨Nat.zero_le _, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11⟩,
    fun b hb => ?_,
    ⟨fun i hi => ⟨h_ras_fin.readPacked_eq hw hi (hqv_ras i hi).1,
      h_ras_fin.readPacked_eq hw hi (hqv_ras i hi).2⟩,
    fun b hb loc hloc => h_ras_fin.readPacked_eq hw (mul_add_lt_mul_bound hb hloc)
      (hls_ras b hb loc hloc),
    fun b hb k hk => h_ras_fin.readPacked_eq hw (mul_add_lt_mul_bound hb hk) (hbp_ras b hb k hk),
    fun j hj => ⟨h_ras_fin.readPacked_eq hw hj (hpool_ras j hj).1,
      h_ras_fin.readPacked_eq hw hj (hpool_ras j hj).2⟩,
    fun sIdx hsIdx => ?_,
    BufRt.memRep_empty (rt := mkBufRt c U V w n_max base 0) (Nat.succ_pos _) hm12 hm13
      (show ∀ idx < trieChildEntriesWhp c n_max,
          readPacked (base + offTrieChild0 c U V w n_max) (globalPtrBits n_max) w _ idx = 0 from
        fun idx hidx => h_whd.readPacked_eq hw hidx (hztc_ch idx hidx).1) htm0_2,
    BufRt.memRep_empty (rt := mkBufRt c U V w n_max base 1) (Nat.succ_pos _) hm14 hm15
      (show ∀ idx < trieChildEntriesWhp c n_max,
          readPacked (base + offTrieChild1 c U V w n_max) (globalPtrBits n_max) w _ idx = 0 from
        fun idx hidx => h_whd.readPacked_eq hw hidx (hztc_ch idx hidx).2) htm1_2,
    fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩
  · have hs_b := (hffm_keep (16 * b + 1) (by omega) (Or.inl (by omega))).trans (hbab_salts b hb)
    obtain ⟨_, _, _, _, _, _, _, _, _⟩ := hffm_bm b hb
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      try rw [show fs.bktCount b = _ from ite_eq_left hb]
      try rw [show fs.liveInsCount b = _ from ite_eq_left hb]
      try rw [show fs.bktSalt b = salts b from ite_eq_left hb]
      exact h_ffm_fin.readPacked_eq hw (show _ < 16 * numBucketsWhp n_max by omega) (by assumption)
  · have hdiv_lt : sIdx / 3 < numBucketsWhp n_max := by omega
    let hbm_bab idx (hidx : idx < 16 * numBucketsWhp n_max) (h10 : 10 ≤ idx % 16) :=
      h_ffm_fin.readPacked_eq hw hidx (hffm_keep idx hidx (Or.inr h10))
    simpa only [hfs, csrToFast, hdiv_lt, true_and, ↓reduceIte] using
      bTreeSliceMemRep_congr hw hsIdx
        ⟨hbm_bab _ (by omega) (by omega), hbm_bab _ (by omega) (by omega)⟩
        (fun a _ _ => (h_ffm.seq h_ffm_fin).frame a
          (by simp only [Set.mem_union, Set.mem_Ico]; omega))
        (by simpa only [hfs, csrToFast, hdiv_lt, true_and, ↓reduceIte] using hbab_sl sIdx hsIdx)

/-! ## Section 2: `trySelfHealGenProg` (`CsrMemRep → WhpMemRep`) -/

/-- Check `GoodSeedOnState` on `CsrMemRep` and immediately convert in place to `FastMemRep` if
`ok = 1` (`d = (wp, base)`). -/
@[irreducible] def trySelfHealGenProg : WhpParams × ℕ → Memory.Prog Unit
  | d => do
    let one_v ← pure 1
    let ok ← checkGoodSeedOnStateGenProg d
    if ok = one_v then
      csrToFastGenProg d
    else
      pure ()

/-- Precondition for `trySelfHealGenProg` (`d = (wp, base)`). -/
@[expose] def TrySelfHealPre (w : ℕ) (d : WhpParams × ℕ) (s : Memory.State) : Prop :=
  ∃ (c U V w₀ n_max : ℕ) (θ : SeedWhp c U n_max) (csr : CsrState) (dict : Dictionary.State U),
    WhpLargeEnv c U V w₀ n_max w d.2 ∧
    d.1 = mkWhpParams c U V w₀ n_max ∧
    SeedWhpMemRep d.2 c U w₀ n_max θ s.mem ∧
    CsrMemRep d.2 c U V w₀ n_max csr s.mem ∧
    ValidCsrState U V n_max (bktHash c U n_max θ.bkt) csr dict ∧
    (∀ p, csr.qArr p < 2 ^ quotBitsWhp U n_max ∧ csr.vArr p < max V 1)

/-- `Realizes .exact` certificate for `trySelfHealGenProg`. -/
theorem realizes_trySelfHealGen :
    Realizes .exact trySelfHealGenProg
      (WordEncoding.encode (α := WhpParams × ℕ))
      (WordEncoding.encode (α := Unit))
      TrySelfHealPre
      (fun _ _ => 0) := by
  unfold trySelfHealGenProg
  realize [realizes_checkGoodSeedOnStateGen, realizes_csrToFastGen]
  all_goals (
    rcases d with ⟨wp, base⟩
    obtain ⟨c, U, V, _, n_max, θ, csr, dict, henv, rfl, hseed, hrep, hcsr, hqv⟩ := h
    rcases henv.2.2.1 with rfl
    first
    | exact henv.fits_const (by decide)
    | exact ⟨c, U, V, w, n_max, θ, henv, rfl, hseed⟩
    | (obtain ⟨hck_res, hck_seed, hck_rep, hck_salts, _, _, _⟩ :=
         checkGoodSeedOnStateGenProg_spec henv hseed hrep hcsr (s := s)
       have hok_eq : (checkGoodSeedOnState c U n_max θ csr).1 = true := by
         cases hok : (checkGoodSeedOnState c U n_max θ csr).1 <;> simp_all
       exact ⟨c, U, V, w, n_max, θ, csr, dict, (checkGoodSeedOnState c U n_max θ csr).2,
         henv, rfl, hck_seed, hck_rep, hcsr, hqv, (checkGoodSeedOnState_spec hcsr).1.mp hok_eq,
         hck_salts⟩)
  )

/-- Exact specification of `trySelfHealGenProg`: refines `trySelfHeal c U n_max θ csr` into
`WhpMemRep` while preserving `frontier` and memory outside `[base, base + largeSpaceWhp)`. -/
theorem trySelfHealGenProg_spec {c U V w n_max base : ℕ}
    {θ : SeedWhp c U n_max} {csr : CsrState} {dict : Dictionary.State U}
    {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : CsrMemRep base c U V w n_max csr s.mem)
    (hcsr : ValidCsrState U V n_max (bktHash c U n_max θ.bkt) csr dict)
    (hqv : ∀ p, csr.qArr p < 2 ^ quotBitsWhp U n_max ∧ csr.vArr p < max V 1) :
    let prog := trySelfHealGenProg (mkWhpParams c U V w n_max, base)
    let s' := (Memory.spec 0).clientState s prog
    WhpMemRep base c U V w n_max θ (trySelfHeal c U n_max θ csr) s'.mem ∧
    s'.frontier = s.frontier ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    (∀ a, (a < base ∨ base + largeSpaceWhp c U V w n_max ≤ a) → s'.mem a = s.mem a) := by
  have hth := henv.2.2.2.1
  obtain ⟨hck_res, hck_seed, hck_rep, hck_salts, hck_fr, hck_vp, hck_out⟩ :=
    checkGoodSeedOnStateGenProg_spec henv hseed hrep hcsr (s := s)
  set s1 := (Memory.spec 0).clientState s
    (checkGoodSeedOnStateGenProg (mkWhpParams c U V w n_max, base))
  dsimp only [trySelfHeal]
  cases hok : (checkGoodSeedOnState c U n_max θ csr).1
  · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hck_res ⊢
    have hstep : StepSpec w (base + largeSpaceWhp c U V w n_max) s
        (trySelfHealGenProg (mkWhpParams c U V w n_max, base)) s1 () := by
      unfold trySelfHealGenProg; simp only [pure_bind]
      refine StepSpec.bind ⟨rfl, hck_res, hck_vp⟩ ?_
      simpa only [Nat.zero_ne_one, ↓reduceIte] using StepSpec.pure _ _
    rw [hstep.state_eq]
    exact ⟨⟨hth, hck_seed, hck_rep⟩, hck_fr, hstep.valid, hck_out⟩
  · obtain ⟨hcf_seed, hcf_rep, hcf_fr, hcf_vp, hcf_out⟩ := csrToFastGenProg_spec henv
      hck_seed hck_rep hcsr hqv ((checkGoodSeedOnState_spec hcsr).1.mp hok) hck_salts (s := s1)
    simp only [hok, ↓reduceIte] at hck_res ⊢
    have hstep : StepSpec w (base + largeSpaceWhp c U V w n_max) s
        (trySelfHealGenProg (mkWhpParams c U V w n_max, base))
        ((Memory.spec 0).clientState s1 (csrToFastGenProg (mkWhpParams c U V w n_max, base)))
        () := by
      unfold trySelfHealGenProg; simp only [pure_bind]
      refine StepSpec.bind ⟨rfl, hck_res, hck_vp⟩ ?_
      simp only [↓reduceIte]; exact ⟨rfl, rfl, hcf_vp⟩
    rw [hstep.state_eq]
    exact ⟨⟨hth, hcf_seed, hcf_rep⟩, hcf_fr.trans hck_fr, hstep.valid,
      fun a ha => (hcf_out a ha).trans (hck_out a ha)⟩

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
