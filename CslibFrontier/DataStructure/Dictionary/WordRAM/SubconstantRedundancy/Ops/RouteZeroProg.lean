/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
import CslibFrontier.Foundations.Data.Nat.Bitwise.Mask
import CslibFrontier.Tactic.Realize

/-!
# Low-Level Programs and `Realizes` Certificates for Level `0 → 1` Routing

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5.1 and Section 5.6). Factors out the `WordEncoding` and `Realizes .exact` (`¬ReadsWidth`)
realization layer for top-level `0 → 1` key routing and `LevelDesc` step-parameter lookup cleanly
below `Layout` and `TreeMemRep`:

1. **Overflow-free level-`0` key split (`paddedSplitZero`)**: defines `paddedSplitZero` and
   `paddedSplitZeroGenProg` (`Realizes .exact`, `0` memory operations, empty modifies-set)
   computing `(x % 2 ^ s₀, x / 2 ^ s₀)` for both external (`tag = 0`, `x = idx`) and sentinel
   (`tag = 1`, `x = U + idx`) keys without forming `U + idx` in registers.
2. **Descriptor lookup and level `0 ↔ 1` builders (`DescLookupEnv`, `RouteZeroEnv`)**: defines
   `word_enc_structure` encodings `encDescLookupEnv` (`9` words) and `encRouteZeroEnv` (`11`
   words) and `buildPrimZeroOneGenProg` (`cost ≤ 96` read-only).
3. **Top-level key routing (`routeKeyToCoordOneGenProg`)**: composes `paddedSplitZeroGenProg`,
   `buildPrimZeroOneGenProg`, and `primZeroToCoordOneGenProg` with `RouteKeyToCoordOnePre` and
   parameter-free `Realizes .exact`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.paddedSplitZero`,
  `paddedSplitZeroGenProg`, `PaddedSplitZeroPre`: overflow-free level-`0` Feistel coordinate
  split.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.DescLookupEnv`,
  `encDescLookupEnv`, `RouteZeroEnv`, `encRouteZeroEnv`: descriptor-table and level-`0` routing
  parameter records and `WordEncoding` instances.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.BuildZeroOneStepPre`,
  `buildPrimZeroOneGenProg`, `routeKeyToCoordOneGenProg`, `RouteKeyToCoordOnePre`: parameter
  builder and top-level level-`1` router.

## Main results

* `paddedSplitZero_real_eq`, `paddedSplitZero_sentinel_eq`, `paddedSplitZero_framedTriple`,
  `realizes_paddedSplitZeroGen`: algebraic correctness, `Memory.FramedTriple`, and `Realizes .exact`
  for `paddedSplitZeroGenProg`.
* `buildPrimZeroOne_framedTriple`, `realizes_buildPrimZeroOneGen`,
  `realizes_routeKeyToCoordOneGen`: framed specifications and parameter-free `Realizes .exact`
  certificates for all exported programs.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.PrimStepCoordProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.StepCoordProg

/-! ## Section 1: Overflow-Free Level-`0` Key Splitting (`paddedSplitZero`) -/

/-- Split an external key (`tag = 0`, `idx = u < U`) or sentinel key (`tag = 1`, `x = U + idx`)
into `(x % 2 ^ s₀, x / 2 ^ s₀)` without forming `U + idx` on a `w`-bit Word RAM. -/
@[expose] def paddedSplitZero (U s₀ tag idx : ℕ) : ℕ × ℕ :=
  let B₀ := 1 <<< s₀
  let mask₀ := B₀ - 1
  if tag == 0 then
    (idx &&& mask₀, idx >>> s₀)
  else
    let sumLo := (U &&& mask₀) + (idx &&& mask₀)
    (sumLo &&& mask₀, (U >>> s₀) + (idx >>> s₀) + (sumLo >>> s₀))

/-- For `tag = 0`, `paddedSplitZero U s₀ 0 u = (u % 2 ^ s₀, u / 2 ^ s₀)`. -/
theorem paddedSplitZero_real_eq (U s₀ u : ℕ) :
    paddedSplitZero U s₀ 0 u = (u % 2 ^ s₀, u / 2 ^ s₀) := by
  unfold paddedSplitZero
  simp only [BEq.refl, ↓reduceIte, Nat.shiftLeft_eq, one_mul,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]

/-- For `tag = 1`, `paddedSplitZero U s₀ 1 i = ((U + i) % 2 ^ s₀, (U + i) / 2 ^ s₀)`. -/
theorem paddedSplitZero_sentinel_eq (U s₀ i : ℕ) :
    paddedSplitZero U s₀ 1 i = ((U + i) % 2 ^ s₀, (U + i) / 2 ^ s₀) := by
  unfold paddedSplitZero
  have hne : (1 == 0) = false := rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.shiftLeft_eq, one_mul,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  set B := 2 ^ s₀
  have hB : 0 < B := Nat.two_pow_pos s₀
  have hU := Nat.mod_add_div U B
  have hi := Nat.mod_add_div i B
  have hmul : B * (U / B) + B * (i / B) = (U / B + i / B) * B := by
    rw [← Nat.mul_add, Nat.mul_comm]
  have hdecomp : U + i = (U % B + i % B) + (U / B + i / B) * B := by
    omega
  ext
  · dsimp only
    rw [hdecomp, Nat.add_mul_mod_self_right]
  · dsimp only
    rw [hdecomp, Nat.add_mul_div_right _ _ hB]
    omega

/-- Parameter-free `Memory.Prog` wrapper for `paddedSplitZero`, taking `((U, s₀), (tag, idx))`. -/
def paddedSplitZeroGenProg : ((ℕ × ℕ) × (ℕ × ℕ)) → Memory.Prog (ℕ × ℕ)
  | ((U, s₀), (tag, idx)) =>
    let B₀ := 1 <<< s₀
    let mask₀ := B₀ - 1
    if tag = 0 then
      pure (idx &&& mask₀, idx >>> s₀)
    else
      let sumLo := (U &&& mask₀) + (idx &&& mask₀)
      pure (sumLo &&& mask₀, (U >>> s₀) + (idx >>> s₀) + (sumLo >>> s₀))

/-- Safety domain for `paddedSplitZeroGenProg`: requires `U` and `idx` to fit in `w`-bit words,
`2 * 2 ^ s₀ ≤ 2 ^ w`, and `(U + idx) / 2 ^ s₀ < 2 ^ w` when `tag ≠ 0`. -/
@[expose] def PaddedSplitZeroPre (w : ℕ) : ((ℕ × ℕ) × (ℕ × ℕ)) → Memory.State → Prop
  | ((U, s₀), (tag, idx)), _ =>
    Fits w U ∧ Fits w idx ∧ 2 * 2 ^ s₀ ≤ 2 ^ w ∧
      (tag ≠ 0 → (U + idx) / 2 ^ s₀ < 2 ^ w)

/-- `Memory.FramedTriple` specification for `paddedSplitZeroGenProg` (`cost ≤ 0`, empty
modifies-set). -/
theorem paddedSplitZero_framedTriple (w U s₀ tag idx : ℕ) (s : Memory.State) :
    Memory.FramedTriple w s (paddedSplitZeroGenProg ((U, s₀), (tag, idx))) 0 ∅ fun r t =>
      r = paddedSplitZero U s₀ tag idx ∧ t = s := by
  dsimp only [paddedSplitZeroGenProg, paddedSplitZero]
  by_cases h : tag = 0
  · subst h
    simp only [↓reduceIte, BEq.refl]
    exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
  · have hb : (tag == 0) = false := beq_false_of_ne h
    simp only [h, ↓reduceIte, hb, Bool.false_eq_true]
    exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `paddedSplitZeroGenProg`
(`¬ReadsWidth`). -/
theorem realizes_paddedSplitZeroGen :
    Realizes .exact paddedSplitZeroGenProg
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      PaddedSplitZeroPre (fun _ _ => 0) := by
  realize
  all_goals (
    rcases d with ⟨⟨U, s₀⟩, ⟨tag, idx⟩⟩
    obtain ⟨hU, hidx, h2B, hquot⟩ := h
    have hs₀_lt : s₀ < w := by
      by_contra hge
      have hpow := Nat.pow_le_pow_right Nat.two_pos (not_lt.mp hge)
      have hpos := Nat.two_pow_pos s₀
      omega
    have hB_pos : 1 ≤ 1 <<< s₀ := by
      rw [Nat.shiftLeft_eq, one_mul]
      exact Nat.one_le_two_pow
    have hB_fit : Fits w (1 <<< s₀) := by
      dsimp only [Fits] at h2B ⊢
      rw [Nat.shiftLeft_eq, one_mul]
      have hpos := Nat.two_pow_pos s₀
      omega
    try exact hB_fit
    try exact hB_pos)
  all_goals (
    have hne : tag ≠ 0 := by omega
    have hq_lt := hquot hne
    have hpeq := congrArg Prod.snd (paddedSplitZero_sentinel_eq U s₀ idx)
    unfold paddedSplitZero at hpeq
    have h1_b : (1 == 0) = false := rfl
    simp only [h1_b, Bool.false_eq_true, ↓reduceIte] at hpeq
    have hu_m := (Nat.mask_split_pow U s₀).2
    have hi_m := (Nat.mask_split_pow idx s₀).2
    dsimp only [Fits] at *
    omega)

/-! ## Section 2: `DescLookupEnv`, `RouteZeroEnv`, and Level-`0 ↔ 1` Builders -/

/-- `9`-word runtime environment for `LevelDesc`-driven coordinate routing. -/
structure DescLookupEnv where
  /-- Shared Word-RAM evaluation scalars (`7` words). -/
  sc : SharedEvalScalars
  /-- Bit offset of the `(depth + 1)`-row `LevelDesc` table in `sc.streamBase`. -/
  descBaseOff : ℕ
  /-- Bit width of each `LevelDesc` scalar field (`descFieldBits`). -/
  descFieldBits : ℕ
  deriving DecidableEq

/-- Faithful `9`-word register encoding of `DescLookupEnv`. -/
word_enc_structure encDescLookupEnv : DescLookupEnv where
  sc : encSharedEvalScalars,
  descBaseOff : wordWords,
  descFieldBits : wordWords

instance : WordEncoding DescLookupEnv := ⟨9, encDescLookupEnv⟩

/-- `11`-word runtime environment for top-level routing `routeKeyToCoordOneGenProg`. -/
structure RouteZeroEnv where
  /-- Schedule key universe `U`. -/
  univ : ℕ
  /-- Top-level branching bit width `P.branchBits 0`. -/
  branchBits0 : ℕ
  /-- Level-descriptor lookup environment (`9` words). -/
  de : DescLookupEnv
  deriving DecidableEq

/-- Faithful `11`-word register encoding of `RouteZeroEnv`. -/
word_enc_structure encRouteZeroEnv : RouteZeroEnv where
  univ : wordWords,
  branchBits0 : wordWords,
  de : encDescLookupEnv

instance : WordEncoding RouteZeroEnv := ⟨11, encRouteZeroEnv⟩

/-- Build `PrimZeroOneParams` in registers from `LevelDesc` rows `0` and `1` (`96` memory calls,
frame `∅`). -/
def buildPrimZeroOneGenProg (de : DescLookupEnv) : Memory.Prog PrimZeroOneParams := do
  let loc0 : LevelDescLoc := ⟨de.sc.streamBase, de.descBaseOff, de.descFieldBits, de.sc.w, 0⟩
  let loc1 : LevelDescLoc := ⟨de.sc.streamBase, de.descBaseOff, de.descFieldBits, de.sc.w, 1⟩
  let d0 ← readLevelDescGenProg loc0
  let d1 ← readLevelDescGenProg loc1
  let sp ← buildStepCoordGenProg
    ⟨de.sc, d0.toStepParent, d1.toStepChild,
      d0.seedBaseOff, d0.nodeHashSeedBits, d1.seedBaseOff, d1.nodeHashSeedBits⟩
  pure
    { topRouter := setRouterBitOff sp.routerTemplate sp.parentBaseBitOff
      lvl1BaseBitOff := sp.childBaseBitOff
      lvl1NodeSeedBits := sp.childNodeSeedBits
      idTriTemplate := sp.childIdTemplate }

/-- Safety precondition for `buildPrimZeroOneGenProg`. -/
@[expose] def BuildZeroOneStepPre (w : ℕ) (de : DescLookupEnv) (s : Memory.State) : Prop :=
  let loc0 : LevelDescLoc := ⟨de.sc.streamBase, de.descBaseOff, de.descFieldBits, de.sc.w, 0⟩
  let loc1 : LevelDescLoc := ⟨de.sc.streamBase, de.descBaseOff, de.descFieldBits, de.sc.w, 1⟩
  let d0 := readLevelDescPure loc0 s.mem
  let d1 := readLevelDescPure loc1 s.mem
  LevelDescAccessPre w loc0 s ∧
  LevelDescAccessPre w loc1 s ∧
  BuildStepCoordPre w
    ⟨de.sc, d0.toStepParent, d1.toStepChild,
      d0.seedBaseOff, d0.nodeHashSeedBits, d1.seedBaseOff, d1.nodeHashSeedBits⟩ s

/-- `Memory.FramedTriple` specification for `buildPrimZeroOneGenProg` (`cost ≤ 96`, empty
modifies-set). -/
theorem buildPrimZeroOne_framedTriple {w : ℕ} {de : DescLookupEnv} {s : Memory.State}
    (hpre : BuildZeroOneStepPre w de s) :
    let loc0 : LevelDescLoc := ⟨de.sc.streamBase, de.descBaseOff, de.descFieldBits, de.sc.w, 0⟩
    let loc1 : LevelDescLoc := ⟨de.sc.streamBase, de.descBaseOff, de.descFieldBits, de.sc.w, 1⟩
    let d0 := readLevelDescPure loc0 s.mem
    let d1 := readLevelDescPure loc1 s.mem
    let sp := (Memory.spec 0).clientResult s (buildStepCoordGenProg
      ⟨de.sc, d0.toStepParent, d1.toStepChild,
        d0.seedBaseOff, d0.nodeHashSeedBits, d1.seedBaseOff, d1.nodeHashSeedBits⟩)
    Memory.FramedTriple w s (buildPrimZeroOneGenProg de) 96 ∅ fun p0 t =>
      p0 =
        { topRouter := setRouterBitOff sp.routerTemplate sp.parentBaseBitOff
          lvl1BaseBitOff := sp.childBaseBitOff
          lvl1NodeSeedBits := sp.childNodeSeedBits
          idTriTemplate := sp.childIdTemplate } ∧
      t = s := by
  obtain ⟨⟨tb0, hw0, hfb0, _, hbd0, _, hfr0⟩, ⟨tb1, hw1, hfb1, _, hbd1, hfit_tb, hfr1⟩, _⟩ :=
    hpre
  have hw_pos : 0 < w := by
    dsimp only [Fits] at hfit_tb
    by_contra hw_0
    have h0 : w = 0 := by omega
    subst h0
    omega
  unfold buildPrimZeroOneGenProg
  refine Memory.FramedTriple.bind_same (c₂ := 48)
    ((readLevelDesc_framedTriple hw0 hfb0 hbd0 hw_pos hfr0).mono le_rfl fun d0 t₁ hd0 => ?_)
  rw [hd0.1, hd0.2]
  refine Memory.FramedTriple.bind_same (c₂ := 0)
    ((readLevelDesc_framedTriple hw1 hfb1 hbd1 hw_pos hfr1).mono le_rfl fun d1 t₂ hd1 => ?_)
  rw [hd1.1, hd1.2]
  refine Memory.FramedTriple.bind_same (c₂ := 0)
    ((buildStepCoord_framedTriple w _ s).mono le_rfl fun sp t₃ hsp => ?_)
  rw [hsp.1, hsp.2]
  exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `buildPrimZeroOneGenProg`. -/
theorem realizes_buildPrimZeroOneGen :
    Realizes .exact buildPrimZeroOneGenProg
      (WordEncoding.encode (α := DescLookupEnv))
      (WordEncoding.encode (α := PrimZeroOneParams))
      BuildZeroOneStepPre (fun _ _ => 0) := by
  realize [realizes_readLevelDescGen, realizes_buildStepCoordGen]
  all_goals (
    obtain ⟨hr0, hr1, hbs_p⟩ := h
    have hld0 := readLevelDesc_state_and_cost
      ⟨d.sc.streamBase, d.descBaseOff, d.descFieldBits, d.sc.w, 0⟩ s
    have hld1 := readLevelDesc_state_and_cost
      ⟨d.sc.streamBase, d.descBaseOff, d.descFieldBits, d.sc.w, 1⟩ s
    have hw1 : 1 < w := hbs_p.1
    rw [hld0.1] at *
    rw [hld1.1] at *
    first
    | exact hr0
    | exact hr1
    | · rw [hld0.2.2, hld1.2.2]
        exact hbs_p
    | exact Nat.one_lt_two_pow (by omega))

/-! ## Section 3: Top-Level Key-to-Level-`1` Program and `Realizes` Certificate -/

/-- Route `(tag, idx)` (`tag = 0` for real key `u : Fin U`, `tag = 1` for sentinel key `i : Fin n`)
from `Fin P.paddedUniv` to its level-`1` coordinate `LevelCoordWord` (`≤ 96` descriptor reads plus
one level-`0` router round and one level-`1` ID compression). -/
def routeKeyToCoordOneGenProg : RouteZeroEnv × (ℕ × ℕ) → Memory.Prog LevelCoordWord
  | (rz, (tag, idx)) => do
    let (xL, xR) ← paddedSplitZeroGenProg ((rz.univ, rz.branchBits0), (tag, idx))
    let p0 ← buildPrimZeroOneGenProg rz.de
    primZeroToCoordOneGenProg (p0, (xL, xR))

/-- Safety domain for `routeKeyToCoordOneGenProg`. -/
@[expose] def RouteKeyToCoordOnePre (w : ℕ) : RouteZeroEnv × (ℕ × ℕ) → Memory.State → Prop
  | (rz, (tag, idx)), s =>
    PaddedSplitZeroPre w ((rz.univ, rz.branchBits0), (tag, idx)) s ∧
    BuildZeroOneStepPre w rz.de s ∧
    PrimZeroToCoordOnePre w
      ((Memory.spec 0).clientResult s (buildPrimZeroOneGenProg rz.de),
        paddedSplitZero rz.univ rz.branchBits0 tag idx) s

private theorem paddedSplitZero_state_res (U s₀ tag idx : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (paddedSplitZeroGenProg ((U, s₀), (tag, idx))) = s ∧
    (Memory.spec 0).clientResult s (paddedSplitZeroGenProg ((U, s₀), (tag, idx))) =
      paddedSplitZero U s₀ tag idx := by
  dsimp only [paddedSplitZeroGenProg, paddedSplitZero]
  by_cases h : tag = 0
  · subst h
    simp only [↓reduceIte, BEq.refl]
    exact ⟨StateTransitionSpec.clientState_pure _ _, StateTransitionSpec.clientResult_pure _ _⟩
  · have hb : (tag == 0) = false := beq_false_of_ne h
    simp only [h, ↓reduceIte, hb, Bool.false_eq_true]
    exact ⟨StateTransitionSpec.clientState_pure _ _, StateTransitionSpec.clientResult_pure _ _⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `routeKeyToCoordOneGenProg`. -/
theorem realizes_routeKeyToCoordOneGen :
    Realizes .exact routeKeyToCoordOneGenProg
      (WordEncoding.encode (α := RouteZeroEnv × (ℕ × ℕ)))
      (WordEncoding.encode (α := LevelCoordWord))
      RouteKeyToCoordOnePre (fun _ _ => 0) := by
  realize
    [realizes_paddedSplitZeroGen, realizes_buildPrimZeroOneGen, realizes_primZeroToCoordOneGen]
  all_goals (
    rcases d with ⟨rz, ⟨tag, idx⟩⟩
    obtain ⟨hps_p, hbp_p, hpz_p⟩ := h
    have hps := paddedSplitZero_state_res rz.univ rz.branchBits0 tag idx s
    rw [hps.1] at *
    rw [hps.2] at *
    try rw [(clientState_width w (buildPrimZeroOneGenProg rz.de) s).symm.trans
      (buildPrimZeroOne_framedTriple hbp_p).post.2] at *
    first
    | exact hps_p
    | exact hbp_p
    | exact hpz_p)

/-- Definitional unfolding of `routeKeyToCoordOneGenProg`. -/
theorem routeKeyToCoordOneGenProg_eq (rz : RouteZeroEnv) (tag idx : ℕ) :
    routeKeyToCoordOneGenProg (rz, (tag, idx)) = (do
      let (xL, xR) ← paddedSplitZeroGenProg ((rz.univ, rz.branchBits0), (tag, idx))
      let p0 ← buildPrimZeroOneGenProg rz.de
      primZeroToCoordOneGenProg (p0, (xL, xR))) := by
  rfl

attribute [irreducible] paddedSplitZeroGenProg buildPrimZeroOneGenProg
  routeKeyToCoordOneGenProg

/-! ## Section 4: Unconditional Non-Vacuity Witness -/

private example :
    let s₀ : Memory.State := ⟨fun _ => 0, 100⟩
    let de : DescLookupEnv := ⟨⟨16, 0, 0, 50, 2, 0, 0⟩, 0, 4⟩
    PaddedSplitZeroPre 16 ((10, 2), (1, 7)) s₀ ∧
    BuildZeroOneStepPre 16 de s₀ ∧
    Memory.FramedTriple 16 s₀ (paddedSplitZeroGenProg ((10, 2), (1, 7))) 0 ∅
      (fun r t => r = (1, 4) ∧ t = s₀) ∧
    Memory.FramedTriple 16 s₀ (buildPrimZeroOneGenProg de) 96 ∅
      (fun _ t => t = s₀) := by
  dsimp only
  have hs_real := paddedSplitZero_sentinel_eq 10 2 7
  have hft_ps : Memory.FramedTriple 16 ⟨fun _ => 0, 100⟩
      (paddedSplitZeroGenProg ((10, 2), (1, 7))) 0 ∅
      (fun r t => r = (1, 4) ∧ t = ⟨fun _ => 0, 100⟩) :=
    (paddedSplitZero_framedTriple 16 10 2 1 7 ⟨fun _ => 0, 100⟩).mono le_rfl fun r t hr =>
      ⟨hr.1.trans (hs_real.trans (by decide)), hr.2⟩
  have hloc : ∀ ℓ ≤ 1, LevelDescAccessPre 16 ⟨0, 0, 4, 16, ℓ⟩ ⟨fun _ => 0, 100⟩ := by
    intro ℓ hℓ
    refine ⟨200, rfl, Nat.zero_lt_succ _, ?_, ?_, ?_, ?_⟩
    · dsimp only
      decide
    · dsimp only
      omega
    · dsimp only
      exact Nat.lt_of_le_of_lt (by omega) (by decide : 200 < 2 ^ 16)
    · dsimp only
      have hpw : packedWords 200 1 16 ≤ 100 := by decide
      exact hpw
  have hpre_bz : BuildZeroOneStepPre 16 ⟨⟨16, 0, 0, 50, 2, 0, 0⟩, 0, 4⟩ ⟨fun _ => 0, 100⟩ := by
    refine ⟨hloc 0 (by decide), hloc 1 (by decide), ⟨by decide, fun h1 => False.elim ?_⟩⟩
    have h0 : readBitsAt 0 (0 + 0 * (24 * 4) + 10 * 4) 4 16 (fun _ => 0) = 0 := by
      simp only [readBitsAt, readBitSlice, zero_add, Nat.zero_shiftRight,
        Nat.zero_and, Nat.zero_shiftLeft, Nat.xor_zero]
    change readBitsAt 0 (0 + 0 * (24 * 4) + 10 * 4) 4 16 (fun _ => 0) = 1 at h1
    omega
  refine ⟨⟨by decide, by decide, by decide, fun _ => by decide⟩, hpre_bz, hft_ps,
    (buildPrimZeroOne_framedTriple hpre_bz).mono le_rfl fun _ t ht => ht.2⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops

end
