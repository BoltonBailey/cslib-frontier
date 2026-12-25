/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Randomized.Law
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.Params
import CslibFrontier.Computability.WordRAM.Randomized.LoopSegmentLaw
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame
import CslibFrontier.Computability.WordRAM.Width
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.Ring

/-!
# Word-RAM Multi-Seed Bundle and Uniform Window Initialization for `k`-Kick Trees

This module defines the `BitPackedDoubleTabulation` multi-seed bundle types (`SingleKickSeed`,
`KickSeedPrefix`), the prefix memory representation invariant (`SeedPrefixRep`), the prefix
extraction map (`extractSeedPrefix`), and a single constant-size `Code.loop` Word-RAM uniform
seed-window initialization program (`resampleWindowCode`) for the large-capacity `k`-kick tree
toward Section 5.1 (printed pp. 27-30 / PDF pp. 28-31) of Bender, Farach-Colton, J. Kuszmaul,
W. Kuszmaul, and Liu ([BenderFarachColtonKuszmaulKuszmaulLiu2022], `arXiv:2111.00602v2`) and
[Thorup2013].

The contiguous multi-seed bundle layout and parametric `k`-seed prefix resampling in this file are
**original** formalization adaptations for seeded Word-RAM execution: instantiating
`resampleWindowCode` at `k = numHashSeeds c` initializes the full seed array in
`[base + headerWords, base + headerWords + hashTotalWords c w n_max)`, while instantiating it at
`k = 32` resamples only the active 32-seed window `Seeds 0..31` in place, leaving `Seeds 32..63`
(rehash backup window) and `Seeds 64..` untouched while inducing the exact uniform law
`PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)`.

### Relation to `SuccinctWhp` seed initialization

`CslibFrontier/DataStructure/Dictionary/WordRAM/SuccinctWhp.lean` (`initSetupCode`) resamples
exactly two fixed asymmetric `BitPackedDoubleTabulation` seeds (bucket and fingerprint) inline on
its `132 + scratchWhp`-register machine (`rWhp`) at offsets `offHashBkt` and `offHashFp`. Here we
reuse `SuccinctWhp.w0Whp` and `SuccinctWhp.bCharWhp` directly and resample an arbitrary `k`-seed
prefix using a constant-size `Code.loop` on a standalone 15-register machine (`Data 15`), packaged
with `ExecRandLaw` and `LoopSegmentLaw`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.seedBase`, `SingleKickSeed`, `KickSeedPrefix`:
  per-seed word offset and prefix seed-bundle types.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.SeedPrefixRep`, `extractSeedPrefix`:
  `k`-seed memory representation invariant and extraction map.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.resampleWindowCode`, `resampleWindowSteps`:
  constant-size `Code.loop` Word-RAM `k`-seed window-resampling program and worst-case instruction
  budget.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.resampleWindowCode_execRand`: `ExecRandLaw`
  certificate establishing exact `PMF.uniformOfFintype (KickSeedPrefix c U n_max k)` uniformity,
  `SeedPrefixRep`, `reg 0 = base`, and strict memory framing outside
  `[base + headerWords, base + headerWords + k * seedSpace c w n_max)`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.resampleWindow_cost_le`: worst-case
  `5 * (n_max / w) + 43 * k + 9` instruction bound for any `k ≤ numHashSeeds c` above
  `kickThreshold c` (paired with `mul_seedSpace_le` for the `rand`-query count).

## Interface lemmas

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.SeedPrefixRep.congr_mem`: memory-frame
  invariance of `SeedPrefixRep` on `[base + headerWords, base + headerWords + k * seedSpace)`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.not_readsWidth_resampleWindowCode`,
  `size_resampleWindowCode`: width independence (`¬ReadsWidth`) and constant structured size
  (`25` instructions, independent of `c`, `U`, `w`, `n_max`, and `k`).

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022],
  STOC 2022, pp. 1284–1297 (`arXiv:2111.00602v2`).
* [M. Thorup, *Simple Tabulation, Fast Expanders, Double Tabulation,
  and High Independence*][Thorup2013]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.WordRAM
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.Probability

/-- Base word address `base + headerWords + idx * seedSpace c w n_max` of seed `idx`. -/
@[expose] def seedBase (c w n_max base idx : ℕ) : ℕ :=
  base + headerWords + idx * seedSpace c w n_max

/-- Single `BitPackedDoubleTabulation` seed type for `k`-kick tree hashing. -/
abbrev SingleKickSeed (c U n_max : ℕ) : Type :=
  BitPackedDoubleTabulation.Seed (SuccinctWhp.w0Whp U) (cTabKick c) (dTabKick c)
    (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max)

/-- Prefix seed bundle covering `k` consecutive seeds. -/
abbrev KickSeedPrefix (c U n_max k : ℕ) : Type :=
  Fin k → SingleKickSeed c U n_max

/-- Memory representation invariant for the first `k` consecutive `BitPackedDoubleTabulation` seeds
starting at `base + headerWords`. -/
@[expose] def SeedPrefixRep (base c U w n_max k : ℕ) (θ : KickSeedPrefix c U n_max k)
    (mem : ℕ → ℕ) : Prop :=
  ∀ i : Fin k,
    BitPackedDoubleTabulation.SeedRep (seedBase c w n_max base i.val) w (SuccinctWhp.w0Whp U)
      (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max) (θ i) mem

attribute [local wram_arith] seedSpace BitPackedDoubleTabulation.space seedBase

/-- `SeedPrefixRep` depends only on memory addresses in
`[base + headerWords, base + headerWords + k * seedSpace c w n_max)` when `0 < w`. -/
theorem SeedPrefixRep.congr_mem {base c U w n_max k : ℕ} {θ : KickSeedPrefix c U n_max k}
    {mem₁ mem₂ : ℕ → ℕ} (hw : 0 < w) (hrep : SeedPrefixRep base c U w n_max k θ mem₁)
    (heq : ∀ a, base + headerWords ≤ a →
      a < base + headerWords + k * seedSpace c w n_max → mem₂ a = mem₁ a) :
    SeedPrefixRep base c U w n_max k θ mem₂ := by
  intro idx
  refine (hrep idx).congr_on hw fun a ha1 ha2 =>
    heq a (by stride_omega) (by stride_omega [idx.isLt])

/-- Extract the first `k` seeds starting at `base + headerWords` from Word-RAM memory `mem`. -/
@[expose] def extractSeedPrefix (base c U w n_max k : ℕ) (mem : ℕ → ℕ) :
    KickSeedPrefix c U n_max k :=
  fun i =>
    BitPackedDoubleTabulation.extractSeed (seedBase c w n_max base i.val) w (SuccinctWhp.w0Whp U)
      (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max) mem

private def core12 : Fin 12 → Fin 15 := Fin.castAdd 3

private theorem core12_injective : Function.Injective core12 :=
  Fin.castAdd_injective 12 3

private theorem reg_notMem_core12 {r : Fin 15} (hr : 12 ≤ r.val) : r ∉ Set.range core12 := by
  rintro ⟨i, hi⟩
  have hval := congrArg Fin.val hi
  have hi_lt := i.isLt
  simp only [core12, Fin.val_castAdd] at hval
  omega

private def resampleSetupCode (c w n_max k : ℕ) : Code .exact 15 :=
  .seq (.op (.copy 12 0))
    (.seq (.seq (.op (.const 13 headerWords)) (.op (.exactBin .add 0 12 13)))
      (.seq (.op (.const 14 (seedSpace c w n_max)))
        (.seq (.op (.const 13 (headerWords + k * seedSpace c w n_max)))
          (.op (.exactBin .add 13 12 13)))))

private def resampleLoopBody (c U w n_max : ℕ) : Code .exact 15 :=
  .seq
    ((BitPackedDoubleTabulation.resampleCode w (SuccinctWhp.w0Whp U)
      (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (SuccinctWhp.bCharWhp n_max)).rename core12)
    (.op (.exactBin .add 0 0 14))

/-- Constant-size `Code.loop` program on `Data 15` resampling the first `k` consecutive seeds in
`[base + headerWords, base + headerWords + k * seedSpace c w n_max)` starting from `reg 0 = base`
and restoring `reg 0 = base` on exit, leaving all surrounding memory untouched. -/
def resampleWindowCode (c U w n_max k : ℕ) : Code .exact 15 :=
  .seq (resampleSetupCode c w n_max k)
    (.seq (.loop (.lt 0 13) (resampleLoopBody c U w n_max))
      (.op (.copy 0 12)))

/-- `resampleWindowCode` does not inspect the ambient word width `w`. -/
theorem not_readsWidth_resampleWindowCode (c U w n_max k : ℕ) :
    ¬(resampleWindowCode c U w n_max k).ReadsWidth := by
  simp [resampleWindowCode, resampleSetupCode, resampleLoopBody,
    BitPackedDoubleTabulation.not_readsWidth_resampleCode,
    Code.readsWidth_rename, Code.ReadsWidth, Op.ReadsWidth, Op.exactBin]

/-- `resampleWindowCode` has constant structured size `25`, independent of `c`, `U`, `w`, `n_max`,
and `k`. -/
theorem size_resampleWindowCode (c U w n_max k : ℕ) :
    (resampleWindowCode c U w n_max k).size = 25 := by
  simp [resampleWindowCode, resampleSetupCode, resampleLoopBody,
    BitPackedDoubleTabulation.resampleCode, Tabulation.randFillLoop, Tabulation.randFillBody,
    Code.size, Code.size_rename]

private abbrev resampleLoopStepSteps (c w n_max : ℕ) : ℕ :=
  BitPackedDoubleTabulation.resampleSteps w (cTabKick c) (dTabKick c)
    (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max) + 3

/-- Worst-case executed instruction count of `resampleWindowCode c U w n_max k`. -/
@[expose] def resampleWindowSteps (c w n_max k : ℕ) : ℕ :=
  9 + k * (BitPackedDoubleTabulation.resampleSteps w (cTabKick c) (dTabKick c)
    (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max) + 3)

private theorem width_and_bChar_of_fit_seedSpace {c w n_max : ℕ}
    (hfit : Fits w (seedSpace c w n_max)) :
    0 < w ∧ SuccinctWhp.bCharWhp n_max ≤ w := by
  have hge5 : 5 ≤ seedSpace c w n_max := by
    unfold seedSpace BitPackedDoubleTabulation.space BitPackedDoubleTabulation.topWords
      BitPackedDoubleTabulation.botWords packedWords
    exact Nat.add_le_add (Nat.add_le_add le_rfl (Nat.le_add_left 2 _)) (Nat.le_add_left 2 _)
  have hw : 0 < w := by
    by_contra h0
    have hw0 : w = 0 := by omega
    subst hw0
    have hlt : 5 < 2 ^ 0 := lt_of_le_of_lt hge5 hfit
    omega
  refine ⟨hw, ?_⟩
  by_contra hlt_b
  have hwb : w < SuccinctWhp.bCharWhp n_max := by omega
  set b := SuccinctWhp.bCharWhp n_max
  have hd_pos : 1 ≤ (cTabKick c + 1) * dTabKick c := by
    refine Nat.mul_pos (Nat.succ_pos _) ?_
    unfold dTabKick qTabKick SuccinctWhp.qTabWhp
    exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (Nat.succ_pos _)
  have hte : 2 ^ b ≤ BitPackedDoubleTabulation.topEntries (cTabKick c) (dTabKick c) b := by
    unfold BitPackedDoubleTabulation.topEntries
    exact Nat.le_mul_of_pos_left _ hd_pos
  have hmul : 2 ^ w * w ≤
      BitPackedDoubleTabulation.topEntries (cTabKick c) (dTabKick c) b * b + w - 1 := by
    have h1 : 2 ^ w * w ≤ 2 ^ b * b :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hwb.le) hwb.le
    have h2 : 2 ^ b * b ≤
        BitPackedDoubleTabulation.topEntries (cTabKick c) (dTabKick c) b * b :=
      Nat.mul_le_mul_right b hte
    omega
  have hdiv : 2 ^ w ≤
      (BitPackedDoubleTabulation.topEntries (cTabKick c) (dTabKick c) b * b + w - 1) / w :=
    (Nat.le_div_iff_mul_le hw).mpr hmul
  have htop :
      (BitPackedDoubleTabulation.topEntries (cTabKick c) (dTabKick c) b * b + w - 1) / w + 3 ≤
        seedSpace c w n_max := by
    change (BitPackedDoubleTabulation.topEntries (cTabKick c) (dTabKick c) b * b + w - 1) / w + 3 ≤
      1 + ((BitPackedDoubleTabulation.topEntries (cTabKick c) (dTabKick c) b * b + w - 1) / w + 2) +
        BitPackedDoubleTabulation.botWords w (dTabKick c) b b
    exact le_trans (by omega) (Nat.le_add_right _ _)
  have hsp_lt : seedSpace c w n_max < 2 ^ w := hfit
  omega

private theorem exec_resampleSetupCode {c w n_max base k : ℕ} (hk : 1 ≤ k)
    (hfit : Fits w (base + headerWords + k * seedSpace c w n_max))
    {x : Data 15} (hx : x.Bounded w) (hbase : x.regs 0 = base) :
    ∃ x_init : Data 15,
      ExecWithin w (resampleSetupCode c w n_max k) x x_init 6 ∧
      x_init.Bounded w ∧
      x_init.mem = x.mem ∧
      x_init.regs 0 = seedBase c w n_max base 0 ∧
      x_init.regs 12 = base ∧
      x_init.regs 13 = seedBase c w n_max base k ∧
      x_init.regs 14 = seedSpace c w n_max := by
  have hsp_le : seedSpace c w n_max ≤ k * seedSpace c w n_max :=
    Nat.le_mul_of_pos_left _ hk
  refine WP.exists_execWithin (WP.bounded hx ?_)
  wram_exec * [resampleSetupCode]
  exact fun hbdd => ⟨le_rfl, hbdd, rfl, by simp [seedBase, Data.set_regs], by wram_simp,
    by simp [seedBase, Data.set_regs, Nat.add_assoc], by wram_simp⟩

private theorem singleSeed_execRandLaw {w w₀ c_tab d b_char sBase : ℕ}
    (hw : 0 < w) (hw₀ : w₀ ≤ w) (hb : b_char ≤ w)
    (hfit : Fits w (sBase + BitPackedDoubleTabulation.space w c_tab d b_char b_char))
    {x : Data 12} (hx : x.Bounded w) (h0 : x.regs 0 = sBase) :
    ExecRandLaw w (BitPackedDoubleTabulation.resampleCode w w₀ c_tab d b_char b_char) x
      (fun y => y.regs 0 = sBase ∧ y.Bounded w ∧
        BitPackedDoubleTabulation.SeedRep sBase w w₀ c_tab d b_char b_char
          (BitPackedDoubleTabulation.extractSeed sBase w w₀ c_tab d b_char b_char y.mem) y.mem ∧
        ∀ a, (a < sBase ∨ sBase + BitPackedDoubleTabulation.space w c_tab d b_char b_char ≤ a) →
          y.mem a = x.mem a)
      (BitPackedDoubleTabulation.resampleSteps w c_tab d b_char b_char)
      (BitPackedDoubleTabulation.space w c_tab d b_char b_char)
      (fun y => BitPackedDoubleTabulation.extractSeed sBase w w₀ c_tab d b_char b_char y.mem)
      (PMF.uniformOfFintype (BitPackedDoubleTabulation.Seed w₀ c_tab d b_char b_char)) :=
  ⟨_, BitPackedDoubleTabulation.resampleCode_execRand hw hw₀ h0 hfit,
    (BitPackedDoubleTabulation.isQueryBounded_resampleComp sBase w w₀ c_tab d b_char b_char x).mono
      (Nat.add_assoc 1 _ _).ge,
    fun _ hz =>
      let ⟨hr0, hrep, _, hframe, hbdd, hsteps⟩ :=
        BitPackedDoubleTabulation.mem_support_resampleComp hw hw₀ h0 hfit hx hz
      ⟨⟨hr0, hbdd, hrep, hframe⟩, hsteps.le⟩,
    (ProbComp.eval_map ..).trans
      (BitPackedDoubleTabulation.map_extractSeed_eval_resampleComp hw hb hb x)⟩

private theorem resampleLoopBody_law {c U w n_max base idx : ℕ}
    (hU : U ≤ 2 ^ w)
    (hfit_sEnd : Fits w (seedBase c w n_max base idx + seedSpace c w n_max))
    {x : Data 15} (hx : x.Bounded w)
    (h0 : x.regs 0 = seedBase c w n_max base idx)
    (h14 : x.regs 14 = seedSpace c w n_max) :
    ExecRandLaw w (resampleLoopBody c U w n_max) x
      (fun y =>
        y.regs 0 = seedBase c w n_max base (idx + 1) ∧
        y.regs 12 = x.regs 12 ∧
        y.regs 13 = x.regs 13 ∧
        y.regs 14 = seedSpace c w n_max ∧
        y.Bounded w ∧
        BitPackedDoubleTabulation.SeedRep (seedBase c w n_max base idx) w (SuccinctWhp.w0Whp U)
          (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max)
          (BitPackedDoubleTabulation.extractSeed (seedBase c w n_max base idx) w
            (SuccinctWhp.w0Whp U) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
            (SuccinctWhp.bCharWhp n_max) y.mem) y.mem ∧
        ∀ a, (a < seedBase c w n_max base idx ∨
            seedBase c w n_max base idx + seedSpace c w n_max ≤ a) → y.mem a = x.mem a)
      (BitPackedDoubleTabulation.resampleSteps w (cTabKick c) (dTabKick c)
        (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max) + 1)
      (seedSpace c w n_max)
      (fun y => BitPackedDoubleTabulation.extractSeed (seedBase c w n_max base idx) w
        (SuccinctWhp.w0Whp U) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
        (SuccinctWhp.bCharWhp n_max) y.mem)
      (PMF.uniformOfFintype (SingleKickSeed c U n_max)) := by
  obtain ⟨hw, hb⟩ := width_and_bChar_of_fit_seedSpace (c := c) (w := w) (n_max := n_max) (by fits)
  have hx_0 : (x.comap core12).regs 0 = seedBase c w n_max base idx := h0
  have hren := (singleSeed_execRandLaw hw (SuccinctWhp.w0Whp_le_w hw hU) hb hfit_sEnd
    (hx.comap core12) hx_0).rename core12_injective (x' := x)
  refine ExecRandLaw.seq_det_right hren (T₂ := 1) ?_
  rintro y' ⟨y, ⟨hy0, hy_bdd, hy_rep, hy_frame⟩, hy'⟩
  subst hy'
  have hy'0 : (y.extend core12 x).regs 0 = seedBase c w n_max base idx := by
    change ((y.extend core12 x).comap core12).regs 0 = _
    rw [Data.comap_extend core12_injective]
    exact hy0
  have hy'12 : (y.extend core12 x).regs 12 = x.regs 12 :=
    Data.extend_regs_of_notMem _ _ (reg_notMem_core12 (by decide))
  have hy'13 : (y.extend core12 x).regs 13 = x.regs 13 :=
    Data.extend_regs_of_notMem _ _ (reg_notMem_core12 (by decide))
  have hy'14 : (y.extend core12 x).regs 14 = seedSpace c w n_max := by
    rw [Data.extend_regs_of_notMem _ _ (reg_notMem_core12 (by decide)), h14]
  have hsucc : seedBase c w n_max base idx + seedSpace c w n_max =
      seedBase c w n_max base (idx + 1) := by
    unfold seedBase
    rw [Nat.succ_mul]
    omega
  refine WP.exists_execWithin (WP.bounded (hy_bdd.extend core12_injective hx) ?_)
  wram_exec * [hy'0, hy'14]
  exact fun hbdd => ⟨le_rfl, ⟨by wram_simp [hsucc], by wram_simp [hy'12], by wram_simp [hy'13],
    by wram_simp [hy'14], hbdd, hy_rep, hy_frame⟩, rfl⟩

private theorem seedPrefix_step_post {c U w n_max base j : ℕ}
    {x y z : Data 15} (hw : 0 < w)
    (hrep₁ : SeedPrefixRep base c U w n_max j (extractSeedPrefix base c U w n_max j y.mem) y.mem)
    (hframe₁ : ∀ a, (a < base + headerWords ∨
        base + headerWords + j * seedSpace c w n_max ≤ a) → y.mem a = x.mem a)
    (hrep_j : BitPackedDoubleTabulation.SeedRep (seedBase c w n_max base j) w (SuccinctWhp.w0Whp U)
      (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max)
      (BitPackedDoubleTabulation.extractSeed (seedBase c w n_max base j) w (SuccinctWhp.w0Whp U)
        (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max)
        z.mem) z.mem)
    (hframe₂ : ∀ a, (a < seedBase c w n_max base j ∨
        seedBase c w n_max base j + seedSpace c w n_max ≤ a) → z.mem a = y.mem a) :
    SeedPrefixRep base c U w n_max (j + 1)
      (extractSeedPrefix base c U w n_max (j + 1) z.mem) z.mem ∧
    (∀ a, (a < base + headerWords ∨
        base + headerWords + (j + 1) * seedSpace c w n_max ≤ a) → z.mem a = x.mem a) ∧
    extractSeedPrefix base c U w n_max (j + 1) z.mem =
      Fin.snoc (extractSeedPrefix base c U w n_max j y.mem)
        (BitPackedDoubleTabulation.extractSeed (seedBase c w n_max base j) w (SuccinctWhp.w0Whp U)
          (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max)
          z.mem) := by
  have hprev : SeedPrefixRep base c U w n_max j
      (extractSeedPrefix base c U w n_max j y.mem) z.mem :=
    hrep₁.congr_mem hw fun a _ ha2 => hframe₂ a (Or.inl ha2)
  have hex_eq : extractSeedPrefix base c U w n_max (j + 1) z.mem =
      Fin.snoc (extractSeedPrefix base c U w n_max j y.mem)
        (BitPackedDoubleTabulation.extractSeed (seedBase c w n_max base j) w (SuccinctWhp.w0Whp U)
          (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max)
          z.mem) := by
    funext i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp only [Fin.snoc_last, extractSeedPrefix, Fin.val_last]
    · simp only [Fin.snoc_castSucc]
      exact BitPackedDoubleTabulation.extractSeed_eq_of_seedRep (hprev i')
  refine ⟨fun i => ?_, fun a ha => ?_, hex_eq⟩
  · refine Fin.lastCases ?_ (fun i' => ?_) i
    · exact hrep_j
    · rw [hex_eq]
      simp only [Fin.snoc_castSucc]
      exact hprev i'
  · have hsp_succ : (j + 1) * seedSpace c w n_max =
        j * seedSpace c w n_max + seedSpace c w n_max := Nat.succ_mul j _
    have ha₂ : a < seedBase c w n_max base j ∨
        seedBase c w n_max base j + seedSpace c w n_max ≤ a := by
      unfold seedBase
      rcases ha with hlo | hhi
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have ha₁ : a < base + headerWords ∨ base + headerWords + j * seedSpace c w n_max ≤ a := by
      rcases ha with hlo | hhi
      · exact Or.inl hlo
      · exact Or.inr (by omega)
    exact (hframe₂ a ha₂).trans (hframe₁ a ha₁)

private def LoopInv (base c U w n_max k j : ℕ) (x y : Data 15) : Prop :=
  y.regs 0 = seedBase c w n_max base j ∧
  y.regs 12 = base ∧
  y.regs 13 = seedBase c w n_max base k ∧
  y.regs 14 = seedSpace c w n_max ∧
  y.Bounded w ∧
  SeedPrefixRep base c U w n_max j (extractSeedPrefix base c U w n_max j y.mem) y.mem ∧
  ∀ a, (a < base + headerWords ∨
      base + headerWords + j * seedSpace c w n_max ≤ a) → y.mem a = x.mem a

private theorem resampleLoopSegment_law {c U w n_max base k : ℕ}
    (hw : 0 < w) (hU : U ≤ 2 ^ w)
    (hfit : Fits w (base + headerWords + k * seedSpace c w n_max))
    {x : Data 15} (hx : x.Bounded w)
    (h0 : x.regs 0 = seedBase c w n_max base 0)
    (h12 : x.regs 12 = base)
    (h13 : x.regs 13 = seedBase c w n_max base k)
    (h14 : x.regs 14 = seedSpace c w n_max) :
    ∀ (j : ℕ) (_hj : j ≤ k),
      LoopSegmentLaw w (.lt 0 13) (resampleLoopBody c U w n_max) x
        (LoopInv base c U w n_max k j x)
        (j * resampleLoopStepSteps c w n_max)
        (j * seedSpace c w n_max)
        (fun y => extractSeedPrefix base c U w n_max j y.mem)
        (PMF.uniformOfFintype (KickSeedPrefix c U n_max j))
  | 0, _ => by
    simp only [Nat.zero_mul]
    refine (LoopSegmentLaw.nil (P := LoopInv base c U w n_max k 0 x)
      (f := fun y => extractSeedPrefix base c U w n_max 0 y.mem)
      ⟨h0, h12, h13, h14, hx, fun i => Fin.elim0 i, fun _ _ => rfl⟩).congr_law ?_
    ext f
    have hsub : Subsingleton (KickSeedPrefix c U n_max 0) :=
      ⟨fun _ _ => funext fun i => Fin.elim0 i⟩
    rw [Subsingleton.elim f (extractSeedPrefix base c U w n_max 0 x.mem)]
    simp [PMF.uniformOfFintype_apply]
  | j + 1, hj => by
    have h1 := resampleLoopSegment_law hw hU hfit hx h0 h12 h13 h14 j (Nat.le_of_succ_le hj)
    have hfit_idx : Fits w (seedBase c w n_max base j + seedSpace c w n_max) := by stride_omega
    have hsp_pos : 0 < seedSpace c w n_max := BitPackedDoubleTabulation.space_pos _ _ _ _ _
    have hseq := LoopSegmentLaw.trans h1 (Q := LoopInv base c U w n_max k (j + 1) x)
      (T₂ := resampleLoopStepSteps c w n_max) (R₂ := seedSpace c w n_max)
      (κ := fun pref =>
        (PMF.uniformOfFintype (SingleKickSeed c U n_max)).map (Fin.snoc pref))
      (f := fun y => extractSeedPrefix base c U w n_max (j + 1) y.mem)
      (fun y ⟨hy0, hy12, hy13, hy14, hy_bdd, hrep_y, hframe_y⟩ => by
        have hcond : Cond.Holds (.lt 0 13) y := by
          change y.regs 0 < y.regs 13
          rw [hy0, hy13]
          stride_omega
        have hstep := (resampleLoopBody_law hU hfit_idx hy_bdd hy0 hy14).map
          (Fin.snoc (α := fun _ => SingleKickSeed c U n_max)
            (extractSeedPrefix base c U w n_max j y.mem))
        have hstep' := hstep.congr_obs fun z ⟨_, _, _, _, _, hrep_j, hframe₂⟩ =>
          (seedPrefix_step_post hw hrep_y hframe_y hrep_j hframe₂).2.2.symm
        have hstep'' := hstep'.mono (Q := LoopInv base c U w n_max k (j + 1) x)
          (fun z ⟨hz0, hz12, hz13, hz14, hz_bdd, hrep_j, hframe₂⟩ =>
            let ⟨hrep_all, hframe_all, _⟩ := seedPrefix_step_post hw hrep_y hframe_y hrep_j hframe₂
            ⟨hz0, hz12.trans hy12, hz13.trans hy13, hz14, hz_bdd, hrep_all, hframe_all⟩)
          le_rfl le_rfl
        refine (LoopSegmentLaw.single hcond hstep'').mono (fun _ h => h) ?_ le_rfl
        unfold resampleLoopStepSteps
        omega)
    refine (hseq.mono (fun _ h => h) ?_ ?_).congr_law ?_
    · rw [Nat.succ_mul]
    · rw [Nat.succ_mul]
    · relabel_uniform ((Equiv.prodComm (Fin j → SingleKickSeed c U n_max)
        (SingleKickSeed c U n_max)).trans (Fin.snocEquiv fun _ => SingleKickSeed c U n_max))

/-- Exact randomized Word-RAM specification for `resampleWindowCode c U w n_max k`: for any `k ≥ 1`
with `U ≤ 2 ^ w`, `Fits w (base + headerWords + k * seedSpace c w n_max)`, `x.Bounded w`, and
`x.regs 0 = base`, execution halts within `resampleWindowSteps c w n_max k` instructions and
`k * seedSpace c w n_max` `rand` queries, restores `reg 0 = base`, establishes `SeedPrefixRep`,
preserves all memory outside `[base + headerWords, base + headerWords + k * seedSpace c w n_max)`,
and induces `PMF.uniformOfFintype (KickSeedPrefix c U n_max k)`. -/
theorem resampleWindowCode_execRand {c U w n_max base k : ℕ}
    (hU : U ≤ 2 ^ w) (hk : 1 ≤ k)
    (hfit : Fits w (base + headerWords + k * seedSpace c w n_max))
    {x : Data 15} (hx_bdd : x.Bounded w) (hbase : x.regs 0 = base) :
    ExecRandLaw w (resampleWindowCode c U w n_max k) x
      (fun y =>
        y.regs 0 = base ∧
        y.Bounded w ∧
        SeedPrefixRep base c U w n_max k (extractSeedPrefix base c U w n_max k y.mem) y.mem ∧
        ∀ a, (a < base + headerWords ∨
            base + headerWords + k * seedSpace c w n_max ≤ a) → y.mem a = x.mem a)
      (resampleWindowSteps c w n_max k)
      (k * seedSpace c w n_max)
      (fun y => extractSeedPrefix base c U w n_max k y.mem)
      (PMF.uniformOfFintype (KickSeedPrefix c U n_max k)) := by
  have hsp_le : seedSpace c w n_max ≤ k * seedSpace c w n_max := Nat.le_mul_of_pos_left _ hk
  obtain ⟨hw, _⟩ := width_and_bChar_of_fit_seedSpace (c := c) (w := w) (n_max := n_max) (by fits)
  obtain ⟨x_init, he_setup, hx_bdd', hx_mem, h0, h12, h13, h14⟩ :=
    exec_resampleSetupCode hk hfit hx_bdd hbase
  have hseg := resampleLoopSegment_law hw hU hfit hx_bdd' h0 h12 h13 h14 k le_rfl
  have hloop := hseg.finish fun y ⟨hy0, _, hy13, _, _, _, _⟩ => by
    change ¬(y.regs 0 < y.regs 13)
    rw [hy0, hy13]
    exact lt_irrefl _
  refine (ExecRandLaw.seq_det he_setup
    (ExecRandLaw.seq_det_right hloop (T₂ := 1) ?_)).mono (fun _ => id)
    (by
      unfold resampleWindowSteps resampleLoopStepSteps
      omega) le_rfl
  rintro y ⟨_, hy12, _, _, hy_bdd, hrep_y, hframe_y⟩
  refine WP.exists_execWithin (WP.bounded hy_bdd ?_)
  wram_exec *
  exact fun hbdd => ⟨le_rfl, ⟨by wram_simp [hy12], hbdd, hrep_y,
    fun a ha => (hframe_y a ha).trans (congrFun hx_mem a)⟩, rfl⟩

/-- Above `kickThreshold c` and for `0 < w`, resampling any prefix of `k ≤ numHashSeeds c` seeds
executes at most `5 * (n_max / w) + 43 * k + 9` instructions (the corresponding
`k * seedSpace c w n_max` `rand` query bound is given directly by `mul_seedSpace_le`). -/
theorem resampleWindow_cost_le {c w n_max k : ℕ} (hw : 0 < w) (hth : kickThreshold c ≤ n_max)
    (hk : k ≤ numHashSeeds c) :
    resampleWindowSteps c w n_max k ≤ 5 * (n_max / w) + 43 * k + 9 := by
  have hk_sp : k * seedSpace c w n_max ≤ n_max / w + 7 * k := mul_seedSpace_le hw hth hk
  have hstep_eq : resampleLoopStepSteps c w n_max = 5 * seedSpace c w n_max + 8 := by
    unfold resampleLoopStepSteps seedSpace BitPackedDoubleTabulation.resampleSteps
      BitPackedDoubleTabulation.space
    omega
  unfold resampleWindowSteps
  change 9 + k * resampleLoopStepSteps c w n_max ≤ _
  rw [hstep_eq]
  have hmul : k * (5 * seedSpace c w n_max + 8) = 5 * (k * seedSpace c w n_max) + 8 * k := by
    ring
  omega

end Cslib.DataStructure.Dictionary.WordRAM.KickTree
