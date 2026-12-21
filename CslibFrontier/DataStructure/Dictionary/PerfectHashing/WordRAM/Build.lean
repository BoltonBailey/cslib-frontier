/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Randomized.Expected
public import CslibFrontier.DataStructure.Dictionary.PerfectHashing.WordRAM.BuildHelpers
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.MemFrame
import CslibFrontier.DataStructure.Dictionary.PerfectHashing.WordRAM.Existence
import CslibFrontier.Foundations.Data.List.Perm
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UpdateSimp

/-!
# Charged Randomized Word-RAM Las Vegas Builder for FKS Perfect Hashing

This file implements a **single fixed** randomized structured Word-RAM program
`buildCode : Code .exact 26` (lifted to `Basis.standard` via `.mapSimulates .exactStandard`) that
constructs a Fredman–Komlós–Szemerédi (FKS) two-level static perfect hash table
([FredmanKomlosSzemeredi1984], [CLRS2009] Section 11.5) using Dietzfelbinger's 1-word
multiply-shift hash family [DietzfelbingerHagerupKatajainenPenttonen1997] in **expected `O(n)`
Word-RAM instructions** and **`O(n)` words of total memory** (`buildSpace n = 41 * n + 9`).

No code is specialized on the key count `n`, universe bit-width `w₀`, base addresses `inBase` or
`outBase`, or machine word width `w`:

1. **Setup (`buildInitCode`):** initializes constants, `workBase = outBase + 28 * n + 6`, masks,
   and canonical `M₀ = topBits w₀ n`, `m₀ = 2 ^ M₀` via `clog2CapCode` in `≤ 32 * n + 46`
   deterministic instructions (avoiding any constant `> 6` so even `w = 4` when `n = 0` never
   overflows).
2. **Phase 1 — Top-level Las Vegas seed search & scattering (`topLevelPhaseCode`):** repeatedly
   samples `topSeed ∈ Fin (2 ^ (w₀ - 1))` (`1` `Code.rand` call) and runs `countAndCheckCode`
   until `∑ b_j² ≤ 4 * n`. By `toOuterMeasure_bad_topSeed_canonical_le` (exit probability `≥ 1/2`)
   and `ExecCodeDist.loop_geometric`, this completes almost surely in expected `O(n)` instructions,
   writes `[w₀, M₀, topSeed]` to `[outBase + 0..2]`, computes prefix sums, and scatters keys into
   contiguous bucket slices.
3. **Phase 2 — Per-bucket Las Vegas secondary construction (`buildBucketsCode`):** iterates
   `j = 0 .. m₀ - 1`, writing `[0, 0, 0]` for empty buckets and otherwise computing
   `M_j = secBits w₀ b_j`, repeatedly sampling `secSeed_j ∈ Fin (2 ^ (w₀ - 1))` via `secTrialCode`
   until `secTryInsertCode` reports zero collisions (exit probability `≥ 1/2` by
   `toOuterMeasure_bad_secSeed_le`), writing `[relOffset_j, M_j, secSeed_j]` to bucket header `j`,
   and advancing `relOff`. Composing inner `ExecCodeDist.loop_geometric` with outer
   `ExecCodeDist.loop_potential` sums expected times across buckets to `O(m₀ + ∑ 2 ^ M_j) = O(n)`.
4. **End-to-end compilation & lookup (`buildCode_execCodeDist`, `buildCode_program_halts`,
   `build_then_lookup`):** `buildCode` halts almost surely without faulting in expected
   `≤ buildExpectedTime n + 1 = 1328 * n + 215` flat Word-RAM instructions (in both `Basis.exact`
   and `Basis.standard`), preserves all memory outside `[outBase, outBase + buildSpace n)`, and on
   every supported output produces a `Table.Valid` FKS table at `[outBase, outBase + wordSize)`
   with `wordSize ≤ 28 * n + 6` on which `lookupCode` answers every `w`-bit membership query in
   `≤ 41` deterministic instructions.

## Main definitions

* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.buildExpectedTime`: explicit linear
  expected instruction bound `1328 * n + 214` for `buildCode`.
* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.buildCode`: single fixed exact-basis
  randomized Word-RAM FKS table builder.

## Main results

* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.buildCode_execCodeDist`: compositional
  `ExecCodeDist` certificate for `buildCode` (`expectedTime ≤ 1328 * n + 214`) producing a valid
  `Table w₀` with `T.StoredAt keys outBase y.mem` and frame preservation on every supported output.
* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.buildCode_program_halts`,
  `buildCode_toStandard_program_halts`: compiled flat randomized Word-RAM expected time
  (`≤ 1328 * n + 215`), fault-freedom, and almost-sure halting over `Basis.exact` and
  `Basis.standard`.
* `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.build_then_lookup`: every supported
  output of `buildCode` satisfies `Rep` and supports `≤ 41`-instruction deterministic membership
  queries via `lookupCode` (both `Basis.exact` and `Basis.standard`).

## References

* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*, 3rd ed.,
  Section 11.5][CLRS2009]
* [M. Dietzfelbinger, T. Hagerup, J. Katajainen and M. Penttonen, *A Reliable Randomized Algorithm
  for the Closest-Pair Problem*, Lemma 2.4][DietzfelbingerHagerupKatajainenPenttonen1997]
* [M. L. Fredman, J. Komlós and E. Szemerédi, *Storing a Sparse Table with O(1) Worst Case Access
  Time*][FredmanKomlosSzemeredi1984]
-/

public section

namespace Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM

open Finset Cslib.WordRAM Cslib.Probability
open Reg BuildReg
open scoped Cslib.WordRAM ENNReal

/-- Explicit linear expected instruction bound `1328 * n + 214` for `buildCode`. -/
@[expose, wram_arith] def buildExpectedTime (n : ℕ) : ℕ :=
  1328 * n + 214

/-! ### Shared bucket, register-frame, probability, and table-assembly helpers -/

/-- Keys of `keys` routed to top-level bucket `j` under canonical `topBits w₀ keys.length`. -/
private abbrev topBucketList {w₀ : ℕ} (keys : List (Fin (2 ^ w₀)))
    (topSeed : Fin (2 ^ (w₀ - 1))) (j : ℕ) : List (Fin (2 ^ w₀)) :=
  keys.filter fun x => decide (multiplyShift w₀ (topBits w₀ keys.length) topSeed x = j)

/-- Starting offset of bucket `j`'s slice in the scattered key array. -/
private abbrev topBucketStart {w₀ : ℕ} (keys : List (Fin (2 ^ w₀)))
    (topSeed : Fin (2 ^ (w₀ - 1))) (j : ℕ) : ℕ :=
  ∑ t ∈ Finset.range j, (topBucketList keys topSeed t).length

/-- Top-level FKS sum-of-squares condition `∑ b_j² ≤ 4 n` for canonical `topBits`. -/
private abbrev GoodTopSeed {w₀ : ℕ} (keys : List (Fin (2 ^ w₀)))
    (topSeed : Fin (2 ^ (w₀ - 1))) : Prop :=
  ∑ j : Fin (2 ^ topBits w₀ keys.length),
    (keys.toFinset.filter fun x =>
      multiplyShift w₀ (topBits w₀ keys.length) topSeed x = j.val).card ^ 2 ≤ 4 * keys.length

/-- Secondary table width for bucket `k` under canonical `topBits` and `secBits`. -/
private abbrev bucketWidth {w₀ : ℕ} (keys : List (Fin (2 ^ w₀)))
    (topSeed : Fin (2 ^ (w₀ - 1))) (k : ℕ) : ℕ :=
  if (topBucketList keys topSeed k).length = 0 then 0
  else 2 ^ secBits w₀ (topBucketList keys topSeed k).length

/-- Relative offset of bucket `j`'s secondary slot block in the output FKS table. -/
private abbrev bucketRelOff {w₀ : ℕ} (keys : List (Fin (2 ^ w₀)))
    (topSeed : Fin (2 ^ (w₀ - 1))) (j : ℕ) : ℕ :=
  headerSize (topBits w₀ keys.length) + ∑ k ∈ Finset.range j, bucketWidth keys topSeed k

/-- Secondary-table slot invariant for bucket `L` inserted at `[outBase + relOff, +2 ^ M)`. -/
private abbrev SecSlotsAt {w₀ : ℕ} (M : ℕ) (seed : Fin (2 ^ (w₀ - 1)))
    (L : List (Fin (2 ^ w₀))) (outBase relOff : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ s < 2 ^ M,
    (mem (outBase + relOff + s) = 0 ↔ ∀ x ∈ L, multiplyShift w₀ M seed x ≠ s) ∧
    (∀ x ∈ L, multiplyShift w₀ M seed x = s → mem (outBase + relOff + s) = x.val + 1)

/-- Phase-1 workspace contents (`counts`, `starts`, `scattered`) at `outBase + spaceBound n`. -/
private structure Phase1Mem {w₀ : ℕ} (keys : List (Fin (2 ^ w₀)))
    (topSeed : Fin (2 ^ (w₀ - 1))) (outBase : ℕ) (mem : ℕ → ℕ) : Prop where
  hcnt : ∀ j < 2 ^ topBits w₀ keys.length,
    mem (outBase + spaceBound keys.length + j) = (topBucketList keys topSeed j).length
  hst : ∀ j < 2 ^ topBits w₀ keys.length,
    mem (outBase + spaceBound keys.length + 2 ^ topBits w₀ keys.length + j) =
      topBucketStart keys topSeed j
  hscat : ∀ j < 2 ^ topBits w₀ keys.length,
    ∀ k (hk : k < (topBucketList keys topSeed j).length),
      mem (outBase + spaceBound keys.length + 3 * 2 ^ topBits w₀ keys.length +
        topBucketStart keys topSeed j + k) = ((topBucketList keys topSeed j)[k]'hk).val

/-- Fixed base registers initialized by `buildInitCode` and preserved throughout Phases 1 and 2. -/
private structure BaseRegs (w₀ n inBase outBase : ℕ) (u : Data rBuild) : Prop where
  hin : u.regs bIn = inBase
  hn : u.regs bN = n
  hw0 : u.regs bW0 = w₀
  hbase : u.regs bBase = outBase
  h0 : u.regs bZero = 0
  h1 : u.regs bOne = 1
  h2 : u.regs bTwo = 2
  h3 : u.regs bThree = 3
  hwork : u.regs bWork = outBase + spaceBound n
  hmask : u.regs bMask = 2 ^ w₀ - 1
  hseedMax : u.regs bSeedMax = 2 ^ (w₀ - 1) - 1
  htopBits : u.regs bTopBits = topBits w₀ n
  hm0 : u.regs bM0 = 2 ^ topBits w₀ n

/-- Registers preserved across every secondary Las Vegas trial (`secTrialCode`). -/
private structure SecRegs (w₀ outBase relOff sliceBase len : ℕ) (u : Data rBuild) : Prop where
  hbase : u.regs bBase = outBase
  hrel : u.regs bRelOff = relOff
  hstart : u.regs bStart = sliceBase
  htarg : u.regs bTarget = len
  hwidth : u.regs bWidth = 2 ^ secBits w₀ len
  h0 : u.regs bZero = 0
  h1 : u.regs bOne = 1
  h2 : u.regs bTwo = 2
  hmask : u.regs bMask = 2 ^ w₀ - 1
  hshift : u.regs bShift = w₀ - secBits w₀ len
  hsm : u.regs bSeedMax = 2 ^ (w₀ - 1) - 1

private theorem sum_topBucketList_length {w₀ : ℕ} (keys : List (Fin (2 ^ w₀)))
    (seed : Fin (2 ^ (w₀ - 1))) :
    ∑ j ∈ Finset.range (2 ^ topBits w₀ keys.length), (topBucketList keys seed j).length =
      keys.length := by
  have hlen := (List.flatMap_filter_key_perm (keys := List.range (2 ^ topBits w₀ keys.length))
    (xs := keys) (multiplyShift w₀ (topBits w₀ keys.length) seed) List.nodup_range fun x _ =>
      List.mem_range.mpr (multiplyShift_lt (topBits_le w₀ _) seed x)).length_eq
  rwa [List.length_flatMap, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range] at hlen

private theorem topBucketStart_add_length_le {w₀ : ℕ}
    (keys : List (Fin (2 ^ w₀))) (seed : Fin (2 ^ (w₀ - 1)))
    {j : ℕ} (hj : j < 2 ^ topBits w₀ keys.length) :
    topBucketStart keys seed j + (topBucketList keys seed j).length ≤ keys.length := by
  rw [← sum_topBucketList_length keys seed, ← Finset.sum_range_succ]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hj)

private theorem topBucketList_length_eq_card_filter {w₀ : ℕ} {keys : List (Fin (2 ^ w₀))}
    (hnd : keys.Nodup) (topSeed : Fin (2 ^ (w₀ - 1))) (j : ℕ) :
    (topBucketList keys topSeed j).length =
      (keys.toFinset.filter fun x =>
        multiplyShift w₀ (topBits w₀ keys.length) topSeed x = j).card := by
  rw [← List.toFinset_card_of_nodup (hnd.filter _)]
  exact congrArg Finset.card (by ext x; simp)

private theorem sum_bucketWidth_le {w₀ : ℕ} {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup)
    {topSeed : Fin (2 ^ (w₀ - 1))} (hsq : GoodTopSeed keys topSeed) :
    ∑ k ∈ Finset.range (2 ^ topBits w₀ keys.length), bucketWidth keys topSeed k ≤
      16 * keys.length := by
  rw [← Fin.sum_univ_eq_sum_range]
  have hle : ∑ k : Fin (2 ^ topBits w₀ keys.length), bucketWidth keys topSeed k.val ≤
      4 * ∑ k : Fin (2 ^ topBits w₀ keys.length),
        (keys.toFinset.filter fun x =>
          multiplyShift w₀ (topBits w₀ keys.length) topSeed x = k.val).card ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← topBucketList_length_eq_card_filter hnd topSeed k.val]
    by_cases h0 : (topBucketList keys topSeed k.val).length = 0
    · simp [bucketWidth, h0]
    · simpa [bucketWidth, h0] using two_pow_secBits_le h0
  omega

private theorem bucketRelOff_add_width_le {w₀ : ℕ} {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup)
    {topSeed : Fin (2 ^ (w₀ - 1))} (hsq : GoodTopSeed keys topSeed)
    {j : ℕ} (hj : j < 2 ^ topBits w₀ keys.length) :
    bucketRelOff keys topSeed j + bucketWidth keys topSeed j ≤ spaceBound keys.length := by
  rw [bucketRelOff, add_assoc, ← Finset.sum_range_succ]
  have h1 := Finset.sum_le_sum_of_subset (f := bucketWidth keys topSeed)
    (Finset.range_mono (show j + 1 ≤ 2 ^ topBits w₀ keys.length by omega))
  have h2 := sum_bucketWidth_le hnd hsq
  have h3 := two_pow_topBits_le w₀ keys.length
  wram_omega

/-- Generic FKS Las Vegas seed-sampling loop: repeatedly runs `bSeed ← rand bSeedMax; body` while
`bOk = bZero`, where each deterministic trial on `seed : Fin (2 ^ (w₀ - 1))` completes in `≤ T`
steps, preserves `I`, sets `bOk ∈ {0, 1}`, and reaches `bOk = 1` (yielding `Q`) whenever
`seed ∉ bad`, with `Pr[bad] ≤ 1/2`. Completes in expected `≤ 2 * T + 8` instructions. -/
private theorem execCodeDist_lasVegas_seed_loop {w w₀ T : ℕ} (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w)
    (body : Code .exact rBuild) (I Q : Data rBuild → Prop)
    (bad : Set (Fin (2 ^ (w₀ - 1))))
    (hbad : (PMF.uniformOfFintype (Fin (2 ^ (w₀ - 1)))).toOuterMeasure bad ≤ 2⁻¹)
    (hI_regs : ∀ z, I z → z.regs bSeedMax = 2 ^ (w₀ - 1) - 1 ∧ z.regs bZero = 0)
    (hdet : ∀ z, I z → ∀ seed : Fin (2 ^ (w₀ - 1)),
      ∃ y, ExecWithin w body (z.set bSeed seed.val) y T ∧
        I y ∧ (y.regs bOk = 0 ∨ y.regs bOk = 1) ∧
        (seed ∉ bad → y.regs bOk = 1) ∧ (y.regs bOk = 1 → Q y))
    {x : Data rBuild} (hxI : I x) (hxok : x.regs bOk = 0) :
    ∃ μ, ExecCodeDist w
        (ram_exact[while bOk = bZero do [ ⟪.seq (ram_exact[bSeed ← rand bSeedMax]) body⟫ ]])
        x μ (2 * T + 8 : ℕ) ∧
      ∀ y ∈ μ.support, Q y := by
  classical
  let e : Fin (2 ^ (w₀ - 1) - 1 + 1) ≃ Fin (2 ^ (w₀ - 1)) :=
    finCongr (Nat.sub_add_cancel Nat.one_le_two_pow)
  have hhalf_bad : (2⁻¹ : ℝ≥0∞) ≤ (PMF.uniformOfFintype (Fin (2 ^ (w₀ - 1)))).toOuterMeasure badᶜ :=
    (ENNReal.sub_eq_of_eq_add (by simp) ENNReal.inv_two_add_inv_two.symm) ▸
      Cslib.Probability.PMF.one_sub_le_toOuterMeasure_compl _ bad hbad
  have htrial : ∀ z, I z → ∃ μ,
      ExecCodeDist w (.seq (ram_exact[bSeed ← rand bSeedMax]) body) z μ (T + 1 : ℕ) ∧
      (∀ y ∈ μ.support, PMF.LoopStateInv (Cond.eq bOk bZero).Holds I Q y) ∧
      (2⁻¹ : ℝ≥0∞) ≤ μ.toOuterMeasure {y | ¬(Cond.eq bOk bZero).Holds y} := fun z hz => by
    choose f hf_exec hf_I hf_bit hf_good hf_Q using hdet z hz
    let step (u : Data rBuild) : Data rBuild :=
      if h : u.regs bSeed < 2 ^ (w₀ - 1) then f ⟨u.regs bSeed, h⟩ else u
    have hstep (k : Fin (2 ^ (w₀ - 1) - 1 + 1)) : step (z.set bSeed k.val) = f (e k) := by
      simp [step, show k.val < 2 ^ (w₀ - 1) from (e k).isLt, e, Fin.cast]
    have hrand : ∀ m, z.regs bSeedMax = m → Fits w m →
        ExecCodeDist w (ram_exact[bSeed ← rand bSeedMax] : Code .exact rBuild) z
          ((ProbComp.unifFin m).eval.map fun k => z.set bSeed k.val) 1 := by
      rintro _ rfl hfm
      exact ExecCodeDist.rand (B := .exact) (dst := bSeed) hfm
    refine ⟨(ProbComp.unifFin (2 ^ (w₀ - 1) - 1)).eval.map (f ∘ e),
      (ExecCodeDist.seq_const (hrand _ (hI_regs z hz).1 (by fits))
        (μ₂ := fun u => PMF.pure (step u))
        (T₂ := fun _ => (T : ℝ≥0∞)) (B₂ := (T : ℝ≥0∞))
        (fun u hu => by
          supp_cases hu with ⟨k, rfl⟩
          simpa only [hstep k, show (e k).val = k.val from rfl] using
            ExecCodeDist.of_execWithin (hf_exec (e k))) (fun _ _ => le_rfl)).congr_dist
        (by
          rw [PMF.bind_map, PMF.map]
          exact congrArg _ (funext fun k => by simp [hstep k]))
        (by rw [Nat.cast_add, Nat.cast_one, add_comm]),
      fun y hy => by
        supp_cases hy with ⟨k, rfl⟩
        exact (hf_bit (e k)).elim
          (fun h0 => Or.inl ⟨by simp [Cond.Holds, (hI_regs _ (hf_I (e k))).2, h0], hf_I (e k)⟩)
          (fun h1 => Or.inr ⟨by simp [Cond.Holds, (hI_regs _ (hf_I (e k))).2, h1], hf_Q (e k) h1⟩),
      hhalf_bad.trans <| by
        rw [ProbComp.eval_unifFin, (PMF.uniformOfFintype_map_equiv e).symm,
          PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
        exact MeasureTheory.OuterMeasure.mono _ fun k hk => by
          simp [Cond.Holds, (hI_regs _ (hf_I (e k))).2, hf_good (e k) hk]⟩
  choose! μ_body h_dist h_inv h_half using htrial
  have hstart : PMF.LoopStateInv (Cond.eq bOk bZero).Holds I Q x :=
    Or.inl ⟨by simp [Cond.Holds, (hI_regs x hxI).2, hxok], hxI⟩
  exact ⟨PMF.loopExit (Cond.eq bOk bZero).Holds μ_body x,
    (ExecCodeDist.loop_geometric I Q (p_exit := 2⁻¹) (by norm_num) (by norm_num)
      (μ_body := μ_body) (T_body := fun _ => ((T + 1 : ℕ) : ℝ≥0∞)) (B_body := ((T + 1 : ℕ) : ℝ≥0∞))
      (fun z hz _ => h_dist z hz) (fun _ _ _ => le_rfl) (fun z hz _ => h_inv z hz)
      (fun z hz _ => h_half z hz) hstart).mono (by
        rw [div_eq_mul_inv, inv_inv, mul_comm]
        exact_mod_cast (show 2 * (T + 1 + 2) + 2 ≤ 2 * T + 8 by omega)),
    fun y hy => (PMF.mem_support_loopExit (by norm_num) (fun z hz _ => h_inv z hz)
      (fun z hz _ => h_half z hz) hstart hy).1.2⟩

private theorem card_le_two_pow_secBits {w₀ : ℕ} {B : Finset (Fin (2 ^ w₀))} :
    B.card ≤ 2 ^ secBits w₀ B.card := by
  unfold secBits
  rcases le_total w₀ (Nat.clog 2 (2 * B.card * (B.card - 1))) with hle | hle
  · exact (min_eq_left hle).symm ▸ (Finset.card_le_univ B).trans_eq (by simp)
  · rw [min_eq_right hle]
    rcases le_or_gt B.card 1 with h1 | h2
    · exact h1.trans Nat.one_le_two_pow
    · exact (Nat.le_mul_of_pos_left _ (by omega : 0 < 2)).trans
        ((Nat.le_mul_of_pos_right _ (by omega : 0 < B.card - 1)).trans
          (Nat.le_pow_clog Nat.one_lt_two _))

/-! ### Stage 0: Deterministic setup (`buildInitCode`) -/

/-- Deterministic setup: initializes constants `0, 1, 2, 3`, `bWork = outBase + spaceBound n`
(computing `28 * n` by additions so no constant `> 6` is needed), `bMask = 2 ^ w₀ - 1`,
`bSeedMax = 2 ^ (w₀ - 1) - 1`, computes `M₀ = topBits w₀ n` and `m₀ = 2 ^ M₀` via `clog2CapCode`,
and writes `[w₀, M₀]` into `[outBase, outBase + 1]`. Runs in `≤ 32 * n + 46` instructions. -/
private def buildInitCode : Code .exact rBuild :=
  .seq (ram_exact[
    bZero ← #0; bOne ← #1; bTwo ← #2; bThree ← #3;
    bTmp ← bN + bN; bWork ← bTmp + bN; bWork ← bWork + bWork; bWork ← bWork + bN;
    bWork ← bWork + bWork; bWork ← bWork + bWork; bTmp ← #6; bWork ← bWork + bTmp;
    bWork ← bBase + bWork;
    bMask ← bOne <<< bW0; bMask ← bMask - bOne;
    bTmp ← bW0 - bOne; bSeedMax ← bOne <<< bTmp; bSeedMax ← bSeedMax - bOne;
    bTmp ← bN + bN])
    (.seq clog2CapCode
      (ram_exact[
        bTopBits ← bSecBits; bM0 ← bWidth; bShift ← bW0 - bTopBits;
        *bBase ← bW0; bAddr ← bBase + bOne; *bAddr ← bTopBits]))

private theorem buildInitCode_execWithin {w w₀ n inBase outBase : ℕ}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w) (hfit_out : Fits w (outBase + buildSpace n))
    {x : Data rBuild}
    (hin : x.regs bIn = inBase) (hn : x.regs bN = n)
    (hw0 : x.regs bW0 = w₀) (hbase : x.regs bBase = outBase) :
    ∃ y, ExecWithin w buildInitCode x y (32 * n + 46) ∧
      BaseRegs w₀ n inBase outBase y ∧
      y.regs bShift = w₀ - topBits w₀ n ∧
      y.mem outBase = w₀ ∧ y.mem (outBase + 1) = topBits w₀ n ∧
      (∀ a, a ≠ outBase → a ≠ outBase + 1 → y.mem a = x.mem a) := by
  have hfit_6 : Fits w 6 := by wram_omega
  have hM_le : min w₀ (Nat.clog 2 (2 * n)) ≤ 4 * n + 1 :=
    Nat.lt_two_pow_self.le.trans (two_pow_topBits_le w₀ n)
  have htop_le : topBits w₀ n ≤ w₀ := topBits_le w₀ n
  refine WP.exists_execWithin ?_
  wram_exec [buildInitCode, hin, hn, hw0, hbase, Nat.shiftLeft_eq, one_mul,
    show 2 * n + n + (2 * n + n) + n + (2 * n + n + (2 * n + n) + n) +
      (2 * n + n + (2 * n + n) + n + (2 * n + n + (2 * n + n) + n)) + 6 =
      spaceBound n by wram_omega,
    show n + n = 2 * n by omega]
  wram_call (clog2CapCode_execWithin (target := 2 * n))
    with u ⟨h2m, h2w, h2mem, h2reg⟩
  wram_exec * [h2m, h2w, show min w₀ (Nat.clog 2 (2 * n)) = topBits w₀ n from rfl]
  refine ⟨by omega, by regs_frame, by regs_frame,
    by wram_simp [show outBase ≠ outBase + 1 by omega], by wram_simp,
    fun a ha0 ha1 => by wram_simp [ha0, ha1, h2mem]⟩

/-! ### Stage 1: Top-level Las Vegas seed search & key scattering (`topLevelPhaseCode`) -/

/-- Single randomized Phase-1 trial: samples a uniform odd multiplier seed `b < 2 ^ (w₀ - 1)`
and runs `countAndCheckCode` to tally buckets and test `∑ b_j² ≤ 4 * n`. -/
private def topTrialCode : Code .exact rBuild :=
  .seq (ram_exact[bSeed ← rand bSeedMax]) countAndCheckCode

/-- Phase 1: repeatedly samples `topSeed` until `∑ b_j² ≤ 4 * n`, writes `topSeed` into
`outBase + 2`, computes bucket prefix sums, and scatters keys into contiguous bucket slices. -/
private def topLevelPhaseCode : Code .exact rBuild :=
  .seq (ram_exact[bOk ← #0])
    (.seq (ram_exact[while bOk = bZero do [ ⟪topTrialCode⟫ ]])
      (.seq (ram_exact[bAddr ← bBase + bTwo; *bAddr ← bSeed])
        (.seq prefixSumsCode scatterKeysCode)))

/-- Shared invariant for Phase-1 states (base registers + `bShift` fixed, memory outside `counts`
preserved). -/
private structure TopInv {w₀ : ℕ} (keys : List (Fin (2 ^ w₀))) (inBase outBase : ℕ)
    (mem₀ : ℕ → ℕ) (u : Data rBuild) : Prop where
  base : BaseRegs w₀ keys.length inBase outBase u
  hshift : u.regs bShift = w₀ - topBits w₀ keys.length
  hframe : ∀ a, a < outBase + spaceBound keys.length ∨
    outBase + spaceBound keys.length + 2 ^ topBits w₀ keys.length ≤ a → u.mem a = mem₀ a

/-- Deterministic post-loop stage of Phase 1: write `topSeed`, compute prefix sums, and scatter
`keys` into contiguous bucket slices (`≤ 60 * n + 23` instructions). -/
private theorem topLevelPhase_post {w w₀ inBase outBase : ℕ}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w) {keys : List (Fin (2 ^ w₀))}
    (hfit_in : Fits w (inBase + keys.length))
    (hfit_out : Fits w (outBase + buildSpace keys.length))
    (hdisj : inBase + keys.length ≤ outBase ∨ outBase + buildSpace keys.length ≤ inBase)
    {mem₀ : ℕ → ℕ} (hkeys : ∀ i (hi : i < keys.length), mem₀ (inBase + i) = keys[i].val)
    {u : Data rBuild} (huI : TopInv keys inBase outBase mem₀ u)
    {seed : Fin (2 ^ (w₀ - 1))} (hsd : u.regs bSeed = seed.val)
    (hcnt : ∀ j < 2 ^ topBits w₀ keys.length,
      u.mem (outBase + spaceBound keys.length + j) = (topBucketList keys seed j).length) :
    let m₀ := 2 ^ topBits w₀ keys.length
    let wb := outBase + spaceBound keys.length
    ∃ y, ExecWithin w
        (.seq (ram_exact[bAddr ← bBase + bTwo; *bAddr ← bSeed])
          (.seq prefixSumsCode scatterKeysCode)) u y (60 * keys.length + 23) ∧
      BaseRegs w₀ keys.length inBase outBase y ∧
      y.mem (outBase + 2) = seed.val ∧
      Phase1Mem keys seed outBase y.mem ∧
      (∀ a, a ≠ outBase + 2 → (a < wb ∨ wb + 3 * m₀ + keys.length ≤ a) → y.mem a = mem₀ a) := by
  intro m₀ wb
  have hm0_le := two_pow_topBits_le w₀ keys.length
  have hfit2 : Fits w (outBase + 2) := by wram_omega
  have hfit_wb3 : Fits w (wb + 3 * m₀) := by wram_omega
  have hfit_n : Fits w keys.length := by wram_omega
  have hfit_wb3n : Fits w (wb + 3 * m₀ + keys.length) := by wram_omega
  have hdisj_sc : inBase + keys.length ≤ wb + 2 * m₀ ∨ wb + 3 * m₀ + keys.length ≤ inBase := by
    wram_omega
  refine WP.exists_execWithin ?_
  wram_exec * [hsd]
  wram_call (prefixSumsCode_execWithin (m₀ := m₀) (workBase := wb) (n := keys.length)
    hfit_wb3 hfit_n (fun j => (topBucketList keys seed j).length)
    (sum_topBucketList_length keys seed).le) with u₂ ⟨hu2reg, hu2st, hu2cu, hu2fr⟩
  · wram_call (scatterKeysCode_execWithin (M₀ := topBits w₀ keys.length) (inBase := inBase)
      (workBase := wb) hw₀ (topBits_le w₀ _) hw seed keys hfit_in hfit_wb3n hdisj_sc)
      with y ⟨hyreg, hysc, hyfr⟩
    · refine ⟨by dsimp only [m₀]; omega, by regs_frame,
        by rw [hyfr _ (by wram_omega), hu2fr _ (by wram_omega)]; wram_simp,
        ⟨fun j hj => by
            rw [hyfr _ (by wram_omega), hu2fr _ (by wram_omega)]
            wram_simp [show outBase + spaceBound keys.length + j ≠ outBase + 2 by wram_omega,
              hcnt j hj],
          fun j hj => (hyfr _ (by wram_omega)).trans (hu2st j hj), hysc⟩,
        fun a ha2 ha => by
          rw [hyfr a (by wram_omega), hu2fr a (by wram_omega)]
          wram_simp [ha2, huI.hframe a (by wram_omega)]⟩
    · exact fun i hi => (hu2fr _ (by wram_omega)).trans <| by
        wram_simp [show inBase + i ≠ outBase + 2 by wram_omega,
          huI.hframe (inBase + i) (by wram_omega), hkeys i hi]
  · exact fun j hj => by wram_simp [wb, show wb + j ≠ outBase + 2 by wram_omega, hcnt j hj]

/-- Phase-1 `ExecCodeDist` certificate (`≤ 224 * n + 94` expected instructions). -/
private theorem topLevelPhaseCode_execCodeDist {w w₀ inBase outBase : ℕ}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w) {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup)
    (hfit_in : Fits w (inBase + keys.length))
    (hfit_out : Fits w (outBase + buildSpace keys.length))
    (hdisj : inBase + keys.length ≤ outBase ∨ outBase + buildSpace keys.length ≤ inBase)
    {mem₀ : ℕ → ℕ} (hkeys : ∀ i (hi : i < keys.length), mem₀ (inBase + i) = keys[i].val)
    {x : Data rBuild} (hx : TopInv keys inBase outBase mem₀ x) :
    let m₀ := 2 ^ topBits w₀ keys.length
    let wb := outBase + spaceBound keys.length
    ∃ μ, ExecCodeDist w topLevelPhaseCode x μ (224 * keys.length + 94 : ℕ) ∧
      ∀ y ∈ μ.support,
        BaseRegs w₀ keys.length inBase outBase y ∧
        ∃ seed : Fin (2 ^ (w₀ - 1)),
          y.mem (outBase + 2) = seed.val ∧
          GoodTopSeed keys seed ∧
          Phase1Mem keys seed outBase y.mem ∧
          (∀ a, a ≠ outBase + 2 → (a < wb ∨ wb + 3 * m₀ + keys.length ≤ a) → y.mem a = mem₀ a) := by
  classical
  intro m₀ wb
  have hm0_le := two_pow_topBits_le w₀ keys.length
  obtain ⟨μ_exit, hloop, hq⟩ := execCodeDist_lasVegas_seed_loop (T := 82 * keys.length + 31)
    hw₀ hw countAndCheckCode (TopInv keys inBase outBase mem₀)
    (fun y => TopInv keys inBase outBase mem₀ y ∧ ∃ seed : Fin (2 ^ (w₀ - 1)),
      y.regs bSeed = seed.val ∧ (∀ j < m₀, y.mem (wb + j) = (topBucketList keys seed j).length) ∧
      GoodTopSeed keys seed)
    _ (List.toFinset_card_of_nodup hnd ▸
        toOuterMeasure_bad_topSeed_canonical_le (S := keys.toFinset) hw₀
          (List.toFinset_card_le keys))
    (fun z hz => ⟨hz.base.hseedMax, hz.base.h0⟩)
    (fun z hz seed => by
      obtain ⟨y, hy, hreg, hcnt, hfr, hok, hbit⟩ := countAndCheckCode_execWithin
        (M₀ := topBits w₀ keys.length) (inBase := inBase) (workBase := wb)
        (d := z.set bSeed seed.val)
        hw₀ (topBits_le w₀ _) hw seed hnd hfit_in (by wram_omega) (by wram_omega) (by wram_omega)
        (fun i hi => (hz.hframe _ (by wram_omega)).trans (hkeys i hi))
        (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame)
        (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) (by wram_simp)
      rw [← Fin.sum_univ_eq_sum_range] at hok
      have hyI : TopInv keys inBase outBase mem₀ y :=
        ⟨by regs_frame, by regs_frame, fun a ha => (hfr a ha).trans (hz.hframe a ha)⟩
      exact ⟨y, hy.mono (by omega), hyI, hbit,
        fun hnb => hok.mpr (by simpa [Set.mem_ofPred_eq, not_lt] using hnb),
        fun h1 => ⟨hyI, seed, by regs_frame, hcnt, hok.mp h1⟩⟩)
    (x := x.set bOk 0) ⟨by regs_frame, by regs_frame, hx.hframe⟩ (by wram_simp)
  choose! seed hsd hcnt hsq using fun u (hu : u ∈ μ_exit.support) => (hq u hu).2
  choose! g hg_exec hg_base hg_2 hg_p1 hg_fr using fun u (hu : u ∈ μ_exit.support) =>
    topLevelPhase_post hw₀ hw hfit_in hfit_out hdisj hkeys (hq u hu).1 (hsd u hu) (hcnt u hu)
  exact ⟨μ_exit.bind (fun u => PMF.pure (g u)),
    ((ExecCodeDist.of_exec (w := w) (B := .exact) (x := x)
        (Exec.const (d := bOk) (fits_zero w))).seq_pure
      (ExecCodeDist.seq_const hloop (μ₂ := fun u => PMF.pure (g u))
        (T₂ := fun _ => ((60 * keys.length + 23 : ℕ) : ℝ≥0∞))
        (B₂ := ((60 * keys.length + 23 : ℕ) : ℝ≥0∞))
        (fun u hu => ExecCodeDist.of_execWithin (hg_exec u hu)) (fun _ _ => le_rfl))).mono
      (by exact_mod_cast (show 1 + (2 * (82 * keys.length + 31) + 8 + (60 * keys.length + 23)) ≤
        224 * keys.length + 94 by omega)),
    fun y hy => by
      supp_cases hy with ⟨u, hu, rfl⟩
      exact ⟨hg_base u hu, seed u, hg_2 u hu, hsq u hu, hg_p1 u hu, hg_fr u hu⟩⟩

/-! ### Stage 2: Per-bucket secondary Las Vegas construction (`buildBucketsCode`) -/

/-- Single randomized secondary trial for bucket `j`: samples `bSeed < 2 ^ (w₀ - 1)` and runs
`secTryInsertCode`. -/
private def secTrialCode : Code .exact rBuild :=
  .seq (ram_exact[bSeed ← rand bSeedMax]) secTryInsertCode

/-- Process one bucket `j`: writes `[0, 0, 0]` if empty, otherwise computes `M_j = secBits w₀ b_j`
and `w_j = 2 ^ M_j`, retries `secTrialCode` until collision-free, writes `[relOff, M_j, secSeed_j]`
to bucket header `j`, and advances `bRelOff += w_j`. -/
private def buildOneBucketCode : Code .exact rBuild :=
  .seq (ram_exact[bAddr ← bWork + bJ; bTarget ← *bAddr])
    (.branch (.eq bTarget bZero)
      (ram_exact[
        bTmp ← bJ + bJ; bTmp ← bTmp + bJ; bAddr ← bBase + bThree; bAddr ← bAddr + bTmp;
        *bAddr ← bZero; bAddr ← bAddr + bOne; *bAddr ← bZero;
        bAddr ← bAddr + bOne; *bAddr ← bZero])
      (.seq
        (.seq (ram_exact[
          bAddr ← bWork + bM0; bAddr ← bAddr + bJ; bStart ← *bAddr;
          bAddr ← bWork + bM0; bAddr ← bAddr + bM0; bAddr ← bAddr + bM0;
          bStart ← bAddr + bStart;
          bTmp ← bTarget - bOne; bTmp ← bTarget * bTmp; bTmp ← bTmp + bTmp])
          (.seq clog2CapCode (ram_exact[bShift ← bW0 - bSecBits; bOk ← #0])))
        (.seq (ram_exact[while bOk = bZero do [ ⟪secTrialCode⟫ ]])
          (ram_exact[
            bTmp ← bJ + bJ; bTmp ← bTmp + bJ; bAddr ← bBase + bThree;
            bAddr ← bAddr + bTmp;
            *bAddr ← bRelOff; bAddr ← bAddr + bOne; *bAddr ← bSecBits;
            bAddr ← bAddr + bOne; *bAddr ← bSeed; bRelOff ← bRelOff + bWidth]))))

/-- Phase 2: iterate `j = 0 .. m₀ - 1`, constructing every bucket header and secondary slot block.
-/
private def buildBucketsCode : Code .exact rBuild :=
  .seq (ram_exact[
    bRelOff ← bM0 + bM0; bRelOff ← bRelOff + bM0; bRelOff ← bRelOff + bThree; bJ ← #0])
    (.loop (.lt bJ bM0) (.seq buildOneBucketCode (ram_exact[bJ ← bJ + bOne])))

/-- Canonical table constructed from `topSeed` and a per-bucket seed assignment `secSeeds`. -/
private abbrev canonicalTable {w₀ : ℕ} (keys : List (Fin (2 ^ w₀)))
    (topSeed : Fin (2 ^ (w₀ - 1)))
    (secSeeds : Fin (2 ^ topBits w₀ keys.length) → Fin (2 ^ (w₀ - 1))) : Table w₀ where
  topBits := topBits w₀ keys.length
  topBits_le := topBits_le w₀ keys.length
  topSeed := topSeed
  secBits k := secBits w₀ (topBucketList keys topSeed k.val).length
  secBits_le _ := secBits_le w₀ _
  secSeed := secSeeds

/-- Completed header and secondary slot state for bucket `k` with seed `sd`, independent of all
other buckets' secondary seeds. -/
private abbrev BucketDone {w₀ : ℕ} (keys : List (Fin (2 ^ w₀)))
    (topSeed : Fin (2 ^ (w₀ - 1))) (outBase : ℕ) (mem : ℕ → ℕ)
    (k : ℕ) (sd : Fin (2 ^ (w₀ - 1))) : Prop :=
  let L := topBucketList keys topSeed k
  if L.length = 0 then
    mem (outBase + 3 + 3 * k) = 0 ∧
    mem (outBase + 3 + 3 * k + 1) = 0 ∧
    mem (outBase + 3 + 3 * k + 2) = 0
  else
    let M := secBits w₀ L.length
    let rel := bucketRelOff keys topSeed k
    Set.InjOn (multiplyShift w₀ M sd) (L.toFinset : Set (Fin (2 ^ w₀))) ∧
    mem (outBase + 3 + 3 * k) = rel ∧
    mem (outBase + 3 + 3 * k + 1) = M ∧
    mem (outBase + 3 + 3 * k + 2) = sd.val ∧
    SecSlotsAt M sd L outBase rel mem

/-- Phase-2 outer loop invariant at bucket index `j ≤ 2 ^ topBits w₀ n`. -/
private structure BucketInv {w₀ : ℕ} (keys : List (Fin (2 ^ w₀)))
    (topSeed : Fin (2 ^ (w₀ - 1))) (inBase outBase : ℕ) (mem₁ : ℕ → ℕ)
    (u : Data rBuild) : Prop where
  base : BaseRegs w₀ keys.length inBase outBase u
  hj_le : u.regs bJ ≤ 2 ^ topBits w₀ keys.length
  hrel : u.regs bRelOff = bucketRelOff keys topSeed (u.regs bJ)
  hglob : u.mem outBase = w₀ ∧ u.mem (outBase + 1) = topBits w₀ keys.length ∧
    u.mem (outBase + 2) = topSeed.val
  hframe : ∀ a, a < outBase ∨ outBase + spaceBound keys.length ≤ a → u.mem a = mem₁ a
  hdones : ∀ k < u.regs bJ, ∃ sd : Fin (2 ^ (w₀ - 1)), BucketDone keys topSeed outBase u.mem k sd

private theorem BucketInv.advance {w₀ inBase outBase : ℕ} {keys : List (Fin (2 ^ w₀))}
    {topSeed : Fin (2 ^ (w₀ - 1))} {mem₁ : ℕ → ℕ} {u z v : Data rBuild}
    (hu : BucketInv keys topSeed inBase outBase mem₁ u)
    (hlt : u.regs bJ < 2 ^ topBits w₀ keys.length)
    (hrel_le : bucketRelOff keys topSeed (u.regs bJ) + bucketWidth keys topSeed (u.regs bJ) ≤
      spaceBound keys.length)
    (hvbase : BaseRegs w₀ keys.length inBase outBase v)
    (hvj : v.regs bJ = u.regs bJ + 1)
    (hvrel : v.regs bRelOff = u.regs bRelOff + bucketWidth keys topSeed (u.regs bJ))
    (hzf : ∀ a, a < outBase + u.regs bRelOff ∨
      outBase + u.regs bRelOff + bucketWidth keys topSeed (u.regs bJ) ≤ a → z.mem a = u.mem a)
    {w0 w1 w2 : ℕ}
    (hvm : v.mem = Function.update (Function.update (Function.update z.mem
      (outBase + 3 + 3 * u.regs bJ) w0)
      (outBase + 3 + 3 * u.regs bJ + 1) w1)
      (outBase + 3 + 3 * u.regs bJ + 2) w2)
    (hcurr : ((topBucketList keys topSeed (u.regs bJ)).length = 0 ∧ w0 = 0 ∧ w1 = 0 ∧ w2 = 0) ∨
      ∃ sd : Fin (2 ^ (w₀ - 1)), (topBucketList keys topSeed (u.regs bJ)).length ≠ 0 ∧
        w0 = u.regs bRelOff ∧
        w1 = secBits w₀ (topBucketList keys topSeed (u.regs bJ)).length ∧
        w2 = sd.val ∧
        Set.InjOn (multiplyShift w₀ (secBits w₀ (topBucketList keys topSeed (u.regs bJ)).length) sd)
          ((topBucketList keys topSeed (u.regs bJ)).toFinset : Set (Fin (2 ^ w₀))) ∧
        SecSlotsAt (secBits w₀ (topBucketList keys topSeed (u.regs bJ)).length) sd
          (topBucketList keys topSeed (u.regs bJ)) outBase (u.regs bRelOff) z.mem) :
    BucketInv keys topSeed inBase outBase mem₁ v := by
  have hrel_u := hu.hrel
  have hhdr_u : headerSize (topBits w₀ keys.length) ≤ u.regs bRelOff :=
    hrel_u ▸ Nat.le_add_right _ _
  have hhdr_lt : 3 + 3 * u.regs bJ + 2 < headerSize (topBits w₀ keys.length) := by wram_omega
  have hup_out : ∀ a, a < outBase + 3 + 3 * u.regs bJ ∨ outBase + 3 + 3 * u.regs bJ + 2 < a →
      v.mem a = z.mem a := fun a ha => by update_simp [hvm]
  have hpres : ∀ a,
      (a < outBase + 3 + 3 * u.regs bJ ∨ outBase + 3 + 3 * u.regs bJ + 2 < a) →
      (a < outBase + u.regs bRelOff ∨
        outBase + u.regs bRelOff + bucketWidth keys topSeed (u.regs bJ) ≤ a) →
      v.mem a = u.mem a := fun a ha1 ha2 => (hup_out a ha1).trans (hzf a ha2)
  refine ⟨hvbase, by omega,
    by rw [hvrel, hvj, hrel_u, bucketRelOff, bucketRelOff, Finset.sum_range_succ, add_assoc],
    by grind [hu.hglob],
    fun a ha => (hpres a (by omega) (by omega)).trans (hu.hframe a ha), fun k hk => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp (hvj ▸ hk) with hklt | rfl
  · obtain ⟨sd, hsd⟩ := hu.hdones k hklt
    have hblk_le : bucketRelOff keys topSeed k + bucketWidth keys topSeed k ≤ u.regs bRelOff := by
      rw [hrel_u, bucketRelOff, bucketRelOff, add_assoc, ← Finset.sum_range_succ]
      exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.range_mono hklt)) _
    have hhdr_k : headerSize (topBits w₀ keys.length) ≤ bucketRelOff keys topSeed k :=
      Nat.le_add_right _ _
    refine ⟨sd, ?_⟩
    dsimp only [BucketDone] at hsd ⊢
    split_ifs at hsd ⊢ with h0
    · grind
    · have hw_eq : bucketWidth keys topSeed k =
          2 ^ secBits w₀ (topBucketList keys topSeed k).length :=
        ite_eq_right h0
      exact ⟨hsd.1, by grind, by grind, by grind,
        fun s hs => by rw [hpres _ (by omega) (by omega)]; exact hsd.2.2.2.2 s hs⟩
  · rcases hcurr with ⟨h0, rfl, rfl, rfl⟩ | ⟨sd, hne, rfl, rfl, rfl, hinj, hsl⟩
    · refine ⟨⟨0, Nat.one_le_two_pow⟩, ?_⟩
      simp only [BucketDone, ite_eq_left h0]
      refine ⟨?_, ?_, ?_⟩ <;> update_simp [hvm]
    · refine ⟨sd, ?_⟩
      simp only [BucketDone, ite_eq_right hne, ← hrel_u]
      refine ⟨hinj, ?_, ?_, ?_, fun s hs =>
        (hup_out (outBase + u.regs bRelOff + s) (by omega)).symm ▸ hsl s hs⟩ <;>
        update_simp [hvm]

private theorem canonicalTable_bucket_eq {w₀ : ℕ} (keys : List (Fin (2 ^ w₀)))
    (topSeed : Fin (2 ^ (w₀ - 1)))
    (secSeeds : Fin (2 ^ topBits w₀ keys.length) → Fin (2 ^ (w₀ - 1)))
    (k : Fin (2 ^ topBits w₀ keys.length)) :
    (canonicalTable keys topSeed secSeeds).bucket keys k =
      (topBucketList keys topSeed k.val).toFinset := by
  ext x
  simp [canonicalTable, Table.mem_bucket, Table.topHash, Fin.ext_iff]

private theorem canonicalTable_bucket_card {w₀ : ℕ} {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup)
    (topSeed : Fin (2 ^ (w₀ - 1)))
    (secSeeds : Fin (2 ^ topBits w₀ keys.length) → Fin (2 ^ (w₀ - 1)))
    (k : Fin (2 ^ topBits w₀ keys.length)) :
    ((canonicalTable keys topSeed secSeeds).bucket keys k).card =
      (topBucketList keys topSeed k.val).length := by
  rw [canonicalTable_bucket_eq, List.toFinset_card_of_nodup (hnd.filter _)]

private theorem canonicalTable_relOffset {w₀ : ℕ} {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup)
    (topSeed : Fin (2 ^ (w₀ - 1)))
    (secSeeds : Fin (2 ^ topBits w₀ keys.length) → Fin (2 ^ (w₀ - 1)))
    (j : Fin (2 ^ topBits w₀ keys.length)) :
    (canonicalTable keys topSeed secSeeds).relOffset keys j =
      bucketRelOff keys topSeed j.val := by
  unfold Table.relOffset bucketRelOff
  congr 1
  exact Finset.sum_bij (fun k _ => k.val)
    (fun _ hk => Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_Iio.mp hk)))
    (fun _ _ _ _ h => Fin.ext h) (fun n hn => ⟨⟨n, (Finset.mem_range.mp hn).trans j.isLt⟩,
      Finset.mem_Iio.mpr (Fin.lt_def.mpr (Finset.mem_range.mp hn)), rfl⟩)
    (fun k _ => by unfold Table.width; rw [canonicalTable_bucket_card hnd])

private theorem slot_eq_wordAt_of_secTryInsert {w₀ outBase : ℕ}
    {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup) (topSeed : Fin (2 ^ (w₀ - 1)))
    (secSeeds : Fin (2 ^ topBits w₀ keys.length) → Fin (2 ^ (w₀ - 1)))
    (j : Fin (2 ^ topBits w₀ keys.length)) {s : ℕ}
    (hs : s < (canonicalTable keys topSeed secSeeds).width keys j)
    (hne : (topBucketList keys topSeed j.val).length ≠ 0) {mem : ℕ → ℕ}
    (hsl : SecSlotsAt (secBits w₀ (topBucketList keys topSeed j.val).length) (secSeeds j)
      (topBucketList keys topSeed j.val) outBase (bucketRelOff keys topSeed j.val) mem) :
    let T := canonicalTable keys topSeed secSeeds
    mem (outBase + T.relOffset keys j + s) = T.wordAt keys (T.relOffset keys j + s) := by
  intro T
  have hrel := canonicalTable_relOffset hnd topSeed secSeeds j
  obtain ⟨h0, h1⟩ := hsl s (by
    simpa only [T, canonicalTable, Table.width, canonicalTable_bucket_card hnd,
      hne, ↓reduceIte] using hs)
  rw [← hrel] at h0 h1
  rw [T.wordAt_of_headerSize_le ((T.headerSize_le_relOffset keys j).trans (Nat.le_add_right _ _))]
  have hmatch : ∀ x ∈ keys,
      (T.relSlot keys x = T.relOffset keys j + s) ↔
        (T.topHash x = j ∧ multiplyShift w₀ (T.secBits j) (T.secSeed j) x = s) := fun x hx =>
    ⟨fun heq => by
      have htop : T.topHash x = j := by_contra fun hne' => (lt_or_gt_of_ne hne').elim
        (fun h => by
          linarith [T.relSlot_lt_relOffset_add_width hx,
            T.relOffset_add_width_le (keys := keys) h])
        (fun h => by linarith [T.relOffset_add_width_le (keys := keys) h,
          show T.relOffset keys (T.topHash x) ≤ T.relSlot keys x from Nat.le_add_right _ _])
      exact ⟨htop, by simp only [Table.relSlot, Table.secHash, htop] at heq; omega⟩,
     fun ⟨htop, hsec⟩ => by simp only [Table.relSlot, Table.secHash, htop, hsec]⟩
  cases hf : keys.find? (fun x => decide (T.relSlot keys x = T.relOffset keys j + s)) with
  | some x =>
    have hx := List.mem_of_find?_eq_some hf
    obtain ⟨htop, hsec⟩ := (hmatch x hx).mp (by simpa using List.find?_some hf)
    exact h1 x (List.mem_filter.mpr ⟨hx, by simpa [Table.topHash] using congrArg Fin.val htop⟩) hsec
  | none =>
    refine h0.mpr fun x hx hsec => ?_
    obtain ⟨hxmem, hxtop⟩ := List.mem_filter.mp hx
    exact (by simpa using List.find?_eq_none.mp hf x hxmem : T.relSlot keys x ≠ _)
      ((hmatch x hxmem).mpr ⟨Fin.ext (by simpa [Table.topHash] using hxtop), hsec⟩)

private theorem exists_bucket_slot_of_lt_wordSize {w₀ : ℕ} {keys : List (Fin (2 ^ w₀))}
    (hnd : keys.Nodup) (topSeed : Fin (2 ^ (w₀ - 1)))
    (secSeeds : Fin (2 ^ topBits w₀ keys.length) → Fin (2 ^ (w₀ - 1))) {off : ℕ}
    (hlo : headerSize (topBits w₀ keys.length) ≤ off)
    (hhi : off < (canonicalTable keys topSeed secSeeds).wordSize keys) :
    let T := canonicalTable keys topSeed secSeeds
    ∃ j : Fin (2 ^ T.topBits), ∃ s < T.width keys j, off = T.relOffset keys j + s := by
  intro T
  have hws : T.wordSize keys = bucketRelOff keys topSeed (2 ^ T.topBits) := by
    simp only [T, canonicalTable, Table.wordSize, bucketRelOff, ← Fin.sum_univ_eq_sum_range,
      Table.width, bucketWidth, canonicalTable_bucket_card hnd]
  suffices ∀ m ≤ 2 ^ T.topBits, off < bucketRelOff keys topSeed m →
      ∃ j : Fin (2 ^ T.topBits), ∃ s < T.width keys j, off = T.relOffset keys j + s from
    this (2 ^ T.topBits) le_rfl (hws ▸ hhi)
  intro m
  induction m with
  | zero => exact fun _ hlt => absurd (by simpa [bucketRelOff] using hlt) (not_lt.mpr hlo)
  | succ m ih =>
    intro hm hlt
    have hsucc : bucketRelOff keys topSeed (m + 1) =
        bucketRelOff keys topSeed m + bucketWidth keys topSeed m := by
      simp only [bucketRelOff, Finset.sum_range_succ, ← add_assoc]
    by_cases hprev : off < bucketRelOff keys topSeed m
    · exact ih (by omega) hprev
    · let jm : Fin (2 ^ T.topBits) := ⟨m, by omega⟩
      have hw : T.width keys jm = bucketWidth keys topSeed m := by
        simp only [T, canonicalTable, Table.width, bucketWidth, canonicalTable_bucket_card hnd, jm]
      have hrel : T.relOffset keys jm = bucketRelOff keys topSeed m :=
        canonicalTable_relOffset hnd topSeed secSeeds jm
      exact ⟨jm, off - T.relOffset keys jm, by omega, by omega⟩

private theorem storedAt_of_parts {w₀ outBase : ℕ} {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup)
    (topSeed : Fin (2 ^ (w₀ - 1)))
    (secSeeds : Fin (2 ^ topBits w₀ keys.length) → Fin (2 ^ (w₀ - 1))) {mem : ℕ → ℕ}
    (h0 : mem outBase = w₀) (h1 : mem (outBase + 1) = topBits w₀ keys.length)
    (h2 : mem (outBase + 2) = topSeed.val)
    (hhdr : ∀ j : Fin (2 ^ topBits w₀ keys.length),
      let T := canonicalTable keys topSeed secSeeds
      mem (outBase + 3 + 3 * j.val) = T.wordAt keys (3 + 3 * j.val) ∧
      mem (outBase + 3 + 3 * j.val + 1) = T.wordAt keys (3 + 3 * j.val + 1) ∧
      mem (outBase + 3 + 3 * j.val + 2) = T.wordAt keys (3 + 3 * j.val + 2))
    (hblk : ∀ j : Fin (2 ^ topBits w₀ keys.length),
      let T := canonicalTable keys topSeed secSeeds
      ∀ s < T.width keys j,
        mem (outBase + T.relOffset keys j + s) = T.wordAt keys (T.relOffset keys j + s)) :
    (canonicalTable keys topSeed secSeeds).StoredAt keys outBase mem := by
  intro off hoff
  match off with
  | 0 => simpa using h0
  | 1 => simpa using h1
  | 2 => simpa using h2
  | off + 3 =>
    by_cases hoh : off + 3 < headerSize (topBits w₀ keys.length)
    · have hj : off / 3 < 2 ^ topBits w₀ keys.length := by wram_omega
      have hmod : off + 3 = 3 + 3 * (off / 3) ∨ off + 3 = 3 + 3 * (off / 3) + 1 ∨
          off + 3 = 3 + 3 * (off / 3) + 2 := by omega
      rcases hmod with heq | heq | heq
      · simpa only [heq, ← add_assoc] using (hhdr ⟨off / 3, hj⟩).1
      · simpa only [heq, ← add_assoc] using (hhdr ⟨off / 3, hj⟩).2.1
      · simpa only [heq, ← add_assoc] using (hhdr ⟨off / 3, hj⟩).2.2
    · obtain ⟨j, s, hs, heq⟩ :=
        exists_bucket_slot_of_lt_wordSize hnd topSeed secSeeds (not_lt.mp hoh) hoff
      simpa only [heq, ← add_assoc] using hblk j s hs

private theorem bucketDone_to_table_parts {w₀ outBase : ℕ} {keys : List (Fin (2 ^ w₀))}
    (hnd : keys.Nodup) (topSeed : Fin (2 ^ (w₀ - 1)))
    (secSeeds : Fin (2 ^ topBits w₀ keys.length) → Fin (2 ^ (w₀ - 1))) {mem : ℕ → ℕ}
    (k : Fin (2 ^ topBits w₀ keys.length))
    (hk : BucketDone keys topSeed outBase mem k.val (secSeeds k)) :
    let T := canonicalTable keys topSeed secSeeds
    Set.InjOn (T.secHash k) (T.bucket keys k) ∧
    (mem (outBase + 3 + 3 * k.val) = T.wordAt keys (3 + 3 * k.val) ∧
      mem (outBase + 3 + 3 * k.val + 1) = T.wordAt keys (3 + 3 * k.val + 1) ∧
      mem (outBase + 3 + 3 * k.val + 2) = T.wordAt keys (3 + 3 * k.val + 2)) ∧
    ∀ s < T.width keys k,
      mem (outBase + T.relOffset keys k + s) = T.wordAt keys (T.relOffset keys k + s) := by
  intro T
  have hcard := canonicalTable_bucket_card hnd topSeed secSeeds k
  dsimp only [BucketDone] at hk
  split_ifs at hk with h0
  · have hc0 : (T.bucket keys k).card = 0 := hcard.trans h0
    exact ⟨fun x hx => absurd (Finset.card_pos.mpr ⟨x, hx⟩) (by omega),
      by simp [T, Table.wordAt_bucket_relOffset, Table.wordAt_bucket_secBits,
          Table.wordAt_bucket_secSeed, hc0, hk],
      fun s hs => absurd hs (by simp [T, Table.width, hc0])⟩
  · have hcne : (T.bucket keys k).card ≠ 0 := hcard ▸ h0
    exact ⟨fun x hx y hy hxy => hk.1 (canonicalTable_bucket_eq keys topSeed secSeeds k ▸ hx)
        (canonicalTable_bucket_eq keys topSeed secSeeds k ▸ hy) (congrArg Fin.val hxy),
      by simp [T, Table.wordAt_bucket_relOffset, Table.wordAt_bucket_secBits,
          Table.wordAt_bucket_secSeed, hcne,
          canonicalTable_relOffset hnd topSeed secSeeds k, hk],
      fun s hs => slot_eq_wordAt_of_secTryInsert hnd topSeed secSeeds k hs h0 hk.2.2.2.2⟩

private theorem BucketInv.to_table {w₀ inBase outBase : ℕ}
    {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup) {topSeed : Fin (2 ^ (w₀ - 1))}
    (hsq : GoodTopSeed keys topSeed)
    {mem₁ : ℕ → ℕ} {y : Data rBuild} (hy : BucketInv keys topSeed inBase outBase mem₁ y)
    (hyj : y.regs bJ = 2 ^ topBits w₀ keys.length) :
    ∃ T : Table w₀, T.Valid keys ∧ T.topBits = topBits w₀ keys.length ∧
      T.wordSize keys ≤ spaceBound keys.length ∧ T.StoredAt keys outBase y.mem := by
  choose secSeeds hdone using fun k : Fin (2 ^ topBits w₀ keys.length) =>
    hy.hdones k.val (hyj.symm ▸ k.isLt)
  have hparts := fun k => bucketDone_to_table_parts hnd topSeed secSeeds k (hdone k)
  let T := canonicalTable keys topSeed secSeeds
  have hvalid : T.Valid keys :=
    ⟨two_pow_topBits_le w₀ keys.length,
      (le_of_eq (Finset.sum_congr rfl fun k _ => congrArg (· ^ 2) <|
        (canonicalTable_bucket_card hnd topSeed secSeeds k).trans
          (topBucketList_length_eq_card_filter hnd topSeed k.val))).trans hsq,
      fun k hk => by rw [canonicalTable_bucket_card hnd] at hk ⊢; exact two_pow_secBits_le hk,
      fun k => (hparts k).1⟩
  exact ⟨T, hvalid, rfl, T.wordSize_le_of_valid hvalid,
    storedAt_of_parts hnd topSeed secSeeds hy.hglob.1 hy.hglob.2.1 hy.hglob.2.2
      (fun k => (hparts k).2.1) (fun k => (hparts k).2.2)⟩

private theorem buildOneBucket_empty_step {w w₀ inBase outBase : ℕ}
    {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup) {topSeed : Fin (2 ^ (w₀ - 1))}
    (hsq : GoodTopSeed keys topSeed) (hfit_out : Fits w (outBase + buildSpace keys.length))
    {mem₁ : ℕ → ℕ}
    (hcnt : ∀ j < 2 ^ topBits w₀ keys.length,
      mem₁ (outBase + spaceBound keys.length + j) = (topBucketList keys topSeed j).length)
    {u : Data rBuild} (hu : BucketInv keys topSeed inBase outBase mem₁ u)
    (hlt : u.regs bJ < 2 ^ topBits w₀ keys.length)
    (hempty : (topBucketList keys topSeed (u.regs bJ)).length = 0) :
    ∃ v, ExecWithin w (.seq buildOneBucketCode (ram_exact[bJ ← bJ + bOne])) u v 13 ∧
      v.regs bJ = u.regs bJ + 1 ∧ BucketInv keys topSeed inBase outBase mem₁ v := by
  have hm0_le := two_pow_topBits_le w₀ keys.length
  have hmem_cnt : u.mem (outBase + spaceBound keys.length + u.regs bJ) = 0 := by
    rw [hu.hframe _ (by omega), hcnt _ hlt, hempty]
  have hfit_cnt : Fits w (outBase + spaceBound keys.length + u.regs bJ) := by wram_omega
  have hhdr_fit : Fits w (outBase + 3 + 3 * u.regs bJ + 2) := by wram_omega
  refine WP.exists_execWithin ?_
  wram_exec * [buildOneBucketCode, hmem_cnt,
    show u.regs bJ + u.regs bJ + u.regs bJ = 3 * u.regs bJ by omega,
    show outBase + 3 + 3 * u.regs bJ + 1 + 1 = outBase + 3 + 3 * u.regs bJ + 2 by omega]
  exact ⟨by wram_simp, hu.advance hlt (bucketRelOff_add_width_le hnd hsq hlt) (by regs_frame)
    (by wram_simp) (by wram_simp [bucketWidth, hempty]) (fun _ _ => rfl) rfl
    (Or.inl ⟨hempty, rfl, rfl, rfl⟩)⟩

private theorem buildOneBucket_nonempty_prep {w w₀ inBase outBase : ℕ}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w) {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup)
    {topSeed : Fin (2 ^ (w₀ - 1))} (hsq : GoodTopSeed keys topSeed)
    (hfit_out : Fits w (outBase + buildSpace keys.length))
    {mem₁ : ℕ → ℕ}
    (hst : ∀ j < 2 ^ topBits w₀ keys.length,
      mem₁ (outBase + spaceBound keys.length + 2 ^ topBits w₀ keys.length + j) =
        topBucketStart keys topSeed j)
    {u u₀ : Data rBuild} (hu : BucketInv keys topSeed inBase outBase mem₁ u)
    (hlt : u.regs bJ < 2 ^ topBits w₀ keys.length)
    (hne : (topBucketList keys topSeed (u.regs bJ)).length ≠ 0)
    (hu0_exec : ExecWithin w (ram_exact[bAddr ← bWork + bJ; bTarget ← *bAddr]) u u₀ 2)
    (hu0t : u₀.regs bTarget = (topBucketList keys topSeed (u.regs bJ)).length) :
    let m₀ := 2 ^ topBits w₀ keys.length
    let wb := outBase + spaceBound keys.length
    let bj := (topBucketList keys topSeed (u.regs bJ)).length
    let stj := topBucketStart keys topSeed (u.regs bJ)
    ∃ u₃, ExecWithin w
        (.seq (ram_exact[
          bAddr ← bWork + bM0; bAddr ← bAddr + bJ; bStart ← *bAddr;
          bAddr ← bWork + bM0; bAddr ← bAddr + bM0; bAddr ← bAddr + bM0;
          bStart ← bAddr + bStart;
          bTmp ← bTarget - bOne; bTmp ← bTarget * bTmp; bTmp ← bTmp + bTmp])
          (.seq clog2CapCode (ram_exact[bShift ← bW0 - bSecBits; bOk ← #0]))) u₀ u₃
        (8 * 2 ^ secBits w₀ bj + 25) ∧
      BaseRegs w₀ keys.length inBase outBase u₃ ∧ u₃.regs bJ = u.regs bJ ∧
      SecRegs w₀ outBase (u.regs bRelOff) (wb + 3 * m₀ + stj) bj u₃ ∧
      u₃.regs bSecBits = secBits w₀ bj ∧ u₃.regs bOk = 0 ∧ u₃.mem = u.mem := by
  intro m₀ wb bj stj
  have hm0_le := two_pow_topBits_le w₀ keys.length
  have hbj_mul : bj * (bj - 1) ≤ 4 * keys.length :=
    (sq bj ▸ Nat.mul_le_mul_left bj (Nat.sub_le _ _)).trans <| by
      simpa only [bj, topBucketList_length_eq_card_filter hnd topSeed] using
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ ⟨u.regs bJ, hlt⟩)).trans hsq
  have hstj_le := topBucketStart_add_length_le keys topSeed hlt
  have hu0m : u₀.mem = u.mem := by mem_frame
  have hmem_s : u.mem (outBase + spaceBound keys.length + 2 ^ topBits w₀ keys.length + u.regs bJ) =
      stj := (hu.hframe _ (by wram_omega)).trans (hst _ hlt)
  have hfit_addr : Fits w (wb + 3 * m₀ + stj) := by wram_omega
  have hfit_b1 : Fits w (bj - 1) := by wram_omega
  have hfit_mul : Fits w (bj * (bj - 1)) := by wram_omega
  have hfit_2m : Fits w (2 * bj * (bj - 1)) := by rw [Nat.mul_assoc]; wram_omega
  have hMj_le : secBits w₀ bj ≤ w₀ := secBits_le w₀ bj
  have hMj_lt : min w₀ (Nat.clog 2 (2 * bj * (bj - 1))) ≤ 2 ^ secBits w₀ bj :=
    Nat.lt_two_pow_self.le
  refine WP.exists_execWithin ?_
  wram_exec * [hu0t, hmem_s,
    show outBase + spaceBound keys.length + 2 ^ topBits w₀ keys.length +
      2 ^ topBits w₀ keys.length + 2 ^ topBits w₀ keys.length = wb + 3 * m₀ by wram_omega,
    show (topBucketList keys topSeed (u.regs bJ)).length *
      ((topBucketList keys topSeed (u.regs bJ)).length - 1) +
      (topBucketList keys topSeed (u.regs bJ)).length *
      ((topBucketList keys topSeed (u.regs bJ)).length - 1) = 2 * bj * (bj - 1) by
      dsimp only [bj]
      ring]
  wram_call (clog2CapCode_execWithin (target := 2 * bj * (bj - 1)))
    with u₂ ⟨h2m, h2w, h2mem, h2reg⟩
  wram_exec * [h2m, h2w, show min w₀ (Nat.clog 2 (2 * bj * (bj - 1))) = secBits w₀ bj from rfl]
  exact ⟨by omega, by regs_frame, by regs_frame, by regs_frame,
    by regs_frame, by regs_frame, h2mem.trans hu0m⟩

private theorem secBucketLoop_execCodeDist {w w₀ outBase relOff sliceBase : ℕ}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w) {L : List (Fin (2 ^ w₀))} (hnd : L.Nodup)
    (hfit_blk : Fits w (outBase + relOff + 2 ^ secBits w₀ L.length))
    (hfit_slice : Fits w (sliceBase + L.length))
    (hdisj : sliceBase + L.length ≤ outBase + relOff ∨
      outBase + relOff + 2 ^ secBits w₀ L.length ≤ sliceBase)
    {mem₀ : ℕ → ℕ} (hslice : ∀ k (hk : k < L.length), mem₀ (sliceBase + k) = L[k].val)
    {u₃ : Data rBuild} (hsec : SecRegs w₀ outBase relOff sliceBase L.length u₃)
    (hok0 : u₃.regs bOk = 0)
    (hfr0 : ∀ a, a < outBase + relOff ∨ outBase + relOff + 2 ^ secBits w₀ L.length ≤ a →
      u₃.mem a = mem₀ a) :
    let M := secBits w₀ L.length
    ∃ μ, ExecCodeDist w (ram_exact[while bOk = bZero do [ ⟪secTrialCode⟫ ]]) u₃ μ
        (42 * 2 ^ M + 26 : ℕ) ∧
      ∀ z ∈ μ.support,
        (∀ r, r ≠ bKey → r ≠ bTmp → r ≠ bI → r ≠ bAddr → r ≠ bOk → r ≠ bSeed →
          z.regs r = u₃.regs r) ∧
        (∀ a, a < outBase + relOff ∨ outBase + relOff + 2 ^ M ≤ a → z.mem a = mem₀ a) ∧
        ∃ sd : Fin (2 ^ (w₀ - 1)), z.regs bSeed = sd.val ∧
          Set.InjOn (multiplyShift w₀ M sd) (L.toFinset : Set (Fin (2 ^ w₀))) ∧
          SecSlotsAt M sd L outBase relOff z.mem := by
  intro M
  have h2M : 2 ^ M = 2 ^ secBits w₀ L.length := rfl
  have hL_le : L.length ≤ 2 ^ M := by
    simpa only [List.toFinset_card_of_nodup hnd] using card_le_two_pow_secBits (B := L.toFinset)
  let Is (z : Data rBuild) : Prop :=
    (∀ r, r ≠ bKey → r ≠ bTmp → r ≠ bI → r ≠ bAddr → r ≠ bOk → r ≠ bSeed →
      z.regs r = u₃.regs r) ∧
    (∀ a, a < outBase + relOff ∨ outBase + relOff + 2 ^ M ≤ a → z.mem a = mem₀ a)
  obtain ⟨μ, hμ, hsupp⟩ := execCodeDist_lasVegas_seed_loop (T := 21 * 2 ^ M + 9)
    hw₀ hw secTryInsertCode Is
    (fun z => Is z ∧ ∃ sd : Fin (2 ^ (w₀ - 1)), z.regs bSeed = sd.val ∧
      Set.InjOn (multiplyShift w₀ M sd) (L.toFinset : Set (Fin (2 ^ w₀))) ∧
      SecSlotsAt M sd L outBase relOff z.mem)
    _ (List.toFinset_card_of_nodup hnd ▸ toOuterMeasure_bad_secSeed_le hw₀ L.toFinset)
    (fun z ⟨hzreg, _⟩ => ⟨by regs_frame, by regs_frame⟩)
    (fun z ⟨hzreg, hzf⟩ seed => by
      obtain ⟨y, hy, hreg, hok, hbit, hsl, hfr⟩ := secTryInsertCode_execWithin
        (d := z.set bSeed seed.val) hw₀ (secBits_le w₀ _) hw seed hnd hfit_blk hfit_slice hdisj
        (fun i hi => (hzf _ (by omega)).trans (hslice i hi))
        (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame)
        (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame)
        (by wram_simp)
      have hyI : Is y := ⟨fun r h1' h2' h3' h4' h5' h6' =>
          (hreg r h1' h2' h3' h4' h5').trans
            (by simp [Data.set_regs, h6', hzreg r h1' h2' h3' h4' h5' h6']),
        fun a ha => (hfr a ha).trans (hzf a ha)⟩
      exact ⟨y, hy.mono (by omega), hyI, hbit,
        fun hnb => hok.mpr (by simpa [Set.mem_ofPred_eq] using hnb),
        fun h1 => ⟨hyI, seed, by regs_frame, hok.mp h1, hsl h1⟩⟩)
    ⟨fun _ _ _ _ _ _ _ => rfl, hfr0⟩ hok0
  exact ⟨μ, hμ.mono (by exact_mod_cast (show 2 * (21 * 2 ^ M + 9) + 8 ≤ 42 * 2 ^ M + 26 by omega)),
    fun z hz => ⟨(hsupp z hz).1.1, (hsupp z hz).1.2, (hsupp z hz).2⟩⟩

private theorem buildOneBucket_nonempty_hdr {w w₀ inBase outBase : ℕ}
    {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup) {topSeed : Fin (2 ^ (w₀ - 1))}
    (hsq : GoodTopSeed keys topSeed) (hfit_out : Fits w (outBase + buildSpace keys.length))
    {mem₁ : ℕ → ℕ} {u z : Data rBuild}
    (hu : BucketInv keys topSeed inBase outBase mem₁ u)
    (hlt : u.regs bJ < 2 ^ topBits w₀ keys.length)
    (hne : (topBucketList keys topSeed (u.regs bJ)).length ≠ 0)
    (hzbase : BaseRegs w₀ keys.length inBase outBase z)
    (hzj : z.regs bJ = u.regs bJ) (hzrel : z.regs bRelOff = u.regs bRelOff)
    (hzsb : z.regs bSecBits = secBits w₀ (topBucketList keys topSeed (u.regs bJ)).length)
    (hzw : z.regs bWidth = 2 ^ secBits w₀ (topBucketList keys topSeed (u.regs bJ)).length)
    {sd : Fin (2 ^ (w₀ - 1))} (hsd : z.regs bSeed = sd.val)
    (hzf : ∀ a, a < outBase + u.regs bRelOff ∨ outBase + u.regs bRelOff +
      2 ^ secBits w₀ (topBucketList keys topSeed (u.regs bJ)).length ≤ a → z.mem a = u.mem a)
    (hinj : Set.InjOn
      (multiplyShift w₀ (secBits w₀ (topBucketList keys topSeed (u.regs bJ)).length) sd)
      ((topBucketList keys topSeed (u.regs bJ)).toFinset : Set (Fin (2 ^ w₀))))
    (hsl : SecSlotsAt (secBits w₀ (topBucketList keys topSeed (u.regs bJ)).length) sd
      (topBucketList keys topSeed (u.regs bJ)) outBase (u.regs bRelOff) z.mem) :
    ∃ v₁, ExecWithin w
        (ram_exact[
          bTmp ← bJ + bJ; bTmp ← bTmp + bJ; bAddr ← bBase + bThree; bAddr ← bAddr + bTmp;
          *bAddr ← bRelOff; bAddr ← bAddr + bOne; *bAddr ← bSecBits;
          bAddr ← bAddr + bOne; *bAddr ← bSeed; bRelOff ← bRelOff + bWidth] : Code .exact rBuild)
        z v₁ 10 ∧
      v₁.regs bJ = u.regs bJ ∧ v₁.regs bOne = 1 ∧
      BucketInv keys topSeed inBase outBase mem₁ (v₁.set bJ (v₁.regs bJ + 1)) := by
  have hm0_le := two_pow_topBits_le w₀ keys.length
  have hw_eq : bucketWidth keys topSeed (u.regs bJ) =
      2 ^ secBits w₀ (topBucketList keys topSeed (u.regs bJ)).length := ite_eq_right hne
  have hrel_bound := hw_eq ▸ bucketRelOff_add_width_le hnd hsq hlt
  have hfit_hdr : Fits w (outBase + 3 + 3 * u.regs bJ + 2) := by wram_omega
  have hfit_rel' : Fits w (bucketRelOff keys topSeed (u.regs bJ) +
      2 ^ secBits w₀ (topBucketList keys topSeed (u.regs bJ)).length) := by wram_omega
  refine WP.exists_execWithin ?_
  wram_exec * [hzj, hzrel, hzsb, hsd, hzw,
    show u.regs bJ + u.regs bJ + u.regs bJ = 3 * u.regs bJ by omega,
    show outBase + 3 + 3 * u.regs bJ + 1 + 1 = outBase + 3 + 3 * u.regs bJ + 2 by omega]
  exact ⟨by regs_frame, by regs_frame,
    hu.advance hlt (bucketRelOff_add_width_le hnd hsq hlt) (by regs_frame) (by regs_frame)
      (by wram_simp [hw_eq, hu.hrel]) (fun a ha => hzf a (by rwa [hw_eq] at ha))
      (by wram_simp [hu.hrel]) (Or.inr ⟨sd, hne, rfl, rfl, rfl, hinj, hsl⟩)⟩

private theorem buildOneBucket_nonempty_step {w w₀ inBase outBase : ℕ}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w)
    {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup) {topSeed : Fin (2 ^ (w₀ - 1))}
    (hsq : GoodTopSeed keys topSeed)
    (hfit_out : Fits w (outBase + buildSpace keys.length))
    {mem₁ : ℕ → ℕ} (hp1 : Phase1Mem keys topSeed outBase mem₁)
    {u : Data rBuild} (hu : BucketInv keys topSeed inBase outBase mem₁ u)
    (hlt : u.regs bJ < 2 ^ topBits w₀ keys.length)
    (hne : (topBucketList keys topSeed (u.regs bJ)).length ≠ 0) :
    let bj := (topBucketList keys topSeed (u.regs bJ)).length
    ∃ μ, ExecCodeDist w (.seq buildOneBucketCode (ram_exact[bJ ← bJ + bOne])) u μ
        (50 * 2 ^ secBits w₀ bj + 66 : ℕ) ∧
      ∀ v ∈ μ.support,
        v.regs bJ = u.regs bJ + 1 ∧ BucketInv keys topSeed inBase outBase mem₁ v := by
  classical
  intro bj
  let wj := 2 ^ secBits w₀ bj
  have hm0_le := two_pow_topBits_le w₀ keys.length
  have hstj_le := topBucketStart_add_length_le keys topSeed hlt
  have hrel_add_le : u.regs bRelOff + wj ≤ spaceBound keys.length := by
    have := bucketRelOff_add_width_le hnd hsq hlt
    rwa [← hu.hrel, bucketWidth, ite_eq_right hne] at this
  obtain ⟨u₀, hu₀, hu0t⟩ : ∃ u₀, ExecWithin w
      (ram_exact[bAddr ← bWork + bJ; bTarget ← *bAddr] : Code .exact rBuild) u u₀ 2 ∧
      u₀.regs bTarget = bj := by
    have hfit_cnt : Fits w (outBase + spaceBound keys.length + u.regs bJ) := by wram_omega
    refine WP.exists_execWithin ?_
    wram_exec [hu.base.hwork, (hu.hframe _ (by omega)).trans (hp1.hcnt _ hlt)]
    wram_simp [bj]
  obtain ⟨u₃, hu₃, hu3b, hu3j, hu3sec, hu3sb, hu3ok, hu3m⟩ :=
    buildOneBucket_nonempty_prep hw₀ hw hnd hsq hfit_out hp1.hst hu hlt hne hu₀ hu0t
  obtain ⟨μ_s, hloop, hloop_supp⟩ := secBucketLoop_execCodeDist (outBase := outBase)
    (relOff := u.regs bRelOff) hw₀ hw (L := topBucketList keys topSeed (u.regs bJ)) (hnd.filter _)
    (by wram_omega) (by wram_omega) (Or.inr (by wram_omega))
    (fun k hk => (hu.hframe _ (by omega)).trans (hp1.hscat _ hlt k hk))
    hu3sec hu3ok (fun a _ => congrFun hu3m a)
  choose! g hg_exec hg_j hg_1 hg_inv using fun z (hz : z ∈ μ_s.support) =>
    let ⟨hzreg, hzf, _, hsd, hinj, hsl⟩ := hloop_supp z hz
    buildOneBucket_nonempty_hdr hnd hsq hfit_out hu hlt hne
      (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame)
      hsd hzf hinj hsl
  exact ⟨(μ_s.bind fun z => PMF.pure (g z)).bind (fun v₁ => PMF.pure (v₁.set bJ (v₁.regs bJ + 1))),
    (ExecCodeDist.seq_const ((ExecCodeDist.of_execWithin hu₀).seq_pure
      (ExecCodeDist.branch_neg (show ¬(Cond.eq bTarget bZero).Holds u₀ by
          simpa only [Cond.Holds, hu0t, show u₀.regs bZero = 0 by regs_frame] using hne)
        ((ExecCodeDist.of_execWithin hu₃).seq_pure (ExecCodeDist.seq_const hloop
          (μ₂ := fun z => PMF.pure (g z)) (T₂ := fun _ => (10 : ℝ≥0∞)) (B₂ := 10)
          (fun z hz => ExecCodeDist.of_execWithin (hg_exec z hz)) (fun _ _ => le_rfl)))))
      (T₂ := fun _ => (1 : ℝ≥0∞)) (B₂ := 1)
      (fun v₁ hv₁ => by
        supp_cases hv₁ with ⟨z, hz, rfl⟩
        exact (ExecCodeDist.of_exec (Exec.op (o := .exactBin .add bJ bJ bOne) (by
          simp [Op.exactBin, Op.eval, StandardOp.evalExact, BinOp.evalExact, hg_1 z hz,
            Data.put_of_fits
              (show Fits w ((g z).regs bJ + 1) by wram_omega [hg_j z hz])]))).mono (by simp))
      (fun _ _ => le_rfl)).mono (by exact_mod_cast
        (show 2 + (8 * wj + 25 + (42 * wj + 26 + 10) + 2) + 1 ≤ 50 * wj + 66 by omega)),
    fun v hv => by
      supp_cases hv with ⟨v₁, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨by simp [hg_j z hz], hg_inv z hz⟩⟩

private theorem sum_bucket_potential_le {w₀ : ℕ} {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup)
    {topSeed : Fin (2 ^ (w₀ - 1))} (hsq : GoodTopSeed keys topSeed) :
    (∑ k ∈ Finset.range (2 ^ topBits w₀ keys.length),
      ((50 * bucketWidth keys topSeed k + 68 : ℕ) : ℝ≥0∞)) + 2 ≤
      ((1072 * keys.length + 70 : ℕ) : ℝ≥0∞) := by
  exact_mod_cast (show (∑ k ∈ Finset.range (2 ^ topBits w₀ keys.length),
      (50 * bucketWidth keys topSeed k + 68)) + 2 ≤ 1072 * keys.length + 70 by
    have := two_pow_topBits_le w₀ keys.length
    have := sum_bucketWidth_le hnd hsq
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, smul_eq_mul]
    omega)

/-- Phase-2 `ExecCodeDist` certificate (`≤ 1072 * n + 74` expected instructions): builds every
bucket header and secondary slot block via `ExecCodeDist.loop_potential`. -/
private theorem buildBucketsCode_execCodeDist {w w₀ inBase outBase : ℕ}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w)
    {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup) {topSeed : Fin (2 ^ (w₀ - 1))}
    (hsq : GoodTopSeed keys topSeed)
    (hfit_out : Fits w (outBase + buildSpace keys.length))
    {x : Data rBuild} (hxbase : BaseRegs w₀ keys.length inBase outBase x)
    (hglob : x.mem outBase = w₀ ∧ x.mem (outBase + 1) = topBits w₀ keys.length ∧
      x.mem (outBase + 2) = topSeed.val)
    (hp1 : Phase1Mem keys topSeed outBase x.mem) :
    ∃ μ, ExecCodeDist w buildBucketsCode x μ (1072 * keys.length + 74 : ℕ) ∧
      ∀ y ∈ μ.support,
        y.regs bBase = outBase ∧
        (∃ T : Table w₀, T.Valid keys ∧ T.topBits = topBits w₀ keys.length ∧
          T.wordSize keys ≤ spaceBound keys.length ∧ T.StoredAt keys outBase y.mem) ∧
        (∀ a, a < outBase ∨ outBase + spaceBound keys.length ≤ a → y.mem a = x.mem a) := by
  let m₀ := 2 ^ topBits w₀ keys.length
  have hm0_le : m₀ ≤ 4 * keys.length + 1 := two_pow_topBits_le w₀ keys.length
  obtain ⟨u₀, hu₀, hu0j, hu0I⟩ : ∃ u₀, ExecWithin w
      (ram_exact[bRelOff ← bM0 + bM0; bRelOff ← bRelOff + bM0;
        bRelOff ← bRelOff + bThree; bJ ← #0] : Code .exact rBuild) x u₀ 4 ∧
      u₀.regs bJ = 0 ∧ BucketInv keys topSeed inBase outBase x.mem u₀ := by
    have hfit_hdr : Fits w (3 * m₀ + 3) := by wram_omega
    refine WP.exists_execWithin ?_
    wram_exec *
    exact ⟨by wram_simp, ⟨by regs_frame, by wram_simp [Nat.zero_le],
      by wram_simp [bucketRelOff, Finset.range_zero, Finset.sum_empty]; wram_omega,
      hglob, fun _ _ => rfl, fun _ hk => by wram_simp at hk⟩⟩
  let Φ (u : Data rBuild) : ℝ≥0∞ :=
    ∑ k ∈ Finset.Ico (u.regs bJ) m₀, ((50 * bucketWidth keys topSeed k + 68 : ℕ) : ℝ≥0∞)
  obtain ⟨μ, hμ, hμ_supp⟩ := ExecCodeDist.loop_potential (w := w) (cond := .lt bJ bM0)
    (body := .seq buildOneBucketCode (ram_exact[bJ ← bJ + bOne]))
    (BucketInv keys topSeed inBase outBase x.mem) (fun u => m₀ - u.regs bJ) Φ
    (fun z hz hc => by
      have hlt : z.regs bJ < m₀ := by simpa [Cond.Holds, hz.base.hm0] using hc
      have hsplit := Finset.sum_eq_sum_Ico_succ_bot hlt
        (fun k => ((50 * bucketWidth keys topSeed k + 68 : ℕ) : ℝ≥0∞))
      by_cases hempty : (topBucketList keys topSeed (z.regs bJ)).length = 0
      · obtain ⟨v, hv, hvj, hvI⟩ :=
          buildOneBucket_empty_step hnd hsq hfit_out hp1.hcnt hz hlt hempty
        refine ⟨PMF.pure v, 66, (ExecCodeDist.of_execWithin hv).mono (by norm_num), fun y hy => by
          supp_cases hy
          exact ⟨hvI, by omega, by
            simp only [Φ, hsplit, bucketWidth, hvj, ite_eq_left hempty]
            norm_num⟩⟩
      · obtain ⟨μb, hμb, hsupp⟩ :=
          buildOneBucket_nonempty_step hw₀ hw hnd hsq hfit_out hp1 hz hlt hempty
        refine ⟨μb,
          ((50 * 2 ^ secBits w₀
              (topBucketList keys topSeed (z.regs bJ)).length + 66 : ℕ) : ℝ≥0∞),
          hμb, fun y hy => by
            obtain ⟨hyj, hyI⟩ := hsupp y hy
            refine ⟨hyI, by omega, ?_⟩
            simp only [Φ, hsplit, bucketWidth, hyj, ite_eq_right hempty]
            gcongr
            norm_cast⟩) hu0I
  refine ⟨μ, ((ExecCodeDist.of_execWithin hu₀).seq_pure hμ).mono
    ((add_le_add le_rfl (by
      simpa only [Φ, hu0j, Nat.Ico_zero_eq_range] using sum_bucket_potential_le hnd hsq)).trans
      (by norm_cast; omega)), fun y hy => ?_⟩
  obtain ⟨hyI, hnotc⟩ := hμ_supp y hy
  exact ⟨hyI.base.hbase,
    hyI.to_table hnd hsq (le_antisymm hyI.hj_le
      (not_lt.mp (by simpa [Cond.Holds, hyI.base.hm0] using hnotc))), hyI.hframe⟩

/-! ### Complete FKS randomized Word-RAM builder (`buildCode`) and end-to-end theorems -/

/-- Single fixed unparameterized exact-basis randomized Word-RAM FKS table builder.
Reads `(inBase, n, w₀, outBase)` from `(bIn, bN, bW0, bBase)`, uses
`[outBase, outBase + buildSpace n)` (`buildSpace n = 41 * n + 9`), and writes a valid `Table w₀`
at `[outBase, outBase + wordSize)` (`wordSize ≤ 28 * n + 6`) in expected
`≤ buildExpectedTime n = 1328 * n + 214` instructions. -/
def buildCode : Code .exact rBuild :=
  .seq buildInitCode (.seq topLevelPhaseCode buildBucketsCode)

/-- **Compositional `ExecCodeDist` certificate for `buildCode`**: from any `w`-bounded state `x`
holding a duplicate-free `w₀`-bit key array `keys` of length `n` at `[inBase, inBase + n)` disjoint
from `[outBase, outBase + buildSpace n)` (`buildSpace n = 41 * n + 9`) with `0 < w₀` and
`2 * w₀ ≤ w`, `buildCode` terminates into a distribution `μ` in expected
`≤ buildExpectedTime n = 1328 * n + 214` instructions such that every supported output
`y ∈ μ.support` is `w`-bounded, preserves `bBase = outBase` and all memory outside
`[outBase, outBase + buildSpace n)`, and stores a `Table.Valid` FKS table at
`[outBase, outBase + T.wordSize keys)` with `T.wordSize keys ≤ spaceBound n = 28 * n + 6`. -/
theorem buildCode_execCodeDist {w w₀ inBase outBase : ℕ}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w)
    {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup)
    (hfit_in : Fits w (inBase + keys.length))
    (hfit_out : Fits w (outBase + buildSpace keys.length))
    (hdisj : inBase + keys.length ≤ outBase ∨ outBase + buildSpace keys.length ≤ inBase)
    {x : Data rBuild} (hbdd : x.Bounded w)
    (hkeys : ∀ i (hi : i < keys.length), x.mem (inBase + i) = keys[i].val)
    (hin : x.regs bIn = inBase) (hn : x.regs bN = keys.length)
    (hw0 : x.regs bW0 = w₀) (hbase : x.regs bBase = outBase) :
    ∃ μ, ExecCodeDist w buildCode x μ (buildExpectedTime keys.length) ∧
      ∀ y ∈ μ.support,
        y.Bounded w ∧
        y.regs bBase = outBase ∧
        (∃ T : Table w₀,
          T.Valid keys ∧
          T.topBits = topBits w₀ keys.length ∧
          T.wordSize keys ≤ spaceBound keys.length ∧
          T.StoredAt keys outBase y.mem) ∧
        (∀ a, a < outBase ∨ outBase + buildSpace keys.length ≤ a → y.mem a = x.mem a) := by
  classical
  have hm0_le := two_pow_topBits_le w₀ keys.length
  obtain ⟨u₁, hu₁, h1base, h1sh, h1m_0, h1m_1, h1fr⟩ :=
    buildInitCode_execWithin hw₀ hw hfit_out hin hn hw0 hbase
  obtain ⟨μ₁, hμ₁, hμ₁_supp⟩ := topLevelPhaseCode_execCodeDist hw₀ hw hnd hfit_in hfit_out hdisj
    (fun i hi => (h1fr _ (by wram_omega) (by wram_omega)).trans (hkeys i hi))
    ⟨h1base, h1sh, fun _ _ => rfl⟩
  choose! μ₂ hμ₂ hμ₂_supp using fun u (hu : u ∈ μ₁.support) =>
    let ⟨hubase, _, hu2, hsq, hp1, hufr⟩ := hμ₁_supp u hu
    buildBucketsCode_execCodeDist (inBase := inBase) hw₀ hw hnd hsq hfit_out hubase
      ⟨(hufr outBase (by omega) (Or.inl (by wram_omega))).trans h1m_0,
       (hufr (outBase + 1) (by omega) (Or.inl (by wram_omega))).trans h1m_1, hu2⟩ hp1
  have hdist : ExecCodeDist w buildCode x (μ₁.bind μ₂) (buildExpectedTime keys.length) :=
    ((ExecCodeDist.of_execWithin hu₁).seq_pure
      (ExecCodeDist.seq_const hμ₁ hμ₂ (fun _ _ => le_rfl))).mono (by exact_mod_cast
        (show (32 * keys.length + 46) + ((224 * keys.length + 94) +
          (1072 * keys.length + 74)) ≤ buildExpectedTime keys.length by wram_omega))
  refine ⟨μ₁.bind μ₂, hdist, fun y hy => ?_⟩
  have hybdd := hdist.bounded hbdd y hy
  supp_cases hy with ⟨u, hu, hyu⟩
  obtain ⟨_, _, _, _, _, hufr⟩ := hμ₁_supp u hu
  obtain ⟨hyb, hT, hyf⟩ := hμ₂_supp u hu y hyu
  exact ⟨hybdd, hyb, hT, fun a ha => (hyf a (by wram_omega)).trans
    ((hufr a (by wram_omega) (by wram_omega)).trans (h1fr a (by wram_omega) (by wram_omega)))⟩

private theorem buildCode_halts_of_execCodeDist {B : Basis} {c : Code B rBuild}
    {w w₀ outBase n : ℕ} {keys : List (Fin (2 ^ w₀))} {x : Data rBuild} {μ : PMF (Data rBuild)}
    (hdist : ExecCodeDist w c x μ (buildExpectedTime n))
    (hsupp : ∀ y ∈ μ.support, y.Bounded w ∧ y.regs bBase = outBase ∧
      (∃ T : Table w₀, T.Valid keys ∧ T.topBits = topBits w₀ keys.length ∧
        T.wordSize keys ≤ spaceBound keys.length ∧ T.StoredAt keys outBase y.mem) ∧
      (∀ a, a < outBase ∨ outBase + buildSpace keys.length ≤ a → y.mem a = x.mem a)) :
    expectedTime w (c.program bBase) ⟨0, x⟩ ≤ ((buildExpectedTime n + 1 : ℕ) : ℝ≥0∞) ∧
    RandFaultFree w (c.program bBase) ⟨0, x⟩ ∧
    AlmostSurelyHalts w (c.program bBase) ⟨0, x⟩ ∧
    (∀ y : Data rBuild,
      μ y ≤ ⨆ T_hor : ℕ, evalRand w (c.program bBase) T_hor ⟨0, x⟩ (.halted outBase y)) ∧
    ∀ y ∈ μ.support, y.Bounded w ∧ y.regs bBase = outBase ∧
      (∃ T : Table w₀, T.Valid keys ∧ T.topBits = topBits w₀ keys.length ∧
        T.wordSize keys ≤ spaceBound keys.length ∧ T.StoredAt keys outBase y.mem) ∧
      (∀ a, a < outBase ∨ outBase + buildSpace keys.length ≤ a → y.mem a = x.mem a) := by
  obtain ⟨hexp, hff, hash, hhalt⟩ := hdist.program_halts bBase
  refine ⟨by simpa [Nat.cast_add, Nat.cast_one] using hexp, hff, hash (by simp), fun y => ?_, hsupp⟩
  by_cases hy : y ∈ μ.support
  · obtain ⟨_, hbase, _⟩ := hsupp y hy
    simpa only [hbase] using hhalt y
  · simp [(PMF.apply_eq_zero_iff _ _).mpr hy]

/-- **Compiled flat randomized Word-RAM FKS builder (`Basis.exact`)**: from any `w`-bounded state
`x`, `buildCode.program bBase` halts almost surely without faulting in expected
`≤ buildExpectedTime n + 1 = 1328 * n + 215` instructions, returning `outBase` with a `w`-bounded
state holding a valid FKS table at `[outBase, outBase + wordSize)`. -/
theorem buildCode_program_halts {w w₀ inBase outBase : ℕ}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w)
    {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup)
    (hfit_in : Fits w (inBase + keys.length))
    (hfit_out : Fits w (outBase + buildSpace keys.length))
    (hdisj : inBase + keys.length ≤ outBase ∨ outBase + buildSpace keys.length ≤ inBase)
    {x : Data rBuild} (hbdd : x.Bounded w)
    (hkeys : ∀ i (hi : i < keys.length), x.mem (inBase + i) = keys[i].val)
    (hin : x.regs bIn = inBase) (hn : x.regs bN = keys.length)
    (hw0 : x.regs bW0 = w₀) (hbase : x.regs bBase = outBase) :
    ∃ μ : PMF (Data rBuild),
      expectedTime w (buildCode.program bBase) ⟨0, x⟩ ≤
        ((buildExpectedTime keys.length + 1 : ℕ) : ℝ≥0∞) ∧
      RandFaultFree w (buildCode.program bBase) ⟨0, x⟩ ∧
      AlmostSurelyHalts w (buildCode.program bBase) ⟨0, x⟩ ∧
      (∀ y : Data rBuild,
        μ y ≤ ⨆ T_hor : ℕ,
          evalRand w (buildCode.program bBase) T_hor ⟨0, x⟩ (.halted outBase y)) ∧
      ∀ y ∈ μ.support, y.Bounded w ∧ y.regs bBase = outBase ∧
        (∃ T : Table w₀, T.Valid keys ∧ T.topBits = topBits w₀ keys.length ∧
          T.wordSize keys ≤ spaceBound keys.length ∧ T.StoredAt keys outBase y.mem) ∧
        (∀ a, a < outBase ∨ outBase + buildSpace keys.length ≤ a → y.mem a = x.mem a) := by
  obtain ⟨μ, hdist, hsupp⟩ :=
    buildCode_execCodeDist hw₀ hw hnd hfit_in hfit_out hdisj hbdd hkeys hin hn hw0 hbase
  exact ⟨μ, buildCode_halts_of_execCodeDist hdist hsupp⟩

/-- **Compiled flat randomized Word-RAM FKS builder (`Basis.standard`)**: from any `w`-bounded
state `x`, lifting `buildCode` via `Code.mapSimulates .exactStandard` preserves the exact expected
time (`≤ 1328 * n + 215`), fault-freedom, almost-sure halting, `w`-boundedness, and valid FKS
table output distribution. -/
theorem buildCode_toStandard_program_halts {w w₀ inBase outBase : ℕ}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w)
    {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup)
    (hfit_in : Fits w (inBase + keys.length))
    (hfit_out : Fits w (outBase + buildSpace keys.length))
    (hdisj : inBase + keys.length ≤ outBase ∨ outBase + buildSpace keys.length ≤ inBase)
    {x : Data rBuild} (hbdd : x.Bounded w)
    (hkeys : ∀ i (hi : i < keys.length), x.mem (inBase + i) = keys[i].val)
    (hin : x.regs bIn = inBase) (hn : x.regs bN = keys.length)
    (hw0 : x.regs bW0 = w₀) (hbase : x.regs bBase = outBase) :
    ∃ μ : PMF (Data rBuild),
      expectedTime w ((buildCode.mapSimulates .exactStandard).program bBase) ⟨0, x⟩ ≤
        ((buildExpectedTime keys.length + 1 : ℕ) : ℝ≥0∞) ∧
      RandFaultFree w ((buildCode.mapSimulates .exactStandard).program bBase) ⟨0, x⟩ ∧
      AlmostSurelyHalts w ((buildCode.mapSimulates .exactStandard).program bBase) ⟨0, x⟩ ∧
      (∀ y : Data rBuild,
        μ y ≤ ⨆ T_hor : ℕ,
          evalRand w ((buildCode.mapSimulates .exactStandard).program bBase) T_hor ⟨0, x⟩
            (.halted outBase y)) ∧
      ∀ y ∈ μ.support, y.Bounded w ∧ y.regs bBase = outBase ∧
        (∃ T : Table w₀, T.Valid keys ∧ T.topBits = topBits w₀ keys.length ∧
          T.wordSize keys ≤ spaceBound keys.length ∧ T.StoredAt keys outBase y.mem) ∧
        (∀ a, a < outBase ∨ outBase + buildSpace keys.length ≤ a → y.mem a = x.mem a) := by
  obtain ⟨μ, hdist, hsupp⟩ :=
    buildCode_execCodeDist hw₀ hw hnd hfit_in hfit_out hdisj hbdd hkeys hin hn hw0 hbase
  exact ⟨μ, buildCode_halts_of_execCodeDist (hdist.mapSimulates .exactStandard) hsupp⟩

/-- **End-to-end build-then-lookup bridge**: building an FKS table from a `w`-bounded state `x` via
`buildCode` (in expected `≤ 1328 * n + 214` instructions, over both `Basis.exact` and
`Basis.standard`) produces a memory image on which every `w`-bit membership query `key` satisfies
`Rep w₀ w outBase (spaceBound n) (keySet keys)` and is answered by `lookupCode` (and
`lookupCode.mapSimulates .exactStandard`) in `≤ lookupTime` (`41`) worst-case deterministic
instructions. -/
theorem build_then_lookup {w w₀ inBase outBase : ℕ}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w)
    {keys : List (Fin (2 ^ w₀))} (hnd : keys.Nodup)
    (hfit_in : Fits w (inBase + keys.length))
    (hfit_out : Fits w (outBase + buildSpace keys.length))
    (hdisj : inBase + keys.length ≤ outBase ∨ outBase + buildSpace keys.length ≤ inBase)
    {x : Data rBuild} (hbdd : x.Bounded w)
    (hkeys : ∀ i (hi : i < keys.length), x.mem (inBase + i) = keys[i].val)
    (hin : x.regs bIn = inBase) (hn : x.regs bN = keys.length)
    (hw0 : x.regs bW0 = w₀) (hbase : x.regs bBase = outBase) :
    ∃ μ,
      ExecCodeDist w buildCode x μ (buildExpectedTime keys.length) ∧
      ExecCodeDist w (buildCode.mapSimulates .exactStandard) x μ (buildExpectedTime keys.length) ∧
      ∀ y ∈ μ.support, ∀ key : ℕ, Fits w key →
        let dq : Data rLookup := ⟨encode outBase (.member key), y.mem⟩
        Rep w₀ w outBase (spaceBound keys.length) (keySet keys) dq ∧
        (∃ z, ExecWithin w lookupCode dq z lookupTime ∧
          z.mem = y.mem ∧ z.regs regOut = if key ∈ keySet keys then 1 else 0) ∧
        (∃ z, ExecWithin w (lookupCode.mapSimulates .exactStandard) dq z lookupTime ∧
          z.mem = y.mem ∧ z.regs regOut = if key ∈ keySet keys then 1 else 0) := by
  obtain ⟨μ, hdist, hsupp⟩ :=
    buildCode_execCodeDist hw₀ hw hnd hfit_in hfit_out hdisj hbdd hkeys hin hn hw0 hbase
  refine ⟨μ, hdist, hdist.mapSimulates .exactStandard, fun y hy key hkey => ?_⟩
  obtain ⟨hybdd, _, ⟨T, hvalid, _, hws, hst⟩, _⟩ := hsupp y hy
  have hdqbdd : (⟨encode outBase (.member key), y.mem⟩ : Data rLookup).Bounded w :=
    ⟨fun i => by
      dsimp only [encode]
      split_ifs <;> fits, hybdd.2⟩
  obtain ⟨z, hz, hzm, _, _, hzout⟩ := lookupCode_execWithin (key := key)
    (d := ⟨encode outBase (.member key), y.mem⟩) hw₀ hw (by wram_omega)
    hvalid.secondaryInjective hst (by simp [encode]) (by simp [encode])
  exact ⟨⟨hdqbdd, T, keys, hvalid.secondaryInjective, hws, hst, rfl⟩,
    ⟨z, hz, hzm, hzout⟩, ⟨z, hz.mapSimulates .exactStandard, hzm, hzout⟩⟩

end Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM
