/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleBase
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.Fin.Prefix
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.ValidProg.Cost

/-!
# Stable Bucket-Rank Permutation and Exclusive Prefix-Sum Loop for Subtree Sampling

Pure counting-sort permutation definitions and in-place bitstream exclusive prefix-sum loop over
`SeedSampleBase.BucketCntEnv`. In [LiLiangYuZhou2024] (`arXiv:2310.20536v1`, Section 5.5,
Algorithm 4, line 6), keys in a node's slice are distributed to child buckets; this formalization
implements that redistribution step via stable counting sort and a packed exclusive prefix scan:

1. **Bucket-rank permutation (`§1`):** defines `bucketCount`, `bucketPrefix`, `bucketRank`, and the
   canonical stable bucket-grouping permutation `bucketRankPerm : Equiv.Perm (Fin len)` with
   partition-sum and slice-endpoint bounds.
2. **Exclusive prefix-sum loop (`§2`):** implements the non-exposed `@[irreducible]` Word-RAM loop
   `prefixSumLoopProg` replacing each packed `e.cntBits`-bit bucket counter `cnt[b]` in place with
   the exclusive prefix sum `∑_{c < b} cnt₀[c]` in `cost ≤ 6 * e.numBuckets` memory operations,
   certified with `realizes_prefixSumLoop` (`Realizes .exact`, `¬ReadsWidth`) and
   `prefixSumLoop_spec` (`Memory.FramedTriple`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.bucketCount`,
  `bucketPrefix`, `bucketRank`, `bucketSeen`, `bucketRankPerm`: bucket-count, exclusive-prefix,
  within-bucket rank, prefix running count, and canonical stable bucket-grouping permutation
  `Equiv.Perm (Fin len)`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.PrefixSumLoopPre`,
  `prefixSumLoopProg`: safety domain and parameter-free in-place exclusive prefix-sum loop over
  `SeedSampleBase.BucketCntEnv`.

## Main results

* `sum_bucketCount_eq`, `bucketPrefix_add_count_le_prefix`, `bucketPrefix_add_count_le_len`,
  `bucketRank_lt_count`, `bucketRankPerm_bkt_mono`: partition sum, slice-endpoint monotonicity,
  within-bucket rank bounds, and bucket-order monotonicity under `bucketRankPerm`.
* `bucketRank_lt_of_lt`: strict monotonicity of `bucketRank` within a single bucket.
* `bucketSeen_zero`, `bucketSeen_succ`, `bucketSeen_eq_bucketCount`: base, step, and full-slice
  identities for running per-bucket counts.
* `realizes_prefixSumLoop`, `prefixSumLoop_spec`: `Realizes .exact` certificate and
  `Memory.FramedTriple` functional specification (`cost ≤ 6 * e.numBuckets`).

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleBase

/-! ## Section 1: Bucket-Rank Counting-Sort Permutation -/

/-- Exact bucket count `#{i : Fin len | bkt i = b}`. -/
@[expose] def bucketCount {len numB : ℕ} (bkt : Fin len → Fin numB) (b : Fin numB) : ℕ :=
  (Finset.univ.filter fun i : Fin len => bkt i = b).card

/-- Exclusive prefix sum `∑_{c < b} bucketCount bkt c`. -/
@[expose] def bucketPrefix {len numB : ℕ} (bkt : Fin len → Fin numB) (b : Fin numB) : ℕ :=
  ∑ c : Fin numB, if c.val < b.val then bucketCount bkt c else 0

/-- Within-bucket rank `#{j < i | bkt j = bkt i}`. -/
@[expose] def bucketRank {len numB : ℕ} (bkt : Fin len → Fin numB) (i : Fin len) : ℕ :=
  (Finset.univ.filter fun j : Fin len => j.val < i.val ∧ bkt j = bkt i).card

/-- Total bucket count across all buckets equals `len`. -/
theorem sum_bucketCount_eq {len numB : ℕ} (bkt : Fin len → Fin numB) :
    ∑ c : Fin numB, bucketCount bkt c = len := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin len)))
    (t := (Finset.univ : Finset (Fin numB))) (f := bkt) (fun _ _ => Finset.mem_univ _)
  simpa only [bucketCount, Finset.card_fin, Finset.filter_univ_mem] using h.symm

private theorem bucketPrefix_add_count_eq {len numB : ℕ} (bkt : Fin len → Fin numB)
    (b : Fin numB) :
    bucketPrefix bkt b + bucketCount bkt b =
      ∑ d : Fin numB, if d.val ≤ b.val then bucketCount bkt d else 0 := by
  have hsplit : ∑ d : Fin numB, (if d.val ≤ b.val then bucketCount bkt d else 0) =
      ∑ d : Fin numB, ((if d.val < b.val then bucketCount bkt d else 0) +
        (if d = b then bucketCount bkt d else 0)) := by
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd : d = b
    · subst hd
      simp only [lt_self_iff_false, ↓reduceIte, zero_add, le_refl]
    · have hne : d.val ≠ b.val := fun h => hd (Fin.ext h)
      have hlt : d.val ≤ b.val ↔ d.val < b.val := by omega
      simp only [hd, ↓reduceIte, add_zero, hlt]
  rw [bucketPrefix, hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ b)]

/-- Exclusive prefix plus count at `b` does not exceed the exclusive prefix at any `c > b`. -/
theorem bucketPrefix_add_count_le_prefix {len numB : ℕ} (bkt : Fin len → Fin numB)
    {b c : Fin numB} (hbc : b.val < c.val) :
    bucketPrefix bkt b + bucketCount bkt b ≤ bucketPrefix bkt c := by
  rw [bucketPrefix_add_count_eq]
  refine Finset.sum_le_sum fun d _ => ?_
  by_cases h1 : d.val ≤ b.val
  · simp only [h1, ↓reduceIte, show d.val < c.val by omega, le_refl]
  · simp only [h1, ↓reduceIte, Nat.zero_le]

/-- Every bucket slice endpoint `bucketPrefix bkt b + bucketCount bkt b` is at most `len`. -/
theorem bucketPrefix_add_count_le_len {len numB : ℕ} (bkt : Fin len → Fin numB) (b : Fin numB) :
    bucketPrefix bkt b + bucketCount bkt b ≤ len := by
  rw [bucketPrefix_add_count_eq]
  refine (Finset.sum_le_sum fun d _ => ?_).trans (le_of_eq (sum_bucketCount_eq bkt))
  split_ifs <;> [exact le_rfl; exact Nat.zero_le _]

/-- Within-bucket rank of `i` is strictly less than the count of `bkt i`. -/
theorem bucketRank_lt_count {len numB : ℕ} (bkt : Fin len → Fin numB) (i : Fin len) :
    bucketRank bkt i < bucketCount bkt (bkt i) := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.2
  · intro heq
    have hm : i ∈ Finset.univ.filter fun j : Fin len => j.val < i.val ∧ bkt j = bkt i := by
      rw [heq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Nat.lt_irrefl _ (Finset.mem_filter.mp hm).2.1

/-- Within a single bucket, `bucketRank` is strictly increasing in the item index. -/
theorem bucketRank_lt_of_lt {len numB : ℕ} (bkt : Fin len → Fin numB) {i j : Fin len}
    (hij : i.val < j.val) (hb : bkt i = bkt j) :
    bucketRank bkt i < bucketRank bkt j := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact ⟨hk.1.trans hij, hk.2.trans hb⟩
  · intro heq
    have hm : i ∈ Finset.univ.filter fun k : Fin len => k.val < i.val ∧ bkt k = bkt i := by
      rw [heq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hij, hb⟩
    exact Nat.lt_irrefl _ (Finset.mem_filter.mp hm).2.1

/-- Running count `#{j < i | bkt j = b}` of items routed to bucket `b` before index `i`. -/
@[expose] def bucketSeen {len numB : ℕ} (bkt : Fin len → Fin numB) (i : ℕ)
    (b : Fin numB) : ℕ :=
  (Finset.univ.filter fun j : Fin len => j.val < i ∧ bkt j = b).card

/-- Before processing any items (`i = 0`), every bucket's running count is `0`. -/
theorem bucketSeen_zero {len numB : ℕ} (bkt : Fin len → Fin numB) (b : Fin numB) :
    bucketSeen bkt 0 b = 0 := by
  simp only [bucketSeen, Nat.not_lt_zero, false_and, Finset.filter_false, Finset.card_empty]

/-- Advancing prefix bound `k ↦ k + 1` adds `1` to bucket `bkt ⟨k, hk⟩` and preserves others. -/
theorem bucketSeen_succ {len numB : ℕ} (bkt : Fin len → Fin numB) {k : ℕ} (hk : k < len)
    (b : Fin numB) :
    bucketSeen bkt (k + 1) b = bucketSeen bkt k b + if bkt ⟨k, hk⟩ = b then 1 else 0 := by
  dsimp only [bucketSeen]
  have h := Fin.sum_filter_val_lt_succ hk (fun j => bkt j = b) (fun _ => (1 : ℕ))
  simpa only [Finset.card_eq_sum_ones, smul_eq_mul, mul_one] using h

/-- Over the full slice `i = len`, `bucketSeen bkt len b` equals `bucketCount bkt b`. -/
theorem bucketSeen_eq_bucketCount {len numB : ℕ} (bkt : Fin len → Fin numB) (b : Fin numB) :
    bucketSeen bkt len b = bucketCount bkt b := by
  dsimp only [bucketSeen, bucketCount]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  exact fun _ => j.isLt

/-- Canonical stable bucket-grouping permutation `i ↦ bucketPrefix (bkt i) + bucketRank i`. -/
@[expose] noncomputable def bucketRankPerm {len numB : ℕ} (bkt : Fin len → Fin numB) :
    Equiv.Perm (Fin len) :=
  let f : Fin len → Fin len := fun i =>
    ⟨bucketPrefix bkt (bkt i) + bucketRank bkt i, by
      have h1 := bucketRank_lt_count bkt i
      have h2 := bucketPrefix_add_count_le_len bkt (bkt i)
      omega⟩
  have hinj : Function.Injective f := fun i j hij => by
    have hval : bucketPrefix bkt (bkt i) + bucketRank bkt i =
        bucketPrefix bkt (bkt j) + bucketRank bkt j := congrArg Fin.val hij
    rcases lt_trichotomy (bkt i).val (bkt j).val with hlt | heq | hgt
    · have := bucketPrefix_add_count_le_prefix bkt hlt
      have := bucketRank_lt_count bkt i
      omega
    · have hb : bkt i = bkt j := Fin.ext heq
      rcases lt_trichotomy i.val j.val with hij' | hij' | hij'
      · have := bucketRank_lt_of_lt bkt hij' hb
        rw [hb] at hval
        omega
      · exact Fin.ext hij'
      · have := bucketRank_lt_of_lt bkt hij' hb.symm
        rw [hb] at hval
        omega
    · have := bucketPrefix_add_count_le_prefix bkt hgt
      have := bucketRank_lt_count bkt j
      omega
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩)

/-- Ordering of target indices under `bucketRankPerm bkt` implies ordering of bucket labels. -/
theorem bucketRankPerm_bkt_mono {m numB : ℕ} (bkt : Fin m → Fin numB)
    {i₁ i₂ : Fin m} (hle : (bucketRankPerm bkt i₁).val ≤ (bucketRankPerm bkt i₂).val) :
    (bkt i₁).val ≤ (bkt i₂).val := by
  by_contra hgt
  have hlt : (bkt i₂).val < (bkt i₁).val := by omega
  have hp := bucketPrefix_add_count_le_prefix bkt hlt
  have hr := bucketRank_lt_count bkt i₂
  have hv1 : (bucketRankPerm bkt i₁).val = bucketPrefix bkt (bkt i₁) + bucketRank bkt i₁ := rfl
  have hv2 : (bucketRankPerm bkt i₂).val = bucketPrefix bkt (bkt i₂) + bucketRank bkt i₂ := rfl
  omega

/-! ## Section 2: In-Place Exclusive Prefix-Sum Loop -/

private def prefixSumStepProg : BucketCntEnv × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (e, (b, acc)) => do
    let off := e.cntBitOff + b * e.cntBits
    let c ← readBitsAtGenProg ⟨e.streamBase, off, e.cntBits, e.w⟩
    writeBitsAtGenProg (⟨e.streamBase, off, e.cntBits, e.w⟩, acc)
    pure (b + 1, acc + c)

private def PrefixSumStepPre (w : ℕ) : BucketCntEnv × (ℕ × ℕ) → Memory.State → Prop
  | (e, (b, acc)), s =>
    ∃ totalBits,
      BucketCntValid w totalBits e s ∧ b < e.numBuckets ∧
      acc + readBitsAt e.streamBase (e.cntBitOff + b * e.cntBits) e.cntBits w s.mem <
        2 ^ e.cntBits

private theorem realizes_prefixSumStep :
    Realizes .exact prefixSumStepProg
      (WordEncoding.encode (α := BucketCntEnv × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      PrefixSumStepPre (fun _ _ => 0) := by
  have hr := realizes_readBitsAtGen
  have hw0 := realizes_writeBitsAtGen
  realize
  all_goals (
    rcases d with ⟨e, ⟨b, acc⟩⟩
    obtain ⟨totalBits, hv, hb_lt, hsum_lt⟩ := h
    obtain ⟨hew, hw, hcbw, hpos_lt, hfr, hfit_pos, hfit_b⟩ := hv.step_bounds hb_lt
    have hpow_le : 2 ^ e.cntBits ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hcbw
    have hsum' : acc + readBitsAt e.streamBase (e.cntBitOff + b * e.cntBits) e.cntBits e.w
        s.mem < 2 ^ e.cntBits := hew ▸ hsum_lt
    try rw [clientState_readBitsAtGenProg] at *
    try rw [clientResult_readBitsAtGenProg] at *
    first
      | exact hfit_pos
      | exact hfit_b
      | exact hsum'.trans_le hpow_le
      | exact ⟨totalBits, hew, hw, hcbw, hpos_lt, hfr⟩)

/-- Safety domain for `prefixSumLoopProg ((e, (b, acc)), fuel)`: every bucket in
`[b, b + fuel)` is within `e.numBuckets` and `acc` plus the sum of counts over `[b, b + fuel)`
stays strictly below `2 ^ e.cntBits`. -/
@[expose] def PrefixSumLoopPre (w : ℕ) :
    (BucketCntEnv × (ℕ × ℕ)) × ℕ → Memory.State → Prop
  | ((e, (b, acc)), fuel), s =>
    ∃ totalBits,
      BucketCntValid w totalBits e s ∧ b + fuel ≤ e.numBuckets ∧
      (fuel = 0 ∨
        acc + ∑ c ∈ Finset.Ico b (b + fuel),
          readBitsAt e.streamBase (e.cntBitOff + c * e.cntBits) e.cntBits w s.mem <
          2 ^ e.cntBits)

/-- Iterated exclusive prefix-sum loop over `fuel` buckets starting at `(b, acc)`. -/
@[irreducible] def prefixSumLoopProg : (BucketCntEnv × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((e, ba), fuel) => iterate prefixSumStepProg e fuel ba

private theorem prefixSumStep_ft {w totalBits b acc : ℕ} {e : BucketCntEnv} {s : Memory.State}
    (hv : BucketCntValid w totalBits e s) (hwf : Memory.WellFormed w s)
    (hb_lt : b < e.numBuckets) :
    let rd := readBitsAt e.streamBase (e.cntBitOff + b * e.cntBits) e.cntBits w s.mem
    Memory.FramedTriple w s (prefixSumStepProg (e, (b, acc))) 6
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun r t =>
      r = (b + 1, acc + rd) ∧
      t = { mem := writeBitsAt e.streamBase (e.cntBitOff + b * e.cntBits) e.cntBits w s.mem acc,
            frontier := s.frontier } := by
  obtain ⟨rfl, hw, hcbw, hpos_lt, hfr, _, _⟩ := hv.step_bounds hb_lt
  have hrf := readBitsAtGenProg_framedTriple
    (a := ⟨e.streamBase, e.cntBitOff + b * e.cntBits, e.cntBits, e.w⟩) rfl hw hpos_lt hfr
  have hwf_ft := writeBitsAtGenProg_framedTriple_unit (w := e.w) (base := e.streamBase)
    (endBit := totalBits) (bitPos := e.cntBitOff + b * e.cntBits) (width := e.cntBits)
    (val := acc) hcbw hpos_lt hwf hfr
  unfold prefixSumStepProg
  framed_triple

private theorem prefixSumLoop_iter_spec {w totalBits b acc fuel : ℕ} {e : BucketCntEnv}
    {s₀ : Memory.State} (hv₀ : BucketCntValid w totalBits e s₀) (hwf₀ : Memory.WellFormed w s₀)
    (hb_le : b + fuel ≤ e.numBuckets)
    (hsum_lt : fuel = 0 ∨
      acc + ∑ c ∈ Finset.Ico b (b + fuel),
        readBitsAt e.streamBase (e.cntBitOff + c * e.cntBits) e.cntBits w s₀.mem <
        2 ^ e.cntBits) :
    let S := Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)
    iterationSafe prefixSumStepProg PrefixSumStepPre w e fuel (b, acc) s₀ ∧
    Memory.FramedTriple w s₀ (prefixSumLoopProg ((e, (b, acc)), fuel)) (6 * fuel) S
      fun _ s' =>
        s'.frontier = s₀.frontier ∧
        Memory.WellFormed w s' ∧
        (∀ j, b ≤ j → j < b + fuel →
          readBitsAt e.streamBase (e.cntBitOff + j * e.cntBits) e.cntBits w s'.mem =
            acc + ∑ c ∈ Finset.Ico b j,
              readBitsAt e.streamBase (e.cntBitOff + c * e.cntBits) e.cntBits w s₀.mem) ∧
        (∀ off width,
          (off + width ≤ e.cntBitOff ∨ e.cntBitOff + e.numBuckets * e.cntBits ≤ off) →
          readBitsAt e.streamBase off width w s'.mem =
            readBitsAt e.streamBase off width w s₀.mem) := by
  intro S
  obtain ⟨rfl, hcb1, hcbw, hfit_tb, hbd, hfr₀⟩ := hv₀
  have hw : 0 < e.w := by omega
  let inv (k : ℕ) (st : ℕ × ℕ) (s : Memory.State) : Prop :=
    st = (b + k, acc + ∑ c ∈ Finset.Ico b (b + k),
      readBitsAt e.streamBase (e.cntBitOff + c * e.cntBits) e.cntBits e.w s₀.mem) ∧
    s.frontier = s₀.frontier ∧ Memory.WellFormed e.w s ∧
    (∀ j, b ≤ j → j < b + k →
      readBitsAt e.streamBase (e.cntBitOff + j * e.cntBits) e.cntBits e.w s.mem =
        acc + ∑ c ∈ Finset.Ico b j,
          readBitsAt e.streamBase (e.cntBitOff + c * e.cntBits) e.cntBits e.w s₀.mem) ∧
    (∀ j, b + k ≤ j → j < e.numBuckets →
      readBitsAt e.streamBase (e.cntBitOff + j * e.cntBits) e.cntBits e.w s.mem =
        readBitsAt e.streamBase (e.cntBitOff + j * e.cntBits) e.cntBits e.w s₀.mem) ∧
    (∀ off width,
      (off + width ≤ e.cntBitOff ∨ e.cntBitOff + e.numBuckets * e.cntBits ≤ off) →
      readBitsAt e.streamBase off width e.w s.mem =
        readBitsAt e.streamBase off width e.w s₀.mem)
  unfold prefixSumLoopProg
  refine Memory.FramedTriple.iterate inv
    ⟨by simp only [Nat.add_zero, Finset.Ico_self, Finset.sum_empty], rfl, hwf₀,
      fun _ h1 h2 => absurd h1 (not_le_of_gt h2), fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    (fun k hk st s ⟨hst, hsfr, hswf, hdone, hrem, hout⟩ _ => by
      subst st
      have hne0 : fuel ≠ 0 := by omega
      have hsum_bd := hsum_lt.resolve_left hne0
      have hsub_le : ∑ c ∈ Finset.Ico b (b + k + 1),
          readBitsAt e.streamBase (e.cntBitOff + c * e.cntBits) e.cntBits e.w s₀.mem ≤
          ∑ c ∈ Finset.Ico b (b + fuel),
            readBitsAt e.streamBase (e.cntBitOff + c * e.cntBits) e.cntBits e.w s₀.mem :=
        Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right (by omega))
      rw [Finset.sum_Ico_succ_top (by omega : b ≤ b + k)] at hsub_le
      have hcur_eq : readBitsAt e.streamBase (e.cntBitOff + (b + k) * e.cntBits) e.cntBits
          e.w s.mem = readBitsAt e.streamBase (e.cntBitOff + (b + k) * e.cntBits) e.cntBits
          e.w s₀.mem := hrem (b + k) le_rfl (by omega)
      have hv_s : BucketCntValid e.w totalBits e s :=
        ⟨rfl, hcb1, hcbw, hfit_tb, hbd, hsfr.symm ▸ hfr₀⟩
      have hft := prefixSumStep_ft hv_s hswf (by omega : b + k < e.numBuckets)
        (acc := acc + ∑ c ∈ Finset.Ico b (b + k),
          readBitsAt e.streamBase (e.cntBitOff + c * e.cntBits) e.cntBits e.w s₀.mem)
      refine ⟨⟨totalBits, hv_s, by omega, by
        rw [hcur_eq]
        omega⟩, ?_⟩
      framed_triple
      refine ⟨?_, hsfr, hswf.writeBitsAt hcbw _, fun j hbj hj => ?_, fun j hjk hj => ?_,
        fun off width hob => ?_⟩
      · rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega : b ≤ b + k), hcur_eq]
        exact Prod.ext (by omega) (by omega)
      · rw [← Nat.add_assoc] at hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · rw [readBitsAt_writeBitsAt_of_disjoint hw (Or.inr (by stride_omega))]
          exact hdone j hbj hlt
        · exact readBitsAt_writeBitsAt_self _ _ _ _ _ (by omega)
      · rw [readBitsAt_writeBitsAt_of_disjoint hw (Or.inl (by stride_omega))]
        exact hrem j (by omega) hj
      · rw [readBitsAt_writeBitsAt_of_disjoint hw
          (hob.elim (fun h1 => Or.inr (by stride_omega)) (fun h2 => Or.inl (by stride_omega)))]
        exact hout off width hob)
    fun _ _ ⟨_, hsfr, hswf, hdone, _, hout⟩ _ => ⟨hsfr, hswf, hdone, hout⟩

/-- Parameter-free `Realizes .exact` certificate for `prefixSumLoopProg`. -/
theorem realizes_prefixSumLoop :
    Realizes .exact prefixSumLoopProg
      (WordEncoding.encode (α := (BucketCntEnv × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      PrefixSumLoopPre (fun _ _ => 0) := by
  unfold prefixSumLoopProg
  exact (Realizes.iterate₀ (WordEncoding.encode (α := BucketCntEnv))
    (WordEncoding.encode (α := ℕ × ℕ)) realizes_prefixSumStep fun ⟨_, _⟩ _ => by
      dsimp only [prefixSumStepProg]
      prog_cost [memoryCost_readBitsAtGenProg]).consequence
    (fun _ ⟨⟨_, (_, _)⟩, _⟩ _ _ hwf ⟨_, hv, hbl, hsum⟩ =>
      (prefixSumLoop_iter_spec hv hwf hbl hsum).1)
    fun _ _ => le_rfl

private theorem sum_fin_lt_eq_Ico {n k : ℕ} (hk : k ≤ n) (f : ℕ → ℕ) :
    ∑ c : Fin n, (if c.val < k then f c.val else 0) = ∑ c ∈ Finset.Ico 0 k, f c := by
  rw [Fin.sum_univ_eq_sum_range (fun c => if c < k then f c else 0),
    ← Finset.sum_filter, ← Finset.range_eq_Ico]
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- Functional specification for `prefixSumLoopProg ((e, (0, 0)), e.numBuckets)`: replaces each
bucket count `cnt[b]` in place by the exclusive prefix sum `∑_{c < b} cnt₀ c` with
`cost ≤ 6 * e.numBuckets` confined to `[e.streamBase, e.streamBase + packedWords totalBits 1 w)`. -/
theorem prefixSumLoop_spec {w totalBits : ℕ} {e : BucketCntEnv} {s₀ : Memory.State}
    (hv : BucketCntValid w totalBits e s₀) (hwf₀ : Memory.WellFormed w s₀)
    (cnt₀ : Fin e.numBuckets → ℕ)
    (hcnt₀ : ∀ b : Fin e.numBuckets,
      readBitsAt e.streamBase (e.cntBitOff + b.val * e.cntBits) e.cntBits w s₀.mem = cnt₀ b)
    (htot_lt : ∑ c : Fin e.numBuckets, cnt₀ c < 2 ^ e.cntBits) :
    let prog := prefixSumLoopProg ((e, (0, 0)), e.numBuckets)
    let S := Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)
    PrefixSumLoopPre w ((e, (0, 0)), e.numBuckets) s₀ ∧
    Memory.FramedTriple w s₀ prog (6 * e.numBuckets) S fun _ s' =>
      s'.frontier = s₀.frontier ∧
      Memory.WellFormed w s' ∧
      (∀ b : Fin e.numBuckets,
        readBitsAt e.streamBase (e.cntBitOff + b.val * e.cntBits) e.cntBits w s'.mem =
          ∑ c : Fin e.numBuckets, if c.val < b.val then cnt₀ c else 0) ∧
      (∀ off width,
        (off + width ≤ e.cntBitOff ∨ e.cntBitOff + e.numBuckets * e.cntBits ≤ off) →
        readBitsAt e.streamBase off width w s'.mem =
          readBitsAt e.streamBase off width w s₀.mem) := by
  let ext : ℕ → ℕ := fun c => if hc : c < e.numBuckets then cnt₀ ⟨c, hc⟩ else 0
  have hext_eq : ∀ c ∈ Finset.Ico 0 e.numBuckets,
      readBitsAt e.streamBase (e.cntBitOff + c * e.cntBits) e.cntBits w s₀.mem = ext c := by
    intro c hc
    rw [Finset.mem_Ico] at hc
    dsimp only [ext]
    rw [dite_eq_left hc.2]
    exact hcnt₀ ⟨c, hc.2⟩
  have hsum_all : ∑ c ∈ Finset.Ico 0 e.numBuckets,
      readBitsAt e.streamBase (e.cntBitOff + c * e.cntBits) e.cntBits w s₀.mem =
      ∑ c : Fin e.numBuckets, cnt₀ c := by
    rw [Finset.sum_congr rfl hext_eq,
      ← sum_fin_lt_eq_Ico (le_rfl : e.numBuckets ≤ e.numBuckets) ext]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [c.isLt, ↓reduceIte, ext, ↓reduceDIte, Fin.eta]
  have hsum_pre : e.numBuckets = 0 ∨
      0 + ∑ c ∈ Finset.Ico 0 (0 + e.numBuckets),
        readBitsAt e.streamBase (e.cntBitOff + c * e.cntBits) e.cntBits w s₀.mem <
        2 ^ e.cntBits :=
    Or.inr (by simpa only [Nat.zero_add, hsum_all] using htot_lt)
  obtain ⟨_, hft⟩ := prefixSumLoop_iter_spec hv hwf₀ (Nat.zero_add _).le hsum_pre
  refine ⟨⟨totalBits, hv, (Nat.zero_add _).le, hsum_pre⟩,
    hft.mono le_rfl fun _ _ ⟨hfr, hwf, hdone, hout⟩ => ⟨hfr, hwf, fun b => ?_, hout⟩⟩
  rw [hdone b.val (Nat.zero_le _) ((Nat.zero_add _).symm ▸ b.isLt), Nat.zero_add]
  have hsub : Finset.Ico 0 b.val ⊆ Finset.Ico 0 e.numBuckets :=
    Finset.Ico_subset_Ico_right b.isLt.le
  rw [Finset.sum_congr rfl (fun c hc => hext_eq c (hsub hc)),
    ← sum_fin_lt_eq_Ico b.isLt.le ext]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs with hlt <;> simp only [ext, dite_eq_left c.isLt, Fin.eta]

/-! ## Section 3: Unconditional Non-Vacuity & Execution Witness -/

private example : ∃ (e : BucketCntEnv) (bkt : Fin 3 → Fin 2) (s₀ s₁ : Memory.State),
    s₁ = (Memory.spec 0).clientState s₀ (prefixSumLoopProg ((e, (0, 0)), e.numBuckets)) ∧
    BucketCntValid 16 16 e s₀ ∧
    PrefixSumLoopPre 16 ((e, (0, 0)), e.numBuckets) s₀ ∧
    (∀ b : Fin 2, readBitsAt 0 (b.val * 4) 4 16 s₁.mem = bucketPrefix bkt b) ∧
    (bucketRankPerm bkt ⟨0, by decide⟩).val = 1 ∧
    (bucketRankPerm bkt ⟨1, by decide⟩).val = 0 ∧
    (bucketRankPerm bkt ⟨2, by decide⟩).val = 2 := by
  let e : BucketCntEnv := ⟨16, 0, 0, 4, 2⟩
  let bkt : Fin 3 → Fin 2 := fun i => if i.val = 1 then 0 else 1
  let s₀ : Memory.State := ⟨fun a => if a = 0 then 1 + 2 * 16 else 0, 8⟩
  have hwf₀ : Memory.WellFormed 16 s₀ := ⟨by decide, fun a => by
    dsimp only [s₀]
    split_ifs <;> decide⟩
  have hv₀ : BucketCntValid 16 16 e s₀ :=
    ⟨rfl, by decide, by decide, by decide, by decide, by decide⟩
  have hcnt₀ : ∀ b : Fin 2, readBitsAt e.streamBase (e.cntBitOff + b.val * e.cntBits)
      e.cntBits 16 s₀.mem = bucketCount bkt b := by
    intro b
    fin_cases b <;> decide
  have htot : ∑ c : Fin 2, bucketCount bkt c < 2 ^ e.cntBits := by
    rw [sum_bucketCount_eq]
    decide
  obtain ⟨hpre, hft⟩ := prefixSumLoop_spec hv₀ hwf₀ (bucketCount bkt) hcnt₀ htot
  obtain ⟨_, s₁, -, hs₁, -, -, -, -, hpref, -⟩ := hft.exists_eq
  refine ⟨e, bkt, s₀, s₁, hs₁.symm, hv₀, hpre, fun b => ?_, ?_, ?_, ?_⟩
  · have hb := hpref b
    dsimp only [bucketPrefix, e] at hb ⊢
    rwa [Nat.zero_add] at hb
  all_goals
    change bucketPrefix bkt (bkt _) + bucketRank bkt _ = _
    decide

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample

end
