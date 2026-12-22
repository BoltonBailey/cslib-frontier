/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.SignedDigitStream.NumStream

/-!
# Ranking normalized scores by counting equal words

At place `t` each score is rounded from its signed prefix through `t + 4` and clipped to
`[0, 2 ^ t]`. Starting at the highest word, the rank scan subtracts the number of sources at
each word until it reaches the required rank. Each count can saturate at the requested rank.
Zero padding handles an insufficient number of sources. The resulting scaled approximations
give exact signed digits of the rank.

## Main definitions

* `scoreWord`: the rounded and clipped word of a score at a place.
* `scoreBucketScan`: the downward scan of the counts of the words.
* `scoreBucketRankDigit`: the rank digit decoded from two scans.

## Main results

* `scoreBucketScan_min`, `scoreBucketScan_eq_kthLargest`: saturated counts give the same scan,
  and the scan is the zero-padded rank.
* `streamVal_scoreBucketRankDigit`: saturated counts of the words give the exact rank stream.

## References

* [OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*][OpenAI2026LogSpace],
  Section 11.3, Lemma 11.7 (23 September 2026, revision `7ef5c0cc`, not peer reviewed).
-/

public section

namespace Cslib.SignedDigitStream

open Finset

/-- Clip the floor of a normalized score's scaled signed prefix to the unsigned score range. -/
@[expose] def scoreWord (x : ℕ → Dig) (t : ℕ) : ℕ :=
  min (2 ^ t) (intPrefix (fun j => (x j).val) (t + 4) / 16).toNat

private theorem le_scoreWord_iff {x : ℕ → Dig} {t q : ℕ} (hq : 0 < q) :
    q ≤ scoreWord x t ↔ q ≤ 2 ^ t ∧ 16 * (q : ℤ) ≤ intPrefix (fun j => (x j).val) (t + 4) := by
  rw [scoreWord, le_min_iff]
  omega

/-- Scan the positive words downwards. A bucket supplies the number of sources at its word.
The residual rank falls by that number before visiting the next word. -/
@[expose] def scoreBucketScan (count : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | q + 1, need =>
    if need ≤ count (q + 1) then q + 1 else scoreBucketScan count q (need - count (q + 1))

private theorem scoreBucketScan_le (count : ℕ → ℕ) (bound need : ℕ) :
    scoreBucketScan count bound need ≤ bound := by
  induction bound generalizing need with
  | zero => rfl
  | succ b ih =>
    rw [scoreBucketScan]
    split
    · exact le_rfl
    · exact (ih _).trans (Nat.le_succ _)

private theorem le_scoreBucketScan_iff (count : ℕ → ℕ) (bound need : ℕ) {q : ℕ} (hq : 0 < q) :
    q ≤ scoreBucketScan count bound need ↔ q ≤ bound ∧ need ≤ ∑ j ∈ Icc q bound, count j := by
  induction bound generalizing need with
  | zero => simp [scoreBucketScan, Nat.not_le_of_lt hq]
  | succ b ih =>
    by_cases hqb : q ≤ b + 1
    · rw [scoreBucketScan, sum_Icc_succ_top hqb]
      by_cases hneed : need ≤ count (b + 1)
      · rw [ite_eq_left hneed]
        exact ⟨fun h => ⟨h, hneed.trans (Nat.le_add_left _ _)⟩, And.left⟩
      · rw [ite_eq_right hneed, ih]
        by_cases hb : q ≤ b
        · omega
        · have hz : Icc q b = ∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            intro j hj
            exact hb ((mem_Icc.mp hj).1.trans (mem_Icc.mp hj).2)
          rw [hz, sum_empty]
          omega
    · exact iff_of_false (fun h => hqb (h.trans (scoreBucketScan_le count _ _)))
        (fun h => hqb h.1)

/-- Saturating counts at a common cap preserves the scan for ranks at most that cap. -/
theorem scoreBucketScan_min (count : ℕ → ℕ) (cap bound need : ℕ) (hneed : need ≤ cap) :
    scoreBucketScan (fun q => min cap (count q)) bound need =
      scoreBucketScan count bound need := by
  induction bound generalizing need with
  | zero => rfl
  | succ b ih =>
    rw [scoreBucketScan, scoreBucketScan]
    by_cases hb : need ≤ count (b + 1)
    · rw [ite_eq_left (le_min hneed hb), ite_eq_left hb]
    · have hlt : count (b + 1) ≤ cap := (Nat.lt_of_not_ge hb).le.trans hneed
      rw [min_eq_right hlt, ite_eq_right hb, ite_eq_right hb]
      exact ih _ ((Nat.sub_le _ _).trans hneed)

private theorem nat_eq_of_positive_le {a b : ℕ} (h : ∀ q > 0, q ≤ a ↔ q ≤ b) : a = b := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with hl | hg
  · exact (Nat.not_le_of_lt hl) ((h b (by omega)).2 le_rfl)
  · exact (Nat.not_le_of_lt hg) ((h a (by omega)).1 le_rfl)

open Classical in
/-- The bucket scan computes the zero-padded rank even if many sources tie at a word. -/
theorem scoreBucketScan_eq_kthLargest {ι : Type*} (sources : Finset ι) (value : ι → ℕ)
    {k bound : ℕ} (hk : 0 < k) (hbound : ∀ y ∈ sources, value y ≤ bound) :
    scoreBucketScan (fun q => #{y ∈ sources | value y = q}) bound k =
      kthLargest k sources value := by
  apply nat_eq_of_positive_le
  intro q hq
  rw [le_scoreBucketScan_iff _ _ _ hq, le_kthLargest_iff hk hq,
    sum_card_fiberwise_eq_card_filter]
  have he : {y ∈ sources | value y ∈ Icc q bound} = {y ∈ sources | q ≤ value y} :=
    filter_congr fun y hy => by simp [hbound y hy]
  rw [he]
  exact ⟨And.right, fun h => ⟨(le_kthLargest_iff hk hq).2 h |>.trans
    (kthLargest_le (Nat.zero_le _) hbound), h⟩⟩

open Classical in
private theorem kthLargest_scoreWord {ι : Type*} (sources : Finset ι) (read : ι → ℕ → Dig)
    {k : ℕ} (hk : 0 < k) (t : ℕ) :
    kthLargest k sources (fun y => scoreWord (read y) t) =
      min (2 ^ t) (zeroPaddedRankApprox k sources (fun y j => (read y j).val) t).toNat := by
  let value y := intPrefix (fun j => (read y j).val) (t + 4)
  apply nat_eq_of_positive_le
  intro q hq
  rw [le_min_iff]
  have hq' : 0 < 16 * (q : ℤ) := by positivity
  have hdiv : q ≤ (zeroPaddedRankApprox k sources (fun y j => (read y j).val) t).toNat ↔
      16 * (q : ℤ) ≤ kthLargest k sources value := by
    unfold zeroPaddedRankApprox
    dsimp only [value]
    omega
  rw [hdiv, le_kthLargest_iff hk hq, le_kthLargest_iff hk hq']
  by_cases hb : q ≤ 2 ^ t
  · have he : {y ∈ sources | q ≤ scoreWord (read y) t} = {y ∈ sources | 16 * (q : ℤ) ≤ value y} :=
      filter_congr fun _ _ => by simp [le_scoreWord_iff hq, hb, value]
    rw [he, and_iff_right hb]
  · have he : ¬q ≤ kthLargest k sources (fun y => scoreWord (read y) t) := fun h =>
      hb (h.trans (kthLargest_le (Nat.zero_le _) fun _ _ => min_le_left _ _))
    rw [← le_kthLargest_iff hk hq]
    simp [he, hb]

private theorem intCast_kthLargest_scoreWord {ι : Type*} (sources : Finset ι) (read : ι → ℕ → Dig)
    {k : ℕ} (hk : 0 < k) (t : ℕ) :
    Int.ofNat (kthLargest k sources (fun y => scoreWord (read y) t)) =
      min (2 ^ t) (zeroPaddedRankApprox k sources (fun y j => (read y j).val) t) := by
  rw [kthLargest_scoreWord sources read hk]
  have hraw : 0 ≤ zeroPaddedRankApprox k sources (fun y j => (read y j).val) t :=
    Int.ediv_nonneg kthLargest_nonneg (by decide)
  change (↑(min (2 ^ t) (zeroPaddedRankApprox k sources (fun y j => (read y j).val) t).toNat)
    : ℤ) = _
  simp only [Nat.cast_min, Nat.cast_pow, Nat.cast_ofNat, Int.toNat_of_nonneg hraw]

private theorem scoreWordRank_isScaledApprox {ι : Type*} (sources : Finset ι)
    (read : ι → ℕ → Dig) {k : ℕ} (hk : 0 < k)
    (hscore : ∀ y ∈ sources, streamVal (fun j => (read y j).val) ≤ 1) :
    IsScaledApprox (kthLargest k sources (fun y => streamVal fun j => (read y j).val))
      (fun t => Int.ofNat (kthLargest k sources (fun y => scoreWord (read y) t))) := by
  let z := kthLargest k sources (fun y => streamVal fun j => (read y j).val)
  have hz : z ≤ 1 := kthLargest_le (by norm_num) hscore
  have hA := zeroPaddedRankApprox_isScaledApprox k sources
    (fun y _ => isSignedStream_val (read y))
  intro t
  change |(Int.ofNat (kthLargest k sources (fun y => scoreWord (read y) t)) : ℝ) - 2 ^ t * z| < 2
  rw [intCast_kthLargest_scoreWord sources read hk, Int.cast_min, Int.cast_pow, Int.cast_ofNat]
  have hs : (2 : ℝ) ^ t * z ≤ 2 ^ t := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ (2 : ℝ) ^ t)
  obtain ⟨hl, hu⟩ := abs_lt.mp (hA t)
  change -2 < (zeroPaddedRankApprox k sources (fun y j => (read y j).val) t : ℝ) - 2 ^ t * z at hl
  change (zeroPaddedRankApprox k sources (fun y j => (read y j).val) t : ℝ) - 2 ^ t * z < 2 at hu
  refine abs_lt.mpr ⟨lt_sub_iff_add_lt.mpr (lt_min (by linarith) (lt_sub_iff_add_lt.mp hl)), ?_⟩
  exact (sub_le_sub_right (min_le_right _ _) _).trans_lt hu

/-- Decode a signed rank digit from only the two low residues of the scanned rank. -/
@[expose] def scoreBucketRankDigit (count : ℕ → ℕ → ℕ) (k t : ℕ) : Dig :=
  let residue q := (scoreBucketScan (count q) (2 ^ q) k : ℤ) % 16
  toDig (decodeDiffResidue 4 (residue t) (residue (t - 1)) t)

open Classical in
private theorem scoreBucketRankDigit_val {ι : Type*} (sources : Finset ι)
    (read : ι → ℕ → Dig) {k : ℕ} (hk : 0 < k) (count : ℕ → ℕ → ℕ) (t : ℕ)
    (hcount : ∀ j ≤ t, ∀ q, 0 < q → q ≤ 2 ^ j →
      count j q = min k #{y ∈ sources | scoreWord (read y) j = q})
    (hscore : ∀ y ∈ sources, streamVal (fun j => (read y j).val) ≤ 1) :
    (scoreBucketRankDigit count k t).val =
      diffDigit (fun j => Int.ofNat (kthLargest k sources (fun y => scoreWord (read y) j))) t := by
  have hscan j (hj : j ≤ t) : scoreBucketScan (count j) (2 ^ j) k =
      kthLargest k sources (fun y => scoreWord (read y) j) := by
    let bucket q := #{y ∈ sources | scoreWord (read y) j = q}
    have hscanFrom (bound need : ℕ) (hb : bound ≤ 2 ^ j) :
        scoreBucketScan (count j) bound need =
          scoreBucketScan (fun q => min k (bucket q)) bound need := by
      induction bound generalizing need with
      | zero => rfl
      | succ n ih =>
        rw [scoreBucketScan, scoreBucketScan, hcount j hj _ (Nat.succ_pos _) hb]
        split
        · rfl
        · exact ih _ ((Nat.le_succ _).trans hb)
    rw [hscanFrom _ _ le_rfl, scoreBucketScan_min bucket k _ _ le_rfl]
    exact scoreBucketScan_eq_kthLargest sources _ hk fun _ _ => min_le_left _ _
  let N j := Int.ofNat (kthLargest k sources (fun y => scoreWord (read y) j))
  let z := kthLargest k sources (fun y => streamVal fun j => (read y j).val)
  have hnorm : |z| ≤ 1 := (abs_of_nonneg kthLargest_nonneg).trans_le
    (kthLargest_le (by norm_num) hscore)
  have hN : IsScaledApprox z N := scoreWordRank_isScaledApprox sources read hk hscore
  dsimp only [scoreBucketRankDigit]
  rw [hscan t le_rfl, hscan (t - 1) (Nat.sub_le _ _)]
  have hd := decodeDiffResidue_eq_diffDigit (q := 4) le_rfl hnorm hN t
  exact (congrArg (fun d => (toDig d).val) hd).trans
    (toDig_val (diffDigit_isSignedStream hnorm hN t))

open Classical in
/-- Counts of distinct sources, saturated at `k`, yield the exact rank stream. -/
theorem streamVal_scoreBucketRankDigit {ι : Type*} (sources : Finset ι)
    (read : ι → ℕ → Dig) {k : ℕ} (hk : 0 < k) (count : ℕ → ℕ → ℕ)
    (hcount : ∀ t q, 0 < q → q ≤ 2 ^ t →
      count t q = min k #{y ∈ sources | scoreWord (read y) t = q})
    (hscore : ∀ y ∈ sources, streamVal (fun j => (read y j).val) ≤ 1) :
    (streamVal fun t => (scoreBucketRankDigit count k t).val) =
      kthLargest k sources (fun y => streamVal fun j => (read y j).val) := by
  simp_rw [scoreBucketRankDigit_val sources read hk count _ (fun j _ => hcount j) hscore]
  apply streamVal_diffDigit
  · exact (abs_of_nonneg kthLargest_nonneg).trans_le (kthLargest_le (by norm_num) hscore)
  · exact scoreWordRank_isScaledApprox sources read hk hscore

end Cslib.SignedDigitStream
