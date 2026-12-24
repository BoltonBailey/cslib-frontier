/-
Copyright (c) 2026 Jonathan Katz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonathan Katz
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.SignedDigitStream.Elementary
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Minimum-index dyadic band multiplication of signed-digit streams

This module formalizes the minimum-index dyadic band multiplication algorithm of
[OpenAI2026LogSpace, Section 10.3, Lemma 10.4].

Grouping cross-terms `x_i y_j 2^{-(i+j)}` by `min i j` into a zero band (`min i j = 0`) and
positive dyadic bands `2 ^ k ≤ min i j < 2 ^ (k + 1)` with band-specific truncation margin
`bandMargin k = 16 + bandStart k / 4` achieves three properties simultaneously:

1. **Scaled accuracy `< 2`** (`mulApprox_isScaledApprox`): folding the retained band sums from
   `maxBand t` down to `0` by signed floor shifts approximates `2 ^ t * (streamVal x * streamVal y)`
   within `< 2`.
2. **Diagonal residue locality** (`mulResidue_eq_mulApprox_emod`): modulo `2 ^ q`, `mulApprox x y t`
   depends in band `k` only on diagonals `t - q < i + j ≤ t + bandMargin k`, propagated downward by
   exact signed floor shifts of residues (`ediv_two_pow_emod_eq`).
3. **Clock-drop latency payment** (`three_mul_bandStart_le_four_mul_drop`): for any retained pair
   `(i, j)` in a positive band `k + 1` (`D = 2 ^ k`), both indices satisfy
   `4 * j + 3 * D ≤ 4 * (t + 16)`, so `D ≤ (4 / 3) * (t - j + 16)` pays for the band circuit depth
   out of the clock drop `t - j`.

## Main definitions

* `Cslib.SignedDigitStream.mulBaseMargin`, `Cslib.SignedDigitStream.bandStart`,
  `Cslib.SignedDigitStream.bandEnd`, `Cslib.SignedDigitStream.bandIdx`,
  `Cslib.SignedDigitStream.bandMargin`, `Cslib.SignedDigitStream.maxBand`: dyadic band geometry.
* `Cslib.SignedDigitStream.bandPairs`, `Cslib.SignedDigitStream.bandSum`,
  `Cslib.SignedDigitStream.bandFold`, `Cslib.SignedDigitStream.mulApprox`: exact integer band
  recursion and scaled product approximation.
* `Cslib.SignedDigitStream.bandWindowPairs`, `Cslib.SignedDigitStream.bandWindowSum`,
  `Cslib.SignedDigitStream.bandFoldMod`, `Cslib.SignedDigitStream.mulResidue`: windowed modular
  product residue computation.

## Main results

* `Cslib.SignedDigitStream.mulApprox_isScaledApprox`: `< 2` scaled error bound for `x * y`.
* `Cslib.SignedDigitStream.mulResidue_eq_mulApprox_emod`: equivalence of the windowed residue fold
  with `mulApprox x y t % 2 ^ q`.
* `Cslib.SignedDigitStream.three_mul_bandStart_le_four_mul_drop`,
  `Cslib.SignedDigitStream.index_le_clock_add_baseMargin`: clock-drop latency inequalities.

## References

* [OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*][OpenAI2026LogSpace],
  Section 10.3, Equations (10.6)--(10.12), and Lemma 10.4 (23 September 2026, revision `7ef5c0cc`,
  not peer reviewed).
-/

public section

namespace Cslib.SignedDigitStream

open Finset

/-- Base margin `h_∘ = 16` for minimum-index dyadic band multiplication. -/
@[expose] def mulBaseMargin : ℕ := 16

/-- Lower inclusive endpoint of dyadic band `k` (`0` at `k = 0`, `2 ^ k` at `k + 1`). -/
@[expose] def bandStart : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 ^ k

/-- Upper exclusive endpoint of dyadic band `k` (`1` at `k = 0`, `2 ^ (k + 1)` at `k + 1`). -/
@[expose] def bandEnd : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 ^ (k + 1)

/-- Width `bandEnd k - bandStart k` of dyadic band `k`. -/
@[expose] def bandWidth (k : ℕ) : ℕ :=
  bandEnd k - bandStart k

/-- Unique band index `k` such that `bandStart k ≤ m < bandEnd k`. -/
@[expose] def bandIdx (m : ℕ) : ℕ :=
  if m = 0 then 0 else Nat.log 2 m + 1

/-- Band margin `h_k = h_∘ + ⌊bandStart k / 4⌋` [OpenAI2026LogSpace, Section 10.3]. -/
@[expose] def bandMargin (k : ℕ) : ℕ :=
  mulBaseMargin + bandStart k / 4

/-- Logarithmic cutoff band count above which all retained bands at clock `t` are empty. -/
@[expose] def maxBand (t : ℕ) : ℕ :=
  Nat.log 2 (t + mulBaseMargin) + 2

/-- Retained index pairs `(i, j)` in band `k` at output clock `t`. -/
@[expose] def bandPairs (t k : ℕ) : Finset (ℕ × ℕ) :=
  (range (t + bandMargin k + 1) ×ˢ range (t + bandMargin k + 1)).filter fun p =>
    bandStart k ≤ min p.1 p.2 ∧ min p.1 p.2 < bandEnd k ∧ p.1 + p.2 ≤ t + bandMargin k

/-- Exact mathematical integer sum `S_k` for band `k` at scale `2 ^ (t + bandMargin k)`
[OpenAI2026LogSpace, (10.6)]. -/
@[expose] def bandSum (x y : ℕ → ℤ) (t k : ℕ) : ℤ :=
  ∑ p ∈ bandPairs t k, x p.1 * y p.2 * (2 : ℤ) ^ (t + bandMargin k - (p.1 + p.2))

/-- Downward signed floor-shift fold across the `rem` highest active bands below `maxBand t`
[OpenAI2026LogSpace, (10.9)]. -/
@[expose] def bandFold (x y : ℕ → ℤ) (t : ℕ) : ℕ → ℤ
  | 0 => 0
  | rem + 1 =>
    let k := maxBand t - (rem + 1)
    let shift := bandMargin (k + 1) - bandMargin k
    bandSum x y t k + bandFold x y t rem / (2 : ℤ) ^ shift

/-- Scaled integer product approximation `⌊2 ^ (-h_0) F_0⌋` [OpenAI2026LogSpace, (10.9)]. -/
@[expose] def mulApprox (x y : ℕ → ℤ) (t : ℕ) : ℤ :=
  bandFold x y t (maxBand t) / (2 : ℤ) ^ mulBaseMargin

/-- Diagonal-windowed band pairs satisfying `t - q < i + j ≤ t + bandMargin k`
[OpenAI2026LogSpace, (10.10)]. -/
@[expose] def bandWindowPairs (t q k : ℕ) : Finset (ℕ × ℕ) :=
  (bandPairs t k).filter fun p => t < p.1 + p.2 + q

/-- Windowed integer sum omitting terms divisible by `2 ^ (q + bandMargin k)`. -/
@[expose] def bandWindowSum (x y : ℕ → ℤ) (t q k : ℕ) : ℤ :=
  ∑ p ∈ bandWindowPairs t q k, x p.1 * y p.2 * (2 : ℤ) ^ (t + bandMargin k - (p.1 + p.2))

/-- Modular downward band fold maintaining only the canonical `(q + bandMargin k)`-bit residue. -/
@[expose] def bandFoldMod (x y : ℕ → ℤ) (t q : ℕ) : ℕ → ℤ
  | 0 => 0
  | rem + 1 =>
    let k := maxBand t - (rem + 1)
    let shift := bandMargin (k + 1) - bandMargin k
    (bandWindowSum x y t q k + bandFoldMod x y t q rem / (2 : ℤ) ^ shift) %
      (2 : ℤ) ^ (q + bandMargin k)

/-- Mod-`2^q` residue of `mulApprox x y t` computed purely from windowed band residues. -/
@[expose] def mulResidue (x y : ℕ → ℤ) (t q : ℕ) : ℤ :=
  bandFoldMod x y t q (maxBand t) / (2 : ℤ) ^ mulBaseMargin

section BandGeometry

@[simp]
theorem bandStart_zero : bandStart 0 = 0 := rfl

@[simp]
theorem bandEnd_zero : bandEnd 0 = 1 := rfl

@[simp]
theorem bandMargin_zero : bandMargin 0 = mulBaseMargin := rfl

theorem bandStart_succ_eq_bandEnd (k : ℕ) : bandStart (k + 1) = bandEnd k := by
  cases k <;> rfl

theorem bandStart_lt_bandEnd (k : ℕ) : bandStart k < bandEnd k := by
  cases k <;> simp [bandStart, bandEnd, pow_succ]

theorem bandStart_mono : Monotone bandStart :=
  monotone_nat_of_le_succ fun k => bandStart_succ_eq_bandEnd k ▸ (bandStart_lt_bandEnd k).le

theorem bandMargin_mono : Monotone bandMargin :=
  fun _ _ hab => Nat.add_le_add_left (Nat.div_le_div_right (bandStart_mono hab)) _

theorem bandWidth_le_two_pow (k : ℕ) : bandWidth k ≤ 2 ^ k := by
  cases k <;> simp [bandWidth, bandEnd, bandStart, pow_succ]

theorem mem_band_bandIdx (m : ℕ) : bandStart (bandIdx m) ≤ m ∧ m < bandEnd (bandIdx m) := by
  rcases eq_or_ne m 0 with rfl | hm
  · decide
  · simpa only [bandIdx, hm, ite_false, bandStart, bandEnd] using
      ⟨Nat.pow_log_le_self 2 hm, Nat.lt_pow_succ_log_self one_lt_two m⟩

theorem bandIdx_eq_iff {m k : ℕ} : bandIdx m = k ↔ bandStart k ≤ m ∧ m < bandEnd k := by
  refine ⟨fun h => h ▸ mem_band_bandIdx m, fun h => ?_⟩
  have hm := mem_band_bandIdx m
  have hsep : ∀ {a b}, a < b → bandEnd a ≤ bandStart b :=
    fun h => bandStart_succ_eq_bandEnd _ ▸ bandStart_mono h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt <;> have := hsep hlt <;> omega

theorem ten_add_two_mul_le_bandMargin (k : ℕ) : 10 + 2 * k ≤ bandMargin k := by
  rcases k with _ | _ | _ | _ | n <;> try decide
  have : n < 2 ^ n := Nat.lt_two_pow_self
  simp only [bandMargin, mulBaseMargin, bandStart, pow_add]
  omega

theorem two_mul_bandStart_gt_of_maxBand_le {t k : ℕ} (hk : maxBand t ≤ k) :
    t + bandMargin k < 2 * bandStart k := by
  have := (Nat.lt_pow_succ_log_self one_lt_two (t + mulBaseMargin)).trans_le (bandStart_mono hk)
  unfold bandMargin
  omega

/-- **Clock-drop latency inequality** [OpenAI2026LogSpace, (10.12)]: for any retained pair `(i, j)`
in a positive band `k + 1` (`D = 2 ^ k`), `4 * j + 3 * D ≤ 4 * (t + mulBaseMargin)` (and
symmetrically for `i`). -/
theorem three_mul_bandStart_le_four_mul_drop {t k : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ bandPairs t (k + 1)) :
    4 * p.1 + 3 * bandStart (k + 1) ≤ 4 * (t + mulBaseMargin) ∧
      4 * p.2 + 3 * bandStart (k + 1) ≤ 4 * (t + mulBaseMargin) := by
  obtain ⟨_, hlo, _, hsum⟩ := mem_filter.mp hp
  rw [le_min_iff] at hlo
  unfold bandMargin at hsum
  omega

/-- Every retained operand index `i` or `j` across all bands `k` obeys
`i ≤ t + mulBaseMargin` and `j ≤ t + mulBaseMargin`. -/
theorem index_le_clock_add_baseMargin {t k : ℕ} {p : ℕ × ℕ} (hp : p ∈ bandPairs t k) :
    p.1 ≤ t + mulBaseMargin ∧ p.2 ≤ t + mulBaseMargin := by
  obtain ⟨_, hlo, _, hsum⟩ := mem_filter.mp hp
  rw [le_min_iff] at hlo
  unfold bandMargin at hsum
  omega

end BandGeometry

section ModularResidues

theorem bandSum_emod_eq_bandWindowSum_emod (x y : ℕ → ℤ) (t q k : ℕ) :
    bandSum x y t k % (2 : ℤ) ^ (q + bandMargin k) =
      bandWindowSum x y t q k % (2 : ℤ) ^ (q + bandMargin k) := by
  unfold bandSum bandWindowSum bandWindowPairs
  rw [← sum_filter_add_sum_filter_not (bandPairs t k) (fun p => t < p.1 + p.2 + q)]
  obtain ⟨c, hc⟩ := dvd_sum (s := (bandPairs t k).filter fun p => ¬ t < p.1 + p.2 + q)
    (f := fun p => x p.1 * y p.2 * (2 : ℤ) ^ (t + bandMargin k - (p.1 + p.2))) fun p hp => by
      have := (mem_filter.mp hp).2
      exact dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega : q + bandMargin k ≤ _)) _
  rw [hc, Int.add_mul_emod_self_left]

theorem bandFoldMod_eq_bandFold_emod (x y : ℕ → ℤ) (t q : ℕ) :
    ∀ rem ≤ maxBand t,
      bandFoldMod x y t q rem =
        bandFold x y t rem % (2 : ℤ) ^ (q + bandMargin (maxBand t - rem))
  | 0, _ => by simp [bandFoldMod, bandFold]
  | rem + 1, hrem => by
    simp only [bandFoldMod, bandFold]
    set k := maxBand t - (rem + 1)
    have ih := bandFoldMod_eq_bandFold_emod x y t q rem (by omega)
    have hmargin : (q + bandMargin k) + (bandMargin (k + 1) - bandMargin k) =
        q + bandMargin (k + 1) := by
      have : bandMargin k ≤ bandMargin (k + 1) := bandMargin_mono (Nat.le_succ k)
      omega
    rw [show maxBand t - rem = k + 1 by omega] at ih
    rw [ih, ← hmargin, ← ediv_two_pow_emod_eq, Int.add_emod,
      ← bandSum_emod_eq_bandWindowSum_emod, Int.emod_emod, ← Int.add_emod]

/-- **Windowed modular product residue theorem** [OpenAI2026LogSpace, Lemma 10.4]:
`mulResidue x y t q` computes the exact mod-`2^q` Euclidean residue of `mulApprox x y t` while
retaining only diagonals `t - q < i + j ≤ t + bandMargin k` in each band. -/
theorem mulResidue_eq_mulApprox_emod (x y : ℕ → ℤ) (t q : ℕ) :
    mulResidue x y t q = mulApprox x y t % (2 : ℤ) ^ q := by
  rw [mulResidue, mulApprox, bandFoldMod_eq_bandFold_emod x y t q (maxBand t) le_rfl,
    Nat.sub_self, bandMargin_zero, ← ediv_two_pow_emod_eq]

end ModularResidues

section ScaledAccuracy

private def retainedUnion (t K : ℕ) : Finset (ℕ × ℕ) :=
  (range K).biUnion (bandPairs t)

private theorem bandPairs_pairwiseDisjoint (t : ℕ) :
    (↑(range (maxBand t)) : Set ℕ).PairwiseDisjoint (bandPairs t) :=
  fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ hp₁ hp₂ =>
    let ⟨_, h₁, h₂, _⟩ := mem_filter.mp hp₁
    let ⟨_, h₃, h₄, _⟩ := mem_filter.mp hp₂
    hne ((bandIdx_eq_iff.mpr ⟨h₁, h₂⟩).symm.trans (bandIdx_eq_iff.mpr ⟨h₃, h₄⟩))

private theorem sum_bandPairs_real (x y : ℕ → ℤ) (t k : ℕ) :
    (bandSum x y t k : ℝ) / (2 : ℝ) ^ bandMargin k =
      ∑ p ∈ bandPairs t k,
        (2 : ℝ) ^ t * ((x p.1 : ℝ) * (y p.2 : ℝ) / (2 : ℝ) ^ (p.1 + p.2)) := by
  rw [bandSum, Int.cast_sum, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun p hp => ?_
  have hle := (mem_filter.mp hp).2.2.2
  rw [← div_eq_mul_inv]
  push_cast
  field_simp
  rw [mul_assoc ((x p.1 : ℝ) * (y p.2 : ℝ)), ← pow_add, Nat.sub_add_cancel hle, pow_add]
  ring

private theorem abs_bandFold_sub_sum_le (x y : ℕ → ℤ) (t : ℕ) :
    ∀ rem ≤ maxBand t,
      |(bandFold x y t rem : ℝ) / (2 : ℝ) ^ bandMargin (maxBand t - rem) -
          ∑ k ∈ Ico (maxBand t - rem) (maxBand t),
            (bandSum x y t k : ℝ) / (2 : ℝ) ^ bandMargin k| ≤
        ∑ k ∈ Ico (maxBand t - rem) (maxBand t), 1 / (2 : ℝ) ^ bandMargin k
  | 0, _ => by simp [bandFold]
  | rem + 1, hrem => by
    simp only [bandFold]
    set k := maxBand t - (rem + 1)
    have hk_lt : k < maxBand t := by omega
    have ih := abs_bandFold_sub_sum_le x y t rem (by omega)
    rw [show maxBand t - rem = k + 1 by omega] at ih
    set s := bandMargin (k + 1) - bandMargin k
    have hs : (2 : ℝ) ^ s * (2 : ℝ) ^ bandMargin k = (2 : ℝ) ^ bandMargin (k + 1) := by
      rw [← pow_add, add_comm, Nat.add_sub_of_le (bandMargin_mono (Nat.le_succ k))]
    have hfl := abs_ediv_sub_div_lt_one (bandFold x y t rem)
      (by positivity : (0 : ℤ) < (2 : ℤ) ^ s)
    push_cast at hfl ⊢
    rw [sum_eq_sum_Ico_succ_bot hk_lt, sum_eq_sum_Ico_succ_bot hk_lt, add_div,
      add_sub_add_left_eq_sub]
    refine (abs_sub_le _ ((bandFold x y t rem : ℝ) / (2 : ℝ) ^ bandMargin (k + 1)) _).trans
      (add_le_add ?_ ih)
    rw [← hs, ← div_div, ← sub_div, abs_div,
      abs_of_pos (pow_pos (two_pos : (0 : ℝ) < 2) (bandMargin k))]
    exact div_le_div_of_nonneg_right hfl.le (by positivity)

private theorem sum_floor_err_le (K : ℕ) :
    ∑ k ∈ range K, 1 / (2 : ℝ) ^ bandMargin k ≤ 1 / 768 := by
  calc ∑ k ∈ range K, 1 / (2 : ℝ) ^ bandMargin k
      ≤ ∑ k ∈ range K, (1 / 1024) * (1 / 4 : ℝ) ^ k := sum_le_sum fun k _ => by
        calc 1 / (2 : ℝ) ^ bandMargin k ≤ 1 / (2 : ℝ) ^ (10 + 2 * k) :=
              one_div_le_one_div_of_le (by positivity)
                (pow_le_pow_right₀ (by norm_num) (ten_add_two_mul_le_bandMargin k))
          _ = _ := by
              rw [pow_add, pow_mul, one_div_pow, one_div_mul_one_div]
              norm_num
    _ = (1 / 1024) * ∑ k ∈ range K, (1 / 4 : ℝ) ^ k := (mul_sum _ _ _).symm
    _ ≤ (1 / 1024) * (1 / (1 - (1 / 4 : ℝ))) := mul_le_mul_of_nonneg_left
        (by simpa only [Finset.range_eq_Ico, pow_zero] using
          geom_sum_Ico_le_of_lt_one (m := 0) (n := K) (by norm_num) (by norm_num)) (by norm_num)
    _ = 1 / 768 := by norm_num

private theorem sum_ray_tail_le (N r M : ℕ) :
    ∑ j ∈ (range (N + 1)).filter (fun j => M < r + j), (1 / (2 : ℝ) ^ (r + j)) ≤
      1 / (2 : ℝ) ^ M := by
  have hfilt : (range (N + 1)).filter (fun j => M < r + j) = Ico (M + 1 - r) (N + 1) := by
    ext j
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [hfilt, show ∑ j ∈ Ico (M + 1 - r) (N + 1), (1 / (2 : ℝ) ^ (r + j)) =
      (1 / 2 : ℝ) ^ r * ∑ j ∈ Ico (M + 1 - r) (N + 1), (1 / 2 : ℝ) ^ j by
    simp only [mul_sum, pow_add, one_div_pow, one_div_mul_one_div]]
  have hgeom : ∑ j ∈ Ico (M + 1 - r) (N + 1), (1 / 2 : ℝ) ^ j ≤ 2 * (1 / 2 : ℝ) ^ (M + 1 - r) :=
    (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left hgeom (by positivity)).trans ?_
  rw [mul_left_comm, ← pow_add, show (1 : ℝ) / (2 : ℝ) ^ M = 2 * (1 / 2 : ℝ) ^ (M + 1) by
    simp only [pow_succ, one_div_pow]
    ring]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by norm_num)

private theorem sum_omitted_le {x y : ℕ → ℤ} (hx : IsSignedStream x) (hy : IsSignedStream y)
    (t N : ℕ) (hN : t + bandMargin (maxBand t) ≤ N) :
    |∑ p ∈ range (N + 1) ×ˢ range (N + 1),
        (2 : ℝ) ^ t * ((x p.1 : ℝ) * (y p.2 : ℝ) / (2 : ℝ) ^ (p.1 + p.2)) -
      ∑ p ∈ retainedUnion t (maxBand t),
        (2 : ℝ) ^ t * ((x p.1 : ℝ) * (y p.2 : ℝ) / (2 : ℝ) ^ (p.1 + p.2))| ≤ 9 / 64 := by
  set Sq := range (N + 1) ×ˢ range (N + 1)
  set w : ℕ × ℕ → ℝ := fun p => 1 / (2 : ℝ) ^ (p.1 + p.2)
  set A := Sq.filter fun p => t + bandMargin (bandIdx p.1) < p.1 + p.2
  set B := Sq.filter fun p => t + bandMargin (bandIdx p.2) < p.1 + p.2
  have hret_sub : retainedUnion t (maxBand t) ⊆ Sq := fun p hp => by
    obtain ⟨k, hk, hpk⟩ := mem_biUnion.mp hp
    have := bandMargin_mono (mem_range.mp hk).le
    simp only [bandPairs, mem_filter, Sq, mem_product, mem_range] at hpk ⊢
    omega
  have hsub : Sq \ retainedUnion t (maxBand t) ⊆ A ∪ B := fun p hp => by
    have hb := mem_band_bandIdx (min p.1 p.2)
    obtain ⟨hSq, hnot⟩ := mem_sdiff.mp hp
    have hgt : t + bandMargin (bandIdx (min p.1 p.2)) < p.1 + p.2 := by
      rcases lt_or_ge (bandIdx (min p.1 p.2)) (maxBand t) with hk | hk
      · simp only [retainedUnion, bandPairs, mem_biUnion, mem_range, mem_filter,
          mem_product] at hnot
        exact lt_of_not_ge fun h => hnot ⟨_, hk, ⟨⟨by omega, by omega⟩, hb.1, hb.2, h⟩⟩
      · have := two_mul_bandStart_gt_of_maxBand_le hk
        omega
    simp only [A, B, mem_union, mem_filter]
    grind
  have hBA : ∑ p ∈ B, w p = ∑ p ∈ A, w p := by
    simp only [A, B, Sq, sum_filter, sum_product, w]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp only [add_comm]
  have hA : ∑ p ∈ A, w p ≤
      (1 / (2 : ℝ) ^ t) * ∑ r ∈ range (N + 1), 1 / (2 : ℝ) ^ bandMargin (bandIdx r) := by
    simp only [A, Sq, sum_filter, sum_product, mul_sum, one_div_mul_one_div, ← pow_add]
    refine sum_le_sum fun r _ => ?_
    rw [← sum_filter]
    exact sum_ray_tail_le N r _
  have hband : ∀ m, ∑ r ∈ range (bandStart m), 1 / (2 : ℝ) ^ bandMargin (bandIdx r) ≤
      (1 / 1024) * ∑ k ∈ range m, (1 / 2 : ℝ) ^ k := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [bandStart_succ_eq_bandEnd, Finset.range_eq_Ico,
        ← sum_Ico_consecutive _ (Nat.zero_le _) (bandStart_lt_bandEnd m).le, ← Finset.range_eq_Ico,
        sum_range_succ, mul_add]
      refine add_le_add ih ?_
      rw [sum_congr rfl fun r hr => by rw [bandIdx_eq_iff.mpr (mem_Ico.mp hr)],
        sum_const, Nat.card_Ico, nsmul_eq_mul]
      refine (mul_le_mul (mod_cast bandWidth_le_two_pow m : (bandWidth m : ℝ) ≤ (2 : ℝ) ^ m)
        (one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (ten_add_two_mul_le_bandMargin m)))
        (by positivity) (by positivity)).trans_eq ?_
      rw [pow_add, two_mul, pow_add, one_div_pow]
      field_simp
      ring
  have hsum_w : ∑ p ∈ Sq \ retainedUnion t (maxBand t), w p ≤ (1 / (2 : ℝ) ^ t) * (1 / 256) := by
    have := sum_le_sum_of_subset_of_nonneg (f := w) hsub fun _ _ _ => by positivity
    have := sum_union_inter (s₁ := A) (s₂ := B) (f := w)
    have : 0 ≤ ∑ p ∈ A ∩ B, w p := sum_nonneg fun _ _ => by positivity
    have := sum_le_sum_of_subset_of_nonneg (f := fun r => 1 / (2 : ℝ) ^ bandMargin (bandIdx r))
      (range_mono (bandStart_succ_eq_bandEnd _ ▸ (mem_band_bandIdx N).2)) fun _ _ _ => by positivity
    nlinarith [hband (bandIdx N + 1), sum_geometric_two_le (bandIdx N + 1),
      show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ t by positivity]
  rw [← sum_sdiff_eq_sub hret_sub]
  refine ((abs_sum_le_sum_abs _ _).trans <| (sum_le_sum fun p _ => ?_).trans <|
    (mul_sum _ _ ((2 : ℝ) ^ t * 36)).symm.trans_le
      (mul_le_mul_of_nonneg_left hsum_w (by positivity))).trans_eq ?_
  · rw [abs_mul, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ t),
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (p.1 + p.2)), mul_assoc, mul_one_div]
    gcongr
    exact (mul_le_mul (hx.abs_cast_le p.1) (hy.abs_cast_le p.2) (abs_nonneg _)
      (by norm_num)).trans_eq (by norm_num)
  · field_simp
    norm_num

/-- **Lemma 10.4 (scaled product approximation)** [OpenAI2026LogSpace, Lemma 10.4]: for any two
signed-digit streams `x, y`, `mulApprox x y` approximates `streamVal x * streamVal y` within
scaled error `< 2`. -/
theorem mulApprox_isScaledApprox {x y : ℕ → ℤ}
    (hx : IsSignedStream x) (hy : IsSignedStream y) :
    IsScaledApprox (streamVal x * streamVal y) (mulApprox x y) := fun t => by
  unfold mulApprox
  set K := maxBand t
  set N := t + bandMargin K + 20
  set term : ℕ × ℕ → ℝ := fun p =>
    (2 : ℝ) ^ t * ((x p.1 : ℝ) * (y p.2 : ℝ) / (2 : ℝ) ^ (p.1 + p.2))
  have hfl := abs_ediv_sub_div_lt_one (bandFold x y t K)
    (by positivity : (0 : ℤ) < (2 : ℤ) ^ mulBaseMargin)
  push_cast at hfl
  have hfold_err : |(bandFold x y t K : ℝ) / (2 : ℝ) ^ mulBaseMargin -
      ∑ p ∈ retainedUnion t K, term p| ≤ 1 / 768 := by
    have h1 := abs_bandFold_sub_sum_le x y t K le_rfl
    rw [Nat.sub_self, bandMargin_zero, ← Finset.range_eq_Ico] at h1
    rw [retainedUnion, sum_biUnion (bandPairs_pairwiseDisjoint t)]
    simpa only [sum_bandPairs_real] using h1.trans (sum_floor_err_le K)
  have hSq_eq : ∑ p ∈ range (N + 1) ×ˢ range (N + 1), term p =
      (2 : ℝ) ^ t * (streamPrefix x N * streamPrefix y N) := by
    simp only [streamPrefix, sum_mul, mul_sum, sum_product, term, pow_add, div_mul_div_comm]
    exact sum_comm
  have homit := sum_omitted_le hx hy t N (Nat.le_add_right _ 20)
  rw [hSq_eq, abs_sub_comm] at homit
  have hpre_err : |(2 : ℝ) ^ t * (streamPrefix x N * streamPrefix y N) -
      (2 : ℝ) ^ t * (streamVal x * streamVal y)| ≤ 144 / (2 : ℝ) ^ 20 := by
    have hx_pre : |streamPrefix x N| ≤ 12 :=
      (abs_streamPrefix_le hx N).trans (sub_le_self 12 (by positivity))
    have hy_val : |streamVal y| ≤ 12 := abs_streamVal_le_twelve hy
    have hx_tail : |streamPrefix x N - streamVal x| ≤ 6 / (2 : ℝ) ^ N :=
      abs_sub_comm (streamVal x) _ ▸ abs_streamVal_sub_streamPrefix_le hx N
    have hy_tail : |streamPrefix y N - streamVal y| ≤ 6 / (2 : ℝ) ^ N :=
      abs_sub_comm (streamVal y) _ ▸ abs_streamVal_sub_streamPrefix_le hy N
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ t)]
    calc (2 : ℝ) ^ t * |streamPrefix x N * streamPrefix y N - streamVal x * streamVal y|
        = (2 : ℝ) ^ t * |streamPrefix x N * (streamPrefix y N - streamVal y) +
            (streamPrefix x N - streamVal x) * streamVal y| := by ring_nf
      _ ≤ (2 : ℝ) ^ t * (12 * (6 / (2 : ℝ) ^ N) + (6 / (2 : ℝ) ^ N) * 12) := by
          gcongr
          calc _ ≤ |streamPrefix x N| * |streamPrefix y N - streamVal y| +
                  |streamPrefix x N - streamVal x| * |streamVal y| :=
                (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
            _ ≤ _ := by gcongr
      _ = 144 * ((2 : ℝ) ^ t / (2 : ℝ) ^ N) := by ring
      _ ≤ 144 * ((2 : ℝ) ^ t / ((2 : ℝ) ^ t * (2 : ℝ) ^ 20)) := by
          gcongr
          exact pow_add (2 : ℝ) t 20 ▸ pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 144 / (2 : ℝ) ^ 20 := by field_simp
  set a : ℝ := ((bandFold x y t K / (2 : ℤ) ^ mulBaseMargin : ℤ) : ℝ)
  have hnum : (1 : ℝ) + 1 / 768 + 9 / 64 + 144 / (2 : ℝ) ^ 20 < 2 := by norm_num
  linarith [abs_sub_le a ((bandFold x y t K : ℝ) / (2 : ℝ) ^ mulBaseMargin)
      (∑ p ∈ retainedUnion t K, term p),
    abs_sub_le a (∑ p ∈ retainedUnion t K, term p)
      ((2 : ℝ) ^ t * (streamPrefix x N * streamPrefix y N)),
    abs_sub_le a ((2 : ℝ) ^ t * (streamPrefix x N * streamPrefix y N))
      ((2 : ℝ) ^ t * (streamVal x * streamVal y))]

/-- The difference digits of the product approximation of two signed-digit streams with values in
`[-1, 1]` are signed digits. -/
theorem isSignedStream_diffDigit_mulApprox {x y : ℕ → ℤ} (hx : IsSignedStream x)
    (hy : IsSignedStream y) (hvx : |streamVal x| ≤ 1) (hvy : |streamVal y| ≤ 1) :
    IsSignedStream (diffDigit (mulApprox x y)) := by
  have h : |streamVal x * streamVal y| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hvx hvy (abs_nonneg _) zero_le_one).trans (by norm_num)
  exact diffDigit_isSignedStream h (mulApprox_isScaledApprox hx hy)

end ScaledAccuracy

end Cslib.SignedDigitStream
