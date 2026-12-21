/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Defs

import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/-!
# Dobrowolski–Voutier Finite Range Verification

This file defines `voutierExpr` and `dobBound` and verifies Voutier's inequality on the finite
degree range `2 ≤ m ≤ 2 ^ 188` from the Cantor–Straus inequality using a 23-interval monotonic
cover and a 54-bucket prime-product certificate checked in `ℚ`.
-/

open scoped BigOperators

namespace Cslib.ForMathlib.NumberTheory.RegulatorLowerBound

public section

/-- Voutier's height expression `(1 / 4) * (log (log d) / log d) ^ 3` in eq. (6.14) of
[AkhtariVaaler2022]. -/
@[expose] noncomputable def voutierExpr (d : ℕ) : ℝ :=
  (1 / 4 : ℝ) * (Real.log (Real.log d) / Real.log d) ^ 3

/-- Piece-wise monotonic Dobrowolski–Voutier target bound equal to `1 / (4 * exp 3)` for `m ≤ 15`
and `voutierExpr m` for `16 ≤ m`. -/
@[expose] noncomputable def dobBound (m : ℕ) : ℝ :=
  if m ≤ 15 then 1 / (4 * Real.exp 3) else voutierExpr m

private lemma voutierExpr_le_exp_bound (d : ℕ) (hd : 2 ≤ d) :
    voutierExpr d ≤ 1 / (4 * Real.exp 3) := by
  unfold voutierExpr
  by_cases hd2 : d = 2
  · subst hd2
    have hl2 : Real.log (2 : ℕ) < 1 := by
      norm_num
      linarith [Real.log_two_lt_d9]
    have hl2pos : 0 < Real.log (2 : ℕ) := Real.log_pos (by norm_num)
    have hll : Real.log (Real.log (2 : ℕ)) < 0 := Real.log_neg hl2pos hl2
    have hdiv : Real.log (Real.log (2 : ℕ)) / Real.log (2 : ℕ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hll.le hl2pos.le
    have hpow : (Real.log (Real.log (2 : ℕ)) / Real.log (2 : ℕ)) ^ 3 ≤ 0 :=
      Odd.pow_nonpos (by decide) hdiv
    have : 1 / (4 : ℝ) * (Real.log (Real.log (2 : ℕ)) / Real.log (2 : ℕ)) ^ 3 ≤ 0 := by nlinarith
    exact this.trans (by positivity)
  · have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast (by omega : 3 ≤ d)
    have hu : 1 < Real.log d :=
      lt_of_lt_of_le (by linarith [Real.log_three_gt_d9]) (Real.log_le_log (by norm_num) hd3)
    have hle : Real.log (Real.log d) / Real.log d ≤ (Real.exp 1)⁻¹ := by
      have hexp : 0 < Real.log d / Real.exp 1 := div_pos (by linarith) (Real.exp_pos 1)
      have h1 := Real.log_le_sub_one_of_pos hexp
      rw [Real.log_div (by linarith) (Real.exp_pos 1).ne', Real.log_exp] at h1
      have h2 : Real.log (Real.log d) ≤ Real.log d / Real.exp 1 := by linarith
      rw [div_le_iff₀ (by linarith), mul_comm]
      simpa [div_eq_mul_inv] using h2
    have hpow : (Real.log (Real.log d) / Real.log d) ^ 3 ≤ ((Real.exp 1)⁻¹) ^ 3 := by
      refine pow_le_pow_left₀ ?_ hle 3
      exact div_nonneg (Real.log_nonneg hu.le) (by linarith)
    calc (1 / 4 : ℝ) * (Real.log (Real.log d) / Real.log d) ^ 3
        ≤ 1 / 4 * ((Real.exp 1)⁻¹) ^ 3 := mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ = 1 / (4 * Real.exp 3) := by
          rw [inv_pow, ← Real.exp_natCast_mul]
          ring_nf

/-- For `d ≥ 2`, `voutierExpr d` is bounded by the piecewise target `dobBound d`. -/
theorem voutierExpr_le_dobBound {d : ℕ} (hd : 2 ≤ d) :
    voutierExpr d ≤ dobBound d := by
  unfold dobBound
  split_ifs
  · exact voutierExpr_le_exp_bound d hd
  · exact le_rfl

/-- `dobBound` is antitone on `ℕ`. -/
theorem dobBound_antitone {a b : ℕ} (hab : a ≤ b) :
    dobBound b ≤ dobBound a := by
  by_cases ha15 : a ≤ 15 <;> by_cases hb15 : b ≤ 15 <;>
    simp only [dobBound, ha15, hb15, ↓reduceIte]
  · exact le_rfl
  · exact voutierExpr_le_exp_bound b (by omega)
  · omega
  · have ha16 : 16 ≤ a := by omega
    have hb16 : 16 ≤ b := by omega
    have he16 : ∀ m : ℕ, 16 ≤ m → Real.exp 1 ≤ Real.log m := fun m hm => by
      have hm16 : (16 : ℝ) ≤ m := by exact_mod_cast hm
      have h16 : Real.exp 1 < Real.log (16 : ℝ) := by
        have hl16 : Real.log 16 = 4 * Real.log 2 := by
          rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
          norm_num
        linarith [Real.exp_one_lt_d9, Real.log_two_gt_d9]
      exact h16.le.trans (Real.log_le_log (by norm_num) hm16)
    have hlog_le : Real.log (a : ℝ) ≤ Real.log (b : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < a)) (by exact_mod_cast hab)
    have hanti := Real.log_div_self_antitoneOn (he16 a ha16) (he16 b hb16) hlog_le
    have hnn : 0 ≤ Real.log (Real.log (b : ℝ)) / Real.log (b : ℝ) :=
      div_nonneg (Real.log_nonneg (le_trans (by linarith [Real.exp_one_gt_d9]) (he16 b hb16)))
        (le_trans (Real.exp_pos 1).le (he16 b hb16))
    unfold voutierExpr
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hanti 3) (by norm_num)

end

section PrimeBuckets

private def small18 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

private def isPrimeFast (n : ℕ) : Bool :=
  1 < n && (n ∈ small18 || small18.all (fun p => n % p != 0))

private lemma isPrimeFast_sound {n : ℕ} (hbound : n < 67 * 67) (hf : isPrimeFast n = true) :
    n.Prime := by
  simp only [isPrimeFast, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true, bne_iff_ne, ne_eq] at hf
  rcases hf with ⟨hn1, hmem | hnodvd⟩
  · have hsmall : ∀ p ∈ small18, p.Prime := by decide
    exact hsmall n hmem
  · by_contra hnp
    have hmin_le : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hmin_lt : n.minFac < 67 := by nlinarith
    have hmin_p : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hmem : n.minFac ∈ small18 := by
      have hcov : ∀ d : ℕ, d < 67 → d.Prime → d ∈ small18 := by
        intro d hd hdp
        have hd_lt : d ∈ List.range 67 := List.mem_range.mpr hd
        have : ∀ x ∈ List.range 67, (1 < x ∧ ∀ y ∈ small18, x ≠ y → x % y ≠ 0) →
            x ∈ small18 := by decide
        by_contra hnot
        refine hnot (this d hd_lt ⟨hdp.one_lt, fun y _ hxy => ?_⟩)
        intro hdvd
        rcases (Nat.dvd_prime hdp).mp (Nat.dvd_of_mod_eq_zero hdvd) with hy1 | rfl
        · have hnot1 : (1 : ℕ) ∉ small18 := by decide
          exact hnot1 (hy1 ▸ ‹_›)
        · exact hxy rfl
      exact hcov n.minFac hmin_lt hmin_p
    exact hnodvd n.minFac hmem (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

private def primeBuckets : List (List ℕ × ℕ × ℕ) := [
  ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47], 8, 22),
  ([53], 1, 2),
  ([59, 61], 7, 2),
  ([67], 6, 0),
  ([71, 73], 10, 1),
  ([79], 6, 0),
  ([83], 4, 1),
  ([89], 4, 1),
  ([97], 4, 1),
  ([101], 2, 2),
  ([103, 107, 109, 113], 27, 0),
  ([127], 0, 3),
  ([131, 137, 139], 21, 0),
  ([149, 151, 157, 163, 167, 173], 23, 9),
  ([179, 181, 191, 193, 197, 199, 211], 9, 19),
  ([223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293], 99, 9),
  ([307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389], 36, 39),
  ([397, 401, 409, 419], 30, 2),
  ([421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503], 5, 55),
  ([509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607], 14, 53),
  ([613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683], 61, 26),
  ([691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797], 20, 53),
  ([809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887], 125, 9),
  ([907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009], 44, 45),
  ([1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091,
    1093, 1097], 74, 33),
  ([1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213], 96, 20),
  ([1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297,
    1301, 1303], 64, 39),
  ([1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429,
    1433, 1439], 45, 48),
  ([1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523,
    1531, 1543], 107, 22),
  ([1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619,
    1621, 1627], 62, 42),
  ([1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741,
    1747, 1753], 154, 3),
  ([1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871,
    1873, 1877], 123, 17),
  ([1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993,
    1997, 1999], 71, 40),
  ([2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089,
    2099, 2111], 114, 22),
  ([2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221,
    2237, 2239], 20, 63),
  ([2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339,
    2341, 2347], 56, 48),
  ([2351, 2357, 2371], 22, 5),
  ([2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459,
    2467, 2473], 20, 64),
  ([2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609,
    2617, 2621], 63, 46),
  ([2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707,
    2711, 2713], 64, 46),
  ([2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803,
    2819, 2833], 81, 39),
  ([2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939,
    2953, 2957], 133, 17),
  ([2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067,
    3079, 3083], 55, 51),
  ([3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209,
    3217, 3221], 56, 51),
  ([3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329,
    3331, 3343], 94, 35),
  ([3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461,
    3463, 3467], 111, 28),
  ([3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559,
    3571, 3581], 63, 49),
  ([3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677,
    3691, 3697], 131, 20),
  ([3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803,
    3821, 3823], 141, 16),
  ([3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923,
    3929, 3931], 151, 12),
  ([3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051,
    4057, 4073], 154, 11),
  ([4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177,
    4201, 4211], 20, 69),
  ([4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289,
    4297, 4327], 81, 43),
  ([4337], 12, 0)
]

private def checkBucket (b : List ℕ × ℕ × ℕ) : Bool :=
  !b.1.isEmpty && b.1.IsChain (· < ·) &&
    b.1.all (fun p => isPrimeFast p && p < 67 * 67) &&
    decide (2 ^ b.2.1 * 5 ^ b.2.2 ≤ b.1.prod)

private def checkBucketsChain : List (List ℕ × ℕ × ℕ) → Bool
  | [] => true
  | [_] => true
  | b₁ :: b₂ :: rest => decide (b₁.1.reverse.head! < b₂.1.head!) && checkBucketsChain (b₂ :: rest)

private lemma primeBuckets_valid :
    primeBuckets.all checkBucket = true ∧ checkBucketsChain primeBuckets = true := by
  decide

private def factBounds : List (ℕ × ℕ) := [
  (0, 0), (0, 0), (1, 0), (0, 1), (2, 1), (2, 2),
  (7, 1), (3, 4), (6, 4), (16, 1), (17, 2), (2, 10),
  (24, 2), (0, 14), (34, 1), (17, 10), (21, 10), (46, 1),
  (20, 14), (1, 24), (3, 25), (19, 20), (49, 9), (28, 20),
  (14, 28), (14, 30), (28, 26), (49, 19), (84, 6), (61, 18),
  (45, 27), (43, 30), (48, 30), (60, 27), (86, 18)
]

private lemma factBounds_valid :
    (List.range factBounds.length).all
      (fun t => decide (2 ^ (factBounds.getD t (0, 0)).1 * 5 ^ (factBounds.getD t (0, 0)).2 ≤
        Nat.factorial t)) = true := by
  decide

private lemma isChain_flatten_buckets :
    ∀ bs : List (List ℕ × ℕ × ℕ),
      bs.all (fun b => !b.1.isEmpty && b.1.IsChain (· < ·)) = true →
      checkBucketsChain bs = true →
      (bs.map Prod.fst).flatten.IsChain (· < ·) := by
  intro bs h1 h2
  induction bs with
  | nil => simp
  | cons b₁ rest ih =>
    cases rest with
    | nil =>
      simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq] at h1
      simpa using h1.1.2
    | cons b₂ rest' =>
      simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h1
      simp only [checkBucketsChain, Bool.and_eq_true, decide_eq_true_eq] at h2
      have hrest := ih (by
        simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
        exact h1.2) h2.2
      simp only [List.map_cons, List.flatten_cons] at hrest ⊢
      refine List.IsChain.append h1.1.2 hrest fun x hx y hy => ?_
      cases hb1 : b₁.1 using List.reverseRecOn with
      | nil => exact absurd (hb1 ▸ h1.1.1) (by decide)
      | append_singleton xs a =>
        cases hb2 : b₂.1 with
        | nil => exact absurd (hb2 ▸ h1.2.1.1) (by decide)
        | cons b ys =>
          simp only [hb1, List.getLast?_concat, Option.mem_def, Option.some.injEq] at hx
          simp only [hb2, List.cons_append, List.head?_cons, Option.mem_def,
            Option.some.injEq] at hy
          subst hx
          subst hy
          simpa [hb1, hb2] using h2.1

private def bucketsList (nb : ℕ) : List (List ℕ × ℕ × ℕ) := primeBuckets.take nb

private def bucketsPrimes (nb : ℕ) : Finset ℕ :=
  (((bucketsList nb).map Prod.fst).flatten).toFinset

private def bucketsCard (nb : ℕ) : ℕ :=
  ((bucketsList nb).map (fun b => b.1.length)).sum

private def bucketsSum (nb : ℕ) : ℕ :=
  ((bucketsList nb).map (fun b => b.1.sum)).sum

private def bucketsA2 (nb : ℕ) : ℕ :=
  ((bucketsList nb).map (fun b => b.2.1)).sum

private def bucketsB5 (nb : ℕ) : ℕ :=
  ((bucketsList nb).map (fun b => b.2.2)).sum

private lemma checkBucketsChain_take :
    ∀ (bs : List (List ℕ × ℕ × ℕ)) (n : ℕ),
      checkBucketsChain bs = true → checkBucketsChain (bs.take n) = true := by
  intro bs n h
  induction bs generalizing n with
  | nil => simp [checkBucketsChain]
  | cons b₁ rest ih =>
    cases n with
    | zero => simp [checkBucketsChain]
    | succ n =>
      cases rest with
      | nil => simp [checkBucketsChain]
      | cons b₂ rest' =>
        cases n with
        | zero => simp [checkBucketsChain]
        | succ n' =>
          simp only [List.take_succ_cons, checkBucketsChain, Bool.and_eq_true] at h ⊢
          exact ⟨h.1, ih (n' + 1) h.2⟩

private lemma list_sum_flatten_eq :
    ∀ bs : List (List ℕ × ℕ × ℕ),
      (bs.map Prod.fst).flatten.sum = (bs.map fun b => b.1.sum).sum := by
  intro bs
  induction bs with
  | nil => simp
  | cons b rest ih => simp [ih]

private lemma bucketsPrimes_nodup_primes {nb : ℕ}
    (hnb1 : 1 ≤ nb) (hnb2 : nb ≤ primeBuckets.length) :
    (((bucketsList nb).map Prod.fst).flatten).Nodup ∧
      (bucketsPrimes nb).Nonempty ∧
      (∀ p ∈ bucketsPrimes nb, p.Prime) := by
  have hv := primeBuckets_valid
  have htake_all : (bucketsList nb).all checkBucket = true :=
    List.all_eq_true.mpr fun b hb => List.all_eq_true.mp hv.1 b (List.mem_of_mem_take hb)
  have htake_chain : checkBucketsChain (bucketsList nb) = true :=
    checkBucketsChain_take primeBuckets nb hv.2
  have hflat_chain : (((bucketsList nb).map Prod.fst).flatten).IsChain (· < ·) := by
    refine isChain_flatten_buckets (bucketsList nb) ?_ htake_chain
    refine List.all_eq_true.mpr fun b hb => ?_
    have hcb := List.all_eq_true.mp htake_all b hb
    simp only [checkBucket, Bool.and_eq_true] at hcb
    simp only [Bool.and_eq_true]
    exact ⟨hcb.1.1.1, hcb.1.1.2⟩
  have hnodup : (((bucketsList nb).map Prod.fst).flatten).Nodup :=
    (List.isChain_iff_pairwise.mp hflat_chain).nodup
  have hprimes_flat : ∀ p ∈ ((bucketsList nb).map Prod.fst).flatten, p.Prime := by
    intro p hp
    rw [List.mem_flatten] at hp
    rcases hp with ⟨l, hl, hpl⟩
    rw [List.mem_map] at hl
    rcases hl with ⟨b, hb, rfl⟩
    have hcb := List.all_eq_true.mp htake_all b hb
    simp only [checkBucket, Bool.and_eq_true, List.all_eq_true] at hcb
    have hpf := hcb.1.2 p hpl
    simp only [decide_eq_true_eq] at hpf
    exact isPrimeFast_sound hpf.2 hpf.1
  have hne : (bucketsPrimes nb).Nonempty := by
    have hb0 : 0 < (bucketsList nb).length := by
      simp only [bucketsList, List.length_take]
      omega
    have hmem0 : (bucketsList nb)[0] ∈ bucketsList nb := List.getElem_mem hb0
    have hcb0 := List.all_eq_true.mp htake_all _ hmem0
    simp only [checkBucket, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hcb0
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hcb0.1.1.1
    exact ⟨p, List.mem_toFinset.mpr
      (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨_, hmem0, rfl⟩, hp⟩)⟩
  exact ⟨hnodup, hne, fun p hp => hprimes_flat p (List.mem_toFinset.mp hp)⟩

private lemma bucket_log_ge {b : List ℕ × ℕ × ℕ} (hcb : checkBucket b = true) :
    (b.2.1 : ℝ) * Real.log 2 + (b.2.2 : ℝ) * Real.log 5 ≤
      (b.1.map fun p : ℕ => Real.log p).sum := by
  simp only [checkBucket, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcb
  have hge : ((2 ^ b.2.1 * 5 ^ b.2.2 : ℕ) : ℝ) ≤ (b.1.prod : ℝ) := by exact_mod_cast hcb.2
  have hlog_le := Real.log_le_log (by positivity) hge
  have hleft : Real.log ((2 ^ b.2.1 * 5 ^ b.2.2 : ℕ) : ℝ) =
      (b.2.1 : ℝ) * Real.log 2 + (b.2.2 : ℝ) * Real.log 5 := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have hnz : ∀ x ∈ b.1.map (Nat.cast : ℕ → ℝ), x ≠ 0 := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    have hpf := hcb.1.2 p hp
    exact Nat.cast_ne_zero.mpr (isPrimeFast_sound hpf.2 hpf.1).ne_zero
  have hright : Real.log (b.1.prod : ℝ) = (b.1.map fun p : ℕ => Real.log p).sum := by
    rw [Nat.cast_list_prod, Real.log_list_prod hnz, List.map_map]
    rfl
  linarith

private lemma bucketsPrimes_props {nb : ℕ} (hnb1 : 1 ≤ nb) (hnb2 : nb ≤ primeBuckets.length) :
    (bucketsPrimes nb).Nonempty ∧
      (∀ p ∈ bucketsPrimes nb, p.Prime) ∧
      (bucketsPrimes nb).card = bucketsCard nb ∧
      (∑ p ∈ bucketsPrimes nb, (p : ℝ)) = bucketsSum nb ∧
      (bucketsA2 nb : ℝ) * Real.log 2 + (bucketsB5 nb : ℝ) * Real.log 5 ≤
        ∑ p ∈ bucketsPrimes nb, Real.log p := by
  obtain ⟨hnodup, hne, hprimes⟩ := bucketsPrimes_nodup_primes hnb1 hnb2
  have htake_all : (bucketsList nb).all checkBucket = true :=
    List.all_eq_true.mpr fun b hb =>
      List.all_eq_true.mp primeBuckets_valid.1 b (List.mem_of_mem_take hb)
  have hcard : (bucketsPrimes nb).card = bucketsCard nb := by
    rw [bucketsPrimes, List.toFinset_card_of_nodup hnodup, List.length_flatten, List.map_map]
    rfl
  have hsum_real : (∑ p ∈ bucketsPrimes nb, (p : ℝ)) = bucketsSum nb := by
    have hnat : (∑ p ∈ bucketsPrimes nb, p) = bucketsSum nb := by
      rw [bucketsPrimes, List.sum_toFinset _ hnodup, List.map_id']
      exact list_sum_flatten_eq (bucketsList nb)
    rw [← hnat, Nat.cast_sum]
  have hlog : (bucketsA2 nb : ℝ) * Real.log 2 + (bucketsB5 nb : ℝ) * Real.log 5 ≤
      ∑ p ∈ bucketsPrimes nb, Real.log p := by
    have hlist : ∀ bs : List (List ℕ × ℕ × ℕ), bs.all checkBucket = true →
        (((bs.map fun b => b.2.1).sum : ℕ) : ℝ) * Real.log 2 +
          (((bs.map fun b => b.2.2).sum : ℕ) : ℝ) * Real.log 5 ≤
          ((bs.map Prod.fst).flatten.map fun p : ℕ => Real.log p).sum := by
      intro bs hbs
      induction bs with
      | nil => simp
      | cons b rest ih =>
        simp only [List.all_cons, Bool.and_eq_true] at hbs
        have h1 := bucket_log_ge hbs.1
        have h2 := ih hbs.2
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, List.flatten_cons,
          List.map_append, List.sum_append] at ih ⊢
        linarith
    have hsum_right : ∑ p ∈ bucketsPrimes nb, Real.log p =
        (((bucketsList nb).map Prod.fst).flatten.map fun p : ℕ => Real.log p).sum := by
      rw [bucketsPrimes, List.sum_toFinset _ hnodup]
    rw [hsum_right]
    exact hlist (bucketsList nb) htake_all
  exact ⟨hne, hprimes, hcard, hsum_real, hlog⟩

private def factA2 (K : ℕ) : ℕ := ((factBounds.take K).map Prod.fst).sum

private def factB5 (K : ℕ) : ℕ := ((factBounds.take K).map Prod.snd).sum

private lemma factBounds_sum_log_ge :
    ∀ K ≤ factBounds.length,
      (factA2 K : ℝ) * Real.log 2 + (factB5 K : ℝ) * Real.log 5 ≤
        ∑ t ∈ Finset.range K, Real.log (Nat.factorial t : ℝ) := by
  intro K hK
  induction K with
  | zero => simp [factA2, factB5]
  | succ k ih =>
    have hk : k < factBounds.length := by omega
    have hdec := List.all_eq_true.mp factBounds_valid k (List.mem_range.mpr hk)
    simp only [decide_eq_true_eq] at hdec
    have hle : ((2 ^ (factBounds.getD k (0, 0)).1 *
        5 ^ (factBounds.getD k (0, 0)).2 : ℕ) : ℝ) ≤ (Nat.factorial k : ℝ) := by
      exact_mod_cast hdec
    have hlog := Real.log_le_log (by positivity) hle
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
    have htake : factBounds.take (k + 1) = factBounds.take k ++ [factBounds.getD k (0, 0)] := by
      have hget : factBounds.getD k (0, 0) = factBounds[k]'hk := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
      rw [hget, List.take_add_one, List.getElem?_eq_getElem hk]
      rfl
    have hA : factA2 (k + 1) = factA2 k + (factBounds.getD k (0, 0)).1 := by
      simp [factA2, htake]
    have hB : factB5 (k + 1) = factB5 k + (factBounds.getD k (0, 0)).2 := by
      simp [factB5, htake]
    rw [hA, hB, Finset.sum_range_succ]
    cast_linarith [ih (by omega)]

end PrimeBuckets

section IntervalVerification

private structure QPos where
  num : ℤ
  den : ℕ
  hden : 0 < den

private noncomputable def QPos.val (x : QPos) : ℝ := (x.num : ℝ) / (x.den : ℝ)

private def QPos.add (x y : QPos) : QPos :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den, Nat.mul_pos x.hden y.hden⟩

private def QPos.sub (x y : QPos) : QPos :=
  ⟨x.num * y.den - y.num * x.den, x.den * y.den, Nat.mul_pos x.hden y.hden⟩

private def QPos.mul (x y : QPos) : QPos :=
  ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.hden y.hden⟩

private def QPos.cube (x : QPos) : QPos :=
  ⟨x.num ^ 3, x.den ^ 3, pow_pos x.hden 3⟩

private def QPos.divPos (x y : QPos) : QPos :=
  ⟨x.num * y.den, x.den * max 1 y.num.natAbs,
    Nat.mul_pos x.hden (lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _))⟩

private def QPos.le (x y : QPos) : Bool := decide (x.num * y.den ≤ y.num * x.den)

private lemma QPos.val_add (x y : QPos) : (x.add y).val = x.val + y.val := by
  have hx : (x.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr x.hden.ne'
  have hy : (y.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr y.hden.ne'
  simp only [QPos.val, QPos.add, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  field_simp

private lemma QPos.val_sub (x y : QPos) : (x.sub y).val = x.val - y.val := by
  have hx : (x.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr x.hden.ne'
  have hy : (y.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr y.hden.ne'
  simp only [QPos.val, QPos.sub, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  field_simp

private lemma QPos.val_mul (x y : QPos) : (x.mul y).val = x.val * y.val := by
  have hx : (x.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr x.hden.ne'
  have hy : (y.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr y.hden.ne'
  simp only [QPos.val, QPos.mul, Int.cast_mul, Nat.cast_mul]
  field_simp

private lemma QPos.val_cube (x : QPos) : x.cube.val = x.val ^ 3 := by
  simp only [QPos.val, QPos.cube, Int.cast_pow, Nat.cast_pow]
  ring

private lemma QPos.val_divPos {x y : QPos} (hy : 0 < y.num) :
    (x.divPos y).val = x.val / y.val := by
  have hx : (x.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr x.hden.ne'
  have hy_d : (y.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr y.hden.ne'
  have hy_n : (y.num : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hy.ne'
  have hmax : max 1 y.num.natAbs = y.num.natAbs := max_eq_right (Int.natAbs_pos.mpr hy.ne')
  have hnat : (y.num.natAbs : ℝ) = (y.num : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hy.le]
  simp only [QPos.val, QPos.divPos, hmax, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, hnat]
  field_simp

private lemma QPos.le_sound {x y : QPos} (h : x.le y = true) : x.val ≤ y.val := by
  simp only [QPos.le, decide_eq_true_eq] at h
  have hx : (0 : ℝ) < x.den := by exact_mod_cast x.hden
  have hy : (0 : ℝ) < y.den := by exact_mod_cast y.hden
  have h' : (x.num : ℝ) * (y.den : ℝ) ≤ (y.num : ℝ) * (x.den : ℝ) := by exact_mod_cast h
  simp only [QPos.val]
  rwa [div_le_div_iff₀ hx hy]

private def d10 : ℕ := 10000000000
private def l2Lo : ℤ := 6931471803
private def l2Hi : ℤ := 6931471808
private def l5Lo : ℤ := 16094379123
private def l5Hi : ℤ := 16094379126
private def e1Lo : ℤ := 27182818283

private lemma l2_bounds : (l2Lo : ℝ) / d10 < Real.log 2 ∧ Real.log 2 < (l2Hi : ℝ) / d10 := by
  simp only [l2Lo, l2Hi, d10, Int.cast_ofNat, Nat.cast_ofNat]
  exact ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩

private lemma l5_bounds : (l5Lo : ℝ) / d10 < Real.log 5 ∧ Real.log 5 < (l5Hi : ℝ) / d10 := by
  simp only [l5Lo, l5Hi, d10, Int.cast_ofNat, Nat.cast_ofNat]
  exact ⟨by linarith [Real.log_five_gt_d9], by linarith [Real.log_five_lt_d9]⟩

private lemma e1_gt : (e1Lo : ℝ) / d10 < Real.exp 1 := by
  simp only [e1Lo, d10, Int.cast_ofNat, Nat.cast_ofNat]
  linarith [Real.exp_one_gt_d9]

private def dy5LinHi (da db : ℤ) : QPos :=
  ⟨(if 0 ≤ da then da * l2Hi else da * l2Lo) +
    (if 0 ≤ db then db * l5Hi else db * l5Lo), d10, by decide⟩

private def dy5LogHi (x : QPos) (a1 b1 a2 b2 : ℕ) : QPos :=
  let scale : QPos := ⟨(x.num * (2 ^ a2 * 5 ^ b2 : ℕ) - x.den * (2 ^ a1 * 5 ^ b1 : ℕ)),
    x.den * (2 ^ a1 * 5 ^ b1), Nat.mul_pos x.hden (Nat.mul_pos (pow_pos (by decide) _)
      (pow_pos (by decide) _))⟩
  scale.add (dy5LinHi ((a1 : ℤ) - a2) ((b1 : ℤ) - b2))

private lemma int_mul_le_signed {x : ℝ} {lo hi : ℤ} (hx : (lo : ℝ) / d10 < x ∧ x < (hi : ℝ) / d10)
    (d : ℤ) : (d : ℝ) * x ≤ ((if 0 ≤ d then d * hi else d * lo : ℤ) : ℝ) / d10 := by
  split_ifs with h
  · rw [Int.cast_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hx.2.le (by exact_mod_cast h)
  · rw [Int.cast_mul, mul_div_assoc]
    exact mul_le_mul_of_nonpos_left hx.1.le (by exact_mod_cast (not_le.mp h).le)

private lemma dy5LinHi_ge (da db : ℤ) :
    (da : ℝ) * Real.log 2 + (db : ℝ) * Real.log 5 ≤ (dy5LinHi da db).val := by
  have h1 := int_mul_le_signed l2_bounds da
  have h2 := int_mul_le_signed l5_bounds db
  simp only [QPos.val, dy5LinHi, Int.cast_add, add_div]
  linarith

private lemma log_le_dyadic5 {x : ℝ} (hx : 0 < x) (a₁ b₁ a₂ b₂ : ℕ) :
    Real.log x ≤ x * (2 ^ a₂ * 5 ^ b₂ : ℝ) / (2 ^ a₁ * 5 ^ b₁ : ℝ) - 1 +
      ((a₁ : ℝ) - a₂) * Real.log 2 + ((b₁ : ℝ) - b₂) * Real.log 5 := by
  have hq : (0 : ℝ) < 2 ^ a₁ * 5 ^ b₁ / (2 ^ a₂ * 5 ^ b₂) := by positivity
  have h1 := Real.log_le_sub_one_of_pos (div_pos hx hq)
  have hdiv_eq : x / (2 ^ a₁ * 5 ^ b₁ / (2 ^ a₂ * 5 ^ b₂)) =
      x * (2 ^ a₂ * 5 ^ b₂) / (2 ^ a₁ * 5 ^ b₁) := by field_simp
  rw [Real.log_div hx.ne' hq.ne', Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, hdiv_eq] at h1
  linarith

private lemma dy5LogHi_ge {x : ℝ} {qx : QPos} (hx : 0 < x) (hqx : x ≤ qx.val)
    (a1 b1 a2 b2 : ℕ) :
    Real.log x ≤ (dy5LogHi qx a1 b1 a2 b2).val := by
  have hqx_pos : (0 : ℝ) < qx.val := lt_of_lt_of_le hx hqx
  have h1 := Real.log_le_log hx hqx
  have h2 := log_le_dyadic5 hqx_pos a1 b1 a2 b2
  have h3 := dy5LinHi_ge ((a1 : ℤ) - a2) ((b1 : ℤ) - b2)
  have hlin : (a1 : ℝ) - a2 = ((a1 : ℤ) - a2 : ℤ) := by
    push_cast
    ring
  have hlin2 : (b1 : ℝ) - b2 = ((b1 : ℤ) - b2 : ℤ) := by
    push_cast
    ring
  have hxd : (qx.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr qx.hden.ne'
  have hpow_ne : (2 : ℝ) ^ a1 * 5 ^ b1 ≠ 0 := by positivity
  have hscale : (⟨(qx.num * (2 ^ a2 * 5 ^ b2 : ℕ) - qx.den * (2 ^ a1 * 5 ^ b1 : ℕ)),
      qx.den * (2 ^ a1 * 5 ^ b1), Nat.mul_pos qx.hden (Nat.mul_pos (pow_pos (by decide) _)
        (pow_pos (by decide) _))⟩ : QPos).val =
      qx.val * (2 ^ a2 * 5 ^ b2 : ℝ) / (2 ^ a1 * 5 ^ b1 : ℝ) - 1 := by
    simp only [QPos.val]
    push_cast
    field_simp
  simp only [dy5LogHi, QPos.val_add]
  rw [hscale]
  rw [← hlin, ← hlin2] at h3
  linarith

private structure IntervalSpec where
  ab : ℕ
  ea : ℕ
  bb : ℕ
  eb : ℕ
  K : ℕ
  nb : ℕ
  qlo : ℕ
  ua : ℕ
  va : ℕ
  qhi : ℕ
  ub : ℕ
  vb : ℕ
  ba1 : ℕ
  bb1 : ℕ
  ba2 : ℕ
  bb2 : ℕ
  ka1 : ℕ
  kb1 : ℕ
  ka2 : ℕ
  kb2 : ℕ
  la1 : ℕ
  lb1 : ℕ
  la2 : ℕ
  lb2 : ℕ

private def IntervalSpec.lo (s : IntervalSpec) : ℕ := s.ab * 2 ^ s.ea
private def IntervalSpec.hi (s : IntervalSpec) : ℕ := s.bb * 2 ^ s.eb
private def IntervalSpec.rVal (s : IntervalSpec) : ℕ := bucketsCard s.nb
private def IntervalSpec.sVal (s : IntervalSpec) : ℕ := bucketsSum s.nb

private def IntervalSpec.laLo (s : IntervalSpec) : QPos :=
  ⟨s.ea * l2Lo * max 1 s.qlo + (s.ua * l2Lo - s.va * l5Hi),
    d10 * max 1 s.qlo,
    Nat.mul_pos (by decide) (lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _))⟩

private def IntervalSpec.laHi (s : IntervalSpec) : QPos :=
  ⟨s.ea * l2Hi * max 1 s.qhi + (s.ub * l2Hi - s.vb * l5Lo),
    d10 * max 1 s.qhi,
    Nat.mul_pos (by decide) (lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _))⟩

private def IntervalSpec.llaHi (s : IntervalSpec) : QPos :=
  dy5LogHi s.laHi s.la1 s.lb1 s.la2 s.lb2

private def IntervalSpec.logbHi (s : IntervalSpec) : QPos :=
  let ebTerm : QPos := ⟨s.eb * l2Hi, d10, by decide⟩
  if s.bb = 1 then ebTerm else ebTerm.add (dy5LogHi ⟨s.bb, 1, by decide⟩ s.ba1 s.bb1 s.ba2 s.bb2)

private def IntervalSpec.logKrHi (s : IntervalSpec) : QPos :=
  dy5LogHi ⟨s.K + s.rVal, 1, by decide⟩ s.ka1 s.kb1 s.ka2 s.kb2

private def IntervalSpec.lhsLo (s : IntervalSpec) : QPos :=
  let posPart : QPos :=
    ⟨(s.K : ℤ) * ((bucketsA2 s.nb : ℤ) * l2Lo + (bucketsB5 s.nb : ℤ) * l5Lo) +
      ((factA2 s.K : ℤ) * l2Lo + (factB5 s.K : ℤ) * l5Lo), d10, by decide⟩
  let negCoeff : QPos := ⟨s.K ^ 2 + s.rVal, 2, by decide⟩
  posPart.sub (negCoeff.mul (s.logbHi.add s.logKrHi))

private def IntervalSpec.tgtHi (s : IntervalSpec) : QPos :=
  if s.lo ≤ 15 then ⟨d10 ^ 3, 4 * e1Lo.natAbs ^ 3, by decide⟩
  else (⟨1, 4, by decide⟩ : QPos).mul ((s.llaHi.divPos s.laLo).cube)

private def IntervalSpec.denom (s : IntervalSpec) : QPos :=
  ⟨(s.K + s.rVal) * (s.K + s.sVal), 1, by decide⟩

private def IntervalSpec.check (s : IntervalSpec) : Bool :=
  decide (0 < s.ab ∧ 0 < s.bb ∧ 1 ≤ s.K ∧ s.K ≤ factBounds.length ∧
    1 ≤ s.nb ∧ s.nb ≤ primeBuckets.length ∧ 0 < s.qlo ∧ 0 < s.qhi ∧
    0 ≤ s.lhsLo.num ∧
    (if s.lo ≤ 15 then s.hi ≤ 15
     else 16 ≤ s.lo ∧ 2 ^ s.ua ≤ s.ab ^ s.qlo * 5 ^ s.va ∧
       s.ab ^ s.qhi * 5 ^ s.vb ≤ 2 ^ s.ub ∧ 0 < s.laLo.num ∧ 0 ≤ s.llaHi.num)) &&
    (s.tgtHi.mul s.denom).le s.lhsLo

private def intervalSpecs : List IntervalSpec := [
  ⟨2, 0, 15, 0, 7, 1, 1, 0, 0, 1, 0, 0, 0, 9, 17, 0, 23, 0, 0, 8, 0, 0, 0, 0⟩,
  ⟨1, 4, 22, 0, 7, 2, 1, 0, 0, 1, 0, 0, 23, 0, 0, 8, 0, 8, 14, 0, 20, 0, 0, 8⟩,
  ⟨22, 0, 30, 0, 8, 3, 13, 188, 56, 12, 158, 45, 0, 9, 16, 0, 14, 0, 0, 4, 0, 2, 3, 0⟩,
  ⟨30, 0, 42, 0, 8, 3, 10, 63, 6, 12, 103, 19, 17, 0, 0, 5, 14, 0, 0, 4, 25, 0, 0, 10⟩,
  ⟨42, 0, 58, 0, 8, 4, 15, 125, 19, 7, 54, 7, 0, 9, 15, 0, 21, 0, 0, 7, 0, 9, 19, 0⟩,
  ⟨58, 0, 80, 0, 9, 5, 15, 197, 47, 7, 178, 59, 4, 1, 0, 0, 0, 9, 16, 0, 9, 0, 0, 3⟩,
  ⟨80, 0, 112, 0, 9, 6, 20, 145, 8, 20, 217, 39, 23, 0, 0, 7, 0, 3, 2, 0, 23, 0, 0, 9⟩,
  ⟨112, 0, 160, 0, 9, 7, 8, 80, 11, 19, 199, 30, 5, 1, 0, 0, 5, 0, 0, 0, 0, 7, 14, 0⟩,
  ⟨160, 0, 240, 0, 9, 8, 20, 165, 8, 20, 237, 39, 0, 9, 13, 0, 12, 0, 0, 3, 7, 0, 0, 2⟩,
  ⟨240, 0, 360, 0, 9, 9, 10, 93, 6, 12, 139, 19, 0, 8, 10, 0, 19, 0, 0, 6, 21, 0, 0, 8⟩,
  ⟨360, 0, 1, 9, 9, 10, 5, 68, 11, 11, 177, 36, 0, 0, 0, 0, 19, 0, 0, 6, 0, 8, 16, 0⟩,
  ⟨1, 9, 1, 10, 10, 11, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 0, 2, 2, 0⟩,
  ⟨1, 10, 1, 11, 10, 12, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 10, 0, 0, 2, 19, 0, 0, 7⟩,
  ⟨1, 11, 1, 13, 10, 13, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 24, 0, 0, 8, 0, 6, 11, 0⟩,
  ⟨1, 13, 1, 15, 11, 14, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 8, 0, 0, 1, 0, 10, 20, 0⟩,
  ⟨1, 15, 1, 18, 12, 15, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 9, 15, 0, 15, 0, 0, 5⟩,
  ⟨1, 18, 1, 23, 14, 16, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 7, 10, 0, 0, 2, 1, 0⟩,
  ⟨1, 23, 1, 31, 15, 18, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 8, 12, 0, 4, 0, 0, 0⟩,
  ⟨1, 31, 1, 44, 19, 21, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 10, 16, 0, 23, 0, 0, 8⟩,
  ⟨1, 44, 1, 66, 23, 26, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 24, 0, 0, 7, 0, 6, 9, 0⟩,
  ⟨1, 66, 1, 103, 30, 37, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 8, 10, 0, 0, 8, 13, 0⟩,
  ⟨1, 103, 1, 165, 35, 54, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 10, 17, 0⟩,
  ⟨1, 165, 1, 188, 31, 54, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 9, 14, 0⟩
]

private def intervalsCover (cur : ℕ) : List IntervalSpec → Bool
  | [] => false
  | [s] => decide (s.lo ≤ cur ∧ s.hi = 2 ^ 188)
  | s :: rest => decide (s.lo ≤ cur) && intervalsCover (s.hi + 1) rest

private lemma intervalSpecs_valid :
    intervalSpecs.all IntervalSpec.check = true ∧ intervalsCover 2 intervalSpecs = true := by
  decide

private lemma exists_interval_of_cover {cur m : ℕ} {specs : List IntervalSpec}
    (hc : intervalsCover cur specs = true) (hlo : cur ≤ m) (hhi : m ≤ 2 ^ 188) :
    ∃ s ∈ specs, s.lo ≤ m ∧ m ≤ s.hi := by
  induction specs generalizing cur with
  | nil => simp [intervalsCover] at hc
  | cons s rest ih =>
    cases rest with
    | nil =>
      simp only [intervalsCover, decide_eq_true_eq] at hc
      exact ⟨s, List.mem_cons_self, hc.1.trans hlo, hc.2 ▸ hhi⟩
    | cons s₂ rest' =>
      simp only [intervalsCover, Bool.and_eq_true, decide_eq_true_eq] at hc
      by_cases hm : m ≤ s.hi
      · exact ⟨s, List.mem_cons_self, hc.1.trans hlo, hm⟩
      · obtain ⟨t, ht_mem, ht_lo, ht_hi⟩ := ih hc.2 (by omega)
        exact ⟨t, List.mem_cons_of_mem _ ht_mem, ht_lo, ht_hi⟩

private lemma interval_log_lo_bounds {s : IntervalSpec}
    (hab : 0 < s.ab) (hqlo : 0 < s.qlo) (hqhi : 0 < s.qhi)
    (hlo_pow : 2 ^ s.ua ≤ s.ab ^ s.qlo * 5 ^ s.va)
    (hhi_pow : s.ab ^ s.qhi * 5 ^ s.vb ≤ 2 ^ s.ub) :
    s.laLo.val ≤ Real.log (s.lo : ℝ) ∧ Real.log (s.lo : ℝ) ≤ s.laHi.val := by
  have h2 := l2_bounds
  have h5 := l5_bounds
  have hlog_s : Real.log (s.lo : ℝ) = (s.ea : ℝ) * Real.log 2 + Real.log (s.ab : ℝ) := by
    simp only [IntervalSpec.lo, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [Real.log_mul (by exact_mod_cast hab.ne') (by positivity), Real.log_pow]
    ring
  have h_lo : s.laLo.val ≤ Real.log (s.lo : ℝ) := by
    have hpow : ((2 ^ s.ua : ℕ) : ℝ) ≤ ((s.ab ^ s.qlo * 5 ^ s.va : ℕ) : ℝ) := by
      exact_mod_cast hlo_pow
    have hlpow := Real.log_le_log (by positivity) hpow
    push_cast at hlpow
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_pow] at hlpow
    have hqlo_pos : (0 : ℝ) < s.qlo := by exact_mod_cast hqlo
    have hdiv : ((s.ua : ℝ) * Real.log 2 - (s.va : ℝ) * Real.log 5) / s.qlo ≤
        Real.log (s.ab : ℝ) := by
          rw [div_le_iff₀ hqlo_pos]
          linarith
    have hdiv_rat : ((s.ua : ℝ) * ((l2Lo : ℝ) / d10) - (s.va : ℝ) * ((l5Hi : ℝ) / d10)) /
        (s.qlo : ℝ) ≤ Real.log (s.ab : ℝ) :=
      le_trans (div_le_div_of_nonneg_right (by nlinarith) hqlo_pos.le) hdiv
    have hmax : max 1 s.qlo = s.qlo := max_eq_right hqlo
    have hval : s.laLo.val = (s.ea : ℝ) * ((l2Lo : ℝ) / d10) +
        ((s.ua : ℝ) * ((l2Lo : ℝ) / d10) - (s.va : ℝ) * ((l5Hi : ℝ) / d10)) / (s.qlo : ℝ) := by
      have hd : (d10 : ℝ) ≠ 0 := by simp [d10]
      simp only [QPos.val, IntervalSpec.laLo, hmax, Int.cast_add, Int.cast_sub, Int.cast_mul,
        Int.cast_natCast, Nat.cast_mul]
      field_simp [hqlo_pos.ne']
    rw [hval, hlog_s]
    nlinarith
  have h_hi : Real.log (s.lo : ℝ) ≤ s.laHi.val := by
    have hpow : ((s.ab ^ s.qhi * 5 ^ s.vb : ℕ) : ℝ) ≤ ((2 ^ s.ub : ℕ) : ℝ) := by
      exact_mod_cast hhi_pow
    have hlpow := Real.log_le_log (by positivity) hpow
    push_cast at hlpow
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_pow] at hlpow
    have hqhi_pos : (0 : ℝ) < s.qhi := by exact_mod_cast hqhi
    have hdiv : Real.log (s.ab : ℝ) ≤
        ((s.ub : ℝ) * Real.log 2 - (s.vb : ℝ) * Real.log 5) / s.qhi := by
      rw [le_div_iff₀ hqhi_pos]
      linarith
    have hdiv_rat : Real.log (s.ab : ℝ) ≤
        ((s.ub : ℝ) * ((l2Hi : ℝ) / d10) - (s.vb : ℝ) * ((l5Lo : ℝ) / d10)) / (s.qhi : ℝ) :=
      le_trans hdiv (div_le_div_of_nonneg_right (by nlinarith) hqhi_pos.le)
    have hmax : max 1 s.qhi = s.qhi := max_eq_right hqhi
    have hval : s.laHi.val = (s.ea : ℝ) * ((l2Hi : ℝ) / d10) +
        ((s.ub : ℝ) * ((l2Hi : ℝ) / d10) - (s.vb : ℝ) * ((l5Lo : ℝ) / d10)) / (s.qhi : ℝ) := by
      have hd : (d10 : ℝ) ≠ 0 := by simp [d10]
      simp only [QPos.val, IntervalSpec.laHi, hmax, Int.cast_add, Int.cast_sub, Int.cast_mul,
        Int.cast_natCast, Nat.cast_mul]
      field_simp [hqhi_pos.ne']
    rw [hval, hlog_s]
    nlinarith
  exact ⟨h_lo, h_hi⟩

private lemma interval_tgt_le {s : IntervalSpec} {m : ℕ} (hs : s.check = true)
    (hm_lo : s.lo ≤ m) (hm_hi : m ≤ s.hi) :
    dobBound m ≤ s.tgtHi.val := by
  simp only [IntervalSpec.check, Bool.and_eq_true, decide_eq_true_eq] at hs
  rcases hs with ⟨⟨hab, _, _, _, _, _, hqlo, hqhi, _, hcase⟩, _⟩
  by_cases h15 : s.lo ≤ 15
  · simp only [h15, ↓reduceIte] at hcase
    have hm15 : m ≤ 15 := hm_hi.trans hcase
    simp only [dobBound, hm15, ↓reduceIte, IntervalSpec.tgtHi, h15]
    have he1 := e1_gt
    have he3 : ((e1Lo : ℝ) / d10) ^ 3 ≤ Real.exp 3 := by
      have h3 : ((e1Lo : ℝ) / d10) ^ 3 ≤ (Real.exp 1) ^ 3 :=
        pow_le_pow_left₀ (by simp only [e1Lo, d10]; positivity) he1.le 3
      rw [← Real.exp_natCast_mul] at h3
      simpa using h3
    have hval : (⟨d10 ^ 3, 4 * e1Lo.natAbs ^ 3, by decide⟩ : QPos).val =
        1 / (4 * ((e1Lo : ℝ) / d10) ^ 3) := by
      have he_eq : (e1Lo.natAbs : ℝ) = (e1Lo : ℝ) := by simp [e1Lo]
      simp only [QPos.val, Int.cast_pow, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_ofNat, he_eq]
      have hd : (d10 : ℝ) ≠ 0 := by simp [d10]
      have he : (e1Lo : ℝ) ≠ 0 := by simp [e1Lo]
      field_simp
    rw [hval]
    have hpos : (0 : ℝ) < 4 * ((e1Lo : ℝ) / d10) ^ 3 := by simp [e1Lo, d10]
    exact one_div_le_one_div_of_le hpos (by linarith)
  · simp only [h15, ↓reduceIte] at hcase
    rcases hcase with ⟨hs16, hlo_pow, hhi_pow, hlaLo_pos, hllaHi_nn⟩
    have hm16 : 16 ≤ m := hs16.trans hm_lo
    have hanti := dobBound_antitone hm_lo
    have hlo_eq : dobBound s.lo = voutierExpr s.lo := by simp [dobBound, h15]
    obtain ⟨hlog_lo, hlog_hi⟩ := interval_log_lo_bounds hab hqlo hqhi hlo_pow hhi_pow
    have hs_log1 : 1 < Real.log (s.lo : ℝ) := by
      have h8 : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
        norm_num
      have h16 : (8 : ℝ) < s.lo := by exact_mod_cast (by omega : 8 < s.lo)
      linarith [Real.log_lt_log (by norm_num) h16, Real.log_two_gt_d9]
    have hll_pos : 0 < Real.log (Real.log (s.lo : ℝ)) := Real.log_pos hs_log1
    have hll_hi : Real.log (Real.log (s.lo : ℝ)) ≤ s.llaHi.val :=
      dy5LogHi_ge (by linarith) hlog_hi s.la1 s.lb1 s.la2 s.lb2
    have hlaLo_r : (0 : ℝ) < s.laLo.val :=
      div_pos (by exact_mod_cast hlaLo_pos) (by exact_mod_cast s.laLo.hden)
    have hllaHi_r : 0 ≤ s.llaHi.val :=
      div_nonneg (by exact_mod_cast hllaHi_nn) (Nat.cast_nonneg _)
    have hquot : Real.log (Real.log (s.lo : ℝ)) / Real.log (s.lo : ℝ) ≤
        s.llaHi.val / s.laLo.val :=
      div_le_div₀ hllaHi_r hll_hi hlaLo_r hlog_lo
    have hpow3 : (Real.log (Real.log (s.lo : ℝ)) / Real.log (s.lo : ℝ)) ^ 3 ≤
        (s.llaHi.val / s.laLo.val) ^ 3 :=
      pow_le_pow_left₀ (div_nonneg hll_pos.le (by linarith)) hquot 3
    have hv_le : voutierExpr s.lo ≤ s.tgtHi.val := by
      simp only [voutierExpr, IntervalSpec.tgtHi, h15, ↓reduceIte, QPos.val_mul, QPos.val_cube,
        QPos.val_divPos hlaLo_pos]
      have h14 : (⟨1, 4, by decide⟩ : QPos).val = (1 / 4 : ℝ) := by simp [QPos.val]
      rw [h14]
      nlinarith
    exact hanti.trans (hlo_eq ▸ hv_le)

private lemma interval_lhs_ge {s : IntervalSpec} {m : ℕ} (hs : s.check = true)
    (hm_lo : s.lo ≤ m) (hm_hi : m ≤ s.hi) :
    s.lhsLo.val ≤ (s.K : ℝ) * ∑ p ∈ bucketsPrimes s.nb, Real.log p +
      ∑ t ∈ Finset.range s.K, Real.log (Nat.factorial t : ℝ) -
      (1 / 2 : ℝ) * ((s.K : ℝ) ^ 2 + (bucketsPrimes s.nb).card) *
        Real.log ((m : ℝ) * ((s.K : ℝ) + (bucketsPrimes s.nb).card)) := by
  simp only [IntervalSpec.check, Bool.and_eq_true, decide_eq_true_eq] at hs
  rcases hs with ⟨⟨hab, hbb, hK1, hK2, hnb1, hnb2, _⟩, _⟩
  obtain ⟨_, _, hcard, _, hlog_p⟩ := bucketsPrimes_props hnb1 hnb2
  have hlog_f := factBounds_sum_log_ge s.K hK2
  have h2 := l2_bounds
  have h5 := l5_bounds
  have hm_pos : (0 : ℝ) < m := by
    have : 0 < s.lo := Nat.mul_pos hab (pow_pos (by decide) _)
    exact_mod_cast (lt_of_lt_of_le this hm_lo)
  have hKr_pos : (0 : ℝ) < (s.K : ℝ) + s.rVal := by
    have : 0 < s.K := hK1
    positivity
  have hlog_m : Real.log (m : ℝ) ≤ s.logbHi.val := by
    have hm_le : (m : ℝ) ≤ (s.hi : ℝ) := by exact_mod_cast hm_hi
    have h1 := Real.log_le_log hm_pos hm_le
    have hhi_eq : Real.log (s.hi : ℝ) = (s.eb : ℝ) * Real.log 2 + Real.log (s.bb : ℝ) := by
      simp only [IntervalSpec.hi, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [Real.log_mul (by exact_mod_cast hbb.ne') (by positivity), Real.log_pow]
      ring
    have heb_eq : (⟨s.eb * l2Hi, d10, by decide⟩ : QPos).val =
        (s.eb : ℝ) * ((l2Hi : ℝ) / d10) := by
      simp only [QPos.val, Int.cast_mul, Int.cast_natCast]
      ring
    simp only [IntervalSpec.logbHi]
    split_ifs with hbb1
    · rw [hbb1, Nat.cast_one, Real.log_one, add_zero] at hhi_eq
      rw [heb_eq]
      nlinarith
    · have hd := dy5LogHi_ge (by exact_mod_cast hbb : (0 : ℝ) < (s.bb : ℝ))
        (by simp [QPos.val] : (s.bb : ℝ) ≤ (⟨s.bb, 1, by decide⟩ : QPos).val)
        s.ba1 s.bb1 s.ba2 s.bb2
      rw [QPos.val_add, heb_eq]
      nlinarith
  have hlog_Kr : Real.log ((s.K : ℝ) + s.rVal) ≤ s.logKrHi.val := by
    have hqkr : (s.K : ℝ) + s.rVal ≤ (⟨s.K + s.rVal, 1, by decide⟩ : QPos).val := by
      simp [QPos.val]
    exact dy5LogHi_ge hKr_pos hqkr s.ka1 s.kb1 s.ka2 s.kb2
  have hlog_prod : Real.log ((m : ℝ) * ((s.K : ℝ) + (bucketsPrimes s.nb).card)) ≤
      s.logbHi.val + s.logKrHi.val := by
    have hr_eq : ((bucketsPrimes s.nb).card : ℝ) = s.rVal := by
      rw [hcard]
      rfl
    rw [hr_eq, Real.log_mul hm_pos.ne' hKr_pos.ne']
    linarith
  have hpos_val : (⟨(s.K : ℤ) * ((bucketsA2 s.nb : ℤ) * l2Lo + (bucketsB5 s.nb : ℤ) * l5Lo) +
      ((factA2 s.K : ℤ) * l2Lo + (factB5 s.K : ℤ) * l5Lo), d10, by decide⟩ : QPos).val =
      (s.K : ℝ) * ((bucketsA2 s.nb : ℝ) * ((l2Lo : ℝ) / d10) +
        (bucketsB5 s.nb : ℝ) * ((l5Lo : ℝ) / d10)) +
      ((factA2 s.K : ℝ) * ((l2Lo : ℝ) / d10) + (factB5 s.K : ℝ) * ((l5Lo : ℝ) / d10)) := by
    simp only [QPos.val, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    ring
  have hneg_val : (⟨s.K ^ 2 + s.rVal, 2, by decide⟩ : QPos).val =
      (1 / 2 : ℝ) * ((s.K : ℝ) ^ 2 + s.rVal) := by
    simp only [QPos.val, Nat.cast_ofNat]
    push_cast
    ring
  simp only [IntervalSpec.lhsLo, QPos.val_sub, QPos.val_mul, QPos.val_add]
  rw [hpos_val, hneg_val]
  have hKr_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) * ((s.K : ℝ) ^ 2 + (bucketsCard s.nb : ℝ)) := by positivity
  have hprod_le := mul_le_mul_of_nonneg_left hlog_prod hKr_nn
  have hp_le : ((bucketsA2 s.nb : ℝ) * ((l2Lo : ℝ) / d10) +
      (bucketsB5 s.nb : ℝ) * ((l5Lo : ℝ) / d10)) ≤
      ∑ p ∈ bucketsPrimes s.nb, Real.log p := le_trans (by nlinarith) hlog_p
  have hf_le : ((factA2 s.K : ℝ) * ((l2Lo : ℝ) / d10) +
      (factB5 s.K : ℝ) * ((l5Lo : ℝ) / d10)) ≤
      ∑ t ∈ Finset.range s.K, Real.log (Nat.factorial t : ℝ) := le_trans (by nlinarith) hlog_f
  have hK_nn : (0 : ℝ) ≤ s.K := Nat.cast_nonneg _
  have hr_eq : ((bucketsPrimes s.nb).card : ℝ) = bucketsCard s.nb := by exact_mod_cast hcard
  rw [hr_eq] at hprod_le
  have hr_def : (s.rVal : ℝ) = bucketsCard s.nb := rfl
  rw [hr_def, ← hr_eq]
  nlinarith [mul_le_mul_of_nonneg_left hp_le hK_nn]

private lemma intervalSpec_sound {s : IntervalSpec} {m : ℕ} {h : ℝ}
    (hs : s.check = true) (hm_lo : s.lo ≤ m) (hm_hi : m ≤ s.hi)
    (hCS : ∀ (K : ℕ) (ps : Finset ℕ), 1 ≤ K → ps.Nonempty → (∀ p ∈ ps, p.Prime) →
      (K : ℝ) * ∑ p ∈ ps, Real.log p + ∑ t ∈ Finset.range K, Real.log (Nat.factorial t : ℝ) -
        (1 / 2 : ℝ) * ((K : ℝ) ^ 2 + ps.card) * Real.log (m * ((K : ℝ) + ps.card)) ≤
        (m : ℝ) * ((K : ℝ) + ps.card) * ((K : ℝ) + ∑ p ∈ ps, (p : ℝ)) * h) :
    dobBound m ≤ m * h := by
  have hs' := hs
  simp only [IntervalSpec.check, Bool.and_eq_true, decide_eq_true_eq] at hs'
  rcases hs' with ⟨⟨_, _, hK1, _, hnb1, hnb2, _⟩, hmain⟩
  obtain ⟨hne, hprimes, hcard, hsum_p, _⟩ := bucketsPrimes_props hnb1 hnb2
  have hcs_s := hCS s.K (bucketsPrimes s.nb) hK1 hne hprimes
  have hlhs := interval_lhs_ge hs hm_lo hm_hi
  have htgt := interval_tgt_le hs hm_lo hm_hi
  have hden_eq : ((s.K : ℝ) + (bucketsPrimes s.nb).card) *
      ((s.K : ℝ) + ∑ p ∈ bucketsPrimes s.nb, (p : ℝ)) = s.denom.val := by
    rw [hcard, hsum_p]
    simp only [IntervalSpec.denom, IntervalSpec.rVal, IntervalSpec.sVal, QPos.val, Nat.cast_one,
      div_one]
    push_cast
    rfl
  have hden_pos : (0 : ℝ) < s.denom.val := by
    have hK_pos : (0 : ℝ) < (s.K : ℝ) := by exact_mod_cast hK1
    rw [← hden_eq]
    positivity
  have hmain_r : s.tgtHi.val * s.denom.val ≤ s.lhsLo.val := by
    simpa [QPos.val_mul] using QPos.le_sound hmain
  have hstep : dobBound m * s.denom.val ≤ (m : ℝ) * h * s.denom.val := by
    calc dobBound m * s.denom.val
        ≤ s.tgtHi.val * s.denom.val := mul_le_mul_of_nonneg_right htgt hden_pos.le
      _ ≤ s.lhsLo.val := hmain_r
      _ ≤ (m : ℝ) * ((s.K : ℝ) + (bucketsPrimes s.nb).card) *
            ((s.K : ℝ) + ∑ p ∈ bucketsPrimes s.nb, (p : ℝ)) * h := hlhs.trans hcs_s
      _ = (m : ℝ) * h * s.denom.val := by
        rw [← hden_eq]
        ring
  exact le_of_mul_le_mul_right hstep hden_pos

end IntervalVerification

public section

/-- For every integer degree `2 ≤ m ≤ 2 ^ 188`, the Cantor–Straus lower bound implies
`dobBound m ≤ m * h`. -/
theorem finite_voutier_of_cantorStraus {m : ℕ} {h : ℝ} (hm2 : 2 ≤ m) (hm_le : m ≤ 2 ^ 188)
    (hCS : ∀ (K : ℕ) (ps : Finset ℕ), 1 ≤ K → ps.Nonempty → (∀ p ∈ ps, p.Prime) →
      (K : ℝ) * ∑ p ∈ ps, Real.log p + ∑ t ∈ Finset.range K, Real.log (Nat.factorial t : ℝ) -
        (1 / 2 : ℝ) * ((K : ℝ) ^ 2 + ps.card) * Real.log (m * ((K : ℝ) + ps.card)) ≤
        (m : ℝ) * ((K : ℝ) + ps.card) * ((K : ℝ) + ∑ p ∈ ps, (p : ℝ)) * h) :
    dobBound m ≤ m * h := by
  have hv := intervalSpecs_valid
  obtain ⟨s, hs_mem, hs_lo, hs_hi⟩ := exists_interval_of_cover hv.2 hm2 hm_le
  exact intervalSpec_sound (List.all_eq_true.mp hv.1 s hs_mem) hs_lo hs_hi hCS

end

end Cslib.ForMathlib.NumberTheory.RegulatorLowerBound
