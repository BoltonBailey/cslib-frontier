/-
Copyright (c) 2026 Jonathan Katz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonathan Katz
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.SignedDigitStream.Basic
public import CslibFrontier.Foundations.Data.Finset.KthLargest

/-!
# Elementary stream operations, finite-state prefix comparisons, ranks, and buffered tests

This module formalizes the deterministic scaled integer approximations and low-residue window
identities for the elementary signed-digit stream operations of
[OpenAI2026LogSpace, Sections 10.2 and 10.5, Lemmas 10.3, 10.6, 10.7, and 10.8]:

1. **Public rational streams** (`ratApprox`, `ratStream`): exact integer floor approximations
   `⌊2 ^ t * r⌋` for rational constants `r : ℚ`.
2. **Low-residue locality** (`windowPrefix`, `intPrefix_emod_eq_windowPrefix_emod`): modulo
   `2 ^ W`, `intPrefix x K` depends only on the `W` digits in `Ico (K + 1 - W) (K + 1)`.
3. **27-state prefix comparison automaton** (`cmpStep`, `cmpPrefix`): scanning from place `0` to
   `K` with state clamped to `[-13, 13]` decides the exact order of `streamPrefix x K` and
   `streamPrefix y K`.
4. **Elementary operations** (`pairAvgApprox`, `maxApprox`, `minApprox`, `shiftClipApprox`):
   pair averages `(x + y) / 2`, maxima, minima, and arbitrary `2 ^ v` shifts clipped to `[-1, 1]`.
5. **Zero-padded detector ranks** (`zeroPaddedRankApprox`): `Finset.kthLargest` over stream
   prefixes at `t + 4` (which inserts `0` so negative order statistics clamp up to `0`, matching
   the detector rank of Sections 4.2 and 8.2 rather than the general signed order statistic of
   Lemma 10.6), with error `< 2` by `Finset.abs_kthLargest_sub_kthLargest_le`.
6. **Buffered margin tests** (`cmpBuffered`, `bufferedTest`): 63-state finite-precision test
   accepting all `s > 2 u` and rejecting all `s ≤ u` when `u ≥ ρ ≥ 2 ^ (-R)`.

## Main definitions

* `Cslib.SignedDigitStream.ratApprox`, `Cslib.SignedDigitStream.ratStream`: rational streams.
* `Cslib.SignedDigitStream.windowPrefix`: bounded-window suffix of `intPrefix`.
* `Cslib.SignedDigitStream.cmpStep`, `Cslib.SignedDigitStream.cmpPrefix`: `[-13, 13]` prefix
  comparator.
* `Cslib.SignedDigitStream.pairAvgApprox`, `Cslib.SignedDigitStream.maxApprox`,
  `Cslib.SignedDigitStream.minApprox`, `Cslib.SignedDigitStream.shiftClipApprox`: scaled integer
  approximations for elementary operations and shifts with clipping.
* `Cslib.SignedDigitStream.zeroPaddedRankApprox`: scaled integer approximation for the zero-padded
  detector rank `Finset.kthLargest`.
* `Cslib.SignedDigitStream.cmpBuffered`, `Cslib.SignedDigitStream.bufferedTest`: fixed-precision
  buffered margin test.

## Main results

* `Cslib.SignedDigitStream.abs_streamVal_ratStream_le`,
  `Cslib.SignedDigitStream.abs_natCast_div_le_one`: rational streams of constants in `[-1, 1]`,
  such as `p / q` with `p ≤ q`, have values in `[-1, 1]`.
* `Cslib.SignedDigitStream.intPrefix_emod_eq_windowPrefix_emod`: low-residue locality.
* `Cslib.SignedDigitStream.cmpPrefix_eq_clamp_sub`, `Cslib.SignedDigitStream.cmpPrefix_pos_iff`:
  exactness of the 27-state prefix comparison automaton.
* `Cslib.SignedDigitStream.pairAvgApprox_isScaledApprox`,
  `Cslib.SignedDigitStream.maxApprox_isScaledApprox`,
  `Cslib.SignedDigitStream.minApprox_isScaledApprox`,
  `Cslib.SignedDigitStream.shiftClipApprox_isScaledApprox`,
  `Cslib.SignedDigitStream.zeroPaddedRankApprox_isScaledApprox`: `< 2` scaled approximation
  bounds.
* `Cslib.SignedDigitStream.isSignedStream_diffDigit_pairAvgApprox`: the average of two normalized
  streams has signed difference digits.
* `Cslib.SignedDigitStream.bufferedTest_eq_true_of_two_mul_lt`,
  `Cslib.SignedDigitStream.bufferedTest_eq_false_of_le`: soundness of buffered margin tests.

## References

* [OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*][OpenAI2026LogSpace],
  Sections 10.2 and 10.5, Lemmas 10.3 and 10.6--10.8 (23 September 2026, revision `7ef5c0cc`,
  not peer reviewed).
-/

public section

namespace Cslib.SignedDigitStream

open Finset

/-- Euclidean floor quotient `A / M` approximates the real quotient `(A : ℝ) / M` within `< 1`. -/
theorem abs_ediv_sub_div_lt_one (A : ℤ) {M : ℤ} (hM : 0 < M) :
    |((A / M : ℤ) : ℝ) - (A : ℝ) / (M : ℝ)| < 1 := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hrem : (A : ℝ) = M * ((A / M : ℤ) : ℝ) + ((A % M : ℤ) : ℝ) :=
    mod_cast (Int.mul_ediv_add_emod A M).symm
  rw [hrem, add_div, mul_div_cancel_left₀ _ hM'.ne', sub_add_cancel_left, abs_neg, abs_div,
    abs_of_nonneg (by exact_mod_cast Int.emod_nonneg A hM.ne'), abs_of_pos hM', div_lt_one hM']
  exact_mod_cast Int.emod_lt_of_pos A hM

/-- Closing step of the scaled floor-quotient approximations: if `A / M = 2 ^ t * P` over `ℝ` and
`2 ^ t * P` is within `3 / 8` of `2 ^ t * Z`, then the floor quotient `A / M` is within scaled
error `< 2` of `2 ^ t * Z`. -/
private theorem abs_ediv_sub_lt_two_of_scaled (A : ℤ) {M : ℕ} (hM : 0 < M) {t : ℕ} {P Z : ℝ}
    (hA : (A : ℝ) / M = (2 : ℝ) ^ t * P)
    (herr : |(2 : ℝ) ^ t * P - (2 : ℝ) ^ t * Z| ≤ 3 / 8) :
    |((A / M : ℤ) : ℝ) - (2 : ℝ) ^ t * Z| < 2 := by
  have hfl := abs_ediv_sub_div_lt_one A (Int.natCast_pos.mpr hM)
  rw [Int.cast_natCast, hA] at hfl
  linarith [abs_sub_le ((A / M : ℤ) : ℝ) ((2 : ℝ) ^ t * P) ((2 : ℝ) ^ t * Z)]

/-- Scaled error of the prefix approximations at `K = t + 4`: if `|P - Z| ≤ 6 / 2 ^ (t + 4)`, then
`2 ^ t * P` is within `3 / 8` of `2 ^ t * Z`. -/
private theorem abs_two_pow_mul_sub_le_of_prefix {t : ℕ} {P Z : ℝ}
    (h : |P - Z| ≤ 6 / (2 : ℝ) ^ (t + 4)) :
    |(2 : ℝ) ^ t * P - (2 : ℝ) ^ t * Z| ≤ 3 / 8 := by
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ t)]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  rw [pow_add, ← mul_div_assoc, mul_div_mul_left _ _ (by positivity)]
  norm_num

/-- Rescaling by `16 = 2 ^ 4`: `a / 16 = 2 ^ t * (a / 2 ^ (t + 4))`. -/
private theorem div_sixteen_eq (a : ℝ) (t : ℕ) :
    a / 16 = (2 : ℝ) ^ t * (a / (2 : ℝ) ^ (t + 4)) := by
  rw [pow_add, ← mul_div_assoc, mul_div_mul_left _ _ (by positivity)]
  norm_num

section RationalStreams

/-- Exact integer floor approximation `(2 ^ t * r.num) / r.den` for a rational constant `r`. -/
@[expose] def ratApprox (r : ℚ) (t : ℕ) : ℤ :=
  ⌊(2 : ℚ) ^ t * r⌋

/-- Computable signed-digit stream representing a rational constant `r ∈ [-1, 1]`. -/
@[expose] def ratStream (r : ℚ) : ℕ → ℤ :=
  diffDigit (ratApprox r)

theorem ratApprox_eq_ediv (r : ℚ) (t : ℕ) :
    ratApprox r t = ((2 : ℤ) ^ t * r.num) / (r.den : ℤ) := by
  rw [ratApprox, ← Rat.floor_intCast_div_natCast, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    mul_div_assoc, Rat.num_div_den]

theorem ratApprox_isScaledApprox (r : ℚ) : IsScaledApprox (r : ℝ) (ratApprox r) := fun t => by
  rw [ratApprox, abs_lt]
  have hle : ((⌊(2 : ℚ) ^ t * r⌋ : ℤ) : ℝ) ≤ (2 : ℝ) ^ t * r := by
    exact_mod_cast Int.floor_le ((2 : ℚ) ^ t * r)
  have hlt : (2 : ℝ) ^ t * r < ((⌊(2 : ℚ) ^ t * r⌋ : ℤ) : ℝ) + 1 := by
    exact_mod_cast Int.lt_floor_add_one ((2 : ℚ) ^ t * r)
  exact ⟨by linarith, by linarith⟩

theorem ratStream_isSignedStream {r : ℚ} (hr : |r| ≤ 1) : IsSignedStream (ratStream r) :=
  diffDigit_isSignedStream (mod_cast hr) (ratApprox_isScaledApprox r)

theorem streamVal_ratStream {r : ℚ} (hr : |r| ≤ 1) : streamVal (ratStream r) = (r : ℝ) :=
  streamVal_diffDigit (mod_cast hr) (ratApprox_isScaledApprox r)

/-- The stream of a rational constant in `[-1, 1]` has a value in `[-1, 1]`. -/
theorem abs_streamVal_ratStream_le {r : ℚ} (hr : |r| ≤ 1) : |streamVal (ratStream r)| ≤ 1 := by
  rw [streamVal_ratStream hr]
  exact_mod_cast hr

/-- A quotient `p / q` of natural numbers with `p ≤ q` is in `[-1, 1]` (also for `q = 0`). -/
theorem abs_natCast_div_le_one {p q : ℕ} (hpq : p ≤ q) : |((p : ℚ) / (q : ℕ))| ≤ 1 := by
  rw [abs_of_nonneg (by positivity)]
  exact div_le_one_of_le₀ (by exact_mod_cast hpq) (Nat.cast_nonneg q)

end RationalStreams

section ResidueWindow

/-- Windowed integer prefix summing only digits `j ∈ Ico lo (K + 1)` at scale `2 ^ K`. -/
@[expose] def windowPrefix (x : ℕ → ℤ) (lo K : ℕ) : ℤ :=
  ∑ j ∈ Ico lo (K + 1), x j * (2 : ℤ) ^ (K - j)

/-- **Low-residue locality** [OpenAI2026LogSpace, Lemma 10.3]: modulo `2 ^ W`, `intPrefix x K`
depends only on the at most `W` digits in `Ico (K + 1 - W) (K + 1)`. -/
theorem intPrefix_emod_eq_windowPrefix_emod (x : ℕ → ℤ) (K W : ℕ) :
    intPrefix x K % (2 : ℤ) ^ W = windowPrefix x (K + 1 - W) K % (2 : ℤ) ^ W := by
  rw [intPrefix, windowPrefix, Finset.range_eq_Ico,
    ← sum_Ico_consecutive _ (Nat.zero_le _) (Nat.sub_le (K + 1) W)]
  obtain ⟨c, hc⟩ := dvd_sum (s := Ico 0 (K + 1 - W)) (f := fun j => x j * (2 : ℤ) ^ (K - j))
    fun j hj => by
      have := (mem_Ico.mp hj).2
      exact dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega : W ≤ K - j)) (x j)
  rw [hc, Int.mul_add_emod_self_left]

end ResidueWindow

section PrefixComparison

/-- Transition step of the 27-state absorbing prefix comparison automaton on `[-13, 13]`. -/
@[expose] def cmpStep (p δ : ℤ) : ℤ :=
  max (-13) (min 13 (2 * p + δ))

/-- Streaming comparison of `x^{[K]}` and `y^{[K]}` using states in `{-13, ..., 13}`
[OpenAI2026LogSpace, Lemma 10.3]. -/
@[expose] def cmpPrefix (x y : ℕ → ℤ) : ℕ → ℤ
  | 0 => cmpStep 0 (x 0 - y 0)
  | K + 1 => cmpStep (cmpPrefix x y K) (x (K + 1) - y (K + 1))

theorem cmpStep_mem_Icc (p δ : ℤ) : cmpStep p δ ∈ Set.Icc (-13 : ℤ) 13 :=
  ⟨le_max_left _ _, max_le (by decide) (min_le_left _ _)⟩

theorem cmpPrefix_mem_Icc (x y : ℕ → ℤ) (K : ℕ) :
    cmpPrefix x y K ∈ Set.Icc (-13 : ℤ) 13 := by
  cases K <;> exact cmpStep_mem_Icc _ _

/-- **Exactness of the 27-state prefix comparator** [OpenAI2026LogSpace, Lemma 10.3]: for valid
signed-digit streams, `cmpPrefix x y K` equals `intPrefix x K - intPrefix y K` clamped to
`[-13, 13]`. -/
theorem cmpPrefix_eq_clamp_sub {x y : ℕ → ℤ} (hx : IsSignedStream x) (hy : IsSignedStream y)
    (K : ℕ) :
    cmpPrefix x y K = max (-13) (min 13 (intPrefix x K - intPrefix y K)) := by
  induction K with
  | zero => simp [cmpPrefix, cmpStep, intPrefix_zero]
  | succ K ih =>
    have := isSignedDigit_iff_le.mp (hx (K + 1))
    have := isSignedDigit_iff_le.mp (hy (K + 1))
    rw [cmpPrefix, ih, intPrefix_succ, intPrefix_succ, cmpStep]
    omega

theorem cmpPrefix_pos_iff {x y : ℕ → ℤ} (hx : IsSignedStream x) (hy : IsSignedStream y)
    (K : ℕ) :
    0 < cmpPrefix x y K ↔ streamPrefix y K < streamPrefix x K := by
  rw [cmpPrefix_eq_clamp_sub hx hy K, streamPrefix_eq_intPrefix_div, streamPrefix_eq_intPrefix_div,
    div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < (2 : ℝ) ^ K), Int.cast_lt]
  omega

theorem cmpPrefix_neg_iff {x y : ℕ → ℤ} (hx : IsSignedStream x) (hy : IsSignedStream y)
    (K : ℕ) :
    cmpPrefix x y K < 0 ↔ streamPrefix x K < streamPrefix y K := by
  rw [cmpPrefix_eq_clamp_sub hx hy K, streamPrefix_eq_intPrefix_div, streamPrefix_eq_intPrefix_div,
    div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < (2 : ℝ) ^ K), Int.cast_lt]
  omega

theorem cmpPrefix_nonneg_iff {x y : ℕ → ℤ} (hx : IsSignedStream x) (hy : IsSignedStream y)
    (K : ℕ) :
    0 ≤ cmpPrefix x y K ↔ intPrefix y K ≤ intPrefix x K := by
  rw [cmpPrefix_eq_clamp_sub hx hy K]; omega

theorem cmpPrefix_nonpos_iff {x y : ℕ → ℤ} (hx : IsSignedStream x) (hy : IsSignedStream y)
    (K : ℕ) :
    cmpPrefix x y K ≤ 0 ↔ intPrefix x K ≤ intPrefix y K := by
  rw [cmpPrefix_eq_clamp_sub hx hy K]; omega

end PrefixComparison

section ElementaryOperations

/-- Scaled integer approximation to `(streamVal x + streamVal y) / 2` using `K = t + 4`
[OpenAI2026LogSpace, Lemma 10.3]. -/
@[expose] def pairAvgApprox (x y : ℕ → ℤ) (t : ℕ) : ℤ :=
  (intPrefix x (t + 4) + intPrefix y (t + 4)) / 32

/-- Scaled integer approximation to `max (streamVal x) (streamVal y)` using `cmpPrefix` at
`K = t + 4` [OpenAI2026LogSpace, Lemma 10.3]. -/
@[expose] def maxApprox (x y : ℕ → ℤ) (t : ℕ) : ℤ :=
  (if 0 ≤ cmpPrefix x y (t + 4) then intPrefix x (t + 4) else intPrefix y (t + 4)) / 16

/-- Scaled integer approximation to `min (streamVal x) (streamVal y)` using `cmpPrefix` at
`K = t + 4` [OpenAI2026LogSpace, Lemma 10.3]. -/
@[expose] def minApprox (x y : ℕ → ℤ) (t : ℕ) : ℤ :=
  (if cmpPrefix x y (t + 4) ≤ 0 then intPrefix x (t + 4) else intPrefix y (t + 4)) / 16

/-- Real `2 ^ v` scaling followed by clamping to `[-1, 1]`. -/
@[expose] noncomputable def shiftClipVal (v : ℤ) (z : ℝ) : ℝ :=
  max (-1) (min 1 ((2 : ℝ) ^ v * z))

/-- Scaled integer approximation to `shiftClipVal v (streamVal x)` [OpenAI2026LogSpace, Lemma 10.7]:
returns `0` without querying `x` when `t + v + 4 < 0`, and otherwise clamps `intPrefix x K` at
`K = (t + v + 4).toNat` to `[-2 ^ (t + 4), 2 ^ (t + 4)]` before floor-shifting by `16`. -/
@[expose] def shiftClipApprox (v : ℤ) (x : ℕ → ℤ) (t : ℕ) : ℤ :=
  if (t : ℤ) + v + 4 < 0 then 0
  else
    let K := ((t : ℤ) + v + 4).toNat
    let B := (2 : ℤ) ^ (t + 4)
    (max (-B) (min B (intPrefix x K))) / 16

theorem pairAvgApprox_isScaledApprox {x y : ℕ → ℤ}
    (hx : IsSignedStream x) (hy : IsSignedStream y) :
    IsScaledApprox ((streamVal x + streamVal y) / 2) (pairAvgApprox x y) := fun t => by
  refine abs_ediv_sub_lt_two_of_scaled _ (by decide : 0 < 32)
    (P := (streamPrefix x (t + 4) + streamPrefix y (t + 4)) / 2) ?_
    (abs_two_pow_mul_sub_le_of_prefix ?_)
  · rw [streamPrefix_eq_intPrefix_div, streamPrefix_eq_intPrefix_div, ← add_div, div_right_comm,
      ← div_sixteen_eq]
    push_cast
    ring
  · have := abs_sub_le_iff.mp (abs_streamVal_sub_streamPrefix_le hx (t + 4))
    have := abs_sub_le_iff.mp (abs_streamVal_sub_streamPrefix_le hy (t + 4))
    rw [abs_sub_le_iff]
    constructor <;> linarith

/-- The difference digits of the average approximation of two signed-digit streams with values in
`[-1, 1]` are signed digits. -/
theorem isSignedStream_diffDigit_pairAvgApprox {x y : ℕ → ℤ} (hx : IsSignedStream x)
    (hy : IsSignedStream y) (hvx : |streamVal x| ≤ 1) (hvy : |streamVal y| ≤ 1) :
    IsSignedStream (diffDigit (pairAvgApprox x y)) := by
  have h : |(streamVal x + streamVal y) / 2| ≤ 1 := by
    rw [abs_div, abs_two]
    linarith [abs_add_le (streamVal x) (streamVal y)]
  exact diffDigit_isSignedStream h (pairAvgApprox_isScaledApprox hx hy)

theorem pairAvgApprox_emod {x y : ℕ → ℤ} (t q : ℕ) :
    pairAvgApprox x y t % (2 : ℤ) ^ q =
      ((windowPrefix x (t + 5 - (q + 5)) (t + 4) +
        windowPrefix y (t + 5 - (q + 5)) (t + 4)) % (2 : ℤ) ^ (q + 5)) / 32 := by
  rw [pairAvgApprox, show (32 : ℤ) = 2 ^ 5 by decide, ediv_two_pow_emod_eq]
  congr 1
  rw [Int.add_emod, intPrefix_emod_eq_windowPrefix_emod,
    intPrefix_emod_eq_windowPrefix_emod (x := y), ← Int.add_emod]

theorem maxApprox_eq_ediv {x y : ℕ → ℤ} (hx : IsSignedStream x) (hy : IsSignedStream y)
    (t : ℕ) :
    maxApprox x y t = max (intPrefix x (t + 4)) (intPrefix y (t + 4)) / 16 := by
  unfold maxApprox
  split_ifs with h
  · rw [max_eq_left ((cmpPrefix_nonneg_iff hx hy (t + 4)).mp h)]
  · rw [max_eq_right (not_le.mp (mt (cmpPrefix_nonneg_iff hx hy (t + 4)).mpr h)).le]

theorem minApprox_eq_ediv {x y : ℕ → ℤ} (hx : IsSignedStream x) (hy : IsSignedStream y)
    (t : ℕ) :
    minApprox x y t = min (intPrefix x (t + 4)) (intPrefix y (t + 4)) / 16 := by
  unfold minApprox
  split_ifs with h
  · rw [min_eq_left ((cmpPrefix_nonpos_iff hx hy (t + 4)).mp h)]
  · rw [min_eq_right (not_le.mp (mt (cmpPrefix_nonpos_iff hx hy (t + 4)).mpr h)).le]

private theorem binOpApprox_isScaledApprox {opZ : ℤ → ℤ → ℤ} {opR : ℝ → ℝ → ℝ}
    {approx : ℕ → ℤ} {x y : ℕ → ℤ} (hx : IsSignedStream x) (hy : IsSignedStream y)
    (hcast : ∀ a b : ℤ, ((opZ a b : ℤ) : ℝ) = opR a b)
    (hdiv : ∀ {c : ℝ}, 0 ≤ c → ∀ a b : ℝ, opR (a / c) (b / c) = opR a b / c)
    (hlip : ∀ a b c d : ℝ, |opR a b - opR c d| ≤ max |a - c| |b - d|)
    (heq : ∀ t, approx t = opZ (intPrefix x (t + 4)) (intPrefix y (t + 4)) / 16) :
    IsScaledApprox (opR (streamVal x) (streamVal y)) approx := fun t => by
  rw [heq t]
  refine abs_ediv_sub_lt_two_of_scaled _ (by decide : 0 < 16)
    (P := opR (streamPrefix x (t + 4)) (streamPrefix y (t + 4))) ?_
    (abs_two_pow_mul_sub_le_of_prefix <| (hlip _ _ _ _).trans <| max_le
      ((abs_sub_comm _ _).trans_le (abs_streamVal_sub_streamPrefix_le hx (t + 4)))
      ((abs_sub_comm _ _).trans_le (abs_streamVal_sub_streamPrefix_le hy (t + 4))))
  rw [hcast, streamPrefix_eq_intPrefix_div, streamPrefix_eq_intPrefix_div,
    hdiv (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (t + 4))]
  push_cast
  exact div_sixteen_eq _ t

theorem maxApprox_isScaledApprox {x y : ℕ → ℤ}
    (hx : IsSignedStream x) (hy : IsSignedStream y) :
    IsScaledApprox (max (streamVal x) (streamVal y)) (maxApprox x y) :=
  binOpApprox_isScaledApprox hx hy (fun _ _ => Int.cast_max) (fun h => max_div_div_right h)
    abs_max_sub_max_le_max (maxApprox_eq_ediv hx hy)

theorem minApprox_isScaledApprox {x y : ℕ → ℤ}
    (hx : IsSignedStream x) (hy : IsSignedStream y) :
    IsScaledApprox (min (streamVal x) (streamVal y)) (minApprox x y) :=
  binOpApprox_isScaledApprox hx hy (fun _ _ => Int.cast_min) (fun h => min_div_div_right h)
    abs_min_sub_min_le_max (minApprox_eq_ediv hx hy)

theorem abs_shiftClipVal_le_one (v : ℤ) (z : ℝ) : |shiftClipVal v z| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- **Shift-and-clip approximation** [OpenAI2026LogSpace, Lemma 10.7]: `shiftClipApprox v x`
approximates `max (-1) (min 1 (2 ^ v * streamVal x))` within scaled error `< 2`. -/
theorem shiftClipApprox_isScaledApprox (v : ℤ) {x : ℕ → ℤ} (hx : IsSignedStream x) :
    IsScaledApprox (shiftClipVal v (streamVal x)) (shiftClipApprox v x) := fun t => by
  unfold shiftClipApprox
  split_ifs with hneg
  · have htv : (2 : ℝ) ^ t * |(2 : ℝ) ^ v * streamVal x| ≤ 3 / 8 := by
      have hz : (2 : ℝ) ^ ((t : ℤ) + v) ≤ (2 : ℝ) ^ (-5 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ v), ← mul_assoc,
        ← zpow_natCast (2 : ℝ) t, ← zpow_add₀ two_ne_zero]
      exact (mul_le_mul hz (abs_streamVal_le_twelve hx) (abs_nonneg _)
        (by positivity)).trans_eq (by norm_num)
    have hv : |(2 : ℝ) ^ v * streamVal x| ≤ 1 := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
      nlinarith [abs_nonneg ((2 : ℝ) ^ v * streamVal x)]
    rw [shiftClipVal, min_eq_right (abs_le.mp hv).2, max_eq_right (abs_le.mp hv).1,
      Int.cast_zero, zero_sub, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ t)]
    linarith
  · set K : ℕ := ((t : ℤ) + v + 4).toNat
    have hzpow : (2 : ℝ) ^ t * ((2 : ℝ) ^ v / (2 : ℝ) ^ K) = 1 / 16 := by
      rw [← zpow_natCast (2 : ℝ) t, ← zpow_natCast (2 : ℝ) K, ← mul_div_assoc,
        ← zpow_add₀ two_ne_zero, ← zpow_sub₀ two_ne_zero,
        show (t : ℤ) + v - K = -4 by omega]
      norm_num
    refine abs_ediv_sub_lt_two_of_scaled _ (by decide : 0 < 16)
      (P := shiftClipVal v (streamPrefix x K)) ?_ ?_
    · simp only [shiftClipVal, Int.cast_max, Int.cast_min, Int.cast_neg, Int.cast_pow,
        Int.cast_ofNat, Nat.cast_ofNat, ← max_div_div_right (by norm_num : (0 : ℝ) ≤ 16),
        ← min_div_div_right (by norm_num : (0 : ℝ) ≤ 16), neg_div,
        mul_max_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ t),
        mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ t), mul_neg_one, mul_one,
        streamPrefix_eq_intPrefix_div, div_sixteen_eq ((2 : ℝ) ^ (t + 4)) t,
        div_self (by positivity : (2 : ℝ) ^ (t + 4) ≠ 0), mul_one]
      congr 2
      rw [← mul_one_div (intPrefix x K : ℝ) 16, ← hzpow]
      ring
    · rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ t)]
      calc (2 : ℝ) ^ t * |shiftClipVal v (streamPrefix x K) - shiftClipVal v (streamVal x)|
          ≤ (2 : ℝ) ^ t * ((2 : ℝ) ^ v * (6 / (2 : ℝ) ^ K)) := by
            gcongr
            refine ((abs_max_sub_max_le_max _ _ _ _).trans <| max_le (by simp) <|
              (abs_min_sub_min_le_max _ _ _ _).trans <| max_le (by simp) le_rfl).trans ?_
            rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ v),
              abs_sub_comm]
            gcongr
            exact abs_streamVal_sub_streamPrefix_le hx K
        _ = 3 / 8 := by
            rw [mul_div_left_comm ((2 : ℝ) ^ v), mul_left_comm, hzpow]
            norm_num

end ElementaryOperations

section OrderStatisticsAndBufferedTests

/-- Scaled integer approximation to the zero-padded detector rank
`Finset.kthLargest k s (fun i => streamVal (x i))` using prefixes at `K = t + 4`.
Because `Finset.kthLargest` inserts `0` [OpenAI2026LogSpace, Sections 4.2 and 8.2], negative
order statistics clamp up to `0` (unlike the general signed order statistic of
[OpenAI2026LogSpace, Lemma 10.6]). -/
@[expose] def zeroPaddedRankApprox {ι : Type*} (k : ℕ) (s : Finset ι) (x : ι → ℕ → ℤ)
    (t : ℕ) : ℤ :=
  kthLargest k s (fun i => intPrefix (x i) (t + 4)) / 16

theorem kthLargest_streamPrefix_eq_div {ι : Type*} (k : ℕ) (s : Finset ι) (x : ι → ℕ → ℤ)
    (K : ℕ) :
    kthLargest k s (fun i => streamPrefix (x i) K) =
      ((kthLargest k s (fun i => intPrefix (x i) K) : ℤ) : ℝ) / (2 : ℝ) ^ K := by
  classical
  have hpos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  have hmono : Monotone fun a : ℤ => (a : ℝ) / (2 : ℝ) ^ K := fun a b hab =>
    div_le_div_of_nonneg_right (Int.cast_le.mpr hab) hpos.le
  simp only [kthLargest, streamPrefix_eq_intPrefix_div, div_le_div_iff_of_pos_right hpos,
    Int.cast_le]
  rw [← max'_image hmono _ ((insert_nonempty _ _).image _)]
  simp only [image_insert, image_image, Function.comp_def, Int.cast_zero, zero_div]

/-- **Zero-padded detector-rank approximation** (adapting [OpenAI2026LogSpace, Lemma 10.6] to the
zero-padded `Finset.kthLargest` of Sections 4.2 and 8.2): `zeroPaddedRankApprox k s x`
approximates `kthLargest k s (fun i => streamVal (x i))` within `< 2`. -/
theorem zeroPaddedRankApprox_isScaledApprox {ι : Type*} (k : ℕ) (s : Finset ι) {x : ι → ℕ → ℤ}
    (hx : ∀ i ∈ s, IsSignedStream (x i)) :
    IsScaledApprox (kthLargest k s fun i => streamVal (x i)) (zeroPaddedRankApprox k s x) :=
  fun t => by
  have h01 (f : ι → ℝ) : kthLargest 0 s f = kthLargest 1 s f := by
    classical
    unfold kthLargest
    congr 3
    exact filter_congr fun i hi =>
      iff_of_true (Nat.zero_le _) (card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, le_rfl⟩⟩)
  have hstab : |kthLargest k s (fun i => streamPrefix (x i) (t + 4)) -
      kthLargest k s (fun i => streamVal (x i))| ≤ 6 / (2 : ℝ) ^ (t + 4) := by
    have hpt (i : ι) (hi : i ∈ s) :=
      (abs_sub_comm _ _).trans_le (abs_streamVal_sub_streamPrefix_le (hx i hi) (t + 4))
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [h01, h01]
      exact abs_kthLargest_sub_kthLargest_le Nat.one_pos (by positivity) hpt
    · exact abs_kthLargest_sub_kthLargest_le hk (by positivity) hpt
  refine abs_ediv_sub_lt_two_of_scaled _ (by decide : 0 < 16) ?_
    (abs_two_pow_mul_sub_le_of_prefix hstab)
  rw [kthLargest_streamPrefix_eq_div]
  push_cast
  exact div_sixteen_eq _ t

/-- Transition step of the 63-state absorbing `2 s - 3 u` comparator on `[-31, 31]`. -/
@[expose] def cmpBufferedStep (p δ : ℤ) : ℤ :=
  max (-31) (min 31 (2 * p + δ))

/-- Finite-state streaming comparator computing `2 * intPrefix s K - 3 * intPrefix u K` clamped
to `[-31, 31]`. -/
@[expose] def cmpBuffered (s u : ℕ → ℤ) : ℕ → ℤ
  | 0 => cmpBufferedStep 0 (2 * s 0 - 3 * u 0)
  | K + 1 => cmpBufferedStep (cmpBuffered s u K) (2 * s (K + 1) - 3 * u (K + 1))

/-- **Finite buffered test** [OpenAI2026LogSpace, Lemma 10.8]: accepts iff `2 * s̃ > 3 * ũ` at
fixed truncation place `K = M + R + 7`, independent of any outer numerical clock. -/
@[expose] def bufferedTest (M R : ℕ) (s u : ℕ → ℤ) : Bool :=
  decide (0 < cmpBuffered s u (M + R + 7))

theorem cmpBuffered_mem_Icc (s u : ℕ → ℤ) (K : ℕ) :
    cmpBuffered s u K ∈ Set.Icc (-31 : ℤ) 31 := by
  cases K <;> exact ⟨le_max_left _ _, max_le (by decide) (min_le_left _ _)⟩

theorem cmpBuffered_eq_clamp {s u : ℕ → ℤ} (hs : IsSignedStream s) (hu : IsSignedStream u)
    (K : ℕ) :
    cmpBuffered s u K = max (-31) (min 31 (2 * intPrefix s K - 3 * intPrefix u K)) := by
  induction K with
  | zero => simp [cmpBuffered, cmpBufferedStep, intPrefix_zero]
  | succ K ih =>
    have := isSignedDigit_iff_le.mp (hs (K + 1))
    have := isSignedDigit_iff_le.mp (hu (K + 1))
    rw [cmpBuffered, ih, intPrefix_succ, intPrefix_succ, cmpBufferedStep]
    omega

theorem cmpBuffered_pos_iff {s u : ℕ → ℤ} (hs : IsSignedStream s) (hu : IsSignedStream u)
    (K : ℕ) :
    0 < cmpBuffered s u K ↔ 3 * streamPrefix u K < 2 * streamPrefix s K := by
  rw [cmpBuffered_eq_clamp hs hu K, streamPrefix_eq_intPrefix_div, streamPrefix_eq_intPrefix_div,
    ← mul_div_assoc, ← mul_div_assoc,
    div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < (2 : ℝ) ^ K)]
  norm_cast
  omega

/-- Truncation error of the buffered test at place `K = M + R + 7`, at scale `2 ^ M`: the
scaled prefix is within the slack `(3 / 64) / 2 ^ R` of the scaled value. -/
private theorem abs_two_pow_mul_streamPrefix_sub_le (M R : ℕ) {x : ℕ → ℤ}
    (hx : IsSignedStream x) :
    |(2 : ℝ) ^ M * streamPrefix x (M + R + 7) - (2 : ℝ) ^ M * streamVal x| ≤
      (3 / 64) / (2 : ℝ) ^ R := by
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ M), abs_sub_comm]
  refine (mul_le_mul_of_nonneg_left (abs_streamVal_sub_streamPrefix_le hx _)
    (by positivity)).trans_eq ?_
  rw [pow_add, pow_add, ← mul_div_assoc, mul_assoc ((2 : ℝ) ^ M),
    mul_div_mul_left _ _ (by positivity)]
  ring

/-- Five times the buffered-test slack `(3 / 64) / 2 ^ R` is below any `ρ ≥ 1 / 2 ^ R`. -/
private theorem five_mul_slack_lt {R : ℕ} {ρ : ℝ} (hρ : 1 / (2 : ℝ) ^ R ≤ ρ) :
    5 * ((3 / 64) / (2 : ℝ) ^ R) < ρ := by
  refine lt_of_lt_of_le ?_ hρ
  rw [← mul_div_assoc, div_lt_div_iff_of_pos_right (by positivity)]
  norm_num

/-- **Lemma 10.8 (completeness of buffered test)** [OpenAI2026LogSpace, Lemma 10.8]: if `sVal` and
`uVal` have normalized streams `s, u` at scale `2 ^ M`, `uVal ≥ ρ ≥ 1 / 2 ^ R`, and
`2 * uVal < sVal`, then `bufferedTest M R s u = true`. -/
theorem bufferedTest_eq_true_of_two_mul_lt {M R : ℕ} {s u : ℕ → ℤ}
    (hs : IsSignedStream s) (hu : IsSignedStream u)
    {sVal uVal ρ : ℝ} (hsVal : sVal = (2 : ℝ) ^ M * streamVal s)
    (huVal : uVal = (2 : ℝ) ^ M * streamVal u)
    (hρ : 1 / (2 : ℝ) ^ R ≤ ρ) (huρ : ρ ≤ uVal) (hlt : 2 * uVal < sVal) :
    bufferedTest M R s u = true := by
  unfold bufferedTest
  subst hsVal huVal
  rw [decide_eq_true_eq, cmpBuffered_pos_iff hs hu]
  refine lt_of_mul_lt_mul_left (a := (2 : ℝ) ^ M) ?_ (by positivity)
  linarith [five_mul_slack_lt hρ,
    neg_le_of_abs_le (abs_two_pow_mul_streamPrefix_sub_le M R hs),
    le_of_abs_le (abs_two_pow_mul_streamPrefix_sub_le M R hu)]

/-- **Lemma 10.8 (soundness of buffered test)** [OpenAI2026LogSpace, Lemma 10.8]: under the same
scaling hypotheses, if `sVal ≤ uVal`, then `bufferedTest M R s u = false`. -/
theorem bufferedTest_eq_false_of_le {M R : ℕ} {s u : ℕ → ℤ}
    (hs : IsSignedStream s) (hu : IsSignedStream u)
    {sVal uVal ρ : ℝ} (hsVal : sVal = (2 : ℝ) ^ M * streamVal s)
    (huVal : uVal = (2 : ℝ) ^ M * streamVal u)
    (hρ : 1 / (2 : ℝ) ^ R ≤ ρ) (huρ : ρ ≤ uVal) (hle : sVal ≤ uVal) :
    bufferedTest M R s u = false := by
  unfold bufferedTest
  subst hsVal huVal
  rw [decide_eq_false_iff_not, cmpBuffered_pos_iff hs hu]
  intro hlt
  linarith [mul_lt_mul_of_pos_left hlt (pow_pos zero_lt_two M), five_mul_slack_lt hρ,
    le_of_abs_le (abs_two_pow_mul_streamPrefix_sub_le M R hs),
    neg_le_of_abs_le (abs_two_pow_mul_streamPrefix_sub_le M R hu)]

end OrderStatisticsAndBufferedTests

end Cslib.SignedDigitStream
