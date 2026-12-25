/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.SignedDigitStream.NumExpr
public import CslibFrontier.Foundations.Analysis.SignedDigitStream.Multiplication
public import CslibFrontier.Foundations.Analysis.SignedDigitStream.Reciprocal
import Mathlib.Tactic.Linarith

/-!
# The digits of a normalized expression

The signed digits of a normalized expression, from the signed digits of its leaves, by the
scaled approximations of this namespace: every node outputs the difference digits of
an approximation of its value. This is a pure specification; no procedure computes it here.

## Main definitions

* `Cslib.SignedDigitStream.Dig`: the signed digits `{-6, ..., 6}`.
* `Cslib.SignedDigitStream.NumExpr.digits`: the digits of an expression.
* `Cslib.SignedDigitStream.rankDigits`: the digits of a zero-padded order statistic.
* `Cslib.SignedDigitStream.shiftClipDigit`, `Cslib.SignedDigitStream.unitBitDigit`,
  `Cslib.SignedDigitStream.delayDigits`: shifted and clipped digits, a single bit, and delayed
  digits.
* `Cslib.SignedDigitStream.sumDigits`: the digits of a sum, by a balanced tree of averages.
* `Cslib.SignedDigitStream.scaledSumDigits`: the digits of a sum, scaled by a power of two.
* `Cslib.SignedDigitStream.negDig`: the negated digit.

## Main results

* `Cslib.SignedDigitStream.NumExpr.streamVal_digits`,
  `Cslib.SignedDigitStream.NumExpr.abs_streamVal_digits_le`: the digits of a normalized expression
  represent its value, in `[-1, 1]`.
* `Cslib.SignedDigitStream.streamVal_rankDigits`, `Cslib.SignedDigitStream.rankDigits_spec`: the
  rank digits represent the order statistic.
* `Cslib.SignedDigitStream.mul_streamVal_shiftClipDigit`: shifting and clipping changes the unit.
* `Cslib.SignedDigitStream.streamVal_unitBitDigit`, `Cslib.SignedDigitStream.streamVal_delayDigits`:
  the values of a single bit and of delayed digits.
* `Cslib.SignedDigitStream.streamVal_sumDigits`: the digits of a sum represent the sum.
* `Cslib.SignedDigitStream.streamVal_scaledSumDigits`: the digits of a scaled sum represent it.
* `Cslib.SignedDigitStream.negDig_val`, `Cslib.SignedDigitStream.streamVal_negDig`: negating the
  digits negates their values and the value of the stream.
* `Cslib.SignedDigitStream.NumExpr.digits_neg_val`,
  `Cslib.SignedDigitStream.NumExpr.digits_mul_const_val`: the digits of a negation and of a
  constant times an expression.
* `Cslib.SignedDigitStream.NumExpr.digits_add_val`: the digits of a scaled sum of two normalized
  expressions.
-/

public section

namespace Cslib.SignedDigitStream

/-- A signed digit in `{-6, ..., 6}`. -/
abbrev Dig : Type := {d : ℤ // d ∈ Set.Icc (-6 : ℤ) 6}

/-- The digit of an integer, clipped. -/
@[expose] def toDig (d : ℤ) : Dig :=
  ⟨max (-6) (min 6 d), le_max_left _ _, max_le (by decide) (min_le_left _ _)⟩

/-- Clipping does not change a signed digit. -/
theorem toDig_val {d : ℤ} (h : IsSignedDigit d) : (toDig d).val = d := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  simp only [toDig]
  omega

/-- The values of digits form a signed-digit stream. -/
theorem isSignedStream_val (x : ℕ → Dig) : IsSignedStream fun j => (x j).val := fun j =>
  abs_le.2 (x j).property

/-- The digits of a scaled approximation. -/
@[expose] def ofApprox (N : ℕ → ℤ) (t : ℕ) : Dig := toDig (diffDigit N t)

/-- The digits of a scaled approximation of `z ∈ [-1, 1]` represent `z`. -/
theorem streamVal_ofApprox {z : ℝ} {N : ℕ → ℤ} (hz : |z| ≤ 1) (hN : IsScaledApprox z N) :
    (streamVal fun t => (ofApprox N t).val) = z := by
  have h : (fun t => (ofApprox N t).val) = diffDigit N :=
    funext fun t => toDig_val (diffDigit_isSignedStream hz hN t)
  rw [h, streamVal_diffDigit hz hN]

/-- The digit zero. -/
@[expose] def zeroDig : Dig := ⟨0, by decide⟩

/-- The digits of the `k`-th largest of the first `n` operand streams, padded with zeros. -/
@[expose] def rankDigits (k n : ℕ) (x : ℕ → ℕ → Dig) : ℕ → Dig :=
  ofApprox (zeroPaddedRankApprox k (Finset.range n) fun i j => (x i j).val)

/-- The rank digits represent the zero-padded order statistic of operands of value at most one. -/
theorem streamVal_rankDigits (k n : ℕ) (x : ℕ → ℕ → Dig)
    (hx : ∀ i < n, (streamVal fun t => (x i t).val) ≤ 1) :
    (streamVal fun t => (rankDigits k n x t).val) =
      Finset.kthLargest k (Finset.range n) (fun i => streamVal fun t => (x i t).val) := by
  have hbound : |Finset.kthLargest k (Finset.range n)
      (fun i => streamVal fun t => (x i t).val)| ≤ 1 := by
    rw [abs_of_nonneg Finset.kthLargest_nonneg]
    exact Finset.kthLargest_le (by norm_num) fun i hi => hx i (Finset.mem_range.mp hi)
  exact streamVal_ofApprox hbound
    (zeroPaddedRankApprox_isScaledApprox k _ fun i _ => isSignedStream_val (x i))

/-- **The rank digits in a unit.** If the operand streams have value at most one and represent
`value` in the unit `U ≥ 0`, the rank digits are normalized and represent the zero-padded order
statistic of `value` in the same unit. -/
theorem rankDigits_spec {U : ℝ} (hU : 0 ≤ U) (k count : ℕ)
    (operand : ℕ → ℕ → Dig) (value : ℕ → ℝ)
    (hnorm : ∀ i < count, (streamVal fun t => (operand i t).val) ≤ 1)
    (hval : ∀ i < count, U * streamVal (fun t => (operand i t).val) = value i) :
    |streamVal (fun t => (rankDigits k count operand t).val)| ≤ 1 ∧
      U * streamVal (fun t => (rankDigits k count operand t).val) =
        Finset.kthLargest k (Finset.range count) value := by
  rw [streamVal_rankDigits k count operand hnorm]
  constructor
  · rw [abs_of_nonneg Finset.kthLargest_nonneg]
    exact Finset.kthLargest_le (by norm_num) fun i hi => hnorm i (Finset.mem_range.mp hi)
  · rw [← Cslib.ForMathlib.Finset.kthLargest_map_zero (f := (U * ·))
      (fun a b hab => mul_le_mul_of_nonneg_left hab hU) (mul_zero U)]
    exact Finset.kthLargest_congr fun i hi => hval i (Finset.mem_range.mp hi)

/-- The digits of a stream scaled by `2 ^ v` and clipped to `[-1, 1]`. -/
@[expose] def shiftClipDigit (v : ℕ) (x : ℕ → Dig) : ℕ → Dig :=
  ofApprox (shiftClipApprox (v : ℤ) fun j => (x j).val)

/-- The shifted and clipped digits represent the shifted and clipped value. -/
theorem streamVal_shiftClipDigit (v : ℕ) (x : ℕ → Dig) :
    (streamVal fun t => (shiftClipDigit v x t).val) =
      shiftClipVal (v : ℤ) (streamVal fun j => (x j).val) :=
  streamVal_ofApprox (abs_shiftClipVal_le_one _ _)
    (shiftClipApprox_isScaledApprox _ (isSignedStream_val x))

/-- **Shifting and clipping changes the unit.** If `x` represents `z` in the unit `R * 2 ^ v`, the
shifted and clipped digits represent `z` clamped to `[-R, R]` in the unit `R`. -/
theorem mul_streamVal_shiftClipDigit {R z : ℝ} (v : ℕ) {x : ℕ → Dig} (hR : 0 ≤ R)
    (hx : R * (2 : ℝ) ^ v * streamVal (fun t => (x t).val) = z) :
    R * streamVal (fun t => (shiftClipDigit v x t).val) = max (-R) (min R z) := by
  rw [streamVal_shiftClipDigit, shiftClipVal, zpow_natCast, mul_max_of_nonneg _ _ hR,
    mul_min_of_nonneg _ _ hR, mul_neg, mul_one, ← mul_assoc, hx]

/-- The stream with the digit one at `place` and zero elsewhere. -/
@[expose] def unitBitDigit (place t : ℕ) : Dig :=
  if t = place then toDig 1 else zeroDig

/-- The single nonzero digit contributes its place value. -/
theorem streamVal_unitBitDigit (place : ℕ) :
    streamVal (fun t => (unitBitDigit place t).val) = ((2 : ℝ) ^ place)⁻¹ := by
  unfold streamVal
  rw [tsum_eq_single place]
  · simp [unitBitDigit, toDig]
  · intro t ht
    simp [unitBitDigit, ht, zeroDig]

/-- The stream delayed by `d` places, with zero digits in front. -/
@[expose] def delayDigits (d : ℕ) (x : ℕ → Dig) (t : ℕ) : Dig :=
  if d ≤ t then x (t - d) else zeroDig

/-- Delaying a stream by `d` places divides its value by `2 ^ d`. -/
theorem streamVal_delayDigits (d : ℕ) (x : ℕ → Dig) :
    (streamVal fun t => (delayDigits d x t).val) =
      ((2 : ℝ) ^ d)⁻¹ * streamVal (fun t => (x t).val) := by
  have h := (isSignedStream_val (delayDigits d x)).summable.sum_add_tsum_nat_add d
  have hzero : ∑ t ∈ Finset.range d, ((delayDigits d x t).val : ℝ) / (2 : ℝ) ^ t = 0 :=
    Finset.sum_eq_zero fun t ht => by
      simp [delayDigits, not_le_of_gt (Finset.mem_range.mp ht), zeroDig]
  have htail (t : ℕ) : ((delayDigits d x (t + d)).val : ℝ) / (2 : ℝ) ^ (t + d) =
      ((2 : ℝ) ^ d)⁻¹ * ((x t).val : ℝ) / (2 : ℝ) ^ t := by
    simp only [delayDigits, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, pow_add]
    ring
  unfold streamVal
  rw [← h, hzero, zero_add]
  simp only [htail, mul_div_assoc, tsum_mul_left]

private theorem streamVal_neg (x : ℕ → ℤ) : (streamVal fun j => -x j) = -streamVal x := by
  simp only [streamVal, Int.cast_neg, neg_div, tsum_neg]

/-- The negated digit. -/
@[expose] def negDig (d : Dig) : Dig := toDig (-d.val)

/-- The value of the negated digit. -/
theorem negDig_val (d : Dig) : (negDig d).val = -d.val :=
  toDig_val (isSignedDigit_iff_mem_Icc.2 d.property).neg

/-- Negating each digit negates the value of the stream. -/
theorem streamVal_negDig (x : ℕ → Dig) :
    (streamVal fun t => (negDig (x t)).val) = -streamVal (fun t => (x t).val) := by
  simp only [negDig_val, streamVal_neg]

namespace NumExpr

variable {ι : Type*}

/-- **The digits of an expression** from the digits `x` of its leaves. -/
@[expose] def digits (x : ι → ℕ → Dig) : NumExpr ι → ℕ → Dig
  | leaf i => x i
  | const p q => ofApprox (ratApprox ((p : ℚ) / q))
  | neg e => fun t => negDig (digits x e t)
  | add v r a b => ofApprox (shiftClipApprox ((v : ℤ) + 1 - r) fun j =>
      (ofApprox (pairAvgApprox (fun j => (digits x a j).val) (fun j => (digits x b j).val)) j).val)
  | mul a b => ofApprox (mulApprox (fun j => (digits x a j).val) (fun j => (digits x b j).val))
  | maximum a b => ofApprox (maxApprox (fun j => (digits x a j).val) (fun j => (digits x b j).val))
  | minimum a b => ofApprox (minApprox (fun j => (digits x a j).val) (fun j => (digits x b j).val))
  | recip a => ofApprox (recip64Approx fun j => (digits x a j).val)

/-- The digits of a negated expression are the negated digits. -/
theorem digits_neg_val (x : ι → ℕ → Dig) (e : NumExpr ι) (t : ℕ) :
    ((neg e).digits x t).val = -(e.digits x t).val :=
  negDig_val _

/-- The digits of a constant `p / q ≤ 1` times an expression with a value in `[-1, 1]` are the
product digits of the constant and the digits of the expression. -/
theorem digits_mul_const_val (x : ι → ℕ → Dig) {p q : ℕ} (hpq : p ≤ q) (e : NumExpr ι)
    (he : |streamVal fun j => (e.digits x j).val| ≤ 1) (t : ℕ) :
    ((mul (.const p q) e).digits x t).val =
      diffDigit (mulApprox (ratStream ((p : ℚ) / (q : ℕ))) fun j => (e.digits x j).val) t := by
  have hr := abs_natCast_div_le_one hpq
  have hc : (fun j => ((const p q : NumExpr ι).digits x j).val) =
      ratStream ((p : ℚ) / (q : ℕ)) := by
    funext j
    exact toDig_val (ratStream_isSignedStream hr j)
  have h1 : |streamVal (ratStream ((p : ℚ) / (q : ℕ))) *
      streamVal fun j => (e.digits x j).val| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_streamVal_ratStream_le hr)).trans he
  change (ofApprox (mulApprox (fun j => ((const p q : NumExpr ι).digits x j).val)
    fun j => (e.digits x j).val) t).val = _
  rw [hc]
  exact toDig_val (diffDigit_isSignedStream h1
    (mulApprox_isScaledApprox (ratStream_isSignedStream hr) (isSignedStream_val _)) t)

/-- The digits of a scaled sum of two normalized expressions are the difference digits of the
shift and clip of the difference digits of the average. -/
theorem digits_add_val (x : ι → ℕ → Dig) (v r : ℕ) {a b : NumExpr ι}
    (ha : |streamVal fun j => (a.digits x j).val| ≤ 1)
    (hb : |streamVal fun j => (b.digits x j).val| ≤ 1) (t : ℕ) :
    ((NumExpr.add v r a b).digits x t).val =
      diffDigit (shiftClipApprox ((v : ℤ) + 1 - r) (diffDigit (pairAvgApprox
        (fun j => (a.digits x j).val) (fun j => (b.digits x j).val)))) t := by
  have hsig := isSignedStream_diffDigit_pairAvgApprox (isSignedStream_val _)
    (isSignedStream_val _) ha hb
  have hin : (fun j => (ofApprox (pairAvgApprox (fun j => (a.digits x j).val)
      (fun j => (b.digits x j).val)) j).val) =
      diffDigit (pairAvgApprox (fun j => (a.digits x j).val) (fun j => (b.digits x j).val)) :=
    funext fun j => toDig_val (hsig j)
  have hd : (NumExpr.add v r a b).digits x t = ofApprox (shiftClipApprox ((v : ℤ) + 1 - r)
      fun j => (ofApprox (pairAvgApprox (fun j => (a.digits x j).val)
        (fun j => (b.digits x j).val)) j).val) t := rfl
  rw [hd, hin]
  exact toDig_val (diffDigit_isSignedStream (abs_shiftClipVal_le_one _ _)
    (shiftClipApprox_isScaledApprox _ hsig) t)

/-- The digits of a scaled sum are normalized. -/
theorem abs_streamVal_digits_add_le (x : ι → ℕ → Dig) (v r : ℕ) (a b : NumExpr ι) :
    |streamVal fun t => ((NumExpr.add v r a b).digits x t).val| ≤ 1 := by
  simp only [NumExpr.digits]
  rw [streamVal_ofApprox (abs_shiftClipVal_le_one _ _)
    (shiftClipApprox_isScaledApprox _ (isSignedStream_val _))]
  exact abs_shiftClipVal_le_one _ _

/-- The digits of the constant zero are zero. -/
theorem digits_const_zero (x : ι → ℕ → Dig) (t : ℕ) :
    ((const 0 1 : NumExpr ι).digits x t).val = 0 := by
  have h : ratApprox ((0 : ℕ) / (1 : ℕ) : ℚ) = fun _ => 0 := by
    funext t
    simp [ratApprox]
  simp only [NumExpr.digits, ofApprox, h]
  cases t <;> simp [diffDigit, toDig]

/-- **The digits of a normalized expression represent its value.** -/
theorem streamVal_digits (x : ι → ℕ → Dig) {e : NumExpr ι}
    (he : e.Valid fun i => streamVal fun j => (x i j).val) :
    (streamVal fun t => (digits x e t).val) = e.eval fun i => streamVal fun j => (x i j).val := by
  set a : ι → ℝ := fun i => streamVal fun j => (x i j).val
  induction e with
  | leaf i => rfl
  | const p q =>
    have hval : (((p : ℚ) / q : ℚ) : ℝ) = (p : ℝ) / q := by push_cast; rfl
    rw [digits, streamVal_ofApprox (hval ▸ abs_eval_le_one (e := const p q) (a := a) he)
      (ratApprox_isScaledApprox _), hval]
    rfl
  | neg e ih => simp only [digits, streamVal_negDig, ih he, eval]
  | add v r u w ihu ihw =>
    obtain ⟨hu, hw, -, hb⟩ := he
    have havg : |(u.eval a + w.eval a) / 2| ≤ 1 := by
      rw [abs_div, abs_two]
      linarith [abs_add_le (u.eval a) (w.eval a), abs_eval_le_one hu, abs_eval_le_one hw]
    have hs := streamVal_ofApprox havg (by
      rw [← ihu hu, ← ihw hw]
      exact pairAvgApprox_isScaledApprox (isSignedStream_val _) (isSignedStream_val _))
    have hclip : shiftClipVal ((v : ℤ) + 1 - r) ((u.eval a + w.eval a) / 2) =
        2 ^ v / 2 ^ r * (u.eval a + w.eval a) := by
      obtain ⟨h₁, h₂⟩ := abs_le.1 hb
      rw [shiftClipVal, zpow_sub₀ two_ne_zero, zpow_add₀ two_ne_zero, zpow_natCast, zpow_natCast,
        zpow_one]
      rw [show (2 : ℝ) ^ v * 2 / 2 ^ r * ((u.eval a + w.eval a) / 2) =
        2 ^ v / 2 ^ r * (u.eval a + w.eval a) by ring, min_eq_right h₂, max_eq_right h₁]
    have happrox := shiftClipApprox_isScaledApprox ((v : ℤ) + 1 - r) (isSignedStream_val
      (ofApprox (pairAvgApprox (fun j => (digits x u j).val) (fun j => (digits x w j).val))))
    rw [hs, hclip] at happrox
    rw [digits, streamVal_ofApprox hb happrox]
    rfl
  | mul u w ihu ihw | maximum u w ihu ihw | minimum u w ihu ihw =>
    obtain ⟨hu, hw⟩ := he
    first
    | have h := mulApprox_isScaledApprox (isSignedStream_val (digits x u))
        (isSignedStream_val (digits x w))
      rw [ihu hu, ihw hw] at h
      rw [digits, streamVal_ofApprox (abs_eval_le_one (e := mul u w) ⟨hu, hw⟩) h]
    | have h := maxApprox_isScaledApprox (isSignedStream_val (digits x u))
        (isSignedStream_val (digits x w))
      rw [ihu hu, ihw hw] at h
      rw [digits, streamVal_ofApprox (abs_eval_le_one (e := maximum u w) ⟨hu, hw⟩) h]
    | have h := minApprox_isScaledApprox (isSignedStream_val (digits x u))
        (isSignedStream_val (digits x w))
      rw [ihu hu, ihw hw] at h
      rw [digits, streamVal_ofApprox (abs_eval_le_one (e := minimum u w) ⟨hu, hw⟩) h]
  | recip u ihu =>
    obtain ⟨hu, hmem⟩ := he
    have h := recip64Approx_isScaledApprox (isSignedStream_val (digits x u)) (ihu hu ▸ hmem)
    rw [ihu hu] at h
    rw [digits, streamVal_ofApprox (abs_eval_le_one (e := recip u) ⟨hu, hmem⟩) h]

/-- The digits of a valid expression have a value in `[-1, 1]`. -/
theorem abs_streamVal_digits_le {x : ι → ℕ → Dig} {e : NumExpr ι}
    (h : e.Valid fun i => streamVal fun j => (x i j).val) :
    |streamVal fun j => (e.digits x j).val| ≤ 1 := by
  rw [streamVal_digits _ h]
  exact abs_eval_le_one h

/-- The average of the leaves `s, …, s + 2 ^ w - 1`, where the leaves from `n` on are zero. -/
@[expose] def halfSum (n : ℕ) : ℕ → ℕ → NumExpr ℕ
  | 0, s => if s < n then leaf s else const 0 1
  | w + 1, s => add 0 1 (halfSum n w s) (halfSum n w (s + 2 ^ w))

private theorem halfSum_spec {a : ℕ → ℝ} {n : ℕ} (ha : ∀ i < n, |a i| ≤ 1) (w s : ℕ) :
    (halfSum n w s).Valid a ∧ (halfSum n w s).eval a =
      (∑ i ∈ Finset.range (2 ^ w), if s + i < n then a (s + i) else 0) / 2 ^ w := by
  induction w generalizing s with
  | zero =>
    by_cases hs : s < n
    · simpa [halfSum, hs, Valid, eval] using ha s hs
    · simp [halfSum, hs, Valid, eval]
  | succ w ih =>
    obtain ⟨hl, hlv⟩ := ih s
    obtain ⟨hr, hrv⟩ := ih (s + 2 ^ w)
    refine ⟨valid_halfAdd hl hr, ?_⟩
    have h2 : (2 : ℕ) ^ (w + 1) = 2 ^ w + 2 ^ w := by ring
    rw [halfSum, eval, hlv, hrv, h2, Finset.sum_range_add]
    simp only [add_assoc]
    field_simp
    ring

/-- The expression `e` doubled `k` times. Each doubling is the scaled sum `add 1 1` of two copies,
so its digits are the shifted average of the digits of the copy, with a shift by one place that
does not depend on `k`. -/
@[expose] def doubled (e : NumExpr ι) : ℕ → NumExpr ι
  | 0 => e
  | k + 1 => let d := doubled e k; add 1 1 d d

/-- A doubled expression is normalized if `e` is and the last doubling is, with the value of `e`
times `2 ^ k`. -/
theorem doubled_spec {a : ι → ℝ} {e : NumExpr ι} (he : e.Valid a) {k : ℕ}
    (hk : |(2 : ℝ) ^ k * e.eval a| ≤ 1) :
    (doubled e k).Valid a ∧ (doubled e k).eval a = 2 ^ k * e.eval a := by
  induction k with
  | zero => simpa [doubled] using he
  | succ k ih =>
    have hk' : |(2 : ℝ) ^ k * e.eval a| ≤ 1 := by
      refine le_trans ?_ hk
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k),
        abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (k + 1))]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))
        (abs_nonneg _)
    obtain ⟨hv, he'⟩ := ih hk'
    have hval : (doubled e (k + 1)).eval a = 2 ^ (k + 1) * e.eval a := by
      simp only [doubled, eval, he']
      ring
    refine ⟨⟨hv, hv, le_rfl, ?_⟩, hval⟩
    rw [← eval, ← doubled, hval]
    exact hk

/-- The digits of a node of the average tree are normalized if the leaves are. -/
theorem abs_streamVal_halfSum_le {n : ℕ} {y : ℕ → ℕ → Dig}
    (hy : ∀ i < n, |streamVal fun j => (y i j).val| ≤ 1) :
    ∀ w s, |streamVal fun j => ((NumExpr.halfSum n w s).digits y j).val| ≤ 1
  | 0, s => by
    by_cases hs : s < n
    · simpa [NumExpr.halfSum, hs, NumExpr.digits] using hy s hs
    · simp only [NumExpr.halfSum, hs, ↓reduceIte, digits_const_zero]
      simp [streamVal]
  | w + 1, s => by
    simpa only [NumExpr.halfSum] using abs_streamVal_digits_add_le y 0 1 _ _

/-- The digits of a doubled expression are normalized if those of the expression are. -/
theorem abs_streamVal_doubled_le (x : ι → ℕ → Dig) {e : NumExpr ι}
    (he : |streamVal fun j => (e.digits x j).val| ≤ 1) :
    ∀ k, |streamVal fun j => ((e.doubled k).digits x j).val| ≤ 1
  | 0 => by simpa [NumExpr.doubled] using he
  | k + 1 => by simpa only [NumExpr.doubled] using abs_streamVal_digits_add_le x 1 1 _ _

/-- The sum of the first `n` leaves, for `n ≤ 2 ^ (w + 1)`, scaled by `2 ^ v / 2 ^ (w + 1)`: the
average of the leaves `0, …, 2 ^ (w + 1) - 1` (`halfSum`) doubled `v` times. Every node shifts
by a constant number of places, so a digit procedure needs the depths `v` and `w` only as counters
in global registers. -/
@[expose] def scaledSumExpr (v n w : ℕ) : NumExpr ℕ :=
  doubled (halfSum n (w + 1) 0) v

/-- **A scaled sum of normalized leaves** with a normalized value is normalized, with the value
of the scaled sum. -/
theorem scaledSumExpr_spec {a : ℕ → ℝ} {v n w : ℕ} (hn : n ≤ 2 ^ (w + 1))
    (ha : ∀ i < n, |a i| ≤ 1)
    (hsum : |(2 : ℝ) ^ v / 2 ^ (w + 1) * ∑ i ∈ Finset.range n, a i| ≤ 1) :
    (scaledSumExpr v n w).Valid a ∧
      (scaledSumExpr v n w).eval a = (2 : ℝ) ^ v / 2 ^ (w + 1) * ∑ i ∈ Finset.range n, a i := by
  obtain ⟨hh, hhv⟩ := halfSum_spec ha (w + 1) 0
  have hsplit : ∑ i ∈ Finset.range (2 ^ (w + 1)), (if 0 + i < n then a (0 + i) else 0) =
      ∑ i ∈ Finset.range n, a i := by
    simp only [zero_add]
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have heq : (2 : ℝ) ^ v * (halfSum n (w + 1) 0).eval a =
      (2 : ℝ) ^ v / 2 ^ (w + 1) * ∑ i ∈ Finset.range n, a i := by
    rw [hhv, hsplit]
    ring
  obtain ⟨hv, hval⟩ := doubled_spec hh (k := v) (by rw [heq]; exact hsum)
  exact ⟨hv, hval.trans heq⟩

/-- The sum of the first `n` leaves, for `n ≤ 2 ^ (w + 1)`: their average doubled `w + 1` times. -/
@[expose] def sumExpr (n w : ℕ) : NumExpr ℕ :=
  scaledSumExpr (w + 1) n w

/-- **A sum of normalized leaves** with a normalized total is normalized, with the value of the
sum. -/
theorem sumExpr_spec {a : ℕ → ℝ} {n w : ℕ} (hn : n ≤ 2 ^ (w + 1)) (ha : ∀ i < n, |a i| ≤ 1)
    (hsum : |∑ i ∈ Finset.range n, a i| ≤ 1) :
    (sumExpr n w).Valid a ∧ (sumExpr n w).eval a = ∑ i ∈ Finset.range n, a i := by
  have h1 : (2 : ℝ) ^ (w + 1) / 2 ^ (w + 1) = 1 := div_self (by positivity)
  have h := scaledSumExpr_spec (v := w + 1) hn ha (by rwa [h1, one_mul])
  rwa [h1, one_mul] at h

end NumExpr

/-- **The digits of a scaled sum** of `n ≤ 2 ^ (w + 1)` digit streams, in the unit
`2 ^ (w + 1) / 2 ^ v`. -/
@[expose] def scaledSumDigits (v n w : ℕ) (x : ℕ → ℕ → Dig) : ℕ → Dig :=
  (NumExpr.scaledSumExpr v n w).digits x

/-- The digits of a scaled sum of normalized streams with a normalized value represent the
scaled sum. -/
theorem streamVal_scaledSumDigits {v n w : ℕ} (x : ℕ → ℕ → Dig) (hn : n ≤ 2 ^ (w + 1))
    (hx : ∀ i < n, |streamVal fun t => (x i t).val| ≤ 1)
    (hsum : |(2 : ℝ) ^ v / 2 ^ (w + 1) * ∑ i ∈ Finset.range n, streamVal fun t => (x i t).val|
      ≤ 1) :
    (streamVal fun t => (scaledSumDigits v n w x t).val) =
      (2 : ℝ) ^ v / 2 ^ (w + 1) * ∑ i ∈ Finset.range n, streamVal fun t => (x i t).val := by
  obtain ⟨hv, he⟩ := NumExpr.scaledSumExpr_spec hn hx hsum
  rw [scaledSumDigits, NumExpr.streamVal_digits x hv, he]

/-- **The digits of a sum** of `n ≤ 2 ^ (w + 1)` digit streams. -/
@[expose] def sumDigits (n w : ℕ) (x : ℕ → ℕ → Dig) : ℕ → Dig :=
  (NumExpr.sumExpr n w).digits x

/-- The digits of a sum of normalized streams with a normalized total represent the sum. -/
theorem streamVal_sumDigits {n w : ℕ} (x : ℕ → ℕ → Dig) (hn : n ≤ 2 ^ (w + 1))
    (hx : ∀ i < n, |streamVal fun t => (x i t).val| ≤ 1)
    (hsum : |∑ i ∈ Finset.range n, streamVal fun t => (x i t).val| ≤ 1) :
    (streamVal fun t => (sumDigits n w x t).val) =
      ∑ i ∈ Finset.range n, streamVal fun t => (x i t).val := by
  obtain ⟨hv, he⟩ := NumExpr.sumExpr_spec hn hx hsum
  rw [sumDigits, NumExpr.streamVal_digits x hv, he]

end Cslib.SignedDigitStream
