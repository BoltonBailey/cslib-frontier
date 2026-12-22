/-
Copyright (c) 2026 Jonathan Katz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonathan Katz
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Avizienis signed-digit streams and approximation residues

This module formalizes the redundant radix-2 signed-digit stream representation over the alphabet
`{-6, ..., 6}` and the reduction of exact stream generation to mod-`2^q` integer approximation
residues from [OpenAI2026LogSpace, Section 10.1, Lemma 10.1].

A sequence `x : ℕ → ℤ` with `|x j| ≤ 6` represents the real number
`streamVal x = ∑' j, (x j : ℝ) / 2 ^ j`, with finite `K`-place truncation
`streamPrefix x K = ∑ j ∈ range (K + 1), (x j : ℝ) / 2 ^ j` satisfying
`|streamVal x - streamPrefix x K| ≤ 6 / 2 ^ K`.

Conversely, if `|z| ≤ 1` and deterministic integers `N : ℕ → ℤ` satisfy the scaled approximation
bound `|N t - 2 ^ t * z| < 2` for every `t : ℕ`, then the difference digits `diffDigit N 0 = N 0`
and `diffDigit N (t + 1) = N (t + 1) - 2 * N t` belong to `{-6, ..., 6}`, telescope to
`N T / 2 ^ T`, sum to `z`, and can be decoded uniquely from `N t % 2 ^ q` and `N (t - 1) % 2 ^ q`
for any `q ≥ 4`. Moreover, signed floor shifts preserve residues: `(a / 2 ^ s) % 2 ^ q` equals
`(a % 2 ^ (q + s)) / 2 ^ s` for every signed integer `a : ℤ`.

## Main definitions

* `Cslib.SignedDigitStream.IsSignedDigit`, `Cslib.SignedDigitStream.IsSignedStream`: the redundant
  digit alphabet `{-6, ..., 6}` and valid digit streams.
* `Cslib.SignedDigitStream.intPrefix`, `Cslib.SignedDigitStream.streamPrefix`,
  `Cslib.SignedDigitStream.streamVal`: scaled integer prefixes, real finite prefixes, and infinite
  real stream values.
* `Cslib.SignedDigitStream.suffixStream`: zeroed-prefix remainder stream `x - x^{[K]}`.
* `Cslib.SignedDigitStream.IsScaledApprox`, `Cslib.SignedDigitStream.diffDigit`: scaled integer
  approximations `|N t - 2 ^ t * z| < 2` and telescoping difference digits.
* `Cslib.SignedDigitStream.centeredResidue`, `Cslib.SignedDigitStream.decodeDiffResidue`: unique
  signed-digit recovery from mod-`2^q` residues (`q ≥ 4`).

## Main results

* `Cslib.SignedDigitStream.abs_streamVal_sub_streamPrefix_le`: tail error bound `6 / 2 ^ K`.
* `Cslib.SignedDigitStream.abs_mul_streamVal_sub_mul_streamPrefix_le`: the scaled tail error
  `|U x - U x^{[K]}| ≤ θ` once `6 U ≤ θ 2 ^ K`.
* `Cslib.SignedDigitStream.diffDigit_isSignedStream`,
  `Cslib.SignedDigitStream.hasSum_diffDigit`, `Cslib.SignedDigitStream.streamVal_diffDigit`:
  Lemma 10.1 exact stream synthesis from approximations.
* `Cslib.SignedDigitStream.decodeDiffResidue_eq_diffDigit`: Lemma 10.1 mod-`2^q` residue decoding.
* `Cslib.SignedDigitStream.ediv_two_pow_emod_eq`: signed floor-shift congruence modulo `2^q`.

## References

* [OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*][OpenAI2026LogSpace],
  Section 10.1 (Equations (10.1)--(10.4) and Lemma 10.1) and Section 10.3 (Equation (10.11))
  (23 September 2026, revision `7ef5c0cc`, not peer reviewed).
-/

public section

namespace Cslib.SignedDigitStream

open Finset

/-- A redundant radix-2 signed digit in the alphabet `{-6, ..., 6}`. -/
@[expose] def IsSignedDigit (d : ℤ) : Prop := |d| ≤ 6

/-- A stream of redundant radix-2 signed digits in `{-6, ..., 6}`. -/
@[expose] def IsSignedStream (x : ℕ → ℤ) : Prop := ∀ j, IsSignedDigit (x j)

/-- The scaled integer prefix `∑_{j = 0}^K x_j 2^{K - j}` of a digit stream. -/
@[expose] def intPrefix (x : ℕ → ℤ) (K : ℕ) : ℤ :=
  ∑ j ∈ range (K + 1), x j * (2 : ℤ) ^ (K - j)

/-- The real `K`-place prefix `x^{[K]} = ∑_{j = 0}^K x_j 2^{-j}` of a digit stream. -/
@[expose] noncomputable def streamPrefix (x : ℕ → ℤ) (K : ℕ) : ℝ :=
  ∑ j ∈ range (K + 1), (x j : ℝ) / (2 : ℝ) ^ j

/-- The real number `∑_{j = 0}^∞ x_j 2^{-j}` represented by a digit stream. -/
@[expose] noncomputable def streamVal (x : ℕ → ℤ) : ℝ :=
  ∑' j : ℕ, (x j : ℝ) / (2 : ℝ) ^ j

/-- The remainder stream with zeros through place `K` and `x j` for `j > K`. -/
@[expose] def suffixStream (x : ℕ → ℤ) (K : ℕ) (j : ℕ) : ℤ :=
  if j ≤ K then 0 else x j

/-- Deterministic integer approximations `N t` to `2 ^ t * z` within strict error `2`
[OpenAI2026LogSpace, (10.3)]. -/
@[expose] def IsScaledApprox (z : ℝ) (N : ℕ → ℤ) : Prop :=
  ∀ t : ℕ, |(N t : ℝ) - (2 : ℝ) ^ t * z| < 2

/-- Telescoping difference digits `z_0 = N_0` and `z_{t+1} = N_{t+1} - 2 N_t`
[OpenAI2026LogSpace, (10.4)]. -/
@[expose] def diffDigit (N : ℕ → ℤ) : ℕ → ℤ
  | 0 => N 0
  | t + 1 => N (t + 1) - 2 * N t

/-- Centered representative of `r` modulo `2 ^ q` in `(-2 ^ (q - 1), 2 ^ (q - 1)]`. -/
@[expose] def centeredResidue (q : ℕ) (r : ℤ) : ℤ :=
  let m := r % (2 : ℤ) ^ q
  if m ≤ (2 : ℤ) ^ (q - 1) then m else m - (2 : ℤ) ^ q

/-- Decode the place-`t` difference digit solely from the mod-`2^q` residues `rCurr = N_t mod 2^q`
and `rPrev = N_{t-1} mod 2^q` (at `t = 0`, `rPrev` is unused). -/
@[expose] def decodeDiffResidue (q : ℕ) (rCurr rPrev : ℤ) : ℕ → ℤ
  | 0 => centeredResidue q rCurr
  | _ + 1 => centeredResidue q (rCurr - 2 * rPrev)

section DigitBasics

theorem isSignedDigit_iff_le {d : ℤ} : IsSignedDigit d ↔ -6 ≤ d ∧ d ≤ 6 :=
  abs_le

theorem isSignedDigit_iff_mem_Icc {d : ℤ} : IsSignedDigit d ↔ d ∈ Set.Icc (-6 : ℤ) 6 :=
  abs_le

theorem isSignedDigit_zero : IsSignedDigit 0 := by
  simp [IsSignedDigit]

theorem IsSignedDigit.neg {d : ℤ} (hd : IsSignedDigit d) : IsSignedDigit (-d) := by
  simpa only [IsSignedDigit, abs_neg] using hd

theorem isSignedStream_zero : IsSignedStream (fun _ => 0) :=
  fun _ => isSignedDigit_zero

theorem IsSignedStream.neg {x : ℕ → ℤ} (hx : IsSignedStream x) :
    IsSignedStream (fun j => -x j) :=
  fun j => (hx j).neg

theorem IsSignedStream.abs_cast_le {x : ℕ → ℤ} (hx : IsSignedStream x) (j : ℕ) :
    |(x j : ℝ)| ≤ 6 := by
  exact_mod_cast hx j

end DigitBasics

section PrefixesAndConvergence

@[simp]
theorem intPrefix_zero (x : ℕ → ℤ) : intPrefix x 0 = x 0 := by
  simp [intPrefix]

theorem intPrefix_succ (x : ℕ → ℤ) (K : ℕ) :
    intPrefix x (K + 1) = 2 * intPrefix x K + x (K + 1) := by
  unfold intPrefix
  rw [sum_range_succ, Nat.sub_self, pow_zero, mul_one, mul_sum]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [Nat.succ_sub (Nat.lt_succ_iff.mp (mem_range.mp hj)), pow_succ]
  ring

theorem abs_intPrefix_le {x : ℕ → ℤ} (hx : IsSignedStream x) (K : ℕ) :
    |intPrefix x K| ≤ 12 * (2 : ℤ) ^ K - 6 := by
  induction K with
  | zero => simpa [IsSignedDigit] using hx 0
  | succ K ih =>
    rw [intPrefix_succ, pow_succ]
    have hxK : |x (K + 1)| ≤ 6 := hx (K + 1)
    have htri := abs_add_le (2 * intPrefix x K) (x (K + 1))
    rw [abs_mul, abs_of_nonneg (by decide : (0 : ℤ) ≤ 2)] at htri
    omega

@[simp]
theorem streamPrefix_zero (x : ℕ → ℤ) : streamPrefix x 0 = (x 0 : ℝ) := by
  simp [streamPrefix]

theorem streamPrefix_succ (x : ℕ → ℤ) (K : ℕ) :
    streamPrefix x (K + 1) = streamPrefix x K + (x (K + 1) : ℝ) / (2 : ℝ) ^ (K + 1) :=
  sum_range_succ (fun j => (x j : ℝ) / (2 : ℝ) ^ j) (K + 1)

theorem streamPrefix_eq_intPrefix_div (x : ℕ → ℤ) (K : ℕ) :
    streamPrefix x K = (intPrefix x K : ℝ) / (2 : ℝ) ^ K := by
  induction K with
  | zero =>
    simp [streamPrefix_zero, intPrefix_zero]
  | succ K ih =>
    rw [streamPrefix_succ, ih, intPrefix_succ]
    push_cast
    field_simp
    ring

theorem abs_streamPrefix_le {x : ℕ → ℤ} (hx : IsSignedStream x) (K : ℕ) :
    |streamPrefix x K| ≤ 12 - 6 / (2 : ℝ) ^ K := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  rw [streamPrefix_eq_intPrefix_div, abs_div, abs_of_pos h2, div_le_iff₀ h2]
  have hint : |(intPrefix x K : ℝ)| ≤ 12 * (2 : ℝ) ^ K - 6 := by
    exact_mod_cast abs_intPrefix_le hx K
  exact hint.trans_eq (by field_simp)

theorem IsSignedStream.summable {x : ℕ → ℤ} (hx : IsSignedStream x) :
    Summable (fun j : ℕ => (x j : ℝ) / (2 : ℝ) ^ j) := by
  refine Summable.of_norm_bounded (summable_geometric_two.mul_left 6) fun j => ?_
  have h2 : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_of_pos h2, one_div_pow, mul_one_div]
  exact div_le_div_of_nonneg_right (hx.abs_cast_le j) h2.le

/-- **Tail truncation bound** [OpenAI2026LogSpace, (10.2)]: truncating a signed-digit stream after
place `K` incurs error at most `6 / 2 ^ K`. -/
theorem abs_streamVal_sub_streamPrefix_le {x : ℕ → ℤ} (hx : IsSignedStream x) (K : ℕ) :
    |streamVal x - streamPrefix x K| ≤ 6 / (2 : ℝ) ^ K := by
  have hsub : streamVal x - streamPrefix x K =
      ∑' m : ℕ, (x (m + (K + 1)) : ℝ) / (2 : ℝ) ^ (m + (K + 1)) := by
    have := hx.summable.sum_add_tsum_nat_add (K + 1)
    unfold streamVal streamPrefix
    linarith
  rw [hsub, ← Real.norm_eq_abs]
  have hgeom : HasSum (fun m : ℕ => (6 / (2 : ℝ) ^ (K + 1)) * (1 / 2 : ℝ) ^ m)
      (6 / (2 : ℝ) ^ K) := by
    convert hasSum_geometric_two.mul_left (6 / (2 : ℝ) ^ (K + 1)) using 1
    field_simp
    ring
  refine tsum_of_norm_bounded hgeom fun m => ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m + (K + 1))),
    pow_add, one_div_pow]
  calc |(x (m + (K + 1)) : ℝ)| / ((2 : ℝ) ^ m * (2 : ℝ) ^ (K + 1))
      ≤ 6 / ((2 : ℝ) ^ m * (2 : ℝ) ^ (K + 1)) := by gcongr; exact hx.abs_cast_le _
    _ = 6 / (2 : ℝ) ^ (K + 1) * (1 / (2 : ℝ) ^ m) := by ring

/-- **Scaled tail truncation bound.** Truncating a signed-digit stream scaled by `0 ≤ U` after
place `K` incurs error at most `θ` once `6 U ≤ θ 2 ^ K`. -/
theorem abs_mul_streamVal_sub_mul_streamPrefix_le {x : ℕ → ℤ} (hx : IsSignedStream x) {U θ : ℝ}
    {K : ℕ} (hU : 0 ≤ U) (hK : 6 * U ≤ θ * 2 ^ K) :
    |U * streamVal x - U * streamPrefix x K| ≤ θ := by
  rw [← mul_sub, abs_mul, abs_of_nonneg hU]
  calc U * |streamVal x - streamPrefix x K|
      ≤ U * (6 / 2 ^ K) := mul_le_mul_of_nonneg_left (abs_streamVal_sub_streamPrefix_le hx K) hU
    _ = 6 * U / 2 ^ K := by ring
    _ ≤ θ := (div_le_iff₀ (by positivity)).mpr hK

theorem abs_streamVal_le_twelve {x : ℕ → ℤ} (hx : IsSignedStream x) :
    |streamVal x| ≤ 12 := by
  have h0 : |streamVal x - streamPrefix x 0| ≤ 6 := by
    simpa only [pow_zero, div_one] using abs_streamVal_sub_streamPrefix_le hx 0
  have hp0 : |streamPrefix x 0| ≤ 6 := by simpa only [streamPrefix_zero] using hx.abs_cast_le 0
  linarith [abs_sub_abs_le_abs_sub (streamVal x) (streamPrefix x 0)]

theorem suffixStream_isSignedStream {x : ℕ → ℤ} (hx : IsSignedStream x) (K : ℕ) :
    IsSignedStream (suffixStream x K) := fun j => by
  by_cases hj : j ≤ K <;> simp [suffixStream, hj, isSignedDigit_zero, hx j]

theorem streamPrefix_suffixStream_le (x : ℕ → ℤ) {K M : ℕ} (hM : M ≤ K) :
    streamPrefix (suffixStream x K) M = 0 :=
  sum_eq_zero fun j hj => by
    simp [suffixStream, (Nat.lt_succ_iff.mp (mem_range.mp hj)).trans hM]

theorem streamVal_suffixStream {x : ℕ → ℤ} (hx : IsSignedStream x) (K : ℕ) :
    streamVal (suffixStream x K) = streamVal x - streamPrefix x K := by
  have hsx := hx.summable.sum_add_tsum_nat_add (K + 1)
  have hss := (suffixStream_isSignedStream hx K).summable.sum_add_tsum_nat_add (K + 1)
  have htail : (fun m : ℕ => (suffixStream x K (m + (K + 1)) : ℝ) / (2 : ℝ) ^ (m + (K + 1))) =
      fun m : ℕ => (x (m + (K + 1)) : ℝ) / (2 : ℝ) ^ (m + (K + 1)) :=
    funext fun m => by simp [suffixStream, not_le_of_gt (Nat.lt_add_left m (Nat.lt_succ_self K))]
  have hp0 : ∑ j ∈ range (K + 1), (suffixStream x K j : ℝ) / (2 : ℝ) ^ j = 0 :=
    streamPrefix_suffixStream_le x le_rfl
  rw [hp0, zero_add, htail] at hss
  unfold streamVal streamPrefix
  linarith

end PrefixesAndConvergence

section ResidueStream

theorem abs_diffDigit_zero_le {z : ℝ} {N : ℕ → ℤ} (hz : |z| ≤ 1) (hN : IsScaledApprox z N) :
    |diffDigit N 0| ≤ 2 := by
  have h0 : |(N 0 : ℝ) - z| < 2 := by simpa only [pow_zero, one_mul] using hN 0
  have hint : |N 0| < 3 := by
    exact_mod_cast (by linarith [abs_sub_abs_le_abs_sub (N 0 : ℝ) z] : |(N 0 : ℝ)| < 3)
  simpa only [diffDigit] using Int.le_of_lt_add_one hint

theorem abs_diffDigit_succ_le {z : ℝ} {N : ℕ → ℤ} (hN : IsScaledApprox z N) (t : ℕ) :
    |diffDigit N (t + 1)| ≤ 5 := by
  have hdecomp : (diffDigit N (t + 1) : ℝ) =
      ((N (t + 1) : ℝ) - (2 : ℝ) ^ (t + 1) * z) - 2 * ((N t : ℝ) - (2 : ℝ) ^ t * z) := by
    unfold diffDigit; push_cast; ring
  have habs : |(diffDigit N (t + 1) : ℝ)| < 6 := by
    rw [hdecomp]
    have htri := abs_sub ((N (t + 1) : ℝ) - (2 : ℝ) ^ (t + 1) * z)
      (2 * ((N t : ℝ) - (2 : ℝ) ^ t * z))
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri
    linarith [hN t, hN (t + 1)]
  have hint : |diffDigit N (t + 1)| < 6 := by exact_mod_cast habs
  omega

/-- **Lemma 10.1 (digit range)** [OpenAI2026LogSpace, Lemma 10.1]: difference digits of any scaled
approximation to `z ∈ [-1, 1]` lie in `{-6, ..., 6}` (indeed `|z_0| ≤ 2` and `|z_{t+1}| ≤ 5`). -/
theorem diffDigit_isSignedStream {z : ℝ} {N : ℕ → ℤ} (hz : |z| ≤ 1) (hN : IsScaledApprox z N) :
    IsSignedStream (diffDigit N)
  | 0 => (abs_diffDigit_zero_le hz hN).trans (by decide)
  | t + 1 => (abs_diffDigit_succ_le hN t).trans (by decide)

theorem intPrefix_diffDigit (N : ℕ → ℤ) (T : ℕ) :
    intPrefix (diffDigit N) T = N T := by
  induction T with
  | zero =>
    simp [intPrefix_zero, diffDigit]
  | succ T ih =>
    rw [intPrefix_succ, ih, diffDigit]
    ring

theorem streamPrefix_diffDigit (N : ℕ → ℤ) (T : ℕ) :
    streamPrefix (diffDigit N) T = (N T : ℝ) / (2 : ℝ) ^ T := by
  rw [streamPrefix_eq_intPrefix_div, intPrefix_diffDigit]

theorem abs_streamPrefix_diffDigit_sub_lt {z : ℝ} {N : ℕ → ℤ}
    (hN : IsScaledApprox z N) (T : ℕ) :
    |streamPrefix (diffDigit N) T - z| < 2 / (2 : ℝ) ^ T := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ T := by positivity
  rw [streamPrefix_diffDigit, div_sub' hpos.ne', abs_div, abs_of_pos hpos]
  exact div_lt_div_of_pos_right (hN T) hpos

/-- **Lemma 10.1 (exact representation)** [OpenAI2026LogSpace, Lemma 10.1]: the difference digits
of `N` sum to `z`. -/
theorem streamVal_diffDigit {z : ℝ} {N : ℕ → ℤ} (hz : |z| ≤ 1) (hN : IsScaledApprox z N) :
    streamVal (diffDigit N) = z := by
  by_contra hne
  obtain ⟨T, hT⟩ := exists_pow_lt_of_lt_one
    (div_pos (abs_sub_pos.mpr hne) (by norm_num : (0 : ℝ) < 8))
    (by norm_num : (1 / 2 : ℝ) < 1)
  have h1 := abs_streamVal_sub_streamPrefix_le (diffDigit_isSignedStream hz hN) T
  have h2 := abs_streamPrefix_diffDigit_sub_lt hN T
  have h8 : (8 : ℝ) * (1 / (2 : ℝ) ^ T) = 6 / (2 : ℝ) ^ T + 2 / (2 : ℝ) ^ T := by ring
  rw [one_div_pow] at hT
  linarith [abs_sub_le (streamVal (diffDigit N)) (streamPrefix (diffDigit N) T) z]

theorem hasSum_diffDigit {z : ℝ} {N : ℕ → ℤ} (hz : |z| ≤ 1) (hN : IsScaledApprox z N) :
    HasSum (fun j : ℕ => (diffDigit N j : ℝ) / (2 : ℝ) ^ j) z := by
  rw [← streamVal_diffDigit hz hN]
  exact (diffDigit_isSignedStream hz hN).summable.hasSum

@[simp]
theorem centeredResidue_emod (q : ℕ) (r : ℤ) :
    centeredResidue q (r % (2 : ℤ) ^ q) = centeredResidue q r := by
  simp only [centeredResidue, Int.emod_emod]

theorem centeredResidue_eq_self {q : ℕ} (hq : 4 ≤ q) {d : ℤ} (hd : IsSignedDigit d) :
    centeredResidue q d = d := by
  unfold centeredResidue
  have hq1 : (8 : ℤ) ≤ (2 : ℤ) ^ (q - 1) :=
    (by decide : (8 : ℤ) = 2 ^ 3).trans_le (pow_le_pow_right₀ (by decide) (by omega))
  have hpow : (2 : ℤ) ^ q = 2 * (2 : ℤ) ^ (q - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hd_bounds := isSignedDigit_iff_le.mp hd
  by_cases hd0 : 0 ≤ d
  · rw [Int.emod_eq_of_lt hd0 (by omega), ite_eq_left (by omega)]
  · rw [← Int.add_emod_right d ((2 : ℤ) ^ q), Int.emod_eq_of_lt (by omega) (by omega),
      ite_eq_right (by omega), add_sub_cancel_right]

/-- **Lemma 10.1 (residue decoding)** [OpenAI2026LogSpace, Lemma 10.1]: for `q ≥ 4`, the place-`t`
difference digit is uniquely determined by `N t % 2 ^ q` and `N (t - 1) % 2 ^ q`. -/
theorem decodeDiffResidue_eq_diffDigit {q : ℕ} (hq : 4 ≤ q) {z : ℝ} {N : ℕ → ℤ}
    (hz : |z| ≤ 1) (hN : IsScaledApprox z N) (t : ℕ) :
    decodeDiffResidue q (N t % (2 : ℤ) ^ q) (N (t - 1) % (2 : ℤ) ^ q) t = diffDigit N t := by
  have hdig : IsSignedDigit (diffDigit N t) := diffDigit_isSignedStream hz hN t
  cases t with
  | zero =>
    simpa only [decodeDiffResidue, centeredResidue_emod, diffDigit] using
      centeredResidue_eq_self hq hdig
  | succ t =>
    have hmod : (N (t + 1) % (2 : ℤ) ^ q - 2 * (N t % (2 : ℤ) ^ q)) % (2 : ℤ) ^ q =
        diffDigit N (t + 1) % (2 : ℤ) ^ q := by
      simp [diffDigit, Int.sub_emod, Int.mul_emod]
    rw [decodeDiffResidue, Nat.add_sub_cancel, ← centeredResidue_emod, hmod, centeredResidue_emod]
    exact centeredResidue_eq_self hq hdig

/-- **Signed floor-shift residue identity** [OpenAI2026LogSpace, (10.11)]: discarding the low `s`
bits of the canonical `(q + s)`-bit Euclidean residue computes the mod-`2^q` residue of the signed
floor quotient `a / 2 ^ s` for every signed integer `a : ℤ`. -/
theorem ediv_two_pow_emod_eq (a : ℤ) (q s : ℕ) :
    (a / (2 : ℤ) ^ s) % (2 : ℤ) ^ q = (a % (2 : ℤ) ^ (q + s)) / (2 : ℤ) ^ s := by
  have hs_pos : (0 : ℤ) < (2 : ℤ) ^ s := by positivity
  have hqs_pos : (0 : ℤ) < (2 : ℤ) ^ (q + s) := by positivity
  have hpow : (2 : ℤ) ^ (q + s) = (2 : ℤ) ^ s * (2 : ℤ) ^ q := by rw [pow_add, mul_comm]
  have hediv : a / (2 : ℤ) ^ s =
      (a % (2 : ℤ) ^ (q + s)) / (2 : ℤ) ^ s + (2 : ℤ) ^ q * (a / (2 : ℤ) ^ (q + s)) := by
    conv_lhs => rw [← Int.mul_ediv_add_emod a ((2 : ℤ) ^ (q + s)), hpow, mul_assoc, add_comm]
    rw [Int.add_mul_ediv_left _ _ hs_pos.ne', ← hpow]
  have hdiv0 : 0 ≤ (a % (2 : ℤ) ^ (q + s)) / (2 : ℤ) ^ s :=
    Int.ediv_nonneg (Int.emod_nonneg a hqs_pos.ne') hs_pos.le
  have hdivlt : (a % (2 : ℤ) ^ (q + s)) / (2 : ℤ) ^ s < (2 : ℤ) ^ q :=
    Int.ediv_lt_of_lt_mul hs_pos (by rw [mul_comm, ← hpow]; exact Int.emod_lt_of_pos a hqs_pos)
  rw [hediv, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hdiv0 hdivlt]

end ResidueStream

end Cslib.SignedDigitStream
