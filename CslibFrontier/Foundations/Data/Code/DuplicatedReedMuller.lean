/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Binary
public import CslibFrontier.Foundations.Data.Code.Concatenation
public import CslibFrontier.Foundations.Data.Code.Hadamard
public import CslibFrontier.Foundations.Data.Code.NearestDecoding
import CslibFrontier.Foundations.Data.Hamming

/-!
# The duplicated first-order Reed–Muller code used by HQC

HQC uses the binary first-order Reed–Muller code `RM(1, 7)`, with parameters
`[128, 8, 64]`, as its inner code.  Each encoded byte is repeated `μ` times; the HQC-1
parameter set uses `μ = 3`, while HQC-3 and HQC-5 use `μ = 5`.  This gives the
`[384, 8, 192]` and `[640, 8, 320]` duplicated codes [HQC2026, §3.5.3, pp. 32–37].

The source decoder sums the repeated received bits, applies the Walsh–Hadamard transform,
subtracts `64 * μ` from its constant coefficient, and scans the coefficient magnitudes using a
strict comparison.  Consequently the first (smallest) index wins a tie.  A positive selected
coefficient sets the most significant message bit.

The byte layout is the one specified immediately before `RM.Encode` on p. 32 and in its lines
2–5 on p. 34: byte bit `7` is the affine constant and byte bits `0,…,6` are the coefficients of
the corresponding binary column bits.  `drmEncode` matches the repetition in `dRM.Encode`,
lines 2–6 (p. 33); `drmExpandAndSum` matches
`dRM.Decode.ExpandAndSum`, lines 2–6 (p. 35); `drmHadamardTransform` and the zero-coefficient
correction match `dRM.Decode.Hadamard`, lines 4–15 (p. 36); and `drmFindPeak`/`drmDecode` match
the strict scan and sign step in `dRM.Decode.FindPeaks`, lines 4–12 (p. 37).

This module exposes the typed bit-word and source-byte-layout mathematics of that codec.  Packing
whole messages into byte arrays / executable word realization (tracked in `#5785`) and the
shortened Reed–Solomon outer code (tracked in `#5551`) are separate layers.  In particular, it
does not yet compose the actual outer decoder or establish the Model-2 calculation in §6.1.4,
Equation (9), or the numerical failure probabilities in Table 16 (tracked under `#4987`, `#5551`,
and `#5785`).

## Main definitions

* `Cslib.Code.RMMessage`: one source byte as a sign bit and seven-bit slope.
* `Cslib.Code.rmMessageByteEquiv`: the exact source-byte layout.
* `Cslib.Code.rmEncode`: the `RM(1, 7)` affine evaluation word.
* `Cslib.Code.drmEncode`: multiplicity-parameterized duplication.
* `Cslib.Code.drmExpandAndSum`, `Cslib.Code.drmHadamardTransform`,
  `Cslib.Code.drmHadamardCoeff`: the source decoder's summed bits, staged transform and corrected
  coefficients.
* `Cslib.Code.drmDecode`: the deterministic smallest-peak decoder.

## Main results

* `Cslib.Code.drmDecode_isNearestDecoder`: the source decoder chooses a nearest duplicated
  Reed–Muller codeword.
* `Cslib.Code.drmDecode_add_eq_of_two_mul_weight_lt`: errors of weight `e` decode correctly when
  `2 * e < 64 * μ`.

## References

* [HQC specification, version 5.1][HQC2026], §3.5.3, pp. 32–37.
-/

@[expose] public section

namespace Cslib.Code

open Finset Matrix Cslib.BitString

/-- A byte for `RM(1, 7)`: the most significant bit is the affine constant and the remaining
seven bits select the linear character. -/
structure RMMessage where
  /-- The most significant source-byte bit. -/
  sign : Bool
  /-- The seven low source-byte bits, read least-significant bit first. -/
  slope : BitString 7
  deriving DecidableEq

/-- A source byte is equivalently its sign bit paired with its seven low bits. -/
def rmMessageEquiv : RMMessage ≃ Bool × BitString 7 where
  toFun m := (m.sign, m.slope)
  invFun m := ⟨m.1, m.2⟩
  left_inv m := by cases m; rfl
  right_inv m := by cases m; rfl

/-- The exact source-byte layout: the sign is bit `7` (the most significant bit), while slope
coordinate `i` is byte bit `i` for `0 ≤ i < 7`. -/
def rmMessageByteEquiv : RMMessage ≃ BitString 8 :=
  rmMessageEquiv.trans (Fin.snocEquiv fun _ : Fin 8 => Bool)

@[simp]
theorem rmMessageByteEquiv_apply_last (m : RMMessage) :
    rmMessageByteEquiv m (Fin.last 7) = m.sign := by
  simp [rmMessageByteEquiv, rmMessageEquiv, Fin.snoc]

@[simp]
theorem rmMessageByteEquiv_apply_castSucc (m : RMMessage) (i : Fin 7) :
    rmMessageByteEquiv m i.castSucc = m.slope i := by
  simp [rmMessageByteEquiv, rmMessageEquiv]

instance : Fintype RMMessage := Fintype.ofEquiv (Bool × BitString 7) rmMessageEquiv.symm

/-- The 128 evaluation points of `RM(1, 7)`. -/
abbrev RMPoint := BitString 7

/-- One `RM(1, 7)` codeword. -/
abbrev RMWord := RMPoint → Bool

/-- A Reed–Muller word repeated `μ` times. -/
abbrev DRMWord (μ : ℕ) := Fin μ × RMPoint → Bool

/-- The source's `RM.Encode`: evaluate the affine Boolean function named by the byte. -/
def rmEncode (m : RMMessage) : RMWord :=
  fun x => m.sign ^^ hadamardCode m.slope x

/-- The source generator-matrix multiplication, stated in byte coordinates: byte bit `7`
multiplies the all-one row, while byte bit `i` multiplies coordinate `i` of the binary column.
Thus this also records the reversal between the source's top-to-bottom matrix rows and its
least-significant-bit-first byte indices. -/
theorem rmEncode_apply_generatorMatrix (m : RMMessage) (x : RMPoint) :
    rmEncode m x = (rmMessageByteEquiv m (Fin.last 7) ^^
      ∑ i : Fin 7, (rmMessageByteEquiv m i.castSucc && x i)) := by
  simp only [rmEncode, rmMessageByteEquiv_apply_last, rmMessageByteEquiv_apply_castSucc,
    hadamardCode_apply, dotProduct, Bool.mul_eq_and]

/-- The source's `dRM.Encode`: repeat the same `RM(1, 7)` word `μ` times. -/
def drmEncode (μ : ℕ) (m : RMMessage) : DRMWord μ :=
  fun x => rmEncode m x.2

/-- `RM.Encode` with zero slope is the constant sign word. -/
@[simp]
theorem rmEncode_zero_slope (b : Bool) : rmEncode ⟨b, 0⟩ = fun _ => b :=
  funext fun _ => by simp [rmEncode, Bool.zero_eq_false]

/-- The encoder is the Hadamard word shifted by the source byte's most significant bit. -/
theorem rmEncode_eq_add_hadamardCode (m : RMMessage) :
    rmEncode m = (fun _ => m.sign) + hadamardCode m.slope :=
  funext fun _ => rfl

/-- The 128 points of `RM(1, 7)`. -/
theorem card_rmPoint : Fintype.card RMPoint = 128 := by
  simp [RMPoint]

/-- A duplicated word has `128 * μ` bits. -/
theorem card_drmWordIndex (μ : ℕ) : Fintype.card (Fin μ × RMPoint) = 128 * μ := by
  rw [Fintype.card_prod, Fintype.card_fin, card_rmPoint, mul_comm]

/-- Duplication does not change the bit within any repeated block. -/
@[simp]
theorem drmEncode_apply (μ : ℕ) (m : RMMessage) (r : Fin μ) (x : RMPoint) :
    drmEncode μ m (r, x) = rmEncode m x :=
  rfl

/-- The source's `dRM.Decode.ExpandAndSum`: count the received one-bits at each of the 128
positions across all duplicated blocks. -/
def drmExpandAndSum {μ : ℕ} (w : DRMWord μ) (x : RMPoint) : ℤ :=
  ∑ r : Fin μ, (w (r, x)).toNat

/-- A Walsh character, represented by `+1` for Boolean inner product zero and `-1` for one. -/
def walshSign {n : ℕ} (a x : BitString n) : ℤ :=
  if a ⬝ᵥ x then -1 else 1

/-- The in-place butterfly computation in `dRM.Decode.Hadamard`, expressed recursively: first
combine adjacent entries (coordinate `0`, the least significant index bit), then perform the
remaining stages on the two resulting halves.  At width `7` this is exactly the source's seven
Walsh–Hadamard rounds. -/
def drmHadamardTransform : {n : ℕ} → (BitString n → ℤ) → BitString n → ℤ
  | 0, v, a => v a
  | _n + 1, v, a =>
      let v₀ := fun x => v (Fin.cons false x)
      let v₁ := fun x => v (Fin.cons true x)
      if a 0 then
        drmHadamardTransform (fun x => v₀ x - v₁ x) (Fin.tail a)
      else
        drmHadamardTransform (fun x => v₀ x + v₁ x) (Fin.tail a)

private theorem sum_bitString_succ {n : ℕ} (f : BitString (n + 1) → ℤ) :
    (∑ x, f x) = ∑ y : BitString n, (f (Fin.cons false y) + f (Fin.cons true y)) := by
  rw [← Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (n + 1) => Bool) _ _ fun _ => rfl,
    Fintype.sum_prod_type, Fintype.sum_bool, add_comm, ← sum_add_distrib]
  rfl

private theorem walshSign_cons {n : ℕ} (b c : Bool) (a x : BitString n) :
    walshSign (Fin.cons b a) (Fin.cons c x) =
      (if b && c then -1 else 1) * walshSign a x := by
  simp only [walshSign, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Bool.mul_eq_and, Bool.add_eq_xor]
  cases b <;> cases c <;> cases (∑ i, (a i && x i)) <;> rfl

/-- The staged transform computes the direct Walsh correlation.  This pins the source's butterfly
implementation to the mathematical transform used in the decoder proof. -/
theorem drmHadamardTransform_eq_sum {n : ℕ} (v : BitString n → ℤ) (a : BitString n) :
    drmHadamardTransform v a = ∑ x, walshSign a x * v x := by
  induction n with
  | zero =>
    simpa [drmHadamardTransform, walshSign, dotProduct] using
      (Fintype.sum_subsingleton (fun x => walshSign a x * v x) a).symm
  | succ n ih =>
    rw [← Fin.cons_self_tail a]
    cases a 0 <;> simp only [drmHadamardTransform, Fin.cons_zero, Fin.tail_cons,
      Bool.false_eq_true, ite_false, ite_true, ih, sum_bitString_succ, walshSign_cons,
      Bool.and_false, Bool.and_true] <;> exact sum_congr rfl fun _ _ => by ring

/-- The corrected Walsh–Hadamard coefficient used by the source decoder.  The subtraction at
the zero slope is line 15 of `dRM.Decode.Hadamard`. -/
def drmHadamardCoeff {μ : ℕ} (w : DRMWord μ) (a : RMPoint) : ℤ :=
  drmHadamardTransform (drmExpandAndSum w) a -
    if a = 0 then 64 * μ else 0

/-- The corrected coefficient at `a` is the distance from the received word to the unsigned
affine word of slope `a`, centered at half the duplicated block length. -/
theorem drmHadamardCoeff_eq_hammingDist_sub {μ : ℕ} (w : DRMWord μ) (a : RMPoint) :
    drmHadamardCoeff w a =
      (hammingDist (drmEncode μ ⟨false, a⟩) w : ℤ) - 64 * μ := by
  have hsum : (∑ x : RMPoint, walshSign a x * drmExpandAndSum w x) =
      (hammingDist (drmEncode μ ⟨false, a⟩) w : ℤ) - μ * #{x | a ⬝ᵥ x = true} := by
    have hμ (c : ℤ) : (μ : ℤ) * c = ∑ _r : Fin μ, c := by simp
    rw [hammingDist, ← Finset.sum_boole (R := ℤ), ← Finset.sum_boole (R := ℤ),
      Fintype.sum_prod_type_right, mul_sum, ← sum_sub_distrib]
    simp only [drmExpandAndSum, mul_sum, hμ, ← sum_sub_distrib, walshSign, drmEncode_apply,
      rmEncode, Bool.false_xor, hadamardCode_apply]
    exact sum_congr rfl fun x _ => sum_congr rfl fun r _ => by
      cases a ⬝ᵥ x <;> cases w (r, x) <;> decide
  have hcard : #{x | a ⬝ᵥ x = true} = if a = 0 then 0 else 64 := by
    grind [Fintype.card_fin 7 ▸ two_mul_card_dotProduct_eq_true_add a]
  rw [drmHadamardCoeff, drmHadamardTransform_eq_sum, hsum, hcard]
  split_ifs <;> push_cast <;> ring

/-- The largest absolute corrected Hadamard coefficient. -/
def drmPeakMagnitude {μ : ℕ} (w : DRMWord μ) : ℕ :=
  (univ.image fun a : RMPoint => (drmHadamardCoeff w a).natAbs).max' <| by
    simp

/-- Slopes attaining the largest corrected coefficient magnitude. -/
def drmPeakSlopes {μ : ℕ} (w : DRMWord μ) : Finset RMPoint :=
  univ.filter fun a => (drmHadamardCoeff w a).natAbs = drmPeakMagnitude w

theorem drmPeakSlopes_nonempty {μ : ℕ} (w : DRMWord μ) :
    (drmPeakSlopes w).Nonempty := by
  obtain ⟨a, ha, hval⟩ := mem_image.mp
    (max'_mem (univ.image fun a : RMPoint => (drmHadamardCoeff w a).natAbs) (by simp))
  exact ⟨a, mem_filter.2 ⟨ha, hval⟩⟩

/-- The source's strict left-to-right peak scan: the smallest slope attaining maximum absolute
coefficient. -/
def drmFindPeak {μ : ℕ} (w : DRMWord μ) : RMPoint :=
  (BitString.equivFin 7).symm <|
    ((drmPeakSlopes w).image (BitString.equivFin 7)).min' <| (drmPeakSlopes_nonempty w).image _

theorem drmFindPeak_mem_peakSlopes {μ : ℕ} (w : DRMWord μ) :
    drmFindPeak w ∈ drmPeakSlopes w := by
  obtain ⟨a, ha, heq⟩ := mem_image.mp
    (min'_mem _ ((drmPeakSlopes_nonempty w).image (BitString.equivFin 7)))
  simpa only [drmFindPeak, ← heq, Equiv.symm_apply_apply] using ha

/-- If slope zero attains the maximum magnitude, the strict left-to-right scan returns it,
including when other slopes tie it. -/
theorem drmFindPeak_eq_zero_of_max {μ : ℕ} (w : DRMWord μ)
    (hmax : ∀ a, (drmHadamardCoeff w a).natAbs ≤ (drmHadamardCoeff w 0).natAbs) :
    drmFindPeak w = 0 := by
  have h0 : BitString.equivFin 7 (0 : RMPoint) = 0 := Fin.ext (BitString.val_equivFin_false 7)
  have hmem : (0 : Fin 128) ∈ (drmPeakSlopes w).image (BitString.equivFin 7) :=
    h0 ▸ mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _,
      (le_antisymm (max'_le _ _ _ (forall_mem_image.2 fun a _ => hmax a))
        (le_max' _ _ (mem_image_of_mem (fun a => (drmHadamardCoeff w a).natAbs)
          (mem_univ 0)))).symm⟩)
  rw [drmFindPeak, le_antisymm (min'_le _ _ hmem) (Fin.zero_le _), ← h0, Equiv.symm_apply_apply]

/-- The selected peak has coefficient magnitude at least that of every slope. -/
theorem drmHadamardCoeff_natAbs_le_findPeak {μ : ℕ} (w : DRMWord μ) (a : RMPoint) :
    (drmHadamardCoeff w a).natAbs ≤ (drmHadamardCoeff w (drmFindPeak w)).natAbs :=
  (le_max' _ _ (mem_image_of_mem _ (mem_univ a))).trans_eq
    (mem_filter.mp (drmFindPeak_mem_peakSlopes w)).2.symm

private theorem hammingDist_not_left_add {I : Type*} [Fintype I] (f g : I → Bool) :
    hammingDist (fun i => !f i) g + hammingDist f g = Fintype.card I := by
  have hnot : ∀ a b : Bool, (!a ≠ b) ↔ (a = b) := by decide
  simpa [hammingDist, hnot] using card_filter_eq_add_hammingDist f g

private theorem hammingDist_drmEncode_true_add_false {μ : ℕ} (w : DRMWord μ) (a : RMPoint) :
    hammingDist (drmEncode μ ⟨true, a⟩) w +
        hammingDist (drmEncode μ ⟨false, a⟩) w = 128 * μ := by
  rw [show drmEncode μ ⟨true, a⟩ = fun i => !drmEncode μ ⟨false, a⟩ i from
      funext fun _ => by simp [drmEncode, rmEncode],
    hammingDist_not_left_add, card_drmWordIndex]

/-- At the encoded slope, the corrected coefficient is `-64 * μ` for a clear source sign bit and
`64 * μ` for a set sign bit.  This pins the source decoder's coefficient-sign convention. -/
theorem drmHadamardCoeff_encode (μ : ℕ) (m : RMMessage) :
    drmHadamardCoeff (drmEncode μ m) m.slope =
      if m.sign then (64 * μ : ℤ) else -(64 * μ : ℤ) := by
  rcases m with ⟨b, a⟩
  have htotal := hammingDist_drmEncode_true_add_false (drmEncode μ ⟨true, a⟩) a
  cases b <;> simp [drmHadamardCoeff_eq_hammingDist_sub] at htotal ⊢
  omega

/-- The source's deterministic best-effort duplicated Reed–Muller decoder. -/
def drmDecode {μ : ℕ} (w : DRMWord μ) : RMMessage :=
  let a := drmFindPeak w
  ⟨0 < drmHadamardCoeff w a, a⟩

/-- The source decoder chooses a nearest duplicated Reed–Muller codeword.  Its strict peak update
fixes one deterministic member when several messages are tied. -/
theorem drmDecode_isNearestDecoder (μ : ℕ) :
    BitString.IsNearestDecoder (drmEncode μ) drmDecode := fun w ⟨b, a⟩ => by
  have := drmHadamardCoeff_eq_hammingDist_sub w (drmFindPeak w)
  have := hammingDist_drmEncode_true_add_false w (drmFindPeak w)
  have := drmHadamardCoeff_eq_hammingDist_sub w a
  have := hammingDist_drmEncode_true_add_false w a
  have := drmHadamardCoeff_natAbs_le_findPeak w a
  by_cases hpos : 0 < drmHadamardCoeff w (drmFindPeak w) <;> cases b <;>
    simp only [drmDecode, hpos, decide_true, decide_false] <;> omega

private theorem hammingDist_rmEncode (m m' : RMMessage) :
    hammingDist (rmEncode m) (rmEncode m') =
      if m.slope = m'.slope then (if m.sign = m'.sign then 0 else 128) else 64 := by
  rcases m, m' with ⟨⟨b, a⟩, ⟨b', a'⟩⟩
  rw [← hammingDist_add_left (fun _ => b'),
    show (fun _ => b') + rmEncode ⟨b, a⟩ =
        if b = b' then hadamardCode a else fun x => !hadamardCode a x from
      funext fun _ => by cases b <;> cases b' <;> simp [rmEncode, Bool.add_eq_xor],
    show (fun _ => b') + rmEncode ⟨b', a'⟩ = hadamardCode a' from
      funext fun _ => by cases b' <;> simp [rmEncode, Bool.add_eq_xor]]
  have hnot := card_rmPoint ▸ hammingDist_not_left_add (hadamardCode a) (hadamardCode a')
  rcases eq_or_ne a a' with rfl | ha
  · split_ifs <;> simp_all
  · grind [Fintype.card_fin 7 ▸ two_mul_hammingDist_hadamardCode ha]

/-- Distinct affine `RM(1, 7)` messages have Hamming distance at least `64`. -/
theorem sixtyFour_le_hammingDist_rmEncode {m m' : RMMessage} (hmm' : m ≠ m') :
    64 ≤ hammingDist (rmEncode m) (rmEncode m') := by
  rcases m, m' with ⟨⟨b, a⟩, ⟨b', a'⟩⟩
  rw [hammingDist_rmEncode]
  split_ifs <;> simp_all

/-- Duplication multiplies the inner Reed–Muller distance by its parameter `μ`. -/
theorem hammingDist_drmEncode (μ : ℕ) (m m' : RMMessage) :
    hammingDist (drmEncode μ m) (drmEncode μ m') =
      μ * hammingDist (rmEncode m) (rmEncode m') :=
  (hammingDist_concat rmEncode (fun _ : Fin μ => m) (fun _ => m')).trans (by simp)

/-- Messages with distinct slopes are exactly `64 * μ` bits apart, independently of their sign
bits.  Thus the lower bound is attained for every positive multiplicity. -/
theorem hammingDist_drmEncode_of_slope_ne (μ : ℕ) {m m' : RMMessage}
    (hslopes : m.slope ≠ m'.slope) :
    hammingDist (drmEncode μ m) (drmEncode μ m') = 64 * μ := by
  rw [hammingDist_drmEncode, hammingDist_rmEncode, ite_eq_right hslopes, mul_comm]

/-- Distinct messages in the multiplicity-`μ` code are at distance at least `64 * μ`. -/
theorem sixtyFour_mul_le_hammingDist_drmEncode (μ : ℕ) {m m' : RMMessage} (hmm' : m ≠ m') :
    64 * μ ≤ hammingDist (drmEncode μ m) (drmEncode μ m') :=
  (hammingDist_drmEncode μ m m').symm ▸ mul_comm 64 μ ▸
    Nat.mul_le_mul_left μ (sixtyFour_le_hammingDist_rmEncode hmm')

/-- **Unique decoding below half distance.**  The actual HQC duplicated Reed–Muller decoder
recovers a message after adding any error word whose weight `e` satisfies `2 * e < 64 * μ`. -/
theorem drmDecode_add_eq_of_two_mul_weight_lt {μ : ℕ} (m : RMMessage) (error : DRMWord μ)
    (herror : 2 * weight error < 64 * μ) :
    drmDecode (drmEncode μ m + error) = m :=
  (drmDecode_isNearestDecoder μ).eq_of_hammingDist_le
    (fun _ ha => herror.trans_le (sixtyFour_mul_le_hammingDist_drmEncode μ ha.symm))
    (by simp [hammingDist_eq_weight_add])

/-- For every positive multiplicity, decoding is a left inverse to duplicated encoding. -/
theorem drmDecode_leftInverse {μ : ℕ} (hμ : 0 < μ) :
    Function.LeftInverse drmDecode (drmEncode μ) := fun m => by
  simpa only [add_zero] using
    drmDecode_add_eq_of_two_mul_weight_lt m (0 : DRMWord μ) (by simp [weight]; omega)

end Cslib.Code
