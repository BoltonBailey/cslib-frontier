/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Data.Rat.Floor

/-!
# Nearest-integer modulus switching

Scale the canonical centered integer representative by the rational ratio of target to source
modulus, round to the nearest integer, and reduce modulo the target. Half-integer ties round
toward positive infinity, as in Mathlib's `round`.

## Main definitions

* `ZMod.modulusSwitch`: the canonical coefficient conversion.
* `ZMod.modulusSwitchResidue`: its integer-only implementation on a signed representative.

## Main results

* `ZMod.modulusSwitch_intCast`: for nonzero source modulus, any integer representative gives
  the same converted residue, including negative representatives and half-integer ties.
* `ZMod.modulusSwitchResidue_eq_val`: integer division realizes the canonical conversion.
* `ZMod.modulusSwitch_scale_add_eq`: switching `⌊Q / q⌋ * M + e` from modulus `Q` to `q`
  recovers `M` modulo `q` whenever `2 * (q * B_e + (Q % q) * B_M) < Q`, for `|M| ≤ B_M` and
  `|e| ≤ B_e`.
* `Cslib.ForMathlib.ZMod.modulusSwitch_scale_add_val_eq`: specialization of
  `ZMod.modulusSwitch_scale_add_eq` to a canonical residue `m : ZMod q` (`M = m.val`,
  `B_M = q - 1`) under `2 * q * B_e + 2 * (q - 1) * (Q % q) < Q`.
* `ZMod.modulusSwitch_halfStep_eq_one`, `ZMod.modulusSwitch_halfStep_ne_zero`: exact half-step
  `B ↦ 1 ≠ 0` rounding at the `Q = 2 * p * B` threshold (`1 < p`, `0 < B`).

This is a numerical conversion, not a ring homomorphism. The intended source and target moduli
are positive; the definition is total, and representative independence is stated for nonzero
source modulus.
No statement about plaintext preservation, hardness, or computational complexity is made.
-/

public section

namespace ZMod

/-- Nearest-integer scaling from modulus `q` to modulus `p`, using the canonical centered lift.
The rational division is total; representative independence is stated for nonzero source modulus. -/
@[expose] def modulusSwitch (p : ℕ) {q : ℕ} (x : ZMod q) : ZMod p :=
  (round ((p : ℚ) / q * x.valMinAbs) : ℤ)

/-- Rounding after scaling gives the same residue from every integer representative. -/
theorem modulusSwitch_intCast {q p : ℕ} (hq : q ≠ 0) (x : ℤ) :
    modulusSwitch p (x : ZMod q) = (round ((p : ℚ) / q * x) : ℤ) := by
  obtain ⟨k, hk⟩ := (intCast_eq_intCast_iff_dvd_sub _ _ q).mp
    (coe_valMinAbs (x : ZMod q))
  have hx : x = (x : ZMod q).valMinAbs + q * k := by omega
  have hq' : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have hs : (p : ℚ) / q * x =
      (p : ℚ) / q * (x : ZMod q).valMinAbs + ((p : ℤ) * k : ℤ) := by
    conv_lhs => rw [hx]
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, mul_add, ← mul_assoc,
      div_mul_cancel₀ _ hq', Int.cast_mul, Int.cast_natCast]
  rw [hs, round_add_intCast, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
    zero_mul, add_zero]
  rfl

/-- Integer-only implementation of scaled nearest-integer rounding followed by reduction.
Both moduli and the signed representative are runtime arithmetic inputs. At zero source or
target modulus the formula is still total, using Lean's division and remainder conventions. -/
@[expose] def modulusSwitchResidue (q p : ℕ) (x : ℤ) : ℕ :=
  (((2 * (p : ℤ) * x + q) / (2 * (q : ℤ))) % (p : ℤ)).toNat

/-- For positive source modulus, Euclidean integer division implements nearest rounding,
including negative half-integer ties towards positive infinity. -/
theorem round_scale_eq_div {q : ℕ} (hq : 0 < q) (p : ℕ) (x : ℤ) :
    round ((p : ℚ) / q * x) = (2 * (p : ℤ) * x + q) / (2 * (q : ℤ)) := by
  rw [round_eq]
  have hq' : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have h : (p : ℚ) / q * x + 1 / 2 =
      ((2 * (p : ℤ) * x + q : ℤ) : ℚ) / ((2 * q : ℕ) : ℚ) := by
    rw [div_mul_eq_mul_div, div_add_div _ _ hq' two_ne_zero, mul_one, mul_comm (q : ℚ) 2,
      Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_natCast,
      Nat.cast_mul, Nat.cast_ofNat, mul_comm ((p : ℚ) * x) 2, mul_assoc (2 : ℚ)]
  rw [h, Rat.floor_intCast_div_natCast, Nat.cast_mul, Nat.cast_ofNat]

/-- The integer-only implementation returns exactly the existing switch's canonical residue. -/
theorem modulusSwitchResidue_eq_val {q p : ℕ} (hq : 0 < q) (hp : 0 < p) (x : ℤ) :
    modulusSwitchResidue q p x = (modulusSwitch p (x : ZMod q)).val := by
  let : NeZero p := ⟨hp.ne'⟩
  rw [modulusSwitch_intCast hq.ne', round_scale_eq_div hq]
  exact (congrArg Int.toNat (val_intCast ((2 * (p : ℤ) * x + q) / (2 * (q : ℤ))))).symm

/-- **Scaled-message recovery**: for an integer message `M` with `|M| ≤ B_M` and noise `e` with
`|e| ≤ B_e`, if `2 * (q * B_e + (Q % q) * B_M) < Q` then switching `⌊Q / q⌋ * M + e` from
modulus `Q` to modulus `q` recovers `M` modulo `q`. The scaling truncation `Q % q` enters the
bound through `B_M`, so `M` need not be a canonical residue. -/
theorem modulusSwitch_scale_add_eq {Q q B_M B_e : ℕ} {M e : ℤ}
    (hM : |M| ≤ B_M) (he : |e| ≤ B_e) (hnoise : 2 * (q * B_e + (Q % q) * B_M) < Q) :
    modulusSwitch q ((((Q / q : ℕ) : ℤ) * M + e : ℤ) : ZMod Q) = (M : ZMod q) := by
  have hQ : 0 < Q := Nat.zero_lt_of_lt hnoise
  rw [modulusSwitch_intCast hQ.ne', round_scale_eq_div hQ]
  congr 1
  set d : ℤ := (q : ℤ) * e - ((Q % q : ℕ) : ℤ) * M
  have htri : |d| ≤ (q : ℤ) * B_e + ((Q % q : ℕ) : ℤ) * B_M := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left he (Int.natCast_nonneg q))
      (mul_le_mul_of_nonneg_left hM (Int.natCast_nonneg _)))
    simpa only [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)] using
      abs_sub ((q : ℤ) * e) (((Q % q : ℕ) : ℤ) * M)
  have hd : 2 * |d| < (Q : ℤ) :=
    (mul_le_mul_of_nonneg_left htri (by decide : (0 : ℤ) ≤ 2)).trans_lt (by exact_mod_cast hnoise)
  have hQq : (q : ℤ) * (Q / q : ℕ) = (Q : ℤ) - (Q % q : ℕ) :=
    eq_sub_of_add_eq (by exact_mod_cast Nat.div_add_mod Q q)
  have hnum : 2 * (q : ℤ) * (((Q / q : ℕ) : ℤ) * M + e) + Q = (Q + 2 * d) + 2 * (Q : ℤ) * M := by
    rw [mul_add, ← mul_assoc (2 * (q : ℤ)), mul_assoc 2 (q : ℤ), hQq, mul_sub, sub_mul,
      mul_assoc 2 (q : ℤ), mul_assoc 2 ((Q % q : ℕ) : ℤ), mul_sub]
    abel
  have hlo : -d ≤ |d| := neg_le_abs d
  have hhi : d ≤ |d| := le_abs_self d
  rw [hnum, Int.add_mul_ediv_left _ _ (by omega),
    Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]

/-- Exact half-step boundary of `ZMod.modulusSwitch`: at `Q = 2 * p * B` (`0 < p`, `0 < B`),
the canonical half-step residue `B` rounds to `1 : ZMod p`. -/
theorem modulusSwitch_halfStep_eq_one {p B : ℕ} (hp : 0 < p) (hB : 0 < B) :
    ZMod.modulusSwitch p ((B : ℤ) : ZMod (2 * p * B)) = 1 := by
  let q := 2 * p * B
  have hq_pos : 0 < q := Nat.mul_pos (Nat.mul_pos two_pos hp) hB
  rw [modulusSwitch_intCast hq_pos.ne', round_scale_eq_div hq_pos]
  have hnum : 2 * (p : ℤ) * B + q = 2 * q := by
    change 2 * (p : ℤ) * B + ((2 * p * B : ℕ) : ℤ) = 2 * ((2 * p * B : ℕ) : ℤ)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, ← two_mul]
  rw [hnum, Int.ediv_self (by omega), Int.cast_one]

/-- Exact boundary sharpness of the strict inequality `2 * p * B + 2 * (p - 1) * (q % p) < q`:
at `q = 2 * p * B` (`q % p = 0`), a zero-plaintext noise sample of magnitude `B` rounds to
`1 ≠ 0` under `ZMod.modulusSwitch p`. -/
theorem modulusSwitch_halfStep_ne_zero {p B : ℕ} (hp : 1 < p) (hB : 0 < B) :
    ZMod.modulusSwitch p ((B : ℤ) : ZMod (2 * p * B)) ≠ 0 := by
  have : NeZero p := ⟨by omega⟩
  rw [modulusSwitch_halfStep_eq_one (by omega) hB, ne_eq, ZMod.one_eq_zero_iff]
  exact hp.ne'

end ZMod

namespace Cslib.ForMathlib.ZMod

/-- Switching `⌊Q / q⌋ * m.val + e` from modulus `Q` to modulus `q` recovers `m : ZMod q`
whenever `|e| ≤ B_e` and `2 * q * B_e + 2 * (q - 1) * (Q % q) < Q`. -/
theorem modulusSwitch_scale_add_val_eq {Q q B_e : ℕ} [NeZero q] {m : ZMod q} {e : ℤ}
    (he : |e| ≤ B_e) (hnoise : 2 * q * B_e + 2 * (q - 1) * (Q % q) < Q) :
    _root_.ZMod.modulusSwitch q ((((Q / q : ℕ) : ℤ) * (m.val : ℤ) + e : ℤ) : ZMod Q) = m := by
  have hM : |(m.val : ℤ)| ≤ (q - 1 : ℕ) :=
    (abs_of_nonneg (Int.natCast_nonneg _)).symm ▸
      Int.ofNat_le.mpr (Nat.le_sub_one_of_lt (_root_.ZMod.val_lt m))
  have hnoise' : 2 * (q * B_e + (Q % q) * (q - 1)) < Q := by
    rwa [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (Q % q), ← Nat.mul_assoc]
  rw [_root_.ZMod.modulusSwitch_scale_add_eq hM he hnoise', Int.cast_natCast,
    _root_.ZMod.natCast_zmod_val]

end Cslib.ForMathlib.ZMod
