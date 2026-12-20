/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Conical.Basic
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Data.Matrix.Mul
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A balanced inner-product gadget for conical lifting

Each player supplies a fourteen-bit word and one mask bit. The mask bits ensure exact
balance. Taking the signed average over one mask leaves the usual Walsh transform,
whose squared norm under uniform averaging is `2⁻¹⁴`.

## Main results

* `mixing_maskedIP` verifies both balance and the two operator bounds in `Mixing`
  for this fifteen-bit gadget at parameter ten.
-/

public section

namespace Cslib.Communication.Conical

open Finset BitString
open scoped BigOperators

/-- Inner product of two fourteen-bit words, masked by one extra bit from each player. -/
@[expose] def maskedIP (x y : BitString 14 × Bool) : Bool :=
  (x.1 ⬝ᵥ y.1) ^^ (x.2 ^^ y.2)

private theorem sign_maskedIP (x y : BitString 14 × Bool) :
    sign (maskedIP x y) = signVal x.2 * signVal (x.1 ⬝ᵥ y.1) * sign y.2 := by
  have hs (e : Bool) : sign e = -signVal e := by cases e <;> simp [sign]
  simp only [maskedIP, hs, signVal_xor]
  ring

private theorem maskedIP_energy (p : BitString 14 × Bool → ℝ) :
    (𝔼 y, bias maskedIP p y ^ 2) ≤ (𝔼 x, p x ^ 2) / (10 : ℝ) ^ 4 := by
  let a (x : BitString 14) := 𝔼 s : Bool, p (x, s) * signVal s
  have h (y : BitString 14) (t : Bool) :
      bias maskedIP p (y, t) = (𝔼 x, a x * signVal (x ⬝ᵥ y)) * sign t := by
    rw [bias, Fintype.expect_prod_type, expect_mul]
    refine expect_congr rfl fun x _ => ?_
    simp only [a, expect_mul, sign_maskedIP, mul_assoc]
  have hs (t : Bool) : sign t ^ 2 = 1 := by cases t <;> norm_num [sign]
  calc
    _ = 𝔼 y : BitString 14, (𝔼 x, a x * signVal (x ⬝ᵥ y)) ^ 2 := by
      simp only [Fintype.expect_prod_type, h, mul_pow, hs, mul_one, Fintype.expect_const]
    _ = (𝔼 x, a x ^ 2) / (2 : ℝ) ^ 14 := by
      simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv, mul_pow, ← Finset.sum_mul,
        sum_sq_sum_mul_signVal_dotProduct]
      ring
    _ ≤ (𝔼 x, p x ^ 2) / (2 : ℝ) ^ 14 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      rw [Fintype.expect_prod_type]
      refine expect_le_expect fun x _ => ?_
      have hsq (s : Bool) : signVal s ^ 2 = 1 := by rw [sq, signVal_mul_self]
      simpa only [a, mul_pow, hsq, mul_one] using
        sq_expect_le_expect_sq univ (fun s => p (x, s) * signVal s)
    _ ≤ _ := div_le_div_of_nonneg_left (expect_nonneg fun _ _ => sq_nonneg _) (by norm_num)
      (by norm_num)

/-- Both masks balance the rows and columns. The normalized Walsh transform on fourteen bits
has squared norm at most one over ten thousand. -/
theorem mixing_maskedIP : Mixing maskedIP 10 := by
  have hsymm (x y : BitString 14 × Bool) : maskedIP x y = maskedIP y x := by
    rw [maskedIP, maskedIP, dotProduct_comm, Bool.xor_comm x.2]
  have hr (x : BitString 14 × Bool) : (𝔼 y, sign (maskedIP x y)) = 0 := by
    simp only [Fintype.expect_prod_type, Fintype.expect_bool, sign_maskedIP]
    simp [sign]
  refine ⟨hr, fun y => ?_, maskedIP_energy, ?_⟩
  · simpa only [fun x => hsymm x y] using hr y
  · rw [show flip maskedIP = maskedIP from funext fun x => funext fun y => hsymm y x]
    exact maskedIP_energy

end Cslib.Communication.Conical
