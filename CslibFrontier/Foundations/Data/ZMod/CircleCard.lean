/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate (Mathlib, `Mathlib/NumberTheory/LegendreSymbol/Basic.lean`)

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Circle cardinalities in `(ZMod p)²` for primes `p ≡ 3 (mod 4)`

When `p` is a prime with `p % 4 = 3`, `-1` is a quadratic non-residue modulo `p`. Consequently:

* `u ^ 2 + v ^ 2 = 0` in `ZMod p` has only the trivial solution `u = 0 ∧ v = 0`;
* the circle `{(u, v) : ZMod p × ZMod p | u ^ 2 + v ^ 2 = 0}` has cardinality `1`;
* every nonzero circle `{(u, v) : ZMod p × ZMod p | u ^ 2 + v ^ 2 = c}` (`c ≠ 0`) has exact
  cardinality `p + 1`, proved via Gaussian-integer rotation from Mathlib's `ZMod.sq_add_sq`.

## Main results

* `Cslib.ForMathlib.ZMod.sq_add_sq_eq_zero_iff`: for prime `p ≡ 3 (mod 4)`,
  `u ^ 2 + v ^ 2 = 0 ↔ u = 0 ∧ v = 0`.
* `Cslib.ForMathlib.ZMod.card_sq_add_sq_eq_zero`: for prime `p ≡ 3 (mod 4)`, the zero circle in
  `(ZMod p)²` has cardinality `1`.
* `Cslib.ForMathlib.ZMod.card_sq_add_sq_eq_of_ne_zero`: for prime `p ≡ 3 (mod 4)` and `c ≠ 0`, the
  circle `u ^ 2 + v ^ 2 = c` in `(ZMod p)²` has cardinality `p + 1`.
-/

assert_not_exists Real

public section

namespace Cslib.ForMathlib.ZMod

open Finset

section PrimeThreeModFour

variable {p : ℕ} [Fact p.Prime]

/-- For a prime `p ≡ 3 (mod 4)`, a sum of two squares in `ZMod p` vanishes iff both summands
vanish. -/
theorem sq_add_sq_eq_zero_iff (hp : p % 4 = 3) (u v : ZMod p) :
    u ^ 2 + v ^ 2 = 0 ↔ u = 0 ∧ v = 0 := by
  refine ⟨fun huv => ?_, fun ⟨hu, hv⟩ => by simp [hu, hv]⟩
  by_cases hv : v = 0
  · exact ⟨by simpa [hv] using huv, hv⟩
  · exfalso
    have hnot : ¬ IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.not.mpr (by omega)
    exact hnot ⟨u * v⁻¹, by
      linear_combination -(v⁻¹ ^ 2) * huv + (v * v⁻¹ + 1) * mul_inv_cancel₀ hv⟩

/-- For a prime `p ≡ 3 (mod 4)`, the zero circle `q.1 ^ 2 + q.2 ^ 2 = 0` in `ZMod p × ZMod p`
has cardinality `1`. -/
theorem card_sq_add_sq_eq_zero (hp : p % 4 = 3) :
    #(univ.filter fun q : ZMod p × ZMod p => q.1 ^ 2 + q.2 ^ 2 = 0) = 1 := by
  suffices (univ.filter fun q : ZMod p × ZMod p => q.1 ^ 2 + q.2 ^ 2 = 0) = {(0, 0)} by
    rw [this, card_singleton]
  ext ⟨u, v⟩
  simp [sq_add_sq_eq_zero_iff hp]

private theorem card_sq_add_sq_eq_one {c : ZMod p} (hc : c ≠ 0) :
    #(univ.filter fun q : ZMod p × ZMod p => q.1 ^ 2 + q.2 ^ 2 = c) =
      #(univ.filter fun q : ZMod p × ZMod p => q.1 ^ 2 + q.2 ^ 2 = 1) := by
  -- Multiplication by the Gaussian integer `(a + b i) / c`, where `a ^ 2 + b ^ 2 = c`.
  obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq p c
  have hcc := mul_inv_cancel₀ hc
  refine card_bij (fun q _ => ((a * q.1 + b * q.2) * c⁻¹, (a * q.2 - b * q.1) * c⁻¹)) ?_ ?_ ?_
  · rintro ⟨x, y⟩ hxy
    simp only [mem_filter, mem_univ, true_and] at hxy ⊢
    linear_combination (x ^ 2 + y ^ 2) * c⁻¹ ^ 2 * hab + c * c⁻¹ ^ 2 * hxy + (c * c⁻¹ + 1) * hcc
  · rintro ⟨x₁, y₁⟩ - ⟨x₂, y₂⟩ - h
    simp only [Prod.mk.injEq] at h
    have h₁ := mul_right_cancel₀ (inv_ne_zero hc) h.1
    have h₂ := mul_right_cancel₀ (inv_ne_zero hc) h.2
    exact Prod.ext (mul_left_cancel₀ hc (by linear_combination a * h₁ - b * h₂ - (x₁ - x₂) * hab))
      (mul_left_cancel₀ hc (by linear_combination b * h₁ + a * h₂ - (y₁ - y₂) * hab))
  · rintro ⟨u, v⟩ huv
    simp only [mem_filter, mem_univ, true_and] at huv
    refine ⟨(a * u - b * v, b * u + a * v), ?_, Prod.ext ?_ ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      linear_combination (u ^ 2 + v ^ 2) * hab + c * huv
    · linear_combination u * c⁻¹ * hab + u * hcc
    · linear_combination v * c⁻¹ * hab + v * hcc

/-- For a prime `p ≡ 3 (mod 4)` and nonzero `c : ZMod p`, the circle `q.1 ^ 2 + q.2 ^ 2 = c` in
`ZMod p × ZMod p` has exact cardinality `p + 1`. -/
theorem card_sq_add_sq_eq_of_ne_zero (hp : p % 4 = 3) {c : ZMod p} (hc : c ≠ 0) :
    #(univ.filter fun q : ZMod p × ZMod p => q.1 ^ 2 + q.2 ^ 2 = c) = p + 1 := by
  have hpart : ∑ d : ZMod p, #(univ.filter fun q : ZMod p × ZMod p => q.1 ^ 2 + q.2 ^ 2 = d) =
      p ^ 2 := by
    simpa only [card_univ, Fintype.card_prod, ZMod.card, ← sq] using
      (card_eq_sum_card_fiberwise (s := univ) (t := univ)
        (f := fun q : ZMod p × ZMod p => q.1 ^ 2 + q.2 ^ 2) fun _ _ => mem_univ _).symm
  rw [← add_sum_erase _ _ (mem_univ 0), card_sq_add_sq_eq_zero hp,
    sum_congr rfl fun d hd => card_sq_add_sq_eq_one (ne_of_mem_erase hd), sum_const,
    smul_eq_mul, card_erase_of_mem (mem_univ _), card_univ, ZMod.card] at hpart
  rw [card_sq_add_sq_eq_one hc]
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 + 1 := ⟨p - 2, by omega⟩
  simp only [Nat.add_sub_cancel] at hpart
  exact Nat.eq_of_mul_eq_mul_left (Nat.add_pos_right k Nat.one_pos)
    (Nat.add_left_cancel (hpart.trans (by ring)))

end PrimeThreeModFour

end Cslib.ForMathlib.ZMod
