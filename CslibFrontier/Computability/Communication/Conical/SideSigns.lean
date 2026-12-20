/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Conical.Basic
import CslibFrontier.Computability.Communication.Conical.Rounding

/-!
# Rounding the centered part of a gadget correlation

The column bias has mean zero, so the density on the first side can be centered
before applying sign rounding. The normalization also handles vanishing deviations.
-/

public section

namespace Cslib.Communication.Conical

open Finset
open scoped BigOperators

variable {I J X Y : Type} [Finite I] [Finite J] [Fintype X] [Fintype Y]

private theorem normalize_second (f : X → ℝ) (r : ℝ) (h : (𝔼 x, f x ^ 2) ≤ r ^ 2) :
    ∃ g : X → ℝ, (𝔼 x, g x ^ 2) ≤ 1 ∧ ∀ x, f x = r * g x := by
  by_cases hr : r = 0
  · subst r
    have hz : (𝔼 x, f x ^ 2) = 0 :=
      le_antisymm (by simpa using h) (expect_nonneg fun _ _ => sq_nonneg _)
    have hf := (Finset.expect_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz
    refine ⟨fun _ => 0, by simp, fun x => ?_⟩
    rw [zero_mul]
    exact sq_eq_zero_iff.mp (hf x (mem_univ x))
  refine ⟨fun x => f x / r, ?_, fun x => (mul_div_cancel₀ (f x) hr).symm⟩
  simp only [div_pow, ← Finset.expect_div]
  exact (div_le_one (sq_pos_of_ne_zero hr)).mpr h

/-- A common distribution of sign pairs represents all signed correlations, with
the payment on each side proportional to its deviation. -/
theorem side_sign [Nonempty X] {G : X → Y → Bool} {m : ℝ}
    {p : I → X → ℝ} {q : J → Y → ℝ} {P : I → ℝ} {Q : J → ℝ}
    (hG : Mixing G m) (hp : ∀ i, Side (p i) (bias G (p i)) (P i) m)
    (hq : ∀ j, Side (q j) (bias (flip G) (q j)) (Q j) m) :
    ∃ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ) (a : Ω → I → ℝ) (b : Ω → J → ℝ),
      (∀ o, 0 ≤ w o) ∧ (∑ o, w o) = 1 ∧ (∀ o i, a o i = 1 ∨ a o i = -1) ∧
      (∀ o j, b o j = 1 ∨ b o j = -1) ∧
      ∀ i j, (2 * P i * Q j / m ^ 2) * (∑ o, w o * (a o i * b o j)) =
        𝔼 x, p i x * bias (flip G) (q j) x := by
  have hc (i : I) : (𝔼 x, (p i x - 1) ^ 2) ≤ P i ^ 2 := by
    simp only [sub_sq, mul_one, one_pow, expect_add_distrib, expect_sub_distrib, ← mul_expect,
      (hp i).second, (hp i).mean, Fintype.expect_const]
    exact le_of_eq (by ring)
  have hd (j : J) : (𝔼 x, bias (flip G) (q j) x ^ 2) ≤ (Q j / m ^ 2) ^ 2 := by
    rw [div_pow, ← pow_mul]
    exact (hq j).energy
  choose u hu hu' using fun i => normalize_second _ _ (hc i)
  choose v hv hv' using fun j => normalize_second _ _ (hd j)
  obtain ⟨Ω, _, w, a, b, hw, hw₁, ha, hb, he⟩ := sign_rounding u v hu hv
  refine ⟨Ω, inferInstance, w, a, b, hw, hw₁, ha, hb, ?_⟩
  intro i j
  have hz : (𝔼 x, bias (flip G) (q j) x) = 0 := by
    unfold bias
    rw [expect_comm]
    simp only [flip, ← mul_expect, hG.col, mul_zero, expect_const_zero]
  calc
    _ = P i * (Q j / m ^ 2) * (2 * (∑ o, w o * (a o i * b o j))) := by ring
    _ = 𝔼 x, (p i x - 1) * bias (flip G) (q j) x := by
      rw [he, mul_expect]
      refine expect_congr rfl fun x _ => ?_
      rw [hu', hv']
      ring
    _ = _ := by simp only [sub_mul, one_mul, expect_sub_distrib, hz, sub_zero]

end Cslib.Communication.Conical
