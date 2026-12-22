/-
Copyright (c) 2026 pjscruggs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: pjscruggs
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.Basic
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.AlternatingForms
import CslibFrontier.Foundations.Data.ZMod.Two
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Signs maximizing weighted moments of random quadratic phases

Fix the magnitudes of the weights on a binary cube. Average a power of the
unnormalized signed sum over all Boolean polynomials of degree at most two,
including their constant terms. Expanding the power leaves only tuples on
which every such polynomial sums to zero. The loss from changing signs is
exactly twice the total weight of the surviving tuples of odd sign parity.

Odd moments vanish because adding the constant one negates the correlation.
Below order eight, a tuple annihilating all quadratics has even multiplicity
at each point, so its sign is unchanged by any twist. At order eight the
vertices of a three-dimensional affine cube can detect a nonquadratic twist.
Repeated pairs extend this witness to all higher even orders.

## Main definitions

* `Cslib.BooleanAnalysis.DicksonBent.quadraticMoment` averages the weighted power.

## Main results

* `Cslib.BooleanAnalysis.DicksonBent.quadraticMoment_sub` gives the exact loss.
* `Cslib.BooleanAnalysis.DicksonBent.quadraticMoment_le` compares all sign choices.
* `Cslib.BooleanAnalysis.DicksonBent.quadraticMoment_eq_iff` characterizes all optimal
  signs for strictly positive magnitudes at every even order from eight onward.

## References

This is a direct character expansion and polar form argument using the
Reed–Muller definitions in `DicksonSloaneBerlekampAndBent.Basic`.
Only signs vary in the comparison.
-/

public section

namespace Cslib.BooleanAnalysis.DicksonBent

open Finset
open scoped BigOperators

variable {n k : ℕ}

/-- The `k`th moment over uniform degree-at-most-two polynomials. The sign of
the term at `x` is twisted by the Boolean value `f x`. The inner sum is unnormalized. -/
@[expose] noncomputable def quadraticMoment (a : (Fin n → ZMod 2) → ℝ)
    (f : (Fin n → ZMod 2) → ZMod 2) (k : ℕ) : ℝ :=
  𝔼 q : {q : (Fin n → ZMod 2) → ZMod 2 // boolAlgDeg q ≤ 2},
    (∑ x, a x * (zmod2Sign (q.val x + f x) : ℝ)) ^ k

private def shiftQuadratics {g : (Fin n → ZMod 2) → ZMod 2} (hg : boolAlgDeg g ≤ 2) :
    Equiv.Perm {q : (Fin n → ZMod 2) → ZMod 2 // boolAlgDeg q ≤ 2} where
  toFun q := ⟨q.val + g, (boolAlgDeg_add_le _ _).trans (max_le q.property hg)⟩
  invFun q := ⟨q.val + g, (boolAlgDeg_add_le _ _).trans (max_le q.property hg)⟩
  left_inv q := Subtype.ext (funext fun x => by
    simp only [Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero])
  right_inv q := Subtype.ext (funext fun x => by
    simp only [Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero])

private theorem average_character (x : Fin k → Fin n → ZMod 2) :
    (𝔼 q : {q : (Fin n → ZMod 2) → ZMod 2 // boolAlgDeg q ≤ 2},
      (zmod2Sign (∑ i, q.val (x i)) : ℝ)) =
    if ∀ q : (Fin n → ZMod 2) → ZMod 2, boolAlgDeg q ≤ 2 → ∑ i, q (x i) = 0
    then 1 else 0 := by
  split
  · next h =>
      have : Nonempty {q : (Fin n → ZMod 2) → ZMod 2 // boolAlgDeg q ≤ 2} :=
        ⟨⟨fun _ => 0, by simp [boolAlgDeg_const]⟩⟩
      simp [fun q : {q : (Fin n → ZMod 2) → ZMod 2 // boolAlgDeg q ≤ 2} =>
        h q.val q.property, zmod2Sign_zero]
  · next h =>
      push Not at h
      obtain ⟨g, hg, hx⟩ := h
      let v (q : {q : (Fin n → ZMod 2) → ZMod 2 // boolAlgDeg q ≤ 2}) :=
        (zmod2Sign (∑ i, q.val (x i)) : ℝ)
      have he : (𝔼 q, v q) = 𝔼 q, -v q := by
        refine Fintype.expect_equiv (shiftQuadratics hg) _ _ fun q => ?_
        change v q = -(zmod2Sign (∑ i, (q.val (x i) + g (x i))) : ℝ)
        simp [sum_add_distrib, ZMod.eq_one_of_ne_zero hx, zmod2Sign_add, zmod2Sign_one, v]
      rw [expect_eq_sum_div_card, expect_eq_sum_div_card, sum_neg_distrib, neg_div] at he
      rw [expect_eq_sum_div_card]
      exact eq_zero_of_neg_eq he.symm

private theorem expand_moment (a : (Fin n → ZMod 2) → ℝ)
    (f : (Fin n → ZMod 2) → ZMod 2) (k : ℕ) :
    quadraticMoment a f k = ∑ x : Fin k → Fin n → ZMod 2,
      (∏ i, a (x i)) * (zmod2Sign (∑ i, f (x i)) : ℝ) *
        (if ∀ q : (Fin n → ZMod 2) → ZMod 2, boolAlgDeg q ≤ 2 → ∑ i, q (x i) = 0
         then 1 else 0) := by
  unfold quadraticMoment
  simp_rw [Fintype.sum_pow]
  rw [expect_sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← average_character x, mul_expect]
  refine expect_congr rfl fun q _ => ?_
  simp only [prod_mul_distrib, ← Int.cast_prod, ← zmod2Sign_sum,
    zmod2Sign_add, Int.cast_mul]
  ring

/-- The loss from a sign change is twice the weight of the ordered tuples
annihilating every quadratic but having odd parity under the sign change.
Repeated points are allowed. -/
theorem quadraticMoment_sub (a : (Fin n → ZMod 2) → ℝ)
    (f : (Fin n → ZMod 2) → ZMod 2) (k : ℕ) :
    quadraticMoment a 0 k - quadraticMoment a f k =
      2 * ∑ x : Fin k → Fin n → ZMod 2 with
        (∀ q : (Fin n → ZMod 2) → ZMod 2, boolAlgDeg q ≤ 2 → ∑ i, q (x i) = 0) ∧
        ∑ i, f (x i) ≠ 0, ∏ i, a (x i) := by
  rw [expand_moment, expand_moment, ← sum_sub_distrib, sum_filter, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : ∀ q : (Fin n → ZMod 2) → ZMod 2, boolAlgDeg q ≤ 2 → ∑ i, q (x i) = 0
  · simp only [ite_eq_left h, and_iff_right h]
    rcases ZMod.eq_zero_or_one (∑ i, f (x i)) with h' | h' <;>
      simp [h', zmod2Sign_zero, zmod2Sign_one]
    ring
  · simp [h]

private def paddedCube (u v w : Fin n → ZMod 2) (m : ℕ) :
    Fin (8 + (m + m)) → Fin n → ZMod 2 :=
  Fin.append ![0, u, v, w, u + v, u + w, v + w, u + (v + w)] (fun _ => 0)

private theorem sum_paddedCube (f : (Fin n → ZMod 2) → ZMod 2)
    (u v w : Fin n → ZMod 2) (m : ℕ) :
    (∑ i, f (paddedCube u v w m i)) =
      quadPolarForm f u (v + w) + (quadPolarForm f u v + quadPolarForm f u w) := by
  rw [Fin.sum_univ_add]
  simp only [paddedCube, Fin.append_left, Fin.append_right, Fin.sum_univ_eight,
    Fin.sum_univ_add (a := m) (b := m), CharTwo.add_self_eq_zero, add_zero]
  change f 0 + f u + f v + f w + f (u + v) + f (u + w) + f (v + w) + f (u + (v + w)) = _
  unfold quadPolarForm
  have h : f u + f u + (f 0 + f 0) = 0 := by simp [CharTwo.add_self_eq_zero]
  linear_combination -h

/-- With fixed nonnegative magnitudes no choice of signs can improve the moment. -/
theorem quadraticMoment_le {a : (Fin n → ZMod 2) → ℝ} (ha : ∀ x, 0 ≤ a x)
    (f : (Fin n → ZMod 2) → ZMod 2) (k : ℕ) :
    quadraticMoment a f k ≤ quadraticMoment a 0 k := by
  rw [← sub_nonneg, quadraticMoment_sub]
  exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => prod_nonneg fun _ _ => ha _)

/-- For even orders from eight onward, maximizing signs for fixed positive
magnitudes are exactly the phases of degree at most two. -/
theorem quadraticMoment_eq_iff {a : (Fin n → ZMod 2) → ℝ} (ha : ∀ x, 0 < a x)
    (f : (Fin n → ZMod 2) → ZMod 2) (hk : 8 ≤ k) (he : Even k) :
    quadraticMoment a f k = quadraticMoment a 0 k ↔ boolAlgDeg f ≤ 2 := by
  constructor
  · intro h
    apply boolAlgDeg_le_two_of_quadPolarForm_add_right
    intro u v w
    by_contra hbad
    obtain ⟨l, rfl⟩ := he
    obtain ⟨m, hm⟩ : ∃ m, l + l = 8 + (m + m) := ⟨l - 4, by omega⟩
    rw [hm, eq_comm, ← sub_eq_zero, quadraticMoment_sub] at h
    refine (ne_of_gt (mul_pos (by norm_num) (sum_pos
      (fun _ _ => prod_pos fun _ _ => ha _) ?_))) h
    refine ⟨paddedCube u v w m, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩
    · intro q hq
      rw [sum_paddedCube, CharTwo.add_eq_zero]
      exact quadPolarForm_add_right hq u v w
    · rw [sum_paddedCube, ne_eq, CharTwo.add_eq_zero]
      exact hbad
  · intro hf
    unfold quadraticMoment
    refine Fintype.expect_equiv (shiftQuadratics hf) _ _ fun q => ?_
    simp only [shiftQuadratics, Equiv.coe_fn_mk, Pi.add_apply, Pi.zero_apply, add_zero]

end Cslib.BooleanAnalysis.DicksonBent
