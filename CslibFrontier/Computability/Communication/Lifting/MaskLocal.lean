/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Lifting.MaskMoment
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two masked bits from a four-bit address

Two bits of the address specify a common mask. Each reveal records a linear
form of this mask added to one of the two remaining bits. This original
construction gives a uniform four-bit address from two independent reveals
and a uniform mask (`expect_maskRow`). A two-bit Fourier expansion in the side
bits and a second one in the mask bound the fourth moment of the conditional
mean over masks (`mask_local`).
-/

public section

namespace Cslib.Communication.Lifting

open Finset BitString
open scoped BigOperators

/-- The binary inner product of two two-bit words. -/
private def maskBit (j w : Fin 4) : Bool :=
  (j.val.testBit 0 && w.val.testBit 0) ^^ (j.val.testBit 1 && w.val.testBit 1)

/-- The last two bits of an address as a single mask. -/
private def maskRest (x : Fin 4 → Bool) : Fin 4 :=
  ⟨(x 2).toNat + 2 * (x 3).toNat, by cases x 2 <;> cases x 3 <;> decide⟩

/-- The address consistent with both reveals when the common mask is `w`. -/
def maskRow (u : Reveal) (w : Fin 4) (d : Fin 4) : Bool :=
  if d = 0 then (u false).value ^^ maskBit (u false).position w
  else if d = 1 then (u true).value ^^ maskBit (u true).position w
  else if d = 2 then w.val.testBit 0 else w.val.testBit 1

/-- Reading one of the two side bits with a specified mask coefficient. -/
def maskRead (p : Bool × Fin 4) (x : Fin 4 → Bool) : Bool :=
  x (if p.1 then 1 else 0) ^^ maskBit p.2 (maskRest x)

private theorem maskRest_maskRow (u : Reveal) (w : Fin 4) : maskRest (maskRow u w) = w := by
  apply Fin.ext
  change (w.val.testBit 0).toNat + 2 * (w.val.testBit 1).toNat = w.val
  revert w
  decide

/-- Each reveal is recovered by reading the corresponding side and coefficient. -/
theorem maskRead_maskRow (u : Reveal) (w : Fin 4) (b : Bool) :
    maskRead (b, (u b).position) (maskRow u w) = (u b).value := by
  rw [maskRead, maskRest_maskRow]
  cases b <;> simp [maskRow]

/-- One permutation of addresses reverses all masked reads simultaneously.
It flips the two side bits without changing the common mask. -/
theorem exists_maskRead_flip :
    ∃ e : Equiv.Perm (Fin 4 → Bool), ∀ p x, maskRead p (e x) = !maskRead p x := by
  let flip (x : Fin 4 → Bool) (i : Fin 4) := if i = 0 ∨ i = 1 then !x i else x i
  have hinv : Function.Involutive flip := by
    intro x
    funext i
    unfold flip
    split <;> simp
  refine ⟨hinv.toPerm flip, fun p x => ?_⟩
  change maskRead p (flip x) = _
  have h : maskRest (flip x) = maskRest x := by
    apply Fin.ext
    simp [maskRest, flip]
  rw [maskRead, h, maskRead]
  rcases p with ⟨b, j⟩
  cases b <;> simp [flip]

private def twoBits : Fin 4 ≃ Bool × Bool where
  toFun w := (w.val.testBit 0, w.val.testBit 1)
  invFun p := ⟨p.1.toNat + 2 * p.2.toNat, by
    rcases p with ⟨a, b⟩
    cases a <;> cases b <;> decide⟩
  left_inv := by intro w; revert w; decide
  right_inv := by intro p; revert p; decide

private def row (w : Fin 4) (a b : Bool) (d : Fin 4) : Bool :=
  if d = 0 then a else if d = 1 then b else if d = 2 then w.val.testBit 0 else w.val.testBit 1

private theorem row_mean (f : (Fin 4 → Bool) → ℝ) :
    (𝔼 x, f x) = 𝔼 w, 𝔼 a, 𝔼 b, f (row w a b) := by
  let g (p : Fin 4 × Bool × Bool) := row p.1 p.2.1 p.2.2
  have hg : Function.Bijective g := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨Function.LeftInverse.injective (g := fun x => (maskRest x, x 0, x 1)) ?_, ?_⟩
    · intro p
      revert p
      decide
    · rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool]
      decide
  have h := Fintype.expect_equiv (Equiv.ofBijective g hg) (fun p => f (g p)) f fun _ => rfl
  simp only [Fintype.expect_prod_type] at h
  exact h.symm

private noncomputable def sideCoeff (F : Bool → Bool → ℝ) (a b : Bool) : ℝ :=
  𝔼 s, 𝔼 t, signVal ((a && s) ^^ (b && t)) * F s t

private theorem side_parseval (F : Bool → Bool → ℝ) :
    sideCoeff F false false ^ 2 + (sideCoeff F true false ^ 2 + sideCoeff F false true ^ 2 +
      sideCoeff F true true ^ 2) = 𝔼 s, 𝔼 t, F s t ^ 2 := by
  simp only [sideCoeff, Fintype.expect_bool]
  simp
  ring

private theorem side_expand (F : Bool → Bool → ℝ) (s t : Bool) :
    F s t = sideCoeff F false false + signVal s * sideCoeff F true false +
      signVal t * sideCoeff F false true +
      signVal s * signVal t * sideCoeff F true true := by
  simp only [sideCoeff, Fintype.expect_bool]
  cases s <;> cases t <;> simp <;> ring

private noncomputable def maskTransform (F : Fin 4 → ℝ) (j : Fin 4) : ℝ :=
  𝔼 w, signVal (maskBit j w) * F w

private theorem mask_parseval (F : Fin 4 → ℝ) :
    (∑ j, maskTransform F j ^ 2) = 𝔼 w, F w ^ 2 := by
  let f (a b : Bool) := F (twoBits.symm (a, b))
  have he (j : Fin 4) :
      maskTransform F j = sideCoeff f (twoBits j).1 (twoBits j).2 := by
    unfold sideCoeff
    rw [← Fintype.expect_prod_type (fun p : Bool × Bool =>
      signVal (((twoBits j).1 && p.1) ^^ ((twoBits j).2 && p.2)) * f p.1 p.2)]
    refine Fintype.expect_equiv twoBits _ _ fun w => ?_
    simp only [f, Prod.mk.eta, Equiv.symm_apply_apply]
    rfl
  have hs := Fintype.sum_equiv twoBits (fun j => maskTransform F j ^ 2)
    (fun p => sideCoeff f p.1 p.2 ^ 2) (fun j => congrArg (· ^ 2) (he j))
  have hm := Fintype.expect_equiv twoBits.symm (fun p => f p.1 p.2 ^ 2)
    (fun w => F w ^ 2) fun _ => rfl
  rw [hs, ← hm, Fintype.expect_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  linarith only [side_parseval f]

private theorem maskBit_add (i j w : Fin 4) :
    maskBit (maskAdd i j) w = (maskBit i w ^^ maskBit j w) := by
  revert i j w
  decide

private noncomputable def sideSpectrum (f : (Fin 4 → Bool) → ℝ) (a b : Bool) (w : Fin 4) : ℝ :=
  sideCoeff (fun s t => f (row w s t)) a b

private theorem sideSpectrum_mean (f : (Fin 4 → Bool) → ℝ) :
    (𝔼 w, sideSpectrum f false false w) = 𝔼 x, f x := by
  rw [row_mean]
  simp [sideSpectrum, sideCoeff]

-- The characters in the two side bits use the two mask coefficients and their sum.
private theorem maskRow_expand (f : (Fin 4 → Bool) → ℝ) (u : Reveal) :
    (𝔼 w, f (maskRow u w)) = (𝔼 x, f x) +
      signVal (u false).value * maskTransform (sideSpectrum f true false) (u false).position +
      signVal (u true).value * maskTransform (sideSpectrum f false true) (u true).position +
      signVal (u false).value * signVal (u true).value *
        maskTransform (sideSpectrum f true true)
          (maskAdd (u false).position (u true).position) := by
  rw [← sideSpectrum_mean]
  simp only [maskTransform, mul_expect, ← expect_add_distrib]
  refine expect_congr rfl fun w _ => ?_
  let F (s t) := f (row w s t)
  change F ((u false).value ^^ maskBit (u false).position w)
    ((u true).value ^^ maskBit (u true).position w) = _
  rw [side_expand F]
  simp only [maskBit_add, signVal_xor, sideSpectrum, F]
  ring

/-- Uniformly random reveals followed by a uniform mask give a uniform address. -/
theorem expect_maskRow (f : (Fin 4 → Bool) → ℝ) :
    (𝔼 u, 𝔼 w, f (maskRow u w)) = 𝔼 x, f x := by
  simp only [maskRow_expand]
  let F := maskTransform (sideSpectrum f true false)
  let G := maskTransform (sideSpectrum f false true)
  let H := maskTransform (sideSpectrum f true true)
  rw [mask_expand (fun a b => (𝔼 x, f x) + signVal a.value * F a.position +
    signVal b.value * G b.position +
    signVal a.value * signVal b.value * H (maskAdd a.position b.position))]
  have h (i j : Fin 4) : (𝔼 s, 𝔼 t, ((𝔼 x, f x) + signVal s * F i + signVal t * G j +
      signVal s * signVal t * H (maskAdd i j))) = 𝔼 x, f x := by
    simp only [Fintype.expect_bool]
    simp
    ring
  simp only [h, Fintype.expect_const]

private theorem mask_coeff_bound (f : (Fin 4 → Bool) → ℝ) :
    (𝔼 x, f x) ^ 2 + (∑ i, (maskTransform (sideSpectrum f true false) i ^ 2 +
      maskTransform (sideSpectrum f false true) i ^ 2 +
      maskTransform (sideSpectrum f true true) i ^ 2)) ≤ 𝔼 x, f x ^ 2 := by
  rw [← sideSpectrum_mean, row_mean (fun x => f x ^ 2)]
  simp only [sum_add_distrib, mask_parseval]
  refine le_trans (add_le_add_left (sq_expect_le_expect_sq _ _) _) ?_
  simp only [← expect_add_distrib]
  exact expect_le_expect fun w _ => (side_parseval (fun s t => f (row w s t))).le

-- Every nonconstant character has weight at least (99/100)^8, which exceeds 7/8.
private theorem mask_weight_bound (f : (Fin 4 → Bool) → ℝ) :
    (1 / 8 : ℝ) * (𝔼 x, f x) ^ 2 + (7 / 8 : ℝ) * (𝔼 x, f x ^ 2) ≤
      ∑ S, ((99 / 100 : ℝ) ^ 2) ^ S.card * fourierCoeff f S ^ 2 := by
  let c (S : Finset (Fin 4)) := fourierCoeff f S ^ 2
  have hz : (1 / 8 : ℝ) * (𝔼 x, f x) ^ 2 =
      ∑ S, if S = ∅ then (1 / 8 : ℝ) * c S else 0 := by
    simp [c]
  rw [hz, expect_sq_eq_sum_fourierCoeff_sq, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun S _ => ?_
  by_cases hS : S = ∅
  · subst S
    simp only [ite_true, card_empty, pow_zero, one_mul, c]
    exact le_of_eq (by ring)
  · rw [ite_eq_right hS, zero_add]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hc : S.card ≤ 4 := (card_le_univ S).trans_eq (Fintype.card_fin _)
    refine le_trans ?_ (pow_le_pow_of_le_one (by norm_num) (by norm_num) hc)
    norm_num

/-- The fourth moment of the mean over addresses consistent with two random reveals
is at most the square of the Fourier energy discounted by `(99/100)^2` per bit. -/
theorem mask_local (f : (Fin 4 → Bool) → ℝ) :
    (𝔼 u : Reveal, (𝔼 w : Fin 4, f (maskRow u w)) ^ 4) ≤
      (∑ S, ((99 / 100 : ℝ) ^ 2) ^ S.card * fourierCoeff f S ^ 2) ^ 2 := by
  simp only [maskRow_expand]
  refine (mask_fourth _ _ _ _).trans (pow_le_pow_left₀ (by positivity) ?_ _)
  exact le_trans (by linarith only [mask_coeff_bound f]) (mask_weight_bound f)

end Cslib.Communication.Lifting
