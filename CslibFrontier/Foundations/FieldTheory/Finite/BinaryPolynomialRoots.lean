/-
Copyright (c) 2026 Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.FieldTheory.Finite.CodeArithmetic
public import Mathlib.Algebra.Polynomial.CoeffList
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryPolynomial
import CslibFrontier.Foundations.FieldTheory.Finite.ConjugateRoots

/-!
# Roots of binary polynomials

Horner evaluation on natural number codes gives kernel-checkable root certificates in
a polynomial quotient. For roots of unity, one evaluation per cyclotomic coset suffices.
The coset step uses the general Frobenius lemma over the two-element field.
The coefficient-list evaluator and its correctness proof come from the systematic
Reed–Solomon generator calculation in `ReedSolomonGenerator`.

## Main definitions

* `Cslib.evalModCoeffs` evaluates a list of extension-field coefficients in ascending degree.
* `Cslib.evalModCode` specializes this evaluation to a binary polynomial given by its bits.

## Main results

* `Cslib.mk_polyOfCode_evalModCode` identifies the result with evaluation in the quotient.
* `Cslib.eval₂_root_pow_of_coset_cover` extends root checks to a progression of exponents.
-/

public section

namespace Cslib

open Polynomial

/-- Horner evaluation for a low-degree-first list of binary extension-field coordinates.
Each entry codes a polynomial over the binary field, interpreted modulo `p`. -/
@[expose] def evalModCoeffs (l : List ℕ) (x p : ℕ) : ℕ :=
  l.foldr (fun a b => a ^^^ modCode (mulCode b x) p) 0

/-- Arithmetic on the codes computes the value of the coefficient list in the quotient. -/
theorem mk_polyOfCode_evalModCoeffs (l : List ℕ) (x p : ℕ) :
    AdjoinRoot.mk (polyOfCode p) (polyOfCode (evalModCoeffs l x p)) =
      eval (AdjoinRoot.mk (polyOfCode p) (polyOfCode x))
        (ofCoeffList (l.map fun a => AdjoinRoot.mk (polyOfCode p) (polyOfCode a))) := by
  unfold evalModCoeffs
  induction l with
  | nil => simp [polyOfCode_zero]
  | cons a l ih =>
    rw [List.foldr_cons, polyOfCode_xor, map_add, mk_polyOfCode_modCode, polyOfCode_mulCode,
      map_mul, ih, List.map_cons, ofCoeffList_cons, eval_add, eval_C, eval_mul, eval_X, mul_comm]

/-- Evaluate the binary polynomial coded by `g` at the residue of `x` modulo `p`.
The low bit is the constant term. Each Horner step reduces the product modulo `p`. -/
@[expose] def evalModCode (g x p : ℕ) : ℕ :=
  evalModCoeffs (g.bits.map Bool.toNat) x p

/-- Horner evaluation represents polynomial evaluation in the quotient, even when the
modulus is reducible. -/
theorem mk_polyOfCode_evalModCode (g x p : ℕ) (ι : ZMod 2 →+* AdjoinRoot (polyOfCode p)) :
    AdjoinRoot.mk (polyOfCode p) (polyOfCode (evalModCode g x p)) =
      eval₂ ι (AdjoinRoot.mk (polyOfCode p) (polyOfCode x)) (polyOfCode g) := by
  rw [evalModCode, mk_polyOfCode_evalModCoeffs, ← polyOfBits_bits g, polyOfBits,
    ← eval_map, map_ofCoeffList, List.map_map, List.map_map]
  have eq : (fun a => AdjoinRoot.mk (polyOfCode p) (polyOfCode a)) ∘ Bool.toNat =
      ι ∘ BitString.bitEquiv.symm := by
    funext b
    cases b <;> simp [polyOfCode_zero, polyOfCode_one]
  rw [eq]

/-- A zero remainder certifies a root at a specified power of the residue of `X`. -/
theorem eval₂_root_pow_of_evalModCode_eq_zero {f : (ZMod 2)[X]} {p g i : ℕ}
    (ι : ZMod 2 →+* AdjoinRoot f) (hf : f = polyOfCode p)
    (h : evalModCode g (powModCode 2 i p) p = 0) :
    eval₂ ι (AdjoinRoot.root f ^ i) (polyOfCode g) = 0 := by
  subst f
  have he := mk_polyOfCode_evalModCode g (powModCode 2 i p) p ι
  rw [h, polyOfCode_zero, map_zero, mk_polyOfCode_powModCode, polyOfCode_two,
    AdjoinRoot.mk_X] at he
  exact he.symm

/-- Certify a progression of roots by evaluating only a list of representatives.
Each required exponent must lie in a represented binary cyclotomic coset modulo `n`.
The search bound `d` limits the number of doublings to check per representative. -/
theorem eval₂_root_pow_of_coset_cover {f : (ZMod 2)[X]} {p g n b c len : ℕ}
    (ι : ZMod 2 →+* AdjoinRoot f) (hf : f = polyOfCode p)
    (period : AdjoinRoot.root f ^ n = 1) (reps : List ℕ) (d : ℕ)
    (checks : ∀ r ∈ reps, evalModCode g (powModCode 2 r p) p = 0)
    (cover : ∀ i : Fin len, ∃ r ∈ reps, ∃ j : Fin d, b + i.val * c ≡ r * 2 ^ j.val [MOD n]) :
    ∀ i < len, eval₂ ι (AdjoinRoot.root f ^ (b + i * c)) (polyOfCode g) = 0 := by
  intro i hi
  obtain ⟨r, hr, j, hj⟩ := cover ⟨i, hi⟩
  exact eval₂_pow_eq_zero_of_modEq ι period
    (eval₂_root_pow_of_evalModCode_eq_zero ι hf (checks r hr)) (by rw [ZMod.card]; exact hj.symm)

end Cslib
