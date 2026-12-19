/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
import CslibFrontier.Tactic.TotalDegree

/-!
# Multilinear extensions of functions on the cube

Every function `g : (ι → Bool) → R` on a finite cube is the restriction of a multilinear
polynomial: the sum over the points `a` of the cube of `g a` times the indicator polynomial of `a`,
the product of `X i` over the coordinates where `a i` is true and of `1 - X i` over the others.
Its total degree is at most the dimension.

## Main definitions

* `Cslib.BitString.indicatorPoly`: the multilinear polynomial that is `1` at a point of the cube
  and `0` at every other point.
* `Cslib.BitString.indicatorWeight`: the computable indicator weight
  `∏ i, if a i then z i else 1 - z i`.
* `Cslib.BitString.multilinearExtension`: the multilinear extension of a function on the cube.
* `Cslib.BitString.eqPoly`: the multilinear equality indicator polynomial on `Fin s`.

## Main results

* `Cslib.BitString.indicatorWeight_eq_eval_indicatorPoly`: `indicatorWeight` agrees with
  evaluating `indicatorPoly`.
* `Cslib.BitString.eval_multilinearExtension`: the extension agrees with the function on the cube.
* `Cslib.BitString.eval_multilinearExtension_eq_sum`: the extension at any point, in the indicator
  basis.
* `Cslib.BitString.eval_multilinearExtension_fin_succ`: splitting off the first variable.
* `Cslib.BitString.totalDegree_multilinearExtension_le`: its total degree is at most the
  dimension.
* `Cslib.BitString.indicatorPoly_mem_restrictDegree`,
  `Cslib.BitString.multilinearExtension_mem_restrictDegree`: multilinear extensions have degree at
  most one in each variable.
* `Cslib.BitString.eval_eqPoly`, `Cslib.BitString.eval_eqPoly_bitPoint`,
  `Cslib.BitString.eval_eqPoly_append`, `Cslib.BitString.sum_eval_eqPoly_bitPoint`,
  `Cslib.BitString.degreeOf_eqPoly_le_one`,
  `Cslib.BitString.degreeOf_multilinearExtension_le_one`: evaluation, factorization, partition of
  unity, and degree-1 bounds for `eqPoly` and `multilinearExtension`.
* `Cslib.BitString.eval_multilinearExtension_eq_sum_eqPoly`,
  `Cslib.BitString.multilinearExtension_eq_zero_iff`,
  `Cslib.BitString.eval_multilinearExtension_const`,
  `Cslib.BitString.eval_multilinearExtension_curry_right`,
  `Cslib.BitString.eval_multilinearExtension_curry_left`: `eqPoly`-basis expansion, vanishing,
  constant-function, and two-block currying identities for `multilinearExtension`.
* `Cslib.BitString.map_multilinearExtension`: mapping the coefficient ring maps cube values.
* `Cslib.BitString.rename_multilinearExtension`: renaming the coordinates along an equivalence
  gives the multilinear extension of the function read through the equivalence.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Section 1.2 for the indicator
  polynomials.
-/

@[expose] public section

open MvPolynomial

namespace Cslib.BitString

variable {ι κ R : Type*} [CommRing R]

/-- The indicator polynomial of a point `a` of the cube: the product of `X i` where `a i` is true
and of `1 - X i` where it is false. -/
noncomputable def indicatorPoly [Fintype ι] (a : ι → Bool) : MvPolynomial ι R :=
  ∏ i, if a i then X i else 1 - X i

/-- The multilinear extension of a function on the cube. -/
noncomputable def multilinearExtension [Fintype ι] [DecidableEq ι] (g : (ι → Bool) → R) :
    MvPolynomial ι R :=
  ∑ a, C (g a) * indicatorPoly a

/-- The value of an indicator polynomial at any point. -/
theorem eval_indicatorPoly_apply [Fintype ι] (a : ι → Bool) (z : ι → R) :
    eval z (indicatorPoly a : MvPolynomial ι R) = ∏ i, if a i then z i else 1 - z i := by
  simp [indicatorPoly, map_prod, apply_ite]

/-- The computable indicator weight `∏ i, if a i then z i else 1 - z i` of a point `a` of the cube
evaluated at `z`. -/
def indicatorWeight [Fintype ι] (z : ι → R) (a : ι → Bool) : R :=
  ∏ i, if a i then z i else 1 - z i

/-- `indicatorWeight z a` equals `MvPolynomial.eval z (indicatorPoly a)`. -/
@[simp, scoped grind =]
theorem indicatorWeight_eq_eval_indicatorPoly [Fintype ι] (z : ι → R) (a : ι → Bool) :
    indicatorWeight z a = eval z (indicatorPoly a : MvPolynomial ι R) :=
  (eval_indicatorPoly_apply a z).symm

/-- On the cube, the indicator polynomial of `a` is `1` at `a` and `0` elsewhere. -/
theorem eval_indicatorPoly [Fintype ι] (a x : ι → Bool) :
    eval (fun i => bitVal R (x i)) (indicatorPoly a : MvPolynomial ι R) =
      if a = x then 1 else 0 := by
  rw [eval_indicatorPoly_apply]
  split_ifs with h
  · subst h
    exact Finset.prod_eq_one fun i _ => by cases a i <;> simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (by cases ha : a i <;> cases hx : x i <;> simp_all)

/-- The point of `R^ι` with the coordinates of the bit string `x`. -/
abbrev bitPoint (x : ι → Bool) : ι → R := fun i => bitVal R (x i)

/-- The multilinear extension at any point is the sum of the values of the function weighted by the
indicator polynomials. -/
theorem eval_multilinearExtension_eq_sum [Fintype ι] [DecidableEq ι] (g : (ι → Bool) → R)
    (z : ι → R) : eval z (multilinearExtension g) = ∑ a, g a * eval z (indicatorPoly a) := by
  simp [multilinearExtension]

/-- **Splitting off the first variable**: the multilinear extension in `n + 1` variables is the
combination, with weights `1 - y 0` and `y 0`, of the multilinear extensions of the two halves of
the function. -/
theorem eval_multilinearExtension_fin_succ {n : ℕ} (g : (Fin (n + 1) → Bool) → R)
    (y : Fin (n + 1) → R) :
    eval y (multilinearExtension g) =
      (1 - y 0) * eval (Fin.tail y) (multilinearExtension fun z => g (Fin.cons false z)) +
        y 0 * eval (Fin.tail y) (multilinearExtension fun z => g (Fin.cons true z)) := by
  simp only [eval_multilinearExtension_eq_sum, eval_indicatorPoly_apply]
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Bool).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, add_comm]
  simp [Fin.prod_univ_succ, Finset.mul_sum, Fin.tail, mul_left_comm]

/-- The multilinear extension agrees with the function on the cube. -/
theorem eval_multilinearExtension [Fintype ι] [DecidableEq ι] (g : (ι → Bool) → R)
    (x : ι → Bool) : eval (fun i => bitVal R (x i)) (multilinearExtension g) = g x := by
  simp only [multilinearExtension, map_sum, map_mul, eval_C, eval_indicatorPoly, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- An indicator polynomial has total degree at most the dimension. -/
theorem totalDegree_indicatorPoly_le [Fintype ι] (a : ι → Bool) :
    (indicatorPoly a : MvPolynomial ι R).totalDegree ≤ Fintype.card ι := by
  total_degree [indicatorPoly]

/-- The multilinear extension has total degree at most the dimension. -/
theorem totalDegree_multilinearExtension_le [Fintype ι] [DecidableEq ι] (g : (ι → Bool) → R) :
    (multilinearExtension g).totalDegree ≤ Fintype.card ι := by
  total_degree [multilinearExtension, totalDegree_indicatorPoly_le]

/-- An indicator polynomial has degree at most one in each variable. -/
theorem indicatorPoly_mem_restrictDegree [Fintype ι] (a : ι → Bool) :
    (indicatorPoly a : MvPolynomial ι R) ∈ restrictDegree ι R 1 := by
  classical
  nontriviality R
  rw [mem_restrictDegree]
  intro s hs j
  refine (degreeOf_le_iff.mp ?_) s hs
  refine (degreeOf_prod_le j _ _).trans ?_
  calc ∑ k, degreeOf j (if a k then X k else 1 - X k : MvPolynomial ι R)
      ≤ ∑ k, if j = k then 1 else 0 := Finset.sum_le_sum fun k _ => by
        have hX : degreeOf j (X k : MvPolynomial ι R) = if j = k then 1 else 0 := degreeOf_X j k
        by_cases hk : a k
        · simp only [hk, ite_true, hX, le_refl]
        · simp only [hk, Bool.false_eq_true, ite_false]
          refine (degreeOf_sub_le _ _ _).trans ?_
          rw [hX, ← C_1, degreeOf_C]
          simp
    _ = 1 := by simp

/-- The multilinear extension of a function on the cube has degree at most one in each
variable. -/
theorem multilinearExtension_mem_restrictDegree [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → R) : multilinearExtension g ∈ restrictDegree ι R 1 :=
  Submodule.sum_mem _ fun a _ => by
    rw [C_mul']
    exact Submodule.smul_mem _ _ (indicatorPoly_mem_restrictDegree a)

/-- Mapping the coefficient ring maps the values of the function being extended. -/
theorem map_multilinearExtension {S : Type*} [CommRing S] [Fintype ι] [DecidableEq ι]
    (h : R →+* S) (g : (ι → Bool) → R) :
    MvPolynomial.map h (multilinearExtension g) = multilinearExtension (h ∘ g) := by
  simp only [multilinearExtension, indicatorPoly, map_sum, map_mul, map_C, map_prod,
    apply_ite (MvPolynomial.map h), map_X, map_sub, map_one, Function.comp_apply]

/-- Renaming the coordinates along an equivalence `e` turns the multilinear extension of `g` into
the multilinear extension of `g` read through `e`. -/
theorem rename_multilinearExtension [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (g : (ι → Bool) → R) :
    rename e (multilinearExtension g) = multilinearExtension fun z => g (z ∘ e) := by
  simp only [multilinearExtension, indicatorPoly, map_sum, map_mul, rename_C, map_prod,
    apply_ite (rename e), rename_X, map_sub, map_one]
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl Bool)) _ _ fun a => ?_
  congr 1
  · simp [Equiv.arrowCongr, Function.comp_assoc]
  · exact Fintype.prod_equiv e _ _ fun i => by simp [Equiv.arrowCongr]

/-- The multilinear equality indicator polynomial on `Fin s`, taking value
`∏ i, (r i * z i + (1 - r i) * (1 - z i))`, which equals `1` at `bitPoint b = r` when both are
Boolean. -/
noncomputable def eqPoly {s : ℕ} {R : Type*} [CommRing R] (r : Fin s → R) :
    MvPolynomial (Fin s) R :=
  ∏ i : Fin s, (C (r i) * X i + C (1 - r i) * (1 - X i))

theorem eval_eqPoly {s : ℕ} {R : Type*} [CommRing R] (r z : Fin s → R) :
    MvPolynomial.eval z (eqPoly r) = ∏ i : Fin s, (r i * z i + (1 - r i) * (1 - z i)) := by
  simp only [eqPoly, map_prod, map_add, map_mul, map_sub, map_one, eval_C, eval_X]

theorem eval_eqPoly_bitPoint {s : ℕ} {R : Type*} [CommRing R] (r : Fin s → R)
    (b : Fin s → Bool) :
    MvPolynomial.eval (bitPoint b) (eqPoly r) = MvPolynomial.eval r (indicatorPoly b) := by
  rw [eval_eqPoly, eval_indicatorPoly_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases hbi : b i <;> simp [bitPoint, bitVal, hbi]

/-- Every variable in `eqPoly r` has individual degree at most `1`. -/
theorem degreeOf_eqPoly_le_one {s : ℕ} {R : Type*} [CommRing R] (r : Fin s → R) (v : Fin s) :
    (eqPoly r).degreeOf v ≤ 1 := by
  rcases subsingleton_or_nontrivial R with hR | _
  · simp [Subsingleton.elim (eqPoly r) 0]
  · unfold eqPoly
    refine (MvPolynomial.degreeOf_prod_le _ _ _).trans
      (le_trans (Finset.sum_le_sum (g := fun i => if i = v then 1 else 0) fun i _ => ?_)
        (by simp))
    have h1 : (C (r i) * (X i : MvPolynomial (Fin s) R)).degreeOf v ≤ if i = v then 1 else 0 :=
      (MvPolynomial.degreeOf_mul_le _ _ _).trans (by
        rw [MvPolynomial.degreeOf_C, zero_add, MvPolynomial.degreeOf_X]
        simp [eq_comm])
    have h2 : (C (1 - r i) * (1 - X i : MvPolynomial (Fin s) R)).degreeOf v ≤
        if i = v then 1 else 0 :=
      (MvPolynomial.degreeOf_mul_le _ _ _).trans (by
        rw [MvPolynomial.degreeOf_C, zero_add, sub_eq_add_neg]
        refine (MvPolynomial.degreeOf_add_le _ _ _).trans ?_
        rw [MvPolynomial.degreeOf_one, MvPolynomial.degreeOf_neg, MvPolynomial.degreeOf_X]
        simp [eq_comm])
    exact (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le h1 h2)

/-- Every variable in `multilinearExtension f` has individual degree at most `1`. -/
theorem degreeOf_multilinearExtension_le_one {s : ℕ} {R : Type*} [CommRing R]
    (f : (Fin s → Bool) → R) (v : Fin s) :
    (multilinearExtension f).degreeOf v ≤ 1 :=
  MvPolynomial.degreeOf_le_iff.mpr fun m hm =>
    (MvPolynomial.mem_restrictDegree _ _ _).mp (multilinearExtension_mem_restrictDegree f) m hm v

/-- `bitPoint` commutes with `Fin.append`. -/
@[simp] theorem bitPoint_append {a b : ℕ} {R : Type*} [CommRing R]
    (x : Fin a → Bool) (y : Fin b → Bool) :
    bitPoint (R := R) (Fin.append x y) =
      Fin.append (bitPoint (R := R) x) (bitPoint (R := R) y) := by
  ext idx
  refine Fin.addCases (fun i => ?_) (fun j => ?_) idx <;>
    simp [bitPoint, Fin.append_left, Fin.append_right]

/-- `eqPoly` factors multiplicatively across `Fin.append`. -/
theorem eval_eqPoly_append {a b : ℕ} {R : Type*} [CommRing R]
    (u x : Fin a → R) (v y : Fin b → R) :
    MvPolynomial.eval (Fin.append x y) (eqPoly (Fin.append u v)) =
      MvPolynomial.eval x (eqPoly u) * MvPolynomial.eval y (eqPoly v) := by
  simp only [eval_eqPoly, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

/-- Evaluating a multilinear extension in the `eqPoly` basis. -/
theorem eval_multilinearExtension_eq_sum_eqPoly {s : ℕ} {R : Type*} [CommRing R]
    (f : (Fin s → Bool) → R) (r : Fin s → R) :
    MvPolynomial.eval r (multilinearExtension f) =
      ∑ b : Fin s → Bool, f b * MvPolynomial.eval (bitPoint (R := R) b) (eqPoly r) := by
  rw [eval_multilinearExtension_eq_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [eval_eqPoly_bitPoint]

/-- A multilinear extension vanishes as a polynomial iff its Boolean-hypercube table is zero. -/
theorem multilinearExtension_eq_zero_iff {s : ℕ} {R : Type*} [CommRing R]
    (f : (Fin s → Bool) → R) :
    multilinearExtension f = 0 ↔ ∀ b : Fin s → Bool, f b = 0 := by
  constructor
  · intro h b
    have hval := congrArg (MvPolynomial.eval (bitPoint (R := R) b)) h
    simpa only [eval_multilinearExtension, map_zero] using hval
  · intro h
    simp only [multilinearExtension, h, map_zero, zero_mul, Finset.sum_const_zero]

/-- The `eqPoly` basis weights sum to `1` over the Boolean hypercube `{0, 1}^s`. -/
@[simp] theorem sum_eval_eqPoly_bitPoint {s : ℕ} {R : Type*} [CommRing R] (r : Fin s → R) :
    ∑ b : Fin s → Bool, MvPolynomial.eval (bitPoint (R := R) b) (eqPoly r) = 1 := by
  have h := Fintype.prod_sum (fun (i : Fin s) (c : Bool) => if c then r i else 1 - r i)
  have h1 : (∏ i : Fin s, ∑ c : Bool, if c then r i else 1 - r i) = (1 : R) := by
    refine Finset.prod_eq_one fun i _ => ?_
    simp
  calc ∑ b : Fin s → Bool, MvPolynomial.eval (bitPoint (R := R) b) (eqPoly r)
      = ∑ b : Fin s → Bool, ∏ i : Fin s, if b i then r i else 1 - r i := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [eval_eqPoly_bitPoint, eval_indicatorPoly_apply]
    _ = ∏ i : Fin s, ∑ c : Bool, if c then r i else 1 - r i := h.symm
    _ = 1 := h1

/-- The multilinear extension of a constant function evaluates to that constant everywhere. -/
@[simp] theorem eval_multilinearExtension_const {s : ℕ} {R : Type*} [CommRing R]
    (a : R) (r : Fin s → R) :
    MvPolynomial.eval r (multilinearExtension fun _ : Fin s → Bool => a) = a := by
  rw [eval_multilinearExtension_eq_sum_eqPoly, ← Finset.mul_sum, sum_eval_eqPoly_bitPoint, mul_one]

/-- Currying a two-block multilinear extension by fixing the second block `ry` first. -/
theorem eval_multilinearExtension_curry_right {a b : ℕ} {R : Type*} [CommRing R]
    (f : (Fin (a + b) → Bool) → R) (rx : Fin a → R) (ry : Fin b → R) :
    MvPolynomial.eval (Fin.append rx ry) (multilinearExtension f) =
      MvPolynomial.eval rx (multilinearExtension fun x =>
        MvPolynomial.eval ry (multilinearExtension fun y => f (Fin.append x y))) := by
  rw [eval_multilinearExtension_eq_sum_eqPoly, ← (Fin.appendEquiv a b).sum_comp,
    Fintype.sum_prod_type, eval_multilinearExtension_eq_sum_eqPoly]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [eval_multilinearExtension_eq_sum_eqPoly, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Fin.appendEquiv, Equiv.coe_fn_mk, bitPoint_append, eval_eqPoly_append]
  ac_rfl

/-- Currying a two-block multilinear extension by fixing the first block `rx` first. -/
theorem eval_multilinearExtension_curry_left {a b : ℕ} {R : Type*} [CommRing R]
    (f : (Fin (a + b) → Bool) → R) (rx : Fin a → R) (ry : Fin b → R) :
    MvPolynomial.eval (Fin.append rx ry) (multilinearExtension f) =
      MvPolynomial.eval ry (multilinearExtension fun y =>
        MvPolynomial.eval rx (multilinearExtension fun x => f (Fin.append x y))) := by
  rw [eval_multilinearExtension_eq_sum_eqPoly, ← (Fin.appendEquiv a b).sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm, eval_multilinearExtension_eq_sum_eqPoly]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [eval_multilinearExtension_eq_sum_eqPoly, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Fin.appendEquiv, Equiv.coe_fn_mk, bitPoint_append, eval_eqPoly_append]
  rw [mul_assoc]

end Cslib.BitString
