/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Algebra.Homological.HilbertBurch
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Checked Witnesses and Axiom Guards for `HilbertBurch`

Exercises every public theorem and definition in `Cslib.Algebra.Homological.HilbertBurch`:

1. Concrete `3 × 2` integer matrix `M = !![2, 1; 1, 3; 0, 1]` with coprime signed minors
   `(1, -2, 5)`, exercising forward exactness (UFD branch) and converse uniqueness up to unit
   (unit-minor branch `hilbertBurchIdeal M = ⊤`) at `a = 5`.
2. Concrete **non-unit-minor** UFD witness `M = !![Polynomial.X; 2]` over `Polynomial ℤ` with
   `hilbertBurchIdeal M = Ideal.span {2, -X} ≠ ⊤`, exercising the UFD branch `.left` of
   `hilbertBurch_converse_ufd_and_unitMinor` at `a = 3` and retaining all 4 conjuncts.
3. Affine twisted cubic resolution over `ZMod 2` and `ℚ`, plus depth-`1` sharpness witness over
   `ℤ[X₀, X₁]`.
4. Standard-axiom `#guard_msgs` verification for all `8` public declarations, plus top-level
   `assert_not_exists Real` and `assert_not_exists Complex`.
-/

assert_not_exists Real
assert_not_exists Complex

namespace CslibFrontierTests.Foundations.Algebra.Homological.HilbertBurch

open Cslib.Algebra.Homological.HilbertBurch
open scoped BigOperators Pointwise

/-- Concrete `3 × 2` integer matrix `M = !![2, 1; 1, 3; 0, 1]` with coprime signed minors
`(1, -2, 5)`, exercising forward exactness (UFD branch) and converse uniqueness up to unit
(unit-minor branch) at `a = 5`. -/
example :
    let M : Matrix (Fin 3) (Fin 2) ℤ := !![2, 1; 1, 3; 0, 1]
    hilbertBurchMinor M 0 = 1 ∧
      hilbertBurchMinor M 1 = -2 ∧
      hilbertBurchMinor M 2 = 5 ∧
      hilbertBurchIdeal M = ⊤ ∧
      Function.Injective (Matrix.mulVecLin M) ∧
      LinearMap.range (Matrix.mulVecLin M) = LinearMap.ker (hilbertBurchMap M 5) ∧
      (∃! a : ℤ, a ∈ nonZeroDivisors ℤ ∧ hilbertBurchMap M 5 = hilbertBurchMap M a) ∧
      (∃ a : ℤ, a ∈ nonZeroDivisors ℤ ∧
        (5 : ℤ) • hilbertBurchIdeal M = a • hilbertBurchIdeal M ∧
        ∀ b : ℤ, (5 : ℤ) • hilbertBurchIdeal M = b • hilbertBurchIdeal M → Associated a b) := by
  dsimp only
  let M : Matrix (Fin 3) (Fin 2) ℤ := !![2, 1; 1, 3; 0, 1]
  have hd0 : hilbertBurchMinor M 0 = 1 := by rw [hilbertBurchMinor, Matrix.det_fin_two]; decide
  have hd1 : hilbertBurchMinor M 1 = -2 := by rw [hilbertBurchMinor, Matrix.det_fin_two]; decide
  have hd2 : hilbertBurchMinor M 2 = 5 := by rw [hilbertBurchMinor, Matrix.det_fin_two]; decide
  have hTop : hilbertBurchIdeal M = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← hd0]
    exact Ideal.subset_span ⟨0, rfl⟩
  have h5nzd : (5 : ℤ) ∈ nonZeroDivisors ℤ := mem_nonZeroDivisors_of_ne_zero (by decide)
  have hcop : ∀ p : ℤ, Irreducible p → ¬ ∀ i : Fin 3, p ∣ hilbertBurchMinor M i := by
    intro p hp hall
    exact hp.not_isUnit (isUnit_of_dvd_one (hd0 ▸ hall 0))
  have hexUFD := (hilbertBurch_resolution_exact M h5nzd).right ⟨0, by rw [hd0]; decide⟩ hcop
  have hI5 : ∃ c : ℤ, c ∈ (5 : ℤ) • hilbertBurchIdeal M ∧ c ∈ nonZeroDivisors ℤ := by
    refine ⟨5, ?_, h5nzd⟩
    rw [hTop, Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨1, Submodule.mem_top, by rw [smul_eq_mul, mul_one]⟩
  have hconv := (hilbertBurch_converse_ufd_and_unitMinor
    hI5 hexUFD.left hexUFD.right.left hexUFD.right.right).right hTop
  exact ⟨hd0, hd1, hd2, hTop, hexUFD.left, hexUFD.right.left, hconv.left, hconv.right⟩

/-- Concrete **non-unit-minor** UFD witness over `Polynomial ℤ`: `M = !![X; 2]` has signed minors
`(2, -X)` generating the proper ideal `(2, X) ≠ ⊤`, exercising the UFD converse branch `.left` of
`hilbertBurch_converse_ufd_and_unitMinor` at `a = 3` and retaining all 4 conjuncts. -/
example :
    let R := Polynomial ℤ
    let M : Matrix (Fin 2) (Fin 1) R := !![Polynomial.X; 2]
    let a0 : R := 3
    hilbertBurchIdeal M ≠ ⊤ ∧
      (∃ i : Fin 2, hilbertBurchMinor M i ≠ 0) ∧
      (∀ p : R, Irreducible p → ¬ ∀ i : Fin 2, p ∣ hilbertBurchMinor M i) ∧
      (∃! a : R, a ∈ nonZeroDivisors R ∧ hilbertBurchMap M a0 = hilbertBurchMap M a) ∧
      (∃ a : R, a ∈ nonZeroDivisors R ∧ a0 • hilbertBurchIdeal M = a • hilbertBurchIdeal M ∧
        ∀ b : R, a0 • hilbertBurchIdeal M = b • hilbertBurchIdeal M → Associated a b) := by
  dsimp only
  let R := Polynomial ℤ
  let M : Matrix (Fin 2) (Fin 1) R := !![Polynomial.X; 2]
  let a0 : R := 3
  have hd0 : hilbertBurchMinor M 0 = 2 := by
    rw [hilbertBurchMinor, Matrix.det_fin_one]
    simp only [Fin.val_zero, pow_zero, one_mul, Matrix.submatrix_apply, id_eq, M]
    rw [show (0 : Fin 2).succAbove 0 = 1 by decide]
    simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
  have hd1 : hilbertBurchMinor M 1 = -Polynomial.X := by
    rw [hilbertBurchMinor, Matrix.det_fin_one]
    simp only [Fin.val_one, pow_one, Matrix.submatrix_apply, id_eq, M]
    rw [show (1 : Fin 2).succAbove 0 = 0 by decide]
    simp only [Matrix.of_apply, Matrix.cons_val_zero]; ring
  have hNeTop : hilbertBurchIdeal M ≠ ⊤ := by
    intro hTop
    have h1 : (1 : R) ∈ hilbertBurchIdeal M := hTop ▸ Submodule.mem_top
    let ev0 : R →+* ZMod 2 := (Int.castRingHom (ZMod 2)).comp (Polynomial.evalRingHom 0)
    have hle : hilbertBurchIdeal M ≤ RingHom.ker ev0 := by
      rw [hilbertBurchIdeal, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]
      fin_cases i
      · change ((Polynomial.eval 0 (hilbertBurchMinor M 0) : ℤ) : ZMod 2) = 0
        rw [hd0, Polynomial.eval_ofNat]; decide
      · change ((Polynomial.eval 0 (hilbertBurchMinor M 1) : ℤ) : ZMod 2) = 0
        rw [hd1, Polynomial.eval_neg, Polynomial.eval_X]; decide
    have h10 : ev0 1 = 0 := RingHom.mem_ker.mp (hle h1)
    rw [map_one] at h10
    exact one_ne_zero h10
  have hreg : IsRegSeqTwo (2 : R) (-Polynomial.X) := by
    have h2nzd : (2 : R) ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero fun h => by
      have := congrArg (fun p : R => p.coeff 0) h; simp at this
    refine ⟨h2nzd, mem_nonZeroDivisors_iff_right.mpr fun q hq => ?_⟩
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hq
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    obtain ⟨g, hg⟩ := hq
    have hcoeff : ∀ k : ℕ, (2 : ℤ) ∣ f.coeff k := fun k => by
      have hk := congrArg (fun p : R => p.coeff (k + 1)) hg
      rw [mul_neg, Polynomial.coeff_neg, Polynomial.coeff_mul_X,
        show (2 : R) = Polynomial.C 2 from rfl, Polynomial.coeff_C_mul] at hk
      exact ⟨-g.coeff (k + 1), by omega⟩
    refine ⟨∑ k ∈ f.support, Polynomial.monomial k (f.coeff k / 2), ?_⟩
    ext k
    rw [show (2 : R) = Polynomial.C 2 from rfl, Polynomial.coeff_C_mul]
    rw [show (∑ m ∈ f.support, Polynomial.monomial m (f.coeff m / 2)).coeff k =
      ∑ m ∈ f.support, (Polynomial.monomial m (f.coeff m / 2)).coeff k from
      map_sum (Polynomial.lcoeff ℤ k) _ _]
    by_cases hfk : f.coeff k = 0
    · rw [hfk, Finset.sum_eq_zero]
      · rw [mul_zero]
      · intro m hm
        have hmk : m ≠ k := fun h => Polynomial.mem_support_iff.mp hm (h ▸ hfk)
        rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne hmk.symm]
    · rw [Finset.sum_eq_single k]
      · rw [Polynomial.coeff_monomial, Finsupp.single_eq_same]
        obtain ⟨c, hc⟩ := hcoeff k
        omega
      · intro m _ hmk; rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne hmk.symm]
      · intro hk; exact absurd (Polynomial.mem_support_iff.mpr hfk) hk
  have ha0 : a0 ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero fun h => by
    have := congrArg (fun p : R => p.coeff 0) h; simp [a0] at this
  have hex := (hilbertBurch_resolution_exact M ha0).left
    ⟨2, -Polynomial.X, hd0 ▸ Ideal.subset_span ⟨0, rfl⟩, hd1 ▸ Ideal.subset_span ⟨1, rfl⟩, hreg⟩
  have hI : ∃ c : R, c ∈ a0 • hilbertBurchIdeal M ∧ c ∈ nonZeroDivisors R := by
    refine ⟨a0 * 2, ?_, mul_mem ha0 hreg.left⟩
    rw [Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨2, hd0 ▸ Ideal.subset_span ⟨0, rfl⟩, rfl⟩
  have hUFD := (hilbertBurch_converse_ufd_and_unitMinor
    hI hex.left hex.right.left hex.right.right).left
  exact ⟨hNeTop, hUFD.left, hUFD.right.left, hUFD.right.right.left, hUFD.right.right.right⟩

/-- Concrete affine twisted cubic over `ZMod 2` and `ℚ`, plus depth-`1` sharpness witness over
`ℤ[X₀, X₁]`. -/
example :
    (let S := MvPolynomial (Fin 3) (ZMod 2)
     let M : Matrix (Fin 3) (Fin 2) S :=
       !![MvPolynomial.X 2, MvPolynomial.X 1;
          MvPolynomial.X 1, MvPolynomial.X 0;
          MvPolynomial.X 0, 1]
     hilbertBurchMinor M 0 = MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2 ∧
       Function.Injective (Matrix.mulVecLin M) ∧
       LinearMap.range (Matrix.mulVecLin M) = LinearMap.ker (hilbertBurchMap M 1)) ∧
    (let T := MvPolynomial (Fin 2) ℤ
     let Mbad : Matrix (Fin 2) (Fin 1) T :=
       !![MvPolynomial.X 0 ^ 2; MvPolynomial.X 0 * MvPolynomial.X 1]
     ![MvPolynomial.X 0, MvPolynomial.X 1] ∈ LinearMap.ker (hilbertBurchMap Mbad 1) ∧
       ![MvPolynomial.X 0, MvPolynomial.X 1] ∉ LinearMap.range (Matrix.mulVecLin Mbad)) := by
  have h2 := (hilbertBurch_twistedCubic_and_sharpness (ZMod 2)).left
  have hex := h2.right.right.right.right.left 1 (one_mem (nonZeroDivisors _))
  have hsh := (hilbertBurch_twistedCubic_and_sharpness ℚ).right
  exact ⟨⟨h2.left, hex.left, hex.right.left⟩,
    ⟨hsh.right.right.right.left, hsh.right.right.right.right⟩⟩

/-! ### Standard-axiom guards for all `8` public declarations -/

/--
info: 'Cslib.Algebra.Homological.HilbertBurch.hilbertBurchMinor' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hilbertBurchMinor

/--
info: 'Cslib.Algebra.Homological.HilbertBurch.hilbertBurchIdeal' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hilbertBurchIdeal

/--
info: 'Cslib.Algebra.Homological.HilbertBurch.hilbertBurchMap' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hilbertBurchMap

/--
info: 'Cslib.Algebra.Homological.HilbertBurch.IsRegSeqTwo' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsRegSeqTwo

/--
info: 'Cslib.Algebra.Homological.HilbertBurch.hilbertBurch_syzygy_adjugate_and_injective' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hilbertBurch_syzygy_adjugate_and_injective

/--
info: 'Cslib.Algebra.Homological.HilbertBurch.hilbertBurch_resolution_exact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hilbertBurch_resolution_exact

/--
info: 'Cslib.Algebra.Homological.HilbertBurch.hilbertBurch_converse_ufd_and_unitMinor' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hilbertBurch_converse_ufd_and_unitMinor

/--
info: 'Cslib.Algebra.Homological.HilbertBurch.hilbertBurch_twistedCubic_and_sharpness' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hilbertBurch_twistedCubic_and_sharpness

end CslibFrontierTests.Foundations.Algebra.Homological.HilbertBurch
