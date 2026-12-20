/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.RingTheory.LaurentSeries.PolynomialBranch
public import CslibFrontier.Foundations.RingTheory.MvPolynomial.HyperplaneFiltration
import CslibFrontier.Foundations.RingTheory.LaurentSeries.CurvePole
public import CslibFrontier.Foundations.RingTheory.LaurentSeries.BranchApproximation
public import CslibFrontier.Foundations.RingTheory.LaurentSeries.BoundaryPin
import Mathlib.FieldTheory.Finite.Basic
import CslibFrontier.Foundations.Data.MvPolynomial.TotalDegreeDimension
import CslibFrontier.Foundations.RingTheory.MvPolynomial.CurveHilbert

/-!
# A common pole bound for the Cartier test box

An affine Hilbert bound of slope `D` controls all test poles in the box of height `H`.
The bound also depends on the number of coordinates and the degrees of the equations.
The parameter differential is regular whenever the parameter has nonnegative order.
A branch satisfying `h` equations in its `h + 1` coordinates has such a bound when the
`h × h` Jacobian minor in the variables `some j` is nonzero along the branch.

## Main definitions

* `hilbertFunction` counts the dimension of the evaluated polynomial filtration.

## Main results

* `Cslib.CartierRow.BranchEvaluation.hilbertFunction_le_of_jacobian`: a nonsingular system
  of `h` equations of degree at most `d` bounds the Hilbert function of the branch by
  `D * N + D * (h + 1)`, where `D = (d + 1) ^ (h + 1)`.
* `Cslib.CartierRow.BranchEvaluation.poleBound_tests_le` controls all test differentials
  using a common Hilbert bound.
-/

public section

namespace Cslib.CartierRow.BranchEvaluation

open scoped LaurentSeries
open Finset MvPolynomial Cslib.ForMathlib.MvPolynomial
open Cslib.ForMathlib.LaurentSeries (pole_order_le_of_hilbert_bound)
variable {k κ ι : Type*} [Field k] [Field κ] [Fintype ι] (e : BranchEvaluation k κ⸨X⸩ ι)

private theorem derivative_regular (t : κ⸨X⸩) (ht : 0 ≤ t.order) :
    0 ≤ (LaurentSeries.derivative κ t).order := by
  by_contra! h
  let dt := LaurentSeries.derivative κ t
  change dt.order < 0 at h
  have he : dt.coeff dt.order ≠ 0 := fun hz => (by
    have hh := HahnSeries.coeff_order_eq_zero.mp hz
    simp [hh] at h)
  apply he
  change (LaurentSeries.hasseDeriv κ 1 t).coeff dt.order = 0
  rw [LaurentSeries.hasseDeriv_coeff]
  by_cases hm : dt.order = -1
  · simp [hm]
  rw [HahnSeries.coeff_eq_zero_of_lt_order
    (by omega : dt.order + (↑(1 : ℕ) : ℤ) < t.order)]
  simp

/-- The dimension of the degree-`N` filtration piece for the chosen constant field embedding. -/
@[expose] noncomputable def hilbertFunction (N : ℕ) : ℕ :=
  letI := e.constants.toAlgebra
  Module.finrank k (evalFiltration k e.values N)

/-- If the branch satisfies equations `g i` of total degree at most `d` and the `h × h`
Jacobian determinant of the `g i` in the variables `some j` is nonzero along the branch,
then the degree-`N` Hilbert function is at most `D * N + D * (h + 1)`, where
`h = Fintype.card ι` and `D = (d + 1) ^ (h + 1)`. -/
theorem hilbertFunction_le_of_jacobian [DecidableEq ι] (g : ι → MvPolynomial (Option ι) k)
    {d : ℕ} (hd : ∀ i, (g i).totalDegree ≤ d)
    (hg : ∀ i, eval₂Hom e.constants e.values (g i) = 0)
    (hJ : eval₂Hom e.constants e.values (Matrix.of (fun i j => pderiv (some j) (g i))).det ≠ 0)
    (N : ℕ) :
    e.hilbertFunction N ≤ (d + 1) ^ (Fintype.card ι + 1) * N +
      (d + 1) ^ (Fintype.card ι + 1) * (Fintype.card ι + 1) := by
  let := e.constants.toAlgebra
  rw [← Nat.mul_add, ← Nat.add_assoc]
  refine curve_filtration_le_linear e.values g hd hg ?_ N
  rw [RingHom.map_det] at hJ
  exact isUnit_iff_ne_zero.mpr hJ

omit [Fintype ι] in
private theorem order_constant [Finite k] (b : k) : (e.constants b).order = 0 := by
  let := Fintype.ofFinite k
  have h := congrArg (fun t : κ⸨X⸩ => t.order) (congrArg e.constants (FiniteField.pow_card b))
  simp only [map_pow, HahnSeries.order_pow, nsmul_eq_mul] at h
  have hq : (1 : ℤ) < Fintype.card k := by exact_mod_cast (Fintype.one_lt_card (α := k))
  by_contra! hn
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · nlinarith [mul_pos_of_neg_of_neg (sub_neg.mpr hq) hneg]
  · nlinarith [mul_pos (sub_pos.mpr hq) hpos]

/-- On a normalized branch with Hilbert slope at most `D` and `h = Fintype.card ι`,
the common test pole bound is at most the maximum of one and `D` times the sum
of `(h + 2) * H` and the equation degrees. -/
theorem poleBound_tests_le [DecidableEq ι] [Finite k] {β : Type*} [Fintype β]
    {p : ℕ} [Algebra (ZMod p) k] (B : Module.Basis β (ZMod p) k)
    (g : ι → MvPolynomial (Option ι) k) (hJ : e.jacobian (polynomialAmbient ∘ g) ≠ 0)
    (ht : 0 ≤ (e.parameter : κ⸨X⸩).order) (hs : ∃ s ∈ e.functionField, s.order = 1)
    {D C : ℕ} (hHilb : ∀ N, e.hilbertFunction N ≤ D * N + C) (H : ℕ) :
    poleBound (fun i : Index ι β H => e.evaluate (testMonomial B i) *
      (LaurentSeries.derivative κ e.parameter / e.jacobian (polynomialAmbient ∘ g))) ≤
        max 1 (D * ((Fintype.card ι + 2) * H + ∑ j, (g j).totalDegree)) := by
  classical
  let := e.constants.toAlgebra
  obtain ⟨s, hsK, hord⟩ := hs
  have hsn : s ≠ 0 := by rintro rfl; simp at hord
  obtain ⟨U, V, hv, he⟩ := e.exists_polynomial_fraction hsK
  change aeval e.values U / aeval e.values V = s at he
  change aeval e.values V ≠ 0 at hv
  have hu : aeval e.values U ≠ 0 := fun hz => hsn (by simpa [hz] using he.symm)
  have hop := HahnSeries.order_mul hsn hv
  rw [← (div_eq_iff hv).mp he, hord] at hop
  apply max_le (le_max_left ..)
  apply Finset.sup_le
  intro i _
  obtain ⟨P, Q, hP, hQ, hQnz, hval⟩ := exists_test_quotient e g hJ H i.1.val
    (mem_testBox.mp i.1.property) (B i.2)
  have hpole := pole_order_le_of_hilbert_bound (k := k) e.values hHilb
    (fun a _ => e.order_constant a) U V hu hv (by omega) P Q hP hQ hQnz
  change _ ≤ (eval₂Hom e.constants e.values P / eval₂Hom e.constants e.values Q).order at hpole
  rw [← hval] at hpole
  let f := e.evaluate (AddMonoidAlgebra.single i.1.val (B i.2)) / e.jacobian (polynomialAmbient ∘ g)
  let dt := LaurentSeries.derivative κ (e.parameter : κ⸨X⸩)
  have hl : e.evaluate (testMonomial B i) * (dt / e.jacobian (polynomialAmbient ∘ g)) = f * dt := by
    change e.evaluate (AddMonoidAlgebra.single i.1.val (B i.2)) * _ = _
    dsimp [f]; ring
  change (-(e.evaluate (testMonomial B i) *
    (dt / e.jacobian (polynomialAmbient ∘ g))).order).toNat ≤ _
  rw [hl]
  by_cases hn : f * dt = 0
  · simp [hn]
  rw [HahnSeries.order_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
  change _ ≤ f.order at hpole
  have hdt := derivative_regular _ ht
  change 0 ≤ dt.order at hdt
  omega

-- At the translated parameter 1 + X the derivative is nonzero and X is a uniformizer.
private example [Finite k] {β : Type*} [Fintype β] {p : ℕ} [Algebra (ZMod p) k]
    (B : Module.Basis β (ZMod p) k) (H : ℕ) :
    ∃ b : BranchEvaluation k k⸨X⸩ Empty, (b.parameter : k⸨X⸩).order = 0 ∧
      LaurentSeries.derivative k (b.parameter : k⸨X⸩) ≠ 0 ∧
      (∃ s ∈ b.functionField, s.order = 1) ∧
      poleBound (fun i : Index Empty β H => b.evaluate (testMonomial B i) *
        LaurentSeries.derivative k b.parameter) ≤ max 1 (2 * H) := by
  let x : k⸨X⸩ := HahnSeries.single 1 1
  have hc : (1 + x).coeff 0 ≠ 0 := by simp [x]
  have ht : 1 + x ≠ 0 := fun hz => hc (by rw [hz]; rfl)
  let b : BranchEvaluation k k⸨X⸩ Empty := ⟨algebraMap k _, Empty.elim, Units.mk0 _ ht⟩
  have ho : (b.parameter : k⸨X⸩).order = 0 := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc) ?_
    apply (HahnSeries.le_order_iff_forall ht).mpr
    intro j hj
    simp [x, hj.ne, show j ≠ 1 by omega]
  have hs : ∃ s ∈ b.functionField, s.order = 1 := by
    refine ⟨x, ?_, HahnSeries.order_single one_ne_zero⟩
    have hm : 1 + x ∈ b.functionField :=
      Subfield.subset_closure ⟨polynomialAmbient (X none), ordinary_polynomialAmbient _,
        by simp [evaluate_polynomialAmbient, b, values]⟩
    simpa using b.functionField.sub_mem hm b.functionField.one_mem
  refine ⟨b, ho, ?_, hs, ?_⟩
  · intro h
    have h0 := congrArg (fun t : k⸨X⸩ => t.coeff 0) h
    change (LaurentSeries.hasseDeriv k 1 (1 + x)).coeff 0 = 0 at h0
    simp [LaurentSeries.hasseDeriv_coeff, x] at h0
  · have hh (N : ℕ) : b.hilbertFunction N ≤ 1 * N + 1 := by
      let := b.constants.toAlgebra
      let : Module k k⸨X⸩ := Algebra.toModule
      simpa [hilbertFunction, evalFiltration, finrank_restrictTotalDegree] using
        Submodule.finrank_map_le (aeval b.values).toLinearMap
          (restrictTotalDegree (Option Empty) k N)
    let g : Empty → MvPolynomial (Option Empty) k := Empty.elim
    have hj : b.jacobian (polynomialAmbient ∘ g) = 1 := by
      rw [Function.comp_def, jacobian_polynomialAmbient, Matrix.det_isEmpty, map_one]
    simpa [hj] using b.poleBound_tests_le B g (by simp [hj]) ho.ge hs hh H

end Cslib.CartierRow.BranchEvaluation
