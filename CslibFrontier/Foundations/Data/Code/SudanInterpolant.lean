/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Polynomial.Bivariate
public import CslibFrontier.Foundations.LinearAlgebra.KernelVector
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.Algebra.Polynomial.Roots
import CslibFrontier.Foundations.Algebra.BigOperators.Fin
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount
import CslibFrontier.Tactic.NatDegree
import Mathlib.LinearAlgebra.Lagrange

/-!
# Sudan interpolants, weighted degree, and elimination

Let `w : ι → F` be a received word and let `α` be distinct evaluation points. Sudan's list decoder
[Sudan1997], [GuruswamiRudraSudan2019] for polynomials `P` of degree at most `d` needs a nonzero
bivariate polynomial `Q(X, Y)` of `(1, d)`-weighted degree at most `D`
(`Cslib.Code.Sudan.WeightedDegreeLE`), that is with `a + d * b ≤ D` for each of its monomials
`X ^ a * Y ^ b`, vanishing at the `n` points `(α i, w i)` (`Cslib.Code.Sudan.IsInterpolant`).
Such a `Q` is a nonzero solution of `n` linear equations in its coefficients, so it exists as soon
as there are more than `n` monomials of `(1, d)`-weighted degree at most `D`
(`Cslib.Code.Sudan.exists_isInterpolant`); for `d ≥ 1` there are at least
`(D + 1) * (D + 2) / (2 * d)` of them
(`Cslib.Code.Sudan.add_one_mul_add_two_le_two_mul_mul_card_monomials`). If `P` has degree at most
`d`, then `Q(X, P(X))` has degree at most `D`
(`Cslib.Code.Sudan.WeightedDegreeLE.natDegree_eval_le`) and vanishes at every point where `P`
agrees with `w`; when there are more than `D` of them it is zero, so `Y - P(X)` divides `Q(X, Y)`
(`Cslib.Code.Sudan.IsInterpolant.X_sub_C_dvd`): `P` is a root of `Q` viewed as a polynomial in `Y`
over `F[X]`.

More generally, for any finite system of homogeneous linear constraints `entry : κ → ℕ × ℕ → F` on
the monomials of `(1, d)`-weighted degree at most `D`, this module gives a `noncomputable`
mathematical specification of a least-`Y`-degree solution via `Cslib.LinearAlgebra.kernelVec`
(noncomputable due to `Fintype.equivFin`, `Finset.equivFin`, and Mathlib's `Polynomial`
representation; executable interpolation and running-time bounds are open in #13700): for
`j = 0, 1, …, D / d` it forms a kernel vector of the constraint matrix restricted to the monomials
of `Y`-degree at most `j` (`Cslib.Code.Sudan.minDegKernelVecUpTo`) and selects the first nonzero
one (`Cslib.Code.Sudan.minDegPoly`), returning `0` if every kernel vector vanishes. When `d ≥ 1`
and a nonzero bounded-weighted-degree solution exists, `minDegPoly` is a nonzero solution
(`Cslib.Code.Sudan.minDegPoly_spec`) of minimum `Y`-degree
(`Cslib.Code.Sudan.natDegree_minDegPoly_le`). Specializing to point evaluations yields a
`noncomputable` least-`Y`-degree Sudan interpolant specification (`Cslib.Code.Sudan.interpolant`,
`Cslib.Code.Sudan.isInterpolant_interpolant`, `Cslib.Code.Sudan.natDegree_interpolant_le`);
`CslibFrontier.Foundations.Data.Code.GuruswamiSudan` instantiates the same machinery for
multiplicity-`m` shifted-coefficient constraints.

Least `Y`-degree makes every polynomial `P` of degree at most `d` with more than `D` agreements a
*simple* root of `Q`, viewed as a polynomial in `Y`: if `(Y - P)²` divided `Q`, then `Q / (Y - P)`
would be an interpolant of smaller `Y`-degree. On division by `Y - P` the bound `D` on the
weighted degree drops to `D - d` (`Cslib.Code.Sudan.add_mul_add_one_le_of_mul`, derived from
`Polynomial.Bivariate.weightedDegree_mul` and `Polynomial.Bivariate.weightedDegree_X_sub_C`),
so `Q = (Y - P) * S` where `S(X, P(X))` is a nonzero polynomial of degree at most `D - d`
(`Cslib.Code.Sudan.exists_eq_mul_eval_ne_zero`). Simplicity is what lets the root `P` be lifted
from a single known value by Newton iteration (`Cslib.Code.henselValue_eq`).

## Main definitions

* `Cslib.Code.Sudan.monomials`: the monomials of bounded weighted degree.
* `Cslib.Code.Sudan.WeightedDegreeLE`: bivariate polynomials of bounded `(1, d)`-weighted degree.
* `Cslib.Code.Sudan.bivariateOf`: the bivariate polynomial with given coefficients on a set of
  monomials.
* `Cslib.Code.Sudan.monomialsUpTo`: the monomials of bounded weighted degree and bounded
  `Y`-degree.
* `Cslib.Code.Sudan.coeffsOf`: the coefficients on a set of monomials given by a vector indexed by
  its enumeration.
* `Cslib.Code.Sudan.monomialMatrix`, `Cslib.Code.Sudan.minDegKernelVecUpTo`,
  `Cslib.Code.Sudan.minDegCoeffs`, `Cslib.Code.Sudan.minDegPoly`: `noncomputable` mathematical
  specification selecting a bounded-weighted-degree bivariate solution of least `Y`-degree via
  `Cslib.LinearAlgebra.kernelVec` (executable interpolation and running-time bounds are open in
  #13700).
* `Cslib.Code.Sudan.IsInterpolant`: the bivariate interpolants of a received word.
* `Cslib.Code.Sudan.interpMatrix`, `Cslib.Code.Sudan.kernelVecUpTo`,
  `Cslib.Code.Sudan.interpolantCoeffs`, `Cslib.Code.Sudan.interpolant`: `noncomputable`
  specification of Sudan's interpolation matrix and least-`Y`-degree interpolant via `minDegPoly`.

## Main results

* `Cslib.Code.Sudan.add_one_mul_add_two_le_two_mul_mul_card_monomials`: counting the monomials.
* `Cslib.Code.Sudan.WeightedDegreeLE.of_dvd`: divisibility monotonicity for weighted degree.
* `Cslib.Code.Sudan.WeightedDegreeLE.natDegree_mul_le`,
  `Cslib.Code.Sudan.IsInterpolant.natDegree_mul_le`: the `Y`-degree under a weighted-degree bound.
* `Cslib.Code.Sudan.WeightedDegreeLE.natDegree_eval_le`: the degree of `Q(X, P(X))`.
* `Cslib.Code.Sudan.exists_weightedDegreeLE_eq_zero`, `Cslib.Code.Sudan.minDegPoly_spec`,
  `Cslib.Code.Sudan.natDegree_minDegPoly_le`,
  `Cslib.Code.Sudan.minDegPoly_eq_zero_of_forall_eq_zero`: existence, correctness, least `Y`-degree,
  and zero handling for the `noncomputable` generic linear-constraint interpolant specification.
* `Polynomial.Bivariate.exists_ne_zero_evalEval_eq_zero_of_card_lt`: a nonzero bivariate
  polynomial under two separate degree cutoffs vanishing on a given finite set of points.
* `Cslib.Code.Sudan.exists_isInterpolant`: interpolants exist when there are more than `n`
  monomials.
* `Cslib.Code.Sudan.IsInterpolant.eval_eq_zero`, `Cslib.Code.Sudan.IsInterpolant.X_sub_C_dvd`,
  `Cslib.Code.Sudan.IsInterpolant.mem_roots`: root containment, the polynomials with large agreement
  are roots of every interpolant.
* `Cslib.Code.Sudan.weightedDegreeLE_interpolant`, `Cslib.Code.Sudan.isInterpolant_interpolant`:
  the `noncomputable` interpolant specification has bounded weighted degree and is an interpolant.
* `Cslib.Code.Sudan.natDegree_interpolant_le`: it has least `Y`-degree.
* `Cslib.Code.Sudan.add_mul_add_one_le_of_mul`: division by `Y - P` lowers the weighted degree
  by `d`.
* `Cslib.Code.Sudan.exists_eq_mul_eval_ne_zero`: polynomials with large agreement are simple roots
  of an interpolant of least `Y`-degree.

## References

* [M. Sudan, *Decoding of Reed Solomon codes beyond the error-correction bound*][Sudan1997]
* [M. Sudan, L. Trevisan, S. Vadhan, *Pseudorandom generators without the XOR lemma*]
  [SudanTrevisanVadhan2001]
* [V. Guruswami, A. Rudra, M. Sudan, *Essential Coding Theory*]
  [GuruswamiRudraSudan2019]
-/

@[expose] public section

namespace Cslib.Code.Sudan

open Finset Polynomial Cslib.LinearAlgebra
open scoped Polynomial.Bivariate

variable {F ι : Type*} [Field F]

/-! ### Monomials and weighted degree -/

/-- The exponents `(a, b)` with `a, b ≤ D` of the monomials `X ^ a * Y ^ b` of `(1, d)`-weighted
degree `a + d * b` at most `D`. For `d ≥ 1` the bound `b ≤ D` holds for all of them. -/
def monomials (d D : ℕ) : Finset (ℕ × ℕ) :=
  {ab ∈ range (D + 1) ×ˢ range (D + 1) | ab.1 + d * ab.2 ≤ D}

/-- `(a, b)` is in `monomials d D` exactly when `a ≤ D`, `b ≤ D` and `a + d * b ≤ D`. -/
theorem mem_monomials {d D : ℕ} {ab : ℕ × ℕ} :
    ab ∈ monomials d D ↔ ab.1 ≤ D ∧ ab.2 ≤ D ∧ ab.1 + d * ab.2 ≤ D := by
  simp only [monomials, mem_filter, mem_product, mem_range, Nat.lt_succ_iff, and_assoc]

/-- **Counting monomials.** For `w ≥ 1` there are at least `(D + 1) * (D + 2) / (2 * w)` monomials
of `(1, w)`-weighted degree at most `D`: for each `j ≤ D` there are `j / w + 1 ≥ (j + 1) / w` of
weighted degree exactly `j`. -/
theorem add_one_mul_add_two_le_two_mul_mul_card_monomials {w : ℕ} (hw : 1 ≤ w) (D : ℕ) :
    (D + 1) * (D + 2) ≤ 2 * w * #(monomials w D) := by
  refine (Finset.two_mul_sum_range_natCast_succ (R := ℕ) (D + 1)).symm.trans_le
    (((Nat.mul_le_mul_left 2 ((sum_le_sum fun j _ => Nat.lt_mul_div_succ j hw).trans_eq
      (mul_sum ..).symm)).trans_eq (mul_assoc ..).symm).trans (Nat.mul_le_mul_left _ ?_))
  simpa only [card_sigma, card_range] using
    card_le_card_of_surjOn (fun ab : ℕ × ℕ => (⟨ab.1 + w * ab.2, ab.2⟩ : Σ _ : ℕ, ℕ))
      (s := monomials w D) (t := (range (D + 1)).sigma fun j => range (j / w + 1))
      fun ⟨j, b⟩ h => by
        simp only [mem_coe, mem_sigma, mem_range] at h
        have hwb : w * b ≤ j := (Nat.mul_le_mul_left w (by omega)).trans (Nat.mul_div_le j w)
        exact ⟨(j - w * b, b), mem_monomials.2
          ⟨by omega, (Nat.le_mul_of_pos_left b hw).trans (by omega), by dsimp only; omega⟩,
          Sigma.ext (by dsimp only; omega) HEq.rfl⟩

/-- `Q` has `(1, d)`-weighted degree at most `D`: every nonzero coefficient `Q_{a,b} X ^ a Y ^ b`
has `a + d * b ≤ D`. -/
def WeightedDegreeLE (d D : ℕ) (Q : F[X][Y]) : Prop :=
  ∀ a b, (Q.coeff b).coeff a ≠ 0 → a + d * b ≤ D

/-- The zero polynomial has `(1, d)`-weighted degree at most `D`. -/
@[simp]
theorem weightedDegreeLE_zero (d D : ℕ) : WeightedDegreeLE d D (0 : F[X][Y]) :=
  fun _ _ h => absurd (by simp) h

/-- Monotonicity of `(1, d)`-weighted degree in the bound `D`. -/
theorem WeightedDegreeLE.mono {d D D' : ℕ} {Q : F[X][Y]} (hQ : WeightedDegreeLE d D Q)
    (hD : D ≤ D') : WeightedDegreeLE d D' Q :=
  fun a b hab => (hQ a b hab).trans hD

/-- If `Q ≠ 0` has `(1, d)`-weighted degree at most `D` and `S ∣ Q`, then `S` also has
`(1, d)`-weighted degree at most `D`. -/
theorem WeightedDegreeLE.of_dvd {d D : ℕ} {Q S : F[X][Y]} (hQ0 : Q ≠ 0)
    (hQ : WeightedDegreeLE d D Q) (hdvd : S ∣ Q) : WeightedDegreeLE d D S :=
  Polynomial.Bivariate.weightedDegree_le_iff.1
    ((Polynomial.Bivariate.weightedDegree_le_of_dvd hQ0 hdvd).trans
      (Polynomial.Bivariate.weightedDegree_le_iff.2 hQ))

/-- If `Q` has `(1, d)`-weighted degree at most `D`, its `Y`-degree satisfies
`deg_Y Q * d ≤ D`. -/
theorem WeightedDegreeLE.natDegree_mul_le {d D : ℕ} {Q : F[X][Y]}
    (hQ : WeightedDegreeLE d D Q) : Q.natDegree * d ≤ D := by
  rcases eq_or_ne Q 0 with rfl | hQ0
  · simp
  · simpa [mul_comm] using
      Nat.le_of_add_left_le (hQ _ _ (leadingCoeff_ne_zero.2 (leadingCoeff_ne_zero.2 hQ0)))

/-- Evaluating `Q(X, P(X))` at `x` evaluates `Q` at `(x, P(x))`. -/
theorem _root_.Polynomial.eval_eval_eq_evalEval {R : Type*} [CommSemiring R] (Q : R[X][Y])
    (P : R[X]) (x : R) : (Q.eval P).eval x = Q.evalEval x (P.eval x) := by
  rw [← map_evalRingHom_eval, eval_map]
  simpa using hom_eval₂ Q (RingHom.id _) (evalRingHom x) P

/-- Substituting `Y = P(X)`, with `P` of degree at most `d`, into a bivariate polynomial of
`(1, d)`-weighted degree at most `E` gives a polynomial of degree at most `E`. -/
theorem WeightedDegreeLE.natDegree_eval_le {d E : ℕ} {S : F[X][Y]} {P : F[X]}
    (hS : WeightedDegreeLE d E S) (hP : P.natDegree ≤ d) : (S.eval P).natDegree ≤ E := by
  refine (eval_eq_sum_range P).symm ▸ natDegree_sum_le_of_forall_le _ _ fun b _ => ?_
  rcases eq_or_ne (S.coeff b) 0 with h0 | h0
  · simp [h0]
  · exact (Polynomial.natDegree_mul_le.trans (Nat.add_le_add_left
      (natDegree_pow_le.trans (Nat.mul_le_mul_left _ hP)) _)).trans
      (by simpa [mul_comm] using hS _ b (leadingCoeff_ne_zero.2 h0))

/-! ### Bivariate polynomials from coefficients -/

/-- The bivariate polynomial with coefficient `c m` at `X ^ m.1 * Y ^ m.2` for `m ∈ M`. -/
noncomputable def bivariateOf (M : Finset (ℕ × ℕ)) (c : ℕ × ℕ → F) : F[X][Y] :=
  ∑ m ∈ M, monomial m.2 (monomial m.1 (c m))

/-- The coefficient of `X ^ a * Y ^ b` in `bivariateOf M c` is `c (a, b)` when `(a, b) ∈ M`, and
zero otherwise. -/
@[simp]
theorem coeff_coeff_bivariateOf (M : Finset (ℕ × ℕ)) (c : ℕ × ℕ → F) (a b : ℕ) :
    ((bivariateOf M c).coeff b).coeff a = if (a, b) ∈ M then c (a, b) else 0 := by
  classical
  rw [bivariateOf, finsetSum_coeff, finsetSum_coeff, ← Finset.sum_ite_eq M (a, b) c]
  refine sum_congr rfl fun ⟨a', b'⟩ _ => ?_
  rcases eq_or_ne b' b with rfl | hb
  · simp [coeff_monomial, Finsupp.single_apply]
  · simp [coeff_monomial, hb.symm]

/-- The value of `bivariateOf M c` at `(x, y)` is `∑ m ∈ M, c m * x ^ m.1 * y ^ m.2`. -/
theorem evalEval_bivariateOf (M : Finset (ℕ × ℕ)) (c : ℕ × ℕ → F) (x y : F) :
    (bivariateOf M c).evalEval x y = ∑ m ∈ M, c m * x ^ m.1 * y ^ m.2 := by
  simp [bivariateOf, evalEval_finsetSum, evalEval, eval_monomial, mul_assoc]

/-- `bivariateOf M c` depends only on the values of `c` on `M`. -/
theorem bivariateOf_congr {M : Finset (ℕ × ℕ)} {c c' : ℕ × ℕ → F} (h : ∀ m ∈ M, c m = c' m) :
    bivariateOf M c = bivariateOf M c' :=
  sum_congr rfl fun m hm => by rw [h m hm]

/-- A bivariate polynomial whose monomials lie in `M` is `bivariateOf M` of its coefficients. -/
theorem eq_bivariateOf {Q : F[X][Y]} {M : Finset (ℕ × ℕ)}
    (h : ∀ a b, (Q.coeff b).coeff a ≠ 0 → (a, b) ∈ M) :
    Q = bivariateOf M fun m => (Q.coeff m.2).coeff m.1 := by
  ext b a
  grind [coeff_coeff_bivariateOf]

/-- `bivariateOf M c` has `(1, d)`-weighted degree at most `D` when `M ⊆ monomials d D`. -/
theorem weightedDegreeLE_bivariateOf {M : Finset (ℕ × ℕ)} {d D : ℕ} (hM : M ⊆ monomials d D)
    (c : ℕ × ℕ → F) : WeightedDegreeLE d D (bivariateOf M c) :=
  fun a b hab => by grind [coeff_coeff_bivariateOf, mem_monomials]

/-- The monomials of `(1, d)`-weighted degree at most `D` and `Y`-degree at most `j`. -/
def monomialsUpTo (d D j : ℕ) : Finset (ℕ × ℕ) := (monomials d D).filter fun m => m.2 ≤ j

/-- The coefficients on `M` given by a vector indexed by the enumeration of `M`, and zero
elsewhere. -/
noncomputable def coeffsOf (M : Finset (ℕ × ℕ)) (u : Fin #M → F) (m : ℕ × ℕ) : F :=
  if h : m ∈ M then u (M.equivFin ⟨m, h⟩) else 0

/-! ### Generic linear-constraint interpolation of least `Y`-degree -/

section GenericInterpolation

variable {κ : Type*} [Fintype κ]

/-- The linear-constraint matrix for a family of row functionals `entry : κ → ℕ × ℕ → F` on a
monomial set `M`: rows index constraints `k : κ` (enumerated by `Fintype.equivFin κ`), columns index
monomials `m ∈ M` (enumerated by `M.equivFin`), and entry `(t, col)` is `entry k m`. -/
noncomputable abbrev monomialMatrix (entry : κ → ℕ × ℕ → F) (M : Finset (ℕ × ℕ)) :
    Fin (Fintype.card κ) → Fin #M → F :=
  fun t col => entry ((Fintype.equivFin κ).symm t) (M.equivFin.symm col : ℕ × ℕ)

/-- The dot product of row `k` of `monomialMatrix entry M` with `u` equals
`∑ m ∈ M, coeffsOf M u m * entry k m`. -/
theorem monomialMatrix_dotProduct (entry : κ → ℕ × ℕ → F) (M : Finset (ℕ × ℕ))
    (u : Fin #M → F) (k : κ) :
    monomialMatrix entry M (Fintype.equivFin κ k) ⬝ᵥ u =
      ∑ m ∈ M, coeffsOf M u m * entry k m := by
  rw [dotProduct, ← Finset.sum_coe_sort M, ← Equiv.sum_comp M.equivFin]
  exact Fintype.sum_congr _ _ fun m => by simp [monomialMatrix, coeffsOf, mul_comm]

private theorem exists_bivariateOf_eq_zero (M : Finset (ℕ × ℕ))
    (entry : κ → ℕ × ℕ → F) (hn : Fintype.card κ < #M) :
    ∃ c : ℕ × ℕ → F, bivariateOf M c ≠ 0 ∧ ∀ k, ∑ m ∈ M, c m * entry k m = 0 := by
  classical
  obtain ⟨c, hc0, hc⟩ := LinearMap.exists_ne_zero_map_eq_zero_of_card_lt
    (Matrix.of fun k (col : M) => entry k col).mulVecLin (by rwa [Fintype.card_coe])
  refine ⟨fun m => if h : m ∈ M then c ⟨m, h⟩ else 0,
    fun h => hc0 (funext fun ⟨⟨a, b⟩, hm⟩ => by
      simpa [hm] using congrArg (fun Q => (Q.coeff b).coeff a) h),
    fun k => (sum_coe_sort M _).symm.trans (by
      simpa only [Matrix.mulVec, dotProduct, Matrix.of_apply, coe_mem, dite_true,
        Pi.zero_apply] using (sum_congr rfl fun _ _ => mul_comm _ _).trans (congrFun hc k))⟩

/-- **Existence of a nonzero bounded-weighted-degree solution.** Whenever `|κ| < #(monomials d D)`
and the homogeneous linear functionals `L : κ → F[X][Y] → F` act on `bivariateOf` via
`entry : κ → ℕ × ℕ → F`, there exists a nonzero polynomial `Q` of `(1, d)`-weighted degree at most
`D` satisfying `L k Q = 0` for all `k`. -/
theorem exists_weightedDegreeLE_eq_zero (entry : κ → ℕ × ℕ → F) (L : κ → F[X][Y] → F)
    (hL : ∀ M c k, L k (bivariateOf M c) = ∑ m ∈ M, c m * entry k m)
    {d D : ℕ} (hn : Fintype.card κ < #(monomials d D)) :
    ∃ Q : F[X][Y], Q ≠ 0 ∧ WeightedDegreeLE d D Q ∧ ∀ k, L k Q = 0 := by
  obtain ⟨c, hc, hzero⟩ := exists_bivariateOf_eq_zero (monomials d D) entry hn
  exact ⟨bivariateOf _ c, hc, weightedDegreeLE_bivariateOf Subset.rfl c,
    fun k => (hL _ c k).trans (hzero k)⟩

/-- Fewer than `a * b` point constraints admit a nonzero vanishing polynomial with `X` degree
below `a` and `Y` degree below `b`. Use the rectangular set of `a * b` monomials. -/
theorem _root_.Polynomial.Bivariate.exists_ne_zero_evalEval_eq_zero_of_card_lt
    (points : Finset (F × F)) {a b : ℕ} (hcard : points.card < a * b) :
    ∃ E : F[X][Y], E ≠ 0 ∧ (∀ j, (E.coeff j).degree < a) ∧ E.degree < b ∧
      ∀ z ∈ points, E.evalEval z.1 z.2 = 0 := by
  classical
  let M := range a ×ˢ range b
  obtain ⟨c, hc, hzero⟩ := exists_bivariateOf_eq_zero M
    (fun (z : points) m => z.val.1 ^ m.1 * z.val.2 ^ m.2) (by simpa [M] using hcard)
  refine ⟨bivariateOf M c, hc,
    fun j => (degree_lt_iff_coeff_zero _ a).2 fun i hi => by grind [coeff_coeff_bivariateOf],
    (degree_lt_iff_coeff_zero _ b).2 fun j hj => by
      ext i
      grind [coeff_coeff_bivariateOf, coeff_zero],
    fun z hz => by simpa [evalEval_bivariateOf, mul_assoc] using hzero ⟨z, hz⟩⟩

variable [DecidableEq F]

/-- The kernel vector of `monomialMatrix entry` on the monomials of `(1, d)`-weighted degree at
most `D` and `Y`-degree at most `j`. -/
noncomputable abbrev minDegKernelVecUpTo (entry : κ → ℕ × ℕ → F) (d D j : ℕ) :
    Fin #(monomialsUpTo d D j) → F :=
  kernelVec (monomialMatrix entry (monomialsUpTo d D j))

/-- The coefficients of the least-`Y`-degree solution for `entry`: those of the first nonzero
kernel vector among `j = 0, 1, …, D / d`, or zero if every kernel vector vanishes. -/
noncomputable abbrev minDegCoeffs (entry : κ → ℕ × ℕ → F) (d D : ℕ) : ℕ × ℕ → F :=
  ∑ j : Fin (D / d + 1),
    firstFlags (fun j : Fin (D / d + 1) =>
        if minDegKernelVecUpTo entry d D j = 0 then (0 : F) else 1) j •
      coeffsOf (monomialsUpTo d D j) (minDegKernelVecUpTo entry d D j)

/-- **`noncomputable` least-`Y`-degree interpolant specification** for a linear constraint family
`entry` on `monomials d D`: specifies the bivariate polynomial from the first nonzero kernel
vector (`Cslib.LinearAlgebra.kernelVec`) among `Y`-degree bounds `j = 0, 1, …, D / d`, and `0` if
every kernel vector vanishes. This is a `noncomputable` mathematical specification (using
`Fintype.equivFin`, `Finset.equivFin`, and `bivariateOf`); executable interpolation and
running-time bounds are open in #13700. -/
noncomputable def minDegPoly (entry : κ → ℕ × ℕ → F) (d D : ℕ) : F[X][Y] :=
  bivariateOf (monomials d D) (minDegCoeffs entry d D)

/-- `minDegPoly` always has `(1, d)`-weighted degree at most `D`. -/
theorem weightedDegreeLE_minDegPoly (entry : κ → ℕ × ℕ → F) (d D : ℕ) :
    WeightedDegreeLE d D (minDegPoly entry d D) :=
  weightedDegreeLE_bivariateOf Subset.rfl _

/-- `minDegPoly` always has `Y`-degree at most `D` (for all `d`, including `d = 0`). -/
theorem natDegree_minDegPoly_le_bound (entry : κ → ℕ × ℕ → F) (d D : ℕ) :
    (minDegPoly entry d D).natDegree ≤ D :=
  natDegree_le_iff_coeff_eq_zero.2 fun b hb => by
    ext a
    grind [minDegPoly, coeff_coeff_bivariateOf, coeff_zero, mem_monomials]

/-- If every bounded-`Y`-degree kernel vector vanishes, `minDegPoly` is the zero polynomial. -/
theorem minDegPoly_eq_zero_of_forall_eq_zero (entry : κ → ℕ × ℕ → F) (d D : ℕ)
    (h0 : ∀ j : Fin (D / d + 1), minDegKernelVecUpTo entry d D j = 0) :
    minDegPoly entry d D = 0 := by
  ext b a
  simp [minDegPoly, minDegCoeffs, firstFlags_of_eq_zero
    (b := fun j : Fin (D / d + 1) => if minDegKernelVecUpTo entry d D j = 0 then (0 : F) else 1)
    (funext fun j => by simp [h0 j])]

/-- `minDegPoly` always satisfies every linear constraint `L k _ = 0` (for all `d, D`, including
when `minDegPoly = 0` or `d = 0`). -/
theorem apply_minDegPoly_eq_zero (entry : κ → ℕ × ℕ → F) (L : κ → F[X][Y] → F)
    (hL : ∀ M c k, L k (bivariateOf M c) = ∑ m ∈ M, c m * entry k m) (d D : ℕ) (k : κ) :
    L k (minDegPoly entry d D) = 0 := by
  rw [minDegPoly, hL]
  obtain ⟨-, hsum⟩ | ⟨j, -, -, hsum⟩ := sum_firstFlags_smul_eq
      (fun j : Fin (D / d + 1) => if minDegKernelVecUpTo entry d D j = 0 then (0 : F) else 1)
      (fun j => coeffsOf (monomialsUpTo d D j) (minDegKernelVecUpTo entry d D j))
  · exact (congrArg (fun c => ∑ m ∈ monomials d D, c m * entry k m) hsum).trans
      (sum_eq_zero fun _ _ => zero_mul _)
  · exact (congrArg (fun c => ∑ m ∈ monomials d D, c m * entry k m) hsum).trans
      ((sum_subset (filter_subset _ _) fun m _ hm => by
        simp only [coeffsOf, monomialsUpTo, hm, ↓reduceDIte, zero_mul]).symm.trans
        ((monomialMatrix_dotProduct entry (monomialsUpTo d D j) _ k).symm.trans
          (congrFun (mulVec_kernelVec _) (Fintype.equivFin κ k))))

/-- Any nonzero bounded-weighted-degree solution `Q` of `Y`-degree at most `j` gives a nonzero
kernel vector on `monomialsUpTo d D j`. -/
private theorem minDegKernelVecUpTo_ne_zero (entry : κ → ℕ × ℕ → F) (L : κ → F[X][Y] → F)
    (hL : ∀ M c k, L k (bivariateOf M c) = ∑ m ∈ M, c m * entry k m)
    {d D : ℕ} (hd : 1 ≤ d) {Q : F[X][Y]} (hQ0 : Q ≠ 0) (hQwd : WeightedDegreeLE d D Q)
    (hQL : ∀ k, L k Q = 0) {j : ℕ} (hj : Q.natDegree ≤ j) :
    minDegKernelVecUpTo entry d D j ≠ 0 := by
  set M := monomialsUpTo d D j
  have hsupp : ∀ a b, (Q.coeff b).coeff a ≠ 0 → (a, b) ∈ M := fun a b hab =>
    mem_filter.2 ⟨mem_monomials.2
      ⟨by nlinarith [hQwd a b hab], by nlinarith [hQwd a b hab], hQwd a b hab⟩,
      (le_natDegree_of_ne_zero fun h => hab (by simp [h])).trans hj⟩
  refine kernelVec_ne_zero _ ⟨fun col =>
    (Q.coeff (M.equivFin.symm col : ℕ × ℕ).2).coeff (M.equivFin.symm col : ℕ × ℕ).1,
    fun h0 => hQ0 (by
      ext b a
      exact by_contra fun ha => (by simpa using ha : (Q.coeff b).coeff a ≠ 0)
        (by simpa using congrFun h0 (M.equivFin ⟨(a, b), hsupp a b (by simpa using ha)⟩))),
    funext fun t => by
      obtain ⟨k, rfl⟩ := (Fintype.equivFin κ).surjective t
      exact (monomialMatrix_dotProduct entry M _ k).trans
        ((hL M _ k).symm.trans ((congrArg (L k) ((bivariateOf_congr fun m hm => by
          simp [coeffsOf, hm]).trans (eq_bivariateOf hsupp).symm)).trans (hQL k)))⟩

/-- Given any nonzero bounded-weighted-degree solution `Q₀` (for `d ≥ 1`), `minDegCoeffs` selects
the first nonzero kernel vector among `j = 0, …, D / d`. -/
private theorem exists_minDegPoly_eq (entry : κ → ℕ × ℕ → F) (L : κ → F[X][Y] → F)
    (hL : ∀ M c k, L k (bivariateOf M c) = ∑ m ∈ M, c m * entry k m)
    {d D : ℕ} (hd : 1 ≤ d) {Q₀ : F[X][Y]} (hQ₀0 : Q₀ ≠ 0) (hQ₀wd : WeightedDegreeLE d D Q₀)
    (hQ₀L : ∀ k, L k Q₀ = 0) :
    ∃ j : Fin (D / d + 1), minDegKernelVecUpTo entry d D j ≠ 0 ∧
      (∀ i < j, minDegKernelVecUpTo entry d D i = 0) ∧
      minDegCoeffs entry d D =
        coeffsOf (monomialsUpTo d D j) (minDegKernelVecUpTo entry d D j) := by
  obtain ⟨h0, -⟩ | ⟨j, hj, hlt, hsum⟩ := sum_firstFlags_smul_eq
      (fun j : Fin (D / d + 1) => if minDegKernelVecUpTo entry d D j = 0 then (0 : F) else 1)
      (fun j => coeffsOf (monomialsUpTo d D j) (minDegKernelVecUpTo entry d D j))
  · have h := congrFun h0 ⟨Q₀.natDegree,
      Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd).2 hQ₀wd.natDegree_mul_le)⟩
    exact absurd (by simpa using h)
      (minDegKernelVecUpTo_ne_zero entry L hL hd hQ₀0 hQ₀wd hQ₀L le_rfl)
  · exact ⟨j, by simpa using hj, fun i hi => by simpa using hlt i hi, hsum⟩

/-- **Nonzero correctness of `minDegPoly`.** When `d ≥ 1` and there exists a nonzero solution of
`(1, d)`-weighted degree at most `D`, `minDegPoly entry d D` is nonzero, has `(1, d)`-weighted
degree at most `D`, and satisfies every constraint `L k _ = 0`. -/
theorem minDegPoly_spec (entry : κ → ℕ × ℕ → F) (L : κ → F[X][Y] → F)
    (hL : ∀ M c k, L k (bivariateOf M c) = ∑ m ∈ M, c m * entry k m)
    {d D : ℕ} (hd : 1 ≤ d)
    (hex : ∃ Q₀ : F[X][Y], Q₀ ≠ 0 ∧ WeightedDegreeLE d D Q₀ ∧ ∀ k, L k Q₀ = 0) :
    minDegPoly entry d D ≠ 0 ∧ WeightedDegreeLE d D (minDegPoly entry d D) ∧
      ∀ k, L k (minDegPoly entry d D) = 0 := by
  obtain ⟨Q₀, hQ₀0, hQ₀wd, hQ₀L⟩ := hex
  obtain ⟨j, hj, -, hcoeffs⟩ := exists_minDegPoly_eq entry L hL hd hQ₀0 hQ₀wd hQ₀L
  refine ⟨fun h0 => hj (funext fun col => ?_), weightedDegreeLE_minDegPoly entry d D,
    apply_minDegPoly_eq_zero entry L hL d D⟩
  let m := (monomialsUpTo d D j).equivFin.symm col
  simpa [minDegPoly, hcoeffs, filter_subset _ _ m.property, coeffsOf, m.property, m] using
    congrArg (fun Q => (Q.coeff m.val.2).coeff m.val.1) h0

/-- **Least `Y`-degree minimality of `minDegPoly`.** When `d ≥ 1`, `minDegPoly entry d D` has
`Y`-degree at most that of every nonzero solution `Q` of `(1, d)`-weighted degree at most `D`. -/
theorem natDegree_minDegPoly_le (entry : κ → ℕ × ℕ → F) (L : κ → F[X][Y] → F)
    (hL : ∀ M c k, L k (bivariateOf M c) = ∑ m ∈ M, c m * entry k m)
    {d D : ℕ} (hd : 1 ≤ d) {Q : F[X][Y]} (hQ0 : Q ≠ 0) (hQwd : WeightedDegreeLE d D Q)
    (hQL : ∀ k, L k Q = 0) :
    (minDegPoly entry d D).natDegree ≤ Q.natDegree := by
  obtain ⟨j, -, hlt, hcoeffs⟩ := exists_minDegPoly_eq entry L hL hd hQ0 hQwd hQL
  refine (natDegree_le_iff_coeff_eq_zero.2 fun b hb => by
    ext a
    simp only [minDegPoly, coeff_coeff_bivariateOf, hcoeffs, coeff_zero, coeffsOf, monomialsUpTo]
    split_ifs <;> grind).trans (by_contra fun h => minDegKernelVecUpTo_ne_zero entry L hL hd hQ0
      hQwd hQL le_rfl (hlt ⟨Q.natDegree,
        Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd).2 hQwd.natDegree_mul_le)⟩
        (Fin.lt_def.2 (not_le.1 h))))

end GenericInterpolation

/-! ### Sudan interpolants -/

/-- `Q` is a *Sudan interpolant* for the received word `w` with evaluation points `α`, weight `d`
and weighted degree `D`: a nonzero bivariate polynomial of `(1, d)`-weighted degree at most `D`
that vanishes at the points `(α i, w i)`. -/
structure IsInterpolant (α w : ι → F) (d D : ℕ) (Q : F[X][Y]) : Prop where
  /-- The interpolant is nonzero. -/
  ne_zero : Q ≠ 0
  /-- Every monomial `X ^ a * Y ^ b` of `Q` has `(1, d)`-weighted degree `a + d * b` at most
  `D`. -/
  weightedDegree_le : WeightedDegreeLE d D Q
  /-- The interpolant vanishes at the points `(α i, w i)`. -/
  evalEval_eq_zero : ∀ i, Q.evalEval (α i) (w i) = 0

variable {α w : ι → F} {d D : ℕ} {Q : F[X][Y]}

/-- The `Y`-degree of a Sudan interpolant: `deg_Y Q * d ≤ D`. -/
theorem IsInterpolant.natDegree_mul_le (hQ : IsInterpolant α w d D Q) :
    Q.natDegree * d ≤ D :=
  hQ.weightedDegree_le.natDegree_mul_le

/-- Evaluation at `(α i, w i)` is linear on `bivariateOf` with entry `α i ^ m.1 * w i ^ m.2`. -/
private theorem evalEval_bivariateOf_eq_sum (α w : ι → F) (M : Finset (ℕ × ℕ))
    (c : ℕ × ℕ → F) (i : ι) :
    (bivariateOf M c).evalEval (α i) (w i) = ∑ m ∈ M, c m * (α i ^ m.1 * w i ^ m.2) := by
  simp only [evalEval_bivariateOf, mul_assoc]

variable [Fintype ι]

/-- **Interpolation.** If there are more than `n` monomials of `(1, d)`-weighted degree at most
`D`, every received word has a Sudan interpolant: the `n` conditions `Q (α i, w i) = 0` are linear
in the coefficients of `Q`. -/
theorem exists_isInterpolant (α w : ι → F)
    (hn : Fintype.card ι < #(monomials d D)) : ∃ Q, IsInterpolant α w d D Q :=
  let ⟨Q, h0, hwd, hev⟩ := exists_weightedDegreeLE_eq_zero (fun i ab => α i ^ ab.1 * w i ^ ab.2)
    (fun i Q => Q.evalEval (α i) (w i)) (evalEval_bivariateOf_eq_sum α w) hn
  ⟨Q, h0, hwd, hev⟩

variable [DecidableEq F]

/-- **Root containment.** With distinct points, if `P` has degree at most `d` and agrees with the
received word at more than `D` points, then `Q(X, P(X)) = 0` for every Sudan interpolant `Q`. -/
theorem IsInterpolant.eval_eq_zero (hα : Function.Injective α) (hQ : IsInterpolant α w d D Q)
    {P : F[X]} (hP : P.natDegree ≤ d) (hagree : D < #{i | P.eval (α i) = w i}) : Q.eval P = 0 := by
  refine eq_zero_of_degree_lt_of_eval_finset_eq_zero
    (({i | P.eval (α i) = w i} : Finset ι).image α) ?_ fun x hx => ?_
  · rw [card_image_of_injective _ hα]
    have _ := hQ.weightedDegree_le.natDegree_eval_le hP
    nat_degree
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    rw [eval_eval_eq_evalEval, (mem_filter.1 hi).2, hQ.evalEval_eq_zero]

/-- **Root containment.** With distinct points, if `P` has degree at most `d` and agrees with the
received word at more than `D` points, then `Y - P(X)` divides every Sudan interpolant
`Q(X, Y)`. -/
theorem IsInterpolant.X_sub_C_dvd (hα : Function.Injective α) (hQ : IsInterpolant α w d D Q)
    {P : F[X]} (hP : P.natDegree ≤ d) (hagree : D < #{i | P.eval (α i) = w i}) : Y - C P ∣ Q :=
  dvd_iff_isRoot.2 (hQ.eval_eq_zero hα hP hagree)

/-- With distinct points, a polynomial of degree at most `d` that agrees with the received word
at more than `D` points is a root of every Sudan interpolant, as a polynomial in `Y`. -/
theorem IsInterpolant.mem_roots (hα : Function.Injective α) (hQ : IsInterpolant α w d D Q)
    {P : F[X]} (hP : P.natDegree ≤ d) (hagree : D < #{i | P.eval (α i) = w i}) : P ∈ Q.roots :=
  (Polynomial.mem_roots hQ.ne_zero).2 (hQ.eval_eq_zero hα hP hagree)

/-! ### The interpolation matrix and interpolant of least `Y`-degree -/

/-- The interpolation matrix: its rows are the points `(α i, w i)` (enumerated by
`Fintype.equivFin ι`), its columns the monomials of `M` (enumerated by `M.equivFin`), and its
entries the values of the monomials at the points. -/
noncomputable def interpMatrix (α w : ι → F) (M : Finset (ℕ × ℕ)) :
    Fin (Fintype.card ι) → Fin #M → F :=
  monomialMatrix (fun i ab => α i ^ ab.1 * w i ^ ab.2) M

omit [DecidableEq F] in
/-- The product of a row of the interpolation matrix with a vector `u` is the value at the row's
point of the polynomial with coefficients `u`. -/
theorem interpMatrix_dotProduct (α w : ι → F) (M : Finset (ℕ × ℕ)) (u : Fin #M → F)
    (i : ι) :
    interpMatrix α w M (Fintype.equivFin ι i) ⬝ᵥ u =
      (bivariateOf M (coeffsOf M u)).evalEval (α i) (w i) := by
  rw [interpMatrix, monomialMatrix_dotProduct, evalEval_bivariateOf_eq_sum]

/-- The kernel vector of the interpolation matrix on the monomials of `Y`-degree at most `j`. -/
noncomputable def kernelVecUpTo (α w : ι → F) (d D j : ℕ) : Fin #(monomialsUpTo d D j) → F :=
  minDegKernelVecUpTo (fun i ab => α i ^ ab.1 * w i ^ ab.2) d D j

/-- The coefficients of the interpolant: those of the first nonzero kernel vector among
`j = 0, 1, …, D / d`. -/
noncomputable def interpolantCoeffs (α w : ι → F) (d D : ℕ) : ℕ × ℕ → F :=
  minDegCoeffs (fun i ab => α i ^ ab.1 * w i ^ ab.2) d D

/-- **`noncomputable` least-`Y`-degree Sudan interpolant specification**, defined via `minDegPoly`
(executable interpolation and running-time bounds are open in #13700). -/
noncomputable def interpolant (α w : ι → F) (d D : ℕ) : F[X][Y] :=
  minDegPoly (fun i ab => α i ^ ab.1 * w i ^ ab.2) d D

/-- The `noncomputable` interpolant specification always has `(1, d)`-weighted degree at most
`D`. -/
theorem weightedDegreeLE_interpolant (α w : ι → F) (d D : ℕ) :
    WeightedDegreeLE d D (interpolant α w d D) :=
  weightedDegreeLE_minDegPoly _ _ _

/-- **The `noncomputable` interpolant specification is an interpolant.** With `d ≥ 1` and more
monomials of `(1, d)`-weighted degree at most `D` than points, `interpolant α w d D` is a Sudan
interpolant of weight `d` and weighted degree `D`. -/
theorem isInterpolant_interpolant (α w : ι → F) {d D : ℕ} (hd : 1 ≤ d)
    (hn : Fintype.card ι < #(monomials d D)) :
    IsInterpolant α w d D (interpolant α w d D) :=
  let ⟨Q₀, hQ₀⟩ := exists_isInterpolant (d := d) (D := D) α w hn
  let ⟨h0, hwd, hev⟩ := minDegPoly_spec (fun i ab => α i ^ ab.1 * w i ^ ab.2)
    (fun i Q => Q.evalEval (α i) (w i)) (evalEval_bivariateOf_eq_sum α w) hd
    ⟨Q₀, hQ₀.ne_zero, hQ₀.weightedDegree_le, hQ₀.evalEval_eq_zero⟩
  ⟨h0, hwd, hev⟩

/-- **The `noncomputable` interpolant specification has least `Y`-degree** among all Sudan
interpolants. -/
theorem natDegree_interpolant_le (α w : ι → F) {d D : ℕ} (hd : 1 ≤ d)
    (_hn : Fintype.card ι < #(monomials d D)) {Q : F[X][Y]}
    (hQ : IsInterpolant α w d D Q) :
    (interpolant α w d D).natDegree ≤ Q.natDegree :=
  natDegree_minDegPoly_le (fun i ab => α i ^ ab.1 * w i ^ ab.2)
    (fun i Q => Q.evalEval (α i) (w i)) (evalEval_bivariateOf_eq_sum α w) hd
    hQ.ne_zero hQ.weightedDegree_le hQ.evalEval_eq_zero

/-! ### Simplicity of the roots -/

omit [Fintype ι] [DecidableEq F] in
/-- **Division by `Y - P` lowers the weighted degree bound by `d`.** If `P` has degree at most `d`
and `(Y - P) * S` has `(1, d)`-weighted degree at most `D`, then every monomial `X ^ a * Y ^ b` of
`S` has `a + d * (b + 1) ≤ D`. -/
theorem add_mul_add_one_le_of_mul {d D : ℕ} {P : F[X]} (hP : P.natDegree ≤ d) {S : F[X][Y]}
    (h : WeightedDegreeLE d D ((Y - C P) * S)) :
    ∀ a b, (S.coeff b).coeff a ≠ 0 → a + d * (b + 1) ≤ D := fun a b hab => by
  have hmul := (Polynomial.Bivariate.weightedDegree_mul (X_sub_C_ne_zero P)
    fun h0 => hab (by simp [h0])).symm.trans_le (Polynomial.Bivariate.weightedDegree_le_iff.2 h)
  rw [Polynomial.Bivariate.weightedDegree_X_sub_C hP] at hmul
  linarith [Polynomial.Bivariate.le_weightedDegree (d := d) hab]

/-- **Large agreement gives simple roots.** Let `Q` be a Sudan interpolant of least `Y`-degree for
weight `d` and weighted degree `D`, with distinct points. If `P` has degree at most `d` and agrees
with the received word at more than `D` points, then `Q = (Y - P) * S` where `S(X, P(X))` is a
nonzero polynomial of degree at most `D - d`. -/
theorem exists_eq_mul_eval_ne_zero {α w : ι → F} {d D : ℕ} (hα : Function.Injective α)
    {Q : F[X][Y]} (hQ : IsInterpolant α w d D Q)
    (hmin : ∀ Q', IsInterpolant α w d D Q' → Q.natDegree ≤ Q'.natDegree) {P : F[X]}
    (hP : P.natDegree ≤ d) (hagree : D < #{i | P.eval (α i) = w i}) :
    ∃ S : F[X][Y], Q = (Y - C P) * S ∧ S.eval P ≠ 0 ∧ (S.eval P).natDegree ≤ D - d := by
  obtain ⟨S, rfl⟩ := hQ.X_sub_C_dvd hα hP hagree
  have hS0 : S ≠ 0 := right_ne_zero_of_mul hQ.ne_zero
  refine ⟨S, rfl, fun hSP => ?_, WeightedDegreeLE.natDegree_eval_le
    (fun a b hab => Nat.le_sub_of_add_le
      (by linarith [add_mul_add_one_le_of_mul hP hQ.weightedDegree_le a b hab])) hP⟩
  obtain ⟨S₂, rfl⟩ := dvd_iff_isRoot.2 hSP
  have hle := hmin _ ⟨hS0, hQ.weightedDegree_le.of_dvd hQ.ne_zero (dvd_mul_left _ _), fun i => by
    rcases mul_eq_zero.1 ((evalEval_mul (α i) (w i) (Y - C P) ((Y - C P) * S₂)).symm.trans
      (hQ.evalEval_eq_zero i)) with h | h <;> simp [evalEval_mul, h]⟩
  rw [(monic_X_sub_C P).natDegree_mul' hS0, natDegree_X_sub_C] at hle
  omega

end Cslib.Code.Sudan
