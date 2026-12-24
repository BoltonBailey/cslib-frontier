/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Instances.Real.Lemmas
import CslibFrontier.Foundations.Algebra.Polynomial.RealRootSign
import CslibFrontier.Foundations.Analysis.Convex.CompactConvexHull
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Polynomial

/-!
# The alternation theorem

A continuous function `D` on a compact set `F` of real numbers is approximated by a polynomial of
degree at most `r`. The error at each point is multiplied by a positive continuous weight `W`, and
the quality of the approximation is the greatest absolute value of the weighted error. The
alternation theorem says how to recognise the best polynomial: its weighted error takes its greatest
absolute value at `r + 2` points of `F`, with opposite values at neighbouring points. The values are
all `0` if the fit is exact, and otherwise their signs alternate.

The set `F` need not be an interval. In the design of filters it is a union of bands in which the
frequency response is prescribed, and the gaps between them are left free.

## Main definitions

* `Cslib.ChebyshevApproximation.weightedError`: the weighted error at a point.
* `Cslib.ChebyshevApproximation.maxError`: its greatest absolute value on `F`.
* `Cslib.ChebyshevApproximation.Alternates`: the weighted error takes its greatest
  absolute value at `n + 1` points, with opposite values at neighbouring ones.

## Main results

* `Cslib.ChebyshevApproximation.alternates_iff_forall_maxError_lt`: the alternation theorem.
* `Cslib.ChebyshevApproximation.existsUnique_alternates`: exactly one polynomial of degree at most
  `r` has an error that alternates, so there is exactly one best approximation.

## Proof

If the error of `P` alternates and `Q` is at least as good, `Q - P` has weakly alternating signs at
`r + 2` points. By Lagrange interpolation a weighted sum of its values there, with alternating
weights, is its coefficient of degree `r + 1`, which is `0`. So all the values are `0`, and `Q = P`.

If `P` is best, the vectors of the products of the error with `1, x, …, x ^ r`, at the points where
the error is greatest, have the origin in their convex hull. Otherwise a hyperplane separates them
from it, and a small multiple of the polynomial that it defines improves `P`. By Carathéodory's
theorem at most `r + 2` of the points suffice. The positive weights annihilate every polynomial of
degree at most `r`, which rules out fewer points and forces the signs to alternate.

## References

* [A. V. Oppenheim and R. W. Schafer, *Discrete-Time Signal Processing*, third
  edition][OppenheimSchafer2026], the Alternation Theorem (§7.7, pp. 557-558), stated without
  proof.

The book does not say that `F` must have at least `r + 2` points. If it has `r + 1` points, one
polynomial has error `0` and is the unique best one, but there are too few points to alternate. The
book writes `F` as a disjoint union of closed sets and speaks of the maximum on it; here `F` is
compact. That a best polynomial exists is taken for granted there.
-/

public section

open Polynomial Set Finset
open scoped Topology

namespace Cslib.ChebyshevApproximation

variable {F : Set ℝ} {W D : ℝ → ℝ} {P Q : ℝ[X]} {r : ℕ}

/-- The weighted error at `x` of the polynomial `P` as an approximation of `D`. -/
@[expose] noncomputable def weightedError (W D : ℝ → ℝ) (P : ℝ[X]) (x : ℝ) : ℝ :=
  W x * (D x - P.eval x)

/-- The greatest absolute value of the weighted error on `F`. It is the least upper bound, which is
attained if `F` is compact and not empty and `W` and `D` are continuous on it. It is `0` if the
error is not bounded on `F` or `F` is empty. -/
@[expose] noncomputable def maxError (F : Set ℝ) (W D : ℝ → ℝ) (P : ℝ[X]) : ℝ :=
  ⨆ x : F, |weightedError W D P x|

/-- The weighted error of `P` takes its greatest absolute value at `n + 1` increasing points of `F`,
with opposite values at neighbouring points. In the usual count this is `n + 1` alternations. The
values are all `0` for an exact fit. -/
@[expose] def Alternates (F : Set ℝ) (W D : ℝ → ℝ) (P : ℝ[X]) (n : ℕ) : Prop :=
  ∃ x : Fin (n + 1) → ℝ, StrictMono x ∧ (∀ i, x i ∈ F) ∧
    (∀ i, |weightedError W D P (x i)| = maxError F W D P) ∧
    ∀ i : Fin n, weightedError W D P (x i.castSucc) = -weightedError W D P (x i.succ)

private theorem continuousOn_weightedError (hW : ContinuousOn W F) (hD : ContinuousOn D F)
    (P : ℝ[X]) : ContinuousOn (weightedError W D P) F :=
  hW.mul (hD.sub (Polynomial.continuous P).continuousOn)

private theorem abs_weightedError_le (hF : IsCompact F) (hW : ContinuousOn W F)
    (hD : ContinuousOn D F) (P : ℝ[X]) {x : ℝ} (hx : x ∈ F) :
    |weightedError W D P x| ≤ maxError F W D P := by
  have h := (hF.image_of_continuousOn (continuousOn_weightedError hW hD P).abs).bddAbove
  rw [image_eq_range] at h
  exact le_ciSup h ⟨x, hx⟩

private theorem exists_abs_weightedError_eq (hF : IsCompact F) (ne : F.Nonempty)
    (hW : ContinuousOn W F) (hD : ContinuousOn D F) (P : ℝ[X]) :
    ∃ x ∈ F, |weightedError W D P x| = maxError F W D P := by
  obtain ⟨x, hx, h⟩ := hF.exists_isMaxOn ne (continuousOn_weightedError hW hD P).abs
  have : Nonempty F := ne.to_subtype
  exact ⟨x, hx, (abs_weightedError_le hF hW hD P hx).antisymm (ciSup_le fun y => h y.property)⟩

/-- A polynomial of degree at most `r` that weakly alternates in sign at `r + 2` points is zero. -/
private theorem eq_zero_of_alternating {x : Fin (r + 2) → ℝ} (hx : StrictMono x) {R : ℝ[X]}
    (hR : R.degree ≤ r) (h : ∀ i : Fin (r + 2), 0 ≤ (-1) ^ (i : ℕ) * R.eval (x i)) : R = 0 := by
  have hR' : R.degree < #(univ : Finset (Fin (r + 2))) := by
    rw [card_univ, Fintype.card_fin]
    exact hR.trans_lt (by exact_mod_cast (by omega : r < r + 2))
  have sum := Lagrange.coeff_eq_sum hx.injective.injOn hR'
  rw [card_univ, Fintype.card_fin, show r + 2 - 1 = r + 1 by omega,
    coeff_eq_zero_of_degree_lt (hR.trans_lt (by exact_mod_cast r.lt_succ_self))] at sum
  have term (i : Fin (r + 2)) :
      (-1) ^ (r + 1) * (R.eval (x i) / ∏ j ∈ univ.erase i, (x i - x j)) =
        ((-1) ^ (i : ℕ) * R.eval (x i)) /
          ((-1) ^ (r + 1 - i : ℕ) * ∏ j ∈ univ.erase i, (x i - x j)) := by
    have e : (-1 : ℝ) ^ (r + 1) = (-1) ^ (i : ℕ) * (-1) ^ (r + 1 - i : ℕ) := by
      rw [← pow_add]; congr 1; omega
    have s : ((-1 : ℝ) ^ (r + 1 - i : ℕ)) * (-1) ^ (r + 1 - i : ℕ) = 1 := by
      rw [← mul_pow]; simp
    have p := ForMathlib.Polynomial.prod_erase_sub_sign_pos hx i
    have p' : ∏ j ∈ univ.erase i, (x i - x j) ≠ 0 := right_ne_zero_of_mul p.ne'
    rw [e, eq_div_iff p.ne']
    field_simp
    linear_combination R.eval (x i) * s
  have zero := congrArg ((-1 : ℝ) ^ (r + 1) * ·) sum
  simp only [mul_zero, mul_sum, term] at zero
  have all := (sum_eq_zero_iff_of_nonneg fun i _ =>
    div_nonneg (h i) (ForMathlib.Polynomial.prod_erase_sub_sign_pos hx i).le).mp zero.symm
  refine eq_zero_of_degree_lt_of_eval_index_eq_zero univ hx.injective.injOn hR' fun i hi => ?_
  simpa [(ForMathlib.Polynomial.prod_erase_sub_sign_pos hx i).ne'] using all i hi

/-- If the error of `P` alternates at `r + 2` points, no other polynomial of degree at most `r` is
as good. -/
theorem Alternates.eq_of_maxError_le (hF : IsCompact F) (hW : ContinuousOn W F)
    (pos : ∀ x ∈ F, 0 < W x) (hD : ContinuousOn D F) (hP : P.degree ≤ r) (hQ : Q.degree ≤ r)
    (alt : Alternates F W D P (r + 1)) (le : maxError F W D Q ≤ maxError F W D P) : Q = P := by
  obtain ⟨x, hx, mem, abs_eq, alt⟩ := alt
  have sign (i : Fin (r + 2)) :
      weightedError W D P (x i) = (-1) ^ (i : ℕ) * weightedError W D P (x 0) := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      rw [Fin.val_succ, pow_succ, mul_assoc, neg_one_mul, mul_neg, ← Fin.val_castSucc, ← ih, alt,
        neg_neg]
  have bound (i : Fin (r + 2)) : |weightedError W D Q (x i)| ≤ |weightedError W D P (x i)| :=
    (abs_weightedError_le hF hW hD Q (mem i)).trans (le.trans (abs_eq i).ge)
  have diff (i : Fin (r + 2)) : W (x i) * (Q - P).eval (x i) =
      weightedError W D P (x i) - weightedError W D Q (x i) := by
    rw [weightedError, weightedError, eval_sub]; ring
  have deg : (Q - P).degree ≤ r := (degree_sub_le _ _).trans (max_le hQ hP)
  rw [← sub_eq_zero]
  by_cases a : weightedError W D P (x 0) = 0
  · refine eq_zero_of_alternating hx deg fun i => ?_
    have zP : weightedError W D P (x i) = 0 := by rw [sign, a, mul_zero]
    have zQ : weightedError W D Q (x i) = 0 := by simpa [zP] using bound i
    have := diff i
    rw [zP, zQ, sub_zero, mul_eq_zero, or_iff_right (pos _ (mem i)).ne'] at this
    simp [this]
  · refine (mul_eq_zero.mp (eq_zero_of_alternating hx (R := C (weightedError W D P (x 0)) * (Q - P))
      ((degree_C_mul a).trans_le deg) fun i => ?_)).resolve_left (C_ne_zero.mpr a)
    rw [eval_mul, eval_C, ← mul_assoc, ← sign]
    refine nonneg_of_mul_nonneg_right (a := W (x i)) ?_ (pos _ (mem i))
    rw [mul_left_comm, diff, mul_sub, sub_nonneg]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, ← abs_mul_abs_self (weightedError W D P (x i))]
    exact mul_le_mul_of_nonneg_left (bound i) (abs_nonneg _)

/-- If a polynomial has the sign of the error wherever the error is greatest, a small multiple of
it improves the approximation. -/
private theorem exists_maxError_lt (hF : IsCompact F) (ne : F.Nonempty) (hW : ContinuousOn W F)
    (nonneg : ∀ x ∈ F, 0 ≤ W x) (hD : ContinuousOn D F)
    (h : ∀ x ∈ F, |weightedError W D P x| = maxError F W D P →
      0 < weightedError W D P x * Q.eval x) :
    ∃ t : ℝ, maxError F W D (P + C t * Q) < maxError F W D P := by
  let E : F → ℝ := fun x => weightedError W D P x
  let q : F → ℝ := fun x => W x * Q.eval (x : ℝ)
  have hE : Continuous E := (continuousOn_weightedError hW hD P).domRestrict
  have hq : Continuous q := (hW.mul Q.continuous.continuousOn).domRestrict
  have : CompactSpace F := isCompact_iff_compactSpace.mp hF
  have small : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ (Set.univ : Set F),
      0 < t → |E x - t * q x| < maxError F W D P := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ => ?_
    rcases (abs_weightedError_le hF hW hD P x.property).lt_or_eq with lt | eq
    · -- Where the error is smaller, it stays smaller.
      have c : Continuous fun z : ℝ × F => |E z.2 - z.1 * q z.2| := by fun_prop
      filter_upwards [c.continuousAt.eventually_lt_const (by simpa [E] using lt)] with z hz _
      exact hz
    · -- Where the error is greatest, its square decreases.
      have c : Continuous fun z : ℝ × F => 2 * (E z.2 * q z.2) - z.1 * q z.2 ^ 2 := by fun_prop
      have hEQ := h x x.property eq
      have hWx := (nonneg x x.property).lt_of_ne'
        (left_ne_zero_of_mul (left_ne_zero_of_mul hEQ.ne'))
      have pos : 0 < E x * q x := by simpa [E, q, mul_left_comm] using mul_pos hWx hEQ
      have start : 0 < 2 * (E x * q x) - 0 * q x ^ 2 := by simpa using pos
      filter_upwards [c.continuousAt.eventually_const_lt start] with z hz ht
      have le := abs_weightedError_le hF hW hD P z.2.property
      refine abs_lt_of_sq_lt_sq ?_ ((abs_nonneg _).trans le)
      nlinarith [mul_pos ht hz, sq_le_sq.mpr (le.trans (le_abs_self _))]
  obtain ⟨t, ht, t0⟩ := ((small.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t)).exists
  obtain ⟨x, hx, eq⟩ := exists_abs_weightedError_eq hF ne hW hD (P + C t * Q)
  have new : weightedError W D (P + C t * Q) x = E ⟨x, hx⟩ - t * q ⟨x, hx⟩ := by
    simp only [E, q, weightedError, eval_add, eval_mul, eval_C]
    ring
  exact ⟨t, by rw [← eq, new]; exact ht _ trivial t0⟩

/-- If `P` is a best approximation, the origin is a convex combination of moment vectors. -/
private theorem zero_mem_convexHull (hF : IsCompact F) (ne : F.Nonempty) (hW : ContinuousOn W F)
    (nonneg : ∀ x ∈ F, 0 ≤ W x) (hD : ContinuousOn D F) (hP : P.degree ≤ r)
    (best : ∀ Q : ℝ[X], Q.degree ≤ r → maxError F W D P ≤ maxError F W D Q) :
    (0 : Fin (r + 1) → ℝ) ∈ convexHull ℝ
      ((fun x (j : Fin (r + 1)) => weightedError W D P x * x ^ (j : ℕ)) ''
      (F ∩ (fun x => |weightedError W D P x|) ⁻¹' {maxError F W D P})) := by
  have hE := continuousOn_weightedError hW hD P
  have hA : IsCompact (F ∩ (fun x => |weightedError W D P x|) ⁻¹' {maxError F W D P}) :=
    hF.of_isClosed_subset
      (hE.abs.preimage_isClosed_of_isClosed hF.isClosed isClosed_singleton) inter_subset_left
  have hv : ContinuousOn (fun x (j : Fin (r + 1)) => weightedError W D P x * x ^ (j : ℕ)) F :=
    continuousOn_pi.mpr fun j => hE.mul (by fun_prop)
  by_contra no
  obtain ⟨f, u, hu, hf⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    (ForMathlib.isCompact_convexHull
      (hA.image_of_continuousOn (hv.mono inter_subset_left))).isClosed no
  rw [map_zero] at hu
  let Q : ℝ[X] := ∑ j : Fin (r + 1), C (f (Pi.single j 1)) * X ^ (j : ℕ)
  have hQ : Q.degree ≤ r := (degree_sum_le _ _).trans (Finset.sup_le fun j _ =>
    (degree_C_mul_X_pow_le _ _).trans (by exact_mod_cast Nat.lt_succ_iff.mp j.isLt))
  have eval (x : ℝ) : f (fun j => weightedError W D P x * x ^ (j : ℕ)) =
      weightedError W D P x * Q.eval x := by
    rw [← ContinuousLinearMap.coe_coe, LinearMap.pi_apply_eq_sum_univ]
    simp only [Q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Finset.mul_sum, smul_eq_mul,
      ContinuousLinearMap.coe_coe]
    refine sum_congr rfl fun j _ => ?_
    rw [show (fun k => if j = k then (1 : ℝ) else 0) = Pi.single j 1 by
      ext k; simp [Pi.single_apply, eq_comm]]
    ring
  obtain ⟨t, ht⟩ := exists_maxError_lt (P := P) (Q := Q) hF ne hW nonneg hD fun x hx eq => by
    rw [← eval]
    exact hu.trans (hf _ (subset_convexHull ℝ _ ⟨x, ⟨hx, eq⟩, rfl⟩))
  refine (best _ ((degree_add_le _ _).trans (max_le hP ?_))).not_gt ht
  exact (degree_mul_le _ _).trans ((add_le_add degree_C_le hQ).trans (by simp))

/-- Weights that annihilate the polynomials of degree at most `r` on the points where the error is
greatest. -/
private theorem exists_weights (hF : IsCompact F) (ne : F.Nonempty) (hW : ContinuousOn W F)
    (nonneg : ∀ x ∈ F, 0 ≤ W x) (hD : ContinuousOn D F) (hP : P.degree ≤ r)
    (best : ∀ Q : ℝ[X], Q.degree ≤ r → maxError F W D P ≤ maxError F W D Q) :
    ∃ (T : Finset ℝ) (w : ℝ → ℝ), T.Nonempty ∧ #T ≤ r + 2 ∧ (∀ x ∈ T, 0 < w x) ∧
      (∀ x ∈ T, x ∈ F ∧ |weightedError W D P x| = maxError F W D P) ∧
      ∀ Q : ℝ[X], Q.degree ≤ r → ∑ x ∈ T, w x * (weightedError W D P x * Q.eval x) = 0 := by
  obtain ⟨ι, _, z, w, hz, ind, hw, sum, zero⟩ :=
    eq_pos_convex_span_of_mem_convexHull (zero_mem_convexHull hF ne hW nonneg hD hP best)
  choose y hy hyz using fun i => hz ⟨i, rfl⟩
  have inj : Function.Injective y := fun i j h => ind.injective (by rw [← hyz, ← hyz, h])
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at sum
  refine ⟨univ.image y, Function.extend y w 0, univ_nonempty.image y, ?_, ?_, ?_, fun Q hQ => ?_⟩
  · rw [card_image_of_injective _ inj, card_univ]
    refine (AffineIndependent.card_le_finrank_succ ind).trans ?_
    have := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
    rw [Module.finrank_fin_fun] at this
    omega
  · simpa [inj.extend_apply] using hw
  · simpa using hy
  · rw [sum_image inj.injOn]
    have coord (j : Fin (r + 1)) :
        ∑ i, w i * (weightedError W D P (y i) * y i ^ (j : ℕ)) = 0 := by
      have := congrFun zero j
      simpa [← hyz] using this
    have deg : Q.natDegree < r + 1 := Nat.lt_succ_of_le (natDegree_le_of_degree_le hQ)
    simp only [inj.extend_apply, eval_eq_sum_range' deg, Finset.mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun j hj => ?_
    have := congrArg (Q.coeff j * ·) (coord ⟨j, mem_range.mp hj⟩)
    simp only [Finset.mul_sum, mul_zero] at this
    rw [← this]
    exact sum_congr rfl fun i _ => by ring

/-- If the weights annihilate the polynomials of degree at most `r` on `r + 2` points, the values
at two neighbouring points have opposite signs. -/
private theorem mul_neg_of_consecutive {T : Finset ℝ} {w E : ℝ → ℝ} (hT : #T = r + 2)
    (hw : ∀ x ∈ T, 0 < w x) (hE : ∀ x ∈ T, E x ≠ 0)
    (zero : ∀ Q : ℝ[X], Q.degree ≤ r → ∑ x ∈ T, w x * (E x * Q.eval x) = 0) {a b : ℝ}
    (ha : a ∈ T) (hb : b ∈ T) (hab : a < b) (between : ∀ x ∈ T, x ≤ a ∨ b ≤ x) :
    E a * E b < 0 := by
  let U := (T.erase b).erase a
  have ha' : a ∈ T.erase b := mem_erase.mpr ⟨hab.ne, ha⟩
  let Q : ℝ[X] := ∏ c ∈ U, (X - C c)
  have hU : #U = r := by rw [card_erase_of_mem ha', card_erase_of_mem hb, hT]; omega
  have hQ : Q.degree ≤ r := by
    rw [degree_prod]
    simp [hU]
  have key := zero Q hQ
  rw [← add_sum_erase _ _ hb, ← add_sum_erase _ _ ha', sum_eq_zero (s := U) fun x hx => by
    rw [eval_prod, prod_eq_zero hx (by simp)]; simp, add_zero] at key
  have same : 0 < Q.eval a * Q.eval b := by
    simp only [Q, eval_prod, eval_sub, eval_X, eval_C]
    rw [← prod_mul_distrib]
    refine prod_pos fun c hc => ?_
    obtain ⟨hca, hc'⟩ := mem_erase.mp hc
    obtain ⟨hcb, hcT⟩ := mem_erase.mp hc'
    rcases between c hcT with h | h
    · have := lt_of_le_of_ne h hca
      exact mul_pos (by linarith) (by linarith)
    · have := lt_of_le_of_ne h hcb.symm
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have wa := hw a ha
  have wb := hw b hb
  by_contra! h
  have pos : 0 < E a * E b := h.lt_of_ne (mul_ne_zero (hE a ha) (hE b hb)).symm
  have qa : Q.eval a ≠ 0 := left_ne_zero_of_mul same.ne'
  have sq : 0 < (E a * Q.eval a) ^ 2 := by positivity [hE a ha]
  have h₁ : 0 < (E a * Q.eval a) * (E b * Q.eval b) := by
    nlinarith [mul_pos pos same]
  nlinarith [mul_pos wb h₁, mul_pos wa sq, congrArg (E a * Q.eval a * ·) key]

/-- The error of a best approximation alternates at `r + 2` points. The polynomial is not assumed to
be the only best one, and the weight may be `0`. -/
theorem alternates_of_forall_maxError_le (hF : IsCompact F) (card : (r + 2 : ℕ) ≤ F.encard)
    (hW : ContinuousOn W F) (nonneg : ∀ x ∈ F, 0 ≤ W x) (hD : ContinuousOn D F) (hP : P.degree ≤ r)
    (best : ∀ Q : ℝ[X], Q.degree ≤ r → maxError F W D P ≤ maxError F W D Q) :
    Alternates F W D P (r + 1) := by
  have ne : F.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    simp [h] at card
  obtain ⟨x₀, hx₀, eq₀⟩ := exists_abs_weightedError_eq hF ne hW hD P
  rcases (eq₀ ▸ abs_nonneg _ : 0 ≤ maxError F W D P).eq_or_lt with e0 | e0
  · obtain ⟨S, hS, cS⟩ := exists_subset_encard_eq card
    have fin : S.Finite := finite_of_encard_eq_coe cS
    have cT : #fin.toFinset = r + 1 + 1 := by
      rw [← Nat.cast_inj (R := ℕ∞), ← fin.encard_eq_coe_toFinset_card, cS]
    have mem (i) : fin.toFinset.orderEmbOfFin cT i ∈ F :=
      hS (fin.mem_toFinset.mp (orderEmbOfFin_mem _ cT i))
    have zero (i) : weightedError W D P (fin.toFinset.orderEmbOfFin cT i) = 0 := by
      simpa [← e0] using abs_weightedError_le hF hW hD P (mem i)
    exact ⟨_, (fin.toFinset.orderEmbOfFin cT).strictMono, mem,
      fun i => by rw [zero, ← e0, abs_zero], fun i => by rw [zero, zero, neg_zero]⟩
  obtain ⟨T, w, neT, le, hw, hT, zero⟩ := exists_weights hF ne hW nonneg hD hP best
  have hE (x) (hx : x ∈ T) : weightedError W D P x ≠ 0 := by
    rw [← abs_pos, (hT x hx).2]; exact e0
  have cT : #T = r + 1 + 1 := by
    refine le.antisymm (not_lt.mp fun lt => ?_)
    have deg := Lagrange.degree_interpolate_lt (weightedError W D P)
      (Function.injective_id.injOn (s := (T : Set ℝ)))
    have := zero (Lagrange.interpolate T id (weightedError W D P))
      ((degree_le_iff_coeff_zero _ _).mpr fun m hm => (degree_lt_iff_coeff_zero _ _).mp deg m (by
        have : r < m := by exact_mod_cast hm
        omega))
    refine this.not_gt (sum_pos (fun x hx => ?_) neT)
    have node := Lagrange.eval_interpolate_at_node (weightedError W D P)
      (Function.injective_id.injOn (s := (T : Set ℝ))) hx
    rw [id] at node
    rw [node]
    exact mul_pos (hw x hx) (mul_self_pos.mpr (hE x hx))
  have mem (i) : T.orderEmbOfFin cT i ∈ T := orderEmbOfFin_mem _ cT i
  refine ⟨_, (T.orderEmbOfFin cT).strictMono, fun i => (hT _ (mem i)).1,
    fun i => (hT _ (mem i)).2, fun i => ?_⟩
  have neg := mul_neg_of_consecutive cT hw hE zero (mem i.castSucc) (mem i.succ)
    ((T.orderEmbOfFin cT).strictMono i.castSucc_lt_succ) fun x hx => by
      obtain ⟨k, rfl⟩ : x ∈ Set.range (T.orderEmbOfFin cT) := by rwa [range_orderEmbOfFin]
      rw [(T.orderEmbOfFin cT).le_iff_le, (T.orderEmbOfFin cT).le_iff_le]
      rcases le_or_gt k i.castSucc with h | h
      · exact .inl h
      · exact .inr (Fin.castSucc_lt_iff_succ_le.mp h)
  refine (abs_eq_abs.mp ((hT _ (mem _)).2.trans (hT _ (mem _)).2.symm)).resolve_left fun h => ?_
  rw [h] at neg
  exact (mul_self_nonneg _).not_gt neg

/-- **The alternation theorem.** A polynomial of degree at most `r` is the unique best approximation
of `D` on `F` if and only if its weighted error takes its greatest absolute value at `r + 2`
increasing points of `F`, with opposite values at neighbouring points. -/
theorem alternates_iff_forall_maxError_lt (hF : IsCompact F) (card : (r + 2 : ℕ) ≤ F.encard)
    (hW : ContinuousOn W F) (pos : ∀ x ∈ F, 0 < W x) (hD : ContinuousOn D F) (hP : P.degree ≤ r) :
    Alternates F W D P (r + 1) ↔
      ∀ Q : ℝ[X], Q.degree ≤ r → Q ≠ P → maxError F W D P < maxError F W D Q := by
  refine ⟨fun alt Q hQ ne => lt_of_not_ge fun le =>
    ne (alt.eq_of_maxError_le hF hW pos hD hP hQ le), fun h =>
      alternates_of_forall_maxError_le hF card hW (fun x hx => (pos x hx).le) hD hP
        fun Q hQ => ?_⟩
  rcases eq_or_ne Q P with rfl | ne
  · exact le_rfl
  · exact (h Q hQ ne).le

/-- A best approximation exists. -/
private theorem exists_forall_maxError_le (hF : IsCompact F) (hW : ContinuousOn W F)
    (hD : ContinuousOn D F) (r : ℕ) :
    ∃ P : ℝ[X], P.degree ≤ r ∧ ∀ Q : ℝ[X], Q.degree ≤ r → maxError F W D P ≤ maxError F W D Q := by
  have : CompactSpace F := isCompact_iff_compactSpace.mp hF
  let w : C(F, ℝ) := ⟨_, hW.domRestrict⟩
  let d : C(F, ℝ) := ⟨_, hD.domRestrict⟩
  let φ : degreeLE ℝ r →ₗ[ℝ] C(F, ℝ) :=
    { toFun P := w * (P : ℝ[X]).toContinuousMapOn F
      map_add' P Q := by ext x; simp [mul_add]
      map_smul' a P := by ext x; simp [mul_left_comm] }
  have eq (P : degreeLE ℝ r) : ‖w * d - φ P‖ = maxError F W D P := by
    rw [ContinuousMap.norm_eq_iSup_norm]
    refine iSup_congr fun x => ?_
    simp [φ, w, d, weightedError, mul_sub]
  have : FiniteDimensional ℝ (degreeLE ℝ r) := by
    rw [← degreeLT_succ_eq_degreeLE]
    exact Module.Finite.equiv (degreeLTEquiv ℝ (r + 1)).symm
  obtain ⟨⟨_, P, rfl⟩, hP⟩ := (by fun_prop :
    Continuous fun v : φ.range => ‖w * d - v‖).exists_forall_le (by
      refine Filter.tendsto_atTop_mono (fun v => ?_)
        (Filter.tendsto_atTop_add_const_right _ (-‖w * d‖) tendsto_norm_cocompact_atTop)
      have := norm_sub_norm_le (v : C(F, ℝ)) (w * d)
      rw [norm_sub_rev] at this
      simpa [sub_eq_add_neg] using this)
  refine ⟨P, mem_degreeLE.mp P.property, fun Q hQ => ?_⟩
  have := hP ⟨_, ⟨Q, mem_degreeLE.mpr hQ⟩, rfl⟩
  simpa only [eq] using this

/-- **Exactly one polynomial of degree at most `r` has a weighted error that alternates at `r + 2`
points of `F`.** By `alternates_iff_forall_maxError_lt` it is the unique best approximation of
degree at most `r`, so a best approximation exists. -/
theorem existsUnique_alternates (hF : IsCompact F) (card : (r + 2 : ℕ) ≤ F.encard)
    (hW : ContinuousOn W F) (pos : ∀ x ∈ F, 0 < W x) (hD : ContinuousOn D F) :
    ∃! P : ℝ[X], P.degree ≤ r ∧ Alternates F W D P (r + 1) := by
  obtain ⟨P, hP, best⟩ := exists_forall_maxError_le hF hW hD r
  have alt := alternates_of_forall_maxError_le hF card hW (fun x hx => (pos x hx).le) hD hP best
  refine ⟨P, ⟨hP, alt⟩, fun Q ⟨hQ, alt⟩ => ?_⟩
  by_contra ne
  exact ((alternates_iff_forall_maxError_lt hF card hW pos hD hQ).mp alt P hP
    (Ne.symm ne)).not_ge (best Q hQ)

end Cslib.ChebyshevApproximation
