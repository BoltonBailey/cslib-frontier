/-
Copyright (c) 2026 lean-canny contributors, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean-canny contributors, Erik Demaine
-/

module
-- upstream: candidate (Mathlib, pure-power polynomial quotients)

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Span
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.Determinant
import CslibFrontier.Foundations.Data.MvPolynomial.DividedDifferences
import CslibFrontier.Foundations.Data.MvPolynomial.ReproducingKernel
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.Weight
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Ring

/-!
# Finite residues, normal-monomial bases, and kernels for pure-power quotients

For relations `X i ^ ell - r i` with `totalDegree (r i) < ell`, a finite sum of
polynomial coefficients defines the formal Laurent residue. The degree bound proves
`truncated_stable`: increasing a sufficiently large truncation bound does not change the sum.
Consequently `linear` is an actual linear functional, and `residue_low_degree` identifies it
with the top-box coefficient at low degree. The residue respects each reduction `X i ^ ell = r i`
and vanishes on arbitrary multiples of the generated relation ideal (`linear_mul_mem_ideal`),
descending to `quotientFunctional` on `QuotientAlgebra ell r`.

For `ell ≥ 1`, the quotient has the concrete basis `normalBasis`, indexed by `Fin n → Fin ell`,
so it is finite free over the commutative coefficient ring with `ell ^ n` normal monomials.
When `ell = d + 1` with `d ≥ 1`, every common zero admits a polynomial reproducing kernel for the
residue functional whose evaluation at that zero is the Jacobian determinant
(`purePower_reproducing_kernel`). The finite residue also commutes with any coefficient-ring
homomorphism (`residue_map`) and expands specialized kernel pairings (`residue_kernel_expansion`).
No field, reducedness, injectivity, or simple-root hypothesis is required.

This is an algebraic step toward real-arithmetic counting bounds, ported from
`LeanCanny.CountingHierarchy.{PurePowerResidue, PurePowerResidueRelations, PurePowerQuotient,
PurePowerBasis, PurePowerDifferenceMatrix, PurePowerKernel, PurePowerResidueMap,
PurePowerResidueExpansion}` at lean-canny commit `970f28a5ecefc1327402ade16c068aa4b1b2c183`.
No resource bound is asserted here.
-/

public section

namespace MvPolynomial.PurePower

open MvPolynomial
open Cslib.ForMathlib.MvPolynomial (coeff_det_eq_of_totalDegree_sub_lt)
open scoped BigOperators

variable {S : Type*} [CommRing S] {n : ℕ}

/-- A rectangular finite set of geometric-series indices. -/
@[expose] noncomputable def indices (n B : ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset (fun _ => Finset.range (B + 1))

@[simp] theorem mem_indices {B : ℕ} {j : Fin n → ℕ} :
    j ∈ indices n B ↔ ∀ i, j i ≤ B := by
  simp only [indices, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]

private theorem indices_mono {B C : ℕ} (h : B ≤ C) : indices n B ⊆ indices n C := by
  intro j hj
  exact mem_indices.mpr (fun i => (mem_indices.mp hj i).trans h)

/-- The target exponent `tau + ell*j`. -/
@[expose] noncomputable def target (ell : ℕ) (j : Fin n → ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => ell - 1 + ell * j i)

private theorem target_degree (ell : ℕ) (j : Fin n → ℕ) :
    (target ell j).sum (fun _ e => e) = n * (ell - 1) + ell * (∑ i, j i) := by
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simp only [target, Finsupp.coe_equivFunOnFinite_symm, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum]

/-- One summand in the finite Laurent coefficient formula. -/
@[expose] noncomputable def term (ell : ℕ) (r : Fin n → MvPolynomial (Fin n) S)
    (v : MvPolynomial (Fin n) S) (j : Fin n → ℕ) : S :=
  (v * ∏ i, r i ^ j i).coeff (target ell j)

/-- The geometric-series numerator grows by at most `ell - 1` per index increment. -/
theorem numerator_degree {ell : ℕ} (r : Fin n → MvPolynomial (Fin n) S)
    (hr : ∀ i, (r i).totalDegree < ell) (v : MvPolynomial (Fin n) S) (j : Fin n → ℕ) :
    (v * ∏ i, r i ^ j i).totalDegree ≤ v.totalDegree + (ell - 1) * (∑ i, j i) := by
  refine (totalDegree_mul_le le_rfl <| totalDegree_finsetProd_le fun i _ =>
    totalDegree_pow_le (Nat.le_sub_one_of_lt (hr i))).trans_eq ?_
  rw [← Finset.sum_mul, Nat.mul_comm]

/-- The total-degree decrease bounds every contributing geometric-series index. -/
theorem term_eq_zero_of_degree_lt {ell : ℕ} (hell : 1 ≤ ell)
    (r : Fin n → MvPolynomial (Fin n) S) (hr : ∀ i, (r i).totalDegree < ell)
    (v : MvPolynomial (Fin n) S) (j : Fin n → ℕ)
    (h : v.totalDegree < n * (ell - 1) + (∑ i, j i)) : term ell r v j = 0 := by
  classical
  by_contra hne
  have hc := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
  rw [target_degree] at hc
  have hd := numerator_degree r hr v j
  have hmul : ell * (∑ i, j i) = (ell - 1) * (∑ i, j i) + (∑ i, j i) := by
    calc
      _ = (ell - 1 + 1) * (∑ i, j i) := by congr 1; omega
      _ = _ := by rw [add_mul, one_mul]
  rw [hmul] at hc
  omega

/-- A fixed rectangular truncation is a linear map in its numerator. -/
@[expose] noncomputable def truncated (ell : ℕ) (r : Fin n → MvPolynomial (Fin n) S)
    (B : ℕ) : MvPolynomial (Fin n) S →ₗ[S] S where
  toFun v := ∑ j ∈ indices n B, term ell r v j
  map_add' v w := by
    simp only [term, add_mul, AddMonoidAlgebra.coeff_add, add_apply,
      Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [term, smul_mul_assoc, AddMonoidAlgebra.coeff_smul_apply, RingHom.id_apply,
      smul_eq_mul, Finset.mul_sum]

/-- All truncations above the numerator's degree give the same finite sum. -/
theorem truncated_stable {ell B C : ℕ} (hell : 1 ≤ ell)
    (r : Fin n → MvPolynomial (Fin n) S) (hr : ∀ i, (r i).totalDegree < ell)
    (v : MvPolynomial (Fin n) S) (hB : v.totalDegree ≤ B) (hBC : B ≤ C) :
    truncated ell r B v = truncated ell r C v := by
  apply Finset.sum_subset (indices_mono hBC)
  intro j _ hj
  have hnot : ¬∀ i, j i ≤ B := by simpa only [mem_indices] using hj
  obtain ⟨i, hi⟩ := not_forall.mp hnot
  have hji : j i ≤ (∑ i, j i) :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact term_eq_zero_of_degree_lt hell r hr v j (by omega)

/-- The truncation at the numerator degree gives the canonical residue functional. -/
@[expose] noncomputable def residue (ell : ℕ) (r : Fin n → MvPolynomial (Fin n) S)
    (v : MvPolynomial (Fin n) S) : S := truncated ell r v.totalDegree v

theorem residue_eq_truncated {ell B : ℕ} (hell : 1 ≤ ell)
    (r : Fin n → MvPolynomial (Fin n) S) (hr : ∀ i, (r i).totalDegree < ell)
    (v : MvPolynomial (Fin n) S) (hB : v.totalDegree ≤ B) :
    residue ell r v = truncated ell r B v :=
  truncated_stable hell r hr v (Nat.le_refl _) hB

theorem residue_add {ell : ℕ} (hell : 1 ≤ ell)
    (r : Fin n → MvPolynomial (Fin n) S) (hr : ∀ i, (r i).totalDegree < ell)
    (v w : MvPolynomial (Fin n) S) : residue ell r (v + w) = residue ell r v + residue ell r w := by
  rw [residue_eq_truncated hell r hr (v + w)
      (totalDegree_add_le (le_max_left ..) (le_max_right ..)),
    residue_eq_truncated hell r hr v (le_max_left ..),
    residue_eq_truncated hell r hr w (le_max_right ..), map_add]

theorem residue_smul {ell : ℕ} (hell : 1 ≤ ell)
    (r : Fin n → MvPolynomial (Fin n) S) (hr : ∀ i, (r i).totalDegree < ell)
    (c : S) (v : MvPolynomial (Fin n) S) : residue ell r (c • v) = c • residue ell r v := by
  rw [residue_eq_truncated hell r hr (c • v) (MvPolynomial.totalDegree_smul_le c v),
    residue_eq_truncated hell r hr v (Nat.le_refl _), map_smul]

/-- The canonical residue, with linearity derived from finite degree bounds. -/
@[expose] noncomputable def linear {ell : ℕ} (hell : 1 ≤ ell)
    (r : Fin n → MvPolynomial (Fin n) S) (hr : ∀ i, (r i).totalDegree < ell) :
    MvPolynomial (Fin n) S →ₗ[S] S where
  toFun := residue ell r
  map_add' := residue_add hell r hr
  map_smul' c v := residue_smul hell r hr c v

@[simp] theorem linear_apply {ell : ℕ} (hell : 1 ≤ ell)
    (r : Fin n → MvPolynomial (Fin n) S) (hr : ∀ i, (r i).totalDegree < ell)
    (v : MvPolynomial (Fin n) S) : linear hell r hr v = residue ell r v := rfl

/-- At low degree the residue is simply the top-box coefficient. -/
theorem residue_low_degree {ell : ℕ} (hell : 1 ≤ ell)
    (r : Fin n → MvPolynomial (Fin n) S) (hr : ∀ i, (r i).totalDegree < ell)
    (v : MvPolynomial (Fin n) S) (hv : v.totalDegree ≤ n * (ell - 1)) :
    residue ell r v = v.coeff (Finsupp.equivFunOnFinite.symm (fun _ => ell - 1)) := by
  classical
  change (∑ j ∈ indices n v.totalDegree, term ell r v j) = _
  rw [Finset.sum_eq_single (0 : Fin n → ℕ)]
  · simp [term, target]
  · intro j _ hj
    obtain ⟨i, hi⟩ : ∃ i, j i ≠ 0 := Function.ne_iff.mp hj
    have hji : j i ≤ ∑ i, j i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact term_eq_zero_of_degree_lt hell r hr v j (by omega)
  · exact fun h => (h (mem_indices.mpr fun _ => Nat.zero_le _)).elim

section Relations

private noncomputable def raiseIndex (j : Fin n → ℕ) (i : Fin n) : Fin n → ℕ :=
  Function.update j i (j i + 1)

private noncomputable def lowerIndex (j : Fin n → ℕ) (i : Fin n) : Fin n → ℕ :=
  Function.update j i (j i - 1)

private theorem powerProduct_raise (r : Fin n → MvPolynomial (Fin n) S)
    (j : Fin n → ℕ) (i : Fin n) :
    (∏ k, r k ^ raiseIndex j i k) = (∏ k, r k ^ j k) * r i := by
  have heq (k : Fin n) : r k ^ raiseIndex j i k = r k ^ j k * if k = i then r i else 1 := by
    rcases eq_or_ne k i with rfl | hk <;> simp [raiseIndex, pow_succ, *]
  rw [Finset.prod_congr rfl fun k _ => heq k, Finset.prod_mul_distrib]
  simp

private theorem target_raise (ell : ℕ) (j : Fin n → ℕ) (i : Fin n) :
    target ell (raiseIndex j i) = target ell j + Finsupp.single i ell := by
  ext k
  rcases eq_or_ne k i with rfl | hk <;> simp [target, raiseIndex, Nat.mul_add, Nat.add_assoc, *]

private theorem term_raise (ell : ℕ) (r : Fin n → MvPolynomial (Fin n) S)
    (v : MvPolynomial (Fin n) S) (j : Fin n → ℕ) (i : Fin n) :
    term ell r (v * X i ^ ell) (raiseIndex j i) = term ell r (v * r i) j := by
  rw [term, powerProduct_raise, target_raise]
  have hmul : (v * X i ^ ell) * ((∏ k, r k ^ j k) * r i) =
      ((v * r i) * ∏ k, r k ^ j k) * X i ^ ell := by ring
  rw [hmul, X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial, mul_one]
  rfl

private theorem term_axis_zero {ell : ℕ} (hell : 1 ≤ ell)
    (r : Fin n → MvPolynomial (Fin n) S) (v : MvPolynomial (Fin n) S)
    (j : Fin n → ℕ) (i : Fin n) (hj : j i = 0) :
    term ell r (v * X i ^ ell) j = 0 := by
  have hnot : ¬Finsupp.single i ell ≤ target ell j := by
    rw [Finsupp.single_le_iff]
    simp only [target, Finsupp.coe_equivFunOnFinite_symm, hj, Nat.mul_zero, Nat.add_zero]
    omega
  rw [term]
  have hmul : (v * X i ^ ell) * (∏ k, r k ^ j k) =
      (v * ∏ k, r k ^ j k) * X i ^ ell := by ring
  rw [hmul, X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial', ite_eq_right hnot]

/-- The two filtered rectangular sums are exactly reindexed by incrementing
the selected coordinate. This equality itself needs no degree assumptions. -/
private theorem shifted_sum (ell B : ℕ) (r : Fin n → MvPolynomial (Fin n) S)
    (v : MvPolynomial (Fin n) S) (i : Fin n) :
    (∑ j ∈ (indices n B).filter (fun j => j i < B), term ell r (v * r i) j) =
      ∑ j ∈ (indices n B).filter (fun j => 0 < j i), term ell r (v * X i ^ ell) j := by
  refine Finset.sum_nbij' (raiseIndex · i) (lowerIndex · i) (fun j hj => ?_) (fun k hk => ?_)
    (fun j _ => ?_) (fun k hk => ?_) fun j _ => (term_raise ell r v j i).symm
  · obtain ⟨hj, hji⟩ := Finset.mem_filter.1 hj
    refine Finset.mem_filter.2 ⟨mem_indices.2 fun a => ?_, by simp [raiseIndex]⟩
    have := mem_indices.1 hj a
    by_cases ha : a = i <;> simp [raiseIndex, ha] <;> omega
  · obtain ⟨hk, hki⟩ := Finset.mem_filter.1 hk
    have hiB := mem_indices.1 hk i
    refine Finset.mem_filter.2 ⟨mem_indices.2 fun a => ?_, ?_⟩
    · have := mem_indices.1 hk a
      by_cases ha : a = i <;> simp [lowerIndex, ha] <;> omega
    · simp only [lowerIndex, Function.update_self]
      omega
  · funext a
    by_cases ha : a = i <;> simp [raiseIndex, lowerIndex, ha]
  · have := (Finset.mem_filter.1 hk).2
    funext a
    by_cases ha : a = i <;> simp [raiseIndex, lowerIndex, ha]
    omega

/-- The canonical functional respects each defining reduction relation. -/
theorem residue_mul_X_pow {ell : ℕ} (hell : 1 ≤ ell)
    (r : Fin n → MvPolynomial (Fin n) S) (hr : ∀ i, (r i).totalDegree < ell)
    (v : MvPolynomial (Fin n) S) (i : Fin n) :
    residue ell r (v * X i ^ ell) = residue ell r (v * r i) := by
  let B := v.totalDegree + ell
  have hleft : (v * X i ^ ell).totalDegree ≤ B :=
    totalDegree_mul_le le_rfl (totalDegree_X_pow_le i ell)
  have hright : (v * r i).totalDegree < B :=
    (MvPolynomial.totalDegree_mul _ _).trans_lt (Nat.add_lt_add_left (hr i) _)
  rw [residue_eq_truncated hell r hr _ hleft,
    residue_eq_truncated hell r hr _ hright.le]
  change (∑ j ∈ indices n B, term ell r (v * X i ^ ell) j) =
    ∑ j ∈ indices n B, term ell r (v * r i) j
  have hL :
      (∑ j ∈ (indices n B).filter (fun j => 0 < j i), term ell r (v * X i ^ ell) j) =
        ∑ j ∈ indices n B, term ell r (v * X i ^ ell) j := by
    refine Finset.sum_filter_of_ne fun j _ hne => Nat.pos_of_ne_zero fun hji => hne ?_
    exact term_axis_zero hell r v j i hji
  have hR :
      (∑ j ∈ (indices n B).filter (fun j => j i < B), term ell r (v * r i) j) =
        ∑ j ∈ indices n B, term ell r (v * r i) j := by
    refine Finset.sum_filter_of_ne fun j _ hne => not_le.1 fun hji => hne ?_
    have hd : j i ≤ (∑ i, j i) :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact term_eq_zero_of_degree_lt hell r hr (v * r i) j (by omega)
  rw [← hL, ← hR, shifted_sum]

/-- The actual ideal of the pure-power relations. -/
@[expose] noncomputable def relationIdeal (ell : ℕ) (r : Fin n → MvPolynomial (Fin n) S) :
    Ideal (MvPolynomial (Fin n) S) := Ideal.span (Set.range (fun i => X i ^ ell - r i))

private theorem linear_mul_generator {ell : ℕ} (hell : 1 ≤ ell)
    (r : Fin n → MvPolynomial (Fin n) S) (hr : ∀ i, (r i).totalDegree < ell)
    (v : MvPolynomial (Fin n) S) (i : Fin n) :
    linear hell r hr (v * (X i ^ ell - r i)) = 0 := by
  simp [mul_sub, map_sub, residue_mul_X_pow hell r hr]

/-- Vanishing on the generated ideal is proved for all polynomial multiples,
which is the induction invariant required by ideal closure. -/
theorem linear_mul_mem_ideal {ell : ℕ} (hell : 1 ≤ ell)
    (r : Fin n → MvPolynomial (Fin n) S) (hr : ∀ i, (r i).totalDegree < ell)
    (q : MvPolynomial (Fin n) S) (hq : q ∈ relationIdeal ell r) :
    ∀ v, linear hell r hr (v * q) = 0 := by
  induction hq using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨i, rfl⟩ := hq
    exact (linear_mul_generator hell r hr · i)
  | zero => intro v; rw [mul_zero, map_zero]
  | add q t hq ht ihq iht => intro v; rw [mul_add, map_add, ihq v, iht v, add_zero]
  | smul c q hq ih =>
    intro v
    change linear hell r hr (v * (c * q)) = 0
    simpa only [mul_assoc] using ih (v * c)

theorem linear_mem_ideal {ell : ℕ} (hell : 1 ≤ ell)
    (r : Fin n → MvPolynomial (Fin n) S) (hr : ∀ i, (r i).totalDegree < ell)
    (q : MvPolynomial (Fin n) S) (hq : q ∈ relationIdeal ell r) :
    linear hell r hr q = 0 := by
  simpa only [one_mul] using linear_mul_mem_ideal hell r hr q hq 1

end Relations

section Basis

open Module

variable {ell : ℕ}

/-- Quotient by the relations `X i ^ ell - r i`. -/
abbrev QuotientAlgebra (ell : ℕ) (r : Fin n → MvPolynomial (Fin n) S) :=
  MvPolynomial (Fin n) S ⧸ relationIdeal ell r

/-- The canonical coefficient-algebra map into the pure-power quotient. -/
@[expose] noncomputable def projection (ell : ℕ) (r : Fin n → MvPolynomial (Fin n) S) :
    MvPolynomial (Fin n) S →ₐ[S] QuotientAlgebra ell r :=
  Ideal.Quotient.mkₐ S (relationIdeal ell r)

/-- The defining pure-power reductions hold in the quotient. -/
theorem projection_X_pow (ell : ℕ) (r : Fin n → MvPolynomial (Fin n) S) (i : Fin n) :
    (projection ell r (X i)) ^ ell = projection ell r (r i) := by
  rw [← sub_eq_zero, ← map_pow, ← map_sub]
  change Ideal.Quotient.mk (relationIdeal ell r) (X i ^ ell - r i) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)

/-- The residue on the actual quotient, using its proved ideal vanishing. -/
@[expose] noncomputable def quotientFunctional {ell : ℕ} (hell : 1 ≤ ell)
    (r : Fin n → MvPolynomial (Fin n) S) (hr : ∀ i, (r i).totalDegree < ell) :
    QuotientAlgebra ell r →ₗ[S] S :=
  ((relationIdeal ell r).restrictScalars S).liftQ (linear hell r hr)
    (fun q hq => linear_mem_ideal hell r hr q hq)

@[simp] theorem quotientFunctional_projection {ell : ℕ} (hell : 1 ≤ ell)
    (r : Fin n → MvPolynomial (Fin n) S) (hr : ∀ i, (r i).totalDegree < ell)
    (v : MvPolynomial (Fin n) S) :
    quotientFunctional hell r hr (projection ell r v) = residue ell r v := rfl

/-- Coordinate exponents of the normal monomials are all strictly below `ell`. -/
abbrev NormalIndex (n ell : ℕ) := Fin n → Fin ell

/-- View the bounded coordinate exponents as a monomial exponent. -/
@[expose] noncomputable def boxExponent {ell : ℕ} (a : NormalIndex n ell) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (a i).val)

@[simp] theorem boxExponent_apply {ell : ℕ} (a : NormalIndex n ell) (i : Fin n) :
    boxExponent a i = (a i).val := rfl

/-- The quotient class of a monomial whose exponents are below `ell`. -/
@[expose] noncomputable def normalClass (ell : ℕ)
    (r : Fin n → MvPolynomial (Fin n) S) (a : NormalIndex n ell) : QuotientAlgebra ell r :=
  projection ell r (monomial (boxExponent a) 1)

private theorem projection_monomial_smul (ell : ℕ) (r : Fin n → MvPolynomial (Fin n) S)
    (e : Fin n →₀ ℕ) (c : S) :
    projection ell r (monomial e c) = c • projection ell r (monomial e 1) := by
  rw [← map_smul]
  simp only [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

/-- Degree induction expresses every monomial through normal classes. -/
private theorem monomial_mem_normal_span {ell : ℕ}
    (r : Fin n → MvPolynomial (Fin n) S) (hr : ∀ i, (r i).totalDegree < ell)
    (e : Fin n →₀ ℕ) :
    projection ell r (monomial e 1) ∈ Submodule.span S (Set.range (normalClass ell r)) := by
  let U := Submodule.span S (Set.range (normalClass ell r))
  by_cases hnormal : ∀ i, e i < ell
  · let a : NormalIndex n ell := fun i => ⟨e i, hnormal i⟩
    have ha : boxExponent a = e := by ext i; rfl
    exact Submodule.subset_span ⟨a, by rw [normalClass, ha]⟩
  · obtain ⟨i, hi⟩ : ∃ i, ell ≤ e i := by
      simpa only [not_forall, not_lt] using hnormal
    let e' := e - Finsupp.single i ell
    let q : MvPolynomial (Fin n) S := monomial e' 1 * r i
    have hdeg : q.totalDegree < e.degree := by
      have hmul := MvPolynomial.totalDegree_mul (monomial e' (1 : S)) (r i)
      have hmono : (monomial e' (1 : S)).totalDegree ≤ e'.degree :=
        MvPolynomial.totalDegree_monomial_le _ _
      have hres : e'.degree + ell = e.degree := by
        simpa only [map_add, Finsupp.degree_single] using
          congrArg Finsupp.degree
            (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi))
      have hlo := hr i
      dsimp only [q]
      omega
    have hm : monomial e' (1 : S) * X i ^ ell = monomial e 1 := by
      rw [← monomial_add_single]
      exact congrArg (fun a => monomial a (1 : S))
        (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi))
    have hp : projection ell r (monomial e 1) = projection ell r q := by
      rw [← hm, map_mul, map_pow, projection_X_pow, ← map_mul]
    rw [hp, q.as_sum, map_sum]
    refine U.sum_mem fun m hm => ?_
    have hmdeg : m.degree < e.degree := (MvPolynomial.le_totalDegree hm).trans_lt hdeg
    rw [projection_monomial_smul]
    exact U.smul_mem (q.coeff m) (monomial_mem_normal_span r hr m)
termination_by e.degree

/-- Normal monomials span the whole quotient over the original coefficient ring. -/
theorem normal_span_eq_top {ell : ℕ}
    (r : Fin n → MvPolynomial (Fin n) S) (hr : ∀ i, (r i).totalDegree < ell) :
    Submodule.span S (Set.range (normalClass ell r)) = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun a => ?_
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective a
  change projection ell r v ∈ Submodule.span S (Set.range (normalClass ell r))
  induction v using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [projection_monomial_smul]
    exact Submodule.smul_mem _ c (monomial_mem_normal_span r hr e)
  | add v w hv hw => simpa only [map_add] using Submodule.add_mem _ hv hw

private def normalDegree (a : NormalIndex n ell) : ℕ := ∑ i, (a i).val

private noncomputable def complementExponent (b : NormalIndex n ell) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => ell - 1 - (b i).val)

private theorem boxExponent_degree (a : NormalIndex n ell) :
    (boxExponent a).sum (fun _ e => e) = normalDegree a := by
  rw [Finsupp.sum_fintype _ _ (by simp)]
  rfl

private theorem complement_degree (b : NormalIndex n ell) :
    normalDegree b + (complementExponent b).sum (fun _ e => e) = n * (ell - 1) := by
  rw [Finsupp.sum_fintype _ _ (by simp)]
  change (∑ i, (b i).val) + (∑ i, (ell - 1 - (b i).val)) = _
  have hi (i : Fin n) : (b i).val + (ell - 1 - (b i).val) = ell - 1 :=
    Nat.add_sub_cancel' (Nat.le_sub_one_of_lt (b i).isLt)
  simp [← Finset.sum_add_distrib, hi]

private theorem box_add_complement_iff (a b : NormalIndex n ell) :
    boxExponent a + complementExponent b = Finsupp.equivFunOnFinite.symm (fun _ => ell - 1) ↔
      a = b := by
  refine ⟨fun h => funext fun i => Fin.ext ?_, ?_⟩
  · have hh := congrArg (fun e : Fin n →₀ ℕ => e i) h
    simp only [add_apply, boxExponent_apply, complementExponent,
      Finsupp.coe_equivFunOnFinite_symm] at hh
    have := (b i).isLt
    omega
  · rintro rfl
    ext i
    simp only [add_apply, boxExponent_apply, complementExponent,
      Finsupp.coe_equivFunOnFinite_symm]
    have := (a i).isLt
    omega

/-- Below the maximal-degree block the residue pairing is the identity matrix. -/
private theorem residue_normal_pair (hell : 1 ≤ ell)
    (r : Fin n → MvPolynomial (Fin n) S) (hr : ∀ i, (r i).totalDegree < ell)
    (a b : NormalIndex n ell) (hab : normalDegree a ≤ normalDegree b) :
    residue ell r (monomial (boxExponent a) 1 * monomial (complementExponent b) 1) =
      if a = b then 1 else 0 := by
  have ha : (monomial (boxExponent a) (1 : S)).totalDegree ≤ normalDegree a :=
    (MvPolynomial.totalDegree_monomial_le _ _).trans_eq (boxExponent_degree a)
  have hb : (monomial (complementExponent b) (1 : S)).totalDegree ≤
      (complementExponent b).sum (fun _ e => e) :=
    MvPolynomial.totalDegree_monomial_le _ _
  have hd := MvPolynomial.totalDegree_mul
    (monomial (boxExponent a) (1 : S)) (monomial (complementExponent b) 1)
  have hcomp := complement_degree b
  rw [residue_low_degree hell r hr _ (by omega)]
  rw [MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial,
    if_congr (eq_comm.trans (box_add_complement_iff a b)) rfl rfl]

/-- No nonzero relation can have a coefficient of maximal monomial degree. -/
theorem normalClass_linearIndependent (hell : 1 ≤ ell)
    (r : Fin n → MvPolynomial (Fin n) S) (hr : ∀ i, (r i).totalDegree < ell) :
    LinearIndependent S (normalClass ell r) := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun c hc a => ?_
  by_contra hca
  let s : Finset (NormalIndex n ell) := Finset.univ.filter (fun b => c b ≠ 0)
  have hs : s.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hca⟩⟩
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image s normalDegree hs
  have hcb : c b ≠ 0 := (Finset.mem_filter.mp hb).2
  let q : MvPolynomial (Fin n) S := ∑ j, c j • monomial (boxExponent j) 1
  have hp : projection ell r q = 0 := by
    simpa only [q, map_sum, map_smul, normalClass] using hc
  have hq : q ∈ relationIdeal ell r := Ideal.Quotient.eq_zero_iff_mem.mp hp
  let m : MvPolynomial (Fin n) S := monomial (complementExponent b) 1
  have hz : linear hell r hr (q * m) = 0 := mul_comm m q ▸ linear_mul_mem_ideal hell r hr q hq m
  have hterm (j : NormalIndex n ell) :
      linear hell r hr ((c j • monomial (boxExponent j) 1) * m) =
        c j * (if j = b then 1 else 0) := by
    by_cases hcj : c j = 0
    · simp only [hcj, zero_smul, zero_mul, map_zero]
    · have hj : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcj⟩
      rw [smul_mul_assoc, map_smul, linear_apply, show m = monomial (complementExponent b) (1 : S)
        from rfl, residue_normal_pair hell r hr j b (hmax j hj), smul_eq_mul]
  have hsum : linear hell r hr (q * m) = c b := by
    simp only [q, Finset.sum_mul, map_sum, hterm]
    simp
  exact hcb (hsum.symm.trans hz)

/-- The concrete normal-monomial basis of the pure-power quotient. -/
@[expose] noncomputable def normalBasis (hell : 1 ≤ ell)
    (r : Fin n → MvPolynomial (Fin n) S) (hr : ∀ i, (r i).totalDegree < ell) :
    Basis (NormalIndex n ell) S (QuotientAlgebra ell r) :=
  Basis.mk (normalClass_linearIndependent hell r hr) (by rw [normal_span_eq_top r hr])

@[simp] theorem normalBasis_apply (hell : 1 ≤ ell)
    (r : Fin n → MvPolynomial (Fin n) S) (hr : ∀ i, (r i).totalDegree < ell)
    (a : NormalIndex n ell) : normalBasis hell r hr a = normalClass ell r a :=
  Basis.mk_apply _ _ a

end Basis

section Kernel

open Matrix
open Cslib.ForMathlib.MvPolynomial (polynomial_divided_differences polynomial_kernel_reproduces
  purePowerDifference purePowerDifference_degree purePowerDifference_diagonal
  purePowerDifference_lower_degree purePowerDifference_mul)

variable {A : Type*} [CommRing A]

/-- The lower parts determine a divided-difference matrix. Its highest
 degree part is diagonal and its diagonal evaluation is the Jacobian. -/
private theorem purePower_difference_matrix (x : Fin n → A) (d : ℕ) (hd : 1 ≤ d)
    (r : Fin n → MvPolynomial (Fin n) A) (hr : ∀ i, (r i).totalDegree ≤ d)
    (hx : ∀ i, eval x (r i) = x i ^ (d + 1)) :
    ∃ W : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) A),
      (∀ i, ∑ j, W i j * (C (x j) - X j) = -(X i ^ (d + 1) - r i)) ∧
      (∀ i j, (W i j).totalDegree ≤ d) ∧
      (∀ i j, (W i j - Matrix.diagonal (fun j => X j ^ d) i j).totalDegree < d) ∧
      (∀ i j, eval x (W i j) = eval x (pderiv j (X i ^ (d + 1) - r i))) := by
  classical
  have hr' (i : Fin n) : (r i).totalDegree ≤ (d - 1) + 1 := by have := hr i; omega
  choose D hdiff hdegree hdiag using
    (fun i => polynomial_divided_differences x (r i) (d - 1) (hr' i))
  let W : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) A) := fun i j =>
    (if i = j then purePowerDifference (x i) i d else 0) - D i j
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [W, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [purePowerDifference_mul, ← hdiff i, hx i]
    ring
  · intro i j
    exact totalDegree_sub_le
      (by split_ifs; exacts [purePowerDifference_degree _ _ _, by simp])
      ((hdegree i j).trans (Nat.sub_le d 1))
  · intro i j
    have hD := hdegree i j
    by_cases hij : i = j
    · subst j
      have heq : W i i - Matrix.diagonal (fun j => X j ^ d) i i =
          (purePowerDifference (x i) i d - X i ^ d) - D i i := by
        simp only [W, ↓reduceIte, Matrix.diagonal_apply_eq]
        ring
      rw [heq]
      exact (totalDegree_sub _ _).trans_lt (max_lt (purePowerDifference_lower_degree _ _ hd)
        (by omega))
    · simp only [W, hij, ↓reduceIte, zero_sub, Matrix.diagonal_apply_ne _ hij,
        sub_zero, totalDegree_neg]
      omega
  · intro i j
    simp only [W, map_sub, hdiag, pderiv_pow, pderiv_X, Pi.single_apply,
      map_mul, map_natCast, map_pow, eval_X]
    by_cases hij : i = j
    · subst j
      simp only [↓reduceIte, purePowerDifference_diagonal, Nat.add_sub_cancel,
        mul_one, map_one]
    · simp [hij]

/-- The adjugate identity descends to any ideal, without requiring the
 determinant to be a unit. -/
private theorem determinant_annihilates_mod_ideal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι A) (z : ι → A) (I : Ideal A)
    (h : ∀ i, ∑ j, M i j * z j ∈ I) (j : ι) : M.det * z j ∈ I := by
  classical
  let φ := Ideal.Quotient.mk I
  have hv : M.map φ *ᵥ (fun j => φ (z j)) = 0 := by
    ext i
    change (∑ j, φ (M i j) * φ (z j)) = 0
    simp only [← map_mul]
    rw [← map_sum φ (fun j => M i j * z j)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h i)
  have hz := congrArg (fun v => ((M.map φ).adjugate *ᵥ v) j) hv
  simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_zero, Pi.zero_apply] at hz
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  simpa only [φ, map_mul, RingHom.map_det, RingHom.mapMatrix_apply] using hz

/-- A pure-power system has an actual polynomial reproducing kernel.
 Its diagonal is the Jacobian determinant, even at multiple zeros. -/
theorem purePower_reproducing_kernel (x : Fin n → A) (d : ℕ) (hd : 1 ≤ d)
    (r : Fin n → MvPolynomial (Fin n) A) (hr : ∀ i, (r i).totalDegree ≤ d)
    (hx : ∀ i, eval x (r i) = x i ^ (d + 1)) :
    ∃ K : MvPolynomial (Fin n) A,
      (∀ q, residue (d + 1) r (K * q) = eval x q) ∧
      eval x K = Matrix.det (fun i j => eval x (pderiv j (X i ^ (d + 1) - r i))) := by
  classical
  obtain ⟨W, hrow, hdegree, htop, hdiag⟩ := purePower_difference_matrix x d hd r hr hx
  have hell : 1 ≤ d + 1 := by omega
  have hr' (i : Fin n) : (r i).totalDegree < d + 1 := by have := hr i; omega
  let top : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => d)
  have hnormal : residue (d + 1) r W.det = 1 := by
    rw [residue_low_degree hell r hr' W.det (by
      simpa only [Nat.add_sub_cancel, Fintype.card_fin] using
        Cslib.ForMathlib.MvPolynomial.totalDegree_det_le W d hdegree)]
    have hN (i j : Fin n) :
        (Matrix.diagonal (fun j => (X j : MvPolynomial (Fin n) A) ^ d) i j).totalDegree ≤ d := by
      rw [Matrix.diagonal_apply]
      split_ifs
      exacts [totalDegree_X_pow_le i d, by simp]
    have he : n * d ≤ top.degree := by
      simp [top, Finsupp.degree_eq_sum]
    have hc := coeff_det_eq_of_totalDegree_sub_lt W (Matrix.diagonal (fun j => X j ^ d))
      d hdegree hN htop top he
    have hp : (∏ i : Fin n, (X i : MvPolynomial (Fin n) A) ^ d) =
        monomial top 1 := by
      rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (by simp)]
      rfl
    change W.det.coeff top = 1
    simp only [hc, Matrix.det_diagonal, hp, coeff_monomial, ↓reduceIte]
  have hann (j : Fin n) : W.det * (C (x j) - X j) ∈ relationIdeal (d + 1) r :=
    determinant_annihilates_mod_ideal W _ _ (fun i => by
      rw [hrow]; exact (relationIdeal (d + 1) r).neg_mem (Ideal.subset_span ⟨i, rfl⟩)) j
  refine ⟨W.det, fun q => ?_, ?_⟩
  · refine polynomial_kernel_reproduces (linear hell r hr') W.det x hnormal (fun i v => ?_) q
    apply linear_mem_ideal hell r hr'
    rw [show W.det * v * (X i - C (x i)) = -(v * (W.det * (C (x i) - X i))) by ring]
    exact (relationIdeal (d + 1) r).neg_mem ((relationIdeal (d + 1) r).mul_mem_left v (hann i))
  · rw [RingHom.map_det]
    exact congrArg det (Matrix.ext hdiag)

end Kernel

section Specialization

variable {T : Type*} [CommRing T]

/-- Applying a coefficient homomorphism commutes with every fixed truncation. -/
theorem truncated_map (φ : S →+* T) (ell B : ℕ)
    (r : Fin n → MvPolynomial (Fin n) S) (v : MvPolynomial (Fin n) S) :
    φ (truncated ell r B v) = truncated ell (fun i => (r i).map φ) B (v.map φ) := by
  change φ (∑ j ∈ indices n B, term ell r v j) =
    ∑ j ∈ indices n B, term ell (fun i => (r i).map φ) (v.map φ) j
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold term
  simp only [← MvPolynomial.coeff_map φ, map_mul, map_prod, map_pow]

/-- Specialization needs no nonsingularity or squarefreeness hypothesis. -/
theorem residue_map (φ : S →+* T) {ell : ℕ} (hell : 1 ≤ ell)
    (r : Fin n → MvPolynomial (Fin n) S) (hr : ∀ i, (r i).totalDegree < ell)
    (v : MvPolynomial (Fin n) S) :
    φ (residue ell r v) = residue ell (fun i => (r i).map φ) (v.map φ) := by
  calc
    _ = truncated ell (fun i => (r i).map φ) v.totalDegree (v.map φ) :=
      truncated_map φ ell v.totalDegree r v
    _ = _ := (residue_eq_truncated hell (fun i => (r i).map φ)
      (fun i => (totalDegree_map_le φ (r i)).trans_lt (hr i))
      (v.map φ) (totalDegree_map_le φ v)).symm

/-- Expand a specialized residue pairing through the finite coefficients of its kernel. -/
theorem residue_kernel_expansion (φ : S →+* T) {ell : ℕ} (hell : 1 ≤ ell)
    (r : Fin n → MvPolynomial (Fin n) S) (hr : ∀ i, (r i).totalDegree < ell)
    (K : MvPolynomial (Fin n) T) (q : MvPolynomial (Fin n) S) :
    residue ell (fun i => (r i).map φ) (K * q.map φ) =
      ∑ e ∈ K.support, K.coeff e * φ (residue ell r (monomial e 1 * q)) := by
  conv_lhs => rw [K.as_sum]
  rw [Finset.sum_mul, ← linear_apply hell _ fun i => (totalDegree_map_le φ (r i)).trans_lt (hr i),
    map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have heq : monomial e (K.coeff e) * q.map φ = K.coeff e • (monomial e (1 : S) * q).map φ := by
    simp only [map_mul, map_monomial, map_one, ← smul_mul_assoc, smul_monomial, smul_eq_mul,
      mul_one]
  rw [heq, map_smul, linear_apply, ← residue_map φ hell r hr, smul_eq_mul]

end Specialization

end MvPolynomial.PurePower
