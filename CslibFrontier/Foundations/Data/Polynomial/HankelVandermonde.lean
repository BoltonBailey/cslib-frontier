/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Ring

/-!
# Hankel–Vandermonde polynomial support recovery and sparse uniqueness

Given a finite set of evaluation nodes `A ⊆ F` in an arbitrary field `F`, the Vandermonde
power-sum syndrome of a vector `f : F → M` (in an `F`-module or commutative `F`-algebra `M`) is
`powerSum A m f = ∑ u ∈ A, u ^ m • f u`. This module proves three core algebraic lemmas:

1. **Vandermonde sparse uniqueness** (`eqOn_of_powerSum_eq_of_card_support_le`): any two
   `s`-sparse tuples over an `F`-module (or commutative `F`-algebra) with matching power-sum
   syndromes for `m < min (2 * s) #A` are identical on `A`.
2. **Univariate Hankel–Vandermonde support recovery** (`hankel_support_recovery`): if a family of
   univariate polynomials `q m ∈ F[X]` (`m < 2 * s`, each of degree at most `d₀`) agrees on a
   finite subset `R ⊆ F` with the Vandermonde power sums of `s`-sparse vectors `δ r : F → F`,
   and `#R > (#H + 1) * s * d₀`, then outside an exceptional set `B ⊆ R` of size at most
   `(#H + 1 - #S*) * s * d₀ ≤ (#H + 1) * s * d₀`, every `r ∈ R \ B` has the exact same support
   `S* ⊆ H` (`#S* ≤ s`) and agrees with a fixed tuple of polynomials `f b ∈ F[X]` of degree at
   most `d₀` supported inside `S*`.
3. **Univariate sparse polynomial lifting** (`exists_sparse_poly_lift_of_card_gt`): under the same
   threshold `#R > (#H + 1) * s * d₀`, the identity `∑ b ∈ H, b ^ m • f b = q m` holds globally
   in `F[X]` for all `m < 2 * s`.

All results hold over an arbitrary field `F` without requiring finiteness of `F` or `0 ∉ A`.

## Main definitions

* `Cslib.ForMathlib.Polynomial.powerSum`: the `m`-th Vandermonde power-sum syndrome
  `∑ u ∈ A, u ^ m • f u`.
* `Cslib.ForMathlib.Polynomial.supportOn`: the filtered support `{u ∈ A | f u ≠ 0}`.
* `Cslib.ForMathlib.Polynomial.vandermondeCols`: the column-transposed Vandermonde matrix
  `(v j ^ m.val)`.
* `Cslib.ForMathlib.Polynomial.hankelMatrix`, `Cslib.ForMathlib.Polynomial.hankelSquare`,
  `Cslib.ForMathlib.Polynomial.hankelCofactor`: the `r × (r + 1)` Hankel matrix, its leading
  `r × r` block, and its signed minor vector.
* `Cslib.ForMathlib.Polynomial.hankelAnnEval`: the univariate annihilator polynomial in `Z` at a
  node `b ∈ F`.

## Main results

* `Cslib.ForMathlib.Polynomial.eqOn_of_powerSum_eq_of_card_support_le`: Vandermonde sparse
  uniqueness over an arbitrary `F`-module.
* `Cslib.ForMathlib.Polynomial.eqOn_of_powerSum_alg_eq_of_card_support_le`: Vandermonde sparse
  uniqueness over an arbitrary commutative `F`-algebra.
* `Cslib.ForMathlib.Polynomial.hankel_support_recovery`: exact support and polynomial recovery away
  from `B ⊆ R`.
* `Cslib.ForMathlib.Polynomial.exists_sparse_poly_lift_of_card_gt`: global univariate polynomial
  lifting (`t = 1`).
-/

public section

namespace Cslib.ForMathlib.Polynomial

open _root_.Polynomial Finset Matrix

/-- The `m`-th Vandermonde power-sum syndrome `∑ u ∈ A, u ^ m • f u` on nodes `A ⊆ F`. -/
@[expose] def powerSum {F M : Type*} [Monoid F] [AddCommMonoid M] [DistribMulAction F M]
    (A : Finset F) (m : ℕ) (f : F → M) : M :=
  ∑ u ∈ A, u ^ m • f u

/-- The subset of nodes `u ∈ A` at which `f u ≠ 0`. -/
@[expose] def supportOn {F M : Type*} [Zero M] [DecidableEq M]
    (A : Finset F) (f : F → M) : Finset F :=
  A.filter fun u => f u ≠ 0

theorem mem_supportOn {F M : Type*} [Zero M] [DecidableEq M] {A : Finset F} {f : F → M} {u : F} :
    u ∈ supportOn A f ↔ u ∈ A ∧ f u ≠ 0 :=
  Finset.mem_filter

theorem supportOn_subset {F M : Type*} [Zero M] [DecidableEq M] (A : Finset F) (f : F → M) :
    supportOn A f ⊆ A :=
  Finset.filter_subset _ _

theorem powerSum_eq_sum_of_supportOn_subset {F M : Type*} [Semiring F] [AddCommMonoid M]
    [Module F M] [DecidableEq M] {A U : Finset F} (hUA : U ⊆ A) {f : F → M}
    (hf : supportOn A f ⊆ U) (m : ℕ) :
    powerSum A m f = ∑ u ∈ U, u ^ m • f u :=
  (Finset.sum_subset hUA fun u huA huU => by
    rw [by_contra fun hne => huU (hf (Finset.mem_filter.mpr ⟨huA, hne⟩)), smul_zero]).symm

/-- Column-transposed Vandermonde matrix `(v j ^ m.val)` indexed by `m, j : Fin k`. -/
@[expose] def vandermondeCols {F : Type*} [CommRing F] {k : ℕ} (v : Fin k → F) :
    Matrix (Fin k) (Fin k) F :=
  (Matrix.vandermonde v).transpose

@[simp] theorem vandermondeCols_apply {F : Type*} [CommRing F] {k : ℕ} (v : Fin k → F)
    (m j : Fin k) : vandermondeCols v m j = v j ^ m.val := rfl

theorem det_vandermondeCols_ne_zero {F : Type*} [Field F] {k : ℕ} {v : Fin k → F}
    (hv : Function.Injective v) : (vandermondeCols v).det ≠ 0 := by
  rw [vandermondeCols, Matrix.det_transpose, Matrix.det_vandermonde]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ => Finset.prod_ne_zero_iff.mpr fun _ hj =>
    sub_ne_zero.mpr fun h => (Finset.mem_Ioi.mp hj).ne (hv h).symm

/-- Inverting a square Vandermonde power-sum system with coefficients in an arbitrary `F`-module. -/
theorem eq_sum_vandermondeCols_inv_smul {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    {k : ℕ} {v : Fin k → F} (hv : Function.Injective v) (g q : Fin k → M)
    (hq : ∀ m : Fin k, ∑ j : Fin k, v j ^ m.val • g j = q m) (i : Fin k) :
    g i = ∑ m : Fin k, (vandermondeCols v)⁻¹ i m • q m := by
  have hmul : (vandermondeCols v)⁻¹ * vandermondeCols v = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_vandermondeCols_ne_zero hv))
  symm
  calc ∑ m : Fin k, (vandermondeCols v)⁻¹ i m • q m
      = ∑ m : Fin k, ∑ j : Fin k, ((vandermondeCols v)⁻¹ i m * v j ^ m.val) • g j :=
        Finset.sum_congr rfl fun m _ => by
          rw [← hq m, Finset.smul_sum]
          exact Finset.sum_congr rfl fun _ _ => smul_smul _ _ _
    _ = ∑ j : Fin k, ((vandermondeCols v)⁻¹ * vandermondeCols v) i j • g j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => by
          simp only [← Finset.sum_smul, Matrix.mul_apply, vandermondeCols_apply]
    _ = g i := by simp [hmul, Matrix.one_apply]

private theorem eq_zero_of_vandermondeCols_sum_eq_zero {F M : Type*} [Field F] [AddCommGroup M]
    [Module F M] {k : ℕ} {v : Fin k → F} (hv : Function.Injective v) {g : Fin k → M}
    (hq : ∀ m : Fin k, ∑ j : Fin k, v j ^ m.val • g j = 0) (i : Fin k) : g i = 0 := by
  simpa only [smul_zero, Finset.sum_const_zero] using
    eq_sum_vandermondeCols_inv_smul hv g (fun _ => 0) hq i

/-- Enumerate a `Finset F` of cardinality `r` as a bijection `Fin r ≃ S`. -/
private noncomputable def finEquivOfCardEq {F : Type*} (S : Finset F) {r : ℕ} (hSr : #S = r) :
    Fin r ≃ S :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hSr])).symm

private theorem sum_finEquivOfCardEq {F M : Type*} [AddCommMonoid M]
    (S : Finset F) {r : ℕ} (hSr : #S = r) (g : F → M) :
    ∑ j : Fin r, g (finEquivOfCardEq S hSr j).val = ∑ u ∈ S, g u :=
  (Fintype.sum_equiv (finEquivOfCardEq S hSr) (fun j => g (finEquivOfCardEq S hSr j).val)
    (fun u : S => g u.val) fun _ => rfl).trans (Finset.sum_attach S g)

/-- **Vandermonde sparse uniqueness (module form)**: if two `s`-sparse tuples over an arbitrary
`F`-module `M` share the same power-sum syndromes on `A ⊆ F` for all `m < min (2 * s) #A`, then
they agree everywhere on `A`. -/
theorem eqOn_of_powerSum_eq_of_card_support_le {F M : Type*} [Field F]
    [AddCommGroup M] [Module F M] [DecidableEq M]
    (A : Finset F) (s : ℕ) {f₁ f₂ : F → M}
    (hf₁ : #(supportOn A f₁) ≤ s) (hf₂ : #(supportOn A f₂) ≤ s)
    (hm : ∀ m < min (2 * s) #A, powerSum A m f₁ = powerSum A m f₂) :
    ∀ u ∈ A, f₁ u = f₂ u := by
  classical
  let U : Finset F := supportOn A f₁ ∪ supportOn A f₂
  have hUA : U ⊆ A := Finset.union_subset (supportOn_subset A f₁) (supportOn_subset A f₂)
  have hUcard : #U ≤ min (2 * s) #A :=
    le_min ((Finset.card_union_le _ _).trans (by omega)) (Finset.card_le_card hUA)
  let e : Fin #U ≃ U := finEquivOfCardEq U rfl
  let v : Fin #U → F := fun j => (e j).val
  have hv : Function.Injective v := fun _ _ h => e.injective (Subtype.ext h)
  have hg : ∀ m : Fin #U, ∑ j : Fin #U, v j ^ m.val • (f₁ (v j) - f₂ (v j)) = 0 := fun m => by
    rw [sum_finEquivOfCardEq U rfl fun u => u ^ m.val • (f₁ u - f₂ u)]
    simp only [smul_sub, Finset.sum_sub_distrib,
      ← powerSum_eq_sum_of_supportOn_subset hUA Finset.subset_union_left m.val,
      ← powerSum_eq_sum_of_supportOn_subset hUA Finset.subset_union_right m.val]
    exact sub_eq_zero.mpr (hm m.val (lt_of_lt_of_le m.isLt hUcard))
  intro u huA
  by_cases huU : u ∈ U
  · have hgj := eq_zero_of_vandermondeCols_sum_eq_zero hv hg (e.symm ⟨u, huU⟩)
    have hvj : v (e.symm ⟨u, huU⟩) = u := congrArg Subtype.val (e.apply_symm_apply ⟨u, huU⟩)
    exact sub_eq_zero.mp (hvj ▸ hgj)
  · have hzero (f : F → M) (hsub : supportOn A f ⊆ U) : f u = 0 :=
      by_contra fun hne => huU (hsub (Finset.mem_filter.mpr ⟨huA, hne⟩))
    rw [hzero f₁ Finset.subset_union_left, hzero f₂ Finset.subset_union_right]

/-- **Vandermonde sparse uniqueness (commutative `F`-algebra form)**: specialization of
`eqOn_of_powerSum_eq_of_card_support_le` written with `algebraMap F R (u ^ m) * f u`. -/
theorem eqOn_of_powerSum_alg_eq_of_card_support_le {F R : Type*} [Field F]
    [CommRing R] [Algebra F R] [DecidableEq R]
    (A : Finset F) (s : ℕ) {f₁ f₂ : F → R}
    (hf₁ : #(supportOn A f₁) ≤ s) (hf₂ : #(supportOn A f₂) ≤ s)
    (hm : ∀ m < min (2 * s) #A,
      ∑ u ∈ A, algebraMap F R (u ^ m) * f₁ u = ∑ u ∈ A, algebraMap F R (u ^ m) * f₂ u) :
    ∀ u ∈ A, f₁ u = f₂ u :=
  eqOn_of_powerSum_eq_of_card_support_le A s hf₁ hf₂ fun m hm_lt => by
    simpa only [powerSum, Algebra.smul_def] using hm m hm_lt

/-- **Vandermonde sparse uniqueness (`2 * s` syndrome range)**. -/
theorem eqOn_of_powerSum_eq_of_card_support_le_two_mul {F M : Type*} [Field F]
    [AddCommGroup M] [Module F M] [DecidableEq M]
    (A : Finset F) (s : ℕ) {f₁ f₂ : F → M}
    (hf₁ : #(supportOn A f₁) ≤ s) (hf₂ : #(supportOn A f₂) ≤ s)
    (hm : ∀ m < 2 * s, powerSum A m f₁ = powerSum A m f₂) :
    ∀ u ∈ A, f₁ u = f₂ u :=
  eqOn_of_powerSum_eq_of_card_support_le A s hf₁ hf₂ fun m hm_lt =>
    hm m (lt_of_lt_of_le hm_lt (min_le_left _ _))

/-- The `r × (r + 1)` Hankel matrix `q (i.val + j.val)` associated to `q : ℕ → R`. -/
@[expose] def hankelMatrix {R : Type*} (q : ℕ → R) (r : ℕ) : Matrix (Fin r) (Fin (r + 1)) R :=
  Matrix.of fun i j => q (i.val + j.val)

/-- The leading `r × r` Hankel block `q (i.val + j.val)`. -/
@[expose] def hankelSquare {R : Type*} (q : ℕ → R) (r : ℕ) : Matrix (Fin r) (Fin r) R :=
  Matrix.of fun i j => q (i.val + j.val)

/-- The `w`-th signed cofactor minor of `hankelMatrix q r`, deleting column `w`. -/
@[expose] def hankelCofactor {R : Type*} [CommRing R] (q : ℕ → R) (r : ℕ)
    (w : Fin (r + 1)) : R :=
  (-1 : R) ^ w.val * ((hankelMatrix q r).submatrix id w.succAbove).det

theorem hankelCofactor_last {R : Type*} [CommRing R] (q : ℕ → R) (r : ℕ) :
    hankelCofactor q r (Fin.last r) = (-1 : R) ^ r * (hankelSquare q r).det := by
  simp only [hankelCofactor, Fin.val_last]
  congr 2
  ext i j
  simp only [Matrix.submatrix_apply, id_eq, hankelMatrix, hankelSquare, Matrix.of_apply,
    Fin.succAbove_last, Fin.val_castSucc]

/-- Deleting column `w` and taking the alternating sum of row-`i₀` entries yields `0` in any
commutative ring `R`, by expanding the determinant of the `(r + 1) × (r + 1)` matrix obtained by
duplicating row `i₀` at row `0`. -/
theorem sum_hankelMatrix_mul_hankelCofactor {R : Type*} [CommRing R] (q : ℕ → R) (r : ℕ)
    (i₀ : Fin r) :
    ∑ w : Fin (r + 1), q (i₀.val + w.val) * hankelCofactor q r w = 0 := by
  let M : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
    Matrix.of (Fin.cons (fun w : Fin (r + 1) => q (i₀.val + w.val))
      (fun (i : Fin r) (w : Fin (r + 1)) => q (i.val + w.val)))
  have hdet0 : M.det = 0 :=
    Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i₀).symm (_root_.funext fun _ => rfl)
  rw [Matrix.det_succ_row_zero] at hdet0
  refine (Finset.sum_congr rfl fun w _ => ?_).trans hdet0
  have hsub : M.submatrix Fin.succ w.succAbove = (hankelMatrix q r).submatrix id w.succAbove :=
    Matrix.ext fun _ _ => rfl
  simp only [hankelCofactor, M, Matrix.of_apply, Fin.cons_zero, hsub]
  ring

theorem map_hankelCofactor {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (q : ℕ → R)
    (r : ℕ) (w : Fin (r + 1)) :
    φ (hankelCofactor q r w) = hankelCofactor (fun m => φ (q m)) r w := by
  simp only [hankelCofactor, map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  congr 2

theorem natDegree_det_le_of_forall {F : Type*} [CommRing F] {r d₀ : ℕ}
    (M : Matrix (Fin r) (Fin r) F[X]) (hdeg : ∀ i j, (M i j).natDegree ≤ d₀) :
    M.det.natDegree ≤ r * d₀ := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  have hsmul : (Equiv.Perm.sign σ • ∏ i : Fin r, M (σ i) i).natDegree ≤
      (∏ i : Fin r, M (σ i) i).natDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  exact hsmul.trans <| (natDegree_prod_le _ _).trans <|
    (Finset.sum_le_sum fun i _ => hdeg (σ i) i).trans_eq (by simp)

theorem natDegree_hankelCofactor_le {F : Type*} [CommRing F] {q : ℕ → F[X]} {r d₀ : ℕ}
    (hdeg : ∀ m < 2 * r, (q m).natDegree ≤ d₀) (w : Fin (r + 1)) :
    (hankelCofactor q r w).natDegree ≤ r * d₀ := by
  have hsign : (hankelCofactor q r w).natDegree ≤
      ((hankelMatrix q r).submatrix id w.succAbove).det.natDegree := by
    rcases Nat.even_or_odd w.val with h | h <;> simp [hankelCofactor, h.neg_one_pow]
  exact hsign.trans (natDegree_det_le_of_forall _ fun i j => hdeg _ (by
    have := i.isLt
    have := (w.succAbove j).isLt
    omega))

/-- The `F[X]`-valued Hankel annihilator evaluated at scalar `b ∈ F`:
`Λ(Z, b) = ∑ w, C (b ^ w.val) * hankelCofactor q r w`. -/
noncomputable def hankelAnnEval {F : Type*} [CommRing F] (q : ℕ → F[X]) (r : ℕ) (b : F) : F[X] :=
  ∑ w : Fin (r + 1), C (b ^ w.val) * hankelCofactor q r w

/-- The univariate polynomial `Λ(x, T) ∈ F[X]` obtained by specializing `Z = x`. -/
noncomputable def hankelAnnAt {F : Type*} [CommRing F] (q : ℕ → F[X]) (r : ℕ) (x : F) : F[X] :=
  ∑ w : Fin (r + 1), C ((hankelCofactor q r w).eval x) * X ^ w.val

theorem eval_hankelAnnEval_eq_eval_hankelAnnAt {F : Type*} [CommRing F] (q : ℕ → F[X]) (r : ℕ)
    (b x : F) : (hankelAnnEval q r b).eval x = (hankelAnnAt q r x).eval b := by
  simp only [hankelAnnEval, hankelAnnAt, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  exact Finset.sum_congr rfl fun w _ => mul_comm _ _

theorem natDegree_hankelAnnEval_le {F : Type*} [CommRing F] {q : ℕ → F[X]} {r d₀ : ℕ}
    (hdeg : ∀ m < 2 * r, (q m).natDegree ≤ d₀) (b : F) :
    (hankelAnnEval q r b).natDegree ≤ r * d₀ := by
  refine natDegree_sum_le_of_forall_le _ _ fun w _ => ?_
  exact (natDegree_C_mul_le _ _).trans (natDegree_hankelCofactor_le hdeg w)

theorem coeff_hankelAnnAt {F : Type*} [CommRing F] (q : ℕ → F[X]) (r : ℕ) (x : F)
    (k : Fin (r + 1)) :
    (hankelAnnAt q r x).coeff k.val = (hankelCofactor q r k).eval x := by
  simp only [hankelAnnAt, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single k (fun w _ hne => by simp [Fin.val_ne_of_ne hne.symm])
    (fun hk => (hk (Finset.mem_univ k)).elim)]
  simp

theorem natDegree_hankelAnnAt_le {F : Type*} [CommRing F] (q : ℕ → F[X]) (r : ℕ) (x : F) :
    (hankelAnnAt q r x).natDegree ≤ r :=
  natDegree_sum_le_of_forall_le _ _ fun w _ =>
    (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le w.val).trans (Nat.lt_succ_iff.mp w.isLt))

/-- Factorization `hankelSquare c r = A * diagonal d * Aᵀ` for power sums `c m = ∑ b, b^m * δ b`. -/
private theorem hankelSquare_eq_mul_diag_transpose {F : Type*} [CommRing F]
    {r k : ℕ} (v : Fin k → F) (d : Fin k → F) (c : ℕ → F)
    (hc : ∀ m < 2 * r, c m = ∑ j : Fin k, v j ^ m * d j) :
    hankelSquare c r =
      (Matrix.of fun (i : Fin r) (j : Fin k) => v j ^ i.val) * Matrix.diagonal d *
        (Matrix.of fun (i : Fin r) (j : Fin k) => v j ^ i.val).transpose := by
  ext i₁ i₂
  rw [Matrix.mul_apply]
  simp only [hankelSquare, Matrix.mul_diagonal, Matrix.of_apply, Matrix.transpose_apply]
  rw [hc (i₁.val + i₂.val) (by omega)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add]
  ring

/-- If `#S < r`, the `r × r` Hankel block of power sums supported on `S` is singular. -/
private theorem det_hankelSquare_eq_zero_of_lt {F : Type*} [Field F]
    {r : ℕ} (S : Finset F) (hSr : #S < r) (δ : F → F) (c : ℕ → F)
    (hc : ∀ m < 2 * r, c m = ∑ b ∈ S, b ^ m * δ b) :
    (hankelSquare c r).det = 0 := by
  classical
  let e : Fin #S ≃ S := finEquivOfCardEq S rfl
  let A : Matrix (Fin r) (Fin #S) F := Matrix.of fun i j => (e j).val ^ i.val
  have hfac : hankelSquare c r = A * Matrix.diagonal (fun j => δ (e j).val) * A.transpose :=
    hankelSquare_eq_mul_diag_transpose _ _ c fun m hm =>
      (hc m hm).trans (sum_finEquivOfCardEq S rfl fun b => b ^ m * δ b).symm
  have hnotinj : ¬ Function.Injective (Matrix.mulVecLin A.transpose) := fun hinj => by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hle
    omega
  rw [injective_iff_map_eq_zero] at hnotinj
  push Not at hnotinj
  obtain ⟨u, hu0, hune⟩ := hnotinj
  have hmul0 : (hankelSquare c r).mulVec u = 0 := by
    rw [hfac, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      show A.transpose.mulVec u = 0 from hu0, Matrix.mulVec_zero, Matrix.mulVec_zero]
  by_contra hdet
  exact hune <| by
    simpa [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul (hankelSquare c r) (isUnit_iff_ne_zero.mpr hdet)] using
      congrArg (hankelSquare c r)⁻¹.mulVec hmul0

/-- If `#S = r` and `δ` is nonzero on `S`, the `r × r` Hankel block is nonsingular. -/
private theorem det_hankelSquare_ne_zero_of_eq {F : Type*} [Field F]
    {r : ℕ} (S : Finset F) (hSr : #S = r) (δ : F → F) (hδ : ∀ b ∈ S, δ b ≠ 0) (c : ℕ → F)
    (hc : ∀ m < 2 * r, c m = ∑ b ∈ S, b ^ m * δ b) :
    (hankelSquare c r).det ≠ 0 := by
  classical
  let e : Fin r ≃ S := finEquivOfCardEq S hSr
  have hv : Function.Injective (fun j : Fin r => (e j).val) :=
    fun _ _ h => e.injective (Subtype.ext h)
  rw [hankelSquare_eq_mul_diag_transpose (fun j => (e j).val) (fun j => δ (e j).val) c
      (fun m hm => (hc m hm).trans (sum_finEquivOfCardEq S hSr fun b => b ^ m * δ b).symm),
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
  exact mul_ne_zero (mul_ne_zero (det_vandermondeCols_ne_zero hv)
    (Finset.prod_ne_zero_iff.mpr fun j _ => hδ _ (e j).prop)) (det_vandermondeCols_ne_zero hv)

/-- Counting bound on roots of a nonzero polynomial in a finite set `R`. -/
private theorem card_filter_eval_eq_zero_le {F : Type*} [Field F] [DecidableEq F]
    (R : Finset F) {f : F[X]} (hf : f ≠ 0) :
    #(R.filter fun x => f.eval x = 0) ≤ f.natDegree :=
  (Finset.card_le_card fun _ hx => Multiset.mem_toFinset.mpr
    ((mem_roots hf).mpr (Finset.mem_filter.mp hx).2)).trans
    ((Multiset.toFinset_card_le _).trans (card_roots' f))

/-- At any good point `x` where `hankelSquare (eval x ∘ q) r` is invertible (`#S(x) = r`), the
annihilator `hankelAnnEval q r b` vanishes at `x` for every `b ∈ S(x)`. -/
private theorem eval_hankelAnnEval_eq_zero_of_mem_supp {F : Type*} [Field F]
    {q : ℕ → F[X]} {r : ℕ} {S : Finset F} (hSr : #S = r) {δ : F → F}
    (hδ : ∀ b ∈ S, δ b ≠ 0) {x : F}
    (hpow : ∀ m < 2 * r, (q m).eval x = ∑ b ∈ S, b ^ m * δ b)
    {b : F} (hb : b ∈ S) :
    (hankelAnnEval q r b).eval x = 0 := by
  classical
  let e : Fin r ≃ S := finEquivOfCardEq S hSr
  let v : Fin r → F := fun j => (e j).val
  have hv : Function.Injective v := fun _ _ h => e.injective (Subtype.ext h)
  let g : Fin r → F := fun j => δ (v j) * (hankelAnnEval q r (v j)).eval x
  have hsys : ∀ i₀ : Fin r, ∑ j : Fin r, v j ^ i₀.val • g j = 0 := fun i₀ => by
    have hcof := congrArg (eval x) (sum_hankelMatrix_mul_hankelCofactor q r i₀)
    simp only [eval_finsetSum, eval_mul, eval_zero] at hcof
    calc ∑ j : Fin r, v j ^ i₀.val • g j
        = ∑ j : Fin r, ∑ w : Fin (r + 1),
            v j ^ (i₀.val + w.val) * δ (v j) * (hankelCofactor q r w).eval x :=
          Finset.sum_congr rfl fun j _ => by
            simp only [g, hankelAnnEval, eval_finsetSum, eval_mul, eval_C, smul_eq_mul,
              Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by
              rw [pow_add, mul_left_comm (δ _), ← mul_assoc, ← mul_assoc]
      _ = ∑ w : Fin (r + 1), (q (i₀.val + w.val)).eval x * (hankelCofactor q r w).eval x := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun w _ => by
            rw [← Finset.sum_mul, sum_finEquivOfCardEq S hSr fun u => u ^ (i₀.val + w.val) * δ u,
              hpow _ (by omega)]
      _ = 0 := hcof
  have hgj := eq_zero_of_vandermondeCols_sum_eq_zero hv hsys (e.symm ⟨b, hb⟩)
  have hvj : v (e.symm ⟨b, hb⟩) = b := congrArg Subtype.val (e.apply_symm_apply ⟨b, hb⟩)
  exact (mul_eq_zero.mp (by simpa only [g, hvj] using hgj)).resolve_left (hδ b hb)

/-- The exceptional root count bound for `M` and `{hankelAnnEval q r b | b ∈ H \ Sstar}`. -/
private theorem card_badSet_le {F : Type*} [Field F] [DecidableEq F]
    (H R Sstar : Finset F) (hSsub : Sstar ⊆ H) {r d₀ : ℕ} (q : ℕ → F[X])
    (hdeg : ∀ m < 2 * r, (q m).natDegree ≤ d₀)
    (hM_ne : hankelCofactor q r (Fin.last r) ≠ 0)
    (hSdef : ∀ b ∈ H \ Sstar, hankelAnnEval q r b ≠ 0) :
    #((R.filter fun x => (hankelCofactor q r (Fin.last r)).eval x = 0) ∪
      (H \ Sstar).biUnion fun b => R.filter fun x => (hankelAnnEval q r b).eval x = 0) ≤
      (#H + 1 - #Sstar) * (r * d₀) := by
  have h1 : #(R.filter fun x => (hankelCofactor q r (Fin.last r)).eval x = 0) ≤ r * d₀ :=
    (card_filter_eval_eq_zero_le R hM_ne).trans (natDegree_hankelCofactor_le hdeg (Fin.last r))
  have h2 : #((H \ Sstar).biUnion fun b => R.filter fun x =>
      (hankelAnnEval q r b).eval x = 0) ≤ #(H \ Sstar) * (r * d₀) :=
    Finset.card_biUnion_le.trans <| (Finset.sum_le_sum fun b hb =>
      (card_filter_eval_eq_zero_le R (hSdef b hb)).trans
        (natDegree_hankelAnnEval_le hdeg b)).trans_eq (by simp)
  have hcard_le : #Sstar ≤ #H := Finset.card_le_card hSsub
  have htot := (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)
  rw [Finset.card_sdiff_of_subset hSsub, ← one_add_mul] at htot
  exact htot.trans_eq (congrArg (· * (r * d₀)) (by omega))

/-- Helper reconstructing `f b` from `Sstar` by inverting the square Vandermonde system. -/
private theorem recover_polys_on_support {F : Type*} [Field F] [DecidableEq F]
    (H R B Sstar : Finset F) (hSsub : Sstar ⊆ H) {r d₀ : ℕ} (hSeq : #Sstar = r)
    (q : ℕ → F[X]) (hdeg : ∀ m < 2 * r, (q m).natDegree ≤ d₀) (δ : F → F → F)
    (hpow : ∀ x ∈ R, ∀ m < 2 * r, powerSum H m (δ x) = (q m).eval x)
    (hgood : ∀ x ∈ R \ B, supportOn H (δ x) = Sstar) :
    ∃ f : F → F[X], (∀ b, (f b).natDegree ≤ d₀) ∧ (∀ b, b ∉ Sstar → f b = 0) ∧
      ∀ x ∈ R \ B, ∀ b ∈ H, δ x b = (f b).eval x := by
  let e : Fin r ≃ Sstar := finEquivOfCardEq Sstar hSeq
  let v : Fin r → F := fun j => (e j).val
  have hv : Function.Injective v := fun _ _ h => e.injective (Subtype.ext h)
  let f : F → F[X] := fun b =>
    if hb : b ∈ Sstar then
      ∑ m : Fin r, (vandermondeCols v)⁻¹ (e.symm ⟨b, hb⟩) m • q m.val
    else 0
  refine ⟨f, fun b => ?_, fun b hb => by simp [f, hb], fun x hx b hbH => ?_⟩
  · dsimp only [f]
    split_ifs with hb
    · exact natDegree_sum_le_of_forall_le _ _ fun m _ => by
        rw [smul_eq_C_mul]
        exact (natDegree_C_mul_le _ _).trans (hdeg m.val (by omega))
    · simp
  · have hsupp := hgood x hx
    dsimp only [f]
    split_ifs with hbS
    · have hsys : ∀ m : Fin r,
          ∑ j : Fin r, v j ^ m.val • δ x (v j) = (q m.val).eval x := fun m => by
        rw [sum_finEquivOfCardEq Sstar hSeq fun u => u ^ m.val • δ x u,
          ← powerSum_eq_sum_of_supportOn_subset hSsub (by rw [hsupp]),
          hpow x (Finset.mem_sdiff.mp hx).1 m.val (by omega)]
      have hinv := eq_sum_vandermondeCols_inv_smul hv (fun j => δ x (v j))
        (fun m => (q m.val).eval x) hsys (e.symm ⟨b, hbS⟩)
      have hvj : v (e.symm ⟨b, hbS⟩) = b := congrArg Subtype.val (e.apply_symm_apply ⟨b, hbS⟩)
      simpa only [hvj, eval_finsetSum, smul_eq_C_mul, eval_mul, eval_C, smul_eq_mul] using hinv
    · rw [eval_zero]
      exact by_contra fun hne' => hbS (hsupp ▸ Finset.mem_filter.mpr ⟨hbH, hne'⟩)

/-- A polynomial of degree strictly less than `#S` that vanishes on `S` is identically zero. -/
private theorem eq_zero_of_forall_eval_zero_of_natDegree_lt {F : Type*} [Field F]
    {S : Finset F} {f : F[X]} (hdeg : f.natDegree < #S) (hvan : ∀ x ∈ S, f.eval x = 0) :
    f = 0 := by
  classical
  by_contra hne
  have := (Finset.card_le_card fun x hx => Finset.mem_filter.mpr ⟨hx, hvan x hx⟩).trans
    (card_filter_eval_eq_zero_le S hne)
  omega

/-- The set `Sstar` of scalar roots of the annihilator `hankelAnnEval q r` has size `≤ r`. -/
private theorem card_annihilator_roots_le {F : Type*} [Field F] [DecidableEq F]
    (H : Finset F) {q : ℕ → F[X]} {r : ℕ} {x₀ : F}
    (hMx₀ : (hankelCofactor q r (Fin.last r)).eval x₀ ≠ 0) :
    #(H.filter fun b => hankelAnnEval q r b = 0) ≤ r := by
  let g := hankelAnnAt q r x₀
  have hg_ne : g ≠ 0 := fun h0 => hMx₀ <| (coeff_hankelAnnAt q r x₀ (Fin.last r)).symm.trans
    (by rw [show hankelAnnAt q r x₀ = 0 from h0, coeff_zero])
  exact (Finset.card_le_card fun b hb => Multiset.mem_toFinset.mpr <| (mem_roots hg_ne).mpr <| by
    rw [IsRoot.def, ← eval_hankelAnnEval_eq_eval_hankelAnnAt, (Finset.mem_filter.mp hb).2,
      eval_zero]).trans ((Multiset.toFinset_card_le _).trans
      ((card_roots' g).trans (natDegree_hankelAnnAt_le q r x₀)))

/-- Nonzero case (`r ≥ 1`) of univariate Hankel–Vandermonde support recovery, returning the tighter
exception bound `#B ≤ (#H + 1 - r) * (r * d₀)`. -/
private theorem hankel_support_recovery_pos {F : Type*} [Field F] [DecidableEq F]
    (H R : Finset F) {r d₀ : ℕ} (q : ℕ → F[X])
    (hdeg : ∀ m < 2 * r, (q m).natDegree ≤ d₀) (δ : F → F → F)
    (hsupp_le : ∀ x ∈ R, #(supportOn H (δ x)) ≤ r)
    (hr0 : ∃ x₀ ∈ R, #(supportOn H (δ x₀)) = r)
    (hpow : ∀ x ∈ R, ∀ m < 2 * r, powerSum H m (δ x) = (q m).eval x)
    (hR : (#H + 1) * (r * d₀) < #R) :
    ∃ (Sstar B : Finset F) (f : F → F[X]),
      Sstar ⊆ H ∧ #Sstar = r ∧ B ⊆ R ∧ #B ≤ (#H + 1 - r) * (r * d₀) ∧
      (∀ b, (f b).natDegree ≤ d₀) ∧ (∀ b, b ∉ Sstar → f b = 0) ∧
      ∀ x ∈ R \ B, supportOn H (δ x) = Sstar ∧ ∀ b ∈ H, δ x b = (f b).eval x := by
  obtain ⟨x₀, hx₀R, hx₀card⟩ := hr0
  let M : F[X] := hankelCofactor q r (Fin.last r)
  have heval_pow : ∀ x ∈ R, ∀ m < 2 * r,
      (q m).eval x = ∑ b ∈ supportOn H (δ x), b ^ m * δ x b := fun x hxR m hm => by
    simpa only [smul_eq_mul, hpow x hxR m hm] using
      powerSum_eq_sum_of_supportOn_subset (supportOn_subset H (δ x)) subset_rfl m
  have hM_eval (x : F) :
      M.eval x = (-1 : F) ^ r * (hankelSquare (fun m => (q m).eval x) r).det :=
    (map_hankelCofactor (evalRingHom x) q r (Fin.last r)).trans (hankelCofactor_last _ r)
  have hM_x0 : M.eval x₀ ≠ 0 := hM_eval x₀ ▸
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) <|
      det_hankelSquare_ne_zero_of_eq (supportOn H (δ x₀)) hx₀card (δ x₀)
        (fun _ hb => (Finset.mem_filter.mp hb).2) _ (heval_pow x₀ hx₀R)
  let Sstar : Finset F := H.filter fun b => hankelAnnEval q r b = 0
  have hSsub : Sstar ⊆ H := Finset.filter_subset _ _
  let B : Finset F := (R.filter fun x => M.eval x = 0) ∪
    (H \ Sstar).biUnion fun b => R.filter fun x => (hankelAnnEval q r b).eval x = 0
  have hBR : B ⊆ R := Finset.union_subset (Finset.filter_subset _ _)
    (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
  have hB_card : #B ≤ (#H + 1 - #Sstar) * (r * d₀) :=
    card_badSet_le H R Sstar hSsub q hdeg (fun h => hM_x0 (by rw [show M = 0 from h, eval_zero]))
      fun _ hb hz =>
        (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hb).1, hz⟩)
  have hcard_good : ∀ x ∈ R \ B, #(supportOn H (δ x)) = r := fun x hx => by
    obtain ⟨hxR, hxB⟩ := Finset.mem_sdiff.mp hx
    refine by_contra fun hne => hxB <| Finset.mem_union_left _ <| Finset.mem_filter.mpr ⟨hxR, ?_⟩
    rw [hM_eval x, det_hankelSquare_eq_zero_of_lt (supportOn H (δ x))
      (lt_of_le_of_ne (hsupp_le x hxR) hne) (δ x) _ (heval_pow x hxR), mul_zero]
  have hgood : ∀ x ∈ R \ B, supportOn H (δ x) = Sstar := fun x hx => by
    have hxR := (Finset.mem_sdiff.mp hx).1
    refine Finset.eq_of_subset_of_card_le (fun b hb => by_contra fun hbnot =>
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨b, Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hb).1, hbnot⟩,
          Finset.mem_filter.mpr ⟨hxR, eval_hankelAnnEval_eq_zero_of_mem_supp (hcard_good x hx)
            (fun _ hb' => (Finset.mem_filter.mp hb').2) (heval_pow x hxR) hb⟩⟩)))
      (hcard_good x hx ▸ card_annihilator_roots_le H hM_x0)
  obtain ⟨xg, hxg⟩ : (R \ B).Nonempty := Finset.card_pos.mp (by
    have := lt_of_le_of_lt (hB_card.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))) hR
    rw [Finset.card_sdiff_of_subset hBR]
    omega)
  have hS_eq : #Sstar = r := by rw [← hgood xg hxg, hcard_good xg hxg]
  obtain ⟨f, hfdeg, hfzero, hrec⟩ := recover_polys_on_support H R B Sstar hSsub hS_eq q hdeg δ
    hpow hgood
  exact ⟨Sstar, B, f, hSsub, hS_eq, hBR, hS_eq ▸ hB_card, hfdeg, hfzero,
    fun x hx => ⟨hgood x hx, hrec x hx⟩⟩

private theorem hankel_support_recovery_aux {F : Type*} [Field F] [DecidableEq F]
    (H R : Finset F) {s d₀ : ℕ} (q : ℕ → F[X])
    (hdeg : ∀ m < 2 * s, (q m).natDegree ≤ d₀) (δ : F → F → F)
    (hsupp : ∀ x ∈ R, #(supportOn H (δ x)) ≤ s)
    (hpow : ∀ x ∈ R, ∀ m < 2 * s, powerSum H m (δ x) = (q m).eval x)
    (hR : (#H + 1) * s * d₀ < #R) :
    ∃ (Sstar B : Finset F) (f : F → F[X]),
      Sstar ⊆ H ∧ #Sstar ≤ s ∧ B ⊆ R ∧
      #B ≤ (#H + 1 - #Sstar) * s * d₀ ∧ #B ≤ #H * s * d₀ ∧
      (∀ b, (f b).natDegree ≤ d₀) ∧ (∀ b, b ∉ Sstar → f b = 0) ∧
      ∀ x ∈ R \ B, supportOn H (δ x) = Sstar ∧ ∀ b ∈ H, δ x b = (f b).eval x := by
  obtain ⟨x₀, hx₀R, hx₀max⟩ := Finset.exists_max_image R (fun x => #(supportOn H (δ x)))
    (Finset.card_pos.mp (Nat.zero_lt_of_lt hR))
  set r := #(supportOn H (δ x₀))
  have hrs : r ≤ s := hsupp x₀ hx₀R
  by_cases hr0 : r = 0
  · refine ⟨∅, ∅, fun _ => 0, Finset.empty_subset _, Nat.zero_le _, Finset.empty_subset _,
      Nat.zero_le _, Nat.zero_le _, fun _ => by simp, fun _ _ => rfl, fun x hx => ?_⟩
    have hemp : supportOn H (δ x) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ((hx₀max x (Finset.mem_sdiff.mp hx).1).trans
        (by omega)))
    exact ⟨hemp, fun b hbH => by_contra fun hne =>
      Finset.notMem_empty b (hemp ▸ Finset.mem_filter.mpr ⟨hbH, by simpa using hne⟩)⟩
  · have hR' : (#H + 1) * (r * d₀) < #R := lt_of_le_of_lt
      ((mul_assoc (#H + 1) r d₀).symm ▸ Nat.mul_le_mul_right d₀ (Nat.mul_le_mul_left _ hrs)) hR
    obtain ⟨Sstar, B, f, hSsub, hSeq, hBR, hBcard, hfdeg, hfzero, hrec⟩ :=
      hankel_support_recovery_pos H R q (fun m hm => hdeg m (by omega)) δ
        (fun x hxR => hx₀max x hxR) ⟨x₀, hx₀R, rfl⟩
        (fun x hxR m hm => hpow x hxR m (by omega)) hR'
    have hB1 : #B ≤ (#H + 1 - #Sstar) * s * d₀ := hSeq ▸ hBcard.trans
      ((mul_assoc _ r d₀).symm ▸ Nat.mul_le_mul_right d₀ (Nat.mul_le_mul_left _ hrs))
    exact ⟨Sstar, B, f, hSsub, hSeq ▸ hrs, hBR, hB1,
      hB1.trans (Nat.mul_le_mul_right d₀ (Nat.mul_le_mul_right s (by omega))),
      hfdeg, hfzero, hrec⟩

/-- **Hankel–Vandermonde polynomial support recovery (`CT_106 L-004`)**: over any field `F`, given
a finite subset `H ⊆ F`, `s d₀ : ℕ`, a finite subset `R ⊆ F` with `#R > (#H + 1) * s * d₀`,
polynomials `q m ∈ F[X]` (`natDegree ≤ d₀`), and `s`-sparse vectors `δ r : F → F` satisfying
`∑ b ∈ H, b ^ m * δ r b = (q m).eval r` for all `m < 2 * s`, there exist `S* ⊆ H` (`#S* ≤ s`),
an exceptional set `B ⊆ R` with `#B ≤ (#H + 1 - #S*) * s * d₀ ≤ (#H + 1) * s * d₀`, and
polynomials `f b ∈ F[X]` (`natDegree ≤ d₀`, zero outside `S*`) recovering `supportOn H (δ r) = S*`
and `δ r b = (f b).eval r` for every `r ∈ R \ B`. -/
theorem hankel_support_recovery {F : Type*} [Field F] [DecidableEq F]
    (H R : Finset F) {s d₀ : ℕ} (q : ℕ → F[X])
    (hdeg : ∀ m < 2 * s, (q m).natDegree ≤ d₀) (δ : F → F → F)
    (hsupp : ∀ x ∈ R, #(supportOn H (δ x)) ≤ s)
    (hpow : ∀ x ∈ R, ∀ m < 2 * s, powerSum H m (δ x) = (q m).eval x)
    (hR : (#H + 1) * s * d₀ < #R) :
    ∃ (Sstar B : Finset F) (f : F → F[X]),
      Sstar ⊆ H ∧ #Sstar ≤ s ∧ B ⊆ R ∧ #B ≤ (#H + 1 - #Sstar) * s * d₀ ∧
      (∀ b, (f b).natDegree ≤ d₀) ∧ (∀ b, b ∉ Sstar → f b = 0) ∧
      ∀ x ∈ R \ B, supportOn H (δ x) = Sstar ∧ ∀ b ∈ H, δ x b = (f b).eval x := by
  obtain ⟨Sstar, B, f, hSsub, hSle, hBR, hB1, -, hfdeg, hfzero, hrec⟩ :=
    hankel_support_recovery_aux H R q hdeg δ hsupp hpow hR
  exact ⟨Sstar, B, f, hSsub, hSle, hBR, hB1, hfdeg, hfzero, hrec⟩

/-- **Univariate Hankel–Vandermonde polynomial lifting** (base case `t = 1` of `CT_106 L-006(b)`):
if `#R > (#A + 1) * s * d₀` with `1 ≤ s`, and every `r ∈ R` admits an `s`-sparse vector matching
`q m(r)` for all `m < 2 * s`, then there exists an `s`-sparse tuple of univariate polynomials
`f : F → F[X]` (`natDegree ≤ d₀`) lifting the identity `∑ u ∈ A, u ^ m • f u = q m` identically
in `F[X]` for all `m < 2 * s`. -/
theorem exists_sparse_poly_lift_of_card_gt {F : Type*} [Field F] [DecidableEq F]
    (A R : Finset F) {s d₀ : ℕ} (hs : 1 ≤ s) (q : ℕ → F[X])
    (hdeg : ∀ m < 2 * s, (q m).natDegree ≤ d₀) (δ : F → F → F)
    (hsupp : ∀ x ∈ R, #(supportOn A (δ x)) ≤ s)
    (hpow : ∀ x ∈ R, ∀ m < 2 * s, powerSum A m (δ x) = (q m).eval x)
    (hR : (#A + 1) * s * d₀ < #R) :
    ∃ f : F → F[X], #(supportOn A f) ≤ s ∧ (∀ u, (f u).natDegree ≤ d₀) ∧
      ∀ m < 2 * s, powerSum A m f = q m := by
  obtain ⟨Sstar, B, f, -, hSle, hBR, -, hBle, hfdeg, hfzero, hrec⟩ :=
    hankel_support_recovery_aux A R q hdeg δ hsupp hpow hR
  have hsub : supportOn A f ⊆ Sstar := fun u hu => by
    rw [supportOn, Finset.mem_filter] at hu
    exact by_contra fun hu' => hu.2 (hfzero u hu')
  refine ⟨f, (Finset.card_le_card hsub).trans hSle, hfdeg, fun m hm => sub_eq_zero.mp ?_⟩
  have hdiff_deg : (powerSum A m f - q m).natDegree ≤ d₀ :=
    (natDegree_sub_le _ _).trans (max_le (natDegree_sum_le_of_forall_le _ _ fun u _ => by
      rw [smul_eq_C_mul]
      exact (natDegree_C_mul_le _ _).trans (hfdeg u)) (hdeg m hm))
  have hRB_gt : d₀ < #(R \ B) := by
    rw [Finset.card_sdiff_of_subset hBR]
    have hsplit : #A * s * d₀ + s * d₀ = (#A + 1) * s * d₀ := by ring
    have := Nat.le_mul_of_pos_left d₀ hs
    omega
  refine eq_zero_of_forall_eval_zero_of_natDegree_lt
    (lt_of_le_of_lt hdiff_deg hRB_gt) fun x hx => ?_
  rw [eval_sub, sub_eq_zero, ← hpow x (Finset.mem_sdiff.mp hx).1 m hm]
  simp only [powerSum, eval_finsetSum, smul_eq_C_mul, eval_mul, eval_C, smul_eq_mul]
  exact Finset.sum_congr rfl fun u hu => by rw [(hrec x hx).2 u hu]

end Cslib.ForMathlib.Polynomial
