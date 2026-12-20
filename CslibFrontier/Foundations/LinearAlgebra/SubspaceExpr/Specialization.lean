/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Specializing a polynomial map of a subspace expression

The specialization estimate in the proof of [OpenAI2026HamiltonianPermanent, Lemma 9.4]: for a
polynomial matrix `B(t) = ∑_{j ≤ b} t^j B_j` and a subspace expression `T`, at `q > b` distinct
scalars `a_i`,
`∑ i, dim_* B(a_i) T ≥ (q - b) dim_* B(0) T`
(`Cslib.SubspaceExpr.DimCalculus.specialization`). Independent inputs from `T` are the
coefficients of a vector polynomial `p` of degree less than `q - b`; the values `B(a_i) p(a_i)` lie
in the direct sum of the `B(a_i) T`, and interpolation recovers the coefficients of `B p`, whose
first `q - b` coefficients are a block lower-triangular map with diagonal `B_0`
(`Cslib.SubspaceExpr.DimCalculus.dim_lower`). Hence all but finitely many scalars `a` lose at most
`η > 0` of `dim_* B(0) T` (`Cslib.SubspaceExpr.DimCalculus.finite_bad`).

## Main results

* `Cslib.SubspaceExpr.DimCalculus.dim_lower`.
* `Cslib.SubspaceExpr.DimCalculus.specialization`.
* `Cslib.SubspaceExpr.DimCalculus.finite_bad`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of
  Lemma 9.4][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Matrix Cslib.ForMathlib.Matrix

namespace Cslib.SubspaceExpr

variable {K J : Type*} [Field K]

namespace PPExpr

variable {e : Type*} [Fintype e]

/-- The direct sum of `n` copies of an expression. -/
@[expose, reducible] def pow (T : PPExpr K J e) (n : ℕ) : PPExpr K J (Σ _ : Fin n, e) :=
  dsum fun _ => T

omit [Fintype e] in
private theorem mem_eval_pow {M : Type*} [AddCommGroup M] [Module K M] (T : PPExpr K J e) (n : ℕ)
    (S : J → Submodule K M) (v : (Σ _ : Fin n, e) → M) :
    v ∈ (T.pow n).eval S ↔ ∀ l, (fun c => v ⟨l, c⟩) ∈ T.eval S :=
  mem_eval_dsum _ S v

end PPExpr

section LowerMatrix

variable {e m : Type*} [Fintype e] [Fintype m]

/-- The block lower-triangular matrix `L_{k l} = B_{k - l}` for `l ≤ k < n`: the first `n`
coefficients of `B(t) p(t)` from the first `n` coefficients of `p`. -/
@[expose] def lowerMat (B : ℕ → Matrix m e K) (n : ℕ) :
    Matrix (Σ _ : Fin n, m) (Σ _ : Fin n, e) K :=
  fun x y => if (y.1 : ℕ) ≤ x.1 then B (x.1 - y.1) x.2 y.2 else 0

section MatMapLower

variable {M : Type*} [AddCommGroup M] [Module K M]

omit [Fintype m] in
private theorem matMap_lowerMat (B : ℕ → Matrix m e K) {n : ℕ} (v :
    (Σ _ : Fin n, e) → M) (k : Fin n)
    (r : m) : matMap (lowerMat B n) v ⟨k, r⟩ =
      ∑ l : Fin n, if (l : ℕ) ≤ k then matMap (B (k - l)) (fun c => v ⟨l, c⟩) r else 0 := by
  rw [matMap_apply, Fintype.sum_sigma]
  refine sum_congr rfl fun l _ => ?_
  simp only [lowerMat]
  split_ifs <;> simp [matMap_apply]

end MatMapLower

end LowerMatrix

variable {e m : Type} [Fintype e] [Fintype m]

namespace DimCalculus

variable (D : DimCalculus K J) [DecidableEq e] [DecidableEq m]

/-- The coordinate `0` of a vector indexed by `Σ _ : Fin (n + 1), m`. -/
private def proj0 (n : ℕ) : Matrix m (Σ _ : Fin (n + 1), m) K :=
  fun r y => if y.1 = 0 ∧ y.2 = r then 1 else 0

/-- The shift `y ↦ y + 1` of the coordinates. -/
private def shiftMat (n : ℕ) : Matrix (Σ _ : Fin (n + 1), m) (Σ _ : Fin n, m) K :=
  fun x y => if x.1 = y.1.succ ∧ x.2 = y.2 then 1 else 0

/-- The left inverse of the shift. -/
private def unshiftMat (n : ℕ) : Matrix (Σ _ : Fin n, m) (Σ _ : Fin (n + 1), m) K :=
  fun y x => if x.1 = y.1.succ ∧ x.2 = y.2 then 1 else 0

private theorem unshift_mul_shift (n : ℕ) :
    unshiftMat (K := K) (m := m) n * shiftMat (K := K) (m := m) n = 1 := by
  ext x y
  obtain ⟨k, r⟩ := x
  obtain ⟨k', r'⟩ := y
  have h1 : ∀ b : Fin (n + 1), b ≠ k.succ →
      ∑ c : m, unshiftMat (K := K) n ⟨k, r⟩ ⟨b, c⟩ * shiftMat n ⟨b, c⟩ ⟨k', r'⟩ = 0 :=
    fun b hb => sum_eq_zero fun c _ => by simp [unshiftMat, hb]
  have h2 : ∀ c : m, c ≠ r →
      unshiftMat (K := K) n ⟨k, r⟩ ⟨k.succ, c⟩ * shiftMat n ⟨k.succ, c⟩ ⟨k', r'⟩ = 0 :=
    fun c hc => by simp [unshiftMat, hc]
  rw [Matrix.mul_apply, Fintype.sum_sigma, sum_eq_single k.succ (fun b _ hb => h1 b hb)
    (by simp), sum_eq_single r (fun c _ hc => h2 c hc) (by simp)]
  simp only [unshiftMat, shiftMat, and_self, ite_true, one_mul, Fin.succ_inj]
  by_cases hk : k = k'
  · subst hk
    by_cases hr : r = r'
    · subst hr; simp
    · simp [hr]
  · simp [hk]

section Maps

variable {M : Type*} [AddCommGroup M] [Module K M]

omit [DecidableEq e] in
private theorem matMap_proj0 {n : ℕ} (u : (Σ _ : Fin (n + 1), m) → M) (r : m) :
    matMap (proj0 (K := K) n) u r = u ⟨0, r⟩ := by
  rw [matMap_apply, Fintype.sum_sigma, sum_eq_single 0 (fun b _ hb => sum_eq_zero fun c _ => by
    simp [proj0, hb]) (by simp), sum_eq_single r (fun c _ hc => by simp [proj0, hc]) (by simp)]
  simp [proj0]

omit [DecidableEq e] in
private theorem matMap_shift_zero {n : ℕ} (u : (Σ _ : Fin n, m) → M) (r : m) :
    matMap (shiftMat (K := K) n) u ⟨0, r⟩ = 0 := by
  rw [matMap_apply]
  exact sum_eq_zero fun y _ => by simp [shiftMat, (Fin.succ_ne_zero y.1).symm]

omit [DecidableEq e] in
private theorem matMap_shift_succ {n : ℕ} (u : (Σ _ : Fin n, m) → M) (k : Fin n) (r : m) :
    matMap (shiftMat (K := K) n) u ⟨k.succ, r⟩ = u ⟨k, r⟩ := by
  rw [matMap_apply, Fintype.sum_sigma, sum_eq_single k (fun b _ hb => sum_eq_zero fun c _ => by
    simp [shiftMat, Fin.succ_inj, Ne.symm hb]) (by simp),
    sum_eq_single r (fun c _ hc => by simp [shiftMat, Ne.symm hc]) (by simp)]
  simp [shiftMat]

omit [Fintype m] [DecidableEq e] [DecidableEq m] in
private theorem matMap_lowerMat_zero (B : ℕ → Matrix m e K) {n : ℕ} (v : (Σ _ : Fin (n + 1), e) → M)
    (r : m) : matMap (lowerMat B (n + 1)) v ⟨0, r⟩ = matMap (B 0) (fun c => v ⟨0, c⟩) r := by
  rw [matMap_lowerMat, sum_eq_single 0 (fun b _ hb => by
    have : ¬ (b : ℕ) ≤ ((0 : Fin (n + 1)) : ℕ) := by
      simp only [Fin.val_zero, Nat.le_zero]; exact fun h => hb (Fin.ext h)
    rw [ite_eq_right fun h => absurd h this]) (by simp)]
  simp

omit [Fintype m] [DecidableEq e] [DecidableEq m] in
private theorem matMap_lowerMat_cons (B : ℕ → Matrix m e K) {n : ℕ} (v' : (Σ _ : Fin n, e) → M)
    (k : Fin n) (r : m) :
    matMap (lowerMat B (n + 1))
        (fun x => Fin.cases (motive := fun _ => M) 0 (fun l => v' ⟨l, x.2⟩) x.1) ⟨k.succ, r⟩ =
      matMap (lowerMat B n) v' ⟨k, r⟩ := by
  rw [matMap_lowerMat, matMap_lowerMat, Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, Fin.val_succ, Fin.val_zero, Nat.succ_sub_succ,
    add_le_add_iff_right]
  have h0 : matMap (B (k + 1 - 0)) (fun _ : e => (0 : M)) r = 0 := by
    simp [matMap_apply]
  simp only [zero_le, ite_true]
  rw [show (fun c : e => (0 : M)) = 0 from rfl, map_zero, Pi.zero_apply, zero_add]

end Maps

omit [DecidableEq e] [DecidableEq m] in
/-- **The block lower-triangular map** with diagonal blocks `B_0` on `n` copies of `T` has
dimension at least `n dim_* B_0 T`. -/
theorem dim_lower (B : ℕ → Matrix m e K) (T : PPExpr K J e) (n : ℕ) :
    n * D.dim (T.image (B 0)) ≤ D.dim ((T.pow n).image (lowerMat B n)) := by
  classical
  induction n with
  | zero => simpa using D.dim_nonneg _
  | succ n ih =>
    set X := (T.pow (n + 1)).image (lowerMat B (n + 1))
    have hk := D.dim_kernel (proj0 (K := K) (m := m) n) X
    have himg : D.dim (X.image (proj0 n)) = D.dim (T.image (B 0)) := by
      refine D.dim_eq_of_le (fun N _ _ S => ?_) (fun N _ _ S => ?_)
      · intro w hw
        rw [PPExpr.eval_image, PPExpr.eval_image] at hw
        rw [PPExpr.eval_image]
        obtain ⟨u, ⟨v, hv, rfl⟩, rfl⟩ := hw
        rw [SetLike.mem_coe, PPExpr.mem_eval_pow] at hv
        refine ⟨fun c => v ⟨0, c⟩, hv 0, ?_⟩
        funext r
        rw [matMap_proj0, matMap_lowerMat_zero]
      · intro w hw
        rw [PPExpr.eval_image] at hw
        rw [PPExpr.eval_image, PPExpr.eval_image]
        obtain ⟨x, hx, rfl⟩ := hw
        refine ⟨matMap (lowerMat B (n + 1))
          (fun y => Fin.cases (motive := fun _ => N) (x y.2) (fun _ => 0) y.1), ⟨_, ?_, rfl⟩, ?_⟩
        · rw [SetLike.mem_coe, PPExpr.mem_eval_pow]
          intro l
          refine Fin.cases ?_ (fun l => ?_) l
          · simpa using hx
          · exact (T.eval S).zero_mem
        · funext r
          rw [matMap_proj0, matMap_lowerMat_zero]
          rfl
    have hker : D.dim ((T.pow n).image (lowerMat B n)) ≤ D.dim (X.kerInf (proj0 n)) := by
      rw [← D.dim_image_of_leftInverse (unshift_mul_shift n) ((T.pow n).image (lowerMat B n))]
      apply D.dim_mono
      intro N _ _ S w hw
      rw [PPExpr.eval_image, PPExpr.eval_image] at hw
      obtain ⟨u, ⟨v', hv', rfl⟩, rfl⟩ := hw
      rw [SetLike.mem_coe] at hv'
      rw [PPExpr.eval_kerInf, PPExpr.eval_image]
      set v : (Σ _ : Fin (n + 1), e) → N :=
        fun x => Fin.cases (motive := fun _ => N) 0 (fun l => v' ⟨l, x.2⟩) x.1
      have hv : v ∈ (T.pow (n + 1)).eval S := by
        rw [PPExpr.mem_eval_pow] at hv' ⊢
        intro l
        refine Fin.cases ?_ (fun l => ?_) l
        · exact (T.eval S).zero_mem
        · simpa [v] using hv' l
      have heq : matMap (lowerMat B (n + 1)) v =
          matMap (shiftMat (K := K) (m := m) n) (matMap (lowerMat B n) v') := by
        funext ⟨k, r⟩
        refine Fin.cases ?_ (fun k => ?_) k
        · rw [matMap_shift_zero, matMap_lowerMat_zero]
          simp [v, matMap_apply]
        · rw [matMap_shift_succ]
          exact matMap_lowerMat_cons B v' k r
      refine Submodule.mem_inf.mpr ⟨⟨v, hv, heq⟩, ?_⟩
      rw [LinearMap.mem_ker]
      funext r
      rw [matMap_proj0, matMap_shift_zero]
      rfl
    push_cast
    linarith

/-! ### Interpolation -/

/-- The value `B(a) = ∑_{j ≤ b} a^j B_j` of a polynomial matrix. -/
@[expose] def evalPoly {e m : Type*} (B : ℕ → Matrix m e K) (b : ℕ) (a : K) : Matrix m e K :=
  ∑ j ∈ range (b + 1), a ^ j • B j

/-- The coefficients of `B(t) p(t)` of degree less than `q` from those of `p` of degree less than
`n`. -/
private def coefMat (B : ℕ → Matrix m e K) (q n : ℕ) :
    Matrix (Σ _ : Fin q, m) (Σ _ : Fin n, e) K :=
  fun x y => if (y.1 : ℕ) ≤ x.1 then B (x.1 - y.1) x.2 y.2 else 0

/-- The values `B(a_i) p(a_i)` from the coefficients of `p`. -/
private def valMat (B : ℕ → Matrix m e K) (b : ℕ) {q : ℕ} (a : Fin q → K) (n : ℕ) :
    Matrix (Σ _ : Fin q, m) (Σ _ : Fin n, e) K :=
  fun x y => a x.1 ^ (y.1 : ℕ) * evalPoly B b (a x.1) x.2 y.2

/-- The Vandermonde matrix acting on coefficient vectors. -/
private def vandMat {q : ℕ} (a : Fin q → K) : Matrix (Σ _ : Fin q, m) (Σ _ : Fin q, m) K :=
  fun x z => if x.2 = z.2 then a x.1 ^ (z.1 : ℕ) else 0

/-- Its inverse, from the inverse of the Vandermonde matrix. -/
private noncomputable def vandInv {q : ℕ} (a : Fin q → K) :
    Matrix (Σ _ : Fin q, m) (Σ _ : Fin q, m) K :=
  fun x z => if x.2 = z.2 then (Matrix.vandermonde a)⁻¹ x.1 z.1 else 0

omit [Fintype e] [DecidableEq e] in
private theorem vandInv_mul {q : ℕ} {a : Fin q → K} (ha : Function.Injective a) :
    vandInv (m := m) a * vandMat a = 1 := by
  have hV : (Matrix.vandermonde a)⁻¹ * Matrix.vandermonde a = 1 :=
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr ha))
  ext x y
  obtain ⟨k, r⟩ := x
  obtain ⟨k', r'⟩ := y
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  have hrow : ∀ i : Fin q, ∑ c : m, vandInv (m := m) a ⟨k, r⟩ ⟨i, c⟩ * vandMat a ⟨i, c⟩ ⟨k', r'⟩ =
      if r = r' then (Matrix.vandermonde a)⁻¹ k i * Matrix.vandermonde a i k' else 0 := by
    intro i
    rw [sum_eq_single r (fun c _ hc => by simp [vandInv, Ne.symm hc]) (by simp)]
    by_cases hr : r = r' <;> simp [vandInv, vandMat, hr, Matrix.vandermonde_apply]
  simp only [hrow]
  by_cases hr : r = r'
  · subst hr
    simp only [ite_true]
    rw [← Matrix.mul_apply, hV, Matrix.one_apply, Matrix.one_apply]
    by_cases hk : k = k' <;> simp [hk]
  · simp [hr]

omit [Fintype e] [Fintype m] [DecidableEq e] [DecidableEq m] in
private theorem sum_range_shift (a : K) (f : ℕ → K) {l b q : ℕ} (hl : l + b < q)
    (hf : ∀ j, b < j → f j = 0) :
    ∑ k ∈ range q, a ^ k * (if l ≤ k then f (k - l) else 0) =
      a ^ l * ∑ j ∈ range (b + 1), a ^ j * f j := by
  obtain ⟨t, rfl⟩ : ∃ t, q = l + (b + 1) + t := ⟨q - (l + (b + 1)), by omega⟩
  rw [sum_range_add, sum_range_add, sum_eq_zero (fun k hk => by
    rw [mem_range] at hk; rw [ite_eq_right fun h => absurd h (by omega), mul_zero])]
  rw [sum_eq_zero (s := range t) (fun j _ => by
    rw [ite_eq_left (by omega), hf _ (by omega), mul_zero])]
  simp only [zero_add, add_zero, le_add_iff_nonneg_right, zero_le, ite_true,
    Nat.add_sub_cancel_left, mul_sum]
  exact sum_congr rfl fun j _ => by ring

omit [Fintype e] [DecidableEq e] in
/-- **Interpolation**: the values are the Vandermonde image of the coefficients. -/
private theorem vandMat_mul_coefMat (B : ℕ → Matrix m e K) {b q : ℕ} (hB : ∀ j, b < j → B j = 0)
    (a : Fin q → K) (hbq : b < q) :
    vandMat a * coefMat B q (q - b) = valMat B b a (q - b) := by
  ext x y
  obtain ⟨i, r⟩ := x
  obtain ⟨l, c⟩ := y
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  have hrow : ∀ k : Fin q, ∑ r' : m, vandMat (m := m) a ⟨i, r⟩ ⟨k, r'⟩ *
      coefMat B q (q - b) ⟨k, r'⟩ ⟨l, c⟩ =
      a i ^ (k : ℕ) * (if (l : ℕ) ≤ k then B (k - l) r c else 0) := by
    intro k
    rw [sum_eq_single r (fun r' _ hr' => by simp [vandMat, Ne.symm hr']) (by simp)]
    simp [vandMat, coefMat]
  simp only [hrow]
  have hl : (l : ℕ) + b < q := by have := l.isLt; omega
  rw [Fin.sum_univ_eq_sum_range (fun k => a i ^ k * (if (l : ℕ) ≤ k then B (k - l) r c else 0)) q,
    sum_range_shift (a i) (fun j => B j r c) hl (fun j hj => by rw [hB j hj]; rfl)]
  simp only [valMat, evalPoly, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

omit [DecidableEq e] [DecidableEq m] in
/-- **The specialization estimate** [OpenAI2026HamiltonianPermanent, proof of Lemma 9.4]: for a
polynomial matrix of degree at most `b` and `q > b` distinct scalars,
`∑ i, dim_* B(a_i) T ≥ (q - b) dim_* B(0) T`. -/
private theorem specialization_of_support (B : ℕ → Matrix m e K) {b q : ℕ}
    (hB : ∀ j, b < j → B j = 0)
    (T : PPExpr K J e) (hbq : b < q) {a : Fin q → K} (ha : Function.Injective a) :
    ((q - b : ℕ) : ℝ) * D.dim (T.image (B 0)) ≤
      ∑ i, D.dim (T.image (evalPoly B b (a i))) := by
  classical
  set n := q - b
  have h1 := D.dim_lower B T n
  -- The first `n` coefficients.
  set Pr : Matrix (Σ _ : Fin n, m) (Σ _ : Fin q, m) K :=
    fun x z => if (x.1 : ℕ) = z.1 ∧ x.2 = z.2 then 1 else 0
  have hPr : Pr * coefMat B q n = lowerMat B n := by
    ext x y
    obtain ⟨k, r⟩ := x
    obtain ⟨l, c⟩ := y
    rw [Matrix.mul_apply, Fintype.sum_sigma,
      sum_eq_single ⟨k, by omega⟩ (fun k' _ hk' => sum_eq_zero fun r' _ => by
        simp only [Pr]
        rw [ite_eq_right fun h => absurd (Fin.ext h.1.symm) hk', zero_mul]) (by simp),
      sum_eq_single r (fun r' _ hr' => by simp [Pr, Ne.symm hr']) (by simp)]
    simp [Pr, coefMat, lowerMat]
  have h2 : D.dim ((T.pow n).image (lowerMat B n)) ≤ D.dim ((T.pow n).image (coefMat B q n)) := by
    rw [← hPr, D.dim_image_mul]
    exact D.dim_image_le _ _
  have hV := vandMat_mul_coefMat B hB a hbq
  have h3 : D.dim ((T.pow n).image (coefMat B q n)) ≤
      D.dim ((T.pow n).image (valMat B b a n)) := by
    have : coefMat B q n = vandInv (m := m) a * valMat B b a n := by
      rw [← hV, ← Matrix.mul_assoc, vandInv_mul ha, Matrix.one_mul]
    rw [this, D.dim_image_mul]
    exact D.dim_image_le _ _
  have h4 : D.dim ((T.pow n).image (valMat B b a n)) ≤
      D.dim (PPExpr.dsum fun i : Fin q => T.image (evalPoly B b (a i))) := by
    apply D.dim_mono
    intro N _ _ S w hw
    rw [PPExpr.eval_image] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    rw [SetLike.mem_coe, PPExpr.mem_eval_pow] at hv
    rw [PPExpr.mem_eval_dsum]
    intro i
    rw [PPExpr.eval_image]
    refine ⟨∑ l : Fin n, a i ^ (l : ℕ) • fun c => v ⟨l, c⟩,
      Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hv l), ?_⟩
    funext r
    simp only [matMap_apply, valMat, Fintype.sum_sigma, Finset.sum_apply, Pi.smul_apply,
      smul_sum, mul_smul]
    rw [sum_comm]
    exact sum_congr rfl fun c _ => sum_congr rfl fun l _ => by rw [smul_comm]
  rw [D.dim_dsum] at h4
  linarith

omit [DecidableEq e] [DecidableEq m] in
/-- Equation (9.6) in [OpenAI2026HamiltonianPermanent, proof of Lemma 9.4].
Only the coefficients through degree `b` enter the evaluation. -/
theorem specialization (B : ℕ → Matrix m e K) (b : ℕ) {q : ℕ}
    (T : PPExpr K J e) {a : Fin q → K} (ha : Function.Injective a) :
    ((q - b : ℕ) : ℝ) * D.dim (T.image (B 0)) ≤
      ∑ i, D.dim (T.image (evalPoly B b (a i))) := by
  by_cases h : b < q
  · let C (j : ℕ) := if j ≤ b then B j else 0
    have hev (x : K) : evalPoly C b x = evalPoly B b x := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [C, ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    have hc : ∀ j, b < j → C j = 0 := fun j hj => ite_eq_right (not_le.mpr hj)
    simpa only [hev, show C 0 = B 0 from ite_eq_left (Nat.zero_le _)] using
      D.specialization_of_support C hc T h ha
  · rw [Nat.sub_eq_zero_of_le (not_lt.mp h), Nat.cast_zero, zero_mul]
    exact sum_nonneg fun _ _ => D.dim_nonneg _

omit [DecidableEq e] [DecidableEq m] in
/-- **All but finitely many specializations lose little** [OpenAI2026HamiltonianPermanent, proof
of Lemma 9.4]: for `η > 0`, only finitely many scalars `a` have
`dim_* B(a) T < dim_* B(0) T - η`. -/
theorem finite_bad (B : ℕ → Matrix m e K) (b : ℕ)
    (T : PPExpr K J e) {η : ℝ} (hη : 0 < η) :
    {a : K | D.dim (T.image (evalPoly B b a)) < D.dim (T.image (B 0)) - η}.Finite := by
  by_contra hinf
  set R := D.dim (T.image (B 0))
  have hR : 0 ≤ R := D.dim_nonneg _
  set q := b + ⌈b * R / η⌉₊ + 1
  have hbq : b < q := by omega
  let f := (Set.not_finite.mp hinf).natEmbedding
  set a : Fin q → K := fun i => (f i : K)
  have ha : Function.Injective a := fun i j h =>
    Fin.ext (f.injective (Subtype.ext h))
  have hbad : ∀ i, D.dim (T.image (evalPoly B b (a i))) < R - η := fun i => (f i).property
  have hspec := D.specialization B b T ha
  have hsum : ∑ i, D.dim (T.image (evalPoly B b (a i))) < ∑ _i : Fin q, (R - η) :=
    sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, mem_univ _⟩ fun i _ => hbad i
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hcast : ((q - b : ℕ) : ℝ) = (q : ℝ) - b := by push_cast [Nat.cast_sub hbq.le]; ring
  rw [hcast] at hspec
  have hceil : b * R / η ≤ (⌈b * R / η⌉₊ : ℝ) := Nat.le_ceil _
  have hq : (q : ℝ) = b + ⌈b * R / η⌉₊ + 1 := by push_cast [q]; ring
  have : (b : ℝ) * R < q * η := by
    rw [div_le_iff₀ hη] at hceil
    rw [hq]
    nlinarith
  nlinarith

end DimCalculus

end Cslib.SubspaceExpr
