/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
import CslibFrontier.Foundations.Analysis.Normed.Ring.PowSub
import CslibFrontier.Foundations.Analysis.Normed.VolumetricPacking
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Operator-norm packing of the unitary group modulo global phase

Equip `Matrix (Fin n → Bool) (Fin n → Bool) ℂ` with the `ℓ²` operator norm
`Matrix.Norms.L2Operator`. The real subspace of traceless Hermitian matrices has real dimension
`4 ^ n - 1` (`2 ^ (2 * n) - 1`). On the closed operator-norm ball of radius `1 / 10` in this
subspace, the exponential map `H ↦ NormedSpace.exp (Complex.I • H)` lands in `Gate n` and
satisfies the global-phase-invariant lower Lipschitz bound
`(1 / 4) * ‖H₁ - H₂‖ ≤ ‖exp (i H₁) - w • exp (i H₂)‖` for every complex scalar `w : ℂ` (in
particular for every unit global phase `w ∈ S¹`).

Combining this chart with the volumetric packing lower bound in
`CslibFrontier/Foundations/Analysis/Normed/VolumetricPacking.lean` yields an explicit finite set of
at least `(1 / (40 * ε)) ^ (4 ^ n - 1)` unitaries in `Gate n` pairwise separated by strictly more
than `ε` in operator norm modulo arbitrary scalar multiples.

## Main results

* `Cslib.Quantum.exp_I_smul_mem_unitaryGroup`: `NormedSpace.exp (Complex.I • H)` is unitary for
  every Hermitian matrix `H`.
* `Cslib.Quantum.exists_unitary_packing`: explicit finite packing of `(1 / (40 * ε)) ^ (4 ^ n - 1)`
  unitaries in `Gate n` pairwise strictly `> ε` apart in `Matrix.Norms.L2Operator` modulo every
  complex scalar `w : ℂ` (hence modulo every global phase `z ∈ S¹`).
-/

public section

namespace Cslib.Quantum

open Matrix Finset
open scoped Matrix.Norms.L2Operator

section UnitaryExponential

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For every Hermitian matrix `H`, `NormedSpace.exp (Complex.I • H)` lies in the unitary group. -/
theorem exp_I_smul_mem_unitaryGroup {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    NormedSpace.exp (Complex.I • H) ∈ unitaryGroup ι ℂ := by
  have hstar : star (Complex.I • H) = -(Complex.I • H) := by
    rw [star_smul, Complex.star_def, Complex.conj_I, neg_smul, star_eq_conjTranspose, hH.eq]
  have hcomm : Commute (Complex.I • H) (-(Complex.I • H)) := Commute.neg_right (Commute.refl _)
  rw [mem_unitaryGroup_iff, NormedSpace.star_exp, hstar, ← Matrix.exp_add_of_commute _ _ hcomm,
    add_neg_cancel, NormedSpace.exp_zero]

private theorem norm_trace_le_card_mul_norm (M : Matrix ι ι ℂ) :
    ‖M.trace‖ ≤ (Fintype.card ι : ℝ) * ‖M‖ := by
  have hdiag (i : ι) : ‖M i i‖ ≤ ‖M‖ := by
    have hv : (Matrix.toEuclideanCLM (𝕜 := ℂ) M (ket i)).ofLp i = M i i := by
      change (M *ᵥ (ket i).ofLp) i = M i i
      simp only [mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
        ↓reduceIte]
    calc ‖M i i‖
        = ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) M (ket i)).ofLp i‖ := by rw [hv]
      _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M (ket i)‖ := PiLp.norm_apply_le _ i
      _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖ * ‖ket i‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖M‖ := by rw [norm_ket, mul_one]; rfl
  calc ‖M.trace‖
      = ‖∑ i : ι, M i i‖ := rfl
    _ ≤ ∑ i : ι, ‖M i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, ‖M‖ := Finset.sum_le_sum fun i _ => hdiag i
    _ = (Fintype.card ι : ℝ) * ‖M‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem two_mul_two_pow_le_factorial_add_two (k : ℕ) :
    2 * 2 ^ k ≤ (k + 2).factorial := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.pow_succ, ← mul_assoc, mul_comm (2 * 2 ^ k) 2]
    have hstep : (k + 1 + 2).factorial = (k + 3) * (k + 2).factorial := Nat.factorial_succ (k + 2)
    rw [hstep]
    exact Nat.mul_le_mul (by omega) ih

private theorem two_pow_le_factorial_succ (k : ℕ) :
    2 ^ k ≤ (k + 1).factorial := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.pow_succ, mul_comm (2 ^ k) 2]
    have hstep : (k + 1 + 1).factorial = (k + 2) * (k + 1).factorial := Nat.factorial_succ (k + 1)
    rw [hstep]
    exact Nat.mul_le_mul (by omega) ih

private theorem norm_pow_sub_pow_le {A B : Matrix ι ι ℂ} {R : ℝ}
    (hA : ‖A‖ ≤ R) (hB : ‖B‖ ≤ R) (m : ℕ) :
    ‖A ^ (m + 1) - B ^ (m + 1)‖ ≤ ((m + 1 : ℕ) : ℝ) * R ^ m * ‖A - B‖ := by
  have hR : 0 ≤ R := (norm_nonneg A).trans hA
  rcases hR.eq_or_lt with rfl | hRpos
  · have hA0 : A = 0 := norm_le_zero_iff.1 hA
    have hB0 : B = 0 := norm_le_zero_iff.1 hB
    rw [hA0, hB0, sub_self, norm_zero]
    positivity
  let A' : Matrix ι ι ℂ := (R⁻¹ : ℝ) • A
  let B' : Matrix ι ι ℂ := (R⁻¹ : ℝ) • B
  have hA' : ‖A'‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hRpos)]
    exact (inv_mul_le_iff₀ hRpos).2 (by simpa only [mul_one] using hA)
  have hB' : ‖B'‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hRpos)]
    exact (inv_mul_le_iff₀ hRpos).2 (by simpa only [mul_one] using hB)
  have hpow := norm_pow_sub_pow_le_of_norm_le_one hA' hB' (m + 1)
  have hscale_lhs :
      A' ^ (m + 1) - B' ^ (m + 1) = (R⁻¹ ^ (m + 1) : ℝ) • (A ^ (m + 1) - B ^ (m + 1)) := by
    simp only [A', B', smul_pow, smul_sub]
  have hscale_rhs : A' - B' = (R⁻¹ : ℝ) • (A - B) := by simp only [A', B', smul_sub]
  rw [hscale_lhs, hscale_rhs, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (pow_pos (inv_pos.2 hRpos) _), abs_of_pos (inv_pos.2 hRpos)] at hpow
  have hmul := mul_le_mul_of_nonneg_left hpow (pow_nonneg hRpos.le (m + 1))
  have hL : R ^ (m + 1) * (R⁻¹ ^ (m + 1) * ‖A ^ (m + 1) - B ^ (m + 1)‖) =
      ‖A ^ (m + 1) - B ^ (m + 1)‖ := by
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hRpos.ne', one_pow, one_mul]
  have hR' : R ^ (m + 1) * (((m + 1 : ℕ) : ℝ) * (R⁻¹ * ‖A - B‖)) =
      ((m + 1 : ℕ) : ℝ) * R ^ m * ‖A - B‖ := by
    rw [pow_succ]
    field_simp [hRpos.ne']
  rw [hL, hR'] at hmul
  exact hmul

private theorem summable_exp_term (A : Matrix ι ι ℂ) :
    Summable fun n : ℕ => ((n.factorial : ℂ)⁻¹) • A ^ n := by
  have hbound : ∀ n : ℕ, ‖((n.factorial : ℂ)⁻¹) • A ^ n‖ ≤ ‖A‖ ^ n / n.factorial := by
    intro n
    rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_mul]
      exact Cslib.ForMathlib.Matrix.l2_opNorm_le_one_of_mem_unitaryGroup (one_mem _)
    · exact mul_le_mul_of_nonneg_left (norm_pow_le' A hn) (by positivity)
  exact Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖A‖) hbound

private theorem exp_sub_one_sub_eq_tsum (A : Matrix ι ι ℂ) :
    NormedSpace.exp A - 1 - A = ∑' k : ℕ, (((k + 2).factorial : ℂ)⁻¹) • A ^ (k + 2) := by
  have hs := summable_exp_term A
  have hexp : NormedSpace.exp A = ∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • A ^ n := by
    rw [NormedSpace.exp_eq_tsum ℂ]
  have hsplit := hs.sum_add_tsum_nat_add 2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hsplit
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, Nat.factorial_one,
    pow_one] at hsplit
  rw [hexp, ← hsplit]
  abel

private theorem norm_exp_sub_one_sub_le {A : Matrix ι ι ℂ} (hA : ‖A‖ ≤ 1) :
    ‖NormedSpace.exp A - 1 - A‖ ≤ ‖A‖ ^ 2 := by
  rw [exp_sub_one_sub_eq_tsum]
  have hterm (k : ℕ) :
      ‖(((k + 2).factorial : ℂ)⁻¹) • A ^ (k + 2)‖ ≤ ‖A‖ ^ 2 * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) := by
    have hfac : (2 * 2 ^ k : ℝ) ≤ ((k + 2).factorial : ℝ) := by
      exact_mod_cast two_mul_two_pow_le_factorial_add_two k
    have hfac_inv : (((k + 2).factorial : ℝ))⁻¹ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
      have h1 : (2 * 2 ^ k : ℝ)⁻¹ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
        rw [one_div, mul_inv, inv_pow]
      rw [← h1]
      exact inv_anti₀ (by positivity) hfac
    have hpow : ‖A ^ (k + 2)‖ ≤ ‖A‖ ^ 2 := by
      calc ‖A ^ (k + 2)‖
          ≤ ‖A‖ ^ (k + 2) := norm_pow_le' A (by omega)
        _ = ‖A‖ ^ 2 * ‖A‖ ^ k := by rw [add_comm, pow_add]
        _ ≤ ‖A‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hA) (sq_nonneg _)
        _ = ‖A‖ ^ 2 := mul_one _
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    calc (((k + 2).factorial : ℝ))⁻¹ * ‖A ^ (k + 2)‖
        ≤ ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) * ‖A‖ ^ 2 :=
          mul_le_mul hfac_inv hpow (norm_nonneg _) (by positivity)
      _ = ‖A‖ ^ 2 * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) := mul_comm _ _
  have hgeom : Summable fun k : ℕ => ‖A‖ ^ 2 * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _).mul_left _
  have hsum_val : ∑' k : ℕ, ‖A‖ ^ 2 * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) = ‖A‖ ^ 2 := by
    rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  have hnorm_sum : Summable fun k : ℕ => ‖(((k + 2).factorial : ℂ)⁻¹) • A ^ (k + 2)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hgeom
  exact (norm_tsum_le_tsum_norm hnorm_sum).trans
    ((Summable.tsum_le_tsum hterm hnorm_sum hgeom).trans_eq hsum_val)

private theorem norm_exp_sub_exp_sub_le {A B : Matrix ι ι ℂ} {R : ℝ}
    (hR : R ≤ 1 / 2) (hA : ‖A‖ ≤ R) (hB : ‖B‖ ≤ R) :
    ‖(NormedSpace.exp A - NormedSpace.exp B) - (A - B)‖ ≤ 2 * R * ‖A - B‖ := by
  have hR0 : 0 ≤ R := (norm_nonneg A).trans hA
  have hdiff : (NormedSpace.exp A - NormedSpace.exp B) - (A - B) =
      (NormedSpace.exp A - 1 - A) - (NormedSpace.exp B - 1 - B) := by abel
  rw [hdiff, exp_sub_one_sub_eq_tsum A, exp_sub_one_sub_eq_tsum B]
  have hsA : Summable fun k : ℕ => (((k + 2).factorial : ℂ)⁻¹) • A ^ (k + 2) :=
    (summable_exp_term A).comp_injective (add_left_injective 2)
  have hsB : Summable fun k : ℕ => (((k + 2).factorial : ℂ)⁻¹) • B ^ (k + 2) :=
    (summable_exp_term B).comp_injective (add_left_injective 2)
  rw [← hsA.tsum_sub hsB]
  have hterm (k : ℕ) :
      ‖(((k + 2).factorial : ℂ)⁻¹) • A ^ (k + 2) - (((k + 2).factorial : ℂ)⁻¹) • B ^ (k + 2)‖ ≤
        (R * ‖A - B‖) * (1 / 2 : ℝ) ^ k := by
    rw [← smul_sub, norm_smul, norm_inv, Complex.norm_natCast]
    have hp := norm_pow_sub_pow_le hA hB (k + 1)
    have hfac : ((k + 2).factorial : ℝ) = ((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ (k + 1)
    have hcancel :
        (((k + 2).factorial : ℝ))⁻¹ * ((k + 2 : ℕ) : ℝ) = (((k + 1).factorial : ℝ))⁻¹ := by
      rw [hfac, mul_inv, mul_comm (((k + 2 : ℕ) : ℝ))⁻¹, mul_assoc,
        inv_mul_cancel₀ (by positivity : ((k + 2 : ℕ) : ℝ) ≠ 0), mul_one]
    have h2pow : (((k + 1).factorial : ℝ))⁻¹ ≤ (1 / 2 : ℝ) ^ k := by
      have h1 : (2 ^ k : ℝ)⁻¹ = (1 / 2 : ℝ) ^ k := by rw [one_div, inv_pow]
      rw [← h1]
      exact inv_anti₀ (by positivity) (by exact_mod_cast two_pow_le_factorial_succ k)
    have hRpow : R ^ (k + 1) ≤ R := by
      rw [pow_succ']
      exact mul_le_of_le_one_right hR0 (pow_le_one₀ hR0 (by linarith))
    calc (((k + 2).factorial : ℝ))⁻¹ * ‖A ^ (k + 2) - B ^ (k + 2)‖
        ≤ (((k + 2).factorial : ℝ))⁻¹ * (((k + 2 : ℕ) : ℝ) * R ^ (k + 1) * ‖A - B‖) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
      _ = (((k + 1).factorial : ℝ))⁻¹ * (R ^ (k + 1) * ‖A - B‖) := by
          rw [← mul_assoc, ← mul_assoc, hcancel, mul_assoc]
      _ ≤ (1 / 2 : ℝ) ^ k * (R * ‖A - B‖) :=
          mul_le_mul h2pow (mul_le_mul_of_nonneg_right hRpow (norm_nonneg _)) (by positivity)
            (by positivity)
      _ = (R * ‖A - B‖) * (1 / 2 : ℝ) ^ k := mul_comm _ _
  have hgeom : Summable fun k : ℕ => (R * ‖A - B‖) * (1 / 2 : ℝ) ^ k :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsum_val : ∑' k : ℕ, (R * ‖A - B‖) * (1 / 2 : ℝ) ^ k = 2 * R * ‖A - B‖ := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  have hnorm_sum : Summable fun k : ℕ =>
      ‖(((k + 2).factorial : ℂ)⁻¹) • A ^ (k + 2) - (((k + 2).factorial : ℂ)⁻¹) • B ^ (k + 2)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hgeom
  exact (norm_tsum_le_tsum_norm hnorm_sum).trans
    ((Summable.tsum_le_tsum hterm hnorm_sum hgeom).trans_eq hsum_val)

private theorem norm_exp_I_smul_sub_smul_ge [Nonempty ι] {H₁ H₂ : Matrix ι ι ℂ}
    (hH₂ : H₂.IsHermitian)
    (htr₁ : H₁.trace = 0) (htr₂ : H₂.trace = 0)
    (h1 : ‖H₁‖ ≤ 1 / 10) (h2 : ‖H₂‖ ≤ 1 / 10) (w : ℂ) :
    (1 / 4 : ℝ) * ‖H₁ - H₂‖ ≤
      ‖NormedSpace.exp (Complex.I • H₁) - w • NormedSpace.exp (Complex.I • H₂)‖ := by
  set A₁ : Matrix ι ι ℂ := Complex.I • H₁
  set A₂ : Matrix ι ι ℂ := Complex.I • H₂
  set U₁ : Matrix ι ι ℂ := NormedSpace.exp A₁
  set U₂ : Matrix ι ι ℂ := NormedSpace.exp A₂
  set E₁ : Matrix ι ι ℂ := U₁ - 1 - A₁
  set E₂ : Matrix ι ι ℂ := U₂ - 1 - A₂
  have hA₁ : ‖A₁‖ ≤ 1 / 10 := by
    simpa only [A₁, norm_smul, Complex.norm_I, one_mul] using h1
  have hA₂ : ‖A₂‖ ≤ 1 / 10 := by
    simpa only [A₂, norm_smul, Complex.norm_I, one_mul] using h2
  have hA_diff : ‖A₁ - A₂‖ = ‖H₁ - H₂‖ := by
    rw [← smul_sub, norm_smul, Complex.norm_I, one_mul]
  have hE₂ : ‖E₂‖ ≤ 1 / 100 := by
    have h := norm_exp_sub_one_sub_le (hA₂.trans (by norm_num))
    nlinarith [norm_nonneg A₂]
  have hEdiff : ‖E₁ - E₂‖ ≤ (1 / 5 : ℝ) * ‖H₁ - H₂‖ := by
    have heq : E₁ - E₂ = (U₁ - U₂) - (A₁ - A₂) := by simp only [E₁, E₂]; abel
    rw [heq]
    have h := norm_exp_sub_exp_sub_le (R := 1 / 10) (by norm_num) hA₁ hA₂
    rw [hA_diff] at h
    linarith
  have hU₂_norm : ‖U₂‖ ≤ 1 :=
    Cslib.ForMathlib.Matrix.l2_opNorm_le_one_of_mem_unitaryGroup (exp_I_smul_mem_unitaryGroup hH₂)
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have htr_eq : (U₁ - w • U₂).trace =
      (1 - w) * (Fintype.card ι : ℂ) + (E₁ - E₂).trace + (1 - w) * E₂.trace := by
    have hdecomp : U₁ - w • U₂ =
        (1 - w) • (1 : Matrix ι ι ℂ) + (A₁ - w • A₂) + (E₁ - E₂) + (1 - w) • E₂ := by
      simp only [E₁, E₂]
      module
    rw [hdecomp, trace_add, trace_add, trace_add, trace_smul, trace_one, trace_smul, trace_sub,
      trace_smul, trace_smul, trace_smul, htr₁, htr₂]
    simp only [smul_eq_mul, mul_zero, sub_zero, add_zero]
  have h1w : (99 / 100 : ℝ) * ‖(1 : ℂ) - w‖ ≤ ‖U₁ - w • U₂‖ + (1 / 5 : ℝ) * ‖H₁ - H₂‖ := by
    have hnorm_card : ‖(1 - w) * (Fintype.card ι : ℂ)‖ =
        (Fintype.card ι : ℝ) * ‖(1 : ℂ) - w‖ := by
      rw [norm_mul, Complex.norm_natCast, mul_comm]
    have hstep : (1 - w) * (Fintype.card ι : ℂ) =
        (U₁ - w • U₂).trace - (E₁ - E₂).trace - (1 - w) * E₂.trace := by
      rw [htr_eq]; ring
    have htri : (Fintype.card ι : ℝ) * ‖(1 : ℂ) - w‖ ≤
        ‖(U₁ - w • U₂).trace‖ + ‖(E₁ - E₂).trace‖ + ‖(1 : ℂ) - w‖ * ‖E₂.trace‖ := by
      rw [← hnorm_card, hstep]
      calc ‖(U₁ - w • U₂).trace - (E₁ - E₂).trace - (1 - w) * E₂.trace‖
          ≤ ‖(U₁ - w • U₂).trace - (E₁ - E₂).trace‖ + ‖(1 - w) * E₂.trace‖ := norm_sub_le _ _
        _ ≤ (‖(U₁ - w • U₂).trace‖ + ‖(E₁ - E₂).trace‖) + ‖(1 : ℂ) - w‖ * ‖E₂.trace‖ := by
            rw [norm_mul]
            exact add_le_add (norm_sub_le _ _) le_rfl
    have htrU := norm_trace_le_card_mul_norm (U₁ - w • U₂)
    have htrEd := norm_trace_le_card_mul_norm (E₁ - E₂)
    have htrE₂ := norm_trace_le_card_mul_norm E₂
    have htrE₂_bound : ‖(1 : ℂ) - w‖ * ‖E₂.trace‖ ≤
        ‖(1 : ℂ) - w‖ * ((Fintype.card ι : ℝ) * (1 / 100)) :=
      mul_le_mul_of_nonneg_left (htrE₂.trans (mul_le_mul_of_nonneg_left hE₂ hcard_pos.le))
        (norm_nonneg _)
    have hprod : (Fintype.card ι : ℝ) * ((99 / 100 : ℝ) * ‖(1 : ℂ) - w‖) ≤
        (Fintype.card ι : ℝ) * (‖U₁ - w • U₂‖ + (1 / 5 : ℝ) * ‖H₁ - H₂‖) := by
      nlinarith [norm_nonneg ((1 : ℂ) - w)]
    exact le_of_mul_le_mul_left hprod hcard_pos
  have hH_le : ‖H₁ - H₂‖ ≤ ‖U₁ - w • U₂‖ + ‖(1 : ℂ) - w‖ + ‖E₁ - E₂‖ := by
    have hdecomp : A₁ - A₂ = (U₁ - w • U₂) - (1 - w) • U₂ - (E₁ - E₂) := by
      simp only [E₁, E₂, sub_smul, one_smul]
      abel
    rw [← hA_diff, hdecomp]
    calc ‖(U₁ - w • U₂) - (1 - w) • U₂ - (E₁ - E₂)‖
        ≤ ‖(U₁ - w • U₂) - (1 - w) • U₂‖ + ‖E₁ - E₂‖ := norm_sub_le _ _
      _ ≤ (‖U₁ - w • U₂‖ + ‖(1 - w) • U₂‖) + ‖E₁ - E₂‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ ‖U₁ - w • U₂‖ + ‖(1 : ℂ) - w‖ + ‖E₁ - E₂‖ := by
          rw [norm_smul]
          have : ‖(1 : ℂ) - w‖ * ‖U₂‖ ≤ ‖(1 : ℂ) - w‖ :=
            mul_le_of_le_one_right (norm_nonneg _) hU₂_norm
          linarith
  linarith [norm_nonneg (H₁ - H₂)]

end UnitaryExponential

section TracelessHermitianSpace

variable (ι : Type*) [Fintype ι]

/-- Real subspace of Hermitian matrices on `ι`. -/
private def hermitianSubmodule : Submodule ℝ (Matrix ι ι ℂ) where
  carrier := {H | H.IsHermitian}
  add_mem' := fun ha hb => ha.add hb
  zero_mem' := isHermitian_zero
  smul_mem' := fun r _ ha => by
    change (r • _)ᴴ = r • _
    rw [conjTranspose_smul, star_trivial, ha.eq]

/-- Real subspace of traceless Hermitian matrices on `ι`. -/
private def tracelessHermitianSubmodule : Submodule ℝ (Matrix ι ι ℂ) where
  carrier := {H | H.IsHermitian ∧ H.trace = 0}
  add_mem' := fun ha hb => ⟨ha.1.add hb.1, by rw [trace_add, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨isHermitian_zero, trace_zero _ _⟩
  smul_mem' := fun r H ha =>
    ⟨(hermitianSubmodule ι).smul_mem r ha.1, by
      change ((r : ℂ) • H).trace = 0
      rw [trace_smul, ha.2, smul_zero]⟩

private noncomputable def matrixEquivHermitianProd :
    Matrix ι ι ℂ ≃ₗ[ℝ] hermitianSubmodule ι × hermitianSubmodule ι where
  toFun M :=
    (⟨(2⁻¹ : ℂ) • (M + Mᴴ), by
        change ((2⁻¹ : ℂ) • (M + Mᴴ))ᴴ = _
        rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
        congr 1
        simp only [Complex.star_def, map_inv₀, map_ofNat]⟩,
     ⟨(-(Complex.I / 2)) • (M - Mᴴ), by
        change ((-(Complex.I / 2)) • (M - Mᴴ))ᴴ = _
        rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose, ← neg_sub M Mᴴ,
          smul_neg, ← neg_smul]
        congr 1
        simp only [Complex.star_def, map_neg, map_div₀, Complex.conj_I, map_ofNat, neg_neg]
        ring⟩)
  invFun p := p.1.val + Complex.I • p.2.val
  map_add' M N := by
    apply Prod.ext <;> apply Subtype.ext <;>
      simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, conjTranspose_add, smul_add,
        smul_sub] <;> abel
  map_smul' r M := by
    have hsmul (X : Matrix ι ι ℂ) : (r : ℝ) • X = (r : ℂ) • X := rfl
    apply Prod.ext <;> apply Subtype.ext <;>
      simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, hsmul,
        conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, ← smul_add, ← smul_sub,
        smul_smul] <;>
      congr 1 <;> ring
  left_inv M := by
    simp only [smul_smul, smul_add, smul_sub]
    have h1 : (2⁻¹ : ℂ) + Complex.I * -(Complex.I / 2) = 1 := by
      have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination -(1 / 2 : ℂ) * hi
    have h2 : (2⁻¹ : ℂ) - Complex.I * -(Complex.I / 2) = 0 := by
      have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (1 / 2 : ℂ) * hi
    calc (2⁻¹ : ℂ) • M + (2⁻¹ : ℂ) • Mᴴ +
          ((Complex.I * -(Complex.I / 2)) • M - (Complex.I * -(Complex.I / 2)) • Mᴴ)
        = ((2⁻¹ : ℂ) + Complex.I * -(Complex.I / 2)) • M +
            ((2⁻¹ : ℂ) - Complex.I * -(Complex.I / 2)) • Mᴴ := by module
      _ = M := by rw [h1, h2, one_smul, zero_smul, add_zero]
  right_inv p := by
    have hA : p.1.valᴴ = p.1.val := p.1.property.eq
    have hB : p.2.valᴴ = p.2.val := p.2.property.eq
    have hct : (p.1.val + Complex.I • p.2.val)ᴴ = p.1.val - Complex.I • p.2.val := by
      rw [conjTranspose_add, conjTranspose_smul, hA, hB, Complex.star_def, Complex.conj_I,
        neg_smul, sub_eq_add_neg]
    apply Prod.ext <;> apply Subtype.ext
    · change (2⁻¹ : ℂ) • ((p.1.val + Complex.I • p.2.val) + (p.1.val + Complex.I • p.2.val)ᴴ) =
        p.1.val
      rw [hct]
      have : (p.1.val + Complex.I • p.2.val) + (p.1.val - Complex.I • p.2.val) =
          (2 : ℂ) • p.1.val := by module
      rw [this, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
    · change (-(Complex.I / 2)) •
          ((p.1.val + Complex.I • p.2.val) - (p.1.val + Complex.I • p.2.val)ᴴ) = p.2.val
      rw [hct]
      have : (p.1.val + Complex.I • p.2.val) - (p.1.val - Complex.I • p.2.val) =
          (2 * Complex.I) • p.2.val := by module
      rw [this, smul_smul]
      have hc : -(Complex.I / 2) * (2 * Complex.I) = 1 := by
        have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination -hi
      rw [hc, one_smul]

private theorem finrank_real_hermitianSubmodule :
    Module.finrank ℝ (hermitianSubmodule ι) = Fintype.card ι ^ 2 := by
  have hmatC : Module.finrank ℂ (Matrix ι ι ℂ) = Fintype.card ι * Fintype.card ι := by
    simpa only [Module.finrank_self, mul_one] using Module.finrank_matrix ℂ ℂ ι ι
  have hmatR := Module.finrank_mul_finrank ℝ ℂ (Matrix ι ι ℂ)
  rw [Complex.finrank_real_complex, hmatC] at hmatR
  have hprod := (matrixEquivHermitianProd ι).finrank_eq
  rw [Module.finrank_prod, ← hmatR] at hprod
  rw [sq]
  omega

private theorem finrank_real_tracelessHermitianSubmodule [Nonempty ι] :
    Module.finrank ℝ (tracelessHermitianSubmodule ι) = Fintype.card ι ^ 2 - 1 := by
  classical
  let trMap : hermitianSubmodule ι →ₗ[ℝ] ℝ :=
    { toFun := fun H => H.val.trace.re
      map_add' := fun A B => by
        simp only [Submodule.coe_add, trace_add, Complex.add_re]
      map_smul' := fun r A => by
        change (((r : ℂ) • A.val).trace).re = r * A.val.trace.re
        rw [trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        ring }
  have hsurj : LinearMap.range trMap = ⊤ := by
    rw [eq_top_iff]
    intro r _
    have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    refine ⟨⟨((r / (Fintype.card ι : ℝ)) : ℝ) • (1 : Matrix ι ι ℂ),
      (hermitianSubmodule ι).smul_mem _ isHermitian_one⟩, ?_⟩
    change (((r / (Fintype.card ι : ℝ) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).trace.re = r
    rw [trace_smul, trace_one, smul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      Complex.ofReal_re, div_mul_cancel₀ r hcard_ne]
  have hker_equiv : tracelessHermitianSubmodule ι ≃ₗ[ℝ] LinearMap.ker trMap :=
    { toFun := fun H => ⟨⟨H.val, H.property.1⟩, by
        change H.val.trace.re = 0
        rw [H.property.2, Complex.zero_re]⟩
      invFun := fun H => ⟨H.val.val, H.val.property, by
        apply Complex.ext
        · exact H.property
        · have him : H.val.val.trace.im = 0 := by
            rw [Matrix.trace, Complex.im_sum]
            refine Finset.sum_eq_zero fun i _ => ?_
            have hi : star (H.val.val i i) = H.val.val i i := by
              simpa only [conjTranspose_apply] using congrFun (congrFun H.val.property.eq i) i
            have him_eq := congrArg Complex.im hi
            simp only [Complex.star_def, Complex.conj_im] at him_eq
            simp only [Matrix.diag_apply]
            linarith
          exact him⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker trMap
  rw [hsurj, finrank_top, Module.finrank_self, finrank_real_hermitianSubmodule ι] at hrn
  rw [hker_equiv.finrank_eq]
  omega

end TracelessHermitianSpace

section UnitaryPackingTheorem

/-- **Unitary-group operator-norm packing modulo global phase**: for every `n : ℕ` and `ε > 0`,
there exists a finite set `P : Finset (Gate n)` of at least `(1 / (40 * ε)) ^ (4 ^ n - 1)` unitaries
that are pairwise separated by strictly more than `ε` in `Matrix.Norms.L2Operator` modulo every
complex scalar `w : ℂ` (in particular, modulo every global phase `z ∈ S¹`). -/
theorem exists_unitary_packing (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Finset (Gate n),
      (1 / (40 * ε)) ^ (4 ^ n - 1) ≤ (P.card : ℝ) ∧
      ∀ U ∈ P, ∀ V ∈ P, U ≠ V → ∀ w : ℂ,
        ε < ‖(U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) -
          w • (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)‖ := by
  classical
  let lift : tracelessHermitianSubmodule (Fin n → Bool) → Gate n := fun H =>
    ⟨NormedSpace.exp (Complex.I • H.val), exp_I_smul_mem_unitaryGroup H.property.1⟩
  obtain ⟨Q, hQcard, hQball, hQsep⟩ :=
    Cslib.Metric.exists_separated_closedBall_of_volumetric
      (0 : tracelessHermitianSubmodule (Fin n → Bool))
      (R := 1 / 10) (ε := 4 * ε) (by norm_num) (by positivity)
  have hQnorm : ∀ H ∈ Q, ‖H.val‖ ≤ 1 / 10 := fun H hH => by
    have h := hQball H hH
    rw [Metric.mem_closedBall, dist_zero_right] at h
    exact h
  have hinj : Set.InjOn lift (Q : Set (tracelessHermitianSubmodule (Fin n → Bool))) := by
    intro H₁ hH₁ H₂ hH₂ heq
    by_contra hne
    have hsep : 4 * ε < ‖H₁.val - H₂.val‖ := by
      have h := hQsep H₁ hH₁ H₂ hH₂ hne
      rw [dist_eq_norm] at h
      exact h
    have hlb := norm_exp_I_smul_sub_smul_ge H₂.property.1
      H₁.property.2 H₂.property.2 (hQnorm H₁ hH₁) (hQnorm H₂ hH₂) 1
    have hmat : (lift H₁).val = (lift H₂).val := congrArg Subtype.val heq
    change (1 / 4 : ℝ) * ‖H₁.val - H₂.val‖ ≤
      ‖(lift H₁).val - (1 : ℂ) • (lift H₂).val‖ at hlb
    rw [one_smul, hmat, sub_self, norm_zero] at hlb
    linarith
  refine ⟨Q.image lift, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj]
    rw [finrank_real_tracelessHermitianSubmodule (Fin n → Bool), Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin] at hQcard
    have h4 : (2 ^ n) ^ 2 = 4 ^ n := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hratio : (1 / 10 : ℝ) / (4 * ε) = 1 / (40 * ε) := by ring
    rwa [h4, hratio] at hQcard
  · intro U hU V hV hne w
    obtain ⟨H₁, hH₁, rfl⟩ := Finset.mem_image.1 hU
    obtain ⟨H₂, hH₂, rfl⟩ := Finset.mem_image.1 hV
    have hHne : H₁ ≠ H₂ := fun h => hne (congrArg lift h)
    have hsep : 4 * ε < ‖H₁.val - H₂.val‖ := by
      have h := hQsep H₁ hH₁ H₂ hH₂ hHne
      rw [dist_eq_norm] at h
      exact h
    have hlb := norm_exp_I_smul_sub_smul_ge H₂.property.1
      H₁.property.2 H₂.property.2 (hQnorm H₁ hH₁) (hQnorm H₂ hH₂) w
    linarith

end UnitaryPackingTheorem

end Cslib.Quantum
