/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.MatrixCalculus
public import CslibFrontier.Probability.Product
import CslibFrontier.Foundations.LinearAlgebra.Matrix.OperatorJensen
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import CslibFrontier.Probability.PMF.Event

/-!
# Master MGF Bound and Matrix Bernstein Inequalities

This module proves the master moment generating function bound and one-sided and two-sided
Matrix Bernstein tail inequalities for sums of independent Hermitian random matrices under
standard Lean axioms, building on Lieb's concavity theorem in
`CslibFrontier.Probability.MatrixCalculus` and operator monotonicity of `Real.log` in
`CslibFrontier.Foundations.LinearAlgebra.Matrix.OperatorJensen` ([Lieb1973]; [Tropp2012]).

## Main results

* `tropp_master_mgf`: master trace-exponential MGF inequality for sums of independent Hermitian
  random matrices ([Tropp2012, Theorem 3.6]).
* `matrix_bernstein_tail`: one-sided Matrix Bernstein tail inequality for the largest eigenvalue
  ([Tropp2012, Theorem 1.4]).
* `matrix_bernstein_abs_tail`: two-sided Matrix Bernstein tail inequality for the spectral radius.

## References

* [E. H. Lieb, *Convex trace functions and the Wigner–Yanase–Dyson conjecture*][Lieb1973]
* [J. A. Tropp, *User-Friendly Tail Bounds for Sums of Random Matrices*][Tropp2012]
-/

public section

namespace Cslib.Probability

open Cslib.Probability.PMF Finset Matrix MeasureTheory
open scoped BigOperators ComplexOrder MatrixOrder

/-! ### Tropp's Master MGF Bound and Matrix Bernstein Inequality -/

private theorem isHermitian_sum_matLog.{u, v} {ι : Type u} [Fintype ι] [DecidableEq ι]
    {κ : Type v} [Fintype κ] (f : κ → Matrix ι ι ℂ) :
    (∑ k, matLog (f k)).IsHermitian :=
  isHermitian_finset_sum Finset.univ _ fun k _ ↦ cfc_predicate Real.log (f k)

private theorem tropp_master_mgf_shift.{u, v} {ι : Type u} [Fintype ι] [DecidableEq ι] :
    ∀ (m : ℕ) {α : Fin m → Type v} [∀ k, Fintype (α k)]
      (p : ∀ k : Fin m, PMF (α k)) (X : ∀ k : Fin m, α k → Matrix ι ι ℂ)
      (_ : ∀ k a, (X k a).IsHermitian) (H : Matrix ι ι ℂ) (_ : H.IsHermitian),
      ∑ ω : ∀ k, α k, (pi p ω).toReal * (matExp (H + ∑ k, X k (ω k))).trace.re ≤
        (matExp (H + ∑ k, matLog (∑ a, (p k a).toReal • matExp (X k a)))).trace.re
  | 0, _, _, _, _, _, _, _ => by simp [pi_apply]
  | m + 1, α, _, p, X, hX, H, hH => by
    rw [← (Fin.consEquiv α).sum_comp, Fintype.sum_prod_type]
    set T := ∑ k : Fin m, matLog (∑ b, (p k.succ b).toReal • matExp (X k.succ b))
    have hstep : ∑ a : α 0, ∑ τ : ∀ k : Fin m, α k.succ,
          (pi p (Fin.cons a τ)).toReal * (matExp (H + ∑ k, X k (Fin.cons a τ k))).trace.re ≤
        ∑ a : α 0, (p 0 a).toReal * (matExp ((H + T) + matLog (matExp (X 0 a)))).trace.re := by
      refine Finset.sum_le_sum fun a _ ↦ ?_
      simp_rw [pi_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ENNReal.toReal_mul,
        ← pi_apply, Fin.sum_univ_succ, ← add_assoc, mul_assoc, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      rw [matLog_matExp (hX 0 a), show (H + T) + X 0 a = (H + X 0 a) + T by abel]
      exact tropp_master_mgf_shift m (fun k ↦ p k.succ) (fun k ↦ X k.succ)
        (fun k b ↦ hX k.succ b) (H + X 0 a) (hH.add (hX 0 a))
    refine hstep.trans ?_
    have hlieb := lieb_concavity
      (hH.add (isHermitian_sum_matLog
        (fun k : Fin m ↦ ∑ b, (p k.succ b).toReal • matExp (X k.succ b))))
      (fun a ↦ (p 0 a).toReal) (fun _ ↦ ENNReal.toReal_nonneg) (sum_toReal (p 0))
      (fun a ↦ matExp (X 0 a)) (fun a ↦ posDef_matExp (hX 0 a))
    convert hlieb using 3
    rw [Fin.sum_univ_succ, add_assoc, add_comm (matLog _)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Tropp's master moment generating function bound for sums of independent finite-support
Hermitian random matrices:
`\E \Tr \exp(\sum_{k=1}^m X_k) ≤ \Tr \exp(\sum_{k=1}^m \log \E \exp X_k)`. -/
theorem tropp_master_mgf {m : ℕ} {α : Fin m → Type*} [∀ k, Fintype (α k)]
    (p : ∀ k : Fin m, PMF (α k)) (X : ∀ k : Fin m, α k → Matrix ι ι ℂ)
    (hX : ∀ k a, (X k a).IsHermitian) :
    ∑ ω : ∀ k, α k, (pi p ω).toReal * (matExp (∑ k, X k (ω k))).trace.re ≤
      (matExp (∑ k, matLog (∑ a, (p k a).toReal • matExp (X k a)))).trace.re := by
  simpa using tropp_master_mgf_shift m p X hX 0 Matrix.isHermitian_zero

/-- Elementary Bernstein MGF scalar inequality: for `x ≤ L`, `0 < L`, `0 < θ`, and `θ L < 3`,
`\exp(\theta x) ≤ 1 + \theta x + \frac{\theta^2 / 2}{1 - \theta L / 3} x^2`. -/
private theorem exp_le_one_add_add_bernstein {x L θ : ℝ} (hL : 0 < L) (hθ : 0 < θ)
    (hθL : θ * L < 3) (hx : x ≤ L) :
    Real.exp (θ * x) ≤ 1 + θ * x + ((θ ^ 2 / 2) / (1 - θ * L / 3)) * x ^ 2 := by
  have hden : 0 < 1 - θ * L / 3 := by linarith
  set u := θ * x
  have hu : u ≤ θ * L := mul_le_mul_of_nonneg_left hx hθ.le
  suffices h : Real.exp u ≤ 1 + u + (u ^ 2 / 2) / (1 - θ * L / 3) by
    convert h using 1
    ring
  by_cases hu0 : u ≤ 0
  · have hq := Real.sum_le_exp_of_nonneg (neg_nonneg.mpr hu0) 3
    norm_num [Finset.sum_range_succ] at hq
    have hexp : Real.exp u ≤ 1 + u + u ^ 2 / 2 := by
      rw [← neg_neg u, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      nlinarith [sq_nonneg u, Real.exp_pos (-u),
        mul_le_mul_of_nonneg_left hq (show (0 : ℝ) ≤ 1 + u + u ^ 2 / 2 by nlinarith)]
    linarith [(le_div_iff₀ hden).mpr
      (by nlinarith [mul_pos hθ hL, sq_nonneg u] : u ^ 2 / 2 * (1 - θ * L / 3) ≤ u ^ 2 / 2)]
  · push Not at hu0
    have hsum : HasSum (fun n : ℕ ↦ u ^ n / (n.factorial : ℝ)) (Real.exp u) := by
      simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) u
    have hsplit := hsum.summable.sum_add_tsum_nat_add 2
    rw [Finset.sum_range_succ, Finset.sum_range_one, hsum.tsum_eq] at hsplit
    norm_num at hsplit
    have hfac (k : ℕ) : (2 : ℝ) * 3 ^ k ≤ ((k + 2).factorial : ℝ) := by
      induction k with
      | zero => norm_num
      | succ k ih =>
        rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
        nlinarith [show (3 : ℝ) ≤ (k + 3 : ℕ) by exact_mod_cast Nat.le_add_left 3 k]
    have hgeom := (hasSum_geometric_of_lt_one (r := θ * L / 3)
      (by positivity) (by linarith)).mul_left (u ^ 2 / 2)
    have htail : ∑' k : ℕ, u ^ (k + 2) / ((k + 2).factorial : ℝ) ≤
        (u ^ 2 / 2) / (1 - θ * L / 3) := by
      rw [div_eq_mul_inv, ← hgeom.tsum_eq]
      refine (hsum.summable.comp_injective (add_left_injective 2)).tsum_le_tsum (fun k ↦ ?_)
        hgeom.summable
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity) (hfac k)).trans ?_
      rw [show u ^ (k + 2) / (2 * 3 ^ k) = (u ^ 2 / 2) * (u / 3) ^ k by rw [div_pow, pow_add]; ring]
      gcongr
    linarith

/-- Quadratic continuous functional calculus identity for Hermitian matrices:
`cfc (fun x ↦ a + b * x + c * x ^ 2) A = a • 1 + b • A + c • (A * A)`. -/
private theorem cfc_quad_eq {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (a b c : ℝ) :
    cfc (fun x : ℝ ↦ a + b * x + c * x ^ 2) A = a • (1 : Matrix ι ι ℂ) + b • A + c • (A * A) := by
  have hc := Cslib.ForMathlib.Matrix.continuousOn_spectrum_matrix A
  rw [cfc_add A (fun x : ℝ ↦ a + b * x) (fun x : ℝ ↦ c * x ^ 2) (hc _) (hc _),
    hA.cfc_affine a b, cfc_const_mul c (fun x : ℝ ↦ x ^ 2) A (hc _),
    cfc_pow_id (R := ℝ) A 2 hA.isSelfAdjoint, sq]

/-- Zero-variance degenerate case of Matrix Bernstein: if `∑_k E[X_k^2] ⪯ 0`, every supported
summand vanishes, so the upper tail at any `t > 0` has probability `0`. -/
private theorem matrix_bernstein_tail_of_var_zero {m : ℕ} {α : Fin m → Type*} [∀ k, Fintype (α k)]
    (p : ∀ k : Fin m, PMF (α k)) (X : ∀ k : Fin m, α k → Matrix ι ι ℂ)
    (hX : ∀ k a, (X k a).IsHermitian) {t : ℝ} (ht : 0 < t)
    (hvar : (-(∑ k, ∑ a, (p k a).toReal • (X k a * X k a))).PosSemidef) :
    ((pi p).toOuterMeasure { ω | ∃ i : ι,
      t ≤ (isHermitian_finset_sum Finset.univ (fun k ↦ X k (ω k))
        (fun k _ ↦ hX k (ω k))).eigenvalues i }).toReal = 0 := by
  have htr_nn (k : Fin m) (a : α k) : 0 ≤ (p k a).toReal * (X k a * X k a).trace.re :=
    mul_nonneg ENNReal.toReal_nonneg <| by
      rw [← RCLike.re_to_complex, (hX k a).re_trace_mul_self_eq_sum_eigenvalues_sq]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum_tr : ∑ k, ∑ a, (p k a).toReal * (X k a * X k a).trace.re = 0 := by
    have h2 := hvar.re_trace_mul_nonneg Matrix.PosSemidef.one
    simp only [RCLike.re_to_complex, Matrix.mul_one, Matrix.trace_neg, Complex.neg_re,
      Matrix.trace_sum, Complex.re_sum, Matrix.trace_smul, Complex.smul_re, smul_eq_mul] at h2
    linarith [Finset.sum_nonneg (s := Finset.univ) fun k _ ↦
      Finset.sum_nonneg (s := Finset.univ) fun a _ ↦ htr_nn k a]
  have hsupp_zero (k : Fin m) (a : α k) (ha : a ∈ (p k).support) : X k a = 0 :=
    (hX k a).eq_zero_of_re_trace_mul_self_eq_zero <| (mul_eq_zero.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun a' _ ↦ htr_nn k a').mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦
          Finset.sum_nonneg fun a' _ ↦ htr_nn k' a').mp hsum_tr k (Finset.mem_univ k))
        a (Finset.mem_univ a)).resolve_left
      (ENNReal.toReal_ne_zero.mpr ⟨(PMF.mem_support_iff _ _).mp ha, PMF.apply_ne_top _ _⟩)
  refine (congrArg ENNReal.toReal <| (PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr <|
    Set.disjoint_left.mpr ?_).trans ENNReal.toReal_zero
  rintro ω hω ⟨i, hi⟩
  have hS0 : ∑ k, X k (ω k) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ hsupp_zero k (ω k) ((mem_support_pi_iff p ω).mp hω k)
  have hS := isHermitian_finset_sum Finset.univ (fun k ↦ X k (ω k)) (fun k _ ↦ hX k (ω k))
  linarith [hS.le_smul_one_iff_eigenvalues_le.mp (by rw [hS0, zero_smul]) i]

/-- Matrix Laplace/Markov bound ([Tropp2012, Proposition 3.1]): for any Hermitian random matrix
`S ω` and `θ > 0`, `exp(θ t) · Pr[λ_max(S) ≥ t] ≤ E[Tr exp(θ S)]`. -/
private theorem exp_mul_prob_max_eig_ge_le_trace_matExp {Ω : Type*} [Fintype Ω] (μ : PMF Ω)
    (S : Ω → Matrix ι ι ℂ) (hS : ∀ ω, (S ω).IsHermitian) {θ t : ℝ} (hθ : 0 < θ) :
    Real.exp (θ * t) * (μ.toOuterMeasure { ω | ∃ i : ι, t ≤ (hS ω).eigenvalues i }).toReal ≤
      ∑ ω, (μ ω).toReal * (matExp (θ • S ω)).trace.re := by
  classical
  rw [toOuterMeasure_apply_toReal, Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  rw [matExp_smul_eq_cfc (hS ω) θ, ← RCLike.re_to_complex, (hS ω).re_trace_cfc]
  split_ifs with hev
  · rcases hev with ⟨i₀, hi₀⟩
    rw [mul_comm (Real.exp (θ * t))]
    exact mul_le_mul_of_nonneg_left
      ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi₀ hθ.le)).trans
        (Finset.single_le_sum (f := fun i ↦ Real.exp (θ * (hS ω).eigenvalues i))
          (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i₀)))
      ENNReal.toReal_nonneg
  · rw [mul_zero]
    exact mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)

/-- Per-summand Matrix Bernstein CGF bound ([Tropp2012, Lemma 6.7]): for a zero-mean Hermitian
random matrix `X` with eigenvalues `≤ L`, `0 < θ`, and `θ L < 3`,
`log E[exp(θ X)] ⪯ ((θ^2 / 2) / (1 - θ L / 3)) • E[X^2]`. -/
private theorem matLog_expect_matExp_le_bernstein {β : Type*} [Fintype β] (q : PMF β)
    (Y : β → Matrix ι ι ℂ) (hY : ∀ a, (Y a).IsHermitian)
    (hmean : ∑ a, (q a).toReal • Y a = 0) {L θ : ℝ} (hL : 0 < L) (hθ : 0 < θ) (hθL : θ * L < 3)
    (hbound : ∀ a i, (hY a).eigenvalues i ≤ L) :
    (((θ ^ 2 / 2) / (1 - θ * L / 3)) • (∑ a, (q a).toReal • (Y a * Y a)) -
      matLog (∑ a, (q a).toReal • matExp (θ • Y a))).PosSemidef := by
  classical
  set g : ℝ := (θ ^ 2 / 2) / (1 - θ * L / 3)
  set V := g • ∑ a, (q a).toReal • (Y a * Y a)
  have hE_pd : (∑ a, (q a).toReal • matExp (θ • Y a)).PosDef :=
    posDef_finset_sum_smul (fun a ↦ (q a).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
      (by rw [sum_toReal]; exact zero_lt_one) _
      fun a ↦ posDef_matExp (isHermitian_real_smul θ (hY a))
  have hVh : V.IsHermitian :=
    ((posSemidef_sum _ fun a _ ↦
      ((hY a).eq ▸ Matrix.posSemidef_conjTranspose_mul_self (Y a)).smul
        ENNReal.toReal_nonneg).smul (div_nonneg (by positivity) (by linarith))).isHermitian
  have hstepA : ∑ a, (q a).toReal • matExp (θ • Y a) ≤ (1 : Matrix ι ι ℂ) + V := by
    rw [show (1 : Matrix ι ι ℂ) + V =
        ∑ a, (q a).toReal • ((1 : Matrix ι ι ℂ) + θ • Y a + g • (Y a * Y a)) by
      simp_rw [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, sum_toReal, one_smul,
        smul_comm _ θ, smul_comm _ g, ← Finset.smul_sum, hmean, smul_zero, add_zero]
      rfl]
    refine Matrix.le_iff.mpr ?_
    rw [← Finset.sum_sub_distrib]
    refine posSemidef_sum _ fun a _ ↦ ?_
    rw [← smul_sub]
    refine Matrix.PosSemidef.smul (Matrix.le_iff.mp ?_) ENNReal.toReal_nonneg
    rw [show (1 : Matrix ι ι ℂ) + θ • Y a + g • (Y a * Y a) =
          cfc (fun x : ℝ ↦ 1 + θ * x + g * x ^ 2) (Y a) by
          simpa only [one_smul] using (cfc_quad_eq (hY a) 1 θ g).symm,
      matExp_smul_eq_cfc (hY a) θ]
    exact (hY a).cfc_le_cfc_iff.mpr fun i ↦ exp_le_one_add_add_bernstein hL hθ hθL (hbound a i)
  have hstepB : (1 : Matrix ι ι ℂ) + V ≤ matExp V := by
    rw [matExp_eq_cfc, show (1 : Matrix ι ι ℂ) + V = cfc (fun x : ℝ ↦ (1 : ℝ) + x) V by
      simpa only [one_smul, one_mul] using (hVh.cfc_affine 1 1).symm]
    exact hVh.cfc_le_cfc_iff.mpr fun i ↦ by linarith [Real.add_one_le_exp (hVh.eigenvalues i)]
  simpa only [← matLog_eq_cfc, matLog_matExp hVh] using
    Matrix.le_iff.mp (Cslib.ForMathlib.Matrix.loewnerHeinz_log hE_pd (hstepA.trans hstepB))

/-- Tropp's Matrix Bernstein Inequality (upper tail for largest eigenvalue, [Tropp2012,
Theorem 1.4]): for independent finite-support Hermitian matrices `X k` with zero mean, one-sided
eigenvalue bound `λ_max(X k) ≤ L`, and matrix variance `∑ k, E[(X k)^2] ⪯ v • I`, for every `t > 0`:
`\Pr(\lambda_{\max}(\sum_k X_k) ≥ t) ≤ d \exp\left(-\frac{t^2 / 2}{v + L t / 3}\right)`. -/
theorem matrix_bernstein_tail {m : ℕ} {α : Fin m → Type*} [∀ k, Fintype (α k)]
    (p : ∀ k : Fin m, PMF (α k)) (X : ∀ k : Fin m, α k → Matrix ι ι ℂ)
    (hX : ∀ k a, (X k a).IsHermitian)
    (hmean : ∀ k, ∑ a, (p k a).toReal • X k a = 0)
    {L v t : ℝ} (hL : 0 < L) (hv : 0 ≤ v) (ht : 0 < t)
    (hbound : ∀ k a i, (hX k a).eigenvalues i ≤ L)
    (hvar : ((v : ℝ) • (1 : Matrix ι ι ℂ) -
      ∑ k, ∑ a, (p k a).toReal • (X k a * X k a)).PosSemidef) :
    ((pi p).toOuterMeasure { ω | ∃ i : ι,
      t ≤ (isHermitian_finset_sum Finset.univ (fun k ↦ X k (ω k))
        (fun k _ ↦ hX k (ω k))).eigenvalues i }).toReal ≤
      (Fintype.card ι : ℝ) * Real.exp (-(t ^ 2 / 2) / (v + L * t / 3)) := by
  classical
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · simp only [zero_smul, zero_sub] at hvar
    rw [matrix_bernstein_tail_of_var_zero p X hX ht hvar]
    positivity
  set θ : ℝ := t / (v + L * t / 3)
  have hden_pos : 0 < v + L * t / 3 := by positivity
  have hθ_pos : 0 < θ := div_pos ht hden_pos
  have hθL : θ * L < 3 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
    linarith
  set g : ℝ := (θ ^ 2 / 2) / (1 - θ * L / 3)
  have hmgf := tropp_master_mgf p (fun k a ↦ θ • X k a) (fun k a ↦ isHermitian_real_smul θ (hX k a))
  simp_rw [← Finset.smul_sum] at hmgf
  have hsum_psd : ((g * v) • (1 : Matrix ι ι ℂ) -
      ∑ k, matLog (∑ a, (p k a).toReal • matExp (θ • X k a))).PosSemidef :=
    Matrix.le_iff.mp <| le_trans (b := g • ∑ k, ∑ a, (p k a).toReal • (X k a * X k a))
      (Matrix.le_iff.mpr <| by
        rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
        exact posSemidef_sum _ fun k _ ↦ matLog_expect_matExp_le_bernstein (p k) (X k) (hX k)
          (hmean k) hL hθ_pos hθL (hbound k))
      (Matrix.le_iff.mpr <| by
        rw [mul_smul, ← smul_sub]
        exact hvar.smul (div_nonneg (by positivity) (by linarith)))
  have htr_const : (matExp ((g * v) • (1 : Matrix ι ι ℂ))).trace.re =
      (Fintype.card ι : ℝ) * Real.exp (g * v) := by
    rw [matExp_real_smul_one, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
  refine ((le_div_iff₀' (Real.exp_pos (θ * t))).mpr
    ((exp_mul_prob_max_eig_ge_le_trace_matExp (pi p) (fun ω ↦ ∑ k, X k (ω k))
        (fun ω ↦ isHermitian_finset_sum _ _ fun k _ ↦ hX k (ω k)) hθ_pos).trans
      (hmgf.trans ((trace_matExp_mono (isHermitian_sum_matLog _)
        (isHermitian_real_smul (g * v) Matrix.isHermitian_one) hsum_psd).trans
        htr_const.le)))).trans_eq ?_
  rw [mul_div_assoc, ← Real.exp_sub]
  congr 2
  dsimp only [g, θ]
  field_simp [hden_pos.ne', (show (1 - θ * L / 3 : ℝ) ≠ 0 by linarith)]
  ring

private theorem exists_eigenvalue_neg_eq {A B : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hAB : B = -A) (i : ι) :
    ∃ j : ι, hB.eigenvalues j = -hA.eigenvalues i := by
  subst hAB
  rw [← Set.mem_range, ← hB.spectrum_real_eq_range_eigenvalues, spectrum.mem_iff]
  intro hu
  refine spectrum.mem_iff.mp (hA.eigenvalues_mem_spectrum_real i) ?_
  rw [show algebraMap ℝ (Matrix ι ι ℂ) (hA.eigenvalues i) - A =
      -(algebraMap ℝ (Matrix ι ι ℂ) (-hA.eigenvalues i) - (-A)) by
      rw [map_neg, sub_neg_eq_add, neg_add, neg_neg, sub_eq_add_neg, add_comm]]
  exact hu.neg

/-- Two-sided Tropp Matrix Bernstein inequality for operator norm (max absolute eigenvalue). -/
theorem matrix_bernstein_abs_tail {m : ℕ} {α : Fin m → Type*} [∀ k, Fintype (α k)]
    (p : ∀ k : Fin m, PMF (α k)) (X : ∀ k : Fin m, α k → Matrix ι ι ℂ)
    (hX : ∀ k a, (X k a).IsHermitian)
    (hmean : ∀ k, ∑ a, (p k a).toReal • X k a = 0)
    {L v t : ℝ} (hL : 0 < L) (hv : 0 ≤ v) (ht : 0 < t)
    (hbound : ∀ k a i, |(hX k a).eigenvalues i| ≤ L)
    (hvar : ((v : ℝ) • (1 : Matrix ι ι ℂ) -
      ∑ k, ∑ a, (p k a).toReal • (X k a * X k a)).PosSemidef) :
    ((pi p).toOuterMeasure { ω | ∃ i : ι,
      t ≤ |(isHermitian_finset_sum Finset.univ (fun k ↦ X k (ω k))
        (fun k _ ↦ hX k (ω k))).eigenvalues i| }).toReal ≤
      2 * (Fintype.card ι : ℝ) * Real.exp (-(t ^ 2 / 2) / (v + L * t / 3)) := by
  have hnegX : ∀ k a, (-X k a).IsHermitian := fun k a ↦ (hX k a).neg
  have hpos := matrix_bernstein_tail p X hX hmean hL hv ht
    (fun k a i ↦ (le_abs_self _).trans (hbound k a i)) hvar
  have hneg := matrix_bernstein_tail p (fun k a ↦ -X k a) hnegX
    (fun k ↦ by simp_rw [smul_neg, Finset.sum_neg_distrib, hmean k, neg_zero]) hL hv ht
    (fun k a i ↦ by
      obtain ⟨j, hj⟩ := exists_eigenvalue_neg_eq (hnegX k a) (hX k a) (neg_neg _).symm i
      linarith [(abs_le.mp (hbound k a j)).1])
    (by simpa only [neg_mul_neg] using hvar)
  let hS (ω : ∀ k, α k) :=
    isHermitian_finset_sum Finset.univ (fun k ↦ X k (ω k)) (fun k _ ↦ hX k (ω k))
  let hSn (ω : ∀ k, α k) :=
    isHermitian_finset_sum Finset.univ (fun k ↦ -X k (ω k)) (fun k _ ↦ hnegX k (ω k))
  have hsub : { ω : ∀ k, α k | ∃ i : ι, t ≤ |(hS ω).eigenvalues i| } ⊆
      { ω : ∀ k, α k | ∃ i : ι, t ≤ (hS ω).eigenvalues i } ∪
      { ω : ∀ k, α k | ∃ i : ι, t ≤ (hSn ω).eigenvalues i } := by
    intro ω ⟨i, hi⟩
    rcases le_or_gt 0 ((hS ω).eigenvalues i) with hge | hlt
    · exact Or.inl ⟨i, by rwa [abs_of_nonneg hge] at hi⟩
    · obtain ⟨j, hj⟩ := exists_eigenvalue_neg_eq (hS ω) (hSn ω) (Finset.sum_neg_distrib _) i
      exact Or.inr ⟨j, by rw [hj]; rwa [abs_of_neg hlt] at hi⟩
  have hle := ENNReal.toReal_le_add
    ((MeasureTheory.measure_mono (μ := (pi p).toOuterMeasure) hsub).trans
      (MeasureTheory.measure_union_le _ _))
    (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _)
  linarith

end Cslib.Probability
