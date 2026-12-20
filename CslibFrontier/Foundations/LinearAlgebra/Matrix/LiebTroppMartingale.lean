/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import CslibFrontier.Foundations.LinearAlgebra.Matrix.TraceExpConcavity
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lieb–Tropp Adaptive Matrix-Martingale Concentration and Greedy Sign Selection

Formalizes Tropp's trace-exponential supermartingale potential `Φ_t(p)` for adaptive finite
families of real symmetric matrices `A s p` with predictable quadratic variation bounds
`A s p ^ 2 ≤ V s` and `∑ s, V s ≤ σ ^ 2 • 1` [Tropp2012], [Lieb1973], [Freedman1975]. Combining
midpoint Lieb concavity (`Cslib.ForMathlib.Matrix.trace_exp_add_log_midpoint_le`) and the matrix
log-cosh inequality (`Cslib.ForMathlib.Matrix.log_midpoint_exp_neg_le_sq_div_two`) yields one-step
supermartingale decay, Tropp's uniform-Rademacher Matrix Azuma tail bound, and deterministic greedy
sign selection via the method of conditional expectations.

## Main definitions

* `Cslib.ForMathlib.Matrix.prefixRestrict`: restrict a `Bool` sign prefix of length `t` to `s ≤ t`.
* `Cslib.ForMathlib.Matrix.MartingaleSchedule`: adaptive symmetric matrix schedule of dimension `D`
  over `m` steps.
* `Cslib.ForMathlib.Matrix.MartingaleSchedule.prefixSumA`,
  `Cslib.ForMathlib.Matrix.MartingaleSchedule.sumA`: signed matrix sums.
* `Cslib.ForMathlib.Matrix.MartingaleSchedule.potential`: trace-exponential martingale potential
  `Φ_t(p)`.
* `Cslib.ForMathlib.Matrix.greedySigns`: deterministic greedy conditional-expectation sign selector.

## Main results

* `Cslib.ForMathlib.Matrix.MartingaleSchedule.potential_step_avg_le`: one-step supermartingale
  decay via Lieb's concavity theorem and matrix log-cosh [Lieb1973], [Tropp2012].
* `Cslib.ForMathlib.Matrix.MartingaleSchedule.potential_zero_le`:
  `Φ 0 ≤ D * exp (θ ^ 2 * σ ^ 2 / 2 - θ * lam)`.
* `Cslib.ForMathlib.Matrix.MartingaleSchedule.dotProduct_sumA_lt`:
  `Φ m b < 1 → v ⬝ᵥ (sumA b *ᵥ v) < lam * (v ⬝ᵥ v)` for every nonzero `v`.
* `Cslib.ForMathlib.Matrix.MartingaleSchedule.sum_potential_le`,
  `Cslib.ForMathlib.Matrix.MartingaleSchedule.ncard_exceed_lam_le`: Matrix Azuma expectation and
  tail count bounds over uniform Rademacher signs [Tropp2012].
* `Cslib.ForMathlib.Matrix.greedySigns_potential_lt_one`: initial total potential `< 1` yields
  `< 1` for every schedule in the family under `greedySigns`.

## References

* [E. H. Lieb, *Convex trace functions and the Wigner–Yanase–Dyson conjecture*][Lieb1973]
* [D. A. Freedman, *On tail probabilities for martingales*][Freedman1975]
* [J. A. Tropp, *User-Friendly Tail Bounds for Sums of Random Matrices*][Tropp2012]
-/

public section

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix _root_.Finset
open scoped BigOperators MatrixOrder _root_.Matrix.Norms.L2Operator

section Schedule

/-- Restrict a sign prefix of length `t` to its first `s ≤ t` bits. -/
@[expose] def prefixRestrict {t s : ℕ} (hs : s ≤ t) (p : Fin t → Bool) : Fin s → Bool :=
  fun i => p ⟨i.val, Nat.lt_of_lt_of_le i.isLt hs⟩

private theorem prefixRestrict_snoc {t s : ℕ} (hs : s ≤ t) (p : Fin t → Bool) (c : Bool) :
    prefixRestrict (Nat.le_trans hs (Nat.le_succ t)) (Fin.snoc p c) = prefixRestrict hs p := by
  ext i
  simp only [prefixRestrict, Fin.snoc, Nat.lt_of_lt_of_le i.isLt hs, ↓reduceDIte, cast_eq]
  rfl

/-- Adaptive matrix-martingale schedule of dimension `D` over `m` binary sign steps. -/
structure MartingaleSchedule (D m : ℕ) where
  /-- Exponential step scale parameter `θ > 0`. -/
  θ : ℝ
  /-- Target operator upper bound `lam`. -/
  lam : ℝ
  /-- Variance bound parameter `σ` with `∑ V s ≤ σ ^ 2 • 1`. -/
  σ : ℝ
  /-- Positivity of the exponential parameter `θ`. -/
  hθ : 0 < θ
  /-- Predictable quadratic variation upper bound matrices `V s`. -/
  V : Fin m → Matrix (Fin D) (Fin D) ℝ
  /-- Each predictable quadratic variation bound `V s` is positive semidefinite. -/
  V_psd : ∀ s, (V s).PosSemidef
  /-- Total predictable variance bound `∑ s, V s ≤ σ ^ 2 • 1`. -/
  sum_V_le : ∑ s : Fin m, V s ≤ (σ ^ 2) • (1 : Matrix (Fin D) (Fin D) ℝ)
  /-- Adaptive symmetric step matrices `A s p` given sign prefix `p`. -/
  A : (s : Fin m) → (Fin s → Bool) → Matrix (Fin D) (Fin D) ℝ
  /-- Each adaptive step matrix `A s p` is real symmetric. -/
  A_symm : ∀ s p, (A s p).IsHermitian
  /-- Per-step matrix square bound `A s p ^ 2 ≤ V s`. -/
  A_sq_le : ∀ s p, A s p ^ 2 ≤ V s

namespace MartingaleSchedule

variable {D m : ℕ} (S : MartingaleSchedule D m)

/-- Running signed sum `∑_{s < t} signVal (p s) • A s (p|_{<s})`. -/
@[expose] noncomputable def prefixSumA {t : ℕ} (ht : t ≤ m) (p : Fin t → Bool) :
    Matrix (Fin D) (Fin D) ℝ :=
  ∑ s : Fin t, (Cslib.BitString.signVal (p s)) •
    S.A ⟨s.val, Nat.lt_of_lt_of_le s.isLt ht⟩ (prefixRestrict s.isLt.le p)

/-- Final signed matrix sum `∑_{s < m} signVal (b s) • A s (b|_{<s})`. -/
@[expose] noncomputable def sumA (b : Fin m → Bool) : Matrix (Fin D) (Fin D) ℝ :=
  S.prefixSumA le_rfl b

private noncomputable def tailSumV (t : ℕ) : Matrix (Fin D) (Fin D) ℝ :=
  ∑ s : Fin m, if t ≤ s.val then S.V s else 0

private noncomputable def stateMat {t : ℕ} (ht : t ≤ m) (p : Fin t → Bool) :
    Matrix (Fin D) (Fin D) ℝ :=
  -(S.θ * S.lam) • 1 + S.θ • S.prefixSumA ht p + (S.θ ^ 2 / 2) • S.tailSumV t

/-- Trace-exponential martingale potential `Φ_t(p) = Tr(exp(Y_t(p)))`. -/
noncomputable def potential {t : ℕ} (ht : t ≤ m) (p : Fin t → Bool) : ℝ :=
  (NormedSpace.exp (S.stateMat ht p)).trace

private theorem tailSumV_eq_add_succ {t : ℕ} (ht : t < m) :
    S.tailSumV t = S.V ⟨t, ht⟩ + S.tailSumV (t + 1) := by
  let k : Fin m := ⟨t, ht⟩
  rw [tailSumV, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), tailSumV,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [k, le_rfl, ↓reduceIte, show ¬ t + 1 ≤ t by omega, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun s hs => ?_
  have hne : s.val ≠ t := fun heq => (Finset.mem_erase.mp hs).1 (Fin.ext heq)
  by_cases hts : t ≤ s.val
  · simp [hts, Nat.succ_le_of_lt (lt_of_le_of_ne hts hne.symm)]
  · simp [hts, show ¬ t + 1 ≤ s.val by omega]

private theorem prefixSumA_snoc {t : ℕ} (ht : t + 1 ≤ m) (p : Fin t → Bool) (c : Bool) :
    S.prefixSumA ht (Fin.snoc p c) =
      S.prefixSumA (Nat.le_of_succ_le ht) p + (Cslib.BitString.signVal c) • S.A ⟨t, ht⟩ p := by
  rw [prefixSumA, Fin.sum_univ_castSucc, prefixSumA]
  congr 1
  · exact Finset.sum_congr rfl fun s _ => by
      rw [Fin.snoc_castSucc, prefixRestrict_snoc s.isLt.le p c]
      rfl
  · simp only [Fin.val_last, Fin.snoc_last]
    exact congrArg (fun q => (Cslib.BitString.signVal c) • S.A ⟨t, ht⟩ q) (by
      ext i
      simp only [prefixRestrict, Fin.snoc, i.isLt, ↓reduceDIte, cast_eq]
      rfl)

private theorem prefixSumA_isHermitian {t : ℕ} (ht : t ≤ m) (p : Fin t → Bool) :
    (S.prefixSumA ht p).IsHermitian :=
  Finset.sum_induction _ (fun M : Matrix (Fin D) (Fin D) ℝ => M.IsHermitian)
    (fun _ _ => IsHermitian.add) isHermitian_zero
    fun _ _ => (S.A_symm _ _).smul (IsSelfAdjoint.all _)

private theorem tailSumV_isHermitian (t : ℕ) : (S.tailSumV t).IsHermitian := by
  dsimp only [tailSumV]
  exact Finset.sum_induction _ (fun M : Matrix (Fin D) (Fin D) ℝ => M.IsHermitian)
    (fun _ _ => IsHermitian.add) isHermitian_zero
    fun s _ => by by_cases h : t ≤ s.val <;> [simpa [h] using (S.V_psd s).isHermitian; simp [h]]

private theorem stateMat_isHermitian {t : ℕ} (ht : t ≤ m) (p : Fin t → Bool) :
    (S.stateMat ht p).IsHermitian :=
  ((isHermitian_one.smul (IsSelfAdjoint.all _)).add ((S.prefixSumA_isHermitian ht p).smul
    (IsSelfAdjoint.all S.θ))).add
    ((S.tailSumV_isHermitian t).smul (IsSelfAdjoint.all (S.θ ^ 2 / 2)))

/-- The trace-exponential potential is always nonnegative. -/
theorem potential_nonneg {t : ℕ} (ht : t ≤ m) (p : Fin t → Bool) : 0 ≤ S.potential ht p :=
  (posDef_exp_of_isHermitian (S.stateMat_isHermitian ht p)).posSemidef.trace_nonneg

/-- One-step supermartingale decay [Lieb1973], [Tropp2012]:
`(Φ (t + 1) (p, false) + Φ (t + 1) (p, true)) / 2 ≤ Φ t p`. -/
theorem potential_step_avg_le {t : ℕ} (ht : t + 1 ≤ m) (p : Fin t → Bool) :
    (S.potential ht (Fin.snoc p false) + S.potential ht (Fin.snoc p true)) / 2 ≤
      S.potential (Nat.le_of_succ_le ht) p := by
  let H := -(S.θ * S.lam) • (1 : Matrix (Fin D) (Fin D) ℝ) +
    S.θ • S.prefixSumA (Nat.le_of_succ_le ht) p + (S.θ ^ 2 / 2) • S.tailSumV (t + 1)
  let M := S.θ • S.A ⟨t, ht⟩ p
  have hH : H.IsHermitian := ((isHermitian_one.smul (IsSelfAdjoint.all _)).add
    ((S.prefixSumA_isHermitian _ p).smul (IsSelfAdjoint.all _))).add
    ((S.tailSumV_isHermitian (t + 1)).smul (IsSelfAdjoint.all _))
  have hM : M.IsHermitian := (S.A_symm ⟨t, ht⟩ p).smul (IsSelfAdjoint.all _)
  have hlieb := trace_exp_add_log_midpoint_le hH
    (posDef_exp_of_isHermitian hM) (posDef_exp_of_isHermitian hM.neg)
  have hstate_f : S.stateMat ht (Fin.snoc p false) = H + M := by
    simp only [stateMat, H, M, prefixSumA_snoc, Cslib.BitString.signVal, Bool.false_eq_true,
      ↓reduceIte, one_smul, smul_add]
    abel
  have hstate_t : S.stateMat ht (Fin.snoc p true) = H + (-M) := by
    simp only [stateMat, H, M, prefixSumA_snoc, Cslib.BitString.signVal, ↓reduceIte, neg_smul,
      one_smul, smul_add, smul_neg]
    abel
  rw [CFC.log_exp M hM, CFC.log_exp (-M) hM.neg, ← hstate_f, ← hstate_t] at hlieb
  have hsq_le : (1 / 2 : ℝ) • M ^ 2 ≤ (S.θ ^ 2 / 2) • S.V ⟨t, ht⟩ := by
    have hmul : (1 / 2 : ℝ) • M ^ 2 = (S.θ ^ 2 / 2) • (S.A ⟨t, ht⟩ p ^ 2) := by
      simp only [M, sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      ring_nf
    rw [hmul, Matrix.le_iff, ← smul_sub]
    exact (Matrix.le_iff.mp (S.A_sq_le ⟨t, ht⟩ p)).smul (by positivity)
  have hloew : H + CFC.log ((1 / 2 : ℝ) • (NormedSpace.exp M + NormedSpace.exp (-M))) ≤
      S.stateMat (Nat.le_of_succ_le ht) p := by
    have hst : S.stateMat (Nat.le_of_succ_le ht) p = H + (S.θ ^ 2 / 2) • S.V ⟨t, ht⟩ := by
      simp only [stateMat, H, S.tailSumV_eq_add_succ (Nat.lt_of_succ_le ht), smul_add]
      abel
    rw [hst]
    exact add_le_add_right ((log_midpoint_exp_neg_le_sq_div_two hM).2.trans hsq_le) H
  dsimp only [potential]
  linarith [hlieb.trans (trace_exp_mono_of_le (hH.add IsSelfAdjoint.log) hloew)]

/-- Initial potential upper bound `Φ 0 ≤ D * exp (θ ^ 2 * σ ^ 2 / 2 - θ * lam)` [Tropp2012]. -/
theorem potential_zero_le :
    S.potential (Nat.zero_le m) Fin.elim0 ≤
      (D : ℝ) * Real.exp (S.θ ^ 2 * S.σ ^ 2 / 2 - S.θ * S.lam) := by
  let c : ℝ := S.θ ^ 2 * S.σ ^ 2 / 2 - S.θ * S.lam
  have hY0 : S.stateMat (Nat.zero_le m) Fin.elim0 ≤ c • (1 : Matrix (Fin D) (Fin D) ℝ) := by
    have hV : (S.θ ^ 2 / 2) • ∑ s : Fin m, S.V s ≤
        (S.θ ^ 2 * S.σ ^ 2 / 2) • (1 : Matrix (Fin D) (Fin D) ℝ) := by
      have hsc := (Matrix.le_iff.mp S.sum_V_le).smul (show 0 ≤ S.θ ^ 2 / 2 by positivity)
      rw [smul_sub, ← Matrix.le_iff, smul_smul] at hsc
      simpa only [show S.θ ^ 2 / 2 * S.σ ^ 2 = S.θ ^ 2 * S.σ ^ 2 / 2 by ring] using hsc
    calc S.stateMat (Nat.zero_le m) Fin.elim0
        = -(S.θ * S.lam) • 1 + (S.θ ^ 2 / 2) • ∑ s : Fin m, S.V s := by
          simp [stateMat, prefixSumA, tailSumV]
      _ ≤ -(S.θ * S.lam) • 1 + (S.θ ^ 2 * S.σ ^ 2 / 2) • 1 := add_le_add_right hV _
      _ = c • 1 := by
          ext i j
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, c]
          ring
  have hexp_c :
      (NormedSpace.exp (c • (1 : Matrix (Fin D) (Fin D) ℝ))).trace = (D : ℝ) * Real.exp c := by
    rw [← CFC.real_exp_eq_normedSpace_exp
        (isHermitian_one.smul (IsSelfAdjoint.all c)).isSelfAdjoint,
      ← Algebra.algebraMap_eq_smul_one, cfc_algebraMap c Real.exp, Algebra.algebraMap_eq_smul_one,
      Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Fintype.card_fin]
    ring
  exact (trace_exp_mono_of_le (S.stateMat_isHermitian (Nat.zero_le m) Fin.elim0) hY0).trans_eq
    hexp_c

private theorem eigenvalues_sumA_lt {b : Fin m → Bool} (hpot : S.potential le_rfl b < 1)
    (i : Fin D) : (S.prefixSumA_isHermitian le_rfl b).eigenvalues i < S.lam := by
  have hM := S.prefixSumA_isHermitian le_rfl b
  have htail : S.tailSumV m = 0 := Finset.sum_eq_zero fun s _ => by simp [Nat.not_le_of_lt s.isLt]
  have hYm :
      S.stateMat le_rfl b =
        cfc (fun x : ℝ => -(S.θ * S.lam) + S.θ * x) (S.prefixSumA le_rfl b) := by
    rw [hM.cfc_affine (-(S.θ * S.lam)) S.θ, stateMat, htail, smul_zero, add_zero, neg_smul,
      add_comm, ← sub_eq_add_neg]
  have hexp_ym :
      S.potential le_rfl b = ∑ j : Fin D, Real.exp (S.θ * hM.eigenvalues j - S.θ * S.lam) := by
    rw [potential,
      ← CFC.real_exp_eq_normedSpace_exp (S.stateMat_isHermitian le_rfl b).isSelfAdjoint,
      hYm, ← cfc_comp Real.exp (fun x : ℝ => -(S.θ * S.lam) + S.θ * x) _ hM.isSelfAdjoint
        (by fun_prop) (by fun_prop)]
    simpa only [RCLike.re_to_real, Function.comp_apply, neg_add_eq_sub] using hM.re_trace_cfc _
  have hterm := (Finset.single_le_sum (fun j _ => (Real.exp_pos (S.θ * hM.eigenvalues j -
    S.θ * S.lam)).le) (Finset.mem_univ i)).trans_eq hexp_ym.symm
  exact (mul_lt_mul_iff_right₀ S.hθ).mp (by linarith [Real.exp_lt_one_iff.mp (hterm.trans_lt hpot)])

/-- If `Φ_m(b) < 1`, then for every nonzero vector `v`,
`v ⬝ᵥ (sumA b *ᵥ v) < lam * (v ⬝ᵥ v)`. -/
theorem dotProduct_sumA_lt {b : Fin m → Bool} (hpot : S.potential le_rfl b < 1)
    {v : Fin D → ℝ} (hv : v ≠ 0) : dotProduct v (S.sumA b *ᵥ v) < S.lam * dotProduct v v := by
  let hM := S.prefixSumA_isHermitian le_rfl b
  let U : Matrix (Fin D) (Fin D) ℝ := hM.eigenvectorUnitary
  let w : Fin D → ℝ := Uᴴ *ᵥ v
  have hUU : (Uᴴ)ᴴ * Uᴴ = 1 := by
    rw [conjTranspose_conjTranspose]
    exact Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hw_norm : ∑ i : Fin D, w i ^ 2 = v ⬝ᵥ v := by
    simpa only [w, Real.norm_eq_abs, sq_abs, RCLike.re_to_real, star_trivial] using
      sum_norm_sq_isometry_mulVec hUU v
  have hw_ne : w ≠ 0 := by
    intro h0
    have hvv : v ⬝ᵥ v = 0 := by
      simpa only [h0, Pi.zero_apply, zero_pow two_ne_zero, sum_const_zero] using hw_norm.symm
    exact hv (dotProduct_self_eq_zero.mp hvv)
  have hquad : v ⬝ᵥ (S.sumA b *ᵥ v) = ∑ i : Fin D, hM.eigenvalues i * w i ^ 2 := by
    have h := hM.re_star_dotProduct_cfc_mulVec id v
    rw [cfc_id ℝ _ hM.isSelfAdjoint] at h
    simpa only [sumA, w, U, RCLike.re_to_real, star_trivial, id_eq, Real.norm_eq_abs,
      sq_abs] using h
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw_ne
  have hstrict := Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_right
      (S.eigenvalues_sumA_lt hpot i).le (sq_nonneg _))
    ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_right (S.eigenvalues_sumA_lt hpot i₀)
      (sq_pos_of_ne_zero hi₀)⟩
  rw [hquad]
  exact hstrict.trans_eq (by rw [← Finset.mul_sum, hw_norm])

private theorem sum_potential_prefix_le :
    ∀ (t : ℕ) (ht : t ≤ m),
      ∑ p : Fin t → Bool, S.potential ht p ≤ (2 : ℝ) ^ t * S.potential (Nat.zero_le m) Fin.elim0
  | 0, _ => by
    rw [Fintype.sum_eq_single Fin.elim0 fun p hp => (hp (Subsingleton.elim p Fin.elim0)).elim,
      pow_zero, one_mul]
  | t + 1, ht => by
    let e : (Fin t → Bool) × Bool ≃ (Fin (t + 1) → Bool) :=
      { toFun := fun q => Fin.snoc q.1 q.2
        invFun := fun p => (Fin.init p, p (Fin.last t))
        left_inv := fun ⟨p, c⟩ => Prod.ext (by simp) (by simp)
        right_inv := fun p => Fin.snoc_init_self p }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hstep : ∀ p : Fin t → Bool,
        ∑ c : Bool, S.potential ht (Fin.snoc p c) ≤
          2 * S.potential (Nat.le_of_succ_le ht) p := fun p => by
      have havg := S.potential_step_avg_le ht p
      simp only [Fintype.sum_bool]
      linarith
    calc ∑ p : Fin t → Bool, ∑ c : Bool, S.potential ht (Fin.snoc p c)
        ≤ ∑ p : Fin t → Bool, 2 * S.potential (Nat.le_of_succ_le ht) p :=
          Finset.sum_le_sum fun p _ => hstep p
      _ = 2 * ∑ p : Fin t → Bool, S.potential (Nat.le_of_succ_le ht) p := by
          rw [← Finset.mul_sum]
      _ ≤ 2 * ((2 : ℝ) ^ t * S.potential (Nat.zero_le m) Fin.elim0) :=
          mul_le_mul_of_nonneg_left (sum_potential_prefix_le t (Nat.le_of_succ_le ht))
            (by norm_num)
      _ = (2 : ℝ) ^ (t + 1) * S.potential (Nat.zero_le m) Fin.elim0 := by
          rw [pow_succ', mul_assoc]

/-- **Supermartingale sum bound over uniform signs** [Tropp2012]:
`∑ b : Fin m → Bool, Φ_m(b) ≤ 2 ^ m * Φ_0`. -/
theorem sum_potential_le :
    ∑ b : Fin m → Bool, S.potential le_rfl b ≤
      (2 : ℝ) ^ m * S.potential (Nat.zero_le m) Fin.elim0 :=
  S.sum_potential_prefix_le m le_rfl

/-- **Matrix Azuma tail count bound over uniform Rademacher signs** [Tropp2012], [Freedman1975]:
the number of sign sequences `b : Fin m → Bool` for which `sumA b` achieves Rayleigh quotient at
least `lam` on some nonzero vector is at most `2 ^ m * D * exp (θ ^ 2 * σ ^ 2 / 2 - θ * lam)`. -/
theorem ncard_exceed_lam_le :
    ({b : Fin m → Bool |
        ∃ v : Fin D → ℝ, v ≠ 0 ∧ S.lam * dotProduct v v ≤ dotProduct v (S.sumA b *ᵥ v)}.ncard :
      ℝ) ≤ (2 : ℝ) ^ m * ((D : ℝ) * Real.exp (S.θ ^ 2 * S.σ ^ 2 / 2 - S.θ * S.lam)) := by
  classical
  set B : Set (Fin m → Bool) := {b : Fin m → Bool |
    ∃ v : Fin D → ℝ, v ≠ 0 ∧ S.lam * dotProduct v v ≤ dotProduct v (S.sumA b *ᵥ v)}
  have hbad_ge : ∀ b ∈ B.toFinset, (1 : ℝ) ≤ S.potential le_rfl b := by
    intro b hb
    obtain ⟨v, hv, hle⟩ := Set.mem_toFinset.mp hb
    by_contra hlt
    exact absurd (S.dotProduct_sumA_lt (lt_of_not_ge hlt) hv) (not_lt_of_ge hle)
  rw [Set.ncard_eq_toFinset_card' B]
  calc (#B.toFinset : ℝ) = ∑ _b ∈ B.toFinset, (1 : ℝ) := by simp
    _ ≤ ∑ b ∈ B.toFinset, S.potential le_rfl b := Finset.sum_le_sum hbad_ge
    _ ≤ ∑ b : Fin m → Bool, S.potential le_rfl b :=
        Finset.sum_le_univ_sum_of_nonneg fun b => S.potential_nonneg le_rfl b
    _ ≤ (2 : ℝ) ^ m * S.potential (Nat.zero_le m) Fin.elim0 := S.sum_potential_le
    _ ≤ (2 : ℝ) ^ m * ((D : ℝ) * Real.exp (S.θ ^ 2 * S.σ ^ 2 / 2 - S.θ * S.lam)) :=
        mul_le_mul_of_nonneg_left S.potential_zero_le (by positivity)

end MartingaleSchedule

end Schedule

section GreedySelection

variable {ι : Type*} [Fintype ι] {D : ι → ℕ} {m : ℕ}

private noncomputable def greedyPrefix (S : ∀ α : ι, MartingaleSchedule (D α) m) :
    (t : ℕ) → t ≤ m → (Fin t → Bool)
  | 0, _ => Fin.elim0
  | t + 1, ht =>
    let p := greedyPrefix S t (Nat.le_of_succ_le ht)
    if (∑ α : ι, (S α).potential ht (Fin.snoc p false)) ≤
        ∑ α : ι, (S α).potential ht (Fin.snoc p true)
    then Fin.snoc p false else Fin.snoc p true

/-- Complete greedy sign assignment `ε ∈ {±1}^m` chosen by minimizing total potential at each
step (method of conditional expectations). -/
noncomputable def greedySigns (S : ∀ α : ι, MartingaleSchedule (D α) m) : Fin m → Bool :=
  greedyPrefix S m le_rfl

private theorem greedyPrefix_potential_le (S : ∀ α : ι, MartingaleSchedule (D α) m) :
    ∀ (t : ℕ) (ht : t ≤ m),
      ∑ α : ι, (S α).potential ht (greedyPrefix S t ht) ≤
        ∑ α : ι, (S α).potential (Nat.zero_le m) Fin.elim0
  | 0, _ => le_rfl
  | t + 1, ht => by
    let p := greedyPrefix S t (Nat.le_of_succ_le ht)
    have ih := greedyPrefix_potential_le S t (Nat.le_of_succ_le ht)
    have havg : (∑ α : ι, (S α).potential ht (Fin.snoc p false) +
        ∑ α : ι, (S α).potential ht (Fin.snoc p true)) / 2 ≤
        ∑ α : ι, (S α).potential (Nat.le_of_succ_le ht) p := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_le_sum fun α _ => (S α).potential_step_avg_le ht p
    have hstep : ∑ α : ι, (S α).potential ht (greedyPrefix S (t + 1) ht) ≤
        ∑ α : ι, (S α).potential (Nat.le_of_succ_le ht) p := by
      dsimp only [greedyPrefix]
      split_ifs <;> linarith
    exact hstep.trans ih

/-- If the initial total potential across `S` is strictly less than `1`, then `greedySigns S`
makes every individual schedule potential strictly less than `1` [Tropp2012]. -/
theorem greedySigns_potential_lt_one (S : ∀ α : ι, MartingaleSchedule (D α) m)
    (hinit : ∑ α : ι, (S α).potential (Nat.zero_le m) Fin.elim0 < 1) (α : ι) :
    (S α).potential le_rfl (greedySigns S) < 1 := by
  have hsum : ∑ β : ι, (S β).potential le_rfl (greedySigns S) < 1 :=
    (greedyPrefix_potential_le S m le_rfl).trans_lt hinit
  have hle : (S α).potential le_rfl (greedySigns S) ≤
      ∑ β : ι, (S β).potential le_rfl (greedySigns S) :=
    Finset.single_le_sum (fun β _ => (S β).potential_nonneg le_rfl (greedySigns S))
      (Finset.mem_univ α)
  exact hle.trans_lt hsum

end GreedySelection

end Cslib.ForMathlib.Matrix
