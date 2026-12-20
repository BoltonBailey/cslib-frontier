/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Exponential
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Compound
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Square-Root Cordes Inequality and the Golden–Thompson Trace Inequality

For arbitrary finite-dimensional complex Hermitian matrices `A` and `B`, the **Golden–Thompson
inequality** [Forrester and Thompson, Section 1, equation (1.1)][ForresterThompson2014] asserts
that `Tr(exp (A + B)) ≤ Tr(exp A * exp B)`.

## Real-trace convention

On `Matrix ι ι ℂ`, `Matrix.trace` takes values in `ℂ`. For Hermitian `A` and `B`, both
`NormedSpace.exp (A + B)` and `NormedSpace.exp A * NormedSpace.exp B` have real, nonnegative trace:
both `exp A` and `exp B` (as well as `exp (A + B)`) are positive semidefinite by
`Matrix.IsHermitian.posSemidef_exp`, so `hA.posSemidef_exp.trace_mul_nonneg hB.posSemidef_exp`
(`Matrix.PosSemidef.trace_mul_nonneg`) shows `0 ≤ (exp A * exp B).trace` (in particular, its
imaginary part vanishes) even when `A` and `B` do not commute. Accordingly,
`Matrix.trace_exp_add_le_trace_exp_mul_exp` states the exact real inequality via `Complex.re`.

## Proof outline and scope of the square-root Cordes inequality

1. **Square-root Cordes inequality** (`Matrix.PosSemidef.l2_opNorm_sqrt_mul_sqrt_sq_le`): we prove
   the `p = 1 / 2` square-root case `‖CFC.sqrt A * CFC.sqrt B‖ ^ 2 ≤ ‖A * B‖` of Cordes' operator
   norm inequality `‖A ^ p * B ^ p‖ ≤ ‖A * B‖ ^ p` (`0 < p ≤ 1`)
   [Fujii, Mićić Hot, Pečarić, and Seo, Theorem 5.10][FujiiMicicHotPecaricSeo2012] for positive
   semidefinite complex matrices `A` and `B`, comparing the `C⋆`-norm of `√A * √B` to the spectral
   radius of `√B * A * √B` and rotating cyclically to `A * B`.
2. **Dyadic Lie–Trotter norm bound**: iterating the square-root Cordes inequality along dyadic
   steps `2 ^ (r + 1)` and passing to the limit via `Matrix.tendsto_lieTrotter` through any
   continuous multiplicative `⋆`-preserving, positive-semidefinite-preserving matrix map `Φ`
   bounds `‖Φ (exp (A + B))‖ ≤ ‖Φ (exp (A / 2) * exp B * exp (A / 2))‖`. Taking `Φ = id` (plus one
   more application of square-root Cordes) yields the `L²` operator-norm inequality
   `‖exp (A + B)‖ ≤ ‖exp A * exp B‖` (`Matrix.l2_opNorm_exp_add_le_l2_opNorm_exp_mul_exp`,
   [ForresterThompson2014, Section 3, p. 8, equation (3.17), `p → ∞`]); taking
   `Φ = Matrix.compoundMatrix k` yields weak log-majorization between the eigenvalues of
   `exp (A + B)` and `exp (A / 2) * exp B * exp (A / 2)`.
3. **Trace comparison**: convexity of `Real.exp` combined with Abel summation converts weak
   log-majorization into the eigenvalue-sum (trace) inequality on `Fin d`, and
   `Matrix.reindex_exp` transports the result to any `[Fintype ι] [DecidableEq ι]`.

## Main results

* `Matrix.PosSemidef.l2_opNorm_sqrt_mul_sqrt_sq_le`: the square-root Cordes inequality
  `‖CFC.sqrt A * CFC.sqrt B‖ ^ 2 ≤ ‖A * B‖` for positive semidefinite complex matrices
  [FujiiMicicHotPecaricSeo2012, Section 5.2, Theorem 5.10 (`p = 1 / 2`)].
* `Matrix.l2_opNorm_exp_add_le_l2_opNorm_exp_mul_exp`: spectral-norm exponential inequality
  `‖exp (A + B)‖ ≤ ‖exp A * exp B‖` for Hermitian matrices `A, B`
  [ForresterThompson2014, Section 3, p. 8, equation (3.17), `p → ∞`].
* `Matrix.trace_exp_add_le_trace_exp_mul_exp`: the Golden–Thompson trace inequality
  `(exp (A + B)).trace.re ≤ (exp A * exp B).trace.re` for Hermitian complex matrices `A, B`
  [ForresterThompson2014, Section 1, equation (1.1)].

## References

* [P. J. Forrester, C. J. Thompson, *The Golden–Thompson inequality — historical aspects and
  random matrix applications*][ForresterThompson2014]
* [M. Fujii, J. Mićić Hot, J. Pečarić, Y. Seo, *Recent Developments of Mond–Pečarić Method in
  Operator Inequalities*][FujiiMicicHotPecaricSeo2012]
-/

public section

namespace Matrix

open Finset Filter Topology
open Cslib.ForMathlib.Matrix (continuous_compoundMatrix)
open Cslib.ForMathlib.Matrix.PosSemidef (l2_opNorm_compoundMatrix_eq_prod_sortDesc)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-! ### Square-root Cordes inequality and shared dyadic norm bound -/

/-- **Square-root Cordes inequality** (`p = 1 / 2` case of
[Fujii, Mićić Hot, Pečarić, and Seo, Section 5.2, Theorem 5.10][FujiiMicicHotPecaricSeo2012]):
for positive semidefinite complex matrices `A` and `B`,
`‖CFC.sqrt A * CFC.sqrt B‖ ^ 2 ≤ ‖A * B‖` in the `L2Operator` norm. -/
theorem PosSemidef.l2_opNorm_sqrt_mul_sqrt_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ‖CFC.sqrt A * CFC.sqrt B‖ ^ 2 ≤ ‖A * B‖ := by
  have hP : IsSelfAdjoint (CFC.sqrt A) := (CFC.sqrt_nonneg A).isSelfAdjoint
  have hQ : IsSelfAdjoint (CFC.sqrt B) := (CFC.sqrt_nonneg B).isSelfAdjoint
  have hstar : star (CFC.sqrt A * CFC.sqrt B) * (CFC.sqrt A * CFC.sqrt B) =
      CFC.sqrt B * (A * CFC.sqrt B) := by
    rw [star_mul, hP.star_eq, hQ.star_eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc (CFC.sqrt A), CFC.sqrt_mul_sqrt_self A hA.nonneg]
  have hrad : spectralRadius ℂ (CFC.sqrt B * (A * CFC.sqrt B)) = spectralRadius ℂ (A * B) := by
    have hq : quasispectrum ℂ (CFC.sqrt B * (A * CFC.sqrt B)) = quasispectrum ℂ (A * B) := by
      simpa only [Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self B hB.nonneg] using
        quasispectrum.mul_comm (R := ℂ) (CFC.sqrt B) (A * CFC.sqrt B)
    simp only [spectralRadius, hq]
  have hle : spectralRadius ℂ (A * B) ≤ ‖A * B‖ₑ := spectralRadius_le_eNorm ℂ (A * B)
  rw [show ‖CFC.sqrt A * CFC.sqrt B‖ ^ 2 =
      (spectralRadius ℂ (star (CFC.sqrt A * CFC.sqrt B) * (CFC.sqrt A * CFC.sqrt B))).toReal from
      (CStarAlgebra.toReal_spectralRadius_star_mul_self_eq_norm_sq _).symm, hstar, hrad]
  exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg _) (hle.trans_eq (ofReal_norm _).symm)

private theorem exp_half_smul_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ℝ) (H : Matrix ι ι ℂ) :
    NormedSpace.exp ((r / 2) • H) * NormedSpace.exp ((r / 2) • H) = NormedSpace.exp (r • H) := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul, add_halves]

/-- Shared `C⋆`-norm squaring identity `‖Φ (exp (A / 2)) * Φ (exp (B / 2))‖ ^ 2 =
‖Φ (exp (A / 2) * exp B * exp (A / 2))‖`. -/
private theorem l2_opNorm_map_exp_half_mul_sq {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Φ : Matrix ι ι ℂ → Matrix κ κ ℂ)
    (hΦ_mul : ∀ X Y, Φ (X * Y) = Φ X * Φ Y) (hΦ_conj : ∀ X, Φ Xᴴ = (Φ X)ᴴ)
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ‖Φ (NormedSpace.exp ((2 : ℝ)⁻¹ • A)) * Φ (NormedSpace.exp ((2 : ℝ)⁻¹ • B))‖ ^ 2 =
      ‖Φ (NormedSpace.exp ((1 / 2 : ℝ) • A) * NormedSpace.exp B *
        NormedSpace.exp ((1 / 2 : ℝ) • A))‖ := by
  let S := Φ (NormedSpace.exp ((2 : ℝ)⁻¹ • A)) * Φ (NormedSpace.exp ((2 : ℝ)⁻¹ • B))
  have hB2 : NormedSpace.exp ((2 : ℝ)⁻¹ • B) * NormedSpace.exp ((2 : ℝ)⁻¹ • B) =
      NormedSpace.exp B := by simpa [one_div] using exp_half_smul_mul_self 1 B
  rw [show ‖S‖ ^ 2 = ‖S * Sᴴ‖ by
    rw [sq, ← l2_opNorm_conjTranspose S, ← l2_opNorm_conjTranspose_mul_self Sᴴ,
      conjTranspose_conjTranspose]]
  simp only [S, one_div, conjTranspose_mul, ← hΦ_conj, (hA.smul (.all _)).exp.eq,
    (hB.smul (.all _)).exp.eq, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Φ (NormedSpace.exp ((2 : ℝ)⁻¹ • B))), ← hΦ_mul, hB2, ← hΦ_mul, ← hΦ_mul]

/-- Shared dyadic Cordes norm induction through any multiplicative, PSD-preserving matrix map `Φ`:
`‖Φ (exp (2^{-(r+1)} • A)) * Φ (exp (2^{-(r+1)} • B))‖ ^ (2 ^ r) ≤
‖Φ (exp (2⁻¹ • A)) * Φ (exp (2⁻¹ • B))‖`. -/
private theorem l2_opNorm_map_exp_dyadic_le {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Φ : Matrix ι ι ℂ → Matrix κ κ ℂ)
    (hΦ_mul : ∀ X Y, Φ (X * Y) = Φ X * Φ Y)
    (hΦ_psd : ∀ {X}, X.PosSemidef → (Φ X).PosSemidef)
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∀ r : ℕ,
      ‖Φ (NormedSpace.exp (((2 : ℝ) ^ (r + 1))⁻¹ • A)) *
          Φ (NormedSpace.exp (((2 : ℝ) ^ (r + 1))⁻¹ • B))‖ ^ (2 ^ r) ≤
        ‖Φ (NormedSpace.exp ((2 : ℝ)⁻¹ • A)) * Φ (NormedSpace.exp ((2 : ℝ)⁻¹ • B))‖
  | 0 => by simp
  | r + 1 => by
    have hsqrt {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
        CFC.sqrt (Φ (NormedSpace.exp (((2 : ℝ) ^ (r + 1))⁻¹ • H))) =
          Φ (NormedSpace.exp (((2 : ℝ) ^ (r + 2))⁻¹ • H)) := by
      refine CFC.sqrt_unique ?_ (hΦ_psd (hH.smul (.all _)).posSemidef_exp).nonneg
      rw [← hΦ_mul, show ((2 : ℝ) ^ (r + 2))⁻¹ = ((2 : ℝ) ^ (r + 1))⁻¹ / 2 by ring,
        exp_half_smul_mul_self]
    have hcord :=
      (hΦ_psd (hA.smul (.all (((2 : ℝ) ^ (r + 1))⁻¹))).posSemidef_exp).l2_opNorm_sqrt_mul_sqrt_sq_le
        (hΦ_psd (hB.smul (.all (((2 : ℝ) ^ (r + 1))⁻¹))).posSemidef_exp)
    rw [hsqrt hA, hsqrt hB] at hcord
    refine (?_ : _ ≤ _).trans (l2_opNorm_map_exp_dyadic_le Φ hΦ_mul hΦ_psd hA hB r)
    rw [pow_succ' 2 r, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) hcord _

/-- Shared Lie–Trotter + dyadic Cordes inequality through a continuous multiplicative `⋆`- and
PSD-preserving matrix map `Φ`. -/
private theorem l2_opNorm_map_exp_add_le {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Φ : Matrix ι ι ℂ → Matrix κ κ ℂ)
    (hΦ_one : Φ 1 = 1) (hΦ_mul : ∀ X Y, Φ (X * Y) = Φ X * Φ Y)
    (hΦ_conj : ∀ X, Φ Xᴴ = (Φ X)ᴴ) (hΦ_psd : ∀ {X}, X.PosSemidef → (Φ X).PosSemidef)
    (hΦ_cont : Continuous Φ) {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ‖Φ (NormedSpace.exp (A + B))‖ ≤
      ‖Φ (NormedSpace.exp ((1 / 2 : ℝ) • A) * NormedSpace.exp B *
        NormedSpace.exp ((1 / 2 : ℝ) • A))‖ := by
  have hΦ_pow (X : Matrix ι ι ℂ) (m : ℕ) : Φ (X ^ m) = Φ X ^ m := by
    induction m with
    | zero => simp [hΦ_one]
    | succ m ih => rw [pow_succ, hΦ_mul, ih, pow_succ]
  have hpow2 : Tendsto (fun r : ℕ => 2 ^ (r + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1)
  have htend := ((hΦ_cont.tendsto _).comp ((tendsto_lieTrotter A B).comp hpow2)).norm
  rw [← l2_opNorm_map_exp_half_mul_sq Φ hΦ_mul hΦ_conj hA hB]
  refine le_of_tendsto htend (Eventually.of_forall fun r => ?_)
  dsimp only [Function.comp_def]
  rw [hΦ_pow, Nat.cast_pow, Nat.cast_ofNat, hΦ_mul]
  calc ‖(Φ (NormedSpace.exp (((2 : ℝ) ^ (r + 1))⁻¹ • A)) *
          Φ (NormedSpace.exp (((2 : ℝ) ^ (r + 1))⁻¹ • B))) ^ (2 ^ (r + 1))‖
      ≤ (‖Φ (NormedSpace.exp (((2 : ℝ) ^ (r + 1))⁻¹ • A)) *
          Φ (NormedSpace.exp (((2 : ℝ) ^ (r + 1))⁻¹ • B))‖ ^ (2 ^ r)) ^ 2 := by
        rw [← pow_mul, mul_comm (2 ^ r) 2, ← pow_succ']
        exact norm_pow_le' _ (by positivity)
    _ ≤ _ :=
        pow_le_pow_left₀ (by positivity) (l2_opNorm_map_exp_dyadic_le Φ hΦ_mul hΦ_psd hA hB r) 2

/-- **Spectral-norm exponential inequality**
[Forrester and Thompson, Section 3, p. 8, equation (3.17), `p → ∞`][ForresterThompson2014]: for
Hermitian complex matrices `A` and `B`,
`‖NormedSpace.exp (A + B)‖ ≤ ‖NormedSpace.exp A * NormedSpace.exp B‖` in the `L2Operator` norm. -/
theorem l2_opNorm_exp_add_le_l2_opNorm_exp_mul_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ‖NormedSpace.exp (A + B)‖ ≤ ‖NormedSpace.exp A * NormedSpace.exp B‖ := by
  have h1 := l2_opNorm_map_exp_add_le id rfl (fun _ _ => rfl) (fun _ => rfl) id continuous_id hA hB
  have h2 := (l2_opNorm_map_exp_half_mul_sq id (fun _ _ => rfl) (fun _ => rfl) hA hB).symm
  have hsqrt {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
      CFC.sqrt (NormedSpace.exp H) = NormedSpace.exp ((2 : ℝ)⁻¹ • H) :=
    CFC.sqrt_unique (by simpa [one_div] using exp_half_smul_mul_self 1 H)
      (hH.smul (.all _)).posSemidef_exp.nonneg
  have hcord := hA.posSemidef_exp.l2_opNorm_sqrt_mul_sqrt_sq_le hB.posSemidef_exp
  rw [hsqrt hA, hsqrt hB] at hcord
  exact (h1.trans_eq h2).trans hcord

/-! ### Weak log-majorization and the Golden–Thompson trace inequality -/

/-- If `x : Fin d → ℝ` is antitone and every initial-segment partial sum of `x` is at most the
corresponding partial sum of `y`, then `∑ i, exp (x i) ≤ ∑ i, exp (y i)`. -/
private theorem sum_exp_le_of_antitone_of_sum_le {d : ℕ} {x y : Fin d → ℝ} (hx : Antitone x)
    (hsum : ∀ k ≤ d, (∑ i with i.val < k, x i) ≤ ∑ i with i.val < k, y i) :
    ∑ i, Real.exp (x i) ≤ ∑ i, Real.exp (y i) := by
  rcases d with _ | m
  · simp
  let S (k : ℕ) : ℝ := ∑ i : Fin (m + 1) with i.val < k, (x i - y i)
  have hS (k : ℕ) (hk : k ≤ m + 1) : S k ≤ 0 := by
    simpa [S, sum_sub_distrib] using hsum k hk
  have hdiff (i : Fin (m + 1)) : x i - y i = S (i.val + 1) - S i.val := by
    have hfilt : univ.filter (fun j : Fin (m + 1) => j.val < i.val + 1) =
        insert i (univ.filter fun j : Fin (m + 1) => j.val < i.val) := by
      ext j; simp [Fin.ext_iff]; omega
    dsimp only [S]
    rw [hfilt, sum_insert (by simp)]
    ring
  let p (k : ℕ) : ℝ := if hk : k < m + 1 then Real.exp (x ⟨k, hk⟩) else 0
  have hlin : ∑ i, Real.exp (x i) * (x i - y i) ≤ 0 := by
    have hfin : (∑ i, Real.exp (x i) * (x i - y i)) =
        ∑ k ∈ range (m + 1), p k * (S (k + 1) - S k) :=
      sum_bij (fun i _ => i.val) (fun i _ => mem_range.mpr i.isLt)
        (fun _ _ _ _ h => Fin.ext h)
        (fun k hk => ⟨⟨k, mem_range.mp hk⟩, mem_univ _, rfl⟩)
        (fun i _ => by simp only [p, i.isLt, ↓reduceDIte, Fin.eta, hdiff i])
    have habel : (∑ k ∈ range (m + 1), p k * (S (k + 1) - S k)) =
        p m * S (m + 1) + ∑ k ∈ range m, (p k - p (k + 1)) * S (k + 1) := by
      simp_rw [mul_sub]
      rw [sum_sub_distrib, sum_range_succ, sum_range_succ', show S 0 = 0 by simp [S],
        mul_zero, add_zero, add_comm _ (p m * S (m + 1)), add_sub_assoc, ← sum_sub_distrib]
      simp_rw [sub_mul]
    have htail : p m * S (m + 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by simp [p, Real.exp_nonneg]) (hS (m + 1) le_rfl)
    have hmid : ∑ k ∈ range m, (p k - p (k + 1)) * S (k + 1) ≤ 0 :=
      sum_nonpos fun k hk => by
        have hk' : k < m := mem_range.mp hk
        have h1 : k < m + 1 := Nat.lt_succ_of_lt hk'
        have h2 : k + 1 < m + 1 := Nat.succ_lt_succ hk'
        refine mul_nonpos_of_nonneg_of_nonpos ?_ (hS (k + 1) h2.le)
        simp only [p, h1, h2, ↓reduceDIte, sub_nonneg, Real.exp_le_exp]
        exact hx (Fin.le_def.mpr (Nat.le_succ k))
    linarith
  have htang (i : Fin (m + 1)) :
      Real.exp (x i) - Real.exp (y i) ≤ Real.exp (x i) * (x i - y i) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y i - x i)) (Real.exp_nonneg (x i))
    rw [← Real.exp_add, add_sub_cancel] at h
    linarith
  have hdiff_sum : (∑ i, Real.exp (x i)) - ∑ i, Real.exp (y i) ≤
      ∑ i, Real.exp (x i) * (x i - y i) := by
    rw [← sum_sub_distrib]
    exact sum_le_sum fun i _ => htang i
  linarith

/-- Shared log-product to initial-segment log-sum identity for a strictly positive spectrum on
`Fin d`. -/
private theorem sum_filter_lt_log_eq_log_prod {d k : ℕ} (hk : k ≤ d) {s : Fin d → ℝ}
    (hs : ∀ j, 0 < s j) :
    (∑ i : Fin d with i.val < k, Real.log (s i)) =
      Real.log (∏ j : Fin k, s ⟨j.val, j.isLt.trans_le hk⟩) := by
  rw [Real.log_prod fun j _ => (hs _).ne']
  exact sum_bij (fun i hi => ⟨i.val, (mem_filter.mp hi).right⟩) (fun _ _ => mem_univ _)
    (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
    (fun j _ => ⟨⟨j.val, j.isLt.trans_le hk⟩, mem_filter.mpr ⟨mem_univ _, j.isLt⟩, rfl⟩)
    (fun _ _ => rfl)

private theorem sum_exp_log_sortDesc_eq_re_trace {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.PosSemidef) (hpos : ∀ i, 0 < hM.isHermitian.eigenvalues i) :
    (∑ j : Fin d, Real.exp (Real.log
      (hM.isHermitian.eigenvalues (Tuple.sortDesc hM.isHermitian.eigenvalues j)))) =
      M.trace.re := by
  simp_rw [Real.exp_log (hpos _)]
  rw [Equiv.sum_comp (Tuple.sortDesc hM.isHermitian.eigenvalues) hM.isHermitian.eigenvalues]
  simpa [Complex.re_sum] using congrArg Complex.re hM.isHermitian.trace_eq_sum_eigenvalues.symm

private theorem trace_exp_add_le_trace_exp_mul_exp_fin {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (NormedSpace.exp (A + B)).trace.re ≤ (NormedSpace.exp A * NormedSpace.exp B).trace.re := by
  let P := NormedSpace.exp (A + B)
  let Ah := NormedSpace.exp ((1 / 2 : ℝ) • A)
  let Q := Ah * NormedSpace.exp B * Ah
  have hP : P.PosSemidef := (hA.add hB).posSemidef_exp
  have hQ : Q.PosSemidef := by
    simpa only [Q, Ah, (hA.smul (.all (1 / 2 : ℝ))).exp.eq] using
      hB.posSemidef_exp.mul_mul_conjTranspose_same Ah
  have hP_pos : ∀ i, 0 < hP.isHermitian.eigenvalues i :=
    (hP.posDef_iff_isUnit.mpr (Matrix.isUnit_exp _)).eigenvalues_pos
  have hQ_pos : ∀ i, 0 < hQ.isHermitian.eigenvalues i :=
    (hQ.posDef_iff_isUnit.mpr
      (((Matrix.isUnit_exp _).mul (Matrix.isUnit_exp _)).mul (Matrix.isUnit_exp _))).eigenvalues_pos
  let sP (j : Fin d) : ℝ :=
    hP.isHermitian.eigenvalues (Tuple.sortDesc hP.isHermitian.eigenvalues j)
  let sQ (j : Fin d) : ℝ :=
    hQ.isHermitian.eigenvalues (Tuple.sortDesc hQ.isHermitian.eigenvalues j)
  have hmaj (k : ℕ) (hk : k ≤ d) :
      (∑ i : Fin d with i.val < k, Real.log (sP i)) ≤
        ∑ i : Fin d with i.val < k, Real.log (sQ i) := by
    rw [sum_filter_lt_log_eq_log_prod hk (fun _ => hP_pos _),
      sum_filter_lt_log_eq_log_prod hk (fun _ => hQ_pos _)]
    have hck := l2_opNorm_map_exp_add_le (compoundMatrix k) (compoundMatrix_one k)
      (compoundMatrix_mul k) (compoundMatrix_conjTranspose k)
      (Cslib.ForMathlib.Matrix.PosSemidef.compoundMatrix k) (continuous_compoundMatrix k) hA hB
    rw [l2_opNorm_compoundMatrix_eq_prod_sortDesc hk hP,
      l2_opNorm_compoundMatrix_eq_prod_sortDesc hk hQ] at hck
    exact Real.log_le_log (prod_pos fun _ _ => hP_pos _) hck
  have hkar := sum_exp_le_of_antitone_of_sum_le
    (fun _ _ hij => Real.log_le_log (hP_pos _)
      (Tuple.antitone_sortDesc hP.isHermitian.eigenvalues hij)) hmaj
  rw [sum_exp_log_sortDesc_eq_re_trace hP hP_pos,
    sum_exp_log_sortDesc_eq_re_trace hQ hQ_pos] at hkar
  have hAh2 : Ah * Ah = NormedSpace.exp A := by simpa [Ah] using exp_half_smul_mul_self 1 A
  rwa [show Q.trace = (NormedSpace.exp A * NormedSpace.exp B).trace by
    dsimp only [Q]; rw [trace_mul_cycle, hAh2]] at hkar

/-- **Golden–Thompson trace inequality**
[Forrester and Thompson, Section 1, equation (1.1)][ForresterThompson2014]: for Hermitian complex
matrices `A` and `B` on any finite index type `ι`,
`(NormedSpace.exp (A + B)).trace.re ≤ (NormedSpace.exp A * NormedSpace.exp B).trace.re`. Both
traces are real and nonnegative (by `Matrix.IsHermitian.posSemidef_exp` and
`Matrix.PosSemidef.trace_mul_nonneg`). -/
theorem trace_exp_add_le_trace_exp_mul_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (NormedSpace.exp (A + B)).trace.re ≤ (NormedSpace.exp A * NormedSpace.exp B).trace.re := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let F := reindexStarAlgEquiv ℂ ℂ e
  have htr (M : Matrix ι ι ℂ) : M.trace = (reindex e e M).trace := by
    simpa [Matrix.trace, diag_apply] using (e.symm.sum_comp fun i : ι => M i i).symm
  have hlhs : (NormedSpace.exp (A + B)).trace =
      (NormedSpace.exp (reindex e e A + reindex e e B)).trace := by
    rw [htr, reindex_exp]; rfl
  have hrhs : (NormedSpace.exp A * NormedSpace.exp B).trace =
      (NormedSpace.exp (reindex e e A) * NormedSpace.exp (reindex e e B)).trace := by
    rw [htr, show reindex e e (NormedSpace.exp A * NormedSpace.exp B) =
      reindex e e (NormedSpace.exp A) * reindex e e (NormedSpace.exp B) from F.map_mul _ _,
      reindex_exp, reindex_exp]
  rw [hlhs, hrhs]
  exact trace_exp_add_le_trace_exp_mul_exp_fin (hA.submatrix e.symm) (hB.submatrix e.symm)

end Matrix
