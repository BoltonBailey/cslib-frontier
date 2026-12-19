/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Complex.DivisorCanonicalProduct
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Foundations.Analysis.Complex.EntireZeroCounting
import Mathlib.Analysis.Complex.Liouville

/-!
# Divisor-index summability from finite-order exponential growth

This file bridges the weighted nonzero-divisor summability theorem in
`CslibFrontier.Foundations.Analysis.Complex.EntireZeroCounting` (`{z : ℂ // z ≠ 0}` weighted by
`(MeromorphicOn.divisor f Set.univ z : ℝ)`) to the multiplicity-indexed type
`DivisorZeroIndex₀ f Set.univ` required by `divisorCanonicalProduct`.

This is an intermediate building block supporting Hadamard factorization ([Hadamard1893],
Part II, §§26–28, pp. 198–204), supplying the canonical-product convergence input from
finite-order exponential growth without re-proving Jensen's formula or dyadic-shell bounds. Full
finite-order Hadamard factorization is tracked in #18689.

Adapted from `AlexKontorovich/PrimeNumberTheoremAnd` (commit
`471f10c8164d59ed782680c5cd5d884e632e43c9`, Apache-2.0; source module
`PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.HadamardFactorization.Summability`), delegating
all Jensen and dyadic-shell estimates to `EntireZeroCounting`, adopting `EntireZeroCounting`'s
exponential-growth hypothesis `‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)` (while dropping
`∃ z, f z ≠ 0` and `0 ≤ ρ`, since negative-order entire functions are constant by Liouville's
theorem), and removing the unnecessary nonnegativity hypothesis on `g : ℂ → ℝ` in
`summable_divisorZeroIndex₀_iff`.

## Main results

* `Cslib.ForMathlib.Complex.summable_divisorZeroIndex₀_iff`: equivalence between summability of
  `g : ℂ → ℝ` over `DivisorZeroIndex₀ f U` and `.toNat`-weighted summability over
  `{z : ℂ // z ≠ 0}`.
* `Cslib.ForMathlib.Complex.summable_norm_inv_rpow_divisorZeroIndex₀_of_exp_growth`:
  `DivisorZeroIndex₀` re-indexing of `EntireZeroCounting.summable_norm_inv_rpow_of_exp_growth`
  (registered under `entire-zero-counting` after [Hadamard1893], Part II, §§26–28, pp. 198–204),
  extending to `ρ < 0`, constants, and `f ≡ 0`.
* `Cslib.ForMathlib.Complex.summable_norm_inv_pow_divisorZeroIndex₀_of_exp_growth`: natural-exponent
  `DivisorZeroIndex₀` re-indexing of `EntireZeroCounting.summable_norm_inv_pow_of_exp_growth`
  (`entire-zero-counting`, after [Hadamard1893], Part II, §28, pp. 202–204) for `ρ < (n : ℝ)`.

## References

* [J. Hadamard, *Étude sur les propriétés des fonctions entières et en particulier d'une fonction
  considérée par Riemann*, J. Math. Pures Appl. (4) 9 (1893), 171–215][Hadamard1893]
-/

public section

noncomputable section

open Complex Filter Set

namespace Cslib.ForMathlib.Complex

/-- Summability of `g : ℂ → ℝ` over `DivisorZeroIndex₀ f U` is equivalent to `.toNat`-weighted
summability of `g` over `{z : ℂ // z ≠ 0}`. -/
theorem summable_divisorZeroIndex₀_iff {f : ℂ → ℂ} {U : Set ℂ} {g : ℂ → ℝ} :
    Summable (fun p : DivisorZeroIndex₀ f U => g p.val) ↔
      Summable (fun a : {z : ℂ // z ≠ 0} =>
        ((MeromorphicOn.divisor f U a.val).toNat : ℝ) * g a.val) := by
  let e : DivisorZeroIndex₀ f U ≃
      Σ a : {z : ℂ // z ≠ 0}, Fin (MeromorphicOn.divisor f U a.val).toNat :=
    { toFun := fun p => ⟨⟨p.val, p.ne_zero⟩, ⟨p.idx, p.idx_lt⟩⟩
      invFun := fun q => ⟨q.1.val, q.1.property, q.2.val, q.2.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← summable_norm_iff (f := fun p : DivisorZeroIndex₀ f U => g p.val),
    ← summable_norm_iff (f := fun a : {z : ℂ // z ≠ 0} =>
      ((MeromorphicOn.divisor f U a.val).toNat : ℝ) * g a.val)]
  have hsig := summable_sigma_of_nonneg
    (f := fun q : Σ a : {z : ℂ // z ≠ 0}, Fin (MeromorphicOn.divisor f U a.val).toNat =>
      ‖g q.1.val‖)
    fun q => norm_nonneg (g q.1.val)
  refine e.symm.summable_iff.symm.trans (hsig.trans ?_)
  refine ⟨fun ⟨_, hsum⟩ => ?_, fun hsum => ⟨fun _ => Summable.of_finite, ?_⟩⟩ <;>
    simpa [tsum_fintype, Finset.sum_const, nsmul_eq_mul, norm_mul,
      Real.norm_of_nonneg (Nat.cast_nonneg _)] using hsum

/-- `DivisorZeroIndex₀` re-indexing of `EntireZeroCounting.summable_norm_inv_rpow_of_exp_growth`
(registered under `entire-zero-counting` after [Hadamard1893], Part II, §§26–28, pp. 198–204):
for `‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)` and any `τ > ρ`,
`∑ p : DivisorZeroIndex₀ f Set.univ, ‖p.val‖⁻¹ ^ τ` converges (covering `ρ < 0`, constants, and
`f ≡ 0` via empty `DivisorZeroIndex₀`). -/
theorem summable_norm_inv_rpow_divisorZeroIndex₀_of_exp_growth
    {f : ℂ → ℂ} {ρ τ C : ℝ} (hτ : ρ < τ) (hf : Differentiable ℂ f)
    (hC : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)) :
    Summable (fun p : DivisorZeroIndex₀ f Set.univ => ‖p.val‖⁻¹ ^ τ) := by
  by_cases hρ : 0 ≤ ρ
  · by_cases hf0 : f = 0
    · subst hf0
      have : IsEmpty (DivisorZeroIndex₀ (0 : ℂ → ℂ) Set.univ) :=
        ⟨fun p => p.divisor_ne_zero (by simp)⟩
      exact Summable.of_finite
    · have hD : 0 ≤ MeromorphicOn.divisor f Set.univ :=
        MeromorphicOn.AnalyticOnNhd.divisor_nonneg (hf.differentiableOn.analyticOnNhd isOpen_univ)
      rw [summable_divisorZeroIndex₀_iff (g := fun z : ℂ => ‖z‖⁻¹ ^ τ)]
      refine (summable_norm_inv_rpow_of_exp_growth hρ hτ hf hf0 hC).congr fun a => ?_
      have htoNat : ((MeromorphicOn.divisor f Set.univ a.val).toNat : ℝ) =
          ((MeromorphicOn.divisor f Set.univ a.val : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (hD a.val)
      rw [htoNat, Real.rpow_neg_eq_inv_rpow]
  · have hρle : ρ ≤ 0 := (not_le.mp hρ).le
    have hbdd : Bornology.IsBounded (Set.range f) := by
      refine isBounded_iff_forall_norm_le.mpr ⟨Real.exp (max C 0), fun y hy => ?_⟩
      rcases hy with ⟨z, rfl⟩
      have hpow_le : (1 + ‖z‖) ^ ρ ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg z]) hρle
      have hpow_nn : 0 ≤ (1 + ‖z‖) ^ ρ := Real.rpow_nonneg (by positivity) ρ
      have hexp : C * (1 + ‖z‖) ^ ρ ≤ max C 0 :=
        calc C * (1 + ‖z‖) ^ ρ ≤ max C 0 * (1 + ‖z‖) ^ ρ :=
              mul_le_mul_of_nonneg_right (le_max_left C 0) hpow_nn
          _ ≤ max C 0 * 1 := mul_le_mul_of_nonneg_left hpow_le (le_max_right C 0)
          _ = max C 0 := mul_one _
      exact (hC z).trans (Real.exp_le_exp.mpr hexp)
    obtain ⟨c, hc⟩ := hf.exists_const_forall_eq_of_bounded hbdd
    have hc' : f = fun _ : ℂ => c := funext hc
    subst hc'
    have : IsEmpty (DivisorZeroIndex₀ (fun _ : ℂ => c) Set.univ) :=
      ⟨fun p => p.divisor_ne_zero (by simp)⟩
    exact Summable.of_finite

/-- Natural-exponent `DivisorZeroIndex₀` re-indexing of
`EntireZeroCounting.summable_norm_inv_pow_of_exp_growth` (registered under `entire-zero-counting`
after [Hadamard1893], Part II, §28, pp. 202–204): for every `n : ℕ` with `ρ < (n : ℝ)`,
`∑ p : DivisorZeroIndex₀ f Set.univ, ‖p.val‖⁻¹ ^ n` converges (including `ρ < 0`, constants, and
`f ≡ 0`). -/
theorem summable_norm_inv_pow_divisorZeroIndex₀_of_exp_growth
    {f : ℂ → ℂ} {ρ C : ℝ} {n : ℕ} (hn : ρ < (n : ℝ))
    (hf : Differentiable ℂ f) (hC : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)) :
    Summable (fun p : DivisorZeroIndex₀ f Set.univ => ‖p.val‖⁻¹ ^ n) :=
  (summable_norm_inv_rpow_divisorZeroIndex₀_of_exp_growth hn hf hC).congr fun p =>
    Real.rpow_natCast ‖p.val‖⁻¹ n

private example :
    Summable (fun p : DivisorZeroIndex₀ (fun w : ℂ => w * (w - 1)) Set.univ => ‖p.val‖⁻¹ ^ 2) ∧
    Summable (fun p : DivisorZeroIndex₀ (0 : ℂ → ℂ) Set.univ => ‖p.val‖⁻¹ ^ 2) ∧
    Summable (fun p : DivisorZeroIndex₀ (fun _ : ℂ => (1 : ℂ)) Set.univ =>
      ‖p.val‖⁻¹ ^ (1 / 2 : ℝ)) := by
  refine ⟨summable_norm_inv_pow_divisorZeroIndex₀_of_exp_growth (ρ := 1) (C := 2)
    (by norm_num) (differentiable_id.mul (differentiable_id.sub_const 1)) fun z => ?_,
    summable_norm_inv_pow_divisorZeroIndex₀_of_exp_growth (ρ := 1) (C := 0)
      (by norm_num) (differentiable_const 0) fun _ => by simp,
    summable_norm_inv_rpow_divisorZeroIndex₀_of_exp_growth (ρ := -1) (C := 0)
      (by norm_num) (differentiable_const 1) fun _ => by simp⟩
  have hz0 : ‖z‖ ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
  have hz1 : ‖z - 1‖ ≤ 1 + ‖z‖ := (norm_sub_le z 1).trans_eq (by rw [norm_one, add_comm])
  have hmul : ‖z * (z - 1)‖ ≤ (1 + ‖z‖) ^ 2 := by
    rw [norm_mul, sq]
    exact mul_le_mul hz0 hz1 (norm_nonneg _) (by positivity)
  have hexp : 1 + ‖z‖ ≤ Real.exp (1 + ‖z‖) := by linarith [Real.add_one_le_exp (1 + ‖z‖)]
  calc ‖z * (z - 1)‖ ≤ (1 + ‖z‖) ^ 2 := hmul
    _ ≤ (Real.exp (1 + ‖z‖)) ^ 2 := pow_le_pow_left₀ (by positivity) hexp 2
    _ = Real.exp (2 * (1 + ‖z‖) ^ (1 : ℝ)) := by
        rw [← Real.exp_natCast_mul]
        simp

end Cslib.ForMathlib.Complex
