/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.LongCode
public import CslibFrontier.Foundations.BooleanAnalysis.Noise
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Chebyshev

/-!
# Håstad's 3-Bit Linear Test and Spectral Decoding Weights

This module formalizes Håstad's noisy 3-bit linear test on folded (odd, `Cslib.BitString.IsOdd`)
Long Code tables over a single projection `π : β → γ`, its exact Walsh–Fourier expansion, and the
Cauchy–Schwarz and Parseval soundness bound via low-degree spectral decoding weights [Hastad2001].
The Long Code, folding and the mod-2 projection `Cslib.BitString.projectSet` live in
`CslibFrontier.Foundations.BooleanAnalysis.LongCode`.

## Main definitions

* `Cslib.PCP.Hastad.linearCorr`, `Cslib.PCP.Hastad.linearProb`: correlation and
  acceptance probability of Håstad's 3-bit linear test on an edge `π : β → γ`.
* `Cslib.PCP.Hastad.spectralWeight`: low-degree Fourier decoding weights on `α`.

## Main results

* `Cslib.PCP.Hastad.linearCorr_longCode`, `Cslib.PCP.Hastad.linearProb_longCode`:
  completeness `1 - δ` for 3-bit linear tests on valid Long Code tables.
* `Cslib.PCP.Hastad.linearCorr_eq_sum`: exact Walsh–Fourier expansion of Håstad's 3-bit test
  correlation.
* `Cslib.PCP.Hastad.sum_spectralWeight_le_one`: Parseval bound showing that `spectralWeight k B` is
  a sub-probability distribution on `γ`.
* `Cslib.PCP.Hastad.linearCorr_sq_le`: single-edge Cauchy–Schwarz + Parseval soundness bound.
* `Cslib.PCP.Hastad.linearCorr_id_eq_sum`: the noisy linearity test on one table
  [Arora and Barak, Lemma 19.12][AroraBarak07].
* `Cslib.PCP.Hastad.two_mul_sub_le_sum_lowDegree_cube_mul`,
  `Cslib.PCP.Hastad.two_mul_sub_le_sum_lowDegree_abs_cube`: the low-degree cubic Fourier sums of
  a table the test accepts with probability `1/2 + δ` are at least `2 δ - ε`, the corrected
  form of [Arora and Barak, Corollary 19.13 and Exercise 19.2][AroraBarak07].

## References

* [J. Håstad, *Some optimal inapproximability results*][Hastad2001]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Chapter 22][AroraBarak09]
* [R. O'Donnell, *Analysis of Boolean Functions*, Chapter 7][ODonnell2014]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, web draft 2007-01-08,
  Lemma 19.12, Corollary 19.13 (pp. 392–393 / PDF 408–409) and Exercise 19.2][AroraBarak07]
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Cslib.PCP.Hastad

open Cslib.BitString

variable {α β γ : Type*}

/-! ### Håstad's 3-bit linear test and its Fourier expansion -/

section LinearTest

variable [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

/-- The **correlation** of Håstad's 3-bit linear test on a projection `π : β → γ` at noise rate `δ`
between tables `B : (γ → Bool) → Bool` and `A : (β → Bool) → Bool` [Håstad, Section 5][Hastad2001]:
the expected product of the `±1` signs of `B f`, `A g`, and `A ((f ∘ π) + g + μ)` over uniform
`f : γ → Bool`, uniform `g : β → Bool`, and `δ`-biased Bernoulli noise `μ : β → Bool`. -/
noncomputable def linearCorr (π : β → γ) (δ : ℝ) (B : (γ → Bool) → Bool)
    (A : (β → Bool) → Bool) : ℝ :=
  𝔼 f : γ → Bool, 𝔼 g : β → Bool,
    bernoulliAverage δ fun μ =>
      signVal (B f) * signVal (A g) * signVal (A ((f ∘ π) + g + μ))

/-- The **acceptance probability** of Håstad's 3-bit linear test: the probability that
`(B f ^^ A g ^^ A ((f ∘ π) + g + μ)) = false` under uniform `f, g` and `δ`-biased noise `μ`. -/
noncomputable def linearProb (π : β → γ) (δ : ℝ) (B : (γ → Bool) → Bool)
    (A : (β → Bool) → Bool) : ℝ :=
  𝔼 f : γ → Bool, 𝔼 g : β → Bool,
    bernoulliAverage δ fun μ =>
      if (B f ^^ A g ^^ A ((f ∘ π) + g + μ)) = false then 1 else 0

/-- The acceptance probability of Håstad's 3-bit linear test is
`1 / 2 + 1 / 2 * linearCorr π δ B A`. -/
theorem linearProb_eq_add_linearCorr (π : β → γ) (δ : ℝ)
    (B : (γ → Bool) → Bool) (A : (β → Bool) → Bool) :
    linearProb π δ B A = 1 / 2 + 1 / 2 * linearCorr π δ B A := by
  have h (b₁ b₂ b₃ : Bool) :
      (if (b₁ ^^ b₂ ^^ b₃) = false then (1 : ℝ) else 0) =
        1 / 2 + 1 / 2 * (signVal b₁ * signVal b₂ * signVal b₃) := by
    cases b₁ <;> cases b₂ <;> cases b₃ <;> simp only [signVal] <;> norm_num
  simp only [linearProb, linearCorr, h, bernoulliAverage_add, bernoulliAverage_const,
    bernoulliAverage_const_mul, expect_add_distrib, Fintype.expect_const, mul_expect]

/-- **Completeness of Håstad's 3-bit linear test (correlation)**: on matching Long Code tables
`longCode (π x)` and `longCode x`, the correlation is `1 - 2 * δ`. -/
theorem linearCorr_longCode (π : β → γ) (δ : ℝ) (x : β) :
    linearCorr π δ (longCode (π x)) (longCode x) = 1 - 2 * δ := by
  have hsign (f : γ → Bool) (g μ : β → Bool) :
      signVal (longCode (π x) f) * signVal (longCode x g) *
        signVal (longCode x ((f ∘ π) + g + μ)) = chi ℝ {x} μ := by
    simp only [chi_singleton, longCode_apply, Function.comp_apply, Pi.add_apply]
    cases f (π x) <;> cases g x <;> cases μ x <;> norm_num [signVal, Bool.add_eq_xor]
  simp only [linearCorr, hsign, bernoulliAverage_chi, card_singleton, pow_one,
    Fintype.expect_const]

/-- **Completeness of Håstad's 3-bit linear test (probability)**: matching Long Code tables
`longCode (π x)` and `longCode x` pass the test with probability `1 - δ`. -/
theorem linearProb_longCode (π : β → γ) (δ : ℝ) (x : β) :
    linearProb π δ (longCode (π x)) (longCode x) = 1 - δ := by
  rw [linearProb_eq_add_linearCorr, linearCorr_longCode]
  ring

/-- **Walsh–Fourier expansion of Håstad's 3-bit linear test**
[Håstad, proof of Lemma 5.2, Eqs. (9)–(12)][Hastad2001]:
the correlation equals
`∑ T : Finset β, (1 - 2 * δ) ^ #T * fourierCoeff F_A T ^ 2 * fourierCoeff F_B (projectSet π T)`. -/
theorem linearCorr_eq_sum (π : β → γ) (δ : ℝ) (B : (γ → Bool) → Bool)
    (A : (β → Bool) → Bool) :
    linearCorr π δ B A =
      ∑ T : Finset β,
        (1 - 2 * δ) ^ #T * fourierCoeff (fun g => signVal (A g)) T ^ 2 *
          fourierCoeff (fun f => signVal (B f)) (projectSet π T) := by
  have hconv (f : γ → Bool) :
      (𝔼 g : β → Bool, bernoulliAverage δ fun μ =>
          signVal (B f) * signVal (A g) * signVal (A ((f ∘ π) + g + μ))) =
        ∑ T : Finset β, (1 - 2 * δ) ^ #T * fourierCoeff (fun g => signVal (A g)) T ^ 2 *
          (signVal (B f) * chi ℝ (projectSet π T) f) := by
    simp only [mul_assoc, bernoulliAverage_const_mul, ← mul_expect, add_comm (f ∘ π)]
    rw [show δ = (1 - (1 - 2 * δ)) / 2 by ring]
    change signVal (B f) * 𝔼 g : β → Bool,
        signVal (A g) * noiseOp (1 - 2 * δ) (fun h => signVal (A h)) (g + (f ∘ π)) = _
    rw [expect_mul_eq_sum_fourierCoeff_mul, mul_sum]
    exact sum_congr rfl fun T _ => by
      rw [fourierCoeff_comp_add, fourierCoeff_noiseOp, chi_comp_eq_chi_projectSet]
      ring
  simp only [linearCorr, hconv, expect_sum_comm, ← mul_expect, fourierCoeff]

end LinearTest

/-! ### Spectral decoding weights and Cauchy–Schwarz soundness bound -/

section Soundness

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

/-- The **low-degree spectral decoding weight** of `x : α` for table `A : (α → Bool) → Bool` at
degree cutoff `k`: `∑_{T : #T < k, x ∈ T} fourierCoeff F_A T ^ 2 / #T`
[Håstad, Proof of Lemma 5.2][Hastad2001]. -/
noncomputable def spectralWeight (k : ℕ) (A : (α → Bool) → Bool) (x : α) : ℝ :=
  ∑ T ∈ univ.filter (fun T : Finset α => #T < k ∧ x ∈ T),
    fourierCoeff (fun g => signVal (A g)) T ^ 2 / #T

theorem spectralWeight_nonneg (k : ℕ) (A : (α → Bool) → Bool) (x : α) :
    0 ≤ spectralWeight k A x :=
  sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

/-- **By Parseval's identity, the spectral decoding weights form a sub-probability distribution**:
`∑ x, spectralWeight k A x ≤ 1`. -/
theorem sum_spectralWeight_le_one (k : ℕ) (A : (α → Bool) → Bool) :
    ∑ x : α, spectralWeight k A x ≤ 1 := by
  simp only [spectralWeight, sum_filter]
  rw [sum_comm, ← sum_fourierCoeff_sq_signVal A]
  refine sum_le_sum fun T _ => ?_
  by_cases hTk : #T < k
  · simp only [hTk, true_and, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    by_cases h0 : (#T : ℝ) = 0
    · simp [h0, sq_nonneg]
    · rw [mul_div_cancel₀ _ h0]
  · simp [hTk, sq_nonneg]

/-- **Cauchy–Schwarz and Parseval soundness bound for Håstad's 3-bit linear test**
[Håstad, Lemma 5.2][Hastad2001]: for any folded (odd) table `B`, any table `A`, noise rate
`0 ≤ δ ≤ 1 / 2`, and degree cutoff `k`, the squared correlation `linearCorr π δ B A ^ 2` is
at most `(1 - 2 * δ) ^ (2 * k) + k ^ 2 * ∑ x, spectralWeight k A x * spectralWeight k B (π x)`. -/
theorem linearCorr_sq_le (π : β → γ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (k : ℕ) {B : (γ → Bool) → Bool} (hB : IsOdd B) (A : (β → Bool) → Bool) :
    linearCorr π δ B A ^ 2 ≤
      (1 - 2 * δ) ^ (2 * k) +
        (k : ℝ) ^ 2 * ∑ x : β, spectralWeight k A x * spectralWeight k B (π x) := by
  set F_A := fourierCoeff (fun g => signVal (A g))
  set F_B := fourierCoeff (fun f => signVal (B f))
  set g : Finset β → β → ℝ := fun T x =>
    (if #T < k ∧ x ∈ T then F_A T ^ 2 / #T else 0) * spectralWeight k B (π x)
  have hρ0 : 0 ≤ 1 - 2 * δ := by linarith
  have hρ1 : 1 - 2 * δ ≤ 1 := by linarith
  have hnn (T : Finset β) (x : β) : 0 ≤ g T x :=
    mul_nonneg (by split_ifs <;> positivity) (spectralWeight_nonneg k B (π x))
  have hcs : linearCorr π δ B A ^ 2 ≤
      ∑ T : Finset β, F_A T ^ 2 * ((1 - 2 * δ) ^ #T * F_B (projectSet π T)) ^ 2 := by
    rw [linearCorr_eq_sum,
      show ∑ T : Finset β, (1 - 2 * δ) ^ #T * F_A T ^ 2 * F_B (projectSet π T) =
        ∑ T : Finset β, F_A T * (F_A T * ((1 - 2 * δ) ^ #T * F_B (projectSet π T))) from
          sum_congr rfl fun _ _ => by ring]
    refine (sum_mul_sq_le_sq_mul_sq univ F_A _).trans_eq ?_
    rw [sum_fourierCoeff_sq_signVal, one_mul]
    exact sum_congr rfl fun _ _ => by ring
  have hterm (T : Finset β) :
      F_A T ^ 2 * ((1 - 2 * δ) ^ #T * F_B (projectSet π T)) ^ 2 ≤
        (1 - 2 * δ) ^ (2 * k) * F_A T ^ 2 + (k : ℝ) ^ 2 * ∑ x : β, g T x := by
    have hnnS : 0 ≤ (k : ℝ) ^ 2 * ∑ x : β, g T x :=
      mul_nonneg (sq_nonneg _) (sum_nonneg fun x _ => hnn T x)
    by_cases hTk : #T < k
    · rcases (projectSet π T).eq_empty_or_nonempty with hemp | ⟨_, hy⟩
      · simp only [hemp, F_B, hB.fourierCoeff_empty, mul_zero, zero_pow two_ne_zero]
        positivity
      · obtain ⟨x₀, hx₀, rfl⟩ := exists_mem_of_mem_projectSet hy
        have hSk : #(projectSet π T) < k := (card_projectSet_le π T).trans_lt hTk
        have hT0 : 0 < #T := card_pos.2 ⟨x₀, hx₀⟩
        have hS0 : 0 < #(projectSet π T) := card_pos.2 ⟨_, hy⟩
        refine le_add_of_nonneg_of_le (by positivity) ?_
        calc F_A T ^ 2 * ((1 - 2 * δ) ^ #T * F_B (projectSet π T)) ^ 2
            ≤ F_A T ^ 2 * F_B (projectSet π T) ^ 2 := by
              rw [mul_pow]
              gcongr
              exact mul_le_of_le_one_left (sq_nonneg _)
                (pow_le_one₀ (pow_nonneg hρ0 _) (pow_le_one₀ hρ0 hρ1))
          _ = ((#T : ℝ) * #(projectSet π T)) *
                ((F_A T ^ 2 / #T) * (F_B (projectSet π T) ^ 2 / #(projectSet π T))) := by
              field_simp
          _ ≤ (k : ℝ) ^ 2 * ∑ x : β, g T x := by
              rw [sq (k : ℝ)]
              gcongr
              refine (mul_le_mul_of_nonneg_left (single_le_sum
                (s := univ.filter fun S : Finset γ => #S < k ∧ π x₀ ∈ S)
                (f := fun S : Finset γ => F_B S ^ 2 / #S)
                (fun _ _ => by positivity) (mem_filter.2 ⟨mem_univ _, hSk, hy⟩))
                (by positivity)).trans ?_
              simpa [g, hTk, hx₀, spectralWeight] using
                single_le_sum (fun x _ => hnn T x) (mem_univ x₀)
    · have h1 : ((1 - 2 * δ) ^ #T * F_B (projectSet π T)) ^ 2 ≤ (1 - 2 * δ) ^ (2 * k) := by
        rw [mul_pow, ← pow_mul]
        exact (mul_le_of_le_one_right (by positivity) (fourierCoeff_sq_signVal_le_one B _)).trans
          (pow_le_pow_of_le_one hρ0 hρ1 (by omega))
      linarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (F_A T))]
  refine hcs.trans ((sum_le_sum fun T _ => hterm T).trans_eq ?_)
  rw [sum_add_distrib, ← mul_sum, sum_fourierCoeff_sq_signVal, mul_one, ← mul_sum, sum_comm]
  exact congrArg (_ + (k : ℝ) ^ 2 * ·) (sum_congr rfl fun x _ => by
    rw [← sum_mul, ← sum_filter, ← spectralWeight])

end Soundness

/-! ### The linearity test and its low-degree cubic weight -/

section LowDegree

variable [Fintype β] [DecidableEq β]

/-- **The noisy linearity test** [Arora and Barak, Lemma 19.12][AroraBarak07]: testing one table
`A` against itself along the identity, the correlation is the noise-weighted cubic Fourier sum
`∑ T, (1 - 2 δ) ^ #T * F̂(T) ^ 3`. -/
theorem linearCorr_id_eq_sum (δ : ℝ) (A : (β → Bool) → Bool) :
    linearCorr id δ A A =
      ∑ T : Finset β, (1 - 2 * δ) ^ #T * fourierCoeff (fun g => signVal (A g)) T ^ 3 := by
  rw [linearCorr_eq_sum]
  refine sum_congr rfl fun T _ => ?_
  rw [projectSet_id]
  ring

/-- **Corollary 19.13 of Arora and Barak, corrected: the noise-weighted low-degree cubic sum.**
If the noisy linearity test with noise rate `ρ ∈ (0, 1/2]` accepts `A` with probability at least
`1/2 + δ`, then for `ε > 0` and every degree cutoff `k ≥ ln (1/ε) / (2 ρ)`,
`∑_{#T ≤ k} F̂(T) ^ 3 (1 - 2 ρ) ^ #T ≥ 2 δ - ε`.

This is not the printed corollary, which claims the bound for the unweighted sum
`∑_{#T ≤ k} F̂(T) ^ 3`. That statement is false: for the table on three bits that is `-1`
exactly at `000` and `111`, at `ρ = ε = 1/4`, the test accepts with probability `1/2 + 1/64`,
but the unweighted sum is `1/8 - 3/8 = -1/4 < 1/32 - 1/4` for every `k ≥ 2`. The
coefficients of degree above `k` contribute at most `(1 - 2 ρ) ^ k ≤ ε` in absolute value, by
Parseval's identity and `|F̂(T)| ≤ 1`. -/
theorem two_mul_sub_le_sum_lowDegree_cube_mul {ρ ε δ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (hε : 0 < ε) {k : ℕ} (hk : Real.log (1 / ε) / (2 * ρ) ≤ k) (A : (β → Bool) → Bool)
    (hA : 1 / 2 + δ ≤ linearProb id ρ A A) :
    2 * δ - ε ≤ ∑ T ∈ univ.filter (fun T : Finset β => #T ≤ k),
      fourierCoeff (fun g => signVal (A g)) T ^ 3 * (1 - 2 * ρ) ^ #T := by
  set F := fourierCoeff (fun g => signVal (A g))
  set w := 1 - 2 * ρ
  have hw0 : 0 ≤ w := by linarith
  have hwk : w ^ k ≤ ε := by
    rw [one_div, Real.log_inv, div_le_iff₀ (by positivity)] at hk
    exact (pow_le_pow_left₀ hw0 (by linarith [Real.add_one_le_exp (-(2 * ρ))]) k).trans <|
      (by rw [← Real.exp_natCast_mul, mul_neg] :
        Real.exp (-(2 * ρ)) ^ k = Real.exp (-(k * (2 * ρ)))).trans_le
        ((Real.exp_le_exp.2 (by linarith)).trans_eq (Real.exp_log hε))
  have hhigh : ∑ T with ¬ #T ≤ k, F T ^ 3 * w ^ #T ≤ ε :=
    (sum_le_sum (g := fun T => F T ^ 2 * w ^ k) fun T hT => mul_le_mul
      (by nlinarith [(abs_le.1 (abs_fourierCoeff_signVal_le_one A T)).2, sq_nonneg (F T)])
      (pow_le_pow_of_le_one hw0 (by linarith) (Nat.le_of_not_le (mem_filter.1 hT).2))
      (by positivity) (by positivity)).trans <|
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity).trans <|
      (by rw [← sum_mul, sum_fourierCoeff_sq_signVal, one_mul] : _ = w ^ k).trans_le hwk
  rw [linearProb_eq_add_linearCorr, linearCorr_id_eq_sum] at hA
  have htot := (sum_congr rfl fun _ _ => mul_comm (w ^ _) (F _ ^ 3)).trans
    (sum_filter_add_sum_filter_not univ (fun T : Finset β => #T ≤ k) fun T => F T ^ 3 * w ^ #T).symm
  linarith

/-- **Corollary 19.13 of Arora and Barak, corrected: the low-degree absolute cubic sum.** Under the
hypotheses of `two_mul_sub_le_sum_lowDegree_cube_mul`, `∑_{#T ≤ k} |F̂(T)| ^ 3 ≥ 2 δ - ε`. This is
not the printed corollary, which has the signed sum `∑_{#T ≤ k} F̂(T) ^ 3`. -/
theorem two_mul_sub_le_sum_lowDegree_abs_cube {ρ ε δ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (hε : 0 < ε) {k : ℕ} (hk : Real.log (1 / ε) / (2 * ρ) ≤ k) (A : (β → Bool) → Bool)
    (hA : 1 / 2 + δ ≤ linearProb id ρ A A) :
    2 * δ - ε ≤ ∑ T ∈ univ.filter (fun T : Finset β => #T ≤ k),
      |fourierCoeff (fun g => signVal (A g)) T| ^ 3 := by
  refine (two_mul_sub_le_sum_lowDegree_cube_mul hρ0 hρ1 hε hk A hA).trans
    (sum_le_sum fun T _ => ?_)
  exact (mul_le_mul_of_nonneg_right ((le_abs_self _).trans_eq (abs_pow _ _))
    (pow_nonneg (by linarith) _)).trans
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by linarith) (by linarith)))

end LowDegree

end Cslib.PCP.Hastad
