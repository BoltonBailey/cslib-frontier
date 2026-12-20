/-
Copyright (c) 2026 Erik Demaine, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.Approximation.Hastad.LinearTest
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Foundations.Data.Finset.Expect

/-!
# Håstad's Perfect-Completeness 3-Bit SAT Test (`3S_δ`)

This module formalizes the single-edge analytic core of Håstad's perfect-completeness 3-bit test
`3S_δ` on folded (odd, `Cslib.BitString.IsOdd`) Long Code tables over a projection `π : β → γ`
[Håstad, Section 6, Lemmas 6.6, 6.8, and 6.11, Eqs. (34), (36), (42), (44)–(45), author PDF
pp. 42–48][Hastad2001]. This is an intermediate step toward Håstad's Theorem 6.5 (inapproximability
of satisfiable MAX-E3SAT, tracked in `#8364`): it proves the test's completeness, exact
Walsh–Fourier decomposition, elementary soundness bounds, and degenerate-mask bounds, without
constructing the Label Cover reduction or proving NP-hardness.

Given a projection `π : β → γ`, tables `B : (γ → Bool) → Bool` and `A : (β → Bool) → Bool`, and
noise rate `δ`, the test samples uniform `f : γ → Bool`, uniform `g₁ : β → Bool`, and `δ`-biased
Bernoulli noise `μ : β → Bool`, forms the mask `satMask π f μ x = !f (π x) || μ x`, and checks the
3-SAT clause `B f || A g₁ || A (g₁ + satMask π f μ)`. In Håstad's notation the test is `3S^ε` with
noise rate `ε` and tables `A` (on the smaller domain) and `B` (on the larger domain); here the
noise rate is `δ` and the table roles `B` / `A` follow
`CslibFrontier.Computability.PCP.Approximation.Hastad.LinearTest`.

## Main definitions

* `Cslib.PCP.Hastad.satMask`: the conditional flip mask `!f (π x) || μ x`.
* `Cslib.PCP.Hastad.satProb`: acceptance probability of Håstad's 3-bit SAT test `3S_δ`.
* `Cslib.PCP.Hastad.pairCorr`, `Cslib.PCP.Hastad.tripleCorr`: pair and triple sign correlations of
  the test.
* `Cslib.PCP.Hastad.pairFactor`, `Cslib.PCP.Hastad.tripleFactor`, `Cslib.PCP.Hastad.tripleWeight`:
  per-fiber and product Fourier weights arising from `satMask`.

## Main results

* `Cslib.PCP.Hastad.satEval_longCode`, `Cslib.PCP.Hastad.satProb_longCode`: perfect completeness
  (`satProb = 1`) on matching Long Code tables `longCode (π x)` and `longCode x`
  [Håstad, Section 6, Lemma 6.6, author PDF p. 43][Hastad2001].
* `Cslib.PCP.Hastad.satProb_eq_of_isOdd`: for folded (odd) tables `B` and `A`,
  `satProb π δ B A = 7 / 8 - pairCorr π δ A / 8 - tripleCorr π δ B A / 8`
  [Håstad, Section 6, Eq. (34), author PDF p. 43][Hastad2001].
* `Cslib.PCP.Hastad.pairCorr_eq_sum`, `Cslib.PCP.Hastad.tripleCorr_eq_sum`,
  `Cslib.PCP.Hastad.sum_tripleWeight_sq_eq`: exact Walsh–Fourier expansions and squared-weight
  identity [Håstad, Section 6, Eqs. (36), (42), (45), author PDF pp. 44, 47–48][Hastad2001].
* `Cslib.PCP.Hastad.abs_prod_pairFactor_le_mul_of_odd`,
  `Cslib.PCP.Hastad.abs_prod_pairFactor_le_pow`,
  `Cslib.PCP.Hastad.abs_sum_fourierCoeff_mul_tripleWeight_le`,
  `Cslib.PCP.Hastad.abs_sum_fourierCoeff_mul_tripleWeight_le_one`,
  `Cslib.PCP.Hastad.lowDegree_tripleCorr_sq_le`: elementary soundness bounds adapting
  [Håstad, Section 6, proofs of Lemmas 6.8 and 6.11, author PDF pp. 45, 47–48][Hastad2001].
* `Cslib.PCP.Hastad.prob_satMask_eq_zero_le`, `Cslib.PCP.Hastad.prob_satMask_eq_one_le`,
  `Cslib.PCP.Hastad.prob_satMask_degenerate_le`: upper bounds on the probability that `satMask`
  is constant (`0` or all-`true`).

## References

* [J. Håstad, *Some optimal inapproximability results*][Hastad2001], Section 6, Lemmas 6.6, 6.8,
  and 6.11 (author PDF pp. 42–48).
-/

public section

open Finset
open scoped BigOperators

namespace Cslib.PCP.Hastad

open Cslib.BitString

variable {β γ : Type*}

/-! ### Definitions, completeness, and Fourier expansion -/

section SatTest

/-- The conditional flip mask of Håstad's 3-bit SAT test `3S_δ`
[Håstad, Section 6, author PDF p. 42][Hastad2001]: at each coordinate `x : β`, it flips
unconditionally (`true`) when `f (π x) = false` and follows the noise bit `μ x` when
`f (π x) = true`. -/
@[expose] def satMask (π : β → γ) (f : γ → Bool) (μ : β → Bool) (x : β) : Bool :=
  !f (π x) || μ x

/-- **Pointwise perfect completeness of `3S_δ`**: matching Long Code tables `longCode (π x)` and
`longCode x` satisfy the 3-SAT clause for every `(f, g₁, μ)`. -/
theorem satEval_longCode (π : β → γ) (f : γ → Bool) (g₁ μ : β → Bool) (x : β) :
    (longCode (π x) f || longCode x g₁ || longCode x (g₁ + satMask π f μ)) = true := by
  change (f (π x) || g₁ x || (g₁ x + (!f (π x) || μ x))) = true
  cases f (π x) <;> cases g₁ x <;> cases μ x <;> rfl

/-- The per-fiber **pair factor** `((-1) ^ s + (1 - 2 * δ) ^ s) / 2` in the Fourier expansion of
`3S_δ` [Håstad, Section 6, Eq. (36), author PDF p. 44][Hastad2001]. -/
@[expose] noncomputable def pairFactor (δ : ℝ) (s : ℕ) : ℝ :=
  ((-1 : ℝ) ^ s + (1 - 2 * δ) ^ s) / 2

/-- The per-fiber **triple factor** `((-1) ^ s - (1 - 2 * δ) ^ s) / 2` in the Fourier expansion of
`3S_δ` [Håstad, Section 6, proof of Lemma 6.11, Eq. (42), author PDF p. 47][Hastad2001]. -/
@[expose] noncomputable def tripleFactor (δ : ℝ) (s : ℕ) : ℝ :=
  ((-1 : ℝ) ^ s - (1 - 2 * δ) ^ s) / 2

/-- The sum of squared per-fiber pair and triple factors is `(1 + (1 - 2 * δ) ^ (2 * s)) / 2`. -/
theorem pairFactor_sq_add_tripleFactor_sq (δ : ℝ) (s : ℕ) :
    pairFactor δ s ^ 2 + tripleFactor δ s ^ 2 = (1 + (1 - 2 * δ) ^ (2 * s)) / 2 := by
  rw [pairFactor, tripleFactor, mul_comm 2 s, pow_mul]
  have h1 : ((-1 : ℝ) ^ s) ^ 2 = 1 := by
    rw [pow_right_comm]
    norm_num
  linear_combination h1 / 2

/-- The product **triple weight** for character `T : Finset β` and right-side character
`S : Finset γ` in the Fourier expansion of `3S_δ`
[Håstad, Section 6, proof of Lemma 6.11, Eq. (42), author PDF p. 47][Hastad2001]. -/
@[expose] noncomputable def tripleWeight [DecidableEq γ] (π : β → γ) (δ : ℝ) (T : Finset β)
    (S : Finset γ) : ℝ :=
  (∏ y ∈ S, tripleFactor δ (T.filter (fun x => π x = y)).card) *
    (∏ y ∈ T.image π \ S, pairFactor δ (T.filter (fun x => π x = y)).card)

/-- **Squared-weight identity** [Håstad, Section 6, Eq. (45), author PDF p. 48][Hastad2001]: summing
`tripleWeight π δ T S ^ 2` over all `S ⊆ T.image π` factors over the fibers of `T` under `π`. -/
theorem sum_tripleWeight_sq_eq [DecidableEq γ] (π : β → γ) (δ : ℝ) (T : Finset β) :
    ∑ S ∈ (T.image π).powerset, tripleWeight π δ T S ^ 2 =
      ∏ y ∈ T.image π,
        (1 + (1 - 2 * δ) ^ (2 * (T.filter (fun x => π x = y)).card)) / 2 := by
  simp only [tripleWeight, mul_pow, ← prod_pow]
  rw [← Finset.prod_add]
  refine prod_congr rfl fun y _ => ?_
  rw [add_comm, pairFactor_sq_add_tripleFactor_sq]

/-- Averaging `chi ℝ T (satMask π f μ)` over `δ`-Bernoulli noise `μ` expands in the character
basis of `f : γ → Bool` with coefficients `tripleWeight π δ T S` for `S ⊆ T.image π`. -/
private theorem bernoulliAverage_chi_satMask [Fintype β] [DecidableEq β] [DecidableEq γ]
    (π : β → γ) (δ : ℝ) (T : Finset β) (f : γ → Bool) :
    bernoulliAverage δ (fun μ => chi ℝ T (satMask π f μ)) =
      ∑ S ∈ (T.image π).powerset, tripleWeight π δ T S * chi ℝ S f := by
  calc bernoulliAverage δ (fun μ => chi ℝ T (satMask π f μ))
      = ∏ x ∈ T, (if f (π x) then 1 - 2 * δ else -1) := by
        simp_rw [chi_eq_prod_signVal, satMask, ← Fintype.prod_ite_mem T]
        rw [bernoulliAverage_prod δ fun x b => if x ∈ T then signVal (!f (π x) || b) else 1]
        exact prod_congr rfl fun x _ => by split_ifs <;> simp [*, signVal] <;> ring
    _ = ∏ y ∈ T.image π,
          (tripleFactor δ (T.filter (fun x => π x = y)).card * signVal (f y) +
            pairFactor δ (T.filter (fun x => π x = y)).card) := by
        rw [← prod_fiberwise_of_maps_to (g := π) (fun _ hx => mem_image_of_mem π hx)]
        refine prod_congr rfl fun y _ => ?_
        rw [prod_congr rfl fun x hx => by rw [(mem_filter.1 hx).2], prod_const, pairFactor,
          tripleFactor]
        cases f y <;> simp [signVal] <;> ring
    _ = _ := by
        rw [Finset.prod_add]
        refine sum_congr rfl fun S _ => ?_
        rw [prod_mul_distrib, ← chi_eq_prod_signVal, tripleWeight]
        ring

/-- Inner Fourier expansion of the pair expectation over `g₁` and `δ`-Bernoulli noise `μ`. -/
private theorem expect_bernoulliAverage_pair [Fintype β] [DecidableEq β] [DecidableEq γ]
    (π : β → γ) (δ : ℝ) (A : (β → Bool) → Bool) (f : γ → Bool) :
    (𝔼 g₁ : β → Bool, bernoulliAverage δ fun μ =>
        signVal (A g₁) * signVal (A (g₁ + satMask π f μ))) =
      ∑ T : Finset β, fourierCoeff (fun g => signVal (A g)) T ^ 2 *
        ∑ S ∈ (T.image π).powerset, tripleWeight π δ T S * chi ℝ S f := by
  rw [← bernoulliAverage_expect_comm]
  simp_rw [expect_mul_eq_sum_fourierCoeff_mul, fourierCoeff_comp_add (fun g => signVal (A g))]
  rw [bernoulliAverage_sum]
  refine sum_congr rfl fun T _ => ?_
  rw [show (fun μ => fourierCoeff (fun g => signVal (A g)) T *
      (chi ℝ T (satMask π f μ) * fourierCoeff (fun g => signVal (A g)) T)) =
      fun μ => fourierCoeff (fun g => signVal (A g)) T ^ 2 * chi ℝ T (satMask π f μ) from
        funext fun _ => by ring,
    bernoulliAverage_const_mul, bernoulliAverage_chi_satMask]

section Expect

variable [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

/-- The **acceptance probability** of Håstad's perfect-completeness 3-bit SAT test `3S_δ` on a
projection `π : β → γ` at noise rate `δ` [Håstad, Section 6, author PDF p. 42][Hastad2001]: the
average over uniform `f : γ → Bool`, uniform `g₁ : β → Bool`, and `δ`-Bernoulli `μ : β → Bool` of
the indicator of `B f || A g₁ || A (g₁ + satMask π f μ)`. -/
@[expose] noncomputable def satProb (π : β → γ) (δ : ℝ) (B : (γ → Bool) → Bool)
    (A : (β → Bool) → Bool) : ℝ :=
  𝔼 f : γ → Bool, 𝔼 g₁ : β → Bool,
    bernoulliAverage δ fun μ =>
      if B f || A g₁ || A (g₁ + satMask π f μ) then (1 : ℝ) else 0

/-- The **pair correlation** of `3S_δ` on table `A`: the expected product of `signVal (A g₁)` and
`signVal (A (g₁ + satMask π f μ))`. -/
@[expose] noncomputable def pairCorr (π : β → γ) (δ : ℝ) (A : (β → Bool) → Bool) : ℝ :=
  𝔼 f : γ → Bool, 𝔼 g₁ : β → Bool,
    bernoulliAverage δ fun μ =>
      signVal (A g₁) * signVal (A (g₁ + satMask π f μ))

/-- The **triple correlation** of `3S_δ` on tables `B` and `A`: the expected product of
`signVal (B f)`, `signVal (A g₁)`, and `signVal (A (g₁ + satMask π f μ))`. -/
@[expose] noncomputable def tripleCorr (π : β → γ) (δ : ℝ) (B : (γ → Bool) → Bool)
    (A : (β → Bool) → Bool) : ℝ :=
  𝔼 f : γ → Bool, 𝔼 g₁ : β → Bool,
    bernoulliAverage δ fun μ =>
      signVal (B f) * signVal (A g₁) * signVal (A (g₁ + satMask π f μ))

/-- **Perfect completeness of `3S_δ`** [Håstad, Section 6, Lemma 6.6, author PDF p. 43][Hastad2001]:
matching Long Code tables `longCode (π x)` and `longCode x` pass the test with probability `1` for
every noise parameter `δ`. -/
theorem satProb_longCode (π : β → γ) (δ : ℝ) (x : β) :
    satProb π δ (longCode (π x)) (longCode x) = 1 := by
  simp only [satProb, satEval_longCode, ↓reduceIte, bernoulliAverage_const, Fintype.expect_const]

/-- **Arithmetization of `3S_δ` for folded (odd) tables**
[Håstad, Section 6, Eq. (34), author PDF p. 43][Hastad2001]: when both `B` and `A` are odd, all
single-query and cross-pair expectations vanish, leaving
`satProb π δ B A = 7 / 8 - pairCorr π δ A / 8 - tripleCorr π δ B A / 8`. -/
theorem satProb_eq_of_isOdd (π : β → γ) (δ : ℝ) {B : (γ → Bool) → Bool} (hB : IsOdd B)
    {A : (β → Bool) → Bool} (hA : IsOdd A) :
    satProb π δ B A = 7 / 8 - pairCorr π δ A / 8 - tripleCorr π δ B A / 8 := by
  have hor (b₁ b₂ b₃ : Bool) :
      (if b₁ || b₂ || b₃ then (1 : ℝ) else 0) =
        7 / 8 - 1 / 8 * signVal b₁ - 1 / 8 * signVal b₂ - 1 / 8 * signVal b₃ -
          1 / 8 * (signVal b₁ * signVal b₂) - 1 / 8 * (signVal b₁ * signVal b₃) -
          1 / 8 * (signVal b₂ * signVal b₃) -
          1 / 8 * (signVal b₁ * signVal b₂ * signVal b₃) := by
    cases b₁ <;> cases b₂ <;> cases b₃ <;> simp only [signVal] <;> norm_num
  have h3 (f : γ → Bool) :
      𝔼 g₁ : β → Bool, bernoulliAverage δ (fun μ => signVal (A (g₁ + satMask π f μ))) = 0 := by
    rw [← bernoulliAverage_expect_comm]
    simp_rw [add_comm _ (satMask π f _), Fintype.expect_add_left (fun g => signVal (A g))]
    simp only [← fourierCoeff_empty, hA.fourierCoeff_empty, bernoulliAverage_const]
  simp only [satProb, pairCorr, tripleCorr, hor, bernoulliAverage_sub, bernoulliAverage_const,
    bernoulliAverage_const_mul, expect_sub_distrib, Fintype.expect_const, ← mul_expect,
    ← fourierCoeff_empty, hA.fourierCoeff_empty, hB.fourierCoeff_empty, h3, mul_zero, sub_zero]
  ring

/-- **Walsh–Fourier expansion of `pairCorr`**
[Håstad, Section 6, Eq. (36), author PDF p. 44][Hastad2001]:
`pairCorr π δ A = ∑ T, F̂_A(T)² * ∏_{y ∈ π(T)} pairFactor δ |T ∩ π⁻¹(y)|`. -/
theorem pairCorr_eq_sum (π : β → γ) (δ : ℝ) (A : (β → Bool) → Bool) :
    pairCorr π δ A =
      ∑ T : Finset β, fourierCoeff (fun g => signVal (A g)) T ^ 2 *
        ∏ y ∈ T.image π, pairFactor δ (T.filter (fun x => π x = y)).card := by
  simp only [pairCorr, expect_bernoulliAverage_pair, expect_sum_comm]
  refine sum_congr rfl fun T _ => ?_
  simp only [← mul_expect, expect_sum_comm, expect_chi, mul_ite, mul_one, mul_zero]
  rw [sum_eq_single ∅ (fun S _ hS => ite_eq_right hS)
    (fun h => (h (mem_powerset.2 (empty_subset _))).elim), ite_eq_left rfl]
  simp only [tripleWeight, prod_empty, one_mul, sdiff_empty]

/-- **Walsh–Fourier expansion of `tripleCorr`**
[Håstad, Section 6, proof of Lemma 6.11, Eq. (42), author PDF p. 47][Hastad2001]:
`tripleCorr π δ B A = ∑ T, F̂_A(T)² * ∑_{S ⊆ π(T)} F̂_B(S) * tripleWeight π δ T S`. -/
theorem tripleCorr_eq_sum (π : β → γ) (δ : ℝ) (B : (γ → Bool) → Bool)
    (A : (β → Bool) → Bool) :
    tripleCorr π δ B A =
      ∑ T : Finset β, fourierCoeff (fun g => signVal (A g)) T ^ 2 *
        ∑ S ∈ (T.image π).powerset,
          fourierCoeff (fun f => signVal (B f)) S * tripleWeight π δ T S := by
  rw [tripleCorr]
  simp_rw [mul_assoc, bernoulliAverage_const_mul δ (signVal (B _)), ← mul_expect,
    expect_bernoulliAverage_pair, mul_sum]
  rw [expect_sum_comm]
  refine sum_congr rfl fun T _ => ?_
  rw [expect_sum_comm]
  refine sum_congr rfl fun S _ => ?_
  simp only [mul_left_comm (signVal (B _)), ← mul_expect, fourierCoeff]
  ring

end Expect

end SatTest

/-! ### Elementary soundness bounds -/

section Soundness

/-- For `0 ≤ δ ≤ 1`, every per-fiber pair factor has absolute value at most `1`. -/
theorem abs_pairFactor_le_one {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (s : ℕ) :
    |pairFactor δ s| ≤ 1 := by
  have h2 : |(1 - 2 * δ) ^ s| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)
  rw [pairFactor, abs_div, abs_two]
  linarith [abs_add_le ((-1 : ℝ) ^ s) ((1 - 2 * δ) ^ s), show |(-1 : ℝ) ^ s| = 1 by simp]

/-- For `0 ≤ δ ≤ 1 / 2` and `1 ≤ s`, every per-fiber pair factor satisfies
`|pairFactor δ s| ≤ 1 - δ`. -/
theorem abs_pairFactor_le_one_sub {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    {s : ℕ} (hs : 1 ≤ s) :
    |pairFactor δ s| ≤ 1 - δ := by
  have hpow0 : 0 ≤ (1 - 2 * δ) ^ s := pow_nonneg (by linarith) s
  have hpow1 : (1 - 2 * δ) ^ s ≤ 1 - 2 * δ := by
    simpa only [pow_one] using pow_le_pow_of_le_one (by linarith) (by linarith) hs
  rw [pairFactor]
  rcases Nat.even_or_odd s with h | h <;>
    simp only [h.neg_one_pow, abs_le] <;>
    constructor <;> linarith

/-- For `0 ≤ δ ≤ 1` and odd `s`, `|pairFactor δ s| ≤ s * δ` by Bernoulli's inequality. -/
theorem abs_pairFactor_le_mul_of_odd {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {s : ℕ} (hs : Odd s) :
    |pairFactor δ s| ≤ (s : ℝ) * δ := by
  have hpow_le : (1 - 2 * δ) ^ s ≤ 1 := by
    refine (le_abs_self _).trans ?_
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)
  have hbern := one_add_mul_sub_le_pow (show (-1 : ℝ) ≤ 1 - 2 * δ by linarith) s
  rw [pairFactor, hs.neg_one_pow]
  exact abs_le.2 ⟨by linarith, by nlinarith [Nat.cast_nonneg (α := ℝ) s]⟩

/-- For `0 ≤ δ ≤ 1 / 2` and `1 ≤ s`, `pairFactor δ s ^ 2 + tripleFactor δ s ^ 2 ≤ 1 - δ`. -/
theorem pairFactor_sq_add_tripleFactor_sq_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    {s : ℕ} (hs : 1 ≤ s) :
    pairFactor δ s ^ 2 + tripleFactor δ s ^ 2 ≤ 1 - δ := by
  rw [pairFactor_sq_add_tripleFactor_sq]
  have hpow : (1 - 2 * δ) ^ (2 * s) ≤ 1 - 2 * δ := by
    simpa only [pow_one] using
      pow_le_pow_of_le_one (by linarith) (by linarith) (by omega : 1 ≤ 2 * s)
  linarith

/-- **Odd-set pair-factor product bound**
[Håstad, Section 6, proof of Lemma 6.8, author PDF p. 45][Hastad2001]: for `0 ≤ δ ≤ 1` and a set
`T` of odd cardinality, at least one fiber of `T` under `π` has odd size, so
`|∏ y ∈ T.image π, pairFactor δ |T ∩ π⁻¹(y)|| ≤ #T * δ`. Lemma 6.8 itself bounds the
`B̂_β^2`-weighted sum over `|β| ≤ δ ε⁻¹` (here the `F̂_A(T)^2`-weighted sum); this theorem is the
per-character product bound inside its proof. -/
theorem abs_prod_pairFactor_le_mul_of_odd [DecidableEq γ] (π : β → γ) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {T : Finset β} (hT : Odd T.card) :
    |∏ y ∈ T.image π, pairFactor δ (T.filter (fun x => π x = y)).card| ≤ (T.card : ℝ) * δ := by
  obtain ⟨y₀, hy₀, hodd⟩ : ∃ y ∈ T.image π, Odd (T.filter (fun x => π x = y)).card := by
    by_contra! h
    have heven := Finset.even_sum _ fun y hy => h y hy
    rw [Finset.sum_card_fiberwise_eq_card_filter,
      filter_true_of_mem fun x hx => mem_image_of_mem π hx] at heven
    exact Nat.not_odd_iff_even.2 heven hT
  rw [Finset.abs_prod, ← Finset.mul_prod_erase _ _ hy₀]
  refine (mul_le_of_le_one_right (abs_nonneg _)
      (prod_le_one₀ (fun _ _ => abs_nonneg _) fun y _ => abs_pairFactor_le_one hδ0 hδ1 _)).trans
    ((abs_pairFactor_le_mul_of_odd hδ0 hδ1 hodd).trans ?_)
  gcongr
  exact filter_subset _ _

/-- **Exponential decay of the pair-factor product in image size**: for `0 ≤ δ ≤ 1 / 2` and
`b ≤ #(T.image π)`, `|∏ y ∈ T.image π, pairFactor δ |T ∩ π⁻¹(y)|| ≤ (1 - δ) ^ b`. -/
theorem abs_prod_pairFactor_le_pow [DecidableEq γ] (π : β → γ) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) (T : Finset β) {b : ℕ} (hb : b ≤ (T.image π).card) :
    |∏ y ∈ T.image π, pairFactor δ (T.filter (fun x => π x = y)).card| ≤ (1 - δ) ^ b := by
  rw [Finset.abs_prod]
  calc ∏ y ∈ T.image π, |pairFactor δ (T.filter (fun x => π x = y)).card|
      ≤ ∏ _y ∈ T.image π, (1 - δ) := prod_le_prod₀ (fun _ _ => abs_nonneg _) fun y hy => by
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
        exact abs_pairFactor_le_one_sub hδ0 hδ1 (card_pos.2 ⟨x, mem_filter.2 ⟨hx, rfl⟩⟩)
    _ = (1 - δ) ^ (T.image π).card := prod_const _
    _ ≤ (1 - δ) ^ b := pow_le_pow_of_le_one (by linarith) (by linarith) hb

/-- For `0 ≤ δ ≤ 1`, the sum of squared triple weights over `S ⊆ T.image π` is at most `1`. -/
private theorem sum_tripleWeight_sq_le_one [DecidableEq γ] (π : β → γ) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (T : Finset β) :
    ∑ S ∈ (T.image π).powerset, tripleWeight π δ T S ^ 2 ≤ 1 := by
  rw [sum_tripleWeight_sq_eq]
  refine prod_le_one₀ (fun y _ => div_nonneg (add_nonneg zero_le_one
      (pow_mul (1 - 2 * δ) 2 _ ▸ pow_nonneg (sq_nonneg _) _)) zero_le_two) fun y _ => ?_
  have hsq : (1 - 2 * δ) ^ (2 * (T.filter (fun x => π x = y)).card) ≤ 1 :=
    pow_mul (1 - 2 * δ) 2 _ ▸ pow_le_one₀ (sq_nonneg _)
      ((sq_le_one_iff_abs_le_one _).2 (abs_le.2 ⟨by linarith, by linarith⟩))
  linarith

/-- **Exponential decay of the triple-weight inner sum in image size**, adapting
[Håstad, Section 6, proof of Lemma 6.11, Eqs. (44)–(45), author PDF pp. 47–48][Hastad2001]: for
`0 ≤ δ ≤ 1 / 2` and `b ≤ #(T.image π)`,
`|∑ S ∈ (T.image π).powerset, F̂_B(S) * tripleWeight π δ T S| ≤ √((1 - δ) ^ b)`. This replaces
Håstad's exponential per-fiber bound `e^{-min(1, s_x ε) / 2}` (Eq. (39)) with the elementary
`(1 - δ)` per-fiber bound suited to smooth Label Cover. -/
theorem abs_sum_fourierCoeff_mul_tripleWeight_le [Fintype γ] [DecidableEq γ]
    (π : β → γ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (B : (γ → Bool) → Bool) (T : Finset β) {b : ℕ} (hb : b ≤ (T.image π).card) :
    |∑ S ∈ (T.image π).powerset,
        fourierCoeff (fun f => signVal (B f)) S * tripleWeight π δ T S| ≤
      Real.sqrt ((1 - δ) ^ b) := by
  refine Real.le_sqrt_of_sq_le ((sq_abs _).trans_le <|
    (sum_mul_sq_le_sq_mul_sq (T.image π).powerset _ (tripleWeight π δ T)).trans <|
      (mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _)
        (sum_fourierCoeff_sq_signVal_le_one B _)).trans ?_)
  rw [sum_tripleWeight_sq_eq]
  refine ((prod_le_prod₀ (fun y _ => by
      rw [← pairFactor_sq_add_tripleFactor_sq]
      positivity) fun y hy => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    rw [← pairFactor_sq_add_tripleFactor_sq]
    exact pairFactor_sq_add_tripleFactor_sq_le hδ0 hδ1
      (card_pos.2 ⟨x, mem_filter.2 ⟨hx, rfl⟩⟩)).trans_eq (prod_const _)).trans
    (pow_le_pow_of_le_one (by linarith) (by linarith) hb)

/-- **Unconditional bound on the triple-weight inner sum**: for `0 ≤ δ ≤ 1`,
`|∑ S ∈ (T.image π).powerset, F̂_B(S) * tripleWeight π δ T S| ≤ 1`. -/
theorem abs_sum_fourierCoeff_mul_tripleWeight_le_one [Fintype γ] [DecidableEq γ]
    (π : β → γ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (B : (γ → Bool) → Bool) (T : Finset β) :
    |∑ S ∈ (T.image π).powerset,
        fourierCoeff (fun f => signVal (B f)) S * tripleWeight π δ T S| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]
  exact (sum_mul_sq_le_sq_mul_sq (T.image π).powerset
      (fun S => fourierCoeff (fun f => signVal (B f)) S) (tripleWeight π δ T)).trans <|
    (mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _)
      (sum_fourierCoeff_sq_signVal_le_one B _)).trans (sum_tripleWeight_sq_le_one π hδ0 hδ1 T)

/-- **Low-degree Cauchy–Schwarz and Parseval soundness bound for `tripleCorr`**, adapting
[Håstad, Section 6, proof of Lemma 6.11, author PDF pp. 47–48][Hastad2001] (combining
Eqs. (42)–(45) and the Cauchy–Schwarz inequality on p. 48) to `spectralWeight` from
`CslibFrontier.Computability.PCP.Approximation.Hastad.LinearTest`: for any odd table `B`, any
table `A`, noise rate `0 ≤ δ ≤ 1`, and degree cutoff `k`, the squared low-degree part of
`tripleCorr π δ B A` is at most `k * ∑ x, spectralWeight k A x * spectralWeight k B (π x)` (and
hence also at most `k ^ 2` times that sum). -/
theorem lowDegree_tripleCorr_sq_le [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (π : β → γ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (k : ℕ)
    {B : (γ → Bool) → Bool} (hB : IsOdd B) (A : (β → Bool) → Bool) :
    (∑ T ∈ univ.filter (fun T : Finset β => T.card < k),
        fourierCoeff (fun g => signVal (A g)) T ^ 2 *
          ∑ S ∈ (T.image π).powerset,
            fourierCoeff (fun f => signVal (B f)) S * tripleWeight π δ T S) ^ 2 ≤
      (k : ℝ) * ∑ x : β, spectralWeight k A x * spectralWeight k B (π x) := by
  set F_A := fourierCoeff (fun g => signVal (A g))
  set F_B := fourierCoeff (fun f => signVal (B f))
  set L : Finset (Finset β) := univ.filter (fun T : Finset β => T.card < k)
  set c : Finset β → ℝ := fun T => ∑ S ∈ (T.image π).powerset, F_B S * tripleWeight π δ T S
  have hB_sum (T : Finset β) (hTk : T.card < k) :
      ∑ S ∈ (T.image π).powerset, F_B S ^ 2 ≤ ∑ x ∈ T, spectralWeight k B (π x) := by
    refine (sum_le_sum (g := fun S => ∑ x ∈ T, if π x ∈ S then F_B S ^ 2 / S.card else 0)
        fun S hS => ?_).trans ?_
    · rcases S.eq_empty_or_nonempty with rfl | hne
      · simp [F_B, hB.fourierCoeff_empty]
      · have himg : S ⊆ (T.filter (fun x => π x ∈ S)).image π := fun y hy => by
          obtain ⟨x, hx, rfl⟩ := mem_image.1 (mem_powerset.1 hS hy)
          exact mem_image_of_mem π (mem_filter.2 ⟨hx, hy⟩)
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_div_assoc',
          le_div_iff₀' (Nat.cast_pos.2 hne.card_pos)]
        gcongr
        exact (card_le_card himg).trans card_image_le
    · rw [sum_comm]
      refine sum_le_sum fun x _ => (sum_filter _ _).symm.trans_le (sum_le_sum_of_subset_of_nonneg
        (fun S hS => mem_filter.2 ⟨mem_univ S, ((card_le_card (mem_powerset.1
          (mem_filter.1 hS).1)).trans card_image_le).trans_lt hTk, (mem_filter.1 hS).2⟩)
        fun _ _ _ => by positivity)
  have hcs1 : (∑ T ∈ L, F_A T ^ 2 * c T) ^ 2 ≤ ∑ T ∈ L, F_A T ^ 2 * c T ^ 2 := by
    have h := sum_mul_sq_le_sq_mul_sq L F_A fun T => F_A T * c T
    exact (congrArg (· ^ 2) (sum_congr rfl fun _ _ => by ring)).trans_le <|
      h.trans ((mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _)
        (sum_fourierCoeff_sq_signVal_le_one A L)).trans_eq (sum_congr rfl fun _ _ => by ring))
  have hterm (T : Finset β) (hTL : T ∈ L) :
      F_A T ^ 2 * c T ^ 2 ≤ (k : ℝ) * ∑ x ∈ T, (F_A T ^ 2 / T.card) * spectralWeight k B (π x) := by
    have hc : c T ^ 2 ≤ ∑ x ∈ T, spectralWeight k B (π x) :=
      ((sum_mul_sq_le_sq_mul_sq _ F_B (tripleWeight π δ T)).trans
        (mul_le_of_le_one_right (sum_nonneg fun _ _ => sq_nonneg _)
          (sum_tripleWeight_sq_le_one π hδ0 hδ1 T))).trans (hB_sum T (mem_filter.1 hTL).2)
    rcases T.eq_empty_or_nonempty with rfl | hne
    · simp only [sum_empty, mul_zero] at hc ⊢
      nlinarith [sq_nonneg (c ∅), sq_nonneg (F_A ∅)]
    · rw [← mul_sum, ← mul_assoc]
      have hA : F_A T ^ 2 ≤ (k : ℝ) * (F_A T ^ 2 / T.card) := by
        rw [mul_div_assoc', le_div_iff₀' (Nat.cast_pos.2 hne.card_pos)]
        gcongr
        exact (mem_filter.1 hTL).2.le
      exact mul_le_mul hA hc (sq_nonneg _) (by positivity)
  refine hcs1.trans ((sum_le_sum hterm).trans_eq ?_)
  rw [← mul_sum]
  congr 1
  rw [show (∑ T ∈ L, ∑ x ∈ T, (F_A T ^ 2 / T.card) * spectralWeight k B (π x)) =
      ∑ T ∈ L, ∑ x : β, (if x ∈ T then F_A T ^ 2 / T.card else 0) * spectralWeight k B (π x) from
        sum_congr rfl fun _ _ => by simp only [ite_mul, zero_mul, sum_ite_mem, univ_inter],
    sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_mul, ← sum_filter, filter_filter]
  rfl

end Soundness

/-! ### Degenerate-mask bounds -/

section DegenerateMask

variable [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

/-- The uniform expectation over `f : γ → Bool` of a product of coordinatewise factors is the
product of their midpoints. -/
private theorem expect_prod_bool (s : Finset γ) (g : γ → Bool → ℝ) :
    (𝔼 f : γ → Bool, ∏ y ∈ s, g y (f y)) = ∏ y ∈ s, (g y false + g y true) / 2 := by
  simp_rw [← Fintype.prod_ite_mem s]
  rw [← bernoulliAverage_one_half,
    bernoulliAverage_prod (1 / 2) fun y b => if y ∈ s then g y b else 1]
  refine prod_congr rfl fun y _ => ?_
  by_cases hy : y ∈ s <;> simp [hy]
  ring

/-- **Zero-mask probability bound**: for `0 ≤ δ ≤ 1`, the probability that `satMask π f μ = 0`
is at most `(1 / 2) ^ #(univ.image π)`. -/
theorem prob_satMask_eq_zero_le (π : β → γ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (𝔼 f : γ → Bool,
        bernoulliAverage δ fun μ => if satMask π f μ = 0 then (1 : ℝ) else 0) ≤
      (1 / 2 : ℝ) ^ (univ.image π).card := by
  refine (expect_le_expect fun f _ => (bernoulliAverage_mono hδ0 hδ1 fun μ => ?_).trans_eq
      (bernoulliAverage_const δ (∏ y ∈ univ.image π, if f y then (1 : ℝ) else 0))).trans_eq ?_
  · rw [prod_boole]
    by_cases h0 : satMask π f μ = 0
    · have hf : ∀ y ∈ univ.image π, f y = true := fun y hy => by
        obtain ⟨x, _, rfl⟩ := mem_image.1 hy
        exact (by simpa [satMask, Bool.zero_eq_false] using congrFun h0 x :
          f (π x) = true ∧ μ x = false).1
      simp [h0, hf]
    · simp only [h0, ↓reduceIte]
      positivity
  · rw [expect_prod_bool (univ.image π) fun _ b => if b then (1 : ℝ) else 0]
    simp

/-- **All-ones-mask probability bound**: for `0 ≤ δ ≤ 1`, the probability that
`satMask π f μ = fun _ => true` is at most `((1 + δ) / 2) ^ #(univ.image π)`. -/
theorem prob_satMask_eq_one_le (π : β → γ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (𝔼 f : γ → Bool,
        bernoulliAverage δ fun μ => if satMask π f μ = (fun _ => true) then (1 : ℝ) else 0) ≤
      ((1 + δ) / 2) ^ (univ.image π).card := by
  have hbern (f : γ → Bool) :
      bernoulliAverage δ (fun μ => if satMask π f μ = (fun _ => true) then (1 : ℝ) else 0) =
        ∏ y ∈ univ.image π, if f y then δ ^ (univ.filter (fun x => π x = y)).card else 1 := by
    rw [show (fun μ => if satMask π f μ = (fun _ => true) then (1 : ℝ) else 0) =
        fun μ => ∏ x : β, if !f (π x) || μ x then (1 : ℝ) else 0 from
          funext fun μ => by
            simp only [prod_boole, mem_univ, forall_const, ← funext_iff]
            rfl,
      bernoulliAverage_prod δ fun x b => if !f (π x) || b then (1 : ℝ) else 0,
      ← prod_fiberwise_of_maps_to (g := π) (fun x _ => mem_image_of_mem π (mem_univ x))]
    refine prod_congr rfl fun y _ => ?_
    rw [prod_congr rfl fun x hx => by rw [(mem_filter.1 hx).2], prod_const]
    cases f y <;> simp
  simp only [hbern]
  rw [expect_prod_bool (univ.image π) fun y b =>
    if b then δ ^ (univ.filter (fun x => π x = y)).card else 1]
  refine (prod_le_prod₀ (fun _ _ => by positivity) fun y hy => ?_).trans_eq (prod_const _)
  obtain ⟨x, _, rfl⟩ := mem_image.1 hy
  have hcard : 1 ≤ (univ.filter (fun z => π z = π x)).card :=
    card_pos.2 ⟨x, mem_filter.2 ⟨mem_univ x, rfl⟩⟩
  have hpow : δ ^ (univ.filter (fun z => π z = π x)).card ≤ δ := by
    simpa only [pow_one] using pow_le_pow_of_le_one hδ0 hδ1 hcard
  simp only [Bool.false_eq_true, ↓reduceIte]
  linarith

/-- **Degenerate-mask probability bound**: for `0 ≤ δ ≤ 1 / 2`, the probability that `satMask π f μ`
is constant (`0` or all-`true`) is at most `2 * (3 / 4) ^ #(univ.image π)`. -/
theorem prob_satMask_degenerate_le (π : β → γ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    (𝔼 f : γ → Bool,
        bernoulliAverage δ fun μ =>
          if satMask π f μ = 0 ∨ satMask π f μ = (fun _ => true) then (1 : ℝ) else 0) ≤
      2 * (3 / 4 : ℝ) ^ (univ.image π).card := by
  have hle := expect_le_expect (s := univ) fun (f : γ → Bool) _ =>
    bernoulliAverage_mono hδ0 (by linarith) fun μ =>
      (by split_ifs <;> simp_all :
        (if satMask π f μ = 0 ∨ satMask π f μ = (fun _ => true) then (1 : ℝ) else 0) ≤
          (if satMask π f μ = 0 then (1 : ℝ) else 0) +
            (if satMask π f μ = (fun _ => true) then 1 else 0))
  simp only [bernoulliAverage_add, expect_add_distrib] at hle
  linarith [prob_satMask_eq_zero_le π hδ0 (by linarith),
    prob_satMask_eq_one_le π hδ0 (by linarith),
    pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)
      (univ.image π).card,
    pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ (1 + δ) / 2) (by linarith : (1 + δ) / 2 ≤ 3 / 4)
      (univ.image π).card]

end DegenerateMask

/-! ### Concrete boundary and non-vacuity witnesses -/

/-- Matching Long Code tables on `Bool` pass `3S_{1/4}` with probability `1`. -/
private example :
    satProb (id : Bool → Bool) (1 / 4 : ℝ) (longCode false) (longCode false) = 1 :=
  satProb_longCode id (1 / 4) false

/-- Mismatched folded Long Code tables on `Bool` pass `3S_{1/4}` with probability `29 / 32 < 1`. -/
private example :
    satProb (id : Bool → Bool) (1 / 4 : ℝ) (longCode false) (longCode true) = 29 / 32 ∧
      satProb (id : Bool → Bool) (1 / 4 : ℝ) (longCode false) (longCode true) < 1 := by
  have hfc (a : Bool) (T : Finset Bool) :
      fourierCoeff (fun g => signVal (longCode a g)) T = if {a} = T then 1 else 0 := by
    rw [show (fun g => signVal (longCode a g)) = chi ℝ {a} from funext (signVal_longCode a),
      fourierCoeff_chi]
  have hpair : pairCorr (id : Bool → Bool) (1 / 4 : ℝ) (longCode true) = -(1 / 4) := by
    rw [pairCorr_eq_sum]
    simp only [hfc, ite_pow, one_pow, zero_pow two_ne_zero, ite_mul, one_mul, zero_mul,
      sum_ite_eq, mem_univ, ↓reduceIte, image_id, prod_singleton]
    have hcard : ({true} : Finset Bool).filter (fun x => id x = true) = {true} := by decide
    rw [hcard, card_singleton, pairFactor]
    norm_num
  have htriple :
      tripleCorr (id : Bool → Bool) (1 / 4 : ℝ) (longCode false) (longCode true) = 0 := by
    rw [tripleCorr_eq_sum]
    simp only [hfc, ite_pow, one_pow, zero_pow two_ne_zero, ite_mul, one_mul, zero_mul,
      sum_ite_eq, mem_univ, ↓reduceIte, image_id, mem_powerset, singleton_subset_iff,
      mem_singleton, Bool.false_eq_true]
  have hsat :
      satProb (id : Bool → Bool) (1 / 4 : ℝ) (longCode false) (longCode true) = 29 / 32 := by
    rw [satProb_eq_of_isOdd id (1 / 4) (isOdd_longCode false) (isOdd_longCode true), hpair,
      htriple]
    norm_num
  exact ⟨hsat, by linarith⟩

/-- Constant `false` tables on `Bool` pass `3S_{1/4}` with probability `0 < 1`. -/
private example :
    satProb (id : Bool → Bool) (1 / 4 : ℝ) (fun _ => false) (fun _ => false) < 1 := by
  have h0 : satProb (id : Bool → Bool) (1 / 4 : ℝ) (fun _ => false) (fun _ => false) = 0 := by
    simp only [satProb, Bool.or_self, Bool.false_eq_true, ↓reduceIte, bernoulliAverage_const,
      Fintype.expect_const]
  linarith

/-- Non-triviality of `prob_satMask_degenerate_le` at a concrete projection of image size `3`:
the upper bound `2 * (3 / 4) ^ 3 = 27 / 32` is strictly below `1`. -/
private example :
    (𝔼 f : Fin 3 → Bool, bernoulliAverage (1 / 4 : ℝ) fun μ =>
        if satMask (id : Fin 3 → Fin 3) f μ = 0 ∨
            satMask (id : Fin 3 → Fin 3) f μ = (fun _ => true) then (1 : ℝ) else 0) < 1 := by
  refine (prob_satMask_degenerate_le (id : Fin 3 → Fin 3) (by norm_num) (by norm_num)).trans_lt ?_
  simp only [image_id, card_univ, Fintype.card_fin]
  norm_num

end Cslib.PCP.Hastad
