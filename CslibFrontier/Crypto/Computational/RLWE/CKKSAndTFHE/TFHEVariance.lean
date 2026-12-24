/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.Noise
public import CslibFrontier.Probability.PMF.Variance
public import CslibFrontier.Probability.Product

import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product.Estimator
import CslibFrontier.Probability.Product.Split
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# TFHE External-Product and Blind-Rotation Additive Noise-Variance Bounds

Formalizes the exact per-step noise decomposition, monomial-rotation second-moment isometry,
external-product variance bound, `n`-step adaptive blind-rotation additive noise-variance bound,
and Chebyshev tail-probability links to `TFHE.pbsNoiseMarginOK` and `TFHE.pbsDecodeErrorGame`
over `CslibFrontier.Crypto.Computational.RLWE.TFHE`:

1. **Monomial rotation isometry** (`rotIdx`, `rotSign`,
   `coeffs_negacyclicMonomial_mul`, `expect_negacyclicMonomial_mul`,
   `expect_sq_negacyclicMonomial_mul`, `variance_negacyclicMonomial_mul`): multiplying any integer
   negacyclic polynomial by `negacyclicMonomial e` permutes coordinates via `rotIdx e` up to
   `±1` signs `rotSign e i`, hence preserves coefficientwise zero mean, second moment, and
   variance identically.
2. **Exact blind-rotation noise decomposition** (`blindRotatePrefix`, `blindRotateStepDiff`,
   `suffixRotExp`, `blindRotateNoise`, `blindRotateNoise_zero`, `blindRotateNoise_succ`,
   `phase_blindRotate_eq_blindRotateNoise`, `phase_blindRotate_testPoly_coeff0_eq`): expresses the
   exact integer phase error of `TFHE.blindRotate` as the sum over `k : Fin n` of rotated per-step
   `rgswExtNoise` polynomials, with exact modular phase identity and `ℓ_∞` bound recovery.
3. **External-product variance bound** (`RGSWCoeffIdx`, `rgswErrPoly₀`, `rgswErrPoly₁`,
   `rgswExtCoeff`, `rgswExtNoise_coeffs_eq_sum`, `expect_rgswExtNoise_eq_zero`,
   `variance_rgswExtNoise_eq_sum`, `variance_rgswExtNoise_le`): under independent RGSW error
   coefficients with variance `≤ σ²`, every coefficient of `rgswExtNoise b ℓ ct e₀ e₁` has variance
   `≤ 2 * ℓ * d * ((2 ^ b - 1 : ℕ) : ℝ) ^ 2 * σ ^ 2` (and mean `0` whenever the coordinate errors
   have mean `0`).
4. **`n`-step blind-rotation additive variance bound** (`bkCoeffProductLaw`,
   `blindRotateVarianceBound`, `expect_blindRotateNoise_eq_zero`, `variance_blindRotateNoise_le`):
   by induction on `n` splitting the last bootstrapping-key entry via `Fin.snoc`, every
   coefficient of `blindRotateNoise` for the genuine adaptive `TFHE.blindRotate` has mean `0` and
   variance strictly additive in `n`:
   `Var((blindRotateNoise ...).coeffs i) ≤ n * (2 * ℓ * d * ((2 ^ b_g - 1 : ℕ) : ℝ) ^ 2 * σ ^ 2)`.
5. **Chebyshev tail bounds and PBS decoding links** (`blindRotateNoise_chebyshev_coeff_le`,
   `blindRotateNoise_chebyshev_linf_le`, `bkErrLawOfCoeff`, `bkErrLawOfCoeff_tail_le`,
   `bkErrLawOfCoeff_tail_chebyshev_le`, `pbs_decode_correct_of_blindRotateNoise`,
   `succProbability_pbsDecodeErrorGame_le_of_variance`,
   `succProbability_pbsDecodeErrorGame_le_of_brTail`,
   `succProbability_pbsDecodeErrorGame_le_of_blindRotateVariance`): derives per-coefficient and
   `ℓ_∞` Chebyshev tail probabilities and links both to `TFHE.pbsNoiseMarginOK` /
   `TFHE.succProbability_pbsDecodeErrorGame_le` and directly to a square-root-scaling blind-rotation
   noise budget in `TFHE.pbsDecodeErrorGame`.

## Scope

* Analyzes the base-`2^b` gadget decomposition (`polyDecomp` with digits in `[0, 2^b - 1]`) and
  exact `TFHE.blindRotate` / `TFHE.pbsDecodeErrorGame` from `RLWE.TFHE` under arbitrary finite
  independent zero-mean coefficient error distributions.
* Background references `[ChillottiGamaGeorgievaIzabachene2016]` and `[GentrySahaiWaters2013]` are
  cited without claiming primary-source internal theorem or page locators.

## Main definitions

* `Cslib.Crypto.RLWE.CKKSAndTFHE.rotIdx`, `Cslib.Crypto.RLWE.CKKSAndTFHE.rotSign`:
  signed coordinate index and sign induced by `negacyclicMonomial e`.
* `Cslib.Crypto.RLWE.CKKSAndTFHE.blindRotatePrefix`,
  `Cslib.Crypto.RLWE.CKKSAndTFHE.blindRotateStepDiff`,
  `Cslib.Crypto.RLWE.CKKSAndTFHE.suffixRotExp`,
  `Cslib.Crypto.RLWE.CKKSAndTFHE.blindRotateNoise`: exact additive per-step blind-rotation noise.
* `Cslib.Crypto.RLWE.CKKSAndTFHE.RGSWCoeffIdx`, `Cslib.Crypto.RLWE.CKKSAndTFHE.rgswErrPoly₀`,
  `Cslib.Crypto.RLWE.CKKSAndTFHE.rgswErrPoly₁`, `Cslib.Crypto.RLWE.CKKSAndTFHE.rgswExtCoeff`,
  `Cslib.Crypto.RLWE.CKKSAndTFHE.bkCoeffProductLaw`,
  `Cslib.Crypto.RLWE.CKKSAndTFHE.bkErrLawOfCoeff`,
  `Cslib.Crypto.RLWE.CKKSAndTFHE.rgswExtVarianceBound`,
  `Cslib.Crypto.RLWE.CKKSAndTFHE.blindRotateVarianceBound`: independent RGSW coefficient error
  model and additive variance budgets.

## Main results

* `Cslib.Crypto.RLWE.CKKSAndTFHE.coeffs_negacyclicMonomial_mul`,
  `Cslib.Crypto.RLWE.CKKSAndTFHE.variance_negacyclicMonomial_mul`: monomial rotation isometry.
* `Cslib.Crypto.RLWE.CKKSAndTFHE.phase_blindRotate_eq_blindRotateNoise`,
  `Cslib.Crypto.RLWE.CKKSAndTFHE.phase_blindRotate_testPoly_coeff0_eq`: exact blind-rotation
  phase decomposition.
* `Cslib.Crypto.RLWE.CKKSAndTFHE.expect_rgswExtNoise_eq_zero`,
  `Cslib.Crypto.RLWE.CKKSAndTFHE.variance_rgswExtNoise_le`: external-product mean and variance.
* `Cslib.Crypto.RLWE.CKKSAndTFHE.expect_blindRotateNoise_eq_zero`,
  `Cslib.Crypto.RLWE.CKKSAndTFHE.variance_blindRotateNoise_le`: `n`-step adaptive blind-rotation
  additive noise-variance bound.
* `Cslib.Crypto.RLWE.CKKSAndTFHE.blindRotateNoise_chebyshev_coeff_le`,
  `Cslib.Crypto.RLWE.CKKSAndTFHE.bkErrLawOfCoeff_tail_le`,
  `Cslib.Crypto.RLWE.CKKSAndTFHE.succProbability_pbsDecodeErrorGame_le_of_variance`,
  `Cslib.Crypto.RLWE.CKKSAndTFHE.succProbability_pbsDecodeErrorGame_le_of_brTail`,
  `Cslib.Crypto.RLWE.CKKSAndTFHE.succProbability_pbsDecodeErrorGame_le_of_blindRotateVariance`:
  Chebyshev tail bounds and PBS decoding-error probability bounds (the `_of_brTail` form accepts
  any uniform blind-rotation tail bound).

## References

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013],
  CRYPTO 2013.
-/

public section

namespace Cslib.Crypto.RLWE.CKKSAndTFHE

open Cslib Cslib.Negacyclic Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.TFHE
open Cslib.Probability
open scoped BigOperators _root_.Matrix NNReal ENNReal

/-! ### 1. Monomial Rotation Isometry -/

/-- Source coordinate index mapped to coefficient `i` under multiplication by
`negacyclicMonomial e`. -/
@[expose] def rotIdx {d : ℕ} (e : ℕ) (i : Fin d) : Fin d :=
  if h : e % d ≤ i.val then
    ⟨i.val - e % d, by omega⟩
  else
    ⟨d + i.val - e % d, by
      have hmod := Nat.mod_lt e (Nat.zero_lt_of_lt i.isLt)
      omega⟩

/-- Sign factor (`±1`) multiplying coefficient `rotIdx e i` under multiplication by
`negacyclicMonomial e`. -/
@[expose] def rotSign {d : ℕ} (e : ℕ) (i : Fin d) : ℤ :=
  (if e % d ≤ i.val then 1 else -1) * (-1 : ℤ) ^ (e / d)

/-- `rotSign e i ^ 2 = 1` for every exponent `e` and coordinate `i`. -/
@[simp, scoped grind =]
theorem rotSign_sq {d : ℕ} (e : ℕ) (i : Fin d) : rotSign e i ^ 2 = 1 := by
  rw [rotSign, mul_pow, ← pow_mul, mul_comm (e / d) 2, pow_mul, neg_one_sq, one_pow, mul_one]
  split_ifs <;> norm_num

/-- Real-valued square of `rotSign e i` equals `1`. -/
@[simp, scoped grind =]
theorem rotSign_real_sq {d : ℕ} (e : ℕ) (i : Fin d) : ((rotSign e i : ℝ)) ^ 2 = 1 := by
  exact_mod_cast rotSign_sq e i

/-- Exact signed-permutation coefficient formula for multiplication by `negacyclicMonomial e`. -/
theorem coeffs_negacyclicMonomial_mul {d : ℕ} (e : ℕ) (p : Negacyclic ℤ d) (i : Fin d) :
    (negacyclicMonomial e * p).coeffs i = rotSign e i * p.coeffs (rotIdx e i) := by
  have hpos : 0 < d := Nat.zero_lt_of_lt i.isLt
  rw [mul_comm, Negacyclic.coeffs_mul, negacyclicMul, Matrix.mulVec, dotProduct]
  let j₀ : Fin d := ⟨e % d, Nat.mod_lt e hpos⟩
  rw [Finset.sum_eq_single j₀]
  · simp only [coeffs_negacyclicMonomial, j₀, ↓reduceIte, rotMatrix, Matrix.of_apply, rotSign,
      rotIdx]
    by_cases hle : e % d ≤ i.val
    · simp only [dite_eq_left hle, ite_eq_left hle]
      ring
    · simp only [dite_eq_right hle, ite_eq_right hle]
      ring
  · intro j _ hj
    have hne : e % d ≠ j.val := fun h => hj (Fin.ext h.symm)
    rw [coeffs_negacyclicMonomial, ite_eq_right hne, mul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j₀) hj

/-- Expectation of a rotated polynomial coefficient scales by `rotSign e i`. -/
theorem expect_negacyclicMonomial_mul {α : Type*} [Fintype α] {d : ℕ}
    (μ : PMF α) (X : α → Negacyclic ℤ d) (e : ℕ) (i : Fin d) :
    Probability.PMF.expect μ (fun x => ((negacyclicMonomial e * X x).coeffs i : ℝ)) =
      (rotSign e i : ℝ) * Probability.PMF.expect μ (fun x => ((X x).coeffs (rotIdx e i) : ℝ)) := by
  simp only [coeffs_negacyclicMonomial_mul, Int.cast_mul, mul_comm (rotSign e i : ℝ)]
  rw [Probability.PMF.expect_mul_const]

/-- Multiplication by `negacyclicMonomial e` preserves zero mean on rotated coordinates. -/
theorem expect_negacyclicMonomial_mul_eq_zero {α : Type*} [Fintype α] {d : ℕ}
    (μ : PMF α) (X : α → Negacyclic ℤ d) (e : ℕ) (i : Fin d)
    (hmean : Probability.PMF.expect μ (fun x => ((X x).coeffs (rotIdx e i) : ℝ)) = 0) :
    Probability.PMF.expect μ (fun x => ((negacyclicMonomial e * X x).coeffs i : ℝ)) = 0 := by
  rw [expect_negacyclicMonomial_mul, hmean, mul_zero]

/-- **Monomial rotation second-moment isometry**: multiplying by `negacyclicMonomial e` preserves
the second moment of coordinate `i` up to the bijection `rotIdx e`. -/
theorem expect_sq_negacyclicMonomial_mul {α : Type*} [Fintype α] {d : ℕ}
    (μ : PMF α) (X : α → Negacyclic ℤ d) (e : ℕ) (i : Fin d) :
    Probability.PMF.expect μ (fun x => (((negacyclicMonomial e * X x).coeffs i : ℝ)) ^ 2) =
      Probability.PMF.expect μ (fun x => (((X x).coeffs (rotIdx e i) : ℝ)) ^ 2) := by
  simp only [coeffs_negacyclicMonomial_mul, Int.cast_mul, mul_pow, rotSign_real_sq, one_mul]

/-- **Monomial rotation variance isometry**: multiplying by `negacyclicMonomial e` preserves
coefficientwise variance identically up to the coordinate permutation `rotIdx e`. -/
theorem variance_negacyclicMonomial_mul {α : Type*} [Fintype α] {d : ℕ}
    (μ : PMF α) (X : α → Negacyclic ℤ d) (e : ℕ) (i : Fin d) :
    Probability.PMF.variance μ (fun x => ((negacyclicMonomial e * X x).coeffs i : ℝ)) =
      Probability.PMF.variance μ (fun x => ((X x).coeffs (rotIdx e i) : ℝ)) := by
  rw [Probability.PMF.variance_eq_expect_sq_sub_sq, Probability.PMF.variance_eq_expect_sq_sub_sq,
    expect_sq_negacyclicMonomial_mul, expect_negacyclicMonomial_mul, mul_pow, rotSign_real_sq,
    one_mul]

/-! ### 2. Exact Blind-Rotation Noise Decomposition -/

/-- Prefix accumulator after the first `k ≤ n` CMux steps of `TFHE.blindRotate`. -/
@[expose] def blindRotatePrefix {d q ℓ n : ℕ} (b_g : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ) (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d))
    (tv : Negacyclic (ZMod q) d) (k : ℕ) (hk : k ≤ n) : Ciphertext d q :=
  TFHE.blindRotate b_g (fun r : Fin k => bk ⟨r.val, by omega⟩)
    (fun r : Fin k => a ⟨r.val, by omega⟩) b tv

/-- Ciphertext difference `acc_k · X^{a_k} - acc_k` fed into the `k`-th RGSW external product of
`TFHE.blindRotate`. Depends only on the first `k` entries of `bk` and `a`. -/
@[expose] def blindRotateStepDiff {d q ℓ n : ℕ} (b_g : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ) (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d))
    (tv : Negacyclic (ZMod q) d) (k : Fin n) : Ciphertext d q :=
  let acc := blindRotatePrefix b_g bk a b tv k.val k.isLt.le
  acc.mulConst (negacyclicMonomial (a k).val) - acc

/-- Cumulative monomial rotation exponent applied to step `k`'s external-product noise by all
subsequent CMux steps `r > k`. -/
@[expose] def suffixRotExp {d n : ℕ} (s_in : Fin n → Bool) (a : Fin n → ZMod (2 * d))
    (k : Fin n) : ℕ :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin n => k.val < r.val), if s_in r then (a r).val else 0

/-- At the final step `Fin.last k`, no subsequent rotations occur (`suffixRotExp = 0`). -/
@[simp, scoped grind =]
theorem suffixRotExp_last {d k : ℕ} (s_in : Fin (k + 1) → Bool) (a : Fin (k + 1) → ZMod (2 * d)) :
    suffixRotExp s_in a (Fin.last k) = 0 := by
  have hempty : (Finset.univ.filter fun r : Fin (k + 1) => (Fin.last k).val < r.val) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro r _
    have := r.isLt
    simp only [Fin.val_last]
    omega
  simp only [suffixRotExp, hempty, Finset.sum_empty]

/-- Recurrence for `suffixRotExp` at any earlier step `r.castSucc`. -/
theorem suffixRotExp_castSucc {d k : ℕ} (s_in : Fin (k + 1) → Bool)
    (a : Fin (k + 1) → ZMod (2 * d)) (r : Fin k) :
    suffixRotExp s_in a r.castSucc =
      suffixRotExp (Fin.init s_in) (Fin.init a) r +
        (if s_in (Fin.last k) then (a (Fin.last k)).val else 0) := by
  simp only [suffixRotExp, Finset.sum_filter, Fin.sum_univ_castSucc, Fin.val_castSucc,
    Fin.val_last, r.isLt, ite_true, Fin.init]
  rfl

/-- **Exact additive `n`-step blind-rotation noise polynomial (`blindRotateNoise`)**: the sum over
`k : Fin n` of each step's RGSW external-product integer noise rotated by all subsequent selected
monomials `X^{suffixRotExp s_in a k}`. -/
@[expose] def blindRotateNoise {d q ℓ n : ℕ} (b_g : ℕ)
    (s_in : Fin n → Bool) (bk : Fin n → RGSWCiphertext d q ℓ)
    (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d)) (tv : Negacyclic (ZMod q) d) :
    Negacyclic ℤ d :=
  ∑ k : Fin n,
    negacyclicMonomial (suffixRotExp s_in a k) *
      rgswExtNoise b_g ℓ (blindRotateStepDiff b_g bk a b tv k) (e₀ k) (e₁ k)

/-- Zero-step blind rotation has identically zero integer noise. -/
@[simp, scoped grind =]
theorem blindRotateNoise_zero {d q ℓ : ℕ} (b_g : ℕ)
    (s_in : Fin 0 → Bool) (bk : Fin 0 → RGSWCiphertext d q ℓ)
    (e₀ e₁ : Fin 0 → Fin ℓ → Negacyclic ℤ d)
    (a : Fin 0 → ZMod (2 * d)) (b : ZMod (2 * d)) (tv : Negacyclic (ZMod q) d) :
    blindRotateNoise b_g s_in bk e₀ e₁ a b tv = 0 := by
  simp [blindRotateNoise]

private theorem blindRotateStepDiff_castSucc {d q ℓ k : ℕ} (b_g : ℕ)
    (bk : Fin (k + 1) → RGSWCiphertext d q ℓ) (a : Fin (k + 1) → ZMod (2 * d))
    (b : ZMod (2 * d)) (tv : Negacyclic (ZMod q) d) (r : Fin k) :
    blindRotateStepDiff b_g bk a b tv r.castSucc =
      blindRotateStepDiff b_g (Fin.init bk) (Fin.init a) b tv r := rfl

private theorem blindRotateStepDiff_last {d q ℓ k : ℕ} (b_g : ℕ)
    (bk : Fin (k + 1) → RGSWCiphertext d q ℓ) (a : Fin (k + 1) → ZMod (2 * d))
    (b : ZMod (2 * d)) (tv : Negacyclic (ZMod q) d) :
    blindRotateStepDiff b_g bk a b tv (Fin.last k) =
      let acc := TFHE.blindRotate b_g (Fin.init bk) (Fin.init a) b tv
      acc.mulConst (negacyclicMonomial (a (Fin.last k)).val) - acc := rfl

/-- Exact one-step recurrence for `blindRotateNoise`: rotates the prefix noise by `X^{a_k}` iff
`s_in (Fin.last k) = true`, then adds step `k`'s external-product noise. -/
theorem blindRotateNoise_succ {d q ℓ k : ℕ} (b_g : ℕ)
    (s_in : Fin (k + 1) → Bool) (bk : Fin (k + 1) → RGSWCiphertext d q ℓ)
    (e₀ e₁ : Fin (k + 1) → Fin ℓ → Negacyclic ℤ d)
    (a : Fin (k + 1) → ZMod (2 * d)) (b : ZMod (2 * d)) (tv : Negacyclic (ZMod q) d) :
    blindRotateNoise b_g s_in bk e₀ e₁ a b tv =
      (if s_in (Fin.last k) then
        negacyclicMonomial (a (Fin.last k)).val *
          blindRotateNoise b_g (Fin.init s_in) (Fin.init bk) (Fin.init e₀) (Fin.init e₁)
            (Fin.init a) b tv
       else
        blindRotateNoise b_g (Fin.init s_in) (Fin.init bk) (Fin.init e₀) (Fin.init e₁)
          (Fin.init a) b tv) +
      rgswExtNoise b_g ℓ (blindRotateStepDiff b_g bk a b tv (Fin.last k))
        (e₀ (Fin.last k)) (e₁ (Fin.last k)) := by
  unfold blindRotateNoise
  rw [Fin.sum_univ_castSucc, suffixRotExp_last, negacyclicMonomial_zero, one_mul]
  congr 1
  rcases Bool.eq_false_or_eq_true (s_in (Fin.last k)) with hbit | hbit
  · simp only [hbit, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [suffixRotExp_castSucc, hbit, ↓reduceIte, add_comm, negacyclicMonomial_add, mul_assoc,
      blindRotateStepDiff_castSucc]
    rfl
  · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [suffixRotExp_castSucc, hbit, Bool.false_eq_true, ↓reduceIte, add_zero,
      blindRotateStepDiff_castSucc]
    rfl

/-- **Exact blind-rotation phase decomposition (`phase_blindRotate_eq_blindRotateNoise`)**:
for any valid bootstrapping key `bk` under `q ≤ 2 ^ (ℓ * b_g)`, the phase of `TFHE.blindRotate`
equals `X^{-(b - a ⬝ᵥ binarySecret (2 * d) s_in)} * tv + castPoly (blindRotateNoise ...)`. -/
theorem phase_blindRotate_eq_blindRotateNoise {d q ℓ n : ℕ} [NeZero q]
    (b_g : ℕ) (hq : q ≤ 2 ^ (ℓ * b_g))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bk : Fin n → RGSWCiphertext d q ℓ) (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsBootstrappingKey b_g S s_in bk e₀ e₁)
    (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d)) (tv : Negacyclic (ZMod q) d) :
    (TFHE.blindRotate b_g bk a b tv).phase S =
      negacyclicMonomial (2 * d - (b - a ⬝ᵥ binarySecret (2 * d) s_in).val) * tv +
        castPoly (blindRotateNoise b_g s_in bk e₀ e₁ a b tv) := by
  by_cases hd : d = 0
  · subst hd
    ext i
    exact i.elim0
  have : NeZero d := ⟨hd⟩
  induction n with
  | zero =>
    simp [TFHE.blindRotate_eq, Ciphertext.phase, dotProduct, blindRotateNoise_zero]
  | succ k ih =>
    have hprev := ih (Fin.init s_in) (Fin.init bk) (Fin.init e₀) (Fin.init e₁)
      (fun r => hbk r.castSucc) (Fin.init a)
    let acc := TFHE.blindRotate b_g (Fin.init bk) (Fin.init a) b tv
    let a_k := a (Fin.last k)
    let acc₁ := acc.mulConst (negacyclicMonomial a_k.val)
    let accExp := b - Fin.init a ⬝ᵥ binarySecret (2 * d) (Fin.init s_in)
    have hstep : TFHE.blindRotate b_g bk a b tv = rgswCMux b_g ℓ (bk (Fin.last k)) acc acc₁ := by
      simpa only [TFHE.blindRotate_eq, acc, acc₁, a_k, Fin.init] using
        Fin.foldl_succ_last
          (fun ct i => rgswCMux b_g ℓ (bk i) ct (ct.mulConst (negacyclicMonomial (a i).val)))
          ⟨0, negacyclicMonomial (2 * d - b.val) * tv⟩
    have hcmux := phase_rgswCMux b_g ℓ hq S (if s_in (Fin.last k) then 1 else 0)
      (bk (Fin.last k)) (e₀ (Fin.last k)) (e₁ (Fin.last k)) (hbk (Fin.last k)) acc acc₁
    have hdot : b - a ⬝ᵥ binarySecret (2 * d) s_in =
        accExp - if s_in (Fin.last k) then a_k else 0 := by
      simp only [accExp, dotProduct, Fin.sum_univ_castSucc, Fin.init, binarySecret]
      rcases Bool.eq_false_or_eq_true (s_in (Fin.last k)) with hbit | hbit
      · simp only [hbit, Bool.toNat_true, Nat.cast_one, mul_one, ↓reduceIte, a_k]
        ring
      · simp [hbit]
    rw [hstep, hcmux, hdot, blindRotateNoise_succ, blindRotateStepDiff_last]
    rcases Bool.eq_false_or_eq_true (s_in (Fin.last k)) with hbit | hbit
    · simp only [hbit, ↓reduceIte, sub_self, zero_mul, one_mul, zero_add, map_add, map_mul,
        mapPoly_negacyclicMonomial]
      have hph1 : acc₁.phase S = negacyclicMonomial (2 * d - (accExp - a_k).val) * tv +
          negacyclicMonomial a_k.val *
            castPoly (blindRotateNoise b_g (Fin.init s_in) (Fin.init bk) (Fin.init e₀)
              (Fin.init e₁) (Fin.init a) b tv) := by
        rw [Ciphertext.phase_mulConst, hprev, mul_add, ← mul_assoc,
          TFHE.negacyclicMonomial_step_exp]
      rw [hph1, add_assoc]
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte, sub_zero, one_mul, zero_mul, add_zero,
        map_add]
      rw [hprev, add_assoc]

/-- Exact coefficient-0 lookup phase identity for `TFHE.blindRotate` on `testPoly f` with explicit
integer noise `blindRotateNoise`. -/
theorem phase_blindRotate_testPoly_coeff0_eq {d q ℓ n : ℕ} [NeZero d] [NeZero q]
    (b_g : ℕ) (hq : q ≤ 2 ^ (ℓ * b_g))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bk : Fin n → RGSWCiphertext d q ℓ) (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsBootstrappingKey b_g S s_in bk e₀ e₁)
    (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d))
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f) :
    ((TFHE.blindRotate b_g bk a b (testPoly f)).phase S).coeffs 0 =
      f (b - a ⬝ᵥ binarySecret (2 * d) s_in) +
        (castPoly (blindRotateNoise b_g s_in bk e₀ e₁ a b (testPoly f))).coeffs 0 := by
  rw [phase_blindRotate_eq_blindRotateNoise b_g hq S s_in bk e₀ e₁ hbk a b (testPoly f),
    Negacyclic.coeffs_add, Pi.add_apply, coeffs_zero_negacyclicMonomial_mul_testPoly f hf]

/-- Worst-case `ℓ_∞` bound on `blindRotateNoise` when every RGSW error coefficient has absolute
value at most `B_rgsw`. -/
theorem abs_blindRotateNoise_le {d q ℓ n : ℕ} (b_g B_rgsw : ℕ)
    (s_in : Fin n → Bool) (bk : Fin n → RGSWCiphertext d q ℓ)
    (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ B_rgsw)
    (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d)) (tv : Negacyclic (ZMod q) d) (i : Fin d) :
    |(blindRotateNoise b_g s_in bk e₀ e₁ a b tv).coeffs i| ≤
      n * (2 * ℓ * d * (2 ^ b_g - 1 : ℕ) * B_rgsw) := by
  have hterm (k : Fin n) :
      |(negacyclicMonomial (suffixRotExp s_in a k) *
          rgswExtNoise b_g ℓ (blindRotateStepDiff b_g bk a b tv k) (e₀ k) (e₁ k)).coeffs i| ≤
        2 * (ℓ : ℤ) * (d : ℤ) * ((2 ^ b_g - 1 : ℕ) : ℤ) * (B_rgsw : ℤ) :=
    abs_negacyclicMonomial_mul_le (suffixRotExp s_in a k)
      (abs_rgswExtNoise_le b_g ℓ B_rgsw _ (e₀ k) (e₁ k) (he₀ k) (he₁ k)) i
  rw [blindRotateNoise, Negacyclic.coeffs_sum, Finset.sum_apply]
  have h1 := Finset.abs_sum_le_sum_abs
    (fun k : Fin n => (negacyclicMonomial (suffixRotExp s_in a k) *
      rgswExtNoise b_g ℓ (blindRotateStepDiff b_g bk a b tv k) (e₀ k) (e₁ k)).coeffs i)
    Finset.univ
  have h2 : (∑ k : Fin n,
      |(negacyclicMonomial (suffixRotExp s_in a k) *
        rgswExtNoise b_g ℓ (blindRotateStepDiff b_g bk a b tv k) (e₀ k) (e₁ k)).coeffs i|) ≤
      ∑ _k : Fin n, (2 * (ℓ : ℤ) * (d : ℤ) * ((2 ^ b_g - 1 : ℕ) : ℤ) * (B_rgsw : ℤ)) :=
    Finset.sum_le_sum fun k _ => hterm k
  refine (h1.trans h2).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### 3. External-Product Variance Bound -/

/-- Index into the `2 * ℓ * d` integer error coefficients of a single RGSW ciphertext. -/
@[ext]
structure RGSWCoeffIdx (d ℓ : ℕ) where
  /-- `false` selects the mask-part error `e₀`; `true` selects the body-part error `e₁`. -/
  isBody : Bool
  /-- Gadget digit index `j : Fin ℓ`. -/
  digit : Fin ℓ
  /-- Polynomial coefficient index `r : Fin d`. -/
  coeff : Fin d
  deriving DecidableEq

private def rgswCoeffIdxEquiv (d ℓ : ℕ) : RGSWCoeffIdx d ℓ ≃ Bool × Fin ℓ × Fin d where
  toFun idx := (idx.isBody, idx.digit, idx.coeff)
  invFun
    | (isBody, digit, coeff) => ⟨isBody, digit, coeff⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {d ℓ : ℕ} : Fintype (RGSWCoeffIdx d ℓ) :=
  Fintype.ofEquiv (Bool × Fin ℓ × Fin d)
    { toFun := fun (isBody, digit, coeff) => ⟨isBody, digit, coeff⟩
      invFun := fun idx => (idx.isBody, idx.digit, idx.coeff)
      left_inv := fun (_, _, _) => rfl
      right_inv := fun _ => rfl }

/-- `RGSWCoeffIdx d ℓ` has cardinality `2 * ℓ * d`. -/
@[simp, scoped grind =]
theorem card_rgswCoeffIdx (d ℓ : ℕ) : Fintype.card (RGSWCoeffIdx d ℓ) = 2 * ℓ * d := by
  rw [Fintype.card_congr (rgswCoeffIdxEquiv d ℓ), Fintype.card_prod, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fin, Fintype.card_fin, mul_assoc]

/-- Mask-part integer error polynomials `e₀ : Fin ℓ → Negacyclic ℤ d` assembled from a coefficient
assignment `ω : RGSWCoeffIdx d ℓ → Ω`. -/
@[expose] def rgswErrPoly₀ {d ℓ : ℕ} {Ω : Type*} (val : Ω → ℤ)
    (ω : RGSWCoeffIdx d ℓ → Ω) : Fin ℓ → Negacyclic ℤ d :=
  fun j => Negacyclic.ofCoeffs fun r => val (ω ⟨false, j, r⟩)

/-- Body-part integer error polynomials `e₁ : Fin ℓ → Negacyclic ℤ d` assembled from a coefficient
assignment `ω : RGSWCoeffIdx d ℓ → Ω`. -/
@[expose] def rgswErrPoly₁ {d ℓ : ℕ} {Ω : Type*} (val : Ω → ℤ)
    (ω : RGSWCoeffIdx d ℓ → Ω) : Fin ℓ → Negacyclic ℤ d :=
  fun j => Negacyclic.ofCoeffs fun r => val (ω ⟨true, j, r⟩)

@[simp, scoped grind =]
theorem coeffs_rgswErrPoly₀ {d ℓ : ℕ} {Ω : Type*} (val : Ω → ℤ)
    (ω : RGSWCoeffIdx d ℓ → Ω) (j : Fin ℓ) (r : Fin d) :
    (rgswErrPoly₀ val ω j).coeffs r = val (ω ⟨false, j, r⟩) := rfl

@[simp, scoped grind =]
theorem coeffs_rgswErrPoly₁ {d ℓ : ℕ} {Ω : Type*} (val : Ω → ℤ)
    (ω : RGSWCoeffIdx d ℓ → Ω) (j : Fin ℓ) (r : Fin d) :
    (rgswErrPoly₁ val ω j).coeffs r = val (ω ⟨true, j, r⟩) := rfl

/-- Linear weight multiplying RGSW error coefficient `idx` in coefficient `i` of
`rgswExtNoise b ℓ ct e₀ e₁`. -/
@[expose] def rgswExtCoeff {d q : ℕ} (b ℓ : ℕ) (ct : Ciphertext d q)
    (i : Fin d) (idx : RGSWCoeffIdx d ℓ) : ℤ :=
  rotMatrix (polyDecomp b ℓ (if idx.isBody then ct.body else ct.mask) idx.digit).coeffs i idx.coeff

/-- Exact linear-combination expansion of coefficient `i` of `rgswExtNoise` over
`idx : RGSWCoeffIdx d ℓ`. -/
theorem rgswExtNoise_coeffs_eq_sum {d q : ℕ} {Ω : Type*} (b ℓ : ℕ) (ct : Ciphertext d q)
    (val : Ω → ℤ) (ω : RGSWCoeffIdx d ℓ → Ω) (i : Fin d) :
    (rgswExtNoise b ℓ ct (rgswErrPoly₀ val ω) (rgswErrPoly₁ val ω)).coeffs i =
      ∑ idx : RGSWCoeffIdx d ℓ, rgswExtCoeff b ℓ ct i idx * val (ω idx) := by
  have hdot (a : Negacyclic (ZMod q) d) (e : Fin ℓ → Negacyclic ℤ d) :
      (polyDecomp b ℓ a ⬝ᵥ e).coeffs i =
        ∑ j : Fin ℓ, ∑ r : Fin d,
          rotMatrix (polyDecomp b ℓ a j).coeffs i r * (e j).coeffs r := by
    simp only [dotProduct, Negacyclic.coeffs_sum, Finset.sum_apply, Negacyclic.coeffs_mul,
      negacyclicMul, Matrix.mulVec]
  have hsum :
      (∑ idx : RGSWCoeffIdx d ℓ, rgswExtCoeff b ℓ ct i idx * val (ω idx)) =
        ∑ p : Bool × Fin ℓ × Fin d,
          let (isBody, digit, coeff) := p
          rgswExtCoeff b ℓ ct i ⟨isBody, digit, coeff⟩ * val (ω ⟨isBody, digit, coeff⟩) :=
    Fintype.sum_equiv (rgswCoeffIdxEquiv d ℓ) _ _ (fun _ => rfl)
  rw [rgswExtNoise, Negacyclic.coeffs_add, Pi.add_apply, hdot, hdot, hsum, Fintype.sum_prod_type,
    Fintype.sum_bool, add_comm]
  simp only [Fintype.sum_prod_type, rgswExtCoeff, coeffs_rgswErrPoly₀, coeffs_rgswErrPoly₁,
    Bool.false_eq_true, ite_false, ite_true]

/-- Every linear weight `rgswExtCoeff b ℓ ct i idx` has absolute value at most `2 ^ b - 1`. -/
theorem abs_rgswExtCoeff_le {d q : ℕ} (b ℓ : ℕ) (ct : Ciphertext d q)
    (i : Fin d) (idx : RGSWCoeffIdx d ℓ) :
    |rgswExtCoeff b ℓ ct i idx| ≤ (2 ^ b - 1 : ℕ) := by
  dsimp only [rgswExtCoeff, rotMatrix, Matrix.of_apply]
  by_cases hle : idx.coeff.val ≤ i.val
  · rw [dite_eq_left hle]
    exact abs_polyDecomp_le b ℓ _ idx.digit _
  · rw [dite_eq_right hle, abs_neg]
    exact abs_polyDecomp_le b ℓ _ idx.digit _

/-- External-product per-coefficient variance upper bound
`2 * ℓ * d * ((2 ^ b - 1 : ℕ) : ℝ) ^ 2 * σ ^ 2`. -/
@[expose] def rgswExtVarianceBound (d b ℓ : ℕ) (σ : ℝ) : ℝ :=
  2 * (ℓ : ℝ) * (d : ℝ) * ((2 ^ b - 1 : ℕ) : ℝ) ^ 2 * σ ^ 2

/-- `rgswExtVarianceBound` is always nonnegative. -/
theorem rgswExtVarianceBound_nonneg (d b ℓ : ℕ) (σ : ℝ) : 0 ≤ rgswExtVarianceBound d b ℓ σ := by
  unfold rgswExtVarianceBound
  positivity

scoped grind_pattern rgswExtVarianceBound_nonneg => rgswExtVarianceBound d b ℓ σ

/-- Under independent zero-mean RGSW error coefficients, every coefficient of `rgswExtNoise` has
expectation `0`. -/
theorem expect_rgswExtNoise_eq_zero {d q : ℕ} {Ω : Type*} [Fintype Ω]
    (b ℓ : ℕ) (ct : Ciphertext d q) (val : Ω → ℤ) (μ : RGSWCoeffIdx d ℓ → PMF Ω)
    (hmean : ∀ idx, Probability.PMF.expect (μ idx) (fun x => (val x : ℝ)) = 0) (i : Fin d) :
    Probability.PMF.expect (Probability.PMF.pi μ)
      (fun ω => ((rgswExtNoise b ℓ ct (rgswErrPoly₀ val ω) (rgswErrPoly₁ val ω)).coeffs i : ℝ)) =
      0 := by
  simp only [rgswExtNoise_coeffs_eq_sum, Int.cast_sum, Int.cast_mul, Probability.PMF.expect]
  rw [Probability.PMF.sum_pi_mul_sum μ (fun idx x => (rgswExtCoeff b ℓ ct i idx : ℝ) * (val x : ℝ))]
  refine Finset.sum_eq_zero fun idx _ => ?_
  have hmul : (∑ a : Ω, (μ idx a).toReal * ((rgswExtCoeff b ℓ ct i idx : ℝ) * (val a : ℝ))) =
      (rgswExtCoeff b ℓ ct i idx : ℝ) *
        Probability.PMF.expect (μ idx) (fun x => (val x : ℝ)) := by
    rw [Probability.PMF.expect, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [hmul, hmean idx, mul_zero]

/-- Exact external-product variance identity under independent RGSW error coefficients (for
arbitrary coordinate means): the variance of coefficient `i` equals
`∑ idx, rgswExtCoeff^2 * Var(μ idx)`. -/
theorem variance_rgswExtNoise_eq_sum {d q : ℕ} {Ω : Type*} [Fintype Ω]
    (b ℓ : ℕ) (ct : Ciphertext d q) (val : Ω → ℤ) (μ : RGSWCoeffIdx d ℓ → PMF Ω) (i : Fin d) :
    Probability.PMF.variance (Probability.PMF.pi μ)
      (fun ω => ((rgswExtNoise b ℓ ct (rgswErrPoly₀ val ω) (rgswErrPoly₁ val ω)).coeffs i : ℝ)) =
      ∑ idx : RGSWCoeffIdx d ℓ,
        (rgswExtCoeff b ℓ ct i idx : ℝ) ^ 2 *
          Probability.PMF.variance (μ idx) (fun x => (val x : ℝ)) := by
  let m : RGSWCoeffIdx d ℓ → ℝ := fun idx =>
    Probability.PMF.expect (μ idx) (fun x => (val x : ℝ))
  let g : RGSWCoeffIdx d ℓ → Ω → ℝ := fun idx x =>
    (rgswExtCoeff b ℓ ct i idx : ℝ) * ((val x : ℝ) - m idx)
  have hshift :
      (fun ω => ((rgswExtNoise b ℓ ct (rgswErrPoly₀ val ω) (rgswErrPoly₁ val ω)).coeffs i : ℝ)) =
        fun ω => (∑ idx : RGSWCoeffIdx d ℓ, g idx (ω idx)) +
          ∑ idx : RGSWCoeffIdx d ℓ, (rgswExtCoeff b ℓ ct i idx : ℝ) * m idx := by
    funext ω
    simp only [rgswExtNoise_coeffs_eq_sum, Int.cast_sum, Int.cast_mul, g, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun idx _ => ?_
    ring
  have hzero (idx : RGSWCoeffIdx d ℓ) :
      ∑ a : Ω, (μ idx a).toReal * g idx a = 0 := by
    have hmul : (∑ a : Ω, (μ idx a).toReal * g idx a) =
        (rgswExtCoeff b ℓ ct i idx : ℝ) *
          Probability.PMF.expect (μ idx) (fun x => (val x : ℝ) - m idx) := by
      rw [Probability.PMF.expect, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [g]
      ring
    rw [hmul, Probability.PMF.expect_sub, Probability.PMF.expect_const, sub_self, mul_zero]
  have hmean_sum :
      Probability.PMF.expect (Probability.PMF.pi μ)
        (fun ω => ∑ idx : RGSWCoeffIdx d ℓ, g idx (ω idx)) = 0 := by
    rw [Probability.PMF.expect, Probability.PMF.sum_pi_mul_sum μ g]
    exact Finset.sum_eq_zero fun idx _ => hzero idx
  rw [hshift, Probability.PMF.variance_add_const, Probability.PMF.variance_eq_expect_sq_sub_sq,
    hmean_sum, zero_pow two_ne_zero, sub_zero, Probability.PMF.expect,
    Probability.PMF.sum_pi_mul_sum_sq_of_mean_zero μ g hzero]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [Probability.PMF.variance, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only [g, m]
  ring

/-- **External-product variance bound (`variance_rgswExtNoise_le`)**: under independent RGSW error
coefficients with variance at most `σ²` (for arbitrary coordinate means), every coefficient of
`rgswExtNoise b ℓ ct` has variance at most `2 * ℓ * d * ((2 ^ b - 1 : ℕ) : ℝ) ^ 2 * σ ^ 2`. -/
theorem variance_rgswExtNoise_le {d q : ℕ} {Ω : Type*} [Fintype Ω]
    (b ℓ : ℕ) (ct : Ciphertext d q) (val : Ω → ℤ) (μ : RGSWCoeffIdx d ℓ → PMF Ω) (σ : ℝ)
    (hvar : ∀ idx, Probability.PMF.variance (μ idx) (fun x => (val x : ℝ)) ≤ σ ^ 2)
    (i : Fin d) :
    Probability.PMF.variance (Probability.PMF.pi μ)
      (fun ω => ((rgswExtNoise b ℓ ct (rgswErrPoly₀ val ω) (rgswErrPoly₁ val ω)).coeffs i : ℝ)) ≤
      rgswExtVarianceBound d b ℓ σ := by
  rw [variance_rgswExtNoise_eq_sum b ℓ ct val μ i]
  calc ∑ idx : RGSWCoeffIdx d ℓ,
          (rgswExtCoeff b ℓ ct i idx : ℝ) ^ 2 *
            Probability.PMF.variance (μ idx) (fun x => (val x : ℝ))
      ≤ ∑ _idx : RGSWCoeffIdx d ℓ, ((2 ^ b - 1 : ℕ) : ℝ) ^ 2 * σ ^ 2 := by
        refine Finset.sum_le_sum fun idx _ => ?_
        have hcoef : (rgswExtCoeff b ℓ ct i idx : ℝ) ^ 2 ≤ ((2 ^ b - 1 : ℕ) : ℝ) ^ 2 := by
          rw [← sq_abs (rgswExtCoeff b ℓ ct i idx : ℝ)]
          have habs : |(rgswExtCoeff b ℓ ct i idx : ℝ)| ≤ ((2 ^ b - 1 : ℕ) : ℝ) := by
            exact_mod_cast abs_rgswExtCoeff_le b ℓ ct i idx
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        exact mul_le_mul hcoef (hvar idx) (Probability.PMF.variance_nonneg _ _) (sq_nonneg _)
    _ = rgswExtVarianceBound d b ℓ σ := by
        simp only [Finset.sum_const, Finset.card_univ, card_rgswCoeffIdx, nsmul_eq_mul,
          rgswExtVarianceBound]
        push_cast
        ring

/-! ### 4. `n`-Step Adaptive Blind-Rotation Additive Noise-Variance Bound -/

/-- Independent product distribution over all `n * (2 * ℓ * d)` bootstrapping-key error
coefficients across the `n` CMux steps. -/
@[expose] noncomputable def bkCoeffProductLaw {d ℓ n : ℕ} {Ω : Type*} [Fintype Ω]
    (μ : Fin n → RGSWCoeffIdx d ℓ → PMF Ω) : PMF (Fin n → RGSWCoeffIdx d ℓ → Ω) :=
  Probability.PMF.pi fun k => Probability.PMF.pi (μ k)

/-- Additive `n`-step blind-rotation per-coefficient variance upper bound
`n * (2 * ℓ * d * ((2 ^ b_g - 1 : ℕ) : ℝ) ^ 2 * σ ^ 2)`. -/
@[expose] def blindRotateVarianceBound (n d b_g ℓ : ℕ) (σ : ℝ) : ℝ :=
  (n : ℝ) * rgswExtVarianceBound d b_g ℓ σ

/-- `blindRotateVarianceBound` is always nonnegative. -/
theorem blindRotateVarianceBound_nonneg (n d b_g ℓ : ℕ) (σ : ℝ) :
    0 ≤ blindRotateVarianceBound n d b_g ℓ σ :=
  mul_nonneg (Nat.cast_nonneg n) (rgswExtVarianceBound_nonneg d b_g ℓ σ)

scoped grind_pattern blindRotateVarianceBound_nonneg => blindRotateVarianceBound n d b_g ℓ σ

/-- Construct the bootstrapping key `bk` from fixed masks `(a₀, a₁)` and error coefficient sample
`ω : Fin n → RGSWCoeffIdx d ℓ → Ω`. -/
@[expose] def bkOfCoeffSample {d q ℓ n : ℕ} {Ω : Type*} (b_g : ℕ)
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (a₀ a₁ : Fin n → Fin ℓ → Negacyclic (ZMod q) d) (val : Ω → ℤ)
    (ω : Fin n → RGSWCoeffIdx d ℓ → Ω) : Fin n → RGSWCiphertext d q ℓ :=
  fun k =>
    rgswEncrypt b_g S (if s_in k then 1 else 0) (a₀ k) (a₁ k)
      (rgswErrPoly₀ val (ω k)) (rgswErrPoly₁ val (ω k))

/-- Blind-rotation integer noise evaluated on a coefficient sample `ω`. -/
@[expose] def blindRotateNoiseOfSample {d q ℓ n : ℕ} {Ω : Type*} (b_g : ℕ)
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (a₀ a₁ : Fin n → Fin ℓ → Negacyclic (ZMod q) d) (val : Ω → ℤ)
    (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d)) (tv : Negacyclic (ZMod q) d)
    (ω : Fin n → RGSWCoeffIdx d ℓ → Ω) : Negacyclic ℤ d :=
  blindRotateNoise b_g s_in (bkOfCoeffSample b_g S s_in a₀ a₁ val ω)
    (fun k => rgswErrPoly₀ val (ω k)) (fun k => rgswErrPoly₁ val (ω k)) a b tv

private theorem expect_pi_fin_succ_last {k : ℕ} {α : Fin (k + 1) → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (f : (∀ i, α i) → ℝ) :
    Probability.PMF.expect (Probability.PMF.pi p) f =
      Probability.PMF.expect (Probability.PMF.pi fun r : Fin k => p r.castSucc) fun pref =>
        Probability.PMF.expect (p (Fin.last k)) fun last =>
          f (Fin.snoc pref last) :=
  Probability.PMF.sum_pi_fin_succ_last_mul p f

/-- One-step recursion for `blindRotateNoiseOfSample` along `Fin.snoc`: the noise after `k + 1`
steps is the `k`-step noise `e_prev` (rotated by the last selected monomial when `s_in` selects
it), plus the last external-product noise on the data-dependent difference ciphertext `diff`
computed from the first `k` steps only. -/
theorem blindRotateNoiseOfSample_snoc {d q ℓ k : ℕ} {Ω : Type*} (b_g : ℕ)
    (S : Negacyclic (ZMod q) d) (s_in : Fin (k + 1) → Bool)
    (a₀ a₁ : Fin (k + 1) → Fin ℓ → Negacyclic (ZMod q) d) (val : Ω → ℤ)
    (a : Fin (k + 1) → ZMod (2 * d)) (b : ZMod (2 * d)) (tv : Negacyclic (ZMod q) d)
    (pref : Fin k → RGSWCoeffIdx d ℓ → Ω) (last : RGSWCoeffIdx d ℓ → Ω) :
    let e_prev :=
      blindRotateNoiseOfSample b_g S (Fin.init s_in) (Fin.init a₀) (Fin.init a₁) val
        (Fin.init a) b tv pref
    let acc :=
      TFHE.blindRotate b_g
        (bkOfCoeffSample b_g S (Fin.init s_in) (Fin.init a₀) (Fin.init a₁) val pref)
        (Fin.init a) b tv
    let diff := acc.mulConst (negacyclicMonomial (a (Fin.last k)).val) - acc
    blindRotateNoiseOfSample b_g S s_in a₀ a₁ val a b tv
        (Fin.snoc (α := fun _ => RGSWCoeffIdx d ℓ → Ω) pref last) =
      (if s_in (Fin.last k) then negacyclicMonomial (a (Fin.last k)).val * e_prev else e_prev) +
        rgswExtNoise b_g ℓ diff (rgswErrPoly₀ val last) (rgswErrPoly₁ val last) := by
  intro e_prev acc diff
  let ω : Fin (k + 1) → RGSWCoeffIdx d ℓ → Ω :=
    Fin.snoc (α := fun _ => RGSWCoeffIdx d ℓ → Ω) pref last
  dsimp only [blindRotateNoiseOfSample]
  rw [blindRotateNoise_succ, blindRotateStepDiff_last]
  have hinit_bk :
      Fin.init (bkOfCoeffSample b_g S s_in a₀ a₁ val ω) =
        bkOfCoeffSample b_g S (Fin.init s_in) (Fin.init a₀) (Fin.init a₁) val pref := by
    funext r
    simp only [Fin.init, bkOfCoeffSample, ω, Fin.snoc_castSucc]
    rfl
  have hinit_e0 :
      Fin.init (fun j : Fin (k + 1) => rgswErrPoly₀ val (ω j)) =
        fun r : Fin k => rgswErrPoly₀ val (pref r) := by
    funext r
    simp only [Fin.init, ω, Fin.snoc_castSucc]
  have hinit_e1 :
      Fin.init (fun j : Fin (k + 1) => rgswErrPoly₁ val (ω j)) =
        fun r : Fin k => rgswErrPoly₁ val (pref r) := by
    funext r
    simp only [Fin.init, ω, Fin.snoc_castSucc]
  simp only [hinit_bk, hinit_e0, hinit_e1, ω, Fin.snoc_last]
  rfl

/-- **Zero-mean blind-rotation noise theorem (`expect_blindRotateNoise_eq_zero`)**: under
independent zero-mean bootstrapping-key error coefficients across `k : Fin n` and
`idx : RGSWCoeffIdx d ℓ`, every coefficient of `blindRotateNoise` has expectation `0`, even with
the adaptive data-dependent ciphertexts of `TFHE.blindRotate`. -/
theorem expect_blindRotateNoise_eq_zero {d q ℓ n : ℕ} {Ω : Type*} [Fintype Ω]
    (b_g : ℕ) (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (a₀ a₁ : Fin n → Fin ℓ → Negacyclic (ZMod q) d) (val : Ω → ℤ)
    (μ : Fin n → RGSWCoeffIdx d ℓ → PMF Ω)
    (hmean : ∀ k idx, Probability.PMF.expect (μ k idx) (fun x => (val x : ℝ)) = 0)
    (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d)) (tv : Negacyclic (ZMod q) d) (i : Fin d) :
    Probability.PMF.expect (bkCoeffProductLaw μ)
      (fun ω => ((blindRotateNoiseOfSample b_g S s_in a₀ a₁ val a b tv ω).coeffs i : ℝ)) = 0 := by
  induction n generalizing i with
  | zero =>
    simp [blindRotateNoiseOfSample, blindRotateNoise_zero, Probability.PMF.expect]
  | succ k ih =>
    rw [bkCoeffProductLaw, expect_pi_fin_succ_last]
    have hinner (pref : Fin k → RGSWCoeffIdx d ℓ → Ω) :
        Probability.PMF.expect (Probability.PMF.pi (μ (Fin.last k))) (fun last =>
            ((blindRotateNoiseOfSample b_g S s_in a₀ a₁ val a b tv
                (Fin.snoc (α := fun _ => RGSWCoeffIdx d ℓ → Ω) pref last)).coeffs i : ℝ)) =
          ((if s_in (Fin.last k) then
              negacyclicMonomial (a (Fin.last k)).val *
                blindRotateNoiseOfSample b_g S (Fin.init s_in) (Fin.init a₀) (Fin.init a₁) val
                  (Fin.init a) b tv pref
            else
              blindRotateNoiseOfSample b_g S (Fin.init s_in) (Fin.init a₀) (Fin.init a₁) val
                (Fin.init a) b tv pref).coeffs i : ℝ) := by
      simp_rw [blindRotateNoiseOfSample_snoc, Negacyclic.coeffs_add, Pi.add_apply, Int.cast_add]
      rw [Probability.PMF.expect_add, Probability.PMF.expect_const,
        expect_rgswExtNoise_eq_zero b_g ℓ _ val (μ (Fin.last k)) (hmean (Fin.last k)) i, add_zero]
    simp_rw [hinner]
    change Probability.PMF.expect (bkCoeffProductLaw (Fin.init μ)) _ = 0
    cases s_in (Fin.last k)
    · exact ih (Fin.init s_in) (Fin.init a₀) (Fin.init a₁) (Fin.init μ)
        (fun r => hmean r.castSucc) (Fin.init a) i
    · exact expect_negacyclicMonomial_mul_eq_zero _ _ (a (Fin.last k)).val i
        (ih (Fin.init s_in) (Fin.init a₀) (Fin.init a₁) (Fin.init μ)
          (fun r => hmean r.castSucc) (Fin.init a) (rotIdx (a (Fin.last k)).val i))

private theorem expect_sq_step_le {d q ℓ : ℕ} {Ω : Type*} [Fintype Ω]
    (b_g : ℕ) (ct : Ciphertext d q) (val : Ω → ℤ) (μ_k : RGSWCoeffIdx d ℓ → PMF Ω) (σ : ℝ)
    (hmean : ∀ idx, Probability.PMF.expect (μ_k idx) (fun x => (val x : ℝ)) = 0)
    (hvar : ∀ idx, Probability.PMF.variance (μ_k idx) (fun x => (val x : ℝ)) ≤ σ ^ 2)
    (c : ℝ) (i : Fin d) :
    Probability.PMF.expect (Probability.PMF.pi μ_k) (fun last =>
        (c + ((rgswExtNoise b_g ℓ ct (rgswErrPoly₀ val last)
            (rgswErrPoly₁ val last)).coeffs i : ℝ)) ^ 2) ≤
      c ^ 2 + rgswExtVarianceBound d b_g ℓ σ := by
  simp_rw [add_sq]
  rw [Probability.PMF.expect_add, Probability.PMF.expect_add, Probability.PMF.expect_const]
  have hcross :
      Probability.PMF.expect (Probability.PMF.pi μ_k) (fun last =>
          2 * c * ((rgswExtNoise b_g ℓ ct (rgswErrPoly₀ val last)
            (rgswErrPoly₁ val last)).coeffs i : ℝ)) = 0 := by
    simp_rw [mul_comm (2 * c)]
    rw [Probability.PMF.expect_mul_const, expect_rgswExtNoise_eq_zero b_g ℓ ct val μ_k hmean i,
      zero_mul]
  have hlast :
      Probability.PMF.expect (Probability.PMF.pi μ_k) (fun last =>
          (((rgswExtNoise b_g ℓ ct (rgswErrPoly₀ val last)
            (rgswErrPoly₁ val last)).coeffs i : ℝ)) ^ 2) ≤
        rgswExtVarianceBound d b_g ℓ σ := by
    have hv := variance_rgswExtNoise_le b_g ℓ ct val μ_k σ hvar i
    rw [Probability.PMF.variance_eq_expect_sq_sub_sq,
      expect_rgswExtNoise_eq_zero b_g ℓ ct val μ_k hmean i, zero_pow two_ne_zero, sub_zero] at hv
    exact hv
  linarith

private theorem expect_sq_blindRotateNoise_le {d q ℓ n : ℕ} {Ω : Type*} [Fintype Ω]
    (b_g : ℕ) (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (a₀ a₁ : Fin n → Fin ℓ → Negacyclic (ZMod q) d) (val : Ω → ℤ)
    (μ : Fin n → RGSWCoeffIdx d ℓ → PMF Ω) (σ : ℝ)
    (hmean : ∀ k idx, Probability.PMF.expect (μ k idx) (fun x => (val x : ℝ)) = 0)
    (hvar : ∀ k idx, Probability.PMF.variance (μ k idx) (fun x => (val x : ℝ)) ≤ σ ^ 2)
    (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d)) (tv : Negacyclic (ZMod q) d) (i : Fin d) :
    Probability.PMF.expect (bkCoeffProductLaw μ)
      (fun ω => (((blindRotateNoiseOfSample b_g S s_in a₀ a₁ val a b tv ω).coeffs i : ℝ)) ^ 2) ≤
      blindRotateVarianceBound n d b_g ℓ σ := by
  induction n generalizing i with
  | zero =>
    simp [blindRotateNoiseOfSample, blindRotateNoise_zero, blindRotateVarianceBound,
      Probability.PMF.expect]
  | succ k ih =>
    rw [bkCoeffProductLaw, expect_pi_fin_succ_last]
    let eRot : (Fin k → RGSWCoeffIdx d ℓ → Ω) → Negacyclic ℤ d := fun pref =>
      if s_in (Fin.last k) then
        negacyclicMonomial (a (Fin.last k)).val *
          blindRotateNoiseOfSample b_g S (Fin.init s_in) (Fin.init a₀) (Fin.init a₁) val
            (Fin.init a) b tv pref
      else
        blindRotateNoiseOfSample b_g S (Fin.init s_in) (Fin.init a₀) (Fin.init a₁) val
          (Fin.init a) b tv pref
    have hinner (pref : Fin k → RGSWCoeffIdx d ℓ → Ω) :
        Probability.PMF.expect (Probability.PMF.pi (μ (Fin.last k))) (fun last =>
            (((blindRotateNoiseOfSample b_g S s_in a₀ a₁ val a b tv
                (Fin.snoc (α := fun _ => RGSWCoeffIdx d ℓ → Ω) pref last)).coeffs i : ℝ)) ^ 2) ≤
          (((eRot pref).coeffs i : ℝ)) ^ 2 + rgswExtVarianceBound d b_g ℓ σ := by
      simp_rw [blindRotateNoiseOfSample_snoc, Negacyclic.coeffs_add, Pi.add_apply, Int.cast_add]
      exact expect_sq_step_le b_g _ val (μ (Fin.last k)) σ (hmean (Fin.last k)) (hvar (Fin.last k))
        ((eRot pref).coeffs i : ℝ) i
    have houter :
        Probability.PMF.expect (bkCoeffProductLaw (Fin.init μ)) (fun pref =>
            Probability.PMF.expect (Probability.PMF.pi (μ (Fin.last k))) (fun last =>
              (((blindRotateNoiseOfSample b_g S s_in a₀ a₁ val a b tv
                  (Fin.snoc (α := fun _ => RGSWCoeffIdx d ℓ → Ω) pref last)).coeffs i : ℝ)) ^ 2)) ≤
          Probability.PMF.expect (bkCoeffProductLaw (Fin.init μ))
            (fun pref => (((eRot pref).coeffs i : ℝ)) ^ 2) + rgswExtVarianceBound d b_g ℓ σ := by
      calc Probability.PMF.expect (bkCoeffProductLaw (Fin.init μ)) _
          ≤ Probability.PMF.expect (bkCoeffProductLaw (Fin.init μ)) (fun pref =>
              (((eRot pref).coeffs i : ℝ)) ^ 2 + rgswExtVarianceBound d b_g ℓ σ) :=
            Finset.sum_le_sum fun pref _ =>
              mul_le_mul_of_nonneg_left (hinner pref) ENNReal.toReal_nonneg
        _ = Probability.PMF.expect (bkCoeffProductLaw (Fin.init μ))
              (fun pref => (((eRot pref).coeffs i : ℝ)) ^ 2) + rgswExtVarianceBound d b_g ℓ σ := by
            rw [Probability.PMF.expect_add, Probability.PMF.expect_const]
    have hrot :
        Probability.PMF.expect (bkCoeffProductLaw (Fin.init μ))
            (fun pref => (((eRot pref).coeffs i : ℝ)) ^ 2) ≤
          blindRotateVarianceBound k d b_g ℓ σ := by
      dsimp only [eRot]
      rcases Bool.eq_false_or_eq_true (s_in (Fin.last k)) with hbit | hbit
      · simp only [hbit, ↓reduceIte]
        rw [expect_sq_negacyclicMonomial_mul]
        exact ih (Fin.init s_in) (Fin.init a₀) (Fin.init a₁) (Fin.init μ)
          (fun r => hmean r.castSucc) (fun r => hvar r.castSucc) (Fin.init a)
          (rotIdx (a (Fin.last k)).val i)
      · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
        exact ih (Fin.init s_in) (Fin.init a₀) (Fin.init a₁) (Fin.init μ)
          (fun r => hmean r.castSucc) (fun r => hvar r.castSucc) (Fin.init a) i
    have hadd : blindRotateVarianceBound k d b_g ℓ σ + rgswExtVarianceBound d b_g ℓ σ =
        blindRotateVarianceBound (k + 1) d b_g ℓ σ := by
      simp only [blindRotateVarianceBound, Nat.cast_add, Nat.cast_one]
      ring
    exact houter.trans (by linarith)

/-- **TFHE `n`-step adaptive blind-rotation additive noise-variance bound
(`variance_blindRotateNoise_le`)**: under independent zero-mean bootstrapping-key error
coefficients across `k : Fin n` and `idx : RGSWCoeffIdx d ℓ` with coefficient variance `≤ σ²`,
every coefficient of `blindRotateNoise` has variance strictly additive in `n`:
`Var((blindRotateNoise ...).coeffs i) ≤ n * (2 * ℓ * d * ((2 ^ b_g - 1 : ℕ) : ℝ) ^ 2 * σ ^ 2)`. -/
theorem variance_blindRotateNoise_le {d q ℓ n : ℕ} {Ω : Type*} [Fintype Ω]
    (b_g : ℕ) (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (a₀ a₁ : Fin n → Fin ℓ → Negacyclic (ZMod q) d) (val : Ω → ℤ)
    (μ : Fin n → RGSWCoeffIdx d ℓ → PMF Ω) (σ : ℝ)
    (hmean : ∀ k idx, Probability.PMF.expect (μ k idx) (fun x => (val x : ℝ)) = 0)
    (hvar : ∀ k idx, Probability.PMF.variance (μ k idx) (fun x => (val x : ℝ)) ≤ σ ^ 2)
    (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d)) (tv : Negacyclic (ZMod q) d) (i : Fin d) :
    Probability.PMF.variance (bkCoeffProductLaw μ)
      (fun ω => ((blindRotateNoiseOfSample b_g S s_in a₀ a₁ val a b tv ω).coeffs i : ℝ)) ≤
      blindRotateVarianceBound n d b_g ℓ σ := by
  rw [Probability.PMF.variance_eq_expect_sq_sub_sq,
    expect_blindRotateNoise_eq_zero b_g S s_in a₀ a₁ val μ hmean a b tv i,
    zero_pow two_ne_zero, sub_zero]
  exact expect_sq_blindRotateNoise_le b_g S s_in a₀ a₁ val μ σ hmean hvar a b tv i

/-! ### 5. Chebyshev Tail Corollaries and Links to `TFHE.pbsDecodeErrorGame` -/

/-- **Per-coefficient Chebyshev tail bound for blind-rotation noise**: for any `0 < B`,
`Pr[|e_br.coeffs i| ≥ B] ≤ blindRotateVarianceBound n d b_g ℓ σ / B ^ 2`. -/
theorem blindRotateNoise_chebyshev_coeff_le {d q ℓ n : ℕ} {Ω : Type*} [Fintype Ω]
    (b_g : ℕ) (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (a₀ a₁ : Fin n → Fin ℓ → Negacyclic (ZMod q) d) (val : Ω → ℤ)
    (μ : Fin n → RGSWCoeffIdx d ℓ → PMF Ω) (σ B : ℝ) (hB : 0 < B)
    (hmean : ∀ k idx, Probability.PMF.expect (μ k idx) (fun x => (val x : ℝ)) = 0)
    (hvar : ∀ k idx, Probability.PMF.variance (μ k idx) (fun x => (val x : ℝ)) ≤ σ ^ 2)
    (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d)) (tv : Negacyclic (ZMod q) d) (i : Fin d) :
    ((bkCoeffProductLaw μ).toOuterMeasure
        {ω | B ≤ |((blindRotateNoiseOfSample b_g S s_in a₀ a₁ val a b tv ω).coeffs i : ℝ)|}).toReal
      ≤ blindRotateVarianceBound n d b_g ℓ σ / B ^ 2 := by
  have hcheb := Probability.PMF.toOuterMeasure_abs_sub_expect_ge_le (bkCoeffProductLaw μ)
    (fun ω => ((blindRotateNoiseOfSample b_g S s_in a₀ a₁ val a b tv ω).coeffs i : ℝ)) hB
  rw [expect_blindRotateNoise_eq_zero b_g S s_in a₀ a₁ val μ hmean a b tv i] at hcheb
  simp only [sub_zero] at hcheb
  exact hcheb.trans (div_le_div_of_nonneg_right
    (variance_blindRotateNoise_le b_g S s_in a₀ a₁ val μ σ hmean hvar a b tv i) (sq_nonneg B))

/-- **All-coefficient (`ℓ_∞`) Chebyshev tail bound for blind-rotation noise**: union bound over
`i : Fin d` yields
`Pr[∃ i, B ≤ |e_br.coeffs i|] ≤ d * blindRotateVarianceBound n d b_g ℓ σ / B²`. -/
theorem blindRotateNoise_chebyshev_linf_le {d q ℓ n : ℕ} {Ω : Type*} [Fintype Ω]
    (b_g : ℕ) (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (a₀ a₁ : Fin n → Fin ℓ → Negacyclic (ZMod q) d) (val : Ω → ℤ)
    (μ : Fin n → RGSWCoeffIdx d ℓ → PMF Ω) (σ B : ℝ) (hB : 0 < B)
    (hmean : ∀ k idx, Probability.PMF.expect (μ k idx) (fun x => (val x : ℝ)) = 0)
    (hvar : ∀ k idx, Probability.PMF.variance (μ k idx) (fun x => (val x : ℝ)) ≤ σ ^ 2)
    (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d)) (tv : Negacyclic (ZMod q) d) :
    ((bkCoeffProductLaw μ).toOuterMeasure
        {ω | ∃ i : Fin d,
          B ≤ |((blindRotateNoiseOfSample b_g S s_in a₀ a₁ val a b tv ω).coeffs i : ℝ)|}).toReal ≤
      (d : ℝ) * (blindRotateVarianceBound n d b_g ℓ σ / B ^ 2) := by
  let E : Set (Fin n → RGSWCoeffIdx d ℓ → Ω) :=
    {ω | ∃ i : Fin d,
      B ≤ |((blindRotateNoiseOfSample b_g S s_in a₀ a₁ val a b tv ω).coeffs i : ℝ)|}
  have hunion := Probability.PMF.toOuterMeasure_toReal_le_card_mul (bkCoeffProductLaw μ)
    (Finset.univ : Finset (Fin d))
    (fun i => {ω | B ≤ |((blindRotateNoiseOfSample b_g S s_in a₀ a₁ val a b tv ω).coeffs i : ℝ)|})
    (E := E) (fun _ ⟨i, hi⟩ => ⟨i, Finset.mem_univ i, hi⟩)
    (fun i _ => blindRotateNoise_chebyshev_coeff_le b_g S s_in a₀ a₁ val μ σ B hB hmean hvar
      a b tv i)
  simpa only [Finset.card_univ, Fintype.card_fin] using hunion

/-- Push forward the independent coefficient product law `bkCoeffProductLaw μ` into the
bootstrapping-key error pair law expected by `TFHE.bkLaw` and `TFHE.pbsDecodeErrorGame`. -/
@[expose] noncomputable def bkErrLawOfCoeff {d ℓ n : ℕ} {Ω : Type*} [Fintype Ω]
    (val : Ω → ℤ) (μ : Fin n → RGSWCoeffIdx d ℓ → PMF Ω) :
    PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)) :=
  (bkCoeffProductLaw μ).map fun ω =>
    (fun k => rgswErrPoly₀ val (ω k), fun k => rgswErrPoly₁ val (ω k))

/-- Generic coordinatewise union bound for the `bkErrLaw` tail event of `bkErrLawOfCoeff val μ`,
given a uniform bound `δ` on each coordinate tail `{x | B_rgsw + 1 ≤ |val x|}`. -/
theorem bkErrLawOfCoeff_tail_le {d ℓ n : ℕ} {Ω : Type*} [Fintype Ω]
    (val : Ω → ℤ) (μ : Fin n → RGSWCoeffIdx d ℓ → PMF Ω) (B_rgsw : ℕ) (δ : ℝ)
    (htail : ∀ k idx,
      ((μ k idx).toOuterMeasure {x | ((B_rgsw + 1 : ℕ) : ℝ) ≤ |(val x : ℝ)|}).toReal ≤ δ) :
    (bkErrLawOfCoeff val μ).toOuterMeasure
        {err | ¬ ∀ k j i,
          |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw} ≤
      Real.toNNReal ((2 * n * ℓ * d : ℝ) * δ) := by
  rw [bkErrLawOfCoeff, PMF.toOuterMeasure_map_apply]
  let E : Set (Fin n → RGSWCoeffIdx d ℓ → Ω) :=
    (fun ω => (fun k => rgswErrPoly₀ val (ω k), fun k => rgswErrPoly₁ val (ω k))) ⁻¹'
      {err | ¬ ∀ k j i, |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw}
  have hsub : ∀ ω ∈ E, ∃ p ∈ (Finset.univ : Finset (Fin n × RGSWCoeffIdx d ℓ)),
      ((B_rgsw + 1 : ℕ) : ℝ) ≤ |(val (ω p.1 p.2) : ℝ)| := by
    intro ω hω
    change ¬ ∀ k j i, |(val (ω k ⟨false, j, i⟩))| ≤ (B_rgsw : ℤ) ∧
      |(val (ω k ⟨true, j, i⟩))| ≤ (B_rgsw : ℤ) at hω
    push Not at hω
    obtain ⟨k, j, i, hbad⟩ := hω
    by_cases h0 : |val (ω k ⟨false, j, i⟩)| ≤ (B_rgsw : ℤ)
    · refine ⟨(k, ⟨true, j, i⟩), Finset.mem_univ _, ?_⟩
      have hgt : (B_rgsw : ℤ) < |val (ω k ⟨true, j, i⟩)| := hbad h0
      exact_mod_cast (by omega : ((B_rgsw + 1 : ℕ) : ℤ) ≤ |val (ω k ⟨true, j, i⟩)|)
    · refine ⟨(k, ⟨false, j, i⟩), Finset.mem_univ _, ?_⟩
      exact_mod_cast (by omega : ((B_rgsw + 1 : ℕ) : ℤ) ≤ |val (ω k ⟨false, j, i⟩)|)
  have hcoord (p : Fin n × RGSWCoeffIdx d ℓ) (_ : p ∈ Finset.univ) :
      ((bkCoeffProductLaw μ).toOuterMeasure
        {ω | ((B_rgsw + 1 : ℕ) : ℝ) ≤ |(val (ω p.1 p.2) : ℝ)|}).toReal ≤ δ := by
    have hmap : (bkCoeffProductLaw μ).map (fun ω => ω p.1 p.2) = μ p.1 p.2 := by
      calc (bkCoeffProductLaw μ).map (fun ω => ω p.1 p.2)
          = ((bkCoeffProductLaw μ).map (fun ω => ω p.1)).map (fun f => f p.2) :=
              (PMF.map_comp (fun ω : Fin n → RGSWCoeffIdx d ℓ → Ω => ω p.1) (bkCoeffProductLaw μ)
                (fun f => f p.2)).symm
        _ = μ p.1 p.2 := by
              rw [bkCoeffProductLaw, Probability.PMF.pi_map_eval, Probability.PMF.pi_map_eval]
    have hmeas : (bkCoeffProductLaw μ).toOuterMeasure
        {ω | ((B_rgsw + 1 : ℕ) : ℝ) ≤ |(val (ω p.1 p.2) : ℝ)|} =
        (μ p.1 p.2).toOuterMeasure {x | ((B_rgsw + 1 : ℕ) : ℝ) ≤ |(val x : ℝ)|} := by
      rw [← hmap, PMF.toOuterMeasure_map_apply]
      rfl
    rw [hmeas]
    exact htail p.1 p.2
  have hunion := Probability.PMF.toOuterMeasure_toReal_le_card_mul (bkCoeffProductLaw μ)
    (Finset.univ : Finset (Fin n × RGSWCoeffIdx d ℓ))
    (fun p => {ω | ((B_rgsw + 1 : ℕ) : ℝ) ≤ |(val (ω p.1 p.2) : ℝ)|}) hsub hcoord
  have hreal : ((bkCoeffProductLaw μ).toOuterMeasure E).toReal ≤ (2 * n * ℓ * d : ℝ) * δ := by
    refine hunion.trans_eq ?_
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, card_rgswCoeffIdx]
    push_cast
    ring
  have hne : (bkCoeffProductLaw μ).toOuterMeasure E ≠ ⊤ :=
    ne_of_lt ((Probability.PMF.toOuterMeasure_le_one _ _).trans_lt ENNReal.one_lt_top)
  rw [← ENNReal.ofReal_toReal hne]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Chebyshev union bound for the `bkErrLaw` tail event required by
`TFHE.succProbability_pbsDecodeErrorGame_le` under independent zero-mean coefficient errors with
variance `≤ σ²`. -/
theorem bkErrLawOfCoeff_tail_chebyshev_le {d ℓ n : ℕ} {Ω : Type*} [Fintype Ω]
    (val : Ω → ℤ) (μ : Fin n → RGSWCoeffIdx d ℓ → PMF Ω) (σ : ℝ) (B_rgsw : ℕ)
    (hmean : ∀ k idx, Probability.PMF.expect (μ k idx) (fun x => (val x : ℝ)) = 0)
    (hvar : ∀ k idx, Probability.PMF.variance (μ k idx) (fun x => (val x : ℝ)) ≤ σ ^ 2) :
    (bkErrLawOfCoeff val μ).toOuterMeasure
        {err | ¬ ∀ k j i,
          |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw} ≤
      ((Real.toNNReal ((2 * n * ℓ * d : ℝ) * σ ^ 2 / ((B_rgsw + 1 : ℕ) : ℝ) ^ 2) : ℝ≥0) :
        ℝ≥0∞) := by
  have htail (k : Fin n) (idx : RGSWCoeffIdx d ℓ) :
      ((μ k idx).toOuterMeasure {x | ((B_rgsw + 1 : ℕ) : ℝ) ≤ |(val x : ℝ)|}).toReal ≤
        σ ^ 2 / ((B_rgsw + 1 : ℕ) : ℝ) ^ 2 := by
    have hpos : (0 : ℝ) < ((B_rgsw + 1 : ℕ) : ℝ) := by positivity
    have hcheb := Probability.PMF.toOuterMeasure_abs_sub_expect_ge_le (μ k idx)
      (fun x => (val x : ℝ)) hpos
    rw [hmean k idx] at hcheb
    simp only [sub_zero] at hcheb
    exact hcheb.trans (div_le_div_of_nonneg_right (hvar k idx) (sq_nonneg _))
  simpa only [mul_div_assoc] using bkErrLawOfCoeff_tail_le val μ B_rgsw _ htail

/-- **PBS decoding-error bound via `TFHE.pbsNoiseMarginOK` and coefficient variance**: instantiates
`TFHE.succProbability_pbsDecodeErrorGame_le` with `bkErrLawOfCoeff_tail_chebyshev_le`. -/
theorem succProbability_pbsDecodeErrorGame_le_of_variance {d q ℓ ℓ_ks n p : ℕ}
    [NeZero d] [NeZero q] [NeZero p] {Ω : Type*} [Fintype Ω]
    (b_g b_ks B_in B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaw : PMF ℤ) (val : Ω → ℤ) (μ : Fin n → RGSWCoeffIdx d ℓ → PMF Ω) (σ : ℝ)
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (hmean : ∀ k idx, Probability.PMF.expect (μ k idx) (fun x => (val x : ℝ)) = 0)
    (hvar : ∀ k idx, Probability.PMF.variance (μ k idx) (fun x => (val x : ℝ)) ≤ σ ^ 2)
    (hq_bg : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f) (m : ZMod (2 * d))
    (outMsg : ZMod p) (hfout : f m = (↑(↑outMsg.val * ↑(q / p) : ℤ) : ZMod q))
    (hmargin : pbsNoiseMarginOK n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks p q)
    (htol : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 2 * ↑d / ↑q * ↑B_in + ↑m.val * ↑(q % (2 * d)) / ↑q + (1 + ↑n) / 2 →
      f (m + ↑δ) = f m)
    (δ_in δ_ksk : ℝ≥0)
    (hin : inErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in)
    (hksk : kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_lweks : ℤ)} ≤ δ_ksk) :
    (pbsDecodeErrorGame b_g b_ks sInLaw sRLWELaw inErrLaw (bkErrLawOfCoeff val μ) kskErrLaw f m
        outMsg).succProbability ≤
      δ_in + Real.toNNReal ((2 * n * ℓ * d : ℝ) * σ ^ 2 / ((B_rgsw + 1 : ℕ) : ℝ) ^ 2) + δ_ksk :=
  TFHE.succProbability_pbsDecodeErrorGame_le b_g b_ks B_in B_rgsw B_lweks sInLaw sRLWELaw
    inErrLaw (bkErrLawOfCoeff val μ) kskErrLaw hq_bg hq_ks f hf m outMsg hfout hmargin htol
    δ_in (Real.toNNReal ((2 * n * ℓ * d : ℝ) * σ ^ 2 / ((B_rgsw + 1 : ℕ) : ℝ) ^ 2)) δ_ksk
    hin (bkErrLawOfCoeff_tail_chebyshev_le val μ σ B_rgsw hmean hvar) hksk

private theorem pbs_modSwitch_lut_eq {d q n : ℕ} [NeZero d] [NeZero q]
    (B_in : ℕ) (f : ZMod (2 * d) → ZMod q) (m : ZMod (2 * d))
    (htol : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 2 * ↑d / ↑q * ↑B_in + ↑m.val * ↑(q % (2 * d)) / ↑q + (1 + ↑n) / 2 →
      f (m + ↑δ) = f m)
    (s_in : Fin n → Bool) (a_in : Fin n → ZMod q) (e_in : ℤ) (he_in : |e_in| ≤ B_in) :
    ∃ μ_ms : ℤ,
      (lweModSwitch (2 * d)
        (lweEncrypt (binarySecret q s_in) a_in ↑(↑m.val * ↑(q / (2 * d)) + e_in))).phase
          (binarySecret (2 * d) s_in) = (μ_ms : ZMod (2 * d)) ∧
      f (μ_ms : ZMod (2 * d)) = f m := by
  obtain ⟨μ_ms, hms_ph, hms_bd⟩ :=
    phase_lweModSwitch_error_le (NeZero.pos q) (Nat.mul_pos Nat.two_pos (NeZero.pos d)) s_in
      (lweEncrypt (binarySecret q s_in) a_in ↑(↑m.val * ↑(q / (2 * d)) + e_in))
      ((m.val : ℤ) * (q / (2 * d) : ℕ) + e_in) (phase_lweEncrypt _ _ _)
  refine ⟨μ_ms, hms_ph, ?_⟩
  let δ : ℤ := μ_ms - (m.val : ℤ)
  have h1 : |(e_in : ℚ)| ≤ B_in := by exact_mod_cast he_in
  have h2 : (BitString.weight s_in : ℚ) ≤ n := by
    exact_mod_cast (by simpa only [BitString.weight, Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_le Finset.univ (fun i => s_in i = true) : BitString.weight s_in ≤ n)
  have h3 : (2 * d : ℚ) / q * |(e_in : ℚ)| ≤ 2 * ↑d / ↑q * ↑B_in := by gcongr
  have hδ_le : |(δ : ℚ)| ≤ 2 * ↑d / ↑q * ↑B_in + ↑m.val * ↑(q % (2 * d)) / ↑q + (1 + ↑n) / 2 := by
    let x : ℚ := ((2 * d : ℕ) : ℚ) / q * (((m.val : ℤ) * (q / (2 * d) : ℕ) + e_in : ℤ) : ℚ)
    have hsub : (δ : ℚ) = ((μ_ms : ℚ) - x) + (x - (m.val : ℚ)) := by
      dsimp only [δ, x]
      push_cast
      ring
    have hsc : |x - (m.val : ℚ)| ≤ 2 * ↑d / ↑q * |(e_in : ℚ)| + ↑m.val * ↑(q % (2 * d)) / ↑q := by
      simpa only [x, Nat.cast_mul, Nat.cast_ofNat, Int.cast_add, Int.cast_mul, Int.cast_natCast]
        using TFHE.abs_scaled_div_sub_le (q := q) (p := 2 * d) m.val e_in
    rw [hsub]
    linarith [abs_add_le ((μ_ms : ℚ) - x) (x - (m.val : ℚ)), hms_bd]
  have hm_eq : m + (δ : ZMod (2 * d)) = (μ_ms : ZMod (2 * d)) := by
    simp only [δ, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, add_sub_cancel]
  rw [← hm_eq, htol δ hδ_le]

/-- Deterministic PBS decoding correctness from a direct bound `B_br` on coefficient `0` of
`blindRotateNoiseOfSample` (without requiring a worst-case per-coefficient bound `B_rgsw`). -/
theorem pbs_decode_correct_of_blindRotateNoise {d q ℓ ℓ_ks n p : ℕ}
    [NeZero d] [NeZero p] {Ω : Type*}
    (b_g b_ks B_in B_br B_lweks : ℕ)
    (hq_bg : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f) (m : ZMod (2 * d))
    (outMsg : ZMod p) (hfout : f m = (↑(↑outMsg.val * ↑(q / p) : ℤ) : ZMod q))
    (hmargin : 2 * p * (B_br + d * ℓ_ks * (2 ^ b_ks - 1) * B_lweks) + 2 * (p - 1) * (q % p) < q)
    (htol : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 2 * ↑d / ↑q * ↑B_in + ↑m.val * ↑(q % (2 * d)) / ↑q + (1 + ↑n) / 2 →
      f (m + ↑δ) = f m)
    (s_in : Fin n → Bool) (S : Negacyclic (ZMod q) d) (a_in : Fin n → ZMod q)
    (e_in : ℤ) (he_in : |e_in| ≤ B_in)
    (a_bk₀ a_bk₁ : Fin n → Fin ℓ → Negacyclic (ZMod q) d) (val : Ω → ℤ)
    (ω : Fin n → RGSWCoeffIdx d ℓ → Ω)
    (hbr :
      |(blindRotateNoiseOfSample b_g S s_in a_bk₀ a_bk₁ val
          (lweModSwitch (2 * d)
            (lweEncrypt (binarySecret q s_in) a_in ↑(↑m.val * ↑(q / (2 * d)) + e_in))).mask
          (lweModSwitch (2 * d)
            (lweEncrypt (binarySecret q s_in) a_in ↑(↑m.val * ↑(q / (2 * d)) + e_in))).body
          (testPoly f) ω).coeffs 0| ≤ B_br)
    (a_ksk : Fin d → Fin ℓ_ks → Fin n → ZMod q)
    (e_ksk : Fin d → Fin ℓ_ks → ℤ) (heksk : ∀ j r, |e_ksk j r| ≤ B_lweks) :
    ZMod.modulusSwitch p
      ((pbs b_g b_ks (bkOfCoeffSample b_g S s_in a_bk₀ a_bk₁ val ω)
          { entries := fun j r =>
              lweEncrypt (binarySecret q s_in) (a_ksk j r)
                (2 ^ (r.val * b_ks) * S.coeffs j + ↑(e_ksk j r)) }
          f (lweEncrypt (binarySecret q s_in) a_in ↑(↑m.val * ↑(q / (2 * d)) + e_in))).phase
        (binarySecret q s_in)) = outMsg := by
  have : NeZero q := ⟨by omega⟩
  set ct_in := lweEncrypt (binarySecret q s_in) a_in ↑(↑m.val * ↑(q / (2 * d)) + e_in)
  set ct_ms := lweModSwitch (2 * d) ct_in
  set bk := bkOfCoeffSample b_g S s_in a_bk₀ a_bk₁ val ω
  set acc := TFHE.blindRotate b_g bk ct_ms.mask ct_ms.body (testPoly f)
  obtain ⟨μ_ms, hms_ph, hfm⟩ := pbs_modSwitch_lut_eq B_in f m htol s_in a_in e_in he_in
  have hbr_ph := phase_blindRotate_testPoly_coeff0_eq b_g hq_bg S s_in bk
    (fun k => rgswErrPoly₀ val (ω k)) (fun k => rgswErrPoly₁ val (ω k))
    (fun i => isRGSW_rgswEncrypt b_g S _ (a_bk₀ i) (a_bk₁ i) _ _) ct_ms.mask ct_ms.body f hf
  have hks_ph := phase_lweKeySwitch b_ks hq_ks (binarySecret q s_in) S.coeffs
    { entries := fun j r => lweEncrypt (binarySecret q s_in) (a_ksk j r)
        (2 ^ (r.val * b_ks) * S.coeffs j + ↑(e_ksk j r)) }
    e_ksk (fun j r => phase_lweEncrypt _ _ _) (sampleExtract acc)
  have hks_bd := abs_lweKSNoise_le b_ks B_lweks (sampleExtract acc).mask e_ksk heksk
  set e_br0 := (blindRotateNoiseOfSample b_g S s_in a_bk₀ a_bk₁ val ct_ms.mask ct_ms.body
    (testPoly f) ω).coeffs 0
  set e_ks := lweKSNoise b_ks (sampleExtract acc).mask e_ksk
  have hout_ph : (pbs b_g b_ks bk
      { entries := fun j r => lweEncrypt (binarySecret q s_in) (a_ksk j r)
          (2 ^ (r.val * b_ks) * S.coeffs j + ↑(e_ksk j r)) }
      f ct_in).phase (binarySecret q s_in) = f m + ((e_br0 - e_ks : ℤ) : ZMod q) := by
    rw [pbs_eq, hks_ph, phase_sampleExtract, hbr_ph, show ct_ms.body - ct_ms.mask ⬝ᵥ
      binarySecret (2 * d) s_in = (μ_ms : ZMod (2 * d)) from hms_ph, hfm, coeffs_mapPoly,
      Int.coe_castRingHom, Int.cast_sub]
    dsimp only [e_br0, blindRotateNoiseOfSample, bk]
    ring
  have hout_bd : |e_br0 - e_ks| ≤ ((B_br + d * ℓ_ks * (2 ^ b_ks - 1) * B_lweks : ℕ) : ℤ) := by
    have hsum := (abs_sub e_br0 e_ks).trans (add_le_add hbr hks_bd)
    exact_mod_cast hsum
  have hM : |((outMsg.val : ℕ) : ℤ)| ≤ ((p - 1 : ℕ) : ℤ) := by
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast Nat.le_sub_one_of_lt (ZMod.val_lt outMsg)
  rw [hout_ph, hfout, ← Int.cast_add, mul_comm ((outMsg.val : ℕ) : ℤ),
    ZMod.modulusSwitch_scale_add_eq hM hout_bd (by linarith), Int.cast_natCast,
    ZMod.natCast_zmod_val]

private theorem bkCoeffProductLaw_badBr_le {d q ℓ n : ℕ} [NeZero d] {Ω : Type*} [Fintype Ω]
    (b_g B_br : ℕ) (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (a_bk₀ a_bk₁ : Fin n → Fin ℓ → Negacyclic (ZMod q) d) (val : Ω → ℤ)
    (μ : Fin n → RGSWCoeffIdx d ℓ → PMF Ω) (σ : ℝ)
    (hmean : ∀ k idx, Probability.PMF.expect (μ k idx) (fun x => (val x : ℝ)) = 0)
    (hvar : ∀ k idx, Probability.PMF.variance (μ k idx) (fun x => (val x : ℝ)) ≤ σ ^ 2)
    (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d)) (tv : Negacyclic (ZMod q) d) :
    (bkCoeffProductLaw μ).toOuterMeasure
        {ω | ((B_br + 1 : ℕ) : ℝ) ≤
          |((blindRotateNoiseOfSample b_g S s_in a_bk₀ a_bk₁ val a b tv ω).coeffs 0 : ℝ)|} ≤
      ((Real.toNNReal (blindRotateVarianceBound n d b_g ℓ σ / ((B_br + 1 : ℕ) : ℝ) ^ 2) : ℝ≥0) :
        ℝ≥0∞) := by
  have hpos : (0 : ℝ) < ((B_br + 1 : ℕ) : ℝ) := by positivity
  let E : Set (Fin n → RGSWCoeffIdx d ℓ → Ω) :=
    {ω | ((B_br + 1 : ℕ) : ℝ) ≤
      |((blindRotateNoiseOfSample b_g S s_in a_bk₀ a_bk₁ val a b tv ω).coeffs 0 : ℝ)|}
  have hcheb := blindRotateNoise_chebyshev_coeff_le b_g S s_in a_bk₀ a_bk₁ val μ σ
    ((B_br + 1 : ℕ) : ℝ) hpos hmean hvar a b tv 0
  have hne : (bkCoeffProductLaw μ).toOuterMeasure E ≠ ⊤ :=
    ne_of_lt ((Probability.PMF.toOuterMeasure_le_one _ E).trans_lt ENNReal.one_lt_top)
  change (bkCoeffProductLaw μ).toOuterMeasure E ≤ _
  rw [← ENNReal.ofReal_toReal hne]
  exact ENNReal.ofReal_le_ofReal hcheb

/-- **PBS decoding-error bound from a blind-rotation tail bound**: if, for every input secret,
RLWE secret, bootstrapping-key masks, and mod-switched input ciphertext, coefficient `0` of the
blind-rotation noise reaches `B_br + 1` with probability at most `δ_br` under the independent
coefficient law `bkCoeffProductLaw μ`, and `B_br` satisfies the decoding margin
`2 * p * (B_br + d * ℓ_ks * (2 ^ b_ks - 1) * B_lweks) + 2 * (p - 1) * (q % p) < q`, then the PBS
decoding-error probability is at most `δ_in + δ_br + δ_ksk`. -/
theorem succProbability_pbsDecodeErrorGame_le_of_brTail {d q ℓ ℓ_ks n p : ℕ}
    [NeZero d] [NeZero q] [NeZero p] {Ω : Type*} [Fintype Ω]
    (b_g b_ks B_in B_br B_lweks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaw : PMF ℤ) (val : Ω → ℤ) (μ : Fin n → RGSWCoeffIdx d ℓ → PMF Ω)
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (hq_bg : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f) (m : ZMod (2 * d))
    (outMsg : ZMod p) (hfout : f m = (↑(↑outMsg.val * ↑(q / p) : ℤ) : ZMod q))
    (hmargin : 2 * p * (B_br + d * ℓ_ks * (2 ^ b_ks - 1) * B_lweks) + 2 * (p - 1) * (q % p) < q)
    (htol : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 2 * ↑d / ↑q * ↑B_in + ↑m.val * ↑(q % (2 * d)) / ↑q + (1 + ↑n) / 2 →
      f (m + ↑δ) = f m)
    (δ_in δ_br δ_ksk : ℝ≥0)
    (hin : inErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in)
    (hbr : ∀ (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
      (a_bk₀ a_bk₁ : Fin n → Fin ℓ → Negacyclic (ZMod q) d)
      (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d)),
      (bkCoeffProductLaw μ).toOuterMeasure
          {ω | ((B_br + 1 : ℕ) : ℝ) ≤
            |((blindRotateNoiseOfSample b_g S s_in a_bk₀ a_bk₁ val a b (testPoly f) ω).coeffs 0 :
              ℝ)|} ≤ δ_br)
    (hksk : kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_lweks : ℤ)} ≤ δ_ksk) :
    (pbsDecodeErrorGame b_g b_ks sInLaw sRLWELaw inErrLaw (bkErrLawOfCoeff val μ) kskErrLaw f m
        outMsg).succProbability ≤ δ_in + δ_br + δ_ksk := by
  have houter :
      (pbsDecodeErrorGame b_g b_ks sInLaw sRLWELaw inErrLaw (bkErrLawOfCoeff val μ) kskErrLaw f m
        outMsg).toOuterMeasure {true} ≤ (δ_in : ℝ≥0∞) + δ_br + δ_ksk := by
    unfold pbsDecodeErrorGame tfheEvalKeyLaw bkLaw lweKskLaw bkErrLawOfCoeff
    simp only [pmf_norm]
    refine (Probability.PMF.toOuterMeasure_bind_le_add sInLaw _ ∅ {true}
      ((δ_in : ℝ≥0∞) + δ_br + δ_ksk) fun s_in _ _ => ?_).trans (by simp)
    refine (Probability.PMF.toOuterMeasure_bind_le_add sRLWELaw _ ∅ {true}
      ((δ_in : ℝ≥0∞) + δ_br + δ_ksk) fun S _ _ => ?_).trans (by simp)
    refine (Probability.PMF.toOuterMeasure_bind_le_add _ _ ∅ {true}
      ((δ_in : ℝ≥0∞) + δ_br + δ_ksk) fun a_in _ _ => ?_).trans (by simp)
    refine (Probability.PMF.toOuterMeasure_bind_le_add inErrLaw _ {e | ¬ |e| ≤ (B_in : ℤ)} {true}
      ((δ_br : ℝ≥0∞) + δ_ksk) fun e_in _ he_in => ?_).trans ?_
    · refine (Probability.PMF.toOuterMeasure_bind_le_add _ _ ∅ {true}
        ((δ_br : ℝ≥0∞) + δ_ksk) fun a_bk₀ _ _ => ?_).trans (by simp)
      refine (Probability.PMF.toOuterMeasure_bind_le_add _ _ ∅ {true}
        ((δ_br : ℝ≥0∞) + δ_ksk) fun a_bk₁ _ _ => ?_).trans (by simp)
      set ct_ms := lweModSwitch (2 * d)
        (lweEncrypt (binarySecret q s_in) a_in ↑(↑m.val * ↑(q / (2 * d)) + e_in))
      let badBr : Set (Fin n → RGSWCoeffIdx d ℓ → Ω) :=
        {ω | ((B_br + 1 : ℕ) : ℝ) ≤
          |((blindRotateNoiseOfSample b_g S s_in a_bk₀ a_bk₁ val ct_ms.mask ct_ms.body
              (testPoly f) ω).coeffs 0 : ℝ)|}
      refine (Probability.PMF.toOuterMeasure_bind_le_add (bkCoeffProductLaw μ) _ badBr {true}
        (δ_ksk : ℝ≥0∞) fun ω _ hω => ?_).trans
        (add_le_add (hbr S s_in a_bk₀ a_bk₁ ct_ms.mask ct_ms.body) le_rfl)
      refine (Probability.PMF.toOuterMeasure_bind_le_add _ _ ∅ {true} (δ_ksk : ℝ≥0∞)
        fun a_ksk _ _ => ?_).trans (by simp)
      refine (Probability.PMF.toOuterMeasure_bind_le_add kskErrLaw _
        {err | ¬ ∀ j r, |err j r| ≤ (B_lweks : ℤ)} {true} 0
        fun e_ksk _ he_ksk => ?_).trans (by simpa only [add_zero] using hksk)
      have hbr_le :
          |(blindRotateNoiseOfSample b_g S s_in a_bk₀ a_bk₁ val ct_ms.mask ct_ms.body
              (testPoly f) ω).coeffs 0| ≤ (B_br : ℤ) := by
        change ¬ ((B_br + 1 : ℕ) : ℝ) ≤
          |((blindRotateNoiseOfSample b_g S s_in a_bk₀ a_bk₁ val ct_ms.mask ct_ms.body
              (testPoly f) ω).coeffs 0 : ℝ)| at hω
        have hltz : |(blindRotateNoiseOfSample b_g S s_in a_bk₀ a_bk₁ val ct_ms.mask ct_ms.body
            (testPoly f) ω).coeffs 0| < ((B_br + 1 : ℕ) : ℤ) := by exact_mod_cast lt_of_not_ge hω
        omega
      have hdec := pbs_decode_correct_of_blindRotateNoise b_g b_ks B_in B_br B_lweks hq_bg hq_ks
        f hf m outMsg hfout hmargin htol s_in S a_in e_in (not_not.mp he_in) a_bk₀ a_bk₁ val ω
        hbr_le a_ksk e_ksk (not_not.mp he_ksk)
      change (PMF.pure (decide (ZMod.modulusSwitch p
        ((pbs b_g b_ks (bkOfCoeffSample b_g S s_in a_bk₀ a_bk₁ val ω)
          { entries := fun j r => lweEncrypt (binarySecret q s_in) (a_ksk j r)
              (2 ^ (r.val * b_ks) * S.coeffs j + ↑(e_ksk j r)) }
          f (lweEncrypt (binarySecret q s_in) a_in ↑(↑m.val * ↑(q / (2 * d)) + e_in))).phase
          (binarySecret q s_in)) ≠ outMsg))).toOuterMeasure {true} ≤ 0
      rw [hdec]
      simp
    · exact (add_le_add hin le_rfl).trans_eq (add_assoc _ _ _).symm
  have hmem :
      (pbsDecodeErrorGame b_g b_ks sInLaw sRLWELaw inErrLaw (bkErrLawOfCoeff val μ) kskErrLaw f m
        outMsg) true ≤ (δ_in : ℝ≥0∞) + δ_br + δ_ksk := by
    simpa only [PMF.toOuterMeasure_apply_singleton] using houter
  ennreal_to_nnreal [Game.succProbability] using hmem

/-- **Sharper blind-rotation variance bound on `TFHE.pbsDecodeErrorGame`**: for any blind-rotation
noise threshold `B_br` satisfying the decoding margin
`2 * p * (B_br + d * ℓ_ks * (2 ^ b_ks - 1) * B_lweks) + 2 * (p - 1) * (q % p) < q` (so `B_br`
need only grow as `√(n * ℓ * d) * (2 ^ b_g - 1) * σ`), the PBS decoding-error probability is at
most `δ_in + blindRotateVarianceBound n d b_g ℓ σ / (B_br + 1)² + δ_ksk`. -/
theorem succProbability_pbsDecodeErrorGame_le_of_blindRotateVariance {d q ℓ ℓ_ks n p : ℕ}
    [NeZero d] [NeZero q] [NeZero p] {Ω : Type*} [Fintype Ω]
    (b_g b_ks B_in B_br B_lweks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaw : PMF ℤ) (val : Ω → ℤ) (μ : Fin n → RGSWCoeffIdx d ℓ → PMF Ω) (σ : ℝ)
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (hmean : ∀ k idx, Probability.PMF.expect (μ k idx) (fun x => (val x : ℝ)) = 0)
    (hvar : ∀ k idx, Probability.PMF.variance (μ k idx) (fun x => (val x : ℝ)) ≤ σ ^ 2)
    (hq_bg : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f) (m : ZMod (2 * d))
    (outMsg : ZMod p) (hfout : f m = (↑(↑outMsg.val * ↑(q / p) : ℤ) : ZMod q))
    (hmargin : 2 * p * (B_br + d * ℓ_ks * (2 ^ b_ks - 1) * B_lweks) + 2 * (p - 1) * (q % p) < q)
    (htol : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 2 * ↑d / ↑q * ↑B_in + ↑m.val * ↑(q % (2 * d)) / ↑q + (1 + ↑n) / 2 →
      f (m + ↑δ) = f m)
    (δ_in δ_ksk : ℝ≥0)
    (hin : inErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in)
    (hksk : kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_lweks : ℤ)} ≤ δ_ksk) :
    (pbsDecodeErrorGame b_g b_ks sInLaw sRLWELaw inErrLaw (bkErrLawOfCoeff val μ) kskErrLaw f m
        outMsg).succProbability ≤
      δ_in + Real.toNNReal (blindRotateVarianceBound n d b_g ℓ σ / ((B_br + 1 : ℕ) : ℝ) ^ 2) +
        δ_ksk :=
  succProbability_pbsDecodeErrorGame_le_of_brTail b_g b_ks B_in B_br B_lweks sInLaw sRLWELaw
    inErrLaw val μ kskErrLaw hq_bg hq_ks f hf m outMsg hfout hmargin htol δ_in _ δ_ksk hin
    (fun S s_in a_bk₀ a_bk₁ a b =>
      bkCoeffProductLaw_badBr_le b_g B_br S s_in a_bk₀ a_bk₁ val μ σ hmean hvar a b (testPoly f))
    hksk

end Cslib.Crypto.RLWE.CKKSAndTFHE
