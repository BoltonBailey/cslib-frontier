/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LWE.Regev.Security
public import CslibFrontier.Foundations.Probability.Gaussian.RegevSample
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import Mathlib.Data.Nat.Log

import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Foundations.MeasureTheory.Function.Round
import CslibFrontier.Foundations.Probability.Gaussian.InnerProductTail
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Regev encryption with rounded Gaussian keys

Decryption correctness and decision-LWE security of Regev's bit encryption scheme
([Regev2009, Section 5]; [AnthropicLattices2026P04, Section 8.1]) at modulus `q = 2 ^ w` when the
public-key errors are independent rounded Gaussians `roundedGaussian (2 ^ w) α` rather than
uniformly bounded centered-binomial errors.

For any key pair `(A, t)` drawn from `keyPairLaw n m w (roundedGaussian (2 ^ w) α)` and any fixed
binary coin vector `x ∈ {0, 1}^m`, the decryption residual is
`μ * 2 ^ (w - 1) + ∑_{i ∈ S} round (y_i)` modulo `2 ^ w`, where `y_i` are independent centered
real Gaussians of width `α * 2 ^ w` (`roundedGaussian_pi_toMeasure_eq_map`). The rounding shifts
the sum by at most `|S| / 2 ≤ m / 2`, and the Gaussian inner-product tail
`Cslib.ForMathlib.ProbabilityTheory.pi_gaussianReal_width_abs_round_ge_le` bounds the probability
that the rounded sum reaches `2 ^ w / 4` in magnitude by `2 * exp (-π * t²)` under the margin
`t * (α * 2 ^ w * √m) + m / 2 ≤ 2 ^ w / 4` (`decryptionError_roundedGaussian_le`). Below that
threshold `Regev.decrypt` recovers `μ` exactly.

Specializing to the parameters of [AnthropicLattices2026P04], Corollary 1.4 and Lemma 8.2
(`sampleCount`, `noiseRate`, `growingFactor`) gives steps toward Corollary 1.4: the concrete error
bound `2 * exp (-π * ⌈log₂ n⌉²)` (Lemma 8.2(a)), its negligibility for fixed `k` and for growing
`k(n) = ⌊log_{⌈log₂ n⌉}(n^{c₀})⌋`, the concrete adversary-to-LWE margin inequality
(Lemma 8.2(b)), and single-challenge security on the abstract key law from `DecisionLWE`.

## Conventions and deviations from [AnthropicLattices2026P04], Definition 8.1

* The modulus is restricted to powers of two `q = 2 ^ w` (`0 < w`), matching `Regev.lean` and
  `DecisionLWE`; this covers Corollary 1.4 (`q = 2 ^ n`) exactly.
* `Regev.decrypt` decodes via `LWE.decode w` (selecting the half-open middle interval
  `[2 ^ w / 4, 3 * 2 ^ w / 4)`), whereas Definition 8.1 breaks both quarter-boundary ties toward
  `true`. For `w ≥ 2` the two decoders agree everywhere except at the single residue
  `3 * 2 ^ (w - 2)`, and both recover `μ` whenever `4 * error.natAbs < 2 ^ w`.
* Because `roundedGaussian` is a noncomputable `PMF` over `ZMod (2 ^ w)`, the security theorems
  here are single-challenge statements on `Encryption.publicKeyGame (LWE.realEnsemble n m w noise)`
  rather than `Encryption.INDCPA` with an executable `ProbComp` key generator; encryption
  (`Regev.encryptSerialized`), decryption (`Regev.decryptSerialized`), and the hidden-bit reduction
  (`Regev.lweDistinguisher`) remain uniform strict PPT.
* Corollary 1.4 itself rests on Theorem 1.2 of [AnthropicLattices2026P04], the reduction from
  `GapSVP` to decision LWE, which is not formalized here. The results below are intermediate steps;
  integration of the paper is tracked in #16720.

## Main definitions

* `Cslib.Crypto.Regev.keyPairLaw`: Regev key-pair law `(A, t)` for an arbitrary modular error law.
* `Cslib.Crypto.Regev.decryptLaw`: round-trip decryption outcome for a bit `μ`.
* `Cslib.Crypto.Regev.decryptionError`: probability that `decryptLaw` returns `!μ`.
* `Cslib.Crypto.Regev.sampleCount`: `m = (k * n + 1) * n + 2 * n` (Corollary 1.4).
* `Cslib.Crypto.Regev.noiseRate`: `α = 1 / (8 * ⌈log₂ n⌉ * √m)` (Corollary 1.4).
* `Cslib.Crypto.Regev.growingFactor`: `k(n) = Nat.log (Nat.clog 2 n) (n ^ c₀)` (Corollary 1.4(b)).

## Main results

* `Cslib.Crypto.Regev.keyPairLaw_map_fst`,
  `Cslib.Crypto.Regev.keyPairLaw_noiseLaw_eq_eval_keyGen`: compatibility with
  `LWE.publicMatrixLaw` and `LWE.keyGen`.
* `Cslib.Crypto.Regev.toOuterMeasure_decrypt_ne_le`,
  `Cslib.Crypto.Regev.decryptionError_roundedGaussian_le`: fixed-coin and averaged
  decryption-error tails `≤ 2 * exp (-π * t²)` under `t * (α * 2 ^ w * √m) + m / 2 ≤ 2 ^ w / 4`.
* `Cslib.Crypto.Regev.decryptionError_roundedGaussian_le_exp_clog`: Lemma 8.2(a) for
  `4 * m ≤ 2 ^ w`.
* `Cslib.Crypto.Regev.negligible_two_mul_exp_neg_pi_clog_sq`,
  `Cslib.Crypto.Regev.eventually_decryptionError_le_of_poly_bound`,
  `Cslib.Crypto.Regev.negligible_decryptionError_of_poly_bound`,
  `Cslib.Crypto.Regev.eventually_decryptionError_fixed`,
  `Cslib.Crypto.Regev.negligible_decryptionError_fixed`,
  `Cslib.Crypto.Regev.eventually_decryptionError_growing`,
  `Cslib.Crypto.Regev.negligible_decryptionError_growing`: decryption bounds and negligibility
  at the Corollary 1.4 parameters for fixed and growing `k`.
* `Cslib.Crypto.Regev.advantage_publicKeyGame_sub_inv_two_pow_le`,
  `Cslib.Crypto.Regev.indCPA_publicKeyGame_roundedGaussian_fixed_of_decisionLWE`: the concrete
  adversary-to-LWE inequality of Lemma 8.2(b) and single-challenge security on the abstract key
  law at the Corollary 1.4(a) parameters.

## References

* [O. Regev, *On Lattices, Learning with Errors, Random Linear Codes, and Cryptography*,
  Section 5][Regev2009]
* [Anthropic, *Public-key encryption from GapSVP within Õ(n), classically: an adaptive reduction
  to decision LWE in dimension kn with exponential modulus*, Corollary 1.4, p. 3, and
  Section 8.1, Definition 8.1 and Lemma 8.2, p. 36][AnthropicLattices2026P04]
-/

public section

open Cslib.ForMathlib.ProbabilityTheory
open Cslib.ForMathlib.MeasureTheory (measurable_round)

namespace Cslib.Crypto.Regev

open MeasureTheory ProbabilityTheory Probability Probability.PMF Filter
open Turing.MultiTapeTM
open scoped _root_.Matrix NNReal ENNReal BigOperators

/-! ### Key-pair and round-trip decryption laws -/

/-- Draw a Regev key pair `(A, t)` at modulus `2 ^ w` with `n` secret coordinates, `m` samples,
and independent modular errors from `noise`. -/
@[expose] noncomputable def keyPairLaw (n m w : ℕ) (noise : PMF (ZMod (2 ^ w))) :
    PMF (PublicKey n m w × (Fin n → ZMod (2 ^ w))) := do
  let secret ← PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))
  let publicPart ← PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
  let error ← PMF.pi (fun _ : Fin m => noise)
  return (LWE.publicMatrix publicPart secret error, secret)

/-- The public-key marginal of `keyPairLaw` is `LWE.publicMatrixLaw`. -/
theorem keyPairLaw_map_fst (n m w : ℕ) (noise : PMF (ZMod (2 ^ w))) :
    (keyPairLaw n m w noise).map Prod.fst = LWE.publicMatrixLaw n m noise := by
  simp only [keyPairLaw, LWE.publicMatrixLaw, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.map_bind, PMF.pure_map]

/-- For centered-binomial noise `LWE.noiseLaw w η`, `keyPairLaw` agrees with `LWE.keyGen`. -/
theorem keyPairLaw_noiseLaw_eq_eval_keyGen (n m w η : ℕ) :
    keyPairLaw n m w (LWE.noiseLaw w η) = ProbComp.eval (LWE.keyGen n m w η) := by
  simp only [keyPairLaw, LWE.keyGen, LWE.eval_sampleKeyInputs, LWE.publicMatrixInt,
    ← LWE.eval_errorVector_mod m w η, pmf_norm]

/-- The round-trip decryption outcome for bit `μ`: draw `(A, t) ← keyPairLaw n m w noise`,
encrypt `μ` under `A` with uniform binary coins, and decrypt with `t`. -/
@[expose] noncomputable def decryptLaw (n m w : ℕ) (noise : PMF (ZMod (2 ^ w))) (μ : Bool) :
    PMF Bool := do
  let keys ← keyPairLaw n m w noise
  let c ← ProbComp.eval (encrypt keys.1 μ)
  return decrypt keys.2 c

/-- The decryption error probability for bit `μ` under `keyPairLaw n m w noise`. -/
@[expose] noncomputable def decryptionError (n m w : ℕ) (noise : PMF (ZMod (2 ^ w)))
    (μ : Bool) : ℝ :=
  ((decryptLaw n m w noise μ).toOuterMeasure {b | b ≠ μ}).toReal

/-- The decryption error probability is nonnegative. -/
theorem decryptionError_nonneg (n m w : ℕ) (noise : PMF (ZMod (2 ^ w))) (μ : Bool) :
    0 ≤ decryptionError n m w noise μ :=
  ENNReal.toReal_nonneg

/-- For a Boolean message `μ`, the decryption error probability is the mass on `!μ`. -/
theorem decryptionError_eq_apply_not (n m w : ℕ) (noise : PMF (ZMod (2 ^ w))) (μ : Bool) :
    decryptionError n m w noise μ = (decryptLaw n m w noise μ (!μ)).toReal := by
  have hset : {b : Bool | b ≠ μ} = {!μ} := by
    ext b
    cases b <;> cases μ <;> simp
  rw [decryptionError, hset, PMF.toOuterMeasure_apply_singleton]

/-! ### Rounded Gaussian decryption error -/

/-- If the rounded error sum `noise x (round ∘ y)` stays below `2 ^ w / 4` in magnitude, then
decryption with coins `x` recovers `μ`. -/
private theorem decrypt_encryptWithCoins_round_eq {n m w : ℕ} (hw : 0 < w)
    (B : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (s : Fin n → ZMod (2 ^ w)) (μ : Bool)
    (x : Fin m → Bool) (y : Fin m → ℝ)
    (hy : |(((fun i => ((x i).toNat : ℤ)) ⬝ᵥ fun i => round (1 * y i) : ℤ) : ℝ)| <
      (2 ^ w : ℝ) / 4) :
    decrypt s (encryptWithCoins (LWE.publicMatrixInt B s fun i => round (y i)) μ x) = μ := by
  rw [decrypt, encryptWithCoins_dotProduct_secretVector]
  refine LWE.decode_eq_of_error hw μ _ ?_
  have hnoise : noise x (fun i => round (y i)) =
      (fun i => ((x i).toNat : ℤ)) ⬝ᵥ fun i => round (1 * y i) := by
    simp only [noise, dotProduct, one_mul]
  have h4 : (4 : ℝ) * ((noise x fun i => round (y i)).natAbs : ℝ) < (2 ^ w : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs, hnoise]
    linarith
  exact_mod_cast h4

/-- Rounded subset-sum tail: for `m` independent centered Gaussians of width `s > 0` and a binary
selector `x`, the rounded sum `∑_{x i} round (y i)` reaches `T` in magnitude with probability at
most `2 * exp (-π * t²)` whenever `t * (s * √m) + m / 2 ≤ T` and `0 < T`. -/
private theorem measureReal_abs_round_selector_ge_le {m : ℕ} (x : Fin m → Bool) {s t T : ℝ}
    (hs : 0 < s) (ht : 0 ≤ t) (hT : 0 < T) (hmargin : t * (s * Real.sqrt m) + (m : ℝ) / 2 ≤ T) :
    (Measure.pi fun _ : Fin m => gaussianReal 0 ((s ^ 2 / (2 * Real.pi)).toNNReal)).real
        {y | T ≤ |(((fun i => ((x i).toNat : ℤ)) ⬝ᵥ fun i => round (1 * y i) : ℤ) : ℝ)|} ≤
      2 * Real.exp (-Real.pi * t ^ 2) := by
  set z : Fin m → ℤ := fun i => ((x i).toNat : ℤ)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∑ i, (z i : ℝ) = K := ⟨_, rfl⟩
  have hz : ∀ i, (z i : ℝ) = 0 ∨ (z i : ℝ) = 1 := fun i => by
    simp only [z]
    cases x i <;> simp
  have hnonneg : ∀ i ∈ Finset.univ, 0 ≤ (z i : ℝ) := fun i _ => by
    rcases hz i with h | h <;> simp [h]
  have habs : ∑ i, |(z i : ℝ)| = K := by
    rw [← hK]
    exact Finset.sum_congr rfl fun i _ => by rcases hz i with h | h <;> simp [h]
  have hsq : ∑ i, (z i : ℝ) ^ 2 = K := by
    rw [← hK]
    exact Finset.sum_congr rfl fun i _ => by rcases hz i with h | h <;> simp [h]
  have hKm : K ≤ m := by
    rw [← hK]
    calc ∑ i, (z i : ℝ) ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          rcases hz i with h | h <;> simp [h]
      _ = m := by simp
  have htsm : 0 ≤ t * (s * Real.sqrt m) := by positivity
  have hK0 : 0 ≤ K := by
    rw [← hK]
    exact Finset.sum_nonneg hnonneg
  rcases hK0.eq_or_lt with hK0 | hKpos
  · have hz0 : ∀ i, z i = 0 := fun i => by
      have := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp (hK.trans hK0.symm) i
        (Finset.mem_univ _)
      exact_mod_cast this
    have hempty : {y : Fin m → ℝ | T ≤ |((z ⬝ᵥ fun i => round (1 * y i) : ℤ) : ℝ)|} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, dotProduct, hz0,
        zero_mul, Finset.sum_const_zero, Int.cast_zero, abs_zero, hT]
    rw [hempty, measureReal_empty]
    positivity
  · have hT' : (∑ i, |(z i : ℝ)|) / 2 ≤ T := by
      rw [habs]
      linarith
    refine (pi_gaussianReal_width_abs_round_ge_le 1 s z hT').trans ?_
    rw [habs, hsq, one_mul]
    gcongr
    rw [neg_mul, neg_div, neg_mul, neg_le_neg_iff, le_div_iff₀ (mul_pos (pow_pos hs 2) hKpos)]
    have h2 := pow_le_pow_left₀ htsm (show t * (s * Real.sqrt m) ≤ T - K / 2 by linarith) 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)] at h2
    have h3 : t ^ 2 * s ^ 2 * K ≤ t ^ 2 * s ^ 2 * m := mul_le_mul_of_nonneg_left hKm (by positivity)
    nlinarith [Real.pi_pos]

/-- Fixed-coin decryption error tail for Regev encryption with rounded Gaussian keys: for any
fixed matrix `B`, secret `s`, bit `μ`, and binary coin vector `x`, the event that decryption fails
over `e ← roundedGaussian (2 ^ w) α ^ m` has probability at most `2 * exp (-π * t²)`. -/
theorem toOuterMeasure_decrypt_ne_le {n m w : ℕ} {α t : ℝ}
    (hw : 0 < w) (hα : 0 < α) (ht : 0 ≤ t)
    (hmargin : t * (α * (2 ^ w : ℝ) * Real.sqrt m) + (m : ℝ) / 2 ≤ (2 ^ w : ℝ) / 4)
    (B : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (s : Fin n → ZMod (2 ^ w))
    (μ : Bool) (x : Fin m → Bool) :
    (PMF.pi fun _ : Fin m => roundedGaussian (2 ^ w) α).toOuterMeasure
        {e | decrypt s (encryptWithCoins (LWE.publicMatrix B s e) μ x) ≠ μ} ≤
      ENNReal.ofReal (2 * Real.exp (-Real.pi * t ^ 2)) := by
  let roundVec : (Fin m → ℝ) → (Fin m → ZMod (2 ^ w)) :=
    fun y i => ((round (y i) : ℤ) : ZMod (2 ^ w))
  have hmeas : Measurable roundVec := Measurable.of_eval fun i =>
    ((measurable_of_countable (Int.cast : ℤ → ZMod (2 ^ w))).comp measurable_round).comp
      (measurable_pi_apply i)
  let ν := Measure.pi fun _ : Fin m =>
    gaussianReal 0 (((α * (2 ^ w : ℕ)) ^ 2 / (2 * Real.pi)).toNNReal)
  let bad : Set (Fin m → ZMod (2 ^ w)) :=
    {e | decrypt s (encryptWithCoins (LWE.publicMatrix B s e) μ x) ≠ μ}
  have hlhs : (PMF.pi fun _ : Fin m => roundedGaussian (2 ^ w) α).toOuterMeasure bad =
      ν (roundVec ⁻¹' bad) := by
    rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (MeasurableSet.of_discrete),
      roundedGaussian_pi_toMeasure_eq_map, Measure.map_apply hmeas MeasurableSet.of_discrete]
  rw [hlhs, ← ENNReal.ofReal_toReal (measure_ne_top ν _)]
  refine ENNReal.ofReal_le_ofReal ((measureReal_mono fun y hy => ?_).trans
    (measureReal_abs_round_selector_ge_le x (s := α * (2 ^ w : ℕ)) (T := (2 ^ w : ℝ) / 4)
      (by positivity) ht
      (by positivity) (by rw [Nat.cast_pow, Nat.cast_ofNat]; exact hmargin)))
  by_contra hlt
  exact hy (decrypt_encryptWithCoins_round_eq hw B s μ x y (not_le.mp hlt))

/-- Decryption error bound for Regev encryption with rounded Gaussian public-key errors
([Regev2009, Lemma 5.1 and Claim 5.2, pp. 32–33]; [AnthropicLattices2026P04, Proof of
Lemma 8.2(a), p. 36]): whenever `0 < w`, `0 < α`, `0 ≤ t`, and
`t * (α * 2 ^ w * √m) + m / 2 ≤ 2 ^ w / 4`, the round-trip decryption failure probability for
each bit `μ` is at most `2 * exp (-π * t²)`. -/
theorem decryptionError_roundedGaussian_le {n m w : ℕ} {α t : ℝ}
    (hw : 0 < w) (hα : 0 < α) (ht : 0 ≤ t)
    (hmargin : t * (α * (2 ^ w : ℝ) * Real.sqrt m) + (m : ℝ) / 2 ≤ (2 ^ w : ℝ) / 4)
    (μ : Bool) :
    decryptionError n m w (roundedGaussian (2 ^ w) α) μ ≤ 2 * Real.exp (-Real.pi * t ^ 2) := by
  have henn : (decryptLaw n m w (roundedGaussian (2 ^ w) α) μ).toOuterMeasure {b | b ≠ μ} ≤
      ENNReal.ofReal (2 * Real.exp (-Real.pi * t ^ 2)) := by
    have hlaw : decryptLaw n m w (roundedGaussian (2 ^ w) α) μ =
        (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))).bind fun s =>
          (PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun B =>
            (PMF.uniformOfFintype (Fin m → Bool)).bind fun x =>
              (PMF.pi fun _ : Fin m => roundedGaussian (2 ^ w) α).map fun e =>
                decrypt s (encryptWithCoins (LWE.publicMatrix B s e) μ x) := by
      simp only [decryptLaw, keyPairLaw, eval_encrypt, PMF.map, pmf_norm]
      pmf_swap
    rw [hlaw]
    refine toOuterMeasure_bind_le _ _ _ fun s =>
      toOuterMeasure_bind_le _ _ _ fun B =>
        toOuterMeasure_bind_le _ _ _ fun x => ?_
    rw [PMF.toOuterMeasure_map_apply]
    exact toOuterMeasure_decrypt_ne_le hw hα ht hmargin B s μ x
  rw [decryptionError]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) henn

/-! ### Lemma 8.2(a) and Corollary 1.4 parameters -/

/-- The number of public-key samples `m = (k * n + 1) * n + 2 * n` of
[AnthropicLattices2026P04], Corollary 1.4, p. 3. -/
@[expose] def sampleCount (k n : ℕ) : ℕ :=
  (k * n + 1) * n + 2 * n

/-- The rounded Gaussian noise rate `α = 1 / (8 * ⌈log₂ n⌉ * √m)` of
[AnthropicLattices2026P04], Corollary 1.4, p. 3, and Lemma 8.2, p. 36. -/
@[expose] noncomputable def noiseRate (k n : ℕ) : ℝ :=
  1 / (8 * (Nat.clog 2 n : ℝ) * Real.sqrt (sampleCount k n))

/-- The growing dimension multiplier `k(n) = ⌊log_{⌈log₂ n⌉}(n^{c₀})⌋` of
[AnthropicLattices2026P04], Corollary 1.4(b), p. 3: the largest integer `k` with
`⌈log₂ n⌉ ^ k ≤ n ^ c₀` for `n ≥ 3`. -/
@[expose] def growingFactor (c₀ n : ℕ) : ℕ :=
  Nat.log (Nat.clog 2 n) (n ^ c₀)

/-- `growingFactor c₀ n ≤ n ^ c₀` unconditionally. -/
theorem growingFactor_le (c₀ n : ℕ) : growingFactor c₀ n ≤ n ^ c₀ :=
  Nat.log_le_self _ _

/-- For `0 < n`, `growingFactor c₀ n` satisfies `⌈log₂ n⌉ ^ k ≤ n ^ c₀`. -/
theorem clog_pow_growingFactor_le {c₀ n : ℕ} (hn : 0 < n) :
    Nat.clog 2 n ^ growingFactor c₀ n ≤ n ^ c₀ :=
  Nat.pow_log_le_self _ (by positivity)

/-- For `3 ≤ n`, `growingFactor c₀ n` is maximal: `n ^ c₀ < ⌈log₂ n⌉ ^ (k + 1)`. -/
theorem lt_clog_pow_growingFactor_succ {c₀ n : ℕ} (hn : 3 ≤ n) :
    n ^ c₀ < Nat.clog 2 n ^ (growingFactor c₀ n + 1) :=
  Nat.lt_pow_succ_log_self ((Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by omega)) _

/-- Step toward Corollary 1.4 of [AnthropicLattices2026P04] (#16720): Lemma 8.2(a) (p. 36) at
power-of-two modulus `q = 2 ^ w`. For `n ≥ 2`, `m ≥ 1`, `4 * m ≤ 2 ^ w` (the source assumes
`8 * m ≤ q`), and `α = 1 / (8 * ⌈log₂ n⌉ * √m)`, decryption fails with probability at most
`2 * exp (-π * ⌈log₂ n⌉²)`. -/
theorem decryptionError_roundedGaussian_le_exp_clog {d m w n : ℕ}
    (hn : 2 ≤ n) (hm : 0 < m) (hq : 4 * m ≤ 2 ^ w) (μ : Bool) :
    decryptionError d m w
        (roundedGaussian (2 ^ w) (1 / (8 * (Nat.clog 2 n : ℝ) * Real.sqrt m))) μ ≤
      2 * Real.exp (-Real.pi * (Nat.clog 2 n : ℝ) ^ 2) := by
  have hw : 0 < w := by
    by_contra h
    have hw0 : w = 0 := by omega
    subst hw0
    omega
  have hclog : (0 : ℝ) < Nat.clog 2 n := Nat.cast_pos.mpr (Nat.clog_pos Nat.one_lt_two hn)
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsqrt : 0 < Real.sqrt m := Real.sqrt_pos.mpr hmR
  have hqR : 4 * (m : ℝ) ≤ (2 ^ w : ℝ) := by exact_mod_cast hq
  refine decryptionError_roundedGaussian_le hw (by positivity) hclog.le ?_ μ
  have hterm : (Nat.clog 2 n : ℝ) *
      (1 / (8 * (Nat.clog 2 n : ℝ) * Real.sqrt m) * (2 ^ w : ℝ) * Real.sqrt m) =
      (2 ^ w : ℝ) / 8 := by
    field_simp
  linarith

/-- `2 * exp (-π * ⌈log₂ n⌉²) ≤ 2 / n ^ ⌊log₂ n⌋`, since `n ^ ⌊log₂ n⌋ ≤ exp (⌈log₂ n⌉²)`. -/
private theorem two_mul_exp_neg_pi_clog_sq_le (n : ℕ) :
    2 * Real.exp (-Real.pi * (Nat.clog 2 n : ℝ) ^ 2) ≤ 2 * ((n : ℝ) ^ Nat.log 2 n)⁻¹ := by
  have hpos : (0 : ℝ) < (n : ℝ) ^ Nat.log 2 n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact pow_pos (Nat.cast_pos.mpr hn) _
  have hn : (n : ℝ) ≤ Real.exp (Nat.clog 2 n) := by
    calc (n : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 n := by exact_mod_cast Nat.le_pow_clog Nat.one_lt_two n
      _ ≤ (Real.exp 1) ^ Nat.clog 2 n :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
      _ = Real.exp (Nat.clog 2 n) := by rw [← Real.exp_natCast_mul, mul_one]
  have hpow : (n : ℝ) ^ Nat.log 2 n ≤ Real.exp ((Nat.clog 2 n : ℝ) ^ 2) := by
    calc (n : ℝ) ^ Nat.log 2 n ≤ (Real.exp (Nat.clog 2 n)) ^ Nat.log 2 n :=
          pow_le_pow_left₀ (Nat.cast_nonneg n) hn _
      _ = Real.exp (Nat.log 2 n * Nat.clog 2 n) := by rw [← Real.exp_natCast_mul]
      _ ≤ Real.exp ((Nat.clog 2 n : ℝ) ^ 2) := Real.exp_le_exp.mpr <| by
          rw [sq]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.log_le_clog 2 n)
            (Nat.cast_nonneg _)
  have hexp : Real.exp (-Real.pi * (Nat.clog 2 n : ℝ) ^ 2) ≤ ((n : ℝ) ^ Nat.log 2 n)⁻¹ := by
    calc Real.exp (-Real.pi * (Nat.clog 2 n : ℝ) ^ 2)
        ≤ Real.exp (-((Nat.clog 2 n : ℝ) ^ 2)) := Real.exp_le_exp.mpr <| by
          nlinarith [Real.pi_gt_three, sq_nonneg (Nat.clog 2 n : ℝ)]
      _ = (Real.exp ((Nat.clog 2 n : ℝ) ^ 2))⁻¹ := Real.exp_neg _
      _ ≤ ((n : ℝ) ^ Nat.log 2 n)⁻¹ := inv_anti₀ hpos hpow
  linarith

/-- Step toward Corollary 1.4 of [AnthropicLattices2026P04] (#16720): the decryption-error bound
`2 * exp (-π * ⌈log₂ n⌉²)` is negligible in `n`, being at most `2 / n ^ ⌊log₂ n⌋`. -/
theorem negligible_two_mul_exp_neg_pi_clog_sq :
    Negligible fun n => Real.toNNReal (2 * Real.exp (-Real.pi * (Nat.clog 2 n : ℝ) ^ 2)) := by
  have : Negligible fun n => 2 * ((n ^ Nat.log 2 n : ℕ) : ℝ≥0)⁻¹ := by
    simpa only [Nat.cast_pow] using (negligible_inv_pow_log Nat.one_lt_two).const_mul 2
  negligible using fun n =>
    (Real.coe_toNNReal _ (by positivity)).trans_le (two_mul_exp_neg_pi_clog_sq_le n)

/-- Step toward Corollary 1.4 of [AnthropicLattices2026P04] (#16720): for every polynomially
bounded multiplier `k(n)`, the Regev scheme with `m = sampleCount (k n) n`, modulus `2 ^ n`, and
rounded Gaussian rate `α = noiseRate (k n) n` eventually errs with probability at most
`2 * exp (-π * ⌈log₂ n⌉²)`. -/
theorem eventually_decryptionError_le_of_poly_bound {k : ℕ → ℕ} (hk : PolynomiallyBounded k) :
    ∀ᶠ n in atTop, ∀ μ : Bool,
      decryptionError (k n * n) (sampleCount (k n) n) n
          (roundedGaussian (2 ^ n) (noiseRate (k n) n)) μ ≤
        2 * Real.exp (-Real.pi * (Nat.clog 2 n : ℝ) ^ 2) := by
  have hpoly : PolynomiallyBounded fun n => 4 * sampleCount (k n) n := by
    unfold sampleCount
    fun_prop
  filter_upwards [hpoly.eventually_lt_two_pow, eventually_ge_atTop 2] with n hq hn2 μ
  have hm : 0 < sampleCount (k n) n := by
    unfold sampleCount
    omega
  exact decryptionError_roundedGaussian_le_exp_clog hn2 hm hq.le μ

/-- Step toward Corollary 1.4 of [AnthropicLattices2026P04] (#16720): for any polynomially bounded
multiplier `k(n)`, the decryption error at the Corollary 1.4 parameters is negligible in `n`. -/
theorem negligible_decryptionError_of_poly_bound {k : ℕ → ℕ} (hk : PolynomiallyBounded k)
    (μ : Bool) :
    Negligible fun n => Real.toNNReal (decryptionError (k n * n) (sampleCount (k n) n) n
      (roundedGaussian (2 ^ n) (noiseRate (k n) n)) μ) := by
  have hne : Negligible fun x =>
      Real.toNNReal (2 * Real.exp (-Real.pi * ((Nat.clog 2 x ^ 2 : ℕ) : ℝ))) := by
    simpa only [Nat.cast_pow] using negligible_two_mul_exp_neg_pi_clog_sq
  have hle : ∀ᶠ n in atTop,
      Real.toNNReal (decryptionError (k n * n) (sampleCount (k n) n) n
        (roundedGaussian (2 ^ n) (noiseRate (k n) n)) μ) ≤
      Real.toNNReal (2 * Real.exp (-Real.pi * (Nat.clog 2 n : ℝ) ^ 2)) :=
    (eventually_decryptionError_le_of_poly_bound hk).mono fun _ h =>
      Real.toNNReal_le_toNNReal (h μ)
  negligible eventually hle

/-- Step toward Corollary 1.4(a) of [AnthropicLattices2026P04] (#16720): the decryption bound for a
fixed multiplier `k`. -/
theorem eventually_decryptionError_fixed (k : ℕ) :
    ∀ᶠ n in atTop, ∀ μ : Bool,
      decryptionError (k * n) (sampleCount k n) n
          (roundedGaussian (2 ^ n) (noiseRate k n)) μ ≤
        2 * Real.exp (-Real.pi * (Nat.clog 2 n : ℝ) ^ 2) :=
  eventually_decryptionError_le_of_poly_bound (PolynomiallyBounded.const k)

/-- Step toward Corollary 1.4(a) of [AnthropicLattices2026P04] (#16720): the decryption error is
negligible for every fixed multiplier `k`. -/
theorem negligible_decryptionError_fixed (k : ℕ) (μ : Bool) :
    Negligible fun n => Real.toNNReal (decryptionError (k * n) (sampleCount k n) n
      (roundedGaussian (2 ^ n) (noiseRate k n)) μ) :=
  negligible_decryptionError_of_poly_bound (PolynomiallyBounded.const k) μ

/-- Step toward Corollary 1.4(b) of [AnthropicLattices2026P04] (#16720): the decryption bound for
the growing multiplier `k(n) = growingFactor c₀ n`. -/
theorem eventually_decryptionError_growing (c₀ : ℕ) :
    ∀ᶠ n in atTop, ∀ μ : Bool,
      decryptionError (growingFactor c₀ n * n) (sampleCount (growingFactor c₀ n) n) n
          (roundedGaussian (2 ^ n) (noiseRate (growingFactor c₀ n) n)) μ ≤
        2 * Real.exp (-Real.pi * (Nat.clog 2 n : ℝ) ^ 2) :=
  eventually_decryptionError_le_of_poly_bound
    ((PolynomiallyBounded.id.pow c₀).mono_of_le (growingFactor_le c₀))

/-- Step toward Corollary 1.4(b) of [AnthropicLattices2026P04] (#16720): the decryption error is
negligible for every `c₀`. -/
theorem negligible_decryptionError_growing (c₀ : ℕ) (μ : Bool) :
    Negligible fun n => Real.toNNReal
      (decryptionError (growingFactor c₀ n * n) (sampleCount (growingFactor c₀ n) n) n
        (roundedGaussian (2 ^ n) (noiseRate (growingFactor c₀ n) n)) μ) :=
  negligible_decryptionError_of_poly_bound
    ((PolynomiallyBounded.id.pow c₀).mono_of_le (growingFactor_le c₀)) μ

/-! ### Single-challenge security on the abstract key law -/

/-- Step toward Corollary 1.4 of [AnthropicLattices2026P04] (#16720): the quantitative
adversary-to-LWE inequality of Lemma 8.2(b) (p. 36). Under `(n κ + 1) * w κ + 2 * κ ≤ m κ`, the
hidden-bit distinguisher `lweDistinguisher` achieves at least half of
`(publicKeyGame advantage - 1 / 2 ^ κ)`. In particular, for `2 ≤ κ` and `1 ≤ p ≤ 2 ^ (κ - 2)`, any
adversary of advantage at least `1 / p` yields `DecisionLWE` advantage at least `1 / (4 * p)`. -/
theorem advantage_publicKeyGame_sub_inv_two_pow_le (n m w : ℕ → ℕ)
    (noise : (κ : ℕ) → PMF (ZMod (2 ^ w κ))) (adversary : Encryption.Adversary) {κ : ℕ}
    (hm : (n κ + 1) * w κ + 2 * κ ≤ m κ) :
    (Game.advantage
        (Encryption.publicKeyGame (LWE.realEnsemble n m w noise κ)
          (fun k => encryptSerialized (n k) (m k) (w k)) adversary false κ)
        (Encryption.publicKeyGame (LWE.realEnsemble n m w noise κ)
          (fun k => encryptSerialized (n k) (m k) (w k)) adversary true κ) : ℝ) -
      1 / (2 : ℝ) ^ κ ≤
      2 * Game.advantage
        (distinguishingGame (LWE.realEnsemble n m w noise κ)
          (lweDistinguisher n m w adversary κ))
        (distinguishingGame (LWE.uniformEnsemble n m w κ)
          (lweDistinguisher n m w adversary κ)) := by
  have h1 := NNReal.coe_le_coe.mpr (advantage_publicKeyGame_realEnsemble_le n m w noise adversary κ)
  have h2 := NNReal.coe_le_coe.mpr (sqrt_pow_two_div_pow_two_le hm)
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat] at h1
  simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, div_pow,
    one_pow] at h2
  rw [hidingError] at h1
  linarith

/-- Step toward Corollary 1.4(a) of [AnthropicLattices2026P04] (#16720): single-challenge security
on the abstract `PMF` key law `Encryption.publicKeyGame` over `LWE.realEnsemble` (not
`Encryption.INDCPA` with a `ProbComp` key generator) at the Corollary 1.4(a) parameters. For a
fixed multiplier `k`, serialized Regev encryption in dimension `k * n` with `sampleCount k n`
samples, modulus `2 ^ n`, and rounded Gaussian errors `roundedGaussian (2 ^ n) (noiseRate k n)` has
negligible `publicKeyGame` advantage under the corresponding `DecisionLWE` assumption. -/
theorem indCPA_publicKeyGame_roundedGaussian_fixed_of_decisionLWE (k : ℕ)
    (hLWE : DecisionLWE (fun n => k * n) (fun n => sampleCount k n) id
      (fun n => roundedGaussian (2 ^ n) (noiseRate k n)))
    (adversary : Encryption.Adversary) (hadversary : adversary.IsPPT) :
    Negligible fun security => Game.advantage
      (Encryption.publicKeyGame
        (LWE.realEnsemble (fun n => k * n) (fun n => sampleCount k n) id
          (fun n => roundedGaussian (2 ^ n) (noiseRate k n)) security)
        (fun n => encryptSerialized (k * n) (sampleCount k n) n) adversary false security)
      (Encryption.publicKeyGame
        (LWE.realEnsemble (fun n => k * n) (fun n => sampleCount k n) id
          (fun n => roundedGaussian (2 ^ n) (noiseRate k n)) security)
        (fun n => encryptSerialized (k * n) (sampleCount k n) n) adversary true security) :=
  indCPA_publicKeyGame_of_decisionLWE (by fun_prop) (by fun_prop [sampleCount])
    (by fun_prop) (Eventually.of_forall fun _ => le_rfl) hLWE adversary hadversary

end Cslib.Crypto.Regev
