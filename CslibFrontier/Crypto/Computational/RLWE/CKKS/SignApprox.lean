/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.Chebyshev
public import CslibFrontier.Foundations.Analysis.CubicSign
public import CslibFrontier.Init

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iterative cubic sign approximation and homomorphic CKKS sign, comparison and ReLU

Evaluates the scalar cubic Newton–Schulz sign iteration `cubicSignStep x = (3 * x - x ^ 3) / 2`
(`CslibFrontier.Foundations.Analysis.CubicSign`) homomorphically in leveled CKKS to build
homomorphic sign, comparison, and ReLU (background: [CheonKimKimSong2017],
[LeeLeeLeeKimNo2021]):

1. **Chebyshev encodings & ReLU approximation** (`signStepCoeffs`, `compStepCoeffs`,
   `chebSum_signStepCoeffs`, `chebSum_compStepCoeffs`, `reluApprox`, `abs_reluApprox_sub_max_le`):
   `cubicSignStep x = (9 / 8) T_1(x) - (1 / 8) T_3(x)` and
   `(1 + cubicSignStep x) / 2 = 1 / 2 + (9 / 16) T_1(x) - (1 / 16) T_3(x)`, evaluated by
   `ckksChebBSGS` with `b = s = 1` at three levels per step. Pairing the two-phase sign bound
   `abs_cubicSignStep_iter_sub_sign_le` with `reluApprox k x = x * (1 + cubicSignStep^[k] x) / 2`
   yields the uniform bound `(1 / 2) * max δ ((2 / 3) * (3 / 4) ^ (2 ^ k₂))` against `max x 0` on
   all of `[-1, 1]`.
2. **Homomorphic sign, comparison and ReLU** (`ckksIterSign`, `ckksCompare`, `ckksRelu`): phase
   and canonical-embedding error bounds from `ckksChebBSGS_phase_and_error_le`,
   `ckksDropLevel_phase_and_error_le`, and `mulRescale_phase_and_error_le_of_validRelinKeys`, and
   decryption error bounds combining the tracked noise with the real-analysis bounds.

## Scope

All bounds are deterministic worst-case canonical-embedding `ℓ_∞` bounds; slot inputs are real and
lie in `[-1, 1]` (for comparison, `|a j - b j| ≤ 1`). `ckksIterSign`, `ckksCompare`, and `ckksRelu`
are kept unexposed (matching `ckksChebBSGS`); the level-dropping helper used by `ckksRelu` is
`private`, while the error bounds `ckksIterSignErr`, `ckksCompareErr`, `dropLevelsErr`, and
`ckksReluErr` are `@[expose]` so ordinary `module` clients can unfold them to evaluate concrete
budgets. The comparison and sign bounds require a gap `δ ≤ |x j|`; ReLU needs no gap. Minimax or
composite-polynomial sign approximations, adaptive step counts, and lazy rescaling are out of
scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.reluApprox`: ReLU approximation `x * (1 + cubicSignStep^[k] x) / 2`.
* `Cslib.Crypto.RLWE.CKKS.signStepCoeffs`, `Cslib.Crypto.RLWE.CKKS.compStepCoeffs`: Chebyshev
  coefficients of `cubicSignStep` and of `(1 + cubicSignStep) / 2`.
* `Cslib.Crypto.RLWE.CKKS.ckksIterSign`, `Cslib.Crypto.RLWE.CKKS.ckksIterSignErr`: `k` homomorphic
  sign steps from level `ℓ + 3 * k` to level `ℓ`, and the tracked error bound.
* `Cslib.Crypto.RLWE.CKKS.ckksCompare`, `Cslib.Crypto.RLWE.CKKS.ckksCompareErr`: homomorphic
  comparison indicator of `ct_a - ct_b` from level `ℓ + 3 * (k + 1)` to level `ℓ`, and its error
  bound.
* `Cslib.Crypto.RLWE.CKKS.dropLevelsErr`, `Cslib.Crypto.RLWE.CKKS.ckksRelu`,
  `Cslib.Crypto.RLWE.CKKS.ckksReluErr`: multi-level drop error bound, homomorphic ReLU from level
  `ℓ + 1 + 3 * (k + 1)` to level `ℓ`, and its tracked error bound.

## Main results

* `Cslib.Crypto.RLWE.CKKS.chebSum_signStepCoeffs`,
  `Cslib.Crypto.RLWE.CKKS.chebSum_compStepCoeffs`: exact Chebyshev evaluations of `cubicSignStep`
  and `(1 + cubicSignStep) / 2`.
* `Cslib.Crypto.RLWE.CKKS.abs_reluApprox_sub_max_le`: uniform ReLU bound on `[-1, 1]`.
* `Cslib.Crypto.RLWE.CKKS.ckksIterSign_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.ckksCompare_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.ckksRelu_phase_and_error_le`: phase and canonical-embedding error bounds.
* `Cslib.Crypto.RLWE.CKKS.decrypt_ckksIterSign_error_le`,
  `Cslib.Crypto.RLWE.CKKS.decrypt_ckksCompare_error_le`,
  `Cslib.Crypto.RLWE.CKKS.decrypt_ckksRelu_error_le`: decryption error bounds against the sign,
  the comparison bit, and `max x 0` under a no-wrap-around budget.

## References

Background references only.

* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], Advances in Cryptology – ASIACRYPT 2017, LNCS 10624, pp. 409–437,
  Springer, 2017 (background on leveled approximate CKKS arithmetic and rescaling).
* [J.-W. Lee, E. Lee, Y. Lee, Y.-S. Kim, and J.-S. No, *High-Precision Bootstrapping of RNS-CKKS
  Homomorphic Encryption Using Optimal Minimax Polynomial Approximation and Inverse Sine
  Function*][LeeLeeLeeKimNo2021], Advances in Cryptology – EUROCRYPT 2021, LNCS, pp. 618–647,
  Springer, 2021 (background on polynomial approximation of non-polynomial functions in CKKS).
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto.RLWE Cslib.ForMathlib Cslib.ForMathlib.Polynomial.Chebyshev
open Polynomial Polynomial.Chebyshev

/-! ### Chebyshev encodings and ReLU approximation -/

/-- ReLU approximation `x * (1 + cubicSignStep^[k] x) / 2`. -/
@[expose] noncomputable def reluApprox (k : ℕ) (x : ℝ) : ℝ := x * ((1 + cubicSignStep^[k] x) / 2)

/-- Chebyshev coefficients of `cubicSignStep`: `(9 / 8) T_1 - (1 / 8) T_3`. -/
@[expose] noncomputable def signStepCoeffs : Fin (2 ^ (1 + 1)) → ℝ := ![0, 9 / 8, 0, -(1 / 8)]

/-- Chebyshev coefficients of `(1 + cubicSignStep x) / 2`:
`1 / 2 + (9 / 16) T_1 - (1 / 16) T_3`. -/
@[expose] noncomputable def compStepCoeffs : Fin (2 ^ (1 + 1)) → ℝ :=
  ![1 / 2, 9 / 16, 0, -(1 / 16)]

/-- The Chebyshev expansion `signStepCoeffs` evaluates to `cubicSignStep`. -/
theorem chebSum_signStepCoeffs (x : ℝ) : chebSum signStepCoeffs x = cubicSignStep x := by
  simp only [chebSum, signStepCoeffs, cubicSignStep, Nat.reduceAdd, Nat.reducePow,
    Fin.sum_univ_four]
  norm_num [eval_T_three, T_two]
  ring

/-- The Chebyshev expansion `compStepCoeffs` evaluates to `(1 + cubicSignStep x) / 2`. -/
theorem chebSum_compStepCoeffs (x : ℝ) :
    chebSum compStepCoeffs x = (1 + cubicSignStep x) / 2 := by
  simp only [chebSum, compStepCoeffs, cubicSignStep, Nat.reduceAdd, Nat.reducePow,
    Fin.sum_univ_four]
  norm_num [eval_T_three, T_two]
  ring

private theorem abs_one_add_cubicSignStep_iter_div_two_le (k : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    |(1 + cubicSignStep^[k] x) / 2| ≤ 1 := by
  have h := abs_le.mp (abs_cubicSignStep_iter_le_one k hx)
  rw [abs_le]
  constructor <;> linarith

/-- Uniform ReLU bound on all of `[-1, 1]` (including `x = 0`): for `1 / 2 ≤ (11 / 8) ^ k₁ * δ`
(so `0 < δ`), `reluApprox (k₁ + k₂) x` is within
`(1 / 2) * max δ ((2 / 3) * (3 / 4) ^ (2 ^ k₂))` of `max x 0`. -/
theorem abs_reluApprox_sub_max_le {k₁ k₂ : ℕ} {δ x : ℝ}
    (hk₁ : 1 / 2 ≤ (11 / 8 : ℝ) ^ k₁ * δ) (hx : |x| ≤ 1) :
    |reluApprox (k₁ + k₂) x - max x 0| ≤ (1 / 2) * max δ ((2 / 3) * (3 / 4) ^ (2 ^ k₂)) := by
  have hmax := le_max_left δ ((2 / 3) * (3 / 4) ^ (2 ^ k₂))
  have hmax' := le_max_right δ ((2 / 3) * (3 / 4) ^ (2 ^ k₂))
  rcases le_or_gt δ |x| with hbig | hsmall
  · have h := abs_cubicSignStep_iter_sub_sign_le (k₂ := k₂) hk₁ hbig hx
    have heq : reluApprox (k₁ + k₂) x - max x 0 =
        x * (cubicSignStep^[k₁ + k₂] x - (if 0 < x then 1 else -1)) / 2 := by
      rcases lt_or_ge 0 x with hp | hn
      · rw [ite_eq_left hp, max_eq_left hp.le, reluApprox]
        ring
      · rw [ite_eq_right (not_lt.mpr hn), max_eq_right hn, reluApprox]
        ring
    rw [heq, abs_div, abs_mul, abs_two]
    nlinarith [abs_nonneg x,
      abs_nonneg (cubicSignStep^[k₁ + k₂] x - (if 0 < x then 1 else -1))]
  · rcases le_total 0 x with hp | hn
    · obtain ⟨hs0, hs1⟩ := cubicSignStep_iter_mem_Icc (k₁ + k₂) hp (le_of_abs_le hx)
      rw [max_eq_left hp, reluApprox, abs_le]
      rw [abs_of_nonneg hp] at hsmall
      constructor <;> nlinarith
    · obtain ⟨hs0, hs1⟩ := cubicSignStep_iter_mem_Icc (k₁ + k₂) (neg_nonneg.2 hn)
        (by linarith [neg_abs_le x])
      rw [cubicSignStep_iter_neg] at hs0 hs1
      rw [max_eq_right hn, reluApprox, abs_le]
      rw [abs_of_nonpos hn] at hsmall
      constructor <;> nlinarith

/-! ### Homomorphic sign, comparison and ReLU -/

private theorem phase_cast_level {m ℓ₁ ℓ₂ : ℕ} (P : LeveledParams m) (s_key : Negacyclic ℤ (2 ^ m))
    (h : ℓ₁ = ℓ₂) (ct : Ciphertext (2 ^ m) (P.q ℓ₁)) (v : Negacyclic ℤ (2 ^ m))
    (t : Fin (2 ^ m / 2) → ℝ) {E : ℝ}
    (hph : ct.phase (castPoly (q := P.q ℓ₁) s_key) = castPoly (q := P.q ℓ₁) v)
    (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v j - (P.Δ ℓ₁ : ℂ) * (t j : ℂ)‖ ≤ E) :
    (congrArg P.q h ▸ ct).phase (castPoly (q := P.q ℓ₂) s_key) = castPoly (q := P.q ℓ₂) v ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v j - (P.Δ ℓ₂ : ℂ) * (t j : ℂ)‖ ≤ E := by
  subst h
  exact ⟨hph, hE⟩

/-- Decryption of a level-`ℓ` ciphertext whose phase approximates `P.Δ ℓ * t` with `|t| ≤ 1`. -/
private theorem norm_decrypt_sub_le {m ℓ : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m)) (ct : Ciphertext (2 ^ m) (P.q ℓ)) (v : Negacyclic ℤ (2 ^ m))
    (t : Fin (2 ^ m / 2) → ℝ) {E : ℝ}
    (hph : ct.phase (castPoly (q := P.q ℓ) s_key) = castPoly (q := P.q ℓ) v) (ht : ∀ j, |t j| ≤ 1)
    (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v j - (P.Δ ℓ : ℂ) * (t j : ℂ)‖ ≤ E)
    (hnowrap : P.Δ ℓ + E < (P.q ℓ : ℝ) / 2) (j : Fin (2 ^ m / 2)) :
    ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key) ct j - (t j : ℂ)‖ ≤
      E / P.Δ ℓ := by
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (n := m) fun hm0 => (hm0 ▸ j : Fin (2 ^ 0 / 2)).elim0
  refine decrypt_approx_error_le (pow_ne_zero m two_ne_zero) (P.Δ_pos ℓ) (castPoly s_key) ct v
    (fun j' => (t j' : ℂ)) hph (fun i => ?_) hE j
  have h := abs_coeffs_int_le_of_approx hm (P.Δ_pos ℓ).le v (fun j' => (t j' : ℂ)) (M := 1)
    (fun j' => by simpa only [Complex.norm_real, Real.norm_eq_abs] using ht j') hE i
  rw [mul_one] at h
  exact h.trans_lt hnowrap

/-- `k` homomorphic steps of the cubic sign iteration, each a `ckksChebBSGS` evaluation of
`signStepCoeffs` consuming three levels (from level `ℓ + 3 * k` to level `ℓ`). -/
noncomputable def ckksIterSign {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) :
    (k ℓ : ℕ) → Ciphertext (2 ^ m) (P.q (ℓ + 3 * k)) → Ciphertext (2 ^ m) (P.q ℓ)
  | 0, _, ct => ct
  | k + 1, ℓ, ct => ckksIterSign P rlk k ℓ (ckksChebBSGS P rlk 1 1 (ℓ + 3 * k) signStepCoeffs ct)

/-- Canonical-embedding error bound tracked along `ckksIterSign` from input error `E`. -/
@[expose] noncomputable def ckksIterSignErr {m : ℕ} (P : LeveledParams m) : ℕ → ℕ → ℝ → ℝ
  | 0, _, E => E
  | k + 1, ℓ, E => ckksIterSignErr P k ℓ (ckksChebBSGSErr P 1 1 (ℓ + 3 * k) E signStepCoeffs)

/-- Phase and error bound for `ckksIterSign`: for slot inputs `x` in `[-1, 1]` with input error at
most `E_in`, the output phase approximates `P.Δ ℓ * cubicSignStep^[k] x` within
`ckksIterSignErr P k ℓ E_in`. The relinearization keys are only used when `k ≠ 0`. -/
theorem ckksIterSign_phase_and_error_le {m : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m)) (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (k ℓ : ℕ) (hrlk : k ≠ 0 → P.ValidRelinKeys s_key rlk)
    (ct : Ciphertext (2 ^ m) (P.q (ℓ + 3 * k))) (v_in : Negacyclic ℤ (2 ^ m))
    (x : Fin (2 ^ m / 2) → ℝ) {E_in : ℝ}
    (hph : ct.phase (castPoly (q := P.q (ℓ + 3 * k)) s_key) =
      castPoly (q := P.q (ℓ + 3 * k)) v_in)
    (hx : ∀ j, |x j| ≤ 1)
    (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_in j -
      (P.Δ (ℓ + 3 * k) : ℂ) * (x j : ℂ)‖ ≤ E_in) :
    ∃ v_out : Negacyclic ℤ (2 ^ m),
      (ckksIterSign P rlk k ℓ ct).phase (castPoly (q := P.q ℓ) s_key) =
        castPoly (q := P.q ℓ) v_out ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_out j -
        (P.Δ ℓ : ℂ) * (cubicSignStep^[k] (x j) : ℂ)‖ ≤ ckksIterSignErr P k ℓ E_in := by
  induction k generalizing x E_in v_in with
  | zero => exact ⟨v_in, hph, hE⟩
  | succ k ih =>
    obtain ⟨v₁, hp₁, he₁⟩ := ckksChebBSGS_phase_and_error_le (ℓ := ℓ + 3 * k) (b := 1) (s := 1)
      P s_key rlk (hrlk k.succ_ne_zero) signStepCoeffs ct v_in x hph hx hE
    obtain ⟨v₂, hp₂, he₂⟩ := ih (fun _ => hrlk k.succ_ne_zero) _ v₁ (fun j => cubicSignStep (x j))
      hp₁ (fun j => abs_cubicSignStep_le_one (hx j))
      (fun j => by simpa only [chebSum_signStepCoeffs] using he₁ j)
    refine ⟨v₂, by simpa only [ckksIterSign] using hp₂, fun j => ?_⟩
    simpa only [ckksIterSignErr, Function.iterate_succ_apply] using he₂ j

private theorem norm_ofReal_sub_le_of_abs {a b ε : ℝ} (h : |a - b| ≤ ε) :
    ‖(a : ℂ) - (b : ℂ)‖ ≤ ε := by
  rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- Decrypted homomorphic sign: under the no-wrap budget `P.Δ ℓ + ckksIterSignErr < q_ℓ / 2`, for a
slot with `δ ≤ |x j|` and `1 / 2 ≤ (11 / 8) ^ k₁ * δ` (so `0 < δ`), the decrypted output of
`k₁ + k₂` homomorphic steps is within `ckksIterSignErr / P.Δ ℓ + (2 / 3) * (3 / 4) ^ (2 ^ k₂)` of
the sign of `x j`. -/
theorem decrypt_ckksIterSign_error_le {m : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m)) (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (k₁ k₂ ℓ : ℕ) (hrlk : k₁ + k₂ ≠ 0 → P.ValidRelinKeys s_key rlk)
    (ct : Ciphertext (2 ^ m) (P.q (ℓ + 3 * (k₁ + k₂)))) (v_in : Negacyclic ℤ (2 ^ m))
    (x : Fin (2 ^ m / 2) → ℝ) {E_in δ : ℝ}
    (hph : ct.phase (castPoly (q := P.q (ℓ + 3 * (k₁ + k₂))) s_key) =
      castPoly (q := P.q (ℓ + 3 * (k₁ + k₂))) v_in)
    (hx : ∀ j, |x j| ≤ 1)
    (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_in j -
      (P.Δ (ℓ + 3 * (k₁ + k₂)) : ℂ) * (x j : ℂ)‖ ≤ E_in)
    (hnowrap : P.Δ ℓ + ckksIterSignErr P (k₁ + k₂) ℓ E_in < (P.q ℓ : ℝ) / 2)
    (hk₁ : 1 / 2 ≤ (11 / 8 : ℝ) ^ k₁ * δ) (j : Fin (2 ^ m / 2)) (hxj : δ ≤ |x j|) :
    ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        (ckksIterSign P rlk (k₁ + k₂) ℓ ct) j - ((if 0 < x j then 1 else -1 : ℝ) : ℂ)‖ ≤
      ckksIterSignErr P (k₁ + k₂) ℓ E_in / P.Δ ℓ + (2 / 3) * (3 / 4) ^ (2 ^ k₂) := by
  obtain ⟨v_out, hp, he⟩ :=
    ckksIterSign_phase_and_error_le P s_key rlk (k₁ + k₂) ℓ hrlk ct v_in x hph hx hE
  have h₁ := norm_decrypt_sub_le P s_key _ v_out (fun j => cubicSignStep^[k₁ + k₂] (x j)) hp
    (fun j => abs_cubicSignStep_iter_le_one _ (hx j)) he hnowrap j
  have h₂ :=
    norm_ofReal_sub_le_of_abs (abs_cubicSignStep_iter_sub_sign_le (k₂ := k₂) hk₁ hxj (hx j))
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ h₂)

/-- Homomorphic comparison: `k` steps of `signStepCoeffs` followed by one step of
`compStepCoeffs` on `ct_a - ct_b`, from level `ℓ + 3 * (k + 1)` to level `ℓ`. -/
noncomputable def ckksCompare {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) (k ℓ : ℕ)
    (ct_a ct_b : Ciphertext (2 ^ m) (P.q (ℓ + 3 * (k + 1)))) : Ciphertext (2 ^ m) (P.q ℓ) :=
  ckksChebBSGS P rlk 1 1 ℓ compStepCoeffs (ckksIterSign P rlk k (ℓ + 3)
    (congrArg P.q (show ℓ + 3 * (k + 1) = ℓ + 3 + 3 * k by ring) ▸ (ct_a - ct_b)))

/-- Canonical-embedding error bound tracked along `ckksCompare` from input error `E`. -/
@[expose] noncomputable def ckksCompareErr {m : ℕ} (P : LeveledParams m) (k ℓ : ℕ) (E : ℝ) : ℝ :=
  ckksChebBSGSErr P 1 1 ℓ (ckksIterSignErr P k (ℓ + 3) E) compStepCoeffs

/-- Phase and error bound for `ckksCompare`: for slot inputs `a, b` with `|a j - b j| ≤ 1` and input
errors at most `E_a, E_b`, the output phase approximates
`P.Δ ℓ * (1 + cubicSignStep^[k + 1] (a - b)) / 2` within `ckksCompareErr P k ℓ (E_a + E_b)`. -/
theorem ckksCompare_phase_and_error_le {m : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m)) (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (k ℓ : ℕ) (hrlk : P.ValidRelinKeys s_key rlk)
    (ct_a ct_b : Ciphertext (2 ^ m) (P.q (ℓ + 3 * (k + 1)))) (v_a v_b : Negacyclic ℤ (2 ^ m))
    (a b : Fin (2 ^ m / 2) → ℝ) {E_a E_b : ℝ}
    (hph_a : ct_a.phase (castPoly (q := P.q (ℓ + 3 * (k + 1))) s_key) =
      castPoly (q := P.q (ℓ + 3 * (k + 1))) v_a)
    (hph_b : ct_b.phase (castPoly (q := P.q (ℓ + 3 * (k + 1))) s_key) =
      castPoly (q := P.q (ℓ + 3 * (k + 1))) v_b)
    (hab : ∀ j, |a j - b j| ≤ 1)
    (hE_a : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_a j -
      (P.Δ (ℓ + 3 * (k + 1)) : ℂ) * (a j : ℂ)‖ ≤ E_a)
    (hE_b : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_b j -
      (P.Δ (ℓ + 3 * (k + 1)) : ℂ) * (b j : ℂ)‖ ≤ E_b) :
    ∃ v_out : Negacyclic ℤ (2 ^ m),
      (ckksCompare P rlk k ℓ ct_a ct_b).phase (castPoly (q := P.q ℓ) s_key) =
        castPoly (q := P.q ℓ) v_out ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_out j -
        (P.Δ ℓ : ℂ) * (((1 + cubicSignStep^[k + 1] (a j - b j)) / 2 : ℝ) : ℂ)‖ ≤
          ckksCompareErr P k ℓ (E_a + E_b) := by
  have hsub : (ct_a - ct_b).phase (castPoly (q := P.q (ℓ + 3 * (k + 1))) s_key) =
      castPoly (q := P.q (ℓ + 3 * (k + 1))) (v_a - v_b) := by
    rw [Ciphertext.phase_sub, hph_a, hph_b, map_sub]
  have hEd (j : Fin (2 ^ m / 2)) : ‖embedInt (pow_ne_zero m two_ne_zero) (v_a - v_b) j -
      (P.Δ (ℓ + 3 * (k + 1)) : ℂ) * ((a j - b j : ℝ) : ℂ)‖ ≤ E_a + E_b := by
    rw [map_sub, Pi.sub_apply, Complex.ofReal_sub, mul_sub, sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (add_le_add (hE_a j) (hE_b j))
  obtain ⟨hp₁, he₁⟩ := phase_cast_level P s_key (show ℓ + 3 * (k + 1) = ℓ + 3 + 3 * k by ring)
    _ _ (fun j => a j - b j) hsub hEd
  obtain ⟨v₂, hp₂, he₂⟩ := ckksIterSign_phase_and_error_le P s_key rlk k (ℓ + 3) (fun _ => hrlk)
    _ _ (fun j => a j - b j) hp₁ hab he₁
  obtain ⟨v₃, hp₃, he₃⟩ := ckksChebBSGS_phase_and_error_le (ℓ := ℓ) (b := 1) (s := 1) P s_key rlk
    hrlk compStepCoeffs _ v₂ _ hp₂ (fun j => abs_cubicSignStep_iter_le_one k (hab j)) he₂
  refine ⟨v₃, hp₃, fun j => ?_⟩
  have h := he₃ j
  rwa [chebSum_compStepCoeffs, ← Function.iterate_succ_apply' cubicSignStep k] at h

/-- Decrypted homomorphic comparison: under the no-wrap budget `P.Δ ℓ + ckksCompareErr < q_ℓ / 2`,
for a slot with `δ ≤ |a j - b j|` and `1 / 2 ≤ (11 / 8) ^ k₁ * δ` (so `0 < δ`), the decrypted
output of `ckksCompare` (`k₁ + k₂` sign steps followed by one `compStepCoeffs` step, for
`k₁ + k₂ + 1` cubic steps total) is within
`ckksCompareErr / P.Δ ℓ + (1 / 3) * (3 / 4) ^ (2 ^ (k₂ + 1))` of `1` if `b j < a j` and of `0`
otherwise. -/
theorem decrypt_ckksCompare_error_le {m : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m)) (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (k₁ k₂ ℓ : ℕ) (hrlk : P.ValidRelinKeys s_key rlk)
    (ct_a ct_b : Ciphertext (2 ^ m) (P.q (ℓ + 3 * (k₁ + k₂ + 1))))
    (v_a v_b : Negacyclic ℤ (2 ^ m)) (a b : Fin (2 ^ m / 2) → ℝ) {E_a E_b δ : ℝ}
    (hph_a : ct_a.phase (castPoly (q := P.q (ℓ + 3 * (k₁ + k₂ + 1))) s_key) =
      castPoly (q := P.q (ℓ + 3 * (k₁ + k₂ + 1))) v_a)
    (hph_b : ct_b.phase (castPoly (q := P.q (ℓ + 3 * (k₁ + k₂ + 1))) s_key) =
      castPoly (q := P.q (ℓ + 3 * (k₁ + k₂ + 1))) v_b)
    (hab : ∀ j, |a j - b j| ≤ 1)
    (hE_a : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_a j -
      (P.Δ (ℓ + 3 * (k₁ + k₂ + 1)) : ℂ) * (a j : ℂ)‖ ≤ E_a)
    (hE_b : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_b j -
      (P.Δ (ℓ + 3 * (k₁ + k₂ + 1)) : ℂ) * (b j : ℂ)‖ ≤ E_b)
    (hnowrap : P.Δ ℓ + ckksCompareErr P (k₁ + k₂) ℓ (E_a + E_b) < (P.q ℓ : ℝ) / 2)
    (hk₁ : 1 / 2 ≤ (11 / 8 : ℝ) ^ k₁ * δ) (j : Fin (2 ^ m / 2)) (hj : δ ≤ |a j - b j|) :
    ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        (ckksCompare P rlk (k₁ + k₂) ℓ ct_a ct_b) j - ((if b j < a j then 1 else 0 : ℝ) : ℂ)‖ ≤
      ckksCompareErr P (k₁ + k₂) ℓ (E_a + E_b) / P.Δ ℓ + (1 / 3) * (3 / 4) ^ (2 ^ (k₂ + 1)) := by
  obtain ⟨v_out, hp, he⟩ := ckksCompare_phase_and_error_le P s_key rlk (k₁ + k₂) ℓ hrlk ct_a ct_b
    v_a v_b a b hph_a hph_b hab hE_a hE_b
  have h₁ := norm_decrypt_sub_le P s_key _ v_out _ hp
    (fun j' => abs_one_add_cubicSignStep_iter_div_two_le _ (hab j')) he hnowrap j
  have hs := abs_cubicSignStep_iter_sub_sign_le (k₂ := k₂ + 1) hk₁ hj (hab j)
  rw [← add_assoc] at hs
  have h₂ : |(1 + cubicSignStep^[k₁ + k₂ + 1] (a j - b j)) / 2 - (if b j < a j then 1 else 0)| ≤
      (1 / 3) * (3 / 4) ^ (2 ^ (k₂ + 1)) := by
    by_cases hlt : b j < a j
    · rw [ite_eq_left (sub_pos.2 hlt)] at hs
      rw [ite_eq_left hlt, abs_le] at *
      constructor <;> linarith [hs.1, hs.2]
    · rw [ite_eq_right (by linarith : ¬ 0 < a j - b j)] at hs
      rw [ite_eq_right hlt, abs_le] at *
      constructor <;> linarith [hs.1, hs.2]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add h₁ (norm_ofReal_sub_le_of_abs h₂))

/-- Drop `r` levels with `ckksDropLevel`, from level `ℓ + r` to level `ℓ`. -/
private noncomputable def ckksDropLevels {m : ℕ} (P : LeveledParams m) :
    (r ℓ : ℕ) → Ciphertext (2 ^ m) (P.q (ℓ + r)) → Ciphertext (2 ^ m) (P.q ℓ)
  | 0, _, ct => ct
  | r + 1, ℓ, ct => ckksDropLevels P r ℓ (ckksDropLevel P (ℓ + r) ct)

/-- Canonical-embedding error bound after dropping `r` levels from input error `E`, for slot values
in `[-1, 1]`. -/
@[expose] noncomputable def dropLevelsErr {m : ℕ} (P : LeveledParams m) : ℕ → ℕ → ℝ → ℝ
  | 0, _, E => E
  | r + 1, ℓ, E => dropLevelsErr P r ℓ (dropErr P (ℓ + r) 1 E)

private theorem ckksDropLevels_phase_and_error_le {m : ℕ} (P : LeveledParams m)
    {s_key : Negacyclic ℤ (2 ^ m)} (hs : ∀ i, |s_key.coeffs i| ≤ P.secretBound) (r ℓ : ℕ)
    (ct : Ciphertext (2 ^ m) (P.q (ℓ + r))) (v : Negacyclic ℤ (2 ^ m))
    (x : Fin (2 ^ m / 2) → ℝ) {E : ℝ} (hx : ∀ j, |x j| ≤ 1)
    (hph : ct.phase (castPoly (q := P.q (ℓ + r)) s_key) = castPoly (q := P.q (ℓ + r)) v)
    (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v j - (P.Δ (ℓ + r) : ℂ) * (x j : ℂ)‖ ≤ E) :
    ∃ v' : Negacyclic ℤ (2 ^ m),
      (ckksDropLevels P r ℓ ct).phase (castPoly (q := P.q ℓ) s_key) = castPoly (q := P.q ℓ) v' ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v' j - (P.Δ ℓ : ℂ) * (x j : ℂ)‖ ≤
        dropLevelsErr P r ℓ E := by
  induction r generalizing E v with
  | zero => exact ⟨v, hph, hE⟩
  | succ r ih =>
    obtain ⟨v₁, hp₁, he₁⟩ := ckksDropLevel_phase_and_error_le P hs ct v x hx hph hE
    obtain ⟨v₂, hp₂, he₂⟩ := ih _ v₁ hp₁ he₁
    refine ⟨v₂, ?_, fun j => ?_⟩
    · change (ckksDropLevels P r ℓ (ckksDropLevel P (ℓ + r) ct)).phase _ = _
      exact hp₂
    · change _ ≤ dropLevelsErr P r ℓ (dropErr P (ℓ + r) 1 E)
      exact he₂ j

/-- Homomorphic ReLU on `[-1, 1]`: the indicator `(1 + cubicSignStep^[k + 1] x) / 2` computed by
`ckksCompare` against the zero ciphertext, multiplied (with relinearization and rescaling) by the
input dropped to the same level; from level `ℓ + 1 + 3 * (k + 1)` to level `ℓ`. -/
noncomputable def ckksRelu {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) (k ℓ : ℕ)
    (ct : Ciphertext (2 ^ m) (P.q (ℓ + 1 + 3 * (k + 1)))) : Ciphertext (2 ^ m) (P.q ℓ) :=
  mulRescale P rlk ℓ (ckksDropLevels P (3 * (k + 1)) (ℓ + 1) ct) (ckksCompare P rlk k (ℓ + 1) ct 0)

/-- Canonical-embedding error bound tracked along `ckksRelu` from input error `E`. -/
@[expose] noncomputable def ckksReluErr {m : ℕ} (P : LeveledParams m) (k ℓ : ℕ) (E : ℝ) : ℝ :=
  mulRescaleErr P ℓ 1 1 (dropLevelsErr P (3 * (k + 1)) (ℓ + 1) E) (ckksCompareErr P k (ℓ + 1) E)

/-- Phase and error bound for `ckksRelu`: for slot inputs `x` in `[-1, 1]` with input error at most
`E_in`, the output phase approximates `P.Δ ℓ * reluApprox (k + 1) x` within
`ckksReluErr P k ℓ E_in`. -/
theorem ckksRelu_phase_and_error_le {m : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m)) (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (k ℓ : ℕ) (hrlk : P.ValidRelinKeys s_key rlk)
    (ct : Ciphertext (2 ^ m) (P.q (ℓ + 1 + 3 * (k + 1)))) (v_in : Negacyclic ℤ (2 ^ m))
    (x : Fin (2 ^ m / 2) → ℝ) {E_in : ℝ}
    (hph : ct.phase (castPoly (q := P.q (ℓ + 1 + 3 * (k + 1))) s_key) =
      castPoly (q := P.q (ℓ + 1 + 3 * (k + 1))) v_in)
    (hx : ∀ j, |x j| ≤ 1)
    (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_in j -
      (P.Δ (ℓ + 1 + 3 * (k + 1)) : ℂ) * (x j : ℂ)‖ ≤ E_in) :
    ∃ v_out : Negacyclic ℤ (2 ^ m),
      (ckksRelu P rlk k ℓ ct).phase (castPoly (q := P.q ℓ) s_key) = castPoly (q := P.q ℓ) v_out ∧
      ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_out j -
        (P.Δ ℓ : ℂ) * (reluApprox (k + 1) (x j) : ℂ)‖ ≤ ckksReluErr P k ℓ E_in := by
  obtain ⟨v₁, hp₁, he₁⟩ := ckksDropLevels_phase_and_error_le P hrlk.secret_le (3 * (k + 1))
    (ℓ + 1) ct v_in x hx hph hE
  obtain ⟨v₂, hp₂, he₂⟩ := ckksCompare_phase_and_error_le (E_b := 0) P s_key rlk k (ℓ + 1) hrlk
    ct 0 v_in 0 x (fun _ => 0) hph (by simp) (fun j => by simpa using hx j) hE (fun j => by simp)
  obtain ⟨v', hp', he'⟩ := mulRescale_phase_and_error_le_of_validRelinKeys P hrlk _ _ v₁ v₂
    (fun j => (x j : ℂ)) (fun j => (((1 + cubicSignStep^[k + 1] (x j - 0)) / 2 : ℝ) : ℂ))
    (fun j => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hx j)
    (fun j => by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using
        abs_one_add_cubicSignStep_iter_div_two_le (k + 1) (by simpa using hx j))
    hp₁ hp₂ he₁ (fun j => by simpa only [add_zero] using he₂ j)
  refine ⟨v', hp', fun j => ?_⟩
  simpa only [ckksReluErr, reluApprox, Complex.ofReal_mul, sub_zero] using he' j

/-- Decrypted homomorphic ReLU on all of `[-1, 1]`: under the no-wrap budget
`P.Δ ℓ + ckksReluErr < q_ℓ / 2`, for `1 / 2 ≤ (11 / 8) ^ k₁ * δ` (so `0 < δ`), the decrypted
output of `ckksRelu` (`k₁ + k₂` sign steps followed by one `compStepCoeffs` step, for
`k₁ + k₂ + 1` cubic steps total) is within
`ckksReluErr / P.Δ ℓ + (1 / 2) * max δ ((2 / 3) * (3 / 4) ^ (2 ^ (k₂ + 1)))` of `max (x j) 0` in
every slot, including `x j = 0`. -/
theorem decrypt_ckksRelu_error_le {m : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m)) (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (k₁ k₂ ℓ : ℕ) (hrlk : P.ValidRelinKeys s_key rlk)
    (ct : Ciphertext (2 ^ m) (P.q (ℓ + 1 + 3 * (k₁ + k₂ + 1)))) (v_in : Negacyclic ℤ (2 ^ m))
    (x : Fin (2 ^ m / 2) → ℝ) {E_in δ : ℝ}
    (hph : ct.phase (castPoly (q := P.q (ℓ + 1 + 3 * (k₁ + k₂ + 1))) s_key) =
      castPoly (q := P.q (ℓ + 1 + 3 * (k₁ + k₂ + 1))) v_in)
    (hx : ∀ j, |x j| ≤ 1)
    (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) v_in j -
      (P.Δ (ℓ + 1 + 3 * (k₁ + k₂ + 1)) : ℂ) * (x j : ℂ)‖ ≤ E_in)
    (hnowrap : P.Δ ℓ + ckksReluErr P (k₁ + k₂) ℓ E_in < (P.q ℓ : ℝ) / 2)
    (hk₁ : 1 / 2 ≤ (11 / 8 : ℝ) ^ k₁ * δ) (j : Fin (2 ^ m / 2)) :
    ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        (ckksRelu P rlk (k₁ + k₂) ℓ ct) j - ((max (x j) 0 : ℝ) : ℂ)‖ ≤
      ckksReluErr P (k₁ + k₂) ℓ E_in / P.Δ ℓ +
        (1 / 2) * max δ ((2 / 3) * (3 / 4) ^ (2 ^ (k₂ + 1))) := by
  obtain ⟨v_out, hp, he⟩ :=
    ckksRelu_phase_and_error_le P s_key rlk (k₁ + k₂) ℓ hrlk ct v_in x hph hx hE
  have hu (j' : Fin (2 ^ m / 2)) : |reluApprox (k₁ + k₂ + 1) (x j')| ≤ 1 := by
    have hy := abs_one_add_cubicSignStep_iter_div_two_le (k₁ + k₂ + 1) (hx j')
    rw [reluApprox, abs_mul]
    nlinarith [abs_nonneg (x j'), abs_nonneg ((1 + cubicSignStep^[k₁ + k₂ + 1] (x j')) / 2), hx j']
  have h₁ := norm_decrypt_sub_le P s_key _ v_out _ hp hu he hnowrap j
  have h₂ := abs_reluApprox_sub_max_le (k₂ := k₂ + 1) hk₁ (hx j)
  rw [← add_assoc] at h₂
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add h₁ (norm_ofReal_sub_le_of_abs h₂))

/-! ### Witnesses -/

private noncomputable def sgnParams : LeveledParams 2 where
  q k := 2 ^ (32 + 30 * k)
  q_pos _ := by positivity
  Δ _ := (2 : ℝ) ^ 30
  Δ_pos _ := by positivity
  scale_step k := by
    push_cast
    rw [show 32 + 30 * (k + 1) = 32 + 30 * k + 30 by ring, pow_add]
    field_simp
    ring
  b := 16
  ksLen k := 2 + 2 * k
  q_le_gadget k := Nat.pow_le_pow_right (by decide) (by omega)
  kskBound := 1
  secretBound := 1
  freshBound := 6

private noncomputable def sgnKey : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![1, -1, 0, 1]

private noncomputable def sgnNoise : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![0, 1, 0, -1]

private noncomputable def sgnNoise₂ : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![-1, 0, 1, 1]

private theorem abs_sgnNoise_le : ∀ i, |sgnNoise.coeffs i| ≤ 1 := fun i => by
  fin_cases i <;> decide

private theorem abs_sgnNoise₂_le : ∀ i, |sgnNoise₂.coeffs i| ≤ 1 := fun i => by
  fin_cases i <;> decide

private noncomputable def sgnMask (k : ℕ) : Negacyclic (ZMod (sgnParams.q k)) (2 ^ 2) :=
  Negacyclic.ofCoeffs ![2, 9, 4, 13]

private noncomputable def sgnRlk (k : ℕ) :
    KeySwitchKey (2 ^ 2) (sgnParams.q k) (sgnParams.ksLen k) :=
  kskEncrypt sgnParams.b (castPoly sgnKey) (castPoly sgnKey ^ 2) (fun _ => sgnMask k)
    (fun _ => sgnNoise)

/-- Fresh encryption of the slot vector `x` at level `ℓ` under `sgnKey` with mask `a` and noise
`e`. -/
private noncomputable def sgnCt (ℓ : ℕ) (a : Negacyclic (ZMod (sgnParams.q ℓ)) (2 ^ 2))
    (e : Negacyclic ℤ (2 ^ 2)) (x : Fin (2 ^ 2 / 2) → ℝ) : Ciphertext (2 ^ 2) (sgnParams.q ℓ) :=
  encrypt (castPoly sgnKey) a (encode (m := 2) (by decide) (sgnParams.Δ ℓ) (fun j => (x j : ℂ))) e

private theorem sgnRlk_valid : sgnParams.ValidRelinKeys sgnKey sgnRlk :=
  ⟨fun i => by fin_cases i <;> decide,
    fun _ => ⟨fun _ => sgnNoise, isKSK_kskEncrypt _ _ _ _ _, fun _ => abs_sgnNoise_le⟩⟩

private theorem norm_sgnCt_err_le (ℓ : ℕ) {e : Negacyclic ℤ (2 ^ 2)} (he : ∀ i, |e.coeffs i| ≤ 1)
    (x : Fin (2 ^ 2 / 2) → ℝ) (j : Fin (2 ^ 2 / 2)) :
    ‖embedInt (pow_ne_zero 2 two_ne_zero)
        (encode (m := 2) (by decide) (sgnParams.Δ ℓ) (fun i => (x i : ℂ)) + e) j -
      (sgnParams.Δ ℓ : ℂ) * (x j : ℂ)‖ ≤ 6 := by
  have henc := norm_embedInt_encode_sub_le (m := 2) (by decide) (sgnParams.Δ_pos ℓ)
    (fun i => (x i : ℂ)) j
  have hnoise := norm_embedInt_le (pow_ne_zero 2 two_ne_zero) e (B := 1)
    (fun i => by exact_mod_cast he i) j
  rw [map_add, Pi.add_apply, add_sub_right_comm]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ ((2 ^ 2 : ℕ) : ℝ) / 2 + ((2 ^ 2 : ℕ) : ℝ) * 1 := add_le_add henc hnoise
    _ = 6 := by norm_num

private theorem sgn_nowrap {E : ℝ} (hE : E < 2 ^ 20) :
    sgnParams.Δ 0 + E < (sgnParams.q 0 : ℝ) / 2 := by
  simp only [sgnParams, Nat.cast_pow, Nat.cast_ofNat]
  linarith

private theorem sgn_div_lt {E : ℝ} (hE : E < 2 ^ 20) : E / sgnParams.Δ 0 < 1 / 1000 := by
  rw [div_lt_iff₀ (sgnParams.Δ_pos 0)]
  simp only [sgnParams]
  linarith

/-- Slot vector with entries `u` and `w`. -/
private noncomputable def sgnSlots (u w : ℝ) : Fin (2 ^ 2 / 2) → ℝ :=
  fun j => if j.val = 0 then u else w

-- Instantiates `decrypt_ckksIterSign_error_le` with `k₁ = 0`, `k₂ = 2`, `δ = 3 / 4` on the fresh
-- encryption of `(3 / 4, -3 / 4)` (nonzero secret and noise), recovering both signs within `1 / 4`.
private example :
    let y := decrypt (pow_ne_zero 2 two_ne_zero) (sgnParams.Δ 0)
      (castPoly (q := sgnParams.q 0) sgnKey)
      (ckksIterSign sgnParams sgnRlk 2 0
        (sgnCt 6 (sgnMask 6) sgnNoise (sgnSlots (3 / 4) (-(3 / 4)))))
    ‖y ⟨0, by decide⟩ - 1‖ < 1 / 4 ∧ ‖y ⟨1, by decide⟩ - (-1)‖ < 1 / 4 := by
  intro y
  have herr : ckksIterSignErr sgnParams 2 0 6 < 2 ^ 20 := by
    simp only [ckksIterSignErr, ckksChebBSGSErr, bsgsRecErr, linCombErr, babyTableErr,
      giantHeadErr, dropErr, mulRescaleErr, rescaleNoise, chebQuot, chebRem, sgnParams,
      signStepCoeffs, Finset.sum_fin_eq_sum_range, Nat.reduceAdd, Nat.reduceMul, Nat.reducePow,
      Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_ofNat]
    norm_num
  have hx : ∀ j, |sgnSlots (3 / 4) (-(3 / 4)) j| ≤ 1 := fun j => by
    simp only [sgnSlots]
    split_ifs <;> norm_num
  have hb := decrypt_ckksIterSign_error_le sgnParams sgnKey sgnRlk 0 2 0 (fun _ => sgnRlk_valid)
    (sgnCt 6 (sgnMask 6) sgnNoise _) _ _ (phase_encrypt _ _ _ _) hx
    (norm_sgnCt_err_le 6 abs_sgnNoise_le _) (sgn_nowrap herr) (δ := 3 / 4) (by norm_num)
  have hd := sgn_div_lt herr
  constructor
  · have h := hb ⟨0, by decide⟩ (by norm_num [sgnSlots])
    rw [show (if 0 < sgnSlots (3 / 4) (-(3 / 4)) ⟨0, by decide⟩ then 1 else -1 : ℝ) = 1 by
      norm_num [sgnSlots], Complex.ofReal_one] at h
    refine h.trans_lt ?_
    norm_num
    linarith
  · have h := hb ⟨1, by decide⟩ (by norm_num [sgnSlots])
    rw [show (if 0 < sgnSlots (3 / 4) (-(3 / 4)) ⟨1, by decide⟩ then 1 else -1 : ℝ) = -1 by
      norm_num [sgnSlots], Complex.ofReal_neg, Complex.ofReal_one] at h
    refine h.trans_lt ?_
    norm_num
    linarith

-- Instantiates `decrypt_ckksCompare_error_le` with `k₁ = 0`, `k₂ = 1`, `δ = 1 / 2` on fresh
-- encryptions of `a = (3 / 4, -3 / 4)` and `b = (1 / 4, 1 / 4)` with distinct nonzero masks and
-- noises (so `ct_a - ct_b` keeps a nonzero mask and noise), deciding `b < a` (true in the first
-- slot, false in the second) within `1 / 8`.
private example :
    let y := decrypt (pow_ne_zero 2 two_ne_zero) (sgnParams.Δ 0)
      (castPoly (q := sgnParams.q 0) sgnKey)
      (ckksCompare sgnParams sgnRlk 1 0 (sgnCt 6 (sgnMask 6) sgnNoise (sgnSlots (3 / 4) (-(3 / 4))))
        (sgnCt 6 (2 • sgnMask 6) sgnNoise₂ (sgnSlots (1 / 4) (1 / 4))))
    ‖y ⟨0, by decide⟩ - 1‖ < 1 / 8 ∧ ‖y ⟨1, by decide⟩‖ < 1 / 8 := by
  intro y
  have herr : ckksCompareErr sgnParams 1 0 (6 + 6) < 2 ^ 20 := by
    simp only [ckksCompareErr, ckksIterSignErr, ckksChebBSGSErr, bsgsRecErr, linCombErr,
      babyTableErr, giantHeadErr, dropErr, mulRescaleErr, rescaleNoise, chebQuot, chebRem,
      sgnParams, signStepCoeffs, compStepCoeffs, Finset.sum_fin_eq_sum_range, Nat.reduceAdd,
      Nat.reduceMul, Nat.reducePow, Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_ofNat]
    norm_num
  have hab : ∀ j, |sgnSlots (3 / 4) (-(3 / 4)) j - sgnSlots (1 / 4) (1 / 4) j| ≤ 1 := fun j => by
    simp only [sgnSlots]
    split_ifs <;> norm_num
  have hb := decrypt_ckksCompare_error_le sgnParams sgnKey sgnRlk 0 1 0 sgnRlk_valid
    (sgnCt 6 (sgnMask 6) sgnNoise _) (sgnCt 6 (2 • sgnMask 6) sgnNoise₂ _) _ _ _ _
    (phase_encrypt _ _ _ _) (phase_encrypt _ _ _ _) hab
    (norm_sgnCt_err_le 6 abs_sgnNoise_le _) (norm_sgnCt_err_le 6 abs_sgnNoise₂_le _)
    (sgn_nowrap herr) (δ := 1 / 2) (by norm_num)
  have hd := sgn_div_lt herr
  constructor
  · have h := hb ⟨0, by decide⟩ (by norm_num [sgnSlots])
    rw [show (if sgnSlots (1 / 4) (1 / 4) ⟨0, by decide⟩ <
        sgnSlots (3 / 4) (-(3 / 4)) ⟨0, by decide⟩ then 1 else 0 : ℝ) = 1 by
      norm_num [sgnSlots], Complex.ofReal_one] at h
    refine h.trans_lt ?_
    norm_num
    linarith
  · have h := hb ⟨1, by decide⟩ (by norm_num [sgnSlots])
    rw [show (if sgnSlots (1 / 4) (1 / 4) ⟨1, by decide⟩ <
        sgnSlots (3 / 4) (-(3 / 4)) ⟨1, by decide⟩ then 1 else 0 : ℝ) = 0 by
      norm_num [sgnSlots], Complex.ofReal_zero, sub_zero] at h
    refine h.trans_lt ?_
    norm_num
    linarith

-- Instantiates `decrypt_ckksRelu_error_le` with `k₁ = 1`, `k₂ = 0`, `δ = 4 / 11` on the fresh
-- encryption of `(-1 / 4, 3 / 4)` (the first slot lies inside the gap `|x| < δ`), recovering
-- `max x 0 = (0, 3 / 4)` within `1 / 5`.
private example :
    let y := decrypt (pow_ne_zero 2 two_ne_zero) (sgnParams.Δ 0)
      (castPoly (q := sgnParams.q 0) sgnKey)
      (ckksRelu sgnParams sgnRlk 1 0 (sgnCt 7 (sgnMask 7) sgnNoise (sgnSlots (-(1 / 4)) (3 / 4))))
    ‖y ⟨0, by decide⟩‖ < 1 / 5 ∧ ‖y ⟨1, by decide⟩ - ((3 / 4 : ℝ) : ℂ)‖ < 1 / 5 := by
  intro y
  have herr : ckksReluErr sgnParams 1 0 6 < 2 ^ 20 := by
    simp only [ckksReluErr, dropLevelsErr, ckksCompareErr, ckksIterSignErr, ckksChebBSGSErr,
      bsgsRecErr, linCombErr, babyTableErr, giantHeadErr, dropErr, mulRescaleErr, rescaleNoise,
      chebQuot, chebRem, sgnParams, signStepCoeffs, compStepCoeffs, Finset.sum_fin_eq_sum_range,
      Nat.reduceAdd, Nat.reduceMul, Nat.reducePow, Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.cast_ofNat]
    norm_num
  have hx : ∀ j, |sgnSlots (-(1 / 4)) (3 / 4) j| ≤ 1 := fun j => by
    simp only [sgnSlots]
    split_ifs <;> norm_num
  have hb := decrypt_ckksRelu_error_le sgnParams sgnKey sgnRlk 1 0 0 sgnRlk_valid
    (sgnCt 7 (sgnMask 7) sgnNoise _) _ _ (phase_encrypt _ _ _ _) hx
    (norm_sgnCt_err_le 7 abs_sgnNoise_le _) (sgn_nowrap herr) (δ := 4 / 11) (by norm_num)
  have hd := sgn_div_lt herr
  constructor
  · have h := hb ⟨0, by decide⟩
    rw [show max (sgnSlots (-(1 / 4)) (3 / 4) ⟨0, by decide⟩) 0 = 0 by norm_num [sgnSlots],
      Complex.ofReal_zero, sub_zero] at h
    refine h.trans_lt ?_
    norm_num
    linarith
  · have h := hb ⟨1, by decide⟩
    rw [show max (sgnSlots (-(1 / 4)) (3 / 4) ⟨1, by decide⟩) 0 = 3 / 4 by norm_num [sgnSlots]] at h
    refine h.trans_lt ?_
    norm_num
    linarith

-- Real-iteration gap-necessity witness (not a decryption counterexample): at `x = 0` every iterate
-- vanishes, so `cubicSignStep^[k] 0` stays at distance `1` from both signs and the gap hypothesis
-- `δ ≤ |x|` of `abs_cubicSignStep_iter_sub_sign_le` cannot be dropped, while
-- `reluApprox k 0 = max 0 0` holds exactly.
private example (k : ℕ) :
    |cubicSignStep^[k] 0 - 1| = 1 ∧ |cubicSignStep^[k] 0 - (-1)| = 1 ∧
      reluApprox k 0 = max 0 0 := by
  have h0 : cubicSignStep^[k] 0 = 0 := Function.iterate_fixed (by norm_num [cubicSignStep]) k
  refine ⟨?_, ?_, by simp only [reluApprox, zero_mul, max_self]⟩ <;> rw [h0] <;> norm_num

end Cslib.Crypto.RLWE.CKKS
