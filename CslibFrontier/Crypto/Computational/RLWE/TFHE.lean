/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.RGSW
public import CslibFrontier.Foundations.Data.BitString.Weight
public import CslibFrontier.Foundations.Data.Nat.Radix
public import CslibFrontier.Foundations.Data.ZMod.ModulusSwitch

import CslibFrontier.Crypto.Computational.SIS.ModulusSwitch
import CslibFrontier.Foundations.Data.Nat.Radix.Digit

/-!
# TFHE Blind Rotation and Programmable Bootstrapping

Formalizes the algebraic TFHE programmable bootstrapping (PBS) pipeline over
`Negacyclic (ZMod q) d` on top of the RGSW external-product and CMux layer in
`CslibFrontier.Crypto.Computational.RLWE.RGSW`, base-`2^b` radix digits in
`CslibFrontier.Foundations.Data.Nat.Radix`, Hamming weight in
`CslibFrontier.Foundations.Data.BitString.Weight`, and nearest-integer modulus switching in
`CslibFrontier.Foundations.Data.ZMod.ModulusSwitch`:

1. **Negacyclic LUT test polynomial** (`IsNegacyclicLUT`, `testPoly`,
   `coeffs_zero_negacyclicMonomial_mul_testPoly`): for any `f : ZMod (2 * d) → ZMod q` satisfying
   `f (k + d) = -f k`, multiplying `testPoly f` by `X^{-x}` places `f x` at coefficient `0`.
2. **`n`-step CMux blind rotation** (`IsBootstrappingKey`, `blindRotateAccWith`, `blindRotate`,
   `blindRotateAccWith_eq`, `phase_blindRotateAccWith`, `phase_blindRotate`,
   `phase_blindRotate_testPoly_coeff0`): folding `rgswCMux` and `Ciphertext.mulConst` over a binary
   LWE secret `s_in : Fin n → Bool` shifts `tv` by `-(b - a ⬝ᵥ binarySecret (2 * d) s_in)` with
   purely additive external-product noise `‖e_br‖_∞ ≤ n * (2 * ℓ * d * (2 ^ b_g - 1) * B_rgsw)`.
3. **Scalar LWE ciphertexts and sample extraction** (`LWECiphertext`, `LWECiphertext.phase`,
   `sampleExtract`, `phase_sampleExtract`): extracts coefficient `0` of an RLWE ciphertext into a
   dimension-`d` LWE ciphertext under `S.coeffs` with exact phase equality.
4. **Base-`2^b` LWE key-switching** (`LWEKeySwitchKey`, `IsLWEKeySwitchKey`, `lweKeySwitch`,
   `lweKSNoise`, `phase_lweKeySwitch`, `abs_lweKSNoise_le`): switches a dimension-`d` LWE
   ciphertext under `S_in` to a dimension-`n` LWE ciphertext under `s_out` using
   `Cslib.Radix.digit`, with sharp additive noise `|e_ks| ≤ d * ℓ_ks * (2 ^ b_ks - 1) * B_lweks`.
5. **Modulus switching and end-to-end PBS** (`binarySecret`, `lweModSwitch`,
   `phase_lweModSwitch_error_le`, `pbs`, `pbsNoiseBound`, `phase_pbs`, `pbs_correct`,
   `pbs_correct_of_scaled`, `pbs_decode_correct`): reduces scalar LWE modulus switching directly to
   `Cslib.Crypto.exists_moduleLWEModulusSwitch_phase_of_intCast` (`(1 + BitString.weight s_in) / 2`
   rounding error), composes mod-switch `q → 2 * d`, blind rotation, sample extraction, and LWE
   key-switching into an output LWE ciphertext of `f m` with input-independent worst-case noise
   `pbsNoiseBound`, and proves exact `ZMod.modulusSwitch p` decoding under the output noise margin.

## Scope

This module provides deterministic algebraic phase identities and worst-case base-`2^b` gadget
`ℓ_∞` noise bounds for TFHE blind rotation, sample extraction, LWE key-switching, and programmable
bootstrapping over `Negacyclic (ZMod q) d`; no computational security proof (IND-CPA / RLWE
bootstrapping-key or circular-security reductions), Gaussian noise distribution analysis,
primary-source internal PDF section/theorem locators, or `register_result` entries are claimed here.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.IsNegacyclicLUT`, `Cslib.Crypto.RLWE.TFHE.testPoly`: negacyclic lookup
  table predicate and test-polynomial encoding.
* `Cslib.Crypto.RLWE.TFHE.IsBootstrappingKey`, `Cslib.Crypto.RLWE.TFHE.blindRotateAccWith`,
  `Cslib.Crypto.RLWE.TFHE.blindRotateAcc`, `Cslib.Crypto.RLWE.TFHE.blindRotateAccImpl`,
  `Cslib.Crypto.RLWE.TFHE.blindRotate`: RGSW bootstrapping-key predicate and `n`-step CMux blind
  rotation (generic step fold, encrypted accumulator with a materialized `Vector`-backed compiler
  implementation, or trivial test polynomial).
* `Cslib.Crypto.RLWE.TFHE.LWECiphertext`, `Cslib.Crypto.RLWE.TFHE.LWECiphertext.phase`,
  `Cslib.Crypto.RLWE.TFHE.materializeLWECt`, `Cslib.Crypto.RLWE.TFHE.lweLinComb`,
  `Cslib.Crypto.RLWE.TFHE.sampleExtract`: structured scalar LWE ciphertext, phase, componentwise
  addition/subtraction, mask materialization, linear combination, and RLWE-to-LWE sample
  extraction.
* `Cslib.Crypto.RLWE.TFHE.LWEKeySwitchKey`, `Cslib.Crypto.RLWE.TFHE.IsLWEKeySwitchKey`,
  `Cslib.Crypto.RLWE.TFHE.lweKeySwitch`, `Cslib.Crypto.RLWE.TFHE.lweKSNoise`: base-`2^b` LWE
  key-switching key, switching operation, and integer noise term.
* `Cslib.Crypto.RLWE.TFHE.binarySecret`, `Cslib.Crypto.RLWE.TFHE.lweModSwitch`,
  `Cslib.Crypto.RLWE.TFHE.pbs`, `Cslib.Crypto.RLWE.TFHE.pbsNoiseBound`: binary secret lifting,
  LWE modulus switching, end-to-end programmable bootstrapping, and input-independent noise bound.

## Main results

* `Cslib.Crypto.RLWE.TFHE.coeffs_zero_negacyclicMonomial_mul_testPoly`: negacyclic test-polynomial
  rotation places `f x` at coefficient `0`.
* `Cslib.Crypto.RLWE.TFHE.blindRotateAccWith_eq`, `Cslib.Crypto.RLWE.TFHE.blindRotateAcc_eq`,
  `Cslib.Crypto.RLWE.TFHE.blindRotateAcc_eq_blindRotateAccImpl`,
  `Cslib.Crypto.RLWE.TFHE.negacyclicMonomial_val_add`,
  `Cslib.Crypto.RLWE.TFHE.phase_blindRotateAccWith`, `Cslib.Crypto.RLWE.TFHE.phase_blindRotateAcc`,
  `Cslib.Crypto.RLWE.TFHE.phase_blindRotate`,
  `Cslib.Crypto.RLWE.TFHE.phase_blindRotate_testPoly_coeff0`: `n`-step CMux blind-rotation defining
  equations, `@[csimp]` materialized accumulator equivalence, modular monomial-exponent addition,
  generic-step and encrypted-accumulator phase/noise bounds, and trivial-accumulator phase/noise
  bound `≤ n * (2 * ℓ * d * (2 ^ b_g - 1) * B_rgsw)`.
* `Cslib.Crypto.RLWE.TFHE.LWECiphertext.phase_add`,
  `Cslib.Crypto.RLWE.TFHE.LWECiphertext.phase_sub`,
  `Cslib.Crypto.RLWE.TFHE.materializeLWECt_eq`,
  `Cslib.Crypto.RLWE.TFHE.phase_lweLinComb`,
  `Cslib.Crypto.RLWE.TFHE.phase_sampleExtract`: LWE addition/subtraction/linear-combination phase
  linearity, mask materialization equivalence, and exact RLWE-to-LWE sample-extraction phase
  identity.
* `Cslib.Crypto.RLWE.TFHE.radix_recompose_zmod`, `Cslib.Crypto.RLWE.TFHE.phase_lweKeySwitch`,
  `Cslib.Crypto.RLWE.TFHE.abs_lweKSNoise_le`: base-`2^b` `ZMod q` radix recomposition, exact
  LWE key-switching phase identity, and sharp noise bound `≤ d * ℓ_ks * (2 ^ b_ks - 1) * B_lweks`.
* `Cslib.Crypto.RLWE.TFHE.phase_lweModSwitch_error_le`: scalar LWE modulus-switching rounding bound
  `≤ (1 + BitString.weight s_in) / 2`.
* `Cslib.Crypto.RLWE.TFHE.exists_offset_mod_eq`,
  `Cslib.Crypto.RLWE.TFHE.exists_abs_scaled_div_sub_le_of_dvd`,
  `Cslib.Crypto.RLWE.TFHE.phase_pbs`, `Cslib.Crypto.RLWE.TFHE.pbs_correct`,
  `Cslib.Crypto.RLWE.TFHE.pbs_correct_of_scaled`, `Cslib.Crypto.RLWE.TFHE.pbs_decode_correct`:
  wrapped mod-`M` rational-to-integer offset lemma, `B ∣ d` rescaling tolerance lemma, end-to-end
  programmable bootstrapping correctness, input-independent output noise bound, and rounded
  `ZMod.modulusSwitch p` decoding correctness.

## References

Background references for RGSW external products, CMux blind rotation, and TFHE programmable
bootstrapping (primary PDFs were not locally inspected for internal theorem/section locators):

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013],
  CRYPTO 2013.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Negacyclic Cslib.Crypto.RLWE
open scoped BigOperators _root_.Matrix

/-! ### 1. Negacyclic LUT Test Polynomial -/

/-- A lookup table `f : ZMod (2 * d) → ZMod q` is negacyclic if `f (k + d) = -f k` for all
`k : ZMod (2 * d)`. -/
@[expose] def IsNegacyclicLUT (d q : ℕ) (f : ZMod (2 * d) → ZMod q) : Prop :=
  ∀ k : ZMod (2 * d), f (k + d) = -f k

/-- Encode a lookup table `f : ZMod (2 * d) → ZMod q` as the negacyclic test polynomial
`∑ j : Fin d, f j • X^j` in `Negacyclic (ZMod q) d`. -/
@[expose] def testPoly {d q : ℕ} (f : ZMod (2 * d) → ZMod q) : Negacyclic (ZMod q) d :=
  Negacyclic.ofCoeffs fun j : Fin d => f (j.val : ZMod (2 * d))

@[simp] theorem coeffs_testPoly {d q : ℕ} (f : ZMod (2 * d) → ZMod q) (j : Fin d) :
    (testPoly f).coeffs j = f (j.val : ZMod (2 * d)) := rfl

/-- **Test-polynomial lookup theorem**: for any negacyclic LUT `f` (`f (k + d) = -f k`) and every
`x : ZMod (2 * d)`, multiplying `testPoly f` by `X^{-x}` (`negacyclicMonomial (2 * d - x.val)`)
places `f x` at coefficient `0`. -/
theorem coeffs_zero_negacyclicMonomial_mul_testPoly {d q : ℕ} [NeZero d]
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f) (x : ZMod (2 * d)) :
    (negacyclicMonomial (2 * d - x.val) * testPoly f).coeffs 0 = f x := by
  have hd : 0 < d := NeZero.pos d
  let : NeZero (2 * d) := ⟨by omega⟩
  have hx : x.val < 2 * d := ZMod.val_lt x
  let j₀ : Fin d := ⟨if x.val < d then x.val else x.val - d, by split_ifs <;> omega⟩
  have hzero (j : Fin d) (hj : j ≠ j₀) : (2 * d - x.val + j.val) % d ≠ 0 := fun h0 => by
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h0
    have hbd : 0 < d * k ∧ d * k < 3 * d := by omega
    have hk12 : k = 1 ∨ k = 2 := by
      have : 0 < k ∧ k < 3 := ⟨by nlinarith, by nlinarith⟩
      omega
    apply hj (Fin.ext _)
    rcases hk12 with rfl | rfl <;> dsimp only [j₀] <;> split_ifs <;> omega
  conv_lhs => rw [eq_sum_coeffs_smul_negacyclicMonomial (testPoly f), Finset.mul_sum]
  simp only [coeffs_testPoly, mul_smul_comm, ← negacyclicMonomial_add, Negacyclic.coeffs_sum,
    Finset.sum_apply, Negacyclic.coeffs_smul, Pi.smul_apply, coeffs_negacyclicMonomial,
    Fin.val_zero, smul_eq_mul]
  rw [Finset.sum_eq_single_of_mem j₀ (Finset.mem_univ _) fun j _ hj => by simp [hzero j hj]]
  by_cases hlt : x.val < d
  · simp only [j₀, hlt, ↓reduceIte, show 2 * d - x.val + x.val = 2 * d by omega,
      ZMod.natCast_zmod_val, Nat.mul_mod_left, Nat.mul_div_cancel 2 hd, even_two,
      Even.neg_one_pow, mul_one]
  · simp only [j₀, hlt, ↓reduceIte, show 2 * d - x.val + (x.val - d) = d by omega,
      Nat.mod_self, Nat.div_self hd, pow_one, mul_neg_one]
    conv_rhs => rw [show x = ((x.val - d : ℕ) : ZMod (2 * d)) + (d : ZMod (2 * d)) by
      rw [← Nat.cast_add, show x.val - d + d = x.val by omega, ZMod.natCast_zmod_val], hf]

/-! ### 2. `n`-Step CMux Blind Rotation -/

/-- Lift a binary secret `s_in : Fin n → Bool` to `Fin n → ZMod q`. -/
@[expose] def binarySecret (q : ℕ) {n : ℕ} (s_in : Fin n → Bool) : Fin n → ZMod q :=
  fun i => ((s_in i).toNat : ZMod q)

/-- Validity predicate for a TFHE bootstrapping key: `bk i` is a base-`2^b_g` RGSW encryption of
`if s_in i then 1 else 0` under RLWE secret `S` with integer error polynomials `(e₀ i, e₁ i)`. -/
@[expose] def IsBootstrappingKey {d q ℓ n : ℕ} (b_g : ℕ)
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bk : Fin n → RGSWCiphertext d q ℓ) (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d) : Prop :=
  ∀ i : Fin n, IsRGSW b_g S (if s_in i then 1 else 0) (bk i) (e₀ i) (e₁ i)

/-- Generic `n`-step blind rotation from an encrypted accumulator (`blindRotateAccWith`):
initializes the accumulator to `acc₀.mulConst (X^{-b})` and folds
`step i acc (acc.mulConst (X^{a_i}))` over `i : Fin n`. -/
def blindRotateAccWith {d q n : ℕ}
    (step : Fin n → Ciphertext d q → Ciphertext d q → Ciphertext d q)
    (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d))
    (acc₀ : Ciphertext d q) : Ciphertext d q :=
  Fin.foldl n
    (fun acc i => step i acc (acc.mulConst (negacyclicMonomial (a i).val)))
    (acc₀.mulConst (negacyclicMonomial (2 * d - b.val)))

/-- Defining equation of `blindRotateAccWith`. -/
theorem blindRotateAccWith_eq {d q n : ℕ}
    (step : Fin n → Ciphertext d q → Ciphertext d q → Ciphertext d q)
    (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d))
    (acc₀ : Ciphertext d q) :
    blindRotateAccWith step a b acc₀ =
      Fin.foldl n
        (fun acc i => step i acc (acc.mulConst (negacyclicMonomial (a i).val)))
        (acc₀.mulConst (negacyclicMonomial (2 * d - b.val))) := by
  rfl

/-- **`n`-step CMux blind rotation from an encrypted accumulator (`blindRotateAcc`)**: initializes
the accumulator to `acc₀.mulConst (X^{-b})` and folds
`rgswCMux b_g ℓ (bk i) acc (acc.mulConst (X^{a_i}))` over `i : Fin n`. -/
def blindRotateAcc {d q ℓ n : ℕ} (b_g : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ) (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d))
    (acc₀ : Ciphertext d q) : Ciphertext d q :=
  blindRotateAccWith (fun i => rgswCMux b_g ℓ (bk i)) a b acc₀

/-- Defining equation of `blindRotateAcc`. -/
theorem blindRotateAcc_eq {d q ℓ n : ℕ} (b_g : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ) (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d))
    (acc₀ : Ciphertext d q) :
    blindRotateAcc b_g bk a b acc₀ =
      Fin.foldl n
        (fun acc i => rgswCMux b_g ℓ (bk i) acc (acc.mulConst (negacyclicMonomial (a i).val)))
        (acc₀.mulConst (negacyclicMonomial (2 * d - b.val))) := by
  rfl

/-- Materialized `Vector`-backed compiler implementation of `blindRotateAcc`: tabulates the
`Negacyclic (ZMod q) d` mask and body coefficients of the initial accumulator, each step's
monomial-rotated candidate, and each `rgswCMux` output into flat `Vector (ZMod q) d` buffers
between steps. -/
def blindRotateAccImpl {d q ℓ n : ℕ} (b_g : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ) (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d))
    (acc₀ : Ciphertext d q) : Ciphertext d q :=
  Fin.foldl n
    (fun acc i =>
      let accRot := materializeCiphertext (acc.mulConst (negacyclicMonomial (a i).val))
      materializeCiphertext (rgswCMux b_g ℓ (bk i) acc accRot))
    (materializeCiphertext (acc₀.mulConst (negacyclicMonomial (2 * d - b.val))))

/-- Compiled code replaces `blindRotateAcc` with `blindRotateAccImpl`, establishing output
agreement while materializing accumulator coefficients into flat `Vector (ZMod q) d` buffers
between steps. -/
@[csimp] theorem blindRotateAcc_eq_blindRotateAccImpl :
    @blindRotateAcc = @blindRotateAccImpl := by
  funext d q ℓ n b_g bk a b acc₀
  simp only [blindRotateAcc, blindRotateAccWith, blindRotateAccImpl, materializeCiphertext_eq]

/-- **`n`-step CMux blind rotation (`blindRotate`)**: delegates to `blindRotateAcc` on the trivial
accumulator `⟨0, tv⟩`. -/
def blindRotate {d q ℓ n : ℕ} (b_g : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ) (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d))
    (tv : Negacyclic (ZMod q) d) : Ciphertext d q :=
  blindRotateAcc b_g bk a b ⟨0, tv⟩

theorem blindRotate_eq {d q ℓ n : ℕ} (b_g : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ) (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d))
    (tv : Negacyclic (ZMod q) d) :
    blindRotate b_g bk a b tv =
      Fin.foldl n
        (fun acc i => rgswCMux b_g ℓ (bk i) acc (acc.mulConst (negacyclicMonomial (a i).val)))
        ⟨0, negacyclicMonomial (2 * d - b.val) * tv⟩ := by
  simp [blindRotate, blindRotateAcc_eq, Ciphertext.mulConst]

/-- Multiplying `X^{-x}` by `X^y` in `Negacyclic (ZMod q) d` produces `X^{-(x - y)}` modulo
`2 * d`. -/
theorem negacyclicMonomial_step_exp {d q : ℕ} [NeZero d] (x y : ZMod (2 * d)) :
    negacyclicMonomial (R := ZMod q) (d := d) y.val * negacyclicMonomial (2 * d - x.val) =
      negacyclicMonomial (2 * d - (x - y).val) := by
  have hd : 0 < d := NeZero.pos d
  let : NeZero (2 * d) := ⟨by omega⟩
  have hmod : (y.val + (2 * d - x.val)) % (2 * d) = (2 * d - (x - y).val) % (2 * d) := by
    simpa only [ZMod.val_natCast] using congrArg ZMod.val
      (show ((y.val + (2 * d - x.val) : ℕ) : ZMod (2 * d)) = ((2 * d - (x - y).val : ℕ) : ZMod _)
        by simp [Nat.cast_sub (ZMod.val_lt _).le, sub_eq_add_neg, add_comm])
  rw [← negacyclicMonomial_add, ← negacyclicMonomial_mod_two_mul, hmod,
    negacyclicMonomial_mod_two_mul]

/-- Multiplying `X^x` by `X^y` in `Negacyclic (ZMod q) d` produces `X^{x + y}` modulo `2 * d`. -/
theorem negacyclicMonomial_val_add {d q : ℕ} (x y : ZMod (2 * d)) :
    negacyclicMonomial (R := ZMod q) (d := d) x.val *
      negacyclicMonomial (R := ZMod q) (d := d) y.val =
      negacyclicMonomial (R := ZMod q) (d := d) (x + y).val := by
  by_cases hd : d = 0
  · subst hd
    ext i
    exact i.elim0
  let : NeZero (2 * d) := ⟨by omega⟩
  rw [← negacyclicMonomial_add, ← negacyclicMonomial_mod_two_mul,
    ← negacyclicMonomial_mod_two_mul (x + y).val]
  congr 1
  have h := congrArg ZMod.val (show ((x.val + y.val : ℕ) : ZMod (2 * d)) = x + y by simp)
  rw [ZMod.val_natCast] at h
  exact h.trans (Nat.mod_eq_of_lt (ZMod.val_lt _)).symm

/-- Generic `n`-step encrypted-accumulator blind-rotation phase and noise bound: if `acc₀` encrypts
`tv` with noise `‖e₀_init‖_∞ ≤ B_init` and each `step k` selects `ct₁` (when `s_in k`) or `ct₀`
(when `!s_in k`) under `S` with additive integer noise `‖e_step‖_∞ ≤ B_step`, then
`blindRotateAccWith step a b acc₀` encrypts `X^{-(b - a ⬝ᵥ binarySecret (2 * d) s_in)} * tv` with
additive noise `‖e_br‖_∞ ≤ B_init + n * B_step`. -/
theorem phase_blindRotateAccWith {d q n : ℕ} (B_step B_init : ℕ)
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (step : Fin n → Ciphertext d q → Ciphertext d q → Ciphertext d q)
    (hstep : ∀ k (ct₀ ct₁ : Ciphertext d q),
      ∃ e_step : Negacyclic ℤ d,
        (step k ct₀ ct₁).phase S = (if s_in k then ct₁ else ct₀).phase S + castPoly e_step ∧
        ∀ i : Fin d, |e_step.coeffs i| ≤ (B_step : ℤ))
    (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d))
    (acc₀ : Ciphertext d q) (tv : Negacyclic (ZMod q) d) (e₀_init : Negacyclic ℤ d)
    (hacc₀ : acc₀.phase S = tv + castPoly e₀_init)
    (he₀_init : ∀ i : Fin d, |e₀_init.coeffs i| ≤ B_init) :
    ∃ e_br : Negacyclic ℤ d,
      (blindRotateAccWith step a b acc₀).phase S =
        negacyclicMonomial (2 * d - (b - a ⬝ᵥ binarySecret (2 * d) s_in).val) * tv +
          castPoly e_br ∧
      ∀ i : Fin d, |e_br.coeffs i| ≤ (B_init : ℤ) + (n : ℤ) * (B_step : ℤ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨0, Negacyclic.ext (funext fun i => i.elim0), fun i => i.elim0⟩
  have : NeZero d := ⟨hd.ne'⟩
  induction n with
  | zero =>
    refine ⟨negacyclicMonomial (2 * d - b.val) * e₀_init, ?_, fun i => ?_⟩
    · simp only [blindRotateAccWith_eq, Fin.foldl_zero, Ciphertext.phase_mulConst, hacc₀, mul_add,
        map_mul, mapPoly_negacyclicMonomial, dotProduct, Fin.sum_univ_zero, sub_zero]
    · simpa only [Nat.cast_zero, zero_mul, add_zero] using
        abs_negacyclicMonomial_mul_le _ he₀_init i
  | succ k ih =>
    obtain ⟨e_prev, hprev_ph, hprev_bd⟩ := ih (Fin.init s_in) (Fin.init step)
      (fun r => hstep r.castSucc) (Fin.init a)
    set acc := blindRotateAccWith (Fin.init step) (Fin.init a) b acc₀
    let acc₁ := acc.mulConst (negacyclicMonomial (a (Fin.last k)).val)
    let e_rot :=
      if s_in (Fin.last k) then negacyclicMonomial (a (Fin.last k)).val * e_prev else e_prev
    obtain ⟨e_step, hstep_ph, hstep_bd⟩ := hstep (Fin.last k) acc acc₁
    have hdot : b - a ⬝ᵥ binarySecret (2 * d) s_in =
        (b - Fin.init a ⬝ᵥ binarySecret (2 * d) (Fin.init s_in)) -
          if s_in (Fin.last k) then a (Fin.last k) else 0 := by
      cases h : s_in (Fin.last k) <;>
        simp [dotProduct, Fin.sum_univ_castSucc, Fin.init, binarySecret, h, sub_add_eq_sub_sub]
    refine ⟨e_rot + e_step, ?_, fun i => ?_⟩
    · rw [show blindRotateAccWith step a b acc₀ = step (Fin.last k) acc acc₁ from
        Fin.foldl_succ_last _ _, hstep_ph, hdot]
      cases hbit : s_in (Fin.last k)
      · simp only [e_rot, hbit, Bool.false_eq_true, ↓reduceIte, sub_zero, map_add]
        rw [hprev_ph, add_assoc]
      · simp only [e_rot, hbit, ↓reduceIte, acc₁, map_add, map_mul, mapPoly_negacyclicMonomial]
        rw [Ciphertext.phase_mulConst, hprev_ph, mul_add, ← mul_assoc,
          negacyclicMonomial_step_exp, add_assoc]
    · have hbase : |e_rot.coeffs i| ≤ (B_init : ℤ) + (k : ℤ) * (B_step : ℤ) := by
        cases hbit : s_in (Fin.last k)
        · simpa only [e_rot, hbit, Bool.false_eq_true, ↓reduceIte] using hprev_bd i
        · simpa only [e_rot, hbit, ↓reduceIte] using abs_negacyclicMonomial_mul_le _ hprev_bd i
      rw [Negacyclic.coeffs_add, Pi.add_apply]
      simp only [Nat.cast_add, Nat.cast_one]
      linarith [abs_add_le (e_rot.coeffs i) (e_step.coeffs i), hbase, hstep_bd i]

/-- **`n`-step encrypted-accumulator blind-rotation phase and noise bound
(`phase_blindRotateAcc`)**: if `acc₀` encrypts `tv` with initial noise `‖e₀_init‖_∞ ≤ B_init`,
blind-rotating `acc₀` over `(a, b)` under a valid bootstrapping key `bk` for binary secret `s_in`
produces an RLWE encryption of `X^{-(b - a ⬝ᵥ binarySecret (2 * d) s_in)} * tv` with additive noise
`‖e_br‖_∞ ≤ B_init + n * (2 * ℓ * d * (2 ^ b_g - 1) * B_rgsw)`. -/
theorem phase_blindRotateAcc {d q ℓ n : ℕ} [NeZero q]
    (b_g B_rgsw B_init : ℕ) (hq : q ≤ 2 ^ (ℓ * b_g))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bk : Fin n → RGSWCiphertext d q ℓ) (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsBootstrappingKey b_g S s_in bk e₀ e₁)
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ B_rgsw)
    (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d))
    (acc₀ : Ciphertext d q) (tv : Negacyclic (ZMod q) d) (e₀_init : Negacyclic ℤ d)
    (hacc₀ : acc₀.phase S = tv + castPoly e₀_init)
    (he₀_init : ∀ i : Fin d, |e₀_init.coeffs i| ≤ B_init) :
    ∃ e_br : Negacyclic ℤ d,
      (blindRotateAcc b_g bk a b acc₀).phase S =
        negacyclicMonomial (2 * d - (b - a ⬝ᵥ binarySecret (2 * d) s_in).val) * tv +
          castPoly e_br ∧
      ∀ i : Fin d,
        |e_br.coeffs i| ≤ B_init + n * (2 * ℓ * d * (2 ^ b_g - 1 : ℕ) * B_rgsw) := by
  obtain ⟨e_br, hph, hbd⟩ := phase_blindRotateAccWith (2 * ℓ * d * (2 ^ b_g - 1) * B_rgsw) B_init S
    s_in (fun i => rgswCMux b_g ℓ (bk i))
    (fun k ct₀ ct₁ => by
      have h := phase_rgswCMux_bool b_g ℓ B_rgsw hq S (s_in k) (bk k) (e₀ k) (e₁ k) (hbk k)
        (he₀ k) (he₁ k) ct₀ ct₁
      exact ⟨rgswExtNoise b_g ℓ (ct₁ - ct₀) (e₀ k) (e₁ k), h.1, fun i => by
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using h.2 i⟩)
    a b acc₀ tv e₀_init hacc₀ he₀_init
  exact ⟨e_br, hph, fun i => by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hbd i⟩

/-- **`n`-step CMux blind-rotation phase and purely additive noise bound (`phase_blindRotate`)**:
blind-rotating `tv` over `(a, b)` under a valid bootstrapping key `bk` for binary secret `s_in`
produces an RLWE encryption of `X^{-(b - a ⬝ᵥ binarySecret (2 * d) s_in)} * tv` with purely
additive noise `‖e_br‖_∞ ≤ n * (2 * ℓ * d * (2 ^ b_g - 1) * B_rgsw)`. -/
theorem phase_blindRotate {d q ℓ n : ℕ} [NeZero q]
    (b_g B_rgsw : ℕ) (hq : q ≤ 2 ^ (ℓ * b_g))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bk : Fin n → RGSWCiphertext d q ℓ) (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsBootstrappingKey b_g S s_in bk e₀ e₁)
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ B_rgsw)
    (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d)) (tv : Negacyclic (ZMod q) d) :
    ∃ e_br : Negacyclic ℤ d,
      (blindRotate b_g bk a b tv).phase S =
        negacyclicMonomial (2 * d - (b - a ⬝ᵥ binarySecret (2 * d) s_in).val) * tv +
          castPoly e_br ∧
      ∀ i : Fin d, |e_br.coeffs i| ≤ n * (2 * ℓ * d * (2 ^ b_g - 1 : ℕ) * B_rgsw) := by
  simpa only [blindRotate, Nat.cast_zero, zero_add] using
    phase_blindRotateAcc b_g B_rgsw 0 hq S s_in bk e₀ e₁ hbk he₀ he₁ a b ⟨0, tv⟩ tv 0
      (by simp [Ciphertext.phase]) (fun _ => by simp)

/-- Blind rotation of `testPoly f` places `f (b - a ⬝ᵥ binarySecret (2 * d) s_in)` at coefficient
`0` with purely additive noise `‖e_br‖_∞ ≤ n * (2 * ℓ * d * (2 ^ b_g - 1) * B_rgsw)`. -/
theorem phase_blindRotate_testPoly_coeff0 {d q ℓ n : ℕ} [NeZero d] [NeZero q]
    (b_g B_rgsw : ℕ) (hq : q ≤ 2 ^ (ℓ * b_g))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bk : Fin n → RGSWCiphertext d q ℓ) (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsBootstrappingKey b_g S s_in bk e₀ e₁)
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ B_rgsw)
    (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d))
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f) :
    ∃ e_br : Negacyclic ℤ d,
      ((blindRotate b_g bk a b (testPoly f)).phase S).coeffs 0 =
        f (b - a ⬝ᵥ binarySecret (2 * d) s_in) + (castPoly e_br).coeffs 0 ∧
      ∀ i : Fin d, |e_br.coeffs i| ≤ n * (2 * ℓ * d * (2 ^ b_g - 1 : ℕ) * B_rgsw) := by
  obtain ⟨e_br, hph, hbd⟩ := phase_blindRotate b_g B_rgsw hq S s_in bk e₀ e₁ hbk he₀ he₁ a b
    (testPoly f)
  exact ⟨e_br, by rw [hph, Negacyclic.coeffs_add, Pi.add_apply,
    coeffs_zero_negacyclicMonomial_mul_testPoly f hf], hbd⟩

/-! ### 3. Scalar LWE Ciphertexts and Sample Extraction -/

/-- A dimension-`n` scalar LWE ciphertext `(mask, body)` over `ZMod q`, encrypting `m` under
secret `s` when `body - mask ⬝ᵥ s = m + e`. -/
@[ext]
structure LWECiphertext (n q : ℕ) where
  /-- The public mask vector `a ∈ (ZMod q)^n`. -/
  mask : Fin n → ZMod q
  /-- The ciphertext body `b = a ⬝ᵥ s + m + e ∈ ZMod q`. -/
  body : ZMod q

/-- Decryption phase `ct.body - ct.mask ⬝ᵥ s` of a scalar LWE ciphertext `ct` under secret `s`. -/
@[expose] def LWECiphertext.phase {n q : ℕ} (s : Fin n → ZMod q) (ct : LWECiphertext n q) :
    ZMod q :=
  ct.body - ct.mask ⬝ᵥ s

instance {n q : ℕ} : Add (LWECiphertext n q) :=
  ⟨fun c₁ c₂ => ⟨c₁.mask + c₂.mask, c₁.body + c₂.body⟩⟩
instance {n q : ℕ} : Sub (LWECiphertext n q) :=
  ⟨fun c₁ c₂ => ⟨c₁.mask - c₂.mask, c₁.body - c₂.body⟩⟩

/-- Mask component of `LWECiphertext` addition. -/
@[simp] theorem LWECiphertext.mask_add {n q : ℕ} (c₁ c₂ : LWECiphertext n q) :
    (c₁ + c₂).mask = c₁.mask + c₂.mask := rfl
/-- Body component of `LWECiphertext` addition. -/
@[simp] theorem LWECiphertext.body_add {n q : ℕ} (c₁ c₂ : LWECiphertext n q) :
    (c₁ + c₂).body = c₁.body + c₂.body := rfl
/-- Mask component of `LWECiphertext` subtraction. -/
@[simp] theorem LWECiphertext.mask_sub {n q : ℕ} (c₁ c₂ : LWECiphertext n q) :
    (c₁ - c₂).mask = c₁.mask - c₂.mask := rfl
/-- Body component of `LWECiphertext` subtraction. -/
@[simp] theorem LWECiphertext.body_sub {n q : ℕ} (c₁ c₂ : LWECiphertext n q) :
    (c₁ - c₂).body = c₁.body - c₂.body := rfl

/-- Phase additivity of `LWECiphertext` addition. -/
@[simp] theorem LWECiphertext.phase_add {n q : ℕ} (s : Fin n → ZMod q)
    (ct₁ ct₂ : LWECiphertext n q) :
    (ct₁ + ct₂).phase s = ct₁.phase s + ct₂.phase s := by
  simp only [LWECiphertext.phase, LWECiphertext.mask_add, LWECiphertext.body_add, add_dotProduct]
  ring

/-- Phase subtractivity of `LWECiphertext` subtraction. -/
@[simp] theorem LWECiphertext.phase_sub {n q : ℕ} (s : Fin n → ZMod q)
    (ct₁ ct₂ : LWECiphertext n q) :
    (ct₁ - ct₂).phase s = ct₁.phase s - ct₂.phase s := by
  simp only [LWECiphertext.phase, LWECiphertext.mask_sub, LWECiphertext.body_sub, sub_dotProduct]
  ring

/-- Materialize the mask function of an `LWECiphertext` into a `Vector` buffer to avoid stacking
unmemoized closures during direct evaluation. -/
@[expose] def materializeLWECt {n q : ℕ} (ct : LWECiphertext n q) : LWECiphertext n q :=
  ⟨(Vector.ofFn ct.mask).get, ct.body⟩

/-- `materializeLWECt` is extensionally equal to the identity on `LWECiphertext n q`. -/
theorem materializeLWECt_eq {n q : ℕ} (ct : LWECiphertext n q) :
    materializeLWECt ct = ct := by
  cases ct
  exact LWECiphertext.ext (funext fun j => Vector.getElem_ofFn j.isLt) rfl

/-- Integer-weighted linear combination `∑ r, w r • cts r` of `k` scalar LWE ciphertexts. Under
direct call-by-value evaluation, callers should bind each `cts r` before calling `lweLinComb` to
avoid evaluating `cts r` separately in the `.mask` and `.body` sums. -/
@[expose] def lweLinComb {n q k : ℕ} (w : Fin k → ℤ) (cts : Fin k → LWECiphertext n q) :
    LWECiphertext n q where
  mask := ∑ r : Fin k, (w r : ZMod q) • (cts r).mask
  body := ∑ r : Fin k, (w r : ZMod q) * (cts r).body

/-- Exact phase linearity of `lweLinComb`. -/
theorem phase_lweLinComb {n q k : ℕ} (w : Fin k → ℤ) (cts : Fin k → LWECiphertext n q)
    (s : Fin n → ZMod q) :
    (lweLinComb w cts).phase s = ∑ r : Fin k, (w r : ZMod q) * (cts r).phase s := by
  simp only [LWECiphertext.phase, lweLinComb, sum_dotProduct, smul_dotProduct, smul_eq_mul,
    mul_sub, Finset.sum_sub_distrib]

/-- **Sample extraction (`sampleExtract`)**: extracts coefficient `0` of an RLWE ciphertext `ct`
over `Negacyclic (ZMod q) d` into a dimension-`d` LWE ciphertext under `S.coeffs`, with
`mask 0 = ct.mask.coeffs 0` and `mask j = -ct.mask.coeffs (d - j)` for `j > 0`. -/
def sampleExtract {d q : ℕ} [NeZero d] (ct : Ciphertext d q) : LWECiphertext d q where
  mask j :=
    if hj : j.val = 0 then ct.mask.coeffs 0
    else -ct.mask.coeffs ⟨d - j.val, by have := j.isLt; omega⟩
  body := ct.body.coeffs 0

theorem sampleExtract_mask {d q : ℕ} [NeZero d] (ct : Ciphertext d q) (j : Fin d) :
    (sampleExtract ct).mask j =
      if hj : j.val = 0 then ct.mask.coeffs 0
      else -ct.mask.coeffs ⟨d - j.val, by have := j.isLt; omega⟩ := by
  rfl

theorem sampleExtract_body {d q : ℕ} [NeZero d] (ct : Ciphertext d q) :
    (sampleExtract ct).body = ct.body.coeffs 0 := by
  rfl

/-- **Exact sample-extraction phase identity (`phase_sampleExtract`)**:
`(sampleExtract ct).phase S.coeffs = (ct.phase S).coeffs 0`. -/
theorem phase_sampleExtract {d q : ℕ} [NeZero d]
    (S : Negacyclic (ZMod q) d) (ct : Ciphertext d q) :
    (sampleExtract ct).phase S.coeffs = (ct.phase S).coeffs 0 := by
  simp only [LWECiphertext.phase, sampleExtract_mask, sampleExtract_body, Ciphertext.phase,
    Negacyclic.coeffs_sub, Pi.sub_apply, Negacyclic.coeffs_mul, negacyclicMul, Matrix.mulVec,
    dotProduct, rotMatrix, Matrix.of_apply, Fin.val_zero, Nat.le_zero, Nat.zero_sub, add_zero]
  congr 1

/-! ### 4. Base-`2^b` LWE Key-Switching -/

/-- A base-`2^b_ks` LWE key-switching key of gadget length `ℓ_ks` from dimension `d` to dimension
`n`, storing `d * ℓ_ks` scalar LWE ciphertexts encrypting `2^(r * b_ks) * S_in j` under `s_out`. -/
@[ext]
structure LWEKeySwitchKey (d n q ℓ_ks : ℕ) where
  /-- Key-switching ciphertext for source coordinate `j : Fin d` and gadget digit `r : Fin ℓ_ks`. -/
  entries : Fin d → Fin ℓ_ks → LWECiphertext n q

/-- Validity predicate for a base-`2^b_ks` LWE key-switching key from `S_in : Fin d → ZMod q` to
`s_out : Fin n → ZMod q` with integer errors `e_ksk`. -/
@[expose] def IsLWEKeySwitchKey {d n q ℓ_ks : ℕ} (b_ks : ℕ)
    (s_out : Fin n → ZMod q) (S_in : Fin d → ZMod q)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ) : Prop :=
  ∀ (j : Fin d) (r : Fin ℓ_ks),
    (ksk.entries j r).phase s_out = (2 ^ (r.val * b_ks) : ZMod q) * S_in j + (e_ksk j r : ZMod q)

/-- **Base-`2^b_ks` LWE key-switching (`lweKeySwitch`)**: decomposes each mask entry `ct.mask j` via
`Cslib.Radix.digit (2 ^ b_ks)` and switches a dimension-`d` LWE ciphertext under `S_in` to a
dimension-`n` LWE ciphertext under `s_out`. -/
def lweKeySwitch {d n q ℓ_ks : ℕ} (b_ks : ℕ)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (ct : LWECiphertext d q) : LWECiphertext n q where
  mask :=
    -∑ j : Fin d, ∑ r : Fin ℓ_ks,
      (Radix.digit (2 ^ b_ks) (ct.mask j).val r.val : ZMod q) • (ksk.entries j r).mask
  body :=
    ct.body - ∑ j : Fin d, ∑ r : Fin ℓ_ks,
      (Radix.digit (2 ^ b_ks) (ct.mask j).val r.val : ZMod q) * (ksk.entries j r).body

theorem lweKeySwitch_mask {d n q ℓ_ks : ℕ} (b_ks : ℕ)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (ct : LWECiphertext d q) :
    (lweKeySwitch b_ks ksk ct).mask =
      -∑ j : Fin d, ∑ r : Fin ℓ_ks,
        (Radix.digit (2 ^ b_ks) (ct.mask j).val r.val : ZMod q) • (ksk.entries j r).mask := by
  rfl

theorem lweKeySwitch_body {d n q ℓ_ks : ℕ} (b_ks : ℕ)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (ct : LWECiphertext d q) :
    (lweKeySwitch b_ks ksk ct).body =
      ct.body - ∑ j : Fin d, ∑ r : Fin ℓ_ks,
        (Radix.digit (2 ^ b_ks) (ct.mask j).val r.val : ZMod q) * (ksk.entries j r).body := by
  rfl

/-- Exact integer LWE key-switching noise scalar `∑ j, ∑ r, digit(a_in j, r) * e_ksk j r`. -/
@[expose] def lweKSNoise {d q ℓ_ks : ℕ} (b_ks : ℕ) (a_in : Fin d → ZMod q)
    (e_ksk : Fin d → Fin ℓ_ks → ℤ) : ℤ :=
  ∑ j : Fin d, ∑ r : Fin ℓ_ks, (Radix.digit (2 ^ b_ks) (a_in j).val r.val : ℤ) * e_ksk j r

/-- Base-`2^b` radix recomposition modulo `q` when `q ≤ 2 ^ (ℓ * b)`. -/
theorem radix_recompose_zmod {q : ℕ} [NeZero q] (b ℓ : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (x : ZMod q) :
    (∑ r : Fin ℓ, (2 ^ (r.val * b) : ZMod q) * (Radix.digit (2 ^ b) x.val r.val : ZMod q)) = x := by
  have hlt : x.val < (2 ^ b) ^ ℓ :=
    (ZMod.val_lt x).trans_le (by simpa only [← pow_mul, mul_comm b] using hq)
  have hnat : (∑ r : Fin ℓ, (2 ^ b) ^ r.val * Radix.digit (2 ^ b) x.val r.val) = x.val := by
    rw [Fin.sum_univ_eq_sum_range (fun r => (2 ^ b) ^ r * Radix.digit (2 ^ b) x.val r),
      Radix.sum_digit_mul_pow, Nat.mod_eq_of_lt hlt]
  simpa [← pow_mul, mul_comm b] using congrArg (Nat.cast : ℕ → ZMod q) hnat

/-- **Exact LWE key-switching phase identity (`phase_lweKeySwitch`)**:
under `q ≤ 2 ^ (ℓ_ks * b_ks)`, `lweKeySwitch` switches decryption phase from `S_in` to `s_out`
modulo `q` with exact integer error term `-lweKSNoise b_ks ct.mask e_ksk`. -/
theorem phase_lweKeySwitch {d n q ℓ_ks : ℕ} [NeZero q]
    (b_ks : ℕ) (hq : q ≤ 2 ^ (ℓ_ks * b_ks))
    (s_out : Fin n → ZMod q) (S_in : Fin d → ZMod q)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks s_out S_in ksk e_ksk) (ct : LWECiphertext d q) :
    (lweKeySwitch b_ks ksk ct).phase s_out =
      ct.phase S_in - (lweKSNoise b_ks ct.mask e_ksk : ZMod q) := by
  have hsum :
      (∑ j : Fin d, ∑ r : Fin ℓ_ks,
        (Radix.digit (2 ^ b_ks) (ct.mask j).val r.val : ZMod q) *
          ((ksk.entries j r).body - (ksk.entries j r).mask ⬝ᵥ s_out)) =
      ct.mask ⬝ᵥ S_in + (lweKSNoise b_ks ct.mask e_ksk : ZMod q) := by
    simp only [show ∀ j r, (ksk.entries j r).body - (ksk.entries j r).mask ⬝ᵥ s_out =
        (2 ^ (r.val * b_ks) : ZMod q) * S_in j + (e_ksk j r : ZMod q) from hksk,
      mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm _ (2 ^ (_ * b_ks) : ZMod q),
      ← Finset.sum_mul, radix_recompose_zmod b_ks ℓ_ks hq]
    simp [dotProduct, lweKSNoise]
  simp only [LWECiphertext.phase, lweKeySwitch_mask, lweKeySwitch_body, neg_dotProduct,
    sum_dotProduct, smul_dotProduct, sub_neg_eq_add]
  simp only [mul_sub, Finset.sum_sub_distrib] at hsum
  linear_combination -hsum

/-- **Sharp additive LWE key-switching noise bound (`abs_lweKSNoise_le`)**: whenever
`|e_ksk j r| ≤ B_lweks`, `|lweKSNoise b_ks a_in e_ksk| ≤ d * ℓ_ks * (2 ^ b_ks - 1) * B_lweks`. -/
theorem abs_lweKSNoise_le {d q ℓ_ks : ℕ} (b_ks B_lweks : ℕ) (a_in : Fin d → ZMod q)
    (e_ksk : Fin d → Fin ℓ_ks → ℤ) (he : ∀ j r, |e_ksk j r| ≤ B_lweks) :
    |lweKSNoise b_ks a_in e_ksk| ≤ (d * ℓ_ks * (2 ^ b_ks - 1 : ℕ) * B_lweks : ℕ) := by
  calc |lweKSNoise b_ks a_in e_ksk|
      ≤ ∑ j : Fin d, ∑ r : Fin ℓ_ks,
          |(Radix.digit (2 ^ b_ks) (a_in j).val r.val : ℤ) * e_ksk j r| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _j : Fin d, ∑ _r : Fin ℓ_ks, ((2 ^ b_ks - 1 : ℕ) : ℤ) * (B_lweks : ℤ) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun r _ => by
          rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
          exact mul_le_mul (Int.ofNat_le.mpr (Nat.le_sub_one_of_lt
            (Radix.digit_lt (Nat.two_pow_pos b_ks) _ _))) (he j r) (abs_nonneg _)
            (Int.natCast_nonneg _)
    _ = _ := by simp [Nat.cast_mul, mul_assoc]

/-! ### 5. Modulus Switching and End-to-End Programmable Bootstrapping (`pbs`) -/

/-- Coefficientwise nearest-integer modulus switch on a scalar LWE ciphertext from `q` to `q'`. -/
def lweModSwitch {n q : ℕ} (q' : ℕ) (ct : LWECiphertext n q) : LWECiphertext n q' where
  mask i := ZMod.modulusSwitch q' (ct.mask i)
  body := ZMod.modulusSwitch q' ct.body

theorem lweModSwitch_mask {n q : ℕ} (q' : ℕ) (ct : LWECiphertext n q) (i : Fin n) :
    (lweModSwitch q' ct).mask i = ZMod.modulusSwitch q' (ct.mask i) := by
  rfl

theorem lweModSwitch_body {n q : ℕ} (q' : ℕ) (ct : LWECiphertext n q) :
    (lweModSwitch q' ct).body = ZMod.modulusSwitch q' ct.body := by
  rfl

/-- **Scalar LWE modulus-switching phase rounding bound (`phase_lweModSwitch_error_le`)**:
for `0 < q` and any `q'` (including `q' = 0`), if `ct` has phase `(μ_q : ZMod q)` under binary
secret `s_in`, then `lweModSwitch q' ct` has an integer phase representative `μ_ms` satisfying
`|μ_ms - (q' / q) * μ_q| ≤ (1 + BitString.weight s_in) / 2`. Obtained directly from
`Cslib.Crypto.exists_moduleLWEModulusSwitch_phase_of_intCast` at polynomial degree `1`. -/
theorem phase_lweModSwitch_error_le {n q q' : ℕ} (hq : 0 < q)
    (s_in : Fin n → Bool) (ct : LWECiphertext n q) (μ_q : ℤ)
    (hct : ct.phase (binarySecret q s_in) = (μ_q : ZMod q)) :
    ∃ μ_ms : ℤ,
      (lweModSwitch q' ct).phase (binarySecret q' s_in) = (μ_ms : ZMod q') ∧
      |(μ_ms : ℚ) - (q' : ℚ) / q * μ_q| ≤ (1 + (BitString.weight s_in : ℚ)) / 2 := by
  let s_int : Fin n → Fin 1 → ℤ := fun j _ => ((s_in j).toNat : ℤ)
  have hinner {m : ℕ} (a : Fin n → ZMod m) :
      innerPoly (fun j (_ : Fin 1) => a j) (fun j l => (s_int j l : ZMod m)) 0 =
        a ⬝ᵥ binarySecret m s_in := by
    simp [innerPoly, negacyclicMul, rotMatrix, Matrix.mulVec, dotProduct, s_int, binarySecret]
  have he : (fun _ : Fin 1 => (μ_q : ZMod q)) =
      (fun _ => ct.body) - innerPoly (fun j _ => ct.mask j) (fun j l => (s_int j l : ZMod q)) :=
    funext fun i => by
      simpa only [Fin.eq_zero i, LWECiphertext.phase, Pi.sub_apply, hinner] using hct.symm
  obtain ⟨e', hph, hbd, _⟩ := Cslib.Crypto.exists_moduleLWEModulusSwitch_phase_of_intCast
    hq (fun j _ => ct.mask j, fun _ => ct.body) s_int (fun _ => μ_q) he
  exact ⟨e' 0,
    (by simpa only [LWECiphertext.phase, lweModSwitch, moduleLWEModulusSwitch, Pi.sub_apply, hinner]
      using congrFun hph 0),
    (by simpa [BitString.weight_eq_sum_toNat, s_int] using hbd 0)⟩

/-- **TFHE Programmable Bootstrapping (`pbs`)**: mod-switches `ct_in` from `q` to `2 * d`,
blind-rotates `testPoly f`, sample-extracts coefficient `0`, and key-switches from `S.coeffs` back
to `s_in`. -/
def pbs {d q ℓ ℓ_ks n : ℕ} [NeZero d] (b_g b_ks : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (f : ZMod (2 * d) → ZMod q) (ct_in : LWECiphertext n q) : LWECiphertext n q :=
  let ct_ms := lweModSwitch (2 * d) ct_in
  let acc := blindRotate b_g bk ct_ms.mask ct_ms.body (testPoly f)
  lweKeySwitch b_ks ksk (sampleExtract acc)

theorem pbs_eq {d q ℓ ℓ_ks n : ℕ} [NeZero d] (b_g b_ks : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (f : ZMod (2 * d) → ZMod q) (ct_in : LWECiphertext n q) :
    pbs b_g b_ks bk ksk f ct_in =
      lweKeySwitch b_ks ksk (sampleExtract (blindRotate b_g bk (lweModSwitch (2 * d) ct_in).mask
        (lweModSwitch (2 * d) ct_in).body (testPoly f))) := by
  rfl

/-- Input-independent worst-case output noise bound of `pbs`:
`n * (2 * ℓ * d * (2 ^ b_g - 1) * B_rgsw) + d * ℓ_ks * (2 ^ b_ks - 1) * B_lweks`. -/
@[expose] def pbsNoiseBound (n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks : ℕ) : ℕ :=
  n * (2 * ℓ * d * (2 ^ b_g - 1) * B_rgsw) + d * ℓ_ks * (2 ^ b_ks - 1) * B_lweks

/-- **Raw PBS phase and input-independent noise theorem (`phase_pbs`)**: links the mod-switched
phase `μ_ms` (within `(1 + BitString.weight s_in) / 2` of `(2 * d / q) * μ_q`) to the refreshed
LWE ciphertext encrypting `f μ_ms` with noise `≤ pbsNoiseBound` independent of input noise. -/
theorem phase_pbs {d q ℓ ℓ_ks n : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks B_rgsw B_lweks : ℕ)
    (hq_g : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bk : Fin n → RGSWCiphertext d q ℓ) (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsBootstrappingKey b_g S s_in bk e₀ e₁)
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ksk e_ksk)
    (he_ksk : ∀ j r, |e_ksk j r| ≤ B_lweks)
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f)
    (ct_in : LWECiphertext n q) (μ_q : ℤ)
    (hct : ct_in.phase (binarySecret q s_in) = (μ_q : ZMod q)) :
    ∃ (μ_ms e_out : ℤ),
      (lweModSwitch (2 * d) ct_in).phase (binarySecret (2 * d) s_in) = (μ_ms : ZMod (2 * d)) ∧
      |(μ_ms : ℚ) - (2 * d : ℚ) / q * μ_q| ≤ (1 + (BitString.weight s_in : ℚ)) / 2 ∧
      (pbs b_g b_ks bk ksk f ct_in).phase (binarySecret q s_in) =
        f (μ_ms : ZMod (2 * d)) + (e_out : ZMod q) ∧
      |e_out| ≤ (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks : ℕ) := by
  obtain ⟨μ_ms, hms_ph, hms_bd⟩ := phase_lweModSwitch_error_le (NeZero.pos q) s_in ct_in μ_q hct
  set ct_ms := lweModSwitch (2 * d) ct_in
  set acc := blindRotate b_g bk ct_ms.mask ct_ms.body (testPoly f)
  obtain ⟨e_br, hbr_ph, hbr_bd⟩ := phase_blindRotate_testPoly_coeff0 b_g B_rgsw hq_g S s_in bk
    e₀ e₁ hbk he₀ he₁ ct_ms.mask ct_ms.body f hf
  refine ⟨μ_ms, e_br.coeffs 0 - lweKSNoise b_ks (sampleExtract acc).mask e_ksk, hms_ph,
    by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hms_bd, ?_, ?_⟩
  · rw [pbs_eq, phase_lweKeySwitch b_ks hq_ks (binarySecret q s_in) S.coeffs ksk e_ksk hksk,
      phase_sampleExtract, hbr_ph, ← LWECiphertext.phase, hms_ph, coeffs_mapPoly,
      Int.coe_castRingHom, Int.cast_sub]
    ring
  · have hks_bd := abs_lweKSNoise_le b_ks B_lweks (sampleExtract acc).mask e_ksk he_ksk
    simp only [pbsNoiseBound, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hks_bd ⊢
    linarith [abs_sub (e_br.coeffs 0) (lweKSNoise b_ks (sampleExtract acc).mask e_ksk), hbr_bd 0]

/-- Convert a modulus-switch rounding error `|μ_ms - x| ≤ err` and a wrapped mod-`M` input
tolerance `∃ k_wrap, |x - (m.val + k_wrap * M)| ≤ tol` into a bounded integer offset `δ`
satisfying `|δ| ≤ tol + err` and `(μ_ms : ZMod M) = m + δ`. -/
theorem exists_offset_mod_eq {M : ℕ} [NeZero M] (μ_ms : ℤ) (m : ZMod M) (x tol err : ℚ)
    (hms : |(μ_ms : ℚ) - x| ≤ err)
    (htol : ∃ k_wrap : ℤ, |x - ((m.val : ℚ) + (k_wrap : ℚ) * (M : ℚ))| ≤ tol) :
    ∃ δ : ℤ, |(δ : ℚ)| ≤ tol + err ∧ (μ_ms : ZMod M) = m + (δ : ZMod M) := by
  obtain ⟨k_wrap, hk⟩ := htol
  refine ⟨μ_ms - ((m.val : ℤ) + k_wrap * (M : ℤ)), ?_, ?_⟩
  · rw [abs_le]
    simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_mul]
    constructor <;> linarith [abs_le.mp hms, abs_le.mp hk]
  · simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_mul,
      ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero, add_zero, add_sub_cancel]

/-- **End-to-end TFHE programmable bootstrapping correctness (`pbs_correct`)**: given any input LWE
ciphertext `ct_in` whose scaled phase `(2 * d / q) * μ_q` lies within tolerance `tol` of `m.val`,
and a negacyclic LUT `f` constant on `{m + δ | |δ| ≤ tol + (1 + BitString.weight s_in) / 2}`, `pbs`
outputs a fresh LWE ciphertext of `f m` under `s_in` with noise `≤ pbsNoiseBound` independent of
the input ciphertext's noise. -/
theorem pbs_correct {d q ℓ ℓ_ks n : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks B_rgsw B_lweks : ℕ)
    (hq_g : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bk : Fin n → RGSWCiphertext d q ℓ) (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsBootstrappingKey b_g S s_in bk e₀ e₁)
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ksk e_ksk)
    (he_ksk : ∀ j r, |e_ksk j r| ≤ B_lweks)
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f)
    (ct_in : LWECiphertext n q) (m : ZMod (2 * d)) (μ_q : ℤ) (tol : ℚ)
    (hct : ct_in.phase (binarySecret q s_in) = (μ_q : ZMod q))
    (htol : |(2 * d : ℚ) / q * μ_q - (m.val : ℚ)| ≤ tol)
    (hflat : ∀ δ : ℤ, |(δ : ℚ)| ≤ tol + (1 + (BitString.weight s_in : ℚ)) / 2 →
      f (m + (δ : ZMod (2 * d))) = f m) :
    ∃ e_out : ℤ,
      (pbs b_g b_ks bk ksk f ct_in).phase (binarySecret q s_in) = f m + (e_out : ZMod q) ∧
      |e_out| ≤ (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks : ℕ) := by
  obtain ⟨μ_ms, e_out, _, hms_bd, hpbs_ph, hpbs_bd⟩ :=
    phase_pbs b_g b_ks B_rgsw B_lweks hq_g hq_ks S s_in bk e₀ e₁ hbk he₀ he₁ ksk e_ksk hksk
      he_ksk f hf ct_in μ_q hct
  have : NeZero (2 * d) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne d)⟩
  obtain ⟨δ, hδ, hμ⟩ := exists_offset_mod_eq (M := 2 * d) μ_ms m ((2 * d : ℚ) / q * μ_q) tol
    ((1 + (BitString.weight s_in : ℚ)) / 2) hms_bd
    ⟨0, by simpa only [Int.cast_zero, zero_mul, add_zero] using htol⟩
  exact ⟨e_out, by rwa [hμ, hflat δ hδ] at hpbs_ph, hpbs_bd⟩

/-- Rescaling error bound for a `⌊q / p⌋`-scaled message `m * ⌊q / p⌋ + e` multiplied by `p / q`:
the distance to `m` is at most `(p / q) * |e| + m * (q % p) / q`. -/
theorem abs_scaled_div_sub_le {q p : ℕ} [NeZero q] (m : ℕ) (e : ℤ) :
    |(p : ℚ) / q * ((m : ℤ) * (q / p : ℕ) + e) - (m : ℚ)| ≤
      (p : ℚ) / q * |(e : ℚ)| + (m : ℚ) * ((q % p : ℕ) : ℚ) / q := by
  have hq_pos : (0 : ℚ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hdiv : (p : ℚ) * (q / p : ℕ) + ((q % p : ℕ) : ℚ) = q := by
    exact_mod_cast Nat.div_add_mod q p
  have hdiff : (p : ℚ) / q * ((m : ℤ) * (q / p : ℕ) + e) - (m : ℚ) =
      (p : ℚ) / q * e - (m : ℚ) * ((q % p : ℕ) : ℚ) / q := by
    field_simp
    push_cast
    linear_combination (m : ℚ) * hdiv
  rw [hdiff]
  simpa [abs_mul, abs_div] using abs_sub ((p : ℚ) / q * e) ((m : ℚ) * ((q % p : ℕ) : ℚ) / q)

/-- Existential corollary of `abs_scaled_div_sub_le` for any message space `2 * B` with `B ∣ d`:
for arbitrary `v : ℕ` (with `k_wrap = ⌊v * (d / B) / (2 * d)⌋`, or `0` at `d = 0`), when
`d ≠ 0 → |(e_in : ℚ)| ≤ B_in`, the scaled phase `(2 * d / q) * (v * (q / (2 * B)) + e_in)` lies
within `(2 * d / q) * B_in + (v * (d / B) * (q % (2 * B))) / q` of
`((v * (d / B) : ℕ) : ZMod (2 * d))` modulo `2 * d`. -/
theorem exists_abs_scaled_div_sub_le_of_dvd {B d q v : ℕ} [NeZero q] {e_in : ℤ} {B_in : ℚ}
    (hBd : B ∣ d) (hE : d ≠ 0 → |(e_in : ℚ)| ≤ B_in) :
    let w := d / B
    let mSlot : ZMod (2 * d) := ((v * w : ℕ) : ZMod (2 * d))
    ∃ k_wrap : ℤ,
      |(2 * d : ℚ) / q * (((v * (q / (2 * B)) : ℕ) : ℤ) + e_in : ℤ) -
        ((mSlot.val : ℚ) + (k_wrap : ℚ) * (2 * d : ℚ))| ≤
      (2 * d : ℚ) / q * B_in + ((v * w * (q % (2 * B)) : ℕ) : ℚ) / q := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨0, by simp⟩
  · set w := d / B
    refine ⟨((v * w / (2 * d) : ℕ) : ℤ), ?_⟩
    have h2Bd : 2 * B ∣ 2 * d := Nat.mul_dvd_mul_left 2 hBd
    have hw_eq : (2 * d) / (2 * B) = w := Nat.mul_div_mul_left d B two_pos
    have h2Mw : 2 * B * w = 2 * d := by
      rw [← hw_eq]
      exact Nat.mul_div_cancel' h2Bd
    have hm_val : ((((v * w : ℕ) : ZMod (2 * d))).val : ℚ) +
        (((v * w / (2 * d) : ℕ) : ℤ) : ℚ) * (2 * d : ℚ) = (v : ℚ) * w := by
      rw [ZMod.val_natCast, Int.cast_natCast]
      have hmd := congrArg (Nat.cast (R := ℚ)) (Nat.mod_add_div' (v * w) (2 * d))
      push_cast at hmd
      exact hmd
    have h := abs_scaled_div_sub_le (q := q) (p := 2 * B) v e_in
    have hw_mul : (w : ℚ) * (2 * B : ℚ) = 2 * d := by
      exact_mod_cast (by linarith [h2Mw] : w * (2 * B) = 2 * d)
    have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    have hscale :
        (2 * d : ℚ) / q * (((v * (q / (2 * B)) : ℕ) : ℤ) + e_in : ℤ) - (v * w : ℚ) =
        (w : ℚ) * ((2 * B : ℚ) / q * ((v : ℤ) * (q / (2 * B) : ℕ) + e_in : ℤ) - (v : ℚ)) := by
      push_cast
      rw [← hw_mul]
      field_simp
    have h1 : (w : ℚ) * (2 * B : ℚ) / q * |(e_in : ℚ)| ≤ (2 * d : ℚ) / q * B_in := by
      rw [hw_mul]
      exact mul_le_mul_of_nonneg_left (hE hd.ne') (by positivity)
    have h2 : (w : ℚ) * ((v : ℚ) * ((q % (2 * B) : ℕ) : ℚ) / q) =
        ((v * w * (q % (2 * B)) : ℕ) : ℚ) / q := by
      push_cast
      ring
    rw [hm_val, hscale, abs_mul, abs_of_nonneg (Nat.cast_nonneg w)]
    have h' := mul_le_mul_of_nonneg_left (by
      push_cast at h ⊢
      exact h) (Nat.cast_nonneg w)
    have hmul : (w : ℚ) * ((2 * B : ℚ) / q * |(e_in : ℚ)|) =
        (w : ℚ) * (2 * B : ℚ) / q * |(e_in : ℚ)| := by ring
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
    linarith [h', h1, h2, hmul]

/-- Specialization of `pbs_correct` for a `⌊q / (2 * d)⌋`-scaled input LWE ciphertext `ct_in` with
phase `m.val * ⌊q / (2 * d)⌋ + e_in`, giving the explicit input rounding-plus-noise tolerance
`(2 * d / q) * |e_in| + m.val * (q % (2 * d)) / q`. -/
theorem pbs_correct_of_scaled {d q ℓ ℓ_ks n : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks B_rgsw B_lweks : ℕ)
    (hq_g : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bk : Fin n → RGSWCiphertext d q ℓ) (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsBootstrappingKey b_g S s_in bk e₀ e₁)
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ksk e_ksk)
    (he_ksk : ∀ j r, |e_ksk j r| ≤ B_lweks)
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f)
    (ct_in : LWECiphertext n q) (m : ZMod (2 * d)) (e_in : ℤ)
    (hct : ct_in.phase (binarySecret q s_in) =
      (((m.val : ℤ) * (q / (2 * d) : ℕ) + e_in : ℤ) : ZMod q))
    (hflat : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ ((2 * d : ℚ) / q * |(e_in : ℚ)| +
          (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) / q) +
        (1 + (BitString.weight s_in : ℚ)) / 2 →
      f (m + (δ : ZMod (2 * d))) = f m) :
    ∃ e_out : ℤ,
      (pbs b_g b_ks bk ksk f ct_in).phase (binarySecret q s_in) = f m + (e_out : ZMod q) ∧
      |e_out| ≤ (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks : ℕ) :=
  pbs_correct b_g b_ks B_rgsw B_lweks hq_g hq_ks S s_in bk e₀ e₁ hbk he₀ he₁ ksk e_ksk
    hksk he_ksk f hf ct_in m ((m.val : ℤ) * (q / (2 * d) : ℕ) + e_in) _ hct
    (by simpa only [Nat.cast_mul, Nat.cast_ofNat, Int.cast_add, Int.cast_mul, Int.cast_natCast]
      using abs_scaled_div_sub_le (q := q) (p := 2 * d) m.val e_in)
    hflat

/-- **End-to-end PBS decoding correctness (`pbs_decode_correct`)**: when `f m` encodes
`outMsg : ZMod p` at scale `⌊q / p⌋` and the input-independent output noise budget satisfies
`2 * p * pbsNoiseBound ... + 2 * (p - 1) * (q % p) < q`, nearest-integer modulus-switch decoding
`ZMod.modulusSwitch p` recovers `outMsg` from the refreshed ciphertext `pbs ... ct_in`. -/
theorem pbs_decode_correct {d q ℓ ℓ_ks n p : ℕ} [NeZero d] [NeZero p]
    (b_g b_ks B_rgsw B_lweks : ℕ)
    (hq_g : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bk : Fin n → RGSWCiphertext d q ℓ) (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsBootstrappingKey b_g S s_in bk e₀ e₁)
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ksk e_ksk)
    (he_ksk : ∀ j r, |e_ksk j r| ≤ B_lweks)
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f)
    (ct_in : LWECiphertext n q) (m : ZMod (2 * d)) (μ_q : ℤ) (tol : ℚ) (outMsg : ZMod p)
    (hct : ct_in.phase (binarySecret q s_in) = (μ_q : ZMod q))
    (htol : |(2 * d : ℚ) / q * μ_q - (m.val : ℚ)| ≤ tol)
    (hflat : ∀ δ : ℤ, |(δ : ℚ)| ≤ tol + (1 + (BitString.weight s_in : ℚ)) / 2 →
      f (m + (δ : ZMod (2 * d))) = f m)
    (hfm : f m = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hbudget :
      2 * p * pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks + 2 * (p - 1) * (q % p) < q) :
    ZMod.modulusSwitch p ((pbs b_g b_ks bk ksk f ct_in).phase (binarySecret q s_in)) = outMsg := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨e_out, hpbs_ph, hpbs_bd⟩ := pbs_correct b_g b_ks B_rgsw B_lweks hq_g hq_ks S s_in bk
    e₀ e₁ hbk he₀ he₁ ksk e_ksk hksk he_ksk f hf ct_in m μ_q tol hct htol hflat
  rw [hpbs_ph, hfm, ← Int.cast_add, mul_comm (outMsg.val : ℤ)]
  exact Cslib.ForMathlib.ZMod.modulusSwitch_scale_add_val_eq hpbs_bd hbudget

end Cslib.Crypto.RLWE.TFHE
