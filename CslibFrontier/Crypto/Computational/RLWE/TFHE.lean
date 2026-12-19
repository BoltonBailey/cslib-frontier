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
2. **`n`-step CMux blind rotation** (`IsBootstrappingKey`, `blindRotate`, `phase_blindRotate`,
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
* `Cslib.Crypto.RLWE.TFHE.IsBootstrappingKey`, `Cslib.Crypto.RLWE.TFHE.blindRotate`: RGSW
  bootstrapping-key predicate and `n`-step CMux blind rotation.
* `Cslib.Crypto.RLWE.TFHE.LWECiphertext`, `Cslib.Crypto.RLWE.TFHE.LWECiphertext.phase`,
  `Cslib.Crypto.RLWE.TFHE.sampleExtract`: structured scalar LWE ciphertext, phase, and RLWE-to-LWE
  sample extraction.
* `Cslib.Crypto.RLWE.TFHE.LWEKeySwitchKey`, `Cslib.Crypto.RLWE.TFHE.IsLWEKeySwitchKey`,
  `Cslib.Crypto.RLWE.TFHE.lweKeySwitch`, `Cslib.Crypto.RLWE.TFHE.lweKSNoise`: base-`2^b` LWE
  key-switching key, switching operation, and integer noise term.
* `Cslib.Crypto.RLWE.TFHE.binarySecret`, `Cslib.Crypto.RLWE.TFHE.lweModSwitch`,
  `Cslib.Crypto.RLWE.TFHE.pbs`, `Cslib.Crypto.RLWE.TFHE.pbsNoiseBound`: binary secret lifting,
  LWE modulus switching, end-to-end programmable bootstrapping, and input-independent noise bound.

## Main results

* `Cslib.Crypto.RLWE.TFHE.coeffs_zero_negacyclicMonomial_mul_testPoly`: negacyclic test-polynomial
  rotation places `f x` at coefficient `0`.
* `Cslib.Crypto.RLWE.TFHE.phase_blindRotate`,
  `Cslib.Crypto.RLWE.TFHE.phase_blindRotate_testPoly_coeff0`: `n`-step CMux blind-rotation phase
  and purely additive noise bound `≤ n * (2 * ℓ * d * (2 ^ b_g - 1) * B_rgsw)`.
* `Cslib.Crypto.RLWE.TFHE.phase_sampleExtract`: exact RLWE-to-LWE sample-extraction phase identity.
* `Cslib.Crypto.RLWE.TFHE.phase_lweKeySwitch`, `Cslib.Crypto.RLWE.TFHE.abs_lweKSNoise_le`: exact
  LWE key-switching phase identity and sharp noise bound `≤ d * ℓ_ks * (2 ^ b_ks - 1) * B_lweks`.
* `Cslib.Crypto.RLWE.TFHE.phase_lweModSwitch_error_le`: scalar LWE modulus-switching rounding bound
  `≤ (1 + BitString.weight s_in) / 2`.
* `Cslib.Crypto.RLWE.TFHE.phase_pbs`, `Cslib.Crypto.RLWE.TFHE.pbs_correct`,
  `Cslib.Crypto.RLWE.TFHE.pbs_correct_of_scaled`, `Cslib.Crypto.RLWE.TFHE.pbs_decode_correct`:
  end-to-end programmable bootstrapping correctness, input-independent output noise bound, and
  rounded `ZMod.modulusSwitch p` decoding correctness.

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
  let j₀ : Fin d := ⟨x.val % d, Nat.mod_lt x.val hd⟩
  have hsum : negacyclicMonomial (2 * d - x.val) * testPoly f =
      ∑ j : Fin d, f (j.val : ZMod (2 * d)) • negacyclicMonomial (2 * d - x.val + j.val) := by
    conv_lhs => rw [eq_sum_coeffs_smul_negacyclicMonomial (testPoly f)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeffs_testPoly, mul_smul_comm, ← negacyclicMonomial_add]
  rw [hsum, Negacyclic.coeffs_sum, Finset.sum_apply, Finset.sum_eq_single j₀]
  · simp only [Negacyclic.coeffs_smul, Pi.smul_apply, coeffs_negacyclicMonomial, Fin.val_zero,
      smul_eq_mul]
    by_cases hlt : x.val < d
    · have hj0 : j₀.val = x.val := Nat.mod_eq_of_lt hlt
      have he : 2 * d - x.val + j₀.val = 2 * d := by omega
      rw [he]
      simp only [Nat.mul_mod_left, Nat.mul_div_cancel 2 hd, ↓reduceIte, hj0, ZMod.natCast_zmod_val]
      ring
    · have hj0 : j₀.val = x.val - d := by
        change x.val % d = x.val - d
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have he : 2 * d - x.val + j₀.val = d := by omega
      have hcast : ((j₀.val : ℕ) : ZMod (2 * d)) + (d : ZMod (2 * d)) = x := by
        rw [← Nat.cast_add, show j₀.val + d = x.val by omega, ZMod.natCast_zmod_val]
      rw [he]
      simp only [Nat.mod_self, Nat.div_self hd, ↓reduceIte, pow_one, mul_neg_one]
      exact (hf _).symm.trans (congrArg f hcast)
  · intro j _ hj
    simp only [Negacyclic.coeffs_smul, Pi.smul_apply, coeffs_negacyclicMonomial, Fin.val_zero,
      smul_eq_mul]
    have hne : (2 * d - x.val + j.val) % d ≠ 0 := by
      intro h0
      apply hj
      ext
      obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h0
      have ht12 : t = 1 ∨ t = 2 := by
        have hpos : 0 < d * t := by omega
        have hlt3 : d * t < d * 3 := by have := j.isLt; omega
        have h1 : 1 ≤ t := by nlinarith
        have h2 : t < 3 := by nlinarith
        omega
      rcases ht12 with rfl | rfl
      · change j.val = x.val % d
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      · change j.val = x.val % d
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
    simp [hne]
  · intro hj
    exact absurd (Finset.mem_univ j₀) hj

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

/-- **`n`-step CMux blind rotation (`blindRotate`)**: initializes the accumulator to
`⟨0, X^{-b} * tv⟩` and folds `rgswCMux b_g ℓ (bk i) acc (acc.mulConst (X^{a_i}))` over
`i : Fin n`. -/
def blindRotate {d q ℓ n : ℕ} (b_g : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ) (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d))
    (tv : Negacyclic (ZMod q) d) : Ciphertext d q :=
  Fin.foldl n
    (fun acc i => rgswCMux b_g ℓ (bk i) acc (acc.mulConst (negacyclicMonomial (a i).val)))
    ⟨0, negacyclicMonomial (2 * d - b.val) * tv⟩

theorem blindRotate_eq {d q ℓ n : ℕ} (b_g : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ) (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d))
    (tv : Negacyclic (ZMod q) d) :
    blindRotate b_g bk a b tv =
      Fin.foldl n
        (fun acc i => rgswCMux b_g ℓ (bk i) acc (acc.mulConst (negacyclicMonomial (a i).val)))
        ⟨0, negacyclicMonomial (2 * d - b.val) * tv⟩ := by
  rfl

/-- Multiplying `X^{-x}` by `X^y` in `Negacyclic (ZMod q) d` produces `X^{-(x - y)}` modulo
`2 * d`. -/
theorem negacyclicMonomial_step_exp {d q : ℕ} [NeZero d] (x y : ZMod (2 * d)) :
    negacyclicMonomial (R := ZMod q) (d := d) y.val * negacyclicMonomial (2 * d - x.val) =
      negacyclicMonomial (2 * d - (x - y).val) := by
  have hd : 0 < d := NeZero.pos d
  let : NeZero (2 * d) := ⟨by omega⟩
  have hx : x.val < 2 * d := ZMod.val_lt x
  have hxy : (x - y).val < 2 * d := ZMod.val_lt (x - y)
  have hmod : (y.val + (2 * d - x.val)) % (2 * d) = (2 * d - (x - y).val) % (2 * d) := by
    have hcast : ((y.val + (2 * d - x.val) : ℕ) : ZMod (2 * d)) =
        ((2 * d - (x - y).val : ℕ) : ZMod (2 * d)) := by
      rw [Nat.cast_add, Nat.cast_sub hx.le, Nat.cast_sub hxy.le, ZMod.natCast_self, zero_sub,
        zero_sub, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      ring
    simpa only [ZMod.val_natCast] using congrArg ZMod.val hcast
  rw [← negacyclicMonomial_add, ← negacyclicMonomial_mod_two_mul, hmod,
    negacyclicMonomial_mod_two_mul]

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
  by_cases hd : d = 0
  · subst hd
    exact ⟨0, by ext i; exact i.elim0, fun i => i.elim0⟩
  have : NeZero d := ⟨hd⟩
  induction n with
  | zero =>
    refine ⟨0, ?_, fun i => by simp⟩
    simp [blindRotate_eq, Ciphertext.phase, dotProduct]
  | succ k ih =>
    obtain ⟨e_prev, hprev_ph, hprev_bd⟩ := ih (Fin.init s_in) (Fin.init bk) (Fin.init e₀)
      (Fin.init e₁) (fun r => hbk r.castSucc) (fun r => he₀ r.castSucc) (fun r => he₁ r.castSucc)
      (Fin.init a)
    let acc := blindRotate b_g (Fin.init bk) (Fin.init a) b tv
    let a_k := a (Fin.last k)
    let bit := s_in (Fin.last k)
    let acc₁ := acc.mulConst (negacyclicMonomial a_k.val)
    let accExp := b - Fin.init a ⬝ᵥ binarySecret (2 * d) (Fin.init s_in)
    let e_ext := rgswExtNoise b_g ℓ (acc₁ - acc) (e₀ (Fin.last k)) (e₁ (Fin.last k))
    let e_rot := if bit then negacyclicMonomial a_k.val * e_prev else e_prev
    have hstep : blindRotate b_g bk a b tv = rgswCMux b_g ℓ (bk (Fin.last k)) acc acc₁ := by
      simpa only [blindRotate_eq, acc, acc₁, a_k, Fin.init] using
        Fin.foldl_succ_last
          (fun ct i => rgswCMux b_g ℓ (bk i) ct (ct.mulConst (negacyclicMonomial (a i).val)))
          ⟨0, negacyclicMonomial (2 * d - b.val) * tv⟩
    have hcmux := phase_rgswCMux_bool b_g ℓ B_rgsw hq S bit (bk (Fin.last k))
      (e₀ (Fin.last k)) (e₁ (Fin.last k)) (hbk (Fin.last k)) (he₀ (Fin.last k)) (he₁ (Fin.last k))
      acc acc₁
    have hdot : b - a ⬝ᵥ binarySecret (2 * d) s_in = accExp - if bit then a_k else 0 := by
      simp only [accExp, dotProduct, Fin.sum_univ_castSucc, Fin.init, binarySecret]
      cases hbit : bit
      · simp [bit, hbit]
      · simp only [bit, hbit, Bool.toNat_true, Nat.cast_one, mul_one, ↓reduceIte]
        ring
    refine ⟨e_rot + e_ext, ?_, fun i => ?_⟩
    · rw [hstep, hcmux.1, hdot]
      dsimp only [e_rot]
      cases bit
      · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, map_add]
        rw [hprev_ph, add_assoc]
      · have hph1 : acc₁.phase S = negacyclicMonomial (2 * d - (accExp - a_k).val) * tv +
            castPoly (negacyclicMonomial a_k.val * e_prev) := by
          rw [Ciphertext.phase_mulConst, hprev_ph, mul_add, ← mul_assoc,
            negacyclicMonomial_step_exp, map_mul, mapPoly_negacyclicMonomial]
        simp only [↓reduceIte, map_add]
        rw [hph1, add_assoc]
    · have hbase : |e_rot.coeffs i| ≤ (k : ℤ) * (2 * ℓ * d * (2 ^ b_g - 1 : ℕ) * B_rgsw) := by
        dsimp only [e_rot]
        cases bit
        · exact hprev_bd i
        · exact abs_negacyclicMonomial_mul_le a_k.val hprev_bd i
      rw [Negacyclic.coeffs_add, Pi.add_apply]
      have hle :=
        (abs_add_le (e_rot.coeffs i) (e_ext.coeffs i)).trans (add_le_add hbase (hcmux.2 i))
      refine hle.trans_eq ?_
      push_cast
      ring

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
  refine ⟨e_br, ?_, hbd⟩
  rw [hph, Negacyclic.coeffs_add, Pi.add_apply,
    coeffs_zero_negacyclicMonomial_mul_testPoly f hf]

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
    dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [rotMatrix, Matrix.of_apply, Fin.val_zero, Nat.le_zero, Nat.zero_sub, add_zero]
  split_ifs <;> rfl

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

private theorem radix_recompose_zmod {q : ℕ} [NeZero q] (b ℓ : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (x : ZMod q) :
    (∑ r : Fin ℓ, (2 ^ (r.val * b) : ZMod q) * (Radix.digit (2 ^ b) x.val r.val : ZMod q)) = x := by
  have hlt : x.val < (2 ^ b) ^ ℓ := by
    rw [← pow_mul, mul_comm b ℓ]
    exact lt_of_lt_of_le (ZMod.val_lt x) hq
  have hnat : (∑ r : Fin ℓ, (2 ^ b) ^ r.val * Radix.digit (2 ^ b) x.val r.val) = x.val := by
    rw [Fin.sum_univ_eq_sum_range (fun r => (2 ^ b) ^ r * Radix.digit (2 ^ b) x.val r),
      Radix.sum_digit_mul_pow, Nat.mod_eq_of_lt hlt]
  have hcast := congrArg (fun n : ℕ => (n : ZMod q)) hnat
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_zmod_val,
    ← pow_mul] at hcast
  conv_rhs => rw [← hcast]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_comm b r.val]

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
  let u : Fin d → Fin ℓ_ks → ℕ := fun j r => Radix.digit (2 ^ b_ks) (ct.mask j).val r.val
  have hdot :
      (∑ j : Fin d, ∑ r : Fin ℓ_ks, (u j r : ZMod q) • (ksk.entries j r).mask) ⬝ᵥ s_out =
        ∑ j : Fin d, ∑ r : Fin ℓ_ks, (u j r : ZMod q) * ((ksk.entries j r).mask ⬝ᵥ s_out) := by
    simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Finset.mul_sum, mul_assoc]
  have hsum :
      (∑ j : Fin d, ∑ r : Fin ℓ_ks, (u j r : ZMod q) * (ksk.entries j r).body) -
        (∑ j : Fin d, ∑ r : Fin ℓ_ks, (u j r : ZMod q) • (ksk.entries j r).mask) ⬝ᵥ s_out =
      ct.mask ⬝ᵥ S_in + (lweKSNoise b_ks ct.mask e_ksk : ZMod q) := by
    rw [hdot, ← Finset.sum_sub_distrib]
    calc
      ∑ j : Fin d, ((∑ r : Fin ℓ_ks, (u j r : ZMod q) * (ksk.entries j r).body) -
          ∑ r : Fin ℓ_ks, (u j r : ZMod q) * ((ksk.entries j r).mask ⬝ᵥ s_out))
          = ∑ j : Fin d, ∑ r : Fin ℓ_ks, (u j r : ZMod q) * (ksk.entries j r).phase s_out := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun r _ => ?_
            simp only [LWECiphertext.phase]
            ring
      _ = ∑ j : Fin d, ∑ r : Fin ℓ_ks,
            ((2 ^ (r.val * b_ks) : ZMod q) * (u j r : ZMod q) * S_in j +
              (u j r : ZMod q) * (e_ksk j r : ZMod q)) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
            rw [hksk j r]
            ring
      _ = (∑ j : Fin d, (∑ r : Fin ℓ_ks,
              (2 ^ (r.val * b_ks) : ZMod q) * (u j r : ZMod q)) * S_in j) +
            (lweKSNoise b_ks ct.mask e_ksk : ZMod q) := by
            simp only [Finset.sum_add_distrib, Finset.sum_mul, lweKSNoise, Int.cast_sum,
              Int.cast_mul, Int.cast_natCast]
            rfl
      _ = ct.mask ⬝ᵥ S_in + (lweKSNoise b_ks ct.mask e_ksk : ZMod q) := by
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [radix_recompose_zmod b_ks ℓ_ks hq (ct.mask j)]
  simp only [LWECiphertext.phase, lweKeySwitch_mask, lweKeySwitch_body, neg_dotProduct,
    sub_neg_eq_add]
  linear_combination -hsum

/-- **Sharp additive LWE key-switching noise bound (`abs_lweKSNoise_le`)**: whenever
`|e_ksk j r| ≤ B_lweks`, `|lweKSNoise b_ks a_in e_ksk| ≤ d * ℓ_ks * (2 ^ b_ks - 1) * B_lweks`. -/
theorem abs_lweKSNoise_le {d q ℓ_ks : ℕ} (b_ks B_lweks : ℕ) (a_in : Fin d → ZMod q)
    (e_ksk : Fin d → Fin ℓ_ks → ℤ) (he : ∀ j r, |e_ksk j r| ≤ B_lweks) :
    |lweKSNoise b_ks a_in e_ksk| ≤ (d * ℓ_ks * (2 ^ b_ks - 1 : ℕ) * B_lweks : ℕ) := by
  dsimp only [lweKSNoise]
  calc
    |∑ j : Fin d, ∑ r : Fin ℓ_ks, (Radix.digit (2 ^ b_ks) (a_in j).val r.val : ℤ) * e_ksk j r|
        ≤ ∑ j : Fin d,
            |∑ r : Fin ℓ_ks, (Radix.digit (2 ^ b_ks) (a_in j).val r.val : ℤ) * e_ksk j r| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin d, ∑ r : Fin ℓ_ks,
          |(Radix.digit (2 ^ b_ks) (a_in j).val r.val : ℤ) * e_ksk j r| :=
        Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin d, ∑ _r : Fin ℓ_ks, ((2 ^ b_ks - 1 : ℕ) : ℤ) * (B_lweks : ℤ) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun r _ => by
          have hu : |(Radix.digit (2 ^ b_ks) (a_in j).val r.val : ℤ)| ≤
              ((2 ^ b_ks - 1 : ℕ) : ℤ) := by
            rw [abs_of_nonneg (Int.natCast_nonneg _)]
            exact Int.ofNat_le.mpr
              (Nat.le_sub_one_of_lt (Radix.digit_lt (Nat.two_pow_pos b_ks) _ _))
          rw [abs_mul]
          exact mul_le_mul hu (he j r) (abs_nonneg _) (Int.natCast_nonneg _)
    _ = ((d * ℓ_ks * (2 ^ b_ks - 1 : ℕ) * B_lweks : ℕ) : ℤ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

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
for `0 < q` and `0 < q'`, if `ct` has phase `(μ_q : ZMod q)` under binary secret `s_in`, then
`lweModSwitch q' ct` has an integer phase representative `μ_ms` satisfying
`|μ_ms - (q' / q) * μ_q| ≤ (1 + BitString.weight s_in) / 2`. Obtained directly from
`Cslib.Crypto.exists_moduleLWEModulusSwitch_phase_of_intCast` at polynomial degree `1`. -/
theorem phase_lweModSwitch_error_le {n q q' : ℕ} (hq : 0 < q) (hq' : 0 < q')
    (s_in : Fin n → Bool) (ct : LWECiphertext n q) (μ_q : ℤ)
    (hct : ct.phase (binarySecret q s_in) = (μ_q : ZMod q)) :
    ∃ μ_ms : ℤ,
      (lweModSwitch q' ct).phase (binarySecret q' s_in) = (μ_ms : ZMod q') ∧
      |(μ_ms : ℚ) - (q' : ℚ) / q * μ_q| ≤ (1 + (BitString.weight s_in : ℚ)) / 2 := by
  let mct : ModuleLWECiphertext n 1 q := (fun j _ => ct.mask j, fun _ => ct.body)
  let s_int : Fin n → Fin 1 → ℤ := fun j _ => ((s_in j).toNat : ℤ)
  have hinner {m : ℕ} (a : Fin n → ZMod m) :
      innerPoly (fun j (_ : Fin 1) => a j) (fun j l => (s_int j l : ZMod m)) 0 =
        a ⬝ᵥ binarySecret m s_in := by
    simp [innerPoly, negacyclicMul, rotMatrix, Matrix.mulVec, dotProduct, s_int, binarySecret]
  have he : (fun _ : Fin 1 => (μ_q : ZMod q)) =
      mct.2 - innerPoly mct.1 (fun j l => (s_int j l : ZMod q)) := by
    funext i
    fin_cases i
    change (μ_q : ZMod q) =
      ct.body - innerPoly (fun j (_ : Fin 1) => ct.mask j) (fun j l => (s_int j l : ZMod q)) 0
    rw [hinner]
    exact hct.symm
  obtain ⟨e', hph, hbd, _⟩ :=
    Cslib.Crypto.exists_moduleLWEModulusSwitch_phase_of_intCast hq hq' mct s_int (fun _ => μ_q) he
  have hwt : (∑ j : Fin n, ∑ l : Fin 1, |(s_int j l : ℚ)|) = (BitString.weight s_in : ℚ) := by
    rw [BitString.weight_eq_sum_toNat, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [s_int]
  refine ⟨e' 0, ?_, by simpa only [hwt] using hbd 0⟩
  have h0 := congrFun hph 0
  change ZMod.modulusSwitch q' ct.body -
      innerPoly (fun j (_ : Fin 1) => ZMod.modulusSwitch q' (ct.mask j))
        (fun j l => (s_int j l : ZMod q')) 0 = (e' 0 : ZMod q') at h0
  rw [hinner] at h0
  exact h0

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
  have hd_pos : 0 < 2 * d := by have := NeZero.pos d; omega
  obtain ⟨μ_ms, hms_ph, hms_bd⟩ :=
    phase_lweModSwitch_error_le (NeZero.pos q) hd_pos s_in ct_in μ_q hct
  set ct_ms := lweModSwitch (2 * d) ct_in
  set acc := blindRotate b_g bk ct_ms.mask ct_ms.body (testPoly f)
  obtain ⟨e_br, hbr_ph, hbr_bd⟩ := phase_blindRotate_testPoly_coeff0 b_g B_rgsw hq_g S s_in bk
    e₀ e₁ hbk he₀ he₁ ct_ms.mask ct_ms.body f hf
  have hbr0 : (acc.phase S).coeffs 0 = f (μ_ms : ZMod (2 * d)) + (castPoly e_br).coeffs 0 := by
    rw [← hms_ph]
    exact hbr_ph
  have hext : (sampleExtract acc).phase S.coeffs = (acc.phase S).coeffs 0 :=
    phase_sampleExtract S acc
  have hks_ph := phase_lweKeySwitch b_ks hq_ks (binarySecret q s_in) S.coeffs ksk e_ksk hksk
    (sampleExtract acc)
  have hks_bd := abs_lweKSNoise_le b_ks B_lweks (sampleExtract acc).mask e_ksk he_ksk
  set e_ks := lweKSNoise b_ks (sampleExtract acc).mask e_ksk
  refine ⟨μ_ms, e_br.coeffs 0 - e_ks, hms_ph,
    by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hms_bd, ?_, ?_⟩
  · rw [pbs_eq, hks_ph, hext, hbr0, coeffs_mapPoly, Int.coe_castRingHom, Int.cast_sub]
    ring
  · calc
      |e_br.coeffs 0 - e_ks| ≤ |e_br.coeffs 0| + |e_ks| := abs_sub _ _
      _ ≤ (n * (2 * ℓ * d * (2 ^ b_g - 1 : ℕ) * B_rgsw) : ℤ) +
            (d * ℓ_ks * (2 ^ b_ks - 1 : ℕ) * B_lweks : ℕ) :=
          add_le_add (hbr_bd 0) hks_bd
      _ = (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks : ℕ) := by
          simp only [pbsNoiseBound, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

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
    phase_pbs b_g b_ks B_rgsw B_lweks hq_g hq_ks S s_in bk e₀ e₁ hbk he₀ he₁ ksk e_ksk hksk he_ksk
      f hf ct_in μ_q hct
  let δ : ℤ := μ_ms - (m.val : ℤ)
  have hδ_le : |(δ : ℚ)| ≤ tol + (1 + (BitString.weight s_in : ℚ)) / 2 := by
    have hsub : (δ : ℚ) = ((μ_ms : ℚ) - (2 * d : ℚ) / q * μ_q) +
        ((2 * d : ℚ) / q * μ_q - (m.val : ℚ)) := by
      dsimp only [δ]; push_cast; ring
    rw [hsub]
    exact (abs_add_le _ _).trans (by linarith [hms_bd, htol])
  have hm_eq : m + (δ : ZMod (2 * d)) = (μ_ms : ZMod (2 * d)) := by
    dsimp only [δ]
    rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
    ring
  refine ⟨e_out, ?_, hpbs_bd⟩
  rwa [← hm_eq, hflat δ hδ_le] at hpbs_ph

/-- Rescaling error bound for a `⌊q / p⌋`-scaled message `m * ⌊q / p⌋ + e` multiplied by `p / q`:
the distance to `m` is at most `(p / q) * |e| + m * (q % p) / q`. -/
theorem abs_scaled_div_sub_le {q p : ℕ} [NeZero q] (m : ℕ) (e : ℤ) :
    |(p : ℚ) / q * ((m : ℤ) * (q / p : ℕ) + e) - (m : ℚ)| ≤
      (p : ℚ) / q * |(e : ℚ)| + (m : ℚ) * ((q % p : ℕ) : ℚ) / q := by
  have hq_pos : (0 : ℚ) < q := by exact_mod_cast NeZero.pos q
  have hdiv : (p : ℚ) * (q / p : ℕ) + ((q % p : ℕ) : ℚ) = q := by
    exact_mod_cast Nat.div_add_mod q p
  have hdiff : (p : ℚ) / q * ((m : ℤ) * (q / p : ℕ) + e) - (m : ℚ) =
      (p : ℚ) / q * e - (m : ℚ) * ((q % p : ℕ) : ℚ) / q := by
    have hsub : (p : ℚ) * (q / p : ℕ) - q = -((q % p : ℕ) : ℚ) := by linarith [hdiv]
    calc
      (p : ℚ) / q * ((m : ℚ) * (q / p : ℕ) + e) - (m : ℚ)
          = (m : ℚ) * ((p : ℚ) * (q / p : ℕ) - q) / q + (p : ℚ) / q * e := by
            field_simp [hq_pos.ne']; ring
      _ = (p : ℚ) / q * e - (m : ℚ) * ((q % p : ℕ) : ℚ) / q := by
          rw [hsub]; ring
  rw [hdiff]
  calc
    |(p : ℚ) / q * e - (m : ℚ) * ((q % p : ℕ) : ℚ) / q|
        ≤ |(p : ℚ) / q * e| + |(m : ℚ) * ((q % p : ℕ) : ℚ) / q| := abs_sub _ _
    _ = (p : ℚ) / q * |(e : ℚ)| + (m : ℚ) * ((q % p : ℕ) : ℚ) / q := by
        congr 1
        · rw [abs_mul, abs_of_nonneg (by positivity)]
        · rw [abs_of_nonneg (by positivity)]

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
      |e_out| ≤ (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks : ℕ) := by
  have htol : |(2 * d : ℚ) / q * (((m.val : ℤ) * (q / (2 * d) : ℕ) + e_in : ℤ) : ℚ) -
      (m.val : ℚ)| ≤
      (2 * d : ℚ) / q * |(e_in : ℚ)| + (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) / q := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Int.cast_add, Int.cast_mul, Int.cast_natCast] using
      abs_scaled_div_sub_le (q := q) (p := 2 * d) m.val e_in
  exact pbs_correct b_g b_ks B_rgsw B_lweks hq_g hq_ks S s_in bk e₀ e₁ hbk he₀ he₁ ksk e_ksk
    hksk he_ksk f hf ct_in m ((m.val : ℤ) * (q / (2 * d) : ℕ) + e_in) _ hct htol hflat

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
  obtain ⟨e_out, hpbs_ph, hpbs_bd⟩ :=
    pbs_correct b_g b_ks B_rgsw B_lweks hq_g hq_ks S s_in bk e₀ e₁ hbk he₀ he₁ ksk e_ksk hksk
      he_ksk f hf ct_in m μ_q tol hct htol hflat
  have hM : |((outMsg.val : ℕ) : ℤ)| ≤ ((p - 1 : ℕ) : ℤ) := by
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast Nat.le_sub_one_of_lt (ZMod.val_lt outMsg)
  have hb : 2 * (p * pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks + q % p * (p - 1)) < q := by
    rw [show 2 * (p * pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks + q % p * (p - 1)) =
      2 * p * pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks + 2 * (p - 1) * (q % p) by ring]
    exact hbudget
  rw [hpbs_ph, hfm, ← Int.cast_add, mul_comm ((outMsg.val : ℕ) : ℤ),
    ZMod.modulusSwitch_scale_add_eq hM hpbs_bd hb, Int.cast_natCast, ZMod.natCast_zmod_val]

end Cslib.Crypto.RLWE.TFHE
