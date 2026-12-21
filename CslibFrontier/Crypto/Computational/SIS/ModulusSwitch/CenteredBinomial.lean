/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SIS.ModulusSwitch.Failure
public import CslibFrontier.Crypto.Computational.SIS.ModuleEncryption.Sampling
public import CslibFrontier.Crypto.Computational.SIS.ModuleEncryption.Sampling.Concentration
public import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-!
# Growing centered-binomial parameters for switched Module-LWE correctness

These original sufficient parameters concern correctness of the existing sampled encryption
experiment. Rank and degree both grow, the moduli have explicit polynomial bounds, and the
same sampled secret generates the key and decrypts the switched ciphertext. No small-secret
hardness assumption, security reduction, or complete native encryption certificate is claimed.

## Main definitions

* `moduleLWECBDRadius`: the target decoding radius.
* `moduleLWECBDWidth`: the width of a target modulus strictly above its decoding margin.

## Main results

* `computableInPolyTime_moduleLWECBDWidth`: the uniform unary parameter certificate.
* `moduleLWECBD_modulus_le`, `moduleLWECBD_sourceModulus_le`: cubic modulus bounds.
* `toOuterMeasure_moduleLWECBD_switch_failure_le`: the actual failure is at most
  `4 (2t+1) t exp(-t)` for rank and degree `t = l+1`.
* `negligible_moduleLWECBD_switch_failure`: negligible failure for every message family.

The native sampling clients use unary dimensions/widths, signed binary CBD samples and binary
uniform samples below the power-of-two modulus. The modular sampling identities are semantic;
native encryption, switched-decryption assembly and seed codecs remain separate (unswitched key
generation and decryption are certified in `SIS/ModuleEncryption/Native`).
-/

public section

namespace Cslib.Crypto

open Probability ProbComp
open scoped ENNReal NNReal

/-- Target radius for rank and degree `t`, CBD1 secrets and CBD(8t) errors with good radius 4t. -/
@[expose] def moduleLWECBDRadius (t : ℕ) : ℕ := (8 * t ^ 3 + t ^ 2 + 4 * t + 2) / 2

/-- Binary width chosen so that the target modulus `2^width` exceeds `4*radius+2`. -/
@[expose] def moduleLWECBDWidth (t : ℕ) : ℕ := Nat.size (4 * moduleLWECBDRadius t + 2)

open Turing.MultiTapeTM ComputableInPolyTime in
/-- The complete width schedule is computed uniformly from a unary dimension parameter. -/
@[fun_prop]
theorem computableInPolyTime_moduleLWECBDWidth :
    ComputableInPolyTime moduleLWECBDWidth encUnary encUnary := by
  have hid := id' (encIn := encUnary)
  have hsq : ComputableInPolyTime (fun t => t ^ 2) encUnary encUnary :=
    (unary_mul' hid hid).of_enc_eq fun t => by rw [sq]
  have hcb : ComputableInPolyTime (fun t => t ^ 3) encUnary encUnary :=
    (unary_mul' hsq hid).of_enc_eq fun t => by rw [pow_succ]
  have hrad : ComputableInPolyTime moduleLWECBDRadius encUnary encUnary :=
    unary_div' (unary_add' (unary_add' (unary_add' (unary_mul' (const 8) hcb) hsq)
      (unary_mul' (const 4) hid)) (const 2)) (const 2)
  exact binary_size.comp (unary_to_binary.comp (unary_add' (unary_mul' (const 4) hrad) (const 2)))

/-- The chosen modulus meets the actual strict decoder margin. -/
theorem moduleLWECBD_margin (t : ℕ) :
    4 * moduleLWECBDRadius t + 2 < 2 ^ moduleLWECBDWidth t :=
  Nat.lt_size_self _

private theorem radius_lower (t : ℕ) :
    8 * t ^ 3 + t ^ 2 + 4 * t + 1 ≤ 2 * moduleLWECBDRadius t := by
  unfold moduleLWECBDRadius
  omega

private theorem radius_upper {t : ℕ} (ht : 0 < t) : moduleLWECBDRadius t ≤ 8 * t ^ 3 := by
  have h1 : 1 ≤ t ^ 3 := Nat.one_le_pow 3 t ht
  have h2 : t ≤ t ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) t
  have h3 : t ^ 2 ≤ t ^ 3 := Nat.pow_le_pow_right ht (by decide : 2 ≤ 3)
  unfold moduleLWECBDRadius
  omega

/-- The target modulus grows at most cubically as a number, not merely in bit length. -/
theorem moduleLWECBD_modulus_le {t : ℕ} (ht : 0 < t) :
    2 ^ moduleLWECBDWidth t ≤ 68 * t ^ 3 := by
  have hpos : 0 < moduleLWECBDWidth t := Nat.size_pos.mpr (by omega)
  have hpow : 2 ^ (moduleLWECBDWidth t - 1) ≤ 4 * moduleLWECBDRadius t + 2 :=
    Nat.lt_size.mp (Nat.sub_lt hpos Nat.one_pos)
  have hrad := radius_upper ht
  have h1 : 1 ≤ t ^ 3 := Nat.one_le_pow 3 t ht
  rw [show moduleLWECBDWidth t = (moduleLWECBDWidth t - 1) + 1 by omega, pow_succ]
  omega

/-- The source modulus has the same polynomial number-size bound. -/
theorem moduleLWECBD_sourceModulus_le {t : ℕ} (ht : 0 < t) :
    2 ^ (moduleLWECBDWidth t + 1) ≤ 136 * t ^ 3 := by
  have h := moduleLWECBD_modulus_le ht
  rw [pow_succ]
  omega

/-- Even the full CBD(8t) support lies strictly inside the centered source interval. -/
theorem moduleLWECBD_noWrap (t : ℕ) :
    2 * (8 * t) < 2 ^ (moduleLWECBDWidth t + 1) := by
  have hm := moduleLWECBD_margin t
  have hr := radius_lower t
  rw [pow_succ]
  omega

private theorem family_budget (t : ℕ) :
    ((2 ^ moduleLWECBDWidth t : ℕ) : ℚ) / 2 ^ (moduleLWECBDWidth t + 1) *
        (t * t * (4 * t) * 1 + t * t * (4 * t) * 1 + 4 * t : ℕ) +
      (1 + t * t * 1) / 2 +
      |((2 ^ moduleLWECBDWidth t : ℕ) : ℚ) / 2 ^ (moduleLWECBDWidth t + 1) *
        (2 ^ (moduleLWECBDWidth t + 1) / 2 : ℕ) -
        (2 ^ moduleLWECBDWidth t / 2 : ℕ)| ≤ moduleLWECBDRadius t := by
  have hw : 0 < moduleLWECBDWidth t := Nat.size_pos.mpr (by omega)
  have hhalf : ((2 ^ moduleLWECBDWidth t : ℕ) : ℚ) / 2 ^ (moduleLWECBDWidth t + 1) = 1 / 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ, ← mul_one ((2 : ℚ) ^ _), mul_assoc, one_mul,
      mul_div_mul_left 1 2 (pow_ne_zero _ two_ne_zero)]
  rw [hhalf, Nat.cast_div_charZero (dvd_pow_self 2 (Nat.succ_ne_zero _)),
    Nat.cast_div_charZero (dvd_pow_self 2 hw.ne'), Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    pow_succ, mul_div_cancel_right₀ _ two_ne_zero, one_div_mul_eq_div, one_div_mul_eq_div,
    sub_self, abs_zero, add_zero, ← add_div, div_le_iff₀ two_pos]
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, mul_comm (2 : ℚ)] using
    Nat.cast_le (α := ℚ).mpr (show t * t * (4 * t) * 1 + t * t * (4 * t) * 1 + 4 * t +
      (1 + t * t * 1) ≤ 2 * moduleLWECBDRadius t by
      have := radius_lower t
      have : t * t * (4 * t) * 1 = 4 * t ^ 3 := by ring
      have : t * t * 1 = t ^ 2 := by ring
      omega)

/-- In the actual retained-secret experiment, growing rank and degree cost the full
`(2*t+1)*t` coefficient union factor. This is a correctness bound for every message. -/
theorem toOuterMeasure_moduleLWECBD_switch_failure_le (l : ℕ) (m : Fin (l + 1) → Bool) :
    let t := l + 1
    let w := moduleLWECBDWidth t
    let noise := PMF.pi (fun _ : Fin t => LWE.noiseLaw (w + 1) (8 * t))
    let secrets := PMF.pi (fun _ : Fin t =>
      PMF.pi (fun _ : Fin t => LWE.noiseLaw (w + 1) 1))
    (do
      let s ← secrets
      let view ← encryptionViewOfKeyLaw
        (moduleLWEPublicKeyLaw t t (2 ^ (w + 1)) noise (PMF.pure s)) noise m secrets
      pure (s, view)).toOuterMeasure
        {(s, _, ct) | moduleLWEDecrypt
          (fun j i => (SIS.liftCentered (s j) i : ZMod (2 ^ w)))
          (moduleLWEModulusSwitch (2 ^ w) ct) ≠ m} ≤
      ENNReal.ofReal (4 * (2 * (t : ℝ) + 1) * t * Real.exp (-(t : ℝ))) := by
  intro t w noise secrets
  have hwrap := moduleLWECBD_noWrap t
  have hs : ∀ s ∈ secrets.support, ModuleSIS.inInfNormBound 1 s := fun _ =>
    moduleLWECenteredBinomial_inInfNormBound (by dsimp only [w]; omega)
  have hn := toOuterMeasure_moduleLWECBD_noise_tail_le (n := t) (B := 4 * t)
    (Nat.mul_pos (by decide) (Nat.succ_pos l)) hwrap
  rw [show -((4 * t : ℕ) : ℝ) ^ 2 / (2 * (8 * t : ℕ)) = -(t : ℝ) by
    have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero l)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat, mul_pow, sq (t : ℝ),
      neg_div, neg_inj, show (4 : ℝ) ^ 2 * ((t : ℝ) * t) = t * (2 * (8 * t)) by ring]
    exact mul_div_cancel_right₀ (t : ℝ)
      (mul_ne_zero two_ne_zero (mul_ne_zero (by norm_num) ht0))] at hn
  refine (toOuterMeasure_moduleLWEModulusSwitch_failure_le (k := t) (n := t) (q := 2 ^ (w + 1))
    (p := 2 ^ w) (Bs := 1) (Br := 1) (Be := 4 * t) (Bp := moduleLWECBDRadius t)
    (moduleLWECBD_margin t) noise m secrets secrets hs hs
    (by simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, w] using family_budget t)).trans
    ((mul_le_mul' le_rfl hn).trans_eq ?_)
  have h2 : (0 : ℝ) ≤ 2 * (t : ℝ) + 1 := by positivity
  have h4 : (0 : ℝ) ≤ 4 * (2 * (t : ℝ) + 1) := mul_nonneg (by norm_num) h2
  rw [ENNReal.ofReal_mul (mul_nonneg h4 (Nat.cast_nonneg t)), ENNReal.ofReal_mul h4,
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat, ENNReal.ofReal_one]
  ring

/-- The actual switched-decryption failure is negligible for every message family. This
is correctness of the supplied small-secret laws, with no hardness or security conclusion. -/
theorem negligible_moduleLWECBD_switch_failure (m : (l : ℕ) → Fin (l + 1) → Bool) :
    Negligible (fun l =>
      let t := l + 1
      let w := moduleLWECBDWidth t
      let noise := PMF.pi (fun _ : Fin t => LWE.noiseLaw (w + 1) (8 * t))
      let secrets := PMF.pi (fun _ : Fin t =>
        PMF.pi (fun _ : Fin t => LWE.noiseLaw (w + 1) 1))
      ((do
        let s ← secrets
        let view ← encryptionViewOfKeyLaw
          (moduleLWEPublicKeyLaw t t (2 ^ (w + 1)) noise (PMF.pure s)) noise (m l) secrets
        pure (s, view)).toOuterMeasure
          {(s, _, ct) | moduleLWEDecrypt
            (fun j i => (SIS.liftCentered (s j) i : ZMod (2 ^ w)))
            (moduleLWEModulusSwitch (2 ^ w) ct) ≠ m l}).toNNReal) := by
  let ratio : ℝ≥0 := ⟨Real.exp (-1), (Real.exp_pos _).le⟩
  have hpoly : Cslib.PolynomiallyBounded (fun l => 4 * (2 * (l + 1) + 1) * (l + 1)) :=
    Cslib.polynomiallyBounded_iff_le.mpr ⟨12, 2, fun l => by
      have hmul := Nat.mul_le_mul_right (l + 1)
        (Nat.mul_le_mul_left 4 (show 2 * (l + 1) + 1 ≤ 3 * (l + 1) by omega))
      rw [← mul_assoc 4 3, mul_assoc (4 * 3), ← sq] at hmul
      exact hmul⟩
  have hratio : ratio < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr one_pos)
  refine negligible_of_le
    (((negligible_geometric hratio).shift 1).mul_polynomiallyBounded hpoly)
    fun l => ?_
  rw [← NNReal.coe_le_coe]
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity)
    (toOuterMeasure_moduleLWECBD_switch_failure_le l (m l))).trans_eq ?_
  rw [show -((l + 1 : ℕ) : ℝ) = ((l + 1 : ℕ) : ℝ) * (-1 : ℝ) by ring, Real.exp_natCast_mul,
    NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast, mul_comm]
  push_cast
  rfl

end Cslib.Crypto
