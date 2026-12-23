/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch
public import CslibFrontier.Foundations.Data.Int.Radix.Balanced

import CslibFrontier.Crypto.Computational.RLWE.CenterLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Signed Balanced and Approximate Base-`2^b` Gadget Decomposition

Defines and analyzes computable centered (signed) base-`2^b` gadget decomposition, its approximate
variant dropping the lowest `shift` bits, and the induced RLWE key-switching operations over
`Negacyclic (ZMod q) d`, motivated by lattice gadget decomposition [MicciancioPeikert2012], RLWE
key-switching [BrakerskiGentryVaikuntanathan2014], and approximate signed decomposition in fast
bootstrapping [ChillottiGamaGeorgievaIzabachene2016].

## Scope

* Relation to `Cslib.Crypto.RLWE.polyDecomp` and `Cslib.Crypto.RLWE.keySwitch`: `polyDecomp` uses
  unsigned digits in `[0, 2^b - 1]` for arbitrary `q ≤ 2 ^ (ℓ * b)`. Here `signedPolyDecomp`
  applies the balanced integer decomposition `Cslib.Radix.intDecomp` to the centered representative
  `ZMod.valMinAbs` of each coefficient and keeps the `ℓ` limbs below the top one. Its digits
  satisfy `|d| ≤ 2 ^ b / 2` (replacing the unsigned digit factor `2 ^ b - 1` by `2 ^ b / 2`: equal
  for `b ≤ 1`, strictly smaller for `b ≥ 2`, approaching half as `b` grows), with exact modular
  recomposition whenever `q ∣ 2 ^ (ℓ * b)` or when the centered lift lies in the representable
  signed-radix range. `approxSignedPolyDecomp` drops the lowest `shift` bits; what it drops is the
  centered remainder `signedPolyDecomp shift 1 a 0`, the single balanced base-`2 ^ shift` digit of
  `a`, with coefficients of absolute value at most `2 ^ shift / 2`.
* Tie-breaking follows `ZMod.valMinAbs`: by `Cslib.Radix.intDecomp_castSucc_mem_Ioc`, twice a
  digit lies in `(-2 ^ b, 2 ^ b]`, so digits lie in `(-h, h]` for `h = 2 ^ (b - 1)` when `1 ≤ b`,
  rather than in `[-h, h)`. At `b = 0`, `2 ^ 0 = 1` so all digits are `0`; at `shift = 0`,
  `2 ^ 0 = 1` so the rounding remainder is `0`.
* Both `keySwitchSigned` and `keySwitchApproxSigned` delegate to `Cslib.Crypto.RLWE.keySwitchWith`
  and `Cslib.Crypto.RLWE.phase_keySwitchWith`. Special-modulus `Q * P` hybrid key-switching, RGSW
  signed external products, sampling laws, and security assumptions are out of scope.
* The references below are background references only; no `register_result` entries are claimed.

## Main definitions

* `Cslib.Crypto.RLWE.signedPolyDecomp`: exact centered base-`2^b` digit decomposition of a
  negacyclic polynomial, with coefficient equation `coeffs_signedPolyDecomp` and digit bound
  `abs_signedPolyDecomp_le` (`|d_j.coeffs i| ≤ 2 ^ b / 2`).
* `Cslib.Crypto.RLWE.approxSignedPolyDecomp`: approximate centered base-`2^b` digit decomposition
  after centered-rounding away the lowest `shift` bits, with coefficient equation
  `coeffs_approxSignedPolyDecomp` and digit bound `abs_approxSignedPolyDecomp_le`.
* `Cslib.Crypto.RLWE.keySwitchSigned`, `Cslib.Crypto.RLWE.keySwitchApproxSigned`: RLWE
  key-switching via `keySwitchWith` using `signedPolyDecomp` or `approxSignedPolyDecomp`.

## Main results

* `Cslib.Crypto.RLWE.signedPolyDecomp_recompose_of_dvd`,
  `Cslib.Crypto.RLWE.signedPolyDecomp_recompose_of_range`: exact modular recomposition when
  `q ∣ 2 ^ (ℓ * b)` (all `b`, including `b = 1`) or within the centered integer range (arbitrary
  `[NeZero q]`).
* `Cslib.Crypto.RLWE.approxSignedPolyDecomp_recompose_of_dvd`: approximate modular recomposition
  when `q ∣ 2 ^ (shift + ℓ * b)`, with the explicit remainder `signedPolyDecomp shift 1 a 0`.
* `Cslib.Crypto.RLWE.phase_keySwitchSigned_noise_le`,
  `Cslib.Crypto.RLWE.phase_keySwitchApproxSigned_noise_le`: modular phase identities and explicit
  `ℓ_∞` noise bounds for signed and approximate signed RLWE key-switching.

## References

Background references only:

* [D. Micciancio and C. Peikert, *Trapdoors for Lattices: Simpler, Tighter, Faster,
  Smaller*][MicciancioPeikert2012], EUROCRYPT 2012, LNCS 7237, pp. 700–718 — gadget matrices and
  low-norm gadget decomposition.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM TOCT 6(3), 2014, pp. 1–36 — RLWE
  key-switching via low-norm polynomial decomposition.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016,
  LNCS 10031, pp. 3–33 — approximate signed gadget decomposition for TFHE.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib
open scoped Matrix

/-! ### Signed and Approximate Polynomial Gadget Decomposition -/

/-- Centered (signed) least-significant-first base-`2^b` digit decomposition of
`a : Negacyclic (ZMod q) d` into `ℓ` integer negacyclic polynomials: coefficient `i` of digit `j`
is limb `j` of the balanced decomposition `Radix.intDecomp (2 ^ b) (ℓ + 1)` of the centered
representative `(a.coeffs i).valMinAbs`. The top limb, which holds the remaining carry, is
dropped. -/
@[expose] def signedPolyDecomp {d q : ℕ} (b ℓ : ℕ) (a : Negacyclic (ZMod q) d) :
    Fin ℓ → Negacyclic ℤ d :=
  fun j => Negacyclic.ofCoeffs fun i =>
    Radix.intDecomp (2 ^ b) (ℓ + 1) (a.coeffs i).valMinAbs j.castSucc

@[simp] theorem coeffs_signedPolyDecomp {d q : ℕ} (b ℓ : ℕ) (a : Negacyclic (ZMod q) d)
    (j : Fin ℓ) (i : Fin d) :
    (signedPolyDecomp b ℓ a j).coeffs i =
      Radix.intDecomp (2 ^ b) (ℓ + 1) (a.coeffs i).valMinAbs j.castSucc := rfl

/-- Approximate centered base-`2^b` digit decomposition of `a : Negacyclic (ZMod q) d`. Each
centered representative `x = (a.coeffs i).valMinAbs` is replaced by the top limb of
`Radix.intDecomp (2 ^ shift) (1 + 1) x`, the carry left after one balanced base-`2 ^ shift` digit:
it is `x` rounded to a nearest multiple of `2 ^ shift` (the lower one at a tie) and divided by
`2 ^ shift`. This quotient is then decomposed into `ℓ` signed base-`2^b` digits as in
`signedPolyDecomp`. The digit that is dropped is `signedPolyDecomp shift 1 a 0`. -/
@[expose] def approxSignedPolyDecomp {d q : ℕ} (b ℓ shift : ℕ) (a : Negacyclic (ZMod q) d) :
    Fin ℓ → Negacyclic ℤ d :=
  fun j => Negacyclic.ofCoeffs fun i =>
    Radix.intDecomp (2 ^ b) (ℓ + 1)
      (Radix.intDecomp (2 ^ shift) (1 + 1) (a.coeffs i).valMinAbs (Fin.last 1)) j.castSucc

@[simp] theorem coeffs_approxSignedPolyDecomp {d q : ℕ} (b ℓ shift : ℕ)
    (a : Negacyclic (ZMod q) d) (j : Fin ℓ) (i : Fin d) :
    (approxSignedPolyDecomp b ℓ shift a j).coeffs i =
      Radix.intDecomp (2 ^ b) (ℓ + 1)
        (Radix.intDecomp (2 ^ shift) (1 + 1) (a.coeffs i).valMinAbs (Fin.last 1)) j.castSucc := rfl

/-- Every coefficient of every `signedPolyDecomp` digit polynomial has absolute value at most
`2 ^ b / 2` (that is, `2 ^ (b - 1)` for `1 ≤ b`). -/
theorem abs_signedPolyDecomp_le {d q : ℕ} (b ℓ : ℕ) (a : Negacyclic (ZMod q) d)
    (j : Fin ℓ) (i : Fin d) :
    |(signedPolyDecomp b ℓ a j).coeffs i| ≤ (2 ^ b / 2 : ℕ) :=
  Radix.abs_intDecomp_castSucc_le (2 ^ b) ℓ _ j

/-- Every coefficient of every `approxSignedPolyDecomp` digit polynomial has absolute value at
most `2 ^ b / 2`. -/
theorem abs_approxSignedPolyDecomp_le {d q : ℕ} (b ℓ shift : ℕ) (a : Negacyclic (ZMod q) d)
    (j : Fin ℓ) (i : Fin d) :
    |(approxSignedPolyDecomp b ℓ shift a j).coeffs i| ≤ (2 ^ b / 2 : ℕ) :=
  Radix.abs_intDecomp_castSucc_le (2 ^ b) ℓ _ j

/-- `Radix.intDecomp_recomp` for the base `2 ^ b`, reduced modulo `q`, with the top limb
separated from the `ℓ` digits. -/
private theorem intCast_intDecomp_recomp {q : ℕ} (b ℓ : ℕ) (x : ℤ) :
    (∑ j : Fin ℓ, (2 : ZMod q) ^ (j.val * b) *
        ((Radix.intDecomp (2 ^ b) (ℓ + 1) x j.castSucc : ℤ) : ZMod q)) +
      (2 : ZMod q) ^ (ℓ * b) * ((Radix.intDecomp (2 ^ b) (ℓ + 1) x (Fin.last ℓ) : ℤ) : ZMod q) =
      (x : ZMod q) := by
  have h := congrArg (Int.cast (R := ZMod q))
    (Radix.intDecomp_recomp (2 ^ b) (ℓ + 1) ℓ.succ_pos x)
  rw [Fin.sum_univ_castSucc] at h
  simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    Int.cast_ofNat, Fin.val_castSucc, Fin.val_last] at h
  rw [← h, mul_comm ℓ b, pow_mul]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [mul_comm j.val b, pow_mul]

/-- Exact signed base-`2^b` recomposition when `q ∣ 2 ^ (ℓ * b)` (for all `b`, including `b = 1`
and power-of-two moduli `q = 2 ^ (ℓ * b)`). -/
theorem signedPolyDecomp_recompose_of_dvd {d q : ℕ} (b ℓ : ℕ) (hq : q ∣ 2 ^ (ℓ * b))
    (a : Negacyclic (ZMod q) d) :
    (∑ j : Fin ℓ, (2 ^ (j.val * b) : ZMod q) • castPoly (signedPolyDecomp b ℓ a j)) = a := by
  ext i
  simp only [Negacyclic.coeffs_sum, Finset.sum_apply, Negacyclic.coeffs_smul, Pi.smul_apply,
    coeffs_mapPoly, Int.coe_castRingHom, coeffs_signedPolyDecomp, smul_eq_mul]
  have h := intCast_intDecomp_recomp (q := q) b ℓ (a.coeffs i).valMinAbs
  have hzero : (2 : ZMod q) ^ (ℓ * b) = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (2 ^ (ℓ * b)) q).mpr hq
  rwa [hzero, zero_mul, add_zero, ZMod.coe_valMinAbs] at h

/-- Exact signed base-`2^b` recomposition over arbitrary `[NeZero q]` (including prime moduli) when
the centered lift interval fits inside the zero-carry range
`(2 ^ b - 1) * (q / 2) ≤ ((2 ^ b - 1) / 2) * (2 ^ (ℓ * b) - 1)` (note `b ≥ 2` is needed when
`q ≥ 2`, since `((2 ^ 1 - 1) / 2) = 0`). -/
theorem signedPolyDecomp_recompose_of_range {d q : ℕ} [NeZero q] (b ℓ : ℕ) (hb : 1 ≤ b)
    (hq : (2 ^ b - 1) * (q / 2) ≤ ((2 ^ b - 1) / 2) * (2 ^ (ℓ * b) - 1))
    (a : Negacyclic (ZMod q) d) :
    (∑ j : Fin ℓ, (2 ^ (j.val * b) : ZMod q) • castPoly (signedPolyDecomp b ℓ a j)) = a := by
  ext i
  simp only [Negacyclic.coeffs_sum, Finset.sum_apply, Negacyclic.coeffs_smul, Pi.smul_apply,
    coeffs_mapPoly, Int.coe_castRingHom, coeffs_signedPolyDecomp, smul_eq_mul]
  have hB : 2 ≤ 2 ^ b := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hb
  have hB1 : (0 : ℤ) ≤ ((2 ^ b : ℕ) : ℤ) - 1 := by omega
  have hp1 : (0 : ℤ) ≤ ((2 ^ b : ℕ) : ℤ) ^ ℓ - 1 := sub_nonneg.mpr (one_le_pow₀ (by omega))
  have hq' : (((2 ^ b : ℕ) : ℤ) - 1) * ((q / 2 : ℕ) : ℤ) ≤
      (((2 ^ b - 1) / 2 : ℕ) : ℤ) * (((2 ^ b : ℕ) : ℤ) ^ ℓ - 1) := by
    have h : ((2 ^ b - 1 : ℕ) : ℤ) * ((q / 2 : ℕ) : ℤ) ≤
        (((2 ^ b - 1) / 2 : ℕ) : ℤ) * (((2 ^ b) ^ ℓ - 1 : ℕ) : ℤ) := by
      rw [← pow_mul, mul_comm b ℓ]
      exact_mod_cast hq
    rwa [Nat.cast_sub (Nat.one_le_pow ℓ (2 ^ b) (by omega)), Nat.cast_sub (by omega : 1 ≤ 2 ^ b),
      Nat.cast_pow (2 ^ b) ℓ, Nat.cast_one] at h
  have hx := abs_centerLiftPoly_le a i
  rw [coeffs_centerLiftPoly] at hx
  have hx' := mul_le_mul_of_nonneg_left hx hB1
  have hc0 : Radix.intDecomp (2 ^ b) (ℓ + 1) (a.coeffs i).valMinAbs (Fin.last ℓ) = 0 :=
    (Radix.intDecomp_last_eq_zero_iff hB ℓ _).mpr
      ⟨by linarith [mul_le_mul_of_nonneg_left (neg_abs_le (a.coeffs i).valMinAbs) hB1],
        by linarith [mul_le_mul_of_nonneg_left (le_abs_self (a.coeffs i).valMinAbs) hB1,
          mul_le_mul_of_nonneg_right
            (show (((2 ^ b - 1) / 2 : ℕ) : ℤ) ≤ ((2 ^ b / 2 : ℕ) : ℤ) by omega) hp1]⟩
  have h := intCast_intDecomp_recomp (q := q) b ℓ (a.coeffs i).valMinAbs
  rwa [hc0, Int.cast_zero, mul_zero, add_zero, ZMod.coe_valMinAbs] at h

/-- Approximate signed base-`2^b` recomposition when `q ∣ 2 ^ (shift + ℓ * b)`: the digits of
`approxSignedPolyDecomp`, weighted by `2 ^ (shift + j * b)`, recompose `a` up to the dropped digit
`signedPolyDecomp shift 1 a 0`, whose coefficients have absolute value at most `2 ^ shift / 2` by
`abs_signedPolyDecomp_le`. -/
theorem approxSignedPolyDecomp_recompose_of_dvd {d q : ℕ} (b ℓ shift : ℕ)
    (hq : q ∣ 2 ^ (shift + ℓ * b)) (a : Negacyclic (ZMod q) d) :
    (∑ j : Fin ℓ,
      (2 ^ (shift + j.val * b) : ZMod q) • castPoly (approxSignedPolyDecomp b ℓ shift a j)) +
      castPoly (signedPolyDecomp shift 1 a 0) = a := by
  ext i
  simp only [Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_sum, Finset.sum_apply,
    Negacyclic.coeffs_smul, Pi.smul_apply, coeffs_mapPoly, Int.coe_castRingHom,
    coeffs_approxSignedPolyDecomp, coeffs_signedPolyDecomp, smul_eq_mul]
  have h0 := intCast_intDecomp_recomp (q := q) shift 1 (a.coeffs i).valMinAbs
  have h1 := intCast_intDecomp_recomp (q := q) b ℓ
    (Radix.intDecomp (2 ^ shift) (1 + 1) (a.coeffs i).valMinAbs (Fin.last 1))
  have hzero : (2 : ZMod q) ^ shift * (2 : ZMod q) ^ (ℓ * b) = 0 := by
    rw [← pow_add]
    exact_mod_cast (ZMod.natCast_eq_zero_iff (2 ^ (shift + ℓ * b)) q).mpr hq
  simp only [Fin.sum_univ_one, Fin.val_zero, zero_mul, pow_zero, one_mul,
    ZMod.coe_valMinAbs] at h0
  simp only [pow_add, mul_assoc, ← Finset.mul_sum]
  linear_combination h0 + (2 : ZMod q) ^ shift * h1 -
    ((Radix.intDecomp (2 ^ b) (ℓ + 1)
      (Radix.intDecomp (2 ^ shift) (1 + 1) (a.coeffs i).valMinAbs (Fin.last 1)) (Fin.last ℓ) : ℤ) :
        ZMod q) * hzero

/-! ### Signed and Approximate Signed RLWE Key-Switching -/

/-- RLWE key-switching using `signedPolyDecomp` via `keySwitchWith`. -/
@[expose] def keySwitchSigned {d q : ℕ} (b ℓ : ℕ) (ksk : KeySwitchKey d q ℓ)
    (ct : Ciphertext d q) : Ciphertext d q :=
  keySwitchWith ksk (signedPolyDecomp b ℓ ct.mask) ct

/-- RLWE key-switching using `approxSignedPolyDecomp` via `keySwitchWith`. -/
@[expose] def keySwitchApproxSigned {d q : ℕ} (b ℓ shift : ℕ) (ksk : KeySwitchKey d q ℓ)
    (ct : Ciphertext d q) : Ciphertext d q :=
  keySwitchWith ksk (approxSignedPolyDecomp b ℓ shift ct.mask) ct

/-- Phase identity and `ℓ_∞` noise bound for `keySwitchSigned`, for a key-switching key `ksk` from
`s_in` to `s` with integer errors bounded by `B_ksk` and under any exact signed recomposition `hrec`
of `ct.mask` (such as `signedPolyDecomp_recompose_of_dvd` or
`signedPolyDecomp_recompose_of_range`): the switched phase is `ct.phase s_in - castPoly e_ks` with
`‖e_ks‖_∞ ≤ ℓ * d * (2 ^ b / 2) * B_ksk`. This replaces the unsigned digit factor `2 ^ b - 1` of
`phase_keySwitch_noise_le` by `2 ^ b / 2` (equal for `b ≤ 1`, strictly smaller for `b ≥ 2`,
approaching half as `b` grows). -/
theorem phase_keySwitchSigned_noise_le {d q : ℕ} (b ℓ B_ksk : ℕ)
    (s s_in : Negacyclic (ZMod q) d) (ksk : KeySwitchKey d q ℓ)
    (e_int : Fin ℓ → Negacyclic ℤ d) (hksk : IsKSK b s s_in ksk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk) (ct : Ciphertext d q)
    (hrec : (∑ j : Fin ℓ, (2 ^ (j.val * b) : ZMod q) • castPoly (signedPolyDecomp b ℓ ct.mask j)) =
      ct.mask) :
    let e_ks := signedPolyDecomp b ℓ ct.mask ⬝ᵥ e_int
    (keySwitchSigned b ℓ ksk ct).phase s = ct.phase s_in - castPoly e_ks ∧
      ∀ i : Fin d, |e_ks.coeffs i| ≤ ℓ * d * (2 ^ b / 2 : ℕ) * B_ksk := by
  refine ⟨?_, fun i => abs_dotProduct_le (abs_signedPolyDecomp_le b ℓ ct.mask) he i⟩
  rw [keySwitchSigned, phase_keySwitchWith _ s s_in ksk _ (fun j => castPoly (e_int j)) hksk ct,
    hrec, sub_self, zero_mul, add_zero]
  simp only [dotProduct, map_sum, map_mul]

/-- Phase identity and `ℓ_∞` noise bound for `keySwitchApproxSigned` when
`q ∣ 2 ^ (shift + ℓ * b)`, for a key-switching key `ksk` from `2 ^ shift • s_in` to `s` with integer
errors bounded by `B_ksk` and an input secret `s_in` with coefficients bounded by `B_in`: the
switched phase is `ct.phase s_in - castPoly e_ks`, where `e_ks` is the signed key-switching term
`u ⬝ᵥ e_int` minus the rounding term `signedPolyDecomp shift 1 ct.mask 0 * s_in`, and
`‖e_ks‖_∞ ≤ d * (2 ^ shift / 2) * B_in + ℓ * d * (2 ^ b / 2) * B_ksk`. -/
theorem phase_keySwitchApproxSigned_noise_le {d q : ℕ} (b ℓ shift B_in B_ksk : ℕ)
    (hq : q ∣ 2 ^ (shift + ℓ * b)) (s : Negacyclic (ZMod q) d) (s_in : Negacyclic ℤ d)
    (ksk : KeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d)
    (hksk : IsKSK b s ((2 ^ shift : ZMod q) • castPoly s_in) ksk e_int)
    (hs_in : ∀ i : Fin d, |s_in.coeffs i| ≤ B_in)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk) (ct : Ciphertext d q) :
    let e_ks := approxSignedPolyDecomp b ℓ shift ct.mask ⬝ᵥ e_int -
      signedPolyDecomp shift 1 ct.mask 0 * s_in
    (keySwitchApproxSigned b ℓ shift ksk ct).phase s = ct.phase (castPoly s_in) - castPoly e_ks ∧
      ∀ i : Fin d,
        |e_ks.coeffs i| ≤
          ((d * (2 ^ shift / 2) * B_in + ℓ * d * (2 ^ b / 2) * B_ksk : ℕ) : ℤ) := by
  refine ⟨?_, fun i => ?_⟩
  · rw [keySwitchApproxSigned,
      phase_keySwitchWith (fun j => (2 ^ (shift + j.val * b) : ZMod q)) s (castPoly s_in) ksk _
        (fun j => castPoly (e_int j))
        (fun j => by simpa only [smul_smul, ← pow_add, add_comm] using hksk j) ct,
      sub_eq_of_eq_add' (approxSignedPolyDecomp_recompose_of_dvd b ℓ shift hq ct.mask).symm,
      map_sub, map_mul]
    simp only [dotProduct, map_sum, map_mul]
    ring
  · have h1 : |(signedPolyDecomp shift 1 ct.mask 0 * s_in).coeffs i| ≤
        ((d * (2 ^ shift / 2) * B_in : ℕ) : ℤ) := by
      simpa only [Negacyclic.coeffs_mul, Nat.cast_mul] using
        abs_negacyclicMul_le (abs_signedPolyDecomp_le shift 1 ct.mask 0) hs_in i
    have h2 := abs_dotProduct_le (abs_approxSignedPolyDecomp_le b ℓ shift ct.mask) he i
    rw [Negacyclic.coeffs_sub, Pi.sub_apply]
    simp only [Nat.cast_add, Nat.cast_mul] at h1 h2 ⊢
    linarith [abs_sub ((approxSignedPolyDecomp b ℓ shift ct.mask ⬝ᵥ e_int).coeffs i)
      ((signedPolyDecomp shift 1 ct.mask 0 * s_in).coeffs i)]

/-! ### Boundary and Non-Vacuity Witnesses -/

-- Exact prime-modulus signed decomposition at `b = 2, ℓ = 2, q = 11, d = 2`: `a = 5 + 6X` hits
-- both endpoints `5` and `-5` of the centered lift `[-5, 5]`, with all digits in `[-2, 2]`.
private example :
    let a : Negacyclic (ZMod 11) 2 := Negacyclic.ofCoeffs ![5, 6]
    (∀ j : Fin 2, ∀ i : Fin 2, |(signedPolyDecomp 2 2 a j).coeffs i| ≤ 2) ∧
      (∑ j : Fin 2, (2 ^ (j.val * 2) : ZMod 11) • castPoly (signedPolyDecomp 2 2 a j)) = a := by
  decide

-- Approximate power-of-two signed key-switching at `b = 2, ℓ = 2, shift = 2, q = 64, d = 2`:
-- `ct.mask = 14 + 39X` exercises nontrivial rounding (`14 ≡ 2`, `39 ≡ -1 mod 4`), and the centered
-- phase error is nonzero and satisfies `≤ d * 2 * B_in + ℓ * d * 2 * B_ksk = 12`.
private example :
    let s : Negacyclic (ZMod 64) 2 := Negacyclic.ofCoeffs ![1, 0]
    let s_in : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 1]
    let e_int : Fin 2 → Negacyclic ℤ 2 := fun _ => Negacyclic.ofCoeffs ![1, -1]
    let a_k : Negacyclic (ZMod 64) 2 := Negacyclic.ofCoeffs ![3, 2]
    let ksk : KeySwitchKey 2 64 2 :=
      ⟨fun j => ⟨a_k, a_k * s + (2 ^ (2 + j.val * 2) : ZMod 64) • castPoly s_in +
        castPoly (e_int j)⟩⟩
    let ct : Ciphertext 2 64 := ⟨Negacyclic.ofCoeffs ![14, 39], Negacyclic.ofCoeffs ![7, 19]⟩
    let err := (keySwitchApproxSigned 2 2 2 ksk ct).phase s - ct.phase (castPoly s_in)
    (∀ j : Fin 2, (ksk.entries j).phase s =
        (2 ^ (2 + j.val * 2) : ZMod 64) • castPoly s_in + castPoly (e_int j)) ∧
      err ≠ 0 ∧ (∀ i : Fin 2, |(centerLiftPoly err).coeffs i| ≤ 12) := by
  decide

-- Range-violation counterexample: at `b = 2, ℓ = 1`, single digits lie in `[-1, 2]`, so
-- `3 : ZMod 11` fails to recompose (violating `(4 - 1) * (11 / 2) = 15 ≤ 1 * 3 = 3`).
private example :
    let a : Negacyclic (ZMod 11) 1 := Negacyclic.ofCoeffs ![3]
    (∑ j : Fin 1, (2 ^ (j.val * 2) : ZMod 11) • castPoly (signedPolyDecomp 2 1 a j)) ≠ a := by
  decide

end Cslib.Crypto.RLWE
