/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.BFV.Basic
public import CslibFrontier.Crypto.Computational.RLWE.RankOne
public import CslibFrontier.Crypto.Computational.RLWE.Tensor

import CslibFrontier.Languages.Probabilistic.Norm

/-!
# BFV Scale-Invariant Ring-LWE Fully Homomorphic Encryption

Formalizes homomorphic multiplication, unscaled relinearization, Galois automorphism key-switching,
and single-ciphertext / relinearization-key security for the Brakerski–Fan–Vercauteren (BFV)
scale-invariant Ring-LWE FHE scheme over `Negacyclic (ZMod q) d`, stacked on
`CslibFrontier.Crypto.Computational.RLWE.BFV.Basic`:

1. **Rounded integer tensor product** (`roundScalePoly`, `tensorMulInt`, `tensorMul`,
   `tensorNoiseBound`, `tensorMul_phase_and_noise_le`): lifts two `Ciphertext`s to `(-q/2, q/2]`,
   forms the integer tensor triple `(b₁ b₂, -(a₁ b₂ + a₂ b₁), a₁ a₂)`, rounds each component scaled
   by `t / q` via Mathlib's `round`, and proves the exact integer phase equation together with the
   closed-form Fan–Vercauteren `ℓ_∞` noise bound.
2. **Unscaled relinearization and multiplication** (`mul`, `mul_phase_and_noise_le`,
   `decrypt_mul`): applies the shared `Cslib.Crypto.RLWE.relin` to the rounded tensor with an
   unscaled relinearization key for `s^2 → s` (no `t` factor on KSK errors, since BFV plaintexts
   sit in the MSBs `Δ • m`), adding at most `ℓ * d * (2^b - 1) * B_ksk` to the `ℓ_∞` noise.
3. **Unscaled Galois automorphism key-switching** (`automorphKeySwitch_phase_and_noise_le`,
   `decrypt_automorphKeySwitch`): applies `Cslib.Crypto.RLWE.automorphKeySwitch` for odd `k` with
   `Nat.Coprime k d`, tracking both key-switching noise and the modular wrap-around term `+ r_t`.
4. **Rank-1 Module-LWE ciphertext law and concrete one-time bound** (`ciphertextLaw`,
   `ciphertextLaw_eq_encrypt`, `oneTime_advantage_le`, via
   `Cslib.Crypto.RLWE.shiftCtLaw_eq_moduleLWE_map`): shifting a rank-1 Module-LWE sample
   `(a, b) ↦ (a, b + Δ • m)` is a bijection on `Ciphertext d q` for any `[NeZero q]` (with no
   coprimality requirement between `t` and `q`, covering power-of-two moduli `q = 2^k` and `t = 2`),
   bounding single-ciphertext distinguishing advantage between two fixed plaintexts `m₀, m₁` by
   twice the rank-1 `ModuleLWE.advantage`.
5. **Asymptotic single-ciphertext indistinguishability and relinearization circular security**
   (`encodedEnsemble`, `oneTime_indistinguishable_of_moduleLWEWith`,
   `oneTime_indistinguishable_of_moduleLWE`, `withRelinKeyLaw`, `withUniformRelinKeyLaw`,
   `relin_oneTime_advantage_le`, `CircularSecure`,
   `relin_oneTime_indistinguishable_of_circularSecure`): instantiates the shared body-shift
   transport and states the novel library assumption `CircularSecure` for unscaled relinearization
   keys (`s^2 → s`) together with the four-hop concrete bound and asymptotic indistinguishability
   step.

## Scope

Homomorphic evaluation results are deterministic algebraic phase identities and worst-case `ℓ_∞`
noise bounds. All security statements prove **single-ciphertext, fixed-two-message symmetric
eavesdropping indistinguishability** (and joint `(rlk, ct)` single-ciphertext indistinguishability
under `CircularSecure`) against uniform strict-PPT word distinguishers, with no public key, no
chosen-plaintext encryption oracle, and no adversary message choice (not full IND-CPA). Arbitrary
secret/error laws are parameterized by the caller (matching `DecisionModuleLWEWith`), and
correctness requires short secrets/errors whose bounds are separate from the uniform-secret
specialization `oneTime_indistinguishable_of_moduleLWE`. Primary paper PDFs were not locally
inspected for internal theorem or section locators.

## Main definitions

* `Cslib.Crypto.RLWE.BFV.roundScalePoly`, `Cslib.Crypto.RLWE.BFV.tensorMulInt`,
  `Cslib.Crypto.RLWE.BFV.tensorMul`: coefficientwise `round ((t : ℚ) / q * _)` scaling and BFV
  tensor multiplication.
* `Cslib.Crypto.RLWE.BFV.tensorNoiseBound`: closed-form Fan–Vercauteren tensor-multiplication
  `ℓ_∞` noise bound.
* `Cslib.Crypto.RLWE.BFV.mul`: full homomorphic multiplication (rounded tensor followed by the
  shared `Cslib.Crypto.RLWE.relin`).
* `Cslib.Crypto.RLWE.BFV.scalePlain`, `Cslib.Crypto.RLWE.BFV.ciphertextLaw`,
  `Cslib.Crypto.RLWE.BFV.encodedEnsemble`: scaled plaintext, ciphertext law, and encoded ensemble,
  built on the shared rank-1 bridge and body shift `Cslib.Crypto.RLWE.shiftCt`.
* `Cslib.Crypto.RLWE.BFV.withRelinKeyLaw`, `Cslib.Crypto.RLWE.BFV.withUniformRelinKeyLaw`,
  `Cslib.Crypto.RLWE.BFV.encodeRelinAndSample`, `Cslib.Crypto.RLWE.BFV.circularRealEnsemble`,
  `Cslib.Crypto.RLWE.BFV.circularIdealEnsemble`, `Cslib.Crypto.RLWE.BFV.CircularSecure`,
  `Cslib.Crypto.RLWE.BFV.relinEncodedEnsemble`: unscaled relinearization-key laws and the novel
  circular-security assumption.

## Main results

* `Cslib.Crypto.RLWE.BFV.phaseCarry_exists_and_bound`: integer carry quotient existence and `ℓ_∞`
  bound `‖K‖_∞ ≤ (d * B_s + 3) / 2` for center-lifted ciphertexts.
* `Cslib.Crypto.RLWE.BFV.plainMulWrap_exists`: integer wrap-around decomposition and `d * (t - 1)`
  bound for `plainLift m₁ * plainLift m₂`.
* `Cslib.Crypto.RLWE.BFV.roundError_quad_bound`: quadratic rounding-error `ℓ_∞` bound
  `2 * ‖δ₀ + δ₁ s + δ₂ s^2‖_∞ ≤ q * (1 + d B_s + d^2 B_s^2)`.
* `Cslib.Crypto.RLWE.BFV.tensorMul_phase_and_noise_le`: exact scaled integer tensor phase equation
  and closed-form rational `ℓ_∞` noise bound `tensorNoiseBound` for `tensorMul`.
* `Cslib.Crypto.RLWE.BFV.mul_phase_and_noise_le`, `Cslib.Crypto.RLWE.BFV.decrypt_mul`:
  relinearization and full multiplication phase, noise bound, and decryption correctness.
* `Cslib.Crypto.RLWE.BFV.automorphKeySwitch_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.BFV.decrypt_automorphKeySwitch`: unscaled Galois automorphism phase, noise
  bound, and decryption correctness.
* `Cslib.Crypto.RLWE.BFV.ciphertextLaw_eq_encrypt`, `Cslib.Crypto.RLWE.BFV.oneTime_advantage_le`:
  encryption-law bridge (using `Cslib.Crypto.RLWE.shiftCtLaw_eq_moduleLWE_map` for Module-LWE law
  transport) and concrete single-ciphertext advantage bound.
* `Cslib.Crypto.RLWE.BFV.oneTime_indistinguishable_of_moduleLWEWith`,
  `Cslib.Crypto.RLWE.BFV.oneTime_indistinguishable_of_moduleLWE`: asymptotic single-ciphertext
  symmetric indistinguishability from rank-1 `DecisionModuleLWEWith` and `DecisionModuleLWE`.
* `Cslib.Crypto.RLWE.BFV.relin_oneTime_advantage_le`,
  `Cslib.Crypto.RLWE.BFV.relin_oneTime_indistinguishable_of_circularSecure`: concrete four-hop
  joint `(rlk, ct)` advantage bound and asymptotic step under `CircularSecure`.

## References

Background references for BFV homomorphic multiplication, relinearization, and circular security
(primary PDFs were not locally inspected for internal theorem/section locators):

* [Z. Brakerski, *Fully Homomorphic Encryption without Modulus Switching from Classical
  GapSVP*][Brakerski2012], CRYPTO 2012.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
-/

public section

namespace Cslib.Crypto.RLWE.BFV

/-! ## Homomorphic Multiplication, Unscaled Relinearization, and Automorphisms -/

section

open Cslib Cslib.Crypto.RLWE
open scoped _root_.Matrix

/-! ### Quadratic Ciphertexts and Rounded Tensor Multiplication -/

/-- Coefficientwise nearest-integer scaling `p ↦ round ((t : ℚ) / q * p)` on `Negacyclic ℤ d`,
matching integer division `(2 * t * x + q) / (2 * q)` via `ZMod.round_scale_eq_div`. -/
@[expose] def roundScalePoly (t q : ℕ) {d : ℕ} (p : Negacyclic ℤ d) : Negacyclic ℤ d :=
  Negacyclic.ofCoeffs fun i => round ((t : ℚ) / (q : ℚ) * (p.coeffs i : ℚ))

@[simp] theorem coeffs_roundScalePoly (t q : ℕ) {d : ℕ} (p : Negacyclic ℤ d) (i : Fin d) :
    (roundScalePoly t q p).coeffs i = round ((t : ℚ) / (q : ℚ) * (p.coeffs i : ℚ)) := rfl

/-- Exact integer BFV tensor product scaled by `t / q` and rounded componentwise: lifts
`ct₁, ct₂` to `(-q/2, q/2]`, forms `(b₁ b₂, -(a₁ b₂ + a₂ b₁), a₁ a₂)`, and applies
`roundScalePoly t q`. -/
@[expose] def tensorMulInt (t q : ℕ) {d : ℕ} (ct₁ ct₂ : Ciphertext d q) :
    QuadCiphertext ℤ d :=
  let a₁ := centerLiftPoly ct₁.mask
  let b₁ := centerLiftPoly ct₁.body
  let a₂ := centerLiftPoly ct₂.mask
  let b₂ := centerLiftPoly ct₂.body
  { c0 := roundScalePoly t q (b₁ * b₂)
    c1 := roundScalePoly t q (-(a₁ * b₂ + a₂ * b₁))
    c2 := roundScalePoly t q (a₁ * a₂) }

/-- BFV tensor multiplication reducing `tensorMulInt t q ct₁ ct₂` modulo `q`. -/
@[expose] def tensorMul (t : ℕ) {d q : ℕ} (ct₁ ct₂ : Ciphertext d q) :
    QuadCiphertext (ZMod q) d :=
  (tensorMulInt t q ct₁ ct₂).map castPoly

/-- Closed-form Fan–Vercauteren `ℓ_∞` noise bound (over `ℚ`, computable) for `tensorMul`: linear
in `B₁ + B₂` with factor `d * (t * B_K + (t - 1))` (where `B_K = (d * B_s + 3) / 2`),
scale-suppressed quadratic term `(t / q) * d * B₁ * B₂`, remainder wrap penalty
`2 * (q % t) * d * (t - 1) * (1 + B_K)` (vanishing when `t ∣ q`), plus rounding error
`(1/2) * (1 + d * B_s + d^2 * B_s^2)`. -/
@[expose] def tensorNoiseBound (d t q B_s B₁ B₂ : ℕ) : ℚ :=
  let B_K : ℕ := (d * B_s + 3) / 2
  (d : ℚ) * ((t : ℚ) * (B_K : ℚ) + ((t - 1 : ℕ) : ℚ)) * ((B₁ : ℚ) + (B₂ : ℚ)) +
    ((t : ℚ) / (q : ℚ)) * ((d : ℚ) * (B₁ : ℚ) * (B₂ : ℚ)) +
    2 * ((q % t : ℕ) : ℚ) * (d : ℚ) * ((t - 1 : ℕ) : ℚ) * (1 + (B_K : ℚ)) +
    (1 / 2 : ℚ) * (1 + (d : ℚ) * (B_s : ℚ) + ((d : ℚ) ^ 2) * ((B_s : ℚ) ^ 2))

private theorem abs_mul_rat_le {d α β : ℕ} {a b : Negacyclic ℤ d}
    (ha : ∀ i, |a.coeffs i| ≤ α) (hb : ∀ i, |b.coeffs i| ≤ β) (i : Fin d) :
    |((a * b).coeffs i : ℚ)| ≤ (d : ℚ) * (α : ℚ) * (β : ℚ) := by
  exact_mod_cast (show |(a * b).coeffs i| ≤ (d : ℤ) * (α : ℤ) * (β : ℤ) by
    simpa only [Negacyclic.coeffs_mul] using abs_negacyclicMul_le ha hb i)

/-- Coefficientwise rounding error of `roundScalePoly`:
`2 * |((q : ℤ) • roundScalePoly t q C - (t : ℤ) • C).coeffs i| ≤ q`. -/
theorem two_mul_abs_roundScalePoly_error_le {d q : ℕ} (hq : 0 < q) (t : ℕ)
    (C : Negacyclic ℤ d) (i : Fin d) :
    2 * |((q : ℤ) • roundScalePoly t q C - (t : ℤ) • C).coeffs i| ≤ (q : ℤ) := by
  simp only [Negacyclic.coeffs_sub, Negacyclic.coeffs_smul, coeffs_roundScalePoly,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hq_pos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq
  have h1 := mul_le_mul_of_nonneg_left (abs_sub_round ((t : ℚ) / q * (C.coeffs i : ℚ)))
    (by positivity : (0 : ℚ) ≤ 2 * q)
  have h2 : (q : ℚ) * |(t : ℚ) / q * (C.coeffs i : ℚ) -
      round ((t : ℚ) / q * (C.coeffs i : ℚ))| =
      |((q : ℤ) * round ((t : ℚ) / q * (C.coeffs i : ℚ)) - (t : ℤ) * C.coeffs i : ℚ)| := by
    rw [abs_sub_comm, ← abs_of_pos hq_pos, ← abs_mul]
    congr 1
    rw [abs_of_pos hq_pos, mul_sub, ← mul_assoc, mul_div_cancel₀ _ hq_pos.ne']
    push_cast
    ring
  exact_mod_cast (show 2 * |((q : ℤ) * round ((t : ℚ) / q * (C.coeffs i : ℚ)) -
      (t : ℤ) * C.coeffs i : ℚ)| ≤ q by linarith)

/-- Ciphertext phase carry quotient existence and `ℓ_∞` bound: any ciphertext with phase
`Δ • plainLift m + v (mod q)` and `2 * ‖v‖_∞ < q` satisfies the exact integer identity
`centerLiftPoly ct.body - centerLiftPoly ct.mask * s = Δ • plainLift m + v + q • K` with
`‖K‖_∞ ≤ (d * B_s + 3) / 2`. -/
theorem phaseCarry_exists_and_bound {d t q B_s B_v : ℕ} [NeZero t] [NeZero q]
    (s : Negacyclic ℤ d) (hs : ∀ i : Fin d, |s.coeffs i| ≤ B_s)
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d) (v : Negacyclic ℤ d)
    (hph : ct.phase (castPoly s) = castPoly ((delta q t : ℤ) • plainLift m + v))
    (hv : ∀ i : Fin d, |v.coeffs i| ≤ B_v) (hB : 2 * B_v < q) :
    ∃ K : Negacyclic ℤ d,
      centerLiftPoly ct.body - centerLiftPoly ct.mask * s =
        (delta q t : ℤ) • plainLift m + v + (q : ℤ) • K ∧
      ∀ i : Fin d, |K.coeffs i| ≤ ((d * B_s + 3) / 2 : ℕ) := by
  have hq_pos : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr (NeZero.pos q)
  obtain ⟨K, hK_eq⟩ := exists_quot_of_castPoly_eq q
    (centerLiftPoly ct.body - centerLiftPoly ct.mask * s)
    ((delta q t : ℤ) • plainLift m + v) (by
      rw [map_sub, map_mul, castPoly_centerLiftPoly, castPoly_centerLiftPoly]
      exact hph)
  refine ⟨K, hK_eq, fun i => ?_⟩
  have hqK : (q : ℤ) * K.coeffs i = (centerLiftPoly ct.body).coeffs i -
      (centerLiftPoly ct.mask * s).coeffs i - (delta q t : ℤ) * (plainLift m).coeffs i -
      v.coeffs i := by
    have hi := congrArg (fun p : Negacyclic ℤ d => p.coeffs i) hK_eq
    simp only [Negacyclic.coeffs_sub, Negacyclic.coeffs_add, Negacyclic.coeffs_smul,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    linarith
  have hq2 : (2 : ℤ) * ((q / 2 : ℕ) : ℤ) ≤ (q : ℤ) := by exact_mod_cast Nat.mul_div_le q 2
  have hb : 2 * |(centerLiftPoly ct.body).coeffs i| ≤ (q : ℤ) := by
    linarith [abs_centerLiftPoly_le ct.body i]
  have has : 2 * |(centerLiftPoly ct.mask * s).coeffs i| ≤ (q : ℤ) * (d : ℤ) * (B_s : ℤ) := by
    have h1 : |(centerLiftPoly ct.mask * s).coeffs i| ≤ (d : ℤ) * (q / 2 : ℕ) * (B_s : ℤ) := by
      simpa only [Negacyclic.coeffs_mul] using
        abs_negacyclicMul_le (abs_centerLiftPoly_le ct.mask) hs i
    have h3 := mul_le_mul_of_nonneg_right hq2 (Int.natCast_nonneg (d * B_s))
    rw [Nat.cast_mul] at h3
    calc 2 * |(centerLiftPoly ct.mask * s).coeffs i|
        ≤ 2 * ((d : ℤ) * (q / 2 : ℕ) * (B_s : ℤ)) := mul_le_mul_of_nonneg_left h1 zero_le_two
      _ = 2 * ((q / 2 : ℕ) : ℤ) * ((d : ℤ) * (B_s : ℤ)) := by ring
      _ ≤ (q : ℤ) * ((d : ℤ) * (B_s : ℤ)) := h3
      _ = (q : ℤ) * (d : ℤ) * (B_s : ℤ) := by ring
  have hdm : |(delta q t : ℤ) * (plainLift m).coeffs i| ≤ (q : ℤ) := by
    rw [abs_of_nonneg (mul_nonneg (Int.natCast_nonneg _) (plainLift_nonneg m i))]
    have h1 := mul_le_mul_of_nonneg_left (plainLift_le m i) (Int.natCast_nonneg (delta q t))
    have h2 : (delta q t : ℤ) * (t - 1 : ℕ) ≤ (q : ℤ) := by
      exact_mod_cast ((Nat.mul_le_mul_left _ (Nat.sub_le t 1)).trans (Nat.div_mul_le_self q t))
    linarith
  have hv_lt : 2 * |v.coeffs i| < (q : ℤ) := by
    have hB' : (2 : ℤ) * (B_v : ℤ) < (q : ℤ) := by exact_mod_cast hB
    linarith [hv i]
  have htri : (q : ℤ) * |K.coeffs i| ≤ |(centerLiftPoly ct.body).coeffs i| +
      |(centerLiftPoly ct.mask * s).coeffs i| + |(delta q t : ℤ) * (plainLift m).coeffs i| +
      |v.coeffs i| := by
    rw [← abs_of_pos hq_pos, ← abs_mul, hqK]
    linarith [abs_sub ((centerLiftPoly ct.body).coeffs i - (centerLiftPoly ct.mask * s).coeffs i -
        (delta q t : ℤ) * (plainLift m).coeffs i) (v.coeffs i),
      abs_sub ((centerLiftPoly ct.body).coeffs i - (centerLiftPoly ct.mask * s).coeffs i)
        ((delta q t : ℤ) * (plainLift m).coeffs i),
      abs_sub ((centerLiftPoly ct.body).coeffs i) ((centerLiftPoly ct.mask * s).coeffs i)]
  have h2K : 2 * |K.coeffs i| < ((d * B_s + 4 : ℕ) : ℤ) := by
    have h2qK : (q : ℤ) * (2 * |K.coeffs i|) < (q : ℤ) * ((d * B_s + 4 : ℕ) : ℤ) := by
      push_cast
      linarith
    exact lt_of_mul_lt_mul_left h2qK hq_pos.le
  have hcoe : ((K.coeffs i).natAbs : ℤ) = |K.coeffs i| := Int.natCast_natAbs _
  rw [← hcoe]
  exact Int.ofNat_le.mpr (by omega)

/-- Integer wrap-around decomposition for plaintext multiplication:
`plainLift m₁ * plainLift m₂ = plainLift (m₁ * m₂) + t • W` with `‖W‖_∞ ≤ d * (t - 1)`. -/
theorem plainMulWrap_exists {d t : ℕ} [NeZero t] (m₁ m₂ : Negacyclic (ZMod t) d) :
    ∃ W : Negacyclic ℤ d,
      plainLift m₁ * plainLift m₂ = plainLift (m₁ * m₂) + (t : ℤ) • W ∧
      ∀ i : Fin d, |W.coeffs i| ≤ (d * (t - 1) : ℕ) := by
  have ht_pos : 0 < t := NeZero.pos t
  obtain ⟨W, hW_eq⟩ := exists_quot_of_castPoly_eq t
    (plainLift m₁ * plainLift m₂) (plainLift (m₁ * m₂)) (by
      rw [map_mul, castPoly_plainLift, castPoly_plainLift, castPoly_plainLift])
  refine ⟨W, hW_eq, fun i => ?_⟩
  have hd_pos : 1 ≤ d := Fin.pos i
  have htW : (t : ℤ) * W.coeffs i =
      (plainLift m₁ * plainLift m₂).coeffs i - (plainLift (m₁ * m₂)).coeffs i := by
    have hi := congrArg (fun p : Negacyclic ℤ d => p.coeffs i) hW_eq
    simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hi
    linarith
  have hprod : |(plainLift m₁ * plainLift m₂).coeffs i| ≤
      (d : ℤ) * (t - 1 : ℕ) * (t - 1 : ℕ) := by
    simpa only [Negacyclic.coeffs_mul] using
      abs_negacyclicMul_le (abs_plainLift_le m₁) (abs_plainLift_le m₂) i
  have hmp_lo := plainLift_nonneg (m₁ * m₂) i
  have hmp_hi := plainLift_le (m₁ * m₂) i
  have hpb := abs_le.mp hprod
  have hbound : |(t : ℤ) * W.coeffs i| ≤ (t : ℤ) * ((d * (t - 1) : ℕ) : ℤ) := by
    rw [htW, abs_le]
    have h1 : (d : ℤ) * (t - 1 : ℕ) * (t - 1 : ℕ) + (t - 1 : ℕ) ≤
        (t : ℤ) * ((d * (t - 1) : ℕ) : ℤ) := by
      have hstep : d * (t - 1) + 1 ≤ d * t := by
        have hdt : d * (t - 1) + d = d * t := by
          rw [← mul_add_one, show t - 1 + 1 = t by omega]
        omega
      exact_mod_cast (calc d * (t - 1) * (t - 1) + (t - 1) = (d * (t - 1) + 1) * (t - 1) := by ring
        _ ≤ (d * t) * (t - 1) := Nat.mul_le_mul_right _ hstep
        _ = t * (d * (t - 1)) := by ring)
    constructor <;> linarith
  rw [abs_mul, abs_of_pos (Int.natCast_pos.mpr ht_pos)] at hbound
  exact le_of_mul_le_mul_left hbound (Int.natCast_pos.mpr ht_pos)

/-- Quadratic rounding-error `ℓ_∞` bound: if `2 * ‖δ_r‖_∞ ≤ q` for `r ∈ {0, 1, 2}` and
`‖s‖_∞ ≤ B_s`, then `2 * ‖δ₀ + δ₁ s + δ₂ s^2‖_∞ ≤ q * (1 + d * B_s + d^2 * B_s^2)`. -/
theorem roundError_quad_bound {d q B_s : ℕ}
    (s : Negacyclic ℤ d) (hs : ∀ i : Fin d, |s.coeffs i| ≤ B_s)
    (δ₀ δ₁ δ₂ : Negacyclic ℤ d)
    (hδ₀ : ∀ i : Fin d, 2 * |δ₀.coeffs i| ≤ (q : ℤ))
    (hδ₁ : ∀ i : Fin d, 2 * |δ₁.coeffs i| ≤ (q : ℤ))
    (hδ₂ : ∀ i : Fin d, 2 * |δ₂.coeffs i| ≤ (q : ℤ)) (i : Fin d) :
    2 * |(δ₀ + δ₁ * s + δ₂ * s ^ 2).coeffs i| ≤
      (q : ℤ) * (1 + (d : ℤ) * (B_s : ℤ) + (d : ℤ) ^ 2 * (B_s : ℤ) ^ 2) := by
  have h2δ (δ : Negacyclic ℤ d) (hδ : ∀ j, 2 * |δ.coeffs j| ≤ (q : ℤ)) (j : Fin d) :
      |((2 : ℤ) • δ).coeffs j| ≤ (q : ℕ) := by
    simp only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos (by decide : (0 : ℤ) < 2)]
    exact hδ j
  have hs2 : ∀ j : Fin d, |(s ^ 2).coeffs j| ≤ (d * B_s ^ 2 : ℕ) := fun j => by
    rw [sq]
    simpa only [Negacyclic.coeffs_mul, sq, Nat.cast_mul, mul_assoc] using
      abs_negacyclicMul_le hs hs j
  have hterm1 : 2 * |(δ₁ * s).coeffs i| ≤ (q : ℤ) * ((d : ℤ) * (B_s : ℤ)) := by
    have h := abs_negacyclicMul_le (h2δ δ₁ hδ₁) hs i
    have hsmul : ((2 : ℤ) • δ₁ * s).coeffs i = 2 * (δ₁ * s).coeffs i := by
      rw [smul_mul_assoc, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul]
    rw [← Negacyclic.coeffs_mul, hsmul, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)] at h
    linarith
  have hterm2 : 2 * |(δ₂ * s ^ 2).coeffs i| ≤ (q : ℤ) * ((d : ℤ) ^ 2 * (B_s : ℤ) ^ 2) := by
    have h := abs_negacyclicMul_le (h2δ δ₂ hδ₂) hs2 i
    have hsmul : ((2 : ℤ) • δ₂ * s ^ 2).coeffs i = 2 * (δ₂ * s ^ 2).coeffs i := by
      rw [smul_mul_assoc, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul]
    rw [← Negacyclic.coeffs_mul, hsmul, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)] at h
    push_cast at h
    linarith
  have htri : |(δ₀ + δ₁ * s + δ₂ * s ^ 2).coeffs i| ≤
      |δ₀.coeffs i| + |(δ₁ * s).coeffs i| + |(δ₂ * s ^ 2).coeffs i| := by
    simp only [Negacyclic.coeffs_add, Pi.add_apply]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have := hδ₀ i
  linarith

private theorem abs_lin7_le (x₁ x₂ x₃ x₄ x₅ x₆ x₇ : ℚ) :
    |-x₁ - x₂ + x₃ + x₄ - x₅ + x₆ + x₇| ≤
      |x₁| + |x₂| + |x₃| + |x₄| + |x₅| + |x₆| + |x₇| := by
  have h6 := abs_sub (-x₁) x₂
  rw [abs_neg] at h6
  linarith [abs_add_le (-x₁ - x₂ + x₃ + x₄ - x₅ + x₆) x₇, abs_add_le (-x₁ - x₂ + x₃ + x₄ - x₅) x₆,
    abs_sub (-x₁ - x₂ + x₃ + x₄) x₅, abs_add_le (-x₁ - x₂ + x₃) x₄, abs_add_le (-x₁ - x₂) x₃]

private theorem abs_scale_mul_le {c₁ c₂ x A : ℚ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hx : |x| ≤ A) :
    |c₁ * (c₂ * x)| ≤ c₁ * c₂ * A := by
  rw [← mul_assoc, abs_mul, abs_of_nonneg (mul_nonneg hc₁ hc₂)]
  exact mul_le_mul_of_nonneg_left hx (mul_nonneg hc₁ hc₂)

private theorem abs_scale_add_mul_le {d α β α' β' : ℕ} {c₁ c₂ : ℚ}
    {a b a' b' : Negacyclic ℤ d} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (ha : ∀ i, |a.coeffs i| ≤ α) (hb : ∀ i, |b.coeffs i| ≤ β)
    (ha' : ∀ i, |a'.coeffs i| ≤ α') (hb' : ∀ i, |b'.coeffs i| ≤ β') (i : Fin d) :
    |c₁ * (c₂ * (((a * b).coeffs i : ℚ) + ((a' * b').coeffs i : ℚ)))| ≤
      c₁ * c₂ * ((d : ℚ) * (α : ℚ) * (β : ℚ) + (d : ℚ) * (α' : ℚ) * (β' : ℚ)) :=
  abs_scale_mul_le hc₁ hc₂
    ((abs_add_le _ _).trans (add_le_add (abs_mul_rat_le ha hb i) (abs_mul_rat_le ha' hb' i)))

/-- BFV tensor multiplication phase identity and closed-form noise bound: the rounded integer
tensor triple `c = tensorMulInt t q ct₁ ct₂` satisfies the exact integer equation
`c.phase s = Δ • plainLift (m₁ * m₂) + v_tensor + q • k_prod` with
`‖v_tensor‖_∞ ≤ tensorNoiseBound d t q B_s B₁ B₂`. -/
theorem tensorMul_phase_and_noise_le {d t q B_s B₁ B₂ : ℕ} [NeZero t] [NeZero q]
    (s : Negacyclic ℤ d) (hs : ∀ i : Fin d, |s.coeffs i| ≤ B_s)
    (ct₁ ct₂ : Ciphertext d q) (m₁ m₂ : Negacyclic (ZMod t) d) (v₁ v₂ : Negacyclic ℤ d)
    (hph₁ : ct₁.phase (castPoly s) = castPoly ((delta q t : ℤ) • plainLift m₁ + v₁))
    (hph₂ : ct₂.phase (castPoly s) = castPoly ((delta q t : ℤ) • plainLift m₂ + v₂))
    (hv₁ : ∀ i : Fin d, |v₁.coeffs i| ≤ B₁) (hv₂ : ∀ i : Fin d, |v₂.coeffs i| ≤ B₂)
    (hB₁ : 2 * B₁ < q) (hB₂ : 2 * B₂ < q) :
    let c := tensorMulInt t q ct₁ ct₂
    ∃ v_tensor k_prod : Negacyclic ℤ d,
      c.phase s = (delta q t : ℤ) • plainLift (m₁ * m₂) + v_tensor + (q : ℤ) • k_prod ∧
      (tensorMul t ct₁ ct₂).phase (castPoly s) =
        castPoly ((delta q t : ℤ) • plainLift (m₁ * m₂) + v_tensor) ∧
      ∀ i : Fin d, |(v_tensor.coeffs i : ℚ)| ≤ tensorNoiseBound d t q B_s B₁ B₂ := by
  have hq_pos : 0 < q := NeZero.pos q
  have hq_rat : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq_pos
  obtain ⟨K₁, hK₁_eq, hK₁_bd⟩ := phaseCarry_exists_and_bound s hs ct₁ m₁ v₁ hph₁ hv₁ hB₁
  obtain ⟨K₂, hK₂_eq, hK₂_bd⟩ := phaseCarry_exists_and_bound s hs ct₂ m₂ v₂ hph₂ hv₂ hB₂
  obtain ⟨W, hW_eq, hW_bd⟩ := plainMulWrap_exists m₁ m₂
  let c := tensorMulInt t q ct₁ ct₂
  let M₁ := plainLift m₁
  let M₂ := plainLift m₂
  let a₁ := centerLiftPoly ct₁.mask
  let b₁ := centerLiftPoly ct₁.body
  let a₂ := centerLiftPoly ct₂.mask
  let b₂ := centerLiftPoly ct₂.body
  let k_prod := W + M₁ * K₂ + M₂ * K₁ + (t : ℤ) • (K₁ * K₂)
  let v_tensor := c.phase s - (delta q t : ℤ) • plainLift (m₁ * m₂) - (q : ℤ) • k_prod
  have hint_eq : c.phase s =
      (delta q t : ℤ) • plainLift (m₁ * m₂) + v_tensor + (q : ℤ) • k_prod := by
    simp only [v_tensor]
    abel
  have hmod_eq : (tensorMul t ct₁ ct₂).phase (castPoly s) =
      castPoly ((delta q t : ℤ) • plainLift (m₁ * m₂) + v_tensor) := by
    simpa only [QuadCiphertext.phase, QuadCiphertext.map, tensorMul, map_add, map_mul, map_pow,
      castPoly_smul_self, add_zero] using congrArg (castPoly (q := q)) hint_eq
  let δ₀ := (q : ℤ) • c.c0 - (t : ℤ) • (b₁ * b₂)
  let δ₁ := (q : ℤ) • c.c1 - (t : ℤ) • (-(a₁ * b₂ + a₂ * b₁))
  let δ₂ := (q : ℤ) • c.c2 - (t : ℤ) • (a₁ * a₂)
  have hqv : (q : ℤ) • v_tensor =
      -((q : ℤ) • (((q % t : ℕ) : ℤ) • W)) - ((q % t : ℕ) : ℤ) • ((delta q t : ℤ) • (M₁ * M₂)) +
      (t : ℤ) • ((delta q t : ℤ) • (M₁ * v₂ + M₂ * v₁)) + (t : ℤ) • (v₁ * v₂) -
      (q : ℤ) • (((q % t : ℕ) : ℤ) • (M₁ * K₂ + M₂ * K₁)) +
      (q : ℤ) • ((t : ℤ) • (v₁ * K₂ + v₂ * K₁)) + (δ₀ + δ₁ * s + δ₂ * s ^ 2) := by
    let ι := algebraMap ℤ (Negacyclic ℤ d)
    have hqt : ι (q : ℤ) = ι (t : ℤ) * ι (delta q t : ℤ) + ι ((q % t : ℕ) : ℤ) := by
      rw [← map_mul, ← map_add]
      exact congrArg ι (by exact_mod_cast (Nat.div_add_mod q t).symm)
    have hC : b₁ * b₂ + -(a₁ * b₂ + a₂ * b₁) * s + a₁ * a₂ * s ^ 2 =
        ((delta q t : ℤ) • M₁ + v₁ + (q : ℤ) • K₁) *
          ((delta q t : ℤ) • M₂ + v₂ + (q : ℤ) • K₂) := by
      rw [← hK₁_eq, ← hK₂_eq]
      ring
    simp only [v_tensor, k_prod, δ₀, δ₁, δ₂, QuadCiphertext.phase, Algebra.smul_def] at hC hW_eq ⊢
    linear_combination ι (t : ℤ) * hC + ι (q : ℤ) * ι (delta q t : ℤ) * hW_eq +
      (-(ι (delta q t : ℤ) * (M₁ * M₂)) - ι (q : ℤ) * (W + M₁ * K₂ + M₂ * K₁)) * hqt
  refine ⟨v_tensor, k_prod, hint_eq, hmod_eq, fun i => ?_⟩
  have hround_r : (2 : ℚ) * |((δ₀ + δ₁ * s + δ₂ * s ^ 2).coeffs i : ℚ)| ≤
      (q : ℚ) * (1 + (d : ℚ) * (B_s : ℚ) + (d : ℚ) ^ 2 * (B_s : ℚ) ^ 2) := by
    exact_mod_cast roundError_quad_bound s hs δ₀ δ₁ δ₂
      (two_mul_abs_roundScalePoly_error_le hq_pos t _)
      (two_mul_abs_roundScalePoly_error_le hq_pos t _)
      (two_mul_abs_roundScalePoly_error_le hq_pos t _) i
  simp only [Negacyclic.coeffs_add, Pi.add_apply, Int.cast_add] at hround_r
  have hW_q : |(W.coeffs i : ℚ)| ≤ (d : ℚ) * ((t - 1 : ℕ) : ℚ) := by
    exact_mod_cast (show |W.coeffs i| ≤ (d : ℤ) * (t - 1 : ℕ) by
      simpa only [Nat.cast_mul] using hW_bd i)
  have htDelta : (t : ℚ) * ((q / t : ℕ) : ℚ) ≤ (q : ℚ) := by exact_mod_cast Nat.mul_div_le q t
  have hDelta_tm1 : ((q / t : ℕ) : ℚ) * ((t - 1 : ℕ) : ℚ) ≤ (q : ℚ) := by
    exact_mod_cast ((Nat.mul_le_mul_left _ (Nat.sub_le t 1)).trans (Nat.div_mul_le_self q t))
  have h1 := abs_scale_mul_le (Nat.cast_nonneg q) (Nat.cast_nonneg (q % t)) hW_q
  have h2 := (abs_scale_mul_le (Nat.cast_nonneg (q % t)) (Nat.cast_nonneg (q / t))
      (abs_mul_rat_le (abs_plainLift_le m₁) (abs_plainLift_le m₂) i)).trans
    (show _ ≤ (q : ℚ) * ((q % t : ℕ) : ℚ) * (d : ℚ) * ((t - 1 : ℕ) : ℚ) by
      linarith [mul_le_mul_of_nonneg_left hDelta_tm1
        (by positivity : (0 : ℚ) ≤ ((q % t : ℕ) : ℚ) * d * (t - 1 : ℕ))])
  have h3 := (abs_scale_add_mul_le (Nat.cast_nonneg t) (Nat.cast_nonneg (q / t))
      (abs_plainLift_le m₁) hv₂ (abs_plainLift_le m₂) hv₁ i).trans
    (mul_le_mul_of_nonneg_right htDelta (by positivity))
  have h4 : |(t : ℚ) * ((v₁ * v₂).coeffs i : ℚ)| ≤ (t : ℚ) * ((d : ℚ) * (B₁ : ℚ) * (B₂ : ℚ)) := by
    simpa only [one_mul] using abs_scale_mul_le zero_le_one (Nat.cast_nonneg t)
      (abs_mul_rat_le hv₁ hv₂ i)
  have h5 := abs_scale_add_mul_le (Nat.cast_nonneg q) (Nat.cast_nonneg (q % t))
    (abs_plainLift_le m₁) hK₂_bd (abs_plainLift_le m₂) hK₁_bd i
  have h6 := abs_scale_add_mul_le (Nat.cast_nonneg q) (Nat.cast_nonneg t)
    hv₁ hK₂_bd hv₂ hK₁_bd i
  have hi := congrArg (fun p : Negacyclic ℤ d => (p.coeffs i : ℚ)) hqv
  simp only [M₁, M₂, delta, Negacyclic.coeffs_add, Negacyclic.coeffs_sub, Negacyclic.coeffs_neg,
    Negacyclic.coeffs_smul, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
    smul_eq_mul, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_mul, Int.cast_natCast] at hi
  have htotal : (q : ℚ) * |(v_tensor.coeffs i : ℚ)| ≤
      (q : ℚ) * tensorNoiseBound d t q B_s B₁ B₂ := by
    rw [show (q : ℚ) * |(v_tensor.coeffs i : ℚ)| = |(q : ℚ) * (v_tensor.coeffs i : ℚ)| by
      rw [abs_mul, abs_of_pos hq_rat], hi]
    refine (abs_lin7_le _ _ _ _ _ _ _).trans
      ((add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) h4) h5)
          h6)
        (show |(δ₀.coeffs i : ℚ) + ((δ₁ * s).coeffs i : ℚ) + ((δ₂ * s ^ 2).coeffs i : ℚ)| ≤
            (q : ℚ) * (1 / 2 * (1 + (d : ℚ) * (B_s : ℚ) + (d : ℚ) ^ 2 * (B_s : ℚ) ^ 2)) by
          linarith)).trans_eq ?_)
    dsimp only [tensorNoiseBound]
    have hq_cancel : (q : ℚ) * ((t : ℚ) / (q : ℚ) * ((d : ℚ) * (B₁ : ℚ) * (B₂ : ℚ))) =
        (t : ℚ) * ((d : ℚ) * (B₁ : ℚ) * (B₂ : ℚ)) := by
      rw [← mul_assoc, mul_div_cancel₀ _ hq_rat.ne']
    conv_rhs => rw [mul_add, mul_add, mul_add, hq_cancel]
    ring
  exact le_of_mul_le_mul_left htotal hq_rat

/-! ### Unscaled Relinearization, Multiplication, and Automorphism Key-Switching -/

/-- Full BFV homomorphic multiplication: `tensorMul` followed by `relin`. -/
@[expose] def mul (t : ℕ) {d q : ℕ} (b ℓ : ℕ) (rlk : KeySwitchKey d q ℓ)
    (ct₁ ct₂ : Ciphertext d q) : Ciphertext d q :=
  relin b ℓ rlk (tensorMul t ct₁ ct₂)

/-- BFV multiplication + relinearization phase identity and closed-form noise bound: proves both
the exact integer tensor equation `c.phase s = Δ • plainLift (m₁ * m₂) + v_tensor + q • k_prod`
and the relinearized ciphertext phase `Δ • plainLift (m₁ * m₂) + v_mul` with
`‖v_mul‖_∞ ≤ tensorNoiseBound d t q B_s B₁ B₂ + ℓ * d * (2^b - 1) * B_ksk`. -/
theorem mul_phase_and_noise_le {d t q : ℕ} [NeZero t] [NeZero q]
    (b ℓ B_ksk B_s B₁ B₂ : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic ℤ d) (hs : ∀ i : Fin d, |s.coeffs i| ≤ B_s)
    (rlk : KeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d)
    (hrlk : IsKSK b (castPoly s) ((castPoly s) ^ 2) rlk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct₁ ct₂ : Ciphertext d q) (m₁ m₂ : Negacyclic (ZMod t) d) (v₁ v₂ : Negacyclic ℤ d)
    (hph₁ : ct₁.phase (castPoly s) = castPoly ((delta q t : ℤ) • plainLift m₁ + v₁))
    (hph₂ : ct₂.phase (castPoly s) = castPoly ((delta q t : ℤ) • plainLift m₂ + v₂))
    (hv₁ : ∀ i : Fin d, |v₁.coeffs i| ≤ B₁) (hv₂ : ∀ i : Fin d, |v₂.coeffs i| ≤ B₂)
    (hB₁ : 2 * B₁ < q) (hB₂ : 2 * B₂ < q) :
    let c := tensorMulInt t q ct₁ ct₂
    ∃ v_tensor k_prod v_mul : Negacyclic ℤ d,
      c.phase s = (delta q t : ℤ) • plainLift (m₁ * m₂) + v_tensor + (q : ℤ) • k_prod ∧
      (mul t b ℓ rlk ct₁ ct₂).phase (castPoly s) =
        castPoly ((delta q t : ℤ) • plainLift (m₁ * m₂) + v_mul) ∧
      ∀ i : Fin d, |(v_mul.coeffs i : ℚ)| ≤
        tensorNoiseBound d t q B_s B₁ B₂ + ((ℓ * d * (2 ^ b - 1) * B_ksk : ℕ) : ℚ) := by
  obtain ⟨v_tensor, k_prod, hint_eq, hquad_ph, hv_tensor_bd⟩ :=
    tensorMul_phase_and_noise_le s hs ct₁ ct₂ m₁ m₂ v₁ v₂ hph₁ hph₂ hv₁ hv₂ hB₁ hB₂
  obtain ⟨hrelin_ph, hrelin_bd⟩ :=
    relin_phase_and_noise_le b ℓ B_ksk hq (castPoly s) rlk e_int hrlk he (tensorMul t ct₁ ct₂)
  let e_ks := polyDecomp b ℓ (tensorMul t ct₁ ct₂).c2 ⬝ᵥ e_int
  refine ⟨v_tensor, k_prod, v_tensor + e_ks, hint_eq, ?_, fun i => ?_⟩
  · rw [mul, hrelin_ph, hquad_ph, ← map_add, add_assoc]
  · have htri : |((v_tensor + e_ks).coeffs i : ℚ)| ≤
        |(v_tensor.coeffs i : ℚ)| + |(e_ks.coeffs i : ℚ)| := by
      simp only [Negacyclic.coeffs_add, Pi.add_apply, Int.cast_add]
      exact abs_add_le _ _
    have hks : |(e_ks.coeffs i : ℚ)| ≤ ((ℓ * d * (2 ^ b - 1) * B_ksk : ℕ) : ℚ) := by
      exact_mod_cast hrelin_bd i
    linarith [hv_tensor_bd i]

/-- BFV homomorphic multiplication decryption correctness: `mul t b ℓ rlk ct₁ ct₂` decrypts to
`m₁ * m₂` whenever the closed-form multiplication noise bound satisfies the decryption guard. -/
theorem decrypt_mul {d t q : ℕ} [NeZero t] [NeZero q]
    (b ℓ B_ksk B_s B₁ B₂ : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic ℤ d) (hs : ∀ i : Fin d, |s.coeffs i| ≤ B_s)
    (rlk : KeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d)
    (hrlk : IsKSK b (castPoly s) ((castPoly s) ^ 2) rlk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct₁ ct₂ : Ciphertext d q) (m₁ m₂ : Negacyclic (ZMod t) d) (v₁ v₂ : Negacyclic ℤ d)
    (hph₁ : ct₁.phase (castPoly s) = castPoly ((delta q t : ℤ) • plainLift m₁ + v₁))
    (hph₂ : ct₂.phase (castPoly s) = castPoly ((delta q t : ℤ) • plainLift m₂ + v₂))
    (hv₁ : ∀ i : Fin d, |v₁.coeffs i| ≤ B₁) (hv₂ : ∀ i : Fin d, |v₂.coeffs i| ≤ B₂)
    (hdec : 2 * ((t : ℚ) * (tensorNoiseBound d t q B_s B₁ B₂ +
        ((ℓ * d * (2 ^ b - 1) * B_ksk : ℕ) : ℚ)) + ((q % t : ℕ) : ℚ) * ((t - 1 : ℕ) : ℚ)) <
        (q : ℚ)) :
    decrypt t (castPoly s) (mul t b ℓ rlk ct₁ ct₂) = m₁ * m₂ := by
  by_cases hd : d = 0
  · subst hd
    ext i
    exact Fin.elim0 i
  have hd1 : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hd
  have ht1 : (1 : ℚ) ≤ (t : ℚ) := by exact_mod_cast NeZero.pos t
  have hBK1 : (1 : ℚ) ≤ (((d * B_s + 3) / 2 : ℕ) : ℚ) := by
    exact_mod_cast (show 1 ≤ (d * B_s + 3) / 2 by omega)
  have hlin : ((B₁ : ℚ) + (B₂ : ℚ)) ≤ (t : ℚ) * tensorNoiseBound d t q B_s B₁ B₂ := by
    have hcoeff : (1 : ℚ) ≤
        (d : ℚ) * ((t : ℚ) * (((d * B_s + 3) / 2 : ℕ) : ℚ) + ((t - 1 : ℕ) : ℚ)) := by
      have htm1 : (0 : ℚ) ≤ ((t - 1 : ℕ) : ℚ) := Nat.cast_nonneg _
      have htBK : (1 : ℚ) ≤ (t : ℚ) * (((d * B_s + 3) / 2 : ℕ) : ℚ) :=
        one_le_mul_of_one_le_of_one_le ht1 hBK1
      exact one_le_mul_of_one_le_of_one_le hd1 (by linarith)
    have hB_nn : (0 : ℚ) ≤ (B₁ : ℚ) + (B₂ : ℚ) := by positivity
    have htb : ((B₁ : ℚ) + (B₂ : ℚ)) ≤ tensorNoiseBound d t q B_s B₁ B₂ := by
      dsimp only [tensorNoiseBound]
      have hnonneg : (0 : ℚ) ≤ ((t : ℚ) / (q : ℚ)) * ((d : ℚ) * (B₁ : ℚ) * (B₂ : ℚ)) +
          2 * ((q % t : ℕ) : ℚ) * (d : ℚ) * ((t - 1 : ℕ) : ℚ) *
            (1 + (((d * B_s + 3) / 2 : ℕ) : ℚ)) +
          (1 / 2 : ℚ) * (1 + (d : ℚ) * (B_s : ℚ) + ((d : ℚ) ^ 2) * ((B_s : ℚ) ^ 2)) := by
        positivity
      have hmul := mul_le_mul_of_nonneg_right hcoeff hB_nn
      linarith
    exact (le_mul_of_one_le_left hB_nn ht1).trans (mul_le_mul_of_nonneg_left htb (by linarith))
  have hBsum : (2 : ℚ) * ((B₁ : ℚ) + (B₂ : ℚ)) < (q : ℚ) := by
    have hrest : (0 : ℚ) ≤ (t : ℚ) * ((ℓ * d * (2 ^ b - 1) * B_ksk : ℕ) : ℚ) +
        ((q % t : ℕ) : ℚ) * ((t - 1 : ℕ) : ℚ) := by positivity
    linarith
  have hB₁ : 2 * B₁ < q := by exact_mod_cast (show (2 : ℚ) * (B₁ : ℚ) < (q : ℚ) by linarith)
  have hB₂ : 2 * B₂ < q := by exact_mod_cast (show (2 : ℚ) * (B₂ : ℚ) < (q : ℚ) by linarith)
  obtain ⟨_, _, v_mul, _, hph, hbd⟩ :=
    mul_phase_and_noise_le b ℓ B_ksk B_s B₁ B₂ hq s hs rlk e_int hrlk he
      ct₁ ct₂ m₁ m₂ v₁ v₂ hph₁ hph₂ hv₁ hv₂ hB₁ hB₂
  exact decrypt_correct_of_rat_bound (castPoly s) _ (m₁ * m₂) v_mul hph hbd hdec

/-- BFV Galois automorphism key-switching phase identity and noise bound: when `Nat.Coprime k d`,
`automorphKeySwitch` evaluates `τ_k(m)` with additive noise
`‖v_aut‖_∞ ≤ B_v + ℓ * d * (2^b - 1) * B_ksk + q % t`. -/
theorem automorphKeySwitch_phase_and_noise_le {d t q : ℕ} [NeZero t] [NeZero q]
    (b ℓ B_ksk B_v : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (k : ℕ) (hk : Odd k) (hcop : Nat.Coprime k d)
    (s : Negacyclic (ZMod q) d) (autk : KeySwitchKey d q ℓ)
    (e_int : Fin ℓ → Negacyclic ℤ d)
    (hautk : IsKSK b s (galoisAutomorph k hk s) autk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d) (v : Negacyclic ℤ d)
    (hph : ct.phase s = castPoly ((delta q t : ℤ) • plainLift m + v))
    (hv : ∀ i : Fin d, |v.coeffs i| ≤ B_v) :
    ∃ v_aut : Negacyclic ℤ d,
      (automorphKeySwitch b ℓ k hk autk ct).phase s =
        castPoly ((delta q t : ℤ) • plainLift (galoisAutomorph k hk m) + v_aut) ∧
      ∀ i : Fin d, |v_aut.coeffs i| ≤ (B_v + ℓ * d * (2 ^ b - 1) * B_ksk + q % t : ℕ) := by
  have ht_pos : 0 < t := NeZero.pos t
  obtain ⟨hks_ph, hks_bd⟩ :=
    phase_automorphKeySwitch_noise_le b ℓ B_ksk hq k hk s autk e_int hautk he ct
  let e_ks := polyDecomp b ℓ (galoisAutomorph k hk ct.mask) ⬝ᵥ e_int
  let m_tau := galoisAutomorph k hk m
  let m_tau_int := galoisAutomorph k hk (plainLift m)
  obtain ⟨w, hw_eq⟩ := exists_quot_of_castPoly_eq t m_tau_int (plainLift m_tau) (by
    rw [mapPoly_galoisAutomorph, castPoly_plainLift, castPoly_plainLift])
  have hw_bd : ∀ i : Fin d, |w.coeffs i| ≤ 1 := fun i => by
    have hm_bd := abs_le.mp (abs_galoisAutomorph_le hk hcop (abs_plainLift_le m) i)
    have hl_lo := plainLift_nonneg m_tau i
    have hl_hi := plainLift_le m_tau i
    have htw : (t : ℤ) * w.coeffs i = m_tau_int.coeffs i - (plainLift m_tau).coeffs i := by
      have hi := congrArg (fun p : Negacyclic ℤ d => p.coeffs i) hw_eq
      simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at hi
      linarith
    have hbd2 : |(t : ℤ) * w.coeffs i| < 2 * (t : ℤ) := by
      dsimp only [m_tau_int] at htw
      rw [htw, abs_lt]
      constructor <;> omega
    rw [abs_mul, abs_of_pos (Int.natCast_pos.mpr ht_pos)] at hbd2
    have hlt2 : |w.coeffs i| < 2 :=
      lt_of_mul_lt_mul_left (by simpa only [mul_comm (2 : ℤ)] using hbd2) (Int.natCast_nonneg t)
    omega
  let v_aut := galoisAutomorph k hk v - e_ks - ((q % t : ℕ) : ℤ) • w
  have hqt : (t : ℤ) * ((q / t : ℕ) : ℤ) + ((q % t : ℕ) : ℤ) = (q : ℤ) := by
    exact_mod_cast Nat.div_add_mod q t
  refine ⟨v_aut, ?_, fun i => ?_⟩
  · rw [hks_ph, hph, ← mapPoly_galoisAutomorph, map_add, galoisAutomorph_smul, ← map_sub]
    have hpoly : (delta q t : ℤ) • m_tau_int + galoisAutomorph k hk v - e_ks =
        (delta q t : ℤ) • plainLift m_tau + v_aut + (q : ℤ) • w := by
      ext i
      have hwi := congrArg (fun p : Negacyclic ℤ d => p.coeffs i) hw_eq
      simp only [v_aut, Negacyclic.coeffs_add, Negacyclic.coeffs_sub, Negacyclic.coeffs_smul,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hwi ⊢
      linear_combination (delta q t : ℤ) * hwi + w.coeffs i * hqt
    rw [hpoly, map_add, castPoly_smul_self, add_zero]
  · simp only [v_aut, Negacyclic.coeffs_sub, Negacyclic.coeffs_smul, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    have t1 := abs_sub ((galoisAutomorph k hk v).coeffs i - e_ks.coeffs i)
      (((q % t : ℕ) : ℤ) * w.coeffs i)
    have t2 := abs_sub ((galoisAutomorph k hk v).coeffs i) (e_ks.coeffs i)
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)] at t1
    have hv_tau := abs_galoisAutomorph_le hk hcop hv i
    have hks := hks_bd i
    have hrm := mul_le_mul_of_nonneg_left (hw_bd i) (Int.natCast_nonneg (q % t))
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
    linarith

/-- BFV Galois automorphism key-switching decryption correctness. -/
theorem decrypt_automorphKeySwitch {d t q : ℕ} [NeZero t] [NeZero q]
    (b ℓ B_ksk B_v : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (k : ℕ) (hk : Odd k) (hcop : Nat.Coprime k d)
    (s : Negacyclic (ZMod q) d) (autk : KeySwitchKey d q ℓ)
    (e_int : Fin ℓ → Negacyclic ℤ d)
    (hautk : IsKSK b s (galoisAutomorph k hk s) autk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d) (v : Negacyclic ℤ d)
    (hph : ct.phase s = castPoly ((delta q t : ℤ) • plainLift m + v))
    (hv : ∀ i : Fin d, |v.coeffs i| ≤ B_v)
    (hdec : 2 * (t * (B_v + ℓ * d * (2 ^ b - 1) * B_ksk + q % t) + (q % t) * (t - 1)) < q) :
    decrypt t s (automorphKeySwitch b ℓ k hk autk ct) = galoisAutomorph k hk m := by
  obtain ⟨v_aut, hph_aut, hbd⟩ := automorphKeySwitch_phase_and_noise_le b ℓ B_ksk B_v
    hq k hk hcop s autk e_int hautk he ct m v hph hv
  exact decrypt_correct_of_nat_bound s _ (galoisAutomorph k hk m) v_aut hph_aut hbd hdec

end

/-! ## Single-Ciphertext Indistinguishability and Circular Security -/

section

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Rank-1 Module-LWE Bridge and Concrete Single-Ciphertext Indistinguishability -/

/-- Scaled plaintext embedding `Δ • castPoly (plainLift m)` in `Negacyclic (ZMod q) d`. -/
@[expose] def scalePlain {d q t : ℕ} (m : Negacyclic (ZMod t) d) : Negacyclic (ZMod q) d :=
  (delta q t : ZMod q) • castPoly (plainLift m)

/-- Distribution of a BFV ciphertext `(a, a * s + e + Δ • m)` encrypting `m`. -/
@[expose] noncomputable def ciphertextLaw {d q t : ℕ} [NeZero q]
    (secretLaw errorLaw : PMF (Negacyclic (ZMod q) d))
    (m : Negacyclic (ZMod t) d) : PMF (Ciphertext d q) :=
  shiftCtLaw secretLaw errorLaw (scalePlain (q := q) m)

/-- `ciphertextLaw` with integer-cast errors agrees with sampling `s`, uniform `a`, and integer
error `v`, then applying `BFV.encrypt`. -/
theorem ciphertextLaw_eq_encrypt {d q t : ℕ} [NeZero q]
    (secretLaw : PMF (Negacyclic (ZMod q) d)) (errorIntLaw : PMF (Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d) :
    ciphertextLaw secretLaw (errorIntLaw.map castPoly) m = do
      let s ← secretLaw
      let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
      let v ← errorIntLaw
      return encrypt t s a v m := by
  simp only [ciphertextLaw, shiftCtLaw, encrypt, scalePlain, pmf_norm, map_add]
  refine congrArg (PMF.bind _) (funext fun s => congrArg (PMF.bind _) (funext fun a =>
    congrArg (PMF.bind _) (funext fun v => congrArg PMF.pure ?_)))
  congr 1
  ext i
  simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_smul, coeffs_mapPoly, Int.coe_castRingHom,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
  ring

/-- Concrete single-ciphertext, fixed-two-message symmetric distinguishing advantage bound for BFV
from rank-1 `ModuleLWE`, valid for any modulus `q` (including powers of two `q = 2^k` with
`t = 2`). -/
theorem oneTime_advantage_le {d q t : ℕ} [NeZero q]
    (secretLaw errorLaw : PMF (Fin 1 → Fin d → ZMod q)) (m₀ m₁ : Negacyclic (ZMod t) d)
    (D : Ciphertext d q → ProbComp Bool) :
    Game.advantage
        ((ciphertextLaw (polyLaw secretLaw) (polyLaw errorLaw) m₀).bind fun ct =>
          ProbComp.eval (D ct))
        ((ciphertextLaw (polyLaw secretLaw) (polyLaw errorLaw) m₁).bind fun ct =>
          ProbComp.eval (D ct)) ≤
      ModuleLWE.advantage secretLaw errorLaw (fun A b =>
        D (shiftCt (scalePlain (q := q) m₀) (pairToCtEquiv d q (A, b)))) +
      ModuleLWE.advantage secretLaw errorLaw (fun A b =>
        D (shiftCt (scalePlain (q := q) m₁) (pairToCtEquiv d q (A, b)))) :=
  shiftCt_oneTime_advantage_le secretLaw errorLaw
    (scalePlain (q := q) m₀) (scalePlain (q := q) m₁) D

/-! ### Asymptotic Single-Ciphertext Indistinguishability from Rank-1 Module-LWE -/

/-- Encoded BFV ciphertext ensemble encrypting plaintext family `m κ` at security parameter `κ`. -/
@[expose] noncomputable def encodedEnsemble (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)))
    (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ)) (κ : ℕ) : PMF (List Bool) :=
  (ciphertextLaw (secret κ) (error κ) (m κ)).map encodeCiphertext

/-- Asymptotic single-ciphertext, fixed-two-message symmetric indistinguishability of BFV from
rank-1 `DecisionModuleLWEWith`: shifting `(a, a * s + e) ↦ (a, a * s + e + Δ • m)` in polynomial
time requires no coprimality between `t κ` and `q κ` and yields `ComputationallyIndistinguishable`
ciphertext ensembles for any two poly-time computable scaled plaintext families `m₀, m₁`. -/
theorem oneTime_indistinguishable_of_moduleLWEWith (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₀ κ))) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₁ κ))) encUnary (encList encNat))
    (hlwe : DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) d q secret error) :
    ComputationallyIndistinguishable
      (encodedEnsemble d q t (fun κ => polyLaw (secret κ)) (fun κ => polyLaw (error κ)) m₀)
      (encodedEnsemble d q t (fun κ => polyLaw (secret κ)) (fun κ => polyLaw (error κ)) m₁) :=
  shiftCtLaw_indistinguishable_of_moduleLWEWith d q hlwe
    (fun κ => scalePlain (q := q κ) (m₀ κ)) (fun κ => scalePlain (q := q κ) (m₁ κ)) hq hm₀ hm₁

/-- Asymptotic single-ciphertext, fixed-two-message symmetric indistinguishability of BFV from
rank-1 `DecisionModuleLWE` (uniform secret and independent polynomial errors). -/
theorem oneTime_indistinguishable_of_moduleLWE (d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (noise : (κ : ℕ) → PMF (Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₀ κ))) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₁ κ))) encUnary (encList encNat))
    (hlwe : DecisionModuleLWE (fun _ => 1) (fun _ => 1) d q noise) :
    ComputationallyIndistinguishable
      (encodedEnsemble d q t
        (fun κ => polyLaw (PMF.uniformOfFintype (Fin 1 → Fin (d κ) → ZMod (q κ))))
        (fun κ => polyLaw (PMF.pi fun _ : Fin 1 => noise κ)) m₀)
      (encodedEnsemble d q t
        (fun κ => polyLaw (PMF.uniformOfFintype (Fin 1 → Fin (d κ) → ZMod (q κ))))
        (fun κ => polyLaw (PMF.pi fun _ : Fin 1 => noise κ)) m₁) :=
  oneTime_indistinguishable_of_moduleLWEWith d q t _ _ m₀ m₁ hq hm₀ hm₁
    ((decisionModuleLWE_iff_decisionModuleLWEWith _ _ _ _ _).mp hlwe)

/-! ### Explicit BFV Relinearization Circular Security -/

/-- Joint distribution of an unscaled BFV relinearization key (`s^2 → s`) paired with a BFV
encryption of `m` under the same secret `s`. -/
@[expose] noncomputable def withRelinKeyLaw {d q t : ℕ} (ℓ : ℕ) [NeZero q] (b : ℕ)
    (secretLaw errorLaw : PMF (Negacyclic (ZMod q) d))
    (m : Negacyclic (ZMod t) d) : PMF (KeySwitchKey d q ℓ × Ciphertext d q) := do
  let s ← secretLaw
  let rlk ← kskLaw ℓ b errorLaw s (s ^ 2)
  let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
  let e ← errorLaw
  return (rlk, ⟨a, a * s + e + scalePlain (q := q) m⟩)

/-- Hybrid joint distribution with an independent uniform relinearization key. -/
@[expose] noncomputable def withUniformRelinKeyLaw {d q t : ℕ} (ℓ : ℕ) [NeZero q]
    (secretLaw errorLaw : PMF (Negacyclic (ZMod q) d)) (m : Negacyclic (ZMod t) d) :
    PMF (KeySwitchKey d q ℓ × Ciphertext d q) := do
  let rlk ← uniformKSK d q ℓ
  let ct ← ciphertextLaw secretLaw errorLaw m
  return (rlk, ct)

/-- Four-hop concrete single-ciphertext BFV distinguishing advantage bound with an unscaled
relinearization key: separates circular-security advantage (decoupling `rlk(s)` from `s`) from
rank-1 `ModuleLWE` advantage. -/
theorem relin_oneTime_advantage_le {d q t ℓ : ℕ} [NeZero q] (b : ℕ)
    (secretLaw errorLaw : PMF (Fin 1 → Fin d → ZMod q)) (m₀ m₁ : Negacyclic (ZMod t) d)
    (D : KeySwitchKey d q ℓ × Ciphertext d q → ProbComp Bool) :
    let evalD (p : PMF (KeySwitchKey d q ℓ × Ciphertext d q)) : Game :=
      p.bind fun x => ProbComp.eval (D x)
    let realG m := evalD (withRelinKeyLaw ℓ b (polyLaw secretLaw) (polyLaw errorLaw) m)
    let unifG m := evalD (withUniformRelinKeyLaw ℓ (polyLaw secretLaw) (polyLaw errorLaw) m)
    let D_lwe m A b_vec := do
      let raw ← ProbComp.uniform (Fin ℓ → Negacyclic (ZMod q) d × Negacyclic (ZMod q) d)
      D (⟨fun j => ⟨(raw j).1, (raw j).2⟩⟩,
        shiftCt (scalePlain (q := q) m) (pairToCtEquiv d q (A, b_vec)))
    Game.advantage (realG m₀) (realG m₁) ≤
      Game.advantage (realG m₀) (unifG m₀) + Game.advantage (realG m₁) (unifG m₁) +
      (ModuleLWE.advantage secretLaw errorLaw (D_lwe m₀) +
       ModuleLWE.advantage secretLaw errorLaw (D_lwe m₁)) := by
  dsimp only
  let secP := polyLaw secretLaw
  let errP := polyLaw errorLaw
  let evalD (p : PMF (KeySwitchKey d q ℓ × Ciphertext d q)) : Game :=
    p.bind fun x => ProbComp.eval (D x)
  let D_unif (ct : Ciphertext d q) : ProbComp Bool := do
    let raw ← ProbComp.uniform (Fin ℓ → Negacyclic (ZMod q) d × Negacyclic (ZMod q) d)
    D (⟨fun j => ⟨(raw j).1, (raw j).2⟩⟩, ct)
  have hhyb_eq (m : Negacyclic (ZMod t) d) :
      evalD (withUniformRelinKeyLaw ℓ secP errP m) =
        (ciphertextLaw secP errP m).bind fun ct => ProbComp.eval (D_unif ct) := by
    simp only [evalD, withUniformRelinKeyLaw, uniformKSK, D_unif, pmf_norm, ProbComp.eval_uniform]
    exact PMF.bind_comm _ _ _
  have hmid := oneTime_advantage_le secretLaw errorLaw m₀ m₁ D_unif
  rw [← hhyb_eq m₀, ← hhyb_eq m₁] at hmid
  refine ((Game.advantage_triangle _ (evalD (withUniformRelinKeyLaw ℓ secP errP m₀)) _).trans
    (add_le_add le_rfl
      ((Game.advantage_triangle _ (evalD (withUniformRelinKeyLaw ℓ secP errP m₁)) _).trans
        (add_le_add hmid (Game.advantage_comm _ _).le)))).trans_eq (by ac_rfl)

/-- Canonical encoding of `(rlk, sampleWord)`. -/
@[expose] def encodeRelinAndSample {d q ℓ : ℕ} (rlk : KeySwitchKey d q ℓ)
    (sampleWord : List Bool) : List Bool :=
  encProd encBits encBits (encodeKSK rlk, sampleWord)

/-- Real BFV circular-security ensemble: unscaled `rlk(s)` paired with `(a, a * s + e)`. -/
@[expose] noncomputable def circularRealEnsemble (d q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))) (κ : ℕ) : PMF (List Bool) := do
  let s ← secret κ
  let sP := Negacyclic.ofCoeffs (s 0)
  let rlk ← kskLaw (ℓ κ) (b κ) (polyLaw (error κ)) sP (sP ^ 2)
  let A ← PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin (d κ) → ZMod (q κ)))
  let e ← error κ
  return encodeRelinAndSample rlk (ModuleLWE.encodeSample (A, ModuleLWE.sample A s e))

/-- Ideal BFV circular-security ensemble: uniform `rlk` paired with uniform `(a, u)`. -/
@[expose] noncomputable def circularIdealEnsemble (d q ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)] (κ : ℕ) :
    PMF (List Bool) := do
  let rlk ← uniformKSK (d κ) (q κ) (ℓ κ)
  let p ← PMF.uniformOfFintype
    (Matrix (Fin 1) (Fin 1) (Fin (d κ) → ZMod (q κ)) × (Fin 1 → Fin (d κ) → ZMod (q κ)))
  return encodeRelinAndSample rlk (ModuleLWE.encodeSample p)

/-- Explicit BFV circular-security assumption for unscaled relinearization keys (`s^2 → s`),
stating `ComputationallyIndistinguishable` between `circularRealEnsemble` and
`circularIdealEnsemble`. This assumption is novel to this library: it packages the joint
pseudorandomness of an unscaled gadget key-switching key for `s^2` together with a rank-1
Module-LWE sample under the same secret `s`, against uniform strict-PPT word distinguishers.
Dropping the relinearization key implies rank-1 `DecisionModuleLWEWith`; unlike
`Encryption.CircularSecure` (bitwise key self-encryption), it covers quadratic key-switching keys
used by BFV relinearization and is plausible for standard nondegenerate RLWE parameter families. -/
@[expose] def CircularSecure (d q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))) : Prop :=
  ComputationallyIndistinguishable (circularRealEnsemble d q b ℓ secret error)
    (circularIdealEnsemble d q ℓ)

/-- Encoded joint ensemble of BFV relinearization key `rlk` and encryption of `m`. -/
@[expose] noncomputable def relinEncodedEnsemble (d q t b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ)) (κ : ℕ) : PMF (List Bool) :=
  (withRelinKeyLaw (ℓ κ) (b κ) (polyLaw (secret κ))
    (polyLaw (error κ)) (m κ)).map fun x => encodeRelinAndSample x.1 (encodeCiphertext x.2)

/-- Post-processing map shifting the sample component of an encoded `(rlk, sampleWord)` pair by
`scalePlain (q := q κ) (m κ)`. -/
@[expose] def relinPost (d q t : ℕ → ℕ)
    (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ)) (κ : ℕ) (word : List Bool) : List Bool :=
  let pair := (Decoder.pair Decoder.bits Decoder.bits).decode word
  encProd encBits encBits
    (pair.1, shiftWord (q κ) (coeffResidues (scalePlain (q := q κ) (m κ))) pair.2)

private theorem relinPost_apply {d q t ℓ : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ)) (κ : ℕ)
    (rlk : KeySwitchKey (d κ) (q κ) (ℓ κ))
    (p : Matrix (Fin 1) (Fin 1) (Fin (d κ) → ZMod (q κ)) × (Fin 1 → Fin (d κ) → ZMod (q κ))) :
    relinPost d q t m κ (encodeRelinAndSample rlk (ModuleLWE.encodeSample p)) =
      encodeRelinAndSample rlk (ModuleLWE.encodeSample
        (shiftSample (scalePlain (q := q κ) (m κ)) p)) := by
  simp only [relinPost, encodeRelinAndSample, Decoder.decode_enc, shiftWord_encodeSample]

/-- `relinPost` is computable in polynomial time whenever `q` and the scaled plaintext coefficient
residues `coeffResidues (scalePlain (q := q κ) (m κ))` are poly-time computable. -/
theorem computableInPolyTime_relinPost {d q t : ℕ → ℕ}
    {m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ)}
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m κ))) encUnary (encList encNat)) :
    ComputableInPolyTime (fun p : ℕ × List Bool => relinPost d q t m p.1 p.2)
      (encProd encUnary encBits) encBits := by
  have hsw := computableInPolyTime_shiftWord hq hm
  have hdec := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime.comp
    (ComputableInPolyTime.snd encUnary encBits)
  have h := (hdec.fst'.prod (hsw.comp ((ComputableInPolyTime.fst encUnary encBits).prod
    hdec.snd'))).encoding_comp
  exact h.of_enc_eq fun _ => congrArg (encProd encBits encBits) rfl

/-- Pushing `circularRealEnsemble` forward through `relinPost` yields
`relinEncodedEnsemble ... m`. -/
theorem circularRealEnsemble_map_relinPost (d q t b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ)) (κ : ℕ) :
    (circularRealEnsemble d q b ℓ secret error κ).map (relinPost d q t m κ) =
      relinEncodedEnsemble d q t b ℓ secret error m κ := by
  unfold circularRealEnsemble relinEncodedEnsemble withRelinKeyLaw
  simp only [pmf_norm]
  refine congrArg (PMF.bind _) (funext fun s => congrArg (PMF.bind _) (funext fun rlk => ?_))
  rw [← uniform_map_ofCoeffs_mat, PMF.bind_map]
  dsimp only [Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun A =>
    congrArg (PMF.bind _) (funext fun e => congrArg PMF.pure ?_))
  rw [relinPost_apply]
  refine congrArg (encodeRelinAndSample rlk)
    (congrArg ModuleLWE.encodeSample (congrArg (pairToCtEquiv (d κ) (q κ)).symm ?_))
  simp only [shiftCt, pairToCtEquiv_apply, ofCoeffs_sample_one]

/-- `relinPost` leaves `circularIdealEnsemble` invariant because the sample component is uniform. -/
theorem circularIdealEnsemble_map_relinPost (d q t ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ)) (κ : ℕ) :
    (circularIdealEnsemble d q ℓ κ).map (relinPost d q t m κ) =
      circularIdealEnsemble d q ℓ κ := by
  unfold circularIdealEnsemble
  simp only [pmf_norm]
  refine congrArg (PMF.bind _) (funext fun rlk => ?_)
  conv_rhs => rw [← uniform_map_shiftSample (scalePlain (q := q κ) (m κ)), PMF.bind_map]
  exact congrArg (PMF.bind _) (funext fun p => congrArg PMF.pure (relinPost_apply m κ rlk p))

/-- Step deriving asymptotic single-ciphertext, fixed-two-message symmetric indistinguishability
with an unscaled BFV relinearization key from `CircularSecure`: the joint encoded distributions
`(rlk, ct(m₀))` and `(rlk, ct(m₁))` are `ComputationallyIndistinguishable`. -/
theorem relin_oneTime_indistinguishable_of_circularSecure (d q t b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ)))
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₀ κ))) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime
      (fun κ => coeffResidues (scalePlain (q := q κ) (m₁ κ))) encUnary (encList encNat))
    (hcirc : CircularSecure d q b ℓ secret error) :
    ComputationallyIndistinguishable (relinEncodedEnsemble d q t b ℓ secret error m₀)
      (relinEncodedEnsemble d q t b ℓ secret error m₁) := by
  have h_unif (m : (κ : ℕ) → Negacyclic (ZMod (t κ)) (d κ))
      (hm : ComputableInPolyTime
        (fun κ => coeffResidues (scalePlain (q := q κ) (m κ))) encUnary (encList encNat)) :
      ComputationallyIndistinguishable (relinEncodedEnsemble d q t b ℓ secret error m)
        (circularIdealEnsemble d q ℓ) := by
    have hmap := hcirc.map (f := relinPost d q t m) (computableInPolyTime_relinPost hq hm)
    have hL : (fun κ => (circularRealEnsemble d q b ℓ secret error κ).map (relinPost d q t m κ)) =
        relinEncodedEnsemble d q t b ℓ secret error m :=
      funext fun κ => circularRealEnsemble_map_relinPost d q t b ℓ secret error m κ
    have hR : (fun κ => (circularIdealEnsemble d q ℓ κ).map (relinPost d q t m κ)) =
        circularIdealEnsemble d q ℓ :=
      funext fun κ => circularIdealEnsemble_map_relinPost d q t ℓ m κ
    rwa [hL, hR] at hmap
  exact (h_unif m₀ hm₀).trans (h_unif m₁ hm₁).symm

end

end Cslib.Crypto.RLWE.BFV
