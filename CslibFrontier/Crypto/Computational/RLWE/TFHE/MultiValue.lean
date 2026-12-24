/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE
public import CslibFrontier.Init

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# TFHE Multi-Value Programmable Bootstrapping (MV-PBS)

Deterministic multi-value programmable bootstrapping over `Negacyclic (ZMod q) d` for odd `q`,
evaluating `k` distinct scaled integer-valued negacyclic lookup tables
`gs : Fin k → ZMod (2 * d) → ℤ` on a single scalar LWE ciphertext `ct_in : LWECiphertext n q` by
factoring through a single shared `n`-step `blindRotate` accumulator (background:
[ChillottiGamaGeorgievaIzabachene2016], [GentrySahaiWaters2013]):

1. **Universal test polynomial and factor encoding** (`IsNegacyclicIntLUT`, `univTestPoly`,
   `mvInitPoly`, `mvFactorPoly`, `polyL1Norm`): proves
   `(1 - negacyclicMonomial 1) * univTestPoly d q = 2`, the cyclic-difference coefficient formulas
   `coeffs_mvFactorPoly_zero` and `coeffs_mvFactorPoly_pos` (so `polyL1Norm (mvFactorPoly g)` is the
   cyclic total variation of `g`, bounded by `2 * d * B` in `polyL1Norm_mvFactorPoly_le`), and for
   odd `q` the factorization
   `mvInitPoly d q scale * castPoly (mvFactorPoly g) = scale • testPoly (fun x => (g x : ZMod q))`
   (`mvInitPoly_mul_castPoly_mvFactorPoly`). Placing `(2 : ZMod q)⁻¹ * scale` inside `mvInitPoly`
   keeps `mvFactorPoly g` small-integer.
2. **Shared blind rotation and multi-output extraction** (`mvBlindRotate`, `mvExtract`, `mvPBS`,
   `mvPBSNoiseBound`): structurally factors all `k` outputs through a single `mvBlindRotate`
   accumulator followed by `k` plaintext multiplications, sample extractions, and LWE key switches,
   proving `mvBlindRotate_phase`, `mvExtract_mvFactorPoly_phase` (reusing
   `Cslib.abs_negacyclicMul_le_sum_abs_mul`), `mvPBS_phase`, `mvPBS_correct`, and
   `mvPBS_decode_correct`.
3. **Integer linear combination** (`lweLinComb`): proves `phase_lweLinComb` and
   `mvPBS_linComb_correct` for recombining `k` extracted MV-PBS outputs with weights
   `w : Fin k → ℤ`.

## Scope

All results are deterministic algebraic phase identities and worst-case `ℓ_∞` noise bounds for
multi-value PBS over `Negacyclic (ZMod q) d` with odd `q` (so `2` is invertible in `ZMod q`).
Mathematically, `mvPBS` factors all `k` lookup tables through one shared `mvBlindRotate`
accumulator `acc`; under direct call-by-value evaluation, saturated calls `mvPBS ... ct_in r` (and
`lweLinComb`'s separate `.mask` and `.body` sums) recompute unless callers bind
`let acc := mvBlindRotate ...` and call `mvExtract acc (mvFactorPoly (gs r))` (and bind each
`cts r`) once externally. Full-domain non-negacyclic bootstrapping,
key-switching-before-blind-rotation batching, sub-Gaussian noise tails, and computational security
are out of scope.
No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.IsNegacyclicIntLUT`: negacyclicity predicate `g (k + d) = -g k` for an
  integer-valued lookup table `g : ZMod (2 * d) → ℤ`.
* `Cslib.Crypto.RLWE.TFHE.univTestPoly`: universal test polynomial `∑ j : Fin d, X ^ j` in
  `Negacyclic (ZMod q) d`.
* `Cslib.Crypto.RLWE.TFHE.mvInitPoly`: scaled universal accumulator polynomial
  `((2 : ZMod q)⁻¹ * scale) • univTestPoly d q`.
* `Cslib.Crypto.RLWE.TFHE.mvFactorPoly`: small-integer factor polynomial
  `(1 - negacyclicMonomial 1) * ∑ j : Fin d, g j • X ^ j` in `Negacyclic ℤ d`.
* `Cslib.Crypto.RLWE.TFHE.polyL1Norm`: coefficient `ℓ₁` norm `∑ j : Fin d, (v.coeffs j).natAbs` of
  an integer negacyclic polynomial.
* `Cslib.Crypto.RLWE.TFHE.mvBlindRotate`: shared `n`-step blind rotation of `mvInitPoly d q scale`
  driven by `lweModSwitch (2 * d) ct_in`.
* `Cslib.Crypto.RLWE.TFHE.mvExtract`: plaintext multiplication by `castPoly v` followed by
  `sampleExtract`.
* `Cslib.Crypto.RLWE.TFHE.mvPBS`: multi-value PBS structurally factoring `k` outputs for
  `gs : Fin k → ZMod (2 * d) → ℤ` through one shared `mvBlindRotate` accumulator (callers wanting
  call-by-value sharing should bind `let acc := mvBlindRotate ...` externally).
* `Cslib.Crypto.RLWE.TFHE.mvPBSNoiseBound`: computable worst-case `ℓ_∞` noise bound
  `l1 * (n * (2 * ℓ * d * (2 ^ b_g - 1) * B_rgsw)) + d * ℓ_ks * (2 ^ b_ks - 1) * B_lweks`.
* `Cslib.Crypto.RLWE.TFHE.lweLinComb`: integer-weighted linear combination of `k` scalar LWE
  ciphertexts.

## Main results

* `Cslib.Crypto.RLWE.TFHE.IsNegacyclicIntLUT.cast`: casting a negacyclic integer LUT into `ZMod q`
  yields an `IsNegacyclicLUT d q`.
* `Cslib.Crypto.RLWE.TFHE.one_sub_negacyclicMonomial_mul_univTestPoly`:
  `(1 - negacyclicMonomial 1) * univTestPoly d q = 2`.
* `Cslib.Crypto.RLWE.TFHE.coeffs_mvFactorPoly_zero`: coefficient `0` of `mvFactorPoly g` equals
  `g 0 + g (d - 1)`.
* `Cslib.Crypto.RLWE.TFHE.coeffs_mvFactorPoly_pos`: for `0 < j.val`, coefficient `j` of
  `mvFactorPoly g` equals `g j - g (j - 1)`.
* `Cslib.Crypto.RLWE.TFHE.polyL1Norm_mvFactorPoly_le`: if `∀ x, |g x| ≤ B`, then
  `polyL1Norm (mvFactorPoly g) ≤ 2 * d * B`.
* `Cslib.Crypto.RLWE.TFHE.mvInitPoly_mul_castPoly_mvFactorPoly`: for odd `q`,
  `mvInitPoly d q scale * castPoly (mvFactorPoly g) = scale • testPoly (fun x => (g x : ZMod q))`.
* `Cslib.Crypto.RLWE.TFHE.mvBlindRotate_phase`: shared mod-switched phase `μ_ms` and blind-rotation
  error `e_br` for `mvBlindRotate`.
* `Cslib.Crypto.RLWE.TFHE.mvExtract_mvFactorPoly_phase`: phase and `ℓ₁`–`ℓ∞` noise bound
  `polyL1Norm (mvFactorPoly g) * B_br` for `mvExtract acc (mvFactorPoly g)`.
* `Cslib.Crypto.RLWE.TFHE.mvPBS_phase`: joint phase and noise guarantee for all `k` outputs of
  `mvPBS` sharing a single mod-switched phase `μ_ms`.
* `Cslib.Crypto.RLWE.TFHE.mvPBS_correct`: correctness of all `k` outputs of `mvPBS` under
  modulo-`2 * d` input tolerance `tol` and per-table flatness on
  `{m + δ | |δ| ≤ tol + (1 + BitString.weight s_in) / 2}`.
* `Cslib.Crypto.RLWE.TFHE.mvPBS_decode_correct`: `ZMod.modulusSwitch p` decoding correctness for all
  `k` outputs at `scale = ((q / p : ℕ) : ZMod q)` under the strict `< q` noise budget.
* `Cslib.Crypto.RLWE.TFHE.phase_lweLinComb`: exact phase linearity of `lweLinComb`.
* `Cslib.Crypto.RLWE.TFHE.mvPBS_linComb_correct`: phase and weighted noise bound for
  `lweLinComb w (mvPBS ...)`.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016,
  LNCS 10031, pp. 3–33, Springer, 2016.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013], CRYPTO
  2013, LNCS 8042, pp. 75–92, Springer, 2013.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Negacyclic Cslib.Crypto.RLWE

/-! ### Universal Test Polynomial and Factor Encoding -/

/-- An integer-valued lookup table `g : ZMod (2 * d) → ℤ` is negacyclic if `g (k + d) = -g k` for
all `k : ZMod (2 * d)`. -/
@[expose] def IsNegacyclicIntLUT (d : ℕ) (g : ZMod (2 * d) → ℤ) : Prop :=
  ∀ k : ZMod (2 * d), g (k + d) = -g k

/-- Casting a negacyclic integer lookup table into `ZMod q` preserves negacyclicity. -/
theorem IsNegacyclicIntLUT.cast {d q : ℕ} {g : ZMod (2 * d) → ℤ} (hg : IsNegacyclicIntLUT d g) :
    IsNegacyclicLUT d q (fun x => (g x : ZMod q)) := by
  intro k
  dsimp only
  rw [hg k, Int.cast_neg]

/-- Universal test polynomial `∑ j : Fin d, X ^ j` in `Negacyclic (ZMod q) d`. -/
@[expose] def univTestPoly (d q : ℕ) : Negacyclic (ZMod q) d :=
  Negacyclic.ofCoeffs fun _ => 1

/-- Scaled universal initial accumulator `((2 : ZMod q)⁻¹ * scale) • univTestPoly d q`. -/
@[expose] def mvInitPoly (d q : ℕ) (scale : ZMod q) : Negacyclic (ZMod q) d :=
  ((2 : ZMod q)⁻¹ * scale) • univTestPoly d q

/-- Small-integer factor polynomial `(1 - X) * ∑ j : Fin d, g j • X ^ j` in `Negacyclic ℤ d`. -/
@[expose] def mvFactorPoly {d : ℕ} (g : ZMod (2 * d) → ℤ) : Negacyclic ℤ d :=
  (1 - negacyclicMonomial 1) * Negacyclic.ofCoeffs fun j => g (j.val : ZMod (2 * d))

/-- Coefficient `ℓ₁` norm `∑ j : Fin d, (v.coeffs j).natAbs` of an integer negacyclic polynomial. -/
@[expose] def polyL1Norm {d : ℕ} (v : Negacyclic ℤ d) : ℕ :=
  ∑ j : Fin d, (v.coeffs j).natAbs

/-- In `Negacyclic (ZMod q) d`, `(1 - X) * (1 + X + ... + X ^ (d - 1)) = 1 - X ^ d = 2`. -/
theorem one_sub_negacyclicMonomial_mul_univTestPoly (d q : ℕ) :
    (1 - negacyclicMonomial 1) * univTestPoly d q = 2 := by
  ext i
  rw [sub_mul, one_mul, Negacyclic.coeffs_sub, Pi.sub_apply,
    show (2 : Negacyclic (ZMod q) d) = 1 + 1 from one_add_one_eq_two.symm]
  change (univTestPoly d q).coeffs i - (negacyclicX * univTestPoly d q).coeffs i =
    ((1 + 1 : Negacyclic (ZMod q) d)).coeffs i
  rw [mul_negacyclicX_coeffs, Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_one]
  by_cases hi : i.val = 0 <;> simp [univTestPoly, hi]

/-- Coefficient `0` of `mvFactorPoly g` is `g 0 + g (d - 1)` (by wrap-around `X ^ d = -1`). -/
theorem coeffs_mvFactorPoly_zero {d : ℕ} [NeZero d] (g : ZMod (2 * d) → ℤ) :
    (mvFactorPoly g).coeffs 0 = g 0 + g ((d - 1 : ℕ) : ZMod (2 * d)) := by
  rw [mvFactorPoly, sub_mul, one_mul, Negacyclic.coeffs_sub, Pi.sub_apply]
  change g ((0 : ℕ) : ZMod (2 * d)) -
    (negacyclicX * Negacyclic.ofCoeffs fun j : Fin d => g (j.val : ZMod (2 * d))).coeffs 0 = _
  rw [mul_negacyclicX_coeffs]
  simp

/-- For `0 < j.val`, coefficient `j` of `mvFactorPoly g` is the first difference
`g j - g (j - 1)`. -/
theorem coeffs_mvFactorPoly_pos {d : ℕ} (g : ZMod (2 * d) → ℤ) {j : Fin d} (hj : 0 < j.val) :
    (mvFactorPoly g).coeffs j =
      g (j.val : ZMod (2 * d)) - g ((j.val - 1 : ℕ) : ZMod (2 * d)) := by
  rw [mvFactorPoly, sub_mul, one_mul, Negacyclic.coeffs_sub, Pi.sub_apply]
  change g (j.val : ZMod (2 * d)) -
    (negacyclicX * Negacyclic.ofCoeffs fun i : Fin d => g (i.val : ZMod (2 * d))).coeffs j = _
  rw [mul_negacyclicX_coeffs, ite_eq_right (Nat.ne_of_gt hj)]

/-- If every entry of `g` is bounded by `B`, then `polyL1Norm (mvFactorPoly g) ≤ 2 * d * B`. -/
theorem polyL1Norm_mvFactorPoly_le {d B : ℕ} (g : ZMod (2 * d) → ℤ) (hg : ∀ x, |g x| ≤ B) :
    polyL1Norm (mvFactorPoly g) ≤ 2 * d * B := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [polyL1Norm]
  have : NeZero d := ⟨hd.ne'⟩
  have hterm (j : Fin d) : ((mvFactorPoly g).coeffs j).natAbs ≤ 2 * B := by
    zify
    by_cases hj : j.val = 0
    · rw [show j = 0 from Fin.ext hj, coeffs_mvFactorPoly_zero]
      linarith [abs_add_le (g 0) (g ((d - 1 : ℕ) : ZMod (2 * d))), hg 0,
        hg ((d - 1 : ℕ) : ZMod (2 * d))]
    · rw [coeffs_mvFactorPoly_pos g (Nat.pos_of_ne_zero hj)]
      linarith [abs_sub (g (j.val : ZMod (2 * d))) (g ((j.val - 1 : ℕ) : ZMod (2 * d))),
        hg (j.val : ZMod (2 * d)), hg ((j.val - 1 : ℕ) : ZMod (2 * d))]
  calc polyL1Norm (mvFactorPoly g)
      ≤ ∑ _j : Fin d, 2 * B := Finset.sum_le_sum fun j _ => hterm j
    _ = 2 * d * B := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring

/-- Key MV-PBS factorization identity: for odd `q`, multiplying `mvInitPoly d q scale` by
`castPoly (mvFactorPoly g)` recovers `scale • testPoly (fun x => (g x : ZMod q))`. -/
theorem mvInitPoly_mul_castPoly_mvFactorPoly {d q : ℕ} (hq_odd : Odd q) (scale : ZMod q)
    (g : ZMod (2 * d) → ℤ) :
    mvInitPoly d q scale * castPoly (mvFactorPoly g) =
      scale • testPoly (fun x => (g x : ZMod q)) := by
  have : NeZero q := ⟨hq_odd.pos.ne'⟩
  have h2u : IsUnit (2 : ZMod q) :=
    (ZMod.isUnit_iff_coprime 2 q).mpr (by rw [Nat.coprime_two_left]; exact hq_odd)
  have h2inv : (2 : ZMod q)⁻¹ * scale * 2 = scale := by
    rw [mul_right_comm, ZMod.inv_mul_of_unit 2 h2u, one_mul]
  have hcast : castPoly (q := q) (Negacyclic.ofCoeffs fun j : Fin d => g (j.val : ZMod (2 * d))) =
      testPoly (fun x => (g x : ZMod q)) := rfl
  rw [mvInitPoly, mvFactorPoly, map_mul, map_sub, map_one, mapPoly_negacyclicMonomial, hcast,
    smul_mul_assoc, ← mul_assoc, mul_comm (univTestPoly d q),
    one_sub_negacyclicMonomial_mul_univTestPoly]
  rw [show (2 : Negacyclic (ZMod q) d) = (2 : ZMod q) • (1 : Negacyclic (ZMod q) d) by
    ext i; simp, smul_mul_assoc, one_mul, smul_smul, h2inv]

/-! ### Shared Blind Rotation, Multi-Output Extraction, and MV-PBS -/

/-- Shared `n`-step blind rotation of `mvInitPoly d q scale` driven by `lweModSwitch (2 * d) ct_in`,
producing the accumulator reused across all `k` outputs in `mvPBS`. -/
@[expose] def mvBlindRotate {d q ℓ n : ℕ} (b_g : ℕ) (bk : Fin n → RGSWCiphertext d q ℓ)
    (scale : ZMod q) (ct_in : LWECiphertext n q) : Ciphertext d q :=
  let ct_ms := lweModSwitch (2 * d) ct_in
  blindRotate b_g bk ct_ms.mask ct_ms.body (mvInitPoly d q scale)

/-- Extract a single scalar LWE output from a shared blind-rotation accumulator `acc` by multiplying
with a small-integer factor polynomial `v` and sample-extracting coefficient `0`. -/
@[expose] def mvExtract {d q : ℕ} [NeZero d] (acc : Ciphertext d q) (v : Negacyclic ℤ d) :
    LWECiphertext d q :=
  sampleExtract (acc.mulConst (castPoly v))

/-- Multi-value programmable bootstrapping: structurally factors all `k` integer lookup tables
`gs : Fin k → ZMod (2 * d) → ℤ` through a single `acc := mvBlindRotate b_g bk scale ct_in`, then
extracts and key-switches each output. Under direct call-by-value evaluation, saturated calls
`mvPBS ... ct_in r` recompute `acc` unless callers bind `let acc := mvBlindRotate ...` and invoke
`mvExtract acc (mvFactorPoly (gs r))` externally. -/
@[expose] def mvPBS {d q ℓ ℓ_ks n k : ℕ} [NeZero d] (b_g b_ks : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (scale : ZMod q) (gs : Fin k → ZMod (2 * d) → ℤ) (ct_in : LWECiphertext n q) :
    Fin k → LWECiphertext n q :=
  let acc := mvBlindRotate b_g bk scale ct_in
  fun r => lweKeySwitch b_ks ksk (mvExtract acc (mvFactorPoly (gs r)))

/-- Computable worst-case `ℓ_∞` output noise bound for an MV-PBS output whose factor polynomial has
`ℓ₁` norm `l1`. -/
@[expose] def mvPBSNoiseBound (n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks l1 : ℕ) : ℕ :=
  l1 * (n * (2 * ℓ * d * (2 ^ b_g - 1) * B_rgsw)) + d * ℓ_ks * (2 ^ b_ks - 1) * B_lweks

/-- Phase and noise bound for the single shared `mvBlindRotate`, returning one mod-switched integer
phase `μ_ms` and one blind-rotation noise polynomial `e_br`. -/
theorem mvBlindRotate_phase {d q ℓ n : ℕ} [NeZero d] [NeZero q] (b_g B_rgsw : ℕ)
    (hq_g : q ≤ 2 ^ (ℓ * b_g)) (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bk : Fin n → RGSWCiphertext d q ℓ) (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsBootstrappingKey b_g S s_in bk e₀ e₁)
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ B_rgsw)
    (scale : ZMod q) (ct_in : LWECiphertext n q) (μ_q : ℤ)
    (hct : ct_in.phase (binarySecret q s_in) = (μ_q : ZMod q)) :
    ∃ (μ_ms : ℤ) (e_br : Negacyclic ℤ d),
      (lweModSwitch (2 * d) ct_in).phase (binarySecret (2 * d) s_in) = (μ_ms : ZMod (2 * d)) ∧
      |(μ_ms : ℚ) - (2 * d : ℚ) / q * μ_q| ≤ (1 + (BitString.weight s_in : ℚ)) / 2 ∧
      (mvBlindRotate b_g bk scale ct_in).phase S =
        negacyclicMonomial (2 * d - (μ_ms : ZMod (2 * d)).val) * mvInitPoly d q scale +
          castPoly e_br ∧
      ∀ i : Fin d, |e_br.coeffs i| ≤ n * (2 * ℓ * d * (2 ^ b_g - 1 : ℕ) * B_rgsw) := by
  obtain ⟨μ_ms, hms_ph, hms_bd⟩ := phase_lweModSwitch_error_le (NeZero.pos q)
    (Nat.mul_pos two_pos (NeZero.pos d)) s_in ct_in μ_q hct
  set ct_ms := lweModSwitch (2 * d) ct_in
  obtain ⟨e_br, hbr_ph, hbr_bd⟩ := phase_blindRotate b_g B_rgsw hq_g S s_in bk e₀ e₁ hbk he₀ he₁
    ct_ms.mask ct_ms.body (mvInitPoly d q scale)
  refine ⟨μ_ms, e_br, hms_ph, by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hms_bd, ?_, hbr_bd⟩
  rw [mvBlindRotate, hbr_ph, ← LWECiphertext.phase, hms_ph]

/-- Phase and `ℓ₁`–`ℓ∞` noise bound for extracting a negacyclic integer LUT `g` from a rotated
universal accumulator via `mvExtract acc (mvFactorPoly g)`. -/
theorem mvExtract_mvFactorPoly_phase {d q B_br : ℕ} [NeZero d] (hq_odd : Odd q)
    (S : Negacyclic (ZMod q) d) (acc : Ciphertext d q) (scale : ZMod q)
    (μ_ms : ZMod (2 * d)) (e_br : Negacyclic ℤ d)
    (hacc : acc.phase S = negacyclicMonomial (2 * d - μ_ms.val) * mvInitPoly d q scale +
      castPoly e_br)
    (he_br : ∀ i : Fin d, |e_br.coeffs i| ≤ B_br)
    (g : ZMod (2 * d) → ℤ) (hg : IsNegacyclicIntLUT d g) :
    ∃ e : ℤ,
      (mvExtract acc (mvFactorPoly g)).phase S.coeffs = (g μ_ms : ZMod q) * scale + (e : ZMod q) ∧
      |e| ≤ (polyL1Norm (mvFactorPoly g) * B_br : ℕ) := by
  refine ⟨(mvFactorPoly g * e_br).coeffs 0, ?_, ?_⟩
  · rw [mvExtract, phase_sampleExtract, Ciphertext.phase_mulConst, hacc, mul_add,
      ← mul_assoc, mul_comm (castPoly (mvFactorPoly g)) (negacyclicMonomial _), mul_assoc,
      mul_comm (castPoly (mvFactorPoly g)) (mvInitPoly d q scale),
      mvInitPoly_mul_castPoly_mvFactorPoly hq_odd scale g, mul_smul_comm, ← map_mul,
      Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul,
      coeffs_zero_negacyclicMonomial_mul_testPoly _ hg.cast μ_ms, mul_comm scale]
    rfl
  · rw [Negacyclic.coeffs_mul]
    have hbd := abs_negacyclicMul_le_sum_abs_mul (a := (mvFactorPoly g).coeffs) he_br 0
    simpa only [polyL1Norm, Nat.cast_mul, Nat.cast_sum, Int.natCast_natAbs] using hbd

/-- Joint phase and noise theorem for `mvPBS`: produces one shared mod-switched phase `μ_ms` and
per-output noises `e_out : Fin k → ℤ` across all `k` lookup tables. -/
theorem mvPBS_phase {d q ℓ ℓ_ks n k : ℕ} [NeZero d] (hq_odd : Odd q)
    (b_g b_ks B_rgsw B_lweks : ℕ)
    (hq_g : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bk : Fin n → RGSWCiphertext d q ℓ) (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsBootstrappingKey b_g S s_in bk e₀ e₁)
    (he₀ : ∀ j₁ j₂ i, |(e₀ j₁ j₂).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ j₁ j₂ i, |(e₁ j₁ j₂).coeffs i| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ksk e_ksk)
    (he_ksk : ∀ j r, |e_ksk j r| ≤ B_lweks)
    (scale : ZMod q) (gs : Fin k → ZMod (2 * d) → ℤ) (hgs : ∀ r, IsNegacyclicIntLUT d (gs r))
    (ct_in : LWECiphertext n q) (μ_q : ℤ)
    (hct : ct_in.phase (binarySecret q s_in) = (μ_q : ZMod q)) :
    ∃ (μ_ms : ℤ) (e_out : Fin k → ℤ),
      (lweModSwitch (2 * d) ct_in).phase (binarySecret (2 * d) s_in) = (μ_ms : ZMod (2 * d)) ∧
      |(μ_ms : ℚ) - (2 * d : ℚ) / q * μ_q| ≤ (1 + (BitString.weight s_in : ℚ)) / 2 ∧
      ∀ r : Fin k,
        (mvPBS b_g b_ks bk ksk scale gs ct_in r).phase (binarySecret q s_in) =
          (gs r (μ_ms : ZMod (2 * d)) : ZMod q) * scale + (e_out r : ZMod q) ∧
        |e_out r| ≤
          (mvPBSNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks (polyL1Norm (mvFactorPoly (gs r))) :
            ℕ) := by
  have : NeZero q := ⟨hq_odd.pos.ne'⟩
  obtain ⟨μ_ms, e_br, hms_ph, hms_bd, hbr_ph, hbr_bd⟩ := mvBlindRotate_phase b_g B_rgsw hq_g S s_in
    bk e₀ e₁ hbk he₀ he₁ scale ct_in μ_q hct
  set acc := mvBlindRotate b_g bk scale ct_in
  have hex (r : Fin k) := mvExtract_mvFactorPoly_phase
    (B_br := n * (2 * ℓ * d * (2 ^ b_g - 1) * B_rgsw)) hq_odd S acc scale (μ_ms : ZMod (2 * d))
    e_br hbr_ph (fun i => by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hbr_bd i)
    (gs r) (hgs r)
  choose e_ext hex_ph hex_bd using hex
  refine ⟨μ_ms, fun r => e_ext r - lweKSNoise b_ks (mvExtract acc (mvFactorPoly (gs r))).mask e_ksk,
    hms_ph, hms_bd, fun r => ⟨?_, ?_⟩⟩
  · rw [mvPBS, phase_lweKeySwitch b_ks hq_ks (binarySecret q s_in) S.coeffs ksk e_ksk hksk,
      hex_ph r, Int.cast_sub]
    ring
  · have hks_bd := abs_lweKSNoise_le b_ks B_lweks (mvExtract acc (mvFactorPoly (gs r))).mask e_ksk
      he_ksk
    have hex_r := hex_bd r
    simp only [mvPBSNoiseBound, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hks_bd hex_r ⊢
    linarith [abs_sub (e_ext r) (lweKSNoise b_ks (mvExtract acc (mvFactorPoly (gs r))).mask e_ksk),
      hex_r, hks_bd]

/-- End-to-end MV-PBS correctness: under modulo-`2 * d` input phase tolerance `tol` and per-table
flatness on `{m + δ | |δ| ≤ tol + (1 + BitString.weight s_in) / 2}`, every output `r : Fin k`
encrypts `(gs r m : ZMod q) * scale` with noise at most `mvPBSNoiseBound`. -/
theorem mvPBS_correct {d q ℓ ℓ_ks n k : ℕ} [NeZero d] (hq_odd : Odd q)
    (b_g b_ks B_rgsw B_lweks : ℕ)
    (hq_g : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bk : Fin n → RGSWCiphertext d q ℓ) (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsBootstrappingKey b_g S s_in bk e₀ e₁)
    (he₀ : ∀ j₁ j₂ i, |(e₀ j₁ j₂).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ j₁ j₂ i, |(e₁ j₁ j₂).coeffs i| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ksk e_ksk)
    (he_ksk : ∀ j r, |e_ksk j r| ≤ B_lweks)
    (scale : ZMod q) (gs : Fin k → ZMod (2 * d) → ℤ) (hgs : ∀ r, IsNegacyclicIntLUT d (gs r))
    (ct_in : LWECiphertext n q) (m : ZMod (2 * d)) (μ_q : ℤ) (tol : ℚ)
    (hct : ct_in.phase (binarySecret q s_in) = (μ_q : ZMod q))
    (htol : ∃ k_wrap : ℤ,
      |(2 * d : ℚ) / q * μ_q - ((m.val : ℚ) + (k_wrap : ℚ) * (2 * d : ℚ))| ≤ tol)
    (hflat : ∀ (r : Fin k) (δ : ℤ), |(δ : ℚ)| ≤ tol + (1 + (BitString.weight s_in : ℚ)) / 2 →
      gs r (m + (δ : ZMod (2 * d))) = gs r m) :
    ∃ e_out : Fin k → ℤ, ∀ r : Fin k,
      (mvPBS b_g b_ks bk ksk scale gs ct_in r).phase (binarySecret q s_in) =
        (gs r m : ZMod q) * scale + (e_out r : ZMod q) ∧
      |e_out r| ≤
        (mvPBSNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks (polyL1Norm (mvFactorPoly (gs r))) :
          ℕ) := by
  obtain ⟨k_wrap, htol⟩ := htol
  obtain ⟨μ_ms, e_out, _, hms_bd, hph⟩ := mvPBS_phase hq_odd b_g b_ks B_rgsw B_lweks hq_g hq_ks S
    s_in bk e₀ e₁ hbk he₀ he₁ ksk e_ksk hksk he_ksk scale gs hgs ct_in μ_q hct
  let δ : ℤ := μ_ms - ((m.val : ℤ) + k_wrap * ((2 * d : ℕ) : ℤ))
  have hδ : |(δ : ℚ)| ≤ tol + (1 + (BitString.weight s_in : ℚ)) / 2 := by
    have hms := abs_le.mp hms_bd
    have ht := abs_le.mp htol
    rw [abs_le]
    simp only [δ, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_mul, Nat.cast_mul,
      Nat.cast_ofNat]
    constructor <;> linarith
  have hwrap : (μ_ms : ZMod (2 * d)) = m + (δ : ZMod (2 * d)) := by
    simp only [δ, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_mul, ZMod.natCast_zmod_val,
      ZMod.natCast_self, mul_zero, add_zero, add_sub_cancel]
  refine ⟨e_out, fun r => ?_⟩
  have hr := hph r
  rwa [hwrap, hflat r δ hδ] at hr

/-- End-to-end MV-PBS decoding correctness at `scale = ((q / p : ℕ) : ZMod q)`: when
`|gs r m| ≤ p - 1`, `(gs r m : ZMod p) = outMsg r`, and
`2 * p * mvPBSNoiseBound ... + 2 * (p - 1) * (q % p) < q`, `ZMod.modulusSwitch p` recovers
`outMsg r` for every `r : Fin k`. -/
theorem mvPBS_decode_correct {d q ℓ ℓ_ks n k p : ℕ} [NeZero d] (hq_odd : Odd q)
    (b_g b_ks B_rgsw B_lweks : ℕ)
    (hq_g : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bk : Fin n → RGSWCiphertext d q ℓ) (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsBootstrappingKey b_g S s_in bk e₀ e₁)
    (he₀ : ∀ j₁ j₂ i, |(e₀ j₁ j₂).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ j₁ j₂ i, |(e₁ j₁ j₂).coeffs i| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ksk e_ksk)
    (he_ksk : ∀ j r, |e_ksk j r| ≤ B_lweks)
    (gs : Fin k → ZMod (2 * d) → ℤ) (hgs : ∀ r, IsNegacyclicIntLUT d (gs r))
    (ct_in : LWECiphertext n q) (m : ZMod (2 * d)) (μ_q : ℤ) (tol : ℚ) (outMsg : Fin k → ZMod p)
    (hct : ct_in.phase (binarySecret q s_in) = (μ_q : ZMod q))
    (htol : ∃ k_wrap : ℤ,
      |(2 * d : ℚ) / q * μ_q - ((m.val : ℚ) + (k_wrap : ℚ) * (2 * d : ℚ))| ≤ tol)
    (hflat : ∀ (r : Fin k) (δ : ℤ), |(δ : ℚ)| ≤ tol + (1 + (BitString.weight s_in : ℚ)) / 2 →
      gs r (m + (δ : ZMod (2 * d))) = gs r m)
    (hgm : ∀ r : Fin k, |gs r m| ≤ ((p - 1 : ℕ) : ℤ) ∧ (gs r m : ZMod p) = outMsg r)
    (hbudget : ∀ r : Fin k,
      2 * p * mvPBSNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks
          (polyL1Norm (mvFactorPoly (gs r))) +
        2 * (p - 1) * (q % p) < q) :
    ∀ r : Fin k,
      ZMod.modulusSwitch p
        ((mvPBS b_g b_ks bk ksk ((q / p : ℕ) : ZMod q) gs ct_in r).phase (binarySecret q s_in)) =
        outMsg r := by
  have : NeZero q := ⟨hq_odd.pos.ne'⟩
  obtain ⟨e_out, hcorr⟩ := mvPBS_correct hq_odd b_g b_ks B_rgsw B_lweks hq_g hq_ks S s_in bk e₀ e₁
    hbk he₀ he₁ ksk e_ksk hksk he_ksk ((q / p : ℕ) : ZMod q) gs hgs ct_in m μ_q tol hct htol hflat
  intro r
  obtain ⟨hr_ph, hr_bd⟩ := hcorr r
  obtain ⟨hM, hmod⟩ := hgm r
  rw [hr_ph, ← Int.cast_natCast (R := ZMod q) (q / p), ← Int.cast_mul, ← Int.cast_add,
    mul_comm (gs r m),
    ZMod.modulusSwitch_scale_add_eq hM hr_bd (by linarith [hbudget r, mul_comm (q % p) (p - 1)]),
    hmod]

/-! ### Integer Linear Combination of LWE Outputs -/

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

/-- Linear-combination recomposition for `mvPBS`: if `g m = ∑ r, w r * gs r m`, then
`lweLinComb w (mvPBS ...)` encrypts `(g m : ZMod q) * scale` with noise bounded by the
`|w r|`-weighted sum of `mvPBSNoiseBound`. -/
theorem mvPBS_linComb_correct {d q ℓ ℓ_ks n k : ℕ} [NeZero d] (hq_odd : Odd q)
    (b_g b_ks B_rgsw B_lweks : ℕ)
    (hq_g : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bk : Fin n → RGSWCiphertext d q ℓ) (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsBootstrappingKey b_g S s_in bk e₀ e₁)
    (he₀ : ∀ j₁ j₂ i, |(e₀ j₁ j₂).coeffs i| ≤ B_rgsw)
    (he₁ : ∀ j₁ j₂ i, |(e₁ j₁ j₂).coeffs i| ≤ B_rgsw)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ksk e_ksk)
    (he_ksk : ∀ j r, |e_ksk j r| ≤ B_lweks)
    (scale : ZMod q) (gs : Fin k → ZMod (2 * d) → ℤ) (hgs : ∀ r, IsNegacyclicIntLUT d (gs r))
    (w : Fin k → ℤ) (g : ZMod (2 * d) → ℤ)
    (ct_in : LWECiphertext n q) (m : ZMod (2 * d)) (μ_q : ℤ) (tol : ℚ)
    (hg_eq : g m = ∑ r : Fin k, w r * gs r m)
    (hct : ct_in.phase (binarySecret q s_in) = (μ_q : ZMod q))
    (htol : ∃ k_wrap : ℤ,
      |(2 * d : ℚ) / q * μ_q - ((m.val : ℚ) + (k_wrap : ℚ) * (2 * d : ℚ))| ≤ tol)
    (hflat : ∀ (r : Fin k) (δ : ℤ), |(δ : ℚ)| ≤ tol + (1 + (BitString.weight s_in : ℚ)) / 2 →
      gs r (m + (δ : ZMod (2 * d))) = gs r m) :
    ∃ e_tot : ℤ,
      (lweLinComb w (mvPBS b_g b_ks bk ksk scale gs ct_in)).phase (binarySecret q s_in) =
        (g m : ZMod q) * scale + (e_tot : ZMod q) ∧
      |e_tot| ≤
        (∑ r : Fin k, (w r).natAbs *
          mvPBSNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks (polyL1Norm (mvFactorPoly (gs r))) :
          ℕ) := by
  obtain ⟨e_out, hcorr⟩ := mvPBS_correct hq_odd b_g b_ks B_rgsw B_lweks hq_g hq_ks S s_in bk e₀ e₁
    hbk he₀ he₁ ksk e_ksk hksk he_ksk scale gs hgs ct_in m μ_q tol hct htol hflat
  refine ⟨∑ r : Fin k, w r * e_out r, ?_, ?_⟩
  · rw [phase_lweLinComb, hg_eq, Int.cast_sum, Finset.sum_mul, Int.cast_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [(hcorr r).1, mul_add, ← mul_assoc, Int.cast_mul, Int.cast_mul]
  · calc |∑ r : Fin k, w r * e_out r|
        ≤ ∑ r : Fin k, |w r * e_out r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
          simp only [abs_mul, Nat.cast_sum, Nat.cast_mul, Int.natCast_natAbs]
          exact Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hcorr r).2 (abs_nonneg _)

/-! ### Independent Boundary Witnesses -/

-- Witness 1: `decide +kernel` check at `d = 4, q = 17` on a nontrivial 2-level step LUT
-- extended negacyclically, showing `(1 - X) * univTestPoly = 2`, `polyL1Norm = 2` (sharp against
-- `2 * d * 1 = 8`), and `mvInitPoly * castPoly (mvFactorPoly g) = scale • testPoly`.
private example :
    let g : ZMod 8 → ℤ := fun x =>
      if x.val = 0 then 1 else if x.val = 1 then 1 else if x.val = 2 then 0
      else if x.val = 3 then -1 else if x.val = 4 then -1 else if x.val = 5 then -1
      else if x.val = 6 then 0 else 1
    (1 - negacyclicMonomial 1) * univTestPoly 4 17 = 2 ∧
      IsNegacyclicIntLUT 4 g ∧
      polyL1Norm (mvFactorPoly (d := 4) g) = 2 ∧
      polyL1Norm (mvFactorPoly (d := 4) g) < 2 * 4 * 1 ∧
      mvInitPoly 4 17 5 * castPoly (mvFactorPoly (d := 4) g) =
        (5 : ZMod 17) • testPoly (fun x => (g x : ZMod 17)) := by
  dsimp only [IsNegacyclicIntLUT]
  decide +kernel

-- Witness 2: independent `decide +kernel` check at `d = 2, n = 2, k = 2, q = 4095, p = 3`
-- (`b_g = b_ks = 2, ℓ = ℓ_ks = 6`), evaluating `mvPBS` directly on 2 distinct negacyclic LUTs
-- sharing one `mvBlindRotate`, with nonzero `s_in = ![true, false]`, nonzero non-constant secret
-- `S = 1 - X`, nonzero `ct_in` mask `![3, 5]`, nonzero BK error `1 - X`, and nonzero KSK error `1`,
-- verifying both `ZMod.modulusSwitch 3` decodings without invoking `mvPBS_correct`.
private example :
    let s_in : Fin 2 → Bool := ![true, false]
    let S : Negacyclic (ZMod 4095) 2 := castPoly (Negacyclic.ofCoeffs ![1, -1])
    let err : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let msk : Negacyclic (ZMod 4095) 2 := Negacyclic.ofCoeffs ![3, 5]
    let bk : Fin 2 → RGSWCiphertext 2 4095 6 := fun i =>
      let m_i : Negacyclic (ZMod 4095) 2 := if s_in i then 1 else 0
      ⟨fun j => ⟨msk, msk * S + (2 ^ (j.val * 2) : ZMod 4095) • (-m_i * S) + castPoly err⟩,
       fun j => ⟨msk, msk * S + (2 ^ (j.val * 2) : ZMod 4095) • m_i + castPoly err⟩⟩
    let ksk : LWEKeySwitchKey 2 2 4095 6 := ⟨fun j r =>
      ⟨![7, 11], (![7, 11] : Fin 2 → ZMod 4095) ⬝ᵥ binarySecret 4095 s_in +
        (2 ^ (r.val * 2) : ZMod 4095) * S.coeffs j + 1⟩⟩
    let gs : Fin 2 → ZMod 4 → ℤ :=
      ![fun x => if x.val < 2 then 1 else -1,
        fun x => if x.val = 1 then 2 else if x.val = 3 then -2 else 0]
    let ct_in : LWECiphertext 2 4095 := ⟨![3, 5], 3 + 1024⟩
    let out := mvPBS 2 2 bk ksk ((4095 / 3 : ℕ) : ZMod 4095) gs ct_in
    ZMod.modulusSwitch 3 ((out 0).phase (binarySecret 4095 s_in)) = 1 ∧
      ZMod.modulusSwitch 3 ((out 1).phase (binarySecret 4095 s_in)) = 2 := by
  dsimp only
  simp only [mvPBS, mvBlindRotate, mvExtract, LWECiphertext.phase, lweKeySwitch_mask,
    lweKeySwitch_body, sampleExtract_mask, sampleExtract_body, blindRotate_eq, lweModSwitch_mask,
    lweModSwitch_body, rgswCMux_eq, rgswExternalProduct_eq]
  decide +kernel

-- Witness 3: non-collapsed joint-satisfiability instantiation at `d = 4, n = 2, k = 2, p = 3`,
-- odd `q = 16383` (`3 ∣ 16383`), `b_g = b_ks = 2, ℓ = ℓ_ks = 7`, `B_rgsw = B_lweks = 1`,
-- `s_in = ![true, false]`, non-constant `S = 1 - X + X ^ 3`, nonzero mask `![3, 5]`,
-- negative centered phase `μ_q = -4097` (`m = 6`, `k_wrap = -1`, exercising signed LUT outputs
-- `gs 0 6 = -1` and `gs 1 6 = -2`), and weights `w = ![1, 2]`. Proves the strict `< q` budgets
-- and directly instantiates `mvPBS_phase`, `mvPBS_correct`, `mvPBS_decode_correct`, and
-- `mvPBS_linComb_correct`.
private example :
    let q := 16383
    let s_in : Fin 2 → Bool := ![true, false]
    let S : Negacyclic (ZMod q) 4 := castPoly (Negacyclic.ofCoeffs ![1, -1, 0, 1])
    let err : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, -1, 1, 0]
    let msk : Negacyclic (ZMod q) 4 := Negacyclic.ofCoeffs ![3, 5, 7, 11]
    let bk : Fin 2 → RGSWCiphertext 4 q 7 := fun i =>
      rgswEncrypt 2 S (if s_in i then 1 else 0) (fun _ => msk) (fun _ => msk)
        (fun _ => err) (fun _ => err)
    let ksk : LWEKeySwitchKey 4 2 q 7 := ⟨fun j r =>
      ⟨![7, 11], (![7, 11] : Fin 2 → ZMod q) ⬝ᵥ binarySecret q s_in +
        (2 ^ (r.val * 2) : ZMod q) * S.coeffs j + 1⟩⟩
    let gs : Fin 2 → ZMod 8 → ℤ :=
      ![fun x => if x.val < 4 then 1 else -1,
        fun x => if x.val = 0 then 0 else if x.val < 4 then 2 else if x.val = 4 then 0 else -2]
    let w : Fin 2 → ℤ := ![1, 2]
    let ct_in : LWECiphertext 2 q := ⟨![3, 5], 3 - 4097⟩
    let out := mvPBS 2 2 bk ksk ((q / 3 : ℕ) : ZMod q) gs ct_in
    (∀ r : Fin 2, 2 * 3 * mvPBSNoiseBound 2 4 2 7 1 2 7 1
          (polyL1Norm (mvFactorPoly (d := 4) (gs r))) +
        2 * (3 - 1) * (q % 3) < q) ∧
      (∃ (μ_ms : ℤ) (e_out : Fin 2 → ℤ),
        (lweModSwitch 8 ct_in).phase (binarySecret 8 s_in) = (μ_ms : ZMod 8) ∧
        ∀ r : Fin 2, (out r).phase (binarySecret q s_in) =
          (gs r (μ_ms : ZMod 8) : ZMod q) * ((q / 3 : ℕ) : ZMod q) + (e_out r : ZMod q)) ∧
      (∃ e_out : Fin 2 → ℤ, ∀ r : Fin 2,
        (out r).phase (binarySecret q s_in) =
          (gs r 6 : ZMod q) * ((q / 3 : ℕ) : ZMod q) + (e_out r : ZMod q)) ∧
      (∀ r : Fin 2, ZMod.modulusSwitch 3 ((out r).phase (binarySecret q s_in)) =
        (![2, 1] : Fin 2 → ZMod 3) r) ∧
      (∃ e_tot : ℤ, (lweLinComb w out).phase (binarySecret q s_in) =
        (-5 : ZMod q) * ((q / 3 : ℕ) : ZMod q) + (e_tot : ZMod q) ∧
        |e_tot| ≤ (∑ r : Fin 2, (w r).natAbs *
          mvPBSNoiseBound 2 4 2 7 1 2 7 1 (polyL1Norm (mvFactorPoly (d := 4) (gs r))) : ℕ)) := by
  intro q s_in S err msk bk ksk gs w ct_in out
  have hodd : Odd q := ⟨8191, rfl⟩
  have hbk : IsBootstrappingKey 2 S s_in bk (fun _ _ => err) (fun _ _ => err) := fun i =>
    isRGSW_rgswEncrypt 2 S _ _ _ _ _
  have herr : ∀ (_ : Fin 2) (_ : Fin 7) (i : Fin 4), |err.coeffs i| ≤ (1 : ℕ) := by
    intro _ _ i; fin_cases i <;> decide
  have hksk : IsLWEKeySwitchKey 2 (binarySecret q s_in) S.coeffs ksk (fun _ _ => 1) := by
    intro j r; simp only [ksk, LWECiphertext.phase]; ring
  have hgs : ∀ r : Fin 2, IsNegacyclicIntLUT 4 (gs r) := by
    dsimp only [IsNegacyclicIntLUT]
    decide
  have hct : ct_in.phase (binarySecret q s_in) = ((-4097 : ℤ) : ZMod q) := by
    simp only [ct_in, LWECiphertext.phase, binarySecret, s_in, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Bool.toNat_true, Bool.toNat_false]
    norm_num [q]
  have htol : ∃ k_wrap : ℤ,
      |(2 * (4 : ℕ) : ℚ) / q * (-4097 : ℤ) -
        (((6 : ZMod 8).val : ℚ) + (k_wrap : ℚ) * (2 * (4 : ℕ) : ℚ))| ≤ (1 / 2 : ℚ) := by
    refine ⟨-1, ?_⟩
    rw [show ((6 : ZMod 8).val : ℕ) = 6 from rfl]
    norm_num [q]
  have hflat : ∀ (r : Fin 2) (δ : ℤ),
      |(δ : ℚ)| ≤ (1 / 2 : ℚ) + (1 + (BitString.weight s_in : ℚ)) / 2 →
      gs r ((6 : ZMod 8) + (δ : ZMod 8)) = gs r 6 := by
    intro r δ hδ
    have hw : BitString.weight s_in = 1 := by decide
    rw [hw] at hδ
    have h1 : (-2 : ℤ) < δ := by
      exact_mod_cast (by linarith [(abs_le.mp hδ).1] : (-2 : ℚ) < δ)
    have h2 : δ < 2 := by
      exact_mod_cast (by linarith [(abs_le.mp hδ).2] : (δ : ℚ) < 2)
    rcases (by omega : δ = -1 ∨ δ = 0 ∨ δ = 1) with rfl | rfl | rfl <;> fin_cases r <;> decide
  have hbud : ∀ r : Fin 2,
      2 * 3 * mvPBSNoiseBound 2 4 2 7 1 2 7 1 (polyL1Norm (mvFactorPoly (d := 4) (gs r))) +
        2 * (3 - 1) * (q % 3) < q := by decide
  obtain ⟨μ_ms, e_ph, hms_ph, _, hph⟩ := mvPBS_phase hodd 2 2 1 1 (by decide) (by decide) S s_in bk
    _ _ hbk herr herr ksk _ hksk (fun _ _ => by decide) ((q / 3 : ℕ) : ZMod q) gs hgs ct_in (-4097)
    hct
  obtain ⟨e_c, hcorr⟩ := mvPBS_correct hodd 2 2 1 1 (by decide) (by decide) S s_in bk _ _ hbk herr
    herr ksk _ hksk (fun _ _ => by decide) ((q / 3 : ℕ) : ZMod q) gs hgs ct_in 6 (-4097) (1 / 2)
    hct htol hflat
  have hdec := mvPBS_decode_correct (p := 3) hodd 2 2 1 1 (by decide) (by decide) S s_in bk _ _ hbk
    herr herr ksk _ hksk (fun _ _ => by decide) gs hgs ct_in 6 (-4097) (1 / 2) ![2, 1] hct htol
    hflat (by decide) hbud
  obtain ⟨e_tot, hlc_ph, hlc_bd⟩ := mvPBS_linComb_correct hodd 2 2 1 1 (by decide) (by decide) S
    s_in bk _ _ hbk herr herr ksk _ hksk (fun _ _ => by decide) ((q / 3 : ℕ) : ZMod q) gs hgs w
    (fun x => ∑ r : Fin 2, w r * gs r x) ct_in 6 (-4097) (1 / 2) rfl hct htol hflat
  have hsum : ((∑ r : Fin 2, w r * gs r 6 : ℤ) : ZMod q) = -5 := by decide
  rw [hsum] at hlc_ph
  exact ⟨hbud, ⟨μ_ms, e_ph, hms_ph, fun r => (hph r).1⟩, ⟨e_c, fun r => (hcorr r).1⟩, hdec,
    ⟨e_tot, hlc_ph, hlc_bd⟩⟩

-- Witness 4: negative boundary checks — even `q = 2` lacks a multiplicative inverse of `2`, and a
-- non-zero constant table fails `IsNegacyclicIntLUT 4`.
private example :
    (¬ ∃ x : ZMod 2, (2 : ZMod 2) * x = 1) ∧ ¬ IsNegacyclicIntLUT 4 (fun _ => 1) := by
  exact ⟨by decide, fun h => by have := h 0; revert this; decide⟩

end Cslib.Crypto.RLWE.TFHE
