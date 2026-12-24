/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE.CircuitBootstrap
public import CslibFrontier.Init

import CslibFrontier.Foundations.Data.BitString.Binary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# TFHE Multi-Bit Bit Extraction and Without-Padding Large-Precision PBS

Formalizes multi-bit LSB-first bit extraction (`extractBits`) and without-padding large-precision
programmable bootstrapping (`wopPBS`) over `Negacyclic (ZMod q) d` for arbitrary precision `p : ℕ`,
decoupling the lookup-table domain size `2 ^ p` from the ring degree `d` (background:
[ChillottiGamaGeorgievaIzabachene2016], [GentrySahaiWaters2013]):

1. **Single-bit LSB extraction** (`extractBitStep`, `extractBitShiftBound`): isolates bit `j` of
   a scaled integer message `m_j * (2 ^ j * (q / 2 ^ p))` at quarter-modulus `±(q / 4)` by scaling
   by `2 ^ (p - 1 - j)` and subtracting `q / 4`, modulus-switches once to `2 * d`, runs two blind
   rotations with `constSignLUT` (one producing a `±(q / 4)` selector ciphertext for
   `circuitBootstrap`, and one shifted via `Odd q` halving `2⁻¹` to produce a
   `{0, 2 ^ j * (q / 2 ^ p)}` subtraction ciphertext), and subtracts the latter to clear bit `j`.
2. **Full `p`-bit extraction** (`extractBits`, `extractBits_correct`): iterates `extractBitStep`
   from `j = 0` to `p - 1` (LSB-first via `Fin.cons`, matching `BitString.testBit_equivFin`),
   producing `p` LWE encryptions of `m.val.testBit lvl.val` at `±(q / 4)` with noise bounded by
   `pbsNoiseBound`.
3. **Without-padding large-precision PBS** (`wopPBS`, `wopPBSNoiseBound`, `wopPBS_correct`,
   `wopPBS_decode_correct`): feeds the `p` extracted bit ciphertexts through `circuitBootstrap`
   into a depth-`p` `RLWE.cmuxTree` over trivial leaves `table idx • 1`, then applies
   `sampleExtract` and `lweKeySwitch`. Evaluates any `table : Fin (2 ^ p) → ZMod q` with no
   negacyclicity restriction, no padding bit, and no `2 ^ p ≤ 2 * d` bound.

## Scope

All results are deterministic algebraic phase identities and worst-case `ℓ_∞` noise bounds over
`Negacyclic (ZMod q) d`, with `0` `noncomputable` definitions. Every theorem requires `Odd q` (so
`2⁻¹` exists in `ZMod q` and `NeZero q` follows from `Odd.pos`) and explicit per-bit shift
margins `extractBitShiftBound`. In `wopPBS`, `sels` is bound once, while the selector lambda
`fun i => circuitBootstrap b_br b_pf b_out ℓ_out cbk (sels i)` invokes `circuitBootstrap` at each
`cmuxTree` node under direct call-by-value evaluation.

This module complements:
* `CslibFrontier.Crypto.Computational.RLWE.TFHE` (`pbs`), which evaluates a negacyclic LUT on
  `ZMod (2 * d)` in a single blind rotation.
* `CslibFrontier.Crypto.Computational.RLWE.TFHE.CircuitBootstrap`
  (`circuitBootstrap_cmuxTree_correct`), which drives `cmuxTree` from already-extracted LWE
  selector bits and is reused directly here.
* `CslibFrontier.Crypto.Computational.RLWE.TFHE.Gates`, which handles Boolean `±(q / 8)` gate
  bootstrapping.

`PrivFuncKSKey`-compressed vertical-packing LUTs, multi-value single-blind-rotation
bit extraction, probabilistic/sub-Gaussian noise bounds, and computational/circular security are
out of scope.
No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.extractBitStep`: single LSB extraction and subtraction step.
* `Cslib.Crypto.RLWE.TFHE.extractBitShiftBound`: worst-case integer noise bound on the shifted
  ciphertext at step `j` of `extractBits`.
* `Cslib.Crypto.RLWE.TFHE.extractBits`: LSB-first `p`-bit extraction returning
  `Fin p → LWECiphertext n q`.
* `Cslib.Crypto.RLWE.TFHE.wopPBS`: without-padding large-precision PBS evaluating an arbitrary
  `table : Fin (2 ^ p) → ZMod q`.
* `Cslib.Crypto.RLWE.TFHE.wopPBSNoiseBound`: input-independent worst-case `ℓ_∞` output noise bound
  for `wopPBS`.

## Main results

* `Cslib.Crypto.RLWE.TFHE.phase_shift_quarter`: scaling `m_j * 2 ^ j * (q / 2 ^ p)` by
  `2 ^ (p - 1 - j)` and subtracting `q / 4` isolates `m_j.testBit 0` at `±(q / 4)` with additive
  integer error at most `2 ^ (p - 1 - j) * (B + q % 2 ^ p) + q % 4`.
* `Cslib.Crypto.RLWE.TFHE.extractBitStep_correct`: single-step correctness and noise bounds for
  `extractBitStep`, producing a `±(q / 4)` encryption of `m_j.testBit 0` and clearing bit `j`.
* `Cslib.Crypto.RLWE.TFHE.extractBits_correct`: correctness and `pbsNoiseBound` noise bound for
  every extracted bit `lvl : Fin p` under `Odd q` and the per-bit `extractBitShiftBound` margins.
* `Cslib.Crypto.RLWE.TFHE.wopPBS_correct`: phase correctness and `wopPBSNoiseBound` bound for
  `wopPBS` on arbitrary `table : Fin (2 ^ p) → ZMod q`.
* `Cslib.Crypto.RLWE.TFHE.wopPBS_decode_correct`: `ZMod.modulusSwitch p_out` recovery of
  `outMsg : ZMod p_out` from `wopPBS`.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], Advances in
  Cryptology -- ASIACRYPT 2016, Lecture Notes in Computer Science, vol. 10031, pp. 3--33, Springer,
  2016.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013], Advances
  in Cryptology -- CRYPTO 2013, Lecture Notes in Computer Science, vol. 8042, pp. 75--92, Springer,
  2013.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Crypto.RLWE

/-! ### 1. Single-Bit LSB Extraction Step -/

/-- Single LSB extraction and subtraction step at bit index `j` of a `p`-bit message: scales `ct`
by `2 ^ (p - 1 - j)` and shifts by `-(q / 4)` to isolate bit `j` at `±(q / 4)`, modulus-switches
once to `2 * d`, runs two blind rotations with `constSignLUT` (returning a `±(q / 4)` selector
ciphertext and subtracting a `{0, 2 ^ j * (q / 2 ^ p)}` ciphertext using `2⁻¹` for `Odd q`), and
returns `(ct_bit, ct_next)`. -/
@[expose] def extractBitStep {n d q ℓ_br ℓ_ks : ℕ} [NeZero d]
    (p j b_br b_ks : ℕ) (bk : Fin n → RGSWCiphertext d q ℓ_br)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (ct : LWECiphertext n q) :
    LWECiphertext n q × LWECiphertext n q :=
  let r := p - 1 - j
  let ct_shift : LWECiphertext n q :=
    ⟨(2 ^ r : ZMod q) • ct.mask, (2 ^ r : ZMod q) • ct.body - ((q / 4 : ℕ) : ZMod q)⟩
  let ct_ms := lweModSwitch (2 * d) ct_shift
  let bit_ct := lweKeySwitch b_ks ksk (sampleExtract (blindRotate b_br bk ct_ms.mask ct_ms.body
    (testPoly (constSignLUT d q ((q / 4 : ℕ) : ZMod q)))))
  let half : ZMod q := (2 : ZMod q)⁻¹ * ((2 ^ j * (q / 2 ^ p) : ℕ) : ZMod q)
  let raw_ct := lweKeySwitch b_ks ksk (sampleExtract (blindRotate b_br bk ct_ms.mask ct_ms.body
    (testPoly (constSignLUT d q half))))
  let ct_sub : LWECiphertext n q := ⟨raw_ct.mask, raw_ct.body + half⟩
  (bit_ct, ⟨ct.mask - ct_sub.mask, ct.body - ct_sub.body⟩)

/-- Worst-case integer noise bound on the shifted ciphertext at step `j` of `extractBits`, given
input noise bound `B_in` and single-PBS noise bound `B_pbs`. -/
@[expose] def extractBitShiftBound (p q B_in B_pbs j : ℕ) : ℕ :=
  2 ^ (p - 1 - j) * (B_in + j * B_pbs + q % 2 ^ p) + q % 4

private theorem phase_pbs_constSignLUT {n d q ℓ_br ℓ_ks : ℕ} [NeZero d] [NeZero q]
    (b_br b_ks B_br B_ks : ℕ) (hq_br : q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bk : Fin n → RGSWCiphertext d q ℓ_br) (e₀ e₁ : Fin n → Fin ℓ_br → Negacyclic ℤ d)
    (hbk : IsBootstrappingKey b_br S s_in bk e₀ e₁)
    (he₀ : ∀ k j r, |(e₀ k j).coeffs r| ≤ B_br) (he₁ : ∀ k j r, |(e₁ k j).coeffs r| ≤ B_br)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ksk e_ksk)
    (heksk : ∀ j r, |e_ksk j r| ≤ B_ks)
    (ct_ms : LWECiphertext n (2 * d)) (μ : ZMod (2 * d))
    (hμ : ct_ms.phase (binarySecret (2 * d) s_in) = μ) (half : ZMod q) :
    ∃ e_out : ℤ,
      (lweKeySwitch b_ks ksk (sampleExtract
        (blindRotate b_br bk ct_ms.mask ct_ms.body (testPoly (constSignLUT d q half))))).phase
        (binarySecret q s_in) = constSignLUT d q half μ + (e_out : ZMod q) ∧
      |e_out| ≤ pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks := by
  obtain ⟨e_br, hbr_ph, hbr_bd⟩ := phase_blindRotate_testPoly_coeff0 b_br B_br hq_br S s_in bk
    e₀ e₁ hbk he₀ he₁ ct_ms.mask ct_ms.body (constSignLUT d q half)
    (isNegacyclicLUT_constSignLUT half)
  let se := sampleExtract
    (blindRotate b_br bk ct_ms.mask ct_ms.body (testPoly (constSignLUT d q half)))
  have hks := phase_lweKeySwitch b_ks hq_ks (binarySecret q s_in) S.coeffs ksk e_ksk hksk se
  have hse := phase_sampleExtract S
    (blindRotate b_br bk ct_ms.mask ct_ms.body (testPoly (constSignLUT d q half)))
  refine ⟨e_br.coeffs 0 - lweKSNoise b_ks se.mask e_ksk, ?_, ?_⟩
  · rw [hks, hse, hbr_ph, ← LWECiphertext.phase, hμ, coeffs_mapPoly, Int.coe_castRingHom,
      Int.cast_sub]
    ring
  · have hks_bd := abs_lweKSNoise_le b_ks B_ks se.mask e_ksk heksk
    refine (abs_sub _ _).trans ?_
    simp only [pbsNoiseBound, Nat.cast_add]
    exact add_le_add (hbr_bd 0) hks_bd

/-- **Quarter-modulus bit-isolation phase lemma (`phase_shift_quarter`)**: scaling an LWE
ciphertext encrypting `m_j * 2 ^ j * (q / 2 ^ p)` (`j < p`, `m_j < 2 ^ (p - j)`) by
`2 ^ (p - 1 - j)` and subtracting `q / 4` isolates `m_j.testBit 0` at `±(q / 4)`, with additive
integer error magnitude at most `2 ^ (p - 1 - j) * (B + q % 2 ^ p) + q % 4`. -/
theorem phase_shift_quarter {n q p j m_j B : ℕ} (hj : j < p) (hm : m_j < 2 ^ (p - j))
    (s_in : Fin n → Bool) (ct : LWECiphertext n q) (e : ℤ)
    (hph : ct.phase (binarySecret q s_in) = ((m_j * (2 ^ j * (q / 2 ^ p)) : ℕ) : ZMod q) + e)
    (he : |e| ≤ (B : ℤ)) :
    let r := p - 1 - j
    ∃ v : ℤ,
      (⟨(2 ^ r : ZMod q) • ct.mask, (2 ^ r : ZMod q) • ct.body - ((q / 4 : ℕ) : ZMod q)⟩ :
        LWECiphertext n q).phase (binarySecret q s_in) =
      (if m_j.testBit 0 then ((q / 4 : ℕ) : ZMod q) else -((q / 4 : ℕ) : ZMod q)) + (v : ZMod q) ∧
      |v| ≤ (2 ^ r * (B + q % 2 ^ p) + q % 4 : ℕ) := by
  intro r
  let base : ℤ := (2 ^ r : ℤ) * e - ((m_j / 2 : ℕ) : ℤ) * (q % 2 ^ p : ℕ)
  have h2p : 2 ^ p = 2 * 2 ^ (p - 1) := by conv_lhs => rw [show p = p - 1 + 1 by omega, pow_succ']
  have h2pj : 2 ^ (p - j) = 2 * 2 ^ r := by conv_lhs => rw [show p - j = r + 1 by omega, pow_succ']
  have hmul : (2 ^ r : ZMod q) * ((m_j * (2 ^ j * (q / 2 ^ p)) : ℕ) : ZMod q) =
      (((m_j % 2) * (2 ^ (p - 1) * (q / 2 ^ p)) : ℕ) : ZMod q) -
        ((m_j / 2 : ℕ) : ZMod q) * ((q % 2 ^ p : ℕ) : ZMod q) := by
    have hpow : 2 ^ r * (m_j * (2 ^ j * (q / 2 ^ p))) =
        (m_j / 2) * (2 ^ p * (q / 2 ^ p)) + (m_j % 2) * (2 ^ (p - 1) * (q / 2 ^ p)) := by
      have h1 : 2 ^ r * 2 ^ j = 2 ^ (p - 1) := by rw [← pow_add, show r + j = p - 1 by omega]
      rw [h2p, ← h1]
      conv_lhs => rw [← Nat.div_add_mod m_j 2]
      ring
    have hq_rem : ((2 ^ p * (q / 2 ^ p) : ℕ) : ZMod q) = -((q % 2 ^ p : ℕ) : ZMod q) :=
      eq_neg_of_add_eq_zero_left (by rw [← Nat.cast_add, Nat.div_add_mod, ZMod.natCast_self])
    rw [show (2 ^ r : ZMod q) * _ = ((2 ^ r * (m_j * (2 ^ j * (q / 2 ^ p))) : ℕ) : ZMod q) by
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat], hpow, Nat.cast_add, Nat.cast_mul,
      hq_rem]
    ring
  have hct_s : (⟨(2 ^ r : ZMod q) • ct.mask, (2 ^ r : ZMod q) • ct.body -
      ((q / 4 : ℕ) : ZMod q)⟩ : LWECiphertext n q).phase (binarySecret q s_in) =
      (((m_j % 2) * (2 ^ (p - 1) * (q / 2 ^ p)) : ℕ) : ZMod q) - ((q / 4 : ℕ) : ZMod q) + base := by
    simp only [LWECiphertext.phase, smul_dotProduct, smul_eq_mul, base, Int.cast_sub, Int.cast_mul,
      Int.cast_pow, Int.cast_ofNat, Int.cast_natCast] at hph ⊢
    linear_combination (2 ^ r : ZMod q) * hph + hmul
  have hbase_bd : |base| ≤ (2 ^ r : ℤ) * B + ((2 ^ r : ℤ) - 1) * (q % 2 ^ p : ℕ) := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left he (by positivity)
    · rw [abs_of_nonneg (by positivity)]
      have hle : ((m_j / 2 : ℕ) : ℤ) < (2 ^ r : ℤ) := by
        exact_mod_cast (show m_j / 2 < 2 ^ r by omega)
      exact mul_le_mul_of_nonneg_right (Int.le_sub_one_of_lt hle) (Int.natCast_nonneg _)
  by_cases hodd : m_j % 2 = 1
  · let diff : ℤ := (2 ^ (p - 1) * (q / 2 ^ p) : ℕ) - 2 * (q / 4 : ℕ)
    have hq1 : (q : ℤ) = 2 * (2 ^ (p - 1) * (q / 2 ^ p) : ℕ) + (q % 2 ^ p : ℕ) := by
      have h : q = 2 * (2 ^ (p - 1) * (q / 2 ^ p)) + q % 2 ^ p := by
        rw [← mul_assoc, ← h2p]
        exact (Nat.div_add_mod q (2 ^ p)).symm
      exact_mod_cast h
    have hq2 : (q : ℤ) = 4 * (q / 4 : ℕ) + (q % 4 : ℕ) := by
      exact_mod_cast (Nat.div_add_mod q 4).symm
    have hdiff_bd : |diff| ≤ (q % 2 ^ p : ℕ) + (q % 4 : ℕ) := abs_le.mpr ⟨by linarith, by linarith⟩
    refine ⟨diff + base, ?_, ?_⟩
    · rw [hct_s, show m_j.testBit 0 = true by simp [Nat.testBit_zero, hodd], hodd, one_mul]
      simp only [↓reduceIte, diff, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
        Int.cast_natCast]
      ring
    · have h := (abs_add_le diff base).trans (add_le_add hdiff_bd hbase_bd)
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      linarith
  · have hmod0 : m_j % 2 = 0 := by omega
    refine ⟨base, ?_, ?_⟩
    · rw [hct_s, show m_j.testBit 0 = false by simp [Nat.testBit_zero, hmod0], hmod0, zero_mul,
        Nat.cast_zero, zero_sub]
      simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      linarith [Int.natCast_nonneg (q % 2 ^ p), Int.natCast_nonneg (q % 4)]

/-- **Single-step LSB extraction correctness (`extractBitStep_correct`)**: under `Odd q`, gadget
coverages, and the step-`j` quarter-modulus margin, `extractBitStep` returns a `±(q / 4)`
encryption of `m_j.testBit 0` with noise at most `pbsNoiseBound` and a reduced ciphertext
encrypting `(m_j / 2) * 2 ^ (j + 1) * (q / 2 ^ p)` with noise at most `B_j + pbsNoiseBound`. -/
theorem extractBitStep_correct {n d q ℓ_br ℓ_ks : ℕ} [NeZero d]
    (p j b_br b_ks B_br B_ks B_j m_j : ℕ) (hj : j < p) (hm : m_j < 2 ^ (p - j))
    (hq_odd : Odd q) (hq_br : q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bk : Fin n → RGSWCiphertext d q ℓ_br) (e₀ e₁ : Fin n → Fin ℓ_br → Negacyclic ℤ d)
    (hbk : IsBootstrappingKey b_br S s_in bk e₀ e₁)
    (he₀ : ∀ k l r, |(e₀ k l).coeffs r| ≤ B_br) (he₁ : ∀ k l r, |(e₁ k l).coeffs r| ≤ B_br)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ksk e_ksk)
    (heksk : ∀ l r, |e_ksk l r| ≤ B_ks)
    (ct : LWECiphertext n q) (e : ℤ)
    (hph : ct.phase (binarySecret q s_in) = ((m_j * (2 ^ j * (q / 2 ^ p)) : ℕ) : ZMod q) + e)
    (he : |e| ≤ (B_j : ℤ))
    (hmargin : d * (4 * (2 ^ (p - 1 - j) * (B_j + q % 2 ^ p) + q % 4) + q % 4) +
      q * (1 + BitString.weight s_in) < d * q) :
    let step := extractBitStep p j b_br b_ks bk ksk ct
    (∃ e_bit : ℤ, step.1.phase (binarySecret q s_in) =
      (if m_j.testBit 0 then ((q / 4 : ℕ) : ZMod q) else -((q / 4 : ℕ) : ZMod q)) + e_bit ∧
      |e_bit| ≤ pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks) ∧
    (∃ e_next : ℤ, step.2.phase (binarySecret q s_in) =
      (((m_j / 2) * (2 ^ (j + 1) * (q / 2 ^ p)) : ℕ) : ZMod q) + e_next ∧
      |e_next| ≤ (B_j + pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks : ℕ)) := by
  have : NeZero q := ⟨hq_odd.pos.ne'⟩
  intro step
  obtain ⟨v, hv_ph, hv_bd⟩ := phase_shift_quarter hj hm s_in ct e hph he
  obtain ⟨μ, hμ_ph, hμ_lt⟩ :=
    circuitBootstrap_modSwitch_lt_d hq_odd.pos s_in _ (m_j.testBit 0) v hv_ph hv_bd hmargin
  have hbit_eq : μ.val < d ↔ m_j.testBit 0 = true := by
    rw [← hμ_lt]; simp
  constructor
  · obtain ⟨e_bit, hbp, hbb⟩ := phase_pbs_constSignLUT b_br b_ks B_br B_ks hq_br hq_ks S s_in bk
      e₀ e₁ hbk he₀ he₁ ksk e_ksk hksk heksk _ μ hμ_ph ((q / 4 : ℕ) : ZMod q)
    refine ⟨e_bit, ?_, hbb⟩
    simpa only [step, extractBitStep, constSignLUT, hbit_eq] using hbp
  · let half : ZMod q := (2 : ZMod q)⁻¹ * ((2 ^ j * (q / 2 ^ p) : ℕ) : ZMod q)
    obtain ⟨e_sub, hsp, hsb⟩ := phase_pbs_constSignLUT b_br b_ks B_br B_ks hq_br hq_ks S s_in bk
      e₀ e₁ hbk he₀ he₁ ksk e_ksk hksk heksk _ μ hμ_ph half
    have h2half : half + half = ((2 ^ j * (q / 2 ^ p) : ℕ) : ZMod q) := by
      simp only [half]
      linear_combination ((2 ^ j * (q / 2 ^ p) : ℕ) : ZMod q) *
        ZMod.coe_mul_inv_eq_one 2 (Nat.coprime_two_left.mpr hq_odd)
    have hnext_nat : m_j * (2 ^ j * (q / 2 ^ p)) =
        (m_j / 2) * (2 ^ (j + 1) * (q / 2 ^ p)) + (m_j % 2) * (2 ^ j * (q / 2 ^ p)) := by
      have hm_s := (Nat.div_add_mod m_j 2).symm
      rw [pow_succ']
      calc m_j * (2 ^ j * (q / 2 ^ p))
          = (2 * (m_j / 2) + m_j % 2) * (2 ^ j * (q / 2 ^ p)) := by rw [← hm_s]
        _ = _ := by ring
    refine ⟨e - e_sub, ?_, (abs_sub _ _).trans (by
      rw [Nat.cast_add]; exact add_le_add he hsb)⟩
    let ct_shift : LWECiphertext n q :=
      ⟨(2 ^ (p - 1 - j) : ZMod q) • ct.mask,
        (2 ^ (p - 1 - j) : ZMod q) • ct.body - ((q / 4 : ℕ) : ZMod q)⟩
    have hsub_ph : (LWECiphertext.phase (binarySecret q s_in) step.2) =
        ct.phase (binarySecret q s_in) -
        ((lweKeySwitch b_ks ksk (sampleExtract (blindRotate b_br bk
          (lweModSwitch (2 * d) ct_shift).mask (lweModSwitch (2 * d) ct_shift).body
          (testPoly (constSignLUT d q half))))).phase (binarySecret q s_in) + half) := by
      simp only [step, extractBitStep, ct_shift, LWECiphertext.phase, sub_dotProduct]; ring
    rw [hsub_ph, hph, hsp, hnext_nat, Nat.cast_add, Nat.cast_mul, Int.cast_sub]
    by_cases hodd : m_j % 2 = 1
    · have ht : μ.val < d := hbit_eq.mpr (by simp [Nat.testBit_zero, hodd])
      simp only [constSignLUT, ht, ↓reduceIte, hodd, one_mul]
      linear_combination -h2half
    · have h0 : m_j % 2 = 0 := by omega
      have hf : ¬ μ.val < d := by rw [hbit_eq]; simp [Nat.testBit_zero, h0]
      simp only [constSignLUT, hf, ↓reduceIte, h0, Nat.cast_zero, zero_mul, add_zero]
      ring

/-! ### 2. Full `p`-Bit Recursive Bit Extraction -/

/-- LSB-first `p`-bit extraction returning `Fin p → LWECiphertext n q`, where output `lvl` encrypts
bit `m.val.testBit lvl.val` at quarter-modulus `±(q / 4)`. -/
@[expose] def extractBits {n d q ℓ_br ℓ_ks : ℕ} [NeZero d]
    (p b_br b_ks : ℕ) (bk : Fin n → RGSWCiphertext d q ℓ_br)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (ct : LWECiphertext n q) :
    Fin p → LWECiphertext n q :=
  Nat.rec (motive := fun k => ℕ → LWECiphertext n q → Fin k → LWECiphertext n q)
    (fun _ _ => Fin.elim0)
    (fun _ ih j c =>
      let step := extractBitStep p j b_br b_ks bk ksk c
      Fin.cons step.1 (ih (j + 1) step.2)) p 0 ct

private theorem extractBitsAux_correct {n d q ℓ_br ℓ_ks : ℕ} [NeZero d]
    (p b_br b_ks B_br B_ks B_in : ℕ) (hq_odd : Odd q)
    (hq_br : q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bk : Fin n → RGSWCiphertext d q ℓ_br) (e₀ e₁ : Fin n → Fin ℓ_br → Negacyclic ℤ d)
    (hbk : IsBootstrappingKey b_br S s_in bk e₀ e₁)
    (he₀ : ∀ k l r, |(e₀ k l).coeffs r| ≤ B_br) (he₁ : ∀ k l r, |(e₁ k l).coeffs r| ≤ B_br)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ksk e_ksk)
    (heksk : ∀ l r, |e_ksk l r| ≤ B_ks)
    (hmargin : ∀ j : Fin p,
      d * (4 * extractBitShiftBound p q B_in
        (pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks) j + q % 4) +
        q * (1 + BitString.weight s_in) < d * q)
    (k j m_j : ℕ) (hkj : k + j = p) (hm : m_j < 2 ^ k)
    (ct : LWECiphertext n q) (e : ℤ)
    (hph : ct.phase (binarySecret q s_in) = ((m_j * (2 ^ j * (q / 2 ^ p)) : ℕ) : ZMod q) + e)
    (he : |e| ≤ (B_in + j * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks : ℕ))
    (lvl : Fin k) :
    ∃ v : ℤ,
      ((Nat.rec (motive := fun k => ℕ → LWECiphertext n q → Fin k → LWECiphertext n q)
        (fun _ _ => Fin.elim0)
        (fun _ ih j c =>
          let step := extractBitStep p j b_br b_ks bk ksk c
          Fin.cons step.1 (ih (j + 1) step.2)) k j ct lvl).phase (binarySecret q s_in)) =
      (if m_j.testBit lvl.val then ((q / 4 : ℕ) : ZMod q) else -((q / 4 : ℕ) : ZMod q)) + v ∧
      |v| ≤ pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks := by
  induction k generalizing j m_j ct e with
  | zero => exact lvl.elim0
  | succ k ih =>
    have hj : j < p := by omega
    have hpj : p - j = k + 1 := by omega
    obtain ⟨hbit, e_next, hnext_ph, hnext_bd⟩ := extractBitStep_correct p j b_br b_ks B_br B_ks
      (B_in + j * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks) m_j hj
      (by rwa [hpj]) hq_odd hq_br hq_ks S s_in bk e₀ e₁ hbk he₀ he₁ ksk e_ksk hksk heksk ct e
      hph he (hmargin ⟨j, hj⟩)
    refine Fin.cases ?_ ?_ lvl
    · obtain ⟨e_bit, hbp, hbb⟩ := hbit
      refine ⟨e_bit, ?_, hbb⟩
      simp only [Fin.val_zero]
      exact (congrArg (LWECiphertext.phase (binarySecret q s_in)) (Fin.cons_zero _ _)).trans hbp
    · intro i
      have hm' : m_j / 2 < 2 ^ k := by rw [pow_succ'] at hm; omega
      simpa only [Fin.cons_succ, Fin.val_succ, Nat.testBit_succ] using
        ih (j + 1) (m_j / 2) (by omega) hm' _ e_next hnext_ph
          (by simpa [add_mul, one_mul, add_assoc] using hnext_bd) i

/-- **Multi-bit bit extraction correctness (`extractBits_correct`)**: under `Odd q`, gadget
coverages, and the per-bit `extractBitShiftBound` margins, every output `lvl : Fin p` of
`extractBits` encrypts `m.val.testBit lvl.val` at quarter-modulus `±(q / 4)` with noise magnitude
at most `pbsNoiseBound`. -/
theorem extractBits_correct {n d q ℓ_br ℓ_ks : ℕ} [NeZero d]
    (p b_br b_ks B_br B_ks B_in : ℕ) (hq_odd : Odd q)
    (hq_br : q ≤ 2 ^ (ℓ_br * b_br)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bk : Fin n → RGSWCiphertext d q ℓ_br) (e₀ e₁ : Fin n → Fin ℓ_br → Negacyclic ℤ d)
    (hbk : IsBootstrappingKey b_br S s_in bk e₀ e₁)
    (he₀ : ∀ k l r, |(e₀ k l).coeffs r| ≤ B_br) (he₁ : ∀ k l r, |(e₁ k l).coeffs r| ≤ B_br)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ksk e_ksk)
    (heksk : ∀ l r, |e_ksk l r| ≤ B_ks)
    (hmargin : ∀ j : Fin p,
      d * (4 * extractBitShiftBound p q B_in
        (pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks) j + q % 4) +
        q * (1 + BitString.weight s_in) < d * q)
    (m : Fin (2 ^ p)) (ct : LWECiphertext n q) (e₀_in : ℤ)
    (hph : ct.phase (binarySecret q s_in) = ((m.val * (q / 2 ^ p) : ℕ) : ZMod q) + e₀_in)
    (he₀_in : |e₀_in| ≤ (B_in : ℤ)) (lvl : Fin p) :
    ∃ v : ℤ, (extractBits p b_br b_ks bk ksk ct lvl).phase (binarySecret q s_in) =
      (if m.val.testBit lvl.val then ((q / 4 : ℕ) : ZMod q) else -((q / 4 : ℕ) : ZMod q)) + v ∧
      |v| ≤ pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks :=
  extractBitsAux_correct p b_br b_ks B_br B_ks B_in hq_odd hq_br hq_ks S s_in bk e₀ e₁ hbk he₀
    he₁ ksk e_ksk hksk heksk hmargin p 0 m.val (Nat.add_zero p) m.isLt ct e₀_in
    (by simpa only [pow_zero, one_mul] using hph) (by simpa only [zero_mul, add_zero] using he₀_in)
    lvl

/-! ### 3. Without-Padding Large-Precision PBS (`wopPBS`) -/

/-- **Without-padding large-precision PBS (`wopPBS`)**: extracts `p` LSB-first selector bits
(`sels`, bound once) from `ct`, converts them via `circuitBootstrap` into RGSW selectors driving a
depth-`p` `RLWE.cmuxTree` over trivial leaves `table idx • 1`, and applies `sampleExtract` and
`lweKeySwitch`. Evaluates any `table : Fin (2 ^ p) → ZMod q` with no padding bit, no negacyclicity
restriction, and no `2 ^ p ≤ 2 * d` bound. -/
@[expose] def wopPBS {n d q ℓ_br ℓ_pf ℓ_ks : ℕ} [NeZero d]
    (p b_br b_pf b_out ℓ_out b_ks : ℕ)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (table : Fin (2 ^ p) → ZMod q) (ct : LWECiphertext n q) : LWECiphertext n q :=
  let sels := extractBits p b_br b_ks cbk.bk ksk ct
  let leaves : Fin (2 ^ p) → Ciphertext d q := fun idx => ⟨0, (table idx : ZMod q) • 1⟩
  let acc := cmuxTree b_out ℓ_out p
    (fun i => circuitBootstrap b_br b_pf b_out ℓ_out cbk (sels i)) leaves
  lweKeySwitch b_ks ksk (sampleExtract acc)

/-- Input-independent worst-case `ℓ_∞` output noise bound for `wopPBS`. -/
@[expose] def wopPBSNoiseBound
    (p n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf b_out ℓ_out b_ks ℓ_ks B_ks : ℕ) : ℕ :=
  p * (2 * ℓ_out * d * (2 ^ b_out - 1) *
      circuitBootNoiseBound n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf) +
    d * ℓ_ks * (2 ^ b_ks - 1) * B_ks

/-- **Correctness of `wopPBS` (`wopPBS_correct`)**: for any `table : Fin (2 ^ p) → ZMod q` (no
negacyclicity, no padding bit, `2 ^ p` may exceed `2 * d`), under `Odd q`, the four gadget
coverages, bounded `S`, valid `cbk` and `ksk`, the per-bit `extractBitShiftBound` margins, and the
single `circuitBootstrap` quarter-modulus margin, `wopPBS` outputs an LWE encryption of `table m`
with integer noise magnitude at most `wopPBSNoiseBound`. -/
theorem wopPBS_correct {n d q ℓ_br ℓ_pf ℓ_ks : ℕ} [NeZero d]
    (p b_br b_pf b_out ℓ_out b_ks B_S B_br B_pf B_ks B_in : ℕ) (hq_odd : Odd q)
    (hq_br : q ≤ 2 ^ (ℓ_br * b_br)) (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf))
    (hq_out : q ≤ 2 ^ (ℓ_out * b_out)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (s_in : Fin n → Bool) (S : Negacyclic ℤ d) (hS : ∀ r : Fin d, |S.coeffs r| ≤ B_S)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (e_br0 e_br1 : Fin n → Fin ℓ_br → Negacyclic ℤ d)
    (em0 em1 : Fin d → Fin ℓ_pf → Negacyclic ℤ d)
    (eb0 eb1 : Fin ℓ_pf → Negacyclic ℤ d)
    (hcbk : IsCircuitBootKey b_br b_pf s_in (castPoly S) cbk e_br0 e_br1 em0 em1 eb0 eb1)
    (he_br0 : ∀ i j r, |(e_br0 i j).coeffs r| ≤ B_br)
    (he_br1 : ∀ i j r, |(e_br1 i j).coeffs r| ≤ B_br)
    (hem0 : ∀ i j r, |(em0 i j).coeffs r| ≤ B_pf) (heb0 : ∀ j r, |(eb0 j).coeffs r| ≤ B_pf)
    (hem1 : ∀ i j r, |(em1 i j).coeffs r| ≤ B_pf) (heb1 : ∀ j r, |(eb1 j).coeffs r| ≤ B_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) (castPoly S).coeffs ksk e_ksk)
    (heksk : ∀ l r, |e_ksk l r| ≤ B_ks)
    (hmargin_ex : ∀ j : Fin p,
      d * (4 * extractBitShiftBound p q B_in
        (pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks) j + q % 4) +
        q * (1 + BitString.weight s_in) < d * q)
    (hmargin_cb : d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
      q * (1 + BitString.weight s_in) < d * q)
    (table : Fin (2 ^ p) → ZMod q) (m : Fin (2 ^ p)) (ct : LWECiphertext n q) (e₀_in : ℤ)
    (hph : ct.phase (binarySecret q s_in) = ((m.val * (q / 2 ^ p) : ℕ) : ZMod q) + e₀_in)
    (he₀_in : |e₀_in| ≤ (B_in : ℤ)) :
    ∃ e_out : ℤ,
      (wopPBS p b_br b_pf b_out ℓ_out b_ks cbk ksk table ct).phase (binarySecret q s_in) =
        table m + (e_out : ZMod q) ∧
      |e_out| ≤ wopPBSNoiseBound p n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf b_out ℓ_out
        b_ks ℓ_ks B_ks := by
  have : NeZero q := ⟨hq_odd.pos.ne'⟩
  let bits : BitString p := (BitString.equivFin p).symm m
  have hbits_eq (lvl : Fin p) : bits lvl = m.val.testBit lvl.val := by
    have h := BitString.testBit_equivFin bits lvl
    simpa only [bits, Equiv.apply_symm_apply] using h.symm
  let sels := extractBits p b_br b_ks cbk.bk ksk ct
  have hsels_ex (lvl : Fin p) := extractBits_correct p b_br b_ks B_br B_ks B_in hq_odd hq_br
    hq_ks (castPoly S) s_in cbk.bk e_br0 e_br1 hcbk.1 he_br0 he_br1 ksk e_ksk hksk heksk
    hmargin_ex m ct e₀_in hph he₀_in lvl
  choose v hv_ph hv_bd using hsels_ex
  let leaves : Fin (2 ^ p) → Ciphertext d q := fun idx => ⟨0, (table idx : ZMod q) • 1⟩
  obtain ⟨e_tree, htree_ph, htree_bd⟩ := circuitBootstrap_cmuxTree_correct b_br b_pf b_out ℓ_out
    B_S B_br B_pf (pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks) hq_odd hq_br hq_pf hq_out
    s_in S hS cbk e_br0 e_br1 em0 em1 eb0 eb1 hcbk he_br0 he_br1 hem0 heb0 hem1 heb1 sels bits v
    (fun lvl => by simpa only [hbits_eq lvl] using hv_ph lvl) hv_bd hmargin_cb leaves
  let acc := cmuxTree b_out ℓ_out p
    (fun i => circuitBootstrap b_br b_pf b_out ℓ_out cbk (sels i)) leaves
  have hks := phase_lweKeySwitch b_ks hq_ks (binarySecret q s_in) (castPoly S).coeffs ksk e_ksk
    hksk (sampleExtract acc)
  have hse := phase_sampleExtract (castPoly S) acc
  have hleaf : ((leaves (BitString.equivFin p bits)).phase (castPoly S)).coeffs 0 = table m := by
    have hm_eq : BitString.equivFin p bits = m := Equiv.apply_symm_apply _ _
    simp [leaves, hm_eq, Ciphertext.phase, Negacyclic.coeffs_smul, Negacyclic.coeffs_one]
  refine ⟨e_tree.coeffs 0 - lweKSNoise b_ks (sampleExtract acc).mask e_ksk, ?_, ?_⟩
  · change (lweKeySwitch b_ks ksk (sampleExtract acc)).phase (binarySecret q s_in) = _
    rw [hks, hse, htree_ph, Negacyclic.coeffs_add, Pi.add_apply, hleaf, coeffs_mapPoly,
      Int.coe_castRingHom, Int.cast_sub]
    ring
  · have hks_bd := abs_lweKSNoise_le b_ks B_ks (sampleExtract acc).mask e_ksk heksk
    refine (abs_sub _ _).trans ?_
    simp only [wopPBSNoiseBound, Nat.cast_add]
    exact add_le_add (htree_bd 0) hks_bd

/-- **Scaled-message decoding correctness for `wopPBS` (`wopPBS_decode_correct`)**: when
`table m = ((outMsg.val * (q / p_out) : ℕ) : ZMod q)` and
`2 * p_out * wopPBSNoiseBound ... + 2 * (p_out - 1) * (q % p_out) < q`, applying
`ZMod.modulusSwitch p_out` to `wopPBS` recovers `outMsg`. -/
theorem wopPBS_decode_correct {n d q ℓ_br ℓ_pf ℓ_ks p_out : ℕ} [NeZero d] [NeZero p_out]
    (p b_br b_pf b_out ℓ_out b_ks B_S B_br B_pf B_ks B_in : ℕ) (hq_odd : Odd q)
    (hq_br : q ≤ 2 ^ (ℓ_br * b_br)) (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf))
    (hq_out : q ≤ 2 ^ (ℓ_out * b_out)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (s_in : Fin n → Bool) (S : Negacyclic ℤ d) (hS : ∀ r : Fin d, |S.coeffs r| ≤ B_S)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (e_br0 e_br1 : Fin n → Fin ℓ_br → Negacyclic ℤ d)
    (em0 em1 : Fin d → Fin ℓ_pf → Negacyclic ℤ d)
    (eb0 eb1 : Fin ℓ_pf → Negacyclic ℤ d)
    (hcbk : IsCircuitBootKey b_br b_pf s_in (castPoly S) cbk e_br0 e_br1 em0 em1 eb0 eb1)
    (he_br0 : ∀ i j r, |(e_br0 i j).coeffs r| ≤ B_br)
    (he_br1 : ∀ i j r, |(e_br1 i j).coeffs r| ≤ B_br)
    (hem0 : ∀ i j r, |(em0 i j).coeffs r| ≤ B_pf) (heb0 : ∀ j r, |(eb0 j).coeffs r| ≤ B_pf)
    (hem1 : ∀ i j r, |(em1 i j).coeffs r| ≤ B_pf) (heb1 : ∀ j r, |(eb1 j).coeffs r| ≤ B_pf)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) (castPoly S).coeffs ksk e_ksk)
    (heksk : ∀ l r, |e_ksk l r| ≤ B_ks)
    (hmargin_ex : ∀ j : Fin p,
      d * (4 * extractBitShiftBound p q B_in
        (pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks) j + q % 4) +
        q * (1 + BitString.weight s_in) < d * q)
    (hmargin_cb : d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
      q * (1 + BitString.weight s_in) < d * q)
    (table : Fin (2 ^ p) → ZMod q) (m : Fin (2 ^ p)) (outMsg : ZMod p_out)
    (htable : table m = ((outMsg.val * (q / p_out) : ℕ) : ZMod q))
    (hdec : 2 * p_out * wopPBSNoiseBound p n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf b_out ℓ_out
      b_ks ℓ_ks B_ks + 2 * (p_out - 1) * (q % p_out) < q)
    (ct : LWECiphertext n q) (e₀_in : ℤ)
    (hph : ct.phase (binarySecret q s_in) = ((m.val * (q / 2 ^ p) : ℕ) : ZMod q) + e₀_in)
    (he₀_in : |e₀_in| ≤ (B_in : ℤ)) :
    ZMod.modulusSwitch p_out
      ((wopPBS p b_br b_pf b_out ℓ_out b_ks cbk ksk table ct).phase (binarySecret q s_in)) =
      outMsg := by
  obtain ⟨e_out, hout_ph, hout_bd⟩ := wopPBS_correct p b_br b_pf b_out ℓ_out b_ks B_S B_br B_pf
    B_ks B_in hq_odd hq_br hq_pf hq_out hq_ks s_in S hS cbk e_br0 e_br1 em0 em1 eb0 eb1 hcbk
    he_br0 he_br1 hem0 heb0 hem1 heb1 ksk e_ksk hksk heksk hmargin_ex hmargin_cb table m ct e₀_in
    hph he₀_in
  rw [hout_ph, htable]
  have hcast : ((outMsg.val * (q / p_out) : ℕ) : ZMod q) + (e_out : ZMod q) =
      ((((q / p_out : ℕ) : ℤ) * (outMsg.val : ℤ) + e_out : ℤ) : ZMod q) := by
    simp only [Nat.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    ring
  rw [hcast, ZMod.modulusSwitch_scale_add_eq (B_M := p_out - 1) (M := (outMsg.val : ℤ))
    (by rw [abs_of_nonneg (Int.natCast_nonneg _)]; have := ZMod.val_lt outMsg; omega)
    hout_bd (by linarith)]
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val]

/-! ### 4. Joint-Satisfiability and Boundary Witnesses -/

-- Witness 1: Genuine `2 ^ p > 2 * d` instantiation of `wopPBS_decode_correct` at `d = 4, p = 4`
-- (`2 ^ 4 = 16 > 8 = 2 * d`), `p_out = 5, n = 1, b = 4, ℓ = 7, q = 2 ^ 28 - 15 = 268435441`
-- (`Odd q`, `q % 16 = 1`, `q % 5 = 1`), `B_in = B_br = B_ks = B_pf = B_S = 1`, `s_in = ![true]`,
-- `S = 1`, nonzero key errors, non-negacyclic `table : Fin 16 → ZMod q`, and `m = ⟨13, _⟩`
-- (binary `1101`, beyond `[0, 8)`).
private example :
    let q := 268435441
    let s_in : Fin 1 → Bool := ![true]
    let S : Negacyclic ℤ 4 := 1
    let e : Negacyclic ℤ 4 := Negacyclic.ofCoeffs fun _ => 1
    let cbk : CircuitBootKey 1 4 q 7 7 :=
      { bk := fun i => rgswEncrypt 4 (castPoly S) (if s_in i then 1 else 0) 0 0
          (fun _ => e) (fun _ => e)
        pfksMask :=
          { maskKeys := fun i => ⟨fun j =>
              ⟨0, (2 ^ (j.val * 4) : ZMod q) •
                ((castPoly (q := q) S).coeffs i • (-castPoly (q := q) S)) + castPoly e⟩⟩
            bodyKey := ⟨fun j =>
              ⟨0, (2 ^ (j.val * 4) : ZMod q) • (-castPoly (q := q) S) + castPoly e⟩⟩ }
        pfksBody :=
          { maskKeys := fun i => ⟨fun j =>
              ⟨0, (2 ^ (j.val * 4) : ZMod q) •
                ((castPoly (q := q) S).coeffs i • (1 : Negacyclic (ZMod q) 4)) + castPoly e⟩⟩
            bodyKey := ⟨fun j =>
              ⟨0, (2 ^ (j.val * 4) : ZMod q) • (1 : Negacyclic (ZMod q) 4) + castPoly e⟩⟩ } }
    let ksk : LWEKeySwitchKey 4 1 q 7 :=
      ⟨fun j r => ⟨![0], (2 ^ (r.val * 4) : ZMod q) * (castPoly (q := q) S).coeffs j + 1⟩⟩
    let table : Fin 16 → ZMod q := fun idx =>
      if idx.val = 13 then ((3 * (q / 5) : ℕ) : ZMod q) else 0
    let ct : LWECiphertext 1 q := ⟨![0], ((13 * (q / 16) : ℕ) : ZMod q) + 1⟩
    2 * 4 < 2 ^ 4 ∧ Odd q ∧ table 5 ≠ -table 13 ∧
      wopPBSNoiseBound 4 1 4 4 7 1 1 4 7 1 4 7 4 7 1 = 4586820 ∧
      ZMod.modulusSwitch 5
        ((wopPBS 4 4 4 4 7 4 cbk ksk table ct).phase (binarySecret q s_in)) = (3 : ZMod 5) := by
  intro q s_in S e cbk ksk table ct
  have he : ∀ r : Fin 4, |e.coeffs r| ≤ (1 : ℕ) := by intro r; simp [e]
  have hS : ∀ r : Fin 4, |S.coeffs r| ≤ (1 : ℕ) := by
    intro r; rw [Negacyclic.coeffs_one]; split_ifs <;> simp
  have hcbk : IsCircuitBootKey 4 4 s_in (castPoly S) cbk
      (fun _ _ => e) (fun _ _ => e) (fun _ _ => e) (fun _ _ => e)
      (fun _ => e) (fun _ => e) := by
    refine ⟨fun i => isRGSW_rgswEncrypt 4 (castPoly S) (if s_in i then 1 else 0) 0 0 _ _,
      ⟨fun i j => ?_, fun j => ?_⟩, ⟨fun i j => ?_, fun j => ?_⟩⟩ <;>
      simp [cbk, Ciphertext.phase]
  have hksk : IsLWEKeySwitchKey 4 (binarySecret q s_in) (castPoly S).coeffs ksk
      (fun _ _ => 1) := fun j r => by simp [ksk, LWECiphertext.phase]
  have hodd : Odd q := ⟨134217720, by decide⟩
  have hmex : ∀ j : Fin 4,
      4 * (4 * extractBitShiftBound 4 q 1 (pbsNoiseBound 1 4 4 7 1 4 7 1) j + q % 4) +
        q * (1 + BitString.weight s_in) < 4 * q := by decide
  have hmcb : 4 * (4 * pbsNoiseBound 1 4 4 7 1 4 7 1 + q % 4) +
      q * (1 + BitString.weight s_in) < 4 * q := by decide
  have hdec : 2 * 5 * wopPBSNoiseBound 4 1 4 4 7 1 1 4 7 1 4 7 4 7 1 +
      2 * (5 - 1) * (q % 5) < q := by decide
  have hres := wopPBS_decode_correct (p_out := 5) 4 4 4 4 7 4 1 1 1 1 1 hodd
    (by decide) (by decide) (by decide) (by decide) s_in S hS cbk _ _ _ _ _ _ hcbk
    (fun _ _ => he) (fun _ _ => he) (fun _ _ => he) (fun _ => he) (fun _ _ => he) (fun _ => he)
    ksk _ hksk (fun _ _ => by simp) hmex hmcb table ⟨13, by decide⟩ (3 : ZMod 5) (by decide) hdec
    ct 1 (by decide) (by decide)
  exact ⟨by decide, hodd, by decide, by decide, hres⟩

-- Witness 2: Boundary failure for `wopPBS_decode_correct` when `q` drops to the odd modulus
-- `q_bad = 2 * 5 * wopPBSNoiseBound - 1 = 45868199`: `Odd q_bad` holds, `hdec` fails, and the
-- error `e = wopPBSNoiseBound` rounds to `1 ≠ 0` under `ZMod.modulusSwitch 5`.
private example :
    let B := wopPBSNoiseBound 4 1 4 4 7 1 1 4 7 1 4 7 4 7 1
    let q_bad := 2 * 5 * B - 1
    Odd q_bad ∧
      ¬ (2 * 5 * B + 2 * (5 - 1) * (q_bad % 5) < q_bad) ∧
      ZMod.modulusSwitch 5 ((B : ℤ) : ZMod q_bad) = 1 :=
  ⟨⟨22934099, by decide⟩, by decide, by
    rw [ZMod.modulusSwitch_intCast (by decide), ZMod.round_scale_eq_div (by decide)]
    decide⟩

end Cslib.Crypto.RLWE.TFHE
