/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CMuxTree
public import CslibFrontier.Crypto.Computational.RLWE.TFHE
public import CslibFrontier.Init

import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.Nat.Radix.Digit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# TFHE Private Functional Key Switching and Circuit Bootstrapping

Formalizes LWE-to-RLWE private functional key switching (`PFKS`), circuit bootstrapping
(`LWE → RGSW`), and encrypted-selector CMux-tree lookups over `Negacyclic (ZMod q) d` on top of
`CslibFrontier.Crypto.Computational.RLWE.TFHE` and
`CslibFrontier.Crypto.Computational.RLWE.CMuxTree` (background:
[ChillottiGamaGeorgievaIzabachene2016], [GentrySahaiWaters2013]):

1. **LWE-to-RLWE private functional key switching** (`PrivFuncKSKey`, `IsPrivFuncKSK`,
   `privFuncKeySwitch`, `privFuncKSNoise`, `phase_privFuncKeySwitch`, `abs_privFuncKSNoise_le`):
   switches a scalar LWE ciphertext under `s_in : Fin n → ZMod q` to an RLWE ciphertext under
   `S : Negacyclic (ZMod q) d` encrypting `ct.phase s_in • outPoly`, with additive integer noise
   bounded by `(n + 1) * ℓ * (2 ^ b - 1) * B_pfks`.
2. **Constant-amplitude negacyclic sign LUT** (`constSignLUT`, `isNegacyclicLUT_constSignLUT`):
   maps `[0, d)` to `half` and `[d, 2 * d)` to `-half` in `ZMod (2 * d) → ZMod q`.
3. **Circuit bootstrapping (`LWE → RGSW`)** (`CircuitBootKey`, `IsCircuitBootKey`,
   `circuitBootstrap`, `circuitBootNoiseBound`, `isRGSW_circuitBootstrap`): converts an LWE
   encryption of a Boolean bit `bit` at quarter-modulus `±(q / 4)` into an `RGSWCiphertext`
   encrypting `if bit then 1 else 0` under `castPoly S` by running `ℓ_out` blind rotations (one
   per gadget digit) followed by sample extraction, `half`-shifting, and `PFKS`.
4. **Encrypted-selector CMux tree** (`circuitBootstrap_cmuxTree_correct`): feeds `k`
   circuit-bootstrapped LWE selectors directly into `RLWE.cmuxTree`, recovering the selected leaf
   phase up to additive noise at most
   `k * (2 * ℓ_out * d * (2 ^ b_out - 1) * circuitBootNoiseBound ...)`.

## Scope

All results are deterministic algebraic phase identities and worst-case base-`2 ^ b` gadget `ℓ_∞`
bounds over `Negacyclic (ZMod q) d`. `circuitBootstrap` uses the `2 ^ (j * b_out)` integer gadget
of `CslibFrontier.Crypto.Computational.RLWE.RGSW`, which requires `Odd q` so `2⁻¹` exists in
`ZMod q` (including at `j = 0`), and runs `ℓ_out` blind rotations (one per gadget digit,
switching directly from `sampleExtract`'s dimension-`d` LWE ciphertext via `PFKS` without an
intermediate `lweKeySwitch`). By contrast, `CslibFrontier.Crypto.Computational.RLWE.TFHE.Gates`
treats Boolean `±(q / 8)` gate bootstrapping returning LWE (where `signLUT` is the `half = q / 8`
specialization of `constSignLUT`), `TFHE.lweKeySwitch` switches `LWE → LWE`, and
`CslibFrontier.Crypto.Computational.RLWE.InspiRING.Pack` packs `d` LWE ciphertexts into one RLWE
ciphertext via two automorphism keys. No noise sampling, sub-Gaussian analysis, multi-value
single-blind-rotation sharing, circular security, or runtime claims are made.
No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.PrivFuncKSKey`, `Cslib.Crypto.RLWE.TFHE.IsPrivFuncKSK`,
  `Cslib.Crypto.RLWE.TFHE.privFuncKeySwitch`, `Cslib.Crypto.RLWE.TFHE.privFuncKSNoise`:
  private functional key-switching key, validity predicate, switching operation, and integer noise.
* `Cslib.Crypto.RLWE.TFHE.constSignLUT`: constant-amplitude negacyclic sign lookup table.
* `Cslib.Crypto.RLWE.TFHE.CircuitBootKey`, `Cslib.Crypto.RLWE.TFHE.IsCircuitBootKey`,
  `Cslib.Crypto.RLWE.TFHE.circuitBootstrap`, `Cslib.Crypto.RLWE.TFHE.circuitBootNoiseBound`:
  circuit-bootstrapping key bundle, validity predicate, `LWE → RGSW` conversion, and output `ℓ_∞`
  noise bound.

## Main results

* `Cslib.Crypto.RLWE.TFHE.phase_privFuncKeySwitch`,
  `Cslib.Crypto.RLWE.TFHE.abs_privFuncKSNoise_le`: exact `PFKS` phase identity and sharp `ℓ_∞`
  noise bound `≤ (n + 1) * ℓ * (2 ^ b - 1) * B_pfks`.
* `Cslib.Crypto.RLWE.TFHE.isNegacyclicLUT_constSignLUT`: negacyclicity of `constSignLUT`.
* `Cslib.Crypto.RLWE.TFHE.circuitBootstrap_modSwitch_lt_d`: quarter-modulus `lweModSwitch (2 * d)`
  sign preservation (`decide (μ.val < d) = bit`) under the modulus-switching margin.
* `Cslib.Crypto.RLWE.TFHE.isRGSW_circuitBootstrap`: end-to-end `IsRGSW` correctness and
  input-independent noise bound for `circuitBootstrap` under `Odd q` and the quarter-modulus
  modulus-switching margin.
* `Cslib.Crypto.RLWE.TFHE.circuitBootstrap_cmuxTree_correct`: end-to-end `cmuxTree` selection
  correctness driven by `k` LWE selector ciphertexts.

## References

Background references only.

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

/-! ### 1. LWE-to-RLWE Private Functional Key Switching (`PFKS`) -/

/-- A base-`2 ^ b` LWE-to-RLWE private functional key-switching key mapping a dimension-`n` scalar
LWE ciphertext under `s_in` to an RLWE ciphertext over `Negacyclic (ZMod q) d` under `S`. -/
@[ext]
structure PrivFuncKSKey (n d q ℓ : ℕ) where
  /-- Key-switching keys encrypting `s_in i • outPoly` under `S` for each `i : Fin n`. -/
  maskKeys : Fin n → KeySwitchKey d q ℓ
  /-- Key-switching key encrypting `outPoly` under `S`. -/
  bodyKey : KeySwitchKey d q ℓ

/-- Validity predicate for a base-`2 ^ b` private functional key-switching key mapping `s_in` to
`outPoly` under `S` with integer error polynomials `(e_m, e_b)`. -/
@[expose] def IsPrivFuncKSK {n d q ℓ : ℕ} (b : ℕ) (S : Negacyclic (ZMod q) d)
    (s_in : Fin n → ZMod q) (outPoly : Negacyclic (ZMod q) d)
    (ksk : PrivFuncKSKey n d q ℓ)
    (e_m : Fin n → Fin ℓ → Negacyclic ℤ d) (e_b : Fin ℓ → Negacyclic ℤ d) : Prop :=
  (∀ i : Fin n, IsKSK b S (s_in i • outPoly) (ksk.maskKeys i) (e_m i)) ∧
    IsKSK b S outPoly ksk.bodyKey e_b

/-- **LWE-to-RLWE private functional key switching (`privFuncKeySwitch`)**: decomposes `ct.body`
and each `ct.mask i` in base `2 ^ b` via `Cslib.Radix.digit` and forms the corresponding linear
combination of `ksk.bodyKey` minus `ksk.maskKeys`. -/
@[expose] def privFuncKeySwitch {n d q ℓ : ℕ} (b : ℕ)
    (ksk : PrivFuncKSKey n d q ℓ) (ct : LWECiphertext n q) : Ciphertext d q where
  mask :=
    (∑ j : Fin ℓ, (Radix.digit (2 ^ b) ct.body.val j.val : ZMod q) •
      (ksk.bodyKey.entries j).mask) -
    ∑ i : Fin n, ∑ j : Fin ℓ, (Radix.digit (2 ^ b) (ct.mask i).val j.val : ZMod q) •
      ((ksk.maskKeys i).entries j).mask
  body :=
    (∑ j : Fin ℓ, (Radix.digit (2 ^ b) ct.body.val j.val : ZMod q) •
      (ksk.bodyKey.entries j).body) -
    ∑ i : Fin n, ∑ j : Fin ℓ, (Radix.digit (2 ^ b) (ct.mask i).val j.val : ZMod q) •
      ((ksk.maskKeys i).entries j).body

/-- Exact integer `PFKS` noise polynomial in `Negacyclic ℤ d`. -/
@[expose] def privFuncKSNoise {n d q ℓ : ℕ} (b : ℕ) (ct : LWECiphertext n q)
    (e_m : Fin n → Fin ℓ → Negacyclic ℤ d) (e_b : Fin ℓ → Negacyclic ℤ d) :
    Negacyclic ℤ d :=
  (∑ j : Fin ℓ, (Radix.digit (2 ^ b) ct.body.val j.val : ℤ) • e_b j) -
    ∑ i : Fin n, ∑ j : Fin ℓ, (Radix.digit (2 ^ b) (ct.mask i).val j.val : ℤ) • e_m i j

/-- **Exact `PFKS` phase identity (`phase_privFuncKeySwitch`)**: under `q ≤ 2 ^ (ℓ * b)`,
`privFuncKeySwitch` maps `ct` to an RLWE encryption of `ct.phase s_in • outPoly` under `S` with
additive noise `castPoly (privFuncKSNoise b ct e_m e_b)`. -/
theorem phase_privFuncKeySwitch {n d q ℓ : ℕ} [NeZero q] (b : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → ZMod q) (outPoly : Negacyclic (ZMod q) d)
    (ksk : PrivFuncKSKey n d q ℓ) (e_m : Fin n → Fin ℓ → Negacyclic ℤ d)
    (e_b : Fin ℓ → Negacyclic ℤ d) (hksk : IsPrivFuncKSK b S s_in outPoly ksk e_m e_b)
    (ct : LWECiphertext n q) :
    (privFuncKeySwitch b ksk ct).phase S =
      ct.phase s_in • outPoly + castPoly (privFuncKSNoise b ct e_m e_b) := by
  unfold IsPrivFuncKSK IsKSK at hksk
  have hcast_smul (c : ℕ) (p : Negacyclic ℤ d) :
      (c : ZMod q) • castPoly (q := q) p = castPoly ((c : ℤ) • p) := by
    ext r
    simp only [Negacyclic.coeffs_smul, Pi.smul_apply, coeffs_mapPoly, Int.coe_castRingHom,
      smul_eq_mul, Int.cast_mul, Int.cast_natCast]
  have hbody :
      (∑ j : Fin ℓ, (Radix.digit (2 ^ b) ct.body.val j.val : ZMod q) •
        (ksk.bodyKey.entries j).phase S) =
      ct.body • outPoly +
        castPoly (∑ j : Fin ℓ, (Radix.digit (2 ^ b) ct.body.val j.val : ℤ) • e_b j) := by
    simp_rw [hksk.2, smul_add, Finset.sum_add_distrib, smul_smul]
    rw [← Finset.sum_smul]
    simp_rw [mul_comm (Radix.digit _ _ _ : ZMod q) (2 ^ (_ * b) : ZMod q),
      radix_recompose_zmod b ℓ hq, hcast_smul, ← map_sum]
  have hmask (i : Fin n) :
      (∑ j : Fin ℓ, (Radix.digit (2 ^ b) (ct.mask i).val j.val : ZMod q) •
        ((ksk.maskKeys i).entries j).phase S) =
      (ct.mask i * s_in i) • outPoly +
        castPoly (∑ j : Fin ℓ, (Radix.digit (2 ^ b) (ct.mask i).val j.val : ℤ) • e_m i j) := by
    simp_rw [hksk.1 i, smul_add, Finset.sum_add_distrib, smul_smul]
    rw [← Finset.sum_smul]
    simp_rw [← mul_assoc, ← Finset.sum_mul,
      mul_comm (Radix.digit _ _ _ : ZMod q) (2 ^ (_ * b) : ZMod q),
      radix_recompose_zmod b ℓ hq, hcast_smul, ← map_sum]
  have hphase : (privFuncKeySwitch b ksk ct).phase S =
      (∑ j : Fin ℓ, (Radix.digit (2 ^ b) ct.body.val j.val : ZMod q) •
        (ksk.bodyKey.entries j).phase S) -
      ∑ i : Fin n, ∑ j : Fin ℓ, (Radix.digit (2 ^ b) (ct.mask i).val j.val : ZMod q) •
        ((ksk.maskKeys i).entries j).phase S := by
    simp only [Ciphertext.phase, privFuncKeySwitch, sub_mul, Finset.sum_mul, smul_mul_assoc,
      smul_sub, Finset.sum_sub_distrib]
    abel
  rw [hphase, hbody]
  simp only [hmask, Finset.sum_add_distrib, ← Finset.sum_smul, LWECiphertext.phase, dotProduct,
    sub_smul, privFuncKSNoise, map_sub, map_sum]
  abel_nf

/-- **Sharp `PFKS` additive `ℓ_∞` noise bound (`abs_privFuncKSNoise_le`)**: whenever every key
error coefficient has magnitude at most `B_pfks`, every coefficient of `privFuncKSNoise` has
magnitude at most `(n + 1) * ℓ * (2 ^ b - 1) * B_pfks`. -/
theorem abs_privFuncKSNoise_le {n d q ℓ : ℕ} (b B_pfks : ℕ) (ct : LWECiphertext n q)
    (e_m : Fin n → Fin ℓ → Negacyclic ℤ d) (e_b : Fin ℓ → Negacyclic ℤ d)
    (hem : ∀ i j r, |(e_m i j).coeffs r| ≤ B_pfks)
    (heb : ∀ j r, |(e_b j).coeffs r| ≤ B_pfks) (r : Fin d) :
    |(privFuncKSNoise b ct e_m e_b).coeffs r| ≤
      ((n + 1) * ℓ * (2 ^ b - 1 : ℕ) * B_pfks : ℕ) := by
  have hterm (x : ZMod q) (e : Fin ℓ → Negacyclic ℤ d) (he : ∀ j r, |(e j).coeffs r| ≤ B_pfks) :
      |(∑ j : Fin ℓ, (Radix.digit (2 ^ b) x.val j.val : ℤ) • e j).coeffs r| ≤
        (ℓ * (2 ^ b - 1 : ℕ) * B_pfks : ℕ) := by
    simp only [Negacyclic.coeffs_sum, Finset.sum_apply, Negacyclic.coeffs_smul, Pi.smul_apply,
      smul_eq_mul]
    calc |∑ j : Fin ℓ, (Radix.digit (2 ^ b) x.val j.val : ℤ) * (e j).coeffs r|
        ≤ ∑ j : Fin ℓ, |(Radix.digit (2 ^ b) x.val j.val : ℤ) * (e j).coeffs r| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin ℓ, ((2 ^ b - 1 : ℕ) : ℤ) * (B_pfks : ℤ) :=
          Finset.sum_le_sum fun j _ => by
            rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
            exact mul_le_mul (Int.ofNat_le.mpr (Nat.le_sub_one_of_lt
              (Radix.digit_lt (Nat.two_pow_pos b) _ _))) (he j r) (abs_nonneg _)
              (Int.natCast_nonneg _)
      _ = _ := by simp [Nat.cast_mul, mul_assoc]
  rw [privFuncKSNoise, Negacyclic.coeffs_sub, Pi.sub_apply]
  refine (abs_sub _ _).trans ?_
  have hb := hterm ct.body e_b heb
  have hm : |(∑ i : Fin n, ∑ j : Fin ℓ,
      (Radix.digit (2 ^ b) (ct.mask i).val j.val : ℤ) • e_m i j).coeffs r| ≤
      (n * (ℓ * (2 ^ b - 1 : ℕ) * B_pfks) : ℕ) := by
    calc |(∑ i : Fin n, ∑ j : Fin ℓ,
            (Radix.digit (2 ^ b) (ct.mask i).val j.val : ℤ) • e_m i j).coeffs r|
        ≤ ∑ i : Fin n, |(∑ j : Fin ℓ,
            (Radix.digit (2 ^ b) (ct.mask i).val j.val : ℤ) • e_m i j).coeffs r| := by
          simpa only [Negacyclic.coeffs_sum, Finset.sum_apply] using
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, ((ℓ * (2 ^ b - 1 : ℕ) * B_pfks : ℕ) : ℤ) :=
          Finset.sum_le_sum fun i _ => hterm (ct.mask i) (e_m i) (hem i)
      _ = _ := by simp [Nat.cast_mul]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at hb hm ⊢
  linarith

/-! ### 2. Constant-Amplitude Negacyclic Sign LUT -/

/-- Constant-amplitude sign lookup table in `ZMod (2 * d) → ZMod q`: `half` on `[0, d)` and
`-half` on `[d, 2 * d)`. -/
@[expose] def constSignLUT (d q : ℕ) (half : ZMod q) : ZMod (2 * d) → ZMod q :=
  fun k => if k.val < d then half else -half

/-- `constSignLUT` is a negacyclic lookup table for any nonzero `d`. -/
theorem isNegacyclicLUT_constSignLUT {d q : ℕ} [NeZero d] (half : ZMod q) :
    IsNegacyclicLUT d q (constSignLUT d q half) := by
  intro k
  have hd : 0 < d := NeZero.pos d
  have : NeZero (2 * d) := ⟨by omega⟩
  have hk : k.val < 2 * d := ZMod.val_lt k
  have hadd : (k + (d : ZMod (2 * d))).val = if k.val < d then k.val + d else k.val - d := by
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : d < 2 * d)]
    split_ifs with h
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  unfold constSignLUT
  by_cases h : k.val < d
  · simp [h, hadd, show ¬ k.val + d < d by omega]
  · simp [h, hadd, show k.val - d < d by omega]

/-! ### 3. Circuit Bootstrapping (`LWE → RGSW`) -/

/-- Key bundle for circuit bootstrapping from dimension-`n` binary-secret LWE ciphertexts to
dimension-`d` base-`2 ^ b_out` RGSW ciphertexts under `S`. -/
@[ext]
structure CircuitBootKey (n d q ℓ_br ℓ_pf : ℕ) where
  /-- RGSW bootstrapping key encrypting the input binary LWE secret under `S`. -/
  bk : Fin n → RGSWCiphertext d q ℓ_br
  /-- Private functional key-switching key mapping `S.coeffs` to `-S`. -/
  pfksMask : PrivFuncKSKey d d q ℓ_pf
  /-- Private functional key-switching key mapping `S.coeffs` to `1`. -/
  pfksBody : PrivFuncKSKey d d q ℓ_pf

/-- Validity predicate for a circuit-bootstrapping key `cbk` under input binary secret `s_in` and
target RLWE secret `S`. -/
@[expose] def IsCircuitBootKey {n d q ℓ_br ℓ_pf : ℕ} (b_br b_pf : ℕ)
    (s_in : Fin n → Bool) (S : Negacyclic (ZMod q) d)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (e_br0 e_br1 : Fin n → Fin ℓ_br → Negacyclic ℤ d)
    (em0 em1 : Fin d → Fin ℓ_pf → Negacyclic ℤ d)
    (eb0 eb1 : Fin ℓ_pf → Negacyclic ℤ d) : Prop :=
  IsBootstrappingKey b_br S s_in cbk.bk e_br0 e_br1 ∧
    IsPrivFuncKSK b_pf S S.coeffs (-S) cbk.pfksMask em0 eb0 ∧
    IsPrivFuncKSK b_pf S S.coeffs 1 cbk.pfksBody em1 eb1

/-- **Circuit bootstrapping (`LWE → RGSW`)**: modulus-switches `ct` to `2 * d`, runs one blind
rotation and sample extraction per output gadget digit `j : Fin ℓ_out` using
`constSignLUT d q (2⁻¹ * 2 ^ (j * b_out))`, shifts the body by the same `half`, and switches each
extracted scalar LWE ciphertext to the `maskPart` (`-S`) and `bodyPart` (`1`) rows of an
`RGSWCiphertext`. -/
@[expose] def circuitBootstrap {n d q ℓ_br ℓ_pf : ℕ} [NeZero d]
    (b_br b_pf b_out ℓ_out : ℕ) (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (ct : LWECiphertext n q) : RGSWCiphertext d q ℓ_out :=
  let ct' := lweModSwitch (2 * d) ct
  let row (j : Fin ℓ_out) : LWECiphertext d q :=
    let half : ZMod q := (2 : ZMod q)⁻¹ * (2 ^ (j.val * b_out) : ZMod q)
    let lwe := sampleExtract (blindRotate b_br cbk.bk ct'.mask ct'.body
      (testPoly (constSignLUT d q half)))
    ⟨lwe.mask, lwe.body + half⟩
  { maskPart := fun j => privFuncKeySwitch b_pf cbk.pfksMask (row j)
    bodyPart := fun j => privFuncKeySwitch b_pf cbk.pfksBody (row j) }

/-- Input-independent worst-case `ℓ_∞` noise bound for each RGSW row produced by
`circuitBootstrap`. -/
@[expose] def circuitBootNoiseBound (n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf : ℕ) : ℕ :=
  n * (2 * ℓ_br * d * (2 ^ b_br - 1) * B_br) * max 1 B_S +
    (d + 1) * ℓ_pf * (2 ^ b_pf - 1) * B_pf

/-- **Quarter-modulus `lweModSwitch` sign preservation**: if `ct` encrypts `bit` at `±(q / 4)`
with additive integer noise `|v| ≤ B_in` satisfying
`d * (4 * B_in + q % 4) + q * (1 + BitString.weight s_in) < d * q`, then modulus-switching `ct`
to `2 * d` yields a phase `μ : ZMod (2 * d)` with `decide (μ.val < d) = bit`. -/
theorem circuitBootstrap_modSwitch_lt_d {n d q B_in : ℕ} [NeZero d]
    (hq : 0 < q) (s_in : Fin n → Bool) (ct : LWECiphertext n q) (bit : Bool) (v : ℤ)
    (hct : ct.phase (binarySecret q s_in) =
      (if bit then ((q / 4 : ℕ) : ZMod q) else -((q / 4 : ℕ) : ZMod q)) + (v : ZMod q))
    (hv : |v| ≤ (B_in : ℤ))
    (hmargin : d * (4 * B_in + q % 4) + q * (1 + BitString.weight s_in) < d * q) :
    ∃ μ : ZMod (2 * d),
      (lweModSwitch (2 * d) ct).phase (binarySecret (2 * d) s_in) = μ ∧
      decide (μ.val < d) = bit := by
  have hd : 0 < d := NeZero.pos d
  have : NeZero (2 * d) := ⟨by omega⟩
  let sign : ℤ := if bit then 1 else -1
  let μ_q : ℤ := sign * (q / 4 : ℕ) + v
  have hcast : ct.phase (binarySecret q s_in) = (μ_q : ZMod q) := by
    rw [hct]
    cases bit <;> simp only [sign, μ_q, Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul,
      Int.cast_add, Int.cast_neg, Int.cast_natCast]
  obtain ⟨μ_ms, hms_ph, hms_bd⟩ :=
    phase_lweModSwitch_error_le hq (Nat.mul_pos two_pos hd) s_in ct μ_q hcast
  have hZ : |2 * (q : ℤ) * μ_ms - 4 * (d : ℤ) * μ_q| ≤ (q : ℤ) * (1 + BitString.weight s_in) := by
    have hq0 : (q : ℚ) ≠ 0 := by positivity
    have hq2 : (0 : ℚ) < 2 * q := by positivity
    obtain ⟨hlo, hhi⟩ := abs_le.mp hms_bd
    have h1 := mul_le_mul_of_nonneg_left hlo hq2.le
    have h2 := mul_le_mul_of_nonneg_left hhi hq2.le
    have hkey : (2 * (q : ℚ)) * ((μ_ms : ℚ) - ((2 * d : ℕ) : ℚ) / q * μ_q) =
        ((2 * (q : ℤ) * μ_ms - 4 * (d : ℤ) * μ_q : ℤ) : ℚ) := by
      field_simp
      push_cast
      ring
    rw [hkey] at h1 h2
    have hZ_q : -(((q : ℤ) * (1 + BitString.weight s_in) : ℤ) : ℚ) ≤
          ((2 * (q : ℤ) * μ_ms - 4 * (d : ℤ) * μ_q : ℤ) : ℚ) ∧
        ((2 * (q : ℤ) * μ_ms - 4 * (d : ℤ) * μ_q : ℤ) : ℚ) ≤
          (((q : ℤ) * (1 + BitString.weight s_in) : ℤ) : ℚ) := by
      push_cast at h1 h2 ⊢
      constructor
      · linarith
      · linarith
    exact_mod_cast abs_le.mpr hZ_q
  have hlt_d : |2 * μ_ms - sign * d| < d := by
    have hq4 : (q : ℤ) = 4 * (q / 4 : ℕ) + (q % 4 : ℕ) := by
      exact_mod_cast (Nat.div_add_mod q 4).symm
    have hmZ : (d : ℤ) * (4 * B_in + (q % 4 : ℕ)) + q * (1 + BitString.weight s_in) < d * q := by
      exact_mod_cast hmargin
    obtain ⟨hzl, hzr⟩ := abs_le.mp hZ
    obtain ⟨hvl, hvr⟩ := abs_le.mp hv
    refine abs_lt.mpr ⟨?_, ?_⟩ <;> cases bit <;>
      simp only [sign, μ_q, Bool.false_eq_true, ↓reduceIte] at hzl hzr ⊢ <;> nlinarith
  refine ⟨(μ_ms : ZMod (2 * d)), hms_ph, ?_⟩
  obtain ⟨hl, hr⟩ := abs_lt.mp hlt_d
  cases bit
  · simp only [sign, Bool.false_eq_true, ↓reduceIte] at hl hr
    have hval : (((μ_ms : ZMod (2 * d)).val : ℕ) : ℤ) = μ_ms + 2 * d := by
      have hmod : μ_ms % ((2 * d : ℕ) : ℤ) =
          (μ_ms + ((2 * d : ℕ) : ℤ)) % ((2 * d : ℕ) : ℤ) := by simp
      rw [ZMod.val_intCast, hmod, Int.emod_eq_of_lt (by omega) (by omega)]
      push_cast
      ring
    simp [show ¬ (μ_ms : ZMod (2 * d)).val < d by omega]
  · simp only [sign, ↓reduceIte] at hl hr
    have hval : (((μ_ms : ZMod (2 * d)).val : ℕ) : ℤ) = μ_ms := by
      rw [ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by omega)]
    simp [show (μ_ms : ZMod (2 * d)).val < d by omega]

/-- **Circuit bootstrapping correctness (`isRGSW_circuitBootstrap`)**: under `[NeZero d]`,
`Odd q`, gadget coverage `q ≤ 2 ^ (ℓ_br * b_br)` and `q ≤ 2 ^ (ℓ_pf * b_pf)`, bounded
key-bundle errors, and the quarter-modulus modulus-switching margin, `circuitBootstrap` produces a
valid base-`2 ^ b_out` `RGSWCiphertext` encrypting `if bit then 1 else 0` under `castPoly S` with
every output error coefficient of magnitude at most `circuitBootNoiseBound`. -/
theorem isRGSW_circuitBootstrap {n d q ℓ_br ℓ_pf : ℕ} [NeZero d]
    (b_br b_pf b_out ℓ_out B_S B_br B_pf B_in : ℕ) (hq_odd : Odd q)
    (hq_br : q ≤ 2 ^ (ℓ_br * b_br)) (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf))
    (s_in : Fin n → Bool) (S : Negacyclic ℤ d) (hS : ∀ r : Fin d, |S.coeffs r| ≤ B_S)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (e_br0 e_br1 : Fin n → Fin ℓ_br → Negacyclic ℤ d)
    (em0 em1 : Fin d → Fin ℓ_pf → Negacyclic ℤ d)
    (eb0 eb1 : Fin ℓ_pf → Negacyclic ℤ d)
    (hcbk : IsCircuitBootKey b_br b_pf s_in (castPoly S) cbk e_br0 e_br1 em0 em1 eb0 eb1)
    (he_br0 : ∀ k j r, |(e_br0 k j).coeffs r| ≤ B_br)
    (he_br1 : ∀ k j r, |(e_br1 k j).coeffs r| ≤ B_br)
    (hem0 : ∀ i j r, |(em0 i j).coeffs r| ≤ B_pf) (heb0 : ∀ j r, |(eb0 j).coeffs r| ≤ B_pf)
    (hem1 : ∀ i j r, |(em1 i j).coeffs r| ≤ B_pf) (heb1 : ∀ j r, |(eb1 j).coeffs r| ≤ B_pf)
    (ct : LWECiphertext n q) (bit : Bool) (v : ℤ)
    (hct : ct.phase (binarySecret q s_in) =
      (if bit then ((q / 4 : ℕ) : ZMod q) else -((q / 4 : ℕ) : ZMod q)) + (v : ZMod q))
    (hv : |v| ≤ B_in)
    (hmargin : d * (4 * B_in + q % 4) + q * (1 + BitString.weight s_in) < d * q) :
    ∃ e₀ e₁ : Fin ℓ_out → Negacyclic ℤ d,
      IsRGSW b_out (castPoly S) (if bit then 1 else 0)
        (circuitBootstrap b_br b_pf b_out ℓ_out cbk ct) e₀ e₁ ∧
      (∀ j r, |(e₀ j).coeffs r| ≤
        circuitBootNoiseBound n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf) ∧
      (∀ j r, |(e₁ j).coeffs r| ≤
        circuitBootNoiseBound n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf) := by
  have : NeZero q := ⟨hq_odd.pos.ne'⟩
  obtain ⟨μ, hμ_ph, hμ_lt⟩ :=
    circuitBootstrap_modSwitch_lt_d hq_odd.pos s_in ct bit v hct hv hmargin
  let ct' := lweModSwitch (2 * d) ct
  let half (j : Fin ℓ_out) : ZMod q := (2 : ZMod q)⁻¹ * (2 ^ (j.val * b_out) : ZMod q)
  let row (j : Fin ℓ_out) : LWECiphertext d q :=
    let lwe := sampleExtract
      (blindRotate b_br cbk.bk ct'.mask ct'.body (testPoly (constSignLUT d q (half j))))
    ⟨lwe.mask, lwe.body + half j⟩
  have hrow_ex (j : Fin ℓ_out) : ∃ e_br : Negacyclic ℤ d,
      (row j).phase (castPoly S).coeffs =
        (if bit then (2 ^ (j.val * b_out) : ZMod q) else 0) + (e_br.coeffs 0 : ZMod q) ∧
      |e_br.coeffs 0| ≤ (n * (2 * ℓ_br * d * (2 ^ b_br - 1 : ℕ) * B_br) : ℕ) := by
    obtain ⟨e_br, hbr_ph, hbr_bd⟩ := phase_blindRotate_testPoly_coeff0 b_br B_br hq_br (castPoly S)
      s_in cbk.bk e_br0 e_br1 hcbk.1 he_br0 he_br1 ct'.mask ct'.body
      (constSignLUT d q (half j)) (isNegacyclicLUT_constSignLUT (half j))
    refine ⟨e_br, ?_, hbr_bd 0⟩
    have hse := phase_sampleExtract (castPoly S)
      (blindRotate b_br cbk.bk ct'.mask ct'.body (testPoly (constSignLUT d q (half j))))
    rw [hbr_ph, ← LWECiphertext.phase, hμ_ph, coeffs_mapPoly, Int.coe_castRingHom] at hse
    have hlut : constSignLUT d q (half j) μ + half j =
        if bit then (2 ^ (j.val * b_out) : ZMod q) else 0 := by
      cases bit
      · simp [constSignLUT, show ¬ μ.val < d by simpa using hμ_lt]
      · simp only [constSignLUT, show μ.val < d by simpa using hμ_lt, ↓reduceIte, half]
        linear_combination (2 ^ (j.val * b_out) : ZMod q) *
          ZMod.coe_mul_inv_eq_one 2 (Nat.coprime_two_left.mpr hq_odd)
    simp only [row, LWECiphertext.phase] at hse ⊢
    linear_combination hse + hlut
  choose e_br he_br_ph he_br_bd using hrow_ex
  have hbd (j : Fin ℓ_out) (P : Negacyclic ℤ d) (hP : ∀ r, |P.coeffs r| ≤ (max 1 B_S : ℕ))
      (em : Fin d → Fin ℓ_pf → Negacyclic ℤ d) (eb : Fin ℓ_pf → Negacyclic ℤ d)
      (hem : ∀ i j r, |(em i j).coeffs r| ≤ B_pf) (heb : ∀ j r, |(eb j).coeffs r| ≤ B_pf)
      (r : Fin d) :
      |((e_br j).coeffs 0 • P + privFuncKSNoise b_pf (row j) em eb).coeffs r| ≤
        circuitBootNoiseBound n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf := by
    have h1 := abs_privFuncKSNoise_le b_pf B_pf (row j) em eb hem heb r
    have h2' := abs_mul ((e_br j).coeffs 0) (P.coeffs r) ▸
      mul_le_mul (he_br_bd j) (hP r) (abs_nonneg _) (Int.natCast_nonneg _)
    simp only [Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_smul, Pi.smul_apply,
      smul_eq_mul, circuitBootNoiseBound, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h1 h2' ⊢
    linarith [abs_add_le ((e_br j).coeffs 0 * P.coeffs r)
      ((privFuncKSNoise b_pf (row j) em eb).coeffs r)]
  refine ⟨fun j => (e_br j).coeffs 0 • (-S) + privFuncKSNoise b_pf (row j) em0 eb0,
    fun j => (e_br j).coeffs 0 • 1 + privFuncKSNoise b_pf (row j) em1 eb1, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro j
    change (privFuncKeySwitch b_pf cbk.pfksMask (row j)).phase (castPoly S) = _
    rw [phase_privFuncKeySwitch b_pf hq_pf _ _ _ cbk.pfksMask em0 eb0 hcbk.2.1 (row j),
      he_br_ph j, add_smul, map_add, mapPoly_smul, Int.coe_castRingHom, map_neg]
    cases bit <;> simp [add_assoc]
  · intro j
    change (privFuncKeySwitch b_pf cbk.pfksBody (row j)).phase (castPoly S) = _
    rw [phase_privFuncKeySwitch b_pf hq_pf _ _ _ cbk.pfksBody em1 eb1 hcbk.2.2 (row j),
      he_br_ph j, add_smul, map_add, mapPoly_smul, Int.coe_castRingHom, map_one]
    cases bit <;> simp [add_assoc]
  · exact fun j r => hbd j (-S) (fun r => by
      simpa using (hS r).trans (Int.ofNat_le.mpr (le_max_right 1 B_S))) em0 eb0 hem0 heb0 r
  · exact fun j r => hbd j 1 (fun r => by
      by_cases hr : r.val = 0 <;> simp [Negacyclic.coeffs_one, hr]) em1 eb1 hem1 heb1 r

/-! ### 4. End-to-End Wiring into `RLWE.cmuxTree` -/

/-- **Encrypted-selector CMux tree (`circuitBootstrap_cmuxTree_correct`)**: converting `k` LWE
selector ciphertexts `sels : Fin k → LWECiphertext n q` (encrypting `bits : Fin k → Bool` under the
quarter-modulus margin) via `circuitBootstrap` and feeding them into `RLWE.cmuxTree` recovers
the phase of the selected leaf `leaves (BitString.equivFin k bits)` up to additive integer noise
at most `k * (2 * ℓ_out * d * (2 ^ b_out - 1) * circuitBootNoiseBound ...)`. -/
theorem circuitBootstrap_cmuxTree_correct {n d q ℓ_br ℓ_pf k : ℕ} [NeZero d]
    (b_br b_pf b_out ℓ_out B_S B_br B_pf B_in : ℕ) (hq_odd : Odd q)
    (hq_br : q ≤ 2 ^ (ℓ_br * b_br)) (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf))
    (hq_out : q ≤ 2 ^ (ℓ_out * b_out))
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
    (sels : Fin k → LWECiphertext n q) (bits : BitString k) (v : Fin k → ℤ)
    (hsels : ∀ lvl : Fin k, (sels lvl).phase (binarySecret q s_in) =
      (if bits lvl then ((q / 4 : ℕ) : ZMod q) else -((q / 4 : ℕ) : ZMod q)) + (v lvl : ZMod q))
    (hv : ∀ lvl : Fin k, |v lvl| ≤ B_in)
    (hmargin : d * (4 * B_in + q % 4) + q * (1 + BitString.weight s_in) < d * q)
    (leaves : Fin (2 ^ k) → Ciphertext d q) :
    ∃ e_tree : Negacyclic ℤ d,
      (cmuxTree b_out ℓ_out k
        (fun i => circuitBootstrap b_br b_pf b_out ℓ_out cbk (sels i)) leaves).phase
        (castPoly S) =
        (leaves (BitString.equivFin k bits)).phase (castPoly S) + castPoly e_tree ∧
      ∀ i : Fin d,
        |e_tree.coeffs i| ≤ k * (2 * ℓ_out * d * (2 ^ b_out - 1 : ℕ) *
          circuitBootNoiseBound n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf) := by
  have : NeZero q := ⟨hq_odd.pos.ne'⟩
  have hboot (lvl : Fin k) := isRGSW_circuitBootstrap b_br b_pf b_out ℓ_out B_S B_br B_pf B_in
    hq_odd hq_br hq_pf s_in S hS cbk e_br0 e_br1 em0 em1 eb0 eb1 hcbk he_br0 he_br1
    hem0 heb0 hem1 heb1 (sels lvl) (bits lvl) (v lvl) (hsels lvl) (hv lvl) hmargin
  choose e₀ e₁ hrgsw he₀ he₁ using hboot
  exact cmuxTree_correct_and_noise_le b_out ℓ_out
    (circuitBootNoiseBound n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf) k hq_out (castPoly S)
    (BitString.equivFin k bits)
    (fun i => circuitBootstrap b_br b_pf b_out ℓ_out cbk (sels i)) e₀ e₁
    (fun lvl => by simpa only [BitString.testBit_equivFin] using hrgsw lvl) he₀ he₁ leaves

/-! ### 5. Boundary and Joint-Satisfiability Witnesses -/

-- Witness 1: Independent `decide` evaluation of `privFuncKeySwitch` at small nonzero parameters
-- (`n = 1, d = 2, q = 13, b = 2, ℓ = 2`, nonzero `s_in`, `S`, `outPoly`, `ct`, masks, and errors).
private example :
    let S : Negacyclic (ZMod 13) 2 := Negacyclic.ofCoeffs ![2, 5]
    let s_in : Fin 1 → ZMod 13 := ![3]
    let outPoly : Negacyclic (ZMod 13) 2 := Negacyclic.ofCoeffs ![4, 7]
    let e_m : Fin 1 → Fin 2 → Negacyclic ℤ 2 :=
      fun _ j => Negacyclic.ofCoeffs ![1, (j.val : ℤ) - 1]
    let e_b : Fin 2 → Negacyclic ℤ 2 :=
      fun j => Negacyclic.ofCoeffs ![if j.val = 0 then 1 else -1, -1]
    let ksk : PrivFuncKSKey 1 2 13 2 :=
      { maskKeys := fun i => ⟨fun j =>
          let a : Negacyclic (ZMod 13) 2 := Negacyclic.ofCoeffs ![3, 1 + j.val]
          ⟨a, a * S + (2 ^ (j.val * 2) : ZMod 13) • (s_in i • outPoly) + castPoly (e_m i j)⟩⟩
        bodyKey := ⟨fun j =>
          let a : Negacyclic (ZMod 13) 2 := Negacyclic.ofCoeffs ![5, 2 + j.val]
          ⟨a, a * S + (2 ^ (j.val * 2) : ZMod 13) • outPoly + castPoly (e_b j)⟩⟩ }
    let ct : LWECiphertext 1 13 := ⟨![11], 9⟩
    (privFuncKeySwitch 2 ksk ct).phase S =
      ct.phase s_in • outPoly + castPoly (privFuncKSNoise 2 ct e_m e_b) ∧
      ∀ r : Fin 2, |(privFuncKSNoise 2 ct e_m e_b).coeffs r| ≤
        ((1 + 1) * 2 * (2 ^ 2 - 1) * 1 : ℕ) := by
  decide

-- Witness 2: Non-collapsed joint-satisfiability instantiation (not an independent evaluation) of
-- `isRGSW_circuitBootstrap` and `circuitBootstrap_cmuxTree_correct` at
-- `n = 1, d = 4, q = 257, B_in = 1, b = 4, ℓ = 3, k = 2`, `s_in = ![true]`, `S = 1`, `B_S = 1`,
-- `B_br = B_pf = 1`, `bits = ![true, false]`, with nonzero key errors and nonzero noise bound
-- `circuitBootNoiseBound = 585`.
private example :
    let s_in : Fin 1 → Bool := ![true]
    let S : Negacyclic ℤ 4 := 1
    let e : Negacyclic ℤ 4 := Negacyclic.ofCoeffs fun _ => 1
    let cbk : CircuitBootKey 1 4 257 3 3 :=
      { bk := fun i => rgswEncrypt 4 (castPoly S) (if s_in i then 1 else 0) 0 0
          (fun _ => e) (fun _ => e)
        pfksMask :=
          { maskKeys := fun i => ⟨fun j =>
              ⟨0, (2 ^ (j.val * 4) : ZMod 257) •
                ((castPoly (q := 257) S).coeffs i • (-castPoly (q := 257) S)) + castPoly e⟩⟩
            bodyKey := ⟨fun j =>
              ⟨0, (2 ^ (j.val * 4) : ZMod 257) • (-castPoly (q := 257) S) + castPoly e⟩⟩ }
        pfksBody :=
          { maskKeys := fun i => ⟨fun j =>
              ⟨0, (2 ^ (j.val * 4) : ZMod 257) •
                ((castPoly (q := 257) S).coeffs i • (1 : Negacyclic (ZMod 257) 4)) + castPoly e⟩⟩
            bodyKey := ⟨fun j =>
              ⟨0, (2 ^ (j.val * 4) : ZMod 257) • (1 : Negacyclic (ZMod 257) 4) +
                castPoly e⟩⟩ } }
    let sels : Fin 2 → LWECiphertext 1 257 :=
      ![⟨![0], ((257 / 4 : ℕ) : ZMod 257) + 1⟩, ⟨![0], -((257 / 4 : ℕ) : ZMod 257) - 1⟩]
    let leaves : Fin 4 → Ciphertext 4 257 := fun idx => ⟨0, (idx.val : ZMod 257) • 1⟩
    4 * (4 * 1 + 257 % 4) + 257 * (1 + BitString.weight s_in) < 4 * 257 ∧
      circuitBootNoiseBound 1 4 4 3 1 1 4 3 1 = 585 ∧
      (∃ e₀ e₁ : Fin 3 → Negacyclic ℤ 4,
        IsRGSW 4 (castPoly S) 1 (circuitBootstrap 4 4 4 3 cbk (sels 0)) e₀ e₁) ∧
      (∃ e_tree : Negacyclic ℤ 4,
        (cmuxTree 4 3 2 (fun i => circuitBootstrap 4 4 4 3 cbk (sels i)) leaves).phase
          (castPoly S) =
          (leaves (BitString.equivFin 2 ![true, false])).phase (castPoly S) + castPoly e_tree ∧
        ∀ i : Fin 4, |e_tree.coeffs i| ≤ 2 * (2 * 3 * 4 * (2 ^ 4 - 1) * 585)) := by
  intro s_in S e cbk sels leaves
  have he : ∀ r : Fin 4, |e.coeffs r| ≤ (1 : ℕ) := by intro r; simp [e]
  have hS : ∀ r : Fin 4, |S.coeffs r| ≤ (1 : ℕ) := by
    intro r; rw [Negacyclic.coeffs_one]; split_ifs <;> simp
  have hcbk : IsCircuitBootKey 4 4 s_in (castPoly S) cbk
      (fun _ _ => e) (fun _ _ => e) (fun _ _ => e) (fun _ _ => e)
      (fun _ => e) (fun _ => e) := by
    refine ⟨fun i => isRGSW_rgswEncrypt 4 (castPoly S) (if s_in i then 1 else 0) 0 0 _ _,
      ⟨fun i j => ?_, fun j => ?_⟩, ⟨fun i j => ?_, fun j => ?_⟩⟩ <;>
      simp [cbk, Ciphertext.phase]
  have hm : 4 * (4 * 1 + 257 % 4) + 257 * (1 + BitString.weight s_in) < 4 * 257 := by decide
  have hnb : circuitBootNoiseBound 1 4 4 3 1 1 4 3 1 = 585 := by decide
  have hs0 : (sels 0).phase (binarySecret 257 s_in) =
      (if true then ((257 / 4 : ℕ) : ZMod 257) else -((257 / 4 : ℕ) : ZMod 257)) +
        ((1 : ℤ) : ZMod 257) := by decide
  have hsels : ∀ lvl : Fin 2, (sels lvl).phase (binarySecret 257 s_in) =
      (if (![true, false] : BitString 2) lvl then ((257 / 4 : ℕ) : ZMod 257)
        else -((257 / 4 : ℕ) : ZMod 257)) +
        ((![(1 : ℤ), -1] lvl : ℤ) : ZMod 257) := fun lvl => by
    fin_cases lvl <;> decide
  have hv : ∀ lvl : Fin 2, |(![(1 : ℤ), -1] lvl)| ≤ (1 : ℕ) := fun lvl => by
    fin_cases lvl <;> decide
  obtain ⟨e₀, e₁, hrgsw, -, -⟩ := isRGSW_circuitBootstrap 4 4 4 3 1 1 1 1 (by decide)
    (by decide) (by decide) s_in S hS cbk _ _ _ _ _ _ hcbk (fun _ _ => he) (fun _ _ => he)
    (fun _ _ => he) (fun _ => he) (fun _ _ => he) (fun _ => he) (sels 0) true 1 hs0
    (by decide) hm
  obtain ⟨e_tree, hph, hbd⟩ := circuitBootstrap_cmuxTree_correct 4 4 4 3 1 1 1 1 (by decide)
    (by decide) (by decide) (by decide) s_in S hS cbk _ _ _ _ _ _ hcbk (fun _ _ => he)
    (fun _ _ => he) (fun _ _ => he) (fun _ => he) (fun _ _ => he) (fun _ => he) sels
    ![true, false] ![1, -1] hsels hv hm leaves
  exact ⟨hm, hnb, ⟨e₀, e₁, hrgsw⟩, ⟨e_tree, hph, by simpa [hnb] using hbd⟩⟩

-- Witness 3: Negative and boundary witnesses:
-- (a) `Odd q` is necessary for `2 * h = 1` in `ZMod q`;
-- (b) when the modulus-switching margin is violated (`d = 2, q = 257, s_in = ![false], bit = true`,
-- `v = 65`), `constSignLUT` evaluates to `-half` on the mod-switched phase.
private example :
    (¬ ∃ h : ZMod 2, 2 * h = 1) ∧
    (¬ 2 * (4 * 65 + 257 % 4) + 257 * (1 + BitString.weight ![false]) < 2 * 257) ∧
    constSignLUT 2 257 (1 : ZMod 257)
      ((lweModSwitch 4 (⟨![0], ((257 / 4 : ℕ) : ZMod 257) + (65 : ℤ)⟩ :
        LWECiphertext 1 257)).phase (binarySecret 4 ![false])) = -(1 : ZMod 257) := by
  simp only [LWECiphertext.phase, lweModSwitch_body, lweModSwitch_mask, binarySecret, dotProduct,
    Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero, Bool.toNat_false, Nat.cast_zero,
    mul_zero, sub_zero]
  rw [show (((257 / 4 : ℕ) : ZMod 257) + (65 : ℤ)) = ((129 : ℤ) : ZMod 257) by decide,
    ZMod.modulusSwitch_intCast (by decide) 129, ZMod.round_scale_eq_div (by decide)]
  decide

end Cslib.Crypto.RLWE.TFHE
