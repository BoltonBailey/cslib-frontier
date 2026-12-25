/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Signed
public import CslibFrontier.Crypto.Computational.RLWE.TFHE
public import CslibFrontier.Init

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Signed and Approximate-Gadget RGSW External Product and TFHE PBS

Extends the centered (signed) and approximate base-`2^b` gadget decomposition layer of
`CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Signed` to RGSW external products, homomorphic
CMux gates, `n`-step blind rotation, and TFHE programmable bootstrapping over
`Negacyclic (ZMod q) d` (background: [BrakerskiGentryVaikuntanathan2014],
[ChillottiGamaGeorgievaIzabachene2016], [GentrySahaiWaters2013], [MicciancioPeikert2012]):

1. **Exact and approximate signed RGSW external product and CMux (`approxSignedRGSWExtProd`,
   `approxSignedRGSWCMux`, `approxSignedRGSWExtProd_shift_zero`,
   `phase_signedRGSWExtProd_noise_le`, `phase_approxSignedRGSWExtProd_noise_le`,
   `phase_approxSignedRGSWCMux_bool`):** applies `keySwitchApproxSigned b ℓ shift` to both RGSW
   halves (`maskPart` and `bodyPart`), replacing the unsigned digit factor `2 ^ b - 1` by the
   balanced signed factor `2 ^ b / 2` (`2 ^ (b - 1)` for `1 ≤ b`). Dropping the lowest `shift` bits
   adds an explicit centered truncation error bounded by
   `d * (2 ^ shift / 2) * (d * B_m * B_S + B_m)` for general bounded integer messages and sharpened
   to `(d * B_S + 1) * (2 ^ shift / 2)` for Boolean CMux gates. At `shift = 0`,
   `approxSignedRGSWExtProd` reduces identically to exact `keySwitchSigned`, its truncation term
   vanishes (`2 ^ 0 / 2 = 0`), and `phase_signedRGSWExtProd_noise_le` handles arbitrary moduli `q`
   (including prime moduli via `signedPolyDecomp_recompose_of_range`).
2. **Approximate-signed blind rotation and TFHE PBS (`IsApproxSignedBootKey`,
   `approxSignedBlindRotate`, `approxSignedPBS`, `approxSignedPBSNoiseBound`,
   `phase_approxSignedBlindRotate`, `approxSignedPBS_correct`, `approxSignedPBS_decode_correct`):**
   composes `approxSignedRGSWCMux` via `blindRotateAccWith`, `sampleExtract`, `lweModSwitch`, and
   `lweKeySwitch`, proving wrapped modulo-`2 * d` correctness and `ZMod.modulusSwitch p` decoding
   under `approxSignedPBSNoiseBound`.
3. **Sharp exact-signed vs unsigned noise comparison
   (`approxSignedPBSNoiseBound_zero_lt_pbsNoiseBound_iff`):** at `shift = 0`,
   `approxSignedPBSNoiseBound` is strictly smaller than unsigned `pbsNoiseBound` if and only if
   `2 ≤ b_g`, `0 < n`, `0 < d`, `0 < ℓ`, and `0 < B_rgsw` (equal at `b_g ≤ 1`, approaching half the
   blind-rotation noise as `b_g` grows).

## Scope

All eight public definitions (`approxSignedRGSWExtProd`, `approxSignedRGSWExtProdImpl`,
`approxSignedRGSWCMux`, `IsApproxSignedBootKey`, `approxSignedBlindRotate`,
`approxSignedBlindRotateImpl`, `approxSignedPBS`, `approxSignedPBSNoiseBound`) are `100%`
computable (`0` `noncomputable` definitions); the six specification definitions are `@[expose]`,
while `approxSignedRGSWExtProdImpl` and `approxSignedBlindRotateImpl` provide `Vector`-materialized
`@[csimp]` compiler replacements that tabulate ciphertext polynomials, signed gadget digits, and
RGSW entries into flat `Vector (ZMod q) d` buffers once per step to prevent exponential closure
blowup across `n` blind-rotation rounds. `approxSignedPBS` shares
`let ct' := lweModSwitch (2 * d) ct` once; `approxSignedBlindRotate` is total at `d = 0`, while
`approxSignedPBS` requires `[NeZero d]`.

Signed scalar LWE key-switching (reusing unsigned `lweKeySwitch` here), probabilistic or
sub-Gaussian noise bounds, special-modulus `Q * P` hybrid key-switching, and computational or
circular security reductions are out of scope. Contrast with
`CslibFrontier/Crypto/Computational/RLWE/TFHE.lean` (unsigned gadget `2 ^ b - 1`) and
`CslibFrontier/Crypto/Computational/RLWE/TFHE/ApproxMul.lean` (approximate polynomial
multiplication with unsigned gadget digits).

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.approxSignedRGSWExtProd`,
  `Cslib.Crypto.RLWE.TFHE.approxSignedRGSWExtProdImpl`: approximate-signed base-`2^b` RGSW external
  product dropping the lowest `shift` bits via `keySwitchApproxSigned` and its `Vector`-backed
  `@[csimp]` compiler implementation.
* `Cslib.Crypto.RLWE.TFHE.approxSignedRGSWCMux`: homomorphic CMux gate using
  `approxSignedRGSWExtProd`.
* `Cslib.Crypto.RLWE.TFHE.IsApproxSignedBootKey`: validity predicate for a `2 ^ shift`-scaled RGSW
  bootstrapping key (coinciding with `IsBootstrappingKey` at `shift = 0`).
* `Cslib.Crypto.RLWE.TFHE.approxSignedBlindRotate`,
  `Cslib.Crypto.RLWE.TFHE.approxSignedBlindRotateImpl`: `n`-step CMux blind rotation using
  `approxSignedRGSWCMux` via `blindRotateAccWith` and its `Vector`-backed `@[csimp]` compiler
  implementation.
* `Cslib.Crypto.RLWE.TFHE.approxSignedPBS`: TFHE programmable bootstrapping using
  `approxSignedBlindRotate`, `sampleExtract`, `lweModSwitch`, and `lweKeySwitch`.
* `Cslib.Crypto.RLWE.TFHE.approxSignedPBSNoiseBound`: input-independent worst-case output noise
  bound of `approxSignedPBS`.

## Main results

* `Cslib.Crypto.RLWE.TFHE.approxSignedRGSWExtProd_eq_approxSignedRGSWExtProdImpl`,
  `Cslib.Crypto.RLWE.TFHE.approxSignedBlindRotate_eq_approxSignedBlindRotateImpl`: `@[csimp]`
  compiler-replacement equalities to the materialized `Vector`-backed implementations.
* `Cslib.Crypto.RLWE.TFHE.approxSignedRGSWExtProd_shift_zero`: at `shift = 0`,
  `approxSignedRGSWExtProd` equals the exact `keySwitchSigned` external product.
* `Cslib.Crypto.RLWE.TFHE.phase_signedRGSWExtProd_noise_le`: exact signed (`shift = 0`) RGSW
  external-product phase identity and `2 * ℓ * d * (2 ^ b / 2) * B_rgsw` noise bound under any
  exact signed recomposition hypotheses (including prime moduli).
* `Cslib.Crypto.RLWE.TFHE.phase_approxSignedRGSWExtProd_noise_le`: approximate signed RGSW
  external-product phase identity and explicit digit-plus-truncation noise bound when
  `q ∣ 2 ^ (shift + ℓ * b)`.
* `Cslib.Crypto.RLWE.TFHE.phase_approxSignedRGSWCMux_bool`: sharp Boolean CMux phase identity and
  noise bound `2 * ℓ * d * (2 ^ b / 2) * B_rgsw + (d * B_S + 1) * (2 ^ shift / 2)`.
* `Cslib.Crypto.RLWE.TFHE.isApproxSignedBootKey_zero`: equivalence between
  `IsApproxSignedBootKey` at `shift = 0` and `IsBootstrappingKey`.
* `Cslib.Crypto.RLWE.TFHE.approxSignedPBSNoiseBound_zero`: simplification of
  `approxSignedPBSNoiseBound` at `shift = 0`, eliminating the truncation term and `B_S`.
* `Cslib.Crypto.RLWE.TFHE.phase_approxSignedBlindRotate`: `n`-step approximate-signed
  blind-rotation phase identity and purely additive noise bound (including `d = 0`).
* `Cslib.Crypto.RLWE.TFHE.approxSignedPBS_correct`: end-to-end `approxSignedPBS` correctness with
  wrapped modulo-`2 * d` tolerance `∃ k_wrap : ℤ, ...` and bound `approxSignedPBSNoiseBound`.
* `Cslib.Crypto.RLWE.TFHE.approxSignedPBS_decode_correct`: `ZMod.modulusSwitch p` recovery of
  `outMsg` from `approxSignedPBS` under the `approxSignedPBSNoiseBound` budget.
* `Cslib.Crypto.RLWE.TFHE.approxSignedPBSNoiseBound_zero_lt_pbsNoiseBound_iff`: exact
  characterization of when exact-signed PBS noise is strictly smaller than unsigned
  `pbsNoiseBound`.

## References

Background references only.

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory 6(3),
  2014, pp. 1–36.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], Advances in
  Cryptology -- ASIACRYPT 2016, LNCS 10031, Springer, 2016, pp. 3–33.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013], Advances
  in Cryptology -- CRYPTO 2013, LNCS 8042, Springer, 2013, pp. 75–92.
* [D. Micciancio and C. Peikert, *Trapdoors for Lattices: Simpler, Tighter, Faster,
  Smaller*][MicciancioPeikert2012], Advances in Cryptology -- EUROCRYPT 2012, LNCS 7237, Springer,
  2012, pp. 700–718.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Negacyclic Cslib.Crypto.RLWE
open scoped BigOperators _root_.Matrix

/-! ### 1. Exact and Approximate Signed RGSW External Product and CMux -/

/-- Approximate-signed base-`2^b` RGSW external product dropping the lowest `shift` bits via
`keySwitchApproxSigned`. At `shift = 0`, agrees identically with exact `keySwitchSigned`. -/
@[expose] def approxSignedRGSWExtProd {d q : ℕ} (b ℓ shift : ℕ)
    (C : RGSWCiphertext d q ℓ) (ct : Ciphertext d q) : Ciphertext d q :=
  -keySwitchApproxSigned b ℓ shift ⟨C.maskPart⟩ ⟨ct.mask, 0⟩ +
    -keySwitchApproxSigned b ℓ shift ⟨C.bodyPart⟩ ⟨ct.body, 0⟩

private def matPoly {d q : ℕ} (p : Negacyclic (ZMod q) d) : Negacyclic (ZMod q) d :=
  Negacyclic.ofCoeffs (Vector.ofFn p.coeffs).get

private theorem matPoly_eq {d q : ℕ} (p : Negacyclic (ZMod q) d) : matPoly p = p :=
  Negacyclic.ext (funext fun j => Vector.getElem_ofFn j.isLt)

private def matCt {d q : ℕ} (ct : Ciphertext d q) : Ciphertext d q :=
  ⟨matPoly ct.mask, matPoly ct.body⟩

private theorem matCt_eq {d q : ℕ} (ct : Ciphertext d q) : matCt ct = ct := by
  cases ct
  simp only [matCt, matPoly_eq]

private theorem foldl_ct_add {d q n : ℕ} (g₁ g₂ : Fin n → Negacyclic (ZMod q) d)
    (init : Ciphertext d q) :
    Fin.foldl n (fun acc j => (⟨acc.mask + g₁ j, acc.body + g₂ j⟩ : Ciphertext d q)) init =
      ⟨init.mask + ∑ j : Fin n, g₁ j, init.body + ∑ j : Fin n, g₂ j⟩ := by
  induction n with
  | zero =>
    cases init
    simp only [Fin.foldl_zero, Fin.sum_univ_zero, add_zero]
  | succ k ih =>
    rw [Fin.foldl_succ_last, ih (fun j => g₁ j.castSucc) (fun j => g₂ j.castSucc),
      Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, add_assoc, add_assoc]

/-- Materialized `Vector`-backed compiler implementation of `approxSignedRGSWExtProd`: tabulates
`ct.mask`, `ct.body`, their `ℓ` approximate-signed digits, each RGSW entry, and the running
`(mask, body)` accumulator into flat `Vector (ZMod q) d` buffers once per call, avoiding
closure-stacking blowup across chained external products. -/
def approxSignedRGSWExtProdImpl {d q : ℕ} (b ℓ shift : ℕ)
    (C : RGSWCiphertext d q ℓ) (ct : Ciphertext d q) : Ciphertext d q :=
  let baseB := 2 ^ b
  let baseShift := 2 ^ shift
  let dm := Vector.ofFn ct.mask.coeffs
  let db := Vector.ofFn ct.body.coeffs
  let u₀Tab : Vector (Vector (ZMod q) ℓ) d := Vector.ofFn fun i : Fin d =>
    let ds := Radix.intDecomp baseB (ℓ + 1)
      (Radix.intDecomp baseShift (1 + 1) dm[i.val].valMinAbs (Fin.last 1))
    Vector.ofFn fun j : Fin ℓ => (ds j.castSucc : ZMod q)
  let u₁Tab : Vector (Vector (ZMod q) ℓ) d := Vector.ofFn fun i : Fin d =>
    let ds := Radix.intDecomp baseB (ℓ + 1)
      (Radix.intDecomp baseShift (1 + 1) db[i.val].valMinAbs (Fin.last 1))
    Vector.ofFn fun j : Fin ℓ => (ds j.castSucc : ZMod q)
  Fin.foldl ℓ (fun acc j =>
    let u₀ : Negacyclic (ZMod q) d := Negacyclic.ofCoeffs fun i => u₀Tab[i.val][j.val]
    let u₁ : Negacyclic (ZMod q) d := Negacyclic.ofCoeffs fun i => u₁Tab[i.val][j.val]
    let cm := matCt (C.maskPart j)
    let cb := matCt (C.bodyPart j)
    matCt ⟨acc.mask + (u₀ * cm.mask + u₁ * cb.mask),
      acc.body + (u₀ * cm.body + u₁ * cb.body)⟩) ⟨0, 0⟩

/-- Compiled code replaces `approxSignedRGSWExtProd` with `approxSignedRGSWExtProdImpl`,
preventing exponential `Negacyclic` and `Radix.intDecomp` closure blowup across chained calls. -/
@[csimp] theorem approxSignedRGSWExtProd_eq_approxSignedRGSWExtProdImpl :
    @approxSignedRGSWExtProd = @approxSignedRGSWExtProdImpl := by
  funext d q b ℓ shift C ct
  have hu (a : Negacyclic (ZMod q) d) (j : Fin ℓ) :
      (Negacyclic.ofCoeffs fun i : Fin d =>
        (Vector.ofFn fun i : Fin d =>
          Vector.ofFn fun j : Fin ℓ =>
            (Radix.intDecomp (2 ^ b) (ℓ + 1)
              (Radix.intDecomp (2 ^ shift) (1 + 1)
                (Vector.ofFn a.coeffs)[i.val].valMinAbs (Fin.last 1))
              j.castSucc : ZMod q))[i.val][j.val]) =
        castPoly (approxSignedPolyDecomp b ℓ shift a j) := by
    ext i
    simp only [Vector.getElem_ofFn, coeffs_mapPoly, Int.coe_castRingHom,
      coeffs_approxSignedPolyDecomp]
  simp only [approxSignedRGSWExtProdImpl, matCt_eq, hu, foldl_ct_add]
  ext <;> simp [approxSignedRGSWExtProd, keySwitchApproxSigned, keySwitchWith,
    Finset.sum_add_distrib]

/-- Homomorphic CMux gate using `approxSignedRGSWExtProd`:
`ct₀ + approxSignedRGSWExtProd b ℓ shift C (ct₁ - ct₀)`. -/
@[expose] def approxSignedRGSWCMux {d q : ℕ} (b ℓ shift : ℕ)
    (C : RGSWCiphertext d q ℓ) (ct₀ ct₁ : Ciphertext d q) : Ciphertext d q :=
  ct₀ + approxSignedRGSWExtProd b ℓ shift C (ct₁ - ct₀)

private theorem approxSignedPolyDecomp_zero {d q : ℕ} (b ℓ : ℕ) (a : Negacyclic (ZMod q) d) :
    approxSignedPolyDecomp b ℓ 0 a = signedPolyDecomp b ℓ a := by
  funext j
  ext i
  have hrec := Radix.intDecomp_recomp 1 2 (by omega) (a.coeffs i).valMinAbs
  have h0 : |Radix.intDecomp 1 2 (a.coeffs i).valMinAbs 0| ≤ ((1 / 2 : ℕ) : ℤ) :=
    Radix.abs_intDecomp_castSucc_le 1 1 _ 0
  have htop : Radix.intDecomp 1 2 (a.coeffs i).valMinAbs (Fin.last 1) = (a.coeffs i).valMinAbs := by
    rw [Fin.sum_univ_two] at hrec
    have h0eq : Radix.intDecomp 1 2 (a.coeffs i).valMinAbs 0 = 0 :=
      abs_nonpos_iff.mp (by simpa using h0)
    simpa [Fin.last, h0eq] using hrec
  simp only [coeffs_approxSignedPolyDecomp, coeffs_signedPolyDecomp, pow_zero, htop]

/-- At `shift = 0`, `approxSignedRGSWExtProd` coincides identically with exact signed RGSW external
product built from `keySwitchSigned`. -/
theorem approxSignedRGSWExtProd_shift_zero {d q : ℕ} (b ℓ : ℕ)
    (C : RGSWCiphertext d q ℓ) (ct : Ciphertext d q) :
    approxSignedRGSWExtProd b ℓ 0 C ct =
      -keySwitchSigned b ℓ ⟨C.maskPart⟩ ⟨ct.mask, 0⟩ +
        -keySwitchSigned b ℓ ⟨C.bodyPart⟩ ⟨ct.body, 0⟩ := by
  simp only [approxSignedRGSWExtProd, keySwitchApproxSigned, keySwitchSigned,
    approxSignedPolyDecomp_zero]

/-- Exact signed (`shift = 0`) RGSW external-product phase identity and `ℓ_∞` noise bound
`2 * ℓ * d * (2 ^ b / 2) * B_rgsw` for arbitrary `q` and arbitrary `s m : Negacyclic (ZMod q) d`,
under any exact signed recomposition hypotheses (such as `signedPolyDecomp_recompose_of_dvd` or
`signedPolyDecomp_recompose_of_range`). -/
theorem phase_signedRGSWExtProd_noise_le {d q : ℕ} (b ℓ B_rgsw : ℕ)
    (s m : Negacyclic (ZMod q) d) (C : RGSWCiphertext d q ℓ)
    (e₀ e₁ : Fin ℓ → Negacyclic ℤ d) (hC : IsRGSW b s m C e₀ e₁)
    (he₀ : ∀ j i, |(e₀ j).coeffs i| ≤ (B_rgsw : ℤ))
    (he₁ : ∀ j i, |(e₁ j).coeffs i| ≤ (B_rgsw : ℤ))
    (ct : Ciphertext d q)
    (hrec₀ : (∑ j : Fin ℓ,
      (2 ^ (j.val * b) : ZMod q) • castPoly (signedPolyDecomp b ℓ ct.mask j)) = ct.mask)
    (hrec₁ : (∑ j : Fin ℓ,
      (2 ^ (j.val * b) : ZMod q) • castPoly (signedPolyDecomp b ℓ ct.body j)) = ct.body) :
    let e_ext := signedPolyDecomp b ℓ ct.mask ⬝ᵥ e₀ + signedPolyDecomp b ℓ ct.body ⬝ᵥ e₁
    (approxSignedRGSWExtProd b ℓ 0 C ct).phase s = m * ct.phase s + castPoly e_ext ∧
      ∀ i : Fin d, |e_ext.coeffs i| ≤ (2 * ℓ * d * (2 ^ b / 2) * B_rgsw : ℕ) := by
  have h₁ := phase_keySwitchSigned_noise_le b ℓ B_rgsw s (-m * s) ⟨C.maskPart⟩ e₀ hC.1 he₀
    ⟨ct.mask, 0⟩ hrec₀
  have h₂ := phase_keySwitchSigned_noise_le b ℓ B_rgsw s m ⟨C.bodyPart⟩ e₁ hC.2 he₁
    ⟨ct.body, 0⟩ hrec₁
  refine ⟨?_, fun i => ?_⟩
  · rw [approxSignedRGSWExtProd_shift_zero, Ciphertext.phase_add, Ciphertext.phase_neg,
      Ciphertext.phase_neg, h₁.1, h₂.1, map_add]
    simp only [Ciphertext.phase]
    ring
  · have hb₀ := h₁.2 i
    have hb₁ := h₂.2 i
    rw [Negacyclic.coeffs_add, Pi.add_apply]
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hb₀ hb₁ ⊢
    linarith [abs_add_le ((signedPolyDecomp b ℓ ct.mask ⬝ᵥ e₀).coeffs i)
      ((signedPolyDecomp b ℓ ct.body ⬝ᵥ e₁).coeffs i)]

private theorem phase_approxSignedRGSWExtProd_split {d q : ℕ} (b ℓ shift B_mS B_m B_rgsw : ℕ)
    (hq : q ∣ 2 ^ (shift + ℓ * b))
    (S m_int : Negacyclic ℤ d)
    (hmS : ∀ i : Fin d, |(-m_int * S).coeffs i| ≤ (B_mS : ℤ))
    (hm : ∀ i : Fin d, |m_int.coeffs i| ≤ (B_m : ℤ))
    (C : RGSWCiphertext d q ℓ) (e₀ e₁ : Fin ℓ → Negacyclic ℤ d)
    (hC : IsRGSW b (castPoly S) ((2 ^ shift : ZMod q) • castPoly m_int) C e₀ e₁)
    (he₀ : ∀ j i, |(e₀ j).coeffs i| ≤ (B_rgsw : ℤ))
    (he₁ : ∀ j i, |(e₁ j).coeffs i| ≤ (B_rgsw : ℤ))
    (ct : Ciphertext d q) :
    let e₀' := approxSignedPolyDecomp b ℓ shift ct.mask ⬝ᵥ e₀ -
      signedPolyDecomp shift 1 ct.mask 0 * (-m_int * S)
    let e₁' := approxSignedPolyDecomp b ℓ shift ct.body ⬝ᵥ e₁ -
      signedPolyDecomp shift 1 ct.body 0 * m_int
    (approxSignedRGSWExtProd b ℓ shift C ct).phase (castPoly S) =
      castPoly m_int * ct.phase (castPoly S) + castPoly (e₀' + e₁') ∧
      (∀ i : Fin d, |e₀'.coeffs i| ≤
        (d * (2 ^ shift / 2) * B_mS + ℓ * d * (2 ^ b / 2) * B_rgsw : ℕ)) ∧
      (∀ i : Fin d, |e₁'.coeffs i| ≤
        (d * (2 ^ shift / 2) * B_m + ℓ * d * (2 ^ b / 2) * B_rgsw : ℕ)) := by
  have hksk₀ : IsKSK b (castPoly S) ((2 ^ shift : ZMod q) • castPoly (-m_int * S))
      ⟨C.maskPart⟩ e₀ := fun j => by
    have hj := hC.1 j
    rwa [← smul_neg, smul_mul_assoc, ← map_neg, ← map_mul] at hj
  have h₁ := phase_keySwitchApproxSigned_noise_le b ℓ shift B_mS B_rgsw hq (castPoly S)
    (-m_int * S) ⟨C.maskPart⟩ e₀ hksk₀ hmS he₀ ⟨ct.mask, 0⟩
  have h₂ := phase_keySwitchApproxSigned_noise_le b ℓ shift B_m B_rgsw hq (castPoly S)
    m_int ⟨C.bodyPart⟩ e₁ hC.2 hm he₁ ⟨ct.body, 0⟩
  refine ⟨?_, h₁.2, h₂.2⟩
  rw [approxSignedRGSWExtProd, Ciphertext.phase_add, Ciphertext.phase_neg, Ciphertext.phase_neg,
    h₁.1, h₂.1, map_add]
  simp only [Ciphertext.phase, map_mul, map_neg]
  ring

/-- Approximate signed RGSW external-product phase identity and explicit digit-plus-truncation
`ℓ_∞` noise bound when `q ∣ 2 ^ (shift + ℓ * b)`: replaces the unsigned digit factor `2 ^ b - 1`
by `2 ^ b / 2` and adds truncation noise bounded by `d * (2 ^ shift / 2) * (d * B_m * B_S + B_m)`
(vanishing at `shift = 0`). -/
theorem phase_approxSignedRGSWExtProd_noise_le {d q : ℕ} (b ℓ shift B_S B_m B_rgsw : ℕ)
    (hq : q ∣ 2 ^ (shift + ℓ * b))
    (S : Negacyclic ℤ d) (hS : ∀ i : Fin d, |S.coeffs i| ≤ (B_S : ℤ))
    (m_int : Negacyclic ℤ d) (hm : ∀ i : Fin d, |m_int.coeffs i| ≤ (B_m : ℤ))
    (C : RGSWCiphertext d q ℓ) (e₀ e₁ : Fin ℓ → Negacyclic ℤ d)
    (hC : IsRGSW b (castPoly S) ((2 ^ shift : ZMod q) • castPoly m_int) C e₀ e₁)
    (he₀ : ∀ j i, |(e₀ j).coeffs i| ≤ (B_rgsw : ℤ))
    (he₁ : ∀ j i, |(e₁ j).coeffs i| ≤ (B_rgsw : ℤ))
    (ct : Ciphertext d q) :
    let e_ext :=
      (approxSignedPolyDecomp b ℓ shift ct.mask ⬝ᵥ e₀ +
        approxSignedPolyDecomp b ℓ shift ct.body ⬝ᵥ e₁) +
      (signedPolyDecomp shift 1 ct.mask 0 * (m_int * S) -
        signedPolyDecomp shift 1 ct.body 0 * m_int)
    (approxSignedRGSWExtProd b ℓ shift C ct).phase (castPoly S) =
      castPoly m_int * ct.phase (castPoly S) + castPoly e_ext ∧
      ∀ i : Fin d, |e_ext.coeffs i| ≤
        (2 * ℓ * d * (2 ^ b / 2) * B_rgsw + d * (2 ^ shift / 2) * (d * B_m * B_S + B_m) : ℕ) := by
  have hmS : ∀ i : Fin d, |(-m_int * S).coeffs i| ≤ ((d * B_m * B_S : ℕ) : ℤ) := fun i => by
    rw [neg_mul, Negacyclic.coeffs_neg, Pi.neg_apply, abs_neg]
    simpa only [Negacyclic.coeffs_mul, Nat.cast_mul] using abs_negacyclicMul_le hm hS i
  obtain ⟨hph, hb₀, hb₁⟩ := phase_approxSignedRGSWExtProd_split b ℓ shift (d * B_m * B_S) B_m B_rgsw
    hq S m_int hmS hm C e₀ e₁ hC he₀ he₁ ct
  have heq :
      (approxSignedPolyDecomp b ℓ shift ct.mask ⬝ᵥ e₀ -
          signedPolyDecomp shift 1 ct.mask 0 * (-m_int * S)) +
        (approxSignedPolyDecomp b ℓ shift ct.body ⬝ᵥ e₁ -
          signedPolyDecomp shift 1 ct.body 0 * m_int) =
      (approxSignedPolyDecomp b ℓ shift ct.mask ⬝ᵥ e₀ +
          approxSignedPolyDecomp b ℓ shift ct.body ⬝ᵥ e₁) +
        (signedPolyDecomp shift 1 ct.mask 0 * (m_int * S) -
          signedPolyDecomp shift 1 ct.body 0 * m_int) := by
    ring
  refine ⟨heq ▸ hph, fun i => ?_⟩
  rw [← heq, Negacyclic.coeffs_add, Pi.add_apply]
  have h1 := hb₀ i
  have h2 := hb₁ i
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h1 h2 ⊢
  linarith [abs_add_le
    ((approxSignedPolyDecomp b ℓ shift ct.mask ⬝ᵥ e₀ -
      signedPolyDecomp shift 1 ct.mask 0 * (-m_int * S)).coeffs i)
    ((approxSignedPolyDecomp b ℓ shift ct.body ⬝ᵥ e₁ -
      signedPolyDecomp shift 1 ct.body 0 * m_int).coeffs i)]

/-- Sharp Boolean CMux phase identity and noise bound for `approxSignedRGSWCMux`: selects `ct₁`
(if `bit`) or `ct₀` (if `!bit`) with additive integer noise at most
`2 * ℓ * d * (2 ^ b / 2) * B_rgsw + (d * B_S + 1) * (2 ^ shift / 2)`. When `bit = false`, the
truncation term is identically `0`; when `bit = true`, multiplying the body remainder by `1` saves
a factor of `d` over the general external-product bound. -/
theorem phase_approxSignedRGSWCMux_bool {d q : ℕ} (b ℓ shift B_rgsw B_S : ℕ)
    (hq : q ∣ 2 ^ (shift + ℓ * b))
    (S : Negacyclic ℤ d) (hS : ∀ i : Fin d, |S.coeffs i| ≤ (B_S : ℤ))
    (bit : Bool) (C : RGSWCiphertext d q ℓ) (e₀ e₁ : Fin ℓ → Negacyclic ℤ d)
    (hC : IsRGSW b (castPoly S) ((2 ^ shift : ZMod q) • (if bit then 1 else 0)) C e₀ e₁)
    (he₀ : ∀ j i, |(e₀ j).coeffs i| ≤ (B_rgsw : ℤ))
    (he₁ : ∀ j i, |(e₁ j).coeffs i| ≤ (B_rgsw : ℤ))
    (ct₀ ct₁ : Ciphertext d q) :
    ∃ e_cmux : Negacyclic ℤ d,
      (approxSignedRGSWCMux b ℓ shift C ct₀ ct₁).phase (castPoly S) =
        (if bit then ct₁ else ct₀).phase (castPoly S) + castPoly e_cmux ∧
      ∀ i : Fin d, |e_cmux.coeffs i| ≤
        (2 * ℓ * d * (2 ^ b / 2) * B_rgsw + (d * B_S + 1) * (2 ^ shift / 2) : ℕ) := by
  let m_int : Negacyclic ℤ d := if bit then 1 else 0
  have hcm : castPoly (q := q) m_int = if bit then 1 else 0 := by cases bit <;> simp [m_int]
  have hmS : ∀ i : Fin d, |(-m_int * S).coeffs i| ≤ (B_S : ℤ) := fun i => by
    cases bit
    · simp [m_int]
    · simpa [m_int, Negacyclic.coeffs_neg] using hS i
  have hm : ∀ i : Fin d, |m_int.coeffs i| ≤ (1 : ℤ) := fun i => by
    cases bit
    · simp [m_int]
    · simp only [m_int, ↓reduceIte, Negacyclic.coeffs_one]
      split_ifs <;> norm_num
  let e₀' := approxSignedPolyDecomp b ℓ shift (ct₁ - ct₀).mask ⬝ᵥ e₀ -
    signedPolyDecomp shift 1 (ct₁ - ct₀).mask 0 * (-m_int * S)
  let e₁' := approxSignedPolyDecomp b ℓ shift (ct₁ - ct₀).body ⬝ᵥ e₁ -
    signedPolyDecomp shift 1 (ct₁ - ct₀).body 0 * m_int
  obtain ⟨hph, hb₀, _⟩ := phase_approxSignedRGSWExtProd_split b ℓ shift B_S 1 B_rgsw hq S m_int hmS
    hm C e₀ e₁ (hcm.symm ▸ hC) he₀ he₁ (ct₁ - ct₀)
  refine ⟨e₀' + e₁', ?_, fun i => ?_⟩
  · rw [approxSignedRGSWCMux, Ciphertext.phase_add, hph, hcm, Ciphertext.phase_sub]
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add, e₀', e₁']
    · simp only [↓reduceIte, one_mul, e₀', e₁']
      ring
  · have hu₁ := abs_dotProduct_le (abs_approxSignedPolyDecomp_le b ℓ shift (ct₁ - ct₀).body) he₁ i
    have hrem₁ : |(signedPolyDecomp shift 1 (ct₁ - ct₀).body 0 * m_int).coeffs i| ≤
        ((2 ^ shift / 2 : ℕ) : ℤ) := by
      cases bit
      · simp only [m_int, Bool.false_eq_true, ↓reduceIte, mul_zero, Negacyclic.coeffs_zero,
          Pi.zero_apply, abs_zero]
        exact Int.natCast_nonneg _
      · simpa only [m_int, ↓reduceIte, mul_one] using
          abs_signedPolyDecomp_le shift 1 (ct₁ - ct₀).body 0 i
    have hb₁ : |e₁'.coeffs i| ≤
        (ℓ * d * (2 ^ b / 2 : ℕ) * B_rgsw : ℤ) + ((2 ^ shift / 2 : ℕ) : ℤ) := by
      rw [Negacyclic.coeffs_sub, Pi.sub_apply]
      linarith [abs_sub ((approxSignedPolyDecomp b ℓ shift (ct₁ - ct₀).body ⬝ᵥ e₁).coeffs i)
        ((signedPolyDecomp shift 1 (ct₁ - ct₀).body 0 * m_int).coeffs i)]
    have h0 := hb₀ i
    rw [Negacyclic.coeffs_add, Pi.add_apply]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at h0 hb₁ ⊢
    linarith [abs_add_le (e₀'.coeffs i) (e₁'.coeffs i)]

/-! ### 2. Approximate-Signed Blind Rotation and Programmable Bootstrapping -/

/-- Validity predicate for an approximate-signed TFHE bootstrapping key with `shift` dropped bits:
`bk i` is a base-`2^b_g` RGSW encryption of `(2 ^ shift : ZMod q) • (if s_in i then 1 else 0)`
under `S` with integer error polynomials `(e₀ i, e₁ i)`. Coincides with `IsBootstrappingKey` at
`shift = 0`. -/
@[expose] def IsApproxSignedBootKey {d q ℓ n : ℕ} (b_g shift : ℕ)
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bk : Fin n → RGSWCiphertext d q ℓ) (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d) : Prop :=
  ∀ i : Fin n,
    IsRGSW b_g S ((2 ^ shift : ZMod q) • (if s_in i then 1 else 0)) (bk i) (e₀ i) (e₁ i)

@[simp] theorem isApproxSignedBootKey_zero {d q ℓ n : ℕ} (b_g : ℕ)
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bk : Fin n → RGSWCiphertext d q ℓ) (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d) :
    IsApproxSignedBootKey b_g 0 S s_in bk e₀ e₁ ↔ IsBootstrappingKey b_g S s_in bk e₀ e₁ := by
  simp [IsApproxSignedBootKey, IsBootstrappingKey]

/-- Approximate-signed `n`-step CMux blind rotation using `approxSignedRGSWCMux`. Total at
`d = 0`. -/
@[expose] def approxSignedBlindRotate {d q ℓ n : ℕ} (b_g shift : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ) (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d))
    (tv : Negacyclic (ZMod q) d) : Ciphertext d q :=
  blindRotateAccWith (fun i => approxSignedRGSWCMux b_g ℓ shift (bk i)) a b ⟨0, tv⟩

/-- Materialized `Vector`-backed compiler implementation of `approxSignedBlindRotate`: tabulates
the initial accumulator, each step's monomial-rotated candidate, and each `approxSignedRGSWCMux`
output into flat `Vector (ZMod q) d` buffers so every round executes in `O(ℓ * d ^ 2)` time
without building exponential closure trees across `n`. -/
def approxSignedBlindRotateImpl {d q ℓ n : ℕ} (b_g shift : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ) (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d))
    (tv : Negacyclic (ZMod q) d) : Ciphertext d q :=
  Fin.foldl n
    (fun acc i =>
      let accRot := matCt (acc.mulConst (negacyclicMonomial (a i).val))
      matCt (approxSignedRGSWCMux b_g ℓ shift (bk i) acc accRot))
    (matCt ((⟨0, tv⟩ : Ciphertext d q).mulConst (negacyclicMonomial (2 * d - b.val))))

/-- Compiled code replaces `approxSignedBlindRotate` with `approxSignedBlindRotateImpl`,
preventing exponential `Negacyclic` closure blowup across `n` steps in
`approxSignedBlindRotate` and `approxSignedPBS`. -/
@[csimp] theorem approxSignedBlindRotate_eq_approxSignedBlindRotateImpl :
    @approxSignedBlindRotate = @approxSignedBlindRotateImpl := by
  funext d q ℓ n b_g shift bk a b tv
  simp only [approxSignedBlindRotate, blindRotateAccWith_eq, approxSignedBlindRotateImpl, matCt_eq]

/-- Approximate-signed TFHE programmable bootstrapping (`approxSignedPBS`): shares
`let ct' := lweModSwitch (2 * d) ct`, runs `approxSignedBlindRotate`, sample-extracts coefficient
`0`, and applies `lweKeySwitch`. -/
@[expose] def approxSignedPBS {d q ℓ ℓ_ks n : ℕ} [NeZero d] (b_g shift b_ks : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (f : ZMod (2 * d) → ZMod q) (ct : LWECiphertext n q) : LWECiphertext n q :=
  let ct' := lweModSwitch (2 * d) ct
  lweKeySwitch b_ks ksk
    (sampleExtract (approxSignedBlindRotate b_g shift bk ct'.mask ct'.body (testPoly f)))

/-- Input-independent worst-case output noise bound of `approxSignedPBS`: `n` approximate-signed
CMux steps (digit factor `2 ^ b_g / 2` plus truncation term `(d * B_S + 1) * (2 ^ shift / 2)`)
plus unsigned LWE key-switching noise `d * ℓ_ks * (2 ^ b_ks - 1) * B_lweks`. -/
@[expose] def approxSignedPBSNoiseBound
    (n d b_g ℓ shift B_rgsw B_S b_ks ℓ_ks B_lweks : ℕ) : ℕ :=
  n * (2 * ℓ * d * (2 ^ b_g / 2) * B_rgsw + (d * B_S + 1) * (2 ^ shift / 2)) +
    d * ℓ_ks * (2 ^ b_ks - 1) * B_lweks

@[simp] theorem approxSignedPBSNoiseBound_zero
    (n d b_g ℓ B_rgsw B_S b_ks ℓ_ks B_lweks : ℕ) :
    approxSignedPBSNoiseBound n d b_g ℓ 0 B_rgsw B_S b_ks ℓ_ks B_lweks =
      n * (2 * ℓ * d * (2 ^ b_g / 2) * B_rgsw) + d * ℓ_ks * (2 ^ b_ks - 1) * B_lweks := by
  simp [approxSignedPBSNoiseBound]

/-- Approximate-signed `n`-step blind-rotation phase identity and purely additive noise bound
`n * (2 * ℓ * d * (2 ^ b_g / 2) * B_rgsw + (d * B_S + 1) * (2 ^ shift / 2))`. Holds for all `d`,
including `d = 0`. -/
theorem phase_approxSignedBlindRotate {d q ℓ n : ℕ}
    (b_g shift B_rgsw B_S : ℕ) (hq : q ∣ 2 ^ (shift + ℓ * b_g))
    (S : Negacyclic ℤ d) (hS : ∀ i : Fin d, |S.coeffs i| ≤ (B_S : ℤ))
    (s_in : Fin n → Bool) (bk : Fin n → RGSWCiphertext d q ℓ)
    (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsApproxSignedBootKey b_g shift (castPoly S) s_in bk e₀ e₁)
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ (B_rgsw : ℤ))
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ (B_rgsw : ℤ))
    (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d)) (tv : Negacyclic (ZMod q) d) :
    ∃ e_br : Negacyclic ℤ d,
      (approxSignedBlindRotate b_g shift bk a b tv).phase (castPoly S) =
        negacyclicMonomial (2 * d - (b - a ⬝ᵥ binarySecret (2 * d) s_in).val) * tv +
          castPoly e_br ∧
      ∀ i : Fin d, |e_br.coeffs i| ≤
        (n * (2 * ℓ * d * (2 ^ b_g / 2) * B_rgsw + (d * B_S + 1) * (2 ^ shift / 2)) : ℕ) := by
  obtain ⟨e_br, hph, hbd⟩ := phase_blindRotateAccWith
    (2 * ℓ * d * (2 ^ b_g / 2) * B_rgsw + (d * B_S + 1) * (2 ^ shift / 2)) 0
    (castPoly S) s_in (fun i => approxSignedRGSWCMux b_g ℓ shift (bk i))
    (fun k => phase_approxSignedRGSWCMux_bool b_g ℓ shift B_rgsw B_S hq S hS (s_in k) (bk k)
      (e₀ k) (e₁ k) (hbk k) (he₀ k) (he₁ k))
    a b ⟨0, tv⟩ tv 0 (by simp [Ciphertext.phase]) (fun _ => by simp)
  exact ⟨e_br, hph, fun i => by simpa only [Nat.cast_zero, zero_add, Nat.cast_mul] using hbd i⟩

/-- End-to-end approximate-signed PBS correctness (`approxSignedPBS_correct`): derives `NeZero q`
from `hq_g : q ∣ 2 ^ (shift + ℓ * b_g)` and, under a wrapped modulo-`2 * d` input tolerance
`∃ k_wrap : ℤ, |(2 * d / q) * μ_q - (m.val + k_wrap * (2 * d))| ≤ tol` and a negacyclic LUT `f`
constant on `{m + δ | |δ| ≤ tol + (1 + BitString.weight s_in) / 2}`, outputs a fresh LWE
ciphertext of `f m` with noise magnitude at most `approxSignedPBSNoiseBound`. -/
theorem approxSignedPBS_correct {d q ℓ ℓ_ks n : ℕ} [NeZero d]
    (b_g shift b_ks B_rgsw B_S B_lweks : ℕ)
    (hq_g : q ∣ 2 ^ (shift + ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic ℤ d) (hS : ∀ i : Fin d, |S.coeffs i| ≤ (B_S : ℤ))
    (s_in : Fin n → Bool) (bk : Fin n → RGSWCiphertext d q ℓ)
    (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsApproxSignedBootKey b_g shift (castPoly S) s_in bk e₀ e₁)
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ (B_rgsw : ℤ))
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ (B_rgsw : ℤ))
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) (castPoly S).coeffs ksk e_ksk)
    (he_ksk : ∀ j r, |e_ksk j r| ≤ (B_lweks : ℤ))
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f)
    (ct : LWECiphertext n q) (m : ZMod (2 * d)) (μ_q : ℤ) (tol : ℚ)
    (hct : ct.phase (binarySecret q s_in) = (μ_q : ZMod q))
    (htol : ∃ k_wrap : ℤ,
      |(2 * d : ℚ) / q * μ_q - ((m.val : ℚ) + (k_wrap : ℚ) * (2 * d : ℚ))| ≤ tol)
    (hflat : ∀ δ : ℤ, |(δ : ℚ)| ≤ tol + (1 + (BitString.weight s_in : ℚ)) / 2 →
      f (m + (δ : ZMod (2 * d))) = f m) :
    ∃ e_out : ℤ,
      (approxSignedPBS b_g shift b_ks bk ksk f ct).phase (binarySecret q s_in) =
        f m + (e_out : ZMod q) ∧
      |e_out| ≤
        (approxSignedPBSNoiseBound n d b_g ℓ shift B_rgsw B_S b_ks ℓ_ks B_lweks : ℕ) := by
  have : NeZero q := ⟨fun h => pow_ne_zero _ two_ne_zero (zero_dvd_iff.mp (h ▸ hq_g))⟩
  have : NeZero (2 * d) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne d)⟩
  let ct' := lweModSwitch (2 * d) ct
  let acc := approxSignedBlindRotate b_g shift bk ct'.mask ct'.body (testPoly f)
  obtain ⟨μ_ms, hms_ph, hms_bd⟩ :=
    phase_lweModSwitch_error_le (q' := 2 * d) (NeZero.pos q) s_in ct μ_q hct
  obtain ⟨δ, hδ, hμ⟩ := exists_offset_mod_eq (M := 2 * d) μ_ms m ((2 * d : ℚ) / q * μ_q) tol
    ((1 + (BitString.weight s_in : ℚ)) / 2)
    (by
      push_cast at hms_bd ⊢
      exact hms_bd)
    (by
      push_cast at htol ⊢
      exact htol)
  obtain ⟨e_br, hbr_ph, hbr_bd⟩ := phase_approxSignedBlindRotate b_g shift B_rgsw B_S hq_g S hS
    s_in bk e₀ e₁ hbk he₀ he₁ ct'.mask ct'.body (testPoly f)
  refine ⟨e_br.coeffs 0 - lweKSNoise b_ks (sampleExtract acc).mask e_ksk, ?_, ?_⟩
  · have hks := phase_lweKeySwitch b_ks hq_ks (binarySecret q s_in) (castPoly S).coeffs ksk e_ksk
      hksk (sampleExtract acc)
    have hcoeff0 := congrArg (fun p => p.coeffs 0) hbr_ph
    simp only [Negacyclic.coeffs_add, Pi.add_apply,
      coeffs_zero_negacyclicMonomial_mul_testPoly f hf, coeffs_mapPoly,
      Int.coe_castRingHom] at hcoeff0
    change (lweKeySwitch b_ks ksk (sampleExtract acc)).phase (binarySecret q s_in) = _
    rw [hks, phase_sampleExtract, hcoeff0, ← LWECiphertext.phase, hms_ph, hμ, hflat δ hδ,
      Int.cast_sub]
    ring
  · calc |e_br.coeffs 0 - lweKSNoise b_ks (sampleExtract acc).mask e_ksk|
        ≤ |e_br.coeffs 0| + |lweKSNoise b_ks (sampleExtract acc).mask e_ksk| := abs_sub _ _
      _ ≤ _ := by
          rw [approxSignedPBSNoiseBound, Nat.cast_add]
          exact add_le_add (hbr_bd 0)
            (abs_lweKSNoise_le b_ks B_lweks (sampleExtract acc).mask e_ksk he_ksk)

/-- End-to-end approximate-signed PBS decoding correctness (`approxSignedPBS_decode_correct`): when
`f m` encodes `outMsg : ZMod p` at scale `⌊q / p⌋` and
`2 * p * approxSignedPBSNoiseBound ... + 2 * (p - 1) * (q % p) < q`, `ZMod.modulusSwitch p`
recovers `outMsg`. -/
theorem approxSignedPBS_decode_correct {d q ℓ ℓ_ks n p : ℕ} [NeZero d] [NeZero p]
    (b_g shift b_ks B_rgsw B_S B_lweks : ℕ)
    (hq_g : q ∣ 2 ^ (shift + ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic ℤ d) (hS : ∀ i : Fin d, |S.coeffs i| ≤ (B_S : ℤ))
    (s_in : Fin n → Bool) (bk : Fin n → RGSWCiphertext d q ℓ)
    (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsApproxSignedBootKey b_g shift (castPoly S) s_in bk e₀ e₁)
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ (B_rgsw : ℤ))
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ (B_rgsw : ℤ))
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) (castPoly S).coeffs ksk e_ksk)
    (he_ksk : ∀ j r, |e_ksk j r| ≤ (B_lweks : ℤ))
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f)
    (ct : LWECiphertext n q) (m : ZMod (2 * d)) (μ_q : ℤ) (tol : ℚ) (outMsg : ZMod p)
    (hct : ct.phase (binarySecret q s_in) = (μ_q : ZMod q))
    (htol : ∃ k_wrap : ℤ,
      |(2 * d : ℚ) / q * μ_q - ((m.val : ℚ) + (k_wrap : ℚ) * (2 * d : ℚ))| ≤ tol)
    (hflat : ∀ δ : ℤ, |(δ : ℚ)| ≤ tol + (1 + (BitString.weight s_in : ℚ)) / 2 →
      f (m + (δ : ZMod (2 * d))) = f m)
    (hfm : f m = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hbudget :
      2 * p * approxSignedPBSNoiseBound n d b_g ℓ shift B_rgsw B_S b_ks ℓ_ks B_lweks +
        2 * (p - 1) * (q % p) < q) :
    ZMod.modulusSwitch p
      ((approxSignedPBS b_g shift b_ks bk ksk f ct).phase (binarySecret q s_in)) = outMsg := by
  obtain ⟨e_out, hpbs_ph, hpbs_bd⟩ := approxSignedPBS_correct b_g shift b_ks B_rgsw B_S B_lweks
    hq_g hq_ks S hS s_in bk e₀ e₁ hbk he₀ he₁ ksk e_ksk hksk he_ksk f hf ct m μ_q tol hct htol
    hflat
  simpa only [hpbs_ph, hfm, ← Int.cast_add, mul_comm (outMsg.val : ℤ)] using
    Cslib.ForMathlib.ZMod.modulusSwitch_scale_add_val_eq hpbs_bd hbudget

/-! ### 3. Sharp Exact-Signed vs Unsigned Noise Comparison -/

/-- Exact characterization of strict worst-case PBS noise reduction for exact signed gadgets
(`shift = 0`) over unsigned `pbsNoiseBound`: `approxSignedPBSNoiseBound ... 0 ...` is strictly
smaller than `pbsNoiseBound` if and only if `2 ≤ b_g` and all blind-rotation noise factors
`n, d, ℓ, B_rgsw` are positive (at `b_g ≤ 1`, `2 ^ b_g / 2 = 2 ^ b_g - 1`). -/
theorem approxSignedPBSNoiseBound_zero_lt_pbsNoiseBound_iff
    (n d b_g ℓ B_rgsw B_S b_ks ℓ_ks B_lweks : ℕ) :
    approxSignedPBSNoiseBound n d b_g ℓ 0 B_rgsw B_S b_ks ℓ_ks B_lweks <
        pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks ↔
      2 ≤ b_g ∧ 0 < n ∧ 0 < d ∧ 0 < ℓ ∧ 0 < B_rgsw := by
  simp only [approxSignedPBSNoiseBound_zero, pbsNoiseBound, Nat.add_lt_add_iff_right]
  have hfac : ∀ x : ℕ, n * (2 * ℓ * d * x * B_rgsw) = (n * 2 * ℓ * d * B_rgsw) * x := fun x => by
    ring
  rw [hfac, hfac]
  constructor
  · intro hlt
    have hpos : 0 < n * 2 * ℓ * d * B_rgsw := by
      rcases Nat.eq_zero_or_pos (n * 2 * ℓ * d * B_rgsw) with h0 | hpos
      · simp [h0] at hlt
      · exact hpos
    have hdig : 2 ^ b_g / 2 < 2 ^ b_g - 1 := Nat.lt_of_mul_lt_mul_left hlt
    have hb : 2 ≤ b_g := by
      by_contra hlt2
      have hcases : b_g = 0 ∨ b_g = 1 := by omega
      rcases hcases with rfl | rfl <;> omega
    refine ⟨hb, ?_, ?_, ?_, ?_⟩ <;>
      · by_contra h0
        simp [Nat.eq_zero_of_not_pos h0] at hpos
  · rintro ⟨hb, hn, hd, hℓ, hB⟩
    have hpow : 4 ≤ 2 ^ b_g := by
      simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hb
    have hdig : 2 ^ b_g / 2 < 2 ^ b_g - 1 := by omega
    have hpos : 0 < n * 2 * ℓ * d * B_rgsw := by positivity
    exact Nat.mul_lt_mul_of_pos_left hdig hpos

/-! ### 4. Joint-Satisfiability, Prime-Modulus, and Boundary Witnesses -/

-- Witness 1: Closed non-degenerate instantiation at `d = 4, n = 1, q = 16384 = 2 ^ 14, p = 3,
-- b_g = 4`: (a) exact signed (`shift = 0, ℓ = 4`) strictly beats unsigned `pbsNoiseBound`
-- (`496 < 720`); (b) approximate signed with nonzero truncation `shift = 2` drops a full gadget
-- limb (`ℓ = 3`, impossible without truncation since `16384 ∤ 2 ^ 12`), lowering the bound further
-- to `442`, and jointly satisfies all hypotheses of `approxSignedPBS_decode_correct` on nonzero
-- ternary `S = ![1, -1, 0, 1]`, nonzero `s_in = ![true]`, nonzero signed errors `e`, nonzero
-- mod-switched mask, non-constant negacyclic LUT `f`, and wrapped negative `μ_q = -4095`
-- (`k_wrap = -1, m = 6 : ZMod 8, outMsg = 2 : ZMod 3`).
private example :
    let q := 16384
    let s_in : Fin 1 → Bool := ![true]
    let S : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, -1, 0, 1]
    let e : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, -1, 1, 0]
    let a₀ : Fin 3 → Negacyclic (ZMod q) 4 := fun _ => Negacyclic.ofCoeffs ![3, 5, 7, 11]
    let a₁ : Fin 3 → Negacyclic (ZMod q) 4 := fun _ => Negacyclic.ofCoeffs ![2, 4, 6, 8]
    let bk : Fin 1 → RGSWCiphertext 4 q 3 := fun i =>
      rgswEncrypt 4 (castPoly S) ((2 ^ 2 : ZMod q) • (if s_in i then 1 else 0))
        a₀ a₁ (fun _ => e) (fun _ => e)
    let ksk : LWEKeySwitchKey 4 1 q 4 := ⟨fun j r =>
      ⟨![7], ![7] ⬝ᵥ binarySecret q s_in +
        ((2 ^ (r.val * 4) : ZMod q) * (castPoly (q := q) S).coeffs j + 1)⟩⟩
    let f : ZMod 8 → ZMod q := fun x =>
      if x.val < 4 then -((2 * (q / 3) : ℕ) : ZMod q) else ((2 * (q / 3) : ℕ) : ZMod q)
    let ct : LWECiphertext 1 q := ⟨![2048], ((-2047 : ℤ) : ZMod q)⟩
    approxSignedPBSNoiseBound 1 4 4 4 0 1 1 4 4 1 < pbsNoiseBound 1 4 4 4 1 4 4 1 ∧
      ¬ (q ∣ 2 ^ (3 * 4)) ∧
      f 0 ≠ f 6 ∧
      (lweModSwitch 8 ct).mask 0 ≠ 0 ∧
      ZMod.modulusSwitch 3
        ((approxSignedPBS 4 2 4 bk ksk f ct).phase (binarySecret q s_in)) = (2 : ZMod 3) := by
  intro q s_in S e a₀ a₁ bk ksk f ct
  have hlt : approxSignedPBSNoiseBound 1 4 4 4 0 1 1 4 4 1 < pbsNoiseBound 1 4 4 4 1 4 4 1 :=
    (approxSignedPBSNoiseBound_zero_lt_pbsNoiseBound_iff 1 4 4 4 1 1 4 4 1).mpr
      ⟨by omega, by omega, by omega, by omega, by omega⟩
  have hmask : (lweModSwitch 8 ct).mask 0 ≠ 0 := by
    rw [lweModSwitch_mask, show ct.mask 0 = ((2048 : ℤ) : ZMod q) from rfl,
      ZMod.modulusSwitch_intCast (by decide), ZMod.round_scale_eq_div (by decide)]
    decide
  have hS : ∀ i : Fin 4, |S.coeffs i| ≤ (1 : ℤ) := fun i => by fin_cases i <;> decide
  have he : ∀ i : Fin 4, |e.coeffs i| ≤ (1 : ℤ) := fun i => by fin_cases i <;> decide
  have hflat : ∀ δ : ℤ, |(δ : ℚ)| ≤ (1 / 2 : ℚ) + (1 + (BitString.weight s_in : ℚ)) / 2 →
      f (6 + (δ : ZMod 8)) = f 6 := fun δ hδ => by
    rw [show BitString.weight s_in = 1 by decide] at hδ
    have hlt2 : |δ| < 2 := by exact_mod_cast (lt_of_le_of_lt hδ (by norm_num) : |(δ : ℚ)| < (2 : ℤ))
    have ⟨h1, h2⟩ := abs_lt.mp hlt2
    have hcases : δ = -1 ∨ δ = 0 ∨ δ = 1 := by omega
    rcases hcases with rfl | rfl | rfl <;> decide
  exact ⟨hlt, by decide, by decide, hmask,
    approxSignedPBS_decode_correct (p := 3) 4 2 4 1 1 1 (by decide) (by decide) S hS s_in bk
      (fun _ _ => e) (fun _ _ => e)
      (fun i => isRGSW_rgswEncrypt 4 (castPoly S) _ a₀ a₁ _ _)
      (fun _ _ => he) (fun _ _ => he) ksk (fun _ _ => 1)
      (fun _ _ => by simp [ksk, LWECiphertext.phase]) (fun _ _ => by simp) f
      (fun k => by fin_cases k <;> decide) ct 6 (-4095) (1 / 2) 2 (by decide)
      ⟨-1, by norm_num [q, show (6 : ZMod 8).val = 6 by decide]⟩ hflat (by decide)
      (by norm_num [approxSignedPBSNoiseBound, q])⟩

-- Witness 2: Prime-modulus (`q = 11`, `11 ∤ 2 ^ 4`) exact-signed (`shift = 0, b = 2, ℓ = 2`) RGSW
-- external product via `phase_signedRGSWExtProd_noise_le` and `signedPolyDecomp_recompose_of_range`
-- on nonzero `s`, `m`, `e`, and `ct`, achieving signed noise bound `≤ 16` (vs unsigned `24`).
private example :
    let q := 11
    let s : Negacyclic (ZMod q) 2 := Negacyclic.ofCoeffs ![2, 9]
    let m : Negacyclic (ZMod q) 2 := Negacyclic.ofCoeffs ![1, 10]
    let e : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let a₀ : Fin 2 → Negacyclic (ZMod q) 2 := fun _ => Negacyclic.ofCoeffs ![3, 4]
    let a₁ : Fin 2 → Negacyclic (ZMod q) 2 := fun _ => Negacyclic.ofCoeffs ![5, 6]
    let C := rgswEncrypt 2 s m a₀ a₁ (fun _ => e) (fun _ => e)
    let ct : Ciphertext 2 q := ⟨Negacyclic.ofCoeffs ![5, 6], Negacyclic.ofCoeffs ![4, 7]⟩
    ¬ (q ∣ 2 ^ (2 * 2)) ∧
      ∃ e_ext : Negacyclic ℤ 2,
        (approxSignedRGSWExtProd 2 2 0 C ct).phase s = m * ct.phase s + castPoly e_ext ∧
        ∀ i : Fin 2, |e_ext.coeffs i| ≤ 16 := by
  intro q s m e a₀ a₁ C ct
  have hrec := signedPolyDecomp_recompose_of_range (d := 2) (q := 11) 2 2 (by omega) (by decide)
  have h := phase_signedRGSWExtProd_noise_le 2 2 1 s m C (fun _ => e) (fun _ => e)
    (isRGSW_rgswEncrypt 2 s m a₀ a₁ _ _) (fun _ i => by fin_cases i <;> decide)
    (fun _ i => by fin_cases i <;> decide) ct (hrec ct.mask) (hrec ct.body)
  exact ⟨by decide, _, h.1, fun i => by simpa using h.2 i⟩

-- Witness 3 (negative boundaries): (a) at `b_g = 1, shift = 0`, `approxSignedPBSNoiseBound` equals
-- `pbsNoiseBound` (confirming `2 ≤ b_g` is sharp for strict reduction); (b) at excessive truncation
-- `shift = 10, ℓ = 1, b_g = 4` on the same `d = 4, q = 16384, p = 3` (`16384 ∣ 2 ^ (10 + 4)`),
-- `approxSignedPBSNoiseBound` rises to `2864`, violating `hbudget` (`17188 ≥ 16384`), and
-- `ZMod.modulusSwitch 3` corrupts `0 + 2864` to `1 ≠ 0`.
private example :
    let q := 16384
    let B_bad := approxSignedPBSNoiseBound 1 4 4 1 10 1 1 4 4 1
    approxSignedPBSNoiseBound 1 4 1 14 0 1 1 4 4 1 = pbsNoiseBound 1 4 1 14 1 4 4 1 ∧
      q ∣ 2 ^ (10 + 1 * 4) ∧
      B_bad = 2864 ∧
      ¬ (2 * 3 * B_bad + 2 * (3 - 1) * (q % 3) < q) ∧
      ZMod.modulusSwitch 3 ((B_bad : ℤ) : ZMod q) = 1 := by
  refine ⟨by norm_num [approxSignedPBSNoiseBound, pbsNoiseBound], by decide,
    by norm_num [approxSignedPBSNoiseBound], by norm_num [approxSignedPBSNoiseBound], ?_⟩
  rw [show approxSignedPBSNoiseBound 1 4 4 1 10 1 1 4 4 1 = 2864 by
      norm_num [approxSignedPBSNoiseBound],
    ZMod.modulusSwitch_intCast (by decide), ZMod.round_scale_eq_div (by decide)]
  decide

end Cslib.Crypto.RLWE.TFHE
