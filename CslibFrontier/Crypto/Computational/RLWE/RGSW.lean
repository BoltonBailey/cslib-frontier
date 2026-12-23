/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch

/-!
# RGSW Ciphertexts, External Product, and Homomorphic CMux

Formalizes the core algebraic RLWE-RGSW layer over `Negacyclic (ZMod q) d` for arbitrary
`[NeZero q]` using the base-`2^b` gadget decomposition and `Ciphertext` API from
`CslibFrontier.Crypto.Computational.RLWE.KeySwitch`:

1. **RGSW ciphertexts** (`RGSWCiphertext`, `IsRGSW`, `rgswEncrypt`, `isRGSW_rgswEncrypt`):
   structured pair `(maskPart, bodyPart)` of `ℓ`-tuples of RLWE ciphertexts encrypting
   `2^(j * b) • (-m * s)` and `2^(j * b) • m`.
2. **External product** (`rgswExternalProduct`, `rgswExtNoise`, `phase_rgswExternalProduct`,
   `abs_rgswExtNoise_le`): base-`2^b` external product `C ⊡ ct` with exact modular phase identity
   under `q ≤ 2 ^ (ℓ * b)` (reduced directly to `phase_keySwitch`) and sharp worst-case `ℓ_∞` noise
   bound `≤ 2 * ℓ * d * (2 ^ b - 1) * B_rgsw`.
3. **Homomorphic CMux gate** (`rgswCMux`, `phase_rgswCMux`, `phase_rgswCMux_bool`): general linear
   combination phase identity and Boolean selection with additive external-product noise bounded by
   `2 * ℓ * d * (2 ^ b - 1) * B_rgsw`.

## Scope

This module provides deterministic algebraic phase identities and worst-case base-`2^b` gadget
`ℓ_∞` noise bounds over `Negacyclic (ZMod q) d`; no computational security proof (IND-CPA / RLWE
distinguishing reduction), primary-source internal PDF section/theorem locators, or
`register_result` entries are claimed here.

## Main definitions

* `Cslib.Crypto.RLWE.RGSWCiphertext`, `Cslib.Crypto.RLWE.IsRGSW`,
  `Cslib.Crypto.RLWE.rgswEncrypt`: structured RGSW ciphertext `(maskPart, bodyPart)`, phase
  validity predicate, and deterministic RGSW encryption.
* `Cslib.Crypto.RLWE.rgswExternalProduct`, `Cslib.Crypto.RLWE.rgswExtNoise`,
  `Cslib.Crypto.RLWE.rgswCMux`: base-`2^b` RGSW external product `C ⊡ ct`, integer external-product
  noise polynomial, and homomorphic CMux gate.

## Main results

* `Cslib.Crypto.RLWE.isRGSW_rgswEncrypt`: unconditional phase validity of `rgswEncrypt`.
* `Cslib.Crypto.RLWE.phase_rgswExternalProduct`, `Cslib.Crypto.RLWE.abs_rgswExtNoise_le`: exact
  external-product phase identity and sharp `ℓ_∞` bound `≤ 2 * ℓ * d * (2 ^ b - 1) * B_rgsw`.
* `Cslib.Crypto.RLWE.phase_rgswCMux`, `Cslib.Crypto.RLWE.phase_rgswCMux_bool`: general and
  Boolean homomorphic CMux phase and noise bounds.

## References

Background references for GSW/RGSW external products and homomorphic CMux gates (primary PDFs were
not locally inspected for internal theorem/section locators):

* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013],
  CRYPTO 2013.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib
open scoped Matrix

/-! ### RGSW Ciphertexts, External Product, and Homomorphic CMux -/

/-- An RGSW ciphertext of gadget length `ℓ` over `Negacyclic (ZMod q) d`, consisting of `ℓ` RLWE
ciphertexts encrypting `2^(j * b) • (-m * s)` (`maskPart`) and `ℓ` RLWE ciphertexts encrypting
`2^(j * b) • m` (`bodyPart`). -/
@[ext]
structure RGSWCiphertext (d q ℓ : ℕ) where
  /-- The `ℓ` RLWE ciphertexts encrypting `2^(j * b) • (-m * s)`. -/
  maskPart : Fin ℓ → Ciphertext d q
  /-- The `ℓ` RLWE ciphertexts encrypting `2^(j * b) • m`. -/
  bodyPart : Fin ℓ → Ciphertext d q

/-- Phase predicate stating that `C : RGSWCiphertext d q ℓ` is a valid base-`2^b` RGSW encryption
of `m` under secret `s` with integer error polynomials `(e₀, e₁)`. -/
@[expose] def IsRGSW {d q ℓ : ℕ} (b : ℕ) (s m : Negacyclic (ZMod q) d)
    (C : RGSWCiphertext d q ℓ) (e₀ e₁ : Fin ℓ → Negacyclic ℤ d) : Prop :=
  (∀ j : Fin ℓ,
    (C.maskPart j).phase s = (2 ^ (j.val * b) : ZMod q) • (-m * s) + castPoly (e₀ j)) ∧
  (∀ j : Fin ℓ,
    (C.bodyPart j).phase s = (2 ^ (j.val * b) : ZMod q) • m + castPoly (e₁ j))

/-- Construct a base-`2^b` RGSW ciphertext encrypting `m` under secret `s` with masks `(a₀, a₁)`
and integer error polynomials `(e₀, e₁)`. -/
def rgswEncrypt {d q ℓ : ℕ} (b : ℕ) (s m : Negacyclic (ZMod q) d)
    (a₀ a₁ : Fin ℓ → Negacyclic (ZMod q) d)
    (e₀ e₁ : Fin ℓ → Negacyclic ℤ d) : RGSWCiphertext d q ℓ where
  maskPart j :=
    ⟨a₀ j, a₀ j * s + (2 ^ (j.val * b) : ZMod q) • (-m * s) + castPoly (e₀ j)⟩
  bodyPart j :=
    ⟨a₁ j, a₁ j * s + (2 ^ (j.val * b) : ZMod q) • m + castPoly (e₁ j)⟩

theorem rgswEncrypt_maskPart {d q ℓ : ℕ} (b : ℕ) (s m : Negacyclic (ZMod q) d)
    (a₀ a₁ : Fin ℓ → Negacyclic (ZMod q) d) (e₀ e₁ : Fin ℓ → Negacyclic ℤ d) (j : Fin ℓ) :
    (rgswEncrypt b s m a₀ a₁ e₀ e₁).maskPart j =
      ⟨a₀ j, a₀ j * s + (2 ^ (j.val * b) : ZMod q) • (-m * s) + castPoly (e₀ j)⟩ := by
  rfl

theorem rgswEncrypt_bodyPart {d q ℓ : ℕ} (b : ℕ) (s m : Negacyclic (ZMod q) d)
    (a₀ a₁ : Fin ℓ → Negacyclic (ZMod q) d) (e₀ e₁ : Fin ℓ → Negacyclic ℤ d) (j : Fin ℓ) :
    (rgswEncrypt b s m a₀ a₁ e₀ e₁).bodyPart j =
      ⟨a₁ j, a₁ j * s + (2 ^ (j.val * b) : ZMod q) • m + castPoly (e₁ j)⟩ := by
  rfl

/-- `rgswEncrypt` satisfies `IsRGSW` unconditionally. -/
theorem isRGSW_rgswEncrypt {d q ℓ : ℕ} (b : ℕ) (s m : Negacyclic (ZMod q) d)
    (a₀ a₁ : Fin ℓ → Negacyclic (ZMod q) d) (e₀ e₁ : Fin ℓ → Negacyclic ℤ d) :
    IsRGSW b s m (rgswEncrypt b s m a₀ a₁ e₀ e₁) e₀ e₁ := by
  constructor
  · intro j
    simp only [rgswEncrypt_maskPart, Ciphertext.phase]
    ring
  · intro j
    simp only [rgswEncrypt_bodyPart, Ciphertext.phase]
    ring

/-- Base-`2^b` RGSW external product `C ⊡ ct`: decomposes `ct.mask` and `ct.body` via
`polyDecomp b ℓ` and takes the polynomial inner product against `C.maskPart` and `C.bodyPart`. -/
def rgswExternalProduct {d q : ℕ} (b ℓ : ℕ) (C : RGSWCiphertext d q ℓ)
    (ct : Ciphertext d q) : Ciphertext d q :=
  let u₀ := polyDecomp b ℓ ct.mask
  let u₁ := polyDecomp b ℓ ct.body
  { mask := ∑ j : Fin ℓ, castPoly (u₀ j) * (C.maskPart j).mask +
      ∑ j : Fin ℓ, castPoly (u₁ j) * (C.bodyPart j).mask
    body := ∑ j : Fin ℓ, castPoly (u₀ j) * (C.maskPart j).body +
      ∑ j : Fin ℓ, castPoly (u₁ j) * (C.bodyPart j).body }

theorem rgswExternalProduct_eq {d q : ℕ} (b ℓ : ℕ) (C : RGSWCiphertext d q ℓ)
    (ct : Ciphertext d q) :
    rgswExternalProduct b ℓ C ct =
      { mask := ∑ j : Fin ℓ, castPoly (polyDecomp b ℓ ct.mask j) * (C.maskPart j).mask +
          ∑ j : Fin ℓ, castPoly (polyDecomp b ℓ ct.body j) * (C.bodyPart j).mask
        body := ∑ j : Fin ℓ, castPoly (polyDecomp b ℓ ct.mask j) * (C.maskPart j).body +
          ∑ j : Fin ℓ, castPoly (polyDecomp b ℓ ct.body j) * (C.bodyPart j).body } := by
  rfl

/-- Exact integer external-product noise polynomial over `Negacyclic ℤ d`. -/
@[expose] def rgswExtNoise {d q : ℕ} (b ℓ : ℕ) (ct : Ciphertext d q)
    (e₀ e₁ : Fin ℓ → Negacyclic ℤ d) : Negacyclic ℤ d :=
  polyDecomp b ℓ ct.mask ⬝ᵥ e₀ + polyDecomp b ℓ ct.body ⬝ᵥ e₁

/-- Exact RGSW external-product phase identity: whenever `q ≤ 2 ^ (ℓ * b)`,
`(rgswExternalProduct b ℓ C ct).phase s = m * ct.phase s + castPoly (rgswExtNoise ...)`. -/
theorem phase_rgswExternalProduct {d q : ℕ} [NeZero q] (b ℓ : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (s m : Negacyclic (ZMod q) d) (C : RGSWCiphertext d q ℓ)
    (e₀ e₁ : Fin ℓ → Negacyclic ℤ d) (hC : IsRGSW b s m C e₀ e₁) (ct : Ciphertext d q) :
    (rgswExternalProduct b ℓ C ct).phase s =
      m * ct.phase s + castPoly (rgswExtNoise b ℓ ct e₀ e₁) := by
  have hsplit : rgswExternalProduct b ℓ C ct =
      -keySwitch b ℓ ⟨C.maskPart⟩ ⟨ct.mask, 0⟩ + -keySwitch b ℓ ⟨C.bodyPart⟩ ⟨ct.body, 0⟩ := by
    ext <;> simp [rgswExternalProduct_eq, keySwitch, keySwitchWith]
  have h₁ := phase_keySwitch b ℓ hq s (-m * s) ⟨C.maskPart⟩ (fun j => castPoly (e₀ j))
    hC.1 ⟨ct.mask, 0⟩
  have h₂ := phase_keySwitch b ℓ hq s m ⟨C.bodyPart⟩ (fun j => castPoly (e₁ j))
    hC.2 ⟨ct.body, 0⟩
  rw [hsplit, Ciphertext.phase_add, Ciphertext.phase_neg, Ciphertext.phase_neg, h₁, h₂]
  simp only [Ciphertext.phase, rgswExtNoise, dotProduct, map_add, map_sum, map_mul]
  ring

/-- Sharp `ℓ_∞` noise bound for the RGSW external product: whenever
`‖e₀ j‖_∞, ‖e₁ j‖_∞ ≤ B_rgsw`, every coefficient of `rgswExtNoise` has absolute value at most
`2 * ℓ * d * (2 ^ b - 1) * B_rgsw`. -/
theorem abs_rgswExtNoise_le {d q : ℕ} (b ℓ B_rgsw : ℕ) (ct : Ciphertext d q)
    (e₀ e₁ : Fin ℓ → Negacyclic ℤ d)
    (he₀ : ∀ j i, |(e₀ j).coeffs i| ≤ B_rgsw) (he₁ : ∀ j i, |(e₁ j).coeffs i| ≤ B_rgsw)
    (i : Fin d) :
    |(rgswExtNoise b ℓ ct e₀ e₁).coeffs i| ≤ 2 * ℓ * d * (2 ^ b - 1 : ℕ) * B_rgsw := by
  have hb₀ := abs_dotProduct_le (abs_polyDecomp_le b ℓ ct.mask) he₀ i
  have hb₁ := abs_dotProduct_le (abs_polyDecomp_le b ℓ ct.body) he₁ i
  simp only [rgswExtNoise, Negacyclic.coeffs_add, Pi.add_apply]
  calc
    |(polyDecomp b ℓ ct.mask ⬝ᵥ e₀).coeffs i + (polyDecomp b ℓ ct.body ⬝ᵥ e₁).coeffs i|
        ≤ |(polyDecomp b ℓ ct.mask ⬝ᵥ e₀).coeffs i| +
            |(polyDecomp b ℓ ct.body ⬝ᵥ e₁).coeffs i| := abs_add_le _ _
    _ ≤ (ℓ * d * (2 ^ b - 1 : ℕ) * B_rgsw : ℤ) + (ℓ * d * (2 ^ b - 1 : ℕ) * B_rgsw : ℤ) :=
          add_le_add hb₀ hb₁
    _ = 2 * ℓ * d * (2 ^ b - 1 : ℕ) * B_rgsw := by ring

/-- Homomorphic CMux gate: `CMux(C, ct₀, ct₁) := ct₀ + C ⊡ (ct₁ - ct₀)`. -/
def rgswCMux {d q : ℕ} (b ℓ : ℕ) (C : RGSWCiphertext d q ℓ)
    (ct₀ ct₁ : Ciphertext d q) : Ciphertext d q :=
  ct₀ + rgswExternalProduct b ℓ C (ct₁ - ct₀)

theorem rgswCMux_eq {d q : ℕ} (b ℓ : ℕ) (C : RGSWCiphertext d q ℓ)
    (ct₀ ct₁ : Ciphertext d q) :
    rgswCMux b ℓ C ct₀ ct₁ = ct₀ + rgswExternalProduct b ℓ C (ct₁ - ct₀) := by
  rfl

/-- General RGSW CMux phase identity:
`(rgswCMux b ℓ C ct₀ ct₁).phase s = (1 - m) * ct₀.phase s + m * ct₁.phase s + e_ext`. -/
theorem phase_rgswCMux {d q : ℕ} [NeZero q] (b ℓ : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (s m : Negacyclic (ZMod q) d) (C : RGSWCiphertext d q ℓ)
    (e₀ e₁ : Fin ℓ → Negacyclic ℤ d) (hC : IsRGSW b s m C e₀ e₁)
    (ct₀ ct₁ : Ciphertext d q) :
    (rgswCMux b ℓ C ct₀ ct₁).phase s =
      (1 - m) * ct₀.phase s + m * ct₁.phase s +
        castPoly (rgswExtNoise b ℓ (ct₁ - ct₀) e₀ e₁) := by
  rw [rgswCMux_eq, Ciphertext.phase_add,
    phase_rgswExternalProduct b ℓ hq s m C e₀ e₁ hC (ct₁ - ct₀), Ciphertext.phase_sub]
  ring

/-- Boolean CMux phase and noise bound: when `C` encrypts `if bit then 1 else 0`, `rgswCMux`
selects `ct₁` (if `bit`) or `ct₀` (if `!bit`) with additive external-product noise at most
`2 * ℓ * d * (2 ^ b - 1) * B_rgsw`. -/
theorem phase_rgswCMux_bool {d q : ℕ} [NeZero q] (b ℓ B_rgsw : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b)) (s : Negacyclic (ZMod q) d) (bit : Bool)
    (C : RGSWCiphertext d q ℓ) (e₀ e₁ : Fin ℓ → Negacyclic ℤ d)
    (hC : IsRGSW b s (if bit then 1 else 0) C e₀ e₁)
    (he₀ : ∀ j i, |(e₀ j).coeffs i| ≤ B_rgsw) (he₁ : ∀ j i, |(e₁ j).coeffs i| ≤ B_rgsw)
    (ct₀ ct₁ : Ciphertext d q) :
    let e_ext := rgswExtNoise b ℓ (ct₁ - ct₀) e₀ e₁
    (rgswCMux b ℓ C ct₀ ct₁).phase s =
      (if bit then ct₁ else ct₀).phase s + castPoly e_ext ∧
    ∀ i : Fin d, |e_ext.coeffs i| ≤ 2 * ℓ * d * (2 ^ b - 1 : ℕ) * B_rgsw := by
  refine ⟨?_, abs_rgswExtNoise_le b ℓ B_rgsw (ct₁ - ct₀) e₀ e₁ he₀ he₁⟩
  rw [phase_rgswCMux b ℓ hq s (if bit then 1 else 0) C e₀ e₁ hC ct₀ ct₁]
  cases bit <;> simp

end Cslib.Crypto.RLWE
