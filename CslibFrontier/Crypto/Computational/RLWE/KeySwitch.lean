/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.Automorphism

import CslibFrontier.Foundations.Data.Nat.Radix

/-!
# Base-`2^b` Gadget Decomposition and RLWE Key-Switching

Formalizes base-`2^b` gadget decomposition and RLWE key-switching (including Galois automorphism
key-switching) over `Negacyclic (ZMod q) d` for arbitrary `[NeZero q]`:

1. **Base-`2^b` polynomial gadget decomposition** (`polyDecomp`, `abs_polyDecomp_le`,
   `polyDecomp_recompose`): least-significant-first digit decomposition of
   `a : Negacyclic (ZMod q) d` into `ℓ` integer negacyclic polynomials with every coefficient in
   `[0, 2^b - 1]` and exact modular recomposition whenever `q ≤ 2 ^ (ℓ * b)`.
2. **RLWE ciphertexts and phase** (`Ciphertext`, `Ciphertext.phase`, `Ciphertext.mulConst`,
   `Ciphertext.mapAut`): structured RLWE ciphertexts `(mask, body)` over `Negacyclic (ZMod q) d`
   with decryption phase `body - mask * s` and linearity/automorphism identities.
3. **Key-switching and automorphism key-switching** (`KeySwitchKey`, `IsKSK`, `kskEncrypt`,
   `isKSK_kskEncrypt`, `keySwitchWith`, `keySwitch`, `automorphKeySwitch`, `abs_dotProduct_le`,
   `phase_keySwitchWith`, `phase_keySwitch`, `phase_keySwitch_noise_le`,
   `phase_automorphKeySwitch`, `phase_automorphKeySwitch_noise_le`):
   key switching with a caller-supplied digit vector and its phase identity for arbitrary gadget
   weights, and for base-`2^b` digits exact modular phase identities for arbitrary KSK error
   polynomials (supporting both standard and `t`-scaled BGV key-switching keys) and the explicit
   `ℓ_∞` noise bound `‖u ⬝ᵥ e‖_∞ ≤ ℓ * d * (2^b - 1) * B_ksk`.

## Scope

This module provides deterministic algebraic phase identities and `ℓ_∞` noise bounds for RLWE
key-switching and automorphism key-switching; no primary-source theorem/section locators or
`register_result` entries are claimed. Key generation sampling, RLWE/Module-LWE IND-CPA security,
and circular/KDM assumptions for key-switching keys belong to scheme modules stacked on this API.

## Main definitions

* `Cslib.Crypto.RLWE.polyDecomp`: base-`2^b` digit decomposition of a negacyclic polynomial.
* `Cslib.Crypto.RLWE.Ciphertext`, `Cslib.Crypto.RLWE.Ciphertext.phase`,
  `Cslib.Crypto.RLWE.Ciphertext.mulConst`, `Cslib.Crypto.RLWE.Ciphertext.mapAut`,
  `Cslib.Crypto.RLWE.materializePoly`, `Cslib.Crypto.RLWE.materializeCiphertext`: RLWE ciphertext
  record, decryption phase, plaintext-polynomial scaling, Galois automorphism action, and
  `Vector`-backed coefficient/ciphertext materialization helpers.
* `Cslib.Crypto.RLWE.KeySwitchKey`, `Cslib.Crypto.RLWE.IsKSK`, `Cslib.Crypto.RLWE.kskEncrypt`,
  `Cslib.Crypto.RLWE.keySwitchWith`, `Cslib.Crypto.RLWE.keySwitch`,
  `Cslib.Crypto.RLWE.automorphKeySwitch`: base-`2^b` key-switching key, its key relation with
  integer errors, constructor, general and base-`2^b` key-switching, and automorphism
  key-switching.

## Main results

* `Cslib.Crypto.RLWE.abs_polyDecomp_le`, `Cslib.Crypto.RLWE.polyDecomp_recompose`: sharp
  `≤ 2^b - 1` digit bound and exact recomposition under `q ≤ 2 ^ (ℓ * b)`.
* `Cslib.Crypto.RLWE.Ciphertext.phase_add`, `Cslib.Crypto.RLWE.Ciphertext.phase_sub`,
  `Cslib.Crypto.RLWE.Ciphertext.phase_neg`, `Cslib.Crypto.RLWE.Ciphertext.phase_smul`,
  `Cslib.Crypto.RLWE.Ciphertext.phase_mulConst`, `Cslib.Crypto.RLWE.Ciphertext.phase_mapAut`,
  `Cslib.Crypto.RLWE.materializePoly_eq`, `Cslib.Crypto.RLWE.materializeCiphertext_eq`:
  linearity, plaintext scaling, Galois automorphism compatibility of `Ciphertext.phase`, and
  equality proofs for `materializePoly` and `materializeCiphertext`.
* `Cslib.Crypto.RLWE.abs_dotProduct_le`: `ℓ_∞` bound `‖u ⬝ᵥ e‖_∞ ≤ ℓ * d * B_u * B_e` for integer
  negacyclic polynomial dot products.
* `Cslib.Crypto.RLWE.IsKSK.sum_decomp_body`,
  `Cslib.Crypto.RLWE.phase_keySwitchWith`, `Cslib.Crypto.RLWE.phase_keySwitch`,
  `Cslib.Crypto.RLWE.phase_keySwitch_noise_le`: key-entry body expansion under `IsKSK`, general and
  modular key-switching phase identities (supporting arbitrary KSK error polynomials), and
  integer-lifted noise bound `≤ ℓ * d * (2^b - 1) * B_ksk`.
* `Cslib.Crypto.RLWE.phase_automorphKeySwitch`,
  `Cslib.Crypto.RLWE.phase_automorphKeySwitch_noise_le`: automorphism key-switching phase identity
  and explicit `ℓ_∞` noise bound.
* `Cslib.Crypto.RLWE.isKSK_kskEncrypt`: unconditional `IsKSK` validity for `kskEncrypt`.

## References

Background references for gadget decomposition and RLWE/automorphism key-switching (primary PDFs
were not locally inspected for internal theorem/section locators):

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ITCS 2012 / ACM TOCT 2014.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], EUROCRYPT 2012.
* [C. Gentry, S. Halevi, and N. P. Smart, *Homomorphic Evaluation of the AES
  Circuit*][GentryHaleviSmart2012b], CRYPTO 2012.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib
open scoped Matrix

/-! ### Base-`2^b` Polynomial Gadget Decomposition -/

/-- Least-significant-first base-`2^b` digit decomposition of `a : Negacyclic (ZMod q) d` into `ℓ`
integer negacyclic polynomials. Recomposition is exact whenever `q ≤ 2 ^ (ℓ * b)`. -/
@[expose] def polyDecomp {d q : ℕ} (b ℓ : ℕ) (a : Negacyclic (ZMod q) d) :
    Fin ℓ → Negacyclic ℤ d :=
  fun j => Negacyclic.ofCoeffs fun i => ↑(((a.coeffs i).val / 2 ^ (j.val * b)) % 2 ^ b)

@[simp] theorem coeffs_polyDecomp {d q : ℕ} (b ℓ : ℕ) (a : Negacyclic (ZMod q) d)
    (j : Fin ℓ) (i : Fin d) :
    (polyDecomp b ℓ a j).coeffs i = ↑(((a.coeffs i).val / 2 ^ (j.val * b)) % 2 ^ b) := rfl

/-- Every coefficient of every base-`2^b` digit polynomial has absolute value at most
`2 ^ b - 1`. -/
theorem abs_polyDecomp_le {d q : ℕ} (b ℓ : ℕ) (a : Negacyclic (ZMod q) d)
    (j : Fin ℓ) (i : Fin d) :
    |(polyDecomp b ℓ a j).coeffs i| ≤ (2 ^ b - 1 : ℕ) := by
  rw [coeffs_polyDecomp, abs_of_nonneg (Int.natCast_nonneg _)]
  exact Int.ofNat_le.mpr (Nat.le_sub_one_of_lt (Nat.mod_lt _ (Nat.two_pow_pos b)))

/-- Exact base-`2^b` recomposition: for arbitrary `[NeZero q]` with `q ≤ 2 ^ (ℓ * b)`, weighting
`polyDecomp b ℓ a` by powers `2 ^ (j * b)` recovers `a`. -/
theorem polyDecomp_recompose {d q : ℕ} [NeZero q] (b ℓ : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (a : Negacyclic (ZMod q) d) :
    (∑ j : Fin ℓ, (2 ^ (j.val * b) : ZMod q) • castPoly (polyDecomp b ℓ a j)) = a := by
  ext i
  obtain ⟨x, hx, hval⟩ := Nat.exists_ofDigits_ofFn (B := 2 ^ b) (d := ℓ)
    ((ZMod.val_lt (a.coeffs i)).trans_le (hq.trans_eq (by rw [mul_comm, pow_mul])))
  have hcast := congrArg (Nat.cast (R := ZMod q)) (Nat.ofDigits_ofFn_eq_sum (2 ^ b) x ▸ hval)
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_zmod_val,
    ← pow_mul] at hcast
  simp only [Negacyclic.coeffs_sum, Finset.sum_apply, Negacyclic.coeffs_smul, Pi.smul_apply,
    coeffs_mapPoly, Int.coe_castRingHom, coeffs_polyDecomp, smul_eq_mul, Int.cast_natCast]
  rw [← hval]
  conv_rhs => rw [← hcast]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm j.val b, pow_mul, pow_mul, Nat.ofDigits_ofFn_div_mod x hx j, mul_comm]

/-! ### RLWE Ciphertexts, Phase, Key-Switching, and Automorphism Key-Switching -/

/-- An RLWE ciphertext `(mask, body)` over `Negacyclic (ZMod q) d` encrypting `m` under secret `s`
when `body - mask * s = m + e`. -/
@[ext]
structure Ciphertext (d q : ℕ) where
  /-- The public mask polynomial `a ∈ Negacyclic (ZMod q) d`. -/
  mask : Negacyclic (ZMod q) d
  /-- The ciphertext body `b = a * s + m + e ∈ Negacyclic (ZMod q) d`. -/
  body : Negacyclic (ZMod q) d

namespace Ciphertext

instance {d q : ℕ} : Zero (Ciphertext d q) := ⟨⟨0, 0⟩⟩
instance {d q : ℕ} : Add (Ciphertext d q) :=
  ⟨fun c₁ c₂ => ⟨c₁.mask + c₂.mask, c₁.body + c₂.body⟩⟩
instance {d q : ℕ} : Neg (Ciphertext d q) := ⟨fun c => ⟨-c.mask, -c.body⟩⟩
instance {d q : ℕ} : Sub (Ciphertext d q) :=
  ⟨fun c₁ c₂ => ⟨c₁.mask - c₂.mask, c₁.body - c₂.body⟩⟩
instance {d q : ℕ} : SMul (ZMod q) (Ciphertext d q) :=
  ⟨fun r c => ⟨r • c.mask, r • c.body⟩⟩
instance {d q : ℕ} [NeZero q] : Fintype (Ciphertext d q) :=
  Fintype.ofEquiv (Negacyclic (ZMod q) d × Negacyclic (ZMod q) d)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun ct => (ct.mask, ct.body)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

@[simp] theorem mask_zero {d q : ℕ} : (0 : Ciphertext d q).mask = 0 := rfl
@[simp] theorem body_zero {d q : ℕ} : (0 : Ciphertext d q).body = 0 := rfl
@[simp] theorem mask_add {d q : ℕ} (c₁ c₂ : Ciphertext d q) :
    (c₁ + c₂).mask = c₁.mask + c₂.mask := rfl
@[simp] theorem body_add {d q : ℕ} (c₁ c₂ : Ciphertext d q) :
    (c₁ + c₂).body = c₁.body + c₂.body := rfl
@[simp] theorem mask_sub {d q : ℕ} (c₁ c₂ : Ciphertext d q) :
    (c₁ - c₂).mask = c₁.mask - c₂.mask := rfl
@[simp] theorem body_sub {d q : ℕ} (c₁ c₂ : Ciphertext d q) :
    (c₁ - c₂).body = c₁.body - c₂.body := rfl
@[simp] theorem mask_neg {d q : ℕ} (c : Ciphertext d q) : (-c).mask = -c.mask := rfl
@[simp] theorem body_neg {d q : ℕ} (c : Ciphertext d q) : (-c).body = -c.body := rfl
@[simp] theorem mask_smul {d q : ℕ} (r : ZMod q) (c : Ciphertext d q) :
    (r • c).mask = r • c.mask := rfl
@[simp] theorem body_smul {d q : ℕ} (r : ZMod q) (c : Ciphertext d q) :
    (r • c).body = r • c.body := rfl

/-- Scale an RLWE ciphertext componentwise by a plaintext ring polynomial `c`. -/
@[expose] def mulConst {d q : ℕ} (c : Negacyclic (ZMod q) d) (ct : Ciphertext d q) :
    Ciphertext d q where
  mask := c * ct.mask
  body := c * ct.body

/-- Apply the Galois automorphism `τ_k` componentwise to an RLWE ciphertext. -/
@[expose] def mapAut {d q : ℕ} (k : ℕ) (hk : Odd k) (ct : Ciphertext d q) :
    Ciphertext d q where
  mask := galoisAutomorph k hk ct.mask
  body := galoisAutomorph k hk ct.body

/-- The decryption phase `ct.body - ct.mask * s` of an RLWE ciphertext `ct` under secret `s`. -/
@[expose] def phase {d q : ℕ} (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q) :
    Negacyclic (ZMod q) d :=
  ct.body - ct.mask * s

@[simp] theorem phase_zero {d q : ℕ} (s : Negacyclic (ZMod q) d) :
    phase s (0 : Ciphertext d q) = 0 := by
  simp [phase]

theorem phase_add {d q : ℕ} (s : Negacyclic (ZMod q) d) (ct₁ ct₂ : Ciphertext d q) :
    phase s (ct₁ + ct₂) = phase s ct₁ + phase s ct₂ := by
  simp only [phase, mask_add, body_add]
  ring

theorem phase_sub {d q : ℕ} (s : Negacyclic (ZMod q) d) (ct₁ ct₂ : Ciphertext d q) :
    phase s (ct₁ - ct₂) = phase s ct₁ - phase s ct₂ := by
  simp only [phase, mask_sub, body_sub]
  ring

theorem phase_neg {d q : ℕ} (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q) :
    phase s (-ct) = -phase s ct := by
  simp only [phase, mask_neg, body_neg]
  ring

theorem phase_smul {d q : ℕ} (s : Negacyclic (ZMod q) d) (c : ZMod q) (ct : Ciphertext d q) :
    phase s (c • ct) = c • phase s ct := by
  simp only [phase, mask_smul, body_smul, smul_sub, smul_mul_assoc]

theorem phase_mulConst {d q : ℕ} (s c : Negacyclic (ZMod q) d) (ct : Ciphertext d q) :
    phase s (mulConst c ct) = c * phase s ct := by
  simp only [phase, mulConst]
  ring

theorem phase_mapAut {d q : ℕ} (k : ℕ) (hk : Odd k)
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q) :
    phase (galoisAutomorph k hk s) (mapAut k hk ct) = galoisAutomorph k hk (phase s ct) := by
  simp only [phase, mapAut, map_sub, map_mul]

end Ciphertext

/-- Materialize the coefficient function of a `Negacyclic` polynomial into a `Vector` buffer to
avoid stacking unmemoized closures during compiled evaluation. -/
@[expose] def materializePoly {R : Type*} {d : ℕ} (p : Negacyclic R d) : Negacyclic R d :=
  Negacyclic.ofCoeffs (Vector.ofFn p.coeffs).get

/-- `materializePoly` is extensionally equal to the identity on `Negacyclic R d`. -/
theorem materializePoly_eq {R : Type*} {d : ℕ} (p : Negacyclic R d) :
    materializePoly p = p :=
  Negacyclic.ext (funext fun j => Vector.getElem_ofFn j.isLt)

/-- Materialize both coefficient functions of an RLWE ciphertext via `materializePoly`. -/
@[expose] def materializeCiphertext {d q : ℕ} (ct : Ciphertext d q) : Ciphertext d q :=
  ⟨materializePoly ct.mask, materializePoly ct.body⟩

/-- `materializeCiphertext` is extensionally equal to the identity on `Ciphertext d q`. -/
theorem materializeCiphertext_eq {d q : ℕ} (ct : Ciphertext d q) :
    materializeCiphertext ct = ct := by
  cases ct
  simp only [materializeCiphertext, materializePoly_eq]

/-- A base-`2^b` RLWE key-switching key of length `ℓ`, storing `ℓ` RLWE ciphertexts encrypting
`2^(j * b) • s_in` under the target secret `s`. -/
structure KeySwitchKey (d q ℓ : ℕ) where
  /-- The `ℓ` key-switching ciphertexts, indexed by gadget digit position `j : Fin ℓ`. -/
  entries : Fin ℓ → Ciphertext d q

instance {d q ℓ : ℕ} [NeZero q] : Finite (KeySwitchKey d q ℓ) :=
  Finite.of_injective KeySwitchKey.entries fun ⟨_⟩ ⟨_⟩ h => congrArg KeySwitchKey.mk h

/-- `ksk` is a base-`2^b` key-switching key from `s_in` to `s` with integer error polynomials
`e_int`: `(ksk.entries j).phase s = 2^(j * b) • s_in + castPoly (e_int j)` for every digit `j`.
Keys whose errors carry a scale (such as `t • e`) use the scaled polynomials as `e_int`. -/
@[expose] def IsKSK {d q ℓ : ℕ} (b : ℕ) (s s_in : Negacyclic (ZMod q) d)
    (ksk : KeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d) : Prop :=
  ∀ j : Fin ℓ, (ksk.entries j).phase s = (2 ^ (j.val * b) : ZMod q) • s_in + castPoly (e_int j)

/-- Construct a base-`2^b` key-switching key from `s_in` to `s` with masks `a` and integer error
polynomials `e`. -/
@[expose] def kskEncrypt {d q ℓ : ℕ} (b : ℕ) (s s_in : Negacyclic (ZMod q) d)
    (a : Fin ℓ → Negacyclic (ZMod q) d) (e : Fin ℓ → Negacyclic ℤ d) :
    KeySwitchKey d q ℓ :=
  ⟨fun j => ⟨a j, a j * s + (2 ^ (j.val * b) : ZMod q) • s_in + castPoly (e j)⟩⟩

/-- `kskEncrypt` satisfies `IsKSK` unconditionally. -/
theorem isKSK_kskEncrypt {d q ℓ : ℕ} (b : ℕ) (s s_in : Negacyclic (ZMod q) d)
    (a : Fin ℓ → Negacyclic (ZMod q) d) (e : Fin ℓ → Negacyclic ℤ d) :
    IsKSK b s s_in (kskEncrypt b s s_in a e) e := fun j => by
  simp only [kskEncrypt, Ciphertext.phase]
  ring

/-- RLWE key-switching of `ct` using a caller-supplied digit vector `u` and key-switching key
`ksk`. The mask of `ct` is not read: the caller chooses `u`, typically a digit decomposition of
`ct.mask`. -/
@[expose] def keySwitchWith {d q ℓ : ℕ} (ksk : KeySwitchKey d q ℓ)
    (u : Fin ℓ → Negacyclic ℤ d) (ct : Ciphertext d q) : Ciphertext d q where
  mask := -∑ j : Fin ℓ, castPoly (u j) * (ksk.entries j).mask
  body := ct.body - ∑ j : Fin ℓ, castPoly (u j) * (ksk.entries j).body

/-- Base-`2^b` RLWE key-switching of `ct` using key-switching key `ksk`. -/
@[expose] def keySwitch {d q : ℕ} (b ℓ : ℕ) (ksk : KeySwitchKey d q ℓ)
    (ct : Ciphertext d q) : Ciphertext d q :=
  keySwitchWith ksk (polyDecomp b ℓ ct.mask) ct

/-- Apply Galois automorphism `τ_k` componentwise to an RLWE ciphertext and key-switch from
`τ_k(s)` back to `s` via `ksk`. -/
@[expose] def automorphKeySwitch {d q : ℕ} (b ℓ : ℕ)
    (k : ℕ) (hk : Odd k) (ksk : KeySwitchKey d q ℓ) (ct : Ciphertext d q) : Ciphertext d q :=
  keySwitch b ℓ ksk (ct.mapAut k hk)

/-- `ℓ_∞` bound for the dot product `u ⬝ᵥ e` of integer negacyclic polynomial vectors:
if `‖u j‖_∞ ≤ B_u` and `‖e j‖_∞ ≤ B_e`, then `‖u ⬝ᵥ e‖_∞ ≤ ℓ * d * B_u * B_e`. -/
theorem abs_dotProduct_le {d ℓ B_u B_e : ℕ} {u e : Fin ℓ → Negacyclic ℤ d}
    (hu : ∀ j i, |(u j).coeffs i| ≤ B_u) (he : ∀ j i, |(e j).coeffs i| ≤ B_e) (i : Fin d) :
    |(u ⬝ᵥ e).coeffs i| ≤ ℓ * d * B_u * B_e := by
  have h := congrArg (fun p => p.coeffs i)
    (Negacyclic.ofCoeffs_innerPoly (fun j => (u j).coeffs) (fun j => (e j).coeffs))
  simp only [Function.comp_def, Negacyclic.ofCoeffs_coeffs] at h
  exact h ▸ abs_innerPoly_le hu he i

/-- Expanding a base-`2^b` digit combination of `IsKSK` ciphertext bodies yields the mask
combination times `s`, plus `c * s'`, plus the cast integer error dot product. -/
theorem IsKSK.sum_decomp_body {d q b ℓ : ℕ} [NeZero q] (hq : q ≤ 2 ^ (ℓ * b))
    {s s' : Negacyclic (ZMod q) d} {ksk : KeySwitchKey d q ℓ} {e : Fin ℓ → Negacyclic ℤ d}
    (hksk : IsKSK b s s' ksk e) (c : Negacyclic (ZMod q) d) :
    ∑ j : Fin ℓ, castPoly (polyDecomp b ℓ c j) * (ksk.entries j).body =
      (∑ j : Fin ℓ, castPoly (polyDecomp b ℓ c j) * (ksk.entries j).mask) * s +
        c * s' + castPoly (polyDecomp b ℓ c ⬝ᵥ e) := by
  have hb (j : Fin ℓ) : (ksk.entries j).body =
      (ksk.entries j).mask * s + (2 ^ (j.val * b) : ZMod q) • s' + castPoly (e j) := by
    have h := hksk j
    simp only [Ciphertext.phase] at h
    linear_combination h
  simp only [hb, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul,
    mul_smul_comm, ← smul_mul_assoc, polyDecomp_recompose b ℓ hq c, dotProduct, map_sum, map_mul]

/-- General RLWE key-switching phase identity for arbitrary gadget weights `g` and digit polynomials
`u`: if every key entry has phase `g j • s_in + e j` under `s`, the switched phase is
`ct.phase s_in` plus the recomposition residual `ct.mask - ∑ j, g j • castPoly (u j)` times `s_in`,
minus `∑ j, castPoly (u j) * e j`. The residual vanishes when `u` recomposes `ct.mask` under `g`. -/
theorem phase_keySwitchWith {d q ℓ : ℕ} (g : Fin ℓ → ZMod q)
    (s s_in : Negacyclic (ZMod q) d) (ksk : KeySwitchKey d q ℓ)
    (u : Fin ℓ → Negacyclic ℤ d) (e : Fin ℓ → Negacyclic (ZMod q) d)
    (hksk : ∀ j : Fin ℓ, (ksk.entries j).phase s = g j • s_in + e j)
    (ct : Ciphertext d q) :
    (keySwitchWith ksk u ct).phase s =
      ct.phase s_in + (ct.mask - ∑ j : Fin ℓ, g j • castPoly (u j)) * s_in -
        ∑ j : Fin ℓ, castPoly (u j) * e j := by
  simp only [Ciphertext.phase] at hksk
  simp only [Ciphertext.phase, keySwitchWith, neg_mul, sub_neg_eq_add, Finset.sum_mul]
  have hsum : (∑ j : Fin ℓ, castPoly (q := q) (u j) * (ksk.entries j).body) -
      (∑ j : Fin ℓ, castPoly (q := q) (u j) * (ksk.entries j).mask * s) =
      (∑ j : Fin ℓ, g j • castPoly (q := q) (u j)) * s_in +
        ∑ j : Fin ℓ, castPoly (q := q) (u j) * e j := by
    simp only [← Finset.sum_sub_distrib, mul_assoc, ← mul_sub, hksk, mul_add,
      Finset.sum_add_distrib, mul_smul_comm, ← smul_mul_assoc, ← Finset.sum_mul]
  linear_combination -hsum

/-- Exact RLWE key-switching phase identity over arbitrary `[NeZero q]` with `q ≤ 2 ^ (ℓ * b)`:
holds for arbitrary modular KSK error polynomials `e j` (supporting both standard and `t`-scaled
BGV key-switching keys). -/
theorem phase_keySwitch {d q : ℕ} [NeZero q] (b ℓ : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (s s_in : Negacyclic (ZMod q) d) (ksk : KeySwitchKey d q ℓ)
    (e : Fin ℓ → Negacyclic (ZMod q) d)
    (hksk : ∀ j : Fin ℓ,
      (ksk.entries j).phase s = (2 ^ (j.val * b) : ZMod q) • s_in + e j)
    (ct : Ciphertext d q) :
    (keySwitch b ℓ ksk ct).phase s =
      ct.phase s_in - ∑ j : Fin ℓ, castPoly (polyDecomp b ℓ ct.mask j) * e j := by
  rw [keySwitch, phase_keySwitchWith _ s s_in ksk _ e hksk ct,
    polyDecomp_recompose b ℓ hq ct.mask, sub_self, zero_mul, add_zero]

/-- Integer-lifted RLWE key-switching phase identity and `ℓ_∞` noise upper bound
`‖e_ks‖_∞ ≤ ℓ * d * (2 ^ b - 1) * B_ksk`. -/
theorem phase_keySwitch_noise_le {d q : ℕ} [NeZero q] (b ℓ B_ksk : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b))
    (s s_in : Negacyclic (ZMod q) d) (ksk : KeySwitchKey d q ℓ)
    (e_int : Fin ℓ → Negacyclic ℤ d) (hksk : IsKSK b s s_in ksk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk) (ct : Ciphertext d q) :
    let e_ks := polyDecomp b ℓ ct.mask ⬝ᵥ e_int
    (keySwitch b ℓ ksk ct).phase s = ct.phase s_in - castPoly e_ks ∧
      ∀ i : Fin d, |e_ks.coeffs i| ≤ ℓ * d * (2 ^ b - 1 : ℕ) * B_ksk := by
  refine ⟨?_, fun i => abs_dotProduct_le (abs_polyDecomp_le b ℓ ct.mask) he i⟩
  simpa only [dotProduct, map_sum, map_mul] using
    phase_keySwitch b ℓ hq s s_in ksk (fun j => castPoly (e_int j)) hksk ct

/-- Modular phase identity for `automorphKeySwitch` with arbitrary KSK errors `e j`. -/
theorem phase_automorphKeySwitch {d q : ℕ} [NeZero q] (b ℓ : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b)) (k : ℕ) (hk : Odd k)
    (s : Negacyclic (ZMod q) d) (ksk : KeySwitchKey d q ℓ)
    (e : Fin ℓ → Negacyclic (ZMod q) d)
    (hksk : ∀ j : Fin ℓ,
      (ksk.entries j).phase s =
        (2 ^ (j.val * b) : ZMod q) • galoisAutomorph k hk s + e j)
    (ct : Ciphertext d q) :
    (automorphKeySwitch b ℓ k hk ksk ct).phase s =
      galoisAutomorph k hk (ct.phase s) -
        ∑ j : Fin ℓ, castPoly (polyDecomp b ℓ (galoisAutomorph k hk ct.mask) j) * e j := by
  have h := phase_keySwitch b ℓ hq s (galoisAutomorph k hk s) ksk e hksk (ct.mapAut k hk)
  rwa [Ciphertext.phase_mapAut] at h

/-- RLWE automorphism key-switching phase identity and `ℓ_∞` noise upper bound:
applying `automorphKeySwitch` yields phase `τ_k (ct.phase s) - castPoly e_ks` with
`‖e_ks‖_∞ ≤ ℓ * d * (2 ^ b - 1) * B_ksk`. -/
theorem phase_automorphKeySwitch_noise_le {d q : ℕ} [NeZero q] (b ℓ B_ksk : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b)) (k : ℕ) (hk : Odd k)
    (s : Negacyclic (ZMod q) d) (ksk : KeySwitchKey d q ℓ)
    (e_int : Fin ℓ → Negacyclic ℤ d)
    (hksk : IsKSK b s (galoisAutomorph k hk s) ksk e_int)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk) (ct : Ciphertext d q) :
    let e_ks := polyDecomp b ℓ (galoisAutomorph k hk ct.mask) ⬝ᵥ e_int
    (automorphKeySwitch b ℓ k hk ksk ct).phase s =
      galoisAutomorph k hk (ct.phase s) - castPoly e_ks ∧
      ∀ i : Fin d, |e_ks.coeffs i| ≤ ℓ * d * (2 ^ b - 1 : ℕ) * B_ksk := by
  have h := phase_keySwitch_noise_le b ℓ B_ksk hq s (galoisAutomorph k hk s) ksk e_int hksk he
    (ct.mapAut k hk)
  rwa [Ciphertext.phase_mapAut] at h

end Cslib.Crypto.RLWE
