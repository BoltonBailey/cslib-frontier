/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.CenterLift
public import CslibFrontier.Crypto.Computational.RLWE.Tensor

/-!
# BGV Core Encryption, Decryption, and Homomorphic Operations

Core algebraic primitives and deterministic `ℓ_∞` noise bounds for the Ring-LWE
Brakerski–Gentry–Vaikuntanathan (BGV) scheme over `R_q = ℤ_q[X] / (X^d + 1)`:

1. **LSB encryption/decryption** (`encryptMod`, `encrypt`, `decrypt` through the shared
   `Cslib.Crypto.RLWE.centerLiftPoly`, `decrypt_of_phase`, `decrypt_correct`, `decrypt_encrypt`):
   shares the modular-error encryption operation `encryptMod` with `Security` (specialized via
   `castPoly` to integer-error `encrypt`), recovering `m ∈ R_t` whenever the integer phase
   representative `v` satisfies `2 * ‖v‖_∞ < q`.
2. **`t`-scaled key-switching keys & homomorphic operations** (`add_correct`,
   `mul_phase_and_noise_le`, `automorphKeySwitch_phase_and_noise_le`): keys satisfy the shared
   `Cslib.Crypto.RLWE.IsKSK` with `t`-scaled errors `t • e_int j`, and multiplication is the shared
   `Cslib.Crypto.RLWE.mulRelin`; exact
   phase identities and sharp `ℓ_∞` noise bounds for ciphertext addition `ct₁ + ct₂`,
   multiplication + relinearization, and Galois automorphism key-switching using base-`2^b` gadget
   digits bounded by `2^b - 1`:
   - addition (`ct₁ + ct₂`): `‖v_add‖_∞ ≤ B₁ + B₂`;
   - multiplication + relinearization: `‖v_mul‖_∞ ≤ d * B₁ * B₂ + t * ℓ * d * (2^b - 1) * B_ksk`;
   - Galois automorphism key-switching: `‖v_aut‖_∞ ≤ B + t * ℓ * d * (2^b - 1) * B_ksk`.

## Scope

This module provides deterministic algebraic correctness and worst-case `ℓ_∞` noise bounds for
single-level BGV operations; modulus switching (`ModSwitch`), conditional leveled evaluation
(`Leveled`), and fixed-message confidentiality reductions (`Security`) live in sibling modules.
Full-scheme parameter/key generation, compactness, adaptive public-key CPA security, and uniform
polynomial runtime certificates belong to the [packed BFV/BGV roadmap
objective](https://github.com/cslib-community/cslib-frontier/blob/main/roadmap/cryptography.md).
No primary-source internal theorem/section locators or `register_result` entries are claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BGV.encryptMod`, `Cslib.Crypto.RLWE.BGV.encrypt`,
  `Cslib.Crypto.RLWE.BGV.decrypt`: shared modular-error LSB BGV encryption, its integer-error
  specialization, and bounded-noise decryption.

## Main results

* `Cslib.Crypto.RLWE.BGV.abs_natSmul_coeffs_le`, `Cslib.Crypto.RLWE.BGV.abs_encrypt_phase_le`:
  scaling an integer polynomial by `t` and bounding fresh encryption phase
  `centerLiftPoly m + t • e` by `t / 2 + t * B_e`.
* `Cslib.Crypto.RLWE.BGV.decrypt_correct`, `Cslib.Crypto.RLWE.BGV.decrypt_encrypt`,
  `Cslib.Crypto.RLWE.BGV.phase_encrypt_add_shift`,
  `Cslib.Crypto.RLWE.BGV.sub_natSmul_ne_self_of_not_dvd`: bounded-noise BGV decryption correctness
  under `2 * ‖v‖_∞ < q`, the modular wrap-around phase identity under an additive `⌊q / t⌋ • u`
  error shift, and non-triviality of the shifted residue when `¬ t ∣ q`.
* `Cslib.Crypto.RLWE.BGV.add_phase_and_noise_le`, `Cslib.Crypto.RLWE.BGV.add_correct`: phase,
  noise bound, and decryption correctness for ciphertext addition `ct₁ + ct₂`.
* `Cslib.Crypto.RLWE.BGV.mul_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.BGV.mul_correct`: phase, sharp `ℓ_∞` noise bound, and decryption correctness
  for homomorphic multiplication with `t`-scaled relinearization.
* `Cslib.Crypto.RLWE.BGV.automorphKeySwitch_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.BGV.automorphKeySwitch_correct`: phase, sharp `ℓ_∞` noise bound, and
  decryption correctness for Galois automorphism key-switching with `t`-scaled keys.

## References

Background references for Ring-LWE BGV encryption, relinearization, and Galois automorphisms:

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ITCS 2012 / ACM TOCT 2014.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], EUROCRYPT 2012.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
-/

public section

namespace Cslib.Crypto.RLWE.BGV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE
open scoped Matrix

/-! ### Modular Cast Helpers -/

/-- `castPoly` intertwines `((c : ℕ) : ℤ) • _` with `(c : ZMod q) • _`. -/
theorem castPoly_smul_nat {d q : ℕ} (c : ℕ) (p : Negacyclic ℤ d) :
    castPoly (q := q) ((c : ℤ) • p) = (c : ZMod q) • castPoly (q := q) p := by
  simpa only [Int.coe_castRingHom, Int.cast_natCast] using
    mapPoly_smul (Int.castRingHom (ZMod q)) (c : ℤ) p

/-- Coefficientwise congruence modulo `t` is equivalent to equality under `castPoly (q := t)`. -/
theorem modEq_iff_castPoly_eq {d t : ℕ} (p₁ p₂ : Negacyclic ℤ d) :
    (∀ i : Fin d, p₁.coeffs i ≡ p₂.coeffs i [ZMOD t]) ↔
      castPoly (q := t) p₁ = castPoly (q := t) p₂ := by
  simp only [Negacyclic.ext_iff, funext_iff, coeffs_mapPoly, Int.coe_castRingHom,
    ZMod.intCast_eq_intCast_iff]

/-! ### Symmetric BGV Encryption and Decryption -/

/-- Symmetric BGV RLWE encryption of `m : Negacyclic (ZMod t) d` under secret `s`, mask `a`, and
modular error `e : Negacyclic (ZMod q) d`: produces
`{ mask := a, body := a * s + t • e + castPoly (centerLiftPoly m) }` over `Negacyclic (ZMod q) d`.
Shared across correctness (`encrypt` via `castPoly`) and confidentiality (`Security.encryptLaw`). -/
@[expose] def encryptMod (t : ℕ) {d q : ℕ} (s a e : Negacyclic (ZMod q) d)
    (m : Negacyclic (ZMod t) d) : Ciphertext d q where
  mask := a
  body := a * s + (t : ZMod q) • e + castPoly (centerLiftPoly m)

/-- Symmetric BGV RLWE encryption of `m : Negacyclic (ZMod t) d` under secret `s`, mask `a`, and
integer error `e : Negacyclic ℤ d`: specializes `encryptMod` to `castPoly e`. -/
@[expose] def encrypt (t : ℕ) {d q : ℕ} (s a : Negacyclic (ZMod q) d)
    (e : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d) : Ciphertext d q :=
  encryptMod t s a (castPoly e) m

/-- BGV decryption: centered lift of `ct.phase s = ct.body - ct.mask * s` into `(-q/2, q/2]`
reduced modulo `t`. -/
@[expose] def decrypt (t : ℕ) {d q : ℕ} (s : Negacyclic (ZMod q) d)
    (ct : Ciphertext d q) : Negacyclic (ZMod t) d :=
  castPoly (q := t) (centerLiftPoly (ct.phase s))

/-- Decryption phase of `encryptMod` is `(t : ZMod q) • e + castPoly (centerLiftPoly m)`. -/
@[simp] theorem phase_encryptMod (t : ℕ) {d q : ℕ} (s a e : Negacyclic (ZMod q) d)
    (m : Negacyclic (ZMod t) d) :
    (encryptMod t s a e m).phase s = (t : ZMod q) • e + castPoly (centerLiftPoly m) := by
  rw [Ciphertext.phase, encryptMod, add_assoc, add_sub_cancel_left]

/-- Decryption phase of a fresh BGV ciphertext is `castPoly (centerLiftPoly m + t • e)`. -/
@[simp] theorem phase_encrypt (t : ℕ) {d q : ℕ} (s a : Negacyclic (ZMod q) d)
    (e : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d) :
    (encrypt t s a e m).phase s = castPoly (centerLiftPoly m + (t : ℤ) • e) := by
  rw [encrypt, phase_encryptMod, map_add, castPoly_smul_nat, add_comm]

/-- General BGV decryption correctness: any ciphertext with phase `castPoly v` where `v` reduces
to `m` modulo `t` and satisfies `2 * ‖v‖_∞ < q` decrypts to `m`. -/
theorem decrypt_of_phase {d t q : ℕ} (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q)
    (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d) (hphase : ct.phase s = castPoly v)
    (hmod : castPoly (q := t) v = m) (hnoise : ∀ i : Fin d, 2 * |v.coeffs i| < q) :
    decrypt t s ct = m := by
  rw [decrypt, hphase, centerLiftPoly_castPoly_eq hnoise, hmod]

/-- BGV decryption correctness: if `ct.phase s = castPoly (m_int + t • e)` and
`2 * ‖m_int + t • e‖_∞ < q`, then `decrypt t s ct = castPoly (q := t) m_int`. -/
theorem decrypt_correct {d t q : ℕ}
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q) (m_int e : Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly (m_int + (t : ℤ) • e))
    (hnoise : ∀ i : Fin d, 2 * |(m_int + (t : ℤ) • e).coeffs i| < q) :
    decrypt t s ct = castPoly (q := t) m_int :=
  decrypt_of_phase s ct (m_int + (t : ℤ) • e) (castPoly (q := t) m_int) hphase
    (by rw [map_add, castPoly_smul_self, add_zero]) hnoise

/-- Scaling an integer polynomial by `t` scales its coefficient bound by `t`. -/
theorem abs_natSmul_coeffs_le {d t B : ℕ} {e : Negacyclic ℤ d}
    (he : ∀ i : Fin d, |e.coeffs i| ≤ B) (i : Fin d) : |((t : ℤ) • e).coeffs i| ≤ (t * B : ℕ) := by
  simpa only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul, Int.abs_natCast,
    Nat.cast_mul] using mul_le_mul_of_nonneg_left (he i) (Int.natCast_nonneg t)

/-- Coefficientwise `ℓ_∞` bound on a fresh BGV encryption phase `centerLiftPoly m + t • e`:
whenever `‖e‖_∞ ≤ B_e`, every coefficient has absolute value at most `t / 2 + t * B_e`. -/
theorem abs_encrypt_phase_le {d t B_e : ℕ} [NeZero t] (m : Negacyclic (ZMod t) d)
    {e : Negacyclic ℤ d} (he : ∀ i : Fin d, |e.coeffs i| ≤ B_e) (i : Fin d) :
    |(centerLiftPoly m + (t : ℤ) • e).coeffs i| ≤ (t / 2 + t * B_e : ℕ) := by
  simpa only [Negacyclic.coeffs_add, Pi.add_apply, Nat.cast_add] using
    (abs_add_le _ _).trans (add_le_add (abs_centerLiftPoly_le m i) (abs_natSmul_coeffs_le he i))

private theorem two_mul_abs_lt_of_le {a : ℤ} {B q : ℕ} (ha : |a| ≤ B) (hq : 2 * B < q) :
    2 * |a| < q := by
  omega

/-- Fresh BGV encryption decrypts to `m` whenever `‖e‖_∞ ≤ B_e` and
`2 * (t / 2 + t * B_e) < q`. -/
theorem decrypt_encrypt {d t q B_e : ℕ} [NeZero t]
    (s a : Negacyclic (ZMod q) d) (e : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d)
    (he : ∀ i : Fin d, |e.coeffs i| ≤ B_e) (hq : 2 * (t / 2 + t * B_e) < q) :
    decrypt t s (encrypt t s a e m) = m :=
  (decrypt_correct (t := t) s _ (centerLiftPoly m) e (phase_encrypt t s a e m) fun i =>
    two_mul_abs_lt_of_le (abs_encrypt_phase_le m he i) hq).trans (castPoly_centerLiftPoly m)

/-- Adding `⌊q / t⌋ • u` (with `‖u‖_∞ ≤ 1`) to a `B_e`-bounded BGV encryption error `e` yields the
exact phase representative `v = centerLiftPoly m + t • e - (q % t) • u` modulo `q`, reducing modulo
`t` to `m - (q : ZMod t) • castPoly u` with `‖v‖_∞ ≤ t / 2 + t * B_e + q % t`. -/
theorem phase_encrypt_add_shift {d t q B_e : ℕ} [NeZero t]
    (s a : Negacyclic (ZMod q) d) (e u : Negacyclic ℤ d)
    (he : ∀ i : Fin d, |e.coeffs i| ≤ B_e)
    (hu : ∀ i : Fin d, |u.coeffs i| ≤ 1)
    (m : Negacyclic (ZMod t) d) :
    let v : Negacyclic ℤ d :=
      centerLiftPoly m + (t : ℤ) • e - ((q % t : ℕ) : ℤ) • u
    (encrypt t s a (e + ((q / t : ℕ) : ℤ) • u) m).phase s = castPoly v ∧
      castPoly (q := t) v = m - (q : ZMod t) • castPoly u ∧
      ∀ i : Fin d, |v.coeffs i| ≤ ((t / 2 + t * B_e + q % t : ℕ) : ℤ) := by
  have hadd : ((t : ZMod q) * ((q / t : ℕ) : ZMod q)) + ((q % t : ℕ) : ZMod q) = 0 := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod, ZMod.natCast_self]
  refine ⟨?_, ?_, fun i => ?_⟩
  · rw [phase_encrypt, smul_add, ← add_assoc, map_add, castPoly_smul_nat, castPoly_smul_nat,
      smul_smul, eq_neg_of_add_eq_zero_left hadd, neg_smul, map_sub, castPoly_smul_nat,
      sub_eq_add_neg]
  · rw [map_sub, map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero, castPoly_smul_nat,
      ZMod.natCast_mod]
  · have h2 := abs_natSmul_coeffs_le (t := q % t) (B := 1)
      (by simpa only [Nat.cast_one] using hu) i
    rw [mul_one] at h2
    simpa only [Negacyclic.coeffs_sub, Pi.sub_apply, Nat.cast_add] using
      (abs_sub _ _).trans (add_le_add (abs_encrypt_phase_le m he i) h2)

/-- Subtracting `(q : ZMod t) • u` changes `m` whenever `u` has a unit coordinate `u.coeffs i = 1`
and `¬ t ∣ q`. -/
theorem sub_natSmul_ne_self_of_not_dvd {d t q : ℕ}
    (m u : Negacyclic (ZMod t) d) (i : Fin d) (hu : u.coeffs i = 1) (hdvd : ¬ t ∣ q) :
    m - (q : ZMod t) • u ≠ m := fun heq => by
  have h0 := congrArg (fun p : Negacyclic (ZMod t) d => p.coeffs i) (sub_eq_self.mp heq)
  simp only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, hu, mul_one,
    Negacyclic.coeffs_zero, Pi.zero_apply, ZMod.natCast_eq_zero_iff] at h0
  exact hdvd h0

/-! ### `t`-Scaled Key-Switching Keys and Homomorphic Operations -/

/-- Exact phase and `ℓ_∞` noise bound for ciphertext addition `ct₁ + ct₂`: noise adds to at most
`B₁ + B₂`. -/
theorem add_phase_and_noise_le {d t q B₁ B₂ : ℕ} (s : Negacyclic (ZMod q) d)
    (ct₁ ct₂ : Ciphertext d q) (v₁ v₂ : Negacyclic ℤ d) (m₁ m₂ : Negacyclic (ZMod t) d)
    (hph₁ : ct₁.phase s = castPoly v₁) (hph₂ : ct₂.phase s = castPoly v₂)
    (hm₁ : castPoly (q := t) v₁ = m₁) (hm₂ : castPoly (q := t) v₂ = m₂)
    (hv₁ : ∀ i : Fin d, |v₁.coeffs i| ≤ B₁) (hv₂ : ∀ i : Fin d, |v₂.coeffs i| ≤ B₂) :
    let v_add := v₁ + v₂
    (ct₁ + ct₂).phase s = castPoly v_add ∧ castPoly (q := t) v_add = m₁ + m₂ ∧
      ∀ i : Fin d, |v_add.coeffs i| ≤ (B₁ + B₂ : ℕ) :=
  ⟨by rw [Ciphertext.phase_add, hph₁, hph₂, map_add], by rw [map_add, hm₁, hm₂], fun i => by
    simpa only [Negacyclic.coeffs_add, Pi.add_apply, Nat.cast_add] using
      (abs_add_le _ _).trans (add_le_add (hv₁ i) (hv₂ i))⟩

/-- BGV homomorphic addition correctness: if `2 * (B₁ + B₂) < q`, then `ct₁ + ct₂` decrypts to
`m₁ + m₂`. -/
theorem add_correct {d t q B₁ B₂ : ℕ} (s : Negacyclic (ZMod q) d)
    (ct₁ ct₂ : Ciphertext d q) (v₁ v₂ : Negacyclic ℤ d) (m₁ m₂ : Negacyclic (ZMod t) d)
    (hph₁ : ct₁.phase s = castPoly v₁) (hph₂ : ct₂.phase s = castPoly v₂)
    (hm₁ : castPoly (q := t) v₁ = m₁) (hm₂ : castPoly (q := t) v₂ = m₂)
    (hv₁ : ∀ i : Fin d, |v₁.coeffs i| ≤ B₁) (hv₂ : ∀ i : Fin d, |v₂.coeffs i| ≤ B₂)
    (hq : 2 * (B₁ + B₂) < q) : decrypt t s (ct₁ + ct₂) = m₁ + m₂ :=
  let ⟨hph, hmod, hbd⟩ := add_phase_and_noise_le s ct₁ ct₂ v₁ v₂ m₁ m₂ hph₁ hph₂ hm₁ hm₂ hv₁ hv₂
  decrypt_of_phase s _ _ _ hph hmod fun i => two_mul_abs_lt_of_le (hbd i) hq

private theorem ksNoise_bound_comm {x : ℤ} {t ℓ d b B_ksk : ℕ}
    (hx : x ≤ ℓ * d * (2 ^ b - 1 : ℕ) * (t * B_ksk : ℕ)) :
    x ≤ (t * ℓ * d * (2 ^ b - 1) * B_ksk : ℕ) := by
  refine hx.trans_eq ?_
  push_cast
  ring

/-- Phase, residue, and key-switching noise of `mulRelin` under a `t`-scaled relinearization key
for `s^2 → s` (key errors `t • e_int j`): the integer phase is `v₁ * v₂ + t • e_ks`, it reduces to
`m₁ * m₂` modulo `t`, and `‖t • e_ks‖_∞ ≤ t * ℓ * d * (2^b - 1) * B_ksk`. Shared by the
natural-number bound `mul_phase_and_noise_le` and the real-valued leveled evaluator. -/
theorem mulRelin_phase_and_ksNoise_le {d t q : ℕ} [NeZero q] (b ℓ B_ksk : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) d) (rlk : KeySwitchKey d q ℓ)
    (e_int : Fin ℓ → Negacyclic ℤ d)
    (hrlk : IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_int j)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk) (ct₁ ct₂ : Ciphertext d q)
    (v₁ v₂ : Negacyclic ℤ d) (m₁ m₂ : Negacyclic (ZMod t) d)
    (hph₁ : ct₁.phase s = castPoly v₁) (hph₂ : ct₂.phase s = castPoly v₂)
    (hm₁ : castPoly (q := t) v₁ = m₁) (hm₂ : castPoly (q := t) v₂ = m₂) :
    let e_ks := polyDecomp b ℓ (ct₁.mask * ct₂.mask) ⬝ᵥ e_int
    (mulRelin b ℓ rlk ct₁ ct₂).phase s = castPoly (v₁ * v₂ + (t : ℤ) • e_ks) ∧
      castPoly (q := t) (v₁ * v₂ + (t : ℤ) • e_ks) = m₁ * m₂ ∧
      ∀ i : Fin d, |((t : ℤ) • e_ks).coeffs i| ≤ (t * ℓ * d * (2 ^ b - 1) * B_ksk : ℕ) := by
  obtain ⟨hph, hbd⟩ := relin_phase_and_noise_le b ℓ (t * B_ksk) hq s rlk ((t : ℤ) • e_int) hrlk
    (fun j => abs_natSmul_coeffs_le (he j)) (tensorMul ct₁ ct₂)
  rw [dotProduct_smul] at hph hbd
  exact ⟨by simpa only [mulRelin, phase_tensorMul, hph₁, hph₂, ← map_mul, ← map_add,
      show (tensorMul ct₁ ct₂).c2 = ct₁.mask * ct₂.mask by simp only [tensorMul]] using hph,
    by rw [map_add, map_mul, hm₁, hm₂, castPoly_smul_self, add_zero],
    fun i => ksNoise_bound_comm (hbd i)⟩

/-- BGV multiplication + relinearization phase and sharp `ℓ_∞` noise bound: under a `t`-scaled
relinearization key for `s^2 → s` (key errors `t • e_int j`), `mulRelin b ℓ rlk ct₁ ct₂` has
integer phase `v_mul = v₁ * v₂ + t • e_ks` with `v_mul ≡ m₁ * m₂ (mod t)` and
`‖v_mul‖_∞ ≤ d * B₁ * B₂ + t * ℓ * d * (2^b - 1) * B_ksk`. -/
theorem mul_phase_and_noise_le {d t q : ℕ} [NeZero q] (b ℓ B_ksk B₁ B₂ : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b))
    (s : Negacyclic (ZMod q) d) (rlk : KeySwitchKey d q ℓ)
    (e_int : Fin ℓ → Negacyclic ℤ d)
    (hrlk : IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_int j)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk) (ct₁ ct₂ : Ciphertext d q)
    (v₁ v₂ : Negacyclic ℤ d) (m₁ m₂ : Negacyclic (ZMod t) d)
    (hph₁ : ct₁.phase s = castPoly v₁) (hph₂ : ct₂.phase s = castPoly v₂)
    (hm₁ : castPoly (q := t) v₁ = m₁) (hm₂ : castPoly (q := t) v₂ = m₂)
    (hv₁ : ∀ i : Fin d, |v₁.coeffs i| ≤ B₁) (hv₂ : ∀ i : Fin d, |v₂.coeffs i| ≤ B₂) :
    let e_ks := polyDecomp b ℓ (ct₁.mask * ct₂.mask) ⬝ᵥ e_int
    let v_mul := v₁ * v₂ + (t : ℤ) • e_ks
    (mulRelin b ℓ rlk ct₁ ct₂).phase s = castPoly v_mul ∧
      castPoly (q := t) v_mul = m₁ * m₂ ∧
      ∀ i : Fin d, |v_mul.coeffs i| ≤ (d * B₁ * B₂ + t * ℓ * d * (2 ^ b - 1) * B_ksk : ℕ) := by
  obtain ⟨hph, hmod, hks⟩ := mulRelin_phase_and_ksNoise_le b ℓ B_ksk hq s rlk e_int hrlk he
    ct₁ ct₂ v₁ v₂ m₁ m₂ hph₁ hph₂ hm₁ hm₂
  exact ⟨hph, hmod, fun i => by
    simpa only [Negacyclic.coeffs_add, Pi.add_apply, Nat.cast_add] using (abs_add_le _ _).trans
      (add_le_add (by simpa only [Negacyclic.coeffs_mul, Nat.cast_mul] using
        abs_negacyclicMul_le hv₁ hv₂ i) (hks i))⟩

/-- BGV homomorphic multiplication correctness: whenever
`2 * (d * B₁ * B₂ + t * ℓ * d * (2^b - 1) * B_ksk) < q`, `mulRelin b ℓ rlk ct₁ ct₂` decrypts to
`m₁ * m₂`. -/
theorem mul_correct {d t q : ℕ} [NeZero q] (b ℓ B_ksk B₁ B₂ : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b)) (s : Negacyclic (ZMod q) d)
    (rlk : KeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d)
    (hrlk : IsKSK b s (s ^ 2) rlk fun j => (t : ℤ) • e_int j)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk)
    (ct₁ ct₂ : Ciphertext d q) (v₁ v₂ : Negacyclic ℤ d) (m₁ m₂ : Negacyclic (ZMod t) d)
    (hph₁ : ct₁.phase s = castPoly v₁) (hph₂ : ct₂.phase s = castPoly v₂)
    (hm₁ : castPoly (q := t) v₁ = m₁) (hm₂ : castPoly (q := t) v₂ = m₂)
    (hv₁ : ∀ i : Fin d, |v₁.coeffs i| ≤ B₁) (hv₂ : ∀ i : Fin d, |v₂.coeffs i| ≤ B₂)
    (hdec : 2 * (d * B₁ * B₂ + t * ℓ * d * (2 ^ b - 1) * B_ksk) < q) :
    decrypt t s (mulRelin b ℓ rlk ct₁ ct₂) = m₁ * m₂ :=
  let ⟨hph, hmod, hbd⟩ := mul_phase_and_noise_le b ℓ B_ksk B₁ B₂ hq s rlk e_int
    hrlk he ct₁ ct₂ v₁ v₂ m₁ m₂ hph₁ hph₂ hm₁ hm₂ hv₁ hv₂
  decrypt_of_phase s _ _ _ hph hmod fun i => two_mul_abs_lt_of_le (hbd i) hdec

/-- Exact phase and sharp `ℓ_∞` noise bound for `automorphKeySwitch` under a `t`-scaled
automorphism key-switching key. -/
theorem automorphKeySwitch_phase_and_noise_le {d t q : ℕ} [NeZero q]
    (b ℓ B_ksk B : ℕ) (hq : q ≤ 2 ^ (ℓ * b))
    (k : ℕ) (hk : Odd k) (hcop : Nat.Coprime k d) (s : Negacyclic (ZMod q) d)
    (autk : KeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d)
    (haut : IsKSK b s (galoisAutomorph k hk s) autk fun j => (t : ℤ) • e_int j)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk) (ct : Ciphertext d q)
    (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d)
    (hph : ct.phase s = castPoly v) (hm : castPoly (q := t) v = m)
    (hv : ∀ i : Fin d, |v.coeffs i| ≤ B) :
    let e_ks := polyDecomp b ℓ (galoisAutomorph k hk ct.mask) ⬝ᵥ e_int
    let v_aut := galoisAutomorph k hk v - (t : ℤ) • e_ks
    (automorphKeySwitch b ℓ k hk autk ct).phase s = castPoly v_aut ∧
      castPoly (q := t) v_aut = galoisAutomorph k hk m ∧
      ∀ i : Fin d, |v_aut.coeffs i| ≤ (B + t * ℓ * d * (2 ^ b - 1) * B_ksk : ℕ) := by
  obtain ⟨hks_ph, hks_bd⟩ := phase_automorphKeySwitch_noise_le b ℓ (t * B_ksk) hq k hk s autk
    ((t : ℤ) • e_int) haut (fun j => abs_natSmul_coeffs_le (he j)) ct
  rw [dotProduct_smul] at hks_ph hks_bd
  exact ⟨by rw [hks_ph, hph, ← mapPoly_galoisAutomorph, ← map_sub],
    by rw [map_sub, mapPoly_galoisAutomorph, hm, castPoly_smul_self, sub_zero], fun i => by
      simpa only [Negacyclic.coeffs_sub, Pi.sub_apply, Nat.cast_add] using (abs_sub _ _).trans
        (add_le_add (abs_galoisAutomorph_le hk hcop hv i) (ksNoise_bound_comm (hks_bd i)))⟩

/-- BGV Galois automorphism key-switching correctness: whenever
`2 * (B + t * ℓ * d * (2^b - 1) * B_ksk) < q`, `automorphKeySwitch` decrypts to `τ_k(m)`. -/
theorem automorphKeySwitch_correct {d t q : ℕ} [NeZero q] (b ℓ B_ksk B : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b)) (k : ℕ) (hk : Odd k) (hcop : Nat.Coprime k d)
    (s : Negacyclic (ZMod q) d) (autk : KeySwitchKey d q ℓ) (e_int : Fin ℓ → Negacyclic ℤ d)
    (haut : IsKSK b s (galoisAutomorph k hk s) autk fun j => (t : ℤ) • e_int j)
    (he : ∀ j i, |(e_int j).coeffs i| ≤ B_ksk) (ct : Ciphertext d q) (v : Negacyclic ℤ d)
    (m : Negacyclic (ZMod t) d) (hph : ct.phase s = castPoly v)
    (hm : castPoly (q := t) v = m) (hv : ∀ i : Fin d, |v.coeffs i| ≤ B)
    (hdec : 2 * (B + t * ℓ * d * (2 ^ b - 1) * B_ksk) < q) :
    decrypt t s (automorphKeySwitch b ℓ k hk autk ct) = galoisAutomorph k hk m :=
  let ⟨hph', hmod', hbd'⟩ := automorphKeySwitch_phase_and_noise_le b ℓ B_ksk B hq
    k hk hcop s autk e_int haut he ct v m hph hm hv
  decrypt_of_phase s _ _ _ hph' hmod' fun i => two_mul_abs_lt_of_le (hbd' i) hdec

end Cslib.Crypto.RLWE.BGV
