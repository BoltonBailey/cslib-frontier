/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.CenterLift
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch
public import CslibFrontier.Foundations.Data.ZMod.ModulusSwitch

/-!
# BFV Scale-Invariant RLWE Encryption, Decryption, and Homomorphic Addition

Formalizes the core encoding, symmetric encryption, rounded decryption, and homomorphic addition
for the Brakerski–Fan–Vercauteren (BFV) scale-invariant Ring-LWE FHE scheme over
`Negacyclic (ZMod q) d`:

1. **MSB scaling and plaintext lift** (`delta`, `plainLift`, with the shared
   `Cslib.Crypto.RLWE.centerLiftPoly`):
   plaintexts `m : Negacyclic (ZMod t) d` are embedded in the most significant bits via
   `Δ = q / t` with Euclidean remainder `q % t` (`t * Δ + q % t = q`).
2. **Encryption, trivial ciphertexts, and decryption** (`encrypt`, `trivialCt`, `PhaseRel`,
   `decrypt`, `decrypt_correct_int`, `decrypt_correct`, `decrypt_encrypt`): encryption outputs
   `Ciphertext` `(a, a * s + Δ • m + v)` and decryption applies `ZMod.modulusSwitch t`
   coefficientwise to `ct.phase s`, recovering `castPoly m_int` for any integer message
   representative `m_int` whenever `2 * (t * |v_i| + (q % t) * |m_int_i|) < q` (specializing to
   `2 * (t * ‖v‖_∞ + (q % t) * (t - 1)) < q` for `plainLift m`, and `2 * t * ‖v‖_∞ < q` when
   `t ∣ q`).
3. **Homomorphic addition with wrap-around tracking** (`addWrap`, `phase_add_noise_le`,
   `decrypt_add`): adding two `Ciphertext`s tracks the exact modular plaintext wrap-around
   `-(q % t) • addWrap m₁ m₂`, yielding invariant noise bound `‖v_add‖_∞ ≤ B₁ + B₂ + q % t`.

## Scope

All results in this module are deterministic algebraic and `ℓ_∞`-noise-control statements over
`Negacyclic (ZMod q) d` (no sampled error distributions or security claims; see
`CslibFrontier.Crypto.Computational.RLWE.BFV` for single-ciphertext symmetric
indistinguishability and circular security). Primary paper PDFs were not locally inspected for
internal theorem or section locators.

## Main definitions

* `Cslib.Crypto.RLWE.BFV.delta`: MSB scaling factor `q / t`.
* `Cslib.Crypto.RLWE.BFV.plainLift`: canonical unsigned `[0, t - 1]` integer lift on
  `Negacyclic`.
* `Cslib.Crypto.RLWE.BFV.encrypt`, `Cslib.Crypto.RLWE.BFV.trivialCt`,
  `Cslib.Crypto.RLWE.BFV.PhaseRel`, `Cslib.Crypto.RLWE.BFV.decrypt`: symmetric BFV encryption,
  noiseless trivial encryption, integer-message phase invariant, and `ZMod.modulusSwitch`-based
  decryption on `Ciphertext d q`.
* `Cslib.Crypto.RLWE.BFV.addWrap`: modular plaintext addition carry indicator in `{0, 1}`.

## Main results

* `Cslib.Crypto.RLWE.BFV.phase_encrypt`, `Cslib.Crypto.RLWE.BFV.phase_trivialCt`,
  `Cslib.Crypto.RLWE.BFV.decrypt_correct_int`, `Cslib.Crypto.RLWE.BFV.decrypt_correct`,
  `Cslib.Crypto.RLWE.BFV.decrypt_correct_of_rat_bound`, `Cslib.Crypto.RLWE.BFV.decrypt_encrypt`:
  decryption correctness for fresh and evaluated BFV ciphertexts.
* `Cslib.Crypto.RLWE.BFV.castPoly_delta_mul_t`, `Cslib.Crypto.RLWE.BFV.plainLift_one`,
  `Cslib.Crypto.RLWE.BFV.abs_plainLift_add_one_le`, `Cslib.Crypto.RLWE.BFV.ne_self_add_one`,
  `Cslib.Crypto.RLWE.BFV.plainLift_add_eq`, `Cslib.Crypto.RLWE.BFV.abs_addWrap_le_one`,
  `Cslib.Crypto.RLWE.BFV.plainLift_add_sum_eq`: remainder-carry polynomial identities and lift
  bounds for modular plaintext sums.
* `Cslib.Crypto.RLWE.BFV.phase_add_noise_le`, `Cslib.Crypto.RLWE.BFV.phase_encrypt_add_shift`,
  `Cslib.Crypto.RLWE.BFV.decrypt_add`: homomorphic addition phase identity, shifted-encryption
  phase identity, wrap-around noise bound `B₁ + B₂ + q % t`, and decryption correctness.

## References

Background references for scale-invariant BFV encryption (primary PDFs were not locally inspected
for internal theorem/section locators):

* [Z. Brakerski, *Fully Homomorphic Encryption without Modulus Switching from Classical
  GapSVP*][Brakerski2012], CRYPTO 2012.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
-/

public section

namespace Cslib.Crypto.RLWE.BFV

open Cslib Cslib.Crypto.RLWE

/-! ### Scaling Parameters and Coefficient Lifts -/

/-- BFV MSB plaintext scaling factor `Δ = q / t`. -/
abbrev delta (q t : ℕ) : ℕ := q / t

/-- Modulo `Q`, `BFV.delta Q q * q = -(Q % q)`. -/
theorem delta_mul_mod_eq_neg_rem (Q q : ℕ) :
    (delta Q q : ZMod Q) * (q : ZMod Q) = -((Q % q : ℕ) : ZMod Q) := by
  apply eq_neg_of_add_eq_zero_left
  rw [mul_comm, ← Nat.cast_mul, ← Nat.cast_add, delta, Nat.div_add_mod, ZMod.natCast_self]

/-- Modulo `M`, `castPoly (delta M t • (t • w)) = -castPoly ((M % t) • w)`. -/
theorem castPoly_delta_mul_t {d M t : ℕ} (w : Negacyclic ℤ d) :
    castPoly (q := M) ((delta M t : ℤ) • ((t : ℤ) • w)) =
      -castPoly (q := M) (((M % t : ℕ) : ℤ) • w) := by
  ext k
  have hrem := delta_mul_mod_eq_neg_rem M t
  simp only [castPoly, coeffs_mapPoly, Int.coe_castRingHom, Negacyclic.coeffs_smul,
    Negacyclic.coeffs_neg, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast,
    ← mul_assoc, hrem, neg_mul]

/-- Coefficientwise canonical unsigned lift `[0, t - 1]` of a plaintext in
`Negacyclic (ZMod t) d`. -/
@[expose] def plainLift {d t : ℕ} (m : Negacyclic (ZMod t) d) : Negacyclic ℤ d :=
  Negacyclic.ofCoeffs fun i => ((m.coeffs i).val : ℤ)

@[simp] theorem coeffs_plainLift {d t : ℕ} (m : Negacyclic (ZMod t) d) (i : Fin d) :
    (plainLift m).coeffs i = ((m.coeffs i).val : ℤ) := rfl

/-- Reducing `plainLift m` modulo `t` recovers `m`. -/
@[simp] theorem castPoly_plainLift {d t : ℕ} [NeZero t] (m : Negacyclic (ZMod t) d) :
    castPoly (q := t) (plainLift m) = m := by
  ext i
  simp [plainLift]

/-- For `1 < t`, `plainLift (1 : Negacyclic (ZMod t) d) = 1`. -/
theorem plainLift_one {d t : ℕ} (ht : 1 < t) :
    plainLift (1 : Negacyclic (ZMod t) d) = 1 := by
  have : Fact (1 < t) := ⟨ht⟩
  ext k
  simp only [coeffs_plainLift, Negacyclic.coeffs_one]
  split_ifs
  · exact_mod_cast ZMod.val_one t
  · simp

/-- For `1 < t` and `[NeZero d]`, `m + 1 ≠ m` in `Negacyclic (ZMod t) d`. -/
theorem ne_self_add_one {d t : ℕ} [NeZero d] (ht : 1 < t) (m : Negacyclic (ZMod t) d) :
    m + 1 ≠ m := by
  have : Fact (1 < t) := ⟨ht⟩
  intro h
  have h1 : (1 : Negacyclic (ZMod t) d) = 0 := add_eq_left.mp h
  have h0 := congrArg (fun p : Negacyclic (ZMod t) d => p.coeffs ⟨0, NeZero.pos d⟩) h1
  simp only [Negacyclic.coeffs_one, ↓reduceIte, Negacyclic.coeffs_zero, Pi.zero_apply] at h0
  exact one_ne_zero h0

/-- Every coefficient of `plainLift m` is nonnegative. -/
theorem plainLift_nonneg {d t : ℕ} (m : Negacyclic (ZMod t) d) (i : Fin d) :
    0 ≤ (plainLift m).coeffs i :=
  Int.natCast_nonneg _

/-- Every coefficient of `plainLift m` is at most `t - 1` when `t ≠ 0`. -/
theorem plainLift_le {d t : ℕ} [NeZero t] (m : Negacyclic (ZMod t) d) (i : Fin d) :
    (plainLift m).coeffs i ≤ (t - 1 : ℕ) :=
  Int.ofNat_le.mpr (Nat.le_sub_one_of_lt (ZMod.val_lt (m.coeffs i)))

/-- Every coefficient of `plainLift m` has magnitude at most `t - 1` when `t ≠ 0`. -/
theorem abs_plainLift_le {d t : ℕ} [NeZero t] (m : Negacyclic (ZMod t) d) (i : Fin d) :
    |(plainLift m).coeffs i| ≤ (t - 1 : ℕ) :=
  (abs_of_nonneg (plainLift_nonneg m i)).trans_le (plainLift_le m i)

/-- Every coefficient of `plainLift m + plainLift 1` has magnitude at most `t` when `t ≠ 0`. -/
theorem abs_plainLift_add_one_le {d t : ℕ} [NeZero t]
    (m : Negacyclic (ZMod t) d) (i : Fin d) :
    |(plainLift m + plainLift (1 : Negacyclic (ZMod t) d)).coeffs i| ≤ (t : ℤ) := by
  have ht : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr (NeZero.ne t)
  have hm := abs_plainLift_le m i
  have h1 : |(plainLift (1 : Negacyclic (ZMod t) d)).coeffs i| ≤ 1 := by
    rcases lt_or_eq_of_le ht with hlt | rfl
    · rw [plainLift_one hlt, Negacyclic.coeffs_one]
      split_ifs <;> simp
    · exact (abs_plainLift_le (1 : Negacyclic (ZMod 1) d) i).trans (by simp)
  have htri := abs_add_le ((plainLift m).coeffs i)
    ((plainLift (1 : Negacyclic (ZMod t) d)).coeffs i)
  rw [Negacyclic.coeffs_add, Pi.add_apply]
  omega

/-! ### Encryption and Decryption -/

/-- Symmetric BFV RLWE encryption of `m : Negacyclic (ZMod t) d` under secret `s`, mask `a`, and
integer noise `v`: produces `Ciphertext` `(a, a * s + Δ • m + v)` over `Negacyclic (ZMod q) d`. -/
@[expose] def encrypt (t : ℕ) {d q : ℕ} (s a : Negacyclic (ZMod q) d)
    (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d) : Ciphertext d q where
  mask := a
  body := a * s + castPoly ((delta q t : ℤ) • plainLift m + v)

/-- Noiseless trivial BFV encryption `⟨0, castPoly (Δ • W)⟩` of an integer plaintext
representative `W`. -/
@[expose] def trivialCt (t : ℕ) {d q : ℕ} (W : Negacyclic ℤ d) : Ciphertext d q where
  mask := 0
  body := castPoly ((delta q t : ℤ) • W)

/-- Integer-message BFV phase invariant `ct.phase s = castPoly (Δ • M + V)` for an arbitrary
integer message representative `M` and integer noise `V`. -/
abbrev PhaseRel (t : ℕ) {d q : ℕ} (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q)
    (M V : Negacyclic ℤ d) : Prop :=
  ct.phase s = castPoly ((delta q t : ℤ) • M + V)

/-- BFV decryption: applies `ZMod.modulusSwitch t` coefficientwise to `ct.phase s`, scaling the
centered phase representative by `t / q`, rounding to the nearest integer, and reducing modulo
`t`. -/
@[expose] def decrypt (t : ℕ) {d q : ℕ} (s : Negacyclic (ZMod q) d)
    (ct : Ciphertext d q) : Negacyclic (ZMod t) d :=
  Negacyclic.ofCoeffs fun i => ZMod.modulusSwitch t ((ct.phase s).coeffs i)

/-- Decryption phase of a fresh BFV ciphertext is `castPoly (Δ • plainLift m + v)`. -/
@[simp] theorem phase_encrypt (t : ℕ) {d q : ℕ} (s a : Negacyclic (ZMod q) d)
    (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d) :
    (encrypt t s a v m).phase s = castPoly ((delta q t : ℤ) • plainLift m + v) := by
  simp only [Ciphertext.phase, encrypt]
  ring

/-- Decryption phase of a noiseless trivial BFV ciphertext is `castPoly (Δ • W)`. -/
@[simp] theorem phase_trivialCt (t : ℕ) {d q : ℕ} (s : Negacyclic (ZMod q) d)
    (W : Negacyclic ℤ d) :
    (trivialCt t W : Ciphertext d q).phase s = castPoly ((delta q t : ℤ) • W) := by
  simp [Ciphertext.phase, trivialCt]

/-- Phase invariant of a noiseless trivial BFV ciphertext `trivialCt t W` (zero noise). -/
theorem phaseRel_trivialCt {t d q : ℕ} {s : Negacyclic (ZMod q) d} (W : Negacyclic ℤ d) :
    PhaseRel t s (trivialCt t W : Ciphertext d q) W 0 := by
  simp [PhaseRel]

/-- Additive closure of `PhaseRel`. -/
theorem phaseRel_add {t d q : ℕ} {s : Negacyclic (ZMod q) d}
    {ct₁ ct₂ : Ciphertext d q} {M₁ M₂ V₁ V₂ : Negacyclic ℤ d}
    (h₁ : PhaseRel t s ct₁ M₁ V₁) (h₂ : PhaseRel t s ct₂ M₂ V₂) :
    PhaseRel t s (ct₁ + ct₂) (M₁ + M₂) (V₁ + V₂) := by
  rw [PhaseRel, Ciphertext.phase_add, h₁, h₂, ← map_add, smul_add]
  exact congrArg castPoly (by abel)

/-- Subtractive closure of `PhaseRel`. -/
theorem phaseRel_sub {t d q : ℕ} {s : Negacyclic (ZMod q) d}
    {ct₁ ct₂ : Ciphertext d q} {M₁ M₂ V₁ V₂ : Negacyclic ℤ d}
    (h₁ : PhaseRel t s ct₁ M₁ V₁) (h₂ : PhaseRel t s ct₂ M₂ V₂) :
    PhaseRel t s (ct₁ - ct₂) (M₁ - M₂) (V₁ - V₂) := by
  rw [PhaseRel, Ciphertext.phase_sub, h₁, h₂, ← map_sub, smul_sub]
  exact congrArg castPoly (by abel)

/-- Integer scalar multiplication closure of `PhaseRel`. -/
theorem phaseRel_smul {t d q : ℕ} {s : Negacyclic (ZMod q) d} (c : ℤ)
    {ct : Ciphertext d q} {M V : Negacyclic ℤ d} (h : PhaseRel t s ct M V) :
    PhaseRel t s ((c : ZMod q) • ct) (c • M) (c • V) := by
  rw [PhaseRel, Ciphertext.phase_smul, h, ← Int.coe_castRingHom, ← mapPoly_smul, smul_add,
    smul_comm]

/-- General BFV decryption correctness for an arbitrary integer message representative `m_int`
whenever `2 * (t * |v_i| + (q % t) * |m_int_i|) < q` in every slot `i`. -/
theorem decrypt_correct_int {d t q : ℕ}
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q) (m_int v : Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly ((delta q t : ℤ) • m_int + v))
    (hnoise : ∀ i : Fin d,
      2 * ((t : ℤ) * |v.coeffs i| + ((q % t : ℕ) : ℤ) * |m_int.coeffs i|) < (q : ℤ)) :
    decrypt t s ct = castPoly (q := t) m_int := by
  ext i
  rw [decrypt, Negacyclic.coeffs_ofCoeffs, hphase, coeffs_mapPoly, coeffs_mapPoly,
    Int.coe_castRingHom, Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  refine ZMod.modulusSwitch_scale_add_eq (Int.abs_eq_natAbs _).le (Int.abs_eq_natAbs _).le ?_
  have h := hnoise i
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at h
  exact_mod_cast h

/-- BFV decryption correctness: recovers `m : Negacyclic (ZMod t) d` exactly whenever
`ct.phase s = castPoly (Δ • plainLift m + v)` and `2 * (t * ‖v‖_∞ + (q % t) * (t - 1)) < q`. -/
theorem decrypt_correct {d t q : ℕ} [NeZero t]
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q)
    (m : Negacyclic (ZMod t) d) (v : Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly ((delta q t : ℤ) • plainLift m + v))
    (hnoise : ∀ i : Fin d,
      2 * ((t : ℤ) * |v.coeffs i| + ((q % t : ℕ) : ℤ) * (t - 1 : ℕ)) < (q : ℤ)) :
    decrypt t s ct = m := by
  simpa only [castPoly_plainLift] using decrypt_correct_int s ct (plainLift m) v hphase fun i => by
    linarith [hnoise i, mul_le_mul_of_nonneg_left (abs_plainLift_le m i)
      (Int.natCast_nonneg (q % t))]

/-- Rational-valued noise-bound bridge to `decrypt_correct`. -/
theorem decrypt_correct_of_rat_bound {d t q : ℕ} [NeZero t]
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q)
    (m : Negacyclic (ZMod t) d) (v : Negacyclic ℤ d) {B : ℚ}
    (hphase : ct.phase s = castPoly ((delta q t : ℤ) • plainLift m + v))
    (hv : ∀ i : Fin d, |(v.coeffs i : ℚ)| ≤ B)
    (hq : 2 * ((t : ℚ) * B + ((q % t : ℕ) : ℚ) * (t - 1 : ℕ)) < (q : ℚ)) :
    decrypt t s ct = m := by
  refine decrypt_correct s ct m v hphase fun i => (Int.cast_lt (R := ℚ)).mp ?_
  simp only [Int.cast_mul, Int.cast_add, Int.cast_abs, Int.cast_natCast, Int.cast_ofNat]
  linarith [mul_le_mul_of_nonneg_left (hv i) (Nat.cast_nonneg t)]

/-- Natural-number noise-bound bridge to `decrypt_correct`. -/
theorem decrypt_correct_of_nat_bound {d t q B : ℕ} [NeZero t]
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q)
    (m : Negacyclic (ZMod t) d) (v : Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly ((delta q t : ℤ) • plainLift m + v))
    (hv : ∀ i : Fin d, |v.coeffs i| ≤ B) (hq : 2 * (t * B + (q % t) * (t - 1)) < q) :
    decrypt t s ct = m := by
  refine decrypt_correct s ct m v hphase fun i => ?_
  have hq' : (2 : ℤ) * ((t : ℤ) * B + ((q % t : ℕ) : ℤ) * (t - 1 : ℕ)) < q := by exact_mod_cast hq
  linarith [mul_le_mul_of_nonneg_left (hv i) (Int.natCast_nonneg t)]

/-- Fresh BFV encryption decrypts to `m` whenever `‖v‖_∞ ≤ B_v` and
`2 * (t * B_v + (q % t) * (t - 1)) < q`. -/
theorem decrypt_encrypt {d t q B_v : ℕ} [NeZero t]
    (s a : Negacyclic (ZMod q) d) (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d)
    (hv : ∀ i : Fin d, |v.coeffs i| ≤ B_v)
    (hq : 2 * (t * B_v + (q % t) * (t - 1)) < q) :
    decrypt t s (encrypt t s a v m) = m :=
  decrypt_correct_of_nat_bound s _ m v (phase_encrypt t s a v m) hv hq

/-! ### Homomorphic Addition with Exact Wrap-Around Noise -/

/-- Plaintext carry indicator `w_i = ((m₁_i.val + m₂_i.val) / t) ∈ {0, 1}` for modular addition
`plainLift m₁ + plainLift m₂ = plainLift (m₁ + m₂) + t • addWrap m₁ m₂`. -/
@[expose] def addWrap {d t : ℕ} (m₁ m₂ : Negacyclic (ZMod t) d) : Negacyclic ℤ d :=
  Negacyclic.ofCoeffs fun i => (((m₁.coeffs i).val + (m₂.coeffs i).val) / t : ℕ)

/-- Exact integer lift identity for binary modular plaintext addition:
`plainLift m₁ + plainLift m₂ = plainLift (m₁ + m₂) + t • addWrap m₁ m₂`. -/
theorem plainLift_add_eq {d t : ℕ} [NeZero t] (m₁ m₂ : Negacyclic (ZMod t) d) :
    plainLift m₁ + plainLift m₂ = plainLift (m₁ + m₂) + (t : ℤ) • addWrap m₁ m₂ := by
  ext i
  simp only [Negacyclic.coeffs_add, Pi.add_apply, coeffs_plainLift, Negacyclic.coeffs_smul,
    Pi.smul_apply, smul_eq_mul, addWrap, ZMod.val_add]
  exact_mod_cast (Nat.mod_add_div ((m₁.coeffs i).val + (m₂.coeffs i).val) t).symm

/-- Each coefficient of the binary carry indicator `addWrap m₁ m₂` has magnitude at most `1`. -/
theorem abs_addWrap_le_one {d t : ℕ} [NeZero t]
    (m₁ m₂ : Negacyclic (ZMod t) d) (i : Fin d) : |(addWrap m₁ m₂).coeffs i| ≤ 1 := by
  rw [addWrap, Negacyclic.coeffs_ofCoeffs, abs_of_nonneg (Int.natCast_nonneg _)]
  exact_mod_cast Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul
    (by linarith [ZMod.val_lt (m₁.coeffs i), ZMod.val_lt (m₂.coeffs i)]))

/-- Shared modular lift-sum carry identity: `plainLift m + ∑ i, plainLift (u i)` equals
`plainLift (m + ∑ i, u i) + t • w` for an integer carry polynomial `w` with `|w_k| ≤ n`. -/
theorem plainLift_add_sum_eq {d t n : ℕ} [NeZero t]
    (m : Negacyclic (ZMod t) d) (u : Fin n → Negacyclic (ZMod t) d) :
    ∃ w : Negacyclic ℤ d,
      plainLift m + ∑ i : Fin n, plainLift (u i) =
        plainLift (m + ∑ i : Fin n, u i) + (t : ℤ) • w ∧
      ∀ k : Fin d, |w.coeffs k| ≤ (n : ℤ) := by
  let S : Fin d → ℕ := fun k => (m.coeffs k).val + ∑ i : Fin n, ((u i).coeffs k).val
  refine ⟨Negacyclic.ofCoeffs fun k => ((S k / t : ℕ) : ℤ), ?_, fun k => ?_⟩
  · ext k
    have hval : ((m + ∑ i : Fin n, u i).coeffs k).val = S k % t := by
      have hcast : (S k : ZMod t) = (m + ∑ i : Fin n, u i).coeffs k := by simp [S]
      rw [← hcast, ZMod.val_natCast]
    simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_sum, Pi.add_apply, Finset.sum_apply] at hval
    simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_sum, Negacyclic.coeffs_smul,
      coeffs_plainLift, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hval]
    exact_mod_cast (Nat.mod_add_div (S k) t).symm
  · have ht : 0 < t := NeZero.pos t
    have hlt : S k < (n + 1) * t := by
      have hsum : ∑ i : Fin n, ((u i).coeffs k).val ≤ ∑ _i : Fin n, (t - 1) :=
        Finset.sum_le_sum fun i _ => Nat.le_sub_one_of_lt (ZMod.val_lt _)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
      have hm := ZMod.val_lt (m.coeffs k)
      have hle : n * (t - 1) ≤ n * t := Nat.mul_le_mul_left n (Nat.sub_le t 1)
      dsimp only [S]
      rw [add_mul, one_mul]
      linarith
    rw [Negacyclic.coeffs_ofCoeffs, abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by rwa [mul_comm]))

/-- BFV homomorphic addition phase identity and wrap-around noise bound: modular plaintext
wrap-around `m₁ + m₂ = (m₁ + m₂ mod t) + t • addWrap m₁ m₂` contributes `-(q % t) • addWrap m₁ m₂`
to the invariant noise, yielding `‖v_add‖_∞ ≤ B₁ + B₂ + q % t`. -/
theorem phase_add_noise_le {d t q B₁ B₂ : ℕ} [NeZero t]
    (s : Negacyclic (ZMod q) d) (ct₁ ct₂ : Ciphertext d q)
    (m₁ m₂ : Negacyclic (ZMod t) d) (v₁ v₂ : Negacyclic ℤ d)
    (hph₁ : ct₁.phase s = castPoly ((delta q t : ℤ) • plainLift m₁ + v₁))
    (hph₂ : ct₂.phase s = castPoly ((delta q t : ℤ) • plainLift m₂ + v₂))
    (hv₁ : ∀ i : Fin d, |v₁.coeffs i| ≤ B₁) (hv₂ : ∀ i : Fin d, |v₂.coeffs i| ≤ B₂) :
    let v_add := v₁ + v₂ - ((q % t : ℕ) : ℤ) • addWrap m₁ m₂
    (ct₁ + ct₂).phase s =
        castPoly ((delta q t : ℤ) • plainLift (m₁ + m₂) + v_add) ∧
      ∀ i : Fin d, |v_add.coeffs i| ≤ (B₁ + B₂ + q % t : ℕ) := by
  refine ⟨?_, fun i => ?_⟩
  · have hrearr : (delta q t : ℤ) • plainLift m₁ + v₁ + ((delta q t : ℤ) • plainLift m₂ + v₂) =
        (delta q t : ℤ) • (plainLift m₁ + plainLift m₂) + (v₁ + v₂) := by
      rw [smul_add]
      abel
    rw [Ciphertext.phase_add, hph₁, hph₂, ← map_add, hrearr, plainLift_add_eq, smul_add,
      map_add, map_add, castPoly_delta_mul_t]
    simp only [map_add, map_sub]
    abel
  · simp only [Negacyclic.coeffs_sub, Negacyclic.coeffs_add, Negacyclic.coeffs_smul,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add]
    have h1 := abs_sub (v₁.coeffs i + v₂.coeffs i) (((q % t : ℕ) : ℤ) * (addWrap m₁ m₂).coeffs i)
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)] at h1
    linarith [abs_add_le (v₁.coeffs i) (v₂.coeffs i), hv₁ i, hv₂ i,
      mul_le_mul_of_nonneg_left (abs_addWrap_le_one m₁ m₂ i) (Int.natCast_nonneg (q % t))]

/-- Shifting a BFV encryption's error polynomial by `(delta q t : ℤ) • plainLift δm` yields a phase
for `m + δm` with explicit wrap-around noise `v = e - ((q % t : ℕ) : ℤ) • addWrap m δm` bounded
entrywise by `B + q % t`. -/
theorem phase_encrypt_add_shift {d t q B : ℕ} [NeZero t]
    (s a : Negacyclic (ZMod q) d) (e : Negacyclic ℤ d) (he : ∀ l, |e.coeffs l| ≤ (B : ℤ))
    (m δm : Negacyclic (ZMod t) d) :
    let v : Negacyclic ℤ d := e - ((q % t : ℕ) : ℤ) • addWrap m δm
    (encrypt t s a (e + (delta q t : ℤ) • plainLift δm) m).phase s =
        castPoly ((delta q t : ℤ) • plainLift (m + δm) + v) ∧
      ∀ l, |v.coeffs l| ≤ ((B + q % t : ℕ) : ℤ) := by
  have hph : (encrypt t s a (e + (delta q t : ℤ) • plainLift δm) m).phase s =
      (encrypt t s a e m + trivialCt t (plainLift δm)).phase s := by
    rw [phase_encrypt, Ciphertext.phase_add, phase_encrypt, phase_trivialCt, ← map_add]
    congr 1
    abel
  have hadd := phase_add_noise_le (B₁ := B) (B₂ := 0) s (encrypt t s a e m)
    (trivialCt t (plainLift δm)) m δm e 0 (phase_encrypt t s a e m)
    (phaseRel_trivialCt (plainLift δm)) he (by simp)
  simpa only [hph, add_zero] using hadd

/-- BFV homomorphic addition decryption correctness: `ct₁ + ct₂` decrypts to `m₁ + m₂` whenever
`2 * (t * (B₁ + B₂ + q % t) + (q % t) * (t - 1)) < q`. -/
theorem decrypt_add {d t q B₁ B₂ : ℕ} [NeZero t]
    (s : Negacyclic (ZMod q) d) (ct₁ ct₂ : Ciphertext d q)
    (m₁ m₂ : Negacyclic (ZMod t) d) (v₁ v₂ : Negacyclic ℤ d)
    (hph₁ : ct₁.phase s = castPoly ((delta q t : ℤ) • plainLift m₁ + v₁))
    (hph₂ : ct₂.phase s = castPoly ((delta q t : ℤ) • plainLift m₂ + v₂))
    (hv₁ : ∀ i : Fin d, |v₁.coeffs i| ≤ B₁) (hv₂ : ∀ i : Fin d, |v₂.coeffs i| ≤ B₂)
    (hq : 2 * (t * (B₁ + B₂ + q % t) + (q % t) * (t - 1)) < q) :
    decrypt t s (ct₁ + ct₂) = m₁ + m₂ := by
  obtain ⟨hph, hbd⟩ := phase_add_noise_le s ct₁ ct₂ m₁ m₂ v₁ v₂ hph₁ hph₂ hv₁ hv₂
  exact decrypt_correct_of_nat_bound s _ (m₁ + m₂) _ hph hbd hq

end Cslib.Crypto.RLWE.BFV
