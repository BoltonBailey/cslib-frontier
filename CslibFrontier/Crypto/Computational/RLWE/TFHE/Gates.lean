/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import Cslib.Computability.Circuit.Boolean.Basic
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.Encoding
public import CslibFrontier.Init

import CslibFrontier.Computability.Circuit.Program
import CslibFrontier.Foundations.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bootstrapped Boolean Gates and Circuit Evaluation for TFHE

Defines deterministic TFHE gate bootstrapping over `Negacyclic (ZMod q) d` and proves that it
evaluates De Morgan Boolean circuits
(`Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature`) of any depth, motivated by
[ChillottiGamaGeorgievaIzabachene2016]:

1. **Boolean encoding and sign-bit decoder** (`boolPhase`, `EncryptsBool`, `decodeBool`,
   `decodeBool_of_encryptsBool`): encodes `true` as `+(q / 8)` and `false` as `-(q / 8)` in `ℤ`,
   and decodes by the test `(ct.phase (binarySecret q s)).val < q / 2`, which recovers the bit
   whenever the noise bound satisfies `B < q / 8`.
2. **Sign lookup table and key validity** (`signLUT`, `isNegacyclicLUT_signLUT`, `ValidEvalKey`):
   the negacyclic table sending the residues `[0, d)` of `ZMod (2 * d)` to `+(q / 8)` and
   `[d, 2 * d)` to `-(q / 8)`, and the bundled bootstrapping and key-switching validity witnesses
   for a `TFHEEvalKey`.
3. **Homomorphic De Morgan interpretation and single-PBS XOR** (`BootBinGate`,
   `BootBinGate.affineInput`, `BootBinGate.eval`, `BootBinGate.apply`, `BootBinGate.marginOK`,
   `BootBinGate.signLUT_modSwitch_eq`, `BootBinGate.encryptsBool_apply`, `bootInterpretation`,
   `bootGateMarginOK`, `gateOutputNoise`, `encryptsBool_bootInterpretation`, `bootXor`,
   `encryptsBool_bootXor`): `.const` is a noiseless trivial ciphertext and `.not` negates mask
   and body, neither calling `pbs`; `.and`, `.or` and `bootXor` delegate to `BootBinGate.apply`,
   which applies a single `pbs` call with `signLUT` to the shared `BootBinGate.affineInput`
   ciphertext and resets the noise to the input-independent `pbsNoiseBound` (`bootXor` uses scale
   `2` under `BootBinGate.xor.marginOK`, i.e., `16 * d * B + q * (1 + BitString.weight s) < d * q`).
4. **Arbitrary-depth circuit evaluation** (`encryptsBool_program_trace`, `decodeBool_circuit_eval`):
   propagates `EncryptsBool q s (max B_init (pbsNoiseBound ...))` across every wire of a
   `Cslib.Circuits.Program` and proves exact `decodeBool` agreement with
   `Cslib.Circuits.Boolean.interpretation` on every output wire of a `Cslib.Circuits.Circuit`.

## Scope

All results are deterministic worst-case `ℓ_∞` bounds. The gate and circuit theorems assume
`8 ∣ q`, which makes the phases `±(q / 8)` exact eighths of the modulus, and a noise margin; they
assume no relation between `d` and `q` (`2 * d` need not divide `q`, and `d` need not be a power
of two). Probabilistic noise sampling, sub-Gaussian failure analysis, circular-security or IND-CPA
reductions, `MUX` or multi-value functional gates, and polynomial-time complexity witnesses are out
of scope.

This module complements three existing constructions in the library:
* `CslibFrontier.Crypto.Computational.RLWE.TFHE.Noise` (`pbsIter`, `pbs_iter_correct`), which
  models single-wire sequential unary bootstrapping refresh rather than multi-input circuits.
* `CslibFrontier.Crypto.Computational.Homomorphic.GSW.CircuitEvaluation`, which gives leveled
  NAND-layered GSW evaluation with exponential-in-depth `((n + 1) * w + 1) ^ (2 * depth) * bound`
  noise growth rather than per-gate refresh.
* `CslibFrontier.Crypto.Computational.Homomorphic.GSW.FullyHomomorphic` together with
  `CslibFrontier.Crypto.Computational.Homomorphic.FixedKey.Bootstrapping` and
  `CslibFrontier.Crypto.Computational.Homomorphic.Leveled.Bootstrapping`, which formalize
  Gentry-style decryption-circuit bootstrapping over serialized `List Bool` bit-encryption schemes.
Here `bootInterpretation` directly interprets `Cslib.Circuits.Boolean.signature` on typed
`LWECiphertext n q` values, refreshing noise back to `pbsNoiseBound` at every binary gate.

No `register_result` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.boolPhase`: signed `±(q / 8)` integer phase encoding of a Boolean.
* `Cslib.Crypto.RLWE.TFHE.EncryptsBool`: phase invariant asserting `ct` encrypts `b` under
  `binarySecret q s` with integer noise magnitude at most `B`.
* `Cslib.Crypto.RLWE.TFHE.decodeBool`: upper-half-circle sign-bit decoder for `LWECiphertext n q`.
* `Cslib.Crypto.RLWE.TFHE.signLUT`: negacyclic sign lookup table with values `±(q / 8)`.
* `Cslib.Crypto.RLWE.TFHE.ValidEvalKey`: bundled validity predicate for `TFHEEvalKey`.
* `Cslib.Crypto.RLWE.TFHE.BootBinGate`, `Cslib.Crypto.RLWE.TFHE.BootBinGate.affineInput`,
  `Cslib.Crypto.RLWE.TFHE.BootBinGate.eval`, `Cslib.Crypto.RLWE.TFHE.BootBinGate.apply`,
  `Cslib.Crypto.RLWE.TFHE.BootBinGate.marginOK`, `Cslib.Crypto.RLWE.TFHE.bootInterpretation`:
  bootstrapped binary gate selector, shared affine input construction, Boolean semantics, single
  homomorphic evaluator, parameterized noise-margin guard, and homomorphic
  `Cslib.Circuits.Interpretation` of `Cslib.Circuits.Boolean.signature` on `LWECiphertext n q`.
* `Cslib.Crypto.RLWE.TFHE.bootGateMarginOK`: specialization
  `BootBinGate.and.marginOK d q B (BitString.weight s)` for `.and` and `.or`.
* `Cslib.Crypto.RLWE.TFHE.gateOutputNoise`: per-operation output noise bound for
  `bootInterpretation`.
* `Cslib.Crypto.RLWE.TFHE.bootXor`: single-PBS homomorphic XOR (`BootBinGate.xor.apply`).

## Main results

* `Cslib.Crypto.RLWE.TFHE.decodeBool_of_encryptsBool`: decoding soundness under `B < q / 8`.
* `Cslib.Crypto.RLWE.TFHE.BootBinGate.signLUT_modSwitch_eq`: deterministic post-modulus-switch
  `signLUT` phase correctness for `BootBinGate` before accounting for evaluation-key noise.
* `Cslib.Crypto.RLWE.TFHE.BootBinGate.encryptsBool_apply`: correctness and noise refresh for
  `BootBinGate.apply` under `8 ∣ q` and `op.marginOK d q B (BitString.weight s)`.
* `Cslib.Crypto.RLWE.TFHE.encryptsBool_bootInterpretation`: correctness and noise refresh for
  every operation in `Cslib.Circuits.Boolean.Op`, under `8 ∣ q` and `bootGateMarginOK`.
* `Cslib.Crypto.RLWE.TFHE.encryptsBool_bootXor`: correctness and noise refresh for `bootXor` under
  `8 ∣ q` and `BootBinGate.xor.marginOK d q B (BitString.weight s)`.
* `Cslib.Crypto.RLWE.TFHE.encryptsBool_program_trace`: depth-independent wire invariant for
  `Cslib.Circuits.Program.trace`.
* `Cslib.Crypto.RLWE.TFHE.decodeBool_circuit_eval`: end-to-end decoding correctness for arbitrary
  De Morgan circuits under `8 ∣ q` and `bootGateMarginOK`.

## References

Background reference only:

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], Advances in
  Cryptology – ASIACRYPT 2016, LNCS 10031, pp. 3–33, Springer, 2016 (background on TFHE gate
  bootstrapping, `±1/8` torus encoding, and scaled single-PBS XOR).
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Circuits Cslib.Crypto.RLWE

/-! ### Boolean Encoding and Sign-Bit Decoder -/

/-- Integer phase center encoding a Boolean `b` at `±(q / 8)` modulo `q`. -/
@[expose] def boolPhase (q : ℕ) (b : Bool) : ℤ :=
  if b then (q / 8 : ℕ) else -((q / 8 : ℕ) : ℤ)

/-- Phase invariant stating that `ct` encrypts `b` under `binarySecret q s` with integer noise
magnitude at most `B`. -/
@[expose] def EncryptsBool (q : ℕ) {n : ℕ} (s : Fin n → Bool) (B : ℕ)
    (ct : LWECiphertext n q) (b : Bool) : Prop :=
  ∃ e : ℤ, ct.phase (binarySecret q s) = ((boolPhase q b + e : ℤ) : ZMod q) ∧ |e| ≤ (B : ℤ)

/-- Decode a scalar LWE ciphertext encrypting a Boolean by testing whether its canonical residue in
`ZMod q` lies in `[0, q / 2)`. -/
@[expose] def decodeBool (q : ℕ) {n : ℕ} (s : Fin n → Bool) (ct : LWECiphertext n q) : Bool :=
  (ct.phase (binarySecret q s)).val < q / 2

/-- Decoding soundness: a ciphertext satisfying `EncryptsBool q s B ct b` with `B < q / 8` decodes
to `b`. -/
theorem decodeBool_of_encryptsBool {q n B : ℕ} {s : Fin n → Bool} {ct : LWECiphertext n q}
    {b : Bool} (hB : B < q / 8) (hct : EncryptsBool q s B ct b) :
    decodeBool q s ct = b := by
  obtain ⟨e, hph, he⟩ := hct
  have : NeZero q := ⟨by omega⟩
  have he' := abs_le.mp he
  have hlt := ZMod.val_lt (ct.phase (binarySecret q s))
  -- The phase is its own centered representative, because `|±(q / 8) + e| < q / 4`.
  have hvm : (ct.phase (binarySecret q s)).valMinAbs = boolPhase q b + e := by
    rw [hph]
    refine Cslib.ForMathlib.ZMod.valMinAbs_intCast_of_two_mul_abs_lt ?_
    have habs : |boolPhase q b + e| < 2 * ((q / 8 : ℕ) : ℤ) := by
      rw [abs_lt]
      cases b <;> simp only [boolPhase, Bool.false_eq_true, ↓reduceIte] <;> omega
    omega
  rw [ZMod.valMinAbs_def_pos] at hvm
  unfold decodeBool
  cases b <;> simp only [boolPhase, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
    decide_eq_false_iff_not] at hvm ⊢ <;> split_ifs at hvm <;> omega

/-! ### Sign Lookup Table and Evaluation-Key Validity -/

/-- Sign lookup table of the Boolean phase encoding: `+(q / 8)` on the residues `[0, d)` of
`ZMod (2 * d)` and `-(q / 8)` on `[d, 2 * d)`. -/
@[expose] def signLUT (d q : ℕ) (x : ZMod (2 * d)) : ZMod q :=
  if x.val < d then ((q / 8 : ℕ) : ZMod q) else -((q / 8 : ℕ) : ZMod q)

/-- The sign lookup table is negacyclic, as `pbs` requires of its table. -/
theorem isNegacyclicLUT_signLUT {d q : ℕ} [NeZero d] :
    IsNegacyclicLUT d q (signLUT d q) := by
  intro x
  have hd : 0 < d := NeZero.pos d
  have : NeZero (2 * d) := ⟨by omega⟩
  have hx : x.val < 2 * d := ZMod.val_lt x
  have hadd : (x + (d : ZMod (2 * d))).val = (x.val + d) % (2 * d) := by
    rw [← ZMod.natCast_zmod_val x, ← Nat.cast_add, ZMod.val_natCast,
      ZMod.val_natCast, Nat.mod_eq_of_lt hx]
  unfold signLUT
  by_cases hlt : x.val < d
  · have hmod : (x.val + d) % (2 * d) = x.val + d := Nat.mod_eq_of_lt (by omega)
    have hge : ¬ (x + (d : ZMod (2 * d))).val < d := by omega
    simp only [hlt, hge, ↓reduceIte]
  · have hmod : (x.val + d) % (2 * d) = x.val - d := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have hlt' : (x + (d : ZMod (2 * d))).val < d := by omega
    simp only [hlt, hlt', ↓reduceIte, neg_neg]

/-- Bundled validity witnesses for a TFHE evaluation key `(bk, ksk)` with RGSW error bound `B_rgsw`
and LWE key-switching error bound `B_lweks`. -/
structure ValidEvalKey {d n q ℓ ℓ_ks : ℕ} (b_g b_ks B_rgsw B_lweks : ℕ)
    (S : Negacyclic (ZMod q) d) (s : Fin n → Bool)
    (ek : TFHEEvalKey d n q ℓ ℓ_ks) : Prop where
  /-- Bootstrapping gadget length covers `q`. -/
  hq_g : q ≤ 2 ^ (ℓ * b_g)
  /-- Key-switching gadget length covers `q`. -/
  hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks)
  /-- Bounded-error RGSW bootstrapping key encrypting `s` under `S`. -/
  hbk : ∃ e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d,
    IsBootstrappingKey b_g S s ek.bk e₀ e₁ ∧
    (∀ k j i, |(e₀ k j).coeffs i| ≤ B_rgsw) ∧
    (∀ k j i, |(e₁ k j).coeffs i| ≤ B_rgsw)
  /-- Bounded-error LWE key-switching key from `S.coeffs` back to `binarySecret q s`. -/
  hksk : ∃ e_ksk : Fin d → Fin ℓ_ks → ℤ,
    IsLWEKeySwitchKey b_ks (binarySecret q s) S.coeffs ek.ksk e_ksk ∧
    ∀ j r, |e_ksk j r| ≤ B_lweks

/-- Deterministic post-modulus-switch `signLUT` phase correctness: if `ct`'s phase is
`k * (q / 8) + e` with `|e| ≤ E`, `k` lies at least `rad` eighths inside the half-circle encoding
`b`, and `8 * d * E + 2 * q * (1 + BitString.weight s) < rad * d * q`, then `signLUT d q` at the
modulus-switched phase evaluates to `boolPhase q b`. -/
private theorem signLUT_modSwitch_eq {d n q : ℕ} (hq8 : 8 ∣ q)
    {s : Fin n → Bool} {ct : LWECiphertext n q} {k rad E : ℕ} {e : ℤ} {b : Bool}
    (hct : ct.phase (binarySecret q s) = (((k : ℤ) * (q / 8 : ℕ) + e : ℤ) : ZMod q))
    (he : |e| ≤ (E : ℤ))
    (hk : if b then rad ≤ k ∧ k + rad ≤ 4 else 4 + rad ≤ k ∧ k + rad ≤ 8)
    (hmargin : 8 * d * E + 2 * q * (1 + BitString.weight s) < rad * d * q) :
    signLUT d q ((lweModSwitch (2 * d) ct).phase (binarySecret (2 * d) s)) =
      (boolPhase q b : ZMod q) := by
  have hd : 0 < d := Nat.pos_of_ne_zero fun hd0 => by
    subst hd0
    simp at hmargin
  have hq : 0 < q := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) hmargin)
  have : NeZero q := ⟨hq.ne'⟩
  have : NeZero (2 * d) := ⟨by omega⟩
  obtain ⟨Δ, hΔ⟩ := hq8
  rw [show q / 8 = Δ by omega] at hct
  obtain ⟨μ, hμ_ph, hμ⟩ := phase_lweModSwitch_error_le hq (by omega : 0 < 2 * d) s ct _ hct
  rw [hμ_ph]
  -- Clearing denominators in `hμ` places `4 * μ` within `rad * d` of `k * d`.
  have hwin : |4 * μ - (k : ℤ) * d| < (rad : ℤ) * d := by
    have hΔQ : (0 : ℚ) < Δ := by exact_mod_cast (show 0 < Δ by omega)
    have hqQ : (q : ℚ) = 8 * Δ := by exact_mod_cast hΔ
    have hmQ : 8 * (d : ℚ) * E + 2 * q * (1 + (BitString.weight s : ℚ)) < rad * d * q := by
      exact_mod_cast hmargin
    have hkey : (Δ : ℚ) * (4 * μ - k * d) =
        4 * Δ * ((μ : ℚ) - (2 * d : ℕ) / q * (((k : ℤ) * (Δ : ℕ) + e : ℤ) : ℚ)) + d * e := by
      rw [hqQ]
      push_cast
      field_simp
      ring
    obtain ⟨hμl, hμu⟩ := abs_le.mp hμ
    obtain ⟨hel, heu⟩ := abs_le.mp (show |(e : ℚ)| ≤ E by exact_mod_cast he)
    have h₁ := mul_le_mul_of_nonneg_left hμl hΔQ.le
    have h₂ := mul_le_mul_of_nonneg_left hμu hΔQ.le
    have h₃ := mul_le_mul_of_nonneg_left hel (Nat.cast_nonneg (α := ℚ) d)
    have h₄ := mul_le_mul_of_nonneg_left heu (Nat.cast_nonneg (α := ℚ) d)
    rw [hqQ] at hmQ
    have hQ : |(4 * μ - k * d : ℚ)| < rad * d := abs_lt.mpr
      ⟨lt_of_mul_lt_mul_left (by linarith : (Δ : ℚ) * (-(rad * d)) < Δ * (4 * μ - k * d)) hΔQ.le,
        lt_of_mul_lt_mul_left (by linarith : (Δ : ℚ) * (4 * μ - k * d) < Δ * (rad * d)) hΔQ.le⟩
    exact_mod_cast hQ
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hwin
  -- Both half-circles lie in `[0, 2 * d)`, so `μ` is its own residue modulo `2 * d`.
  have hk8 : rad ≤ k ∧ k + rad ≤ 8 := by
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hk <;> omega
  have hkd₁ : rad * d ≤ k * d := Nat.mul_le_mul_right d hk8.1
  have hkd₂ : k * d + rad * d ≤ 8 * d := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right d hk8.2
  have hval : (((μ : ZMod (2 * d)).val : ℕ) : ℤ) = μ := by
    rw [ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by omega)]
  cases b with
  | true =>
    simp only [↓reduceIte] at hk
    have hkd₃ : k * d + rad * d ≤ 4 * d := by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right d hk.2
    simp only [signLUT, show (μ : ZMod (2 * d)).val < d by omega, ↓reduceIte, boolPhase,
      Int.cast_natCast]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hk
    have hkd₃ : 4 * d + rad * d ≤ k * d := by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right d hk.1
    simp only [signLUT, show ¬ (μ : ZMod (2 * d)).val < d by omega, ↓reduceIte, boolPhase,
      Bool.false_eq_true, Int.cast_neg, Int.cast_natCast]

/-- Deterministic post-modulus-switch `signLUT` phase correctness for affine gate combinations
`shiftLWECt offset ⟨scale • (ct₁.mask + ct₂.mask), scale • (ct₁.body + ct₂.body)⟩`. -/
private theorem signLUT_modSwitch_affine {d n q B : ℕ} (hq8 : 8 ∣ q)
    {s : Fin n → Bool} {f : Bool → Bool → Bool} {scale rad : ℕ} {off : ℤ} {offset : ZMod q}
    (hoff : offset = (off : ZMod q) * ((q / 8 : ℕ) : ZMod q))
    (hf : ∀ b₁ b₂ : Bool,
      let k := (((scale : ℤ) * ((if b₁ then 1 else -1) + (if b₂ then 1 else -1)) + off) % 8).toNat
      if f b₁ b₂ then rad ≤ k ∧ k + rad ≤ 4 else 4 + rad ≤ k ∧ k + rad ≤ 8)
    (hmargin : 8 * d * (2 * scale * B) + 2 * q * (1 + BitString.weight s) < rad * d * q)
    {ct₁ ct₂ : LWECiphertext n q} {b₁ b₂ : Bool} {e₁ e₂ : ℤ}
    (hp₁ : ct₁.phase (binarySecret q s) = ((boolPhase q b₁ + e₁ : ℤ) : ZMod q))
    (hp₂ : ct₂.phase (binarySecret q s) = ((boolPhase q b₂ + e₂ : ℤ) : ZMod q))
    (he₁ : |e₁| ≤ (B : ℤ)) (he₂ : |e₂| ≤ (B : ℤ)) :
    signLUT d q ((lweModSwitch (2 * d)
        (shiftLWECt offset ⟨scale • (ct₁.mask + ct₂.mask), scale • (ct₁.body + ct₂.body)⟩)).phase
        (binarySecret (2 * d) s)) = (boolPhase q (f b₁ b₂) : ZMod q) := by
  have hk := hf b₁ b₂
  dsimp only at hk
  generalize hc : (scale : ℤ) * ((if b₁ then 1 else -1) + (if b₂ then 1 else -1)) + off = c at hk
  have h8 : (8 : ZMod q) * ((q / 8 : ℕ) : ZMod q) = 0 := by
    rw [← Nat.cast_ofNat, ← Nat.cast_mul, Nat.mul_div_cancel' hq8, ZMod.natCast_self]
  have hb_cast : ∀ x : Bool, (boolPhase q x : ZMod q) =
      ((if x then (1 : ℤ) else -1 : ℤ) : ZMod q) * ((q / 8 : ℕ) : ZMod q) := by
    intro x; cases x <;> simp only [boolPhase, Bool.false_eq_true, ↓reduceIte, Int.cast_neg,
      Int.cast_one, Int.cast_natCast, neg_one_mul, one_mul]
  -- Reduce the centre modulo `8`: `8 * (q / 8)` vanishes in `ZMod q`.
  have hdiff : (scale : ZMod q) * (((if b₁ then (1 : ℤ) else -1 : ℤ) : ZMod q) +
      ((if b₂ then (1 : ℤ) else -1 : ℤ) : ZMod q)) + (off : ZMod q) =
      (((c % 8).toNat : ℕ) : ZMod q) + 8 * ((c / 8 : ℤ) : ZMod q) := by
    have h := congrArg (Int.cast : ℤ → ZMod q)
      (hc.trans (show c = ((c % 8).toNat : ℤ) + 8 * (c / 8) by omega))
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] using h
  refine signLUT_modSwitch_eq hq8 (k := (c % 8).toNat) (E := 2 * scale * B)
    (e := (scale : ℤ) * (e₁ + e₂)) ?_ ?_ hk hmargin
  · rw [phase_shiftLWECt, LWECiphertext.phase, smul_dotProduct, add_dotProduct, ← smul_sub,
      add_sub_add_comm, ← LWECiphertext.phase, ← LWECiphertext.phase, hp₁, hp₂, nsmul_eq_mul,
      hoff]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, hb_cast]
    linear_combination ((q / 8 : ℕ) : ZMod q) * hdiff + ((c / 8 : ℤ) : ZMod q) * h8
  · rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg scale)]
    have := abs_add_le e₁ e₂
    push_cast
    nlinarith

/-! ### Homomorphic De Morgan Interpretation and Single-PBS XOR -/

/-- Bootstrapped binary gate selector (`and`, `or`, `xor`). -/
inductive BootBinGate where
  /-- Homomorphic logical AND. -/
  | and
  /-- Homomorphic logical OR. -/
  | or
  /-- Homomorphic logical XOR (`bootXor`). -/
  | xor
  deriving DecidableEq

/-- Affine shifted-sum LWE ciphertext fed to `pbs ... (signLUT d q)` for a `BootBinGate`. -/
@[expose] def BootBinGate.affineInput {n q : ℕ} (ct₁ ct₂ : LWECiphertext n q) :
    BootBinGate → LWECiphertext n q
  | .and => shiftLWECt (-((q / 8 : ℕ) : ZMod q)) ⟨ct₁.mask + ct₂.mask, ct₁.body + ct₂.body⟩
  | .or => shiftLWECt ((q / 8 : ℕ) : ZMod q) ⟨ct₁.mask + ct₂.mask, ct₁.body + ct₂.body⟩
  | .xor => shiftLWECt ((2 * (q / 8) : ℕ) : ZMod q)
      ⟨2 • (ct₁.mask + ct₂.mask), 2 • (ct₁.body + ct₂.body)⟩

/-- Plaintext Boolean semantics of a `BootBinGate`. -/
@[expose] def BootBinGate.eval : BootBinGate → Bool → Bool → Bool
  | .and, b₁, b₂ => b₁ && b₂
  | .or, b₁, b₂ => b₁ || b₂
  | .xor, b₁, b₂ => Bool.xor b₁ b₂

/-- Homomorphic evaluation of a `BootBinGate` via `pbs` with `signLUT` on
`op.affineInput ct₁ ct₂`. -/
@[expose] def BootBinGate.apply {d n q ℓ ℓ_ks : ℕ} [NeZero d] (b_g b_ks : ℕ)
    (ek : TFHEEvalKey d n q ℓ ℓ_ks) (ct₁ ct₂ : LWECiphertext n q) (op : BootBinGate) :
    LWECiphertext n q :=
  pbs b_g b_ks ek.bk ek.ksk (signLUT d q) (op.affineInput ct₁ ct₂)

/-- Noise-margin guard for `BootBinGate` with weight bound `w` (either actual `BitString.weight s`
or a uniform upper bound `n`). -/
@[expose] def BootBinGate.marginOK (d q B w : ℕ) : BootBinGate → Prop
  | .and | .or => 16 * d * B + 2 * q * (1 + w) < d * q
  | .xor => 16 * d * B + q * (1 + w) < d * q

/-- Deterministic post-modulus-switch `signLUT` phase correctness for any `BootBinGate` under
`op.marginOK d q B (BitString.weight s)`. -/
theorem BootBinGate.signLUT_modSwitch_eq {d n q B : ℕ} (hq8 : 8 ∣ q)
    {s : Fin n → Bool} (op : BootBinGate)
    (hmargin : op.marginOK d q B (BitString.weight s))
    {ct₁ ct₂ : LWECiphertext n q} {b₁ b₂ : Bool} {e₁ e₂ : ℤ}
    (hp₁ : ct₁.phase (binarySecret q s) = ((boolPhase q b₁ + e₁ : ℤ) : ZMod q))
    (hp₂ : ct₂.phase (binarySecret q s) = ((boolPhase q b₂ + e₂ : ℤ) : ZMod q))
    (he₁ : |e₁| ≤ (B : ℤ)) (he₂ : |e₂| ≤ (B : ℤ)) :
    signLUT d q ((lweModSwitch (2 * d) (op.affineInput ct₁ ct₂)).phase (binarySecret (2 * d) s)) =
      (boolPhase q (op.eval b₁ b₂) : ZMod q) := by
  cases op with
  | and =>
    simpa only [BootBinGate.affineInput, BootBinGate.eval, one_smul] using
      signLUT_modSwitch_affine hq8 (f := (· && ·)) (scale := 1) (rad := 1) (off := -1)
        (offset := -((q / 8 : ℕ) : ZMod q)) (by simp) (by decide)
        (by unfold BootBinGate.marginOK at hmargin; linarith) hp₁ hp₂ he₁ he₂
  | or =>
    simpa only [BootBinGate.affineInput, BootBinGate.eval, one_smul] using
      signLUT_modSwitch_affine hq8 (f := (· || ·)) (scale := 1) (rad := 1) (off := 1)
        (offset := ((q / 8 : ℕ) : ZMod q)) (by simp) (by decide)
        (by unfold BootBinGate.marginOK at hmargin; linarith) hp₁ hp₂ he₁ he₂
  | xor =>
    exact signLUT_modSwitch_affine hq8 (f := Bool.xor) (scale := 2) (rad := 2) (off := 2)
      (offset := ((2 * (q / 8) : ℕ) : ZMod q)) (by simp) (by decide)
      (by unfold BootBinGate.marginOK at hmargin; linarith) hp₁ hp₂ he₁ he₂

/-- Bootstrapped binary gate correctness and noise refresh: if `8 ∣ q`, the evaluation key is
valid, and `op.marginOK d q B (BitString.weight s)` holds, then `op.apply` maps encryptions of `b₁`
and `b₂` with noise at most `B` to an encryption of `op.eval b₁ b₂` with noise at most
`pbsNoiseBound`. -/
theorem BootBinGate.encryptsBool_apply {d n q ℓ ℓ_ks B : ℕ} [NeZero d]
    {b_g b_ks B_rgsw B_lweks : ℕ} {S : Negacyclic (ZMod q) d} {s : Fin n → Bool}
    {ek : TFHEEvalKey d n q ℓ ℓ_ks}
    (hq8 : 8 ∣ q) (hek : ValidEvalKey b_g b_ks B_rgsw B_lweks S s ek)
    (op : BootBinGate) (hmargin : op.marginOK d q B (BitString.weight s))
    {ct₁ ct₂ : LWECiphertext n q} {b₁ b₂ : Bool}
    (h₁ : EncryptsBool q s B ct₁ b₁) (h₂ : EncryptsBool q s B ct₂ b₂) :
    EncryptsBool q s (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks)
      (op.apply b_g b_ks ek ct₁ ct₂) (op.eval b₁ b₂) := by
  have hq : 0 < q := by
    cases op <;> unfold BootBinGate.marginOK at hmargin <;>
      exact Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) hmargin)
  have : NeZero q := ⟨hq.ne'⟩
  obtain ⟨e₁, hp₁, he₁⟩ := h₁
  obtain ⟨e₂, hp₂, he₂⟩ := h₂
  obtain ⟨e₀, e₁', hbk, he₀, he₁'⟩ := hek.hbk
  obtain ⟨e_ksk, hksk, he_ksk⟩ := hek.hksk
  let ct_in := op.affineInput ct₁ ct₂
  obtain ⟨μ, e_out, hms, -, hph, he_out⟩ := phase_pbs b_g b_ks B_rgsw B_lweks hek.hq_g hek.hq_ks
    S s ek.bk e₀ e₁' hbk he₀ he₁' ek.ksk e_ksk hksk he_ksk (signLUT d q) isNegacyclicLUT_signLUT
    ct_in ((ct_in.phase (binarySecret q s)).val : ℤ)
      (by rw [Int.cast_natCast, ZMod.natCast_zmod_val])
  have hsign := op.signLUT_modSwitch_eq hq8 hmargin hp₁ hp₂ he₁ he₂
  rw [← hms] at hph
  exact ⟨e_out, by rw [BootBinGate.apply, hph, hsign, Int.cast_add], he_out⟩

/-- Homomorphic interpretation of `Cslib.Circuits.Boolean.signature` on `LWECiphertext n q`.
A constant is a noiseless trivial ciphertext and negation negates mask and body, neither calling
`pbs`; `and` and `or` delegate to `BootBinGate.apply`. -/
@[expose] def bootInterpretation {d n q ℓ ℓ_ks : ℕ} [NeZero d] (b_g b_ks : ℕ)
    (ek : TFHEEvalKey d n q ℓ ℓ_ks) : Interpretation Boolean.signature (LWECiphertext n q)
  | .const b, _ => ⟨0, (boolPhase q b : ZMod q)⟩
  | .not, x => ⟨-(x 0).mask, -(x 0).body⟩
  | .and, x => BootBinGate.and.apply b_g b_ks ek (x 0) (x 1)
  | .or, x => BootBinGate.or.apply b_g b_ks ek (x 0) (x 1)

/-- Natural-number noise-margin guard for bootstrapped `and` and `or` gates. -/
@[expose] def bootGateMarginOK (d q B : ℕ) {n : ℕ} (s : Fin n → Bool) : Prop :=
  BootBinGate.and.marginOK d q B (BitString.weight s)

/-- Output noise bound for each operation under `bootInterpretation`, given input bound `B` and
bootstrapping output bound `B_pbs`. -/
@[expose] def gateOutputNoise (B B_pbs : ℕ) : Boolean.Op → ℕ
  | .const _ => 0
  | .not => B
  | .and | .or => B_pbs

/-- Gate correctness and noise refresh: if `8 ∣ q`, the evaluation key is valid and
`bootGateMarginOK d q B s` holds, then every De Morgan operation maps encryptions of `bits` with
noise at most `B` to an encryption of `Boolean.interpretation op bits` with noise at most
`gateOutputNoise B (pbsNoiseBound ...) op`. -/
theorem encryptsBool_bootInterpretation {d n q ℓ ℓ_ks B : ℕ} [NeZero d]
    {b_g b_ks B_rgsw B_lweks : ℕ} {S : Negacyclic (ZMod q) d} {s : Fin n → Bool}
    {ek : TFHEEvalKey d n q ℓ ℓ_ks}
    (hq8 : 8 ∣ q) (hek : ValidEvalKey b_g b_ks B_rgsw B_lweks S s ek)
    (hmargin : bootGateMarginOK d q B s)
    (op : Boolean.Op) (args : Fin (Boolean.signature.Arity op) → LWECiphertext n q)
    (bits : Fin (Boolean.signature.Arity op) → Bool)
    (hargs : ∀ i, EncryptsBool q s B (args i) (bits i)) :
    EncryptsBool q s (gateOutputNoise B (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks) op)
      (bootInterpretation b_g b_ks ek op args) (Boolean.interpretation op bits) := by
  cases op with
  | const b =>
    exact ⟨0, by simp [bootInterpretation, Boolean.interpretation, LWECiphertext.phase], by simp⟩
  | not =>
    obtain ⟨e, hph, he⟩ := hargs 0
    refine ⟨-e, ?_, by simpa only [gateOutputNoise, abs_neg] using he⟩
    simp only [bootInterpretation, Boolean.interpretation, LWECiphertext.phase, neg_dotProduct]
    rw [show -((args 0).body) - -dotProduct (args 0).mask (binarySecret q s) =
      -((args 0).phase (binarySecret q s)) by simp only [LWECiphertext.phase]; ring, hph]
    cases bits 0 <;> simp only [boolPhase, Bool.not_false, Bool.not_true, ↓reduceIte,
      Bool.false_eq_true, Int.cast_add, Int.cast_neg] <;> ring
  | and => exact BootBinGate.and.encryptsBool_apply hq8 hek hmargin (hargs 0) (hargs 1)
  | or => exact BootBinGate.or.encryptsBool_apply hq8 hek hmargin (hargs 0) (hargs 1)

/-- Single-PBS homomorphic XOR: delegates to `BootBinGate.xor.apply`. -/
@[expose] def bootXor {d n q ℓ ℓ_ks : ℕ} [NeZero d] (b_g b_ks : ℕ)
    (ek : TFHEEvalKey d n q ℓ ℓ_ks) (ct₁ ct₂ : LWECiphertext n q) : LWECiphertext n q :=
  BootBinGate.xor.apply b_g b_ks ek ct₁ ct₂

/-- Correctness and noise refresh for `bootXor`: if `8 ∣ q`, the evaluation key is valid and
`BootBinGate.xor.marginOK d q B (BitString.weight s)` holds, then `bootXor` maps encryptions of
`b₁` and `b₂` with noise at most `B` to an encryption of `xor b₁ b₂` with noise at most
`pbsNoiseBound`. -/
theorem encryptsBool_bootXor {d n q ℓ ℓ_ks B : ℕ} [NeZero d]
    {b_g b_ks B_rgsw B_lweks : ℕ} {S : Negacyclic (ZMod q) d} {s : Fin n → Bool}
    {ek : TFHEEvalKey d n q ℓ ℓ_ks}
    (hq8 : 8 ∣ q) (hek : ValidEvalKey b_g b_ks B_rgsw B_lweks S s ek)
    (hmargin : BootBinGate.xor.marginOK d q B (BitString.weight s))
    {ct₁ ct₂ : LWECiphertext n q} {b₁ b₂ : Bool}
    (h₁ : EncryptsBool q s B ct₁ b₁) (h₂ : EncryptsBool q s B ct₂ b₂) :
    EncryptsBool q s (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks)
      (bootXor b_g b_ks ek ct₁ ct₂) (xor b₁ b₂) :=
  BootBinGate.xor.encryptsBool_apply hq8 hek hmargin h₁ h₂

/-! ### Depth-Independent Circuit Evaluation -/

private theorem encryptsBool_mono {q n B₁ B₂ : ℕ} {s : Fin n → Bool} {ct : LWECiphertext n q}
    {b : Bool} (hle : B₁ ≤ B₂) (h : EncryptsBool q s B₁ ct b) : EncryptsBool q s B₂ ct b :=
  let ⟨e, hph, he⟩ := h
  ⟨e, hph, he.trans (Nat.cast_le.mpr hle)⟩

/-- Depth-independent wire invariant: if `8 ∣ q`, the evaluation key is valid and
`bootGateMarginOK` holds at `max B_init (pbsNoiseBound ...)`, then every wire of a straight-line
Boolean program `p` evaluated under `bootInterpretation` on encryptions of `bits` with noise at
most `B_init` encrypts the same wire of the Boolean evaluation, with noise at most
`max B_init (pbsNoiseBound ...)`. -/
theorem encryptsBool_program_trace {d n q ℓ ℓ_ks n_in g B_init : ℕ} [NeZero d]
    {b_g b_ks B_rgsw B_lweks : ℕ} {S : Negacyclic (ZMod q) d} {s : Fin n → Bool}
    {ek : TFHEEvalKey d n q ℓ ℓ_ks}
    (hq8 : 8 ∣ q) (hek : ValidEvalKey b_g b_ks B_rgsw B_lweks S s ek)
    (hmargin : bootGateMarginOK d q
      (max B_init (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks)) s)
    (p : Program Boolean.signature n_in g)
    (cts : Fin n_in → LWECiphertext n q) (bits : Fin n_in → Bool)
    (hcts : ∀ i, EncryptsBool q s B_init (cts i) (bits i))
    (w : Wire n_in g) :
    EncryptsBool q s (max B_init (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks))
      (p.trace (bootInterpretation b_g b_ks ek) cts w)
      (p.trace Boolean.interpretation bits w) := by
  set B_eff := max B_init (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks)
  refine p.trace_rel (EncryptsBool q s B_eff)
    (fun i => encryptsBool_mono (le_max_left _ _) (hcts i))
    (fun k a b h => encryptsBool_mono
      (by cases (p.lines k).op <;> simp [gateOutputNoise, B_eff])
      (encryptsBool_bootInterpretation hq8 hek hmargin (p.lines k).op a b h)) w

/-- End-to-end decoding correctness for De Morgan Boolean circuits of any depth: under the
hypotheses of `encryptsBool_program_trace`, decoding output `j` of the evaluation under
`bootInterpretation` gives output `j` of the Boolean evaluation. -/
theorem decodeBool_circuit_eval {d n q ℓ ℓ_ks n_in n_out B_init : ℕ} [NeZero d]
    {b_g b_ks B_rgsw B_lweks : ℕ} {S : Negacyclic (ZMod q) d} {s : Fin n → Bool}
    {ek : TFHEEvalKey d n q ℓ ℓ_ks}
    (hq8 : 8 ∣ q) (hek : ValidEvalKey b_g b_ks B_rgsw B_lweks S s ek)
    (hmargin : bootGateMarginOK d q
      (max B_init (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks)) s)
    (c : Circuit Boolean.signature n_in n_out)
    (cts : Fin n_in → LWECiphertext n q) (bits : Fin n_in → Bool)
    (hcts : ∀ i, EncryptsBool q s B_init (cts i) (bits i))
    (j : Fin n_out) :
    decodeBool q s (c.eval (bootInterpretation b_g b_ks ek) cts j) =
      c.eval Boolean.interpretation bits j := by
  have hd : 0 < d := NeZero.pos d
  have hB : max B_init (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks) < q / 8 := by
    have hm : 16 * d * max B_init (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks) < d * q := by
      unfold bootGateMarginOK BootBinGate.marginOK at hmargin; omega
    have h16 : 16 * max B_init (pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks) < q := by
      nlinarith
    omega
  exact decodeBool_of_encryptsBool hB
    (encryptsBool_program_trace hq8 hek hmargin c.program cts bits hcts (c.outputs j))

/-! ### Independent Boundary Witnesses -/

-- Concrete `signLUT` values and negacyclicity at `d = 4, q = 32`.
private example :
    signLUT 4 32 0 = 4 ∧ signLUT 4 32 3 = 4 ∧ signLUT 4 32 4 = -4 ∧ signLUT 4 32 7 = -4 ∧
      ∀ x : ZMod 8, signLUT 4 32 (x + 4) = -signLUT 4 32 x := by
  unfold signLUT
  decide

-- Concrete `bootGateMarginOK` witness, tight failure boundary, and sharper XOR guard.
private example :
    bootGateMarginOK 8 64 1 ![true] ∧ ¬ bootGateMarginOK 8 64 2 ![true] ∧
      16 * 8 * 2 + 64 * (1 + BitString.weight ![true]) < 8 * 64 := by
  unfold bootGateMarginOK BootBinGate.marginOK
  decide

-- Non-vacuity of `ValidEvalKey`, `bootGateMarginOK`, and `decodeBool_circuit_eval` on a 2-gate
-- NAND circuit with nonzero key errors, at a degree that is not a multiple of `4`:
-- `d = 6, q = 2 ^ 14, n = 1, s = ![true], B_init = 1`, binary gadgets of length `14`, the RLWE
-- secret and every key error equal to the all-ones polynomial or `1`, and `pbsNoiseBound = 252`.
private example :
    let s : Fin 1 → Bool := ![true]
    let S : Negacyclic (ZMod 16384) 6 := Negacyclic.ofCoeffs fun _ => 1
    let e : Negacyclic ℤ 6 := Negacyclic.ofCoeffs fun _ => 1
    let ek : TFHEEvalKey 6 1 16384 14 14 :=
      { bk := fun i => rgswEncrypt 1 S (if s i then 1 else 0) 0 0 (fun _ => e) (fun _ => e)
        ksk := ⟨fun j r => ⟨0, 2 ^ (r.val * 1) * S.coeffs j + 1⟩⟩ }
    let nand : Circuit Boolean.signature 2 1 :=
      let p₀ : Program Boolean.signature 2 0 := .empty
      ⟨(p₀.gate ⟨.and, ![.input 0, .input 1]⟩).gate ⟨.not, ![.gate 0]⟩, ![.gate 1]⟩
    let cts : Fin 2 → LWECiphertext 1 16384 := ![⟨0, 2049⟩, ⟨0, 2047⟩]
    ValidEvalKey 1 1 1 1 S s ek ∧
      bootGateMarginOK 6 16384 (max 1 (pbsNoiseBound 1 6 1 14 1 1 14 1)) s ∧
      (∀ i, EncryptsBool 16384 s 1 (cts i) true) ∧
      decodeBool 16384 s (nand.eval (bootInterpretation 1 1 ek) cts 0) = false := by
  intro s S e ek nand cts
  have hek : ValidEvalKey 1 1 1 1 S s ek :=
    { hq_g := by decide
      hq_ks := by decide
      hbk := ⟨fun _ _ => e, fun _ _ => e,
        fun i => isRGSW_rgswEncrypt 1 S (if s i then 1 else 0) 0 0 _ _, by simp [e], by simp [e]⟩
      hksk := ⟨fun _ _ => 1, fun j r => by simp [ek, LWECiphertext.phase], by simp⟩ }
  have hm : bootGateMarginOK 6 16384 (max 1 (pbsNoiseBound 1 6 1 14 1 1 14 1)) s := by
    unfold bootGateMarginOK BootBinGate.marginOK; decide
  have hcts : ∀ i, EncryptsBool 16384 s 1 (cts i) true := fun i => by
    fin_cases i
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨-1, by decide, by decide⟩
  exact ⟨hek, hm, hcts,
    decodeBool_circuit_eval (by decide) hek hm nand cts (fun _ => true) hcts 0⟩

-- Strictness of `B < q / 8` in `decodeBool_of_encryptsBool`: at `q = 8, n = 0`, `⟨0, 0⟩` encodes
-- `false` with noise `e = 1 = q / 8`, yet decodes to `true`.
private example :
    EncryptsBool 8 Fin.elim0 1 ⟨0, 0⟩ false ∧ decodeBool 8 Fin.elim0 ⟨0, 0⟩ = true :=
  ⟨⟨1, by decide, by decide⟩, by decide⟩

-- `8 ∣ q` cannot be dropped from `encryptsBool_bootInterpretation`: at `q = 33, d = 4, n = 0` the
-- margin holds with `B = 1` and a noiseless key is valid, yet `.and` maps encryptions of `false`
-- and `true` with noise `1` to an encryption of `true` (their shifted sum has phase `-2`, which
-- modulus switching sends to `round (8 / 33 * (-2)) = 0`).
private example :
    let s : Fin 0 → Bool := Fin.elim0
    let S : Negacyclic (ZMod 33) 4 := 0
    let ek : TFHEEvalKey 4 0 33 2 2 := { bk := Fin.elim0, ksk := ⟨fun _ _ => ⟨0, 0⟩⟩ }
    let cts : Fin 2 → LWECiphertext 0 33 := ![⟨0, -3⟩, ⟨0, 5⟩]
    ValidEvalKey 3 3 0 0 S s ek ∧ bootGateMarginOK 4 33 1 s ∧
      EncryptsBool 33 s 1 (cts 0) false ∧ EncryptsBool 33 s 1 (cts 1) true ∧
      ¬ EncryptsBool 33 s (pbsNoiseBound 0 4 3 2 0 3 2 0)
        (bootInterpretation 3 3 ek .and cts) false := by
  intro s S ek cts
  have hek : ValidEvalKey 3 3 0 0 S s ek :=
    { hq_g := by decide
      hq_ks := by decide
      hbk := ⟨0, 0, fun i => i.elim0, fun k => k.elim0, fun k => k.elim0⟩
      hksk := ⟨0, fun j r => by simp [ek, S, LWECiphertext.phase], by simp⟩ }
  refine ⟨hek, by unfold bootGateMarginOK BootBinGate.marginOK; decide, ⟨1, by decide, by decide⟩,
    ⟨1, by decide, by decide⟩, fun ⟨e, hph, he⟩ => ?_⟩
  obtain ⟨e₀, e₁, hbk, he₀, he₁⟩ := hek.hbk
  obtain ⟨e_ksk, hksk, he_ksk⟩ := hek.hksk
  obtain ⟨μ, e_out, hms, -, hout, he_out⟩ := phase_pbs 3 3 0 0 hek.hq_g hek.hq_ks S s ek.bk e₀ e₁
    hbk he₀ he₁ ek.ksk e_ksk hksk he_ksk (signLUT 4 33) isNegacyclicLUT_signLUT
    (shiftLWECt (-((33 / 8 : ℕ) : ZMod 33))
      ⟨(cts 0).mask + (cts 1).mask, (cts 0).body + (cts 1).body⟩) (-2) (by decide)
  have hround : round (((2 * 4 : ℕ) : ℚ) / ((33 : ℕ) : ℚ) * ((-2 : ℤ) : ℚ)) = 0 := by
    rw [round_eq, Int.floor_eq_iff]
    norm_num
  have hμ : (μ : ZMod (2 * 4)) = 0 := by
    rw [← hms]
    simp only [LWECiphertext.phase, dotProduct, Finset.univ_eq_empty, Finset.sum_empty, sub_zero,
      lweModSwitch_body]
    rw [show (shiftLWECt (-((33 / 8 : ℕ) : ZMod 33))
        ⟨(cts 0).mask + (cts 1).mask, (cts 0).body + (cts 1).body⟩).body = ((-2 : ℤ) : ZMod 33)
        by decide,
      ZMod.modulusSwitch_intCast (q := 33) (p := 2 * 4) (by decide) (-2), hround, Int.cast_zero]
  have h0 : pbsNoiseBound 0 4 3 2 0 3 2 0 = 0 := by decide
  rw [h0, Nat.cast_zero, abs_nonpos_iff] at he he_out
  have h := hout.symm.trans hph
  rw [hμ, he, he_out] at h
  exact absurd h (by decide)

end Cslib.Crypto.RLWE.TFHE
