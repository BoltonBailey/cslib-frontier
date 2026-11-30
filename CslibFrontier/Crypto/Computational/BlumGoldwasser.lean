/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.QuadraticResiduosity
public import CslibFrontier.Foundations.Data.BitString.List.Dot
public import Mathlib.Data.Nat.Bits
public import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Ring

/-!
# Blum–Goldwasser Algebraic Decryption Correctness

Explicit Blum-modulus square-root exponentiation and deterministic algebraic decryption correctness
for the Goldreich–Levin inner-product variant of Blum–Goldwasser public-key encryption.

Original algebraic formalization: `bgPadBit` extracts one pad bit per squaring step via the
Goldreich–Levin Boolean inner product (`Cslib.BitString.listDot`) against the variable-length
binary expansion `Nat.bits` of the canonical residue of the state, rather than Blum–Goldwasser
(1984)'s least-significant-bit extraction. For a `k`-bit message `m`, encryption uses pad states
`s_1, …, s_k` and transmits the terminal state `s_{k + 1} = s_k^2 = s_0 ^ (2 ^ (k + 1))` so that
`s_k` is not exposed in the ciphertext.

This module proves deterministic algebraic decryption correctness only; probabilistic key
generation, randomized encryption, and IND-CPA security are not formalized here.

## Main definitions

* `Cslib.Crypto.blumOrder`, `Cslib.Crypto.blumSqrtExp`: quadratic-residue group exponent
  `t = (p - 1)(q - 1) / 4` and square-root exponent `u = (t + 1) / 2` for a Blum modulus `p * q`.
* `Cslib.Crypto.bgState`, `Cslib.Crypto.bgPadBit`, `Cslib.Crypto.BGCiphertext`,
  `Cslib.Crypto.bgEncrypt`, `Cslib.Crypto.bgDecrypt`: repeated squaring state, inner-product
  hard-core pad bit, ciphertext structure, and deterministic Blum–Goldwasser encryption/decryption.

## Main results

* `Cslib.Crypto.pow_blumSqrtExp_eq_blumSqrt`: exponentiating by `blumSqrtExp p q` agrees with
  `Cslib.Crypto.blumSqrt p q`.
* `Cslib.Crypto.blum_sq_inv_explicit`: `t = (p - 1)(q - 1) / 4` is odd, `2 * u = t + 1`, and
  every quadratic residue `x ∈ Q_{p * q}` satisfies `x ^ t = 1` and `(x ^ 2) ^ u = x`.
* `Cslib.Crypto.bgState_recover_s1`, `Cslib.Crypto.bgDecrypt_bgEncrypt`: exact seed recovery
  from `s_{k + 1}` and deterministic decryption correctness for all message lengths `k : ℕ`.
-/

public section

namespace Cslib.Crypto

/-- Blum-integer quadratic-residue exponent `t = (p - 1) * (q - 1) / 4`. -/
@[expose] def blumOrder (p q : ℕ) : ℕ :=
  (p - 1) * (q - 1) / 4

/-- Explicit modular square-root exponent `u = (t + 1) / 2` on `Q_{p * q}`. -/
@[expose] def blumSqrtExp (p q : ℕ) : ℕ :=
  (blumOrder p q + 1) / 2

/-- Raising a unit modulo `p * q` to `blumSqrtExp p q` equals `blumSqrt p q`. -/
theorem pow_blumSqrtExp_eq_blumSqrt (p q : ℕ) (y : (ZMod (p * q))ˣ) :
    y ^ blumSqrtExp p q = blumSqrt p q y := by
  rw [blumSqrt, blumSqrtExp, blumOrder, ← Nat.add_div_right _ (by decide : 0 < 4),
    Nat.div_div_eq_div_mul]

/-- Explicit Blum-integer exponent inversion: for any Blum modulus `n = p * q`,
`t = (p - 1)(q - 1) / 4` is odd, `u = (t + 1) / 2` satisfies `2 * u = t + 1`, and every
quadratic residue `x ∈ quadResidueSet p q` satisfies `x ^ t = 1` and `(x ^ 2) ^ u = x`. -/
theorem blum_sq_inv_explicit {p q : ℕ} [NeZero (p * q)] (h : IsBlumModulus p q) :
    Odd (blumOrder p q) ∧
    2 * blumSqrtExp p q = blumOrder p q + 1 ∧
    (∀ x ∈ quadResidueSet p q,
      x ^ blumOrder p q = 1 ∧ (x ^ 2) ^ blumSqrtExp p q = x) := by
  rcases h with ⟨⟨hp_prime, hp3⟩, ⟨hq_prime, hq3⟩, hpq⟩
  have hblum : IsBlumModulus p q := ⟨⟨hp_prime, hp3⟩, ⟨hq_prime, hq3⟩, hpq⟩
  obtain ⟨a, ha⟩ : ∃ a, p = 4 * a + 3 := ⟨p / 4, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, q = 4 * b + 3 := ⟨q / 4, by omega⟩
  have hp1 : p - 1 = 2 * (2 * a + 1) := by omega
  have hq1 : q - 1 = 2 * (2 * b + 1) := by omega
  have ht_eq : blumOrder p q = (2 * a + 1) * (2 * b + 1) := by
    simp only [blumOrder]
    have hmul : (p - 1) * (q - 1) = 4 * ((2 * a + 1) * (2 * b + 1)) := by
      rw [hp1, hq1]; ring
    rw [hmul, Nat.mul_div_cancel_left _ (by omega)]
  have ht_odd : Odd (blumOrder p q) := by
    rw [ht_eq]
    exact (odd_two_mul_add_one a).mul (odd_two_mul_add_one b)
  have h2u : 2 * blumSqrtExp p q = blumOrder p q + 1 := by
    rcases ht_odd with ⟨m, hm⟩
    simp only [blumSqrtExp, hm]
    omega
  refine ⟨ht_odd, h2u, fun x hx ↦ ?_⟩
  refine ⟨?_, ?_⟩
  · rcases (mem_quadResidueSet_iff p q x).mp hx with ⟨z, rfl⟩
    simpa [sq, blumOrder] using blum_sq_pow_eq_one p q hblum z
  · rw [pow_blumSqrtExp_eq_blumSqrt]
    exact blumSqrt_sq_self p q hblum hx

/-- Squaring sequence `s_0, s_1 = s_0^2, ..., s_i = s_{i - 1}^2` modulo `n` in Blum–Goldwasser. -/
@[expose] def bgState (n : ℕ) (s₀ : (ZMod n)ˣ) : ℕ → (ZMod n)ˣ
  | 0 => s₀
  | i + 1 => (bgState n s₀ i) ^ 2

private lemma bgState_eq_pow (n : ℕ) (s₀ : (ZMod n)ˣ) (i : ℕ) :
    bgState n s₀ i = s₀ ^ (2 ^ i) := by
  induction i with
  | zero => simp [bgState]
  | succ i ih =>
    simp only [bgState, ih, ← pow_mul, Nat.pow_succ]

/-- Inner-product hard-core pad bit `⟨x, bits(s)⟩ mod 2`, computed with `Cslib.BitString.listDot`
against the variable-length binary expansion `Nat.bits` of the canonical residue of `s` (rather
than Blum–Goldwasser 1984's LSB extraction). Original algebraic variant for this library. -/
@[expose] def bgPadBit (n : ℕ) (x : List Bool) (s : (ZMod n)ˣ) : Bool :=
  Cslib.BitString.listDot x s.val.val.bits

/-- A Blum–Goldwasser ciphertext for a `k`-bit message under modulus `n`, carrying the inner-product
mask `mask`, the terminal squaring state `finalState = s_{k + 1} = s₀ ^ (2 ^ (k + 1))` (one
squaring past the last pad state `s_k`), and the masked message `bits`. -/
structure BGCiphertext (n k : ℕ) where
  /-- Inner-product mask `x` for the Goldreich–Levin pad bits. -/
  mask : List Bool
  /-- Terminal squaring state `s_{k + 1} = s₀ ^ (2 ^ (k + 1)) mod n`. -/
  finalState : (ZMod n)ˣ
  /-- Masked message bits `m_i ⊕ bgPadBit n x s_{i + 1}` for `0 ≤ i < k`. -/
  bits : Fin k → Bool

/-- Deterministic algebraic encryption map for the Goldreich–Levin inner-product variant of
Blum–Goldwasser encryption: given modulus `n`, mask `x`, seed `s₀ ∈ (ZMod n)ˣ`, and `k`-bit
message `m`, outputs `BGCiphertext n k` with `finalState = s_{k + 1}` and pad states
`s_1, …, s_k`. Original algebraic formalization; no probabilistic key generation or IND-CPA
security is formalized here. -/
@[expose] def bgEncrypt {k : ℕ} (n : ℕ) (x : List Bool) (s₀ : (ZMod n)ˣ) (m : Fin k → Bool) :
    BGCiphertext n k :=
  ⟨x, bgState n s₀ (k + 1), fun i ↦ xor (m i) (bgPadBit n x (bgState n s₀ (i.val + 1)))⟩

/-- Deterministic algebraic decryption map for the Goldreich–Levin inner-product variant of
Blum–Goldwasser encryption: given Blum primes `(p, q)` and `ct : BGCiphertext (p * q) k`,
computes `t = (p - 1)(q - 1) / 4`, `u = (t + 1) / 2`, `v = u ^ k % t`, recovers
`s₁ = ct.finalState ^ v` from `s_{k + 1}`, regenerates the pad bits on `s_1, …, s_k`, and outputs
`ct.bits ⊕ pad`. -/
@[expose] def bgDecrypt {k : ℕ} (p q : ℕ) (ct : BGCiphertext (p * q) k) : Fin k → Bool :=
  let t := blumOrder p q
  let u := blumSqrtExp p q
  let v := u ^ k % t
  let s₁ := ct.finalState ^ v
  fun i ↦ xor (ct.bits i) (bgPadBit (p * q) ct.mask (bgState (p * q) s₁ i.val))

/-- Blum–Goldwasser seed recovery: for any Blum modulus `n = p * q`, any message length `k : ℕ`,
and any initial seed `s₀ ∈ (ZMod (p * q))ˣ`, raising `s_{k + 1}` to `v = u ^ k % t` recovers
`s₁ = s₀ ^ 2` exactly. -/
theorem bgState_recover_s1 {p q k : ℕ} (h : IsBlumModulus p q) (s₀ : (ZMod (p * q))ˣ) :
    (bgState (p * q) s₀ (k + 1)) ^ (blumSqrtExp p q ^ k % blumOrder p q) =
      bgState (p * q) s₀ 1 := by
  have : NeZero (p * q) :=
    let ⟨⟨hp, _⟩, ⟨hq, _⟩, _⟩ := h
    ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  obtain ⟨_, h2u, _⟩ := blum_sq_inv_explicit h
  set t := blumOrder p q
  set u := blumSqrtExp p q
  set s₁ := bgState (p * q) s₀ 1
  have hs1_eq : s₁ = s₀ ^ 2 := by simp [s₁, bgState]
  have hs1_kill : s₁ ^ t = 1 := by
    rw [hs1_eq]
    exact blum_sq_pow_eq_one p q h s₀
  have hsk_eq : bgState (p * q) s₀ (k + 1) = s₁ ^ (2 ^ k) := by
    rw [bgState_eq_pow, hs1_eq, ← pow_mul, ← pow_succ']
  have hpow_mod : ∀ a : ℕ, s₁ ^ (a % t) = s₁ ^ a := by
    intro a
    conv_rhs => rw [← Nat.div_add_mod a t]
    rw [pow_add, pow_mul, hs1_kill, one_pow, one_mul]
  have hpow_t_add_one : ∀ m : ℕ, s₁ ^ ((t + 1) ^ m) = s₁ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_mul, ih, pow_succ, hs1_kill, one_mul]
  rw [hsk_eq, ← pow_mul]
  have hmod_mul : s₁ ^ (2 ^ k * (u ^ k % t)) = s₁ ^ (2 ^ k * u ^ k) := by
    rw [mul_comm (2 ^ k), pow_mul, hpow_mod, ← pow_mul, mul_comm (u ^ k)]
  rw [hmod_mul, ← mul_pow, h2u, hpow_t_add_one]

/-- Deterministic algebraic decryption correctness for the inner-product Blum–Goldwasser variant:
for every Blum modulus `n = p * q`, message length `k : ℕ`, mask `x`, seed `s₀`, and message
`m : Fin k → Bool`, `bgDecrypt p q (bgEncrypt (p * q) x s₀ m) = m`. -/
theorem bgDecrypt_bgEncrypt {p q k : ℕ} (h : IsBlumModulus p q)
    (x : List Bool) (s₀ : (ZMod (p * q))ˣ) (m : Fin k → Bool) :
    bgDecrypt p q (bgEncrypt (p * q) x s₀ m) = m := by
  funext i
  simp only [bgDecrypt, bgEncrypt]
  rw [bgState_recover_s1 h s₀]
  have hst : bgState (p * q) (bgState (p * q) s₀ 1) i.val = bgState (p * q) s₀ (i.val + 1) := by
    rw [bgState_eq_pow, bgState_eq_pow, bgState_eq_pow, ← pow_mul, pow_one, ← pow_succ']
  rw [hst]
  cases m i <;> cases bgPadBit (p * q) x (bgState (p * q) s₀ (i.val + 1)) <;> rfl

end Cslib.Crypto
