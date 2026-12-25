/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
public import CslibFrontier.Crypto.Computational.CompositeResiduosity
public import CslibFrontier.Crypto.Computational.Encryption.Basic
public import CslibFrontier.Crypto.Computational.UnitSampling
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Tactic.RealizePPT
import Mathlib.FieldTheory.Finite.Basic

/-!
# Paillier encryption

Paillier's public-key encryption scheme ([KatzLindell2020], Construction 15.11, locator not
verified) over a modulus generator `gen` that outputs valid descriptions `(p, q)` of balanced
moduli `N = p * q`:

* key generation draws `(p, q) ← gen n` and outputs the public key `N` and the secret key
  `⟨N, φ(N)⟩`;
* encryption of `m` draws a unit `r` modulo `N` and outputs `c = (1 + N) ^ m * r ^ N mod N ^ 2`;
* decryption validates canonical secret-key and ciphertext encodings together with
  `1 < N`, `gcd(N, t) = 1`, `c < N ^ 2`, and `gcd(c, N) = 1`, and outputs
  `some (((c ^ φ(N) mod N ^ 2) - 1) / N * φ(N)⁻¹ mod N)` (or `none` on invalid inputs).

Decryption is correct because raising `c` to the power `φ(N)` removes the randomness and leaves
`1 + m * φ(N) * N` modulo `N ^ 2`. Multiplying two ciphertexts modulo `N ^ 2` preserves plaintext
addition under decryption modulo `N`.

The randomness `r` is drawn from `n + |N|` fair coins with `ProbComp.sampleModNat`; a draw that
is not a unit modulo `N` is replaced by `1`, so decryption is correct on every ciphertext in the
support. Decryption computes `φ(N)⁻¹ mod N` as `φ(N) ^ (φ(N) - 1) mod N`, which is the inverse by
Euler's theorem because `gcd(N, φ(N)) = 1`. Modular exponentiation is square-and-multiply.

The modulus generator is a parameter: validity of its outputs is part of their type, and its
efficiency is a hypothesis of the polynomial-time statements. Constructing such a generator is not
part of this file.

## Main definitions

* `Cslib.Crypto.Paillier.validCiphertext`: canonical unit ciphertext predicate modulo `N ^ 2`.
* `Cslib.Crypto.Paillier.keyGen`, `Cslib.Crypto.Paillier.encrypt`, `Cslib.Crypto.Paillier.decrypt`:
  the Paillier scheme on binary words (`decrypt` returns `Option (List Bool)`).
* `Cslib.Crypto.Paillier.addCiphertexts`: validated multiplication of canonical unit ciphertexts
  modulo `N ^ 2` (returning `[]` on invalid inputs).

## Main results

* `Cslib.Crypto.Paillier.ciphertext_lt`, `Cslib.Crypto.Paillier.coprime_ciphertext`: range and
  coprimality invariants of `ciphertext`.
* `Cslib.Crypto.Paillier.decryptNat_eq`: decryption correctness on natural numbers.
* `Cslib.Crypto.Paillier.validCiphertext_encNat`: `encNat` encodes unit residues below `N ^ 2` to
  valid ciphertexts.
* `Cslib.Crypto.Paillier.decrypt_eq_none_iff`, `Cslib.Crypto.Paillier.decrypt_encNat`: exact
  rejection characterization and evaluation of word-level `decrypt`.
* `Cslib.Crypto.Paillier.addCiphertexts_eq_nil_iff`,
  `Cslib.Crypto.Paillier.addCiphertexts_encNat`: exact rejection characterization and evaluation of
  `addCiphertexts`.
* `Cslib.Crypto.Paillier.isPPTOn_keyGen`, `Cslib.Crypto.Paillier.isPPTOn_encrypt`,
  `Cslib.Crypto.Paillier.computableInPolyTime_decrypt`,
  `Cslib.Crypto.Paillier.computableInPolyTime_addCiphertexts`: key generation and encryption are
  uniform strict PPT, and decryption and homomorphic addition are polynomial-time.
* `Cslib.Crypto.Paillier.decrypt_encrypt`: perfect correctness.
* `Cslib.Crypto.Paillier.decrypt_addCiphertexts`: preservation of plaintext addition under
  decryption (the first condition of [KatzLindell2020], Definition 15.14).

## Scope and limitations

* `decrypt_addCiphertexts` establishes preservation of plaintext addition under decryption,
  corresponding to the first condition of [KatzLindell2020], Definition 15.14. It does not
  establish the second condition (equality of the multiplied-encryption distribution with fresh
  encryptions of the sum), which is generally false for the implemented dyadic sampler plus
  `unitOrOne`: at `N = 143`, `n = 0`, and `m₁ = m₂ = 0`, a fresh ciphertext `encNat 1` has mass
  `44 / 256 = 11 / 64`, while multiplying two independent encryptions gives mass
  `2316 / 65536 = 579 / 16384`. The scheme at a fixed modulus with exactly uniform randomness,
  in `CslibFrontier.Crypto.Computational.Paillier.Finite`, satisfies both conditions.
  `CslibFrontier.Crypto.Computational.Paillier.Statistical` bounds the statistical distance for
  the implemented word algorithms by `10 / 2 ^ n` when both modulus factors have at least `n`
  bits. The IND-CPA reduction ([KatzLindell2020], Theorem 15.13, locator not verified) is in
  `CslibFrontier.Crypto.Computational.Paillier.Security`.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], Chapter 15,
  Construction 15.11 and Example 15.12 (locators not verified).
-/

@[expose] public section

namespace Cslib.Crypto.Paillier

open Probability Turing.MultiTapeTM BalancedModulus

/-! ### Arithmetic on natural numbers -/

/-- The Paillier ciphertext `(1 + N) ^ m * r ^ N mod N ^ 2` ([KatzLindell2020],
Construction 15.11, locator not verified). -/
def ciphertext (N m r : ℕ) : ℕ := powMod (N ^ 2) (1 + N) m * powMod (N ^ 2) r N % N ^ 2

/-- Paillier decryption of `c` with modulus `N` and totient `t` ([KatzLindell2020],
Construction 15.11, locator not verified): validates `1 < N`, `N.Coprime t`, `c < N ^ 2`, and
`c.Coprime N`, returning `some (((c ^ t mod N ^ 2) - 1) / N * t⁻¹ mod N)` where `t⁻¹ mod N` is
computed as `t ^ (t - 1) mod N`, or `none` if validation fails. -/
def decryptNat (N t c : ℕ) : Option ℕ :=
  if 1 < N ∧ N.Coprime t ∧ c < N ^ 2 ∧ c.Coprime N then
    some ((powMod (N ^ 2) c t - 1) / N * powMod N t (t - 1) % N)
  else
    none

/-- Exact rejection characterization for `decryptNat`. -/
theorem decryptNat_eq_none_iff {N t c : ℕ} :
    decryptNat N t c = none ↔ ¬ (1 < N ∧ N.Coprime t ∧ c < N ^ 2 ∧ c.Coprime N) := by
  unfold decryptNat
  split_ifs with h <;> simp [h]

/-- Every `ciphertext N m r` lies strictly below `N ^ 2` when `N ≠ 0`. -/
theorem ciphertext_lt {N : ℕ} (hN : N ≠ 0) (m r : ℕ) : ciphertext N m r < N ^ 2 :=
  Nat.mod_lt _ (pow_pos (Nat.pos_of_ne_zero hN) 2)

/-- Every `ciphertext N m r` is coprime to `N` whenever `r` is coprime to `N`. -/
theorem coprime_ciphertext {N m r : ℕ} (hr : r.Coprime N) :
    (ciphertext N m r).Coprime N := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [ciphertext, powMod]
  have hN2 : N ^ 2 ≠ 0 := pow_ne_zero 2 hN
  have h1 : ciphertext N m r ≡ (1 + N) ^ m * r ^ N [MOD N ^ 2] := by
    simpa only [ciphertext, powMod_of_ne_zero hN2] using
      (Nat.mod_modEq _ (N ^ 2)).trans ((Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _))
  have h2 : (1 + N) ^ m * r ^ N ≡ 1 ^ m * r ^ N [MOD N] :=
    ((by simp [Nat.ModEq] : 1 + N ≡ 1 [MOD N]).pow m).mul_right _
  have hmod : ciphertext N m r % N = r ^ N % N := by
    simpa only [Nat.ModEq, one_pow, one_mul] using
      (h1.of_dvd (dvd_pow_self N two_ne_zero)).trans h2
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hmod, ← Nat.gcd_rec, Nat.gcd_comm]
  exact hr.pow_left N

/-- A Paillier ciphertext is `(1 + N) ^ m * r ^ N` modulo `N ^ 2`. -/
theorem natCast_ciphertext {N : ℕ} (hN : N ≠ 0) (m r : ℕ) :
    (ciphertext N m r : ZMod (N ^ 2)) = (1 + N) ^ m * (r : ZMod (N ^ 2)) ^ N := by
  have hN2 : N ^ 2 ≠ 0 := pow_ne_zero 2 hN
  simp only [ciphertext, powMod_of_ne_zero hN2, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_pow,
    Nat.cast_add, Nat.cast_one]

/-- Correctness of Paillier decryption ([KatzLindell2020], Construction 15.11, locator not
verified; source audit tracked in #6060): if `c < N ^ 2` satisfies
`c ≡ (1 + N) ^ m * r ^ N (mod N ^ 2)` for some `r` coprime to `N`, and `gcd(N, φ(N)) = 1`, then
decryption with the totient `φ(N)` returns `some (m mod N)`. -/
theorem decryptNat_eq {N c m r : ℕ} (hN : 1 < N) (hcop : N.Coprime N.totient)
    (hlt : c < N ^ 2) (hr : r.Coprime N)
    (hc : (c : ZMod (N ^ 2)) = (1 + N) ^ m * (r : ZMod (N ^ 2)) ^ N) :
    decryptNat N N.totient c = some (m % N) := by
  have hN0 : N ≠ 0 := by lia
  -- Raising `c` to the power `φ(N)` leaves `1 + (m * φ(N) mod N) * N`.
  have hpow : c ^ N.totient % N ^ 2 = 1 + m * N.totient % N * N := by
    rw [← ZMod.val_one_add_natCast_mul hN, ← one_add_pow_mul_pow_pow_totient m hr, ← hc,
      ← Nat.cast_pow, ZMod.val_natCast]
  have hc_cop : c.Coprime N := by
    have hmod : c ^ N.totient % N = 1 := by
      have hm := congrArg (· % N) hpow
      rwa [Nat.mod_mod_of_dvd _ (dvd_pow_self N two_ne_zero), Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hN] at hm
    have hpow_cop : (c ^ N.totient).Coprime N := by
      rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hmod, Nat.gcd_one_left]
    exact (Nat.coprime_pow_left_iff (Nat.totient_pos.mpr (by lia)) c N).mp hpow_cop
  -- `φ(N) ^ (φ(N) - 1)` inverts `φ(N)` modulo `N`, by Euler's theorem.
  have heuler : (N.totient : ZMod N) ^ N.totient = 1 := by
    simpa only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] using
      congrArg Units.val (ZMod.pow_totient (ZMod.unitOfCoprime N.totient hcop.symm))
  rw [decryptNat, ite_eq_left ⟨hN, hcop, hlt, hc_cop⟩]
  refine congrArg some ?_
  rw [powMod_of_ne_zero (pow_ne_zero 2 hN0), powMod_of_ne_zero hN0, hpow,
    Nat.add_sub_cancel_left, Nat.mul_div_cancel _ (show 0 < N by lia),
    ← ZMod.natCast_eq_natCast_iff']
  simp only [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_pow]
  calc (m : ZMod N) * N.totient * (N.totient : ZMod N) ^ (N.totient - 1)
      = m * (N.totient : ZMod N) ^ (N.totient - 1 + 1) := by rw [pow_succ]; ring
    _ = m := by rw [Nat.sub_add_cancel (Nat.totient_pos.mpr (by lia)), heuler, mul_one]

/-! ### The scheme on binary words -/

/-- Paillier key generation ([KatzLindell2020], Construction 15.11, locator not verified; source
audit tracked in #6060) over a modulus generator `gen`: draw `(p, q) ← gen n` and output the public
key `N = p * q` and the secret key `⟨N, φ(N)⟩`, with `φ(N) = (p - 1) * (q - 1)`. -/
noncomputable def keyGen (gen : ℕ → ProbComp Desc) (n : ℕ) : ProbComp (List Bool × List Bool) :=
  do
  let d ← gen n
  return (encNat d.modulus, encProd encNat encNat (d.modulus, d.totient))

/-- Paillier encryption ([KatzLindell2020], Construction 15.11, locator not verified; source audit
tracked in #6060) of `m` under the public key `pk = N`: draw `r < N` from `n + |N|` fair coins, use
`1` instead if `r` is not a unit modulo `N`, and output `(1 + N) ^ m * r ^ N mod N ^ 2`. -/
noncomputable def encrypt (n : ℕ) (pk : List Bool) (m : ℕ) : ProbComp (List Bool) := do
  let r ← ProbComp.sampleModNat (n + (encNat (ofBits pk)).length) (ofBits pk)
  return encNat (ciphertext (ofBits pk) m (unitOrOne (ofBits pk) r))

/-- Whether `ct` is the canonical `encNat` encoding of a unit residue strictly below `N ^ 2`
(`encNat (ofBits ct) = ct`, `0 < ofBits ct < N ^ 2`, and `(ofBits ct).Coprime N`). -/
def validCiphertext (N : ℕ) (ct : List Bool) : Bool :=
  let c := ofBits ct
  (encNat c == ct) && decide (0 < c ∧ c < N ^ 2 ∧ c.Coprime N)

/-- Exact characterization of `validCiphertext`. -/
theorem validCiphertext_eq_true_iff {N : ℕ} {ct : List Bool} :
    validCiphertext N ct = true ↔
      encNat (ofBits ct) = ct ∧ 0 < ofBits ct ∧ ofBits ct < N ^ 2 ∧ (ofBits ct).Coprime N := by
  simp only [validCiphertext, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]

/-- Any residue `c < N ^ 2` coprime to `N > 1` encodes via `encNat` to a valid ciphertext. -/
theorem validCiphertext_encNat {N c : ℕ} (hN : 1 < N) (hlt : c < N ^ 2) (hcop : c.Coprime N) :
    validCiphertext N (encNat c) = true := by
  have hc0 : 0 < c := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.coprime_zero_left] at hcop
    omega
  rw [validCiphertext_eq_true_iff]
  simp only [ofBits_encNat, true_and]
  exact ⟨hc0, hlt, hcop⟩

/-- Paillier decryption ([KatzLindell2020], Construction 15.11, locator not verified; source audit
tracked in #6060) of `ct` under the secret key `sk = ⟨N, φ(N)⟩`: enforces canonical
`encProd encNat encNat` secret-key framing and canonical `encNat` ciphertext encoding before
delegating to `decryptNat`. -/
def decrypt (sk ct : List Bool) : Option (List Bool) :=
  let N := ofBits (undelimit sk)
  let t := ofBits (dropDelimited sk)
  if (encProd encNat encNat (N, t) == sk) && (encNat (ofBits ct) == ct) then
    (decryptNat N t (ofBits ct)).map encNat
  else
    none

/-- Homomorphic addition: multiply two validated canonical unit ciphertexts modulo `N ^ 2` under a
canonical public key `pk = encNat N`, returning `[]` if `pk`, `ct₁`, or `ct₂` is invalid. -/
def addCiphertexts (pk ct₁ ct₂ : List Bool) : List Bool :=
  let N := ofBits pk
  if (encNat N == pk) && validCiphertext N ct₁ && validCiphertext N ct₂ then
    encNat (ofBits ct₁ * ofBits ct₂ % N ^ 2)
  else
    []

/-! ### Efficiency -/

attribute [local fun_prop] computableInPolyTime_powMod isPPTOn_sampleModNat
  computableInPolyTime_unitOrOne ComputableInPolyTime.binary_gcd'

/-- Squaring is computable in polynomial time. -/
theorem computableInPolyTime_sq {α : Type} {input : α ↪ List Bool} {N : α → ℕ}
    (hN : ComputableInPolyTime N input encNat) :
    ComputableInPolyTime (fun a => N a ^ 2) input encNat := by
  simpa only [sq] using ComputableInPolyTime.binary_mul' hN hN

/-- `ciphertext` is computable in polynomial time. -/
@[local fun_prop]
theorem computableInPolyTime_ciphertext {α : Type} {input : α ↪ List Bool} {N m r : α → ℕ}
    (hN : ComputableInPolyTime N input encNat) (hm : ComputableInPolyTime m input encNat)
    (hr : ComputableInPolyTime r input encNat) :
    ComputableInPolyTime (fun a => ciphertext (N a) (m a) (r a)) input encNat := by
  realize_ppt [ciphertext]

/-- `decryptNat` is computable in polynomial time. -/
theorem computableInPolyTime_decryptNat {α : Type} {input : α ↪ List Bool} {N t c : α → ℕ}
    (hN : ComputableInPolyTime N input encNat) (ht : ComputableInPolyTime t input encNat)
    (hc : ComputableInPolyTime c input encNat) :
    ComputableInPolyTime (fun a => decryptNat (N a) (t a) (c a)) input
      (encSilentOption encNat) := by
  realize_ppt [decryptNat, Nat.Coprime]

/-- Forgetting validity does not change the encoding of a description. -/
private theorem computableInPolyTime_val :
    ComputableInPolyTime (Subtype.val : Desc → ℕ × ℕ) encDesc (encProd encNat encNat) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computableInPolyTime_encNat_bits {α : Type} {input : α ↪ List Bool} {m : α → ℕ}
    (hm : ComputableInPolyTime m input encNat) :
    ComputableInPolyTime (fun a => (encNat (m a) : List Bool)) input encBits :=
  hm.encoding_comp

private theorem computableInPolyTime_encProd_encNat_bits {α : Type} {input : α ↪ List Bool}
    {a b : α → ℕ} (ha : ComputableInPolyTime a input encNat)
    (hb : ComputableInPolyTime b input encNat) :
    ComputableInPolyTime (fun x => (encProd encNat encNat (a x, b x) : List Bool)) input
      encBits :=
  (ha.prod hb).encoding_comp

attribute [local fun_prop] computableInPolyTime_decryptNat computableInPolyTime_val
  computableInPolyTime_encNat_bits computableInPolyTime_encProd_encNat_bits

/-- `keyGen gen` is uniformly strict PPT whenever the modulus generator `gen` is. -/
theorem isPPTOn_keyGen {gen : ℕ → ProbComp Desc} (hgen : IsPPTOn encUnary encDesc gen) :
    IsPPTOn encUnary (encProd encBits encBits) (keyGen gen) := by
  realize_ppt [keyGen, BalancedModulus.Desc.modulus, BalancedModulus.Desc.totient]

/-- `encrypt` is uniformly strict PPT. -/
theorem isPPTOn_encrypt :
    IsPPTOn (encProd encUnary (encProd encBits encNat)) encBits
      (fun ⟨n, pk, m⟩ => encrypt n pk m) := by
  realize_ppt [encrypt]

/-- `decrypt` is computable in polynomial time. -/
theorem computableInPolyTime_decrypt :
    ComputableInPolyTime (fun x : List Bool × List Bool => decrypt x.1 x.2)
      (encProd encBits encBits) (encSilentOption encBits) := by
  realize_ppt [decrypt]

/-- `addCiphertexts` is computable in polynomial time. -/
theorem computableInPolyTime_addCiphertexts :
    ComputableInPolyTime
      (fun ⟨pk, ct₁, ct₂⟩ => addCiphertexts pk ct₁ ct₂)
      (encProd encBits (encProd encBits encBits)) encBits := by
  realize_ppt [addCiphertexts, validCiphertext, Nat.Coprime]

/-! ### Correctness and the additive homomorphism -/

/-- Exact rejection characterization for word-level `decrypt`. -/
theorem decrypt_eq_none_iff {sk ct : List Bool} :
    decrypt sk ct = none ↔
      ¬ (encProd encNat encNat (ofBits (undelimit sk), ofBits (dropDelimited sk)) = sk ∧
        encNat (ofBits ct) = ct ∧
        1 < ofBits (undelimit sk) ∧
        (ofBits (undelimit sk)).Coprime (ofBits (dropDelimited sk)) ∧
        ofBits ct < ofBits (undelimit sk) ^ 2 ∧
        (ofBits ct).Coprime (ofBits (undelimit sk))) := by
  dsimp only [decrypt]
  split_ifs with h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    simp only [Option.map_eq_none_iff, decryptNat_eq_none_iff, h.1, h.2, true_and]
  · simp only [Bool.and_eq_true, beq_iff_eq, not_and] at h
    refine ⟨fun _ h' => h h'.1 h'.2.1, fun _ => rfl⟩

/-- Evaluation of `decrypt` on canonically encoded `(N, t)` and `c`. -/
theorem decrypt_encNat (N t c : ℕ) :
    decrypt (encProd encNat encNat (N, t)) (encNat c) = (decryptNat N t c).map encNat := by
  simp only [decrypt, undelimit_encProd, dropDelimited_encProd, ofBits_encNat, beq_self_eq_true,
    Bool.and_self, ↓reduceIte]

/-- Exact rejection characterization for `addCiphertexts`. -/
theorem addCiphertexts_eq_nil_iff {pk ct₁ ct₂ : List Bool} :
    addCiphertexts pk ct₁ ct₂ = [] ↔
      ¬ (encNat (ofBits pk) = pk ∧ validCiphertext (ofBits pk) ct₁ = true ∧
        validCiphertext (ofBits pk) ct₂ = true) := by
  dsimp only [addCiphertexts]
  split_ifs with h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨_, hv₁⟩, hv₂⟩
    rw [validCiphertext_eq_true_iff] at hv₁ hv₂
    have hN1 : 1 < ofBits pk := by
      by_contra hle
      have : ofBits pk ^ 2 ≤ 1 := by nlinarith
      omega
    have hprod_cop : (ofBits ct₁ * ofBits ct₂ % ofBits pk ^ 2).Coprime (ofBits pk) := by
      rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec,
        Nat.mod_mod_of_dvd _ (dvd_pow_self (ofBits pk) two_ne_zero), ← Nat.gcd_rec, Nat.gcd_comm]
      exact hv₁.2.2.2.mul_left hv₂.2.2.2
    have hne0 : ofBits ct₁ * ofBits ct₂ % ofBits pk ^ 2 ≠ 0 := fun h0 => by
      rw [h0, Nat.coprime_zero_left] at hprod_cop
      omega
    have hne_nil : encNat (ofBits ct₁ * ofBits ct₂ % ofBits pk ^ 2) ≠ [] := fun hnil =>
      hne0 (encNat.injective (hnil.trans (by rfl : [] = encNat 0)))
    simp only [hne_nil, false_iff, not_not]
    exact ⟨‹encNat (ofBits pk) = pk›, validCiphertext_eq_true_iff.mpr hv₁,
      validCiphertext_eq_true_iff.mpr hv₂⟩
  · simp only [Bool.and_eq_true, beq_iff_eq, not_and, and_assoc] at h ⊢
    exact ⟨fun _ => h, fun _ => trivial⟩

/-- Evaluation of `addCiphertexts` on a canonical `encNat` public key and unit ciphertexts below
`N ^ 2`. -/
theorem addCiphertexts_encNat {N c₁ c₂ : ℕ}
    (h₁_lt : c₁ < N ^ 2) (h₁_cop : c₁.Coprime N)
    (h₂_lt : c₂ < N ^ 2) (h₂_cop : c₂.Coprime N) :
    addCiphertexts (encNat N) (encNat c₁) (encNat c₂) = encNat (c₁ * c₂ % N ^ 2) := by
  rcases lt_or_ge 1 N with hN | hN
  · simp only [addCiphertexts, ofBits_encNat, beq_self_eq_true,
      validCiphertext_encNat hN h₁_lt h₁_cop, validCiphertext_encNat hN h₂_lt h₂_cop,
      Bool.and_self, ↓reduceIte]
  · obtain rfl | rfl : N = 0 ∨ N = 1 := by omega
    · omega
    · obtain rfl : c₁ = 0 := by omega
      obtain rfl : c₂ = 0 := by omega
      decide

/-- Key pairs in the support of `keyGen gen n` come from a valid description. -/
theorem exists_of_mem_support_keyGen {gen : ℕ → ProbComp Desc} {n : ℕ}
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (keyGen gen n)).support) :
    ∃ d : Desc, keys = (encNat d.modulus, encProd encNat encNat (d.modulus, d.totient)) := by
  simp only [keyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.support_pure, Set.mem_singleton_iff] at hkeys
  obtain ⟨d, _, rfl⟩ := hkeys
  exact ⟨d, rfl⟩

/-- Ciphertexts in the support of `encrypt n (encNat N) m` are `ciphertext N m r'` for some
`r'` coprime to `N`. -/
theorem exists_of_mem_support_encrypt {n N m : ℕ} {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (encrypt n (encNat N) m)).support) :
    ∃ r : ℕ, r.Coprime N ∧ ct = encNat (ciphertext N m r) := by
  simp only [encrypt, ofBits_encNat, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hct
  obtain ⟨r, _, rfl⟩ := hct
  exact ⟨unitOrOne N r, coprime_unitOrOne N r, rfl⟩

/-- Perfect correctness of Paillier encryption ([KatzLindell2020], Construction 15.11, locator not
verified; source audit tracked in #6060): for every key pair in the support of `keyGen gen n`,
every message `m < N`, and every ciphertext `ct` in the support of `encrypt n pk m`, decryption
returns `some (encNat m)`. -/
theorem decrypt_encrypt {gen : ℕ → ProbComp Desc} {n : ℕ} {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (keyGen gen n)).support) {m : ℕ} (hm : m < ofBits keys.1)
    {ct : List Bool} (hct : ct ∈ (ProbComp.eval (encrypt n keys.1 m)).support) :
    decrypt keys.2 ct = some (encNat m) := by
  obtain ⟨d, hk⟩ := exists_of_mem_support_keyGen hkeys
  simp only [hk, ofBits_encNat] at hm hct ⊢
  obtain ⟨r, hr, hct_eq⟩ := exists_of_mem_support_encrypt hct
  rw [hct_eq, decrypt_encNat, d.totient_eq, decryptNat_eq d.one_lt_modulus d.coprime_totient
    (ciphertext_lt (NeZero.ne _) m r) hr (natCast_ciphertext (NeZero.ne _) m r),
    Nat.mod_eq_of_lt hm, Option.map_some]

/-- **Preservation of plaintext addition under decryption** ([KatzLindell2020], Definition 15.14
and the discussion of Paillier encryption that follows it): for every key pair in the support of
`keyGen gen n` and ciphertexts `ct₁`, `ct₂` in the supports of `encrypt n pk m₁` and
`encrypt n pk m₂`, the product `addCiphertexts pk ct₁ ct₂` decrypts to `some ((m₁ + m₂) mod N)`.

Note: [KatzLindell2020], Definition 15.14 additionally requires equality of the
multiplied-ciphertext distribution with fresh encryptions of the sum. That distribution clause is
not established here (and fails for the dyadic sampler plus `unitOrOne`: at `N = 143`, `n = 0`, and
`m₁ = m₂ = 0`, fresh `encNat 1` has probability mass `44 / 256 = 11 / 64`, whereas multiplying two
independent encryptions yields mass `2316 / 65536 = 579 / 16384`). The fixed-modulus scheme in
`CslibFrontier.Crypto.Computational.Paillier.Finite` satisfies it
(`Cslib.Crypto.eval_mul_paillierEncrypt`). For the word algorithm,
`Cslib.Crypto.Paillier.closeTo_addCiphertexts` in `Paillier.Statistical` bounds the statistical
distance by `10 / 2 ^ n` when both modulus factors have at least `n` bits. -/
theorem decrypt_addCiphertexts {gen : ℕ → ProbComp Desc} {n : ℕ} {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (keyGen gen n)).support) {m₁ m₂ : ℕ} {ct₁ ct₂ : List Bool}
    (hct₁ : ct₁ ∈ (ProbComp.eval (encrypt n keys.1 m₁)).support)
    (hct₂ : ct₂ ∈ (ProbComp.eval (encrypt n keys.1 m₂)).support) :
    decrypt keys.2 (addCiphertexts keys.1 ct₁ ct₂) =
      some (encNat ((m₁ + m₂) % ofBits keys.1)) := by
  obtain ⟨d, hk⟩ := exists_of_mem_support_keyGen hkeys
  simp only [hk, ofBits_encNat] at hct₁ hct₂ ⊢
  obtain ⟨r₁, hr₁, hct₁_eq⟩ := exists_of_mem_support_encrypt hct₁
  obtain ⟨r₂, hr₂, hct₂_eq⟩ := exists_of_mem_support_encrypt hct₂
  have hN : d.modulus ≠ 0 := NeZero.ne _
  rw [hct₁_eq, hct₂_eq, addCiphertexts_encNat (ciphertext_lt hN m₁ r₁)
    (coprime_ciphertext hr₁) (ciphertext_lt hN m₂ r₂) (coprime_ciphertext hr₂),
    decrypt_encNat, d.totient_eq, decryptNat_eq (m := m₁ + m₂) d.one_lt_modulus d.coprime_totient
      (Nat.mod_lt _ (pow_pos (NeZero.pos d.modulus) 2)) (Nat.Coprime.mul_left hr₁ hr₂) ?_,
    Option.map_some]
  rw [ZMod.natCast_mod, Nat.cast_mul, natCast_ciphertext hN, natCast_ciphertext hN]
  push_cast
  ring

end Cslib.Crypto.Paillier
