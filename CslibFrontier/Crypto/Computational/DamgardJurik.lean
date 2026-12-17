/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Paillier.Algebra
public import Cslib.Probability.PMF
public import Mathlib.Data.Nat.Factorial.Basic
import CslibFrontier.Tactic.SumRing
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Damgård–Jurik encryption: the fixed-modulus algebraic construction

This module formalizes the algebraic construction of the Damgård–Jurik cryptosystem for one fixed
modulus, in `ZMod (n ^ (s + 1))`: the extraction of discrete logarithms to the base `1 + n`,
correctness of decryption, the homomorphic identities, and exact uniform rerandomization. It has
no key generation, no word encodings, no efficiency certificates and no semantic security under
the decisional composite residuosity assumption.

The Damgård–Jurik cryptosystem (Damgård and Jurik, PKC 2001) generalizes Paillier encryption from
the modulus `n ^ 2` to `n ^ (s + 1)` for an expansion parameter `s ≥ 1`: a plaintext
`m : ZMod (n ^ s)` is encrypted with a unit `r` of `ZMod (n ^ (s + 1))` as
`(1 + n) ^ m * r ^ (n ^ s)` (`enc`). For `s = 1` this is Paillier encryption.

Decryption raises the ciphertext to a secret exponent `d`, a multiple of `φ(n)` coprime to `n`.
This removes the blinding factor (`pow_pow_totient_eq_one`) and leaves `(1 + n) ^ (m * d)`,
whose discrete logarithm the extraction algorithm of Damgård and Jurik recovers level by level
(`djExtract`). In `ZMod (n ^ (k + 2))`, the binomial theorem gives
`(1 + n) ^ i = 1 + n * ∑_{j < k + 1} C(i, j + 1) * n ^ j`, so the
function `L(u) = (u mod n ^ (k + 2) - 1) / n` (`levelL`) yields
`∑_{j < k + 1} C(i, j + 1) * n ^ j mod n ^ (k + 1)`. Knowing `i mod n ^ k` determines every term
with `j ≥ 1` modulo `n ^ (k + 1)`, by writing `C(i, j + 1)` as the falling factorial divided by
`(j + 1)!`. Subtracting these terms leaves `i mod n ^ (k + 1)` (`extractStep`). The division by
`(j + 1)!` needs `s < minFac n`, so that every factorial up to `s!` is a unit modulo `n`.

* `djExtract_one_add_pow`: the extraction inverts `i ↦ (1 + n) ^ i` on `ZMod (n ^ s)`, so
  `oneAddPowHom : Multiplicative (ZMod (n ^ s)) →* (ZMod (n ^ (s + 1)))ˣ` is injective
  (`oneAddPowHom_injective`).
* `dec_enc`: decryption inverts encryption.
* `enc_mul_enc`, `enc_pow`, `dec_mul`, `dec_pow`: the product of two ciphertexts encrypts the sum
  of the plaintexts and the `k`-th power encrypts the multiple `k * m`, and decryption turns the
  product of ciphertexts into the sum of plaintexts and the `k`-th power into `k * m`.
* `map_mul_enc_zero_eq`: multiplying a ciphertext by a fresh encryption of `0` gives a uniformly
  rerandomized ciphertext of the same plaintext.
* `val_djExtract_one`: for `s = 1` the extraction is the Paillier function
  `Paillier.logOneAdd`.

## Scope

The statements are exact algebraic identities in `ZMod (n ^ (s + 1))` for any modulus `n > 1` with
`s < minFac n` (for an RSA modulus `n = p * q`, any `s < min p q`). The secret exponent is any
multiple `d` of `φ(n)` coprime to `n`; the paper's choice with `d ≡ 1 mod n ^ s` is one of them.
Semantic security under the decisional composite residuosity assumption, key generation, word
encodings and efficiency certificates are outside the scope of this file. No theorem or page
numbers of the paper are cited.

## Main definitions

* `Cslib.Crypto.DamgardJurik.levelL`, `extractStep`, `extractNat`, `djExtract`: the extraction.
* `Cslib.Crypto.DamgardJurik.oneAddPowHom`: `m ↦ (1 + n) ^ m` as a group homomorphism.
* `Cslib.Crypto.DamgardJurik.enc`, `dec`: encryption and decryption.

## Main results

* `Cslib.Crypto.DamgardJurik.one_add_pow_eq_sum`: the truncated binomial expansion.
* `Cslib.Crypto.DamgardJurik.one_add_pow_pow_eq_one`, `pow_pow_totient_eq_one`: `1 + n` has order
  dividing `n ^ s`, and blinding factors vanish under `φ(n)`-th powers.
* `Cslib.Crypto.DamgardJurik.extractNat_eq`, `djExtract_one_add_pow`, `oneAddPowHom_injective`.
* `Cslib.Crypto.DamgardJurik.dec_enc`, `enc_mul_enc`, `enc_pow`, `dec_mul`, `dec_pow`,
  `map_mul_enc_zero_eq`.
* `Cslib.Crypto.DamgardJurik.val_djExtract_one`: the `s = 1` (Paillier) case.

## References

* I. Damgård and M. Jurik, *A Generalisation, a Simplification and Some Applications of Paillier's
  Probabilistic Public-Key System*, PKC 2001.
-/

public section

namespace Cslib.Crypto.DamgardJurik

open Probability

/-! ### Powers of `1 + n` -/

section OneAdd

variable (n : ℕ)

/-- **Truncated binomial expansion**: `(1 + n) ^ i = ∑_{j ≤ k} C(i, j) * n ^ j` in
`ZMod (n ^ (k + 1))`, since `n ^ j` vanishes there for `j > k`. -/
theorem one_add_pow_eq_sum (k i : ℕ) :
    (1 + (n : ZMod (n ^ (k + 1)))) ^ i =
      ∑ j ∈ Finset.range (k + 1), (i.choose j : ZMod (n ^ (k + 1))) *
        (n : ZMod (n ^ (k + 1))) ^ j := by
  have hzero : ∀ j, k + 1 ≤ j → (n : ZMod (n ^ (k + 1))) ^ j = 0 := fun j hj => by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj
    have hk : (n : ZMod (n ^ (k + 1))) ^ (k + 1) = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_self]
    rw [pow_add (n : ZMod (n ^ (k + 1))) (k + 1) t, hk, zero_mul]
  rw [add_comm (1 : ZMod (n ^ (k + 1))), add_pow]
  simp only [one_pow, mul_one]
  have h₁ : ∑ j ∈ Finset.range (i + 1), (n : ZMod (n ^ (k + 1))) ^ j * (i.choose j : ℕ) =
      ∑ j ∈ Finset.range (i + k + 1), (n : ZMod (n ^ (k + 1))) ^ j * (i.choose j : ℕ) :=
    Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun j _ hj => by
      rw [Finset.mem_range, not_lt] at hj
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
  have h₂ : ∑ j ∈ Finset.range (k + 1), (i.choose j : ZMod (n ^ (k + 1))) *
        (n : ZMod (n ^ (k + 1))) ^ j =
      ∑ j ∈ Finset.range (i + k + 1), (i.choose j : ZMod (n ^ (k + 1))) *
        (n : ZMod (n ^ (k + 1))) ^ j :=
    Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun j _ hj => by
      rw [Finset.mem_range, not_lt] at hj
      rw [hzero j hj, mul_zero]
  rw [h₁, h₂]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The binomial expansion with the constant term split off:
`(1 + n) ^ i = 1 + n * ∑_{j < k} C(i, j + 1) * n ^ j` in `ZMod (n ^ (k + 1))`. -/
private theorem one_add_pow_eq_one_add_mul (k i : ℕ) :
    (1 + (n : ZMod (n ^ (k + 1)))) ^ i =
      1 + n * ((∑ j ∈ Finset.range k, i.choose (j + 1) * n ^ j : ℕ) : ZMod (n ^ (k + 1))) := by
  sum_ring [one_add_pow_eq_sum, Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_sum,
    Nat.cast_mul, Nat.cast_pow]

/-- An element congruent to `1` modulo `n` has `n ^ s`-th power `1` in `ZMod (n ^ (s + 1))`. -/
theorem pow_pow_eq_one_of_dvd {s : ℕ} {x : ZMod (n ^ (s + 1))}
    (hx : (n : ZMod (n ^ (s + 1))) ∣ x - 1) : x ^ n ^ s = 1 := by
  have h := dvd_sub_pow_of_dvd_sub hx s
  rw [one_pow, ← Nat.cast_pow, ZMod.natCast_self, zero_dvd_iff, sub_eq_zero] at h
  exact h

/-- `1 + n` has order dividing `n ^ s` in `ZMod (n ^ (s + 1))`. -/
theorem one_add_pow_pow_eq_one (s : ℕ) : (1 + (n : ZMod (n ^ (s + 1)))) ^ n ^ s = 1 :=
  pow_pow_eq_one_of_dvd n (by rw [add_sub_cancel_left])

/-- An element of `ZMod (n ^ (s + 1))` whose reduction modulo `n` is `1` is congruent to `1`
modulo `n`. -/
theorem natCast_dvd_sub_one [NeZero n] {s : ℕ} {x : ZMod (n ^ (s + 1))}
    (hx : ZMod.castHom (dvd_pow_self n s.succ_ne_zero) (ZMod n) x = 1) :
    (n : ZMod (n ^ (s + 1))) ∣ x - 1 := by
  have : NeZero (n ^ (s + 1)) := ⟨pow_ne_zero _ (NeZero.ne n)⟩
  have hz : ZMod.castHom (dvd_pow_self n s.succ_ne_zero) (ZMod n) (x - 1) = 0 := by
    rw [map_sub, hx, map_one, sub_self]
  rw [← ZMod.natCast_zmod_val (x - 1), map_natCast, ZMod.natCast_eq_zero_iff] at hz
  obtain ⟨t, ht⟩ := hz
  rw [← ZMod.natCast_zmod_val (x - 1), ht, Nat.cast_mul]
  exact dvd_mul_right _ _

/-- **Blinding factors vanish**: for a unit `r` of `ZMod (n ^ (s + 1))`,
`(r ^ (n ^ s)) ^ φ(n) = 1`. -/
theorem pow_pow_totient_eq_one [NeZero n] {s : ℕ} (r : (ZMod (n ^ (s + 1)))ˣ) :
    ((r : ZMod (n ^ (s + 1))) ^ n ^ s) ^ n.totient = 1 := by
  rw [← pow_mul, mul_comm, pow_mul]
  refine pow_pow_eq_one_of_dvd n (natCast_dvd_sub_one n ?_)
  have h := congrArg Units.val (ZMod.pow_totient (ZMod.unitsMap
    (dvd_pow_self n s.succ_ne_zero) r))
  rw [Units.val_pow_eq_pow_val, ZMod.unitsMap_val, Units.val_one] at h
  rw [map_pow, ZMod.castHom_apply, h]

/-- The unit `1 + n` of `ZMod (n ^ (s + 1))`. -/
private def oneAddUnit [NeZero n] (s : ℕ) : (ZMod (n ^ (s + 1)))ˣ :=
  Units.ofPowEqOne _ (n ^ s) (one_add_pow_pow_eq_one n s) (pow_ne_zero _ (NeZero.ne n))

@[simp]
private theorem coe_oneAddUnit [NeZero n] (s : ℕ) :
    (oneAddUnit n s : ZMod (n ^ (s + 1))) = 1 + n :=
  rfl

/-- `m ↦ (1 + n) ^ m` from `ZMod (n ^ s)`, written multiplicatively, to the units of
`ZMod (n ^ (s + 1))`. -/
def oneAddPowHom [NeZero n] (s : ℕ) :
    Multiplicative (ZMod (n ^ s)) →* (ZMod (n ^ (s + 1)))ˣ where
  toFun a := oneAddUnit n s ^ (Multiplicative.toAdd a).val
  map_one' := by simp
  map_mul' a b := by
    have : NeZero (n ^ s) := ⟨pow_ne_zero _ (NeZero.ne n)⟩
    have h₁ : oneAddUnit n s ^ n ^ s = 1 := Units.pow_ofPowEqOne _ _
    simp only [toAdd_mul]
    rw [ZMod.val_add]
    exact (pow_eq_pow_mod _ h₁).symm.trans (pow_add _ _ _)

@[simp]
theorem coe_oneAddPowHom [NeZero n] (s : ℕ) (a : Multiplicative (ZMod (n ^ s))) :
    (oneAddPowHom n s a : ZMod (n ^ (s + 1))) = (1 + n) ^ (Multiplicative.toAdd a).val := by
  simp [oneAddPowHom]

end OneAdd

/-! ### Extraction of the discrete logarithm -/

section Extract

/-- The function `L` at level `k`: `(u mod n ^ (k + 1) - 1) / n`. -/
@[expose] def levelL (n k u : ℕ) : ℕ := (u % n ^ (k + 1) - 1) / n

/-- One extraction step: from `iprev = i mod n ^ k`, recover `i mod n ^ (k + 1)` as
`L(u) - ∑_{j < k} (iprev)_{j + 2} / (j + 2)! * n ^ (j + 1)` in `ZMod (n ^ (k + 1))`, where
`(iprev)_{j + 2}` is the falling factorial. -/
@[expose] def extractStep (n u k iprev : ℕ) : ℕ :=
  ((levelL n (k + 1) u : ZMod (n ^ (k + 1))) -
    ∑ j ∈ Finset.range k, (iprev.descFactorial (j + 2) : ZMod (n ^ (k + 1))) *
      ((j + 2).factorial : ZMod (n ^ (k + 1)))⁻¹ * (n : ZMod (n ^ (k + 1))) ^ (j + 1)).val

/-- The extraction after `k` steps, an exponent modulo `n ^ k`. -/
@[expose] def extractNat (n u : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => extractStep n u k (extractNat n u k)

/-- **The Damgård–Jurik extraction**: the discrete logarithm to the base `1 + n` of an element of
`ZMod (n ^ (s + 1))`, read modulo `n ^ s`. -/
@[expose] def djExtract (n s : ℕ) (x : ZMod (n ^ (s + 1))) : ZMod (n ^ s) :=
  (extractNat n x.val s : ℕ)

variable {n : ℕ}

/-- `L` at level `k + 1` reads `∑_{j < k + 1} C(i, j + 1) * n ^ j mod n ^ (k + 1)` off any
representative of `(1 + n) ^ i` modulo a power `n ^ (s + 1)` with `k + 1 ≤ s`. -/
private theorem levelL_eq (hn : 1 < n) {s k : ℕ} (hk : k + 1 ≤ s) (i : ℕ) :
    levelL n (k + 1) ((1 + (n : ZMod (n ^ (s + 1)))) ^ i).val =
      (∑ j ∈ Finset.range (k + 1), i.choose (j + 1) * n ^ j) % n ^ (k + 1) := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero (n ^ (s + 1)) := ⟨pow_ne_zero _ (NeZero.ne n)⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ j ∈ Finset.range (k + 1), i.choose (j + 1) * n ^ j := ⟨_, rfl⟩
  rw [← hS]
  have hdvd : n ^ (k + 1 + 1) ∣ n ^ (s + 1) := pow_dvd_pow n (by omega)
  have hcast : ((((1 + (n : ZMod (n ^ (s + 1)))) ^ i).val : ℕ) : ZMod (n ^ (k + 1 + 1))) =
      ((1 + n * S : ℕ) : ZMod (n ^ (k + 1 + 1))) := by
    rw [ZMod.natCast_val, ← ZMod.castHom_apply (h := hdvd), map_pow, map_add, map_one,
      map_natCast, one_add_pow_eq_one_add_mul, hS]
    push_cast
    ring
  have hmod := congrArg ZMod.val hcast
  rw [ZMod.val_natCast, ZMod.val_natCast] at hmod
  have hlt : 1 + n * (S % n ^ (k + 1)) < n * n ^ (k + 1) := by
    have h₁ : S % n ^ (k + 1) + 1 ≤ n ^ (k + 1) := Nat.mod_lt _ (by positivity)
    nlinarith
  have hsplit : 1 + n * S = 1 + n * (S % n ^ (k + 1)) + n * n ^ (k + 1) * (S / n ^ (k + 1)) := by
    conv_lhs => rw [← Nat.mod_add_div S (n ^ (k + 1))]
    ring
  rw [levelL, hmod, hsplit, pow_succ' n (k + 1), Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hlt, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by omega)]

/-- Multiplying by `n ^ (j + 1)` lifts a congruence modulo `n ^ k` to one modulo
`n ^ (k + 1)`. -/
private theorem natCast_mul_pow_eq {k a b : ℕ} (j : ℕ) (h : (a : ZMod (n ^ k)) = b) :
    (a : ZMod (n ^ (k + 1))) * (n : ZMod (n ^ (k + 1))) ^ (j + 1) =
      (b : ZMod (n ^ (k + 1))) * (n : ZMod (n ^ (k + 1))) ^ (j + 1) := by
  rw [ZMod.natCast_eq_natCast_iff] at h
  have hdvd : n ^ (k + 1) ∣ n ^ k * n ^ (j + 1) := by
    rw [← pow_add]
    exact pow_dvd_pow n (by omega)
  have h' := (h.mul_right' (n ^ (j + 1))).of_dvd hdvd
  rw [← ZMod.natCast_eq_natCast_iff] at h'
  push_cast at h'
  exact h'

/-- **Correctness of the extraction**: for `n > 1` and `s < minFac n`, after `k ≤ s` steps on
`(1 + n) ^ i ∈ ZMod (n ^ (s + 1))` the extraction holds `i mod n ^ k`. -/
theorem extractNat_eq (hn : 1 < n) {s : ℕ} (hs : s < n.minFac) (i : ℕ) :
    ∀ k ≤ s, extractNat n ((1 + (n : ZMod (n ^ (s + 1)))) ^ i).val k = i % n ^ k := by
  intro k
  induction k with
  | zero => intro _; simp [extractNat, Nat.mod_one]
  | succ k ih =>
    intro hk
    rw [extractNat, ih (by omega), extractStep, levelL_eq hn hk, ZMod.natCast_mod]
    have hterm : ∀ j ∈ Finset.range k,
        ((i % n ^ k).descFactorial (j + 2) : ZMod (n ^ (k + 1))) *
          ((j + 2).factorial : ZMod (n ^ (k + 1)))⁻¹ * (n : ZMod (n ^ (k + 1))) ^ (j + 1) =
        (i.choose (j + 2) : ZMod (n ^ (k + 1))) * (n : ZMod (n ^ (k + 1))) ^ (j + 1) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hcop : ((j + 2).factorial).Coprime (n ^ (k + 1)) :=
        (((Nat.coprime_factorial_iff (by omega)).mpr (by omega)).symm).pow_right _
      have hdesc : ((i % n ^ k).descFactorial (j + 2) : ZMod (n ^ k)) =
          (i.descFactorial (j + 2) : ZMod (n ^ k)) := by
        rw [← descPochhammer_eval_eq_descFactorial, ← descPochhammer_eval_eq_descFactorial,
          ZMod.natCast_mod]
      rw [mul_right_comm, natCast_mul_pow_eq j hdesc, mul_right_comm,
        Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
        mul_comm (((j + 2).factorial : ℕ) : ZMod (n ^ (k + 1))),
        mul_assoc (i.choose (j + 2) : ZMod (n ^ (k + 1))), ZMod.coe_mul_inv_eq_one _ hcop, mul_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ', Nat.choose_one_right]
    push_cast
    rw [pow_zero, mul_one, add_sub_cancel_left, ZMod.val_natCast]

/-- **The extraction inverts `i ↦ (1 + n) ^ i`** on `ZMod (n ^ s)`, for `n > 1` and
`s < minFac n`. -/
theorem djExtract_one_add_pow (hn : 1 < n) {s : ℕ} (hs : s < n.minFac) (i : ℕ) :
    djExtract n s ((1 + (n : ZMod (n ^ (s + 1)))) ^ i) = (i : ZMod (n ^ s)) := by
  rw [djExtract, extractNat_eq hn hs i s le_rfl, ZMod.natCast_mod]

/-- `djExtract` is a left inverse of `oneAddPowHom`. -/
theorem djExtract_oneAddPowHom [NeZero n] (hn : 1 < n) {s : ℕ} (hs : s < n.minFac)
    (a : Multiplicative (ZMod (n ^ s))) :
    djExtract n s (oneAddPowHom n s a) = Multiplicative.toAdd a := by
  have : NeZero (n ^ s) := ⟨pow_ne_zero _ (NeZero.ne n)⟩
  rw [coe_oneAddPowHom, djExtract_one_add_pow hn hs, ZMod.natCast_zmod_val]

/-- For `n > 1` and `s < minFac n`, `m ↦ (1 + n) ^ m` is injective on `ZMod (n ^ s)`. -/
theorem oneAddPowHom_injective [NeZero n] (hn : 1 < n) {s : ℕ} (hs : s < n.minFac) :
    Function.Injective (oneAddPowHom n s) := fun a b hab => by
  have h := congrArg (fun u : (ZMod (n ^ (s + 1)))ˣ => djExtract n s u) hab
  simp only [djExtract_oneAddPowHom hn hs] at h
  exact h

/-- For `s = 1` the extraction is the Paillier function `L`: both read
`(x - 1) / n mod n` off the least representative of `x`. -/
theorem val_djExtract_one [NeZero n] (x : ZMod (n ^ 2)) :
    (djExtract n 1 x).val = (Paillier.logOneAdd n x).val := by
  have : NeZero (n ^ 2) := ⟨pow_ne_zero _ (NeZero.ne n)⟩
  simp only [djExtract, extractNat, extractStep, levelL, Finset.range_zero, Finset.sum_empty,
    sub_zero, Paillier.logOneAdd, ZMod.val_natCast, pow_one]
  rw [Nat.mod_eq_of_lt (ZMod.val_lt x), zero_add, pow_one, Nat.mod_mod]

end Extract

/-! ### Encryption and decryption -/

section Scheme

variable {n s : ℕ}

/-- **Damgård–Jurik encryption** of `m : ZMod (n ^ s)` with the unit `r`:
`(1 + n) ^ m * r ^ (n ^ s)` in `ZMod (n ^ (s + 1))`. -/
@[expose] def enc (m : ZMod (n ^ s)) (r : (ZMod (n ^ (s + 1)))ˣ) : ZMod (n ^ (s + 1)) :=
  (1 + (n : ZMod (n ^ (s + 1)))) ^ m.val * (r : ZMod (n ^ (s + 1))) ^ n ^ s

/-- **Damgård–Jurik decryption** with the secret exponent `d`: the extracted discrete logarithm of
`c ^ d`, divided by `d`. -/
@[expose] def dec (d : ℕ) (c : ZMod (n ^ (s + 1))) : ZMod (n ^ s) :=
  djExtract n s (c ^ d) * (d : ZMod (n ^ s))⁻¹

/-- Powers of `1 + n` depend only on the exponent modulo `n ^ s`. -/
private theorem one_add_pow_mod (i : ℕ) :
    (1 + (n : ZMod (n ^ (s + 1)))) ^ i = (1 + (n : ZMod (n ^ (s + 1)))) ^ (i % n ^ s) :=
  pow_eq_pow_mod i (one_add_pow_pow_eq_one n s)

/-- The `k`-th power of an encryption of `m` is an encryption of `k * m`. -/
theorem enc_pow (m : ZMod (n ^ s)) (r : (ZMod (n ^ (s + 1)))ˣ) (k : ℕ) :
    enc m r ^ k = enc ((k : ZMod (n ^ s)) * m) (r ^ k) := by
  have hpow : (1 + (n : ZMod (n ^ (s + 1)))) ^ (m.val * k) =
      (1 + (n : ZMod (n ^ (s + 1)))) ^ ((k : ZMod (n ^ s)) * m).val := by
    rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod, mul_comm k, ← one_add_pow_mod]
  simp only [enc, Units.val_pow_eq_pow_val]
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, hpow, mul_comm (n ^ s) k]

/-- **Homomorphism of encryption**: the product of two encryptions is an encryption of the sum,
with the product of the randomness. -/
theorem enc_mul_enc [NeZero n] (m₁ m₂ : ZMod (n ^ s)) (r₁ r₂ : (ZMod (n ^ (s + 1)))ˣ) :
    enc m₁ r₁ * enc m₂ r₂ = enc (m₁ + m₂) (r₁ * r₂) := by
  have : NeZero (n ^ s) := ⟨pow_ne_zero _ (NeZero.ne n)⟩
  have hpow : (1 + (n : ZMod (n ^ (s + 1)))) ^ (m₁ + m₂).val =
      (1 + (n : ZMod (n ^ (s + 1)))) ^ m₁.val * (1 + (n : ZMod (n ^ (s + 1)))) ^ m₂.val := by
    rw [ZMod.val_add, ← one_add_pow_mod, pow_add (1 + (n : ZMod (n ^ (s + 1))))]
  simp only [enc, Units.val_mul, mul_pow, hpow]
  ring

/-- **Correctness of decryption**: for `n > 1`, `s < minFac n` and a secret exponent `d` that is
a multiple of `φ(n)` and coprime to `n`, decryption inverts encryption. -/
theorem dec_enc (hn : 1 < n) (hs : s < n.minFac) {d : ℕ} (hd : n.totient ∣ d)
    (hdn : d.Coprime n) (m : ZMod (n ^ s)) (r : (ZMod (n ^ (s + 1)))ˣ) :
    dec d (enc m r) = m := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero (n ^ s) := ⟨pow_ne_zero _ (NeZero.ne n)⟩
  obtain ⟨t, rfl⟩ := hd
  have hblind : ((r : ZMod (n ^ (s + 1))) ^ n ^ s) ^ (n.totient * t) = 1 := by
    rw [pow_mul, pow_pow_totient_eq_one, one_pow]
  rw [dec, enc, mul_pow, hblind, mul_one, ← pow_mul, djExtract_one_add_pow hn hs, Nat.cast_mul,
    ZMod.natCast_zmod_val, mul_assoc, ZMod.coe_mul_inv_eq_one _ (hdn.pow_right s), mul_one]

/-- **Additive homomorphism**: decryption sends the product of two encryptions to the sum of the
plaintexts. -/
theorem dec_mul (hn : 1 < n) (hs : s < n.minFac) {d : ℕ} (hd : n.totient ∣ d)
    (hdn : d.Coprime n) (m₁ m₂ : ZMod (n ^ s)) (r₁ r₂ : (ZMod (n ^ (s + 1)))ˣ) :
    dec d (enc m₁ r₁ * enc m₂ r₂) = m₁ + m₂ := by
  have : NeZero n := ⟨by omega⟩
  rw [enc_mul_enc, dec_enc hn hs hd hdn]

/-- **Scalar homomorphism**: decryption sends the `k`-th power of an encryption of `m` to
`k * m`. -/
theorem dec_pow (hn : 1 < n) (hs : s < n.minFac) {d : ℕ} (hd : n.totient ∣ d)
    (hdn : d.Coprime n) (m : ZMod (n ^ s)) (r : (ZMod (n ^ (s + 1)))ˣ) (k : ℕ) :
    dec d (enc m r ^ k) = (k : ZMod (n ^ s)) * m := by
  rw [enc_pow, dec_enc hn hs hd hdn]

variable [NeZero n]

/-- **Rerandomization**: multiplying an encryption of `m` with randomness `r` by an encryption of
`0` with uniform randomness gives the encryption of `m` with uniform randomness. -/
theorem map_mul_enc_zero_eq (m : ZMod (n ^ s)) (r : (ZMod (n ^ (s + 1)))ˣ) :
    (PMF.uniformOfFintype (ZMod (n ^ (s + 1)))ˣ).map (fun r' => enc m r * enc 0 r') =
      (PMF.uniformOfFintype (ZMod (n ^ (s + 1)))ˣ).map (enc m) := by
  conv_rhs => rw [← PMF.uniformOfFintype_map_equiv (Equiv.mulLeft r), PMF.map_comp]
  congr 1 with r' : 1
  simp only [Function.comp_apply, Equiv.coe_mulLeft, enc_mul_enc, add_zero]

end Scheme

end Cslib.Crypto.DamgardJurik
