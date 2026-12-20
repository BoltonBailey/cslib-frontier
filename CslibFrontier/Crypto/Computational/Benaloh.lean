/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.ZMod.CRTUnits
public import CslibFrontier.Probability.Uniform
public import Mathlib.Algebra.Group.Subgroup.Even
public import Mathlib.Data.ZMod.Units
import CslibFrontier.Foundations.Algebra.Group.PowerResidue
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Benaloh Higher-Residuosity Additively Homomorphic Encryption

This module formalizes the algebraic core and finite-modulus distribution properties of Benaloh's
higher-residuosity public-key encryption scheme (J. Benaloh, *Dense Probabilistic Encryption*,
SAC 1994, pp. 120–128), including the composite-`r` prime-factor non-degeneracy condition (L.
Fousse, P. Lafourcade, and M. Alnuaimi, AFRICACRYPT 2011, LNCS 6737, pp. 348–362; arXiv:1008.2991).

For distinct odd primes `p ≠ q` with modulus `n = p * q`, totient `φ = (p - 1) * (q - 1)`, block
size `r ≥ 2` satisfying `r ∣ p - 1`, `Nat.Coprime r ((p - 1) / r)`, and `Nat.Coprime r (q - 1)`,
and a public base `y ∈ (ZMod n)ˣ` with `y ^ (φ / f) ≠ 1` for every prime `f ∣ r` (which reduces to
`y ^ (φ / r) ≠ 1` when `r` is prime, via `BenalohParams.ofPrime`):

1. **Encryption and computable decryption (`encrypt`, `decryptRaw`, `BenalohParams.decrypt`):** a
   message `m : ℕ` is encrypted with blinding unit `u : (ZMod n)ˣ` as `y ^ m * u ^ r`. Decryption
   raises the ciphertext to `decExp = φ / r` and searches `List.finRange r` for `m` with
   `decBase ^ m = c ^ decExp` where `decBase = y ^ decExp`, so concrete decryption evaluates via
   `decide`.
2. **Exact `r`-th residuosity characterization & direct-product splitting
   (`isRthResidue_iff_pow_decExp_eq_one`, `orderOf_decBase`, `decBase_pow_isRthResidue_iff`,
   `disjoint_zpowers_decBase_rthResidue`, `existsUnique_decBase_pow`, `card_rthResidueFinset`,
   `card_cosetFinset`):** the subgroup `R_r` of `r`-th residues in `(ZMod n)ˣ` is exactly
   `{z | z ^ (φ / r) = 1}`, has cardinality `φ / r` (index `r`), and is disjoint from
   `Subgroup.zpowers decBase` because `Nat.Coprime r ((p - 1) / r)`.
3. **Correctness & additive homomorphism mod `r` (`decrypt_encrypt`, `decrypt_encrypt_mod`,
   `encrypt_mul_encrypt_mod`, `decrypt_mul`, `decrypt_pow`, `decrypt_rerandomize`):**
   `decrypt (encrypt y r m u) = some (m % r)` (hence `some m` for `m < r`), ciphertext
   multiplication adds plaintexts modulo `r`, exponentiation scales plaintexts modulo `r`, and
   multiplying by `v ^ r` leaves decryption unchanged.
4. **Re-randomization, exact `PMF` coset uniformity & `r`-th residuosity bridge
   (`rthResidueDist_eq_uniformOfFinset`, `encryptDist_eq_uniformOfFinset`, `encryptDist_apply`,
   `encryptDist_mod`, `rerandomize_eq_encryptDist`, `encryptDist_mul_left`,
   `encryptDist_mul_encryptDist`, `abs_encryptDist_sub_le_rthResiduosity`):** for uniform
   `u : (ZMod n)ˣ`, `u ^ r` is uniform over `R_r`, `encrypt y r m u` is uniform over the coset
   `y ^ m * R_r` of size `φ / r`, depends only on `m % r`, is invariant under re-randomization and
   homomorphic combination, and any two messages' ciphertext distributions are bounded in
   distinguishing gap by two evaluations against the `r`-th residue vs. uniform-unit gap.
5. **Special case `r = 2` (`isRthResidue_two_iff`, `BenalohParams.odd_r`):**
   `IsRthResidue n 2` coincides with `IsSquare`, while `BenalohParams` forces `Odd r` because
   `2 ∣ q - 1` for every odd prime `q`.
6. **Generic failure lemmas (`decryptRaw_eq_some_zero_of_isRthResidue`,
   `isRthResidue_pow_totient_div_of_dvd_quot`):** if `y` is an `r`-th residue, `decryptRaw`
   collapses every plaintext to `some 0`; and if `r ∣ (p - 1) / r`, then `y ^ (φ / r)` itself falls
   into `R_r`, breaking the `⟨decBase⟩ ∩ R_r = {1}` splitting. If `r ∣ q - 1` as well as
   `r ∣ p - 1`, every unit satisfies `z ^ (φ / r) = 1`; that is
   `Cslib.ForMathlib.ZMod.units_pow_div_eq_one_of_dvd_sub_one`, in
   `CslibFrontier/Foundations/Data/ZMod/CRTUnits.lean`.

## Main definitions

* `Cslib.Crypto.Benaloh.rthResidueSubgroup`: the subgroup `(powMonoidHom r).range` of `r`-th
  residues in `(ZMod n)ˣ`.
* `Cslib.Crypto.Benaloh.IsRthResidue`: predicate asserting `x = u ^ r` for some unit
  `u : (ZMod n)ˣ`.
* `Cslib.Crypto.Benaloh.rthResidueFinset`: the finite set of `r`-th residues in `(ZMod n)ˣ`.
* `Cslib.Crypto.Benaloh.encrypt`, `Cslib.Crypto.Benaloh.decryptRaw`: Benaloh encryption
  `y ^ m * u ^ r` and computable bounded discrete-log decryption on `List.finRange r`.
* `Cslib.Crypto.Benaloh.BenalohParams`: valid Benaloh key parameters `(p, q, r, y)` with
  `BenalohParams.ofPrime`, `BenalohParams.modulus`, `BenalohParams.totient`,
  `BenalohParams.decExp`, `BenalohParams.decBase`, `BenalohParams.decrypt`, `BenalohParams.coset`,
  `BenalohParams.cosetFinset`.
* `Cslib.Crypto.Benaloh.rthResidueDist`: law of `u ^ r` for uniform `u : (ZMod n)ˣ`.
* `Cslib.Crypto.Benaloh.BenalohParams.encryptDist`: law of `encrypt P.y P.r m u` for uniform
  `u : (ZMod P.modulus)ˣ`.

## Main results

* `Cslib.Crypto.Benaloh.isRthResidue_two_iff`, `Cslib.Crypto.Benaloh.BenalohParams.odd_r`:
  equivalence of `2`-nd residues with `IsSquare` and oddness of `r` in `BenalohParams`.
* `Cslib.Crypto.Benaloh.BenalohParams.orderOf_decBase`,
  `Cslib.Crypto.Benaloh.BenalohParams.isRthResidue_iff_pow_decExp_eq_one`,
  `Cslib.Crypto.Benaloh.BenalohParams.decBase_pow_isRthResidue_iff`,
  `Cslib.Crypto.Benaloh.BenalohParams.disjoint_zpowers_decBase_rthResidue`,
  `Cslib.Crypto.Benaloh.BenalohParams.existsUnique_decBase_pow`,
  `Cslib.Crypto.Benaloh.BenalohParams.card_rthResidueFinset`,
  `Cslib.Crypto.Benaloh.BenalohParams.card_cosetFinset`: exact order, Euler criterion for
  `r`-th residuosity, direct-product splitting, and subgroup/coset cardinalities `φ / r`.
* `Cslib.Crypto.Benaloh.BenalohParams.decrypt_encrypt_mod`,
  `Cslib.Crypto.Benaloh.BenalohParams.decrypt_encrypt`,
  `Cslib.Crypto.Benaloh.encrypt_mul_encrypt_mod`,
  `Cslib.Crypto.Benaloh.BenalohParams.decrypt_mul`,
  `Cslib.Crypto.Benaloh.BenalohParams.decrypt_pow`,
  `Cslib.Crypto.Benaloh.BenalohParams.decrypt_rerandomize`: exact decryption correctness, additive
  and scalar homomorphisms modulo `r`, and re-randomization invariance.
* `Cslib.Crypto.Benaloh.rthResidueDist_eq_uniformOfFinset`,
  `Cslib.Crypto.Benaloh.BenalohParams.encryptDist_eq_uniformOfFinset`,
  `Cslib.Crypto.Benaloh.BenalohParams.encryptDist_apply`,
  `Cslib.Crypto.Benaloh.BenalohParams.encryptDist_mod`,
  `Cslib.Crypto.Benaloh.BenalohParams.rerandomize_eq_encryptDist`,
  `Cslib.Crypto.Benaloh.BenalohParams.encryptDist_mul_left`,
  `Cslib.Crypto.Benaloh.BenalohParams.encryptDist_mul_encryptDist`,
  `Cslib.Crypto.Benaloh.BenalohParams.abs_encryptDist_sub_le_rthResiduosity`: exact `PMF`
  uniformity on `R_r` and its cosets, distribution-level homomorphism and re-randomization, and
  fixed-modulus triangle-inequality bridge to `r`-th residuosity.
* `Cslib.Crypto.Benaloh.decryptRaw_eq_some_zero_of_isRthResidue`,
  `Cslib.Crypto.Benaloh.isRthResidue_pow_totient_div_of_dvd_quot`: generic parameter violation
  consequences.

Supporting interface lemmas `isRthResidue_iff_unitsChineseRemainder`, `mem_rthResidueFinset_iff`,
`rthResidueFinset_nonempty`, `BenalohParams.not_isRthResidue_y`,
`BenalohParams.decrypt_eq_some_iff`, `BenalohParams.decrypt_eq_some_iff_coset`,
`BenalohParams.exists_decrypt_eq_some`, `BenalohParams.mem_cosetFinset_iff`, and
`BenalohParams.cosetFinset_nonempty` are also provided.

## Scope

* No section or theorem numbers are cited here.
* This module covers the fixed-modulus algebraic scheme, exact `PMF` uniformity/re-randomization,
  and direct `PMF` distinguishing-gap bridge to `r`-th residuosity. Key-generation algorithms,
  baby-step giant-step decryption, binary word encodings, and asymptotic uniform strict-PPT
  IND-CPA security (`IsPPTOn` / `Encryption.INDCPA`) are out of scope.
* As recorded in `isRthResidue_pow_totient_div_of_dvd_quot`, violating `Nat.Coprime r ((p - 1) / r)`
  breaks the `⟨decBase⟩ ∩ R_r = {1}` splitting (making `decBase ∈ R_r` when `r ∣ (p - 1) / r`),
  even though raw `c ^ (φ / r)` decryption can still succeed for a suitable non-`r`-th-residue `y`
  (illustrated in the companion test file at `p = 19, q = 5, r = 3`).

## References

* J. Benaloh, *Dense Probabilistic Encryption*, Proceedings of the Workshop on Selected Areas of
  Cryptography (SAC), 1994, pp. 120–128.
* L. Fousse, P. Lafourcade, and M. Alnuaimi, *Benaloh's Dense Probabilistic Encryption Revisited*,
  AFRICACRYPT 2011, LNCS 6737, pp. 348–362; arXiv:1008.2991.
-/

public section

namespace Cslib.Crypto.Benaloh

open Cslib.ForMathlib.ZMod Cslib.Probability
open scoped ENNReal

/-! ### `r`-th residues and the `r = 2` square connection -/

/-- The subgroup of `r`-th residues in `(ZMod n)ˣ`. -/
@[expose] def rthResidueSubgroup (n r : ℕ) : Subgroup (ZMod n)ˣ :=
  (powMonoidHom r : (ZMod n)ˣ →* (ZMod n)ˣ).range

/-- An element `x : (ZMod n)ˣ` is an `r`-th residue if `x = u ^ r` for some unit `u : (ZMod n)ˣ`. -/
@[expose] def IsRthResidue (n r : ℕ) (x : (ZMod n)ˣ) : Prop :=
  ∃ u : (ZMod n)ˣ, u ^ r = x

private theorem isRthResidue_one (n r : ℕ) : IsRthResidue n r 1 :=
  ⟨1, one_pow r⟩

/-- A unit modulo `p * q` (for coprime `p, q`) is an `r`-th residue iff both Chinese remainder
components are `r`-th powers in `(ZMod p)ˣ` and `(ZMod q)ˣ`. -/
theorem isRthResidue_iff_unitsChineseRemainder {p q r : ℕ} (h : p.Coprime q)
    (x : (ZMod (p * q))ˣ) :
    IsRthResidue (p * q) r x ↔
      (∃ a : (ZMod p)ˣ, a ^ r = (unitsChineseRemainder h x).fst) ∧
      (∃ b : (ZMod q)ˣ, b ^ r = (unitsChineseRemainder h x).snd) := by
  constructor
  · rintro ⟨u, rfl⟩
    rw [map_pow]
    exact ⟨⟨(unitsChineseRemainder h u).fst, (Prod.pow_fst _ _).symm⟩,
      ⟨(unitsChineseRemainder h u).snd, (Prod.pow_snd _ _).symm⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨(unitsChineseRemainder h).symm (a, b), (unitsChineseRemainder h).injective ?_⟩
    rw [map_pow, MulEquiv.apply_symm_apply]
    exact Prod.ext ((Prod.pow_fst (a, b) r).trans ha) ((Prod.pow_snd (a, b) r).trans hb)

/-- For `r = 2`, `IsRthResidue n 2 x` is equivalent to `IsSquare x`. -/
theorem isRthResidue_two_iff (n : ℕ) (x : (ZMod n)ˣ) :
    IsRthResidue n 2 x ↔ IsSquare x := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u, sq u⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u, sq u⟩

/-- The finite set of `r`-th residues in `(ZMod n)ˣ`. -/
@[expose] noncomputable def rthResidueFinset (n r : ℕ) [NeZero n] : Finset (ZMod n)ˣ :=
  open scoped Classical in
  Finset.univ.filter fun x => IsRthResidue n r x

/-- Membership in `rthResidueFinset n r` coincides with `IsRthResidue n r`. -/
theorem mem_rthResidueFinset_iff (n r : ℕ) [NeZero n] (x : (ZMod n)ˣ) :
    x ∈ rthResidueFinset n r ↔ IsRthResidue n r x := by
  classical
  simp only [rthResidueFinset, Finset.mem_filter, Finset.mem_univ, true_and]

/-- `rthResidueFinset n r` is always nonempty since it contains `1`. -/
theorem rthResidueFinset_nonempty (n r : ℕ) [NeZero n] :
    (rthResidueFinset n r).Nonempty :=
  ⟨1, (mem_rthResidueFinset_iff n r 1).mpr (isRthResidue_one n r)⟩

/-- If `r ∣ p - 1` and `r ∣ (p - 1) / r` (violating `Nat.Coprime r ((p - 1) / r)`), then
`y ^ ((p - 1) * (q - 1) / r)` is itself an `r`-th residue modulo `p * q` for every unit `y`. -/
theorem isRthResidue_pow_totient_div_of_dvd_quot {p q r : ℕ}
    (hrp : r ∣ p - 1) (hr2 : r ∣ (p - 1) / r) (y : (ZMod (p * q))ˣ) :
    IsRthResidue (p * q) r (y ^ ((p - 1) * (q - 1) / r)) := by
  rcases hr2 with ⟨k, hk⟩
  refine ⟨y ^ (k * (q - 1)), ?_⟩
  rw [← pow_mul, ← Nat.div_mul_right_comm hrp (q - 1), hk]
  congr 1
  ring

/-! ### Raw encryption, computable decryption, and `BenalohParams` -/

/-- Benaloh encryption of plaintext `m : ℕ` with public base `y`, block size `r`, and blinding unit
`u : (ZMod n)ˣ`: outputs `y ^ m * u ^ r`. -/
@[expose] def encrypt {n : ℕ} (y : (ZMod n)ˣ) (r m : ℕ) (u : (ZMod n)ˣ) : (ZMod n)ˣ :=
  y ^ m * u ^ r

/-- Raw Benaloh decryption using exponent `exp` (typically `(p - 1) * (q - 1) / r`): raises `y` and
`c` to `exp` and searches `List.finRange r` for `m` with `(y ^ exp) ^ m = c ^ exp`. -/
@[expose] def decryptRaw {n : ℕ} (y : (ZMod n)ˣ) (r exp : ℕ) (c : (ZMod n)ˣ) : Option ℕ :=
  ((List.finRange r).find? fun m => decide ((y ^ exp) ^ m.val = c ^ exp)).map Fin.val

private theorem encrypt_mul_encrypt {n : ℕ} (y : (ZMod n)ˣ) (r m₁ m₂ : ℕ) (u₁ u₂ : (ZMod n)ˣ) :
    encrypt y r m₁ u₁ * encrypt y r m₂ u₂ = encrypt y r (m₁ + m₂) (u₁ * u₂) := by
  rw [encrypt, encrypt, encrypt, pow_add, mul_pow, mul_mul_mul_comm]

/-- Multiplying two ciphertexts equals an encryption of `(m₁ + m₂) % r` with explicit re-folded
blinding unit `y ^ ((m₁ + m₂) / r) * (u₁ * u₂)`. -/
theorem encrypt_mul_encrypt_mod {n : ℕ} (y : (ZMod n)ˣ) (r m₁ m₂ : ℕ) (u₁ u₂ : (ZMod n)ˣ) :
    encrypt y r m₁ u₁ * encrypt y r m₂ u₂ =
      encrypt y r ((m₁ + m₂) % r) (y ^ ((m₁ + m₂) / r) * (u₁ * u₂)) := by
  rw [encrypt_mul_encrypt]
  simp only [encrypt, mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
  congr 2
  rw [mul_comm ((m₁ + m₂) / r) r, Nat.mod_add_div]

/-- If `y` is an `r`-th residue modulo `p * q`, raw decryption at exponent `(p - 1) * (q - 1) / r`
collapses every plaintext `m` to `some 0`. -/
theorem decryptRaw_eq_some_zero_of_isRthResidue {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hr0 : 0 < r) (hrp : r ∣ p - 1)
    {y : (ZMod (p * q))ˣ} (hy : IsRthResidue (p * q) r y) (m : ℕ) (u : (ZMod (p * q))ˣ) :
    decryptRaw y r ((p - 1) * (q - 1) / r) (encrypt y r m u) = some 0 := by
  have hpow : ∀ v : (ZMod (p * q))ˣ, (v ^ r) ^ ((p - 1) * (q - 1) / r) = 1 := fun v => by
    rw [← pow_mul, Nat.mul_div_cancel' (dvd_mul_of_dvd_left hrp (q - 1))]
    exact units_pow_eq_one_of_sub_one_dvd hp hq hpq (dvd_mul_right _ _) (dvd_mul_left _ _) v
  rcases hy with ⟨w, rfl⟩
  have hc : (encrypt (w ^ r) r m u) ^ ((p - 1) * (q - 1) / r) = 1 := by
    rw [encrypt, mul_pow, ← pow_mul, mul_comm m, pow_mul, hpow w, one_pow, hpow u, mul_one]
  rw [decryptRaw, hpow w, hc]
  cases r with
  | zero => exact absurd hr0 (Nat.lt_irrefl 0)
  | succ k =>
    simp only [List.finRange_succ, List.find?_cons, Fin.val_zero, pow_zero, decide_true,
      Option.map_some]

/-- Valid Benaloh public-key encryption parameters `(p, q, r, y)`: distinct odd primes `p ≠ q`,
block size `r ≥ 2` with `r ∣ p - 1`, `Nat.Coprime r ((p - 1) / r)`, `Nat.Coprime r (q - 1)`, and
public base `y ∈ (ZMod (p * q))ˣ` satisfying `y ^ ((p - 1) * (q - 1) / f) ≠ 1` for every prime
factor `f ∣ r`. For prime `r`, use `BenalohParams.ofPrime` with the single check
`y ^ ((p - 1) * (q - 1) / r) ≠ 1`. -/
structure BenalohParams where
  /-- First odd prime factor `p`. -/
  p : ℕ
  /-- Second odd prime factor `q`. -/
  q : ℕ
  /-- Plaintext block size `r ≥ 2`. -/
  r : ℕ
  /-- `p` is prime. -/
  prime_p : p.Prime
  /-- `q` is prime. -/
  prime_q : q.Prime
  /-- `p` and `q` are distinct. -/
  p_ne_q : p ≠ q
  /-- `q` is odd (`2 < q`). -/
  two_lt_q : 2 < q
  /-- `r ≥ 2`. -/
  two_le_r : 2 ≤ r
  /-- `r` divides `p - 1`. -/
  r_dvd_p_sub_one : r ∣ p - 1
  /-- `r` is coprime to `(p - 1) / r`. -/
  coprime_r_p_div : r.Coprime ((p - 1) / r)
  /-- `r` is coprime to `q - 1`. -/
  coprime_r_q_sub_one : r.Coprime (q - 1)
  /-- Public base `y : (ZMod (p * q))ˣ`. -/
  y : (ZMod (p * q))ˣ
  /-- Prime-factor non-degeneracy: `y ^ ((p - 1) * (q - 1) / f) ≠ 1` for every prime `f ∣ r`. -/
  y_pow_ne_one : ∀ f : ℕ, f.Prime → f ∣ r → y ^ ((p - 1) * (q - 1) / f) ≠ 1

namespace BenalohParams

/-- Convenience constructor when the block size `r` is prime: the single condition
`y ^ ((p - 1) * (q - 1) / r) ≠ 1` implies `y_pow_ne_one` for every prime factor `f ∣ r`. -/
@[expose] def ofPrime (p q r : ℕ) (prime_p : p.Prime) (prime_q : q.Prime) (p_ne_q : p ≠ q)
    (two_lt_q : 2 < q) (prime_r : r.Prime) (r_dvd_p_sub_one : r ∣ p - 1)
    (coprime_r_p_div : r.Coprime ((p - 1) / r)) (coprime_r_q_sub_one : r.Coprime (q - 1))
    (y : (ZMod (p * q))ˣ) (hy : y ^ ((p - 1) * (q - 1) / r) ≠ 1) : BenalohParams where
  p := p
  q := q
  r := r
  prime_p := prime_p
  prime_q := prime_q
  p_ne_q := p_ne_q
  two_lt_q := two_lt_q
  two_le_r := prime_r.two_le
  r_dvd_p_sub_one := r_dvd_p_sub_one
  coprime_r_p_div := coprime_r_p_div
  coprime_r_q_sub_one := coprime_r_q_sub_one
  y := y
  y_pow_ne_one f hf hfr := by
    have hfeq : f = r := (prime_r.eq_one_or_self_of_dvd f hfr).resolve_left hf.ne_one
    rw [hfeq]
    exact hy

/-- The composite modulus `n = p * q`. -/
abbrev modulus (P : BenalohParams) : ℕ := P.p * P.q

/-- Euler's totient `φ(n) = (p - 1) * (q - 1)`. -/
abbrev totient (P : BenalohParams) : ℕ := (P.p - 1) * (P.q - 1)

/-- The decryption exponent `φ(n) / r`. -/
abbrev decExp (P : BenalohParams) : ℕ := P.totient / P.r

/-- The decryption discrete-log base `x = y ^ (φ(n) / r)`. -/
@[expose] def decBase (P : BenalohParams) : (ZMod P.modulus)ˣ :=
  P.y ^ P.decExp

/-- Computable Benaloh decryption for parameters `P`. -/
@[expose] def decrypt (P : BenalohParams) (c : (ZMod P.modulus)ˣ) : Option ℕ :=
  decryptRaw P.y P.r P.decExp c

/-- The ciphertext coset predicate `y ^ m * R_r`: `z` lies in the `m`-th coset iff
`y⁻¹ ^ m * z` is an `r`-th residue. -/
@[expose] def coset (P : BenalohParams) (m : ℕ) (z : (ZMod P.modulus)ˣ) : Prop :=
  IsRthResidue P.modulus P.r (P.y⁻¹ ^ m * z)

instance (P : BenalohParams) : NeZero P.modulus :=
  ⟨Nat.mul_ne_zero P.prime_p.ne_zero P.prime_q.ne_zero⟩

/-- The finite set of units in the `m`-th ciphertext coset `y ^ m * R_r`. -/
@[expose] noncomputable def cosetFinset (P : BenalohParams) (m : ℕ) : Finset (ZMod P.modulus)ˣ :=
  open scoped Classical in
  Finset.univ.filter fun z => P.coset m z

private theorem coprime_pq (P : BenalohParams) : P.p.Coprime P.q :=
  (Nat.coprime_primes P.prime_p P.prime_q).mpr P.p_ne_q

private theorem r_pos (P : BenalohParams) : 0 < P.r :=
  lt_of_lt_of_le (by decide) P.two_le_r

private theorem totient_eq (P : BenalohParams) : P.totient = P.modulus.totient := by
  rw [totient, modulus, Nat.totient_mul P.coprime_pq, Nat.totient_prime P.prime_p,
    Nat.totient_prime P.prime_q]

private theorem card_units (P : BenalohParams) : Fintype.card (ZMod P.modulus)ˣ = P.totient := by
  rw [ZMod.card_units_eq_totient, ← P.totient_eq]

private theorem r_dvd_totient (P : BenalohParams) : P.r ∣ P.totient :=
  dvd_mul_of_dvd_left P.r_dvd_p_sub_one (P.q - 1)

private theorem r_mul_decExp (P : BenalohParams) : P.r * P.decExp = P.totient :=
  Nat.mul_div_cancel' P.r_dvd_totient

private theorem decExp_eq (P : BenalohParams) : P.decExp = (P.p - 1) / P.r * (P.q - 1) :=
  (Nat.div_mul_right_comm P.r_dvd_p_sub_one (P.q - 1)).symm

private theorem coprime_r_decExp (P : BenalohParams) : P.r.Coprime P.decExp := by
  rw [P.decExp_eq]
  exact P.coprime_r_p_div.mul_right P.coprime_r_q_sub_one

/-- Every valid `BenalohParams` has odd block size `P.r` (since `2 ∣ P.q - 1` and
`Nat.Coprime P.r (P.q - 1)`). In particular, `r = 2` cannot satisfy `BenalohParams`. -/
theorem odd_r (P : BenalohParams) : Odd P.r := by
  rw [Nat.odd_iff]
  by_contra hne
  have h2r : 2 ∣ P.r := Nat.dvd_of_mod_eq_zero (by omega)
  have h2q : 2 ∣ P.q - 1 :=
    Even.two_dvd (Nat.Prime.even_sub_one P.prime_q (Nat.ne_of_gt P.two_lt_q))
  have h2dvd1 : 2 ∣ 1 := by
    rw [← P.coprime_r_q_sub_one.gcd_eq_one]
    exact Nat.dvd_gcd h2r h2q
  exact absurd h2dvd1 (by decide)

private theorem pow_totient_eq_one (P : BenalohParams) (z : (ZMod P.modulus)ˣ) :
    z ^ P.totient = 1 := by
  rw [← P.card_units]
  exact pow_card_eq_one

private theorem decBase_pow_r (P : BenalohParams) : P.decBase ^ P.r = 1 := by
  rw [decBase, ← pow_mul, mul_comm, P.r_mul_decExp]
  exact P.pow_totient_eq_one P.y

/-- `P.decBase` has exact multiplicative order `P.r` in `(ZMod P.modulus)ˣ`. -/
theorem orderOf_decBase (P : BenalohParams) : orderOf P.decBase = P.r := by
  refine orderOf_eq_of_pow_and_pow_div_prime P.decBase_pow_r fun f hf hfr => ?_
  rw [decBase, ← pow_mul]
  have hmul : P.decExp * (P.r / f) = P.totient / f := by
    refine (Nat.div_eq_of_eq_mul_right hf.pos ?_).symm
    rw [mul_left_comm, Nat.mul_div_cancel' hfr, mul_comm, P.r_mul_decExp]
  rw [hmul]
  exact P.y_pow_ne_one f hf hfr

private theorem decBase_pow_inj (P : BenalohParams) {a b : ℕ} (ha : a < P.r) (hb : b < P.r)
    (h : P.decBase ^ a = P.decBase ^ b) : a = b := by
  have hmod : a ≡ b [MOD orderOf P.decBase] := pow_eq_pow_iff_modEq.mp h
  rw [P.orderOf_decBase] at hmod
  change a % P.r = b % P.r at hmod
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod

/-- **Euler criterion for higher residuosity**: a unit `z : (ZMod P.modulus)ˣ` is an `r`-th residue
iff `z ^ P.decExp = 1`. -/
theorem isRthResidue_iff_pow_decExp_eq_one (P : BenalohParams) (z : (ZMod P.modulus)ˣ) :
    IsRthResidue P.modulus P.r z ↔ z ^ P.decExp = 1 := by
  refine exists_pow_eq_iff_pow_eq_one_of_coprime (fun u => ?_) P.coprime_r_decExp z
  rw [P.r_mul_decExp]
  exact P.pow_totient_eq_one u

/-- The public base `P.y` is never an `r`-th residue. -/
theorem not_isRthResidue_y (P : BenalohParams) : ¬ IsRthResidue P.modulus P.r P.y := by
  intro hy
  have h1 : P.decBase = 1 := (P.isRthResidue_iff_pow_decExp_eq_one P.y).mp hy
  have hord := P.orderOf_decBase
  rw [h1, orderOf_one] at hord
  have := P.two_le_r
  omega

/-- Because `Nat.Coprime P.r ((P.p - 1) / P.r)` and `Nat.Coprime P.r (P.q - 1)`, a power
`P.decBase ^ k` is an `r`-th residue iff `P.r ∣ k`. -/
theorem decBase_pow_isRthResidue_iff (P : BenalohParams) (k : ℕ) :
    IsRthResidue P.modulus P.r (P.decBase ^ k) ↔ P.r ∣ k := by
  rw [P.isRthResidue_iff_pow_decExp_eq_one, ← pow_mul, ← orderOf_dvd_iff_pow_eq_one,
    P.orderOf_decBase]
  exact ⟨fun h => P.coprime_r_decExp.dvd_of_dvd_mul_right h, fun h => dvd_mul_of_dvd_left h _⟩

/-- Direct-product disjointness: `Subgroup.zpowers P.decBase` intersects
`rthResidueSubgroup P.modulus P.r` trivially. -/
theorem disjoint_zpowers_decBase_rthResidue (P : BenalohParams) :
    Disjoint (Subgroup.zpowers P.decBase) (rthResidueSubgroup P.modulus P.r) := by
  rw [Subgroup.disjoint_def]
  rintro x ⟨k, rfl⟩ hxR
  have hpow : (P.decBase ^ k) ^ P.decExp = 1 :=
    (P.isRthResidue_iff_pow_decExp_eq_one _).mp hxR
  rw [← zpow_natCast, ← zpow_mul, ← orderOf_dvd_iff_zpow_eq_one, P.orderOf_decBase] at hpow
  have hcop : IsCoprime (P.r : ℤ) (P.decExp : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr P.coprime_r_decExp
  have hrk : (P.r : ℤ) ∣ k := hcop.dvd_of_dvd_mul_right hpow
  rw [← P.orderOf_decBase] at hrk
  exact orderOf_dvd_iff_zpow_eq_one.mp hrk

/-- Every unit `z : (ZMod P.modulus)ˣ` satisfies `z ^ P.decExp = P.decBase ^ m` for a unique
`m : Fin P.r`. -/
theorem existsUnique_decBase_pow (P : BenalohParams) (z : (ZMod P.modulus)ˣ) :
    ∃! m : Fin P.r, z ^ P.decExp = P.decBase ^ m.val := by
  have : Fact P.p.Prime := ⟨P.prime_p⟩
  have : Fact P.q.Prime := ⟨P.prime_q⟩
  have hsnd_one : ∀ w : (ZMod P.modulus)ˣ,
      (unitsChineseRemainder P.coprime_pq (w ^ P.decExp)).snd = 1 := fun w => by
    rw [map_pow, Prod.pow_snd, P.decExp_eq, mul_comm ((P.p - 1) / P.r) (P.q - 1), pow_mul,
      ZMod.units_pow_card_sub_one_eq_one, one_pow]
  have hdec2 : (unitsChineseRemainder P.coprime_pq P.decBase).snd = 1 := hsnd_one P.y
  set x₁ : (ZMod P.p)ˣ := (unitsChineseRemainder P.coprime_pq P.decBase).fst
  have hx₁_ord : orderOf x₁ = P.r := by
    have hr1 : x₁ ^ P.r = 1 := by
      rw [← Prod.pow_fst, ← map_pow, P.decBase_pow_r, map_one, Prod.fst_one]
    refine dvd_antisymm (orderOf_dvd_of_pow_eq_one hr1) ?_
    rw [← P.orderOf_decBase, orderOf_dvd_iff_pow_eq_one]
    apply (unitsChineseRemainder P.coprime_pq).injective
    rw [map_pow, map_one]
    refine Prod.ext ?_ ?_
    · rw [Prod.pow_fst, Prod.fst_one]; exact pow_orderOf_eq_one x₁
    · rw [Prod.pow_snd, hdec2, one_pow, Prod.snd_one]
  have heq : Subgroup.zpowers x₁ = (powMonoidHom P.r : (ZMod P.p)ˣ →* (ZMod P.p)ˣ).ker := by
    rw [IsCyclic.subgroup_eq_iff_card_eq, Nat.card_zpowers, hx₁_ord,
      IsCyclic.card_powMonoidHom_ker, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime P.prime_p, Nat.gcd_eq_right P.r_dvd_p_sub_one]
  have hz_mem : (unitsChineseRemainder P.coprime_pq (z ^ P.decExp)).fst ∈
      Subgroup.zpowers x₁ := by
    rw [heq, MonoidHom.mem_ker, powMonoidHom_apply, ← Prod.pow_fst, ← map_pow, ← pow_mul,
      mul_comm P.decExp P.r, P.r_mul_decExp, P.pow_totient_eq_one, map_one, Prod.fst_one]
  obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr hz_mem
  let m : Fin P.r := ⟨k % P.r, Nat.mod_lt k P.r_pos⟩
  have hm : x₁ ^ m.val = (unitsChineseRemainder P.coprime_pq (z ^ P.decExp)).fst := by
    simpa only [m, ← hx₁_ord, pow_mod_orderOf] using hk
  have hzEq : z ^ P.decExp = P.decBase ^ m.val := by
    apply (unitsChineseRemainder P.coprime_pq).injective
    refine Prod.ext ?_ ?_
    · rw [← hm, map_pow, Prod.pow_fst]
    · rw [hsnd_one z, map_pow, Prod.pow_snd, hdec2, one_pow]
  exact ⟨m, hzEq, fun m' hm' => Fin.ext (P.decBase_pow_inj m'.isLt m.isLt (hm'.symm.trans hzEq))⟩

/-- Exact characterization of `P.decrypt c = some m`. -/
theorem decrypt_eq_some_iff (P : BenalohParams) (c : (ZMod P.modulus)ˣ) (m : ℕ) :
    P.decrypt c = some m ↔ m < P.r ∧ c ^ P.decExp = P.decBase ^ m := by
  rw [decrypt, decryptRaw]
  cases hfind : (List.finRange P.r).find? fun k =>
      decide ((P.y ^ P.decExp) ^ k.val = c ^ P.decExp) with
  | none =>
    simp only [Option.map_none, reduceCtorEq, false_iff, not_and]
    intro hm heq
    have hbad := List.find?_eq_none.mp hfind ⟨m, hm⟩ (List.mem_finRange _)
    simp only [decide_eq_true_eq] at hbad
    exact hbad heq.symm
  | some k =>
    have hk := decide_eq_true_eq.mp (List.find?_some
      (p := fun k : Fin P.r => decide ((P.y ^ P.decExp) ^ k.val = c ^ P.decExp)) hfind)
    simp only [Option.map_some, Option.some.injEq]
    constructor
    · rintro rfl; exact ⟨k.isLt, hk.symm⟩
    · rintro ⟨hm, heq⟩; exact P.decBase_pow_inj k.isLt hm (hk.trans heq)

private theorem coset_iff_pow_decExp (P : BenalohParams) (m : ℕ) (c : (ZMod P.modulus)ˣ) :
    P.coset m c ↔ c ^ P.decExp = P.decBase ^ m := by
  rw [coset, P.isRthResidue_iff_pow_decExp_eq_one, mul_pow, inv_pow, inv_pow,
    inv_mul_eq_one, decBase, ← pow_mul, ← pow_mul, mul_comm]
  exact eq_comm

private theorem coset_mod (P : BenalohParams) (m : ℕ) (c : (ZMod P.modulus)ˣ) :
    P.coset m c ↔ P.coset (m % P.r) c := by
  rw [P.coset_iff_pow_decExp, P.coset_iff_pow_decExp, ← pow_mod_orderOf P.decBase m,
    P.orderOf_decBase]

/-- `P.decrypt c = some m` iff `m < P.r` and `c` lies in `P.coset m`. -/
theorem decrypt_eq_some_iff_coset (P : BenalohParams) (c : (ZMod P.modulus)ˣ) (m : ℕ) :
    P.decrypt c = some m ↔ m < P.r ∧ P.coset m c := by
  rw [P.decrypt_eq_some_iff, P.coset_iff_pow_decExp]

/-- Every unit `c : (ZMod P.modulus)ˣ` decrypts to some `m < P.r`. -/
theorem exists_decrypt_eq_some (P : BenalohParams) (c : (ZMod P.modulus)ˣ) :
    ∃ m < P.r, P.decrypt c = some m := by
  obtain ⟨m, hm, _⟩ := P.existsUnique_decBase_pow c
  exact ⟨m.val, m.isLt, (P.decrypt_eq_some_iff c m.val).mpr ⟨m.isLt, hm⟩⟩

/-- Membership in `P.cosetFinset m` coincides with `P.coset m`. -/
theorem mem_cosetFinset_iff (P : BenalohParams) (m : ℕ) (z : (ZMod P.modulus)ˣ) :
    z ∈ P.cosetFinset m ↔ P.coset m z := by
  classical
  simp only [cosetFinset, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem cosetFinset_eq_image (P : BenalohParams) (m : ℕ) :
    P.cosetFinset m = (rthResidueFinset P.modulus P.r).image (fun w => P.y ^ m * w) := by
  classical
  ext z
  rw [P.mem_cosetFinset_iff, Finset.mem_image]
  constructor
  · intro hz
    refine ⟨P.y⁻¹ ^ m * z, (mem_rthResidueFinset_iff _ _ _).mpr hz, ?_⟩
    rw [← mul_assoc, inv_pow, mul_inv_cancel, one_mul]
  · rintro ⟨w, hw, rfl⟩
    rw [coset, ← mul_assoc, inv_pow, inv_mul_cancel, one_mul]
    exact (mem_rthResidueFinset_iff _ _ _).mp hw

/-- `P.cosetFinset m` is nonempty (it contains `P.y ^ m`). -/
theorem cosetFinset_nonempty (P : BenalohParams) (m : ℕ) : (P.cosetFinset m).Nonempty := by
  rw [P.cosetFinset_eq_image]
  exact (rthResidueFinset_nonempty P.modulus P.r).image _

private theorem card_cosetFinset_eq_card_rthResidueFinset (P : BenalohParams) (m : ℕ) :
    (P.cosetFinset m).card = (rthResidueFinset P.modulus P.r).card := by
  rw [P.cosetFinset_eq_image]
  exact Finset.card_image_of_injective _ (mul_right_injective (P.y ^ m))

/-- The subgroup of `r`-th residues in `(ZMod P.modulus)ˣ` has cardinality `P.decExp = φ(n) / r`
(index `P.r`). -/
theorem card_rthResidueFinset (P : BenalohParams) :
    (rthResidueFinset P.modulus P.r).card = P.decExp := by
  classical
  have hpart : (Finset.univ : Finset (ZMod P.modulus)ˣ) =
      Finset.univ.biUnion (fun m : Fin P.r => P.cosetFinset m.val) := by
    ext z
    simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, true_iff, P.mem_cosetFinset_iff,
      P.coset_iff_pow_decExp]
    obtain ⟨m, hm, _⟩ := P.existsUnique_decBase_pow z
    exact ⟨m, hm⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin P.r))
      (fun m : Fin P.r => P.cosetFinset m.val) := by
    intro a _ b _ hab
    change Disjoint (P.cosetFinset a.val) (P.cosetFinset b.val)
    rw [Finset.disjoint_left]
    intro z hza hzb
    rw [P.mem_cosetFinset_iff, P.coset_iff_pow_decExp] at hza hzb
    exact hab (Fin.ext (P.decBase_pow_inj a.isLt b.isLt (hza.symm.trans hzb)))
  have hcard : P.totient = P.r * (rthResidueFinset P.modulus P.r).card := by
    rw [← P.card_units, ← Finset.card_univ, hpart, Finset.card_biUnion hdisj]
    simp only [P.card_cosetFinset_eq_card_rthResidueFinset, Finset.sum_const, Finset.card_fin,
      smul_eq_mul]
  rw [← P.r_mul_decExp] at hcard
  exact (Nat.eq_of_mul_eq_mul_left P.r_pos hcard).symm

/-- Every ciphertext coset `P.cosetFinset m` has cardinality `P.decExp = φ(n) / r`. -/
theorem card_cosetFinset (P : BenalohParams) (m : ℕ) : (P.cosetFinset m).card = P.decExp := by
  rw [P.card_cosetFinset_eq_card_rthResidueFinset, P.card_rthResidueFinset]

/-! ### Correctness and additive homomorphism modulo `r` -/

/-- Decryption of any encryption `encrypt P.y P.r m u` recovers `some (m % P.r)`. -/
theorem decrypt_encrypt_mod (P : BenalohParams) (m : ℕ) (u : (ZMod P.modulus)ˣ) :
    P.decrypt (encrypt P.y P.r m u) = some (m % P.r) := by
  rw [P.decrypt_eq_some_iff]
  refine ⟨Nat.mod_lt m P.r_pos, ?_⟩
  have hu : (u ^ P.r) ^ P.decExp = 1 := by
    rw [← pow_mul, P.r_mul_decExp, P.pow_totient_eq_one]
  rw [encrypt, mul_pow, hu, mul_one, ← pow_mul, mul_comm m, pow_mul]
  change P.decBase ^ m = P.decBase ^ (m % P.r)
  rw [← pow_mod_orderOf P.decBase m, P.orderOf_decBase]

/-- **Exact decryption correctness**: for every `m < P.r` and every blinding unit `u`,
`P.decrypt (encrypt P.y P.r m u) = some m`. -/
theorem decrypt_encrypt (P : BenalohParams) {m : ℕ} (hm : m < P.r) (u : (ZMod P.modulus)ˣ) :
    P.decrypt (encrypt P.y P.r m u) = some m := by
  rw [P.decrypt_encrypt_mod, Nat.mod_eq_of_lt hm]

/-- **Additive homomorphism modulo `r`**: multiplying any two ciphertexts decrypting to `m₁` and
`m₂` produces a ciphertext decrypting to `(m₁ + m₂) % P.r`. -/
theorem decrypt_mul (P : BenalohParams) {c₁ c₂ : (ZMod P.modulus)ˣ} {m₁ m₂ : ℕ}
    (h₁ : P.decrypt c₁ = some m₁) (h₂ : P.decrypt c₂ = some m₂) :
    P.decrypt (c₁ * c₂) = some ((m₁ + m₂) % P.r) := by
  rcases (P.decrypt_eq_some_iff c₁ m₁).mp h₁ with ⟨_, heq₁⟩
  rcases (P.decrypt_eq_some_iff c₂ m₂).mp h₂ with ⟨_, heq₂⟩
  rw [P.decrypt_eq_some_iff]
  refine ⟨Nat.mod_lt _ P.r_pos, ?_⟩
  rw [mul_pow, heq₁, heq₂, ← pow_add, ← pow_mod_orderOf P.decBase (m₁ + m₂), P.orderOf_decBase]

/-- **Scalar multiplication homomorphism modulo `r`**: raising a ciphertext of `m` to the power `k`
produces a ciphertext decrypting to `(k * m) % P.r`. -/
theorem decrypt_pow (P : BenalohParams) {c : (ZMod P.modulus)ˣ} {m : ℕ}
    (hc : P.decrypt c = some m) (k : ℕ) :
    P.decrypt (c ^ k) = some ((k * m) % P.r) := by
  rcases (P.decrypt_eq_some_iff c m).mp hc with ⟨_, heq⟩
  rw [P.decrypt_eq_some_iff]
  refine ⟨Nat.mod_lt _ P.r_pos, ?_⟩
  rw [← pow_mul, mul_comm k, pow_mul, heq, ← pow_mul, mul_comm m,
    ← pow_mod_orderOf P.decBase (k * m), P.orderOf_decBase]

/-- Multiplying any ciphertext `c` by an `r`-th residue `v ^ P.r` leaves its decryption
unchanged. -/
theorem decrypt_rerandomize (P : BenalohParams) (c v : (ZMod P.modulus)ˣ) :
    P.decrypt (c * v ^ P.r) = P.decrypt c := by
  obtain ⟨m, hm, hdec⟩ := P.exists_decrypt_eq_some c
  rw [hdec]
  have hv : P.decrypt (v ^ P.r) = some 0 := by
    have h := P.decrypt_encrypt P.r_pos v
    rwa [encrypt, pow_zero, one_mul] at h
  have hmul := P.decrypt_mul hdec hv
  rwa [add_zero, Nat.mod_eq_of_lt hm] at hmul

end BenalohParams

/-! ### Exact `PMF` coset uniformity, re-randomization, and `r`-th residuosity bridge -/

/-- The distribution of `u ^ r` for a uniformly random unit `u : (ZMod n)ˣ`. -/
@[expose] noncomputable def rthResidueDist (n r : ℕ) [NeZero n] : PMF (ZMod n)ˣ :=
  (PMF.uniformOfFintype (ZMod n)ˣ).map fun u => u ^ r

/-- For every positive modulus `n` and exponent `r`, `rthResidueDist n r` is exactly the uniform
distribution on `rthResidueFinset n r`. -/
theorem rthResidueDist_eq_uniformOfFinset (n r : ℕ) [NeZero n] :
    rthResidueDist n r =
      PMF.uniformOfFinset (rthResidueFinset n r) (rthResidueFinset_nonempty n r) := by
  classical
  let toSub : (ZMod n)ˣ →* rthResidueSubgroup n r :=
    (powMonoidHom r : (ZMod n)ˣ →* (ZMod n)ˣ).rangeRestrict
  have hsurj : Function.Surjective toSub :=
    (powMonoidHom r : (ZMod n)ˣ →* (ZMod n)ˣ).rangeRestrict_surjective
  have hmap : (PMF.uniformOfFintype (ZMod n)ˣ).map (fun u => u ^ r) =
      ((PMF.uniformOfFintype (ZMod n)ˣ).map toSub).map Subtype.val := by
    rw [PMF.map_comp]
    rfl
  rw [rthResidueDist, hmap, PMF.uniformOfFintype_map_monoidHom toSub hsurj]
  let e : rthResidueSubgroup n r ≃ rthResidueFinset n r :=
    { toFun := fun x => ⟨x.val, (mem_rthResidueFinset_iff n r x.val).mpr x.property⟩
      invFun := fun x => ⟨x.val, (mem_rthResidueFinset_iff n r x.val).mp x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : Nonempty (rthResidueFinset n r) :=
    Finset.nonempty_coe_sort.mpr (rthResidueFinset_nonempty n r)
  rw [← PMF.uniformOfFintype_finset_map_val (rthResidueFinset n r)]
  relabel_uniform e

namespace BenalohParams

/-- Randomized Benaloh encryption distribution for plaintext `m : ℕ`: draw a uniform unit
`u : (ZMod P.modulus)ˣ` and output `encrypt P.y P.r m u`. -/
@[expose] noncomputable def encryptDist (P : BenalohParams) (m : ℕ) : PMF (ZMod P.modulus)ˣ :=
  (PMF.uniformOfFintype (ZMod P.modulus)ˣ).map fun u => encrypt P.y P.r m u

private theorem encryptDist_eq_map_rthResidueDist (P : BenalohParams) (m : ℕ) :
    P.encryptDist m = (rthResidueDist P.modulus P.r).map fun w => P.y ^ m * w := by
  rw [encryptDist, rthResidueDist, PMF.map_comp]
  rfl

/-- **Exact coset uniformity**: `P.encryptDist m` is the uniform distribution on
`P.cosetFinset m`. -/
theorem encryptDist_eq_uniformOfFinset (P : BenalohParams) (m : ℕ) :
    P.encryptDist m = PMF.uniformOfFinset (P.cosetFinset m) (P.cosetFinset_nonempty m) := by
  classical
  rw [P.encryptDist_eq_map_rthResidueDist, rthResidueDist_eq_uniformOfFinset]
  ext z
  have happly := Cslib.Probability.PMF.map_equiv_apply
    (PMF.uniformOfFinset (rthResidueFinset P.modulus P.r) (rthResidueFinset_nonempty P.modulus P.r))
    (Equiv.mulLeft (P.y ^ m)) z
  change (PMF.map (⇑(Equiv.mulLeft (P.y ^ m))) _) z = _
  rw [happly, PMF.uniformOfFinset_apply, PMF.uniformOfFinset_apply, P.card_cosetFinset,
    P.card_rthResidueFinset]
  have hmem : (Equiv.mulLeft (P.y ^ m)).symm z ∈ rthResidueFinset P.modulus P.r ↔
      z ∈ P.cosetFinset m := by
    simp only [mem_rthResidueFinset_iff, P.mem_cosetFinset_iff, coset, inv_pow]
    rfl
  by_cases hz : z ∈ P.cosetFinset m
  · simp only [hz, hmem.mpr hz, ↓reduceIte]
  · simp only [hz, mt hmem.mp hz, ↓reduceIte]

/-- Exact pointwise mass of `P.encryptDist m`: `(P.decExp : ℝ≥0∞)⁻¹` on units decrypting to
`some (m % P.r)`, and `0` elsewhere. -/
theorem encryptDist_apply (P : BenalohParams) (m : ℕ) (z : (ZMod P.modulus)ˣ) :
    P.encryptDist m z =
      open scoped Classical in
      if P.decrypt z = some (m % P.r) then (P.decExp : ℝ≥0∞)⁻¹ else 0 := by
  classical
  rw [P.encryptDist_eq_uniformOfFinset, PMF.uniformOfFinset_apply, P.card_cosetFinset]
  have hiff : z ∈ P.cosetFinset m ↔ P.decrypt z = some (m % P.r) := by
    rw [P.mem_cosetFinset_iff, P.coset_mod, P.decrypt_eq_some_iff_coset]
    exact ⟨fun h => ⟨Nat.mod_lt m P.r_pos, h⟩, fun h => h.right⟩
  by_cases h : P.decrypt z = some (m % P.r)
  · have hmem : z ∈ P.cosetFinset m := hiff.mpr h
    simp only [h, hmem, ↓reduceIte]
  · have hmem : z ∉ P.cosetFinset m := fun hm => h (hiff.mp hm)
    simp only [h, hmem, ↓reduceIte]

/-- `P.encryptDist m` depends only on `m % P.r`. -/
theorem encryptDist_mod (P : BenalohParams) (m : ℕ) :
    P.encryptDist m = P.encryptDist (m % P.r) := by
  ext z
  rw [P.encryptDist_apply, P.encryptDist_apply, Nat.mod_mod]

/-- **Exact ciphertext re-randomization**: multiplying any ciphertext `c` with
`P.decrypt c = some m` by `v ^ P.r` for uniform `v : (ZMod P.modulus)ˣ` yields the fresh encryption
distribution `P.encryptDist m`. -/
theorem rerandomize_eq_encryptDist (P : BenalohParams) {c : (ZMod P.modulus)ˣ} {m : ℕ}
    (hc : P.decrypt c = some m) :
    (PMF.uniformOfFintype (ZMod P.modulus)ˣ).map (fun v => c * v ^ P.r) = P.encryptDist m := by
  rcases (P.decrypt_eq_some_iff_coset c m).mp hc with ⟨_, ⟨u₀, hu₀⟩⟩
  have hcEq : c = P.y ^ m * u₀ ^ P.r := by
    rw [hu₀, ← mul_assoc, inv_pow, mul_inv_cancel, one_mul]
  unfold encryptDist
  relabel_uniform (Equiv.mulLeft u₀) with v
  change c * v ^ P.r = P.y ^ m * (u₀ * v) ^ P.r
  rw [hcEq, mul_pow, mul_assoc]

/-- Multiplying any fixed ciphertext `c₁` of `m₁` by a fresh encryption of `m₂` yields the fresh
encryption distribution `P.encryptDist ((m₁ + m₂) % P.r)`. -/
theorem encryptDist_mul_left (P : BenalohParams) {c₁ : (ZMod P.modulus)ˣ} {m₁ : ℕ}
    (h₁ : P.decrypt c₁ = some m₁) (m₂ : ℕ) :
    (P.encryptDist m₂).map (fun c₂ => c₁ * c₂) = P.encryptDist ((m₁ + m₂) % P.r) := by
  have hfun : ((fun c₂ : (ZMod P.modulus)ˣ => c₁ * c₂) ∘ fun u => encrypt P.y P.r m₂ u) =
      fun u => (c₁ * P.y ^ m₂) * u ^ P.r := by
    funext u
    change c₁ * (P.y ^ m₂ * u ^ P.r) = c₁ * P.y ^ m₂ * u ^ P.r
    rw [mul_assoc]
  rw [encryptDist, PMF.map_comp, hfun]
  have hdec : P.decrypt (c₁ * P.y ^ m₂) = some ((m₁ + m₂) % P.r) := by
    have h2 : P.decrypt (P.y ^ m₂) = some (m₂ % P.r) := by
      have h := P.decrypt_encrypt_mod m₂ 1
      rwa [encrypt, one_pow, mul_one] at h
    have hmul := P.decrypt_mul h₁ h2
    rwa [Nat.add_mod_mod] at hmul
  exact P.rerandomize_eq_encryptDist hdec

/-- Multiplying two independent fresh encryptions of `m₁` and `m₂` yields the fresh encryption
distribution `P.encryptDist ((m₁ + m₂) % P.r)`. -/
theorem encryptDist_mul_encryptDist (P : BenalohParams) (m₁ m₂ : ℕ) :
    (P.encryptDist m₁).bind (fun c₁ => (P.encryptDist m₂).map (fun c₂ => c₁ * c₂)) =
      P.encryptDist ((m₁ + m₂) % P.r) := by
  have hfun : (fun c₁ : (ZMod P.modulus)ˣ => (P.encryptDist m₂).map (fun c₂ => c₁ * c₂)) ∘
      (fun u₁ => encrypt P.y P.r m₁ u₁) =
      fun _ => P.encryptDist ((m₁ + m₂) % P.r) := by
    funext u₁
    change (P.encryptDist m₂).map (fun c₂ => encrypt P.y P.r m₁ u₁ * c₂) =
      P.encryptDist ((m₁ + m₂) % P.r)
    rw [P.encryptDist_mul_left (P.decrypt_encrypt_mod m₁ u₁) m₂, Nat.mod_add_mod]
  rw [encryptDist, PMF.bind_map, hfun, PMF.bind_const]

/-- **Fixed-modulus indistinguishability bridge to `r`-th residuosity**: for any messages `m₀, m₁`
and any probabilistic test `D : (ZMod P.modulus)ˣ → PMF Bool`, the difference in acceptance
probabilities between `P.encryptDist m₀` and `P.encryptDist m₁` is at most the sum of the two
`r`-th residue vs. uniform-unit distinguishing gaps of `z ↦ D (P.y ^ m_b * z)`. -/
theorem abs_encryptDist_sub_le_rthResiduosity (P : BenalohParams) (m₀ m₁ : ℕ)
    (D : (ZMod P.modulus)ˣ → PMF Bool) :
    |((P.encryptDist m₀).bind D true).toReal - ((P.encryptDist m₁).bind D true).toReal| ≤
      |((rthResidueDist P.modulus P.r).bind (fun z => D (P.y ^ m₀ * z)) true).toReal -
          ((PMF.uniformOfFintype (ZMod P.modulus)ˣ).bind
            (fun z => D (P.y ^ m₀ * z)) true).toReal| +
        |((rthResidueDist P.modulus P.r).bind (fun z => D (P.y ^ m₁ * z)) true).toReal -
          ((PMF.uniformOfFintype (ZMod P.modulus)ˣ).bind
            (fun z => D (P.y ^ m₁ * z)) true).toReal| := by
  have henc : ∀ m : ℕ, (P.encryptDist m).bind D =
      (rthResidueDist P.modulus P.r).bind (fun z => D (P.y ^ m * z)) := fun m => by
    rw [P.encryptDist_eq_map_rthResidueDist m, PMF.bind_map]
    rfl
  have hmid : ∀ m : ℕ, (PMF.uniformOfFintype (ZMod P.modulus)ˣ).bind (fun z => D (P.y ^ m * z)) =
      (PMF.uniformOfFintype (ZMod P.modulus)ˣ).bind D := fun m => by
    relabel_uniform (Equiv.mulLeft (P.y ^ m))
  rw [henc m₀, henc m₁, hmid m₀, hmid m₁]
  have htri := abs_sub_le
    ((rthResidueDist P.modulus P.r).bind (fun z => D (P.y ^ m₀ * z)) true).toReal
    ((PMF.uniformOfFintype (ZMod P.modulus)ˣ).bind D true).toReal
    ((rthResidueDist P.modulus P.r).bind (fun z => D (P.y ^ m₁ * z)) true).toReal
  rwa [abs_sub_comm ((PMF.uniformOfFintype (ZMod P.modulus)ˣ).bind D true).toReal] at htri

end BenalohParams

end Cslib.Crypto.Benaloh
