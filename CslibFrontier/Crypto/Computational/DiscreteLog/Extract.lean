/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiscreteLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Foundations.FieldTheory.Finite.Basic
import CslibFrontier.Tactic.RealizePPT

/-!
# Discrete-logarithm extraction from two linear relations

Several discrete-logarithm reductions end the same way: two answers give two linear relations
`z = w + c * x` and `z' = w + c' * x` modulo the prime group order `q` with `c ≠ c'`, and the
reduction outputs the witness `x = (c - c')⁻¹ (z - z')`. Schnorr's extractor
([BonehShoup2023], Example 19.2) reads `c, c'` as the two challenges and `z, z'` as the two
responses. Two Pedersen openings `(m₀, r₀) ≠ (m₁, r₁)` of one commitment under `h = α • g` satisfy
`m₀ + r₀ * α = m₁ + r₁ * α`, so `α = extractNat q r₁ m₀ r₀ m₁` ([Pedersen1991], Section 3,
Theorem 3.1; [BonehShoup2023], Section 10.6.1, Fact 10.3); the discrete-logarithm hash of
[KatzLindell2020], Theorem 9.79, reuses that extraction.

`extractNat` computes the witness on natural numbers, inverting by Fermat's little theorem as a
`(q - 2)`nd power, so a polynomial-time machine can output it.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.extractNat`: the witness `(c - c')⁻¹ (z - z')` modulo `q`
  (compiled via `Cslib.Crypto.PrimeOrderGroupFamily.extractNatImpl` using `Nat.powMod`).
* `Cslib.Crypto.PrimeOrderGroupFamily.extractNatOrZero`: guarded `extractNat` returning `0` when
  `c ≡ c' (mod q)`, matching `ZMod.inv_zero = 0` for every prime `q` (including `q = 2`).

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.extractNat_eq_extractNatImpl`: `@[csimp]` identity
  evaluating the `(q - 2)`nd power in `extractNat` via `Nat.powMod`.
* `Cslib.Crypto.PrimeOrderGroupFamily.extractNat_cast`: modulo a prime `q`, `extractNat` is
  `(c - c')⁻¹ (z - z')` whenever `c` and `c'` are distinct modulo `q`.
* `Cslib.Crypto.PrimeOrderGroupFamily.extractNat_zmod_val`: canonical `ZMod q` form of
  `extractNat_cast` for `c ≠ c'`.
* `Cslib.Crypto.PrimeOrderGroupFamily.extractNatOrZero_cast`,
  `Cslib.Crypto.PrimeOrderGroupFamily.extractNatOrZero_eq_val`: unconditional `ZMod q` cast and
  canonical `ZMod.val` identities for `extractNatOrZero` across all primes `q` (including `q = 2`).
* `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_extractNat`,
  `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_extractNatOrZero`: both witnesses are
  computable in polynomial time from the group description and the four binary numbers.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Example 19.2 and Section 10.6.1.
* [T. P. Pedersen, *Non-Interactive and Information-Theoretic Secure Verifiable Secret
  Sharing*][Pedersen1991], Section 3, Theorem 3.1.
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Theorem 9.79.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Turing.MultiTapeTM

/-- The witness `(c - c')⁻¹ (z - z')` modulo `q`, computed on natural numbers with the inverse as a
`(q - 2)`nd power. -/
@[expose] def extractNat (q c z c' z' : ℕ) : ℕ :=
  ((c % q + q - c' % q) % q) ^ (q - 2) % q * ((z % q + q - z' % q) % q) % q

/-- Compiler implementation of `extractNat` using binary modular exponentiation (`Nat.powMod`) so
the `(q - 2)`nd power reduces modulo `q` at every squaring step. -/
def extractNatImpl (q c z c' z' : ℕ) : ℕ :=
  Nat.powMod ((c % q + q - c' % q) % q) (q - 2) q * ((z % q + q - z' % q) % q) % q

/-- Proved compiler replacement of `extractNat` by `extractNatImpl`. -/
@[csimp] theorem extractNat_eq_extractNatImpl : @extractNat = @extractNatImpl := by
  funext q c z c' z'
  simp only [extractNat, extractNatImpl, Nat.powMod_def]

/-- Fermat's little theorem gives the inverse in `extractNat`: modulo a prime `q`, it is
`(c - c')⁻¹ (z - z')` whenever `c` and `c'` are distinct modulo `q`. -/
theorem extractNat_cast {q : ℕ} [Fact q.Prime] {c z c' z' : ℕ}
    (hc : (c : ZMod q) ≠ c') :
    (extractNat q c z c' z' : ZMod q) = ((c : ZMod q) - c')⁻¹ * ((z : ZMod q) - z') := by
  have hsub (a b : ℕ) : (((a % q + q - b % q) % q : ℕ) : ZMod q) = (a : ZMod q) - b := by
    rw [ZMod.natCast_mod, Nat.cast_sub ((Nat.mod_lt _ (Fact.out : q.Prime).pos).le.trans
      (Nat.le_add_left _ _)), Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_mod, ZMod.natCast_self,
      add_zero]
  simp only [extractNat, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_pow, hsub,
    Cslib.ForMathlib.ZMod.pow_card_sub_two_eq_inv (sub_ne_zero.mpr hc)]

/-- Modulo a prime `q`, `extractNat` on canonical `ZMod q` representatives computes
`(c - c')⁻¹ * (z - z')` whenever `c ≠ c'`. -/
theorem extractNat_zmod_val {q : ℕ} [Fact q.Prime] {c z c' z' : ZMod q} (hc : c ≠ c') :
    (extractNat q c.val z.val c'.val z'.val : ZMod q) = (c - c')⁻¹ * (z - z') := by
  simpa only [ZMod.natCast_zmod_val] using extractNat_cast (q := q) (c := c.val) (z := z.val)
    (c' := c'.val) (z' := z'.val) (by rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val])

/-- Guarded version of `extractNat` returning `0` whenever `c ≡ c' (mod q)`, so that it agrees
with `((c : ZMod q) - c')⁻¹ * ((z : ZMod q) - z')` for every prime `q` (including `q = 2`, where
`0 ^ (q - 2) = 1` makes raw `extractNat` nonzero on congruent challenges). -/
@[expose] def extractNatOrZero (q c z c' z' : ℕ) : ℕ :=
  if c % q = c' % q then 0 else extractNat q c z c' z'

/-- Modulo any prime `q` (including `q = 2`), `extractNatOrZero` casts to
`((c : ZMod q) - c')⁻¹ * ((z : ZMod q) - z')` unconditionally (using `0⁻¹ = 0` in `ZMod q`). -/
theorem extractNatOrZero_cast {q : ℕ} [Fact q.Prime] (c z c' z' : ℕ) :
    (extractNatOrZero q c z c' z' : ZMod q) = ((c : ZMod q) - c')⁻¹ * ((z : ZMod q) - z') := by
  by_cases h : c % q = c' % q
  · have hmod : (c : ZMod q) = c' := (ZMod.natCast_eq_natCast_iff' c c' q).mpr h
    simp only [extractNatOrZero, h, ↓reduceIte, Nat.cast_zero, hmod, sub_self, inv_zero, zero_mul]
  · have hne : (c : ZMod q) ≠ c' := fun hmod => h ((ZMod.natCast_eq_natCast_iff' c c' q).mp hmod)
    simp only [extractNatOrZero, h, ↓reduceIte, extractNat_cast hne]

/-- Modulo any prime `q`, `extractNatOrZero` returns the canonical `ZMod.val` representative of
`((c : ZMod q) - c')⁻¹ * ((z : ZMod q) - z')`. -/
theorem extractNatOrZero_eq_val {q : ℕ} [Fact q.Prime] (c z c' z' : ℕ) :
    extractNatOrZero q c z c' z' = (((c : ZMod q) - c')⁻¹ * ((z : ZMod q) - z')).val := by
  have hlt : extractNatOrZero q c z c' z' < q := by
    unfold extractNatOrZero
    split_ifs
    · exact (Fact.out : q.Prime).pos
    · exact Nat.mod_lt _ (Fact.out : q.Prime).pos
  rw [← extractNatOrZero_cast, ZMod.val_cast_of_lt hlt]

variable {F : PrimeOrderGroupFamily}

/-- The witness `extractNat` is computable in polynomial time from the group description and the
four binary numbers. -/
@[fun_prop]
theorem computableInPolyTime_extractNat {α : Type} {input : α ↪ List Bool}
    {d : α → F.Desc} {c z c' z' : α → ℕ} (hd : ComputableInPolyTime d input F.encDesc)
    (hc : ComputableInPolyTime c input encNat) (hz : ComputableInPolyTime z input encNat)
    (hc' : ComputableInPolyTime c' input encNat) (hz' : ComputableInPolyTime z' input encNat) :
    ComputableInPolyTime (fun a => extractNat (F.order (d a)) (c a) (z a) (c' a) (z' a))
      input encNat := by
  have hq : ComputableInPolyTime (fun a => F.order (d a)) input encNat :=
    F.computableInPolyTime_order.comp hd
  have _ : ComputableInPolyTime
      (fun a => ((c a % F.order (d a) + F.order (d a) - c' a % F.order (d a)) % F.order (d a)) ^
        (F.order (d a) - 2) % F.order (d a)) input encNat :=
    ComputableInPolyTime.binary_powMod (by realize_ppt) (by realize_ppt) hq
      fun a => (F.prime_order (d a)).pos
  realize_ppt [extractNat]

/-- The guarded witness `extractNatOrZero` is computable in polynomial time from the group
description and the four binary numbers. -/
@[fun_prop]
theorem computableInPolyTime_extractNatOrZero {α : Type} {input : α ↪ List Bool}
    {d : α → F.Desc} {c z c' z' : α → ℕ} (hd : ComputableInPolyTime d input F.encDesc)
    (hc : ComputableInPolyTime c input encNat) (hz : ComputableInPolyTime z input encNat)
    (hc' : ComputableInPolyTime c' input encNat) (hz' : ComputableInPolyTime z' input encNat) :
    ComputableInPolyTime (fun a => extractNatOrZero (F.order (d a)) (c a) (z a) (c' a) (z' a))
      input encNat := by
  realize_ppt [extractNatOrZero]

end Cslib.Crypto.PrimeOrderGroupFamily
