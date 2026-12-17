/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Negacyclic.Map
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.NumberTheory.Primality.Pratt

/-!
# LaBRADOR-Style Splitting Primes, Pratt Certificates, and CRT Ring Isomorphisms

Defines three example 31-bit splitting primes `q₁ = 2147483497`, `q₂ = 2147483353`, and
`q₃ = 2147483033` (`q ≡ 9 mod 16`, `< 2^31`), composite moduli `lab62Q = q₁ * q₂` and
`lab93Q = q₁ * q₂ * q₃`, a shared kernel-checked Pratt primality certificate via `Cslib.Pratt`
(`decide +kernel`), and CRT ring isomorphisms for both scalar `ZMod` and
`Cslib.Negacyclic (ZMod ·) 64` (built on `Cslib.Negacyclic.mapPolyEquiv` and
`Cslib.Negacyclic.prodRingEquiv`).

**Source note:** `labQ1..3`, `lab62Q`, and `lab93Q` are example 31-bit `q ≡ 9 (mod 16)` splitting
moduli matching the 2- and 3-prime CRT ring shape of LaBRADOR; exact concrete parameter choices in
[BeullensSeiler2023] were not verified against the paper text locally.

## Main definitions

* `Cslib.Crypto.Protocols.Labrador.labQ1`, `labQ2`, `labQ3`, `lab62Q`, `lab93Q`: example 31-bit
  splitting primes (`q ≡ 9 mod 16`) and composite moduli `q₁ * q₂` and `q₁ * q₂ * q₃`.
* `Cslib.Crypto.Protocols.Labrador.lab62CrtEquiv`, `lab93CrtEquiv`: CRT ring isomorphisms on
  scalar `ZMod` rings.
* `Cslib.Crypto.Protocols.Labrador.lab62NegacyclicCrtEquiv`, `lab93NegacyclicCrtEquiv`: CRT ring
  isomorphisms lifted to `Cslib.Negacyclic (ZMod ·) 64`.

## Main results

* `Cslib.Crypto.Protocols.Labrador.labQ1_prime`, `labQ2_prime`, `labQ3_prime`: kernel-checked
  Pratt primality certificates via `Cslib.Pratt.prime_of_certifies`.
* `Cslib.Crypto.Protocols.Labrador.labQ1_coprime_labQ2`, `lab62Q_coprime_labQ3`: coprimality of
  the composite moduli factors.
* `Cslib.Crypto.Protocols.Labrador.lab62NegacyclicCrtEquiv_ofCoeffs_int`,
  `lab93NegacyclicCrtEquiv_ofCoeffs_int`: action of CRT ring isomorphisms on integer-coefficient
  negacyclic polynomials.

## References

* [W. Beullens and G. Seiler, *LaBRADOR: Compact Proofs for R1CS from
  Module-SIS*][BeullensSeiler2023], CRYPTO 2023 (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.Labrador

open Cslib

section LockedPrimes

/-- First 31-bit splitting prime `q₁ = 2147483497` (`≡ 9 mod 16`). -/
@[expose] def labQ1 : ℕ := 2147483497

/-- Second 31-bit splitting prime `q₂ = 2147483353` (`≡ 9 mod 16`). -/
@[expose] def labQ2 : ℕ := 2147483353

/-- Third 31-bit splitting prime `q₃ = 2147483033` (`≡ 9 mod 16`). -/
@[expose] def labQ3 : ℕ := 2147483033

/-- Example 2-prime composite modulus `q₁ * q₂ = 4611685060649725441`. -/
@[expose] def lab62Q : ℕ := labQ1 * labQ2

/-- Example 3-prime composite modulus `q₁ * q₂ * q₃ = 9903515421284861340655942553`. -/
@[expose] def lab93Q : ℕ := labQ1 * labQ2 * labQ3

private def labPrattCert : List Cslib.Pratt.Step :=
  [ ⟨2, 1, []⟩
  , ⟨3, 2, [2]⟩
  , ⟨5, 2, [2, 2]⟩
  , ⟨11, 2, [2, 5]⟩
  , ⟨23, 5, [2, 11]⟩
  , ⟨277, 5, [2, 2, 3, 23]⟩
  , ⟨13, 2, [2, 2, 3]⟩
  , ⟨47, 5, [2, 23]⟩
  , ⟨1223, 5, [2, 13, 47]⟩
  , ⟨2447, 5, [2, 1223]⟩
  , ⟨14683, 3, [2, 3, 2447]⟩
  , ⟨323027, 2, [2, 11, 14683]⟩
  , ⟨labQ1, 5, [2, 2, 2, 3, 277, 323027]⟩
  , ⟨7, 3, [2, 3]⟩
  , ⟨19, 2, [2, 3, 3]⟩
  , ⟨6917, 2, [2, 2, 7, 13, 19]⟩
  , ⟨581029, 6, [2, 2, 3, 7, 6917]⟩
  , ⟨12782639, 7, [2, 11, 581029]⟩
  , ⟨labQ2, 5, [2, 2, 2, 3, 7, 12782639]⟩
  , ⟨73, 5, [2, 2, 2, 3, 3]⟩
  , ⟨293, 2, [2, 2, 73]⟩
  , ⟨9377, 3, [2, 2, 2, 2, 2, 293]⟩
  , ⟨61, 2, [2, 2, 3, 5]⟩
  , ⟨367, 6, [2, 3, 61]⟩
  , ⟨28627, 5, [2, 3, 13, 367]⟩
  , ⟨labQ3, 3, [2, 2, 2, 9377, 28627]⟩ ]

private theorem labPrattCert_valid : Cslib.Pratt.check labPrattCert = true := by
  decide +kernel

/-- `labQ1 = 2147483497` is prime (certified via `Cslib.Pratt`, without `native_decide`). -/
theorem labQ1_prime : Nat.Prime labQ1 :=
  Cslib.Pratt.prime_of_certifies (cert := labPrattCert) (by
    simp only [Cslib.Pratt.Certifies, labPrattCert_valid, Bool.true_and]
    decide)

/-- `labQ2 = 2147483353` is prime (certified via `Cslib.Pratt`, without `native_decide`). -/
theorem labQ2_prime : Nat.Prime labQ2 :=
  Cslib.Pratt.prime_of_certifies (cert := labPrattCert) (by
    simp only [Cslib.Pratt.Certifies, labPrattCert_valid, Bool.true_and]
    decide)

/-- `labQ3 = 2147483033` is prime (certified via `Cslib.Pratt`, without `native_decide`). -/
theorem labQ3_prime : Nat.Prime labQ3 :=
  Cslib.Pratt.prime_of_certifies (cert := labPrattCert) (by
    simp only [Cslib.Pratt.Certifies, labPrattCert_valid, Bool.true_and]
    decide)

instance : Fact labQ1.Prime := ⟨labQ1_prime⟩
instance : Fact labQ2.Prime := ⟨labQ2_prime⟩
instance : Fact labQ3.Prime := ⟨labQ3_prime⟩
instance : NeZero labQ1 := ⟨labQ1_prime.ne_zero⟩
instance : NeZero labQ2 := ⟨labQ2_prime.ne_zero⟩
instance : NeZero labQ3 := ⟨labQ3_prime.ne_zero⟩
instance : NeZero lab62Q := ⟨Nat.mul_ne_zero labQ1_prime.ne_zero labQ2_prime.ne_zero⟩
instance : NeZero lab93Q := ⟨Nat.mul_ne_zero (NeZero.ne lab62Q) labQ3_prime.ne_zero⟩

/-- Coprimality of `labQ1` and `labQ2`. -/
theorem labQ1_coprime_labQ2 : Nat.Coprime labQ1 labQ2 :=
  (Nat.coprime_primes labQ1_prime labQ2_prime).mpr (by decide)

/-- Coprimality of `lab62Q = labQ1 * labQ2` and `labQ3`. -/
theorem lab62Q_coprime_labQ3 : Nat.Coprime lab62Q labQ3 :=
  have h13 : Nat.Coprime labQ1 labQ3 :=
    (Nat.coprime_primes labQ1_prime labQ3_prime).mpr (by decide)
  have h23 : Nat.Coprime labQ2 labQ3 :=
    (Nat.coprime_primes labQ2_prime labQ3_prime).mpr (by decide)
  h13.mul_left h23

/-- CRT ring isomorphism `ZMod lab62Q ≃+* ZMod labQ1 × ZMod labQ2`. -/
@[expose] noncomputable def lab62CrtEquiv : ZMod lab62Q ≃+* ZMod labQ1 × ZMod labQ2 :=
  ZMod.chineseRemainder labQ1_coprime_labQ2

/-- CRT ring isomorphism `ZMod lab93Q ≃+* (ZMod labQ1 × ZMod labQ2) × ZMod labQ3`. -/
@[expose] noncomputable def lab93CrtEquiv :
    ZMod lab93Q ≃+* (ZMod labQ1 × ZMod labQ2) × ZMod labQ3 :=
  (ZMod.chineseRemainder lab62Q_coprime_labQ3).trans
    (RingEquiv.prodCongr lab62CrtEquiv (RingEquiv.refl _))

/-- CRT ring isomorphism lifted to 2-prime `lab62Q` negacyclic polynomial rings (`d = 64`). -/
noncomputable def lab62NegacyclicCrtEquiv :
    Negacyclic (ZMod lab62Q) 64 ≃+* Negacyclic (ZMod labQ1) 64 × Negacyclic (ZMod labQ2) 64 :=
  (Negacyclic.mapPolyEquiv lab62CrtEquiv).trans
    (Negacyclic.prodRingEquiv (ZMod labQ1) (ZMod labQ2) 64)

private def negacyclicTripleProdRingEquiv (A B C : Type*) [CommRing A] [CommRing B]
    [CommRing C] (d : ℕ) :
    Negacyclic ((A × B) × C) d ≃+* (Negacyclic A d × Negacyclic B d) × Negacyclic C d :=
  (Negacyclic.prodRingEquiv (A × B) C d).trans
    (RingEquiv.prodCongr (Negacyclic.prodRingEquiv A B d) (RingEquiv.refl (Negacyclic C d)))

/-- CRT ring isomorphism lifted to 3-prime `lab93Q` negacyclic polynomial rings (`d = 64`). -/
noncomputable def lab93NegacyclicCrtEquiv :
    Negacyclic (ZMod lab93Q) 64 ≃+*
      (Negacyclic (ZMod labQ1) 64 × Negacyclic (ZMod labQ2) 64) × Negacyclic (ZMod labQ3) 64 :=
  (Negacyclic.mapPolyEquiv lab93CrtEquiv).trans
    (negacyclicTripleProdRingEquiv (ZMod labQ1) (ZMod labQ2) (ZMod labQ3) 64)

/-- Image of integer-coefficient negacyclic polynomials under `lab62NegacyclicCrtEquiv`. -/
@[simp] theorem lab62NegacyclicCrtEquiv_ofCoeffs_int (f : Fin 64 → ℤ) :
    lab62NegacyclicCrtEquiv (Negacyclic.ofCoeffs fun i => (f i : ZMod lab62Q)) =
      (Negacyclic.ofCoeffs fun i => (f i : ZMod labQ1),
        Negacyclic.ofCoeffs fun i => (f i : ZMod labQ2)) := by
  ext i
  · change (lab62CrtEquiv (f i : ZMod lab62Q)).1 = (f i : ZMod labQ1)
    rw [map_intCast]
    rfl
  · change (lab62CrtEquiv (f i : ZMod lab62Q)).2 = (f i : ZMod labQ2)
    rw [map_intCast]
    rfl

/-- Image of integer-coefficient negacyclic polynomials under `lab93NegacyclicCrtEquiv`. -/
@[simp] theorem lab93NegacyclicCrtEquiv_ofCoeffs_int (f : Fin 64 → ℤ) :
    lab93NegacyclicCrtEquiv (Negacyclic.ofCoeffs fun i => (f i : ZMod lab93Q)) =
      ((Negacyclic.ofCoeffs fun i => (f i : ZMod labQ1),
          Negacyclic.ofCoeffs fun i => (f i : ZMod labQ2)),
        Negacyclic.ofCoeffs fun i => (f i : ZMod labQ3)) := by
  have hmap (i : Fin 64) :
      lab93CrtEquiv (f i : ZMod lab93Q) =
        (((f i : ZMod labQ1), (f i : ZMod labQ2)), (f i : ZMod labQ3)) :=
    map_intCast lab93CrtEquiv (f i)
  ext i
  · exact congrArg Prod.fst (congrArg Prod.fst (hmap i))
  · exact congrArg Prod.snd (congrArg Prod.fst (hmap i))
  · exact congrArg Prod.snd (hmap i)

-- Sanity witness: decimal values of `lab62Q` / `lab93Q`, 31-bit bounds, and `q ≡ 9 (mod 16)`.
private example :
    lab62Q = 4611685060649725441 ∧
    lab93Q = 9903515421284861340655942553 ∧
    labQ1 < 2 ^ 31 ∧ labQ2 < 2 ^ 31 ∧ labQ3 < 2 ^ 31 ∧
    labQ1 % 16 = 9 ∧ labQ2 % 16 = 9 ∧ labQ3 % 16 = 9 := by
  decide

end LockedPrimes

end Cslib.Crypto.Protocols.Labrador
