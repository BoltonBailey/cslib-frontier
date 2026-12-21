/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.Automorphism
public import CslibFrontier.Foundations.Algebra.DFT
public import Mathlib.Data.ZMod.Basic

import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Negacyclic CRT / Twisted-NTT Isomorphism and Galois Slot Action

Formalizes the Chinese Remainder Theorem / twisted Number-Theoretic Transform isomorphism for
power-of-two negacyclic quotient rings `R_q = Negacyclic (ZMod q) (2 ^ m)` at prime splitting
moduli `q ≡ 1 (mod 2 * 2^m)`, together with the transitive Galois permutation action on CRT
slots:

1. **Primitive roots and negacyclic evaluation** (`negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one`,
   `exists_negacyclic_root`, `negacyclicEvalAt`, `negacyclicEval`, `negacyclicInvEval`,
   `negacyclicCRTEquiv`): whenever `q` is prime and `ζ : ZMod q` is a primitive `2 * 2^m`-th root
   of unity (`ζ ^ (2^m) = -1`, existing whenever `2 * 2^m ∣ q - 1`), multi-point evaluation
   `a ↦ (j ↦ ∑ i, a.coeffs i * (ζ ^ (2 * j + 1)) ^ i)` matches the twisted DFT `Cslib.dft (ζ ^ 2)`
   (`negacyclicEval_eq_dft`) and is a computable ring isomorphism
   `Negacyclic (ZMod q) (2 ^ m) ≃+* (Fin (2 ^ m) → ZMod q)`.
2. **Transitive Galois action on CRT slots** (`slotPerm`, `galoisAutomorph_crt_permute`,
   `negacyclicCRTEquiv_galoisAutomorph`, `galois_transitive_on_slots`, `galoisRingEquiv`,
   `galoisAutomorph_bijective`): for odd `k`, the Galois automorphism `τ_k : X ↦ X^k` permutes CRT
   slots via `j ↦ (((2 * j + 1) * k) % (2 * d)) / 2`, acting transitively across all `2 ^ m`
   slots and giving a ring equivalence on `Negacyclic R (2 ^ m)`.

## Scope

This module develops the deterministic CRT/NTT ring isomorphism and its Galois permutation
action; the LPR hybrid chain, Galois noise invariance, and search-to-decision security reduction
live in `CslibFrontier.Crypto.Computational.RLWE.SearchToDecision`. Background provenance is
metadata-only (primary PDFs were not opened locally, so internal section and theorem locators
are not claimed), and no `register_result` entries are added.

## Main definitions

* `Cslib.Crypto.RLWE.negacyclicEvalAt`: evaluation homomorphism `Negacyclic R d →+* R` at a root
  of `X ^ d + 1`.
* `Cslib.Crypto.RLWE.negacyclicEval`: CRT evaluation homomorphism `Negacyclic R d →+* (Fin d → R)`
  at the odd powers `ζ ^ (2 * j + 1)`.
* `Cslib.Crypto.RLWE.negacyclicInvEval`: explicit twisted inverse NTT using `Cslib.dft (ζ ^ 2)`.
* `Cslib.Crypto.RLWE.negacyclicCRTEquiv`: ring isomorphism
  `Negacyclic (ZMod q) (2 ^ m) ≃+* (Fin (2 ^ m) → ZMod q)`.
* `Cslib.Crypto.RLWE.slotPerm`, `Cslib.Crypto.RLWE.galoisRingEquiv`: CRT slot permutation induced
  by `galoisAutomorph` and the power-of-two Galois ring equivalence.

## Main results

* `Cslib.Crypto.RLWE.exists_negacyclic_root`: existence of a primitive `2 * 2^m`-th root `ζ`
  satisfying `ζ ^ (2 ^ m) = -1` whenever `q` is prime and `2 * 2^m ∣ q - 1`.
* `Cslib.Crypto.RLWE.negacyclicEval_eq_dft`: twisted-DFT characterization of `negacyclicEval`.
* `Cslib.Crypto.RLWE.negacyclicInvEval_negacyclicEval`,
  `Cslib.Crypto.RLWE.negacyclicEval_negacyclicInvEval`: exact two-sided inverse identities for
  the twisted NTT over `ZMod q`.
* `Cslib.Crypto.RLWE.galoisAutomorph_crt_permute`,
  `Cslib.Crypto.RLWE.negacyclicCRTEquiv_galoisAutomorph`: Galois automorphisms commute with CRT
  evaluation by permuting slot indices via `slotPerm`.
* `Cslib.Crypto.RLWE.galois_transitive_on_slots`: `slotPerm` acts transitively on `Fin (2 ^ m)`.
* `Cslib.Crypto.RLWE.galoisAutomorph_bijective`: every odd Galois endomorphism `τ_k` is a
  bijection on `Negacyclic R (2 ^ m)`.

## References

Background references (metadata verified; primary PDFs were not inspected locally):

* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2013], Journal of the ACM 60(6), 2013.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Cslib.Negacyclic

/-! ### Primitive `2d`-th Roots and Negacyclic CRT / Twisted-NTT Isomorphism -/

/-- A primitive `2 * 2^m`-th root of unity in `ZMod q` (for prime `q`) satisfies
`ζ ^ (2^m) = -1`. -/
private theorem negacyclicCRT_pow_eq_neg_one {m q : ℕ} [Fact q.Prime] {ζ : ZMod q}
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) : ζ ^ (2 ^ m) = -1 := by
  have hprim' : IsPrimitiveRoot ζ (2 ^ (m + 1)) := by rwa [pow_succ']
  exact hprim'.pow_two_pow_eq_neg_one

private theorem two_pow_ne_zero_of_ne_two {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) (m : ℕ) :
    ((2 ^ m : ℕ) : ZMod q) ≠ 0 := by
  have htwo : (2 : ZMod q) ≠ 0 := fun h2 => hq2 <|
    ((Nat.dvd_prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp h2)).resolve_left
      (Fact.out : q.Prime).ne_one
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using pow_ne_zero m htwo

/-- For prime `q ≠ 2`, any `ζ : ZMod q` with `ζ ^ (2^m) = -1` is a primitive `2 * 2^m`-th root
of unity. -/
theorem negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one {m q : ℕ} [Fact q.Prime]
    (hq2 : q ≠ 2) {ζ : ZMod q} (hζ : ζ ^ (2 ^ m) = -1) : IsPrimitiveRoot ζ (2 * 2 ^ m) := by
  have hprinc : IsPrincipalRoot ζ (2 ^ (m + 1)) := IsPrincipalRoot.of_pow_two_pow_eq_neg_one hζ
  rw [← pow_succ']
  exact hprinc.isPrimitiveRoot (two_pow_ne_zero_of_ne_two hq2 (m + 1))

/-- Existence of a primitive `2 * 2^m`-th root `ζ : ZMod q` with `ζ ^ (2^m) = -1` whenever `q`
is prime and `2 * 2^m ∣ q - 1`. -/
theorem exists_negacyclic_root {m q : ℕ} [Fact q.Prime] (hdvd : 2 * 2 ^ m ∣ q - 1) :
    ∃ ζ : ZMod q, IsPrimitiveRoot ζ (2 * 2 ^ m) ∧ ζ ^ (2 ^ m) = -1 := by
  obtain ⟨t, ht⟩ := hdvd
  have hcard : Nat.card (ZMod q)ˣ = q - 1 := by rw [Nat.card_eq_fintype_card, ZMod.card_units]
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod q)ˣ)
  have hord_g : orderOf g = 2 * 2 ^ m * t := by rw [hg, hcard, ht]
  have ht_pos : 0 < t := by
    have hq_pos : 0 < q - 1 := Nat.sub_pos_of_lt (Fact.out : q.Prime).one_lt
    by_contra ht0
    have : t = 0 := by omega
    rw [this, mul_zero] at ht
    omega
  have hord_pow : orderOf (g ^ t) = 2 * 2 ^ m := by
    rw [orderOf_pow' g ht_pos.ne', hord_g, Nat.gcd_eq_right (dvd_mul_left t _),
      Nat.mul_div_cancel _ ht_pos]
  refine ⟨((g ^ t : (ZMod q)ˣ) : ZMod q), ?_, ?_⟩
  · rw [IsPrimitiveRoot.iff_orderOf, orderOf_units, hord_pow]
  · exact negacyclicCRT_pow_eq_neg_one (by rwa [IsPrimitiveRoot.iff_orderOf, orderOf_units])

private theorem sum_coeffs_negacyclicMonomial_pow {R : Type*} [CommRing R] {d : ℕ} [NeZero d]
    (r : R) (hr : r ^ d = -1) (e : ℕ) :
    ∑ i : Fin d, (negacyclicMonomial (R := R) (d := d) e).coeffs i * r ^ i.val = r ^ e := by
  let j₀ : Fin d := ⟨e % d, Nat.mod_lt e (NeZero.pos d)⟩
  rw [Finset.sum_eq_single j₀]
  · simp only [coeffs_negacyclicMonomial, j₀, ↓reduceIte]
    conv_rhs => rw [← Nat.div_add_mod e d, pow_add, pow_mul, hr]
  · intro i _ hi
    have hne : e % d ≠ i.val := fun h => hi (Fin.ext h.symm)
    simp [coeffs_negacyclicMonomial, hne]
  · intro hj
    exact absurd (Finset.mem_univ j₀) hj

/-- Single-point evaluation `a ↦ ∑ i, a.coeffs i * r ^ i` as a ring homomorphism from
`Negacyclic R d` to `R` whenever `r ^ d = -1`. -/
@[expose] def negacyclicEvalAt {R : Type*} [CommRing R] {d : ℕ} [NeZero d]
    (r : R) (hr : r ^ d = -1) : Negacyclic R d →+* R where
  toFun a := ∑ i : Fin d, a.coeffs i * r ^ i.val
  map_one' := by
    rw [Finset.sum_eq_single ⟨0, NeZero.pos d⟩]
    · simp [Negacyclic.coeffs_one]
    · intro i _ hi
      have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [Negacyclic.coeffs_one, hne]
    · intro h0
      exact absurd (Finset.mem_univ _) h0
  map_mul' a b := by
    let F : Negacyclic R d →+ R :=
      ⟨⟨fun x => ∑ i : Fin d, x.coeffs i * r ^ i.val, by simp⟩,
       fun x y => by
         simp only [Negacyclic.coeffs_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]⟩
    have hsmul : ∀ (c : R) (x : Negacyclic R d), F (c • x) = c * F x := fun c x => by
      simp only [F, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Negacyclic.coeffs_smul, Pi.smul_apply,
        smul_eq_mul, Finset.mul_sum, mul_assoc]
    change F (a * b) = F a * F b
    conv_lhs =>
      rw [eq_sum_coeffs_smul_negacyclicMonomial a, eq_sum_coeffs_smul_negacyclicMonomial b]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      ← negacyclicMonomial_add, map_sum, hsmul, F, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      sum_coeffs_negacyclicMonomial_pow r hr, pow_add]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  map_zero' := by simp
  map_add' a b := by
    simp only [Negacyclic.coeffs_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- The negacyclic CRT / NTT evaluation ring homomorphism `Negacyclic R d →+* (Fin d → R)` sending
`a` to `j ↦ ∑ i, a.coeffs i * (ζ ^ (2 * j + 1)) ^ i` whenever `ζ ^ d = -1`. -/
@[expose] def negacyclicEval {R : Type*} [CommRing R] {d : ℕ} [NeZero d]
    (ζ : R) (hζ : ζ ^ d = -1) : Negacyclic R d →+* (Fin d → R) :=
  RingHom.pi fun j => negacyclicEvalAt (ζ ^ (2 * j.val + 1)) (by
    rw [← pow_mul, mul_comm, pow_mul, hζ, (odd_two_mul_add_one j.val).neg_one_pow])

@[simp] theorem negacyclicEval_apply {R : Type*} [CommRing R] {d : ℕ} [NeZero d]
    (ζ : R) (hζ : ζ ^ d = -1) (a : Negacyclic R d) (j : Fin d) :
    negacyclicEval ζ hζ a j = ∑ i : Fin d, a.coeffs i * (ζ ^ (2 * j.val + 1)) ^ i.val := rfl

private theorem negacyclicEval_smul {R : Type*} [CommRing R] {d : ℕ} [NeZero d]
    (ζ : R) (hζ : ζ ^ d = -1) (c : R) (a : Negacyclic R d) :
    negacyclicEval ζ hζ (c • a) = c • negacyclicEval ζ hζ a := by
  ext j
  simp only [negacyclicEval_apply, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

private theorem negacyclicEval_monomial {R : Type*} [CommRing R] {d : ℕ} [NeZero d]
    (ζ : R) (hζ : ζ ^ d = -1) (e : ℕ) (j : Fin d) :
    negacyclicEval ζ hζ (negacyclicMonomial e) j = (ζ ^ (2 * j.val + 1)) ^ e :=
  sum_coeffs_negacyclicMonomial_pow (ζ ^ (2 * j.val + 1))
    (by rw [← pow_mul, mul_comm, pow_mul, hζ, (odd_two_mul_add_one j.val).neg_one_pow]) e

/-- Twisted-DFT form of `negacyclicEval`: `negacyclicEval` equals `Cslib.dft (ζ ^ 2)` applied to
the `ζ`-twisted coefficient vector `i ↦ a.coeffs i * ζ ^ i`. -/
theorem negacyclicEval_eq_dft {R : Type*} [CommRing R] {d : ℕ} [NeZero d]
    (ζ : R) (hζ : ζ ^ d = -1) (a : Negacyclic R d) :
    negacyclicEval ζ hζ a = Cslib.dft (ζ ^ 2) (fun i => a.coeffs i * ζ ^ i.val) := by
  ext j
  simp only [negacyclicEval_apply, Cslib.dft]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, ← pow_mul, ← pow_mul, ← pow_add]
  congr 2
  ring

/-- If `ζ ^ (2 ^ m) = -1` in a commutative ring, then `ζ ^ 2` is a principal `(2 ^ m)`-th root of
unity. -/
theorem isPrincipalRoot_sq_two_pow {R : Type*} [CommRing R] {m : ℕ} {ζ : R}
    (hζ : ζ ^ (2 ^ m) = -1) : IsPrincipalRoot (ζ ^ 2) (2 ^ m) := by
  cases m with
  | zero =>
    refine ⟨?_, fun l hl hlt => by omega⟩
    simp only [pow_zero, pow_one] at hζ ⊢
    rw [sq, hζ, neg_one_mul, neg_neg]
  | succ m' =>
    have hsq : (ζ ^ 2) ^ (2 ^ m') = -1 := by
      rw [← pow_mul, ← pow_succ']
      exact hζ
    exact IsPrincipalRoot.of_pow_two_pow_eq_neg_one hsq

private theorem negacyclicCRT_root_ne_zero {m q : ℕ} [Fact q.Prime] {ζ : ZMod q}
    (hζ : ζ ^ (2 ^ m) = -1) : ζ ≠ 0 := fun h0 => by
  rw [h0, zero_pow (pow_ne_zero m two_ne_zero)] at hζ
  exact neg_ne_zero.mpr one_ne_zero hζ.symm

/-- Explicit twisted inverse NTT recovering a polynomial in `Negacyclic (ZMod q) (2 ^ m)` from its
CRT slot evaluations using `Cslib.dft (ζ ^ 2)`. -/
@[expose] def negacyclicInvEval {m q : ℕ} (ζ : ZMod q)
    (y : Fin (2 ^ m) → ZMod q) : Negacyclic (ZMod q) (2 ^ m) :=
  Negacyclic.ofCoeffs fun i => ((2 ^ m : ZMod q)⁻¹ * (ζ⁻¹) ^ i.val) * Cslib.dft (ζ ^ 2) y (-i)

theorem negacyclicInvEval_negacyclicEval {m q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) {ζ : ZMod q}
    (hζ : ζ ^ (2 ^ m) = -1) (a : Negacyclic (ZMod q) (2 ^ m)) :
    negacyclicInvEval ζ (negacyclicEval ζ hζ a) = a := by
  have hprinc := isPrincipalRoot_sq_two_pow hζ
  have hd_ne : (2 ^ m : ZMod q) ≠ 0 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using two_pow_ne_zero_of_ne_two hq2 m
  have hζ_ne := negacyclicCRT_root_ne_zero hζ
  ext i
  simp only [negacyclicInvEval, Negacyclic.coeffs_ofCoeffs, negacyclicEval_eq_dft,
    Cslib.dft_dft_neg hprinc, Nat.cast_pow, Nat.cast_ofNat]
  have hpow_ne : ζ ^ i.val ≠ 0 := pow_ne_zero i.val hζ_ne
  rw [inv_pow]
  field_simp [hd_ne, hpow_ne]

theorem negacyclicEval_negacyclicInvEval {m q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) {ζ : ZMod q}
    (hζ : ζ ^ (2 ^ m) = -1) (y : Fin (2 ^ m) → ZMod q) :
    negacyclicEval ζ hζ (negacyclicInvEval ζ y) = y := by
  have hinj := Function.LeftInverse.injective (negacyclicInvEval_negacyclicEval hq2 hζ)
  have hcard : Fintype.card (Negacyclic (ZMod q) (2 ^ m)) = Fintype.card (Fin (2 ^ m) → ZMod q) :=
    Fintype.card_congr Negacyclic.coeffsEquiv
  obtain ⟨a, rfl⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩).2 y
  rw [negacyclicInvEval_negacyclicEval hq2 hζ a]

private theorem ne_two_of_isPrimitiveRoot {m q : ℕ} [Fact q.Prime] {ζ : ZMod q}
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) : q ≠ 2 := by
  intro hq2
  have hne1 : ζ ^ (2 ^ m) ≠ 1 :=
    hprim.pow_ne_one_of_pos_of_lt (pow_ne_zero m two_ne_zero) (by
      have := Nat.two_pow_pos m
      omega)
  have hneg : ζ ^ (2 ^ m) = -1 := negacyclicCRT_pow_eq_neg_one hprim
  subst hq2
  exact hne1 (hneg.trans (neg_eq_iff_add_eq_zero.mpr (by
    rw [one_add_one_eq_two]
    exact ZMod.natCast_self 2)))

/-- **Negacyclic CRT / NTT ring isomorphism**: for prime `q` and a primitive `2 * 2^m`-th root
`ζ : ZMod q`, evaluation at `{ζ ^ (2 * j + 1) | j < 2^m}` is a computable ring isomorphism
`Negacyclic (ZMod q) (2 ^ m) ≃+* (Fin (2 ^ m) → ZMod q)`. -/
def negacyclicCRTEquiv {m q : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) :
    Negacyclic (ZMod q) (2 ^ m) ≃+* (Fin (2 ^ m) → ZMod q) where
  toFun := negacyclicEval ζ (negacyclicCRT_pow_eq_neg_one hprim)
  invFun := negacyclicInvEval ζ
  left_inv := negacyclicInvEval_negacyclicEval (ne_two_of_isPrimitiveRoot hprim)
    (negacyclicCRT_pow_eq_neg_one hprim)
  right_inv := negacyclicEval_negacyclicInvEval (ne_two_of_isPrimitiveRoot hprim)
    (negacyclicCRT_pow_eq_neg_one hprim)
  map_mul' := map_mul _
  map_add' := map_add _

@[simp] theorem negacyclicCRTEquiv_apply {m q : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (a : Negacyclic (ZMod q) (2 ^ m)) (j : Fin (2 ^ m)) :
    negacyclicCRTEquiv ζ hprim a j =
      ∑ i : Fin (2 ^ m), a.coeffs i * (ζ ^ (2 * j.val + 1)) ^ i.val := by
  unfold negacyclicCRTEquiv
  rfl

@[simp] theorem negacyclicCRTEquiv_symm_apply {m q : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (y : Fin (2 ^ m) → ZMod q) :
    (negacyclicCRTEquiv ζ hprim).symm y = negacyclicInvEval ζ y := by
  unfold negacyclicCRTEquiv
  rfl

theorem negacyclicCRTEquiv_smul {m q : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (c : ZMod q) (a : Negacyclic (ZMod q) (2 ^ m)) :
    negacyclicCRTEquiv ζ hprim (c • a) = c • negacyclicCRTEquiv ζ hprim a :=
  negacyclicEval_smul ζ (negacyclicCRT_pow_eq_neg_one hprim) c a

/-! ### Transitive Galois Permutation on CRT Slots -/

/-- The CRT slot index `j' : Fin d` such that `2 * j' + 1 ≡ (2 * j + 1) * k (mod 2 * d)`. -/
@[expose] def slotPerm (d k : ℕ) (j : Fin d) : Fin d :=
  ⟨(((2 * j.val + 1) * k) % (2 * d)) / 2, by
    have hlt : ((2 * j.val + 1) * k) % (2 * d) < 2 * d := by
      have hj := j.isLt
      exact Nat.mod_lt _ (by omega)
    omega⟩

private theorem two_mul_slotPerm_add_one (d k : ℕ) (hk : Odd k) (j : Fin d) :
    2 * (slotPerm d k j).val + 1 = ((2 * j.val + 1) * k) % (2 * d) := by
  have hodd : Odd ((2 * j.val + 1) * k) := (odd_two_mul_add_one j.val).mul hk
  have hmod2 : (((2 * j.val + 1) * k) % (2 * d)) % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 d)]
    exact Nat.odd_iff.mp hodd
  have hdiv := Nat.div_add_mod (((2 * j.val + 1) * k) % (2 * d)) 2
  change 2 * ((((2 * j.val + 1) * k) % (2 * d)) / 2) + 1 = _
  omega

/-- **Galois CRT slot permutation**: evaluating `τ_k(a)` at CRT slot `j` equals evaluating `a` at
slot `slotPerm d k j`. -/
theorem galoisAutomorph_crt_permute {R : Type*} [CommRing R] {d : ℕ} [NeZero d]
    (ζ : R) (hζ : ζ ^ d = -1) (k : ℕ) (hk : Odd k) (a : Negacyclic R d) (j : Fin d) :
    negacyclicEval ζ hζ (galoisAutomorph k hk a) j =
      negacyclicEval ζ hζ a (slotPerm d k j) := by
  have h2d : ζ ^ (2 * d) = 1 := by
    rw [mul_comm, pow_mul, hζ]
    ring
  have hroot : (ζ ^ (2 * j.val + 1)) ^ k = ζ ^ (2 * (slotPerm d k j).val + 1) := by
    rw [← pow_mul, two_mul_slotPerm_add_one d k hk j]
    conv_lhs =>
      rw [← Nat.div_add_mod ((2 * j.val + 1) * k) (2 * d), pow_add, pow_mul, h2d, one_pow,
        one_mul]
  rw [galoisAutomorph_apply, map_sum, Finset.sum_apply, negacyclicEval_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [negacyclicEval_smul, Pi.smul_apply, smul_eq_mul, negacyclicEval_monomial, mul_comm i.val k,
    pow_mul, hroot]

theorem negacyclicCRTEquiv_galoisAutomorph {m q : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (k : ℕ) (hk : Odd k) (a : Negacyclic (ZMod q) (2 ^ m)) (j : Fin (2 ^ m)) :
    negacyclicCRTEquiv ζ hprim (galoisAutomorph k hk a) j =
      negacyclicCRTEquiv ζ hprim a (slotPerm (2 ^ m) k j) :=
  galoisAutomorph_crt_permute ζ (negacyclicCRT_pow_eq_neg_one hprim) k hk a j

private theorem neZero_two_mul_two_pow (m : ℕ) : NeZero (2 * 2 ^ m) :=
  ⟨Nat.mul_ne_zero two_ne_zero (pow_ne_zero m two_ne_zero)⟩

private theorem coprime_two_mul_two_pow {m k : ℕ} (hk : Odd k) : Nat.Coprime k (2 * 2 ^ m) := by
  rw [← pow_succ']
  exact (Nat.coprime_two_right.mpr hk).pow_right (m + 1)

/-- **Transitivity of Galois action on CRT slots**: for `d = 2 ^ m`, any slot `i` can be mapped
to any slot `j` by `slotPerm d k` for some odd `k < 2 * d`. -/
theorem galois_transitive_on_slots (m : ℕ) :
    ∀ i j : Fin (2 ^ m), ∃ (k : ℕ) (_hk : Odd k), k < 2 * 2 ^ m ∧ slotPerm (2 ^ m) k i = j := by
  intro i j
  have : NeZero (2 * 2 ^ m) := neZero_two_mul_two_pow m
  have hcop_i : Nat.Coprime (2 * i.val + 1) (2 * 2 ^ m) :=
    coprime_two_mul_two_pow (odd_two_mul_add_one i.val)
  have hcop_j : Nat.Coprime (2 * j.val + 1) (2 * 2 ^ m) :=
    coprime_two_mul_two_pow (odd_two_mul_add_one j.val)
  let ui : (ZMod (2 * 2 ^ m))ˣ := ZMod.unitOfCoprime (2 * i.val + 1) hcop_i
  let uj : (ZMod (2 * 2 ^ m))ˣ := ZMod.unitOfCoprime (2 * j.val + 1) hcop_j
  let u : (ZMod (2 * 2 ^ m))ˣ := ui⁻¹ * uj
  let k : ℕ := (u : ZMod (2 * 2 ^ m)).val
  have hk_odd : Odd k := Nat.coprime_two_right.mp
    (Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 _) (ZMod.val_coe_unit_coprime u))
  refine ⟨k, hk_odd, ZMod.val_lt _, ?_⟩
  have hprod_zmod :
      (((2 * i.val + 1) * k : ℕ) : ZMod (2 * 2 ^ m)) = ((2 * j.val + 1 : ℕ) : ZMod _) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime (2 * i.val + 1) hcop_i,
      ← Units.val_mul]
    have hmul : ui * u = uj := by simp [u]
    change Units.val (ui * u) = _
    rw [hmul]
    exact ZMod.coe_unitOfCoprime (2 * j.val + 1) hcop_j
  have hval := congrArg ZMod.val hprod_zmod
  have hjlt : 2 * j.val + 1 < 2 * 2 ^ m := by
    have hj := j.isLt
    omega
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hjlt] at hval
  ext
  change (((2 * i.val + 1) * k) % (2 * 2 ^ m)) / 2 = j.val
  rw [hval]
  omega

private def galoisInvExp (m k : ℕ) (hk : Odd k) : ℕ :=
  have : NeZero (2 * 2 ^ m) := neZero_two_mul_two_pow m
  (((ZMod.unitOfCoprime k (coprime_two_mul_two_pow hk))⁻¹ :
    (ZMod (2 * 2 ^ m))ˣ) : ZMod (2 * 2 ^ m)).val

private theorem galoisInvExp_odd (m k : ℕ) (hk : Odd k) : Odd (galoisInvExp m k hk) := by
  have : NeZero (2 * 2 ^ m) := neZero_two_mul_two_pow m
  exact Nat.coprime_two_right.mp (Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 _)
    (ZMod.val_coe_unit_coprime (ZMod.unitOfCoprime k (coprime_two_mul_two_pow hk))⁻¹))

private theorem galoisInvExp_mul_mod (m k : ℕ) (hk : Odd k) :
    (galoisInvExp m k hk * k) % (2 * 2 ^ m) = 1 % (2 * 2 ^ m) := by
  have : NeZero (2 * 2 ^ m) := neZero_two_mul_two_pow m
  have h1 : ((galoisInvExp m k hk * k : ℕ) : ZMod (2 * 2 ^ m)) = ((1 : ℕ) : ZMod (2 * 2 ^ m)) := by
    rw [Nat.cast_mul, galoisInvExp, ZMod.natCast_zmod_val,
      ← ZMod.coe_unitOfCoprime k (coprime_two_mul_two_pow hk), ← Units.val_mul, inv_mul_cancel,
      Units.val_one, Nat.cast_one]
  simpa only [ZMod.val_natCast] using congrArg ZMod.val h1

/-- For `d = 2 ^ m` and odd `k`, `galoisAutomorph` is a ring equivalence on
`Negacyclic R (2 ^ m)`. -/
def galoisRingEquiv {R : Type*} [CommRing R] (m : ℕ) (k : ℕ) (hk : Odd k) :
    Negacyclic R (2 ^ m) ≃+* Negacyclic R (2 ^ m) where
  toFun := galoisAutomorph k hk
  invFun := galoisAutomorph (galoisInvExp m k hk) (galoisInvExp_odd m k hk)
  left_inv p := by
    rw [galoisAutomorph_comp, galoisAutomorph_congr _ odd_one (galoisInvExp_mul_mod m k hk),
      galoisAutomorph_one]
  right_inv p := by
    have hcomm : (k * galoisInvExp m k hk) % (2 * 2 ^ m) = 1 % (2 * 2 ^ m) := by
      rw [mul_comm]
      exact galoisInvExp_mul_mod m k hk
    rw [galoisAutomorph_comp, galoisAutomorph_congr _ odd_one hcomm, galoisAutomorph_one]
  map_mul' := map_mul _
  map_add' := map_add _

@[simp] theorem galoisRingEquiv_apply {R : Type*} [CommRing R] (m : ℕ) (k : ℕ) (hk : Odd k)
    (p : Negacyclic R (2 ^ m)) :
    galoisRingEquiv m k hk p = galoisAutomorph k hk p := by
  unfold galoisRingEquiv
  rfl

theorem galoisAutomorph_bijective {R : Type*} [CommRing R] (m : ℕ) (k : ℕ) (hk : Odd k) :
    Function.Bijective (galoisAutomorph (R := R) (d := 2 ^ m) k hk) := by
  simpa only [← funext (galoisRingEquiv_apply m k hk)] using
    (galoisRingEquiv (R := R) m k hk).bijective

end Cslib.Crypto.RLWE
