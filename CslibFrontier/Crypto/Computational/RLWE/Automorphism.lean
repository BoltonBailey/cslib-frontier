/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.Negacyclic.Map
public import CslibFrontier.Foundations.Algebra.Negacyclic.Monomial
public import CslibFrontier.Crypto.Computational.SIS.Polynomial
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Foundations.Data.ZMod.NatCast
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Galois Automorphisms and Trace Identities over `Negacyclic R d`

Formalizes the negacyclic polynomial-ring automorphisms and Galois trace identities shared by
RLWE-based homomorphic encryption (BGV, BFV, CKKS) and ring-packing single-server PIR:

1. **Coefficient ring maps and negacyclic monomials** (`Cslib.Negacyclic.mapPoly` and
   `Cslib.Negacyclic.castPoly` re-exported from `CslibFrontier.Foundations.Algebra.Negacyclic.Map`,
   and `Cslib.Negacyclic.negacyclicMonomial` / `Cslib.Negacyclic.negacyclicX` imported from
   `CslibFrontier.Foundations.Algebra.Negacyclic.Monomial`): computable polynomial-ring
   homomorphisms induced by coefficient maps and negacyclic powers `X^e mod (X^d + 1)`.
2. **Galois automorphisms** (`galoisAutomorph`): for any odd `k : ℕ`, the computable ring
   endomorphism `τ_k : Negacyclic R d →+* Negacyclic R d` sending `X ↦ X^k`, matching
   `AdjoinRoot.lift` along `Cslib.Crypto.negacyclicEquiv` (`negacyclicEquiv_galoisAutomorph`),
   satisfying composition (`galoisAutomorph_comp`) and—whenever `Nat.Coprime k d`—the exact
   signed-permutation coefficient formula (`coeffs_galoisAutomorph`) and `ℓ_∞` bound preservation
   (`abs_galoisAutomorph_le`).
3. **Power-of-two unit group and Galois trace**: for `d = 2 ^ m` (`1 ≤ m`), the explicit
   decomposition `Fin (d / 2) × Fin 2 ≃ (ZMod (2 * d))ˣ` via `⟨5⟩ × ⟨-1⟩`
   (`zmodTwoMulPowUnitsEquiv`, `zmod_twoMulPow_units_gen`), single-step half-trace cancellation
   (`halfTrace_cancel`, `halfTrace_cancel_of_support`), the full Galois trace identity
   `∑_{k odd < 2d} τ_k(p) = (d : R) • algebraMap R _ (p.coeffs 0)`
   (`sum_galoisAutomorph_eq_const`) over arbitrary commutative rings `R`, and its `⟨5⟩ × ⟨-1⟩`
   factored form (`sum_galoisAutomorph_five_neg_eq_const`).

## Scope

This module provides algebraic and deterministic `ℓ_∞`-norm building blocks over `Negacyclic R d`;
no primary-source theorem/section locators or `register_result` entries are claimed, and RLWE
encryption security (IND-CPA / Module-LWE reductions) belongs to scheme modules built on top of
this API.

## Main definitions

* `Cslib.Crypto.RLWE.galoisAutomorph`: computable Galois ring endomorphism `τ_k` for odd `k`.
* `Cslib.Crypto.RLWE.zmodTwoMulPowUnitsEquiv`: explicit equivalence
  `Fin (2 ^ m / 2) × Fin 2 ≃ (ZMod (2 * 2 ^ m))ˣ` for `1 ≤ m`.

## Main results

* `Cslib.Crypto.RLWE.castPoly_smul_self`: reduction modulo `q` annihilates `q`-multiples.
* `Cslib.Crypto.RLWE.galoisAutomorph_comp`, `Cslib.Crypto.RLWE.negacyclicEquiv_galoisAutomorph`:
  composition of `τ_k` and agreement with `AdjoinRoot.lift` along `Cslib.Crypto.negacyclicEquiv`.
* `Cslib.Crypto.RLWE.coeffs_galoisAutomorph`, `Cslib.Crypto.RLWE.mapPoly_galoisAutomorph`,
  `Cslib.Crypto.RLWE.coeffs_zero_galoisAutomorph_conj_mul`,
  `Cslib.Crypto.RLWE.abs_galoisAutomorph_le`: signed-permutation coefficient action, coefficient
  ring-map commutation, constant-coefficient inner-product identity for `τ_{2d - 1}`, and `ℓ_∞`
  bound preservation (`≤ B`) when `Nat.Coprime k d`.
* `Cslib.Crypto.RLWE.odd_powMod_five`, `Cslib.Crypto.RLWE.galoisAutomorph_powMod_five`: oddness
  and `galoisAutomorph` invariance of `Nat.powMod 5 e (2 * 2 ^ m)` on `Negacyclic R (2 ^ m)`.
* `Cslib.Crypto.RLWE.zmod_twoMulPow_units_gen`, `Cslib.Crypto.RLWE.zmod_five_pow_halfDim_eq_one`,
  `Cslib.Crypto.RLWE.fin_eq_of_two_mul_add_one_zmod`: unique `5^e * (-1)^s` decomposition modulo
  `2 * d`, order-dividing identity `5 ^ (2 ^ m / 2) = 1`, and injectivity of `j ↦ 2 * j + 1` in
  `ZMod (2 * d)`.
* `Cslib.Crypto.RLWE.halfTrace_cancel`, `Cslib.Crypto.RLWE.halfTrace_cancel_of_support`:
  single-step half-trace coefficient doubling and annihilation.
* `Cslib.Crypto.RLWE.sum_galoisAutomorph_eq_const`,
  `Cslib.Crypto.RLWE.sum_galoisAutomorph_five_neg_eq_const`: full Galois trace over arbitrary
  commutative rings `R` and its `⟨5⟩ × ⟨-1⟩` factorization.

## References

Background references for cyclotomic/negacyclic RLWE automorphisms and trace packing (primary PDFs
were not locally inspected for internal theorem/section locators):

* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], EUROCRYPT 2012.
* [H. Chen, W. Dai, M. Kim, and Y. Song, *Efficient Homomorphic Conversion Between (Ring) LWE
  Ciphertexts*][ChenDaiKimSong2021], ACNS 2021.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Cslib.Negacyclic

/-! ### Coefficient Ring Maps -/

export Cslib.Negacyclic (mapPoly coeffs_mapPoly castPoly mapPoly_smul)

/-- Multiplying an integer negacyclic polynomial by `q` vanishes modulo `q`. -/
theorem castPoly_smul_self {d q : ℕ} (p : Negacyclic ℤ d) :
    castPoly (q := q) ((q : ℤ) • p) = 0 := by
  rw [castPoly, mapPoly_smul]
  simp

/-! ### Galois Automorphisms on `Negacyclic R d` -/

private def galoisAutomorphAddMonoidHom {R : Type*} [CommRing R] {d : ℕ} (k : ℕ) :
    Negacyclic R d →ₗ[R] Negacyclic R d where
  toFun p := Negacyclic.ofCoeffs fun i =>
    ∑ j : Fin d, p.coeffs j * (negacyclicMonomial (R := R) (d := d) (j.val * k)).coeffs i
  map_add' p q := by
    ext i
    simp only [Negacyclic.coeffs_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r p := by
    ext i
    simp only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
      Finset.mul_sum]

private theorem galoisAutomorphAddMonoidHom_apply {R : Type*} [CommRing R] {d : ℕ}
    (k : ℕ) (p : Negacyclic R d) :
    galoisAutomorphAddMonoidHom k p = ∑ j : Fin d, p.coeffs j • negacyclicMonomial (j.val * k) := by
  ext i
  simp [galoisAutomorphAddMonoidHom]

private theorem galoisAutomorphAddMonoidHom_monomial {R : Type*} [CommRing R] {d : ℕ}
    (k : ℕ) (hk : Odd k) (e : ℕ) :
    galoisAutomorphAddMonoidHom k (negacyclicMonomial (R := R) (d := d) e) =
      negacyclicMonomial (e * k) := by
  by_cases hd : d = 0
  · subst hd
    ext i
    exact i.elim0
  have hpos : 0 < d := Nat.pos_of_ne_zero hd
  let j₀ : Fin d := ⟨e % d, Nat.mod_lt e hpos⟩
  rw [galoisAutomorphAddMonoidHom_apply, Finset.sum_eq_single j₀]
  · simp only [coeffs_negacyclicMonomial, j₀, ↓reduceIte]
    have he : e * k = d * (k * (e / d)) + e % d * k := by
      calc e * k = (d * (e / d) + e % d) * k := by rw [Nat.div_add_mod]
        _ = d * (k * (e / d)) + e % d * k := by ring
    have hneg : ((-1 : R) ^ (e / d)) • (1 : Negacyclic R d) =
        (-1 : Negacyclic R d) ^ (e / d) := by
      rw [← Algebra.algebraMap_eq_smul_one, map_pow, map_neg, map_one]
    rw [he, negacyclicMonomial_eq_pow, negacyclicMonomial_eq_pow, pow_add,
      pow_mul (negacyclicX (R := R) (d := d)) d, negacyclicX_pow_d,
      pow_mul (-1 : Negacyclic R d) k, hk.neg_one_pow, ← hneg, smul_mul_assoc, one_mul]
  · intro j _ hj
    have hne : e % d ≠ j.val := fun h => hj (Fin.ext h.symm)
    simp [coeffs_negacyclicMonomial, hne]
  · intro hj
    exact absurd (Finset.mem_univ j₀) hj

/-- For any odd `k : ℕ`, the Galois ring endomorphism `τ_k : Negacyclic R d →+* Negacyclic R d`
induced by `X ↦ X^k` on `R[X] / (X^d + 1)`. When `Nat.Coprime k d` (in particular whenever
`d = 2^m`), `τ_k` is a ring automorphism and preserves `ℓ_∞` coefficient bounds on `ℤ`. -/
@[expose] def galoisAutomorph {R : Type*} [CommRing R] {d : ℕ}
    (k : ℕ) (hk : Odd k) : Negacyclic R d →+* Negacyclic R d where
  toFun p := Negacyclic.ofCoeffs fun i =>
    ∑ j : Fin d, p.coeffs j * (negacyclicMonomial (R := R) (d := d) (j.val * k)).coeffs i
  map_one' := by
    change galoisAutomorphAddMonoidHom k (1 : Negacyclic R d) = 1
    rw [← negacyclicMonomial_zero, galoisAutomorphAddMonoidHom_monomial k hk, zero_mul,
      negacyclicMonomial_zero]
  map_mul' p q := by
    let F := galoisAutomorphAddMonoidHom (R := R) (d := d) k
    change F (p * q) = F p * F q
    calc F (p * q)
        = F (∑ j : Fin d, q.coeffs j • ∑ i : Fin d,
            p.coeffs i • negacyclicMonomial (i.val + j.val)) := by
          congr 1
          conv_lhs =>
            rw [eq_sum_coeffs_smul_negacyclicMonomial p,
              eq_sum_coeffs_smul_negacyclicMonomial q]
          simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
            ← negacyclicMonomial_add]
      _ = ∑ j : Fin d, q.coeffs j • ∑ i : Fin d,
            p.coeffs i • (negacyclicMonomial (i.val * k) * negacyclicMonomial (j.val * k)) := by
          simp only [map_sum, map_smul, F, galoisAutomorphAddMonoidHom_monomial k hk]
          simp only [add_mul, negacyclicMonomial_add]
      _ = F p * F q := by
          rw [galoisAutomorphAddMonoidHom_apply k p, galoisAutomorphAddMonoidHom_apply k q]
          simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  map_zero' := by
    ext i
    simp
  map_add' p q := by
    ext i
    simp only [Negacyclic.coeffs_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem galoisAutomorph_apply {R : Type*} [CommRing R] {d : ℕ}
    (k : ℕ) (hk : Odd k) (p : Negacyclic R d) :
    galoisAutomorph k hk p = ∑ j : Fin d, p.coeffs j • negacyclicMonomial (j.val * k) :=
  galoisAutomorphAddMonoidHom_apply k p

@[simp] theorem galoisAutomorph_monomial {R : Type*} [CommRing R] {d : ℕ}
    (k : ℕ) (hk : Odd k) (e : ℕ) :
    galoisAutomorph k hk (negacyclicMonomial (R := R) (d := d) e) =
      negacyclicMonomial (e * k) :=
  galoisAutomorphAddMonoidHom_monomial k hk e

@[simp] theorem galoisAutomorph_X {R : Type*} [CommRing R] {d : ℕ}
    (k : ℕ) (hk : Odd k) :
    galoisAutomorph k hk (negacyclicX (R := R) (d := d)) = negacyclicX ^ k := by
  conv_lhs => rw [negacyclicX]
  rw [galoisAutomorph_monomial, one_mul, negacyclicMonomial_eq_pow]

theorem galoisAutomorph_smul {R : Type*} [CommRing R] {d : ℕ}
    (k : ℕ) (hk : Odd k) (r : R) (p : Negacyclic R d) :
    galoisAutomorph k hk (r • p) = r • galoisAutomorph k hk p :=
  (galoisAutomorphAddMonoidHom (R := R) (d := d) k).map_smul r p

@[simp] theorem galoisAutomorph_algebraMap {R : Type*} [CommRing R] {d : ℕ}
    (k : ℕ) (hk : Odd k) (r : R) :
    galoisAutomorph k hk (algebraMap R (Negacyclic R d) r) =
      algebraMap R (Negacyclic R d) r := by
  rw [Algebra.algebraMap_eq_smul_one, galoisAutomorph_smul, map_one]

/-- Composition of Galois automorphisms: `τ_{k₁} (τ_{k₂} p) = τ_{k₁ * k₂} p`. -/
theorem galoisAutomorph_comp {R : Type*} [CommRing R] {d : ℕ}
    {k₁ k₂ : ℕ} (hk₁ : Odd k₁) (hk₂ : Odd k₂) (p : Negacyclic R d) :
    galoisAutomorph k₁ hk₁ (galoisAutomorph k₂ hk₂ p) =
      galoisAutomorph (k₁ * k₂) (hk₁.mul hk₂) p := by
  rw [galoisAutomorph_apply k₂ hk₂, map_sum, galoisAutomorph_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [galoisAutomorph_smul, galoisAutomorph_monomial, mul_assoc, mul_comm k₂ k₁]

/-- `galoisAutomorph` depends on `k` only modulo `2 * d`. -/
theorem galoisAutomorph_congr {R : Type*} [CommRing R] {d : ℕ}
    {k₁ k₂ : ℕ} (hk₁ : Odd k₁) (hk₂ : Odd k₂) (hmod : k₁ % (2 * d) = k₂ % (2 * d))
    (p : Negacyclic R d) :
    galoisAutomorph k₁ hk₁ p = galoisAutomorph k₂ hk₂ p := by
  rw [galoisAutomorph_apply, galoisAutomorph_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [← negacyclicMonomial_mod_two_mul (j.val * k₁),
    ← negacyclicMonomial_mod_two_mul (j.val * k₂), Nat.mul_mod, Nat.mul_mod j.val k₂, hmod]

@[simp] theorem galoisAutomorph_one {R : Type*} [CommRing R] {d : ℕ}
    (p : Negacyclic R d) :
    galoisAutomorph 1 odd_one p = p := by
  conv_rhs => rw [eq_sum_coeffs_smul_negacyclicMonomial p]
  simp [galoisAutomorph_apply]

/-- Coefficient ring maps commute with `galoisAutomorph`. -/
theorem mapPoly_galoisAutomorph {R S : Type*} [CommRing R] [CommRing S] {d : ℕ}
    (f : R →+* S) (k : ℕ) (hk : Odd k) (p : Negacyclic R d) :
    mapPoly f (galoisAutomorph k hk p) = galoisAutomorph k hk (mapPoly f p) := by
  rw [galoisAutomorph_apply, map_sum, galoisAutomorph_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mapPoly_smul, mapPoly_negacyclicMonomial, coeffs_mapPoly]

/-- Under `Cslib.Crypto.negacyclicEquiv`, `negacyclicMonomial e` is `root(X^d + 1)^e`. -/
theorem negacyclicEquiv_negacyclicMonomial {R : Type*} [CommRing R] [Nontrivial R] {d : ℕ}
    (hd : d ≠ 0) (e : ℕ) :
    Cslib.Crypto.negacyclicEquiv hd (negacyclicMonomial (R := R) e) =
      AdjoinRoot.root ((Polynomial.X : Polynomial R) ^ d + 1) ^ e := by
  have hroot : AdjoinRoot.root ((Polynomial.X : Polynomial R) ^ d + 1) ^ d = -1 := by
    have h := AdjoinRoot.eval₂_root ((Polynomial.X : Polynomial R) ^ d + 1)
    simpa only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_one, add_eq_zero_iff_eq_neg] using h
  have hpos : 0 < d := Nat.pos_of_ne_zero hd
  rw [Cslib.Crypto.negacyclicEquiv_apply]
  let j₀ : Fin d := ⟨e % d, Nat.mod_lt e hpos⟩
  rw [Finset.sum_eq_single j₀]
  · simp only [coeffs_negacyclicMonomial, j₀, ↓reduceIte, map_pow, map_neg, map_one]
    conv_rhs => rw [← Nat.div_add_mod e d, pow_add, pow_mul, hroot]
  · intro j _ hj
    have hne : e % d ≠ j.val := fun h => hj (Fin.ext h.symm)
    simp [coeffs_negacyclicMonomial, hne]
  · intro hj
    exact absurd (Finset.mem_univ j₀) hj

/-- Bridge to Mathlib's `AdjoinRoot.lift`: across `Cslib.Crypto.negacyclicEquiv`,
`galoisAutomorph k hk` is the canonical quotient endomorphism `X ↦ X^k`. -/
theorem negacyclicEquiv_galoisAutomorph {R : Type*} [CommRing R] [Nontrivial R] {d : ℕ}
    (hd : d ≠ 0) (k : ℕ) (hk : Odd k) (p : Negacyclic R d) :
    Cslib.Crypto.negacyclicEquiv hd (galoisAutomorph k hk p) =
      AdjoinRoot.lift (algebraMap R (AdjoinRoot ((Polynomial.X : Polynomial R) ^ d + 1)))
        (AdjoinRoot.root ((Polynomial.X : Polynomial R) ^ d + 1) ^ k)
        (by
          have hroot : AdjoinRoot.root ((Polynomial.X : Polynomial R) ^ d + 1) ^ d = -1 := by
            have h := AdjoinRoot.eval₂_root ((Polynomial.X : Polynomial R) ^ d + 1)
            simpa only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
              Polynomial.eval₂_one, add_eq_zero_iff_eq_neg] using h
          simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
            Polynomial.eval₂_one]
          rw [← pow_mul, mul_comm, pow_mul, hroot, hk.neg_one_pow, neg_add_cancel])
        (Cslib.Crypto.negacyclicEquiv hd p) := by
  rw [galoisAutomorph_apply, map_sum, Cslib.Crypto.negacyclicEquiv_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, negacyclicEquiv_negacyclicMonomial, Algebra.smul_def, map_mul, map_pow,
    AdjoinRoot.lift_root, ← pow_mul, mul_comm k j.val]
  congr 1
  exact (AdjoinRoot.lift_of _).symm

/-- General coefficient formula for `galoisAutomorph` as a sum over preimages mod `d`. -/
theorem coeffs_galoisAutomorph_eq_sum {R : Type*} [CommRing R] {d : ℕ}
    (k : ℕ) (hk : Odd k) (p : Negacyclic R d) (i : Fin d) :
    (galoisAutomorph k hk p).coeffs i =
      ∑ j : Fin d,
        if (j.val * k) % d = i.val then (-1 : R) ^ (j.val * k / d) * p.coeffs j else 0 := by
  rw [galoisAutomorph_apply, Negacyclic.coeffs_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Negacyclic.coeffs_smul, Pi.smul_apply, coeffs_negacyclicMonomial, smul_eq_mul]
  split_ifs <;> ring

private theorem mod_mul_injective {d k : ℕ} (hd : d ≠ 0) (hcop : Nat.Coprime k d) :
    Function.Injective (fun j : Fin d =>
      (⟨(j.val * k) % d, Nat.mod_lt _ (Nat.pos_of_ne_zero hd)⟩ : Fin d)) := by
  intro j₁ j₂ h
  have hmod : j₁.val * k ≡ j₂.val * k [MOD d] := Fin.mk.inj h
  have hj : j₁.val ≡ j₂.val [MOD d] := Nat.ModEq.cancel_right_of_coprime hcop.symm hmod
  exact Fin.ext (by rwa [Nat.ModEq, Nat.mod_eq_of_lt j₁.isLt, Nat.mod_eq_of_lt j₂.isLt] at hj)

/-- Signed-permutation coefficient formula: when `Nat.Coprime k d`, `τ_k` moves coefficient `j`
to index `(j * k) % d` with sign `(-1)^(j * k / d)`. -/
theorem coeffs_galoisAutomorph {R : Type*} [CommRing R] {d : ℕ}
    {k : ℕ} (hk : Odd k) (hcop : Nat.Coprime k d) (p : Negacyclic R d) (j : Fin d) :
    (galoisAutomorph k hk p).coeffs
        ⟨(j.val * k) % d, Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩ =
      (-1 : R) ^ (j.val * k / d) * p.coeffs j := by
  have hd : d ≠ 0 := (lt_of_le_of_lt (Nat.zero_le _) j.isLt).ne'
  rw [coeffs_galoisAutomorph_eq_sum, Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'
    have hne : (j'.val * k) % d ≠ (j.val * k) % d := fun heq =>
      hj' (mod_mul_injective hd hcop (Fin.ext heq))
    simp [hne]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Every output coefficient of `τ_k p` (for `Nat.Coprime k d`) equals a signed input coefficient
`(-1)^(j * k / d) * p.coeffs j` for a unique `j : Fin d`. -/
theorem exists_coeffs_galoisAutomorph {R : Type*} [CommRing R] {d : ℕ}
    {k : ℕ} (hk : Odd k) (hcop : Nat.Coprime k d) (p : Negacyclic R d) (i : Fin d) :
    ∃ j : Fin d, (j.val * k) % d = i.val ∧
      (galoisAutomorph k hk p).coeffs i = (-1 : R) ^ (j.val * k / d) * p.coeffs j := by
  have hd : d ≠ 0 := (lt_of_le_of_lt (Nat.zero_le _) i.isLt).ne'
  have hbij := (Finite.injective_iff_bijective.mp (mod_mul_injective hd hcop)).2
  obtain ⟨j, hj⟩ := hbij i
  refine ⟨j, congrArg Fin.val hj, ?_⟩
  rw [← hj]
  exact coeffs_galoisAutomorph hk hcop p j

/-- Constant-coefficient inner-product identity for the conjugation automorphism `τ_{2d - 1}`
(`X ↦ X⁻¹` mod `X^d + 1`): the constant term of `τ_{2d - 1}(a) * b` equals the coefficientwise
dot product `∑ j, a.coeffs j * b.coeffs j`. -/
theorem coeffs_zero_galoisAutomorph_conj_mul {R : Type*} [CommRing R] {d : ℕ} [NeZero d]
    (a b : Negacyclic R d) :
    (galoisAutomorph (2 * d - 1) (Nat.odd_iff.mpr (by have := NeZero.pos d; omega)) a * b).coeffs
        0 =
      ∑ j : Fin d, a.coeffs j * b.coeffs j := by
  have hd : 0 < d := NeZero.pos d
  have hk : Odd (2 * d - 1) := Nat.odd_iff.mpr (by omega)
  have hcop : Nat.Coprime (2 * d - 1) d := by
    refine Nat.eq_one_of_dvd_one ?_
    have hsub := Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.gcd_dvd_right (2 * d - 1) d) 2)
      (Nat.gcd_dvd_left (2 * d - 1) d)
    rwa [show 2 * d - (2 * d - 1) = 1 by omega] at hsub
  simp only [Negacyclic.coeffs_mul, negacyclicMul, Matrix.mulVec, dotProduct, rotMatrix,
    Matrix.of_apply, Fin.val_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcj := coeffs_galoisAutomorph hk hcop a j
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst hj0
    simp only [Fin.val_zero, le_refl, ↓reduceDIte]
    simp only [Fin.val_zero, zero_mul, Nat.zero_mod, Nat.zero_div, pow_zero, one_mul] at hcj
    exact congrArg (· * b.coeffs 0) hcj
  · have hle : ¬ j.val ≤ 0 := by omega
    have hlt := j.isLt
    have hdiv_eq : j.val * (2 * d - 1) = d * (2 * j.val - 1) + (d - j.val) := by
      have hm : d * (2 * j.val) = d * (2 * j.val - 1) + d := by
        rw [← Nat.mul_succ]
        exact congrArg (d * ·) (by omega)
      calc j.val * (2 * d - 1) = j.val * (2 * d) - j.val := by rw [Nat.mul_sub, mul_one]
        _ = d * (2 * j.val) - j.val := by rw [show j.val * (2 * d) = d * (2 * j.val) by ring]
        _ = d * (2 * j.val - 1) + (d - j.val) := by omega
    have hmod : j.val * (2 * d - 1) % d = d - j.val := by
      rw [hdiv_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hq : j.val * (2 * d - 1) / d = 2 * j.val - 1 := by
      rw [hdiv_eq, Nat.mul_add_div hd, Nat.div_eq_of_lt (by omega), add_zero]
    have hidx : (⟨j.val * (2 * d - 1) % d, Nat.mod_lt _ hd⟩ : Fin d) =
        ⟨d + 0 - j.val, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hidx, hq, (Nat.odd_iff.mpr (by omega) : Odd (2 * j.val - 1)).neg_one_pow,
      neg_one_mul] at hcj
    simp only [hle, ↓reduceDIte, hcj, neg_neg]

/-- `ℓ_∞` bound preservation of Galois automorphisms: over `ℤ`, when `Nat.Coprime k d`, every
coefficient of `τ_k p` has absolute value bounded by the `ℓ_∞` bound of `p`. -/
theorem abs_galoisAutomorph_le {d : ℕ} {k : ℕ} (hk : Odd k)
    (hcop : Nat.Coprime k d) {p : Negacyclic ℤ d} {B : ℤ}
    (hp : ∀ j, |p.coeffs j| ≤ B) (i : Fin d) :
    |(galoisAutomorph k hk p).coeffs i| ≤ B := by
  obtain ⟨j, _, hj⟩ := exists_coeffs_galoisAutomorph hk hcop p i
  rw [hj, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact hp j

/-! ### `(ZMod (2 * 2^m))ˣ` Decomposition, Half-Trace, and Full Trace -/

private theorem two_mul_two_pow_eq (m : ℕ) : 2 * 2 ^ m = 2 ^ (m + 1) := by
  rw [pow_succ']

private theorem two_pow_div_two_eq {m : ℕ} (hm : 1 ≤ m) : 2 ^ m / 2 = 2 ^ (m - 1) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [pow_succ', Nat.mul_div_right _ (by decide), Nat.add_sub_cancel]

private theorem orderOf_unitFive_eq_half {m : ℕ} (hm : 1 ≤ m) :
    2 ^ m / 2 = orderOf (ZMod.unitFive (n := m + 1)) := by
  rw [ZMod.orderOf_unitFive, two_pow_div_two_eq hm, show m + 1 - 2 = m - 1 by omega]

/-- For `1 ≤ m`, the half-dimension `2 ^ m / 2` is positive. -/
theorem halfDim_pos {m : ℕ} (hm : 1 ≤ m) : 0 < 2 ^ m / 2 := by
  have : 2 ≤ 2 ^ m := (by decide : 2 = 2 ^ 1).trans_le (Nat.pow_le_pow_right (by decide) hm)
  omega

/-- For `1 ≤ m`, `5 ^ (2 ^ m / 2) = 1` in `ZMod (2 * 2 ^ m)`. -/
theorem zmod_five_pow_halfDim_eq_one {m : ℕ} (hm : 1 ≤ m) :
    (5 : ZMod (2 * 2 ^ m)) ^ (2 ^ m / 2) = 1 := by
  have hpow : (5 : ZMod (2 ^ (m + 1))) ^ (2 ^ m / 2) = 1 := by
    have h := congrArg Units.val (pow_orderOf_eq_one (ZMod.unitFive (n := m + 1)))
    simpa only [← orderOf_unitFive_eq_half hm, Units.val_pow_eq_pow_val, Units.val_one,
      ZMod.coe_unitFive] using h
  simpa only [map_pow, map_ofNat, map_one] using
    congrArg (ZMod.ringEquivCongr (two_mul_two_pow_eq m).symm) hpow

/-- Injectivity of `j ↦ 2 * j + 1` in `ZMod (2 * d)` for `j : Fin d`. -/
theorem fin_eq_of_two_mul_add_one_zmod {d : ℕ} {i j : Fin d}
    (h : ((2 * i.val + 1 : ℕ) : ZMod (2 * d)) = ((2 * j.val + 1 : ℕ) : ZMod (2 * d))) :
    i = j := by
  have : NeZero (2 * d) := ⟨by have := i.isLt; omega⟩
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast,
    Nat.mod_eq_of_lt (show 2 * i.val + 1 < 2 * d by omega),
    Nat.mod_eq_of_lt (show 2 * j.val + 1 < 2 * d by omega)] at hv
  exact Fin.ext (by omega)

private theorem orderOf_neg_one_two_pow {m : ℕ} (hm : 1 ≤ m) :
    2 = orderOf (-1 : (ZMod (2 ^ (m + 1)))ˣ) := by
  have h4 : 4 ≤ 2 ^ (m + 1) :=
    le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
  have : Nontrivial (ZMod (2 ^ (m + 1))) := ZMod.nontrivial_iff.mpr (by omega)
  rw [Units.orderOf_neg_one, ZMod.ringChar_zmod_n, ite_eq_right (by omega)]

/-- Explicit bijection `Fin (2^m / 2) × Fin 2 ≃ (ZMod (2 * 2^m))ˣ` sending `(e, s)` to
`5^e * (-1)^s` for `1 ≤ m`. -/
noncomputable def zmodTwoMulPowUnitsEquiv {m : ℕ} (hm : 1 ≤ m) :
    Fin (2 ^ m / 2) × Fin 2 ≃ (ZMod (2 * 2 ^ m))ˣ :=
  (Equiv.prodCongr
      ((finCongr (orderOf_unitFive_eq_half hm)).trans (finEquivZPowers (isOfFinOrder_of_finite _)))
      ((finCongr (orderOf_neg_one_two_pow hm)).trans
        (finEquivZPowers (isOfFinOrder_of_finite _)))).trans <|
    (Equiv.ofBijective _ (ZMod.isComplement'_zpowers_unitFive_neg_one (m + 1))).trans
      (Units.mapEquiv (ZMod.ringEquivCongr (two_mul_two_pow_eq m).symm).toMulEquiv).toEquiv

theorem coe_zmodTwoMulPowUnitsEquiv {m : ℕ} (hm : 1 ≤ m)
    (p : Fin (2 ^ m / 2) × Fin 2) :
    ((zmodTwoMulPowUnitsEquiv hm p : (ZMod (2 * 2 ^ m))ˣ) : ZMod (2 * 2 ^ m)) =
      (5 : ZMod (2 * 2 ^ m)) ^ p.1.val * (-1 : ZMod (2 * 2 ^ m)) ^ p.2.val := by
  simp [zmodTwoMulPowUnitsEquiv, finEquivZPowers_apply, map_ofNat]

/-- Generators of `(ZMod (2 * d))ˣ` for `d = 2^m` (`1 ≤ m`): every odd `k` decomposes uniquely
modulo `2 * d` as `5^e * (-1)^s` with `e : Fin (d / 2)` and `s : Fin 2`. -/
theorem zmod_twoMulPow_units_gen {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : Odd k) :
    ∃! p : Fin (2 ^ m / 2) × Fin 2,
      (k : ZMod (2 * 2 ^ m)) =
        (5 : ZMod (2 * 2 ^ m)) ^ p.1.val * (-1 : ZMod (2 * 2 ^ m)) ^ p.2.val := by
  have hcop : Nat.Coprime k (2 * 2 ^ m) := by
    rw [two_mul_two_pow_eq]
    exact (Nat.coprime_two_right.mpr hk).pow_right (m + 1)
  let u : (ZMod (2 * 2 ^ m))ˣ := ZMod.unitOfCoprime k hcop
  refine ⟨(zmodTwoMulPowUnitsEquiv hm).symm u, ?_, ?_⟩
  · have h := coe_zmodTwoMulPowUnitsEquiv hm ((zmodTwoMulPowUnitsEquiv hm).symm u)
    rw [Equiv.apply_symm_apply] at h
    simpa only [u, ZMod.coe_unitOfCoprime] using h
  · intro p hp
    have hu : zmodTwoMulPowUnitsEquiv hm p = u := by
      apply Units.ext
      rw [coe_zmodTwoMulPowUnitsEquiv]
      simpa only [u, ZMod.coe_unitOfCoprime] using hp.symm
    exact (zmodTwoMulPowUnitsEquiv hm).eq_symm_apply.mpr hu

/-- `2^m / 2^r + 1` is odd whenever `r < m`. -/
theorem odd_two_pow_div_add_one {m r : ℕ} (hr : r < m) : Odd (2 ^ m / 2 ^ r + 1) := by
  have hdiv : 2 ^ m / 2 ^ r = 2 ^ (m - r) := Nat.pow_div hr.le (by decide)
  rw [hdiv]
  obtain ⟨t, ht⟩ : ∃ t, m - r = t + 1 := ⟨m - r - 1, by omega⟩
  rw [ht, pow_succ']
  exact ⟨2 ^ t, rfl⟩

/-- Half-trace cancellation: for `d = 2^m` and `r < m`, adding `τ_{d / 2^r + 1}(p)` to `p`
doubles every coefficient at index `i` with `2^(r+1) ∣ i` and annihilates every coefficient with
`2^r ∣ i` and `2^(r+1) ∤ i`. -/
theorem halfTrace_cancel {R : Type*} [CommRing R] {m r : ℕ} (hr : r < m)
    (p : Negacyclic R (2 ^ m)) (i : Fin (2 ^ m)) (hi : 2 ^ r ∣ i.val) :
    (p + galoisAutomorph (2 ^ m / 2 ^ r + 1) (odd_two_pow_div_add_one hr) p).coeffs i =
      if 2 ^ (r + 1) ∣ i.val then 2 * p.coeffs i else 0 := by
  obtain ⟨t, ht⟩ := hi
  have hdvd : 2 ^ r ∣ 2 ^ m := Nat.pow_dvd_pow 2 hr.le
  have hprod : i.val * (2 ^ m / 2 ^ r + 1) = t * 2 ^ m + i.val := by
    calc i.val * (2 ^ m / 2 ^ r + 1)
        = (2 ^ r * t) * (2 ^ m / 2 ^ r) + i.val := by rw [mul_add, mul_one, ht]
      _ = t * (2 ^ r * (2 ^ m / 2 ^ r)) + i.val := by ring
      _ = t * 2 ^ m + i.val := by rw [Nat.mul_div_cancel' hdvd]
  have hmod : (i.val * (2 ^ m / 2 ^ r + 1)) % 2 ^ m = i.val := by
    rw [hprod, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  have hdiv : (i.val * (2 ^ m / 2 ^ r + 1)) / 2 ^ m = t := by
    rw [hprod, mul_comm t (2 ^ m), Nat.mul_add_div (Nat.two_pow_pos m),
      Nat.div_eq_of_lt i.isLt, add_zero]
  have hodd := odd_two_pow_div_add_one hr
  have htau := coeffs_galoisAutomorph hodd ((Nat.coprime_two_right.mpr hodd).pow_right m) p i
  have hidx : (⟨(i.val * (2 ^ m / 2 ^ r + 1)) % 2 ^ m,
      Nat.mod_lt _ (Nat.two_pow_pos m)⟩ : Fin (2 ^ m)) = i := Fin.ext hmod
  rw [hidx, hdiv] at htau
  rw [Negacyclic.coeffs_add, Pi.add_apply, htau]
  have heven_iff : 2 ^ (r + 1) ∣ i.val ↔ Even t := by
    rw [ht, pow_succ, mul_dvd_mul_iff_left (Nat.two_pow_pos r).ne', even_iff_two_dvd]
  split_ifs with h2
  · rw [(heven_iff.mp h2).neg_one_pow, one_mul, two_mul]
  · have htodd : Odd t := Nat.not_even_iff_odd.mp fun hev => h2 (heven_iff.mpr hev)
    rw [htodd.neg_one_pow]
    ring

/-- If all coefficients of `p` at indices not divisible by `2^r` already vanish, then
`p + τ_{2^m / 2^r + 1}(p)` doubles indices divisible by `2^(r+1)` and zeroes all others. -/
theorem halfTrace_cancel_of_support {R : Type*} [CommRing R] {m r : ℕ} (hr : r < m)
    (p : Negacyclic R (2 ^ m))
    (hsupp : ∀ j : Fin (2 ^ m), ¬ 2 ^ r ∣ j.val → p.coeffs j = 0)
    (i : Fin (2 ^ m)) :
    (p + galoisAutomorph (2 ^ m / 2 ^ r + 1) (odd_two_pow_div_add_one hr) p).coeffs i =
      if 2 ^ (r + 1) ∣ i.val then 2 * p.coeffs i else 0 := by
  by_cases hi : 2 ^ r ∣ i.val
  · exact halfTrace_cancel hr p i hi
  · have hnot : ¬ 2 ^ (r + 1) ∣ i.val := fun h =>
      hi (dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ r)) h)
    rw [ite_eq_right hnot, Negacyclic.coeffs_add, Pi.add_apply, hsupp i hi, zero_add]
    have hodd := odd_two_pow_div_add_one hr
    obtain ⟨j, hjmod, hjcoeff⟩ := exists_coeffs_galoisAutomorph hodd
      ((Nat.coprime_two_right.mpr hodd).pow_right m) p i
    have hjnot : ¬ 2 ^ r ∣ j.val := by
      intro hjdvd
      apply hi
      have h1 : 2 ^ r ∣ j.val * (2 ^ m / 2 ^ r + 1) := dvd_mul_of_dvd_left hjdvd _
      have h2 := (Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 hr.le)).mpr h1
      rwa [hjmod] at h2
    rw [hjcoeff, hsupp j hjnot, mul_zero]

private theorem sum_negacyclicMonomial_odd_int {m : ℕ} {i : Fin (2 ^ m)} (hi : i.val ≠ 0) :
    (∑ j : Fin (2 ^ m),
      negacyclicMonomial (R := ℤ) (d := 2 ^ m) (i.val * (2 * j.val + 1))) = 0 := by
  obtain ⟨r, t, ⟨u, rfl⟩, ht⟩ := Nat.exists_eq_two_pow_mul_odd hi
  have hrm : r < m := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp <|
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (ht ▸ i.isLt)
  let d := 2 ^ m
  have : NeZero d := ⟨(Nat.two_pow_pos m).ne'⟩
  let δ : Fin d := ⟨2 ^ (m - r - 1), Nat.pow_lt_pow_right (by decide) (by omega)⟩
  have hid : i.val * (2 * δ.val) = (2 * u + 1) * d := by
    have h2δ : 2 * δ.val = 2 ^ (m - r) := by
      change 2 * 2 ^ (m - r - 1) = 2 ^ (m - r)
      rw [← pow_succ', show m - r - 1 + 1 = m - r by omega]
    rw [ht, h2δ, mul_assoc, mul_comm (2 * u + 1), ← mul_assoc, ← pow_add,
      show r + (m - r) = m by omega, mul_comm]
  let S : Negacyclic ℤ d := ∑ j : Fin d, negacyclicMonomial (i.val * (2 * j.val + 1))
  have hS : S = -S := by
    calc S = ∑ j : Fin d, negacyclicMonomial (i.val * (2 * (j + δ).val + 1)) :=
          (Equiv.sum_comp (Equiv.addRight δ) _).symm
      _ = ∑ j : Fin d, -negacyclicMonomial (i.val * (2 * j.val + 1)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← negacyclicMonomial_add_d, ← negacyclicMonomial_mod_two_mul,
            ← negacyclicMonomial_mod_two_mul (i.val * (2 * j.val + 1) + d)]
          congr 1
          have hadd : 2 * (j + δ).val + 1 ≡ 2 * j.val + 1 + 2 * δ.val [MOD 2 * d] := by
            have h1 := (Nat.mod_modEq (j.val + δ.val) d).mul_left' 2
            rw [← Fin.val_add] at h1
            simpa only [mul_add, add_right_comm] using h1.add_right 1
          have htd : (2 * u + 1) * d ≡ d [MOD 2 * d] := by
            rw [add_mul, one_mul, mul_assoc, mul_comm u d, ← mul_assoc]
            exact Nat.mul_add_mod _ _ _
          exact ((hadd.mul_left i.val).trans <| by
            simpa only [mul_add, hid] using htd.add_left (i.val * (2 * j.val + 1)))
      _ = -S := by rw [Finset.sum_neg_distrib]
  ext k
  have hk := congrArg (fun p : Negacyclic ℤ d => p.coeffs k) hS
  simp only [Negacyclic.coeffs_neg, Pi.neg_apply] at hk
  change S.coeffs k = 0
  omega

/-- Full Galois trace identity: for `d = 2^m` over any commutative ring `R`, summing `τ_k(p)`
over all odd `k < 2 * d` annihilates all non-constant terms and scales the constant coefficient by
`d`. -/
theorem sum_galoisAutomorph_eq_const {R : Type*} [CommRing R] (m : ℕ)
    (p : Negacyclic R (2 ^ m)) :
    (∑ j : Fin (2 ^ m), galoisAutomorph (2 * j.val + 1) ⟨j.val, rfl⟩ p) =
      (2 ^ m : R) •
        algebraMap R (Negacyclic R (2 ^ m)) (p.coeffs ⟨0, Nat.two_pow_pos m⟩) := by
  calc (∑ j : Fin (2 ^ m), galoisAutomorph (2 * j.val + 1) ⟨j.val, rfl⟩ p)
      = ∑ i : Fin (2 ^ m), p.coeffs i •
          ∑ j : Fin (2 ^ m), negacyclicMonomial (i.val * (2 * j.val + 1)) := by
        refine (Finset.sum_congr rfl fun j _ => galoisAutomorph_apply _ _ p).trans ?_
        rw [Finset.sum_comm]
        simp only [Finset.smul_sum]
    _ = p.coeffs ⟨0, Nat.two_pow_pos m⟩ •
          ∑ j : Fin (2 ^ m), negacyclicMonomial (0 * (2 * j.val + 1)) := by
        rw [Finset.sum_eq_single ⟨0, Nat.two_pow_pos m⟩]
        · intro i _ hi
          have hint := congrArg (mapPoly (Int.castRingHom R))
            (sum_negacyclicMonomial_odd_int (i := i) (fun h => hi (Fin.ext h)))
          simp only [map_sum, map_zero, mapPoly_negacyclicMonomial] at hint
          rw [hint, smul_zero]
        · intro h
          exact absurd (Finset.mem_univ _) h
    _ = (2 ^ m : R) • algebraMap R (Negacyclic R (2 ^ m)) (p.coeffs ⟨0, Nat.two_pow_pos m⟩) := by
        simp only [zero_mul, negacyclicMonomial_zero, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, Algebra.algebraMap_eq_smul_one]
        rw [← Nat.cast_smul_eq_nsmul R, smul_comm, Nat.cast_pow, Nat.cast_ofNat]

/-- `5` is odd. -/
theorem odd_five : Odd (5 : ℕ) := ⟨2, rfl⟩

/-- `2 * d - 1` is odd whenever `d ≠ 0`. -/
theorem odd_two_mul_sub_one {d : ℕ} (hd : d ≠ 0) : Odd (2 * d - 1) := ⟨d - 1, by omega⟩

/-- `2 * 2 ^ m - 1` is odd for every `m : ℕ`. -/
theorem odd_two_mul_two_pow_sub_one (m : ℕ) : Odd (2 * 2 ^ m - 1) :=
  odd_two_mul_sub_one (Nat.two_pow_pos m).ne'

/-- Every product `5^e * (2 * 2^m - 1)^s` is odd. -/
theorem odd_five_pow_mul_neg_pow (m e s : ℕ) : Odd (5 ^ e * (2 * 2 ^ m - 1) ^ s) :=
  (Odd.pow odd_five).mul (Odd.pow (odd_two_mul_two_pow_sub_one m))

/-- `Nat.powMod 5 e (2 * 2 ^ m)` is odd for every `m` and `e`. -/
theorem odd_powMod_five (m e : ℕ) : Odd (Nat.powMod 5 e (2 * 2 ^ m)) := by
  rw [Nat.powMod_def, Nat.odd_iff, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 (2 ^ m)), ← Nat.odd_iff]
  exact odd_five.pow

/-- Reducing the Galois exponent `5 ^ e` modulo `2 * 2 ^ m` via `Nat.powMod` leaves
`galoisAutomorph` unchanged on `Negacyclic R (2 ^ m)`. -/
theorem galoisAutomorph_powMod_five {R : Type*} [CommRing R] {m : ℕ} (e : ℕ)
    (p : Negacyclic R (2 ^ m)) :
    galoisAutomorph (Nat.powMod 5 e (2 * 2 ^ m)) (odd_powMod_five m e) p =
      galoisAutomorph (5 ^ e) odd_five.pow p :=
  galoisAutomorph_congr _ _ (by rw [Nat.powMod_def, Nat.mod_mod]) p

/-- Factored Galois trace identity for `d = 2^m` (`1 ≤ m`): summing `τ_{5^e * (2d - 1)^s}` over
`(e, s) ∈ Fin (d / 2) × Fin 2` equals the full Galois trace `(d : R) • p_0`. -/
theorem sum_galoisAutomorph_five_neg_eq_const {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m)
    (p : Negacyclic R (2 ^ m)) :
    (∑ s : Fin 2, ∑ e : Fin (2 ^ m / 2),
        galoisAutomorph (5 ^ e.val * (2 * 2 ^ m - 1) ^ s.val)
          (odd_five_pow_mul_neg_pow m e.val s.val) p) =
      (2 ^ m : R) •
        algebraMap R (Negacyclic R (2 ^ m)) (p.coeffs ⟨0, Nat.two_pow_pos m⟩) := by
  have h2d : 0 < 2 * 2 ^ m := by positivity
  have : NeZero (2 * 2 ^ m) := ⟨h2d.ne'⟩
  let toUnit : Fin (2 ^ m) → (ZMod (2 * 2 ^ m))ˣ := fun j =>
    ZMod.unitOfCoprime (2 * j.val + 1) (by
      rw [two_mul_two_pow_eq]
      exact (Nat.coprime_two_right.mpr ⟨j.val, rfl⟩).pow_right (m + 1))
  have htoUnit_bij : Function.Bijective toUnit := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
    · intro j₁ j₂ h
      have hcoe := congrArg (fun u : (ZMod (2 * 2 ^ m))ˣ => (u : ZMod (2 * 2 ^ m))) h
      simp only [toUnit, ZMod.coe_unitOfCoprime] at hcoe
      exact fin_eq_of_two_mul_add_one_zmod hcoe
    · rw [Fintype.card_fin, ZMod.card_units_eq_totient, two_mul_two_pow_eq,
        Nat.totient_prime_pow_succ Nat.prime_two]
      simp
  let eOdd : Fin (2 ^ m / 2) × Fin 2 ≃ Fin (2 ^ m) :=
    (zmodTwoMulPowUnitsEquiv hm).trans (Equiv.ofBijective toUnit htoUnit_bij).symm
  rw [Finset.sum_comm, ← Fintype.sum_prod_type', ← sum_galoisAutomorph_eq_const m p,
    ← eOdd.sum_comp]
  refine Finset.sum_congr rfl fun ⟨e, s⟩ _ => ?_
  apply galoisAutomorph_congr
  have hunit : toUnit (eOdd (e, s)) = zmodTwoMulPowUnitsEquiv hm (e, s) :=
    Equiv.apply_symm_apply (Equiv.ofBijective toUnit htoUnit_bij) _
  have hcoe := congrArg (fun u : (ZMod (2 * 2 ^ m))ˣ => (u : ZMod (2 * 2 ^ m))) hunit
  rw [coe_zmodTwoMulPowUnitsEquiv] at hcoe
  have hmod_eq : ((5 ^ e.val * (2 * 2 ^ m - 1) ^ s.val : ℕ) : ZMod (2 * 2 ^ m)) =
      ((2 * (eOdd (e, s)).val + 1 : ℕ) : ZMod (2 * 2 ^ m)) := by
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_self_sub_one]
    simpa only [toUnit, ZMod.coe_unitOfCoprime] using hcoe.symm
  simpa only [ZMod.val_natCast] using congrArg ZMod.val hmod_eq

end Cslib.Crypto.RLWE
