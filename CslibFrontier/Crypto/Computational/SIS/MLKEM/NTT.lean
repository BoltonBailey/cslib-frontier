/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SIS.MLKEM.KPKE
public import CslibFrontier.Foundations.Data.Nat.Radix.Reversal
import Mathlib.Data.List.GetD
import Mathlib.Tactic.NormNum.Prime

/-!
# ML-KEM Number-Theoretic Transform (FIPS 203 Algorithms 9-12)

This module formalizes the FIPS 203 Number-Theoretic Transform `ntt` (Algorithm 9, Equations
(4.11)-(4.13)), its inverse `invNtt` (Algorithm 10), and coordinatewise NTT multiplication
`mulNTTs` (Algorithms 11-12, `MultiplyNTTs` / `BaseCaseMultiply`) over
`R_q = ℤ_3329[X] / (X^256 + 1)` with primitive 256th root of unity `ζ = 17` and 7-bit reversal
`Cslib.Radix.bitRev 7`:

* **Bijection (`invNtt_ntt`, `ntt_invNtt`)**: `ntt` and `invNtt` are exact two-sided inverses on
  `Fin 256 → ZMod 3329`.
* **Ring isomorphism (`ntt_zero`, `ntt_add`, `ntt_negacyclicMul`)**: `ntt` is additive and maps
  `Cslib.negacyclicMul` in `R_q` to `mulNTTs` in
  `T_q = ∏_{i=0}^{127} ℤ_3329[X] / (X^2 - ζ^{2 BitRev_7(i) + 1})`.
* **Standard-parameter bridge (`nttPoly`, `invNttPoly`)**: lifts `ntt` and `invNtt` onto
  `Fin P.n → ZMod P.q` for any `P : Params` satisfying `P.IsStandard`.
* **Fast radix-2 butterfly evaluators (`nttList`, `invNttList`, `mulNTTsList`)**: `O(n log n)`
  list-level forward/inverse NTT and pointwise NTT multiplication proved equal to `ntt`, `invNtt`,
  and `mulNTTs` (`getD_nttList`, `getD_invNttList`, `getD_mulNTTsList`) for kernel-verified FIPS
  203 and CFRG hybrid KEM test vectors.

## Main definitions

* `Cslib.Crypto.MLKEM.nttZeta`, `Cslib.Crypto.MLKEM.nttRoot`, `Cslib.Crypto.MLKEM.nttRootInv`:
  the primitive 256th root `ζ = 17 ∈ ZMod 3329` and bit-reversed quadratic modulus roots.
* `Cslib.Crypto.MLKEM.ntt`, `Cslib.Crypto.MLKEM.invNtt`, `Cslib.Crypto.MLKEM.mulNTTs`:
  FIPS 203 Algorithms 9-12 on `Fin 256 → ZMod 3329`.
* `Cslib.Crypto.MLKEM.nttPoly`, `Cslib.Crypto.MLKEM.invNttPoly`: standard-parameter wrappers on
  `Fin P.n → ZMod P.q`.
* `Cslib.Crypto.MLKEM.nttList`, `Cslib.Crypto.MLKEM.invNttList`,
  `Cslib.Crypto.MLKEM.mulNTTsList`: fast `List ℕ` butterfly forward/inverse NTT and pointwise NTT
  multiplication.
* `Cslib.Crypto.MLKEM.powMod3329Impl`, `Cslib.Crypto.MLKEM.nttVec`, `Cslib.Crypto.MLKEM.nttImpl`,
  `Cslib.Crypto.MLKEM.invNttVec`, `Cslib.Crypto.MLKEM.invNttImpl`,
  `Cslib.Crypto.MLKEM.mulNTTsVec`, `Cslib.Crypto.MLKEM.mulNTTsImpl`,
  `Cslib.Crypto.MLKEM.nttPolyImpl`, `Cslib.Crypto.MLKEM.invNttPolyImpl`: binary modular
  exponentiation and materialized `Vector`-backed compiler implementations of `powMod3329`, `ntt`,
  `invNtt`, `mulNTTs`, `nttPoly`, and `invNttPoly`.

## Main results

* `Cslib.Crypto.MLKEM.invNtt_ntt`, `Cslib.Crypto.MLKEM.ntt_invNtt`: exact left/right inverse laws.
* `Cslib.Crypto.MLKEM.ntt_zero`, `Cslib.Crypto.MLKEM.ntt_add`, `Cslib.Crypto.MLKEM.ntt_sum`,
  `Cslib.Crypto.MLKEM.invNtt_sum`, `Cslib.Crypto.MLKEM.ntt_negacyclicMul`,
  `Cslib.Crypto.MLKEM.invNtt_mulNTTs`: ring-homomorphism laws between `negacyclicMul` and
  `mulNTTs`.
* `Cslib.Crypto.MLKEM.invNttPoly_nttPoly`, `Cslib.Crypto.MLKEM.nttPoly_invNttPoly`,
  `Cslib.Crypto.MLKEM.nttPoly_eq_ntt`, `Cslib.Crypto.MLKEM.invNttPoly_eq_invNtt`: round-trip and
  definitional-parameter reduction identities for standard parameters.
* `Cslib.Crypto.MLKEM.getD_nttList`, `Cslib.Crypto.MLKEM.getD_invNttList`,
  `Cslib.Crypto.MLKEM.getD_mulNTTsList`: exact agreement of the fast butterfly list evaluators with
  `ntt`, `invNtt`, and `mulNTTs`.
* `Cslib.Crypto.MLKEM.powMod3329_eq_powMod3329Impl`, `Cslib.Crypto.MLKEM.ntt_eq_nttImpl`,
  `Cslib.Crypto.MLKEM.invNtt_eq_invNttImpl`, `Cslib.Crypto.MLKEM.mulNTTs_eq_mulNTTsImpl`,
  `Cslib.Crypto.MLKEM.nttPoly_eq_nttPolyImpl`, `Cslib.Crypto.MLKEM.invNttPoly_eq_invNttPolyImpl`:
  `@[csimp]` compiler equivalences replacing `powMod3329` with `Nat.powMod` and `ntt`, `invNtt`,
  `mulNTTs`, `nttPoly`, and `invNttPoly` with single-pass materialized butterfly `Vector`
  evaluators.

## References

* [NIST, *Module-Lattice-Based Key-Encapsulation Mechanism Standard*, Section 4.3, Equations
  (4.9)-(4.13) and Algorithms 9-12][NISTFIPS203].
-/

public section

namespace Cslib.Crypto.MLKEM

open Cslib

/-! ### Primitive Root of Unity and Bit-Reversed NTT Roots -/

/-- The FIPS 203 primitive 256th root of unity `ζ = 17 ∈ ZMod 3329`. -/
@[expose] def nttZeta : ZMod 3329 := 17

/-- The `i`-th FIPS 203 quadratic modulus root `ζ^{2 BitRev_7(i) + 1} ∈ ZMod 3329`. -/
@[expose] def nttRoot (i : Fin 128) : ZMod 3329 :=
  nttZeta ^ (2 * Radix.bitRev 7 i.val + 1)

/-- Multiplicative inverse of `nttRoot i`, computed as `ζ^{255 - 2 BitRev_7(i)}`. -/
@[expose] def nttRootInv (i : Fin 128) : ZMod 3329 :=
  nttZeta ^ (255 - 2 * Radix.bitRev 7 i.val)

private theorem prime_3329 : Nat.Prime 3329 := by norm_num

private theorem zmod3329_mul_eq_zero {a b : ZMod 3329} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  have hdvd : 3329 ∣ a.val * b.val := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    exact h
  rcases prime_3329.dvd_mul.mp hdvd with ha | hb
  · exact Or.inl (by rw [← ZMod.natCast_zmod_val a, (ZMod.natCast_eq_zero_iff a.val 3329).mpr ha])
  · exact Or.inr (by rw [← ZMod.natCast_zmod_val b, (ZMod.natCast_eq_zero_iff b.val 3329).mpr hb])

private theorem nttZeta_pow_128 : nttZeta ^ 128 = -1 := by decide

private theorem nttZeta_pow_256 : nttZeta ^ 256 = 1 := by decide

private theorem inv128_mul_128 : (3303 : ZMod 3329) * 128 = 1 := by decide

private theorem nttZeta_pow_two_mul_ne_one : ∀ d : Fin 128, d.val ≠ 0 → nttZeta ^ (2 * d.val) ≠ 1 :=
  by decide

private theorem neg_one_pow_two_mul_add_one (m : ℕ) : (-1 : ZMod 3329) ^ (2 * m + 1) = -1 := by
  rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]

private theorem nttRoot_mul_nttRootInv (i : Fin 128) : nttRoot i * nttRootInv i = 1 := by
  have hlt : Radix.bitRev 7 i.val < 128 := Radix.bitRev_lt 7 i.val
  have hsum : 2 * Radix.bitRev 7 i.val + 1 + (255 - 2 * Radix.bitRev 7 i.val) = 256 := by omega
  rw [nttRoot, nttRootInv, ← pow_add, hsum, nttZeta_pow_256]

private theorem nttRoot_pow_128 (i : Fin 128) : nttRoot i ^ 128 = -1 := by
  rw [nttRoot, ← pow_mul, mul_comm, pow_mul, nttZeta_pow_128, neg_one_pow_two_mul_add_one]

private def bitRev7Equiv : Fin 128 ≃ Fin 128 where
  toFun i := ⟨Radix.bitRev 7 i.val, Radix.bitRev_lt 7 i.val⟩
  invFun i := ⟨Radix.bitRev 7 i.val, Radix.bitRev_lt 7 i.val⟩
  left_inv i := Fin.ext (Radix.bitRev_involutive i.isLt)
  right_inv i := Fin.ext (Radix.bitRev_involutive i.isLt)

private theorem geom_sum_128_eq_zero {r : ZMod 3329} (hr1 : r ≠ 1) (hr128 : r ^ 128 = 1) :
    ∑ k : Fin 128, r ^ k.val = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => r ^ k) 128]
  have hmul : (∑ k ∈ Finset.range 128, r ^ k) * (r - 1) = 0 := by
    rw [geom_sum_mul, hr128, sub_self]
  exact (zmod3329_mul_eq_zero hmul).resolve_right (sub_ne_zero.mpr hr1)

private theorem sum_nttRoot_pow_eq_zero {d : ℕ} (hd0 : 0 < d) (hd128 : d < 128) :
    ∑ i : Fin 128, nttRoot i ^ d = 0 := by
  have hre : ∑ i : Fin 128, nttRoot i ^ d =
      ∑ i : Fin 128, (nttZeta ^ (2 * i.val + 1)) ^ d :=
    Equiv.sum_comp bitRev7Equiv (fun i : Fin 128 => (nttZeta ^ (2 * i.val + 1)) ^ d)
  rw [hre]
  have hterm (i : Fin 128) :
      (nttZeta ^ (2 * i.val + 1)) ^ d = nttZeta ^ d * (nttZeta ^ (2 * d)) ^ i.val := by
    rw [← pow_mul, ← pow_mul, ← pow_add,
      show (2 * i.val + 1) * d = d + 2 * d * i.val by ring]
  simp only [hterm, ← Finset.mul_sum]
  have hr128 : (nttZeta ^ (2 * d)) ^ 128 = 1 := by
    rw [← pow_mul, show 2 * d * 128 = 256 * d by omega, pow_mul, nttZeta_pow_256, one_pow]
  rw [geom_sum_128_eq_zero (nttZeta_pow_two_mul_ne_one ⟨d, hd128⟩ (by dsimp only; omega)) hr128,
    mul_zero]

private theorem sum_nttRoot_mul_nttRootInv (j₁ j₂ : Fin 128) :
    ∑ i : Fin 128, nttRoot i ^ j₁.val * nttRootInv i ^ j₂.val =
      if j₁ = j₂ then (128 : ZMod 3329) else 0 := by
  split_ifs with heq
  · subst heq
    simp only [← mul_pow, nttRoot_mul_nttRootInv, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
  · rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne heq) with hlt | hlt
    · have hterm (i : Fin 128) :
          nttRoot i ^ j₁.val * nttRootInv i ^ j₂.val = nttRootInv i ^ (j₂.val - j₁.val) := by
        conv_lhs => rw [show j₂.val = j₁.val + (j₂.val - j₁.val) by omega]
        rw [pow_add, ← mul_assoc, ← mul_pow, nttRoot_mul_nttRootInv, one_pow, one_mul]
      simp only [hterm]
      have hre : ∑ i : Fin 128, nttRootInv i ^ (j₂.val - j₁.val) =
          ∑ i : Fin 128, (nttZeta ^ (255 - 2 * i.val)) ^ (j₂.val - j₁.val) :=
        Equiv.sum_comp bitRev7Equiv
          (fun i : Fin 128 => (nttZeta ^ (255 - 2 * i.val)) ^ (j₂.val - j₁.val))
      rw [hre, ← Equiv.sum_comp (Fin.revPerm (n := 128))
        (fun i : Fin 128 => (nttZeta ^ (255 - 2 * i.val)) ^ (j₂.val - j₁.val))]
      have hmatch (i : Fin 128) :
          (nttZeta ^ (255 - 2 * (Fin.rev i).val)) ^ (j₂.val - j₁.val) =
            (nttZeta ^ (2 * i.val + 1)) ^ (j₂.val - j₁.val) := by
        have hval : (Fin.rev i).val = 127 - i.val := by
          simp only [Fin.val_rev]
          omega
        rw [hval, show 255 - 2 * (127 - i.val) = 2 * i.val + 1 by omega]
      simp only [Fin.revPerm_apply, hmatch]
      rw [← Equiv.sum_comp bitRev7Equiv (fun i : Fin 128 => (nttZeta ^ (2 * i.val + 1)) ^ _)]
      exact sum_nttRoot_pow_eq_zero (by omega) (by omega)
    · have hterm (i : Fin 128) :
          nttRoot i ^ j₁.val * nttRootInv i ^ j₂.val = nttRoot i ^ (j₁.val - j₂.val) := by
        conv_lhs => rw [show j₁.val = (j₁.val - j₂.val) + j₂.val by omega]
        rw [pow_add, mul_assoc, ← mul_pow, nttRoot_mul_nttRootInv, one_pow, mul_one]
      simp only [hterm]
      exact sum_nttRoot_pow_eq_zero (by omega) (by omega)

/-! ### FIPS 203 Algorithms 9-12: `ntt`, `invNtt`, and `mulNTTs` -/

/-- FIPS 203 Algorithm 9 (`NTT`, Equations (4.11)-(4.13)): maps `f ∈ R_q` (`Fin 256 → ZMod 3329`)
to its NTT representation `f̂ ∈ T_q`. -/
@[expose] def ntt (f : Fin 256 → ZMod 3329) : Fin 256 → ZMod 3329 := fun idx =>
  ∑ j : Fin 128,
    f ⟨2 * j.val + idx.val % 2, by omega⟩ * nttRoot ⟨idx.val / 2, by omega⟩ ^ j.val

/-- FIPS 203 Algorithm 10 (`NTT⁻¹`): maps `f̂ ∈ T_q` back to coefficient form `f ∈ R_q`. -/
@[expose] def invNtt (fhat : Fin 256 → ZMod 3329) : Fin 256 → ZMod 3329 := fun idx =>
  (3303 : ZMod 3329) * ∑ i : Fin 128,
    fhat ⟨2 * i.val + idx.val % 2, by omega⟩ * nttRootInv i ^ (idx.val / 2)

/-- FIPS 203 Algorithms 11-12 (`MultiplyNTTs` / `BaseCaseMultiply`): coordinatewise product in
`T_q = ∏_{i=0}^{127} ℤ_3329[X] / (X^2 - ζ^{2 BitRev_7(i) + 1})`. -/
@[expose] def mulNTTs (a b : Fin 256 → ZMod 3329) : Fin 256 → ZMod 3329 := fun idx =>
  let i : Fin 128 := ⟨idx.val / 2, by omega⟩
  let a0 := a ⟨2 * i.val, by omega⟩
  let a1 := a ⟨2 * i.val + 1, by omega⟩
  let b0 := b ⟨2 * i.val, by omega⟩
  let b1 := b ⟨2 * i.val + 1, by omega⟩
  if idx.val % 2 = 0 then a0 * b0 + a1 * b1 * nttRoot i else a0 * b1 + a1 * b0

/-- `ntt` maps the zero polynomial to zero. -/
@[simp] theorem ntt_zero : ntt 0 = 0 := by
  funext idx
  simp only [ntt, Pi.zero_apply, zero_mul, Finset.sum_const_zero]

/-- `invNtt` maps the zero NTT vector to zero. -/
@[simp] theorem invNtt_zero : invNtt 0 = 0 := by
  funext idx
  simp only [invNtt, Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero]

/-- `ntt` is additive. -/
@[simp] theorem ntt_add (f g : Fin 256 → ZMod 3329) :
    ntt (f + g) = ntt f + ntt g := by
  funext idx
  simp only [ntt, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- `invNtt` is additive. -/
@[simp] theorem invNtt_add (f g : Fin 256 → ZMod 3329) :
    invNtt (f + g) = invNtt f + invNtt g := by
  funext idx
  simp only [invNtt, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

/-- `ntt` distributes over finite sums. -/
theorem ntt_sum {ι : Type*} (s : Finset ι) (f : ι → Fin 256 → ZMod 3329) :
    ntt (∑ x ∈ s, f x) = ∑ x ∈ s, ntt (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, ntt_zero]
  | insert a s ha ih => simp only [Finset.sum_insert ha, ntt_add, ih]

/-- `invNtt` distributes over finite sums. -/
theorem invNtt_sum {ι : Type*} (s : Finset ι) (f : ι → Fin 256 → ZMod 3329) :
    invNtt (∑ x ∈ s, f x) = ∑ x ∈ s, invNtt (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, invNtt_zero]
  | insert a s ha ih => simp only [Finset.sum_insert ha, invNtt_add, ih]

/-- **Left inverse**: `invNtt (ntt f) = f` for every `f : Fin 256 → ZMod 3329`. -/
@[simp] theorem invNtt_ntt (f : Fin 256 → ZMod 3329) : invNtt (ntt f) = f := by
  funext idx
  simp only [invNtt, ntt]
  have hmod (i : Fin 128) : (2 * i.val + idx.val % 2) % 2 = idx.val % 2 := by omega
  have hdiv (i : Fin 128) : (2 * i.val + idx.val % 2) / 2 = i.val := by omega
  simp only [hmod, hdiv, Fin.eta, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner (j : Fin 128) :
      ∑ i : Fin 128, f ⟨2 * j.val + idx.val % 2, by omega⟩ * nttRoot i ^ j.val *
          nttRootInv i ^ (idx.val / 2) =
        f ⟨2 * j.val + idx.val % 2, by omega⟩ *
          (if j = ⟨idx.val / 2, by omega⟩ then (128 : ZMod 3329) else 0) := by
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [sum_nttRoot_mul_nttRootInv j ⟨idx.val / 2, by omega⟩]
  simp only [hinner, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hidx : (⟨2 * (idx.val / 2) + idx.val % 2, by omega⟩ : Fin 256) = idx :=
    Fin.ext (by dsimp only; omega)
  rw [hidx, mul_comm (f idx), ← mul_assoc, inv128_mul_128, one_mul]

/-- **Right inverse**: `ntt (invNtt fhat) = fhat` for every `fhat : Fin 256 → ZMod 3329`. -/
@[simp] theorem ntt_invNtt (fhat : Fin 256 → ZMod 3329) :
    ntt (invNtt fhat) = fhat := by
  have hsurj : Function.Surjective ntt :=
    Finite.surjective_of_injective (Function.LeftInverse.injective invNtt_ntt)
  obtain ⟨f, rfl⟩ := hsurj fhat
  rw [invNtt_ntt]

/-! ### Ring Homomorphism: `ntt (negacyclicMul f g) = mulNTTs (ntt f) (ntt g)` -/

private def weightEven (γ : ZMod 3329) (k : Fin 256) : ZMod 3329 :=
  if k.val % 2 = 0 then γ ^ (k.val / 2) else 0

private def weightOdd (γ : ZMod 3329) (k : Fin 256) : ZMod 3329 :=
  if k.val % 2 = 1 then γ ^ (k.val / 2) else 0

private theorem univ_fin256_eq_even_union_odd :
    (Finset.univ : Finset (Fin 256)) =
      Finset.univ.image (fun j : Fin 128 => (⟨2 * j.val, by omega⟩ : Fin 256)) ∪
      Finset.univ.image (fun j : Fin 128 => (⟨2 * j.val + 1, by omega⟩ : Fin 256)) := by
  ext k
  simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
  by_cases h : k.val % 2 = 0
  · exact Or.inl ⟨⟨k.val / 2, by omega⟩, Fin.ext (by dsimp only; omega)⟩
  · exact Or.inr ⟨⟨k.val / 2, by omega⟩, Fin.ext (by dsimp only; omega)⟩

private theorem disjoint_even_odd_fin256 :
    Disjoint
      (Finset.univ.image (fun j : Fin 128 => (⟨2 * j.val, by omega⟩ : Fin 256)))
      (Finset.univ.image (fun j : Fin 128 => (⟨2 * j.val + 1, by omega⟩ : Fin 256))) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx hy
  obtain ⟨j1, rfl⟩ := hx
  obtain ⟨j2, h2⟩ := hy
  have hv := congrArg Fin.val h2
  dsimp only at hv
  omega

private theorem sum_weightEven_eq (γ : ZMod 3329) (f : Fin 256 → ZMod 3329) :
    ∑ k : Fin 256, f k * weightEven γ k =
      ∑ j : Fin 128, f ⟨2 * j.val, by omega⟩ * γ ^ j.val := by
  rw [univ_fin256_eq_even_union_odd, Finset.sum_union disjoint_even_odd_fin256,
    Finset.sum_image (fun _ _ _ _ h => Fin.ext (by
      have hv := congrArg Fin.val h
      dsimp only at hv
      omega)),
    Finset.sum_image (fun _ _ _ _ h => Fin.ext (by
      have hv := congrArg Fin.val h
      dsimp only at hv
      omega))]
  have h1 (j : Fin 128) : weightEven γ ⟨2 * j.val, by omega⟩ = γ ^ j.val := by
    simp only [weightEven, Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by decide : 0 < 2)]
  have h2 (j : Fin 128) : weightEven γ ⟨2 * j.val + 1, by omega⟩ = 0 := by
    simp only [weightEven]
    exact ite_eq_right (by omega)
  simp only [h1, h2, mul_zero, Finset.sum_const_zero, add_zero]

private theorem sum_weightOdd_eq (γ : ZMod 3329) (f : Fin 256 → ZMod 3329) :
    ∑ k : Fin 256, f k * weightOdd γ k =
      ∑ j : Fin 128, f ⟨2 * j.val + 1, by omega⟩ * γ ^ j.val := by
  rw [univ_fin256_eq_even_union_odd, Finset.sum_union disjoint_even_odd_fin256,
    Finset.sum_image (fun _ _ _ _ h => Fin.ext (by
      have hv := congrArg Fin.val h
      dsimp only at hv
      omega)),
    Finset.sum_image (fun _ _ _ _ h => Fin.ext (by
      have hv := congrArg Fin.val h
      dsimp only at hv
      omega))]
  have h1 (j : Fin 128) : weightOdd γ ⟨2 * j.val, by omega⟩ = 0 := by
    simp only [weightOdd]
    exact ite_eq_right (by omega)
  have h2 (j : Fin 128) : weightOdd γ ⟨2 * j.val + 1, by omega⟩ = γ ^ j.val := by
    simp only [weightOdd]
    rw [ite_eq_left (by omega), show (2 * j.val + 1) / 2 = j.val by omega]
  simp only [h1, h2, mul_zero, Finset.sum_const_zero, zero_add]

private theorem neg_pow_sub_128 {γ : ZMod 3329} (hγ : γ ^ 128 = -1) {m : ℕ} (hm : 128 ≤ m) :
    -(γ ^ (m - 128)) = γ ^ m := by
  calc -(γ ^ (m - 128)) = (-1 : ZMod 3329) * γ ^ (m - 128) := by ring
    _ = γ ^ 128 * γ ^ (m - 128) := by rw [hγ]
    _ = γ ^ (128 + (m - 128)) := (pow_add ..).symm
    _ = γ ^ m := by rw [Nat.add_sub_of_le hm]

private theorem signed_parity_weight_add {γ : ZMod 3329} (hγ : γ ^ 128 = -1) (p : ℕ)
    (a b : Fin 256) :
    (if b.val ≤ (a + b).val then (if (a + b).val % 2 = p then γ ^ ((a + b).val / 2) else 0)
      else -(if (a + b).val % 2 = p then γ ^ ((a + b).val / 2) else 0)) =
      if (a.val + b.val) % 2 = p then γ ^ ((a.val + b.val) / 2) else 0 := by
  have hval : (a + b).val = (a.val + b.val) % 256 := rfl
  by_cases hlt : a.val + b.val < 256
  · have hsum : (a + b).val = a.val + b.val := by rw [hval, Nat.mod_eq_of_lt hlt]
    rw [ite_eq_left (by omega), hsum]
  · have hsum : (a + b).val = a.val + b.val - 256 := by
      have ha256 := a.isLt
      have hb256 := b.isLt
      rw [hval, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [ite_eq_right (by omega), hsum]
    have hmod : (a.val + b.val - 256) % 2 = (a.val + b.val) % 2 := by omega
    rw [hmod]
    split_ifs
    · rw [show (a.val + b.val - 256) / 2 = (a.val + b.val) / 2 - 128 by omega]
      exact neg_pow_sub_128 hγ (by omega)
    · exact neg_zero

private theorem sign_mul_weightEven_add {γ : ZMod 3329} (hγ : γ ^ 128 = -1) (a b : Fin 256) :
    (if b.val ≤ (a + b).val then weightEven γ (a + b) else -weightEven γ (a + b)) =
      weightEven γ a * weightEven γ b + weightOdd γ a * weightOdd γ b * γ := by
  simp only [weightEven, weightOdd]
  rw [signed_parity_weight_add hγ 0 a b]
  by_cases ha : a.val % 2 = 0 <;> by_cases hb : b.val % 2 = 0
  · rw [ite_eq_left (by omega), ite_eq_left ha, ite_eq_left hb,
      ite_eq_right (by omega), ite_eq_right (by omega), zero_mul, zero_mul, add_zero, ← pow_add,
      show a.val / 2 + b.val / 2 = (a.val + b.val) / 2 by omega]
  · rw [ite_eq_right (by omega), ite_eq_left ha, ite_eq_right hb,
      ite_eq_right (by omega), mul_zero, zero_mul, zero_mul, add_zero]
  · rw [ite_eq_right (by omega), ite_eq_right ha, ite_eq_left hb,
      ite_eq_left (by omega), ite_eq_right (by omega), zero_mul, mul_zero, zero_mul, add_zero]
  · rw [ite_eq_left (by omega), ite_eq_right ha, ite_eq_right hb,
      ite_eq_left (by omega), ite_eq_left (by omega), zero_mul, zero_add, ← pow_add, ← pow_succ,
      show a.val / 2 + b.val / 2 + 1 = (a.val + b.val) / 2 by omega]

private theorem sign_mul_weightOdd_add {γ : ZMod 3329} (hγ : γ ^ 128 = -1) (a b : Fin 256) :
    (if b.val ≤ (a + b).val then weightOdd γ (a + b) else -weightOdd γ (a + b)) =
      weightEven γ a * weightOdd γ b + weightOdd γ a * weightEven γ b := by
  simp only [weightEven, weightOdd]
  rw [signed_parity_weight_add hγ 1 a b]
  by_cases ha : a.val % 2 = 0 <;> by_cases hb : b.val % 2 = 0
  · rw [ite_eq_right (by omega), ite_eq_left ha, ite_eq_left hb,
      ite_eq_right (by omega), ite_eq_right (by omega), mul_zero, zero_mul, add_zero]
  · rw [ite_eq_left (by omega), ite_eq_left ha, ite_eq_right hb,
      ite_eq_left (by omega), ite_eq_right (by omega), zero_mul, add_zero, ← pow_add,
      show a.val / 2 + b.val / 2 = (a.val + b.val) / 2 by omega]
  · rw [ite_eq_left (by omega), ite_eq_right ha, ite_eq_left hb,
      ite_eq_right (by omega), ite_eq_left (by omega), zero_mul, zero_add, ← pow_add,
      show a.val / 2 + b.val / 2 = (a.val + b.val) / 2 by omega]
  · rw [ite_eq_right (by omega), ite_eq_right ha, ite_eq_right hb,
      ite_eq_left (by omega), ite_eq_left (by omega), zero_mul, mul_zero, add_zero]

private theorem sum_negacyclicMul_weight (w : Fin 256 → ZMod 3329) (f g : Fin 256 → ZMod 3329) :
    ∑ k : Fin 256, negacyclicMul f g k * w k =
      ∑ b : Fin 256, ∑ a : Fin 256,
        f a * g b * (if b.val ≤ (a + b).val then w (a + b) else -w (a + b)) := by
  simp only [negacyclicMul, Matrix.mulVec, dotProduct, rotMatrix, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight b)]
  refine Finset.sum_congr rfl fun a _ => ?_
  change (if h : b.val ≤ (a + b).val then f ⟨(a + b).val - b.val, _⟩
      else -f ⟨256 + (a + b).val - b.val, _⟩) * g b * w (a + b) =
    f a * g b * (if b.val ≤ (a + b).val then w (a + b) else -w (a + b))
  by_cases hle : b.val ≤ (a + b).val
  · rw [dite_eq_left hle, ite_eq_left hle]
    have hsub : (⟨(a + b).val - b.val, by omega⟩ : Fin 256) = a := by
      have ha := a.isLt
      have hb := b.isLt
      have hval : (a + b).val = (a.val + b.val) % 256 := rfl
      by_cases hlt : a.val + b.val < 256
      · rw [Nat.mod_eq_of_lt hlt] at hval
        exact Fin.ext (by dsimp only; omega)
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval
        omega
    rw [hsub]
  · rw [dite_eq_right hle, ite_eq_right hle]
    have hsub : (⟨256 + (a + b).val - b.val, by omega⟩ : Fin 256) = a := by
      have ha := a.isLt
      have hb := b.isLt
      have hval : (a + b).val = (a.val + b.val) % 256 := rfl
      by_cases hlt : a.val + b.val < 256
      · rw [Nat.mod_eq_of_lt hlt] at hval
        omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval
        exact Fin.ext (by dsimp only; omega)
    rw [hsub]
    ring

private theorem sum_double_factor (f g w₁ w₂ : Fin 256 → ZMod 3329) :
    ∑ b : Fin 256, ∑ a : Fin 256, f a * g b * (w₁ a * w₂ b) =
      (∑ a : Fin 256, f a * w₁ a) * (∑ b : Fin 256, g b * w₂ b) := by
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  ring

private theorem sum_double_factor_mul (f g w₁ w₂ : Fin 256 → ZMod 3329) (γ : ZMod 3329) :
    ∑ b : Fin 256, ∑ a : Fin 256, f a * g b * (w₁ a * w₂ b * γ) =
      (∑ a : Fin 256, f a * w₁ a) * (∑ b : Fin 256, g b * w₂ b) * γ := by
  rw [← sum_double_factor f g w₁ w₂, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- **Ring homomorphism**: `ntt` maps negacyclic multiplication `negacyclicMul` in `R_q` to
coordinatewise NTT multiplication `mulNTTs` in `T_q` (FIPS 203 Section 4.3). -/
@[simp] theorem ntt_negacyclicMul (f g : Fin 256 → ZMod 3329) :
    ntt (negacyclicMul f g) = mulNTTs (ntt f) (ntt g) := by
  funext idx
  let i : Fin 128 := ⟨idx.val / 2, by omega⟩
  let γ : ZMod 3329 := nttRoot i
  have hγ : γ ^ 128 = -1 := nttRoot_pow_128 i
  have hEven (h : Fin 256 → ZMod 3329) :
      ntt h ⟨2 * i.val, by omega⟩ = ∑ k : Fin 256, h k * weightEven γ k := by
    rw [sum_weightEven_eq]
    simp only [ntt, Nat.mul_mod_right, add_zero, Nat.mul_div_right _ (by decide : 0 < 2), Fin.eta,
      γ]
  have hOdd (h : Fin 256 → ZMod 3329) :
      ntt h ⟨2 * i.val + 1, by omega⟩ = ∑ k : Fin 256, h k * weightOdd γ k := by
    rw [sum_weightOdd_eq]
    have hm : (2 * i.val + 1) % 2 = 1 := by omega
    have hd : (2 * i.val + 1) / 2 = i.val := by omega
    simp only [ntt, hm, hd, Fin.eta, γ]
  by_cases hpar : idx.val % 2 = 0
  · have hidx : idx = ⟨2 * i.val, by omega⟩ := Fin.ext (by dsimp only [i]; omega)
    rw [hidx, hEven, sum_negacyclicMul_weight]
    simp only [sign_mul_weightEven_add hγ, mul_add, Finset.sum_add_distrib, sum_double_factor,
      sum_double_factor_mul, mulNTTs, Nat.mul_mod_right, ↓reduceIte,
      Nat.mul_div_right _ (by decide : 0 < 2), Fin.eta, hEven, hOdd]
    rfl
  · have hidx : idx = ⟨2 * i.val + 1, by omega⟩ := Fin.ext (by dsimp only [i]; omega)
    have hm : (2 * i.val + 1) % 2 = 1 := by omega
    have hd : (2 * i.val + 1) / 2 = i.val := by omega
    rw [hidx, hOdd, sum_negacyclicMul_weight]
    simp only [sign_mul_weightOdd_add hγ, mul_add, Finset.sum_add_distrib, sum_double_factor,
      mulNTTs, hm, show ¬ (1 : ℕ) = 0 by decide, ↓reduceIte, hd, hEven, hOdd]

/-- `invNtt` maps coordinatewise NTT multiplication `mulNTTs` back to `negacyclicMul`. -/
theorem invNtt_mulNTTs (a b : Fin 256 → ZMod 3329) :
    invNtt (mulNTTs a b) = negacyclicMul (invNtt a) (invNtt b) := by
  have h := congrArg invNtt (ntt_negacyclicMul (invNtt a) (invNtt b))
  simpa only [ntt_invNtt, invNtt_ntt] using h.symm

/-! ### Fast `O(n log n)` Butterfly NTT Evaluators on `List ℕ` -/

/-- Modular exponentiation modulo `3329` on natural numbers for fast kernel NTT evaluation. -/
@[expose] def powMod3329 (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => (b * powMod3329 b e) % 3329

private theorem powMod3329_cast (b e : ℕ) :
    ((powMod3329 b e : ℕ) : ZMod 3329) = (b : ZMod 3329) ^ e := by
  induction e with
  | zero => simp only [powMod3329, Nat.cast_one, pow_zero]
  | succ e ih =>
    simp only [powMod3329, ZMod.natCast_mod, Nat.cast_mul, ih, pow_succ']

/-- Compiler implementation of `powMod3329` via binary square-and-multiply modular exponentiation
(`Nat.powMod`), performing at most `Nat.log2 e + 1` squarings and at most as many modular
multiplications modulo `3329`. -/
def powMod3329Impl (b e : ℕ) : ℕ :=
  Nat.powMod b e 3329

/-- Proved compiler replacement of `powMod3329` by `powMod3329Impl`. -/
@[csimp] theorem powMod3329_eq_powMod3329Impl : @powMod3329 = @powMod3329Impl := by
  funext b e
  have hlt : powMod3329 b e < 3329 := by
    cases e with
    | zero => simp only [powMod3329]; decide
    | succ e => exact Nat.mod_lt _ (by decide)
  have hcast : ((powMod3329 b e : ℕ) : ZMod 3329) = ((b ^ e : ℕ) : ZMod 3329) := by
    rw [powMod3329_cast, Nat.cast_pow]
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt hlt, ZMod.val_natCast] at hval
  rw [hval, powMod3329Impl, Nat.powMod_def]

/-- Split the first `2 * n` entries of a residue list into even- and odd-indexed `n`-entry halves
(zero-padding short tails) in a single linear pass. -/
@[expose] def splitEvenOddN : ℕ → List ℕ → List ℕ × List ℕ
  | 0, _ => ([], [])
  | n + 1, x :: y :: rest =>
    let p := splitEvenOddN n rest
    (x :: p.1, y :: p.2)
  | n + 1, [x] =>
    let p := splitEvenOddN n []
    (x :: p.1, 0 :: p.2)
  | n + 1, [] =>
    let p := splitEvenOddN n []
    (0 :: p.1, 0 :: p.2)

/-- Interleave two equal-length residue lists into even and odd positions in a single pass. -/
@[expose] def interleave : List ℕ → List ℕ → List ℕ
  | x :: xs, y :: ys => x :: y :: interleave xs ys
  | _, _ => []

/-- Recursive radix-2 decimation-in-frequency butterfly on a `2 ^ k`-entry residue list. -/
@[expose] def nttHalfSplit : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _, a => [a.getD 0 0 % 3329]
  | k + 1, e, step, a =>
    let half := 2 ^ k
    let r := powMod3329 17 ((e * half) % 256)
    let lo := a.take half
    let hi := a.drop half
    let left := List.zipWith (fun x y => (x + r * y) % 3329) lo hi
    let right := List.zipWith (fun x y => (x + (3329 - (r * y) % 3329)) % 3329) lo hi
    nttHalfSplit k e (2 * step) left ++ nttHalfSplit k (e + 2 * step) (2 * step) right

/-- Recursive radix-2 Gentleman-Sande inverse butterfly (FIPS 203 Algorithm 10) on a `2 ^ k`-entry
residue list. -/
@[expose] def invNttHalfSplit : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _, a => [a.getD 0 0 % 3329]
  | k + 1, e, step, a =>
    let half := 2 ^ k
    let rInv := powMod3329 17 ((256 - (e * half) % 256) % 256)
    let L := invNttHalfSplit k e (2 * step) (a.take half)
    let R := invNttHalfSplit k (e + 2 * step) (2 * step) (a.drop half)
    List.zipWith (fun x y => (x + y) % 3329) L R ++
      List.zipWith (fun x y => (rInv * (x + (3329 - y % 3329))) % 3329) L R

/-- Fast `O(n log n)` decimation-in-frequency butterfly evaluator for FIPS 203 Algorithm 9 (`NTT`)
on a 256-entry list of natural residues. -/
@[expose] def nttList (f : List ℕ) : List ℕ :=
  let p := splitEvenOddN 128 f
  interleave (nttHalfSplit 7 1 1 p.1) (nttHalfSplit 7 1 1 p.2)

/-- Fast `O(n log n)` Gentleman-Sande inverse butterfly evaluator for FIPS 203 Algorithm 10
(`NTT⁻¹`) on a 256-entry list of natural residues. -/
@[expose] def invNttList (fhat : List ℕ) : List ℕ :=
  let p := splitEvenOddN 128 fhat
  let ev := (invNttHalfSplit 7 1 1 p.1).map fun x => (3303 * x) % 3329
  let od := (invNttHalfSplit 7 1 1 p.2).map fun x => (3303 * x) % 3329
  interleave ev od

/-- Single-pass linear worker for `mulNTTsList` computing `n` consecutive degree-2 products
starting at pair index `i`. -/
@[expose] def mulNTTsAux : ℕ → ℕ → List ℕ → List ℕ → List ℕ
  | 0, _, _, _ => []
  | n + 1, i, a0 :: a1 :: as, b0 :: b1 :: bs =>
    let g := powMod3329 17 (2 * Radix.bitRev 7 i + 1)
    ((a0 * b0 + ((a1 * b1) % 3329) * g) % 3329) ::
    ((a0 * b1 + a1 * b0) % 3329) ::
    mulNTTsAux n (i + 1) as bs
  | n + 1, i, a, b =>
    let a0 := a.getD 0 0
    let a1 := a.getD 1 0
    let b0 := b.getD 0 0
    let b1 := b.getD 1 0
    let g := powMod3329 17 (2 * Radix.bitRev 7 i + 1)
    ((a0 * b0 + ((a1 * b1) % 3329) * g) % 3329) ::
    ((a0 * b1 + a1 * b0) % 3329) ::
    mulNTTsAux n (i + 1) (a.drop 2) (b.drop 2)

/-- Fast `List ℕ` evaluator for FIPS 203 Algorithms 11-12 (`MultiplyNTTs`). -/
@[expose] def mulNTTsList (a b : List ℕ) : List ℕ :=
  mulNTTsAux 128 0 a b

private theorem length_splitEvenOddN : ∀ (n : ℕ) (f : List ℕ),
    (splitEvenOddN n f).1.length = n ∧ (splitEvenOddN n f).2.length = n
  | 0, _ => ⟨rfl, rfl⟩
  | n + 1, _ :: _ :: rest => by
    obtain ⟨h1, h2⟩ := length_splitEvenOddN n rest
    exact ⟨by simp [splitEvenOddN, h1], by simp [splitEvenOddN, h2]⟩
  | n + 1, [_] => by
    obtain ⟨h1, h2⟩ := length_splitEvenOddN n []
    exact ⟨by simp [splitEvenOddN, h1], by simp [splitEvenOddN, h2]⟩
  | n + 1, [] => by
    obtain ⟨h1, h2⟩ := length_splitEvenOddN n []
    exact ⟨by simp [splitEvenOddN, h1], by simp [splitEvenOddN, h2]⟩

private theorem getD_splitEvenOddN : ∀ (n : ℕ) (f : List ℕ) (j : ℕ), j < n →
    (splitEvenOddN n f).1.getD j 0 = f.getD (2 * j) 0 ∧
      (splitEvenOddN n f).2.getD j 0 = f.getD (2 * j + 1) 0
  | 0, _, _, hj => by omega
  | n + 1, x :: y :: rest, 0, _ => by simp [splitEvenOddN]
  | n + 1, x :: y :: rest, j + 1, hj => by
    obtain ⟨h1, h2⟩ := getD_splitEvenOddN n rest j (by omega)
    exact ⟨by simpa [splitEvenOddN, show 2 * (j + 1) = 2 * j + 2 by omega] using h1,
      by simpa [splitEvenOddN, show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega] using h2⟩
  | n + 1, [x], 0, _ => by simp [splitEvenOddN]
  | n + 1, [x], j + 1, hj => by
    obtain ⟨h1, h2⟩ := getD_splitEvenOddN n [] j (by omega)
    exact ⟨by simpa [splitEvenOddN, show 2 * (j + 1) = (2 * j + 1) + 1 by omega] using h1,
      by simpa [splitEvenOddN, show 2 * (j + 1) + 1 = (2 * j + 2) + 1 by omega] using h2⟩
  | n + 1, [], 0, _ => by simp [splitEvenOddN]
  | n + 1, [], j + 1, hj => by
    obtain ⟨h1, h2⟩ := getD_splitEvenOddN n [] j (by omega)
    exact ⟨by simpa [splitEvenOddN] using h1, by simpa [splitEvenOddN] using h2⟩

private theorem length_interleave : ∀ {a b : List ℕ}, a.length = b.length →
    (interleave a b).length = 2 * a.length
  | [], [], _ => rfl
  | _ :: xs, _ :: ys, h => by
    simp only [interleave, List.length_cons] at h ⊢
    rw [length_interleave (by omega)]
    omega
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h

private theorem getD_interleave : ∀ {a b : List ℕ}, a.length = b.length →
    ∀ idx < 2 * a.length,
      (interleave a b).getD idx 0 =
        if idx % 2 = 0 then a.getD (idx / 2) 0 else b.getD (idx / 2) 0
  | [], [], _, _, h => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | [], _ :: _, h, _, _ => by simp at h
  | x :: xs, y :: ys, h, idx, hidx => by
    simp only [List.length_cons] at h hidx
    match idx with
    | 0 => simp [interleave]
    | 1 => simp [interleave]
    | k + 2 =>
      have hk := getD_interleave (by omega : xs.length = ys.length) k (by omega)
      simp only [interleave, List.getD_cons_succ, hk]
      have hm : (k + 2) % 2 = k % 2 := by omega
      have hd : (k + 2) / 2 = k / 2 + 1 := by omega
      simp only [hm, hd, List.getD_cons_succ]

private theorem length_zip_halves (op : ℕ → ℕ → ℕ) {k : ℕ} {a : List ℕ}
    (ha : a.length = 2 ^ (k + 1)) :
    (List.zipWith op (a.take (2 ^ k)) (a.drop (2 ^ k))).length = 2 ^ k := by
  rw [List.length_zipWith, List.length_take, List.length_drop, ha, pow_succ]
  omega

private theorem getD_append_halves {n i : ℕ} (l r : List ℕ) (hl : l.length = n)
    (hr : r.length = n) (hi : i < 2 * n) :
    (l ++ r).getD i 0 = if i < n then l.getD i 0 else r.getD (i - n) 0 := by
  have hlen : i < (l ++ r).length := by
    rw [List.length_append, hl, hr]
    omega
  rw [List.getD_eq_getElem _ _ hlen]
  split_ifs with hlt
  · rw [List.getElem_append_left (by omega), List.getD_eq_getElem _ _ (by omega)]
  · rw [List.getElem_append_right (by omega), List.getD_eq_getElem _ _ (by omega)]
    congr 1
    omega

private theorem length_nttHalfSplit (k e step : ℕ) (a : List ℕ) (ha : a.length = 2 ^ k) :
    (nttHalfSplit k e step a).length = 2 ^ k := by
  induction k generalizing e step a with
  | zero => simp only [nttHalfSplit, List.length_singleton, pow_zero]
  | succ k ih =>
    simp only [nttHalfSplit, List.length_append]
    rw [ih _ _ _ (length_zip_halves _ ha), ih _ _ _ (length_zip_halves _ ha), pow_succ, Nat.mul_two]

private theorem getD_nttHalfSplit_lt (k e step : ℕ) (a : List ℕ) (ha : a.length = 2 ^ k)
    (i : ℕ) (hi : i < 2 ^ k) : (nttHalfSplit k e step a).getD i 0 < 3329 := by
  induction k generalizing e step a i with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [nttHalfSplit, List.getD_cons_zero]
    exact Nat.mod_lt _ (by decide)
  | succ k ih =>
    have hL := length_zip_halves
      (fun x y => (x + powMod3329 17 ((e * 2 ^ k) % 256) * y) % 3329) ha
    have hR := length_zip_halves
      (fun x y => (x + (3329 - powMod3329 17 ((e * 2 ^ k) % 256) * y % 3329)) % 3329) ha
    have hi2 : i < 2 * 2 ^ k := by
      rw [pow_succ] at hi
      omega
    simp only [nttHalfSplit]
    rw [getD_append_halves _ _ (length_nttHalfSplit k e (2 * step) _ hL)
      (length_nttHalfSplit k (e + 2 * step) (2 * step) _ hR) hi2]
    split_ifs with hlt
    · exact ih e (2 * step) _ hL i hlt
    · exact ih (e + 2 * step) (2 * step) _ hR (i - 2 ^ k) (by omega)

private theorem nttZeta_pow_mod_256 (m : ℕ) : nttZeta ^ (m % 256) = nttZeta ^ m := by
  conv_rhs => rw [← Nat.div_add_mod m 256]
  rw [pow_add, pow_mul, nttZeta_pow_256, one_pow, one_mul]

private theorem sum_fin_pow_two_succ {k : ℕ} (F : Fin (2 ^ (k + 1)) → ZMod 3329) :
    ∑ j : Fin (2 ^ (k + 1)), F j =
      ∑ j : Fin (2 ^ k), (F ⟨j.val, by rw [pow_succ]; omega⟩ +
        F ⟨j.val + 2 ^ k, by rw [pow_succ]; omega⟩) := by
  have h1 : ∑ j : Fin (2 ^ (k + 1)), F j =
      ∑ j ∈ Finset.range (2 ^ (k + 1)), if hj : j < 2 ^ (k + 1) then F ⟨j, hj⟩ else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => if hj : j < 2 ^ (k + 1) then F ⟨j, hj⟩ else 0)]
    refine Finset.sum_congr rfl fun j _ => by simp only [j.isLt, ↓reduceDIte, Fin.eta]
  have h2 : ∑ j : Fin (2 ^ k), F ⟨j.val, by rw [pow_succ]; omega⟩ =
      ∑ j ∈ Finset.range (2 ^ k), if hj : j < 2 ^ (k + 1) then F ⟨j, hj⟩ else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => if hj : j < 2 ^ (k + 1) then F ⟨j, hj⟩ else 0)]
    refine Finset.sum_congr rfl fun j _ => by
      have hj : j.val < 2 ^ (k + 1) := by
        rw [pow_succ]
        omega
      simp only [hj, ↓reduceDIte]
  have h3 : ∑ j : Fin (2 ^ k), F ⟨j.val + 2 ^ k, by rw [pow_succ]; omega⟩ =
      ∑ j ∈ Finset.range (2 ^ k),
        if hj : 2 ^ k + j < 2 ^ (k + 1) then F ⟨2 ^ k + j, hj⟩ else 0 := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun j => if hj : 2 ^ k + j < 2 ^ (k + 1) then F ⟨2 ^ k + j, hj⟩ else 0)]
    refine Finset.sum_congr rfl fun j _ => by
      have hj : 2 ^ k + j.val < 2 ^ (k + 1) := by
        rw [pow_succ]
        omega
      simp only [hj, ↓reduceDIte]
      congr 1
      exact Fin.ext (by dsimp only; omega)
  have hsplit : Finset.range (2 ^ (k + 1)) = Finset.range (2 ^ k + 2 ^ k) := by
    congr 1
    rw [pow_succ]
    omega
  rw [Finset.sum_add_distrib, h1, h2, h3, hsplit, Finset.sum_range_add]

private theorem getD_zip_halves (op : ℕ → ℕ → ℕ) {k : ℕ} {a : List ℕ}
    (ha : a.length = 2 ^ (k + 1)) (j : Fin (2 ^ k)) :
    (List.zipWith op (a.take (2 ^ k)) (a.drop (2 ^ k))).getD j.val 0 =
      op (a.getD j.val 0) (a.getD (j.val + 2 ^ k) 0) := by
  have hj1 : j.val < (List.zipWith op (a.take (2 ^ k)) (a.drop (2 ^ k))).length := by
    rw [length_zip_halves op ha]
    exact j.isLt
  have hj2 : j.val < a.length := by
    rw [ha, pow_succ]
    omega
  have hj3 : j.val + 2 ^ k < a.length := by
    rw [ha, pow_succ]
    omega
  rw [List.getD_eq_getElem _ _ hj1, List.getD_eq_getElem _ _ hj2, List.getD_eq_getElem _ _ hj3,
    List.getElem_zipWith, List.getElem_take, List.getElem_drop]
  congr 2
  exact Nat.add_comm (2 ^ k) j.val

private theorem powMod3329_zeta_cast (e k : ℕ) :
    (powMod3329 17 ((e * 2 ^ k) % 256) : ZMod 3329) = nttZeta ^ (e * 2 ^ k) :=
  (powMod3329_cast 17 ((e * 2 ^ k) % 256)).trans (nttZeta_pow_mod_256 (e * 2 ^ k))

private theorem getD_nttHalfSplit_left_zip {k e : ℕ} {a : List ℕ} (ha : a.length = 2 ^ (k + 1))
    (j : Fin (2 ^ k)) :
    let rNat := powMod3329 17 ((e * 2 ^ k) % 256)
    ((List.zipWith (fun x y => (x + rNat * y) % 3329) (a.take (2 ^ k)) (a.drop (2 ^ k))).getD
        j.val 0 : ZMod 3329) =
      (a.getD j.val 0 : ZMod 3329) +
        nttZeta ^ (e * 2 ^ k) * (a.getD (j.val + 2 ^ k) 0 : ZMod 3329) := by
  intro rNat
  rw [getD_zip_halves _ ha j, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
    powMod3329_zeta_cast]

private theorem getD_nttHalfSplit_right_zip {k e : ℕ} {a : List ℕ} (ha : a.length = 2 ^ (k + 1))
    (j : Fin (2 ^ k)) :
    let rNat := powMod3329 17 ((e * 2 ^ k) % 256)
    ((List.zipWith (fun x y => (x + (3329 - (rNat * y) % 3329)) % 3329)
        (a.take (2 ^ k)) (a.drop (2 ^ k))).getD j.val 0 : ZMod 3329) =
      (a.getD j.val 0 : ZMod 3329) -
        nttZeta ^ (e * 2 ^ k) * (a.getD (j.val + 2 ^ k) 0 : ZMod 3329) := by
  intro rNat
  rw [getD_zip_halves _ ha j, ZMod.natCast_mod, Nat.cast_add,
    Nat.cast_sub (le_of_lt (Nat.mod_lt _ (by decide : 0 < 3329))), ZMod.natCast_self,
    ZMod.natCast_mod, Nat.cast_mul, powMod3329_zeta_cast, zero_sub, ← sub_eq_add_neg]

private theorem nttZeta_pow_step_mul {k step br : ℕ} (hks : 2 ^ k * (2 * step) = 128) :
    nttZeta ^ (2 * (2 * step) * br * 2 ^ k) = 1 := by
  have hstep : 2 * (2 * step) * br * 2 ^ k = 256 * br := by
    calc 2 * (2 * step) * br * 2 ^ k = 2 * (2 ^ k * (2 * step)) * br := by ring
      _ = 256 * br := by rw [hks]
  rw [hstep, pow_mul, nttZeta_pow_256, one_pow]

private theorem nttZeta_pow_split_left {k e step br j : ℕ} (hks : 2 ^ k * (2 * step) = 128) :
    nttZeta ^ ((e + 2 * (2 * step) * br) * (j + 2 ^ k)) =
      nttZeta ^ (e * 2 ^ k) * nttZeta ^ ((e + 2 * (2 * step) * br) * j) := by
  rw [mul_add, pow_add, add_mul e _ (2 ^ k), pow_add, nttZeta_pow_step_mul hks, mul_one, mul_comm]

private theorem nttZeta_pow_split_right {k e step br j : ℕ} (hks : 2 ^ k * (2 * step) = 128) :
    nttZeta ^ ((e + 2 * step + 2 * (2 * step) * br) * (j + 2 ^ k)) =
      -(nttZeta ^ (e * 2 ^ k)) * nttZeta ^ ((e + 2 * step + 2 * (2 * step) * br) * j) := by
  have h128 : 2 * step * 2 ^ k = 128 := by linarith
  rw [mul_add, pow_add, add_mul (e + 2 * step) _ (2 ^ k), add_mul e (2 * step) (2 ^ k),
    pow_add, pow_add, h128, nttZeta_pow_128, nttZeta_pow_step_mul hks]
  ring

private theorem bitRev_succ_halves (k : ℕ) (i : Fin (2 ^ k)) :
    Radix.bitRev (k + 1) i.val = Radix.bitRev k i.val * 2 ∧
      Radix.bitRev (k + 1) (i.val + 2 ^ k) = Radix.bitRev k i.val * 2 + 1 :=
  ⟨by simpa only [zero_mul, Nat.zero_add, pow_one, show Radix.bitRev 1 0 = 0 from rfl,
      Nat.add_zero] using Radix.bitRev_add_mul_pow 1 k 0 i.val i.isLt,
   by simpa only [show 1 * 2 ^ k + i.val = i.val + 2 ^ k by omega, pow_one,
      show Radix.bitRev 1 1 = 1 from rfl] using Radix.bitRev_add_mul_pow 1 k 1 i.val i.isLt⟩

private theorem getD_nttHalfSplit (k e step : ℕ) (hks : 2 ^ k * step = 128)
    (a : List ℕ) (ha : a.length = 2 ^ k) (i : ℕ) (hi : i < 2 ^ k) :
    ((nttHalfSplit k e step a).getD i 0 : ZMod 3329) =
      ∑ j : Fin (2 ^ k),
        (a.getD j.val 0 : ZMod 3329) *
          nttZeta ^ ((e + 2 * step * Radix.bitRev k i) * j.val) := by
  induction k generalizing e step a i with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    change ((a.getD 0 0 % 3329 : ℕ) : ZMod 3329) =
      ∑ j : Fin 1,
        (a.getD j.val 0 : ZMod 3329) * nttZeta ^ ((e + 2 * step * Radix.bitRev 0 0) * j.val)
    rw [ZMod.natCast_mod, Fin.sum_univ_one]
    simp only [Fin.val_zero, mul_zero, pow_zero, mul_one]
  | succ k ih =>
    let rNat := powMod3329 17 ((e * 2 ^ k) % 256)
    let left := List.zipWith (fun x y => (x + rNat * y) % 3329) (a.take (2 ^ k)) (a.drop (2 ^ k))
    let right := List.zipWith (fun x y => (x + (3329 - (rNat * y) % 3329)) % 3329)
      (a.take (2 ^ k)) (a.drop (2 ^ k))
    have hL : left.length = 2 ^ k := length_zip_halves _ ha
    have hR : right.length = 2 ^ k := length_zip_halves _ ha
    have hks' : 2 ^ k * (2 * step) = 128 := by
      rw [pow_succ] at hks
      linarith
    have hi2 : i < 2 * 2 ^ k := by
      rw [pow_succ] at hi
      omega
    simp only [nttHalfSplit]
    rw [getD_append_halves _ _ (length_nttHalfSplit k e (2 * step) left hL)
      (length_nttHalfSplit k (e + 2 * step) (2 * step) right hR) hi2]
    split_ifs with hlt
    · rw [ih e (2 * step) hks' left hL i hlt, sum_fin_pow_two_succ]
      have hbr : Radix.bitRev (k + 1) i = Radix.bitRev k i * 2 :=
        (bitRev_succ_halves k ⟨i, hlt⟩).1
      have hexp : e + 2 * step * Radix.bitRev (k + 1) i =
          e + 2 * (2 * step) * Radix.bitRev k i := by
        rw [hbr]
        ring
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [getD_nttHalfSplit_left_zip ha j, hexp, add_mul, nttZeta_pow_split_left hks']
      ring
    · have hi' : i - 2 ^ k < 2 ^ k := by omega
      rw [ih (e + 2 * step) (2 * step) hks' right hR (i - 2 ^ k) hi', sum_fin_pow_two_succ]
      have hbr : Radix.bitRev (k + 1) i = Radix.bitRev k (i - 2 ^ k) * 2 + 1 := by
        simpa only [Nat.sub_add_cancel (Nat.not_lt.mp hlt)] using
          (bitRev_succ_halves k ⟨i - 2 ^ k, hi'⟩).2
      have hexp : e + 2 * step * Radix.bitRev (k + 1) i =
          e + 2 * step + 2 * (2 * step) * Radix.bitRev k (i - 2 ^ k) := by
        rw [hbr]
        ring
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [getD_nttHalfSplit_right_zip ha j, hexp, sub_mul, nttZeta_pow_split_right hks']
      ring

/-- `nttList f` always has length `256`. -/
@[simp] theorem length_nttList (f : List ℕ) : (nttList f).length = 256 := by
  obtain ⟨h1, h2⟩ := length_splitEvenOddN 128 f
  have hev := length_nttHalfSplit 7 1 1 _ h1
  have hod := length_nttHalfSplit 7 1 1 _ h2
  simp only [nttList, length_interleave (hev.trans hod.symm), hev]
  decide

/-- Every entry of `nttList f` lies strictly below `3329`. -/
theorem getD_nttList_lt (f : List ℕ) (idx : ℕ) :
    (nttList f).getD idx 0 < 3329 := by
  by_cases hidx : idx < 256
  · obtain ⟨h1, h2⟩ := length_splitEvenOddN 128 f
    have hev := length_nttHalfSplit 7 1 1 _ h1
    have hod := length_nttHalfSplit 7 1 1 _ h2
    simp only [nttList]
    rw [getD_interleave (hev.trans hod.symm) idx (by rw [hev]; exact hidx)]
    split_ifs
    · exact getD_nttHalfSplit_lt 7 1 1 _ h1 (idx / 2) (by omega)
    · exact getD_nttHalfSplit_lt 7 1 1 _ h2 (idx / 2) (by omega)
  · rw [List.getD_eq_default _ _ (by rw [length_nttList]; omega)]
    decide

/-- **Exact equivalence of fast butterfly `nttList` with `ntt`**: for any residue list `f`,
`nttList f` computes `ntt` coefficientwise in `ZMod 3329`. -/
theorem getD_nttList (f : List ℕ) (idx : Fin 256) :
    ((nttList f).getD idx.val 0 : ZMod 3329) =
      ntt (fun j => (f.getD j.val 0 : ZMod 3329)) idx := by
  obtain ⟨h1, h2⟩ := length_splitEvenOddN 128 f
  have hev := length_nttHalfSplit 7 1 1 _ h1
  have hod := length_nttHalfSplit 7 1 1 _ h2
  simp only [nttList]
  rw [getD_interleave (hev.trans hod.symm) idx.val (by rw [hev]; exact idx.isLt)]
  by_cases hpar : idx.val % 2 = 0
  · rw [ite_eq_left hpar, getD_nttHalfSplit 7 1 1 (by decide) _ h1 (idx.val / 2) (by omega)]
    simp only [ntt, nttRoot]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(getD_splitEvenOddN 128 f j.val j.isLt).1, hpar, Nat.add_zero, ← pow_mul]
    congr 2
    ring
  · have hmod1 : idx.val % 2 = 1 := by omega
    rw [ite_eq_right hpar, getD_nttHalfSplit 7 1 1 (by decide) _ h2 (idx.val / 2) (by omega)]
    simp only [ntt, nttRoot]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(getD_splitEvenOddN 128 f j.val j.isLt).2, hmod1, ← pow_mul]
    congr 2
    ring

private theorem length_invNttHalfSplit (k e step : ℕ) (a : List ℕ) (ha : a.length = 2 ^ k) :
    (invNttHalfSplit k e step a).length = 2 ^ k := by
  induction k generalizing e step a with
  | zero => simp only [invNttHalfSplit, List.length_singleton, pow_zero]
  | succ k ih =>
    have hlo : (a.take (2 ^ k)).length = 2 ^ k := by
      rw [List.length_take, ha, pow_succ]
      omega
    have hhi : (a.drop (2 ^ k)).length = 2 ^ k := by
      rw [List.length_drop, ha, pow_succ]
      omega
    simp only [invNttHalfSplit, List.length_append, List.length_zipWith, ih _ _ _ hlo, ih _ _ _ hhi,
      min_self, pow_succ, Nat.mul_two]

private theorem nttZeta_inv_pow_eq (m : ℕ) :
    nttZeta ^ ((256 - m % 256) % 256) * nttZeta ^ m = 1 := by
  rw [← nttZeta_pow_mod_256 m, ← pow_add]
  by_cases h0 : m % 256 = 0
  · simp [h0]
  · have hlt : m % 256 < 256 := Nat.mod_lt m (by decide)
    have hsub : (256 - m % 256) % 256 = 256 - m % 256 := Nat.mod_eq_of_lt (by omega)
    rw [hsub, show 256 - m % 256 + m % 256 = 256 by omega, nttZeta_pow_256]

private theorem nttZeta_pow_256_sub_mul (x m : ℕ) :
    nttZeta ^ ((256 - x % 256) * m) * nttZeta ^ (x * m) = 1 := by
  have hmod : nttZeta ^ (x * m) = nttZeta ^ ((x % 256) * m) := by
    rw [pow_mul, ← nttZeta_pow_mod_256 x, ← pow_mul]
  rw [hmod, ← pow_add, ← add_mul,
    show 256 - x % 256 + x % 256 = 256 by
      have := Nat.mod_lt x (by decide : 0 < 256)
      omega,
    pow_mul, nttZeta_pow_256, one_pow]

private theorem nttZeta_inv_step_of_mul {a x m j : ℕ} {c : ZMod 3329}
    (hmul : c * nttZeta ^ (x * m) = 1) (ha : a = x) :
    c * nttZeta ^ ((256 - a % 256) * j) = nttZeta ^ ((256 - a % 256) * (j + m)) := by
  subst ha
  have heq : c = nttZeta ^ ((256 - a % 256) * m) := by
    calc c = c * (nttZeta ^ (a * m) * nttZeta ^ ((256 - a % 256) * m)) := by
            rw [mul_comm (nttZeta ^ (a * m)), nttZeta_pow_256_sub_mul a m, mul_one]
      _ = nttZeta ^ ((256 - a % 256) * m) := by rw [← mul_assoc, hmul, one_mul]
  rw [mul_add, pow_add, heq, mul_comm]

private theorem nttZeta_inv_step_left {k e step br j : ℕ} (hks : 2 ^ k * (2 * step) = 128) :
    nttZeta ^ ((256 - (e * 2 ^ k) % 256) % 256) *
        nttZeta ^ ((256 - (e + 2 * (2 * step) * br) % 256) * j) =
      nttZeta ^ ((256 - (e + 2 * (2 * step) * br) % 256) * (j + 2 ^ k)) :=
  nttZeta_inv_step_of_mul (by
    rw [add_mul, pow_add, nttZeta_pow_step_mul hks, mul_one]
    exact nttZeta_inv_pow_eq (e * 2 ^ k)) rfl

private theorem nttZeta_inv_step_right {k e step br j : ℕ} (hks : 2 ^ k * (2 * step) = 128) :
    -(nttZeta ^ ((256 - (e * 2 ^ k) % 256) % 256)) *
        nttZeta ^ ((256 - (e + 2 * step + 2 * (2 * step) * br) % 256) * j) =
      nttZeta ^ ((256 - (e + 2 * step + 2 * (2 * step) * br) % 256) * (j + 2 ^ k)) :=
  nttZeta_inv_step_of_mul (by
    have h128 : 2 * step * 2 ^ k = 128 := by linarith
    rw [add_mul, add_mul, pow_add, pow_add, h128, nttZeta_pow_128, nttZeta_pow_step_mul hks,
      mul_one, mul_neg, mul_one, neg_mul_neg]
    exact nttZeta_inv_pow_eq (e * 2 ^ k)) rfl

private theorem getD_zipWith_eq (op : ℕ → ℕ → ℕ) {n j : ℕ} {L R : List ℕ}
    (hL : L.length = n) (hR : R.length = n) (hj : j < n) :
    (List.zipWith op L R).getD j 0 = op (L.getD j 0) (R.getD j 0) := by
  have hjZ : j < (List.zipWith op L R).length := by
    simp only [List.length_zipWith, hL, hR, min_self, hj]
  rw [List.getD_eq_getElem _ _ hjZ, List.getElem_zipWith,
    ← List.getD_eq_getElem L 0 (by omega), ← List.getD_eq_getElem R 0 (by omega)]

private theorem getD_take_drop_half {a : List ℕ} {n : ℕ} (ha : a.length = 2 ^ (n + 1))
    (i : Fin (2 ^ n)) :
    (a.take (2 ^ n)).getD i.val 0 = a.getD i.val 0 ∧
      (a.drop (2 ^ n)).getD i.val 0 = a.getD (i.val + 2 ^ n) 0 := by
  have hlo : i.val < (a.take (2 ^ n)).length := by
    rw [List.length_take, ha, pow_succ]
    omega
  have hhi : i.val < (a.drop (2 ^ n)).length := by
    rw [List.length_drop, ha, pow_succ]
    omega
  have ha1 : i.val < a.length := by
    rw [ha, pow_succ]
    omega
  have ha2 : i.val + 2 ^ n < a.length := by
    rw [ha, pow_succ]
    omega
  constructor
  · rw [List.getD_eq_getElem _ _ hlo, List.getElem_take, List.getD_eq_getElem _ _ ha1]
  · rw [List.getD_eq_getElem _ _ hhi, List.getElem_drop, List.getD_eq_getElem _ _ ha2]
    simp only [Nat.add_comm]

private theorem getD_invNttHalfSplit (k e step : ℕ) (hks : 2 ^ k * step = 128)
    (a : List ℕ) (ha : a.length = 2 ^ k) (j : ℕ) (hj : j < 2 ^ k) :
    ((invNttHalfSplit k e step a).getD j 0 : ZMod 3329) =
      ∑ i : Fin (2 ^ k),
        (a.getD i.val 0 : ZMod 3329) *
          nttZeta ^ ((256 - (e + 2 * step * Radix.bitRev k i.val) % 256) * j) := by
  induction k generalizing e step a j with
  | zero =>
    obtain rfl : j = 0 := by omega
    change ((a.getD 0 0 % 3329 : ℕ) : ZMod 3329) = ∑ i : Fin 1, (a.getD i.val 0 : ZMod 3329) * _
    rw [ZMod.natCast_mod, Fin.sum_univ_one]
    simp only [Fin.val_zero, mul_zero, pow_zero, mul_one]
  | succ k ih =>
    have hlo : (a.take (2 ^ k)).length = 2 ^ k := by
      rw [List.length_take, ha, pow_succ]
      omega
    have hhi : (a.drop (2 ^ k)).length = 2 ^ k := by
      rw [List.length_drop, ha, pow_succ]
      omega
    have hks' : 2 ^ k * (2 * step) = 128 := by
      rw [pow_succ] at hks
      linarith
    have hj2 : j < 2 * 2 ^ k := by
      rw [pow_succ] at hj
      omega
    let L := invNttHalfSplit k e (2 * step) (a.take (2 ^ k))
    let R := invNttHalfSplit k (e + 2 * step) (2 * step) (a.drop (2 ^ k))
    have hL : L.length = 2 ^ k := length_invNttHalfSplit k e (2 * step) _ hlo
    have hR : R.length = 2 ^ k := length_invNttHalfSplit k (e + 2 * step) (2 * step) _ hhi
    have hExp (i : Fin (2 ^ k)) :
        e + 2 * step * Radix.bitRev (k + 1) i.val = e + 2 * (2 * step) * Radix.bitRev k i.val ∧
        e + 2 * step * Radix.bitRev (k + 1) (i.val + 2 ^ k) =
          e + 2 * step + 2 * (2 * step) * Radix.bitRev k i.val := by
      obtain ⟨hbL, hbR⟩ := bitRev_succ_halves k i
      rw [hbL, hbR]
      exact ⟨by ring, by ring⟩
    simp only [invNttHalfSplit]
    rw [getD_append_halves _ _ (by simp only [List.length_zipWith, L, R, hL, hR, min_self])
      (by simp only [List.length_zipWith, L, R, hL, hR, min_self]) hj2, sum_fin_pow_two_succ]
    split_ifs with hlt
    · rw [getD_zipWith_eq _ hL hR hlt, ZMod.natCast_mod, Nat.cast_add,
        ih e (2 * step) hks' _ hlo j hlt, ih (e + 2 * step) (2 * step) hks' _ hhi j hlt,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(getD_take_drop_half ha i).1, (getD_take_drop_half ha i).2, (hExp i).1, (hExp i).2]
    · have hj' : j - 2 ^ k < 2 ^ k := by omega
      rw [getD_zipWith_eq _ hL hR hj', ZMod.natCast_mod, Nat.cast_mul, powMod3329_cast,
        Nat.cast_add, Nat.cast_sub (le_of_lt (Nat.mod_lt _ (by decide))), ZMod.natCast_self,
        zero_sub, ZMod.natCast_mod, ← sub_eq_add_neg,
        ih e (2 * step) hks' _ hlo (j - 2 ^ k) hj',
        ih (e + 2 * step) (2 * step) hks' _ hhi (j - 2 ^ k) hj',
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(getD_take_drop_half ha i).1, (getD_take_drop_half ha i).2, (hExp i).1, (hExp i).2,
        Nat.cast_ofNat]
      conv_rhs => rw [show j = (j - 2 ^ k) + 2 ^ k by omega]
      rw [show (17 : ZMod 3329) = nttZeta from rfl, ← nttZeta_inv_step_left hks',
        ← nttZeta_inv_step_right hks']
      ring

private theorem invNttList_halves_length (fhat : List ℕ) :
    let ev := invNttHalfSplit 7 1 1 (splitEvenOddN 128 fhat).1
    let od := invNttHalfSplit 7 1 1 (splitEvenOddN 128 fhat).2
    ev.length = 2 ^ 7 ∧ od.length = 2 ^ 7 ∧
      (ev.map fun x => (3303 * x) % 3329).length = (od.map fun x => (3303 * x) % 3329).length := by
  obtain ⟨h1, h2⟩ := length_splitEvenOddN 128 fhat
  have hev := length_invNttHalfSplit 7 1 1 _ h1
  have hod := length_invNttHalfSplit 7 1 1 _ h2
  exact ⟨hev, hod, by simp only [List.length_map, hev, hod]⟩

/-- `invNttList fhat` always has length `256`. -/
@[simp] theorem length_invNttList (fhat : List ℕ) :
    (invNttList fhat).length = 256 := by
  obtain ⟨hev, _, heq⟩ := invNttList_halves_length fhat
  dsimp only [invNttList]
  rw [length_interleave heq, List.length_map, hev]
  decide

/-- Every entry of `invNttList fhat` lies strictly below `3329`. -/
theorem getD_invNttList_lt (fhat : List ℕ) (idx : ℕ) :
    (invNttList fhat).getD idx 0 < 3329 := by
  by_cases hidx : idx < 256
  · obtain ⟨hev, hod, heq⟩ := invNttList_halves_length fhat
    dsimp only [invNttList]
    rw [getD_interleave heq idx (by simp only [List.length_map, hev]; exact hidx)]
    split_ifs
    · rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, hev]; omega), List.getElem_map]
      exact Nat.mod_lt _ (by decide)
    · rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, hod]; omega), List.getElem_map]
      exact Nat.mod_lt _ (by decide)
  · rw [List.getD_eq_default _ _ (by rw [length_invNttList]; omega)]
    decide

/-- **Exact equivalence of fast butterfly `invNttList` with `invNtt`**: for any residue list
`fhat`, `invNttList fhat` computes `invNtt` coefficientwise in `ZMod 3329`. -/
theorem getD_invNttList (fhat : List ℕ) (idx : Fin 256) :
    ((invNttList fhat).getD idx.val 0 : ZMod 3329) =
      invNtt (fun i => (fhat.getD i.val 0 : ZMod 3329)) idx := by
  obtain ⟨h1, h2⟩ := length_splitEvenOddN 128 fhat
  have hroot (i : Fin 128) :
      nttZeta ^ ((256 - (1 + 2 * 1 * Radix.bitRev 7 i.val) % 256) * (idx.val / 2)) =
        nttRootInv i ^ (idx.val / 2) := by
    have hlt : 1 + 2 * 1 * Radix.bitRev 7 i.val < 256 := by
      have := Radix.bitRev_lt 7 i.val
      omega
    rw [Nat.mod_eq_of_lt hlt, nttRootInv, ← pow_mul]
    exact congrArg (nttZeta ^ ·) (congrArg (· * (idx.val / 2)) (by omega))
  have hmap (l : List ℕ) (hl : l.length = 2 ^ 7) :
      (l.map fun x => (3303 * x) % 3329).getD (idx.val / 2) 0 =
        (3303 * l.getD (idx.val / 2) 0) % 3329 := by
    have hlt : idx.val / 2 < l.length := by omega
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hlt), List.getElem_map,
      List.getD_eq_getElem l 0 hlt]
  have hEvEq := getD_invNttHalfSplit 7 1 1 (by decide) _ h1 (idx.val / 2) (by omega)
  have hOdEq := getD_invNttHalfSplit 7 1 1 (by decide) _ h2 (idx.val / 2) (by omega)
  obtain ⟨hev, hod, heq⟩ := invNttList_halves_length fhat
  dsimp only [invNttList]
  rw [getD_interleave heq idx.val (by simp only [List.length_map, hev]; exact idx.isLt)]
  by_cases hpar : idx.val % 2 = 0
  · rw [ite_eq_left hpar, hmap _ hev, ZMod.natCast_mod, Nat.cast_mul, hEvEq]
    simp only [invNtt, Nat.cast_ofNat]
    refine congrArg ((3303 : ZMod 3329) * ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [(getD_splitEvenOddN 128 fhat i.val i.isLt).1, hpar, Nat.add_zero, hroot i]
  · have hmod1 : idx.val % 2 = 1 := by omega
    rw [ite_eq_right hpar, hmap _ hod, ZMod.natCast_mod, Nat.cast_mul, hOdEq]
    simp only [invNtt, Nat.cast_ofNat]
    refine congrArg ((3303 : ZMod 3329) * ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [(getD_splitEvenOddN 128 fhat i.val i.isLt).2, hmod1, hroot i]

private theorem mulNTTsAux_succ (n i : ℕ) (a b : List ℕ) :
    mulNTTsAux (n + 1) i a b =
      ((a.getD 0 0 * b.getD 0 0 +
        ((a.getD 1 0 * b.getD 1 0) % 3329) * powMod3329 17 (2 * Radix.bitRev 7 i + 1)) % 3329) ::
      ((a.getD 0 0 * b.getD 1 0 + a.getD 1 0 * b.getD 0 0) % 3329) ::
      mulNTTsAux n (i + 1) (a.drop 2) (b.drop 2) := by
  cases a with
  | nil => rfl
  | cons a0 a' =>
    cases a' with
    | nil => rfl
    | cons a1 as =>
      cases b with
      | nil => rfl
      | cons b0 b' =>
        cases b' with
        | nil => rfl
        | cons b1 bs => rfl

private theorem length_mulNTTsAux : ∀ (n i : ℕ) (a b : List ℕ),
    (mulNTTsAux n i a b).length = 2 * n
  | 0, _, _, _ => rfl
  | n + 1, i, a, b => by
    rw [mulNTTsAux_succ, List.length_cons, List.length_cons, length_mulNTTsAux n (i + 1)]
    omega

/-- `mulNTTsList a b` always has length `256`. -/
@[simp] theorem length_mulNTTsList (a b : List ℕ) :
    (mulNTTsList a b).length = 256 :=
  length_mulNTTsAux 128 0 a b

private theorem getD_mulNTTsAux : ∀ (n i : ℕ) (a b : List ℕ) (idx : ℕ), idx < 2 * n →
    (mulNTTsAux n i a b).getD idx 0 =
      let p := idx / 2
      let a0 := a.getD (2 * p) 0
      let a1 := a.getD (2 * p + 1) 0
      let b0 := b.getD (2 * p) 0
      let b1 := b.getD (2 * p + 1) 0
      if idx % 2 = 0 then
        (a0 * b0 + ((a1 * b1) % 3329) * powMod3329 17 (2 * Radix.bitRev 7 (i + p) + 1)) % 3329
      else (a0 * b1 + a1 * b0) % 3329
  | 0, _, _, _, _, h => by omega
  | n + 1, i, a, b, idx, hidx => by
    rw [mulNTTsAux_succ]
    match idx with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      simp only [List.getD_cons_succ, getD_mulNTTsAux n (i + 1) (a.drop 2) (b.drop 2) k (by omega)]
      have hm : (k + 2) % 2 = k % 2 := by omega
      have hd : (k + 2) / 2 = k / 2 + 1 := by omega
      have hdrop (l : List ℕ) (m : ℕ) : (l.drop 2).getD m 0 = l.getD (m + 2) 0 := by
        cases l with
        | nil => simp
        | cons _ l' =>
          cases l' with
          | nil => simp
          | cons _ ls => simp
      simp only [hm, hd, hdrop, show 2 * (k / 2) + 2 = 2 * (k / 2 + 1) by omega,
        show 2 * (k / 2) + 1 + 2 = 2 * (k / 2 + 1) + 1 by omega,
        show i + 1 + k / 2 = i + (k / 2 + 1) by omega]

/-- **Exact equivalence of `mulNTTsList` with `mulNTTs`**: `mulNTTsList a b` computes `mulNTTs`
coefficientwise in `ZMod 3329`. -/
theorem getD_mulNTTsList (a b : List ℕ) (idx : Fin 256) :
    ((mulNTTsList a b).getD idx.val 0 : ZMod 3329) =
      mulNTTs (fun j => (a.getD j.val 0 : ZMod 3329))
        (fun j => (b.getD j.val 0 : ZMod 3329)) idx := by
  rw [mulNTTsList, getD_mulNTTsAux 128 0 a b idx.val idx.isLt]
  simp only [Nat.zero_add, mulNTTs]
  split_ifs
  · simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, powMod3329_cast, nttRoot, nttZeta,
      Nat.cast_ofNat]
  · simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]

/-! ### Materialized `Vector`-Backed `@[csimp]` Bridges for `ntt`, `invNtt`, and `mulNTTs` -/

private def listToZModVec (l : List ℕ) (hl : l.length = 256) : Vector (ZMod 3329) 256 :=
  ⟨(l.map fun x : ℕ => (x : ZMod 3329)).toArray, by simp only [List.size_toArray,
    List.length_map, hl]⟩

private theorem getElem_listToZModVec {l : List ℕ} (hl : l.length = 256) (idx : Fin 256) :
    (listToZModVec l hl)[idx.val] = (l.getD idx.val 0 : ZMod 3329) := by
  have hlt : idx.val < l.length := by
    rw [hl]
    exact idx.isLt
  simp only [listToZModVec, Vector.getElem_mk, List.getElem_toArray, List.getElem_map,
    List.getD_eq_getElem l 0 hlt]

private theorem ofFn_zmod_val_getD (f : Fin 256 → ZMod 3329) :
    (fun j : Fin 256 =>
      ((List.ofFn fun i : Fin 256 => (f i).val).getD j.val 0 : ZMod 3329)) = f := by
  funext j
  have hlt : j.val < (List.ofFn fun i : Fin 256 => (f i).val).length := by
    rw [List.length_ofFn]
    exact j.isLt
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_ofFn, ZMod.natCast_zmod_val]

/-- Materialized 256-entry `Vector` evaluator for `ntt`, running `nttList` once. -/
@[noinline] def nttVec (f : Fin 256 → ZMod 3329) : Vector (ZMod 3329) 256 :=
  listToZModVec (nttList (List.ofFn fun i : Fin 256 => (f i).val)) (length_nttList _)

/-- Materialized `Vector`-backed compiler implementation of `ntt`. -/
@[expose, macro_inline] def nttImpl (f : Fin 256 → ZMod 3329) : Fin 256 → ZMod 3329 :=
  have v := nttVec f
  fun idx => v[idx.val]

/-- Proved compiler replacement of `ntt` by the 7-stage radix-2 butterfly implementation
`nttImpl`. -/
@[csimp] theorem ntt_eq_nttImpl : @ntt = @nttImpl := by
  funext f idx
  simpa only [nttImpl, nttVec, getElem_listToZModVec, ofFn_zmod_val_getD] using
    (getD_nttList (List.ofFn fun i : Fin 256 => (f i).val) idx).symm

/-- Materialized 256-entry `Vector` evaluator for `invNtt`, running `invNttList` once. -/
@[noinline] def invNttVec (fhat : Fin 256 → ZMod 3329) : Vector (ZMod 3329) 256 :=
  listToZModVec (invNttList (List.ofFn fun i : Fin 256 => (fhat i).val)) (length_invNttList _)

/-- Materialized `Vector`-backed compiler implementation of `invNtt`. -/
@[expose, macro_inline] def invNttImpl (fhat : Fin 256 → ZMod 3329) : Fin 256 → ZMod 3329 :=
  have v := invNttVec fhat
  fun idx => v[idx.val]

/-- Proved compiler replacement of `invNtt` by the 7-stage radix-2 butterfly implementation
`invNttImpl`. -/
@[csimp] theorem invNtt_eq_invNttImpl : @invNtt = @invNttImpl := by
  funext fhat idx
  simpa only [invNttImpl, invNttVec, getElem_listToZModVec, ofFn_zmod_val_getD] using
    (getD_invNttList (List.ofFn fun i : Fin 256 => (fhat i).val) idx).symm

/-- Materialized 256-entry `Vector` evaluator for `mulNTTs`, running `mulNTTsList` once. -/
@[noinline] def mulNTTsVec (a b : Fin 256 → ZMod 3329) : Vector (ZMod 3329) 256 :=
  listToZModVec
    (mulNTTsList (List.ofFn fun i : Fin 256 => (a i).val)
      (List.ofFn fun i : Fin 256 => (b i).val))
    (length_mulNTTsList _ _)

/-- Materialized `Vector`-backed compiler implementation of `mulNTTs`. -/
@[expose, macro_inline] def mulNTTsImpl (a b : Fin 256 → ZMod 3329) : Fin 256 → ZMod 3329 :=
  have v := mulNTTsVec a b
  fun idx => v[idx.val]

/-- Proved compiler replacement of `mulNTTs` by the materialized implementation `mulNTTsImpl`. -/
@[csimp] theorem mulNTTs_eq_mulNTTsImpl : @mulNTTs = @mulNTTsImpl := by
  funext a b idx
  simpa only [mulNTTsImpl, mulNTTsVec, getElem_listToZModVec, ofFn_zmod_val_getD] using
    (getD_mulNTTsList (List.ofFn fun i : Fin 256 => (a i).val)
      (List.ofFn fun i : Fin 256 => (b i).val) idx).symm

/-! ### Standard-Parameter Wrappers (`Fin P.n → ZMod P.q`) -/

/-- Equivalence transporting `Fin P.n → ZMod P.q` to `Fin 256 → ZMod 3329` for standard ML-KEM
parameters `P.IsStandard`. -/
@[expose] def polyToStandard {P : Params} (h : P.IsStandard) :
    (Fin P.n → ZMod P.q) ≃ (Fin 256 → ZMod 3329) :=
  (finCongr h.bounds.1).arrowCongr (ZMod.ringEquivCongr h.bounds.2.1).toEquiv

/-- Standard-parameter FIPS 203 `NTT` on `Fin P.n → ZMod P.q`. -/
@[expose] def nttPoly {P : Params} (h : P.IsStandard) (f : Fin P.n → ZMod P.q) :
    Fin P.n → ZMod P.q :=
  (polyToStandard h).symm (ntt (polyToStandard h f))

/-- Materialized `Vector`-backed compiler implementation of `nttPoly`. -/
@[expose, macro_inline] def nttPolyImpl {P : Params} (h : P.IsStandard) (f : Fin P.n → ZMod P.q) :
    Fin P.n → ZMod P.q :=
  have v := nttVec (polyToStandard h f)
  fun idx => (ZMod.ringEquivCongr h.bounds.2.1).symm v[(finCongr h.bounds.1 idx).val]

/-- Proved compiler replacement of `nttPoly` by the materialized implementation `nttPolyImpl`. -/
@[csimp] theorem nttPoly_eq_nttPolyImpl : @nttPoly = @nttPolyImpl := by
  funext P h f idx
  change (ZMod.ringEquivCongr h.bounds.2.1).symm
      (ntt (polyToStandard h f) (finCongr h.bounds.1 idx)) =
    (ZMod.ringEquivCongr h.bounds.2.1).symm
      (nttImpl (polyToStandard h f) (finCongr h.bounds.1 idx))
  rw [ntt_eq_nttImpl]

/-- Standard-parameter FIPS 203 `NTT⁻¹` on `Fin P.n → ZMod P.q`. -/
@[expose] def invNttPoly {P : Params} (h : P.IsStandard) (fhat : Fin P.n → ZMod P.q) :
    Fin P.n → ZMod P.q :=
  (polyToStandard h).symm (invNtt (polyToStandard h fhat))

/-- Materialized `Vector`-backed compiler implementation of `invNttPoly`. -/
@[expose, macro_inline] def invNttPolyImpl {P : Params} (h : P.IsStandard)
    (fhat : Fin P.n → ZMod P.q) : Fin P.n → ZMod P.q :=
  have v := invNttVec (polyToStandard h fhat)
  fun idx => (ZMod.ringEquivCongr h.bounds.2.1).symm v[(finCongr h.bounds.1 idx).val]

/-- Proved compiler replacement of `invNttPoly` by the materialized implementation
`invNttPolyImpl`. -/
@[csimp] theorem invNttPoly_eq_invNttPolyImpl : @invNttPoly = @invNttPolyImpl := by
  funext P h fhat idx
  change (ZMod.ringEquivCongr h.bounds.2.1).symm
      (invNtt (polyToStandard h fhat) (finCongr h.bounds.1 idx)) =
    (ZMod.ringEquivCongr h.bounds.2.1).symm
      (invNttImpl (polyToStandard h fhat) (finCongr h.bounds.1 idx))
  rw [invNtt_eq_invNttImpl]

/-- Left inverse on standard parameters: `invNttPoly h (nttPoly h f) = f`. -/
@[simp] theorem invNttPoly_nttPoly {P : Params} (h : P.IsStandard)
    (f : Fin P.n → ZMod P.q) : invNttPoly h (nttPoly h f) = f := by
  simp only [invNttPoly, nttPoly, Equiv.apply_symm_apply, invNtt_ntt, Equiv.symm_apply_apply]

/-- Right inverse on standard parameters: `nttPoly h (invNttPoly h fhat) = fhat`. -/
@[simp] theorem nttPoly_invNttPoly {P : Params} (h : P.IsStandard)
    (fhat : Fin P.n → ZMod P.q) : nttPoly h (invNttPoly h fhat) = fhat := by
  simp only [invNttPoly, nttPoly, Equiv.apply_symm_apply, ntt_invNtt, Equiv.symm_apply_apply]

private theorem polyToStandard_eq_id {k η₁ η₂ du dv : ℕ}
    (h : ({ n := 256, q := 3329, k, η₁, η₂, du, dv } : Params).IsStandard)
    (f : Fin 256 → ZMod 3329) : polyToStandard h f = f := by
  funext idx
  simp only [polyToStandard, Equiv.arrowCongr_apply, Function.comp_apply, ZMod.ringEquivCongr_refl,
    RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv, RingEquiv.refl_apply, finCongr_refl,
    Equiv.refl_symm, Equiv.refl_apply]

private theorem polyToStandard_symm_eq_id {k η₁ η₂ du dv : ℕ}
    (h : ({ n := 256, q := 3329, k, η₁, η₂, du, dv } : Params).IsStandard)
    (g : Fin 256 → ZMod 3329) : (polyToStandard h).symm g = g := by
  apply (polyToStandard h).injective
  rw [Equiv.apply_symm_apply, polyToStandard_eq_id]

/-- When `P.n = 256` and `P.q = 3329` definitionally, `nttPoly h` coincides with `ntt`. -/
theorem nttPoly_eq_ntt {k η₁ η₂ du dv : ℕ}
    (h : ({ n := 256, q := 3329, k, η₁, η₂, du, dv } : Params).IsStandard)
    (f : Fin 256 → ZMod 3329) : nttPoly h f = ntt f := by
  rw [nttPoly, polyToStandard_eq_id, polyToStandard_symm_eq_id]

/-- When `P.n = 256` and `P.q = 3329` definitionally, `invNttPoly h` coincides with `invNtt`. -/
theorem invNttPoly_eq_invNtt {k η₁ η₂ du dv : ℕ}
    (h : ({ n := 256, q := 3329, k, η₁, η₂, du, dv } : Params).IsStandard)
    (fhat : Fin 256 → ZMod 3329) : invNttPoly h fhat = invNtt fhat := by
  rw [invNttPoly, polyToStandard_eq_id, polyToStandard_symm_eq_id]

/-- The NTT of the unit constant polynomial `1` (`fun j => if j.val = 0 then 1 else 0`) is `1` on
even indices and `0` on odd indices. -/
theorem ntt_unitPoly (idx : Fin 256) :
    ntt (fun j => if j.val = 0 then 1 else 0) idx = if idx.val % 2 = 0 then 1 else 0 := by
  simp only [ntt]
  by_cases hpar : idx.val % 2 = 0
  · rw [ite_eq_left hpar, Finset.sum_eq_single ⟨0, by decide⟩]
    · simp only [mul_zero, hpar, add_zero, ↓reduceIte, pow_zero, mul_one]
    · intro j _ hj
      have hj0 : 2 * j.val + idx.val % 2 ≠ 0 := fun h2 => hj (Fin.ext (by dsimp only; omega))
      simp only [hj0, ↓reduceIte, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hpar]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : 2 * j.val + idx.val % 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte, zero_mul]

/-! ### Concrete Positive and Boundary Witnesses -/

section Witnesses

private example :
    let t0 : Fin 256 → ZMod 3329 := fun j => if j.val = 0 then 1 else 0
    let unitList : List ℕ := 1 :: List.replicate 255 0
    let h768 : mlkem768.IsStandard := Or.inr (Or.inl rfl)
    -- Positive witness: NTT(1) = (1, 0, 1, 0, ..., 1, 0), invNtt recovers t0, standard-parameter
    -- bridges agree with ntt/invNtt, and fast butterfly round-trips
    ntt t0 ⟨0, by decide⟩ = 1 ∧
    ntt t0 ⟨1, by decide⟩ = 0 ∧
    ntt t0 ⟨2, by decide⟩ = 1 ∧
    invNtt (ntt t0) = t0 ∧
    nttPoly h768 t0 = ntt t0 ∧
    invNttPoly h768 (ntt t0) = t0 ∧
    invNttList (nttList unitList) = unitList ∧
    -- Boundary witness: NTT is non-trivial (ntt t0 ≠ t0 at coefficient 2)
    ntt t0 ≠ t0 := by
  intro t0 unitList h768
  have h2 : ntt t0 ⟨2, by decide⟩ = 1 := by
    rw [ntt_unitPoly]
    decide
  refine ⟨by rw [ntt_unitPoly]; decide, by rw [ntt_unitPoly]; decide, h2, invNtt_ntt t0,
    nttPoly_eq_ntt h768 t0, (invNttPoly_eq_invNtt h768 (ntt t0)).trans (invNtt_ntt t0),
    by decide +kernel, fun heq => ?_⟩
  have h2eq := congrFun heq ⟨2, by decide⟩
  rw [h2] at h2eq
  exact absurd h2eq (by decide)

end Witnesses

end Cslib.Crypto.MLKEM
