/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.Prime.Defs
import CslibFrontier.Foundations.Algebra.Group.ZPowCoprime
import CslibFrontier.Foundations.Data.Finset.ApplyUpdate
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Catalano–Fiore vector commitments: the fixed-group algebraic core

This module contains the algebraic identities behind the RSA-based vector commitment of Catalano
and Fiore (PKC 2013), stated in an arbitrary commutative group `G`. The concrete `(ZMod N)ˣ`
instantiation, uniform polynomial-time certificates, and computational position-binding reductions
from `RSAOneWay`, `RSAUnitOneWay`, and `StrongRSA` live in
`CslibFrontier/Crypto/Protocols/CatalanoFioreVC/RSA.lean`.

The scheme commits to a vector `m : Fin q → ℤ` with a base `a : G` and public exponents
`e : Fin q → ℕ` (distinct primes in the scheme). With `S i = a ^ ∏_{j ≠ i} e j` (`gen`), the
commitment is `C = ∏_j S j ^ m j` (`commit`), the opening at position `i` is
`Λ = ∏_{j ≠ i} (a ^ ∏_{k ≠ i, j} e k) ^ m j` (`openAt`), the raw algebraic equation is
`Λ ^ e i * S i ^ m i = C` (`VerifyEq`), and the verifier predicate (`Verify`, with computable
`Decidable` instance) enforces the message range `0 ≤ m i < e i` together with `VerifyEq`. In a
fixed group:

* `verify_openAt`: honest openings verify whenever `m i ∈ [0, e i)`.
* `updateCommit_commit`, `updateOpen_openAt`, `VerifyEq.update`, `Verify.update`: changing position
  `j` by `δ` updates the commitment by the factor `S j ^ δ` and every opening at `i ≠ j` by the
  factor `(a ^ ∏_{k ≠ i, j} e k) ^ δ`; the openings at `j` are unchanged. The update preserves
  `VerifyEq` unconditionally and preserves `Verify` whenever an updated coordinate stays in
  `[0, e i)`, without knowledge of the rest of the vector.
* `extractRoot_pow`: two solutions of `VerifyEq` for the same commitment at the same position `i`
  and messages `m₁`, `m₂` yield an explicit `e i`-th root of `a` (`extractRoot`), by Bézout's
  identity, when `e i` is coprime to `∏_{j ≠ i} e j` and to `m₁ - m₂`. This is the algebraic step
  behind position binding; turning it into a security statement needs a hardness assumption on
  roots, which is not part of this module. For pairwise coprime exponents, a prime `e i`, and two
  `Verify`-accepting openings to distinct messages, the range check built into `Verify` directly
  supplies `0 ≤ m₁, m₂ < e i` (`extractRoot_pow_of_prime`).
* `commit_add`, `openAt_add`: commitments and openings are additively homomorphic in the vector.

## Scope

The statements are exact identities in an arbitrary commutative group. No hardness assumption is
stated, and no security reduction or efficiency claim is made. No theorem or page numbers of the
paper are cited. Messages are integers: the raw equation `VerifyEq` admits shifts by multiples of
`e i`, so `Verify` enforces `0 ≤ mi < e i`, guaranteeing that distinct accepted messages differ by
an amount coprime to any prime `e i`.

## Main definitions

* `Cslib.Crypto.Protocols.CatalanoFioreVC.prodExcept`, `prodExceptTwo`, `gen`: the products of
  exponents and the generators `S i`.
* `Cslib.Crypto.Protocols.CatalanoFioreVC.commit`, `openAt`, `VerifyEq`, `Verify`.
* `Cslib.Crypto.Protocols.CatalanoFioreVC.updateCommit`, `updateOpen`: incremental updates.
* `Cslib.Crypto.Protocols.CatalanoFioreVC.extractRoot`: the root from an equivocation.

## Main results

All are exact identities in a fixed commutative group, without hardness or efficiency content.

* `Cslib.Crypto.Protocols.CatalanoFioreVC.verify_openAt`.
* `Cslib.Crypto.Protocols.CatalanoFioreVC.updateCommit_commit`, `updateOpen_openAt`,
  `VerifyEq.update`, `Verify.update`.
* `Cslib.Crypto.Protocols.CatalanoFioreVC.extractRoot_pow`, `extractRoot_pow_of_prime`.
* `Cslib.Crypto.Protocols.CatalanoFioreVC.commit_add`, `openAt_add`.

## References

* D. Catalano and D. Fiore, *Vector Commitments and Their Applications*, PKC 2013.
-/

public section

namespace Cslib.Crypto.Protocols.CatalanoFioreVC

variable {G : Type*} [CommGroup G] {q : ℕ}

/-! ### Definitions -/

/-- The product of the exponents at all positions except `i`. -/
@[expose] def prodExcept (e : Fin q → ℕ) (i : Fin q) : ℕ := ∏ j ∈ Finset.univ.erase i, e j

/-- The product of the exponents at all positions except `i` and `j`. -/
@[expose] def prodExceptTwo (e : Fin q → ℕ) (i j : Fin q) : ℕ :=
  ∏ k ∈ (Finset.univ.erase i).erase j, e k

/-- The generator `S i = a ^ ∏_{j ≠ i} e j` of position `i`. -/
@[expose] def gen (a : G) (e : Fin q → ℕ) (i : Fin q) : G := a ^ prodExcept e i

/-- The commitment `∏_j S j ^ m j` to the vector `m`. -/
@[expose] def commit (a : G) (e : Fin q → ℕ) (m : Fin q → ℤ) : G := ∏ j, gen a e j ^ m j

/-- The opening `∏_{j ≠ i} (a ^ ∏_{k ≠ i, j} e k) ^ m j` of the vector `m` at position `i`. -/
@[expose] def openAt (a : G) (e : Fin q → ℕ) (m : Fin q → ℤ) (i : Fin q) : G :=
  ∏ j ∈ Finset.univ.erase i, (a ^ prodExceptTwo e i j) ^ m j

/-- The raw algebraic verification equation `Λ ^ e i * S i ^ mi = C` for the opening `Λ` of `C` at
position `i` to the message `mi`, without the message range check `0 ≤ mi < e i`. -/
@[expose] def VerifyEq (a : G) (e : Fin q → ℕ) (C Λ : G) (i : Fin q) (mi : ℤ) : Prop :=
  Λ ^ e i * gen a e i ^ mi = C

/-- Computable `Decidable` instance for `VerifyEq`. -/
instance instDecidableVerifyEq [DecidableEq G] (a : G) (e : Fin q → ℕ) (C Λ : G) (i : Fin q)
    (mi : ℤ) : Decidable (VerifyEq a e C Λ i mi) :=
  inferInstanceAs (Decidable (Λ ^ e i * gen a e i ^ mi = C))

/-- The verifier predicate for the opening `Λ` of `C` at position `i` to the message `mi`:
enforces `0 ≤ mi < e i` together with `Λ ^ e i * S i ^ mi = C`. -/
@[expose] def Verify (a : G) (e : Fin q → ℕ) (C Λ : G) (i : Fin q) (mi : ℤ) : Prop :=
  0 ≤ mi ∧ mi < (e i : ℤ) ∧ VerifyEq a e C Λ i mi

/-- Computable `Decidable` instance for `Verify`. -/
instance instDecidableVerify [DecidableEq G] (a : G) (e : Fin q → ℕ) (C Λ : G) (i : Fin q)
    (mi : ℤ) : Decidable (Verify a e C Λ i mi) :=
  inferInstanceAs (Decidable (0 ≤ mi ∧ mi < (e i : ℤ) ∧ VerifyEq a e C Λ i mi))

/-- The commitment after position `j` changes by `δ`. -/
@[expose] def updateCommit (a : G) (e : Fin q → ℕ) (C : G) (j : Fin q) (δ : ℤ) : G :=
  C * gen a e j ^ δ

/-- The opening at position `i` after position `j` changes by `δ`: unchanged for `i = j`, and
multiplied by `(a ^ ∏_{k ≠ i, j} e k) ^ δ` otherwise. -/
@[expose] def updateOpen (a : G) (e : Fin q → ℕ) (Λ : G) (i j : Fin q) (δ : ℤ) : G :=
  if i = j then Λ else Λ * (a ^ prodExceptTwo e i j) ^ δ

/-- The `e i`-th root of `a` from two openings `Λ₁`, `Λ₂` at position `i` to `m₁`, `m₂`:
`a ^ gcdA (e i) d * (Λ₁ / Λ₂) ^ gcdB (e i) d` with `d = ∏_{j ≠ i} e j * (m₂ - m₁)`, the exponent
paired with `e i` in Bézout's identity. -/
@[expose] def extractRoot (a : G) (e : Fin q → ℕ) (i : Fin q) (m₁ m₂ : ℤ) (Λ₁ Λ₂ : G) : G :=
  a ^ Int.gcdA (e i) ((prodExcept e i : ℤ) * (m₂ - m₁)) *
    (Λ₁ / Λ₂) ^ Int.gcdB (e i) ((prodExcept e i : ℤ) * (m₂ - m₁))

/-! ### Completeness -/

variable (a : G) (e : Fin q → ℕ)

/-- `∏_{k ≠ i, j} e k * e i = ∏_{k ≠ j} e k` for `j ≠ i`. -/
private theorem prodExceptTwo_mul {i j : Fin q} (hji : j ≠ i) :
    prodExceptTwo e i j * e i = prodExcept e j := by
  rw [prodExceptTwo, prodExcept, Finset.erase_right_comm, mul_comm,
    Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩)]

/-- Raising `(x ^ p) ^ m` to the power `k` gives `(x ^ (p * k)) ^ m`. -/
private theorem pow_zpow_pow (x : G) (p : ℕ) (m : ℤ) (k : ℕ) :
    ((x ^ p) ^ m) ^ k = (x ^ (p * k)) ^ m := by
  rw [← zpow_natCast, ← zpow_natCast x p, ← zpow_natCast x (p * k), ← zpow_mul, ← zpow_mul,
    ← zpow_mul, Nat.cast_mul, mul_comm m, ← mul_assoc]

/-- The `e i`-th power of the opening is the commitment without position `i`. -/
private theorem openAt_pow (m : Fin q → ℤ) (i : Fin q) :
    openAt a e m i ^ e i = ∏ j ∈ Finset.univ.erase i, gen a e j ^ m j := by
  rw [openAt, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [pow_zpow_pow, prodExceptTwo_mul e (Finset.ne_of_mem_erase hj), gen]

/-- **Completeness**: the honest opening at position `i` verifies whenever `m i ∈ [0, e i)`. -/
theorem verify_openAt (m : Fin q → ℤ) (i : Fin q) (hm₀ : 0 ≤ m i) (hm₁ : m i < e i) :
    Verify a e (commit a e m) (openAt a e m i) i (m i) := by
  refine ⟨hm₀, hm₁, ?_⟩
  rw [VerifyEq, openAt_pow, commit, mul_comm,
    Finset.mul_prod_erase _ (fun j => gen a e j ^ m j) (Finset.mem_univ i)]

/-! ### Incremental updates -/

/-- Changing the exponent at `j ∈ s` from `m j` to `m'` multiplies a product of powers
`∏ k ∈ s, b k ^ m k` by `b j ^ (m' - m j)`. -/
private theorem prod_zpow_mul_zpow_sub {s : Finset (Fin q)} {j : Fin q} (hj : j ∈ s)
    (b : Fin q → G) (m : Fin q → ℤ) (m' : ℤ) :
    (∏ k ∈ s, b k ^ m k) * b j ^ (m' - m j) = ∏ k ∈ s, b k ^ Function.update m j m' k := by
  have h := Finset.prod_apply_update_of_mem hj (fun k (x : ℤ) => b k ^ x) m m'
  have h' := Finset.mul_prod_erase s (fun k => b k ^ m k) hj
  rw [h, ← h', mul_right_comm, ← zpow_add, add_sub_cancel]

/-- **Commitment update**: changing position `j` from `m j` to `m'` multiplies the commitment by
`S j ^ (m' - m j)`. -/
theorem updateCommit_commit (m : Fin q → ℤ) (j : Fin q) (m' : ℤ) :
    updateCommit a e (commit a e m) j (m' - m j) = commit a e (Function.update m j m') :=
  prod_zpow_mul_zpow_sub (Finset.mem_univ j) (gen a e) m m'

/-- **Opening update**: changing position `j` from `m j` to `m'` turns the opening at `i` into
`updateOpen` of it, whether `i = j` or not. -/
theorem updateOpen_openAt (m : Fin q → ℤ) (i j : Fin q) (m' : ℤ) :
    updateOpen a e (openAt a e m i) i j (m' - m j) = openAt a e (Function.update m j m') i := by
  rw [updateOpen]
  split_ifs with hij
  · subst hij
    exact Finset.prod_congr rfl fun k hk => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  · exact prod_zpow_mul_zpow_sub (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)
      (fun k => a ^ prodExceptTwo e i k) m m'

/-- **Algebraic updates preserve `VerifyEq`**: if `Λ` satisfies `VerifyEq` for `C` at `i` to `mi`,
then after position `j` changes by `δ` the updated opening satisfies `VerifyEq` for the updated
commitment at `i` to `mi + δ` (if `i = j`) or `mi` (if `i ≠ j`). -/
theorem VerifyEq.update {C Λ : G} {i : Fin q} {mi : ℤ} (h : VerifyEq a e C Λ i mi) (j : Fin q)
    (δ : ℤ) :
    VerifyEq a e (updateCommit a e C j δ) (updateOpen a e Λ i j δ) i
      (if i = j then mi + δ else mi) := by
  rw [VerifyEq] at h ⊢
  rw [updateOpen, updateCommit, ← h]
  split_ifs with hij
  · subst hij
    rw [zpow_add, mul_assoc]
  · rw [mul_pow, pow_zpow_pow, prodExceptTwo_mul e (Ne.symm hij), ← gen, mul_right_comm]

/-- **Updates preserve `Verify`**: if `Λ` verifies for `C` at `i` to `mi` and the updated message
stays in `[0, e i)` when `i = j`, then after position `j` changes by `δ` the updated opening
verifies for the updated commitment without knowledge of the rest of the vector. -/
theorem Verify.update {C Λ : G} {i : Fin q} {mi : ℤ} (h : Verify a e C Λ i mi) (j : Fin q)
    (δ : ℤ) (h₀ : i = j → 0 ≤ mi + δ) (h₁ : i = j → mi + δ < e i) :
    Verify a e (updateCommit a e C j δ) (updateOpen a e Λ i j δ) i
      (if i = j then mi + δ else mi) := by
  refine ⟨?_, ?_, h.2.2.update a e j δ⟩
  · split_ifs with hij
    · exact h₀ hij
    · exact h.1
  · split_ifs with hij
    · exact h₁ hij
    · exact h.2.1

/-! ### Root extraction from an equivocation -/

/-- **Root extraction from an equivocation**: if `Λ₁` and `Λ₂` satisfy `VerifyEq` for the same
commitment at position `i` to `m₁` and `m₂`, `e i` is coprime to `∏_{j ≠ i} e j`, and
`gcd(e i, m₁ - m₂) = 1`, then `extractRoot` is an `e i`-th root of `a`. The root identity is
`Commute.zpow_mul_zpow_zpow_eq_right`. -/
theorem extractRoot_pow {C Λ₁ Λ₂ : G} {i : Fin q} {m₁ m₂ : ℤ} (h₁ : VerifyEq a e C Λ₁ i m₁)
    (h₂ : VerifyEq a e C Λ₂ i m₂) (hP : (e i).Coprime (prodExcept e i))
    (hm : Int.gcd (e i) (m₁ - m₂) = 1) :
    extractRoot a e i m₁ m₂ Λ₁ Λ₂ ^ e i = a := by
  rw [VerifyEq, gen] at h₁ h₂
  have hX : a ^ ((prodExcept e i : ℤ) * (m₂ - m₁)) * (a ^ prodExcept e i) ^ m₁ =
      (a ^ prodExcept e i) ^ m₂ := by
    rw [← zpow_natCast a, ← zpow_mul, ← zpow_mul, ← zpow_add]
    congr 1
    ring
  have hq : (Λ₁ / Λ₂) ^ (e i : ℤ) = a ^ ((prodExcept e i : ℤ) * (m₂ - m₁)) := by
    rw [div_zpow, zpow_natCast, zpow_natCast, div_eq_iff_eq_mul]
    apply mul_right_cancel (b := (a ^ prodExcept e i) ^ m₁)
    rw [h₁, mul_right_comm, hX, mul_comm, h₂]
  have hcop : IsCoprime (e i : ℤ) ((prodExcept e i : ℤ) * (m₂ - m₁)) := by
    refine IsCoprime.mul_right (Nat.isCoprime_iff_coprime.mpr hP) ?_
    rw [← neg_sub, IsCoprime.neg_right_iff, Int.isCoprime_iff_gcd_eq_one]
    exact hm
  have hbez := Int.gcd_eq_gcd_ab (e i : ℤ) ((prodExcept e i : ℤ) * (m₂ - m₁))
  rw [Int.isCoprime_iff_gcd_eq_one.mp hcop, Nat.cast_one] at hbez
  rw [extractRoot, ← zpow_natCast]
  exact (Commute.all _ _).zpow_mul_zpow_zpow_eq_right hbez.symm hq

/-- **Root extraction for prime exponents**: deterministic algebraic extraction step (not
computational position binding): for pairwise coprime exponents with `e i` prime, two
`Verify`-accepting openings of the same commitment at position `i` to distinct messages yield an
`e i`-th root of `a` (since `Verify` enforces `0 ≤ m₁, m₂ < e i`). -/
theorem extractRoot_pow_of_prime (he : Pairwise fun j k => (e j).Coprime (e k)) {C Λ₁ Λ₂ : G}
    {i : Fin q} (hp : (e i).Prime) {m₁ m₂ : ℤ} (h₁ : Verify a e C Λ₁ i m₁)
    (h₂ : Verify a e C Λ₂ i m₂) (hne : m₁ ≠ m₂) :
    extractRoot a e i m₁ m₂ Λ₁ Λ₂ ^ e i = a := by
  refine extractRoot_pow a e h₁.2.2 h₂.2.2 ?_ ?_
  · exact Nat.coprime_prod_right_iff.mpr fun j hj => he (Finset.ne_of_mem_erase hj).symm
  · have hm₁ : 0 ≤ m₁ := h₁.1
    have hm₁' : m₁ < e i := h₁.2.1
    have hm₂ : 0 ≤ m₂ := h₂.1
    have hm₂' : m₂ < e i := h₂.2.1
    have hlt : (m₁ - m₂).natAbs < e i := by omega
    have hpos : (m₁ - m₂).natAbs ≠ 0 := by omega
    change (e i).gcd (m₁ - m₂).natAbs = 1
    exact (hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hpos) hlt)

/-! ### Homomorphism -/

/-- Commitments are additively homomorphic in the vector. -/
theorem commit_add (m₁ m₂ : Fin q → ℤ) :
    commit a e (m₁ + m₂) = commit a e m₁ * commit a e m₂ := by
  rw [commit, commit, commit, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => by rw [Pi.add_apply, zpow_add]

/-- Openings are additively homomorphic in the vector. -/
theorem openAt_add (m₁ m₂ : Fin q → ℤ) (i : Fin q) :
    openAt a e (m₁ + m₂) i = openAt a e m₁ i * openAt a e m₂ i := by
  rw [openAt, openAt, openAt, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => by rw [Pi.add_apply, zpow_add]

end Cslib.Crypto.Protocols.CatalanoFioreVC
