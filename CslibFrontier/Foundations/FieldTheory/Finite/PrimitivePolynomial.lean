/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.FieldTheory.Finite.CodeArithmetic
public import CslibFrontier.Foundations.NumberTheory.Primality.Pratt
import Mathlib.Data.List.Prime
import Mathlib.FieldTheory.Finiteness
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# The order of `X` modulo a binary polynomial, and primitivity

For a polynomial `P` of degree `n ≥ 1` over a finite field `K` with `q` elements, the quotient
`K[X] / (P)` has `q ^ n` elements. If `X` has multiplicative order `q ^ n - 1` there, its powers
are `q ^ n - 1` distinct units, so every nonzero element is a unit, the quotient is a field and
`P` is irreducible (`Cslib.irreducible_of_orderOf_root`). It is the monic associate
of such a `P` that is *primitive* in the convention of the reference below, in which primitive
polynomials are monic and their root generates the multiplicative group of the field; `P` itself
need not be monic (over `ZMod 3`, `2 * (X + 1)` has `X` of order `3 - 1`). Over `𝔽₂` the order
`2 ^ n - 1` is the longest period of a linear feedback shift register with `n` flip-flops.

The order of `X` modulo a binary polynomial code `p` (`Cslib.polyOfCode`) is certified by
`Cslib.checkOrder`, with the arithmetic of `Cslib.powModCode`: for a claimed order `N` and its
prime factors, with multiplicity, the checks are that the factors multiply to `N`, that
`X ^ N = 1`, and that `X ^ (N / q) ≠ 1` modulo `p` for every factor `q`. If the factors are prime,
`X` has order exactly `N` (`Cslib.orderOf_root_of_checkOrder`), and for `N = 2 ^ n - 1` the
polynomial is irreducible and primitive (`Cslib.irreducible_and_orderOf_root_of_checkOrder`). The
primality of the factors comes from outside the check:

* **Pratt certificates (`Cslib.OrderCert`, `Cslib.OrderCert.check`).** A Pratt certificate
  (`Cslib.Pratt.check`) with a step for every factor (`Cslib.OrderCert.orderOf_root`,
  `Cslib.OrderCert.irreducible_and_orderOf_root`).
* **Mersenne exponent.** When `2 ^ n - 1` is prime (certified by Mathlib's Lucas-Lehmer test,
  `LucasLehmerTest`), the single factor `2 ^ n - 1` gives the checks `X ^ (2 ^ n - 1) = 1` and
  `X ≠ 1` modulo `p`. No factorization is needed.

## Main definitions

* `Cslib.checkElementOrder`: the check of the order of any encoded residue (for example
  `X + 1`) modulo a code, given the prime factors of the claimed order.
* `Cslib.checkOrder`: the case of `X`.
* `Cslib.OrderCert`, `Cslib.OrderCert.check`: order certificates with Pratt certificates.

## Main results

* `Cslib.irreducible_of_orderOf_root`: order `q ^ n - 1` implies irreducibility.
* `Cslib.orderOf_mk_of_checkElementOrder`: a certified order for any coded residue.
* `Cslib.orderOf_root_of_checkOrder`, `Cslib.irreducible_and_orderOf_root_of_checkOrder`.
* `Cslib.OrderCert.orderOf_root`, `Cslib.OrderCert.irreducible_and_orderOf_root`.

## References

* [R. Lidl, H. Niederreiter, *Finite Fields*, 2nd ed., Theorem 3.16, p. 89 (with 3.8 and
  3.9, p. 86)][LidlNiederreiter1997]
-/

@[expose] public section

namespace Cslib

open Polynomial

/-- **A polynomial whose root has the largest possible order is irreducible**: over a finite
field `K`, if `X` has order `card K ^ n - 1` modulo `P` of degree `n ≥ 1`, then `P` is
irreducible. The powers of `X` are then all the nonzero elements of `K[X] / (P)`, so every nonzero
element is a unit and the quotient is a domain. Lidl and Niederreiter's Theorem 3.16 (p. 89)
characterizes primitive polynomials by this order; the proof here is direct. -/
theorem irreducible_of_orderOf_root {K : Type*} [Field K] [Fintype K] {P : K[X]}
    (hP : 0 < P.natDegree)
    (h : orderOf (AdjoinRoot.root P) = Fintype.card K ^ P.natDegree - 1) : Irreducible P := by
  classical
  have hP0 : P ≠ 0 := ne_zero_of_natDegree_gt hP
  let pb := AdjoinRoot.powerBasis hP0
  have : Module.Finite K (AdjoinRoot P) := pb.finite
  have : Finite (AdjoinRoot P) := Module.finite_of_finite K
  let : Fintype (AdjoinRoot P) := Fintype.ofFinite _
  have hcard : Fintype.card (AdjoinRoot P) = Fintype.card K ^ P.natDegree := by
    rw [Module.card_eq_pow_finrank (K := K), pb.finrank]
    rfl
  have hK : 1 < Fintype.card K := Fintype.one_lt_card
  have hpow : 1 < Fintype.card K ^ P.natDegree := Nat.one_lt_pow hP.ne' hK
  set α := AdjoinRoot.root P
  have hN : 0 < orderOf α := by omega
  have hunit : IsUnit α := IsUnit.of_pow_eq_one (pow_orderOf_eq_one α) hN.ne'
  have : Nontrivial (AdjoinRoot P) := AdjoinRoot.nontrivial P (by
    rw [degree_eq_natDegree hP0]; exact_mod_cast hP.ne')
  have hall : ∀ a : AdjoinRoot P, a ≠ 0 → IsUnit a := by
    let S := (Finset.range (orderOf α)).image (α ^ ·)
    have hS : S.card = orderOf α :=
      (Finset.card_image_of_injOn (by rw [Finset.coe_range]; exact pow_injOn_Iio_orderOf)).trans
        (Finset.card_range _)
    have h0 : (0 : AdjoinRoot P) ∉ S := by
      simp only [S, Finset.mem_image, not_exists, not_and]
      exact fun i _ hi => (hunit.pow i).ne_zero hi
    have huniv : insert 0 S = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_insert_of_notMem h0, hS, h, hcard]; omega)
    intro a ha
    rcases Finset.mem_insert.1 (huniv ▸ Finset.mem_univ a) with rfl | ha'
    · exact absurd rfl ha
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha'
      exact hunit.pow i
  have : NoZeroDivisors (AdjoinRoot P) := ⟨fun {a b} hab => by
    by_cases ha : a = 0
    · exact Or.inl ha
    · exact Or.inr ((hall a ha).mul_right_eq_zero.1 hab)⟩
  have : IsDomain (AdjoinRoot P) := NoZeroDivisors.to_isDomain _
  exact ((Ideal.span_singleton_prime hP0).1
    ((Ideal.Quotient.isDomain_iff_prime _).1 ‹IsDomain (AdjoinRoot P)›)).irreducible

/-! ### The order check -/

/-- Check the order of residue `b` modulo a positive-degree binary polynomial `p`.
The supplied factors of `N` include multiplicity. Their primality is a separate premise. -/
def checkElementOrder (factors : List ℕ) (b p N : ℕ) : Bool :=
  decide (1 ≤ p.log2) && factors.prod == N && powModCode b N p == 1 &&
    factors.all fun q => powModCode b (N / q) p != 1

/-- A successful check with prime factors certifies the exact multiplicative order of
the residue, even if the polynomial variable itself is not a generator. -/
theorem orderOf_mk_of_checkElementOrder {factors : List ℕ} {b p N : ℕ}
    (hf : ∀ q ∈ factors, q.Prime) (h : checkElementOrder factors b p N = true) :
    orderOf (AdjoinRoot.mk (polyOfCode p) (polyOfCode b)) = N := by
  simp only [checkElementOrder, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq,
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨hp, hprod⟩, hN⟩, hne⟩ := h
  refine orderOf_eq_of_pow_and_pow_div_prime ((powModCode_eq_one_iff hp _ _).1 hN)
    fun q hq hqd => ?_
  rw [← hprod] at hqd
  have hqf := mem_list_primes_of_dvd_prod (Nat.prime_iff.1 hq)
    (fun r hr => Nat.prime_iff.1 (hf r hr)) hqd
  intro h
  apply hne q hqf
  rw [powModCode_eq_one_iff hp]
  exact h

/-- **The check that `X` has order `N` modulo the code `p`**, of degree at least `1`, given the
prime factors of `N` with multiplicity: they multiply to `N`, `X ^ N = 1` and `X ^ (N / q) ≠ 1`
modulo `p` for every factor `q`. The primality of the factors is not checked here; it is a
hypothesis of `Cslib.orderOf_root_of_checkOrder`. -/
def checkOrder (factors : List ℕ) (p N : ℕ) : Bool :=
  checkElementOrder factors 2 p N

/-- **Soundness of the order check**: if the factors are prime, `X` has order `N` modulo
`polyOfCode p`. -/
theorem orderOf_root_of_checkOrder {factors : List ℕ} {p N : ℕ}
    (hf : ∀ q ∈ factors, q.Prime) (h : checkOrder factors p N = true) :
    orderOf (AdjoinRoot.root (polyOfCode p)) = N := by
  simpa only [polyOfCode_two, AdjoinRoot.mk_X] using
    orderOf_mk_of_checkElementOrder (b := 2) (p := p) (N := N) hf h

/-- **Primitivity from the order check**: if the factors are prime, a check of the order
`2 ^ n - 1` modulo a code `p` of degree `n` certifies that `polyOfCode p` is irreducible and that
`X` has order `2 ^ n - 1` modulo it. -/
theorem irreducible_and_orderOf_root_of_checkOrder {factors : List ℕ} {p : ℕ}
    (hf : ∀ q ∈ factors, q.Prime) (h : checkOrder factors p (2 ^ p.log2 - 1) = true) :
    Irreducible (polyOfCode p) ∧ orderOf (AdjoinRoot.root (polyOfCode p)) = 2 ^ p.log2 - 1 := by
  have hord := orderOf_root_of_checkOrder hf h
  have hp : 1 ≤ p.log2 := by simp_all [checkOrder, checkElementOrder]
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  have hdeg : (polyOfCode p).natDegree = p.log2 := by
    rw [natDegree_polyOfCode hp0, Nat.log2_eq_log_two]
  refine ⟨irreducible_of_orderOf_root (by omega) ?_, hord⟩
  rw [hord, ZMod.card, hdeg]

/-! ### Order certificates with Pratt certificates -/

/-- **A certificate of the order of `X`** modulo a binary polynomial: the prime factors of the
order, with multiplicity, and a Pratt certificate for them. -/
structure OrderCert where
  /-- The prime factors of the order, with multiplicity. -/
  factors : List ℕ
  /-- A Pratt certificate with a step for every factor. -/
  primes : List Pratt.Step
  deriving DecidableEq, Repr

namespace OrderCert

/-- **The check that `X` has order `N` modulo the code `p`**: the Pratt certificate is valid
and has a step for every factor, and the order check (`Cslib.checkOrder`) passes. -/
def check (c : OrderCert) (p N : ℕ) : Bool :=
  Pratt.check c.primes && c.factors.all (fun q => c.primes.any (·.prime == q)) &&
    checkOrder c.factors p N

/-- The factors of a checked order certificate are prime. -/
private theorem prime_of_check {c : OrderCert} {p N : ℕ} (h : c.check p N = true) :
    ∀ q ∈ c.factors, q.Prime := fun q hq => by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨s, hs, rfl⟩ := h.1.2 q hq
  exact Pratt.prime_of_check h.1.1 hs

/-- **Soundness of the order certificate**: `X` has order `N` modulo `polyOfCode p`. -/
theorem orderOf_root {c : OrderCert} {p N : ℕ} (h : c.check p N = true) :
    orderOf (AdjoinRoot.root (polyOfCode p)) = N :=
  orderOf_root_of_checkOrder (prime_of_check h) (by simp_all [check])

/-- **The factorization route to primitivity**: a checked certificate of the order `2 ^ n - 1`
modulo a code `p` of degree `n` certifies that `polyOfCode p` is irreducible and that `X` has
order `2 ^ n - 1` modulo it. -/
theorem irreducible_and_orderOf_root {c : OrderCert} {p : ℕ}
    (h : c.check p (2 ^ p.log2 - 1) = true) :
    Irreducible (polyOfCode p) ∧ orderOf (AdjoinRoot.root (polyOfCode p)) = 2 ^ p.log2 - 1 :=
  irreducible_and_orderOf_root_of_checkOrder (prime_of_check h) (by simp_all [check])

end OrderCert

end Cslib
