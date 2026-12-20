/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.TypeStar

/-!
# Computable Dirichlet Inversion, Jordan Totient, Liouville, and Ramanujan Sums

Strictly computable (`0 noncomputable`), zero-`Real`, zero-`Complex` (`assert_not_exists Real`,
`assert_not_exists Complex`) formalization extending Mathlib's `ArithmeticFunction`:

1. **Multiplicative Dirichlet inversion, Jordan totient `J_k`, Liouville `λ`, & `μ²`:** closure of
   `ArithmeticFunction.IsMultiplicative` under Dirichlet inversion (`f * g = 1`), computable
   Jordan totient `jordanTotient k` (`J_k = μ ⋆ id^k`, `∑_{d ∣ n} J_k(d) = n^k`, `J_1 = φ`,
   multiplicativity), Liouville's (1857) square indicator `∑_{d ∣ n} λ(d) = [IsSquare n]`, and
   `∑_{d ∣ n} μ(d)^2 = 2 ^ n.primeFactors.card`.
2. **Ramanujan's pure-integer cyclotomic sums (Kluyver 1906, Ramanujan 1918, Hölder 1936):**
   `ramanujanSum q n := ∑_{d ∣ gcd(q, n)} d * μ(q / d)`, special evaluations, multiplicativity in
   `q`, the Kluyver–Hölder identity `c_q(n) * φ(q / gcd(q, n)) = μ(q / gcd(q, n)) * φ(q)`,
   divisor-sum orthogonality `∑_{d ∣ q} c_d(n) = if q ∣ n then q else 0`, and the universal
   cyclotomic trace identity `∑_{a < q, gcd(a, q) = 1} ζ^{a n} = c_q(n)` over any commutative ring.

## Main definitions

* `Cslib.NumberTheory.RamanujanSumsAndThreeSquares.jordanTotient`, `ramanujanSum`.

## Main results

* `Cslib.NumberTheory.RamanujanSumsAndThreeSquares.isMultiplicative_of_mul_eq_one`,
  `jordanTotient_isMultiplicative`, `jordanTotient_one`, `jordanTotient_identities`,
  `sum_liouville_divisors`, `sum_moebius_sq_divisors`.
* `Cslib.NumberTheory.RamanujanSumsAndThreeSquares.ramanujanSum_of_coprime_and_of_dvd`,
  `ramanujanSum_mul_of_coprime`, `ramanujanSum_kluyver_holder`, `sum_ramanujanSum_divisors`,
  `sum_coprime_pow_eq_ramanujanSum`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.NumberTheory.RamanujanSumsAndThreeSquares

open scoped BigOperators ArithmeticFunction.Moebius Pointwise

universe u

/-! ### 1. Multiplicative Dirichlet inversion, Jordan totient, Liouville, and `μ²` -/

/-- Multiplicative arithmetic functions are closed under Dirichlet inversion: if `f` is
multiplicative and `f * g = 1` in `ArithmeticFunction R`, then `g` is multiplicative. -/
theorem isMultiplicative_of_mul_eq_one {R : Type u} [CommRing R]
    {f g : ArithmeticFunction R} (hf : f.IsMultiplicative) (hinv : f * g = 1) :
    g.IsMultiplicative := by
  have hg1 : g 1 = 1 := by simpa [hf.map_one] using congrArg (fun h => h 1) hinv
  let h : ArithmeticFunction R :=
    ⟨fun n => if n = 0 then 0 else n.factorization.prod fun p e => g (p ^ e), ite_eq_left rfl⟩
  have hh_mult : h.IsMultiplicative := ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
    ⟨by simp [h], fun {a b} ha hb hcop => by
      simpa [h, mul_ne_zero ha hb, ha, hb, Nat.factorization_mul ha hb] using
        Finsupp.prod_add_index_of_disjoint (g := fun p e => g (p ^ e))
          (by simpa only [Nat.support_factorization] using hcop.disjoint_primeFactors)⟩
  have hfh : f * h = 1 :=
    (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ (hf.mul hh_mult) _
      ArithmeticFunction.isMultiplicative_one).mpr fun p k hp => by
        rw [← hinv, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
        refine Finset.sum_congr rfl fun x hx => ?_
        obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hp).mp
          ((Nat.mem_divisorsAntidiagonal.mp hx).1 ▸ dvd_mul_left x.2 x.1)
        rcases eq_or_ne i 0 with rfl | hi0
        · simp [hi, h, hg1]
        · simp [hi, h, hp.ne_zero, Finsupp.prod, Nat.support_factorization,
            Nat.primeFactors_prime_pow hi0 hp, hp.factorization_pow]
  exact (show g = h by rw [← one_mul g, ← hfh, mul_comm f h, mul_assoc, hinv, mul_one]) ▸ hh_mult

/-- Computable Jordan totient function `J_k(n)` as a Mathlib `ArithmeticFunction ℕ`: counts
`k`-tuples in `(Fin n)^k` whose entries together with `n` have greatest common divisor `1`
(`0` at `n = 0`, `[n = 1]` at `k = 0`, and `Nat.totient n` at `k = 1`). -/
@[expose] def jordanTotient (k : ℕ) : ArithmeticFunction ℕ where
  toFun n :=
    if n = 0 then 0
    else
      (∑ d ∈ n.divisors,
        if d.primeFactorsList.Nodup ∧ Even d.primeFactorsList.length then (n / d) ^ k else 0) -
      (∑ d ∈ n.divisors,
        if d.primeFactorsList.Nodup ∧ Odd d.primeFactorsList.length then (n / d) ^ k else 0)
  map_zero' := rfl

private theorem sum_range_moebius_prime_pow {p e : ℕ} (hp : p.Prime) (g : ℕ → ℤ) :
    ∑ i ∈ Finset.range (e + 2), μ (p ^ i) * g i = g 0 - g 1 := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have h0 : ∑ x ∈ Finset.range e, μ (p ^ (x + 1 + 1)) * g (x + 1 + 1) = 0 :=
    Finset.sum_eq_zero fun x _ => by
      rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega),
        ite_eq_right (by omega), zero_mul]
  simp only [h0, zero_add, pow_zero, pow_one, ArithmeticFunction.moebius_apply_one,
    ArithmeticFunction.moebius_apply_prime hp, one_mul, neg_one_mul]
  ring

private theorem moebius_mul_pow_apply (k : ℕ) {m : ℕ} (hm : m ≠ 0) :
    (μ * (ArithmeticFunction.pow k : ArithmeticFunction ℤ)) m =
      ∑ d ∈ m.divisors, μ d * ((m / d : ℕ) : ℤ) ^ k := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun x y => μ x * (ArithmeticFunction.pow k : ArithmeticFunction ℤ) y)]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hq : m / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm)
    (Nat.mem_divisors.mp hd).1) (Nat.pos_of_mem_divisors hd)).ne'
  simp [ArithmeticFunction.pow_apply, hq]

private theorem jordanTotient_coe_int (k : ℕ) :
    (jordanTotient k : ArithmeticFunction ℤ) =
      μ * (ArithmeticFunction.pow k : ArithmeticFunction ℤ) := by
  set F : ArithmeticFunction ℤ := μ * (ArithmeticFunction.pow k : ArithmeticFunction ℤ)
  have hF_mult : F.IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_moebius.mul ArithmeticFunction.isMultiplicative_pow.natCast
  ext m
  by_cases hm : m = 0
  · subst hm; simp
  have hPN : ((∑ d ∈ m.divisors, if d.primeFactorsList.Nodup ∧ Even d.primeFactorsList.length
        then (m / d) ^ k else 0 : ℕ) : ℤ) -
      ((∑ d ∈ m.divisors, if d.primeFactorsList.Nodup ∧ Odd d.primeFactorsList.length
        then (m / d) ^ k else 0 : ℕ) : ℤ) = F m := by
    rw [moebius_mul_pow_apply k hm, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hnd : d.primeFactorsList.Nodup ↔ Squarefree d :=
      (Nat.squarefree_iff_nodup_primeFactorsList (Nat.pos_of_mem_divisors hd).ne').symm
    by_cases hsf : Squarefree d
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf,
        show ArithmeticFunction.cardFactors d = d.primeFactorsList.length from rfl]
      rcases Nat.even_or_odd d.primeFactorsList.length with hev | hodd
      · simp [hnd.mpr hsf, hev, Nat.not_odd_iff_even.mpr hev, hev.neg_one_pow]
      · simp [hnd.mpr hsf, hodd, Nat.not_even_iff_odd.mpr hodd, hodd.neg_one_pow]
    · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf, mt hnd.mp hsf]
  have hF_nn : 0 ≤ F m := by
    rw [hF_mult.multiplicative_factorization F hm, Finsupp.prod, Nat.support_factorization]
    refine Finset.prod_nonneg fun p hp => ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero
      (Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ hp))
    rw [he, moebius_mul_pow_apply k (pow_ne_zero _ hp_prime.ne_zero),
      Nat.divisors_prime_pow hp_prime, Finset.sum_map]
    change 0 ≤ ∑ i ∈ Finset.range (e + 2), μ (p ^ i) * ((p ^ (e + 1) / p ^ i : ℕ) : ℤ) ^ k
    rw [sum_range_moebius_prime_pow (e := e) hp_prime, pow_zero, Nat.div_one, pow_one,
      Nat.pow_succ, Nat.mul_div_cancel _ hp_prime.pos, sub_nonneg]
    exact_mod_cast Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ hp_prime.pos) k
  change ((if m = 0 then 0 else _ : ℕ) : ℤ) = F m
  rw [ite_eq_right hm, Int.ofNat_sub (by omega), hPN]

/-- Multiplicativity of the Jordan totient function `jordanTotient k`. -/
theorem jordanTotient_isMultiplicative (k : ℕ) : (jordanTotient k).IsMultiplicative := by
  have hmultZ : (jordanTotient k : ArithmeticFunction ℤ).IsMultiplicative := by
    rw [jordanTotient_coe_int]
    exact ArithmeticFunction.isMultiplicative_moebius.mul
      ArithmeticFunction.isMultiplicative_pow.natCast
  exact ⟨Int.ofNat.inj (by simpa using hmultZ.map_one), fun {a b} hcop =>
    Int.ofNat.inj (by simpa using hmultZ.map_mul_of_coprime hcop)⟩

open ArithmeticFunction in
/-- Exact Jordan totient identities for `n ≥ 1`: Möbius expansion
`J_k(n) = ∑_{d ∣ n} μ(d) (n / d)^k` and Gauss–Jordan divisor sum `∑_{d ∣ n} J_k(d) = n^k`. -/
theorem jordanTotient_identities (k : ℕ) {n : ℕ} (hn : n ≠ 0) :
    (jordanTotient k n : ℤ) = ∑ d ∈ n.divisors, μ d * ((n / d : ℕ) : ℤ) ^ k ∧
      ∑ d ∈ n.divisors, jordanTotient k d = n ^ k :=
  ⟨by rw [← natCoe_apply, jordanTotient_coe_int, moebius_mul_pow_apply k hn],
    Int.natCast_inj.mp <| by
      simpa only [coe_mul_zeta_apply, mul_right_comm, moebius_mul_coe_zeta, one_mul, natCoe_apply,
        pow_apply, Nat.cast_sum, Nat.cast_pow, hn, and_false, ↓reduceIte] using
        congrArg (· n) (congrArg (· * (zeta : ArithmeticFunction ℤ)) (jordanTotient_coe_int k))⟩

/-- At `k = 1`, Jordan's totient function agrees with Euler's totient function for every `n : ℕ`. -/
theorem jordanTotient_one (n : ℕ) : jordanTotient 1 n = Nat.totient n := by
  by_cases hn : n = 0
  · subst hn; simp
  have h1 := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp
    (fun r hr => show ∑ d ∈ r.divisors, (jordanTotient 1 d : ℤ) = (r : ℤ) from by
      exact_mod_cast (jordanTotient_identities 1 hr.ne').2.trans (pow_one r))
    n (Nat.pos_of_ne_zero hn)
  have h2 := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp
    (fun r _ => show ∑ d ∈ r.divisors, (Nat.totient d : ℤ) = (r : ℤ) from by
      exact_mod_cast Nat.sum_totient r) n (Nat.pos_of_ne_zero hn)
  exact Int.ofNat.inj (h1.symm.trans h2)

/-- **Liouville square-indicator identity (1857):** for every `n ≥ 1`,
`∑_{d ∣ n} λ(d) = 1` if `IsSquare n`, and `0` otherwise. -/
theorem sum_liouville_divisors {n : ℕ} (hn : n ≠ 0) :
    (IsSquare n → ∑ d ∈ n.divisors, ArithmeticFunction.liouville d = 1) ∧
      (¬ IsSquare n → ∑ d ∈ n.divisors, ArithmeticFunction.liouville d = 0) := by
  let F : ArithmeticFunction ℤ :=
    ArithmeticFunction.liouville * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)
  have hF_mult : F.IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_liouville.mul
      ArithmeticFunction.isMultiplicative_zeta.natCast
  have hF_pp : ∀ {p e : ℕ}, p.Prime → F (p ^ e) = if Even e then 1 else 0 := fun {p e} hp => by
    rw [ArithmeticFunction.coe_mul_zeta_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk,
      ArithmeticFunction.liouville_apply (pow_ne_zero _ hp.ne_zero),
      ArithmeticFunction.cardFactors_apply_prime_pow hp]
    induction e with
    | zero => simp
    | succ e ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      rcases Nat.even_or_odd e with h | h <;>
        simp [h, h.neg_one_pow, Nat.even_add_one, Nat.not_even_iff_odd]
  rw [← ArithmeticFunction.coe_mul_zeta_apply (f := ArithmeticFunction.liouville),
    show (ArithmeticFunction.liouville * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n =
      F n from rfl,
    hF_mult.multiplicative_factorization F hn, Finsupp.prod, Nat.support_factorization]
  refine ⟨fun hsq => Finset.prod_eq_one fun p hp => by
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      rw [hF_pp hp_prime, ite_eq_left (Nat.isSquare_iff_even_factorization.mp hsq p hp_prime)],
    fun hnsq => by
      obtain ⟨p, hp_prime, hne⟩ : ∃ p, p.Prime ∧ ¬ Even (n.factorization p) := by
        simpa [Nat.isSquare_iff_even_factorization] using hnsq
      have hp : p ∈ n.primeFactors :=
        Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr fun h0 => hne (h0 ▸ ⟨0, rfl⟩)
      exact Finset.prod_eq_zero hp (by rw [hF_pp hp_prime, ite_eq_right hne])⟩

/-- Squarefree divisor count identity: for every `n ≥ 1`,
`∑_{d ∣ n} μ(d)^2 = 2 ^ n.primeFactors.card`. -/
theorem sum_moebius_sq_divisors {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, (μ d) ^ 2 = (2 : ℤ) ^ n.primeFactors.card := by
  let sqMu : ArithmeticFunction ℤ := ⟨fun m => (μ m) ^ 2, by simp⟩
  have hsqMu_mult : sqMu.IsMultiplicative := ⟨by simp [sqMu], fun {a b} hcop => by
    simp [sqMu, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop, mul_pow]⟩
  let F : ArithmeticFunction ℤ := sqMu * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)
  have hF_mult : F.IsMultiplicative :=
    hsqMu_mult.mul ArithmeticFunction.isMultiplicative_zeta.natCast
  rw [show ∑ d ∈ n.divisors, (μ d) ^ 2 = F n from
      (ArithmeticFunction.coe_mul_zeta_apply (f := sqMu)).symm,
    hF_mult.multiplicative_factorization F hn, Finsupp.prod, Nat.support_factorization,
    ← Finset.prod_const]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  obtain ⟨e', he'⟩ := Nat.exists_eq_succ_of_ne_zero
    (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp))
  rw [he', ArithmeticFunction.coe_mul_zeta_apply, Nat.divisors_prime_pow hp_prime, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, sqMu, ArithmeticFunction.coe_mk, sq]
  simpa [ArithmeticFunction.moebius_apply_prime hp_prime] using
    sum_range_moebius_prime_pow (e := e') hp_prime fun i => μ (p ^ i)

/-! ### 2. Ramanujan's pure-`ℤ` cyclotomic sums and Kluyver–Hölder formula -/

/-- **Ramanujan's sum (1918)** `c_q(n) := ∑_{d ∣ gcd(q, n)} d * μ(q / d)` for `q ≥ 1` (`0` at
`q = 0`), defined computably in pure `ℤ` using Mathlib's `ArithmeticFunction.moebius`. -/
@[expose] def ramanujanSum (q n : ℕ) : ℤ :=
  if q = 0 then 0 else ∑ d ∈ (Nat.gcd q n).divisors, (d : ℤ) * μ (q / d)

private def divId (n : ℕ) : ArithmeticFunction ℤ where
  toFun d := if d = 0 then 0 else if d ∣ n then (d : ℤ) else 0
  map_zero' := rfl

private theorem divId_isMultiplicative (n : ℕ) : (divId n).IsMultiplicative := by
  refine ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
    ⟨by simp [divId], fun {a b} ha hb hcop => ?_⟩
  have hab : a * b ∣ n ↔ a ∣ n ∧ b ∣ n :=
    ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
      fun h => hcop.mul_dvd_of_dvd_of_dvd h.left h.right⟩
  by_cases h1 : a ∣ n <;> by_cases h2 : b ∣ n <;>
    simp [divId, mul_ne_zero ha hb, ha, hb, hab, h1, h2]

private theorem ramanujanSum_eq_mul_moebius (q n : ℕ) :
    ramanujanSum q n = (divId n * μ) q := by
  by_cases hq : q = 0
  · subst hq; simp [ramanujanSum]
  rw [ramanujanSum, ite_eq_right hq, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun x y => divId n x * μ y),
    ← Finset.sum_subset (Nat.divisors_subset_of_dvd hq (Nat.gcd_dvd_left q n))]
  · refine Finset.sum_congr rfl fun d hd => ?_
    simp [divId, (Nat.pos_of_mem_divisors hd).ne',
      (Nat.mem_divisors.mp hd).1.trans (Nat.gcd_dvd_right q n)]
  · intro d hd hnot
    have hndn : ¬ d ∣ n := fun hdn => hnot (Nat.mem_divisors.mpr
      ⟨Nat.dvd_gcd (Nat.mem_divisors.mp hd).1 hdn,
        (Nat.gcd_pos_of_pos_left n (Nat.pos_of_ne_zero hq)).ne'⟩)
    simp [divId, (Nat.pos_of_mem_divisors hd).ne', hndn]

/-- Special evaluations: `c_q(n) = μ(q)` when `gcd(q, n) = 1`, and `c_q(n) = φ(q)` when `q ∣ n`
(holding unconditionally for all `q n : ℕ`, including `q = 0` and `n = 0`). -/
theorem ramanujanSum_of_coprime_and_of_dvd (q n : ℕ) :
    (Nat.Coprime q n → ramanujanSum q n = μ q) ∧
      (q ∣ n → ramanujanSum q n = (Nat.totient q : ℤ)) := by
  by_cases hq : q = 0
  · subst hq; simp [ramanujanSum]
  refine ⟨fun hcop => by simp [ramanujanSum, hq, hcop.gcd_eq_one], fun hdvd => ?_⟩
  rw [← jordanTotient_one q, ← ArithmeticFunction.natCoe_apply, jordanTotient_coe_int, mul_comm,
    ramanujanSum_eq_mul_moebius, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx1q : x.1 ∣ q := ⟨x.2, (Nat.mem_divisorsAntidiagonal.mp hx).1.symm⟩
  have hx0 : x.1 ≠ 0 := (Nat.pos_of_dvd_of_pos hx1q (Nat.pos_of_ne_zero hq)).ne'
  simp [divId, ArithmeticFunction.pow_apply, hx0, hx1q.trans hdvd]

/-- Multiplicativity of `ramanujanSum q n` in the modulus `q` for every fixed `n : ℕ` (including
`n = 0`). -/
theorem ramanujanSum_mul_of_coprime {q₁ q₂ : ℕ} (hcop : Nat.Coprime q₁ q₂) (n : ℕ) :
    ramanujanSum (q₁ * q₂) n = ramanujanSum q₁ n * ramanujanSum q₂ n := by
  simp only [ramanujanSum_eq_mul_moebius]
  exact ((divId_isMultiplicative n).mul
    ArithmeticFunction.isMultiplicative_moebius).map_mul_of_coprime hcop

private theorem ramanujanSum_kluyver_holder_prime_pow {p k : ℕ} (hp : p.Prime) (n : ℕ) :
    ramanujanSum (p ^ k) n * (Nat.totient (p ^ k / Nat.gcd (p ^ k) n) : ℤ) =
      μ (p ^ k / Nat.gcd (p ^ k) n) * (Nat.totient (p ^ k) : ℤ) := by
  by_cases hk : k = 0
  · subst hk; simp [ramanujanSum]
  obtain ⟨r, hr_le, hgcd_eq⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_left (p ^ k) n)
  rw [hgcd_eq, Nat.pow_div hr_le hp.pos]
  rcases eq_or_lt_of_le hr_le with rfl | hr_lt
  · simp [(ramanujanSum_of_coprime_and_of_dvd (p ^ r) n).2 (hgcd_eq ▸ Nat.gcd_dvd_right _ n)]
  have hzero : ∀ s ≤ k - 1,
      (∑ i ∈ Finset.range s, ((p ^ i : ℕ) : ℤ) * μ (p ^ k / p ^ i)) = 0 := fun s hs =>
    Finset.sum_eq_zero fun i hi => by
      have hi_lt : i < s := Finset.mem_range.mp hi
      rw [Nat.pow_div (by omega) hp.pos,
        ArithmeticFunction.moebius_apply_prime_pow hp (by omega), ite_eq_right (by omega), mul_zero]
  rw [ramanujanSum, ite_eq_right (pow_ne_zero k hp.ne_zero), hgcd_eq,
    Nat.divisors_prime_pow hp, Finset.sum_map]
  change (∑ i ∈ Finset.range (r + 1), ((p ^ i : ℕ) : ℤ) * μ (p ^ k / p ^ i)) * _ = _
  by_cases hrk1 : r + 1 = k
  · rw [Finset.sum_range_succ, hzero r (by omega), zero_add, Nat.pow_div hr_le hp.pos,
      show k - r = 1 by omega, pow_one, ArithmeticFunction.moebius_apply_prime hp,
      Nat.totient_prime hp, Nat.totient_prime_pow hp (Nat.pos_of_ne_zero hk),
      show k - 1 = r by omega]
    push_cast
    ring
  · rw [hzero (r + 1) (by omega), zero_mul,
      ArithmeticFunction.moebius_apply_prime_pow hp (by omega), ite_eq_right (by omega), zero_mul]

/-- **Kluyver (1906) and Hölder's (1936) closed formula for Ramanujan sums:** for every `q n : ℕ`
(including `q = 0` and `n = 0`), `c_q(n) * φ(q / gcd(q, n)) = μ(q / gcd(q, n)) * φ(q)`. -/
theorem ramanujanSum_kluyver_holder (q n : ℕ) :
    ramanujanSum q n * (Nat.totient (q / Nat.gcd q n) : ℤ) =
      μ (q / Nat.gcd q n) * (Nat.totient q : ℤ) := by
  let L : ArithmeticFunction ℤ :=
    ⟨fun m => ramanujanSum m n * (Nat.totient (m / Nat.gcd m n) : ℤ), by simp [ramanujanSum]⟩
  let R : ArithmeticFunction ℤ :=
    ⟨fun m => μ (m / Nat.gcd m n) * (Nat.totient m : ℤ), by simp⟩
  have hdiv_gcd_mul : ∀ {a b : ℕ}, Nat.Coprime a b →
      (a * b) / Nat.gcd (a * b) n = (a / Nat.gcd a n) * (b / Nat.gcd b n) ∧
        Nat.Coprime (a / Nat.gcd a n) (b / Nat.gcd b n) := fun {a b} hcop => by
    have hgm : Nat.gcd (a * b) n = Nat.gcd a n * Nat.gcd b n := by
      rw [Nat.gcd_comm, hcop.gcd_mul n, Nat.gcd_comm n a, Nat.gcd_comm n b]
    exact ⟨hgm ▸ (Nat.div_mul_div_comm (Nat.gcd_dvd_left a n) (Nat.gcd_dvd_left b n)).symm,
      (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left a n))).coprime_dvd_right
        (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left b n))⟩
  have hL_mult : L.IsMultiplicative := ⟨by simp [L, ramanujanSum], fun {a b} hcop => by
    obtain ⟨hdiv, hcop_d⟩ := hdiv_gcd_mul hcop
    simp only [L, ArithmeticFunction.coe_mk, ramanujanSum_mul_of_coprime hcop, hdiv,
      Nat.totient_mul hcop_d, Nat.cast_mul]; ring⟩
  have hR_mult : R.IsMultiplicative := ⟨by simp [R], fun {a b} hcop => by
    obtain ⟨hdiv, hcop_d⟩ := hdiv_gcd_mul hcop
    simp only [R, ArithmeticFunction.coe_mk, hdiv,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_d,
      Nat.totient_mul hcop, Nat.cast_mul]; ring⟩
  exact congrArg (fun h : ArithmeticFunction ℤ => h q)
    ((ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers L hL_mult R hR_mult).mpr
      fun _ _ hp => ramanujanSum_kluyver_holder_prime_pow hp n)

/-- **Ramanujan divisor-sum orthogonality (1918):** for every `q ≥ 1` and `n : ℕ`,
`∑_{d ∣ q} c_d(n) = if q ∣ n then q else 0`. -/
theorem sum_ramanujanSum_divisors {q : ℕ} (hq : q ≠ 0) (n : ℕ) :
    ∑ d ∈ q.divisors, ramanujanSum d n = if q ∣ n then (q : ℤ) else 0 := by
  have h : (divId n * μ * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) q = divId n q := by
    rw [mul_assoc, ArithmeticFunction.moebius_mul_coe_zeta, mul_one]
  rw [ArithmeticFunction.coe_mul_zeta_apply] at h
  simpa [ramanujanSum_eq_mul_moebius, divId, hq] using h

private theorem div_div_eq_div_mul_of_dvd {q d g : ℕ} (hdq : d ∣ q) (hgd : g ∣ d) (hd : 0 < d) :
    q / (d / g) = q / d * g :=
  Nat.div_eq_of_eq_mul_left (Nat.div_pos (Nat.le_of_dvd hd hgd) (Nat.pos_of_dvd_of_pos hgd hd)) (by
    calc q = q / d * d := (Nat.div_mul_cancel hdq).symm
      _ = q / d * (d / g * g) := by rw [Nat.div_mul_cancel hgd]
      _ = q / d * g * (d / g) := by ring)

private theorem sum_divisors_coprime_pow_partition {S : Type u} [CommRing S] {q d : ℕ}
    (hq : q ≠ 0) (hdq : d ∣ q) (ζ : S) (n : ℕ) :
    ∑ e ∈ d.divisors,
        ∑ b ∈ (Finset.range e).filter (fun b => Nat.Coprime b e), (ζ ^ (q / e)) ^ (b * n) =
      ∑ k ∈ Finset.range d, (ζ ^ (q / d)) ^ (k * n) := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdq (Nat.pos_of_ne_zero hq)
  rw [← Nat.sum_div_divisors (f := fun e =>
    ∑ b ∈ (Finset.range e).filter (fun b => Nat.Coprime b e), (ζ ^ (q / e)) ^ (b * n))]
  conv_rhs =>
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun k => Nat.gcd k d)
      (fun k _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right k d, hd_pos.ne'⟩)]
  refine Finset.sum_congr rfl fun g hg => ?_
  have hgd : g ∣ d := (Nat.mem_divisors.mp hg).1
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hgd hd_pos
  refine Finset.sum_nbij (g * ·) ?_ (fun _ _ _ _ heq => Nat.eq_of_mul_eq_mul_left hg_pos heq) ?_ ?_
  · intro b hb
    rcases Finset.mem_filter.mp hb with ⟨hbr, hcop⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.mul_div_cancel' hgd ▸ Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hbr) hg_pos), ?_⟩
    conv_lhs => rw [← Nat.mul_div_cancel' hgd]
    rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
  · intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hkr, hgcd⟩
    exact ⟨k / g, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.div_lt_div_of_lt_of_dvd hgd (Finset.mem_range.mp hkr)),
      hgcd ▸ Nat.coprime_div_gcd_div_gcd (hgcd.symm ▸ hg_pos)⟩,
      Nat.mul_div_cancel' (hgcd ▸ Nat.gcd_dvd_left k d)⟩
  · intro b _
    rw [div_div_eq_div_mul_of_dvd hdq hgd hd_pos, ← pow_mul, ← pow_mul]
    congr 1
    ring

private theorem sum_range_mul_blocks {M : Type*} [AddCommMonoid M] {r d' : ℕ} (f : ℕ → M) :
    ∑ k ∈ Finset.range (r * d'), f k =
      ∑ b ∈ Finset.range r, ∑ j ∈ Finset.range d', f (b * d' + j) := by
  induction r with
  | zero => simp
  | succ r ih => rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]

private theorem sum_range_mul_mod_coprime {M : Type*} [AddCommMonoid M] {d' n₀ : ℕ}
    (hd' : 0 < d') (hcop : Nat.Coprime d' n₀) (f : ℕ → M) :
    ∑ j ∈ Finset.range d', f ((j * n₀) % d') = ∑ m ∈ Finset.range d', f m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd'.ne'
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  change ∑ j : ZMod (k + 1), f ((j.val * n₀) % (k + 1)) = ∑ m : ZMod (k + 1), f m.val
  refine Eq.trans ?_ (Equiv.sum_comp (ZMod.unitOfCoprime n₀ hcop.symm).mulRight
    (fun z : ZMod (k + 1) => f z.val))
  refine Finset.sum_congr rfl fun j _ => ?_
  change f ((j.val * n₀) % (k + 1)) = f ((j * (n₀ : ZMod (k + 1))).val)
  simp [ZMod.val_mul, ZMod.val_natCast]

private theorem sum_range_pow_eq_ite_dvd {S : Type u} [CommRing S] {q d : ℕ} (hq : q ≠ 0)
    (hdq : d ∣ q) (ζ : S) (hζq : ζ ^ q = 1)
    (hgeom : ∀ e ∈ q.divisors, e ≠ 1 → ∑ k ∈ Finset.range e, (ζ ^ (q / e)) ^ k = 0) (n : ℕ) :
    ∑ k ∈ Finset.range d, (ζ ^ (q / d)) ^ (k * n) = if d ∣ n then (d : S) else 0 := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdq (Nat.pos_of_ne_zero hq)
  by_cases hdn : d ∣ n
  · rcases hdn with ⟨m, rfl⟩
    rw [ite_eq_left (dvd_mul_right d m)]
    have hone : ∀ k : ℕ, (ζ ^ (q / d)) ^ (k * (d * m)) = 1 := fun k => by
      rw [← pow_mul, show q / d * (k * (d * m)) = q * (k * m) by
        calc q / d * (k * (d * m)) = (q / d * d) * (k * m) := by ring
          _ = q * (k * m) := by rw [Nat.div_mul_cancel hdq], pow_mul, hζq, one_pow]
    simp [hone]
  · rw [ite_eq_right hdn]
    set r := Nat.gcd d n
    have hrd : r ∣ d := Nat.gcd_dvd_left d n
    have hrn : r ∣ n := Nat.gcd_dvd_right d n
    have hr_pos : 0 < r := Nat.gcd_pos_of_pos_left n hd_pos
    set d' := d / r
    set n₀ := n / r
    have hd'_pos : 0 < d' := Nat.div_pos (Nat.le_of_dvd hd_pos hrd) hr_pos
    have hd'_dvd_q : d' ∣ q := (Nat.div_dvd_of_dvd hrd).trans hdq
    have hd'_ne1 : d' ≠ 1 := fun h1 => hdn
      ((by simpa [d', h1] using Nat.mul_div_cancel' hrd : r = d) ▸ hrn)
    set ω : S := ζ ^ (q / d')
    have hω_pow : ω ^ d' = 1 := by rw [← pow_mul, Nat.div_mul_cancel hd'_dvd_q, hζq]
    have hterm : ∀ k : ℕ, (ζ ^ (q / d)) ^ (k * n) = ω ^ ((k * n₀) % d') := fun k => by
      have hexp : q / d * (k * n) = q / d' * (k * n₀) := by
        rw [div_div_eq_div_mul_of_dvd hdq hrd hd_pos,
          show k * n = k * (r * n₀) by rw [Nat.mul_div_cancel' hrn]]
        ring
      rw [← pow_mul, hexp, pow_mul]
      conv_lhs => rw [← Nat.div_add_mod (k * n₀) d']
      rw [pow_add, pow_mul, hω_pow, one_pow, one_mul]
    rw [show Finset.range d = Finset.range (r * d') from
        congrArg Finset.range (Nat.mul_div_cancel' hrd).symm, sum_range_mul_blocks]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Finset.sum_congr rfl fun j _ => by
        rw [hterm, show (b * d' + j) * n₀ = j * n₀ + d' * (b * n₀) by ring,
          Nat.add_mul_mod_self_left],
      sum_range_mul_mod_coprime hd'_pos (Nat.coprime_div_gcd_div_gcd hr_pos) (fun m => ω ^ m)]
    exact hgeom d' (Nat.mem_divisors.mpr ⟨hd'_dvd_q, hq⟩) hd'_ne1

/-- Pure-algebraic primitive `q`-th cyclotomic root trace equality over ANY commutative ring `S`:
if `ζ ^ q = 1` and all nontrivial divisor geometric sub-sums vanish, then
`∑_{a < q, gcd(a, q) = 1} ζ ^ (a * n) = (ramanujanSum q n : S)`. -/
theorem sum_coprime_pow_eq_ramanujanSum {S : Type u} [CommRing S] {q : ℕ} (hq : q ≠ 0)
    (ζ : S) (hζq : ζ ^ q = 1)
    (hgeom : ∀ d ∈ q.divisors, d ≠ 1 → ∑ k ∈ Finset.range d, (ζ ^ (q / d)) ^ k = 0) (n : ℕ) :
    ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), ζ ^ (a * n) =
      (ramanujanSum q n : S) := by
  let F : ℕ → S := fun d =>
    ∑ b ∈ (Finset.range d).filter (fun b => Nat.Coprime b d), (ζ ^ (q / d)) ^ (b * n)
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq_on (R := S) (q.divisors : Set ℕ)
    (fun a b hab hb => Nat.mem_divisors.mpr ⟨hab.trans (Nat.mem_divisors.mp hb).1, hq⟩)).mp
    (fun d _ hd => by
      have hdq := (Nat.mem_divisors.mp hd).1
      rw [sum_divisors_coprime_pow_partition hq hdq ζ n,
        sum_range_pow_eq_ite_dvd hq hdq ζ hζq hgeom n])
    q (Nat.pos_of_ne_zero hq) (Nat.mem_divisors.mpr ⟨dvd_rfl, hq⟩)
  have hFq : F q = ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), ζ ^ (a * n) := by
    simp only [F, Nat.div_self (Nat.pos_of_ne_zero hq), pow_one]
  rw [← hFq, show F q = _ from hinv.symm, ramanujanSum_eq_mul_moebius, ArithmeticFunction.mul_apply,
    Int.cast_sum, Nat.sum_divisorsAntidiagonal' (fun x y => μ x • (if y ∣ n then (y : S) else 0)),
    Nat.sum_divisorsAntidiagonal (fun x y => ((divId n x * μ y : ℤ) : S))]
  refine Finset.sum_congr rfl fun d hd => ?_
  by_cases hdn : d ∣ n <;> simp [divId, (Nat.pos_of_mem_divisors hd).ne', hdn, mul_comm]

end Cslib.NumberTheory.RamanujanSumsAndThreeSquares
