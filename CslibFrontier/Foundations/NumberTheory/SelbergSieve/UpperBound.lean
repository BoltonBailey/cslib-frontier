/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.SelbergSieve

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Selberg's $\Lambda^2$ Upper-Bound Sieve Step Infrastructure

This module develops foundational step infrastructure for Selberg's $\Lambda^2$ upper-bound sieve
(after [Selberg1947], [IwaniecKowalski2004], and [MontgomeryVaughan2007]; not registered
endpoints — downstream consumers and `CslibFrontierResults/` registration are tracked in `#17942`)
on top of Mathlib's `BoundingSieve` and `SelbergSieve` structures in
`Mathlib.NumberTheory.SelbergSieve`.

Mathlib defines `BoundingSieve.lambdaSquared`, `BoundingSieve.selbergTerms`, and the diagonalized
main-term quadratic form `BoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq`. Here we define the
truncated Selberg denominator `selbergSum s` and Selberg's `Λ²` weight choice `selbergWeights s`
supported on divisors `d ∣ s.prodPrimes` with `d ≤ √s.level`, prove `|selbergWeights s d| ≤ 1`,
evaluate the diagonalized main term `(selbergSum s)⁻¹`, and derive upper-bound sieve inequalities
with both the quadratic `d₁.lcm d₂` remainder sum and the `3 ^ d.primeFactors.card` divisor-sum
remainder bound.

## Main definitions

* `Cslib.NumberTheory.SelbergSieve.selbergSum`: truncated Selberg denominator
  `∑ l ∈ s.prodPrimes.divisors with (l : ℝ) ≤ √s.level, s.selbergTerms l`.
* `Cslib.NumberTheory.SelbergSieve.selbergWeights`: Selberg's `Λ²` weight choice supported on
  `{d ∣ s.prodPrimes | (d : ℝ) ≤ √s.level}`.

## Main results

* `Cslib.NumberTheory.SelbergSieve.abs_selbergWeights_le_one`: `|selbergWeights s d| ≤ 1`.
* `Cslib.NumberTheory.SelbergSieve.mainSum_lambdaSquared_selbergWeights`: exact main-term
  evaluation `s.mainSum (lambdaSquared (selbergWeights s)) = (selbergSum s)⁻¹`.
* `Cslib.NumberTheory.SelbergSieve.errSum_lambdaSquared_selbergWeights_le`: quadratic error-sum
  bound over `d₁, d₂ ≤ √s.level`.
* `Cslib.NumberTheory.SelbergSieve.errSum_lambdaSquared_selbergWeights_le_divisor_sum`:
  error bound by `∑ d ∣ s.prodPrimes with d ≤ s.level, 3 ^ ω(d) * |s.rem d|`.
* `Cslib.NumberTheory.SelbergSieve.siftedSum_le_selberg`,
  `Cslib.NumberTheory.SelbergSieve.siftedSum_le_totalMass_div_selbergSum_add_err`,
  `Cslib.NumberTheory.SelbergSieve.siftedSum_le_totalMass_div_selbergSum_add_mul_level`:
  intermediate foundational steps for Selberg's `Λ²` upper-bound sieve inequalities
  (after [Selberg1947]; not registered endpoints, tracked in `#17942`).

## References

* [H. Iwaniec and E. Kowalski, *Analytic Number Theory*][IwaniecKowalski2004]
* [H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I*][MontgomeryVaughan2007]
* [A. Selberg, *On an elementary method in the theory of primes*][Selberg1947]
-/

public section

namespace Cslib.NumberTheory.SelbergSieve

open scoped ArithmeticFunction.Moebius
open ArithmeticFunction BoundingSieve Finset

/-- The truncated Selberg denominator `G(√y) = ∑_{l ∣ P, l ≤ √y} g(l)`. -/
@[expose] noncomputable def selbergSum (s : SelbergSieve) : ℝ :=
  ∑ l ∈ s.prodPrimes.divisors.filter (fun (l : ℕ) => (l : ℝ) ≤ √s.level), s.selbergTerms l

/-- `1 ≤ selbergSum s`, since `l = 1` lies in the truncated divisor sum with `selbergTerms 1 = 1`
and all remaining terms are positive. -/
theorem one_le_selbergSum (s : SelbergSieve) : 1 ≤ selbergSum s := by
  have h1_mem : 1 ∈ s.prodPrimes.divisors.filter (fun (l : ℕ) => (l : ℝ) ≤ √s.level) := by
    rw [mem_filter, Nat.mem_divisors]
    exact ⟨⟨one_dvd _, s.prodPrimes_ne_zero⟩, by simpa using Real.one_le_sqrt.mpr s.one_le_level⟩
  have hnonneg : ∀ l ∈ s.prodPrimes.divisors.filter (fun (l : ℕ) => (l : ℝ) ≤ √s.level),
      0 ≤ s.selbergTerms l := fun l hl =>
    (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (mem_filter.mp hl).1)).le
  calc (1 : ℝ) = s.selbergTerms 1 := s.selbergTerms_isMultiplicative.map_one.symm
    _ ≤ selbergSum s := single_le_sum hnonneg h1_mem

/-- `selbergSum s` is strictly positive. -/
theorem selbergSum_pos (s : SelbergSieve) : 0 < selbergSum s :=
  lt_of_lt_of_le zero_lt_one (one_le_selbergSum s)

/-- `selbergSum s` is nonzero. -/
theorem selbergSum_ne_zero (s : SelbergSieve) : selbergSum s ≠ 0 :=
  (selbergSum_pos s).ne'

/-- Selberg's `Λ²` weight choice for `SelbergSieve`: for `d ∣ P` and `d ≤ √y`,
`λ_d = μ(d) * (∏_{p ∣ d} (1 - ν(p))⁻¹) * (∑_{k ∣ P/d, d*k ≤ √y} g(k)) / selbergSum s`,
and `0` otherwise. -/
noncomputable def selbergWeights (s : SelbergSieve) (d : ℕ) : ℝ :=
  if d ∣ s.prodPrimes ∧ (d : ℝ) ≤ √s.level then
    ((μ d : ℝ) * (∏ p ∈ d.primeFactors, (1 - s.nu p)⁻¹) *
      ∑ k ∈ (s.prodPrimes / d).divisors.filter (fun (k : ℕ) => ((d * k : ℕ) : ℝ) ≤ √s.level),
        s.selbergTerms k) / selbergSum s
  else 0

/-- Equation lemma for `selbergWeights`. -/
theorem selbergWeights_apply (s : SelbergSieve) (d : ℕ) :
    selbergWeights s d =
      if d ∣ s.prodPrimes ∧ (d : ℝ) ≤ √s.level then
        ((μ d : ℝ) * (∏ p ∈ d.primeFactors, (1 - s.nu p)⁻¹) *
          ∑ k ∈ (s.prodPrimes / d).divisors.filter
              (fun (k : ℕ) => ((d * k : ℕ) : ℝ) ≤ √s.level),
            s.selbergTerms k) / selbergSum s
      else 0 := by
  unfold selbergWeights
  rfl

/-- `selbergWeights s d` vanishes when `¬ d ∣ s.prodPrimes`. -/
theorem selbergWeights_eq_zero_of_not_dvd (s : SelbergSieve) {d : ℕ} (hd : ¬ d ∣ s.prodPrimes) :
    selbergWeights s d = 0 := by
  rw [selbergWeights_apply, ite_eq_right]
  intro h
  exact absurd h.1 hd

/-- `selbergWeights s d` vanishes when `√s.level < d`. -/
theorem selbergWeights_eq_zero_of_gt (s : SelbergSieve) {d : ℕ} (hd : √s.level < d) :
    selbergWeights s d = 0 := by
  rw [selbergWeights_apply, ite_eq_right]
  intro h
  exact absurd h.2 (not_le_of_gt hd)

/-- `selbergWeights s 1 = 1`. -/
theorem selbergWeights_one (s : SelbergSieve) : selbergWeights s 1 = 1 := by
  have hcond : (1 : ℕ) ∣ s.prodPrimes ∧ ((1 : ℕ) : ℝ) ≤ √s.level :=
    ⟨one_dvd _, by simpa using Real.one_le_sqrt.mpr s.one_le_level⟩
  rw [selbergWeights_apply, ite_eq_left hcond, moebius_apply_one]
  simp only [Int.cast_one, Nat.primeFactors_one, prod_empty, mul_one, one_mul, Nat.div_one]
  exact div_self (selbergSum_ne_zero s)

private lemma sum_divisors_dvd {M : Type*} [AddCommMonoid M] {m l : ℕ}
    (hm0 : m ≠ 0) (hlm : l ∣ m) (f : ℕ → M) :
    ∑ d ∈ m.divisors.filter (l ∣ ·), f d = ∑ r ∈ (m / l).divisors, f (l * r) := by
  have hl_pos : 0 < l := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hm0 hlm)
  have hml0 : m / l ≠ 0 :=
    Nat.div_ne_zero_iff.mpr ⟨hl_pos.ne', Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hlm⟩
  refine sum_nbij' (fun d => d / l) (fun r => l * r) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨hd_div, hld⟩ := mem_filter.mp hd
    have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd_div
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_left hl_pos
      (by rwa [Nat.mul_div_cancel' hld, Nat.mul_div_cancel' hlm]), hml0⟩
  · intro r hr
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_of_dvd_div hlm (Nat.dvd_of_mem_divisors hr), hm0⟩, dvd_mul_right l r⟩
  · intro d hd
    exact Nat.mul_div_cancel' (mem_filter.mp hd).2
  · intro r _
    exact Nat.mul_div_cancel_left r hl_pos
  · intro d hd
    rw [Nat.mul_div_cancel' (mem_filter.mp hd).2]

private lemma mul_sum_selbergTerms_eq (s : SelbergSieve) {d : ℕ} (hd : d ∣ s.prodPrimes) :
    s.selbergTerms d *
        ∑ k ∈ (s.prodPrimes / d).divisors.filter (fun (k : ℕ) => ((d * k : ℕ) : ℝ) ≤ √s.level),
          s.selbergTerms k =
      ∑ m ∈ s.prodPrimes.divisors.filter (fun (m : ℕ) => (m : ℝ) ≤ √s.level),
        if d ∣ m then s.selbergTerms m else 0 := by
  have hcop : ∀ k ∈ (s.prodPrimes / d).divisors, d.Coprime k := fun k hk =>
    (Nat.coprime_of_squarefree_mul
      ((Nat.mul_div_cancel' hd).symm ▸ s.prodPrimes_squarefree)).coprime_dvd_right
      (Nat.dvd_of_mem_divisors hk)
  have hswap : ∑ m ∈ s.prodPrimes.divisors.filter (fun (m : ℕ) => (m : ℝ) ≤ √s.level),
        (if d ∣ m then s.selbergTerms m else 0) =
      ∑ m ∈ s.prodPrimes.divisors.filter (d ∣ ·),
        (if (m : ℝ) ≤ √s.level then s.selbergTerms m else 0) := by
    rw [sum_filter, sum_filter]
    refine sum_congr rfl fun m _ => by split_ifs <;> rfl
  rw [hswap, sum_divisors_dvd s.prodPrimes_ne_zero hd
      (fun m => if (m : ℝ) ≤ √s.level then s.selbergTerms m else 0), ← sum_filter, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  exact (s.selbergTerms_isMultiplicative.map_mul_of_coprime (hcop k (mem_filter.mp hk).1)).symm

private lemma nu_mul_selbergWeights_eq (s : SelbergSieve) {d : ℕ} (hd : d ∣ s.prodPrimes) :
    s.nu d * selbergWeights s d =
      (μ d : ℝ) * (∑ m ∈ s.prodPrimes.divisors.filter (fun (m : ℕ) => (m : ℝ) ≤ √s.level),
        if d ∣ m then s.selbergTerms m else 0) / selbergSum s := by
  by_cases hdz : (d : ℝ) ≤ √s.level
  · rw [selbergWeights_apply, ite_eq_left ⟨hd, hdz⟩, mul_div_assoc',
      ← mul_sum_selbergTerms_eq s hd, s.selbergTerms_apply d]
    congr 1
    ring
  · rw [selbergWeights_eq_zero_of_gt s (lt_of_not_ge hdz), mul_zero, eq_comm]
    have hzero : ∑ m ∈ s.prodPrimes.divisors.filter (fun (m : ℕ) => (m : ℝ) ≤ √s.level),
        (if d ∣ m then s.selbergTerms m else 0) = 0 := by
      refine sum_eq_zero fun m hm => ite_eq_right fun hdm => ?_
      obtain ⟨hm_div, hm_le⟩ := mem_filter.mp hm
      have hdm_real : (d : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (Nat.pos_of_mem_divisors hm_div) hdm
      exact absurd (hdm_real.trans hm_le) hdz
    rw [hzero, mul_zero, zero_div]

private lemma sum_dvd_moebius_eq_ite {m l : ℕ} (hm : Squarefree m) (hlm : l ∣ m) :
    (∑ d ∈ m.divisors, if l ∣ d then (μ d : ℝ) else 0) = if m = l then (μ l : ℝ) else 0 := by
  have hcop : ∀ r ∈ (m / l).divisors, l.Coprime r := fun r hr =>
    (Nat.coprime_of_squarefree_mul ((Nat.mul_div_cancel' hlm).symm ▸ hm)).coprime_dvd_right
      (Nat.dvd_of_mem_divisors hr)
  rw [← sum_filter, sum_divisors_dvd hm.ne_zero hlm]
  have hsum_r : ∑ r ∈ (m / l).divisors, (μ (l * r) : ℝ) =
      (μ l : ℝ) * ∑ r ∈ (m / l).divisors, (μ r : ℝ) := by
    rw [mul_sum]
    refine sum_congr rfl fun r hr => ?_
    rw [← Int.cast_mul, isMultiplicative_moebius.map_mul_of_coprime (hcop r hr)]
  have hzeta : ∑ r ∈ (m / l).divisors, (μ r : ℝ) = if m / l = 1 then 1 else 0 := by
    have h1 := congrArg (fun (f : ArithmeticFunction ℝ) => f (m / l))
      (coe_moebius_mul_coe_zeta (R := ℝ))
    rw [coe_mul_zeta_apply] at h1
    simpa [ArithmeticFunction.one_apply] using h1
  rw [hsum_r, hzeta]
  split_ifs with hml1 hml2 hml2
  · rw [mul_one]
  · exact absurd (by rw [← Nat.mul_div_cancel' hlm, hml1, mul_one]) hml2
  · exact absurd (hml2 ▸ Nat.div_self (Nat.pos_of_ne_zero hm.ne_zero)) hml1
  · rw [mul_zero]

private lemma linear_term_selbergWeights (s : SelbergSieve) {l : ℕ} (hl : l ∣ s.prodPrimes) :
    (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * selbergWeights s d else 0) =
      if (l : ℝ) ≤ √s.level then (μ l : ℝ) * s.selbergTerms l / selbergSum s else 0 := by
  let D := s.prodPrimes.divisors.filter (fun (m : ℕ) => (m : ℝ) ≤ √s.level)
  calc ∑ d ∈ s.prodPrimes.divisors, (if l ∣ d then s.nu d * selbergWeights s d else 0)
      = ∑ d ∈ s.prodPrimes.divisors,
          ∑ m ∈ D, (if l ∣ d ∧ d ∣ m then (μ d : ℝ) * s.selbergTerms m else 0) / selbergSum s := by
        refine sum_congr rfl fun d hd => ?_
        by_cases hld : l ∣ d
        · rw [ite_eq_left hld, nu_mul_selbergWeights_eq s (Nat.dvd_of_mem_divisors hd),
            mul_sum, sum_div]
          exact sum_congr rfl fun m _ => by by_cases hdm : d ∣ m <;> simp [hld, hdm]
        · rw [ite_eq_right hld]
          exact (sum_eq_zero fun m _ => by simp [hld]).symm
    _ = (∑ m ∈ D, s.selbergTerms m *
          ∑ d ∈ s.prodPrimes.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) / selbergSum s := by
        rw [sum_comm, sum_div]
        refine sum_congr rfl fun m _ => ?_
        rw [mul_sum, sum_div]
        exact sum_congr rfl fun d _ => by split_ifs <;> ring
    _ = (∑ m ∈ D, if m = l then (μ l : ℝ) * s.selbergTerms l else 0) / selbergSum s := by
        congr 1
        refine sum_congr rfl fun m hm => ?_
        have hmP : m ∣ s.prodPrimes := Nat.dvd_of_mem_divisors (mem_filter.mp hm).1
        rw [← sum_filter, ← filter_filter, filter_comm,
          Nat.divisors_filter_dvd_of_dvd s.prodPrimes_ne_zero hmP, sum_filter]
        by_cases hlm : l ∣ m
        · rw [sum_dvd_moebius_eq_ite (s.squarefree_of_dvd_prodPrimes hmP) hlm]
          split_ifs with hml
          · subst hml; ring
          · rw [mul_zero]
        · have hne : m ≠ l := fun h => hlm (h ▸ dvd_rfl)
          rw [sum_eq_zero (fun d hd => ite_eq_right fun hld =>
            hlm (hld.trans (Nat.dvd_of_mem_divisors hd))), mul_zero, ite_eq_right hne]
    _ = if (l : ℝ) ≤ √s.level then (μ l : ℝ) * s.selbergTerms l / selbergSum s else 0 := by
        have hmem : l ∈ D ↔ (l : ℝ) ≤ √s.level := by
          simp [D, Nat.mem_divisors, hl, s.prodPrimes_ne_zero]
        rw [show (∑ m ∈ D, if m = l then (μ l : ℝ) * s.selbergTerms l else 0) =
            if l ∈ D then (μ l : ℝ) * s.selbergTerms l else 0 from
          sum_ite_eq' D l (fun _ => (μ l : ℝ) * s.selbergTerms l)]
        by_cases hlz : (l : ℝ) ≤ √s.level <;> simp [hmem, hlz]

/-- The exact diagonalized main term for Selberg's `Λ²` weights is `(selbergSum s)⁻¹`. -/
theorem mainSum_lambdaSquared_selbergWeights (s : SelbergSieve) :
    s.mainSum (lambdaSquared (selbergWeights s)) = (selbergSum s)⁻¹ := by
  rw [mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  calc ∑ l ∈ s.prodPrimes.divisors, (s.selbergTerms l)⁻¹ *
          (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * selbergWeights s d else 0) ^ 2
      = ∑ l ∈ s.prodPrimes.divisors.filter (fun (l : ℕ) => (l : ℝ) ≤ √s.level),
          s.selbergTerms l / (selbergSum s) ^ 2 := by
        rw [sum_filter]
        refine sum_congr rfl fun l hl => ?_
        have hlP : l ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hl
        rw [linear_term_selbergWeights s hlP]
        split_ifs
        · have hμ : ((μ l : ℝ)) ^ 2 = 1 := by
            exact_mod_cast moebius_sq_eq_one_of_squarefree (s.squarefree_of_dvd_prodPrimes hlP)
          have hg : s.selbergTerms l ≠ 0 := (s.selbergTerms_pos hlP).ne'
          field_simp [hg, selbergSum_ne_zero s]
          rw [hμ]
        · simp
    _ = (selbergSum s)⁻¹ := by
        rw [← sum_div, ← selbergSum]
        have hS : selbergSum s ≠ 0 := selbergSum_ne_zero s
        field_simp [hS]

private lemma prod_one_sub_nu_inv_mul_sum_le (s : SelbergSieve) {d : ℕ} (hd : d ∣ s.prodPrimes) :
    (∏ p ∈ d.primeFactors, (1 - s.nu p)⁻¹) *
        ∑ k ∈ (s.prodPrimes / d).divisors.filter (fun (k : ℕ) => ((d * k : ℕ) : ℝ) ≤ √s.level),
          s.selbergTerms k ≤ selbergSum s := by
  have hP0 : s.prodPrimes ≠ 0 := s.prodPrimes_ne_zero
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hP0 hd
  have hcop_P : d.Coprime (s.prodPrimes / d) :=
    Nat.coprime_of_squarefree_mul ((Nat.mul_div_cancel' hd).symm ▸ s.prodPrimes_squarefree)
  have hprod_eq : ∏ p ∈ d.primeFactors, (1 - s.nu p)⁻¹ = ∑ m ∈ d.divisors, s.selbergTerms m := by
    have h1 := s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hd
    rw [← sum_filter, Nat.divisors_filter_dvd_of_dvd hP0 hd, s.selbergTerms_apply d,
      mul_right_comm, mul_inv_cancel₀ (s.nu_ne_zero hd), one_mul] at h1
    exact h1.symm
  rw [hprod_eq, sum_mul_sum, ← sum_product']
  calc ∑ x ∈ d.divisors ×ˢ
          ((s.prodPrimes / d).divisors.filter (fun (k : ℕ) => ((d * k : ℕ) : ℝ) ≤ √s.level)),
          s.selbergTerms x.1 * s.selbergTerms x.2
      = ∑ x ∈ d.divisors ×ˢ
          ((s.prodPrimes / d).divisors.filter (fun (k : ℕ) => ((d * k : ℕ) : ℝ) ≤ √s.level)),
          s.selbergTerms (x.1 * x.2) := by
        refine sum_congr rfl fun ⟨m, k⟩ hx => ?_
        obtain ⟨hm, hk⟩ := mem_product.mp hx
        have hmk : m.Coprime k :=
          (hcop_P.coprime_dvd_left (Nat.dvd_of_mem_divisors hm)).coprime_dvd_right
            (Nat.dvd_of_mem_divisors (mem_filter.mp hk).1)
        exact (s.selbergTerms_isMultiplicative.map_mul_of_coprime hmk).symm
    _ ≤ selbergSum s := by
        rw [selbergSum]
        refine sum_le_sum_of_injOn (fun x => x.1 * x.2) ?_ ?_ (fun _ _ => le_rfl) ?_
        · rintro ⟨m₁, k₁⟩ hx₁ ⟨m₂, k₂⟩ hx₂ heq
          dsimp only at heq
          obtain ⟨hm₁, hk₁⟩ := mem_product.mp hx₁
          obtain ⟨hm₂, hk₂⟩ := mem_product.mp hx₂
          have hm₁d : m₁ ∣ d := Nat.dvd_of_mem_divisors hm₁
          have hm₂d : m₂ ∣ d := Nat.dvd_of_mem_divisors hm₂
          have hk₁P : k₁ ∣ s.prodPrimes / d := Nat.dvd_of_mem_divisors (mem_filter.mp hk₁).1
          have hk₂P : k₂ ∣ s.prodPrimes / d := Nat.dvd_of_mem_divisors (mem_filter.mp hk₂).1
          have hf : m₁ = m₂ := Nat.dvd_antisymm
            (((hcop_P.coprime_dvd_left hm₁d).coprime_dvd_right hk₂P).dvd_of_dvd_mul_right
              (heq ▸ dvd_mul_right m₁ k₁))
            (((hcop_P.coprime_dvd_left hm₂d).coprime_dvd_right hk₁P).dvd_of_dvd_mul_right
              (heq.symm ▸ dvd_mul_right m₂ k₂))
          exact Prod.ext hf (mul_left_cancel₀ (Nat.pos_of_mem_divisors hm₁).ne' (hf ▸ heq))
        · rw [image_subset_iff]
          rintro ⟨m, k⟩ hx
          obtain ⟨hm, hk⟩ := mem_product.mp hx
          obtain ⟨hk_div, hk_le⟩ := mem_filter.mp hk
          have hm_dvd : m ∣ d := Nat.dvd_of_mem_divisors hm
          have hk_dvd : k ∣ s.prodPrimes / d := Nat.dvd_of_mem_divisors hk_div
          refine mem_filter.mpr ⟨Nat.mem_divisors.mpr
            ⟨(mul_dvd_mul hm_dvd hk_dvd).trans (Nat.mul_div_cancel' hd).dvd, hP0⟩, ?_⟩
          have hm_le_d : m ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hm_dvd
          exact (Nat.cast_le.mpr (Nat.mul_le_mul_right k hm_le_d)).trans hk_le
        · intro n hn _
          exact (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (mem_filter.mp hn).1)).le

/-- Weight bound: `|selbergWeights s d| ≤ 1` for every `d : ℕ`. -/
theorem abs_selbergWeights_le_one (s : SelbergSieve) (d : ℕ) :
    |selbergWeights s d| ≤ 1 := by
  by_cases hcond : d ∣ s.prodPrimes ∧ (d : ℝ) ≤ √s.level
  · obtain ⟨hd, hdz⟩ := hcond
    let T := (∏ p ∈ d.primeFactors, (1 - s.nu p)⁻¹) *
      ∑ k ∈ (s.prodPrimes / d).divisors.filter
          (fun (k : ℕ) => ((d * k : ℕ) : ℝ) ≤ √s.level),
        s.selbergTerms k
    have hT_nonneg : 0 ≤ T := by
      refine mul_nonneg (prod_nonneg fun p hp => ?_) (sum_nonneg fun k hk =>
        (s.selbergTerms_pos ((Nat.dvd_of_mem_divisors (mem_filter.mp hk).1).trans
          (Nat.div_dvd_of_dvd hd))).le)
      have hp_dvd : p ∣ s.prodPrimes := (Nat.dvd_of_mem_primeFactors hp).trans hd
      exact inv_nonneg.mpr (sub_nonneg.mpr (s.nu_lt_one_of_prime p
        (Nat.prime_of_mem_primeFactors hp) hp_dvd).le)
    have hT_le : T ≤ selbergSum s := prod_one_sub_nu_inv_mul_sum_le s hd
    have hμ : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
    rw [selbergWeights_apply, ite_eq_left ⟨hd, hdz⟩, abs_div, mul_assoc, abs_mul,
      abs_of_nonneg (selbergSum_pos s).le, abs_of_nonneg hT_nonneg]
    exact (div_le_one (selbergSum_pos s)).mpr
      (by simpa only [one_mul] using mul_le_mul hμ hT_le hT_nonneg zero_le_one)
  · rw [selbergWeights_apply, ite_eq_right hcond, abs_zero]
    exact zero_le_one

private lemma lcm_le_level {s : SelbergSieve} {d₁ d₂ : ℕ}
    (hd1 : d₁ ∈ s.prodPrimes.divisors.filter (fun (x : ℕ) => (x : ℝ) ≤ √s.level))
    (hd2 : d₂ ∈ s.prodPrimes.divisors.filter (fun (x : ℕ) => (x : ℝ) ≤ √s.level)) :
    (d₁.lcm d₂ : ℝ) ≤ s.level := by
  obtain ⟨hd1_div, hd1_le⟩ := mem_filter.mp hd1
  obtain ⟨hd2_div, hd2_le⟩ := mem_filter.mp hd2
  have hnat : d₁.lcm d₂ ≤ d₁ * d₂ := Nat.le_of_dvd
    (Nat.mul_pos (Nat.pos_of_mem_divisors hd1_div) (Nat.pos_of_mem_divisors hd2_div))
    (Nat.lcm_dvd_mul d₁ d₂)
  calc (d₁.lcm d₂ : ℝ) ≤ (d₁ : ℝ) * d₂ := by exact_mod_cast hnat
    _ ≤ √s.level * √s.level := mul_le_mul hd1_le hd2_le (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    _ = s.level := Real.mul_self_sqrt (zero_le_one.trans s.one_le_level)

private lemma card_lcm_eq_three_pow {d : ℕ} (hd : Squarefree d) :
    ∑ d₁ ∈ d.divisors, ∑ d₂ ∈ d.divisors, (if d = d₁.lcm d₂ then (1 : ℝ) else 0) =
      (3 : ℝ) ^ d.primeFactors.card := by
  have hcard : ((d.divisors ×ˢ d.divisors).filter (fun x => d = x.1.lcm x.2)).card =
      (d.divisors.sigma fun d₁ => d₁.divisors).card := by
    refine card_nbij' (fun x => ⟨x.1, x.2 / (d / x.1)⟩) (fun z => (z.1, (d / z.1) * z.2))
      ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hx_mem, hlcm⟩ := mem_filter.mp hx
      obtain ⟨hx1, hx2⟩ := mem_product.mp hx_mem
      have hd1 : x.1 ∣ d := Nat.dvd_of_mem_divisors hx1
      have hd2 : x.2 ∣ d := Nat.dvd_of_mem_divisors hx2
      have hcop : (d / x.1).Coprime x.1 :=
        Nat.coprime_of_squarefree_mul ((Nat.div_mul_cancel hd1).symm ▸ hd)
      have hdiv : d / x.1 ∣ x.2 := hcop.dvd_of_dvd_mul_left <|
        (Nat.div_dvd_of_dvd hd1).trans (hlcm ▸ Nat.lcm_dvd_mul x.1 x.2)
      have hr1 : x.2 / (d / x.1) ∣ x.1 := Nat.dvd_of_mul_dvd_mul_left
        (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd.ne_zero) hd1)
          (Nat.pos_of_mem_divisors hx1))
        (by rwa [Nat.mul_div_cancel' hdiv, Nat.div_mul_cancel hd1])
      exact mem_sigma.mpr ⟨hx1, Nat.mem_divisors.mpr ⟨hr1, (Nat.pos_of_mem_divisors hx1).ne'⟩⟩
    · intro z hz
      obtain ⟨hz1, hz2⟩ := mem_sigma.mp hz
      have hd1 : z.1 ∣ d := Nat.dvd_of_mem_divisors hz1
      have hd2 : (d / z.1) * z.2 ∣ d :=
        (mul_dvd_mul_left _ (Nat.dvd_of_mem_divisors hz2)).trans (Nat.div_mul_cancel hd1).dvd
      have hlcm : d = z.1.lcm ((d / z.1) * z.2) := by
        refine Nat.dvd_antisymm ?_ (Nat.lcm_dvd hd1 hd2)
        have hcop : (d / z.1).Coprime z.1 :=
          Nat.coprime_of_squarefree_mul ((Nat.div_mul_cancel hd1).symm ▸ hd)
        simpa only [Nat.div_mul_cancel hd1] using hcop.mul_dvd_of_dvd_of_dvd
          ((dvd_mul_right _ z.2).trans (Nat.dvd_lcm_right _ _)) (Nat.dvd_lcm_left _ _)
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hz1, Nat.mem_divisors.mpr ⟨hd2, hd.ne_zero⟩⟩, hlcm⟩
    · intro x hx
      obtain ⟨hx_mem, hlcm⟩ := mem_filter.mp hx
      have hd1 : x.1 ∣ d := Nat.dvd_of_mem_divisors (mem_product.mp hx_mem).1
      have hcop : (d / x.1).Coprime x.1 :=
        Nat.coprime_of_squarefree_mul ((Nat.div_mul_cancel hd1).symm ▸ hd)
      have hdiv : d / x.1 ∣ x.2 := hcop.dvd_of_dvd_mul_left <|
        (Nat.div_dvd_of_dvd hd1).trans (hlcm ▸ Nat.lcm_dvd_mul x.1 x.2)
      exact Prod.ext rfl (Nat.mul_div_cancel' hdiv)
    · intro z hz
      have hd1 : z.1 ∣ d := Nat.dvd_of_mem_divisors (mem_sigma.mp hz).1
      have hpos : 0 < d / z.1 :=
        Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd.ne_zero) hd1)
          (Nat.pos_of_mem_divisors (mem_sigma.mp hz).1)
      exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left z.2 hpos))
  have hsum_nat : (d.divisors.sigma fun d₁ => d₁.divisors).card = 3 ^ d.primeFactors.card := by
    rw [card_sigma]
    simp_rw [← sigma_zero_apply]
    rw [← isMultiplicative_sigma.prodPrimeFactors_one_add_of_squarefree hd, ← prod_const (b := 3)]
    refine prod_congr rfl fun p hp => ?_
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    simpa [pow_one] using congrArg (1 + ·) (sigma_zero_apply_prime_pow (i := 1) hp_prime)
  have heq : ∑ d₁ ∈ d.divisors, ∑ d₂ ∈ d.divisors, (if d = d₁.lcm d₂ then (1 : ℝ) else 0) =
      (((d.divisors ×ˢ d.divisors).filter (fun x => d = x.1.lcm x.2)).card : ℝ) := by
    rw [← sum_product', ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [heq, hcard, hsum_nat, Nat.cast_pow, Nat.cast_ofNat]

private lemma abs_lambdaSquared_selbergWeights_le (s : SelbergSieve) {d : ℕ}
    (hd : d ∈ s.prodPrimes.divisors) :
    |lambdaSquared (selbergWeights s) d| ≤
      ∑ d₁ ∈ s.prodPrimes.divisors.filter (fun (x : ℕ) => (x : ℝ) ≤ √s.level),
        ∑ d₂ ∈ s.prodPrimes.divisors.filter (fun (x : ℕ) => (x : ℝ) ≤ √s.level),
          if d = d₁.lcm d₂ then (1 : ℝ) else 0 := by
  let D := s.prodPrimes.divisors.filter (fun (x : ℕ) => (x : ℝ) ≤ √s.level)
  have hsub : d.divisors ⊆ s.prodPrimes.divisors :=
    Nat.divisors_subset_of_dvd s.prodPrimes_ne_zero (Nat.dvd_of_mem_divisors hd)
  have hbd : ∀ x ∈ s.prodPrimes.divisors,
      |selbergWeights s x| ≤ if x ∈ D then (1 : ℝ) else 0 := fun x hx => by
    split_ifs with hxD
    · exact abs_selbergWeights_le_one s x
    · rw [selbergWeights_eq_zero_of_gt s (lt_of_not_ge fun hle => hxD (mem_filter.mpr ⟨hx, hle⟩)),
        abs_zero]
  rw [lambdaSquared]
  calc |∑ d₁ ∈ d.divisors, ∑ d₂ ∈ d.divisors,
          if d = d₁.lcm d₂ then selbergWeights s d₁ * selbergWeights s d₂ else 0|
      ≤ ∑ d₁ ∈ d.divisors, ∑ d₂ ∈ d.divisors,
          |if d = d₁.lcm d₂ then selbergWeights s d₁ * selbergWeights s d₂ else 0| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ d₁ ∈ d.divisors,
          if d₁ ∈ D then
            ∑ d₂ ∈ d.divisors, if d₂ ∈ D then (if d = d₁.lcm d₂ then (1 : ℝ) else 0) else 0
          else 0 := by
        refine sum_le_sum fun d₁ hd₁ => ?_
        by_cases h1 : d₁ ∈ D
        · rw [ite_eq_left h1]
          refine sum_le_sum fun d₂ hd₂ => ?_
          by_cases hlcm : d = d₁.lcm d₂
          · have h12 : |selbergWeights s d₁ * selbergWeights s d₂| ≤
                (1 : ℝ) * (if d₂ ∈ D then (1 : ℝ) else 0) := by
              rw [abs_mul]
              have h1' : |selbergWeights s d₁| ≤ 1 := by simpa [h1] using hbd d₁ (hsub hd₁)
              exact mul_le_mul h1' (hbd d₂ (hsub hd₂)) (abs_nonneg _) zero_le_one
            by_cases h2 : d₂ ∈ D <;> simp_all
          · simp [hlcm]
        · rw [ite_eq_right h1]
          refine le_of_eq (sum_eq_zero fun d₂ _ => ?_)
          by_cases hlcm : d = d₁.lcm d₂
          · have h1' : selbergWeights s d₁ = 0 := selbergWeights_eq_zero_of_gt s
              (lt_of_not_ge fun hle => h1 (mem_filter.mpr ⟨hsub hd₁, hle⟩))
            simp [hlcm, h1']
          · simp [hlcm]
    _ ≤ ∑ d₁ ∈ s.prodPrimes.divisors,
          if d₁ ∈ D then
            ∑ d₂ ∈ s.prodPrimes.divisors,
              if d₂ ∈ D then (if d = d₁.lcm d₂ then (1 : ℝ) else 0) else 0
          else 0 := by
        refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by
          split_ifs <;> try exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
          exact le_rfl).trans (sum_le_sum fun _ _ => ?_)
        split_ifs
        · exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by split_ifs <;> norm_num
        · exact le_rfl
    _ = ∑ d₁ ∈ D, ∑ d₂ ∈ D, if d = d₁.lcm d₂ then (1 : ℝ) else 0 := by
        rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (filter_subset _ _)]
        refine sum_congr rfl fun _ _ => ?_
        rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (filter_subset _ _)]

/-- Quadratic-sum remainder bound for Selberg's `Λ²` weights over divisors `d₁, d₂ ≤ √s.level`. -/
theorem errSum_lambdaSquared_selbergWeights_le (s : SelbergSieve) :
    s.errSum (lambdaSquared (selbergWeights s)) ≤
      ∑ d₁ ∈ s.prodPrimes.divisors.filter (fun (d : ℕ) => (d : ℝ) ≤ √s.level),
        ∑ d₂ ∈ s.prodPrimes.divisors.filter (fun (d : ℕ) => (d : ℝ) ≤ √s.level),
          |s.rem (d₁.lcm d₂)| := by
  have hP0 : s.prodPrimes ≠ 0 := s.prodPrimes_ne_zero
  let D := s.prodPrimes.divisors.filter (fun (d : ℕ) => (d : ℝ) ≤ √s.level)
  calc s.errSum (lambdaSquared (selbergWeights s))
      ≤ ∑ d ∈ s.prodPrimes.divisors,
          (∑ d₁ ∈ D, ∑ d₂ ∈ D, if d = d₁.lcm d₂ then (1 : ℝ) else 0) * |s.rem d| :=
        sum_le_sum fun d hd => mul_le_mul_of_nonneg_right
          (abs_lambdaSquared_selbergWeights_le s hd) (abs_nonneg _)
    _ = ∑ d₁ ∈ D, ∑ d₂ ∈ D, |s.rem (d₁.lcm d₂)| := by
        simp_rw [sum_mul, ite_mul, one_mul, zero_mul]
        rw [sum_comm]
        refine sum_congr rfl fun d₁ hd₁ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun d₂ hd₂ => ?_
        have hlcmP : d₁.lcm d₂ ∈ s.prodPrimes.divisors := Nat.mem_divisors.mpr
          ⟨Nat.lcm_dvd (Nat.dvd_of_mem_divisors (mem_filter.mp hd₁).1)
            (Nat.dvd_of_mem_divisors (mem_filter.mp hd₂).1), hP0⟩
        exact (sum_ite_eq' s.prodPrimes.divisors (d₁.lcm d₂) (fun x => |s.rem x|)).trans
          (ite_eq_left hlcmP)

/-- The error sum for Selberg's `Λ²` weights is bounded by the `3 ^ ω(d)`-weighted divisor sum up
to `s.level`. -/
theorem errSum_lambdaSquared_selbergWeights_le_divisor_sum (s : SelbergSieve) :
    s.errSum (lambdaSquared (selbergWeights s)) ≤
      ∑ d ∈ s.prodPrimes.divisors.filter (fun (d : ℕ) => (d : ℝ) ≤ s.level),
        (3 : ℝ) ^ d.primeFactors.card * |s.rem d| := by
  let D := s.prodPrimes.divisors.filter (fun (d : ℕ) => (d : ℝ) ≤ √s.level)
  let E := s.prodPrimes.divisors.filter (fun (d : ℕ) => (d : ℝ) ≤ s.level)
  have herr_rew : ∑ d₁ ∈ D, ∑ d₂ ∈ D, |s.rem (d₁.lcm d₂)| =
      ∑ d ∈ E, (∑ d₁ ∈ D, ∑ d₂ ∈ D, if d = d₁.lcm d₂ then (1 : ℝ) else 0) * |s.rem d| := by
    simp_rw [sum_mul, ite_mul, one_mul, zero_mul]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun d₁ hd₁ => ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun d₂ hd₂ => ?_
    have hlcm_mem : d₁.lcm d₂ ∈ E := mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.lcm_dvd (Nat.dvd_of_mem_divisors (mem_filter.mp hd₁).1)
        (Nat.dvd_of_mem_divisors (mem_filter.mp hd₂).1), s.prodPrimes_ne_zero⟩,
      lcm_le_level hd₁ hd₂⟩
    exact ((sum_ite_eq' E (d₁.lcm d₂) (fun x => |s.rem x|)).trans (ite_eq_left hlcm_mem)).symm
  refine (errSum_lambdaSquared_selbergWeights_le s).trans
    (herr_rew.le.trans (sum_le_sum fun d hd => ?_))
  have hd_sq : Squarefree d := s.squarefree_of_mem_divisors_prodPrimes (mem_filter.mp hd).1
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [← card_lcm_eq_three_pow hd_sq, ← sum_product', ← sum_filter, ← sum_product', ← sum_filter]
  simp only [sum_const, nsmul_eq_mul, mul_one]
  refine Nat.cast_le.mpr (card_le_card fun x hx => ?_)
  obtain ⟨_, hlcm⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_product.mpr ⟨Nat.mem_divisors.mpr
    ⟨hlcm ▸ Nat.dvd_lcm_left x.1 x.2, hd_sq.ne_zero⟩,
    Nat.mem_divisors.mpr ⟨hlcm ▸ Nat.dvd_lcm_right x.1 x.2, hd_sq.ne_zero⟩⟩, hlcm⟩

/-- Intermediate foundational step (not a registered cited-result endpoint; tracked in `#17942`),
after [Selberg1947]: divisor-weighted upper-bound sieve inequality for Selberg's `Λ²` weights,
`s.siftedSum ≤ s.totalMass / selbergSum s + ∑_{d ∣ P, d ≤ y} 3 ^ ω(d) * |s.rem d|`. -/
theorem siftedSum_le_selberg (s : SelbergSieve) :
    s.siftedSum ≤ s.totalMass / selbergSum s +
      ∑ d ∈ s.prodPrimes.divisors.filter (fun (d : ℕ) => (d : ℝ) ≤ s.level),
        (3 : ℝ) ^ d.primeFactors.card * |s.rem d| := by
  have hupper := upperMoebius_lambdaSquared (selbergWeights s) (selbergWeights_one s)
  have hbase := s.siftedSum_le_mainSum_errSum_of_upperMoebius _ hupper
  rw [mainSum_lambdaSquared_selbergWeights, ← div_eq_mul_inv] at hbase
  exact hbase.trans (add_le_add_right (errSum_lambdaSquared_selbergWeights_le_divisor_sum s) _)

/-- Intermediate foundational step (not a registered cited-result endpoint; tracked in `#17942`),
after [Selberg1947]: quadratic-remainder upper-bound sieve inequality for Selberg's `Λ²` weights,
`s.siftedSum ≤ s.totalMass / selbergSum s + ∑_{d₁, d₂ ∣ P, ≤ √y} |s.rem (d₁.lcm d₂)|`. -/
theorem siftedSum_le_totalMass_div_selbergSum_add_err (s : SelbergSieve) :
    s.siftedSum ≤ s.totalMass / selbergSum s +
      ∑ d₁ ∈ s.prodPrimes.divisors.filter (fun (d : ℕ) => (d : ℝ) ≤ √s.level),
        ∑ d₂ ∈ s.prodPrimes.divisors.filter (fun (d : ℕ) => (d : ℝ) ≤ √s.level),
          |s.rem (d₁.lcm d₂)| := by
  have hupper := upperMoebius_lambdaSquared (selbergWeights s) (selbergWeights_one s)
  have hbase := s.siftedSum_le_mainSum_errSum_of_upperMoebius _ hupper
  rw [mainSum_lambdaSquared_selbergWeights, ← div_eq_mul_inv] at hbase
  exact hbase.trans (add_le_add_right (errSum_lambdaSquared_selbergWeights_le s) _)

/-- Intermediate foundational step (not a registered cited-result endpoint; tracked in `#17942`),
after [Selberg1947]: uniform-remainder specialization of Selberg's `Λ²` sieve, giving
`s.siftedSum ≤ s.totalMass / selbergSum s + R * s.level` when `|s.rem d| ≤ R` for all `d ∣ P`
with `d ≤ s.level`. -/
theorem siftedSum_le_totalMass_div_selbergSum_add_mul_level (s : SelbergSieve) {R : ℝ}
    (hR : ∀ d, d ∣ s.prodPrimes → (d : ℝ) ≤ s.level → |s.rem d| ≤ R) :
    s.siftedSum ≤ s.totalMass / selbergSum s + R * s.level := by
  have hR0 : 0 ≤ R :=
    (abs_nonneg (s.rem 1)).trans (hR 1 (one_dvd _) (by simpa using s.one_le_level))
  let D := s.prodPrimes.divisors.filter (fun (d : ℕ) => (d : ℝ) ≤ √s.level)
  have hD_sub : D ⊆ Icc 1 ⌊√s.level⌋₊ := by
    intro d hd
    obtain ⟨hd_div, hd_le⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd_div, Nat.le_floor hd_le⟩
  have hD_card : (D.card : ℝ) ≤ √s.level := by
    calc (D.card : ℝ) ≤ ((Icc 1 ⌊√s.level⌋₊).card : ℝ) := Nat.cast_le.mpr (card_le_card hD_sub)
      _ = (⌊√s.level⌋₊ : ℝ) := by simp
      _ ≤ √s.level := Nat.floor_le (Real.sqrt_nonneg _)
  have herr : ∑ d₁ ∈ D, ∑ d₂ ∈ D, |s.rem (d₁.lcm d₂)| ≤ R * s.level := by
    have hterm : ∀ d₁ ∈ D, ∀ d₂ ∈ D, |s.rem (d₁.lcm d₂)| ≤ R := fun d₁ hd₁ d₂ hd₂ =>
      hR (d₁.lcm d₂) (Nat.lcm_dvd (Nat.dvd_of_mem_divisors (mem_filter.mp hd₁).1)
        (Nat.dvd_of_mem_divisors (mem_filter.mp hd₂).1)) (lcm_le_level hd₁ hd₂)
    calc ∑ d₁ ∈ D, ∑ d₂ ∈ D, |s.rem (d₁.lcm d₂)|
        ≤ ∑ _ ∈ D, ∑ _ ∈ D, R :=
          sum_le_sum fun d₁ hd₁ => sum_le_sum fun d₂ hd₂ => hterm d₁ hd₁ d₂ hd₂
      _ = (D.card : ℝ) * (D.card : ℝ) * R := by simp [mul_assoc]
      _ ≤ √s.level * √s.level * R := by gcongr
      _ = R * s.level := by
          rw [Real.mul_self_sqrt (zero_le_one.trans s.one_le_level), mul_comm]
  exact (siftedSum_le_totalMass_div_selbergSum_add_err s).trans (add_le_add le_rfl herr)

end Cslib.NumberTheory.SelbergSieve
