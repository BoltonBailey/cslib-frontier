/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.PadicValNat

import CslibFrontier.Foundations.Data.Nat.DigitSum
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.Wilson

/-!
# Kummer Carries, Glaisher Parity, and Stickelberger–Anton Congruences

Strictly computable (`0` `noncomputable` public declarations), zero-`Real` and zero-`Complex`
(`assert_not_exists Real`, `assert_not_exists Complex`) formalization of base-`p` carry counting
and `p`-adic binomial congruences built directly atop Mathlib's `padicValNat`, `Nat.digits`,
`Nat.factorization_choose'`, and `ZMod.wilsons_lemma`:

* `kummerCarryAux` and `kummerCarryCount`: computable base-`p` ripple-carry adder count.
* `kummer_choose_padicVal_eq_carries` and `kummer_multinomial_padicVal`: exact connections
  between `padicValNat`, base-`p` ripple carries, digit sums `(Nat.digits p _).sum`, and
  threshold carries for binomial and multinomial coefficients (E. E. Kummer, 1852).
* `odd_choose_iff_and_glaisher_count`: bitwise criterion `Odd (n.choose k) ↔ k &&& (n - k) = 0`
  and J. W. L. Glaisher's (1899) `2 ^ (Nat.digits 2 n).sum` odd-binomial count.
* `stickelberger_and_anton_unit_modEq`: L. Stickelberger's (1890) `p`-free factorial unit
  congruence and H. Anton (1869) / A. Granville's (1997) carry-unit refinement of Lucas's
  congruence (`Mathlib.Data.Nat.Choose.Lucas`) determining `(m + n).choose m / p ^ e` mod `p`
  for arbitrary carry count `e`.

## Main definitions

* `Cslib.NumberTheory.SylvesterSchurAndKummer.kummerCarryAux`: fuel-recursive base-`p`
  ripple-carry adder counter.
* `Cslib.NumberTheory.SylvesterSchurAndKummer.kummerCarryCount`: computable carry count when adding
  `m` and `n` in base `p`.

## Main results

* `Cslib.NumberTheory.SylvesterSchurAndKummer.kummer_choose_padicVal_eq_carries`,
  `Cslib.NumberTheory.SylvesterSchurAndKummer.kummer_multinomial_padicVal`: Kummer's binomial
  carry and multinomial `p`-adic valuation theorems.
* `Cslib.NumberTheory.SylvesterSchurAndKummer.odd_choose_iff_and_glaisher_count`: bitwise parity
  criterion and Glaisher's `2 ^ (Nat.digits 2 n).sum` odd-binomial count.
* `Cslib.NumberTheory.SylvesterSchurAndKummer.stickelberger_and_anton_unit_modEq`: Stickelberger
  factorial unit and Anton–Granville binomial carry-unit congruences mod `p`.

## Implementation notes

All `p`-adic valuations are bridged to `Nat.factorization` via `padicValNat_eq_factorization` so
that Legendre's digit-sum identity (`Nat.sub_one_mul_factorization_factorial`) and Mathlib's
threshold-carry formula (`Nat.factorization_choose'`) apply directly without importing `Real`.
Stickelberger's congruence is proved first in `ZMod p` (`pFreeFactorial_mod_eq`) via a one-step
recurrence on `pFreeFactorial` using Wilson's theorem, and then lifted to `ℤ` via
`ZMod.intCast_eq_intCast_iff`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.NumberTheory.SylvesterSchurAndKummer

open scoped BigOperators

universe u

/-! ### Base-`p` ripple-carry counting and Kummer's theorems -/

/-- Fuel-recursive ripple-carry counter for adding `m` and `n` in base `p` with incoming carry
`c`. -/
@[expose] def kummerCarryAux (p : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | k + 1, m, n, c =>
    if p < 2 then 0
    else
      let c' := if p ≤ m % p + n % p + c then 1 else 0
      c' + kummerCarryAux p k (m / p) (n / p) c'

/-- Computable number of carries generated when adding `m` and `n` in base `p`. -/
@[expose] def kummerCarryCount (p m n : ℕ) : ℕ :=
  kummerCarryAux p (m + n + 1) m n 0

private def pFreeFactorial (p k : ℕ) : ℕ :=
  k.factorial / p ^ padicValNat p k.factorial

private theorem padicValNat_eq_factorization {p : ℕ} (hp : p.Prime) (n : ℕ) :
    padicValNat p n = n.factorization p := by
  rw [Nat.padicValNat_def, Nat.multiplicity_eq_factorization hp]

private theorem kummerCarryAux_succ_of_two_le {p : ℕ} (hp : 2 ≤ p) (k m n c : ℕ) :
    kummerCarryAux p (k + 1) m n c =
      (if p ≤ m % p + n % p + c then 1 else 0) +
        kummerCarryAux p k (m / p) (n / p) (if p ≤ m % p + n % p + c then 1 else 0) := by
  have hnot : ¬ p < 2 := Nat.not_lt.mpr hp
  simp only [kummerCarryAux, hnot, ↓reduceIte]

private theorem kummerCarryAux_digit_sum {p : ℕ} (hp : 2 ≤ p) :
    ∀ (k m n c : ℕ), c ≤ 1 → m + n + c ≤ k →
      (p - 1) * kummerCarryAux p k m n c + (Nat.digits p (m + n + c)).sum =
        (Nat.digits p m).sum + (Nat.digits p n).sum + c := by
  intro k
  induction k with
  | zero =>
    intro m n c _ hle
    have hm : m = 0 := by omega
    have hn : n = 0 := by omega
    have hc : c = 0 := by omega
    subst hm hn hc
    simp [kummerCarryAux]
  | succ k ih =>
    intro m n c hc hle
    rw [kummerCarryAux_succ_of_two_le hp]
    set c' : ℕ := if p ≤ m % p + n % p + c then 1 else 0
    have hc' : c' ≤ 1 := by
      dsimp only [c']
      split_ifs <;> omega
    -- Relate the low digit and quotient of `m + n + c` to the carry bit `c'`.
    have hmod_add : (m + n + c) % p + p * c' = m % p + n % p + c := by
      have hm_lt : m % p < p := Nat.mod_lt m (by omega)
      have hn_lt : n % p < p := Nat.mod_lt n (by omega)
      have hdiv_eq : m + n + c = p * (m / p + n / p) + (m % p + n % p + c) := by
        have h1 := Nat.div_add_mod m p
        have h2 := Nat.div_add_mod n p
        rw [Nat.mul_add]
        omega
      rw [hdiv_eq, Nat.mul_add_mod]
      dsimp only [c']
      split_ifs with hge
      · have hlt : m % p + n % p + c - p < p := by omega
        have hmod : (m % p + n % p + c) % p = m % p + n % p + c - p := by
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]
        omega
      · rw [Nat.mod_eq_of_lt (by omega : m % p + n % p + c < p)]
        omega
    have hdiv_add : (m + n + c) / p = m / p + n / p + c' := by
      have h1 := Nat.div_add_mod (m + n + c) p
      have h2 := Nat.div_add_mod m p
      have h3 := Nat.div_add_mod n p
      have hmul : p * ((m + n + c) / p) = p * (m / p + n / p + c') := by
        rw [Nat.mul_add, Nat.mul_add]
        omega
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) hmul
    have hstep_le : m / p + n / p + c' ≤ k := by
      rw [← hdiv_add]
      have h1 := Nat.div_add_mod (m + n + c) p
      by_cases h0 : m + n + c ≤ 1
      · have : (m + n + c) / p = 0 := Nat.div_eq_of_lt (by omega)
        omega
      · have h2 : 2 * ((m + n + c) / p) ≤ p * ((m + n + c) / p) := Nat.mul_le_mul_right _ hp
        omega
    -- Apply the induction hypothesis to the shifted summands.
    have hih := ih (m / p) (n / p) c' hc' hstep_le
    rw [Nat.sum_digits_eq_mod_add_div p (m + n + c), Nat.sum_digits_eq_mod_add_div p m,
      Nat.sum_digits_eq_mod_add_div p n, hdiv_add, Nat.mul_add]
    have hpc' : (p - 1) * c' + c' = p * c' := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    omega

/-- E. E. Kummer's (1852) exact binomial carry theorem, base-`p` digit-sum identity, and
threshold-carry characterization. -/
theorem kummer_choose_padicVal_eq_carries {p : ℕ} (hp : p.Prime) (m n : ℕ) :
    padicValNat p ((m + n).choose m) = kummerCarryCount p m n ∧
      (p - 1) * padicValNat p ((m + n).choose m) + (Nat.digits p (m + n)).sum =
        (Nat.digits p m).sum + (Nat.digits p n).sum ∧
      kummerCarryCount p m n =
        ((Finset.Icc 1 (m + n)).filter (fun j => p ^ j ≤ m % p ^ j + n % p ^ j)).card := by
  have hpos : (m + n).choose m ≠ 0 := (Nat.choose_pos (Nat.le_add_right m n)).ne'
  have hval : padicValNat p ((m + n).choose m) = ((m + n).choose m).factorization p :=
    padicValNat_eq_factorization hp _
  -- Derive the base-`p` digit-sum identity from Legendre's formula on `C(m + n, m) * m! * n!`.
  have hdigit : (p - 1) * padicValNat p ((m + n).choose m) + (Nat.digits p (m + n)).sum =
      (Nat.digits p m).sum + (Nat.digits p n).sum := by
    have hprod : (m + n).choose m * m.factorial * n.factorial = (m + n).factorial := by
      simpa only [Nat.add_sub_cancel_left] using
        Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m n)
    have hfac := congrArg (fun x : ℕ => x.factorization p) hprod
    rw [Nat.factorization_mul (mul_ne_zero hpos (Nat.factorial_ne_zero m))
        (Nat.factorial_ne_zero n),
      Nat.factorization_mul hpos (Nat.factorial_ne_zero m)] at hfac
    simp only [add_apply] at hfac
    have hL1 := Nat.sub_one_mul_factorization_factorial (n := m + n) hp
    have hL2 := Nat.sub_one_mul_factorization_factorial (n := m) hp
    have hL3 := Nat.sub_one_mul_factorization_factorial (n := n) hp
    have hd1 := Nat.digit_sum_le p (m + n)
    have hd2 := Nat.digit_sum_le p m
    have hd3 := Nat.digit_sum_le p n
    rw [hval]
    have hmul : (p - 1) * ((m + n).choose m).factorization p +
        (p - 1) * m.factorial.factorization p + (p - 1) * n.factorial.factorization p =
        (p - 1) * (m + n).factorial.factorization p := by
      rw [← hfac]
      ring
    omega
  -- Match with the ripple-carry count and Mathlib's threshold-carry formula.
  have hcarry_dig : (p - 1) * kummerCarryCount p m n + (Nat.digits p (m + n)).sum =
      (Nat.digits p m).sum + (Nat.digits p n).sum := by
    simpa only [kummerCarryCount, add_zero] using
      kummerCarryAux_digit_sum hp.two_le (m + n + 1) m n 0 (by omega) (by omega)
  have heq_carry : padicValNat p ((m + n).choose m) = kummerCarryCount p m n := by
    have hmul_eq : (p - 1) * padicValNat p ((m + n).choose m) =
        (p - 1) * kummerCarryCount p m n := by omega
    exact Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hp.one_lt) hmul_eq
  refine ⟨heq_carry, hdigit, ?_⟩
  rw [← heq_carry, hval]
  have hlog : Nat.log p (n + m) < m + n + 1 := by
    have hle : Nat.log p (n + m) ≤ n + m := Nat.log_le_self p (n + m)
    omega
  have hch := Nat.factorization_choose' (p := p) (n := n) (k := m) (b := m + n + 1) hp hlog
  rw [add_comm n m] at hch
  rw [hch]
  have hI : Finset.Ico 1 (m + n + 1) = Finset.Icc 1 (m + n) := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [hI]

/-- E. E. Kummer's (1852) exact multinomial `p`-adic valuation formula in terms of base-`p` digit
sums. -/
theorem kummer_multinomial_padicVal {ι : Type u} {p : ℕ} (hp : p.Prime)
    (s : Finset ι) (a : ι → ℕ) :
    (p - 1) * padicValNat p (Nat.multinomial s a) + (Nat.digits p (∑ i ∈ s, a i)).sum =
      ∑ i ∈ s, (Nat.digits p (a i)).sum := by
  have hpos : Nat.multinomial s a ≠ 0 := (Nat.multinomial_pos s a).ne'
  have hprod_ne : (∏ i ∈ s, (a i).factorial) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero (a i)
  have hspec := Nat.multinomial_spec s a
  have hfac := congrArg (fun x : ℕ => x.factorization p) hspec
  rw [Nat.factorization_mul hprod_ne hpos, add_apply,
    Nat.factorization_prod (fun i _ => Nat.factorial_ne_zero (a i)), sum_apply] at hfac
  have hmul : (∑ i ∈ s, (p - 1) * (a i).factorial.factorization p) +
      (p - 1) * (Nat.multinomial s a).factorization p =
      (p - 1) * (∑ i ∈ s, a i).factorial.factorization p := by
    rw [← Finset.mul_sum, ← Nat.mul_add, hfac]
  have hsum_leg :
      (∑ i ∈ s, (p - 1) * (a i).factorial.factorization p) + ∑ i ∈ s, (Nat.digits p (a i)).sum =
      ∑ i ∈ s, a i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hL := Nat.sub_one_mul_factorization_factorial (n := a i) hp
    have hd := Nat.digit_sum_le p (a i)
    omega
  have hLtot := Nat.sub_one_mul_factorization_factorial (n := ∑ i ∈ s, a i) hp
  have hdtot := Nat.digit_sum_le p (∑ i ∈ s, a i)
  rw [padicValNat_eq_factorization hp _]
  omega

/-! ### Bitwise parity criterion and Glaisher's odd-binomial count -/

private theorem and_mod_two (a b : ℕ) : (a &&& b) % 2 = (a % 2) &&& (b % 2) := by
  simpa only [pow_one] using (Nat.and_mod_two_pow : (a &&& b) % 2 ^ 1 = a % 2 ^ 1 &&& b % 2 ^ 1)

private theorem kummerCarryAux_zero_zero (p : ℕ) :
    ∀ k : ℕ, kummerCarryAux p k 0 0 0 = 0
  | 0 => rfl
  | k + 1 => by
    simp only [kummerCarryAux, Nat.zero_mod, add_zero, Nat.zero_div]
    split_ifs
    · rfl
    · omega
    · simp only [zero_add, kummerCarryAux_zero_zero p k]

private theorem kummerCarryAux_two_eq_zero_iff :
    ∀ (k a b : ℕ), a + b ≤ k → (kummerCarryAux 2 k a b 0 = 0 ↔ a &&& b = 0) := by
  intro k
  induction k with
  | zero =>
    intro a b h
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha hb
    rfl
  | succ k ih =>
    intro a b h
    by_cases hab : a = 0 ∧ b = 0
    · rcases hab with ⟨rfl, rfl⟩
      rw [kummerCarryAux_zero_zero, Nat.zero_and]
    · rw [kummerCarryAux_succ_of_two_le le_rfl, add_zero]
      have hbit : (a &&& b) % 2 = if 2 ≤ a % 2 + b % 2 then 1 else 0 := by
        rw [and_mod_two]
        rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
          rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
          rw [ha, hb] <;> decide
      have hdiv : (a &&& b) / 2 = (a / 2) &&& (b / 2) := Nat.and_div_two
      have hstep : a / 2 + b / 2 ≤ k := by
        have h1 := Nat.div_add_mod a 2
        have h2 := Nat.div_add_mod b 2
        omega
      by_cases hge : 2 ≤ a % 2 + b % 2
      · rw [ite_eq_left hge]
        constructor
        · intro h0
          omega
        · intro h0
          have hm0 : (a &&& b) % 2 = 0 := by rw [h0]
          rw [hbit, ite_eq_left hge] at hm0
          omega
      · rw [ite_eq_right hge, zero_add, ih (a / 2) (b / 2) hstep]
        have hm0 : (a &&& b) % 2 = 0 := by rw [hbit, ite_eq_right hge]
        constructor
        · intro h0
          have hdm := Nat.div_add_mod (a &&& b) 2
          have hdv : (a &&& b) / 2 = 0 := by rw [hdiv, h0]
          rw [hdv, hm0] at hdm
          omega
        · intro h0
          rw [← hdiv, h0]

private theorem and_sub_step_iff (n r j : ℕ) (hr : r ≤ n % 2) (hj : 2 * j + r ≤ n) :
    (2 * j + r) &&& (n - (2 * j + r)) = 0 ↔ j &&& (n / 2 - j) = 0 := by
  have hmod : ((2 * j + r) &&& (n - (2 * j + r))) % 2 = 0 := by
    rw [and_mod_two]
    rcases (by omega : (2 * j + r) % 2 = 0 ∨ (n - (2 * j + r)) % 2 = 0) with h | h
    · rw [h, Nat.zero_and]
    · rw [h, Nat.and_zero]
  have hdiv1 : (2 * j + r) / 2 = j := by omega
  have hdiv2 : (n - (2 * j + r)) / 2 = n / 2 - j := by omega
  have hdiv : ((2 * j + r) &&& (n - (2 * j + r))) / 2 = j &&& (n / 2 - j) := by
    rw [Nat.and_div_two, hdiv1, hdiv2]
  have hdm := Nat.div_add_mod ((2 * j + r) &&& (n - (2 * j + r))) 2
  omega

private theorem card_and_sub_eq_zero (n : ℕ) :
    ((Finset.range (n + 1)).filter (fun k => k &&& (n - k) = 0)).card =
      2 ^ (Nat.digits 2 n).sum := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · decide
    · set q := n / 2
      have hih := ih q (Nat.div_lt_self hn (by decide))
      have hdig : (Nat.digits 2 n).sum = n % 2 + (Nat.digits 2 q).sum :=
        Nat.sum_digits_eq_mod_add_div 2 n
      clear ih
      rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
      · -- Even `n`: every valid `k` must be even, giving a bijection `k ↦ k / 2`.
        rw [hdig, hpar, zero_add, ← hih]
        have hev : ∀ k < n + 1, k &&& (n - k) = 0 → k % 2 = 0 := by
          intro k hk h0
          by_contra hne
          have hk1 : k % 2 = 1 := by omega
          have hnk1 : (n - k) % 2 = 1 := by omega
          have hbit : (k &&& (n - k)) % 2 = 1 := by
            rw [and_mod_two, hk1, hnk1]
            rfl
          rw [h0] at hbit
          omega
        refine Finset.card_bij (fun k _ => k / 2) ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_filter, Finset.mem_range] at hk ⊢
          have hk_even := hev k hk.left hk.right
          have hk_eq : 2 * (k / 2) + 0 = k := by omega
          refine ⟨by omega, (and_sub_step_iff n 0 (k / 2) (by omega) (by omega)).mp ?_⟩
          rw [hk_eq]
          exact hk.right
        · intro k₁ hk₁ k₂ hk₂ heq
          rw [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
          have h1 := hev k₁ hk₁.left hk₁.right
          have h2 := hev k₂ hk₂.left hk₂.right
          omega
        · intro j hj
          rw [Finset.mem_filter, Finset.mem_range] at hj
          refine ⟨2 * j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
            (and_sub_step_iff n 0 j (by omega) (by omega)).mpr hj.right⟩,
            Nat.mul_div_cancel_left j (by decide)⟩
      · -- Odd `n`: each `j` for `n / 2` lifts to both `2 * j` and `2 * j + 1`.
        let Sq := (Finset.range (q + 1)).filter (fun j => j &&& (q - j) = 0)
        have hEq : (Finset.range (n + 1)).filter (fun k => k &&& (n - k) = 0) =
            Sq.image (fun j => 2 * j) ∪ Sq.image (fun j => 2 * j + 1) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image, Sq]
          constructor
          · intro ⟨hk, h0⟩
            rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
            · left
              have hk_eq : 2 * (k / 2) + 0 = k := by omega
              refine ⟨k / 2,
                ⟨by omega, (and_sub_step_iff n 0 (k / 2) (by omega) (by omega)).mp ?_⟩,
                by omega⟩
              rwa [hk_eq]
            · right
              have hk_eq : 2 * (k / 2) + 1 = k := by omega
              refine ⟨k / 2,
                ⟨by omega, (and_sub_step_iff n 1 (k / 2) (by omega) (by omega)).mp ?_⟩,
                by omega⟩
              rwa [hk_eq]
          · rintro (⟨j, ⟨hj, h0⟩, rfl⟩ | ⟨j, ⟨hj, h0⟩, rfl⟩)
            · exact ⟨by omega, (and_sub_step_iff n 0 j (by omega) (by omega)).mpr h0⟩
            · exact ⟨by omega, (and_sub_step_iff n 1 j (by omega) (by omega)).mpr h0⟩
        have hdisj : Disjoint (Sq.image (fun j => 2 * j)) (Sq.image (fun j => 2 * j + 1)) := by
          rw [Finset.disjoint_left]
          intro x h1 h2
          obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨j₂, _, heq⟩ := Finset.mem_image.mp h2
          omega
        rw [hEq, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (fun _ _ h => by omega),
          Finset.card_image_of_injective _ (fun _ _ h => by omega),
          hdig, hpar, pow_add, pow_one, two_mul]
        exact congrArg (fun x => x + x) hih

/-- `2`-adic bitwise parity criterion (`Odd (n.choose k) ↔ k &&& (n - k) = 0`) and J. W. L.
Glaisher's (1899) exact odd-binomial counting formula
`#{k ≤ n : Odd (n.choose k)} = 2 ^ (Nat.digits 2 n).sum`. -/
theorem odd_choose_iff_and_glaisher_count (n : ℕ) :
    (∀ k : ℕ, k ≤ n → (Odd (n.choose k) ↔ k &&& (n - k) = 0)) ∧
      ((Finset.range (n + 1)).filter (fun k => Odd (n.choose k))).card =
        2 ^ (Nat.digits 2 n).sum := by
  have hiff : ∀ k : ℕ, k ≤ n → (Odd (n.choose k) ↔ k &&& (n - k) = 0) := by
    intro k hkn
    have hpos : n.choose k ≠ 0 := (Nat.choose_pos hkn).ne'
    have hadd : k + (n - k) = n := Nat.add_sub_of_le hkn
    have hkum := (kummer_choose_padicVal_eq_carries Nat.prime_two k (n - k)).left
    rw [hadd] at hkum
    have hodd : Odd (n.choose k) ↔ padicValNat 2 (n.choose k) = 0 := by
      rw [padicValNat_eq_factorization Nat.prime_two _]
      constructor
      · intro ho
        have hndvd : ¬ 2 ∣ n.choose k := by
          obtain ⟨t, ht⟩ := ho
          omega
        exact Nat.factorization_eq_zero_of_not_dvd hndvd
      · intro h0
        have hndvd : ¬ 2 ∣ n.choose k := fun hd => by
          have h1 := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hpos).mp hd
          omega
        exact Nat.odd_iff.mpr (by omega)
    rw [hodd, hkum, kummerCarryCount]
    exact kummerCarryAux_two_eq_zero_iff (k + (n - k) + 1) k (n - k) (by omega)
  refine ⟨hiff, ?_⟩
  rw [← card_and_sub_eq_zero n]
  congr 1
  refine Finset.filter_congr fun k hk => ?_
  exact hiff k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

/-! ### Stickelberger and Anton–Granville `p`-free unit congruences -/

section StickelbergerAnton

variable {p : ℕ} (hp : p.Prime)
include hp

private theorem padicValNat_factorial_step (n : ℕ) :
    padicValNat p n.factorial = n / p + padicValNat p (n / p).factorial := by
  rw [padicValNat_eq_factorization hp, padicValNat_eq_factorization hp]
  have h1 := Nat.sub_one_mul_factorization_factorial (n := n) hp
  have h2 := Nat.sub_one_mul_factorization_factorial (n := n / p) hp
  have hd1 := Nat.digit_sum_le p n
  have hd2 := Nat.digit_sum_le p (n / p)
  have hrec := Nat.sum_digits_eq_mod_add_div p n
  have hdm := Nat.div_add_mod n p
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hmul : (p - 1) * n.factorial.factorization p =
      (p - 1) * (n / p + (n / p).factorial.factorization p) := by
    rw [Nat.mul_add]
    have : (p - 1) * (n / p) + n / p = p * (n / p) := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.one_le]
    omega
  exact Nat.eq_of_mul_eq_mul_left hp1 hmul

private theorem div_pow_padicValNat_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b) / p ^ padicValNat p (a * b) =
      (a / p ^ padicValNat p a) * (b / p ^ padicValNat p b) := by
  have hv : padicValNat p (a * b) = padicValNat p a + padicValNat p b := by
    rw [padicValNat_eq_factorization hp, padicValNat_eq_factorization hp,
      padicValNat_eq_factorization hp, Nat.factorization_mul ha hb, add_apply]
  refine Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos (padicValNat p (a * b))) ?_
  rw [Nat.div_mul_cancel (Nat.padicValNat_def.symm ▸ pow_multiplicity_dvd p _), hv, pow_add]
  calc
    a * b = (a / p ^ padicValNat p a * p ^ padicValNat p a) *
        (b / p ^ padicValNat p b * p ^ padicValNat p b) := by
      rw [Nat.div_mul_cancel (Nat.padicValNat_def.symm ▸ pow_multiplicity_dvd p a),
        Nat.div_mul_cancel (Nat.padicValNat_def.symm ▸ pow_multiplicity_dvd p b)]
    _ = _ := by ring

private theorem pFreeFactorial_step (n : ℕ) :
    (pFreeFactorial p n : ZMod p) =
      (-1 : ZMod p) ^ (n / p) * ((n % p).factorial : ZMod p) *
        (pFreeFactorial p (n / p) : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  induction n with
  | zero =>
    simp [pFreeFactorial, padicValNat_eq_factorization hp]
  | succ n ih =>
    by_cases hdvd : p ∣ n + 1
    · -- Case `p ∣ n + 1`: factor out `q = (n + 1) / p` and apply Wilson's theorem.
      obtain ⟨q, hq⟩ := hdvd
      have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun h0 => by
        rw [h0, mul_zero] at hq
        omega
      have hdiv_succ : (n + 1) / p = q := by rw [hq, Nat.mul_div_cancel_left q hp.pos]
      have hmod_succ : (n + 1) % p = 0 := by rw [hq, Nat.mul_mod_right]
      have hp2 := hp.two_le
      have hn_eq : n = p * (q - 1) + (p - 1) := by
        have hpq : p * q = p * (q - 1) + p := by
          rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hq_pos]
        omega
      have hdiv_n : n / p = q - 1 := by
        rw [hn_eq, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega), add_zero]
      have hmod_n : n % p = p - 1 := by
        rw [hn_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hp_unit : p / p ^ padicValNat p p = 1 := by
        rw [padicValNat_eq_factorization hp, hp.factorization_self, pow_one, Nat.div_self hp.pos]
      have hu_succ : pFreeFactorial p (n + 1) =
          (q / p ^ padicValNat p q) * pFreeFactorial p n := by
        unfold pFreeFactorial
        rw [Nat.factorial_succ, div_pow_padicValNat_mul hp (by omega) (Nat.factorial_ne_zero n),
          hq, div_pow_padicValNat_mul hp hp.ne_zero (by omega), hp_unit, one_mul]
      have hu_q : pFreeFactorial p q =
          (q / p ^ padicValNat p q) * pFreeFactorial p (q - 1) := by
        unfold pFreeFactorial
        have hq_fac : q.factorial = q * (q - 1).factorial :=
          (Nat.mul_factorial_pred (by omega : q ≠ 0)).symm
        rw [hq_fac]
        exact div_pow_padicValNat_mul hp (by omega) (Nat.factorial_ne_zero (q - 1))
      have hneg_pow : (-1 : ZMod p) ^ q = (-1 : ZMod p) ^ (q - 1) * (-1 : ZMod p) := by
        rw [← pow_succ, Nat.sub_add_cancel hq_pos]
      rw [hdiv_succ, hmod_succ, Nat.factorial_zero, Nat.cast_one, mul_one, hu_succ, Nat.cast_mul,
        ih, hdiv_n, hmod_n, ZMod.wilsons_lemma p, hu_q, Nat.cast_mul, hneg_pow]
      ring
    · -- Case `¬ p ∣ n + 1`: `n + 1` contributes directly as a unit modulo `p`.
      have hdm_n := Nat.div_add_mod n p
      have hm : n % p + 1 < p := by
        have hlt := Nat.mod_lt n hp.pos
        by_contra hge
        refine hdvd ⟨n / p + 1, ?_⟩
        rw [Nat.mul_add, mul_one]
        omega
      have hdiv_succ : (n + 1) / p = n / p := by
        have h2 : n + 1 = p * (n / p) + (n % p + 1) := by omega
        rw [h2, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hm, add_zero]
      have hmod_succ : (n + 1) % p = n % p + 1 := by
        have h2 := Nat.div_add_mod (n + 1) p
        rw [hdiv_succ] at h2
        omega
      have hu_succ : pFreeFactorial p (n + 1) = (n + 1) * pFreeFactorial p n := by
        unfold pFreeFactorial
        rw [Nat.factorial_succ, div_pow_padicValNat_mul hp (by omega) (Nat.factorial_ne_zero n),
          padicValNat_eq_factorization hp, Nat.factorization_eq_zero_of_not_dvd hdvd, pow_zero,
          Nat.div_one]
      have hcast_succ : ((n + 1 : ℕ) : ZMod p) = ((n % p + 1 : ℕ) : ZMod p) := by
        rw [← hmod_succ, ZMod.natCast_mod]
      rw [hu_succ, Nat.cast_mul, ih, hdiv_succ, hmod_succ, Nat.factorial_succ, Nat.cast_mul,
        hcast_succ]
      ring

private theorem pFreeFactorial_mod_eq (L n : ℕ) (hn : n < p ^ L) :
    (pFreeFactorial p n : ZMod p) =
      (-1 : ZMod p) ^ padicValNat p n.factorial *
        ∏ j ∈ Finset.range L, (((n / p ^ j) % p).factorial : ZMod p) := by
  induction L generalizing n with
  | zero =>
    rw [pow_zero] at hn
    have hn0 : n = 0 := by omega
    subst hn0
    simp [pFreeFactorial, padicValNat_eq_factorization hp]
  | succ L ih =>
    have hdiv_lt : n / p < p ^ L := Nat.div_lt_of_lt_mul (by rwa [← pow_succ'])
    rw [pFreeFactorial_step hp n, ih (n / p) hdiv_lt, padicValNat_factorial_step hp n, pow_add,
      Finset.prod_range_succ']
    simp only [pow_zero, Nat.div_one, pow_succ', ← Nat.div_div_eq_div_mul]
    ring

/-- L. Stickelberger's (1890) factorial `p`-free unit congruence and H. Anton's (1869) / A.
Granville's (1997) exact binomial carry-unit congruence determining `(m + n).choose m / p ^ e`
modulo `p` for every prime `p` and all `m, n : ℕ`. -/
theorem stickelberger_and_anton_unit_modEq :
    (∀ n L : ℕ, n < p ^ L →
        ((n.factorial / p ^ padicValNat p n.factorial : ℕ) : ℤ) ≡
          (-1 : ℤ) ^ padicValNat p n.factorial *
            (∏ j ∈ Finset.range L, (((n / p ^ j) % p).factorial : ℤ)) [ZMOD (p : ℤ)]) ∧
      (∀ m n L : ℕ, m + n < p ^ L →
        ¬ p ∣ (m + n).choose m / p ^ kummerCarryCount p m n ∧
          (((m + n).choose m / p ^ kummerCarryCount p m n : ℕ) : ℤ) *
              (∏ j ∈ Finset.range L,
                (((m / p ^ j) % p).factorial * ((n / p ^ j) % p).factorial : ℤ)) ≡
            (-1 : ℤ) ^ kummerCarryCount p m n *
              (∏ j ∈ Finset.range L, ((((m + n) / p ^ j) % p).factorial : ℤ)) [ZMOD (p : ℤ)]) := by
  have : Fact p.Prime := ⟨hp⟩
  have hstick_int : ∀ n L : ℕ, n < p ^ L →
      ((n.factorial / p ^ padicValNat p n.factorial : ℕ) : ℤ) ≡
        (-1 : ℤ) ^ padicValNat p n.factorial *
          (∏ j ∈ Finset.range L, (((n / p ^ j) % p).factorial : ℤ)) [ZMOD (p : ℤ)] := by
    intro n L hn
    rw [← ZMod.intCast_eq_intCast_iff]
    have h := pFreeFactorial_mod_eq hp L n hn
    unfold pFreeFactorial at h
    rw [Int.cast_natCast, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_prod]
    simpa only [Int.cast_natCast] using h
  refine ⟨hstick_int, ?_⟩
  -- Deduce Anton–Granville's binomial carry-unit congruence from Stickelberger's identity.
  intro m n L hmn
  set e := kummerCarryCount p m n
  have he : e = padicValNat p ((m + n).choose m) :=
    (kummer_choose_padicVal_eq_carries hp m n).left.symm
  have hpos : (m + n).choose m ≠ 0 := (Nat.choose_pos (Nat.le_add_right m n)).ne'
  have hndvd : ¬ p ∣ (m + n).choose m / p ^ e := by
    rw [he]
    rintro ⟨t, ht⟩
    have hmul :=
      Nat.div_mul_cancel (Nat.padicValNat_def.symm ▸ pow_multiplicity_dvd p ((m + n).choose m))
    have h1 : p ^ (padicValNat p ((m + n).choose m) + 1) ∣ (m + n).choose m := by
      refine ⟨t, ?_⟩
      symm
      rw [pow_succ, mul_assoc, ← ht, mul_comm, hmul]
    have hle := (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hpos).mp h1
    rw [← Nat.padicValNat_def] at hle
    omega
  refine ⟨hndvd, ?_⟩
  have hprod : (m + n).choose m * m.factorial * n.factorial = (m + n).factorial := by
    simpa only [Nat.add_sub_cancel_left] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m n)
  have hv_sum : e + padicValNat p m.factorial + padicValNat p n.factorial =
      padicValNat p (m + n).factorial := by
    rw [he, padicValNat_eq_factorization hp, padicValNat_eq_factorization hp,
      padicValNat_eq_factorization hp, padicValNat_eq_factorization hp, ← hprod,
      Nat.factorization_mul (mul_ne_zero hpos (Nat.factorial_ne_zero m)) (Nat.factorial_ne_zero n),
      Nat.factorization_mul hpos (Nat.factorial_ne_zero m), add_apply, add_apply]
  have hu_mul : ((m + n).choose m / p ^ e) * pFreeFactorial p m * pFreeFactorial p n =
      pFreeFactorial p (m + n) := by
    unfold pFreeFactorial
    rw [he, ← hprod, div_pow_padicValNat_mul hp (mul_ne_zero hpos (Nat.factorial_ne_zero m))
      (Nat.factorial_ne_zero n), div_pow_padicValNat_mul hp hpos (Nat.factorial_ne_zero m)]
  rw [← ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_prod]
  rw [Finset.prod_mul_distrib]
  have hcast_u : (((m + n).choose m / p ^ e : ℕ) : ZMod p) *
      (pFreeFactorial p m : ZMod p) * (pFreeFactorial p n : ZMod p) =
      (pFreeFactorial p (m + n) : ZMod p) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, hu_mul]
  have hsm := pFreeFactorial_mod_eq hp L m (lt_of_le_of_lt (Nat.le_add_right m n) hmn)
  have hsn := pFreeFactorial_mod_eq hp L n (lt_of_le_of_lt (Nat.le_add_left n m) hmn)
  have hsmn := pFreeFactorial_mod_eq hp L (m + n) hmn
  have hunit_ne : (-1 : ZMod p) ^ padicValNat p m.factorial *
      (-1 : ZMod p) ^ padicValNat p n.factorial ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  apply mul_left_cancel₀ hunit_ne
  have hEq : (-1 : ZMod p) ^ padicValNat p (m + n).factorial =
      (-1 : ZMod p) ^ e *
        ((-1 : ZMod p) ^ padicValNat p m.factorial *
          (-1 : ZMod p) ^ padicValNat p n.factorial) := by
    rw [← hv_sum, pow_add, pow_add]
    ring
  calc
    (-1 : ZMod p) ^ padicValNat p m.factorial * (-1 : ZMod p) ^ padicValNat p n.factorial *
        ((((m + n).choose m / p ^ e : ℕ) : ZMod p) *
          ((∏ j ∈ Finset.range L, (((m / p ^ j) % p).factorial : ZMod p)) *
            (∏ j ∈ Finset.range L, (((n / p ^ j) % p).factorial : ZMod p))))
      = (((m + n).choose m / p ^ e : ℕ) : ZMod p) *
          ((-1 : ZMod p) ^ padicValNat p m.factorial *
            ∏ j ∈ Finset.range L, (((m / p ^ j) % p).factorial : ZMod p)) *
          ((-1 : ZMod p) ^ padicValNat p n.factorial *
            ∏ j ∈ Finset.range L, (((n / p ^ j) % p).factorial : ZMod p)) := by ring
    _ = (pFreeFactorial p (m + n) : ZMod p) := by
      rw [← hsm, ← hsn, hcast_u]
    _ = (-1 : ZMod p) ^ padicValNat p (m + n).factorial *
          ∏ j ∈ Finset.range L, ((((m + n) / p ^ j) % p).factorial : ZMod p) := hsmn
    _ = _ := by
      rw [hEq]
      ring

end StickelbergerAnton

end Cslib.NumberTheory.SylvesterSchurAndKummer
