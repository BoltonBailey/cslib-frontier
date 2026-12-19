/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Partition.Finpartition

import CslibFrontier.Foundations.Combinatorics.StirlingBellTouchardBernoulliAndVonStaudtClausen.StirlingCounts
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Bell numbers and Touchard–Williams congruences

Connects Mathlib's `Nat.bell` to `Nat.stirlingSecond` and `Finpartition` counts, and proves
Touchard's (1933) congruence, its all-prime-power generalization, and Williams's (1945)
`(p ^ p - 1) / (p - 1)` modular periodicity via Artin–Schreier polynomial arithmetic over
`(ZMod p)[X]`, with zero `Real` or `Complex` dependencies:

* `bell_eq_sum_stirlingSecond_and_card_finpartition`:
  `Nat.bell n = ∑ k ≤ n, Nat.stirlingSecond n k = Fintype.card (Finpartition univ)`.
* `touchard_prime_pow_congruence`: `B_{n + p^m} ≡ m B_n + B_{n + 1} (mod p)`.
* `touchard_congruence`: `B_{n + p} ≡ B_n + B_{n + 1} (mod p)`.
* `touchard_period_congruence`: `B_{n + (p^p - 1) / (p - 1)} ≡ B_n (mod p)`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.StirlingBellBernoulli

open scoped BigOperators

private theorem stirlingSecond_succ_eq_sum_choose (n k : ℕ) :
    Nat.stirlingSecond (n + 1) (k + 1) =
      ∑ j ∈ Finset.range (n + 1), n.choose j * Nat.stirlingSecond j k := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [Nat.stirlingSecond]
  | succ n ih =>
    rw [Finset.sum_range_succ', Nat.choose_zero_right, one_mul]
    simp_rw [Nat.choose_succ_succ, add_mul]
    rw [Finset.sum_add_distrib]
    have hfirst : ∑ j ∈ Finset.range (n + 1), n.choose (j + 1) * Nat.stirlingSecond (j + 1) k +
        Nat.stirlingSecond 0 k = Nat.stirlingSecond (n + 1) (k + 1) := by
      rw [ih k]
      have ha := Finset.sum_range_succ' (fun j => n.choose j * Nat.stirlingSecond j k) (n + 1)
      have hb := Finset.sum_range_succ (fun j => n.choose j * Nat.stirlingSecond j k) (n + 1)
      rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), zero_mul, add_zero] at hb
      rw [Nat.choose_zero_right, one_mul] at ha
      rw [← hb, ha]
    conv_rhs => rw [add_assoc, hfirst]
    cases k with
    | zero =>
      simp only [Nat.stirlingSecond_succ_zero, mul_zero, Finset.sum_const_zero, zero_add]
      rw [Nat.stirlingSecond_one_right, Nat.stirlingSecond_one_right]
    | succ k =>
      conv_lhs => rw [Nat.stirlingSecond_succ_succ]
      rw [ih (k + 1), ih k]
      sum_ring [Nat.stirlingSecond_succ_succ, mul_add]

private theorem bell_succ_eq_sum_range (m : ℕ) :
    Nat.bell (m + 1) = ∑ j ∈ Finset.range (m + 1), m.choose j * Nat.bell j := by
  rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic,
    ← Finset.sum_range_reflect (fun j => m.choose j * Nat.bell j) (m + 1)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Nat.add_sub_cancel, Nat.choose_symm him]

/-- Connects Mathlib's `Nat.bell` to both `∑_{k ≤ n} Nat.stirlingSecond n k` and the exact
cardinality `Fintype.card (Finpartition (Finset.univ : Finset (Fin n)))`. -/
theorem bell_eq_sum_stirlingSecond_and_card_finpartition (n : ℕ) :
    Nat.bell n = ∑ k ∈ Finset.range (n + 1), Nat.stirlingSecond n k ∧
    Fintype.card (Finpartition (Finset.univ : Finset (Fin n))) = Nat.bell n := by
  have hsum : ∀ m : ℕ, Nat.bell m = ∑ k ∈ Finset.range (m + 1), Nat.stirlingSecond m k := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      cases m with
      | zero => simp
      | succ m =>
        rw [bell_succ_eq_sum_range]
        have hrew : ∑ j ∈ Finset.range (m + 1), m.choose j * Nat.bell j =
            ∑ j ∈ Finset.range (m + 1),
              ∑ k ∈ Finset.range (m + 1), m.choose j * Nat.stirlingSecond j k := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [ih j (by omega), Finset.mul_sum]
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
          have hlt : j < k := by
            rw [Finset.mem_range] at hk
            omega
          rw [Nat.stirlingSecond_eq_zero_of_lt hlt, mul_zero]
        rw [hrew, Finset.sum_comm]
        conv_rhs => rw [Finset.sum_range_succ', Nat.stirlingSecond_succ_zero, add_zero]
        exact Finset.sum_congr rfl fun k _ => (stirlingSecond_succ_eq_sum_choose m k).symm
  refine ⟨hsum n, ?_⟩
  rw [hsum n, ← Finset.card_univ]
  have hmaps : ∀ P ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin n)))),
      P.parts.card ∈ Finset.range (n + 1) := fun P _ =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using P.card_parts_le_card))
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  exact Finset.sum_congr rfl fun k _ => card_finpartition_eq_stirlingSecond n k

private noncomputable def bellEval (p : ℕ) : Polynomial (ZMod p) →+ ZMod p where
  toFun f := f.sum fun d c => c * (Nat.bell d : ZMod p)
  map_zero' := Polynomial.sum_zero_index _
  map_add' _ _ := Polynomial.sum_add_index _ _ _ (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

private theorem bellEval_monomial (p n : ℕ) (c : ZMod p) :
    bellEval p (Polynomial.monomial n c) = c * (Nat.bell n : ZMod p) := by
  simp [bellEval]

private theorem bellEval_X_pow (p n : ℕ) :
    bellEval p (Polynomial.X ^ n) = (Nat.bell n : ZMod p) := by
  rw [Polynomial.X_pow_eq_monomial, bellEval_monomial, one_mul]

private theorem bellEval_C_mul (p : ℕ) (c : ZMod p) (f : Polynomial (ZMod p)) :
    bellEval p (Polynomial.C c * f) = c * bellEval p f := by
  refine Polynomial.induction_on' f (fun f₁ f₂ ih₁ ih₂ => ?_) (fun n a => ?_)
  · rw [mul_add, map_add, map_add, ih₁, ih₂, mul_add]
  · rw [Polynomial.C_mul_monomial, bellEval_monomial, bellEval_monomial, mul_assoc]

private theorem bellEval_X_mul (p : ℕ) (g : Polynomial (ZMod p)) :
    bellEval p (Polynomial.X * g) = bellEval p (g.comp (Polynomial.X + 1)) := by
  refine Polynomial.induction_on' g (fun f₁ f₂ ih₁ ih₂ => ?_) (fun n c => ?_)
  · rw [mul_add, Polynomial.add_comp, map_add, map_add, ih₁, ih₂]
  · have h1 : Polynomial.X * Polynomial.monomial n c = Polynomial.monomial (n + 1) c := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
      ring
    have h2 : (Polynomial.monomial n c).comp (Polynomial.X + 1) =
        Polynomial.C c * (Polynomial.X + 1) ^ n := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp]
    rw [h1, h2, bellEval_monomial, bellEval_C_mul, add_pow, map_sum]
    congr 1
    rw [bell_succ_eq_sum_range, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one, ← Polynomial.C_eq_natCast, mul_comm (Polynomial.X ^ k), bellEval_C_mul,
      bellEval_X_pow, Nat.cast_mul]

private theorem bellEval_descPochhammer_mul (p k : ℕ) (g : Polynomial (ZMod p)) :
    bellEval p (descPochhammer (ZMod p) k * g) =
      bellEval p (g.comp (Polynomial.X + Polynomial.C (k : ZMod p))) := by
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_left, mul_assoc, bellEval_X_mul, Polynomial.mul_comp,
      Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp,
      add_sub_cancel_right, Polynomial.comp_X, ih, Polynomial.comp_assoc, Polynomial.add_comp,
      Polynomial.X_comp, Polynomial.one_comp, Nat.cast_succ, map_add, map_one, add_assoc]

private theorem eq_X_pow_sub_X_of_monic_deg_p_roots {p : ℕ} [hp : Fact p.Prime]
    (f : Polynomial (ZMod p)) (hf_monic : f.Monic) (hf_deg : f.natDegree = p)
    (hf_roots : ∀ a : ZMod p, f.eval a = 0) :
    f = Polynomial.X ^ p - Polynomial.X := by
  set g : Polynomial (ZMod p) := Polynomial.X ^ p - Polynomial.X
  by_contra hne
  have hh_ne : f - g ≠ 0 := sub_ne_zero.mpr hne
  have hp1 : 1 < p := hp.out.one_lt
  have hdeg_le : (f - g).natDegree ≤ p := by nat_degree
  have hdeg_lt : (f - g).natDegree < p := by
    refine lt_of_le_of_ne hdeg_le fun heq => Polynomial.leadingCoeff_ne_zero.mpr hh_ne <| by
      have hf1 : f.coeff p = 1 := by
        simpa only [Polynomial.Monic.def, Polynomial.leadingCoeff, hf_deg] using hf_monic
      have hg1 : g.coeff p = 1 := by
        rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.coeff_X,
          ite_eq_right (fun h => by omega), sub_zero]
      rw [Polynomial.leadingCoeff, heq, Polynomial.coeff_sub, hf1, hg1, sub_self]
  have hsub : (Finset.univ : Finset (ZMod p)).val ⊆ (f - g).roots := fun a _ =>
    (Polynomial.mem_roots hh_ne).mpr (by simp [g, Polynomial.IsRoot.def, hf_roots a, ZMod.pow_card])
  have hcard : Fintype.card (ZMod p) ≤ (f - g).roots.card := by
    rw [← Finset.card_univ]
    exact Multiset.card_le_card
      ((Multiset.le_iff_subset (Finset.univ : Finset (ZMod p)).nodup).mpr hsub)
  rw [ZMod.card p] at hcard
  have hle_deg := Polynomial.card_roots' (f - g)
  omega

private theorem descPochhammer_zmod_prime {p : ℕ} [Fact p.Prime] :
    descPochhammer (ZMod p) p = Polynomial.X ^ p - Polynomial.X := by
  refine eq_X_pow_sub_X_of_monic_deg_p_roots _ (monic_descPochhammer (ZMod p) p)
    (descPochhammer_natDegree (ZMod p) p) fun a => ?_
  rw [← ZMod.natCast_zmod_val a, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_zero_iff_lt.mpr a.val_lt, Nat.cast_zero]

private theorem ascPochhammer_zmod_prime {p : ℕ} [Fact p.Prime] :
    ascPochhammer (ZMod p) p = Polynomial.X ^ p - Polynomial.X := by
  refine eq_X_pow_sub_X_of_monic_deg_p_roots _ (monic_ascPochhammer (ZMod p) p)
    (ascPochhammer_natDegree (ZMod p) p) fun a => ?_
  have heq : a = -(((-a).val : ℕ) : ZMod p) := by rw [ZMod.natCast_zmod_val, neg_neg]
  rw [heq]
  exact ascPochhammer_eval_neg_natCast_of_lt (-a).val_lt

private theorem bellEval_artinSchreier_mul {p : ℕ} [Fact p.Prime] (g : Polynomial (ZMod p)) :
    bellEval p ((Polynomial.X ^ p - Polynomial.X - 1) * g) = 0 := by
  have h := bellEval_descPochhammer_mul p p g
  rw [descPochhammer_zmod_prime, ZMod.natCast_self, map_zero, add_zero, Polynomial.comp_X] at h
  rw [sub_mul, one_mul, map_sub, h, sub_self]

private theorem artinSchreier_dvd_X_pow_prime_pow {p : ℕ} [hp : Fact p.Prime] (m : ℕ) :
    (Polynomial.X ^ p - Polynomial.X - 1 : Polynomial (ZMod p)) ∣
      (Polynomial.X ^ (p ^ m) - (Polynomial.X + Polynomial.C (m : ZMod p))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨q, hq⟩ := ih
    have hpow : (Polynomial.X : Polynomial (ZMod p)) ^ (p ^ m) =
        (Polynomial.X + Polynomial.C (m : ZMod p)) +
          (Polynomial.X ^ p - Polynomial.X - 1) * q := eq_add_of_sub_eq' hq
    rw [pow_succ, pow_mul, hpow, add_pow_char, add_pow_char, ← map_pow, ZMod.pow_card, mul_pow]
    have hsplit : (Polynomial.X ^ p - Polynomial.X - 1 : Polynomial (ZMod p)) ^ p =
        (Polynomial.X ^ p - Polynomial.X - 1) *
          (Polynomial.X ^ p - Polynomial.X - 1) ^ (p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hp.out.one_le]
    refine ⟨1 + (Polynomial.X ^ p - Polynomial.X - 1) ^ (p - 1) * q ^ p, ?_⟩
    rw [hsplit, Nat.cast_succ, map_add, map_one]
    ring

private theorem bellEval_mul_X_pow_eq_zero_of_dvd {p : ℕ} [Fact p.Prime] {f : Polynomial (ZMod p)}
    (hdvd : (Polynomial.X ^ p - Polynomial.X - 1 : Polynomial (ZMod p)) ∣ f) (n : ℕ) :
    bellEval p (f * Polynomial.X ^ n) = 0 := by
  obtain ⟨q, rfl⟩ := hdvd
  rw [mul_assoc, bellEval_artinSchreier_mul]

/-- **Generalized all-prime-power Touchard congruence:**
`Nat.bell (n + p ^ m) ≡ m * Nat.bell n + Nat.bell (n + 1) (mod p)` for every prime `p` and all
`n, m : ℕ` (including `m = 0`). -/
theorem touchard_prime_pow_congruence {p : ℕ} (hp : p.Prime) (n m : ℕ) :
    (Nat.bell (n + p ^ m) : ZMod p) =
      (m : ZMod p) * (Nat.bell n : ZMod p) + (Nat.bell (n + 1) : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hev := bellEval_mul_X_pow_eq_zero_of_dvd (artinSchreier_dvd_X_pow_prime_pow (p := p) m) n
  rw [sub_mul, add_mul, ← pow_add, add_comm (p ^ m), mul_comm Polynomial.X, ← pow_succ,
    map_sub, map_add, bellEval_X_pow, bellEval_X_pow, bellEval_C_mul, bellEval_X_pow,
    sub_eq_zero] at hev
  rw [hev, add_comm]

/-- **J. Touchard's congruence (1933):**
`Nat.bell (n + p) ≡ Nat.bell n + Nat.bell (n + 1) (mod p)` for every prime `p`. -/
theorem touchard_congruence {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (Nat.bell (n + p) : ZMod p) = (Nat.bell n : ZMod p) + (Nat.bell (n + 1) : ZMod p) := by
  simpa using touchard_prime_pow_congruence hp n 1

private theorem sum_prime_pow_eq_div {p : ℕ} (hp : p.Prime) :
    ∑ r ∈ Finset.range p, p ^ r = (p ^ p - 1) / (p - 1) := by
  have htele : (p - 1) * (∑ r ∈ Finset.range p, p ^ r) + 1 = p ^ p := by
    have hZ : ((∑ r ∈ Finset.range p, (p : ℤ) ^ r) * ((p : ℤ) - 1)) = (p : ℤ) ^ p - 1 :=
      geom_sum_mul (p : ℤ) p
    have hp1 : 1 ≤ p := hp.one_le
    zify [hp1]
    rw [mul_comm, hZ, sub_add_cancel]
  have hp1_pos : 0 < p - 1 := by
    have := hp.two_le
    omega
  rw [show p ^ p - 1 = (p - 1) * ∑ r ∈ Finset.range p, p ^ r by omega,
    Nat.mul_div_cancel_left _ hp1_pos]

/-- **Touchard–Williams modular periodicity (1933/1945):** `(Nat.bell n : ZMod p)` is periodic of
period `(p ^ p - 1) / (p - 1)` for every prime `p`. -/
theorem touchard_period_congruence {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (Nat.bell (n + (p ^ p - 1) / (p - 1)) : ZMod p) = (Nat.bell n : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  set E := ∑ r ∈ Finset.range p, p ^ r
  rw [← sum_prime_pow_eq_div hp]
  have hprod_dvd : ∀ k : ℕ,
      (Polynomial.X ^ p - Polynomial.X - 1 : Polynomial (ZMod p)) ∣
        (∏ r ∈ Finset.range k, Polynomial.X ^ (p ^ r) - ascPochhammer (ZMod p) k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ascPochhammer_succ_right, ← Polynomial.C_eq_natCast]
      set A := ∏ r ∈ Finset.range k, (Polynomial.X : Polynomial (ZMod p)) ^ (p ^ r)
      have hdecomp : A * Polynomial.X ^ (p ^ k) -
          ascPochhammer (ZMod p) k * (Polynomial.X + Polynomial.C (k : ZMod p)) =
          (A - ascPochhammer (ZMod p) k) * Polynomial.X ^ (p ^ k) +
            ascPochhammer (ZMod p) k *
              (Polynomial.X ^ (p ^ k) - (Polynomial.X + Polynomial.C (k : ZMod p))) := by ring
      rw [hdecomp]
      exact dvd_add (dvd_mul_of_dvd_left ih _)
        (dvd_mul_of_dvd_right (artinSchreier_dvd_X_pow_prime_pow (p := p) k) _)
  have hdvd1 : (Polynomial.X ^ p - Polynomial.X - 1 : Polynomial (ZMod p)) ∣
      (Polynomial.X ^ E - 1) := by
    have h1 := hprod_dvd p
    rw [Finset.prod_pow_eq_pow_sum, ascPochhammer_zmod_prime] at h1
    rw [show (Polynomial.X ^ E - 1 : Polynomial (ZMod p)) =
        (Polynomial.X ^ E - (Polynomial.X ^ p - Polynomial.X)) +
          (Polynomial.X ^ p - Polynomial.X - 1) by ring]
    exact dvd_add h1 (dvd_refl _)
  have hev := bellEval_mul_X_pow_eq_zero_of_dvd hdvd1 n
  rwa [sub_mul, one_mul, ← pow_add, add_comm E, map_sub, bellEval_X_pow, bellEval_X_pow,
    sub_eq_zero] at hev

end Cslib.Combinatorics.StirlingBellBernoulli
