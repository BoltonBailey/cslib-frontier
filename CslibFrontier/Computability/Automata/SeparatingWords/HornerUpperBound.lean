/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Automata.SeparatingWords.Horner
public import Mathlib.Data.Nat.Totient
import CslibFrontier.Foundations.Algebra.BigOperators.Intervals
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpLogQuadratic
import CslibFrontier.Foundations.NumberTheory.TotientPrimeFactors
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sublinear Upper Bound on Horner and Universal-Start DFA Word Separation

Building on `CslibFrontier.Computability.Automata.SeparatingWords.Horner`, this module proves
Tran's `O(√n log n log log n)` upper bound on the Horner separation distance `hornerSepDist n` and
hence on the universal-start DFA word separation distance `maxForallSepDist α n` over every alphabet
`α` ([Tran2023], §3.3, Lemma 3 and Theorems 2–3, pp. 249–251; cf. [Robson1989] and
[DemaineEisenstatShallitWilson2011]):

* **Modular vanishing and `X^p - X` divisibility** (`VanishesMod`,
  `vanishesMod_prime_iff_X_pow_sub_X_dvd`; [Tran2023], §3.3, Lemma 3, pp. 249–250): for a prime
  `p ≥ 1 + √n`, an integer polynomial `P ∈ ℤ[X]` of degree at most `n` with coefficients in
  `{-1, 0, 1}` vanishes identically modulo `p` if and only if `(X ^ p - X) ∣ P` in `ℤ[X]`.
* **Cyclotomic Euler-totient degree bound** (`sum_totient_le_natDegree_of_vanishesMod`; [Tran2023],
  §3.3, proof of Theorem 2, pp. 250–251): if `0 ≠ P ∈ ℤ[X]` has coefficients in `{-1, 0, 1}` and
  vanishes modulo every prime `p ∈ S` with `p ≥ 1 + √(P.natDegree)`, then the pairwise coprime
  cyclotomic factors `Φ_{p - 1}` dividing `X ^ (p - 1) - 1 ∣ X ^ p - X` yield
  `∑ p ∈ S, Nat.totient (p - 1) ≤ P.natDegree`.
* **Elementary prime-reciprocal and totient bounds**: unconditional Mertens-type upper bound on
  `∑_{p ≤ N} 1 / p` and `Ω(m / log log m)` lower bound on `Nat.totient m`, combined with Chebyshev's
  prime-counting bounds.
* **Sublinear Horner and universal-start separation** (`hornerSepDist_isBigO`,
  `maxForallSepDist_isBigO`; [Tran2023], §3.3, Theorems 2–3, p. 251):
  `hornerSepDist n ∈ O(√n log n log log n)` and, for every alphabet `α`,
  `maxForallSepDist α n ∈ O(√n log n log log n)` as `n → ∞` (with natural logarithms `Real.log`,
  which coincide asymptotically up to a constant factor with the logarithms in [Tran2023]).

## Main definitions

* `Cslib.Automata.VanishesMod`: predicate `∀ x : ℤ, (m : ℤ) ∣ P.eval x` that an integer polynomial
  `P ∈ ℤ[X]` vanishes identically modulo `m`.

## Main results

* `Cslib.Automata.vanishesMod_prime_iff_X_pow_sub_X_dvd`: prime modular vanishing characterization
  for `{-1, 0, 1}`-coefficient polynomials of degree `≤ n` and primes `p ≥ 1 + √n`
  ([Tran2023], §3.3, Lemma 3, pp. 249–250).
* `Cslib.Automata.sum_totient_le_natDegree_of_vanishesMod`: cyclotomic degree bound
  `∑ p ∈ S, Nat.totient (p - 1) ≤ P.natDegree` ([Tran2023], §3.3, proof of Theorem 2, pp. 250–251).
* `Cslib.Automata.hornerSepDist_isBigO`: `hornerSepDist n ∈ O(√n log n log log n)`
  ([Tran2023], §3.3, Theorem 2, p. 251).
* `Cslib.Automata.maxForallSepDist_isBigO`: `maxForallSepDist α n ∈ O(√n log n log log n)` for any
  alphabet `α` ([Tran2023], §3.3, Theorem 3, p. 251).

## References

* [E. D. Demaine, S. Eisenstat, J. Shallit, D. A. Wilson, *Remarks on Separating
  Words*][DemaineEisenstatShallitWilson2011]
* [J. M. Robson, *Separating strings with small automata*][Robson1989]
* [N. Q. Tran, *Separating Words from Every Start State with Horner Automata*][Tran2023], §3.3
  (Lemma 3 and Theorems 2–3, pp. 249–251).
-/

public section

namespace Cslib.Automata

open Asymptotics Filter Polynomial
open scoped BigOperators

section VanishingPolynomials

/-- A polynomial `P : ℤ[X]` vanishes modulo `m` if `m ∣ P.eval x` for all `x : ℤ`. -/
@[expose] def VanishesMod (P : ℤ[X]) (m : ℕ) : Prop :=
  ∀ x : ℤ, (m : ℤ) ∣ P.eval x

private theorem vanishesMod_iff_zmod (P : ℤ[X]) (m : ℕ) :
    VanishesMod P m ↔ ∀ x : ZMod m, (P.map (Int.castRingHom (ZMod m))).eval x = 0 := by
  constructor
  · intro h x
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
    have hxz : Int.castRingHom (ZMod m) z = (z : ZMod m) := rfl
    rw [← hxz, Polynomial.eval_map_apply]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (P.eval z) m).mpr (h z)
  · intro h x
    have hx := h (x : ZMod m)
    have hxz : Int.castRingHom (ZMod m) x = (x : ZMod m) := rfl
    rw [← hxz, Polynomial.eval_map_apply] at hx
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (P.eval x) m).mp hx

private theorem X_pow_sub_X_vanishesMod_prime {p : ℕ} (hp : p.Prime) :
    VanishesMod (X ^ p - X : ℤ[X]) p := by
  have _ : Fact p.Prime := ⟨hp⟩
  rw [vanishesMod_iff_zmod]
  intro x
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, eval_sub, eval_pow, eval_X,
    ZMod.pow_card, sub_self]

private theorem monic_X_pow_sub_X {p : ℕ} (hp : 2 ≤ p) :
    (X ^ p - X : ℤ[X]).Monic := by
  refine monic_X_pow p |>.sub_of_left ?_
  rw [degree_X_pow, degree_X]
  exact_mod_cast (by omega : 1 < p)

private theorem natDegree_X_pow_sub_X {p : ℕ} (hp : 2 ≤ p) :
    (X ^ p - X : ℤ[X]).natDegree = p := by
  have hlt : (X : ℤ[X]).degree < (X ^ p : ℤ[X]).degree := by
    rw [degree_X_pow, degree_X]
    exact_mod_cast (by omega : 1 < p)
  rw [sub_eq_add_neg, add_comm, natDegree_add_eq_right_of_degree_lt (by simpa using hlt),
    natDegree_X_pow]

private theorem coeff_X_pow_sub_X_mul (p : ℕ) (Q : ℤ[X]) (m : ℕ) :
    ((X ^ p - X : ℤ[X]) * Q).coeff m =
      (if p ≤ m then Q.coeff (m - p) else 0) - (if 1 ≤ m then Q.coeff (m - 1) else 0) := by
  rw [sub_mul, coeff_sub, coeff_X_pow_mul']
  congr 1
  simpa only [pow_one] using coeff_X_pow_mul' Q 1 m

private theorem coeff_mul_shift_telescoping (P Q : ℤ[X]) (p : ℕ)
    (hrec : ∀ k : ℕ, Q.coeff k = Q.coeff (k + (p - 1)) + P.coeff (k + p)) :
    ∀ t k : ℕ, Q.coeff k =
      Q.coeff (k + t * (p - 1)) + ∑ i ∈ Finset.range t, P.coeff (k + p + i * (p - 1)) := by
  intro t
  induction t with
  | zero => intro k; simp
  | succ t ih =>
    intro k
    rw [ih k, hrec (k + t * (p - 1)), Finset.sum_range_succ]
    have hstep : k + (t + 1) * (p - 1) = k + t * (p - 1) + (p - 1) := by ring
    have hstep2 : k + t * (p - 1) + p = k + p + t * (p - 1) := by ring
    rw [hstep, hstep2]
    ring

private theorem dvd_coeff_of_vanishesMod_of_natDegree_lt {R : ℤ[X]} {p : ℕ} (hp : p.Prime)
    (hR_deg : R.natDegree < p) (hR_van : VanishesMod R p) (j : ℕ) : (p : ℤ) ∣ R.coeff j := by
  have _ : Fact p.Prime := ⟨hp⟩
  set Rbar : (ZMod p)[X] := R.map (Int.castRingHom (ZMod p))
  have hRbar0 : Rbar = 0 := by
    by_contra hne
    have h_all : ∀ x : ZMod p, Rbar.eval x = 0 := (vanishesMod_iff_zmod R p).mp hR_van
    have hp_le : p ≤ Rbar.roots.card := by
      have hsub : (Finset.univ : Finset (ZMod p)) ⊆ Rbar.roots.toFinset := fun x _ ↦
        Multiset.mem_toFinset.mpr ((mem_roots hne).mpr (h_all x))
      calc p = Fintype.card (ZMod p) := (ZMod.card p).symm
        _ = (Finset.univ : Finset (ZMod p)).card := rfl
        _ ≤ Rbar.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ Rbar.roots.card := Multiset.toFinset_card_le _
    have hdeg_le : Rbar.roots.card ≤ Rbar.natDegree := card_roots' Rbar
    have hdeg_R : Rbar.natDegree ≤ R.natDegree := natDegree_map_le
    omega
  have hc := congrArg (fun q : (ZMod p)[X] ↦ q.coeff j) hRbar0
  rw [coeff_map, coeff_zero] at hc
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (R.coeff j) p).mp hc

private theorem natDegree_modByMonic_X_pow_sub_X_lt (P : ℤ[X]) {p : ℕ} (hp : 2 ≤ p) :
    (P %ₘ (X ^ p - X : ℤ[X])).natDegree < p := by
  set D : ℤ[X] := X ^ p - X
  have hD_monic : D.Monic := monic_X_pow_sub_X hp
  have hlt := degree_modByMonic_lt P hD_monic
  rw [degree_eq_natDegree hD_monic.ne_zero, natDegree_X_pow_sub_X hp] at hlt
  nat_degree

private theorem coeff_modByMonic_X_pow_sub_X_eq_sum {P : ℤ[X]} {n p j : ℕ} (hp : 2 ≤ p)
    (hdeg : P.natDegree ≤ n) (hQ0 : P /ₘ (X ^ p - X : ℤ[X]) ≠ 0) (hj1 : 1 ≤ j) (hjp : j < p) :
    (P %ₘ (X ^ p - X : ℤ[X])).coeff j =
      ∑ i ∈ Finset.range (n + 2), P.coeff (j + i * (p - 1)) := by
  set D : ℤ[X] := X ^ p - X
  set Q : ℤ[X] := P /ₘ D
  set R : ℤ[X] := P %ₘ D
  have hD_monic : D.Monic := monic_X_pow_sub_X hp
  have hD_deg : D.natDegree = p := natDegree_X_pow_sub_X hp
  have hdiv : R + D * Q = P := modByMonic_add_div P D
  have hR_deg_lt : R.degree < D.degree := degree_modByMonic_lt P hD_monic
  have hR_natDeg : R.natDegree < p := natDegree_modByMonic_X_pow_sub_X_lt P hp
  have hQ_deg : p + Q.natDegree ≤ n := by
    have hDQ_ne : D * Q ≠ 0 := by rw [mul_comm]; exact hD_monic.mul_left_ne_zero hQ0
    have hDQ_deg : (D * Q).natDegree = p + Q.natDegree := by
      rw [hD_monic.natDegree_mul' hQ0, hD_deg]
    have hR_lt_DQ : R.degree < (D * Q).degree := by
      refine hR_deg_lt.trans_le ?_
      rw [degree_eq_natDegree hDQ_ne, hDQ_deg, degree_eq_natDegree hD_monic.ne_zero, hD_deg]
      exact_mod_cast Nat.le_add_right p Q.natDegree
    have hP_deg : P.natDegree = (D * Q).natDegree := by
      rw [← hdiv, add_comm, natDegree_add_eq_left_of_degree_lt hR_lt_DQ]
    omega
  have hrec : ∀ k : ℕ, Q.coeff k = Q.coeff (k + (p - 1)) + P.coeff (k + p) := fun k ↦ by
    have hkp := congrArg (fun f : ℤ[X] ↦ f.coeff (k + p)) hdiv
    have hRkp : R.coeff (k + p) = 0 :=
      coeff_eq_zero_of_natDegree_lt (hR_natDeg.trans_le (by omega))
    rw [coeff_add, hRkp, zero_add, coeff_X_pow_sub_X_mul p Q (k + p)] at hkp
    have hsub : k + p - 1 = k + (p - 1) := by omega
    simp only [show p ≤ k + p by omega, show 1 ≤ k + p by omega, ↓reduceIte, Nat.add_sub_cancel,
      hsub] at hkp
    linarith
  have hQ_tail : Q.coeff (j - 1 + (n + 1) * (p - 1)) = 0 := by
    refine coeff_eq_zero_of_natDegree_lt ?_
    have hn1 : n + 1 ≤ (n + 1) * (p - 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hQ_formula : Q.coeff (j - 1) =
      ∑ i ∈ Finset.range (n + 1), P.coeff (j - 1 + p + i * (p - 1)) := by
    have htel := coeff_mul_shift_telescoping P Q p hrec (n + 1) (j - 1)
    rwa [hQ_tail, zero_add] at htel
  have hR_eq : R.coeff j = P.coeff j + Q.coeff (j - 1) := by
    have hj := congrArg (fun f : ℤ[X] ↦ f.coeff j) hdiv
    rw [coeff_add, coeff_X_pow_sub_X_mul p Q j] at hj
    simp only [show ¬ p ≤ j by omega, hj1, ↓reduceIte, zero_sub] at hj
    linarith
  rw [hR_eq, hQ_formula]
  symm
  rw [Finset.sum_range_succ']
  simp only [zero_mul, add_zero]
  rw [add_comm _ (P.coeff j)]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hidx : j + (i + 1) * (p - 1) = j - 1 + p + i * (p - 1) := by
    rw [add_mul, one_mul]
    omega
  rw [hidx]

private theorem abs_coeff_modByMonic_X_pow_sub_X_lt {P : ℤ[X]} {n p : ℕ} (hp : 2 ≤ p)
    (hdeg : P.natDegree ≤ n) (hcoeff : ∀ j : ℕ, |P.coeff j| ≤ 1)
    (hp_ge : 1 + Real.sqrt (n : ℝ) ≤ (p : ℝ)) (j : ℕ) :
    |(P %ₘ (X ^ p - X : ℤ[X])).coeff j| < (p : ℤ) := by
  set D : ℤ[X] := X ^ p - X
  set Q : ℤ[X] := P /ₘ D
  set R : ℤ[X] := P %ₘ D
  have hR_natDeg : R.natDegree < p := natDegree_modByMonic_X_pow_sub_X_lt P hp
  by_cases hjp : p ≤ j
  · rw [coeff_eq_zero_of_natDegree_lt (hR_natDeg.trans_le hjp), abs_zero]
    exact_mod_cast (by omega : 0 < p)
  · by_cases hj0 : j = 0
    · subst hj0
      have h0 := congrArg (fun f : ℤ[X] ↦ f.coeff 0) (modByMonic_add_div P D)
      rw [coeff_add, coeff_X_pow_sub_X_mul p Q 0] at h0
      simp only [show ¬ p ≤ 0 by omega, show ¬ 1 ≤ 0 by omega, ↓reduceIte, sub_zero, add_zero] at h0
      rw [h0]
      exact (hcoeff 0).trans_lt (by exact_mod_cast hp)
    · by_cases hQ0 : Q = 0
      · have hRP : R = P := by simpa [Q, R, hQ0] using modByMonic_add_div P D
        rw [hRP]
        exact (hcoeff j).trans_lt (by exact_mod_cast hp)
      · have hsq : n ≤ (p - 1) * (p - 1) := by
          have h1 : (n : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by
            calc (n : ℝ) = (Real.sqrt (n : ℝ)) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg n)).symm
              _ ≤ ((p : ℝ) - 1) ^ 2 := by gcongr; linarith
          have h2 : (n : ℝ) ≤ ((p - 1 : ℕ) : ℝ) ^ 2 := by
            simpa [Nat.cast_sub (by omega : 1 ≤ p)] using h1
          have h3 : n ≤ (p - 1) ^ 2 := by exact_mod_cast h2
          simpa [sq] using h3
        have hsum_le : |R.coeff j| ≤ (p : ℤ) - 1 := by
          rw [coeff_modByMonic_X_pow_sub_X_eq_sum hp hdeg hQ0 (by omega) (by omega)]
          have hsub_sum : ∑ i ∈ Finset.range (n + 2), P.coeff (j + i * (p - 1)) =
              ∑ i ∈ Finset.range (min (n + 2) (p - 1)), P.coeff (j + i * (p - 1)) := by
            rw [← Finset.sum_subset (Finset.range_mono (min_le_left _ _))]
            intro i hi hnot
            rw [Finset.mem_range] at hi
            rw [Finset.mem_range, not_lt] at hnot
            have hi' : p - 1 ≤ i := by omega
            refine coeff_eq_zero_of_natDegree_lt ?_
            have hmul : (p - 1) * (p - 1) ≤ i * (p - 1) := Nat.mul_le_mul_right _ hi'
            omega
          rw [hsub_sum]
          calc |∑ i ∈ Finset.range (min (n + 2) (p - 1)), P.coeff (j + i * (p - 1))|
              ≤ ∑ i ∈ Finset.range (min (n + 2) (p - 1)), |P.coeff (j + i * (p - 1))| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _ ∈ Finset.range (min (n + 2) (p - 1)), (1 : ℤ) :=
                Finset.sum_le_sum fun _ _ ↦ hcoeff _
            _ = ((min (n + 2) (p - 1) : ℕ) : ℤ) := by simp
            _ ≤ ((p - 1 : ℕ) : ℤ) := by exact_mod_cast min_le_right _ _
            _ = (p : ℤ) - 1 := by omega
        linarith

/-- Let $P(x) \in \mathbb{Z}[X]$ have degree at most `n` and coefficients in `{-1, 0, 1}`, and let
`p ≥ 1 + √n` be prime. Then `P` vanishes identically modulo `p` if and only if `(X ^ p - X) ∣ P`
in `ℤ[X]` ([Tran2023], §3.3, Lemma 3, pp. 249–250). -/
theorem vanishesMod_prime_iff_X_pow_sub_X_dvd {P : ℤ[X]} {n p : ℕ} (hp : p.Prime)
    (hdeg : P.natDegree ≤ n) (hcoeff : ∀ j : ℕ, |P.coeff j| ≤ 1)
    (hp_ge : 1 + Real.sqrt (n : ℝ) ≤ (p : ℝ)) :
    VanishesMod P p ↔ (X ^ p - X : ℤ[X]) ∣ P := by
  constructor
  · intro hvan
    have hp2 : 2 ≤ p := hp.two_le
    set D : ℤ[X] := X ^ p - X
    set Q : ℤ[X] := P /ₘ D
    set R : ℤ[X] := P %ₘ D
    have hdiv : R + D * Q = P := modByMonic_add_div P D
    have hR_natDeg : R.natDegree < p := natDegree_modByMonic_X_pow_sub_X_lt P hp2
    have hR_van : VanishesMod R p := fun x ↦ by
      have hRx : R.eval x = P.eval x - D.eval x * Q.eval x := by
        have h := congrArg (eval x) hdiv
        simp only [eval_add, eval_mul] at h
        linarith
      rw [hRx]
      exact dvd_sub (hvan x) (dvd_mul_of_dvd_left (X_pow_sub_X_vanishesMod_prime hp x) _)
    have hR0 : R = 0 := by
      ext j
      obtain ⟨k, hk⟩ := dvd_coeff_of_vanishesMod_of_natDegree_lt hp hR_natDeg hR_van j
      have habs := abs_coeff_modByMonic_X_pow_sub_X_lt hp2 hdeg hcoeff hp_ge j
      have hk0 : k = 0 := by
        by_contra hne
        have hmul : (p : ℤ) ≤ |R.coeff j| := by
          rw [hk, abs_mul, abs_of_pos (by exact_mod_cast hp.pos : (0 : ℤ) < p)]
          exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hne)
        linarith
      simp [hk, hk0]
    rw [hR0, zero_add] at hdiv
    exact ⟨Q, hdiv.symm⟩
  · rintro ⟨Q, rfl⟩ x
    rw [eval_mul]
    exact dvd_mul_of_dvd_left (X_pow_sub_X_vanishesMod_prime hp x) _

/-- Cyclotomic degree-sum inequality: if a nonzero `P : ℤ[X]` has coefficients in `{-1, 0, 1}` and
vanishes modulo every prime `p ∈ S` with `p ≥ 1 + √(P.natDegree)`, then
`∑ p ∈ S, Nat.totient (p - 1) ≤ P.natDegree` ([Tran2023], §3.3, proof of Theorem 2, pp. 250–251). -/
theorem sum_totient_le_natDegree_of_vanishesMod {P : ℤ[X]} (hP : P ≠ 0)
    (hcoeff : ∀ j : ℕ, |P.coeff j| ≤ 1) (S : Finset ℕ) (hS_prime : ∀ p ∈ S, p.Prime)
    (hS_ge : ∀ p ∈ S, 1 + Real.sqrt (P.natDegree : ℝ) ≤ (p : ℝ))
    (hS_van : ∀ p ∈ S, VanishesMod P p) :
    ∑ p ∈ S, Nat.totient (p - 1) ≤ P.natDegree := by
  set Pq : ℚ[X] := P.map (Int.castRingHom ℚ)
  have hPq_ne : Pq ≠ 0 := fun h0 ↦ hP <| by
    ext j
    have hc := congrArg (fun f : ℚ[X] ↦ f.coeff j) h0
    rw [coeff_map, coeff_zero] at hc
    exact Int.cast_eq_zero.mp hc
  have h_dvd_each : ∀ p ∈ S, cyclotomic (p - 1) ℚ ∣ Pq := fun p hp ↦ by
    have hdvd_int : (X ^ p - X : ℤ[X]) ∣ P :=
      (vanishesMod_prime_iff_X_pow_sub_X_dvd (hS_prime p hp) le_rfl hcoeff (hS_ge p hp)).mp
        (hS_van p hp)
    have hdvd_rat : (X ^ p - X : ℚ[X]) ∣ Pq := by
      simpa [Pq] using map_dvd (Int.castRingHom ℚ) hdvd_int
    have hX_dvd : (X ^ (p - 1) - 1 : ℚ[X]) ∣ (X ^ p - X : ℚ[X]) := by
      refine ⟨X, ?_⟩
      rw [sub_mul, one_mul, ← pow_succ, Nat.sub_add_cancel (hS_prime p hp).one_lt.le]
    exact (cyclotomic.dvd_X_pow_sub_one (p - 1) ℚ).trans (hX_dvd.trans hdvd_rat)
  have hcop : (S : Set ℕ).Pairwise fun p q ↦
      IsCoprime (cyclotomic (p - 1) ℚ) (cyclotomic (q - 1) ℚ) := fun p hp q hq hpq ↦ by
    have hp2 : 2 ≤ p := (hS_prime p hp).two_le
    have hq2 : 2 ≤ q := (hS_prime q hq).two_le
    exact cyclotomic.isCoprime_rat (by omega)
  have hprod_dvd : (∏ p ∈ S, cyclotomic (p - 1) ℚ) ∣ Pq :=
    Finset.prod_dvd_of_coprime hcop h_dvd_each
  have hdeg_prod : (∏ p ∈ S, cyclotomic (p - 1) ℚ).natDegree = ∑ p ∈ S, Nat.totient (p - 1) := by
    rw [natDegree_prod _ _ (fun p _ ↦ cyclotomic_ne_zero (p - 1) ℚ)]
    exact Finset.sum_congr rfl fun p _ ↦ natDegree_cyclotomic (p - 1) ℚ
  have hle_Pq : (∏ p ∈ S, cyclotomic (p - 1) ℚ).natDegree ≤ Pq.natDegree :=
    natDegree_le_of_dvd hprod_dvd hPq_ne
  rw [hdeg_prod] at hle_Pq
  exact hle_Pq.trans natDegree_map_le

end VanishingPolynomials

section PrimeAndTotientBounds

private theorem sum_primesLE_log_div_le (N : ℕ) (hN : 2 ≤ N) :
    ∑ p ∈ Nat.primesLE N, Real.log p / (p : ℝ) ≤ Real.log N + Real.log 4 := by
  have hprod_dvd_int : (∏ p ∈ Nat.primesLE N, (p : ℤ) ^ (N / p)) ∣ (Nat.factorial N : ℤ) := by
    refine Finset.prod_dvd_of_coprime (fun p hp q hq hpq ↦ ?_) fun p hp ↦ ?_
    · exact (Int.isCoprime_iff_nat_coprime.mpr (by
        simpa only [Int.natAbs_natCast] using (Nat.coprime_primes
          (Nat.prime_of_mem_primesLE hp) (Nat.prime_of_mem_primesLE hq)).mpr hpq)).pow
    · have hdvd : p ^ (N / p) ∣ Nat.factorial N := by
        rw [(Nat.prime_of_mem_primesLE hp).pow_dvd_factorial_iff (b := Nat.log p N + 2) (by omega)]
        simpa only [pow_one] using Finset.single_le_sum (f := fun i ↦ N / p ^ i)
          (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_Ico.mpr ⟨le_rfl, show 1 < Nat.log p N + 2 by omega⟩)
      exact_mod_cast hdvd
  have hprod_dvd : (∏ p ∈ Nat.primesLE N, p ^ (N / p)) ∣ Nat.factorial N := by
    rw [← Int.natCast_dvd_natCast]
    simpa only [Nat.cast_prod, Nat.cast_pow] using hprod_dvd_int
  have hprod_le : (∏ p ∈ Nat.primesLE N, (p : ℝ) ^ (N / p)) ≤ (N : ℝ) ^ N := by
    have h2 : (∏ p ∈ Nat.primesLE N, p ^ (N / p)) ≤ N ^ N :=
      (Nat.le_of_dvd (Nat.factorial_pos N) hprod_dvd).trans (Nat.factorial_le_pow N)
    exact_mod_cast h2
  have hprod_pos : 0 < ∏ p ∈ Nat.primesLE N, (p : ℝ) ^ (N / p) :=
    Finset.prod_pos fun p hp ↦ pow_pos (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos) _
  have hlog_le : ∑ p ∈ Nat.primesLE N, ((N / p : ℕ) : ℝ) * Real.log p ≤ (N : ℝ) * Real.log N := by
    have h1 := Real.log_le_log hprod_pos hprod_le
    rw [Real.log_prod (fun p hp ↦ pow_ne_zero _
        (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).ne_zero)),
      Real.log_pow] at h1
    simpa only [Real.log_pow] using h1
  have hfloor_ge : (N : ℝ) * (∑ p ∈ Nat.primesLE N, Real.log p / (p : ℝ)) -
      Chebyshev.theta N ≤ ∑ p ∈ Nat.primesLE N, ((N / p : ℕ) : ℝ) * Real.log p := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp_pos : 0 < p := (Nat.prime_of_mem_primesLE hp).pos
    have hp_posr : (0 : ℝ) < p := by exact_mod_cast hp_pos
    have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_pos)
    have hlt_real : (N : ℝ) < (((N / p : ℕ) : ℝ) + 1) * (p : ℝ) := by
      have hlt_nat : N < N / p * p + p := Nat.lt_div_mul_add hp_pos
      have h1 : (N : ℝ) < ((N / p : ℕ) : ℝ) * (p : ℝ) + (p : ℝ) := by exact_mod_cast hlt_nat
      linarith
    have hdiv_le : (N : ℝ) / (p : ℝ) - 1 ≤ ((N / p : ℕ) : ℝ) := by
      have := (div_lt_iff₀ hp_posr).mpr hlt_real
      linarith
    calc (N : ℝ) * (Real.log p / p) - Real.log p
        = ((N : ℝ) / p - 1) * Real.log p := by ring
      _ ≤ ((N / p : ℕ) : ℝ) * Real.log p := mul_le_mul_of_nonneg_right hdiv_le hlogp
  have htheta : Chebyshev.theta N ≤ Real.log 4 * N := Chebyshev.theta_le_log4_mul_x (by positivity)
  have hN_pos : (0 : ℝ) < N := by positivity
  exact le_of_mul_le_mul_left (by linarith : (N : ℝ) * (∑ p ∈ Nat.primesLE N, Real.log p / (p : ℝ))
    ≤ (N : ℝ) * (Real.log N + Real.log 4)) hN_pos

private theorem abel_summation_Ico (S w : ℕ → ℝ) (hS1 : S 1 = 0) {N : ℕ} (hN : 2 ≤ N) :
    ∑ j ∈ Finset.Ico 2 (N + 1), (S j - S (j - 1)) * w j =
      S N * w N + ∑ j ∈ Finset.Ico 2 N, S j * (w j - w (j + 1)) := by
  induction N, hN using Nat.le_induction with
  | base => simp [hS1]
  | succ N hN ih =>
    rw [Finset.sum_Ico_succ_top (by omega), ih, Finset.sum_Ico_succ_top (by omega),
      Nat.add_sub_cancel]
    ring

private theorem sum_primesLE_one_div_eq_abel (N : ℕ) (hN : 2 ≤ N) :
    ∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹ =
      (∑ p ∈ Nat.primesLE N, Real.log p / (p : ℝ)) * (Real.log (N : ℝ))⁻¹ +
      ∑ j ∈ Finset.Ico 2 N, (∑ p ∈ Nat.primesLE j, Real.log p / (p : ℝ)) *
        ((Real.log (j : ℝ))⁻¹ - (Real.log ((j + 1 : ℕ) : ℝ))⁻¹) := by
  let S : ℕ → ℝ := fun k ↦ ∑ p ∈ Nat.primesLE k, Real.log p / (p : ℝ)
  let w : ℕ → ℝ := fun k ↦ (Real.log (k : ℝ))⁻¹
  have hS1 : S 1 = 0 := by simp [S, Nat.primesLE]
  have hS_step : ∀ j : ℕ, 2 ≤ j →
      (if j.Prime then (j : ℝ)⁻¹ else 0) = (S j - S (j - 1)) * w j := fun j hj ↦ by
    have hj_log : Real.log (j : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hj)).ne'
    have hsplit : Nat.primesLE j =
        if j.Prime then insert j (Nat.primesLE (j - 1)) else Nat.primesLE (j - 1) := by
      ext p
      split_ifs with hp
      · simp only [Finset.mem_insert, Nat.mem_primesLE]
        constructor
        · rintro ⟨hle, hpp⟩
          exact (eq_or_lt_of_le hle).imp id fun hlt ↦ ⟨by omega, hpp⟩
        · rintro (rfl | ⟨hle, hpp⟩)
          · exact ⟨le_rfl, hp⟩
          · exact ⟨by omega, hpp⟩
      · simp only [Nat.mem_primesLE]
        exact ⟨fun ⟨hle, hpp⟩ ↦ ⟨by have : p ≠ j := fun h ↦ hp (h ▸ hpp); omega, hpp⟩,
          fun ⟨hle, hpp⟩ ↦ ⟨by omega, hpp⟩⟩
    have hdiff : S j - S (j - 1) = if j.Prime then Real.log j / (j : ℝ) else 0 := by
      simp only [S]
      rw [hsplit]
      split_ifs with hp
      · rw [Finset.sum_insert (by rw [Nat.mem_primesLE]; omega)]
        ring
      · ring
    rw [hdiff]
    split_ifs
    · simp only [w]
      field_simp [hj_log]
    · simp
  have hsub : Nat.primesLE N = (Finset.Ico 2 (N + 1)).filter Nat.Prime := by
    ext p
    rw [Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨fun h ↦ ⟨⟨h.2.two_le, Nat.lt_succ_of_le h.1⟩, h.2⟩,
      fun h ↦ ⟨Nat.le_of_lt_succ h.1.2, h.2⟩⟩
  conv_lhs =>
    rw [hsub, Finset.sum_filter,
      Finset.sum_congr rfl fun j hj ↦ hS_step j (Finset.mem_Ico.mp hj).1]
  exact abel_summation_Ico S w hS1 hN

private theorem sum_log_mul_inv_log_diff_le (N : ℕ) (hN : 2 ≤ N) :
    ∑ j ∈ Finset.Ico 2 N,
        Real.log (j : ℝ) * ((Real.log (j : ℝ))⁻¹ - (Real.log ((j + 1 : ℕ) : ℝ))⁻¹) ≤
      Real.log (Real.log N) - Real.log (Real.log 2) := by
  have hstep : ∀ j ∈ Finset.Ico 2 N,
      Real.log (j : ℝ) * ((Real.log (j : ℝ))⁻¹ - (Real.log ((j + 1 : ℕ) : ℝ))⁻¹) ≤
        Real.log (Real.log ((j + 1 : ℕ) : ℝ)) - Real.log (Real.log (j : ℝ)) := fun j hj ↦ by
    have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
    have hlj : 0 < Real.log (j : ℝ) := Real.log_pos (by exact_mod_cast hj2)
    have hlj1 : 0 < Real.log ((j + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < j + 1))
    have h1 := Real.log_le_sub_one_of_pos (div_pos hlj hlj1)
    rw [Real.log_div hlj.ne' hlj1.ne'] at h1
    have heq : Real.log (j : ℝ) * ((Real.log (j : ℝ))⁻¹ - (Real.log ((j + 1 : ℕ) : ℝ))⁻¹) =
        1 - Real.log (j : ℝ) / Real.log ((j + 1 : ℕ) : ℝ) := by
      field_simp [hlj.ne', hlj1.ne']
    linarith
  calc ∑ j ∈ Finset.Ico 2 N,
        Real.log (j : ℝ) * ((Real.log (j : ℝ))⁻¹ - (Real.log ((j + 1 : ℕ) : ℝ))⁻¹)
      ≤ ∑ j ∈ Finset.Ico 2 N,
          (Real.log (Real.log ((j + 1 : ℕ) : ℝ)) - Real.log (Real.log (j : ℝ))) :=
        Finset.sum_le_sum hstep
    _ = Real.log (Real.log N) - Real.log (Real.log 2) := by
        simpa only [Nat.cast_ofNat] using
          Finset.sum_Ico_sub (fun k : ℕ ↦ Real.log (Real.log (k : ℝ))) hN

private theorem sum_primesLE_one_div_le (N : ℕ) (hN : 2 ≤ N) :
    ∑ p ∈ Nat.primesLE N, (p : ℝ)⁻¹ ≤
      Real.log (Real.log N) + (1 + 2 * Real.log 4 / Real.log 2 - Real.log (Real.log 2)) := by
  let S : ℕ → ℝ := fun k ↦ ∑ p ∈ Nat.primesLE k, Real.log p / (p : ℝ)
  let w : ℕ → ℝ := fun k ↦ (Real.log (k : ℝ))⁻¹
  rw [sum_primesLE_one_div_eq_abel N hN]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hlog2N : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log zero_lt_two (by exact_mod_cast hN)
  have hhead : S N * w N ≤ 1 + Real.log 4 / Real.log 2 := by
    calc S N * w N ≤ (Real.log N + Real.log 4) * (Real.log (N : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_right (sum_primesLE_log_div_le N hN) (inv_nonneg.mpr hlogN.le)
      _ = 1 + Real.log 4 / Real.log (N : ℝ) := by field_simp [hlogN.ne']
      _ ≤ 1 + Real.log 4 / Real.log 2 := by gcongr
  have hle1 : ∑ j ∈ Finset.Ico 2 N, S j * (w j - w (j + 1)) ≤
      ∑ j ∈ Finset.Ico 2 N, Real.log 4 * (w j - w (j + 1)) +
      ∑ j ∈ Finset.Ico 2 N, Real.log (j : ℝ) * (w j - w (j + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
    have hlogj : 0 < Real.log (j : ℝ) := Real.log_pos (by exact_mod_cast hj2)
    have hlogj1 : Real.log (j : ℝ) ≤ Real.log ((j + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ j)
    have hw_diff : 0 ≤ w j - w (j + 1) := sub_nonneg.mpr (inv_anti₀ hlogj hlogj1)
    have hmul := mul_le_mul_of_nonneg_right (sum_primesLE_log_div_le j hj2) hw_diff
    linarith
  have hpart1 : ∑ j ∈ Finset.Ico 2 N, Real.log 4 * (w j - w (j + 1)) ≤
      Real.log 4 / Real.log 2 := by
    have htel : ∑ j ∈ Finset.Ico 2 N, (w j - w (j + 1)) = w 2 - w N := by
      have h := Finset.sum_Ico_sub (fun k ↦ -w k) hN
      have hcongr : ∑ j ∈ Finset.Ico 2 N, (-w (j + 1) - -w j) =
          ∑ j ∈ Finset.Ico 2 N, (w j - w (j + 1)) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith
    rw [← Finset.mul_sum, htel]
    have hwN_nonneg : 0 ≤ w N := inv_nonneg.mpr hlogN.le
    have hlog4_nonneg : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    calc Real.log 4 * (w 2 - w N) ≤ Real.log 4 * w 2 := by nlinarith
      _ = Real.log 4 / Real.log 2 := by simp [w, div_eq_mul_inv]
  have hpart2 := sum_log_mul_inv_log_diff_le N hN
  linarith [show Real.log 4 / Real.log 2 + Real.log 4 / Real.log 2 =
    2 * Real.log 4 / Real.log 2 by ring]

private theorem sum_primesLE_inv_sq_le_one (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, ((p : ℝ)⁻¹) ^ 2 ≤ 1 := by
  have hsub : Nat.primesLE N ⊆ Finset.Ico 2 (N + 2) := fun p hp ↦
    Finset.mem_Ico.mpr ⟨Nat.two_le_of_mem_primesLE hp,
      Nat.lt_succ_of_le ((Nat.le_of_mem_primesLE hp).trans (Nat.le_succ N))⟩
  calc ∑ p ∈ Nat.primesLE N, ((p : ℝ)⁻¹) ^ 2
      ≤ ∑ k ∈ Finset.Ico 2 (N + 2), (1 : ℝ) / ((k : ℝ) ^ 2) := by
        simpa only [one_div, inv_pow] using
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ ≤ 1 := by
        simpa only [Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, div_one] using
          Finset.sum_Ico_inv_sq_le (a := 2) (b := N + 2) le_rfl

private theorem prod_primesLE_one_sub_inv_eq_exp (N : ℕ) :
    (∏ p ∈ Nat.primesLE N, (1 - (p : ℝ)⁻¹)) =
      Real.exp (-(∑ p ∈ Nat.primesLE N, -Real.log (1 - (p : ℝ)⁻¹))) := by
  rw [Real.exp_neg, Real.exp_sum, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp1 : (1 : ℝ) < p := by exact_mod_cast Nat.one_lt_of_mem_primesLE hp
  have hpos : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp1)
  rw [Real.exp_neg, Real.exp_log hpos, inv_inv]

private theorem exists_pos_div_log_le_prod_primesLE_one_sub_inv :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 2 ≤ x →
      c / Real.log x ≤ ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - (p : ℝ)⁻¹) := by
  set B : ℝ := 1 + 2 * Real.log 4 / Real.log 2 - Real.log (Real.log 2) + 1
  refine ⟨Real.exp (-B), Real.exp_pos _, fun x hx ↦ ?_⟩
  have hN2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hN_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hN_pos : (0 : ℝ) < ⌊x⌋₊ := by positivity
  have hlogx : 0 < Real.log x := Real.log_pos (one_lt_two.trans_le hx)
  have hlog_le : Real.log (Real.log (⌊x⌋₊ : ℝ)) ≤ Real.log (Real.log x) :=
    Real.log_le_log (Real.log_pos (by exact_mod_cast hN2)) (Real.log_le_log hN_pos hN_le)
  have hsum1 : ∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹ ≤ Real.log (Real.log x) + (B - 1) := by
    have h1 := sum_primesLE_one_div_le ⌊x⌋₊ hN2
    simp only [B]
    linarith
  have hsum2 : ∑ p ∈ Nat.primesLE ⌊x⌋₊, -Real.log (1 - (p : ℝ)⁻¹) ≤
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹) + 1 := by
    calc ∑ p ∈ Nat.primesLE ⌊x⌋₊, -Real.log (1 - (p : ℝ)⁻¹)
        ≤ ∑ p ∈ Nat.primesLE ⌊x⌋₊, ((p : ℝ)⁻¹ + ((p : ℝ)⁻¹) ^ 2) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
          have hinv : (p : ℝ)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos hp2
          linarith [Cslib.ForMathlib.Real.neg_sub_sq_le_log_one_sub hinv]
      _ = (∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹) +
            ∑ p ∈ Nat.primesLE ⌊x⌋₊, ((p : ℝ)⁻¹) ^ 2 := Finset.sum_add_distrib
      _ ≤ (∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹) + 1 := by
          gcongr
          exact sum_primesLE_inv_sq_le_one ⌊x⌋₊
  rw [prod_primesLE_one_sub_inv_eq_exp, div_eq_mul_inv, ← Real.exp_log hlogx, ← Real.exp_neg,
    ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

open Cslib.ForMathlib.NumberTheory
  (totient_real_eq_mul_prod_factors one_sub_inv_le_prod_primeFactors_gt
    log_log_pos_of_three_le)

private theorem totient_ge_large :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      c * n / Real.log (Real.log n) ≤ (Nat.totient n : ℝ) := by
  obtain ⟨c₁, hc₁, hprod⟩ := exists_pos_div_log_le_prod_primesLE_one_sub_inv
  refine ⟨c₁ / 2, by positivity, 20000, by norm_num, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := by omega
  have hn_real : (20000 : ℝ) ≤ n := by exact_mod_cast hn
  have hexp_exp2 : Real.exp (Real.exp 2) ≤ 20000 := by
    have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have hexp2 : Real.exp 2 < 9 := by real_log [hexp1]
    real_log [hexp1, hexp2, show (3 : ℝ) ^ 9 ≤ 20000 by norm_num]
  set y : ℝ := Real.log (n : ℝ)
  have hy_ge_exp2 : Real.exp 2 ≤ y :=
    (Real.le_log_iff_exp_le (by positivity)).mpr (hexp_exp2.trans hn_real)
  have hy_ge_two : 2 ≤ y := (by linarith [Real.add_one_le_exp (2 : ℝ)] : (2 : ℝ) ≤ Real.exp 2).trans
    hy_ge_exp2
  have hlogy_ge_two : 2 ≤ Real.log y :=
    (Real.le_log_iff_exp_le (by positivity)).mpr hy_ge_exp2
  set S₁ : Finset ℕ := n.primeFactors.filter fun p ↦ (p : ℝ) ≤ y
  set S₂ : Finset ℕ := n.primeFactors.filter fun p ↦ ¬ ((p : ℝ) ≤ y)
  have hsplit : (∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹)) =
      (∏ p ∈ S₁, (1 - (p : ℝ)⁻¹)) * (∏ p ∈ S₂, (1 - (p : ℝ)⁻¹)) := by
    simpa [S₁, S₂] using (Finset.prod_filter_mul_prod_filter_not n.primeFactors
      (fun p ↦ (p : ℝ) ≤ y) (fun p ↦ 1 - (p : ℝ)⁻¹)).symm
  have hS₁_sub : S₁ ⊆ Nat.primesLE ⌊y⌋₊ := fun p hp ↦ by
    rw [Finset.mem_filter] at hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hp.2, Nat.prime_of_mem_primeFactors hp.1⟩
  have hS₁_prod : c₁ / Real.log y ≤ ∏ p ∈ S₁, (1 - (p : ℝ)⁻¹) :=
    (hprod y hy_ge_two).trans <| Finset.prod_le_prod_of_subset_of_le_one₀ hS₁_sub
      (fun p hp ↦ sub_nonneg.mpr (inv_le_one_of_one_le₀
        (by exact_mod_cast (Nat.one_lt_of_mem_primesLE hp).le)))
      (fun _ _ _ ↦ sub_le_self (1 : ℝ) (by positivity))
  have hS₁_nonneg : 0 ≤ ∏ p ∈ S₁, (1 - (p : ℝ)⁻¹) :=
    Finset.prod_nonneg fun p hp ↦ sub_nonneg.mpr (inv_le_one_of_one_le₀
      (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos))
  have hS₂_prod : (1 / 2 : ℝ) ≤ ∏ p ∈ S₂, (1 - (p : ℝ)⁻¹) := by
    simpa only [show (1 : ℝ) - (2 : ℝ)⁻¹ = 1 / 2 by norm_num] using
      one_sub_inv_le_prod_primeFactors_gt hn_pos (by norm_num : (1 : ℝ) ≤ 2)
        (by linarith) hlogy_ge_two
  have hfull : (c₁ / 2) / Real.log y ≤ ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    rw [hsplit]
    calc (c₁ / 2) / Real.log y = (c₁ / Real.log y) * (1 / 2) := by ring
      _ ≤ (∏ p ∈ S₁, (1 - (p : ℝ)⁻¹)) * (∏ p ∈ S₂, (1 - (p : ℝ)⁻¹)) :=
        mul_le_mul hS₁_prod hS₂_prod (by positivity) hS₁_nonneg
  rw [totient_real_eq_mul_prod_factors]
  calc (c₁ / 2) * n / Real.log (Real.log n)
      = (n : ℝ) * ((c₁ / 2) / Real.log y) := by simp only [y]; ring
    _ ≤ (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by gcongr

private theorem exists_pos_mul_div_log_log_le_totient :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 3 ≤ n → c * n / Real.log (Real.log n) ≤ (Nat.totient n : ℝ) := by
  obtain ⟨c₀, hc₀, N₀, hN₀, hlarge⟩ := totient_ge_large
  have hratio_pos : ∀ n : ℕ, 3 ≤ n →
      0 < (Nat.totient n : ℝ) * Real.log (Real.log n) / (n : ℝ) := fun n hn ↦ by
    have hloglog : 0 < Real.log (Real.log (n : ℝ)) := log_log_pos_of_three_le hn
    have hphi : (0 : ℝ) < Nat.totient n := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    positivity
  have hne : (Finset.Ico 3 N₀).Nonempty := ⟨3, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨m, hm_mem, hm_min⟩ := Finset.exists_min_image (Finset.Ico 3 N₀)
    (fun n ↦ (Nat.totient n : ℝ) * Real.log (Real.log n) / (n : ℝ)) hne
  set c_small : ℝ := (Nat.totient m : ℝ) * Real.log (Real.log m) / (m : ℝ)
  have hc_small_pos : 0 < c_small := hratio_pos m (Finset.mem_Ico.mp hm_mem).1
  refine ⟨min c₀ c_small, lt_min hc₀ hc_small_pos, fun n hn ↦ ?_⟩
  have hloglog : 0 < Real.log (Real.log (n : ℝ)) := log_log_pos_of_three_le hn
  by_cases hlt : n < N₀
  · have hc_le : min c₀ c_small ≤
        (Nat.totient n : ℝ) * Real.log (Real.log n) / (n : ℝ) :=
      (min_le_right c₀ c_small).trans (hm_min n (Finset.mem_Ico.mpr ⟨hn, hlt⟩))
    have hn_pos : (0 : ℝ) < n := by positivity
    calc min c₀ c_small * n / Real.log (Real.log n)
        ≤ ((Nat.totient n : ℝ) * Real.log (Real.log n) / n) * n / Real.log (Real.log n) := by
          gcongr
      _ = (Nat.totient n : ℝ) := by field_simp [hn_pos.ne', hloglog.ne']
  · calc min c₀ c_small * n / Real.log (Real.log n)
        ≤ c₀ * n / Real.log (Real.log n) := by gcongr; exact min_le_left _ _
      _ ≤ (Nat.totient n : ℝ) := hlarge n (le_of_not_gt hlt)

end PrimeAndTotientBounds

section UpperBounds

private theorem vanishesMod_sub_binaryPoly_of_lt_hornerDist {s t : List Bool}
    {p : ℕ} (hp : p.Prime) (hlt : (p : ℕ∞) < hornerDist s t) :
    VanishesMod (binaryPoly s - binaryPoly t) p := fun x ↦ by
  set b : ℕ := (x % (p : ℤ)).toNat
  have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hb_nonneg : 0 ≤ x % (p : ℤ) := Int.emod_nonneg x hp_pos.ne'
  have hb_lt : b < p := by
    have h1 := Int.emod_lt_of_pos x hp_pos
    exact_mod_cast (by rw [Int.toNat_of_nonneg hb_nonneg]; exact h1 : ((b : ℤ) < p))
  have hmod_xb : x ≡ (b : ℤ) [ZMOD p] := by
    rw [Int.modEq_iff_dvd, Int.toNat_of_nonneg hb_nonneg, Int.emod_def]
    exact ⟨-(x / (p : ℤ)), by ring⟩
  have hpeval : (binaryPoly s - binaryPoly t).eval x ≡
      (binaryPoly s - binaryPoly t).eval (b : ℤ) [ZMOD p] := by
    have hx_eq_b : ((x : ℤ) : ZMod p) = (((b : ℤ) : ℤ) : ZMod p) :=
      (ZMod.intCast_eq_intCast_iff x (b : ℤ) p).mpr hmod_xb
    have hx : (((binaryPoly s - binaryPoly t).eval x : ℤ) : ZMod p) =
        ((binaryPoly s - binaryPoly t).map (Int.castRingHom (ZMod p))).eval
          ((x : ℤ) : ZMod p) := by simp
    have hb : (((binaryPoly s - binaryPoly t).eval (b : ℤ) : ℤ) : ZMod p) =
        ((binaryPoly s - binaryPoly t).map (Int.castRingHom (ZMod p))).eval
          (((b : ℤ) : ℤ) : ZMod p) := by simp
    exact (ZMod.intCast_eq_intCast_iff _ _ p).mp (by rw [hx, hx_eq_b, ← hb])
  have hdiff0 : (p : ℤ) ∣ (binaryPoly s - binaryPoly t).eval (b : ℤ) := by
    rw [eval_sub]
    exact Int.modEq_iff_dvd.mp (eval_modEq_of_lt_hornerDist hp.pos hb_lt hlt).symm
  have h2 := dvd_sub hdiff0 (Int.modEq_iff_dvd.mp hpeval)
  simpa using h2

private theorem primeCounting_sqrt_add_one_le {n : ℕ} {X₀ : ℝ}
    (hX₀ : ∀ x : ℝ, X₀ ≤ x →
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (Real.log 4 + (2 - Real.log 4)) * x / Real.log x)
    (hn256 : 256 ≤ n) (hX_le : Nat.ceil (X₀ ^ 2) ≤ n) :
    (Nat.primeCounting (⌊Real.sqrt n⌋₊ + 1) : ℝ) ≤ 6 * Real.sqrt n / Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsqrt_ge16 : (16 : ℝ) ≤ Real.sqrt n := by
    real_log [show (16 : ℝ) ^ 2 ≤ n by norm_num; exact_mod_cast hn256]
  have hsqrt1_ge_X0 : X₀ ≤ Real.sqrt n + 1 := by
    have hX_le_sqrt : X₀ ≤ Real.sqrt n := by
      by_cases hX_nonneg : 0 ≤ X₀
      · have h1 : X₀ ^ 2 ≤ (n : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast hX_le)
        calc X₀ = Real.sqrt (X₀ ^ 2) := (Real.sqrt_sq hX_nonneg).symm
          _ ≤ Real.sqrt n := Real.sqrt_le_sqrt h1
      · linarith [Real.sqrt_nonneg n]
    linarith
  have hcheb := hX₀ (Real.sqrt n + 1) hsqrt1_ge_X0
  rw [Nat.floor_add_one (Real.sqrt_nonneg n)] at hcheb
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_sq1 : (1 / 2 : ℝ) * Real.log n ≤ Real.log (Real.sqrt n + 1) := by
    real_log [show Real.sqrt n ≤ Real.sqrt n + 1 by linarith]
  calc (Nat.primeCounting (⌊Real.sqrt n⌋₊ + 1) : ℝ)
      ≤ (Real.log 4 + (2 - Real.log 4)) * (Real.sqrt n + 1) / Real.log (Real.sqrt n + 1) := hcheb
    _ = 2 * (Real.sqrt n + 1) / Real.log (Real.sqrt n + 1) := by ring
    _ ≤ 2 * (3 / 2 * Real.sqrt n) / ((1 / 2 : ℝ) * Real.log n) := by gcongr; linarith
    _ = 6 * Real.sqrt n / Real.log n := by ring

private theorem card_primes_sdiff_sqrt_ge {n K : ℕ} (hn256 : 256 ≤ n) (hK_le_2n : K ≤ 2 * n)
    (hK_ge : 40 * Real.sqrt n ≤ (K : ℝ))
    (hpi_upper : (Nat.primeCounting (⌊Real.sqrt n⌋₊ + 1) : ℝ) ≤
      6 * Real.sqrt n / Real.log (n : ℝ)) :
    (Real.log 2 / 4) * (K : ℝ) / Real.log n ≤
      ((Nat.primesLE K \ Nat.primesLE (⌊Real.sqrt n⌋₊ + 1)).card : ℝ) := by
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := Real.log_two_gt_d9.trans' (by norm_num)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hsqrt_ge16 : (16 : ℝ) ≤ Real.sqrt n := by
    real_log [show (16 : ℝ) ^ 2 ≤ n by norm_num; exact_mod_cast hn256]
  have hK_ge4 : 4 ≤ K := by exact_mod_cast (by linarith : (4 : ℝ) ≤ K)
  have hpi_lower : (Real.log 2 / 2) * (K : ℝ) / Real.log n ≤ (Nat.primeCounting K : ℝ) := by
    have hKn2 : (K : ℝ) ≤ (n : ℝ) ^ 2 := by cast_nlinarith
    have hlogK_le : Real.log (K : ℝ) ≤ 2 * Real.log n := by real_log [hKn2]
    have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
    calc (Real.log 2 / 2) * (K : ℝ) / Real.log n
        = (K : ℝ) * Real.log 2 / (2 * Real.log n) := by ring
      _ ≤ (K : ℝ) * Real.log 2 / Real.log K := by gcongr
      _ ≤ (Nat.primeCounting K : ℝ) := Chebyshev.pi_ge_of_four_le hK_ge4
  have hfl_le_K : ⌊Real.sqrt n⌋₊ + 1 ≤ K := by
    have hfl_le : (⌊Real.sqrt n⌋₊ : ℝ) + 1 ≤ Real.sqrt n + 1 := by
      linarith [Nat.floor_le (Real.sqrt_nonneg n)]
    exact_mod_cast (by cast_linarith : ((⌊Real.sqrt n⌋₊ + 1 : ℕ) : ℝ) ≤ K)
  have hcard_nat : (Nat.primesLE K \ Nat.primesLE (⌊Real.sqrt n⌋₊ + 1)).card =
      Nat.primeCounting K - Nat.primeCounting (⌊Real.sqrt n⌋₊ + 1) := by
    rw [Finset.card_sdiff_of_subset (Nat.primesLE_mono hfl_le_K),
      Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
  have hcard_real : ((Nat.primesLE K \ Nat.primesLE (⌊Real.sqrt n⌋₊ + 1)).card : ℝ) =
      (Nat.primeCounting K : ℝ) - (Nat.primeCounting (⌊Real.sqrt n⌋₊ + 1) : ℝ) := by
    rw [hcard_nat, Nat.cast_sub (Nat.monotone_primeCounting hfl_le_K)]
  have h1 : 6 * Real.sqrt n ≤ (Real.log 2 / 4) * (K : ℝ) := by
    calc 6 * Real.sqrt n ≤ (10 * Real.log 2) * Real.sqrt n := by gcongr; linarith
      _ = (Real.log 2 / 4) * (40 * Real.sqrt n) := by ring
      _ ≤ (Real.log 2 / 4) * (K : ℝ) := by gcongr
  have hdiff : (Real.log 2 / 4) * (K : ℝ) / Real.log n ≤
      (Real.log 2 / 2) * (K : ℝ) / Real.log n - 6 * Real.sqrt n / Real.log n := by
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hlogn_pos.le
  linarith

private theorem totient_prime_sub_one_ge {c_phi : ℝ} (hc_phi : 0 < c_phi)
    (h_tot : ∀ m : ℕ, 3 ≤ m → c_phi * m / Real.log (Real.log m) ≤ (Nat.totient m : ℝ))
    {n p : ℕ} (hn256 : 256 ≤ n) (hp : p.Prime) (hp_ge : 1 + Real.sqrt n ≤ (p : ℝ))
    (hp_le_2n : p ≤ 2 * n) (hlogn_ge4 : 4 ≤ Real.log (n : ℝ))
    (hloglog_ge1 : 1 ≤ Real.log (Real.log (n : ℝ))) :
    (c_phi / 2) * Real.sqrt n / Real.log (Real.log n) ≤ (Nat.totient (p - 1) : ℝ) := by
  have hsqrt_ge16 : (16 : ℝ) ≤ Real.sqrt n := by
    real_log [show (16 : ℝ) ^ 2 ≤ n by norm_num; exact_mod_cast hn256]
  have hp1_ge_sqrt : Real.sqrt n ≤ ((p - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
    linarith
  have hp1_ge3 : 3 ≤ p - 1 := by exact_mod_cast (by linarith : (3 : ℝ) ≤ ((p - 1 : ℕ) : ℝ))
  have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by linarith
  have hlogp_gt1 : 1 < Real.log ((p - 1 : ℕ) : ℝ) :=
    (Real.lt_log_iff_exp_lt hp1_pos).mpr
      ((Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 3)).trans_le
        (by exact_mod_cast hp1_ge3))
  have hp1_le_n2 : ((p - 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hp1_2n : ((p - 1 : ℕ) : ℝ) ≤ 2 * n := by exact_mod_cast (by omega : p - 1 ≤ 2 * n)
    have hn16 : (16 : ℝ) ≤ n := by cast_linarith
    nlinarith
  have hloglog_le : Real.log (Real.log ((p - 1 : ℕ) : ℝ)) ≤ 2 * Real.log (Real.log n) := by
    have hlogp_le : Real.log ((p - 1 : ℕ) : ℝ) ≤ 2 * Real.log n := by real_log [hp1_le_n2]
    real_log [hlogp_le, Real.log_two_lt_d9]
  have hloglog_p_pos : 0 < Real.log (Real.log ((p - 1 : ℕ) : ℝ)) := Real.log_pos hlogp_gt1
  calc (c_phi / 2) * Real.sqrt n / Real.log (Real.log n)
      = c_phi * Real.sqrt n / (2 * Real.log (Real.log n)) := by ring
    _ ≤ c_phi * ((p - 1 : ℕ) : ℝ) / Real.log (Real.log ((p - 1 : ℕ) : ℝ)) := by gcongr
    _ ≤ (Nat.totient (p - 1) : ℝ) := h_tot (p - 1) hp1_ge3

private theorem hornerDist_le_of_prod_le {c_phi : ℝ} (hc_phi : 0 < c_phi) {n K : ℕ}
    (hn_pos : (0 : ℝ) < n) (hlogn_pos : 0 < Real.log (n : ℝ))
    (hloglog_pos : 0 < Real.log (Real.log (n : ℝ)))
    (hmul_le : ((Real.log 2 / 4) * (K : ℝ) / Real.log n) *
      ((c_phi / 2) * Real.sqrt n / Real.log (Real.log n)) ≤ n) :
    (K : ℝ) ≤ (8 / (c_phi * Real.log 2)) * Real.sqrt n * Real.log n * Real.log (Real.log n) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have h1 : (K : ℝ) * (c_phi * Real.log 2 / 8) * Real.sqrt n /
      (Real.log n * Real.log (Real.log n)) ≤ Real.sqrt n * Real.sqrt n := by
    calc (K : ℝ) * (c_phi * Real.log 2 / 8) * Real.sqrt n /
          (Real.log n * Real.log (Real.log n))
        = ((Real.log 2 / 4) * (K : ℝ) / Real.log n) *
            ((c_phi / 2) * Real.sqrt n / Real.log (Real.log n)) := by ring
      _ ≤ (n : ℝ) := hmul_le
      _ = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt hn_pos.le).symm
  have h2 : (K : ℝ) * (c_phi * Real.log 2 / 8) ≤
      Real.sqrt n * Real.log n * Real.log (Real.log n) := by
    have hmul := (div_le_iff₀ (mul_pos hlogn_pos hloglog_pos)).mp h1
    have hmul' : (K : ℝ) * (c_phi * Real.log 2 / 8) * Real.sqrt n ≤
        Real.sqrt n * (Real.log n * Real.log (Real.log n)) * Real.sqrt n := by linarith
    linarith [le_of_mul_le_mul_right hmul' hsqrt_pos]
  calc (K : ℝ) = ((K : ℝ) * (c_phi * Real.log 2 / 8)) * (8 / (c_phi * Real.log 2)) := by
        field_simp [hc_phi.ne', hlog2_pos.ne']
    _ ≤ (Real.sqrt n * Real.log n * Real.log (Real.log n)) * (8 / (c_phi * Real.log 2)) := by
        gcongr
    _ = (8 / (c_phi * Real.log 2)) * Real.sqrt n * Real.log n * Real.log (Real.log n) := by ring

private theorem hornerDist_sub_one_le_of_large {c_phi : ℝ} (hc_phi : 0 < c_phi)
    (h_tot : ∀ m : ℕ, 3 ≤ m → c_phi * m / Real.log (Real.log m) ≤ (Nat.totient m : ℝ))
    {n d : ℕ} {s t : List Bool} (hn256 : 256 ≤ n) (hs : s.length = n) (ht : t.length = n)
    (hne : s ≠ t) (hd_eq : hornerDist s t = d) (hlogn_ge4 : 4 ≤ Real.log (n : ℝ))
    (hloglog_ge1 : 1 ≤ Real.log (Real.log (n : ℝ)))
    (hK_ge : 40 * Real.sqrt n ≤ ((d - 1 : ℕ) : ℝ))
    (hpi_upper : (Nat.primeCounting (⌊Real.sqrt n⌋₊ + 1) : ℝ) ≤
      6 * Real.sqrt n / Real.log (n : ℝ)) :
    ((d - 1 : ℕ) : ℝ) ≤
      (8 / (c_phi * Real.log 2)) * Real.sqrt n * Real.log n * Real.log (Real.log n) := by
  set K := d - 1
  have hlen : s.length = t.length := hs.trans ht.symm
  have hd_le_2n : d ≤ 2 * n := by
    have h := hornerDist_le_two_mul hlen hne
    rw [hs, hd_eq] at h
    exact ENat.natCast_le_natCast.mp h
  have hd_ge2 : 2 ≤ d := ENat.natCast_le_natCast.mp (hd_eq ▸ two_le_hornerDist)
  set S : Finset ℕ := Nat.primesLE K \ Nat.primesLE (⌊Real.sqrt n⌋₊ + 1)
  have hS_card := card_primes_sdiff_sqrt_ge hn256 (by omega) hK_ge hpi_upper
  set P : ℤ[X] := binaryPoly s - binaryPoly t
  have hP_ne : P ≠ 0 := fun h0 ↦ hne (binaryPoly_injective_of_length_eq hlen (sub_eq_zero.mp h0))
  have hP_deg : P.natDegree ≤ n := (natDegree_sub_le _ _).trans
    (max_le ((natDegree_binaryPoly_le s).trans (by omega))
      ((natDegree_binaryPoly_le t).trans (by omega)))
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp ↦
    Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hp).1
  have hS_ge_n : ∀ p ∈ S, 1 + Real.sqrt (n : ℝ) ≤ (p : ℝ) := fun p hp ↦ by
    rw [Finset.mem_sdiff] at hp
    have hnot : ¬ p ≤ ⌊Real.sqrt n⌋₊ + 1 := fun hle ↦
      hp.2 (Nat.mem_primesLE.mpr ⟨hle, Nat.prime_of_mem_primesLE hp.1⟩)
    have hgt : ⌊Real.sqrt n⌋₊ + 2 ≤ p := by omega
    have hflt : Real.sqrt n < (⌊Real.sqrt n⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    cast_linarith
  have hS_ge : ∀ p ∈ S, 1 + Real.sqrt (P.natDegree : ℝ) ≤ (p : ℝ) := fun p hp ↦ by
    linarith [Real.sqrt_le_sqrt (Nat.cast_le.mpr hP_deg), hS_ge_n p hp]
  have hS_van : ∀ p ∈ S, VanishesMod P p := fun p hp ↦
    vanishesMod_sub_binaryPoly_of_lt_hornerDist (hS_prime p hp) (by
      rw [hd_eq]
      have := Nat.le_of_mem_primesLE (Finset.mem_sdiff.mp hp).1
      exact ENat.natCast_lt_natCast.mpr (by omega))
  have hsum_le_n : (∑ p ∈ S, (Nat.totient (p - 1) : ℝ)) ≤ n := by
    exact_mod_cast (sum_totient_le_natDegree_of_vanishesMod hP_ne
      (abs_coeff_sub_binaryPoly_le_one s t) S hS_prime hS_ge hS_van).trans hP_deg
  have hmul_le_n : ((Real.log 2 / 4) * (K : ℝ) / Real.log n) *
      ((c_phi / 2) * Real.sqrt n / Real.log (Real.log n)) ≤ n := by
    refine (mul_le_mul_of_nonneg_right hS_card (by positivity)).trans ?_
    calc (S.card : ℝ) * ((c_phi / 2) * Real.sqrt n / Real.log (Real.log n))
        = ∑ _ ∈ S, ((c_phi / 2) * Real.sqrt n / Real.log (Real.log n)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ S, (Nat.totient (p - 1) : ℝ) := Finset.sum_le_sum fun p hp ↦
          totient_prime_sub_one_ge hc_phi h_tot hn256 (hS_prime p hp) (hS_ge_n p hp)
            (by have := Nat.le_of_mem_primesLE (Finset.mem_sdiff.mp hp).1; omega)
            hlogn_ge4 hloglog_ge1
      _ ≤ n := hsum_le_n
  exact hornerDist_le_of_prod_le hc_phi (by positivity) (by linarith) (by linarith) hmul_le_n

private theorem hornerDist_upper_bound_large :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 256 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      ∀ s t : List Bool, s.length = n → t.length = n → s ≠ t →
        hornerDist s t ≤ ⌊C * Real.sqrt n * Real.log n * Real.log (Real.log n)⌋₊ := by
  obtain ⟨c_phi, hc_phi, h_tot⟩ := exists_pos_mul_div_log_log_le_totient
  have h_eps_pos : (0 : ℝ) < 2 - Real.log 4 := by real_log [Real.log_two_lt_d9]
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (Chebyshev.eventually_primeCounting_le h_eps_pos)
  set N₀ : ℕ := max 256 (Nat.ceil (X₀ ^ 2))
  set C : ℝ := max (8 / (c_phi * Real.log 2) + 1) 42
  refine ⟨C, by positivity, N₀, le_max_left _ _, fun n hn s t hs ht hne ↦ ?_⟩
  have hn256 : 256 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlogn_ge4 : 4 ≤ Real.log (n : ℝ) := by
    real_log [Real.exp_one_lt_d9, show (2.7182818286 : ℝ) ^ 4 ≤ 256 by norm_num,
      show (256 : ℝ) ≤ n by exact_mod_cast hn256]
  have hloglog_ge1 : 1 ≤ Real.log (Real.log (n : ℝ)) :=
    (Real.le_log_iff_exp_le (by linarith)).mpr
      ((Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 4)).trans hlogn_ge4)
  obtain ⟨d, _, _, hd_eq, _, _⟩ := hornerDist_spec hne
  rw [hd_eq]
  refine ENat.natCast_le_natCast.mpr (Nat.le_floor ?_)
  set K := d - 1
  have hd_real : (d : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast (show d ≤ K + 1 by omega)
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt n := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n))
  by_cases hK_small : (K : ℝ) < 40 * Real.sqrt n
  · calc (d : ℝ) ≤ 41 * Real.sqrt n := by linarith
      _ ≤ 42 * Real.sqrt n * 1 * 1 := by linarith [Real.sqrt_nonneg n]
      _ ≤ C * Real.sqrt n * Real.log n * Real.log (Real.log n) := by
          gcongr
          · exact le_max_right _ _
          · linarith
  · have hK_bound := hornerDist_sub_one_le_of_large hc_phi h_tot hn256 hs ht hne hd_eq hlogn_ge4
      hloglog_ge1 (le_of_not_gt hK_small)
      (primeCounting_sqrt_add_one_le hX₀ hn256 ((le_max_right _ _).trans hn))
    have h1_le : (1 : ℝ) ≤ 1 * Real.sqrt n * Real.log n * Real.log (Real.log n) := by
      calc (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
        _ ≤ 1 * Real.sqrt n * Real.log n * Real.log (Real.log n) := by gcongr; linarith
    calc (d : ℝ) ≤ (K : ℝ) + 1 := hd_real
      _ ≤ (8 / (c_phi * Real.log 2)) * Real.sqrt n * Real.log n * Real.log (Real.log n) +
            1 * Real.sqrt n * Real.log n * Real.log (Real.log n) := add_le_add hK_bound h1_le
      _ = (8 / (c_phi * Real.log 2) + 1) * Real.sqrt n * Real.log n * Real.log (Real.log n) := by
          ring
      _ ≤ C * Real.sqrt n * Real.log n * Real.log (Real.log n) := by gcongr; exact le_max_left _ _

/-- Cyclotomic upper bound $D_H(n) \in O(\sqrt{n} \ln n \ln \ln n)$ as $n \to \infty$
([Tran2023], §3.3, Theorem 2, p. 251). -/
theorem hornerSepDist_isBigO :
    (fun n : ℕ ↦ (hornerSepDist n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ Real.sqrt (n : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  obtain ⟨C, _, N₀, hN₀, hbound⟩ := hornerDist_upper_bound_large
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop N₀] with n hn
  have hn16 : 16 ≤ n := by omega
  have hlogn_ge : 1 ≤ Real.log (n : ℝ) :=
    (Real.le_log_iff_exp_le (by positivity)).mpr
      ((Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 16)).trans
        (by exact_mod_cast hn16))
  have hloglog_ge : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg hlogn_ge
  have hR_nonneg : 0 ≤ C * Real.sqrt n * Real.log n * Real.log (Real.log n) := by positivity
  have hle : hornerSepDist n ≤ ⌊C * Real.sqrt n * Real.log n * Real.log (Real.log n)⌋₊ :=
    hornerSepDist_le fun s t hs ht hne ↦ hbound n hn s t hs ht hne
  have hbound_n := (Nat.cast_le.mpr hle).trans (Nat.floor_le hR_nonneg)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  simpa only [mul_assoc] using hbound_n

/-- Cyclotomic upper bound $D_\forall(\alpha, n) \in O(\sqrt{n} \ln n \ln \ln n)$ over every
alphabet `α` ([Tran2023], §3.3, Theorem 3, p. 251). -/
theorem maxForallSepDist_isBigO (α : Type*) :
    (fun n : ℕ ↦ (maxForallSepDist α n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ Real.sqrt (n : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have hle : (fun n : ℕ ↦ (maxForallSepDist α n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (hornerSepDist n : ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards with n
    rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast maxForallSepDist_le_hornerSepDist α n
  exact hle.trans hornerSepDist_isBigO

end UpperBounds

end Cslib.Automata
