/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, Mathlib/Combinatorics/)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.VanDerWaerden
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import CslibFrontier.Foundations.Data.Matrix.Permanent
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gurvits's degree-refined capacity bound and Schrijver's regular bipartite permanent bound

Building on the real-stable polynomial capacity engine
`Cslib.ForMathlib.MvPolynomial.IsRealStable`,
`MvPolynomial.capacity`, `MvPolynomial.isRealStable_coeff_one_finSuccEquiv`, and
`MvPolynomial.capacity_step_of_degree_le` in
`CslibFrontier.Foundations.Combinatorics.VanDerWaerden`, this file develops:

1. **Hurwitz-stability (`IsHStable`) and Gurvits's degree factor (`gurvitsFactor`):**
   For homogeneous polynomials, Hurwitz-stability on `{Re > 0}` coincides with nonzero
   real-stability on `{Im > 0}` (`isHStable_iff_isRealStable_of_isHomogeneous`), immediately
   yielding preservation under `sliceDeriv` (`sliceDeriv_isHStable`), Gurvits's single-variable
   degree-`D` capacity drop (`gurvits_step`), and Gurvits's master inequality
   `p.capacity * ∏ i, gurvitsFactor (min (D i) (n - i)) ≤ p.coeff (1, …, 1)`
   (`gurvits_capacity_lower_bound`) [Gurvits2008], [LaurentSchrijver2010].
2. **Schrijver's permanent and bipartite matching lower bounds:**
   Applying `gurvits_capacity_lower_bound` to `Matrix.rowLinearProd A = ∏ i, ∑ j, A i j * X j`
   (reused from `VanDerWaerden`) with column-support degree bounds yields [Schrijver, *Counting
   1-factors in regular bipartite graphs*][Schrijver1998] for `k`-regular nonnegative integer
   matrices (`Matrix.gurvits_regular_permanent_lower_bound`,
   `Matrix.schrijver_permanent_lower_bound`) and `k`-regular bipartite graphs
   (`Equiv.schrijver_card_filter_forall_rel_ge`).

## Main definitions

* `Cslib.VanDerWaerden.IsNonnegPoly`: coefficientwise nonnegativity of a real multivariate
  polynomial.
* `Cslib.VanDerWaerden.IsHStable`: Hurwitz-stability (no zeros with all coordinates in `{Re > 0}`).
* `Cslib.VanDerWaerden.gurvitsFactor`: Gurvits's degree factor `((d - 1) / d) ^ (d - 1)`.

## Main results

* `Cslib.VanDerWaerden.isHStable_iff_isRealStable_of_isHomogeneous`: equivalence between
  `IsHStable` and nonzero `Cslib.ForMathlib.MvPolynomial.IsRealStable` for homogeneous polynomials.
* `Cslib.VanDerWaerden.sliceDeriv_isHStable`: stability preservation under `∂_{x₀}|_{x₀ = 0}`.
* `Cslib.VanDerWaerden.gurvits_step`: single-variable degree-`D` capacity drop inequality.
* `Cslib.VanDerWaerden.gurvits_capacity_lower_bound`: Gurvits's master lower bound on the
  multilinear coefficient of a homogeneous H-stable polynomial.
* `Matrix.gurvits_regular_permanent_lower_bound`, `Matrix.schrijver_permanent_lower_bound`:
  **Schrijver's theorem** for `k`-regular nonnegative integer matrices.
* `Equiv.schrijver_card_filter_forall_rel_ge`: **Schrijver's theorem** for perfect matchings of
  `k`-regular bipartite graphs.

## References

* [L. Gurvits, *Van der Waerden/Schrijver-Valiant like conjectures and stable (aka hyperbolic)
  homogeneous polynomials: one theorem for all*][Gurvits2008]
* [M. Laurent and A. Schrijver, *On Leonid Gurvits's proof for permanents*][LaurentSchrijver2010]
* [A. Schrijver, *Counting 1-factors in regular bipartite graphs*][Schrijver1998]
-/

public section

open Finset MvPolynomial
open scoped Polynomial

namespace Cslib.VanDerWaerden

/-! ### Core definitions: nonnegativity, H-stability, and Gurvits's factor -/

/-- A real multivariate polynomial has nonnegative coefficients. -/
@[expose]
def IsNonnegPoly {σ : Type*} (p : MvPolynomial σ ℝ) : Prop :=
  ∀ d : σ →₀ ℕ, 0 ≤ p.coeff d

/-- A real polynomial in `n` variables is *H-stable* (Hurwitz-stable) if it has no zero whose
complex coordinates all have strictly positive real part. -/
@[expose]
def IsHStable {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ z : Fin n → ℂ, (∀ i, 0 < (z i).re) → MvPolynomial.aeval z p ≠ 0

/-- Gurvits's degree-`d` capacity drop factor `((d - 1) / d) ^ (d - 1)` (and `1` for `d ≤ 1`). -/
@[expose]
noncomputable def gurvitsFactor (d : ℕ) : ℝ :=
  if d ≤ 1 then 1 else ((d - 1 : ℝ) / (d : ℝ)) ^ (d - 1)

private theorem allOnes_cons (n : ℕ) :
    (Finsupp.equivFunOnFinite.symm (fun _ : Fin n => (1 : ℕ))).cons 1 =
      Finsupp.equivFunOnFinite.symm (fun _ : Fin (n + 1) => (1 : ℕ)) := by
  ext i
  refine Fin.cases rfl (fun _ => rfl) i

private theorem weight_one_eq_sum {n : ℕ} (m : Fin n →₀ ℕ) :
    Finsupp.weight (1 : Fin n → ℕ) m = ∑ i : Fin n, m i := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp only [Pi.one_apply, smul_eq_mul, mul_one]

/-! ### Elementary properties of `gurvitsFactor` -/

theorem gurvitsFactor_zero : gurvitsFactor 0 = 1 := by
  simp only [gurvitsFactor, Nat.zero_le, ↓reduceIte]

theorem gurvitsFactor_one : gurvitsFactor 1 = 1 := by
  simp only [gurvitsFactor, le_refl, ↓reduceIte]

theorem gurvitsFactor_succ (m : ℕ) :
    gurvitsFactor (m + 1) = ((m : ℝ) / (m + 1 : ℝ)) ^ m := by
  cases m with
  | zero => simp only [Nat.zero_add, gurvitsFactor_one, Nat.cast_zero, zero_div, pow_zero]
  | succ m =>
    unfold gurvitsFactor
    rw [ite_eq_right (show ¬ (m + 1 + 1 ≤ 1) by omega)]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

theorem gurvitsFactor_pos (d : ℕ) : 0 < gurvitsFactor d := by
  unfold gurvitsFactor
  split_ifs with h
  · exact zero_lt_one
  · have hd : (1 : ℝ) < d := Nat.one_lt_cast.2 (by omega)
    positivity

/-- For `k ≥ 2`, `k * gurvitsFactor k = (k - 1) ^ (k - 1) / k ^ (k - 2)`. -/
theorem mul_gurvitsFactor_eq {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) * gurvitsFactor k = ((k - 1 : ℝ) ^ (k - 1)) / (k : ℝ) ^ (k - 2) := by
  have hgf : gurvitsFactor k = ((k - 1 : ℝ) / (k : ℝ)) ^ (k - 1) := by
    unfold gurvitsFactor
    rw [ite_eq_right (show ¬ k ≤ 1 by omega)]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hexp : k - 1 = (k - 2) + 1 := by omega
  rw [hgf, div_pow, hexp, pow_succ (k : ℝ) (k - 2)]
  field_simp

private theorem gurvitsFactor_succ_le (m : ℕ) :
    gurvitsFactor (m + 2) ≤ gurvitsFactor (m + 1) := by
  cases m with
  | zero =>
    rw [gurvitsFactor_succ 1, gurvitsFactor_one]
    norm_num
  | succ m =>
    rw [gurvitsFactor_succ (m + 2), gurvitsFactor_succ (m + 1)]
    set a : ℝ := ((m + 1 : ℕ) : ℝ)
    have ha : (0 : ℝ) < a := by positivity
    have h1 : ((m + 2 : ℕ) : ℝ) = a + 1 := by
      push_cast [a]
      ring
    have h2 : ((m + 2 : ℕ) : ℝ) + 1 = a + 2 := by
      push_cast [a]
      ring
    have h3 : ((m + 1 : ℕ) : ℝ) + 1 = a + 1 := by
      push_cast [a]
      ring
    rw [h2, h1, h3]
    have hge2 : (-2 : ℝ) ≤ -1 / (a + 1) ^ 2 := by
      have hsq : (1 : ℝ) ≤ (a + 1) ^ 2 := by nlinarith
      have hdiv : 1 / (a + 1) ^ 2 ≤ 1 := (div_le_one (by positivity)).2 hsq
      rw [neg_div]
      linarith
    have hbern : 1 + (m + 2 : ℝ) * (-1 / (a + 1) ^ 2) ≤ (1 + -1 / (a + 1) ^ 2) ^ (m + 2) := by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using one_add_mul_le_pow hge2 (m + 2)
    have hbase : 1 + -1 / (a + 1) ^ 2 = a * (a + 2) / (a + 1) ^ 2 := by
      field_simp
      ring
    have hlhs : 1 + (m + 2 : ℝ) * (-1 / (a + 1) ^ 2) = a / (a + 1) := by
      have hm2 : (m + 2 : ℝ) = a + 1 := by
        push_cast [a]
        ring
      rw [hm2]
      field_simp
      ring
    rw [hbase, hlhs] at hbern
    have hpow : (a * (a + 2) / (a + 1) ^ 2) ^ (m + 2) =
        (a ^ (m + 2) * (a + 2) ^ (m + 2)) / ((a + 1) ^ (m + 2) * (a + 1) ^ (m + 2)) := by
      rw [div_pow, mul_pow, pow_right_comm, sq]
    rw [hpow, le_div_iff₀ (by positivity)] at hbern
    rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : a * ((a + 1) ^ (m + 2) * (a + 1) ^ (m + 2)) ≤
        (a + 1) * (a ^ (m + 2) * (a + 2) ^ (m + 2)) := by
      have hmul' := mul_le_mul_of_nonneg_left hbern (show (0 : ℝ) ≤ a + 1 by positivity)
      have hcancel : (a + 1) * (a / (a + 1) * ((a + 1) ^ (m + 2) * (a + 1) ^ (m + 2))) =
          a * ((a + 1) ^ (m + 2) * (a + 1) ^ (m + 2)) := by field_simp
      linarith
    have hfactor : a * ((a + 1) ^ (m + 2) * (a + 1) ^ (m + 2)) =
        (a * (a + 1)) * ((a + 1) ^ (m + 2) * (a + 1) ^ (m + 1)) := by
      rw [pow_succ (a + 1) (m + 1)]
      ring
    have hfactor2 : (a + 1) * (a ^ (m + 2) * (a + 2) ^ (m + 2)) =
        (a * (a + 1)) * (a ^ (m + 1) * (a + 2) ^ (m + 2)) := by
      rw [pow_succ a (m + 1)]
      ring
    rw [hfactor, hfactor2] at hmul
    exact le_of_mul_le_mul_left hmul (by positivity)

/-- `gurvitsFactor` is antitone on `ℕ`. -/
theorem gurvitsFactor_anti {a b : ℕ} (hab : a ≤ b) :
    gurvitsFactor b ≤ gurvitsFactor a := by
  induction hab with
  | refl => exact le_refl _
  | @step m hle ih =>
    cases m with
    | zero =>
      rw [gurvitsFactor_one]
      rwa [gurvitsFactor_zero] at ih
    | succ m => exact (gurvitsFactor_succ_le m).trans ih

/-- Telescoping product of `gurvitsFactor (k + 1)` over `k < n` equals `n! / n^n`. -/
theorem prod_gurvitsFactor_eq_factorial_div_pow (n : ℕ) :
    ∏ i : Fin n, gurvitsFactor (i.val + 1) = (n.factorial : ℝ) / (n : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    have hcast : ∀ i : Fin n, (i.castSucc).val = i.val := fun _ => rfl
    simp_rw [hcast, ih, Fin.val_last, gurvitsFactor_succ]
    cases n with
    | zero => simp
    | succ n =>
      have hfac : ((n + 1 + 1).factorial : ℝ) =
          ((n + 1 + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      rw [hfac, div_pow, pow_succ ((n + 1 + 1 : ℕ) : ℝ) (n + 1)]
      push_cast
      field_simp

/-! ### Bridge between `IsHStable` and `Cslib.ForMathlib.MvPolynomial.IsRealStable` -/

private theorem isNonnegPoly_coeff_finSuccEquiv {n : ℕ} {p : MvPolynomial (Fin (n + 1)) ℝ}
    (hp : IsNonnegPoly p) (k : ℕ) :
    IsNonnegPoly ((MvPolynomial.finSuccEquiv ℝ n p).coeff k) := fun d => by
  rw [MvPolynomial.finSuccEquiv_coeff_coeff]
  exact hp (d.cons k)

private theorem isHomogeneous_coeff_finSuccEquiv {n d : ℕ} {p : MvPolynomial (Fin (n + 1)) ℝ}
    (hdeg : p.IsHomogeneous d) (k : ℕ) :
    ((MvPolynomial.finSuccEquiv ℝ n p).coeff k).IsHomogeneous (d - k) := by
  intro m hm
  rw [MvPolynomial.finSuccEquiv_coeff_coeff] at hm
  have hsum : Finsupp.weight (1 : Fin (n + 1) → ℕ) (m.cons k) = d := hdeg hm
  rw [weight_one_eq_sum, Fin.sum_univ_succ] at hsum
  simp only [Finsupp.cons_zero, Finsupp.cons_succ] at hsum
  rw [weight_one_eq_sum]
  omega

private theorem aeval_smul_of_isHomogeneous {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hdeg : p.IsHomogeneous d) (c : ℂ) (z : Fin n → ℂ) :
    MvPolynomial.aeval (fun i => c * z i) p = c ^ d * MvPolynomial.aeval z p := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmdeg : ∑ i : Fin n, m i = d := by
    rw [← weight_one_eq_sum]
    exact hdeg (MvPolynomial.mem_support_iff.1 hm)
  have hprod : ∏ i : Fin n, (c * z i) ^ m i = c ^ d * ∏ i : Fin n, (z i) ^ m i := by
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hmdeg]
  rw [hprod]
  ring

/-- For a homogeneous polynomial `p`, Hurwitz-stability on `{Re > 0}` is equivalent to being
nonzero and real-stable on `{Im > 0}` (via the `90°` rotation `z ↦ ±i z`). -/
theorem isHStable_iff_isRealStable_of_isHomogeneous {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hdeg : p.IsHomogeneous d) :
    IsHStable p ↔ p ≠ 0 ∧ Cslib.ForMathlib.MvPolynomial.IsRealStable p := by
  constructor
  · intro hp
    refine ⟨fun h0 => hp (fun _ => 1) (fun _ => by simp) (by simp [h0]), Or.inr fun w hw => ?_⟩
    have hre : ∀ i, 0 < (-Complex.I * w i).re := fun i => by simp [hw i]
    have hne := hp (fun i => -Complex.I * w i) hre
    rw [aeval_smul_of_isHomogeneous hdeg] at hne
    exact right_ne_zero_of_mul hne
  · rintro ⟨hp0, rfl | hrs⟩
    · exact absurd rfl hp0
    · intro z hz
      have him : ∀ i, 0 < (Complex.I * z i).im := fun i => by simp [hz i]
      have hne := hrs (fun i => Complex.I * z i) him
      rw [aeval_smul_of_isHomogeneous hdeg] at hne
      exact right_ne_zero_of_mul hne

/-- **Stability preservation under `p ↦ (∂_{x₀} p)|_{x₀ = 0}`:**
If `p : MvPolynomial (Fin (n + 1)) ℝ` is homogeneous, H-stable, and has nonnegative coefficients,
and its `x₀¹`-slice `(finSuccEquiv ℝ n p).coeff 1` is nonzero, then that slice is H-stable. -/
theorem sliceDeriv_isHStable {n d : ℕ} {p : MvPolynomial (Fin (n + 1)) ℝ}
    (hdeg : p.IsHomogeneous d) (hp_nn : IsNonnegPoly p) (hp : IsHStable p)
    (hq_ne : (MvPolynomial.finSuccEquiv ℝ n p).coeff 1 ≠ 0) :
    IsHStable ((MvPolynomial.finSuccEquiv ℝ n p).coeff 1) :=
  (isHStable_iff_isRealStable_of_isHomogeneous (isHomogeneous_coeff_finSuccEquiv hdeg 1)).2
    ⟨hq_ne, MvPolynomial.isRealStable_coeff_one_finSuccEquiv
      ((isHStable_iff_isRealStable_of_isHomogeneous hdeg).1 hp).2 hp_nn⟩

/-- **Gurvits's single-variable capacity drop inequality:**
For a homogeneous degree-`d` H-stable polynomial `p` with nonnegative coefficients and
`x₀`-degree at most `D`, differentiating in `x₀` and evaluating at `x₀ = 0` drops capacity by at
most the factor `gurvitsFactor D`. -/
theorem gurvits_step {n d D : ℕ} {p : MvPolynomial (Fin (n + 1)) ℝ}
    (hdeg : p.IsHomogeneous d) (hp_nn : IsNonnegPoly p) (hp : IsHStable p)
    (hD : ∀ m, p.coeff m ≠ 0 → m 0 ≤ D) :
    gurvitsFactor D * p.capacity ≤
      ((MvPolynomial.finSuccEquiv ℝ n p).coeff 1).capacity := by
  have hrs : Cslib.ForMathlib.MvPolynomial.IsRealStable p :=
    ((isHStable_iff_isRealStable_of_isHomogeneous hdeg).1 hp).2
  rcases Nat.eq_zero_or_pos D with rfl | hD_pos
  · have hstep := MvPolynomial.capacity_step_of_degree_le hrs hp_nn (D := 1) le_rfl
      (fun m hm => (hD m hm).trans (Nat.zero_le 1))
    simpa only [gurvitsFactor_zero, Nat.sub_self, pow_zero] using hstep
  · have hstep := MvPolynomial.capacity_step_of_degree_le hrs hp_nn hD_pos hD
    have hfac : (((D - 1 : ℕ) : ℝ) / (D : ℝ)) ^ (D - 1) = gurvitsFactor D := by
      unfold gurvitsFactor
      split_ifs with h
      · have hD1 : D = 1 := by omega
        subst hD1; simp
      · rw [Nat.cast_sub hD_pos, Nat.cast_one]
    rwa [hfac] at hstep

/-- **Gurvits's Master Theorem ("One Theorem for All") [Gurvits2008]:**
For every homogeneous degree-`n` H-stable polynomial `p : MvPolynomial (Fin n) ℝ` with nonnegative
coefficients and per-variable degree bounds `D : Fin n → ℕ`, the multilinear coefficient of
`x₀ ⋯ x_{n-1}` satisfies
`p.capacity * ∏ i, gurvitsFactor (min (D i) (n - i)) ≤ p.coeff (1, …, 1)`. -/
theorem gurvits_capacity_lower_bound :
    ∀ {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (D : Fin n → ℕ),
      p.IsHomogeneous n → IsNonnegPoly p → IsHStable p →
      (∀ i d, p.coeff d ≠ 0 → d i ≤ D i) →
      p.capacity * ∏ i : Fin n, gurvitsFactor (min (D i) (n - i.val)) ≤
        p.coeff (Finsupp.equivFunOnFinite.symm fun _ => 1)
  | 0, p, _, _, hp_nn, _, _ => by
    rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    have h0 : p.capacity ≤ MvPolynomial.eval Fin.elim0 p := by
      simpa only [Finset.univ_eq_empty, Finset.prod_empty, div_one] using
        MvPolynomial.capacity_le_div_prod hp_nn (x := Fin.elim0) (fun i => i.elim0)
    have heval : MvPolynomial.eval Fin.elim0 p =
        p.coeff (Finsupp.equivFunOnFinite.symm fun _ => 1) := by
      rw [MvPolynomial.eval_eq']
      have hall0 : (Finsupp.equivFunOnFinite.symm fun _ : Fin 0 => (1 : ℕ)) = 0 := by
        ext i; exact i.elim0
      by_cases hne : p = 0
      · simp [hne]
      · have hsub : p.support ⊆ {0} := fun d _ => Finset.mem_singleton.2 (by ext i; exact i.elim0)
        rw [Finset.sum_subset hsub (fun d _ hd => by
          simp only [MvPolynomial.notMem_support_iff.1 hd, zero_mul])]
        simp only [Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty, mul_one, hall0]
    exact heval ▸ h0
  | n + 1, p, D, hdeg, hp_nn, hp, hD => by
    by_cases hcap0 : p.capacity = 0
    · rw [hcap0, zero_mul]
      exact hp_nn _
    have hcap_pos : 0 < p.capacity :=
      lt_of_le_of_ne (MvPolynomial.capacity_nonneg hp_nn) (Ne.symm hcap0)
    set q : MvPolynomial (Fin n) ℝ := (MvPolynomial.finSuccEquiv ℝ n p).coeff 1
    have hD0 : ∀ d, p.coeff d ≠ 0 → d 0 ≤ min (D 0) (n + 1) := fun d hd =>
      le_min (hD 0 d hd) <|
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)).trans_eq
          (by rw [← weight_one_eq_sum]; exact hdeg hd)
    have hstep := gurvits_step hdeg hp_nn hp hD0
    have hq_cap_pos : 0 < q.capacity :=
      lt_of_lt_of_le (mul_pos (gurvitsFactor_pos _) hcap_pos) hstep
    have hq_ne : q ≠ 0 := by
      intro hq0
      have h := MvPolynomial.capacity_le_div_prod (isNonnegPoly_coeff_finSuccEquiv hp_nn 1)
        (x := fun _ => (1 : ℝ)) (fun _ => zero_lt_one)
      rw [show ((MvPolynomial.finSuccEquiv ℝ n p).coeff 1) = q from rfl, hq0, map_zero,
        Finset.prod_const_one, div_one] at h
      rw [hq0] at hq_cap_pos
      linarith
    have hq_hom : q.IsHomogeneous n := by
      simpa only [Nat.add_sub_cancel] using isHomogeneous_coeff_finSuccEquiv hdeg 1
    have hq_nn : IsNonnegPoly q := isNonnegPoly_coeff_finSuccEquiv hp_nn 1
    have hq_stable : IsHStable q := sliceDeriv_isHStable hdeg hp_nn hp hq_ne
    have hq_D : ∀ i d, q.coeff d ≠ 0 → d i ≤ D i.succ := fun i d hd => by
      rw [MvPolynomial.finSuccEquiv_coeff_coeff] at hd
      simpa only [Finsupp.cons_succ] using hD i.succ (d.cons 1) hd
    have hih := gurvits_capacity_lower_bound q (fun i => D i.succ) hq_hom hq_nn hq_stable hq_D
    have hcoeff : q.coeff (Finsupp.equivFunOnFinite.symm fun _ => 1) =
        p.coeff (Finsupp.equivFunOnFinite.symm fun _ => 1) := by
      rw [MvPolynomial.finSuccEquiv_coeff_coeff, allOnes_cons]
    rw [hcoeff] at hih
    rw [Fin.prod_univ_succ, Fin.val_zero, Nat.sub_zero]
    have hprod_pos : 0 ≤ ∏ i : Fin n, gurvitsFactor (min (D i.succ) (n - i.val)) :=
      Finset.prod_nonneg fun _ _ => (gurvitsFactor_pos _).le
    have hsub_eq : ∀ i : Fin n, n + 1 - i.succ.val = n - i.val := fun i => by
      simp only [Fin.val_succ]; omega
    simp_rw [hsub_eq]
    calc p.capacity * (gurvitsFactor (min (D 0) (n + 1)) *
            ∏ i : Fin n, gurvitsFactor (min (D i.succ) (n - i.val)))
        = (gurvitsFactor (min (D 0) (n + 1)) * p.capacity) *
            ∏ i : Fin n, gurvitsFactor (min (D i.succ) (n - i.val)) := by ring
      _ ≤ q.capacity *
            ∏ i : Fin n, gurvitsFactor (min (D i.succ) (n - i.val)) :=
          mul_le_mul_of_nonneg_right hstep hprod_pos
      _ ≤ p.coeff (Finsupp.equivFunOnFinite.symm fun _ => 1) := hih

/-! ### Additional properties of `Matrix.rowLinearProd` -/

private theorem rowLinearProd_expand {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.rowLinearProd A =
      ∑ f : Fin n → Fin n,
        MvPolynomial.monomial (∑ i : Fin n, Finsupp.single (f i) 1) (∏ i : Fin n, A i (f i)) := by
  unfold Matrix.rowLinearProd
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.prod_mul_distrib, ← map_prod]
  have hX : ∏ i : Fin n, (MvPolynomial.X (f i) : MvPolynomial (Fin n) ℝ) =
      MvPolynomial.monomial (∑ i : Fin n, Finsupp.single (f i) 1) 1 :=
    (MvPolynomial.monomial_sum_one Finset.univ (fun i => Finsupp.single (f i) 1)).symm
  rw [hX, MvPolynomial.C_mul_monomial, mul_one]

/-- `Matrix.rowLinearProd A` is Hurwitz-stable when `A` is entrywise nonnegative with strictly
positive row sums. -/
theorem rowLinearProd_isHStable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, 0 < ∑ j, A i j) :
    IsHStable (Matrix.rowLinearProd A) := by
  intro z hz
  unfold Matrix.rowLinearProd
  rw [map_prod]
  refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
  rw [map_sum]
  intro hzero
  have hre0 : (∑ j : Fin n, (A i j : ℂ) * z j).re = 0 := by
    simp only [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X] at hzero
    have h0 : ∑ j : Fin n, (A i j : ℂ) * z j = 0 := hzero
    rw [h0, Complex.zero_re]
  have hre_sum : (∑ j : Fin n, (A i j : ℂ) * z j).re = ∑ j : Fin n, A i j * (z j).re := by
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
  rw [hre_sum] at hre0
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hrow i).ne'
  have hj₀_pos : 0 < A i j₀ := lt_of_le_of_ne (hA i j₀) hj₀.symm
  have hsum_pos : 0 < ∑ j : Fin n, A i j * (z j).re :=
    Finset.sum_pos' (fun j _ => mul_nonneg (hA i j) (hz j).le)
      ⟨j₀, Finset.mem_univ j₀, mul_pos hj₀_pos (hz j₀)⟩
  linarith

/-- Column-support degree bound for `Matrix.rowLinearProd A`. -/
theorem rowLinearProd_degree_le_card_col_support {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (j : Fin n) {d : Fin n →₀ ℕ} (hd : (Matrix.rowLinearProd A).coeff d ≠ 0) :
    d j ≤ (Finset.univ.filter fun i : Fin n => A i j ≠ 0).card := by
  classical
  rw [rowLinearProd_expand, MvPolynomial.coeff_sum] at hd
  obtain ⟨f, _, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  rw [MvPolynomial.coeff_monomial] at hf
  split_ifs at hf with hfd
  · have hprod_ne : ∀ i : Fin n, A i (f i) ≠ 0 := fun i hi =>
      hf (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    have hdj : d j = (Finset.univ.filter fun i : Fin n => f i = j).card := by
      have h := congrArg (fun g : Fin n →₀ ℕ => g j) hfd
      rw [sum_apply] at h
      rw [Finset.card_filter]
      exact h.trans (Finset.sum_congr rfl fun i _ => by
        rw [Finsupp.single_apply]; exact if_congr eq_comm rfl rfl)
    rw [hdj]
    refine Finset.card_le_card fun i hi => ?_
    exact Finset.mem_filter.2 ⟨Finset.mem_univ i, (Finset.mem_filter.1 hi).2 ▸ hprod_ne i⟩
  · exact absurd rfl hf

end Cslib.VanDerWaerden

/-! ### Schrijver permanent and bipartite matching lower bounds on `Matrix` and `Equiv` -/

namespace Matrix

open Cslib.VanDerWaerden

/-- **Gurvits–Schrijver sharper lower bound** [Gurvits2008] for a nonnegative integer `n × n`
matrix with constant row and column sums `k ≥ 1`. -/
theorem gurvits_regular_permanent_lower_bound {n k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin n) (Fin n) ℕ} (hrow : ∀ i, ∑ j, A i j = k) (hcol : ∀ j, ∑ i, A i j = k) :
    (k : ℝ) ^ n * ∏ i : Fin n, gurvitsFactor (min k (n - i.val)) ≤ (A.permanent : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  set B : Matrix (Fin n) (Fin n) ℝ := (1 / (k : ℝ)) • A.map (Nat.cast : ℕ → ℝ)
  have hB_ds : B ∈ doublyStochastic ℝ (Fin n) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j => by
        simp only [B, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
        positivity,
      fun i => ?_, fun j => ?_⟩
    · simp only [B, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ← Finset.mul_sum,
        ← Nat.cast_sum, hrow i]
      field_simp
    · simp only [B, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ← Finset.mul_sum,
        ← Nat.cast_sum, hcol j]
      field_simp
  have hB_deg : ∀ j d, (Matrix.rowLinearProd B).coeff d ≠ 0 → d j ≤ k := fun j d hd => by
    refine (rowLinearProd_degree_le_card_col_support B j hd).trans ?_
    calc (Finset.univ.filter fun i : Fin n => B i j ≠ 0).card
        = ∑ _i ∈ Finset.univ.filter (fun i : Fin n => B i j ≠ 0), 1 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => B i j ≠ 0), A i j :=
          Finset.sum_le_sum fun i hi => by
            have hne : B i j ≠ 0 := (Finset.mem_filter.1 hi).2
            have hAne : A i j ≠ 0 := fun h0 => hne (by
              simp only [B, Matrix.smul_apply, Matrix.map_apply, h0, Nat.cast_zero, smul_eq_mul,
                mul_zero])
            omega
      _ ≤ ∑ i : Fin n, A i j := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = k := hcol j
  have hnn : IsNonnegPoly (Matrix.rowLinearProd B) :=
    Matrix.rowLinearProd_coeff_nonneg (A := B) (fun i j => nonneg_of_mem_doublyStochastic hB_ds)
  have hst := rowLinearProd_isHStable (A := B) (fun i j => nonneg_of_mem_doublyStochastic hB_ds)
    (fun i => by rw [sum_row_of_mem_doublyStochastic hB_ds i]; exact zero_lt_one)
  have hcap := Matrix.one_le_capacity_rowLinearProd hB_ds
  have hmaster := gurvits_capacity_lower_bound (Matrix.rowLinearProd B) (fun _ => k)
    (Matrix.rowLinearProd_isHomogeneous B) hnn hst hB_deg
  rw [Matrix.rowLinearProd_coeff_ones] at hmaster
  have hperm_B : B.permanent = (1 / (k : ℝ)) ^ n * (A.permanent : ℝ) := by
    have hmap : (A.map (Nat.cast : ℕ → ℝ)).permanent = (A.permanent : ℝ) := by
      unfold Matrix.permanent
      simp only [Matrix.map_apply, Nat.cast_sum, Nat.cast_prod]
    simp only [B, Matrix.permanent_smul, Fintype.card_fin, hmap]
  rw [hperm_B] at hmaster
  have hprod_nn : 0 ≤ ∏ i : Fin n, gurvitsFactor (min k (n - i.val)) :=
    Finset.prod_nonneg fun _ _ => (gurvitsFactor_pos _).le
  have hle_B : ∏ i : Fin n, gurvitsFactor (min k (n - i.val)) ≤
      (1 / (k : ℝ)) ^ n * (A.permanent : ℝ) := by
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right hcap hprod_nn).trans hmaster
  have hmul := mul_le_mul_of_nonneg_left hle_B (show (0 : ℝ) ≤ (k : ℝ) ^ n by positivity)
  have hcancel : (k : ℝ) ^ n * ((1 / (k : ℝ)) ^ n * (A.permanent : ℝ)) = (A.permanent : ℝ) := by
    rw [one_div, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hk_pos.ne'), one_mul]
  rwa [hcancel] at hmul

/-- **Schrijver's permanent lower bound [Schrijver1998]:**
For any `n × n` nonnegative integer matrix with all row and column sums equal to `k ≥ 2`,
`(((k - 1 : ℝ) ^ (k - 1)) / (k : ℝ) ^ (k - 2)) ^ n ≤ (A.permanent : ℝ)`. -/
theorem schrijver_permanent_lower_bound {n k : ℕ} (hk : 2 ≤ k)
    {A : Matrix (Fin n) (Fin n) ℕ} (hrow : ∀ i, ∑ j, A i j = k) (hcol : ∀ j, ∑ i, A i j = k) :
    (((k - 1 : ℝ) ^ (k - 1)) / (k : ℝ) ^ (k - 2)) ^ n ≤ (A.permanent : ℝ) := by
  have hgurv := gurvits_regular_permanent_lower_bound (show 1 ≤ k by omega) hrow hcol
  have hprod : (gurvitsFactor k) ^ n ≤ ∏ i : Fin n, gurvitsFactor (min k (n - i.val)) := by
    calc (gurvitsFactor k) ^ n
        = ∏ _i : Fin n, gurvitsFactor k := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ i : Fin n, gurvitsFactor (min k (n - i.val)) :=
          Finset.prod_le_prod₀ (fun _ _ => (gurvitsFactor_pos k).le)
            fun i _ => gurvitsFactor_anti (min_le_left k _)
  rw [← mul_gurvitsFactor_eq hk, mul_pow]
  exact (mul_le_mul_of_nonneg_left hprod (by positivity)).trans hgurv

end Matrix

namespace Equiv

private theorem card_filter_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (P : κ → Prop) [DecidablePred P] [DecidablePred fun i => P (e i)] :
    (Finset.univ.filter fun i : ι => P (e i)).card = (Finset.univ.filter P).card :=
  Finset.card_bij (fun i _ => e i)
    (fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩)
    (fun _ _ _ _ h => e.injective h)
    (fun b hb => ⟨e.symm b, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      simpa only [Equiv.apply_symm_apply] using (Finset.mem_filter.1 hb).2⟩,
      Equiv.apply_symm_apply e b⟩)

/-- **Schrijver's theorem for `k`-regular bipartite graphs [Schrijver1998]:**
Every `k`-regular bipartite graph (`2 ≤ k`) on finite parts `α`, `β` (necessarily of equal size
`n = Fintype.card α`) has at least `(((k - 1 : ℝ) ^ (k - 1)) / (k : ℝ) ^ (k - 2)) ^ n` perfect
matchings. -/
theorem schrijver_card_filter_forall_rel_ge {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (R : α → β → Prop) [DecidableRel R]
    {k : ℕ} (hk : 2 ≤ k)
    (hleft : ∀ a : α, #{b : β | R a b} = k) (hright : ∀ b : β, #{a : α | R a b} = k) :
    (((k - 1 : ℝ) ^ (k - 1)) / (k : ℝ) ^ (k - 2)) ^ Fintype.card α ≤
      (#{e : α ≃ β | ∀ a, R a (e a)} : ℝ) := by
  have hcard : Fintype.card α = Fintype.card β := by
    have hmul : Fintype.card α * k = Fintype.card β * k := by
      calc Fintype.card α * k
          = ∑ a : α, #{b : β | R a b} := by
            simp only [hleft, Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ = ∑ a : α, ∑ b : β, if R a b then 1 else 0 := by
            simp only [Finset.sum_boole, Nat.cast_id]
        _ = ∑ b : β, ∑ a : α, if R a b then 1 else 0 := Finset.sum_comm
        _ = ∑ b : β, #{a : α | R a b} := by
            simp only [Finset.sum_boole, Nat.cast_id]
        _ = Fintype.card β * k := by
            simp only [hright, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact Nat.eq_of_mul_eq_mul_right (by omega) hmul
  set n := Fintype.card α
  let eα : Fin n ≃ α := (Fintype.equivFin α).symm
  let eβ : Fin n ≃ β := (Fintype.equivFinOfCardEq hcard.symm).symm
  let A : Matrix (Fin n) (Fin n) ℕ := Matrix.of fun i j => if R (eα i) (eβ j) then 1 else 0
  have hle1 : ∀ i j, A i j ≤ 1 := fun i j => by
    simp only [A, Matrix.of_apply]; split_ifs <;> omega
  have hrow : ∀ i : Fin n, ∑ j : Fin n, A i j = k := fun i => by
    simp only [A, Matrix.of_apply, Finset.sum_boole, Nat.cast_id]
    exact (card_filter_comp_equiv eβ (fun b => R (eα i) b)).trans (hleft (eα i))
  have hcol : ∀ j : Fin n, ∑ i : Fin n, A i j = k := fun j => by
    simp only [A, Matrix.of_apply, Finset.sum_boole, Nat.cast_id]
    exact (card_filter_comp_equiv eα (fun a => R a (eβ j))).trans (hright (eβ j))
  have hperm_eq : A.permanent = #{e : α ≃ β | ∀ a, R a (e a)} := by
    rw [Matrix.permanent_eq_card_filter_of_le_one hle1]
    refine Finset.card_bij (fun σ _ => eα.symm.trans (σ.trans eβ)) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      intro a
      have := hσ (eα.symm a)
      simp only [A, Matrix.of_apply, Equiv.apply_symm_apply, ite_eq_left_iff,
        Nat.zero_ne_one, imp_false, not_not] at this
      simpa only [Equiv.trans_apply] using this
    · intro σ₁ _ σ₂ _ heq
      ext i
      have := congrArg (fun e : α ≃ β => eβ.symm (e (eα i))) heq
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at this
      exact congrArg Fin.val this
    · intro e he
      refine ⟨eα.trans (e.trans eβ.symm), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        intro i
        simp only [A, Matrix.of_apply, Equiv.trans_apply, Equiv.apply_symm_apply,
          ite_eq_left (he (eα i))]
      · ext a
        simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  have hsch := Matrix.schrijver_permanent_lower_bound (A := A) hk hrow hcol
  rwa [hperm_eq] at hsch

end Equiv
