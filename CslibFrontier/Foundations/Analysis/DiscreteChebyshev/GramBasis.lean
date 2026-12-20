/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Foundations.Analysis.DiscreteChebyshev.GridsAndRodrigues
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalized Discrete Chebyshev (Gram) Polynomials

Constructs the orthonormal discrete Chebyshev (Gram) basis `gramPoly n d` (`d < n`) on the
interior uniform grid `dinSet n`, proves its three-term recurrence, basis expansion, and exact
product and two-sided quantitative formulas for the leading Gram coefficient of monomials `X^k`.

## Main definitions

* `Cslib.DiscreteChebyshev.gramInner`:
  normalized discrete inner product `(1 / n) ∑_{x ∈ dinSet n} p(x) q(x)`.
* `Cslib.DiscreteChebyshev.gramPoly`:
  the `d`-th orthonormal discrete Chebyshev polynomial (`d < n`).
* `Cslib.DiscreteChebyshev.gramAlpha`:
  recurrence coefficient `α_i` for the three-term relation.
* `Cslib.DiscreteChebyshev.gramCoeff`:
  the `d`-th discrete Chebyshev expansion coefficient `gramInner n p (gramPoly n d)`.

## Main results

* `gramInner_gramPoly`: orthonormality `(φ_i, φ_j) = δ_{ij}` for `i, j < n`.
* `eq_sum_gramCoeff`: expansion of any polynomial of degree `≤ k < n` in `{φ_0, ..., φ_k}`.
* `gramPoly_recurrence`: three-term recurrence relation for `gramPoly`.
* `gramCoeff_X_pow_eq`, `gramCoeff_X_pow_bounds`: exact formula and two-sided bounds for the
  leading Gram coefficient of `X^k`.
-/

public section

namespace Cslib.DiscreteChebyshev

open Polynomial Finset
open scoped BigOperators

/-! ### Normalized Discrete Chebyshev (Gram) Basis on `dinSet n` -/

/-- The discrete inner product `(p, q) = (1 / n) ∑_{i : Fin n} p(dinPoint n i) q(dinPoint n i)`. -/
noncomputable def gramInner (n : ℕ) (p q : ℝ[X]) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, p.eval (dinPoint n i) * q.eval (dinPoint n i)

theorem gramInner_def (n : ℕ) (p q : ℝ[X]) :
    gramInner n p q =
      (1 / (n : ℝ)) * ∑ i : Fin n, p.eval (dinPoint n i) * q.eval (dinPoint n i) := by
  simp [gramInner]

theorem gramInner_zero_left (n : ℕ) (q : ℝ[X]) : gramInner n 0 q = 0 := by
  simp [gramInner]

theorem gramInner_symm (n : ℕ) (p q : ℝ[X]) : gramInner n p q = gramInner n q p := by
  simp only [gramInner, mul_comm (p.eval _)]

theorem gramInner_add_left (n : ℕ) (p₁ p₂ q : ℝ[X]) :
    gramInner n (p₁ + p₂) q = gramInner n p₁ q + gramInner n p₂ q := by
  simp only [gramInner, eval_add, add_mul, Finset.sum_add_distrib, mul_add]

theorem gramInner_smul_left (n : ℕ) (c : ℝ) (p q : ℝ[X]) :
    gramInner n (C c * p) q = c * gramInner n p q := by
  sum_ring [gramInner, eval_mul, eval_C]

/-- Normalization constant `‖R_d‖` for the `d`-th discrete Rodrigues polynomial. -/
noncomputable def gramNormFactor (n d : ℕ) : ℝ :=
  Real.sqrt (((n + d).factorial : ℝ) /
    ((2 * d + 1 : ℝ) * (n : ℝ) * ((n - d - 1).factorial : ℝ) * (d.factorial : ℝ) ^ 2))

private theorem sq_gramNormFactor (n d : ℕ) :
    (gramNormFactor n d) ^ 2 =
      ((n + d).factorial : ℝ) /
        ((2 * d + 1 : ℝ) * (n : ℝ) * ((n - d - 1).factorial : ℝ) * (d.factorial : ℝ) ^ 2) := by
  rw [gramNormFactor, Real.sq_sqrt (by positivity)]

theorem gramNormFactor_pos {n d : ℕ} (hn : 1 ≤ n) (_hd : d < n) : 0 < gramNormFactor n d := by
  have : (0 : ℝ) < n := Nat.cast_pos.2 hn
  unfold gramNormFactor
  positivity

/-- The `d`-th orthonormal discrete Chebyshev (Gram) polynomial `φ_d` for grid parameter `n`. -/
noncomputable def gramPoly (n d : ℕ) : ℝ[X] :=
  C (gramNormFactor n d)⁻¹ *
    (rodriguesJ n d).comp (C ((n : ℝ) / 2) * X + C (((n : ℝ) - 1) / 2))

theorem gramPoly_eval_dinPoint {n d : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (gramPoly n d).eval (dinPoint n i) =
      (gramNormFactor n d)⁻¹ * (rodriguesJ n d).eval (i : ℝ) := by
  simp only [gramPoly, eval_mul, eval_C, eval_comp, eval_add, eval_X, dinPoint_def]
  congr 2
  field_simp [Nat.cast_ne_zero.2 (by omega : n ≠ 0)]
  ring

/-- Orthonormality of the discrete Chebyshev polynomials: `(φ_i, φ_j) = δ_{ij}` for `i, j < n`. -/
theorem gramInner_gramPoly {n i j : ℕ} (hn : 1 ≤ n) (hi : i < n) (hj : j < n) :
    gramInner n (gramPoly n i) (gramPoly n j) = if i = j then 1 else 0 := by
  have hlt_zero {a b : ℕ} (hab : a < b) (_hb : b < n) :
      gramInner n (gramPoly n a) (gramPoly n b) = 0 := by
    have heval : ∑ k : Fin n,
          (gramPoly n a).eval (dinPoint n k) * (gramPoly n b).eval (dinPoint n k) =
        (gramNormFactor n a)⁻¹ * (gramNormFactor n b)⁻¹ *
          ∑ k ∈ range n, (rodriguesJ n a).eval (k : ℝ) * (rodriguesJ n b).eval (k : ℝ) := by
      rw [← Fin.sum_univ_eq_sum_range]
      sum_ring [gramPoly_eval_dinPoint hn]
    rw [gramInner, heval, sum_eval_mul_rodriguesJ_eq_zero hn
      (by rwa [(rodriguesJ_natDegree_and_leadingCoeff n a).1])]
    ring
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [ite_eq_right hij.ne, hlt_zero hij hj]
  · simp only [↓reduceIte, gramInner]
    have heval : ∑ k : Fin n,
          (gramPoly n i).eval (dinPoint n k) * (gramPoly n i).eval (dinPoint n k) =
        ((gramNormFactor n i)⁻¹) ^ 2 *
          ∑ k ∈ range n, ((rodriguesJ n i).eval (k : ℝ)) ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range]
      sum_ring [gramPoly_eval_dinPoint hn]
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
    rw [heval, sum_rodriguesJ_sq hn hi, inv_pow, sq_gramNormFactor]
    field_simp
  · rw [ite_eq_right hij.ne', gramInner_symm, hlt_zero hij hi]

theorem gramPoly_natDegree_and_leadingCoeff {n d : ℕ} (hn : 1 ≤ n) (hd : d < n) :
    (gramPoly n d).natDegree = d ∧
      (gramPoly n d).leadingCoeff =
        (gramNormFactor n d)⁻¹ * ((2 * d).factorial : ℝ) / ((d.factorial : ℝ) ^ 3) *
          ((n : ℝ) / 2) ^ d := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hlin_deg : (C ((n : ℝ) / 2) * X + C (((n : ℝ) - 1) / 2)).natDegree = 1 :=
    natDegree_linear (by positivity)
  obtain ⟨hdegR, hleadR⟩ := rodriguesJ_natDegree_and_leadingCoeff n d
  have hnorm_ne : (gramNormFactor n d)⁻¹ ≠ 0 := inv_ne_zero (gramNormFactor_pos hn hd).ne'
  refine ⟨?_, ?_⟩
  · rw [gramPoly, natDegree_C_mul hnorm_ne, natDegree_comp, hdegR, hlin_deg, mul_one]
  · rw [gramPoly, leadingCoeff_mul, leadingCoeff_C,
      leadingCoeff_comp (hlin_deg.symm ▸ one_ne_zero), hdegR, hleadR,
      leadingCoeff_linear (by positivity)]
    ring

theorem gramPoly_zero (n : ℕ) (hn : 1 ≤ n) : gramPoly n 0 = 1 := by
  have hnorm0 : gramNormFactor n 0 = 1 := by
    have hfac : (n : ℝ) * ((n - 1).factorial : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast Nat.mul_factorial_pred (by omega)
    simp only [gramNormFactor, Nat.add_zero, Nat.sub_zero, Nat.cast_zero, mul_zero, zero_add,
      one_mul, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one, hfac,
      div_self (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n) : (n.factorial : ℝ) ≠ 0),
      Real.sqrt_one]
  simp [gramPoly, rodriguesJ_zero, hnorm0]

/-! ### Three-Term Recurrence Coefficients -/

/-- The discrete Chebyshev three-term recurrence coefficient
`α_i = (n / (i + 1)) √(((i + 1)^2 - 1/4) / (n^2 - (i + 1)^2))`. -/
noncomputable def gramAlpha (n i : ℕ) : ℝ :=
  ((n : ℝ) / ((i + 1 : ℕ) : ℝ)) *
    Real.sqrt ((((i + 1 : ℕ) : ℝ) ^ 2 - 1 / 4) / ((n : ℝ) ^ 2 - ((i + 1 : ℕ) : ℝ) ^ 2))

theorem gramAlpha_pos {n i : ℕ} (hi : i + 1 < n) : 0 < gramAlpha n i := by
  unfold gramAlpha
  have hnum : 0 < ((i + 1 : ℕ) : ℝ) ^ 2 - 1 / 4 := by cast_nlinarith
  have hden : 0 < (n : ℝ) ^ 2 - ((i + 1 : ℕ) : ℝ) ^ 2 := by cast_nlinarith
  have hn0 : (0 : ℝ) < n := by cast_linarith
  positivity

private theorem sq_gramAlpha {n i : ℕ} (hi : i + 1 < n) :
    (gramAlpha n i) ^ 2 =
      ((n : ℝ) / ((i + 1 : ℕ) : ℝ)) ^ 2 *
        ((((i + 1 : ℕ) : ℝ) ^ 2 - 1 / 4) / ((n : ℝ) ^ 2 - ((i + 1 : ℕ) : ℝ) ^ 2)) := by
  have hnum : 0 < ((i + 1 : ℕ) : ℝ) ^ 2 - 1 / 4 := by cast_nlinarith
  have hden : 0 < (n : ℝ) ^ 2 - ((i + 1 : ℕ) : ℝ) ^ 2 := by cast_nlinarith
  rw [gramAlpha, mul_pow, Real.sq_sqrt (by positivity)]

/-- Ratio of consecutive leading coefficients of `gramPoly` equals `2 * gramAlpha n d`. -/
theorem leadingCoeff_gramPoly_succ_div {n d : ℕ} (hn : 1 ≤ n) (hd : d + 1 < n) :
    (gramPoly n (d + 1)).leadingCoeff = 2 * gramAlpha n d * (gramPoly n d).leadingCoeff := by
  rw [(gramPoly_natDegree_and_leadingCoeff hn (d := d) (by omega)).2,
    (gramPoly_natDegree_and_leadingCoeff hn (d := d + 1) hd).2]
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hpos0 := gramNormFactor_pos hn (by omega : d < n)
  have hpos1 := gramNormFactor_pos hn hd
  have halph := gramAlpha_pos hd
  refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
  simp only [mul_pow, div_pow, inv_pow, sq_gramNormFactor, sq_gramAlpha hd]
  have hsub : ((n - d - 1).factorial : ℝ) =
      ((n - d - 1 : ℕ) : ℝ) * ((n - (d + 1) - 1).factorial : ℝ) := by
    have hnat : (n - d - 1) * (n - (d + 1) - 1).factorial = (n - d - 1).factorial := by
      have h := Nat.mul_factorial_pred (show n - d - 1 ≠ 0 by omega)
      rwa [show n - d - 1 - 1 = n - (d + 1) - 1 by omega] at h
    exact_mod_cast hnat.symm
  have hden : (0 : ℝ) < (n : ℝ) ^ 2 - ((d + 1 : ℕ) : ℝ) ^ 2 := by cast_nlinarith
  have hnd1 : (0 : ℝ) < (n : ℝ) - d - 1 := by cast_linarith
  rw [show 2 * (d + 1) = (2 * d + 1) + 1 by omega, show n + (d + 1) = n + d + 1 by omega,
    Nat.factorial_succ (2 * d + 1), Nat.factorial_succ (2 * d), Nat.factorial_succ d,
    Nat.factorial_succ (n + d), hsub, Nat.cast_sub (by omega : 1 ≤ n - d),
    Nat.cast_sub (by omega : d ≤ n), pow_succ]
  push_cast at hden ⊢
  field_simp
  ring

/-- Discrete Chebyshev expansion coefficient `gramInner n p (gramPoly n d)`. -/
noncomputable def gramCoeff (n d : ℕ) (p : ℝ[X]) : ℝ :=
  gramInner n p (gramPoly n d)

theorem gramCoeff_def (n d : ℕ) (p : ℝ[X]) :
    gramCoeff n d p = gramInner n p (gramPoly n d) := by
  simp [gramCoeff]

/-- Linearity of `gramInner` in finite sums on the left. -/
theorem gramInner_sum_left {ι : Type*} (n : ℕ) (s : Finset ι)
    (f : ι → ℝ[X]) (q : ℝ[X]) :
    gramInner n (∑ i ∈ s, f i) q = ∑ i ∈ s, gramInner n (f i) q := by
  simp only [gramInner, eval_finsetSum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Linearity of `gramInner` in finite sums on the right. -/
theorem gramInner_sum_right {ι : Type*} (n : ℕ) (p : ℝ[X]) (s : Finset ι)
    (f : ι → ℝ[X]) :
    gramInner n p (∑ i ∈ s, f i) = ∑ i ∈ s, gramInner n p (f i) := by
  rw [gramInner_symm, gramInner_sum_left]
  exact Finset.sum_congr rfl fun i _ ↦ gramInner_symm n (f i) p

private theorem gramPoly_leadingCoeff_ne_zero {n d : ℕ} (hn : 1 ≤ n) (hd : d < n) :
    (gramPoly n d).leadingCoeff ≠ 0 := by
  rw [(gramPoly_natDegree_and_leadingCoeff hn hd).2]
  have hnorm := gramNormFactor_pos hn hd
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  positivity

private theorem gramInner_mul_X_left (n : ℕ) (p q : ℝ[X]) :
    gramInner n (X * p) q = gramInner n p (X * q) := by
  simp only [gramInner, eval_mul, eval_X]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)

private theorem gramCoeff_sum_range_eq_zero {n m k : ℕ} (hn : 1 ≤ n) (hm : m < n) (hkm : k ≤ m)
    (c : ℕ → ℝ) :
    gramCoeff n m (∑ d ∈ range k, C (c d) * gramPoly n d) = 0 := by
  rw [gramCoeff, gramInner_sum_left]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  have hdm : d < m := lt_of_lt_of_le (Finset.mem_range.1 hd) hkm
  rw [gramInner_smul_left, gramInner_gramPoly hn (hdm.trans hm) hm,
    ite_eq_right_iff.2 (fun h ↦ absurd h hdm.ne), mul_zero]

/-- Unique expansion of any polynomial of degree `≤ k < n` in
`{gramPoly n 0, ..., gramPoly n k}`. -/
theorem eq_sum_gramCoeff {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) {p : ℝ[X]} (hp : p.natDegree ≤ k) :
    p = ∑ d ∈ range (k + 1), C (gramCoeff n d p) * gramPoly n d := by
  induction k generalizing p with
  | zero =>
    obtain ⟨a, rfl⟩ := natDegree_eq_zero.1 (Nat.le_zero.1 hp)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [Finset.sum_range_one, gramCoeff, gramInner, gramPoly_zero n hn, mul_one]
    simp only [eval_C, eval_one, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    congr 1
    field_simp
  | succ k ih =>
    have hlead_ne := gramPoly_leadingCoeff_ne_zero hn hk
    let c := p.coeff (k + 1) / (gramPoly n (k + 1)).leadingCoeff
    let q := p - C c * gramPoly n (k + 1)
    have hq_deg : q.natDegree ≤ k := by
      have hdeg := (gramPoly_natDegree_and_leadingCoeff hn hk).1
      have hle : q.natDegree ≤ k + 1 := by nat_degree
      refine natDegree_le_iff_coeff_eq_zero.2 fun N hN ↦ ?_
      rcases eq_or_ne N (k + 1) with rfl | hne
      · simp only [q, coeff_sub, coeff_C_mul, hdeg ▸ coeff_natDegree, c]
        field_simp
        ring
      · exact coeff_eq_zero_of_natDegree_lt (hle.trans_lt (by omega))
    have hih := ih (by omega) hq_deg
    have hpq : p = q + C c * gramPoly n (k + 1) := by ring
    have hcoeff (d : ℕ) (hd : d ≤ k + 1) :
        gramCoeff n d p = gramCoeff n d q + if k + 1 = d then c else 0 := by
      rw [gramCoeff, hpq, gramInner_add_left, gramInner_smul_left,
        gramInner_gramPoly hn hk (by omega)]
      split_ifs <;> simp [gramCoeff]
    have hsum : ∑ d ∈ range (k + 1), C (gramCoeff n d p) * gramPoly n d =
        ∑ d ∈ range (k + 1), C (gramCoeff n d q) * gramPoly n d :=
      Finset.sum_congr rfl fun d hd ↦ by
        rw [hcoeff d (by grind), ite_eq_right (by grind), add_zero]
    have hq0 : gramCoeff n (k + 1) q = 0 := hih ▸ gramCoeff_sum_range_eq_zero hn hk le_rfl _
    rw [Finset.sum_range_succ, hcoeff (k + 1) le_rfl, ite_eq_left rfl, hq0, zero_add, hsum,
      ← hih, hpq]

/-- Top Gram coefficient of a polynomial of degree `k < n`. -/
theorem gramCoeff_eq_leadingCoeff_div {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) {p : ℝ[X]}
    (hp : p.natDegree = k) :
    gramCoeff n k p = p.leadingCoeff / (gramPoly n k).leadingCoeff := by
  have hgk : (gramPoly n k).coeff k = (gramPoly n k).leadingCoeff := by
    rw [leadingCoeff, (gramPoly_natDegree_and_leadingCoeff hn hk).1]
  have hcoeff : p.leadingCoeff = gramCoeff n k p * (gramPoly n k).leadingCoeff := by
    rw [← coeff_natDegree, hp]
    conv_lhs => rw [eq_sum_gramCoeff hn hk hp.le]
    rw [finsetSum_coeff, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, coeff_C_mul, hgk]
    intro d hd
    have hdk : d < k := Finset.mem_range.1 hd
    have hdeg := (gramPoly_natDegree_and_leadingCoeff hn (hdk.trans hk)).1
    rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (hdeg.symm ▸ hdk), mul_zero]
  exact eq_div_of_mul_eq (gramPoly_leadingCoeff_ne_zero hn hk) hcoeff.symm

/-- Negating `x` reverses `dinPoint n i` via `i ↦ n - 1 - i`. -/
theorem dinPoint_rev {n : ℕ} (i : Fin n) :
    dinPoint n ⟨n - 1 - i.val, by omega⟩ = -dinPoint n i := by
  have hi := i.isLt
  simp only [dinPoint_def, Nat.cast_sub (by omega : 1 ≤ n),
    Nat.cast_sub (by omega : i.val ≤ n - 1)]
  push_cast
  field_simp [Nat.cast_ne_zero.2 (by omega : n ≠ 0)]
  ring

private theorem dinPoint_revPerm {n : ℕ} (i : Fin n) :
    dinPoint n (Fin.revPerm i) = -dinPoint n i := by
  convert dinPoint_rev i using 2
  exact Fin.ext (by simp only [Fin.revPerm_apply, Fin.val_rev]; omega)

private theorem gramPoly_eval_neg_dinPoint {n d : ℕ} (hn : 1 ≤ n) (hd : d < n) (i : Fin n) :
    (gramPoly n d).eval (-dinPoint n i) = (-1 : ℝ) ^ d * (gramPoly n d).eval (dinPoint n i) := by
  let q : ℝ[X] := (gramPoly n d).comp (-X)
  have hdeg (e : ℕ) (he : e < n) : ((gramPoly n e).comp (-X)).natDegree = e := by
    rw [natDegree_comp, (gramPoly_natDegree_and_leadingCoeff hn he).1, natDegree_neg, natDegree_X,
      mul_one]
  have hq_deg : q.natDegree = d := hdeg d hd
  have hq_eq : q = C ((-1 : ℝ) ^ d) * gramPoly n d := by
    rw [eq_sum_gramCoeff hn hd hq_deg.le, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add,
      gramCoeff_eq_leadingCoeff_div hn hd hq_deg]
    · dsimp only [q]
      rw [comp_neg_X_leadingCoeff_eq, (gramPoly_natDegree_and_leadingCoeff hn hd).1,
        mul_div_cancel_right₀ _ (gramPoly_leadingCoeff_ne_zero hn hd)]
    · intro e he
      have hed : e < d := Finset.mem_range.1 he
      have hrev : gramInner n q (gramPoly n e) =
          gramInner n (gramPoly n d) ((gramPoly n e).comp (-X)) := by
        simp only [gramInner, q, eval_comp, eval_neg, eval_X]
        congr 1
        refine Fintype.sum_equiv Fin.revPerm _ _ fun k ↦ ?_
        rw [dinPoint_revPerm, neg_neg]
      have horth : gramCoeff n e q = 0 := by
        rw [gramCoeff, hrev, eq_sum_gramCoeff hn (hed.trans hd) (hdeg e (hed.trans hd)).le,
          gramInner_symm]
        exact gramCoeff_sum_range_eq_zero hn hd (by omega) _
      rw [horth, map_zero, zero_mul]
  simpa [q] using congrArg (·.eval (dinPoint n i)) hq_eq

/-- Three-term recurrence for discrete Chebyshev polynomials:
`φ_{d+1}(x) = 2 α_d x φ_d(x) - (α_d / α_{d-1}) φ_{d-1}(x)`. -/
theorem gramPoly_recurrence {n d : ℕ} (hn : 1 ≤ n) (hd : d + 1 < n) :
    gramPoly n (d + 1) =
      if d = 0 then C (2 * gramAlpha n 0) * X * gramPoly n 0
      else C (2 * gramAlpha n d) * X * gramPoly n d -
        C (gramAlpha n d / gramAlpha n (d - 1)) * gramPoly n (d - 1) := by
  let p : ℝ[X] := gramPoly n (d + 1) - C (2 * gramAlpha n d) * X * gramPoly n d
  have hp_deg : p.natDegree ≤ d := by
    have hdeg1 := (gramPoly_natDegree_and_leadingCoeff hn (d := d + 1) hd).1
    have hdeg0 := (gramPoly_natDegree_and_leadingCoeff hn (d := d) (by omega)).1
    have hle : p.natDegree ≤ d + 1 := by nat_degree
    refine natDegree_le_iff_coeff_eq_zero.2 fun N hN ↦ ?_
    rcases eq_or_ne N (d + 1) with rfl | hne
    · simp only [p, coeff_sub, mul_assoc, coeff_C_mul, coeff_X_mul, hdeg1 ▸ coeff_natDegree,
        hdeg0 ▸ coeff_natDegree, leadingCoeff_gramPoly_succ_div hn hd, sub_self]
    · exact coeff_eq_zero_of_natDegree_lt (hle.trans_lt (by omega))
  have hp_exp := eq_sum_gramCoeff hn (by omega) hp_deg
  have hcoeff_p {m : ℕ} (hm : m ≤ d) :
      gramCoeff n m p = (-2 * gramAlpha n d) * gramInner n (X * gramPoly n d) (gramPoly n m) := by
    rw [gramCoeff, show p = gramPoly n (d + 1) + C (-2 * gramAlpha n d) * (X * gramPoly n d) by
        simp only [p, map_neg, map_mul]
        ring,
      gramInner_add_left, gramInner_smul_left, gramInner_gramPoly hn hd (by omega),
      ite_eq_right (by omega), zero_add]
  have hcoeff_lt (e : ℕ) (he : e + 1 < d) : gramCoeff n e p = 0 := by
    have hxe_deg : (X * gramPoly n e).natDegree ≤ e + 1 := by
      refine natDegree_mul_le.trans ?_
      rw [natDegree_X, (gramPoly_natDegree_and_leadingCoeff hn (by omega)).1, add_comm]
    rw [hcoeff_p (by omega), gramInner_mul_X_left,
      eq_sum_gramCoeff hn (by omega : e + 1 < n) hxe_deg, gramInner_symm, ← gramCoeff_def,
      gramCoeff_sum_range_eq_zero hn (by omega) (by omega) _, mul_zero]
  have hcoeff_d : gramCoeff n d p = 0 := by
    rw [hcoeff_p le_rfl, gramInner]
    have hneg : ∑ i : Fin n,
          (X * gramPoly n d).eval (dinPoint n i) * (gramPoly n d).eval (dinPoint n i) =
        -(∑ i : Fin n,
          (X * gramPoly n d).eval (dinPoint n i) * (gramPoly n d).eval (dinPoint n i)) := by
      conv_lhs => rw [← Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [eval_mul, eval_X, dinPoint_revPerm,
        gramPoly_eval_neg_dinPoint hn (d := d) (by omega)]
      have hsq : (-1 : ℝ) ^ d * (-1 : ℝ) ^ d = 1 := by
        rw [← mul_pow]
        norm_num
      calc -(dinPoint n i) * ((-1 : ℝ) ^ d * (gramPoly n d).eval (dinPoint n i)) *
              ((-1 : ℝ) ^ d * (gramPoly n d).eval (dinPoint n i))
          = -(dinPoint n i * (gramPoly n d).eval (dinPoint n i) *
              (gramPoly n d).eval (dinPoint n i)) * ((-1 : ℝ) ^ d * (-1 : ℝ) ^ d) := by ring
        _ = _ := by rw [hsq, mul_one]
    have hs0 : ∑ i : Fin n,
        (X * gramPoly n d).eval (dinPoint n i) * (gramPoly n d).eval (dinPoint n i) = 0 := by
      linarith
    rw [hs0, mul_zero, mul_zero]
  by_cases hd0 : d = 0
  · subst hd0
    simp only [↓reduceIte]
    rw [Finset.sum_range_one, hcoeff_d, map_zero, zero_mul] at hp_exp
    exact sub_eq_zero.1 hp_exp
  · rw [ite_eq_right hd0]
    obtain ⟨k, hk⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    subst hk
    simp only [Nat.add_sub_cancel]
    have hcoeff_k : gramCoeff n k p = -(gramAlpha n (k + 1) / gramAlpha n k) := by
      have hx_deg : (X * gramPoly n k).natDegree = k + 1 := by
        rw [natDegree_mul X_ne_zero
            (leadingCoeff_ne_zero.1 (gramPoly_leadingCoeff_ne_zero hn (by omega))),
          natDegree_X, (gramPoly_natDegree_and_leadingCoeff hn (by omega)).1, add_comm]
      rw [hcoeff_p (Nat.le_succ k), gramInner_mul_X_left, gramInner_symm, ← gramCoeff_def,
        gramCoeff_eq_leadingCoeff_div hn (by omega) hx_deg, leadingCoeff_mul, leadingCoeff_X,
        one_mul, leadingCoeff_gramPoly_succ_div hn (by omega)]
      have halph_ne : gramAlpha n k ≠ 0 := (gramAlpha_pos (by omega)).ne'
      have hlead_ne := gramPoly_leadingCoeff_ne_zero hn (d := k) (by omega)
      field_simp
    rw [Finset.sum_eq_single k] at hp_exp
    · rw [hcoeff_k] at hp_exp
      rw [eq_add_of_sub_eq hp_exp, map_neg]
      ring
    · intro e he hne
      rcases eq_or_ne e (k + 1) with rfl | hed
      · rw [hcoeff_d, map_zero, zero_mul]
      · rw [hcoeff_lt e (by grind), map_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_range.2 (by omega)) h

/-! ### Leading Gram Coefficient of Monomials `X^k` -/

/-- Auxiliary product `∏_{i=1}^k ((i - 1/2)(i + 1/2) / i^2)`. -/
noncomputable def techProd (k : ℕ) : ℝ :=
  ∏ i ∈ range k, (((i + 1 : ℝ) - 1 / 2) * ((i + 1 : ℝ) + 1 / 2) / (i + 1 : ℝ) ^ 2)

theorem techProd_pos (k : ℕ) : 0 < techProd k := by
  unfold techProd
  refine Finset.prod_pos fun i _ ↦ ?_
  have h1 : (0 : ℝ) < (i + 1 : ℝ) - 1 / 2 := by cast_linarith
  positivity

theorem techProd_le_one (k : ℕ) : techProd k ≤ 1 := by
  unfold techProd
  exact Finset.prod_le_one₀ (fun i _ ↦ by
    have : (0 : ℝ) ≤ (i + 1 : ℝ) - 1 / 2 := by cast_linarith
    positivity) fun i _ ↦ (div_le_one (by positivity)).2 (by nlinarith)

/-- Uniform lower bound `3 / 8 ≤ techProd k` for all `k`. -/
theorem three_eighths_le_techProd (k : ℕ) : (3 : ℝ) / 8 ≤ techProd k := by
  rcases k with _ | k
  · norm_num [techProd]
  · have hbound : ∀ m : ℕ, (3 : ℝ) * (m + 2 : ℝ) / (8 * (m + 1 : ℝ)) ≤ techProd (m + 1) := by
      intro m
      induction m with
      | zero => norm_num [techProd]
      | succ m ih =>
        rw [techProd, Finset.prod_range_succ]
        change _ ≤ techProd (m + 1) * _
        have hstep : ((m + 2 : ℝ) ^ 2 - 1) / (m + 2 : ℝ) ^ 2 ≤
            (((m + 1 : ℕ) + 1 : ℝ) - 1 / 2) * (((m + 1 : ℕ) + 1 : ℝ) + 1 / 2) /
              ((m + 1 : ℕ) + 1 : ℝ) ^ 2 := by
          push_cast
          rw [show (m : ℝ) + 1 + 1 = m + 2 by ring, div_le_div_iff_of_pos_right (by positivity)]
          nlinarith
        have halg : (3 : ℝ) * ((m + 1 : ℕ) + 2 : ℝ) / (8 * ((m + 1 : ℕ) + 1 : ℝ)) =
            ((3 : ℝ) * (m + 2 : ℝ) / (8 * (m + 1 : ℝ))) *
              (((m + 2 : ℝ) ^ 2 - 1) / (m + 2 : ℝ) ^ 2) := by
          push_cast
          field_simp
          ring
        rw [halg]
        exact mul_le_mul ih hstep
          (div_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity))
          (techProd_pos _).le
    exact ((div_le_div_iff₀ (by norm_num) (by positivity)).2 (by linarith)).trans (hbound k)

/-- Exact product formula for `∏_{i=0}^{k-1} gramAlpha n i`. -/
theorem prod_gramAlpha {n k : ℕ} (hk : k < n) :
    ∏ i ∈ range k, gramAlpha n i =
      (n : ℝ) ^ k * Real.sqrt ((n : ℝ) / ((n - k : ℕ) : ℝ)) *
        Real.sqrt (((n - k).factorial : ℝ) / ((n + k).factorial : ℝ)) *
        Real.sqrt (techProd k) := by
  refine (sq_eq_sq₀ (Finset.prod_nonneg fun i hi ↦
    (gramAlpha_pos (Nat.lt_of_le_of_lt (Finset.mem_range.1 hi) hk)).le) (by positivity)).1 ?_
  rw [← Finset.prod_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), Real.sq_sqrt (techProd_pos k).le]
  induction k with
  | zero =>
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    simp only [Finset.prod_range_zero, pow_zero, Nat.sub_zero, Nat.add_zero, techProd, mul_one,
      div_self hn0.ne',
      div_self (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n) : (n.factorial : ℝ) ≠ 0), one_pow]
  | succ k ih =>
    have hfac1 : ((n - k).factorial : ℝ) =
        ((n - k : ℕ) : ℝ) * ((n - (k + 1)).factorial : ℝ) := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega : n - k ≠ 0)).symm
    have hnk1 : (0 : ℝ) < (n : ℝ) - ((k + 1 : ℕ) : ℝ) := by cast_linarith
    have hnk : (0 : ℝ) < (n : ℝ) - k := by cast_linarith
    have hden : (0 : ℝ) < (n : ℝ) ^ 2 - (k + 1 : ℝ) ^ 2 := by cast_nlinarith
    have htech : techProd (k + 1) = techProd k *
        ((((k + 1 : ℝ) - 1 / 2) * ((k + 1 : ℝ) + 1 / 2)) / (k + 1 : ℝ) ^ 2) :=
      Finset.prod_range_succ _ k
    rw [Finset.prod_range_succ, ih (by omega), sq_gramAlpha hk, htech, hfac1,
      show n + (k + 1) = n + k + 1 by omega, Nat.factorial_succ, pow_succ,
      Nat.cast_sub (by omega : k ≤ n), Nat.cast_sub (by omega : k + 1 ≤ n)]
    push_cast at hnk1 ⊢
    field_simp
    ring

theorem leadingCoeff_gramPoly_eq_prod {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) :
    (gramPoly n k).leadingCoeff = 2 ^ k * ∏ i ∈ range k, gramAlpha n i := by
  induction k with
  | zero => simp [gramPoly_zero n hn]
  | succ k ih =>
    rw [Finset.prod_range_succ, pow_succ', mul_assoc,
      leadingCoeff_gramPoly_succ_div hn hk, ih (by omega)]
    ring

/-- Exact formula for the leading Gram coefficient of `X^k` (`k < n`). -/
theorem gramCoeff_X_pow_eq {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) :
    gramCoeff n k (X ^ k) =
      (2 * (n : ℝ))⁻¹ ^ k * Real.sqrt (((n - k : ℕ) : ℝ) / (n : ℝ)) *
        Real.sqrt (((n + k).factorial : ℝ) / ((n - k).factorial : ℝ)) /
        Real.sqrt (techProd k) := by
  rw [gramCoeff_eq_leadingCoeff_div hn hk (natDegree_X_pow k), leadingCoeff_X_pow,
    leadingCoeff_gramPoly_eq_prod hn hk, prod_gramAlpha hk]
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hnk : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have htech : 0 < techProd k := techProd_pos k
  rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity), Real.sqrt_div (by positivity),
    Real.sqrt_div (by positivity), inv_pow, mul_pow]
  field_simp

/-- Two-sided quantitative bounds on the leading Gram coefficient `gramCoeff n k (X^k)` for
`k < n`. -/
theorem gramCoeff_X_pow_bounds {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) :
    (1 / Real.sqrt (n : ℝ)) * (2 * (n : ℝ))⁻¹ ^ k *
        Real.sqrt (((n + k).factorial : ℝ) / ((n - k).factorial : ℝ)) ≤ gramCoeff n k (X ^ k) ∧
      gramCoeff n k (X ^ k) ≤
        2 * (2 * (n : ℝ))⁻¹ ^ k *
          Real.sqrt (((n + k).factorial : ℝ) / ((n - k).factorial : ℝ)) := by
  rw [gramCoeff_X_pow_eq hn hk]
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hnk_ge : (1 : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - k)
  have hnk_le : ((n - k : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n k
  have htech_ub : Real.sqrt (techProd k) ≤ 1 := Real.sqrt_le_one.2 (techProd_le_one k)
  have htech_lb : (1 : ℝ) / 2 ≤ Real.sqrt (techProd k) :=
    Real.le_sqrt_of_sq_le (by linarith [three_eighths_le_techProd k])
  have htech_pos : 0 < Real.sqrt (techProd k) := Real.sqrt_pos.2 (techProd_pos k)
  let S := Real.sqrt (((n + k).factorial : ℝ) / ((n - k).factorial : ℝ))
  refine ⟨?_, ?_⟩
  · have h1 : 1 / Real.sqrt (n : ℝ) ≤ Real.sqrt (((n - k : ℕ) : ℝ) / (n : ℝ)) := by
      rw [Real.sqrt_div (by positivity)]
      gcongr
      exact Real.one_le_sqrt.2 hnk_ge
    calc (1 / Real.sqrt (n : ℝ)) * (2 * (n : ℝ))⁻¹ ^ k * S
        = (2 * (n : ℝ))⁻¹ ^ k * (1 / Real.sqrt (n : ℝ)) * S / 1 := by ring
      _ ≤ _ := by gcongr
  · have h1 : Real.sqrt (((n - k : ℕ) : ℝ) / (n : ℝ)) ≤ 1 :=
      Real.sqrt_le_one.2 ((div_le_one hn0).2 hnk_le)
    calc _ ≤ (2 * (n : ℝ))⁻¹ ^ k * 1 * S / (1 / 2) := by gcongr
      _ = _ := by ring

end Cslib.DiscreteChebyshev
