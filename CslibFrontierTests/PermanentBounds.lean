/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.KahnLovasz
import CslibFrontier.Foundations.Combinatorics.SoulesPermanent
import CslibFrontier.Foundations.Combinatorics.VanDerWaerden

/-!
# Tests for permanent bounds (van der Waerden, Soules, and Kahn–Lovász)

Concrete checked witnesses exercising:
* Van der Waerden's bound (`Matrix.factorial_div_pow_le_permanent`) and its equality case
  (`Matrix.permanent_uniform_eq_factorial_div_pow`) for `n = 0, 2, 3`, a strict inequality for a
  non-uniform `2 × 2` doubly stochastic matrix and an asymmetric `3 × 3` doubly stochastic matrix,
  and a positive/negative witness for `Cslib.ForMathlib.MvPolynomial.IsRealStable`.
* Soules's upper bound
  (`Cslib.ForMathlib.Matrix.permanent_le_prod_sum_sortDesc_mul_soulesDelta`) on nonnegative real
  matrices (both symmetric and asymmetric, with unsorted rows) and its recovery of Brégman's bound
  on 0/1 rows (`Cslib.ForMathlib.Matrix.sum_sortDesc_mul_soulesDelta_of_zero_or_one`).
* The Kahn–Lovász / Alon–Friedland bound
  (`Cslib.ForMathlib.SimpleGraph.card_isPerfectMatching_le_prod_factorial_rpow`) and
  `Cslib.ForMathlib.SimpleGraph.sq_card_isPerfectMatching_le_permanent_adjMatrix` on `K₂`, `C₄`
  (exact equality), `K₄` (`3^2 = 9 = per(A_{K₄})` and `3 < 6^(2/3)`), and `⊥` on `Fin 2` (isolated
  vertices).
-/

set_option linter.privateModule false

open Finset Matrix Cslib.ForMathlib.Matrix SimpleGraph Cslib.ForMathlib.SimpleGraph

namespace CslibFrontierTests.PermanentBounds

/-! ### Van der Waerden's bound and real stability -/

/-- Empty `0 × 0` doubly stochastic matrix: `0! / 0 ^ 0 = 1 = per A`. -/
example (A : Matrix (Fin 0) (Fin 0) ℝ) :
    ((Fintype.card (Fin 0)).factorial : ℝ) / (Fintype.card (Fin 0) : ℝ) ^ Fintype.card (Fin 0) ≤
      A.permanent :=
  factorial_div_pow_le_permanent (mem_doublyStochastic_iff_sum.2
    ⟨fun i => i.elim0, fun i => i.elim0, fun j => j.elim0⟩)

/-- Uniform `2 × 2` doubly stochastic matrix attains `2! / 2 ^ 2 = 1 / 2`. -/
example : (Matrix.of fun _ _ : Fin 2 => (1 / 2 : ℝ)).permanent = 1 / 2 := by
  have h := permanent_uniform_eq_factorial_div_pow (Fin 2)
  norm_num [Nat.factorial] at h
  exact h

/-- Uniform `3 × 3` doubly stochastic matrix attains `3! / 3 ^ 3 = 2 / 9`. -/
example : (Matrix.of fun _ _ : Fin 3 => (1 / 3 : ℝ)).permanent = 2 / 9 := by
  have h := permanent_uniform_eq_factorial_div_pow (Fin 3)
  norm_num [Nat.factorial] at h
  exact h

/-- Non-uniform `2 × 2` doubly stochastic matrix `!![3/4, 1/4; 1/4, 3/4]` has permanent
`5 / 8 > 1 / 2`. -/
private noncomputable def D₂ : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 4, 1 / 4; 1 / 4, 3 / 4]

private theorem D₂_mem : D₂ ∈ doublyStochastic ℝ (Fin 2) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [D₂]
  · fin_cases i <;> norm_num [D₂, Fin.sum_univ_two]
  · fin_cases j <;> norm_num [D₂, Fin.sum_univ_two]

example : (1 / 2 : ℝ) ≤ D₂.permanent := by
  have h := factorial_div_pow_le_permanent D₂_mem
  norm_num [Nat.factorial] at h
  exact h

example : D₂.permanent = 5 / 8 := by
  rw [Matrix.permanent]
  have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [hperm, Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1)]
  simp [Fin.prod_univ_two, D₂]
  norm_num

/-- Asymmetric `3 × 3` doubly stochastic matrix `(I + C₃) / 2` has permanent `1 / 4 > 2 / 9`. -/
private noncomputable def D₃ : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 2, 1 / 2, 0; 0, 1 / 2, 1 / 2; 1 / 2, 0, 1 / 2]

private theorem D₃_mem : D₃ ∈ doublyStochastic ℝ (Fin 3) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [D₃]
  · fin_cases i <;> norm_num [D₃, Fin.sum_univ_three]
  · fin_cases j <;> norm_num [D₃, Fin.sum_univ_three]

example : (2 / 9 : ℝ) ≤ D₃.permanent := by
  have h := factorial_div_pow_le_permanent D₃_mem
  norm_num [Nat.factorial] at h
  exact h

example : D₃ ≠ D₃ᵀ := by
  intro h
  have := congrFun (congrFun h 0) 1
  norm_num [D₃] at this

/-- Positive witness for `Cslib.ForMathlib.MvPolynomial.IsRealStable`: `X 0 + X 1` is
real-stable. -/
example :
    Cslib.ForMathlib.MvPolynomial.IsRealStable
      (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) := by
  refine Or.inr fun z hz h0 => ?_
  have him : 0 < (z 0 + z 1).im := by simp only [Complex.add_im]; linarith [hz 0, hz 1]
  simp only [map_add, MvPolynomial.aeval_X] at h0
  rw [h0, Complex.zero_im] at him
  exact lt_irrefl 0 him

/-- Negative witness for `Cslib.ForMathlib.MvPolynomial.IsRealStable`: `X 0 ^ 2 + 1` vanishes at
`Complex.I`. -/
example :
    ¬ Cslib.ForMathlib.MvPolynomial.IsRealStable
      (MvPolynomial.X (0 : Fin 1) ^ 2 + 1 : MvPolynomial (Fin 1) ℝ) := by
  rintro (h0 | hrs)
  · have := congrArg (MvPolynomial.eval fun _ => (0 : ℝ)) h0
    norm_num at this
  · apply hrs (fun _ => Complex.I) (fun _ => by simp)
    simp

/-! ### Soules's upper bound -/

/-- Nonnegative `2 × 2` matrix `!![2, 1; 1, 2]` (with an unsorted second row): Soules's bound is
`(1 + √2)² = 3 + 2√2 < 9`, strictly tighter than the naive row-sum product `3 * 3 = 9`. -/
private def S₂ : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]

example :
    S₂.permanent ≤
      ∏ i : Fin 2, ∑ j : Fin 2, S₂ i (Tuple.sortDesc (S₂ i) j) * soulesDelta (j.val + 1) :=
  permanent_le_prod_sum_sortDesc_mul_soulesDelta fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num [S₂]

example : soulesDelta 1 = 1 ∧ soulesDelta 2 = √2 - 1 := by
  refine ⟨rfl, ?_⟩
  simp only [soulesDelta, Nat.factorial, Nat.cast_mul, Nat.cast_one, mul_one, one_div,
    Real.sqrt_eq_rpow]
  norm_num

example : S₂.permanent = 5 ∧ (2 * soulesDelta 1 + 1 * soulesDelta 2) ^ 2 < 9 := by
  constructor
  · rw [Matrix.permanent]
    have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
    rw [hperm, Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1)]
    simp [Fin.prod_univ_two, S₂]
    norm_num
  · have hd2 : soulesDelta 2 = √2 - 1 := by
      simp only [soulesDelta, Nat.factorial, Nat.cast_mul, Nat.cast_one, mul_one, one_div,
        Real.sqrt_eq_rpow]
      norm_num
    have hsq : √2 < 2 := Real.sqrt_lt' (by norm_num) |>.2 (by norm_num)
    rw [show soulesDelta 1 = 1 from rfl, hd2]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- Asymmetric `2 × 2` matrix `!![1, 3; 2, 0]` exercising unsorted rows and a zero entry. -/
private def S₂_asym : Matrix (Fin 2) (Fin 2) ℝ := !![1, 3; 2, 0]

example :
    S₂_asym.permanent ≤
      ∏ i : Fin 2,
        ∑ j : Fin 2, S₂_asym i (Tuple.sortDesc (S₂_asym i) j) * soulesDelta (j.val + 1) :=
  permanent_le_prod_sum_sortDesc_mul_soulesDelta fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num [S₂_asym]

/-- On a 0/1 row `[1, 0, 1]`, Soules's row factor recovers Brégman's `(2!) ^ (1 / 2) = √2`. -/
example :
    ∑ j : Fin 3, (![1, 0, 1] : Fin 3 → ℝ) (Tuple.sortDesc (![1, 0, 1] : Fin 3 → ℝ) j) *
        soulesDelta (j.val + 1) = √2 := by
  rw [sum_sortDesc_mul_soulesDelta_of_zero_or_one (fun j => by fin_cases j <;> simp)]
  have hcard : #{j : Fin 3 | (![1, 0, 1] : Fin 3 → ℝ) j = 1} = 2 := by
    have hset : (Finset.univ.filter fun j : Fin 3 => (![1, 0, 1] : Fin 3 → ℝ) j = 1) = {0, 2} := by
      ext j
      fin_cases j <;> norm_num
    rw [hset]
    decide
  rw [hcard, Real.sqrt_eq_rpow]
  norm_num [Nat.factorial]

/-- On an all-zero row, Soules's row factor is `0`. -/
example :
    ∑ j : Fin 2, (fun _ : Fin 2 => (0 : ℝ)) (Tuple.sortDesc (fun _ : Fin 2 => (0 : ℝ)) j) *
        soulesDelta (j.val + 1) = 0 := by
  rw [sum_sortDesc_mul_soulesDelta_of_zero_or_one (fun _ => Or.inl rfl)]
  simp

/-! ### Kahn–Lovász / Alon–Friedland bound -/

/-- Ordinary `module`-client characterization of `SimpleGraph.isPerfectMatchingEquivInvolution`:
an edge of a perfect matching `M` of `K₂` determines the associated involution at `0`. -/
example (M : {M : (⊤ : SimpleGraph (Fin 2)).Subgraph // M.IsPerfectMatching})
    (h01 : M.val.Adj 0 1) :
    (isPerfectMatchingEquivInvolution (⊤ : SimpleGraph (Fin 2)) M).val 0 = 1 :=
  (isPerfectMatchingEquivInvolution_apply_eq_iff _ M 0 1).2 h01

/-- `K₂` attains equality in Kahn–Lovász: `1 = ∏ v ∈ Fin 2, 1! ^ (1 / 2) = 1`. -/
example :
    (Nat.card {M : (⊤ : SimpleGraph (Fin 2)).Subgraph // M.IsPerfectMatching} : ℝ) =
      ∏ v : Fin 2, (((⊤ : SimpleGraph (Fin 2)).degree v).factorial : ℝ) ^
        (1 / (2 * (((⊤ : SimpleGraph (Fin 2)).degree v : ℕ) : ℝ))) := by
  have hcard : Nat.card {M : (⊤ : SimpleGraph (Fin 2)).Subgraph // M.IsPerfectMatching} = 1 := by
    rw [Nat.card_congr (isPerfectMatchingEquivInvolution _), Nat.card_eq_fintype_card]
    decide
  have hdeg : ∀ v : Fin 2, (⊤ : SimpleGraph (Fin 2)).degree v = 1 := by decide
  simp [hcard, hdeg]

/-- The 4-cycle `C₄ = K_{2,2}` on `Fin 4`. -/
private def C₄ : SimpleGraph (Fin 4) where
  Adj u v := (u.val + v.val) % 2 = 1
  symm := ⟨fun _ _ h => by omega⟩
  loopless := ⟨fun _ h => by omega⟩

private instance : DecidableRel C₄.Adj :=
  fun u v => inferInstanceAs (Decidable ((u.val + v.val) % 2 = 1))

/-- `C₄` attains equality in Kahn–Lovász: `2 = ∏ v ∈ Fin 4, 2! ^ (1 / 4) = 2`. -/
example :
    (Nat.card {M : C₄.Subgraph // M.IsPerfectMatching} : ℝ) =
      ∏ v : Fin 4, ((C₄.degree v).factorial : ℝ) ^ (1 / (2 * ((C₄.degree v : ℕ) : ℝ))) := by
  have hcard : Nat.card {M : C₄.Subgraph // M.IsPerfectMatching} = 2 := by
    rw [Nat.card_congr (isPerfectMatchingEquivInvolution C₄), Nat.card_eq_fintype_card]
    decide
  have hdeg : ∀ v : Fin 4, C₄.degree v = 2 := by decide
  simp only [hcard, hdeg, Nat.cast_ofNat, Fin.prod_univ_four]
  have hpow : (((2 : ℕ).factorial : ℝ) ^ (1 / (2 * (2 : ℝ)))) ^ 4 = 2 := by
    rw [show (1 : ℝ) / (2 * (2 : ℝ)) = ((4 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.rpow_inv_natCast_pow (by positivity) (by norm_num)]
    norm_num [Nat.factorial]
  linarith [show (((2 : ℕ).factorial : ℝ) ^ (1 / (2 * (2 : ℝ)))) *
      (((2 : ℕ).factorial : ℝ) ^ (1 / (2 * (2 : ℝ)))) *
      (((2 : ℕ).factorial : ℝ) ^ (1 / (2 * (2 : ℝ)))) *
      (((2 : ℕ).factorial : ℝ) ^ (1 / (2 * (2 : ℝ)))) =
      (((2 : ℕ).factorial : ℝ) ^ (1 / (2 * (2 : ℝ)))) ^ 4 by ring]

/-- `K₄` has `3` perfect matchings and `per(A_{K₄}) = 9 = 3²` (tight for the square bound). -/
example :
    (Nat.card {M : (⊤ : SimpleGraph (Fin 4)).Subgraph // M.IsPerfectMatching}) ^ 2 =
      ((⊤ : SimpleGraph (Fin 4)).adjMatrix ℕ).permanent := by
  have hcard : Nat.card {M : (⊤ : SimpleGraph (Fin 4)).Subgraph // M.IsPerfectMatching} = 3 := by
    rw [Nat.card_congr (isPerfectMatchingEquivInvolution _), Nat.card_eq_fintype_card]
    decide
  have hperm : ((⊤ : SimpleGraph (Fin 4)).adjMatrix ℕ).permanent = 9 := by decide
  rw [hcard, hperm]
  norm_num

/-- On `K₄`, Kahn–Lovász gives the strict bound `3 < ∏ v ∈ Fin 4, (3!) ^ (1 / 6) = 6 ^ (2 / 3)`. -/
example :
    (Nat.card {M : (⊤ : SimpleGraph (Fin 4)).Subgraph // M.IsPerfectMatching} : ℝ) <
      ∏ v : Fin 4, (((⊤ : SimpleGraph (Fin 4)).degree v).factorial : ℝ) ^
        (1 / (2 * (((⊤ : SimpleGraph (Fin 4)).degree v : ℕ) : ℝ))) := by
  have hcard : Nat.card {M : (⊤ : SimpleGraph (Fin 4)).Subgraph // M.IsPerfectMatching} = 3 := by
    rw [Nat.card_congr (isPerfectMatchingEquivInvolution _), Nat.card_eq_fintype_card]
    decide
  have hdeg : ∀ v : Fin 4, (⊤ : SimpleGraph (Fin 4)).degree v = 3 := by decide
  simp only [hcard, hdeg, Nat.cast_ofNat, Fin.prod_univ_four]
  set b : ℝ := ((3 : ℕ).factorial : ℝ) ^ (1 / (2 * (3 : ℝ)))
  have hb_nonneg : 0 ≤ b := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hcube : (b * b * b * b) ^ 3 = 36 := by
    have h6 : b ^ 6 = 6 := by
      simp only [b, show (1 : ℝ) / (2 * (3 : ℝ)) = ((6 : ℕ) : ℝ)⁻¹ by norm_num]
      rw [Real.rpow_inv_natCast_pow (by positivity) (by norm_num)]
      norm_num [Nat.factorial]
    calc (b * b * b * b) ^ 3 = (b ^ 6) ^ 2 := by ring
      _ = 6 ^ 2 := by rw [h6]
      _ = 36 := by norm_num
  by_contra hge
  push Not at hge
  have hpow := pow_le_pow_left₀ (by positivity) hge 3
  rw [hcube] at hpow
  norm_num at hpow

/-- Isolated-vertex boundary witness (`⊥` on `Fin 2`): `0` perfect matchings and degree-0 factor
`0! ^ (1 / 0) = 1`. -/
example :
    (Nat.card {M : (⊥ : SimpleGraph (Fin 2)).Subgraph // M.IsPerfectMatching} : ℝ) ≤
      ∏ v : Fin 2, (((⊥ : SimpleGraph (Fin 2)).degree v).factorial : ℝ) ^
        (1 / (2 * (((⊥ : SimpleGraph (Fin 2)).degree v : ℕ) : ℝ))) :=
  card_isPerfectMatching_le_prod_factorial_rpow (⊥ : SimpleGraph (Fin 2))

end CslibFrontierTests.PermanentBounds
