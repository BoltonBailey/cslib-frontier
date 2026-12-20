/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.FineGrained.PPSZ.General
import CslibFrontier.Foundations.GroupTheory.Perm.Counting
import CslibFrontier.Foundations.MeasureTheory.Integral.UnitInterval
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues

/-!
# Tests for PPSZ placement, unique/isolated/general bounds, and limit exponents

Covers the depth recursion `qbar`, Beta and placement integrals, Harris inequality, uniquely
satisfiable and 2-isolated 3-CNF formulas, Hertli's cost for general satisfiable instances, and
the asymptotic constants `μ_k`, `R`, `S`, and `R3`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.PPSZAnalysis

open Finset Cslib.Logic.PL Cslib.Complexity.PPSZ Cslib.Combinatorics.BernoulliSubset
open Cslib.ForMathlib.MeasureTheory (integral_sum_mul_pow integral_pow_mul_one_sub_pow)

/-! ### Shared 3-CNF benchmark formulas -/

/-- The seven clauses on three variables uniquely satisfied by `x₀ = x₁ = x₂ = true`. -/
private def φUnique3 : CNF (Fin 3) :=
  [[(0, true), (1, true), (2, true)], [(0, true), (1, true), (2, false)],
    [(0, true), (1, false), (2, true)], [(0, true), (1, false), (2, false)],
    [(0, false), (1, true), (2, true)], [(0, false), (1, true), (2, false)],
    [(0, false), (1, false), (2, true)]]

private theorem φUnique3_sat : φUnique3.eval (fun _ => true) = true := by decide

private theorem φUnique3_len : ∀ c ∈ φUnique3, c.length ≤ 3 := by decide

private theorem φUnique3_unique : ∀ τ, φUnique3.eval τ = true → τ = fun _ => true := by
  have key : ∀ a b c : Bool, φUnique3.eval ![a, b, c] = true → a = true ∧ b = true ∧ c = true := by
    decide
  intro τ h
  have hτ : τ = ![τ 0, τ 1, τ 2] := by
    funext i
    fin_cases i <;> rfl
  rw [hτ] at h
  obtain ⟨h0, h1, h2⟩ := key _ _ _ h
  funext i
  fin_cases i <;> assumption

/-- Six clauses on 3 variables satisfied by all-true and all-false (each 2-isolated). -/
private def ψTwoSol : CNF (Fin 3) :=
  [[(0, true), (1, true), (2, false)], [(0, true), (1, false), (2, true)],
    [(0, true), (1, false), (2, false)], [(0, false), (1, true), (2, true)],
    [(0, false), (1, true), (2, false)], [(0, false), (1, false), (2, true)]]

private theorem ψTwoSol_true : ψTwoSol.eval (fun _ => true) = true := by decide

private theorem ψTwoSol_false : ψTwoSol.eval (fun _ => false) = true := by decide

private theorem ψTwoSol_sat : ψTwoSol.Satisfiable := ⟨_, ψTwoSol_true⟩

private theorem ψTwoSol_len : ∀ c ∈ ψTwoSol, c.length ≤ 3 := by decide

/-! ### Placement integrals, `qbar`, and Harris inequality -/

section Placement

example : qbar 3 1 < qbar 3 2 ∧ qbar 3 2 < qbar 2 1 := by
  rw [qbar_three_two, qbar_one (by norm_num), qbar_one (by norm_num)]
  norm_num

example : qbar 4 2 = 39653 / 120120 := by
  let c : ℕ → ℝ := fun i => [0, 0, 0, 1, 0, 3, -3, 3, -6, 4, -3, 3, -1].getD i 0
  rw [qbar, intervalIntegral.integral_congr (g := fun r => ∑ i ∈ range 13, c i * r ^ i)
    fun r _ => by
      simp only [Q_succ, Q_zero, sum_range_succ, sum_range_zero, c, List.getD_cons_succ,
        List.getD_cons_zero]
      ring, integral_sum_mul_pow]
  norm_num [sum_range_succ, c]

example : ∫ r in (0 : ℝ)..1, r ^ 2 * (1 - r) ^ 3 = 1 / 60 := by
  rw [integral_pow_mul_one_sub_pow]
  norm_num [Nat.factorial]

example : #(univ.filter fun π : Equiv.Perm (Fin 3) => placedBefore π 0 = {1}) = 1 := by
  rw [show (univ.filter fun π : Equiv.Perm (Fin 3) => placedBefore π 0 = {1}) =
        univ.filter fun π => univ.filter (fun j => π.symm j < π.symm 0) = {1} from by
      ext π
      simp only [mem_filter, mem_univ, true_and]
      rfl,
    Equiv.Perm.card_filter_symm_lt_symm_eq (by decide)]
  rfl

example : #(univ.filter fun π : Equiv.Perm (Fin 3) => placedBefore π 0 = ∅) * (3 * 1) = 6 := by
  simpa [Nat.factorial] using
    card_filter_placedBefore_mul_choose (n := 3) (x := 0) (S := ∅) (by simp)

-- Variable `1` comes before `0` in half of the orders, by the placement integral.
example : #(univ.filter fun π : Equiv.Perm (Fin 3) => (1 : Fin 3) ∈ placedBefore π 0) = 3 := by
  have h := card_filter_placedBefore_div_factorial_eq_integral (0 : Fin 3) fun S => 1 ∈ S
  rw [intervalIntegral.integral_congr (g := fun r => r ^ 1 * (1 - r) ^ 0) fun r _ => by
      simpa using bernProb_mem (by decide),
    integral_pow_mul_one_sub_pow] at h
  norm_num [Nat.factorial] at h
  have : (#(univ.filter fun π : Equiv.Perm (Fin 3) => (1 : Fin 3) ∈ placedBefore π 0) : ℝ) = 3 := by
    linarith
  exact_mod_cast this

example {U : Finset ℕ} {v : ℕ} (hv : v ∈ U) (r : ℝ) : bernProb U r (fun S => v ∈ S) = r := by
  rw [bernProb_eq_bernoulliAverage]
  refine Eq.trans ?_ (Cslib.BitString.bernoulliAverage_coordinate r (⟨v, hv⟩ : U))
  congr 1 with s : 1
  have h : v ∈ ({i | s i} : Finset U).map (Function.Embedding.subtype (· ∈ U)) ↔ s ⟨v, hv⟩ := by
    simp [hv]
  simp only [h]

example {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    r * r ≤ bernProb (univ : Finset (Fin 3)) r fun S => 1 ∈ S ∧ 2 ∈ S := by
  have h := bernProb_mul_le_of_monotone (univ : Finset (Fin 3)) hr.1 hr.2
    (P := fun S => (1 : Fin 3) ∈ S) (Q := fun S => (2 : Fin 3) ∈ S)
    (fun _ _ h h1 => h h1) (fun _ _ h h2 => h h2)
  rwa [bernProb_mem (mem_univ _), bernProb_mem (mem_univ _)] at h

example {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    Q 3 1 r ≤ bernProb (univ : Finset (Fin 3)) r
      fun S => ∀ i ∈ ({1, 2} : Finset (Fin 3)), id i ∈ S ∨ False :=
  Q_succ_le_bernoulliProb_forall_or hr (fun i _ => mem_univ _) (fun _ _ _ _ _ h => h)
    (fun _ _ _ => Iff.rfl) (by decide) fun _ _ => by simp

end Placement

/-! ### Unique, isolated, and general satisfiable 3-CNF bounds -/

section UniqueAndGeneral

example : (2 : ℝ) ^ (-(39 / 70 * 3 : ℝ)) ≤ ((round φUnique3 3) fun _ => some true).toReal := by
  exact_mod_cast round_success_of_unique_three le_rfl φUnique3_sat φUnique3_unique φUnique3_len

example : (2 : ℝ) ^ (-(2 / 3 * 3 : ℝ)) ≤ ((round φUnique3 1) fun _ => some true).toReal := by
  have h := round_success_of_unique (h := 1) (w := 1) φUnique3_sat φUnique3_unique φUnique3_len
    (by decide)
  rw [qbar_one (by norm_num)] at h
  convert h using 3
  norm_num

example (x : Fin 3) :
    (31 / 70 : ℝ) ≤ ((univ.filter fun π : Equiv.Perm (Fin 3) =>
      Forced φUnique3 3 (fun _ => true) π x).card : ℝ) / Nat.factorial 3 :=
  qbar_three_two ▸ qbar_le_card_filter_forced_div_factorial φUnique3_sat
    (isIsolated_of_unique φUnique3_unique 2) φUnique3_len (by decide) x

-- `ψTwoSol` is 2-isolated but not 3-isolated, and has no frozen variables at the start.
private theorem ψTwoSol_isolated : IsIsolated ψTwoSol (fun _ => true) 2 := by
  unfold IsIsolated
  decide

example : ¬IsIsolated ψTwoSol (fun _ => true) 3 := fun h =>
  h univ univ_nonempty (by decide) (by decide)

example : (2 : ℝ) ^ (-(39 / 70 * 3 : ℝ)) ≤ ((round ψTwoSol 3) fun _ => some true).toReal := by
  have h := round_success_of_isolated (w := 3) ψTwoSol_true ψTwoSol_isolated ψTwoSol_len (by decide)
  rw [qbar_three_two] at h
  convert h using 3
  norm_num

private theorem not_frozen_ψTwoSol (x : Fin 3) : ¬Frozen ψTwoSol (fun _ => none) x := fun h => by
  simpa using h.2 (fun _ => true) (fun _ => false) ⟨fun _ _ h => (by cases h), ψTwoSol_true⟩
    ⟨fun _ _ h => (by cases h), ψTwoSol_false⟩

example (w : ℕ) (p : ℝ) : totalCost ψTwoSol w p (fun _ => none) = 3 * p := by
  unfold totalCost
  rw [sum_congr rfl fun x _ => cost_of_not_frozen (not_frozen_ψTwoSol x) rfl, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

example : (2 : ℝ) ^ (-(39 / 70 * 3 : ℝ)) ≤
    ∑ σ ∈ univ.filter (fun σ => ψTwoSol.eval σ = true),
      ((round ψTwoSol 3) fun x => some (σ x)).toReal := by
  exact_mod_cast round_success_of_satisfiable_three le_rfl ψTwoSol_sat ψTwoSol_len

example : (2 : ℝ) ^ (-((1 - 1 / 4) * 3 : ℝ)) ≤
    ∑ σ ∈ univ.filter (fun σ => ψTwoSol.eval σ = true),
      ((round ψTwoSol 1) fun x => some (σ x)).toReal := by
  have h := round_success_of_satisfiable (k := 4) (h := 1) (w := 1) (by norm_num) ψTwoSol_sat
    (fun c hc => (ψTwoSol_len c hc).trans (by norm_num)) (by decide)
  rw [qbar_one (by norm_num)] at h
  exact_mod_cast h

example : 1 - 1 / (2 * Real.log 2) ≤ 39 / 70 := by
  have h := one_sub_one_div_two_mul_log_two_le_one_sub_qbar (k := 3) le_rfl 2
  rwa [qbar_three_two, show (1 : ℝ) - 31 / 70 = 39 / 70 by norm_num] at h

example (w : ℕ) : (2 : ℝ) ^ (-(1 * 3 : ℝ)) ≤
    ∑ σ ∈ univ.filter (fun σ => ψTwoSol.eval σ = true),
      ((round ψTwoSol w) fun x => some (σ x)).toReal := by
  have hp : 1 - 1 / (2 * Real.log 2) ≤ (1 : ℝ) := by
    have : 0 < 1 / (2 * Real.log 2) := by have := Real.log_pos one_lt_two; positivity
    linarith
  exact_mod_cast round_success_ge_of_guess_le hp ψTwoSol_sat fun _ _ _ _ _ => guessProb_le_one

example : ∃ w : ℕ, (2 : ℝ) ^ (-((1 - mu 3 / ((3 : ℕ) - 1 : ℝ) + 1 / 100) * 3)) ≤
    ∑ σ ∈ univ.filter (fun σ => ψTwoSol.eval σ = true),
      ((round ψTwoSol w) fun x => some (σ x)).toReal := by
  obtain ⟨w, hw⟩ := round_success_limit le_rfl (1 / 100) (by norm_num)
  exact ⟨w, by exact_mod_cast hw 3 ψTwoSol ψTwoSol_sat ψTwoSol_len⟩

end UniqueAndGeneral

/-! ### Limit constants `μ_k`, `R`, `S`, and `R3` -/

section LimitAndGeneralK

example : 0.38 < 2 * Real.log 2 - 1 ∧ 2 * Real.log 2 - 1 < 0.39 :=
  ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩

example : qbar 3 2 < 2 - 2 * Real.log 2 := by
  rw [qbar_three_two]
  linarith [Real.log_two_lt_d9]

example : R3 0 = 0 ∧ R3 (1 / 3) = 1 / 4 ∧ R3 (3 / 4) = 1 := by
  norm_num [R3]

example : mu 3 / ((3 : ℝ) - 1) = 2 - 2 * Real.log 2 := by
  rw [mu_three]
  ring

-- `μ_2 = ∑_{j ≥ 1} 1 / (j (j + 1)) = 1`: telescoping sum.
example : mu 2 = 1 := by
  have h : HasSum (fun j : ℕ => 1 / (((j : ℝ) + 1) * ((j : ℝ) + 1 + 1 / ((2 : ℕ) - 1)))) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => by positivity)]
    have hs : ∀ n : ℕ, ∑ j ∈ range n,
        1 / (((j : ℝ) + 1) * ((j : ℝ) + 1 + 1 / ((2 : ℕ) - 1))) = 1 - 1 / ((n : ℝ) + 1) := by
      intro n
      induction n with
      | zero => norm_num
      | succ n ih =>
        rw [sum_range_succ, ih]
        push_cast
        field_simp
        ring
    simp_rw [hs]
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).const_sub (1 : ℝ)
  exact h.tsum_eq

example {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) : R 2 r = 1 := by
  have h := R_eq (k := 2) (Set.Ioc_subset_Icc_self hr)
  norm_num at h
  nlinarith [hr.1]

private theorem mu_four_le : mu 4 ≤ Real.pi ^ 2 / 6 := by
  have hz : HasSum (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
    simpa using h
  rw [← hz.tsum_eq, mu]
  refine (summable_mu (k := 4) (by norm_num)).tsum_le_tsum (fun j => ?_) hz.summable
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  refine one_div_le_one_div_of_le (by positivity) ?_
  norm_num
  nlinarith

-- `0.35 < μ_4 / 3 < 0.55` and `μ_4 / 3 < μ_3 / 2`.
example : 0.35 < mu 4 / ((4 : ℝ) - 1) ∧ mu 4 / ((4 : ℝ) - 1) < 0.55 ∧
    mu 4 / ((4 : ℝ) - 1) < mu 3 / ((3 : ℝ) - 1) := by
  have hlow : 0.35 < mu 4 / ((4 : ℝ) - 1) := by
    have h := (summable_mu (k := 4) (by norm_num)).sum_le_tsum (range 3) fun j _ => by positivity
    rw [← mu] at h
    norm_num [sum_range_succ] at h ⊢
    linarith
  have hpi : Real.pi ^ 2 < 9.87 := by nlinarith [Real.pi_lt_d4, Real.pi_pos]
  have h4 := mu_four_le
  refine ⟨hlow, by norm_num; linarith, ?_⟩
  rw [mu_three]
  nlinarith [Real.pi_lt_d4, Real.pi_pos, Real.log_two_lt_d9]

example : R 3 (1 / 3) = 1 / 4 := by
  rw [R_three ⟨by norm_num, by norm_num⟩]
  norm_num [R3]

example : S 4 0 = 0 := by
  rw [S, Real.zero_rpow (by norm_num)]
  norm_num

-- The general-`k` headline for `k = 3` matches `Limit.lean`, and instantiates at `k = 3, 4`.
example : ∀ ε > 0, ∃ w : ℕ, ∀ (n : ℕ) (φ : CNF (Fin n)) (σ : Fin n → Bool), φ.eval σ = true →
    (∀ τ, φ.eval τ = true → τ = σ) → (∀ c ∈ φ, c.length ≤ 3) →
    (2 : ℝ) ^ (-((2 * Real.log 2 - 1 + ε) * n)) ≤ ((round φ w) fun x => some (σ x)).toReal := by
  have h := round_success_unique_limit (k := 3) (by norm_num)
  rw [show (1 : ℝ) - mu 3 / (((3 : ℕ) : ℝ) - 1) = 2 * Real.log 2 - 1 by
    rw [mu_three]
    push_cast
    ring] at h
  exact h

example : ∃ w : ℕ, (2 : ℝ) ^ (-((2 * Real.log 2 - 1 + 1 / 100) * 3)) ≤
    ((round φUnique3 w) fun _ => some true).toReal := by
  obtain ⟨w, hw⟩ := round_success_unique_three_limit (1 / 100) (by norm_num)
  refine ⟨w, ?_⟩
  exact_mod_cast hw 3 φUnique3 (fun _ => true) φUnique3_sat φUnique3_unique φUnique3_len

example : ∃ w : ℕ, (2 : ℝ) ^ (-((1 - mu 4 / (((4 : ℕ) : ℝ) - 1) + 1 / 100) * 3)) ≤
    ((round φUnique3 w) fun _ => some true).toReal := by
  obtain ⟨w, hw⟩ := round_success_unique_limit (k := 4) (by norm_num) (1 / 100) (by norm_num)
  refine ⟨w, ?_⟩
  exact_mod_cast hw 3 φUnique3 (fun _ => true) φUnique3_sat φUnique3_unique
    fun c hc => (φUnique3_len c hc).trans (by norm_num)

end LimitAndGeneralK

end CslibFrontierTests.PPSZAnalysis
