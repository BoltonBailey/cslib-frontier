/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Algorithms.Lean.Simplex.HirschLowerBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for the universal simplex pivot-rule superpolynomial lower bound

Exercises `CslibFrontier.Algorithms.Lean.Simplex.HirschLowerBound`:
1. Concrete unit-square `StandardLP` (`max x₀ + x₁` s.t. `0 ≤ x`, `I *ᵥ x ≤ 1`) over `ℚ`: both
   Bland's rule (`run`) and Dantzig's rule (`dantzigRun`) run out of fuel at `fuel = 1` and reach
   the optimal value `2` at `fuel = 2`, and its real, rational primal, and dictionary feasible
   regions are all bounded (`squareLP_bounded`);
2. Concrete negative boundary witness (`unboundedStripLP`: `max x` s.t. `0 ≤ x ≤ 1`, `0 ≤ y`):
   objective values are bounded above by `1`, while `feasibleSet`, `dict.feasibleSet`, and
   `realFeasibleSet` are all unbounded (`unboundedStripLP_obj_bounded_region_unbounded`),
   distinguishing feasible-region boundedness from objective boundedness;
3. Concrete non-vacuity checks for `universal_simplex_pivot_lower_bound`,
   `bland_superpolynomial_lower_bound`, and `dantzig_superpolynomial_lower_bound`, exhibiting an LP
   of size `n` with compact real feasible region and coordinatewise-bounded rational primal and
   dictionary feasible sets where every sound pivoting rule (including Bland's and Dantzig's rules)
   runs out of fuel on `fuel = n ^ 3`.
-/

public section

namespace CslibFrontierTests.Algorithms.Lean.Simplex.HirschLowerBound

open Cslib.Algorithms.Lean.Simplex Dictionary Filter Matrix Set

/-- Unit-square LP `max x₀ + x₁` subject to `0 ≤ x`, `I₂ *ᵥ x ≤ (1, 1)` over `ℚ`. -/
abbrev squareLP : StandardLP where
  dim := 2
  ineqs := 2
  A := 1
  b := fun _ => 1
  c := fun _ => 1
  rhs_nonneg := fun _ => zero_le_one

/-- Unbounded strip LP `max x₀` subject to `0 ≤ x₀ ≤ 1`, `0 ≤ x₁` over `ℚ`: objective values are
bounded above by `1`, while the feasible region is unbounded in `x₁`. -/
abbrev unboundedStripLP : StandardLP where
  dim := 2
  ineqs := 1
  A := Matrix.of ![![1, 0]]
  b := fun _ => 1
  c := ![1, 0]
  rhs_nonneg := fun _ => zero_le_one

/-- Whether a simplex run returned `.optimal` together with its objective constant. -/
@[expose] def optValue {ι K : Type*} : Outcome ι K → Option K
  | .optimal D => some D.objConst
  | .unbounded _ _ => none
  | .outOfFuel _ => none

/-- Bland's rule reaches optimum `2` on `squareLP` in `2` pivots and runs out of fuel at `1`. -/
theorem squareLP_bland :
    optValue (squareLP.dict.run 1) = none ∧ optValue (squareLP.dict.run 2) = some 2 := by
  decide +kernel

/-- Dantzig's rule reaches optimum `2` on `squareLP` in `2` pivots and runs out of fuel at `1`. -/
theorem squareLP_dantzig :
    optValue (squareLP.dict.dantzigRun 1) = none ∧
      optValue (squareLP.dict.dantzigRun 2) = some 2 := by
  decide +kernel

/-- Holding witness: `squareLP` has compact real feasible region `[0, 1]^2` and coordinatewise
bounded rational primal and dictionary feasible sets. -/
theorem squareLP_bounded :
    IsCompact squareLP.realFeasibleSet ∧ BddAbove squareLP.feasibleSet ∧
      BddAbove squareLP.dict.feasibleSet := by
  have hreal : squareLP.realFeasibleSet = Icc (0 : Fin 2 → ℝ) (fun _ => 1) := by
    ext y
    have hmap : (1 : Matrix (Fin 2) (Fin 2) ℚ).map (Rat.cast : ℚ → ℝ) = 1 :=
      Matrix.map_one (Rat.castHom ℝ) (map_zero _) (map_one _)
    have hcast : ((Rat.cast : ℚ → ℝ) ∘ fun _ : Fin 2 => (1 : ℚ)) = fun _ => (1 : ℝ) := by
      ext j; simp
    simp only [StandardLP.realFeasibleSet, squareLP, hmap, hcast, Matrix.one_mulVec,
      mem_ofPred_eq, mem_Icc]
  have hprimal : BddAbove squareLP.feasibleSet :=
    ⟨fun _ => 1, fun x hx => by
      simpa only [StandardLP.feasibleSet, squareLP, mem_ofPred_eq, Matrix.one_mulVec] using hx.2⟩
  exact ⟨hreal ▸ isCompact_Icc, hprimal, squareLP.bddAbove_dict_feasibleSet hprimal⟩

/-- Concrete check of `SoundPivotRule.runWith_lower_bound_of_pivotChain` and
`Dictionary.PivotChain.feasible_left` on `squareLP`: any feasible pivot chain to an optimal
dictionary needs at least `1` pivot (since `squareLP.dict` is not optimal), so any sound pivoting
rule needs fuel `≥ 1` and runs out of fuel at `fuel = 0`. -/
theorem squareLP_runWith_lower_bound_one
    (step : Dictionary (Fin (squareLP.dim + squareLP.ineqs)) ℚ → Step _)
    (hstep : SoundPivotRule step) :
    (∀ D', squareLP.dict.runWith step 0 = .optimal D' → (1 : ℝ) ≤ (0 : ℕ)) ∧
    ∃ D_out, squareLP.dict.runWith step 0 = .outOfFuel D_out := by
  have hchain : ∀ (k : ℕ) (D' : Dictionary (Fin (squareLP.dim + squareLP.ineqs)) ℚ),
      squareLP.dict.PivotChain D' k → (∀ j ∉ D'.basis, D'.objCoeff j ≤ 0) → (1 : ℝ) ≤ k := by
    intro k D' hch hopt
    have hk : k ≠ 0 := by
      rintro rfl
      obtain ⟨E, h0, hlast, -⟩ := hch
      have hEq : squareLP.dict = D' := h0.symm.trans (by simpa [Fin.last_zero] using hlast)
      have hnb : Fin.castAdd 2 (0 : Fin 2) ∉ squareLP.dict.basis := by decide
      have hpos : (0 : ℚ) < squareLP.dict.objCoeff (Fin.castAdd 2 0) := by decide
      exact not_le.mpr hpos (hEq ▸ hopt (Fin.castAdd 2 0) (hEq ▸ hnb))
    have _ := hch.feasible_left hk
    exact_mod_cast Nat.pos_of_ne_zero hk
  have hres := hstep.runWith_lower_bound_of_pivotChain squareLP.dict_feasible
    (squareLP.bddAbove_dict_value squareLP_bounded.2.1) hchain 0
  exact ⟨hres.1, hres.2 (by norm_num)⟩

/-- Failing witness: `unboundedStripLP` (`max x₀` s.t. `0 ≤ x₀ ≤ 1`, `0 ≤ x₁`) has a bounded
objective (`≤ 1`) yet unbounded rational primal, dictionary, and real feasible regions. -/
theorem unboundedStripLP_obj_bounded_region_unbounded :
    BddAbove (unboundedStripLP.dict.value '' unboundedStripLP.dict.feasibleSet) ∧
      ¬ BddAbove unboundedStripLP.feasibleSet ∧
      ¬ BddAbove unboundedStripLP.dict.feasibleSet ∧
      ¬ IsCompact unboundedStripLP.realFeasibleSet := by
  have hval : BddAbove (unboundedStripLP.dict.value '' unboundedStripLP.dict.feasibleSet) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := unboundedStripLP.exists_primal_of_mem_dict_feasibleSet hz
    have hrow0 : x 0 ≤ 1 := by
      have h0 := hx.2 0
      simpa [unboundedStripLP, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    change (slackDictionary unboundedStripLP.A unboundedStripLP.b unboundedStripLP.c).value
      (withSlack unboundedStripLP.A unboundedStripLP.b x) ≤ 1
    rw [value_withSlack]
    simpa [unboundedStripLP, dotProduct, Fin.sum_univ_two] using hrow0
  have hrayQ : ∀ t : ℚ, 0 ≤ t → (![0, t] : Fin 2 → ℚ) ∈ unboundedStripLP.feasibleSet := by
    intro t ht
    refine ⟨fun j => by fin_cases j <;> simp [ht], fun i => ?_⟩
    fin_cases i
    simp [unboundedStripLP, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hnotP : ¬ BddAbove unboundedStripLP.feasibleSet := by
    rintro ⟨u, hu⟩
    have hle := hu (hrayQ (max (u 1) 0 + 1) (by positivity)) 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hle
    linarith [le_max_left (u 1) 0]
  have hnotD : ¬ BddAbove unboundedStripLP.dict.feasibleSet := by
    rintro ⟨u, hu⟩
    let t : ℚ := max (u (Fin.castAdd 1 1)) 0 + 1
    have hmem : withSlack unboundedStripLP.A unboundedStripLP.b ![0, t] ∈
        unboundedStripLP.dict.feasibleSet :=
      (withSlack_mem_feasibleSet_iff unboundedStripLP.A unboundedStripLP.b
        unboundedStripLP.c ![0, t]).mpr (hrayQ t (by positivity))
    have hle := hu hmem (Fin.castAdd 1 1)
    rw [withSlack_castAdd] at hle
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, t] at hle
    linarith [le_max_left (u (Fin.castAdd 1 1)) 0]
  have hnotC : ¬ IsCompact unboundedStripLP.realFeasibleSet := by
    intro hc
    obtain ⟨R, -, hR⟩ := hc.isBounded.exists_pos_norm_le
    let y : Fin 2 → ℝ := ![0, max R 0 + 1]
    have hy : y ∈ unboundedStripLP.realFeasibleSet := by
      refine ⟨fun j => ?_, fun i => ?_⟩
      · fin_cases j
        · simp [y]
        · change (0 : ℝ) ≤ max R 0 + 1
          linarith [le_max_right R 0]
      · fin_cases i
        simp [unboundedStripLP, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hle : |y 1| ≤ R := (Real.norm_eq_abs (y 1) ▸ norm_le_pi_norm y 1).trans (hR y hy)
    have h1 : max R 0 + 1 ≤ |y 1| := by
      simpa [y] using le_abs_self (max R 0 + 1)
    linarith [le_max_left R 0]
  exact ⟨hval, hnotP, hnotD, hnotC⟩

/-- Non-vacuity check for `universal_simplex_pivot_lower_bound`: there exists a bounded rational
`StandardLP` with `dim + ineqs = n ≥ 2`, `0 < b`, compact real feasible region, coordinatewise
bounded rational primal and dictionary feasible sets, and `0 < objRange` on which every sound
pivoting rule runs out of fuel at `fuel = n ^ 3`. -/
theorem exists_cubic_barrier_all_sound_rules :
    ∃ (n : ℕ) (lp : StandardLP), 2 ≤ n ∧ lp.dim + lp.ineqs = n ∧ (∀ i, 0 < lp.b i) ∧
      IsCompact lp.realFeasibleSet ∧ BddAbove lp.feasibleSet ∧ BddAbove lp.dict.feasibleSet ∧
      0 < lp.objRange ∧
      ∀ (step : Dictionary (Fin (lp.dim + lp.ineqs)) ℚ → Step _) (_ : SoundPivotRule step),
        ∃ D_out, lp.dict.runWith step (n ^ 3) = .outOfFuel D_out := by
  obtain ⟨lp, hprops, -, -, hrule, -⟩ := universal_simplex_pivot_lower_bound
  obtain ⟨n, hn2, ⟨hsize, hb, hcomp, hbddP, hbddD, -, hrg⟩, hstep⟩ :=
    ((eventually_ge_atTop 2).and (hprops.and (hrule (4 : ℕ)))).exists
  refine ⟨n, lp n, hn2, hsize, hb, hcomp, hbddP, hbddD, hrg, fun step hs => ?_⟩
  have hlt : ((n ^ 3 : ℕ) : ℝ) < (n : ℝ) ^ (4 : ℝ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Nat.cast_pow]
    exact pow_lt_pow_right₀ (by exact_mod_cast hn2) (by decide)
  exact (hstep step hs (n ^ 3)).2 hlt

/-- Non-vacuity checks for `bland_superpolynomial_lower_bound` and
`dantzig_superpolynomial_lower_bound`, including feasible-region boundedness. -/
theorem exists_cubic_barrier_bland_and_dantzig :
    (∃ (n : ℕ) (lp : StandardLP), 2 ≤ n ∧ lp.dim + lp.ineqs = n ∧
      IsCompact lp.realFeasibleSet ∧ BddAbove lp.feasibleSet ∧ BddAbove lp.dict.feasibleSet ∧
      ∃ D_out, lp.dict.run (n ^ 3) = .outOfFuel D_out) ∧
    (∃ (n : ℕ) (lp : StandardLP), 2 ≤ n ∧ lp.dim + lp.ineqs = n ∧
      IsCompact lp.realFeasibleSet ∧ BddAbove lp.feasibleSet ∧ BddAbove lp.dict.feasibleSet ∧
      ∃ D_out, lp.dict.dantzigRun (n ^ 3) = .outOfFuel D_out) := by
  constructor
  · obtain ⟨lp, hprops, -, hrun⟩ := bland_superpolynomial_lower_bound
    obtain ⟨n, hn2, ⟨hsize, -, hcomp, hbddP, hbddD⟩, hr⟩ :=
      ((eventually_ge_atTop 2).and (hprops.and (hrun (4 : ℕ)))).exists
    have hlt : ((n ^ 3 : ℕ) : ℝ) < (n : ℝ) ^ (4 : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Nat.cast_pow]
      exact pow_lt_pow_right₀ (by exact_mod_cast hn2) (by decide)
    exact ⟨n, lp n, hn2, hsize, hcomp, hbddP, hbddD, (hr (n ^ 3)).2 hlt⟩
  · obtain ⟨lp, hprops, -, hrun⟩ := dantzig_superpolynomial_lower_bound
    obtain ⟨n, hn2, ⟨hsize, -, hcomp, hbddP, hbddD⟩, hr⟩ :=
      ((eventually_ge_atTop 2).and (hprops.and (hrun (4 : ℕ)))).exists
    have hlt : ((n ^ 3 : ℕ) : ℝ) < (n : ℝ) ^ (4 : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Nat.cast_pow]
      exact pow_lt_pow_right₀ (by exact_mod_cast hn2) (by decide)
    exact ⟨n, lp n, hn2, hsize, hcomp, hbddP, hbddD, (hr (n ^ 3)).2 hlt⟩

end CslibFrontierTests.Algorithms.Lean.Simplex.HirschLowerBound
