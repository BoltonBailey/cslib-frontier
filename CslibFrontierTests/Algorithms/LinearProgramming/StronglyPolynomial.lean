/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.Pivot
public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.PrimalDual
public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.RAM
public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.SupportRecovery
public import CslibFrontier.Init
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Rational LP Tests for Strongly Polynomial LP Core Engine

Concrete non-vacuity witnesses and rational evaluations covering the Layer-A components in
`CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial`:

1. Exact division-free Bird determinants (`Elimination.determinant`), rank-deficient `2 × 3`
   column-basis extraction (`Elimination.columnBasis`), and Cramer solving (`Elimination.solve`)
   on concrete `2 × 2` and `2 × 3` rational matrices.
2. Two-call primal–dual optimization reduction (`finish` and `optimize`), exercising all three
   branches (`infeasible`, `optimal` with objective value `22 / 5`, and `unbounded`) on concrete
   rational LPs and verifying the `≤ 2` feasibility-call bound.
3. Exact `(m + 1)`-query witness recovery (`solveLP`) on concrete feasible and infeasible rational
   systems, certifying primal feasibility and normalized sparse Farkas certificates (`b ⬝ᵥ y = -1`,
   `|supp y| ≤ A.rank + 1`).
4. Concrete rational Frank–Wolfe trajectory (`fwIterate`, `fwEnergy`) on a non-diagonal rank-1
   projector showing 3-step descent from `1 / 32` to `1 / 72`, underflow and approximation bounds
   for dyadic exponential rounding (`roundedPower`), executable `decide` checks on `dyadicSearch`
   and `RAM.polyBound`, and scalar/address `RAM.Trace` execution with explicit `scalarBound` at
   every trace state.
-/

public section

namespace CslibFrontierTests.Algorithms.LinearProgramming.StronglyPolynomial

open Matrix
open Cslib.Algorithms.LinearProgramming.StronglyPolynomial
open Cslib.Algorithms.LinearProgramming.StronglyPolynomial.RAM
open scoped Matrix

/-! ### 1. Exact Bird determinant, column-basis extraction, and Cramer linear solver -/

/-- Exact division-free determinant of `!![3, 1; 1, 2]` over `ℚ` equals `5`. -/
theorem ex_bird_det_two : Elimination.determinant !![(3 : ℚ), 1; 1, 2] = 5 := by
  rw [Elimination.determinant_eq]
  norm_num [Matrix.det_fin_two]

/-- `Elimination.columnBasis` extracts a rank-2 column basis of the `2 × 3` matrix
`!![1, 2, 3; 2, 4, 7]`, and `Elimination.solve` recovers a solution to `A *ᵥ x = ![5, 11]`. -/
example :
    let A : Matrix (Fin 2) (Fin 3) ℚ := !![1, 2, 3; 2, 4, 7]
    (Elimination.columnBasis A).length = 2 ∧
      ∃ x : Fin 3 → ℚ, Elimination.solve A ![5, 11] = some x ∧ A *ᵥ x = ![5, 11] := by
  intro A
  have hli : LinearIndependent ℚ (A.submatrix id ![0, 2]).col := by
    apply Matrix.linearIndependent_cols_of_det_ne_zero
    norm_num [A, Matrix.det_fin_two]
  have hge : 2 ≤ A.rank := by
    have hcard : 2 ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range A.col)) := by
      calc
        2 = Module.finrank ℚ (Submodule.span ℚ (Set.range (A.submatrix id ![0, 2]).col)) := by
          simpa using (finrank_span_eq_card hli).symm
        _ ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range A.col)) := by
          apply Submodule.finrank_mono
          apply Submodule.span_mono
          rintro _ ⟨j, rfl⟩
          exact ⟨(![0, 2] : Fin 2 → Fin 3) j, rfl⟩
    simpa only [Matrix.finrank_span_range_col] using hcard
  have hle : A.rank ≤ 2 := by
    simpa only [Fintype.card_fin] using Matrix.rank_le_card_height A
  have hrank : A.rank = 2 := le_antisymm hle hge
  have hex : ∃ x : Fin 3 → ℚ, A *ᵥ x = ![5, 11] := by
    refine ⟨![2, 0, 1], ?_⟩
    funext i
    fin_cases i <;> norm_num [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  obtain ⟨x, hx⟩ := Elimination.solve_complete A ![5, 11] hex
  exact ⟨(Elimination.columnBasis_length A).trans hrank, x, hx, Elimination.solve_sound A _ _ hx⟩

/-- `Elimination.solve` recovers the unique solution `(8 / 5, 6 / 5)` of
`x₀ + 2 x₁ = 4, 3 x₀ + x₁ = 6`. -/
example : ∃ x : Fin 2 → ℚ,
    Elimination.solve !![(1 : ℚ), 2; 3, 1] ![4, 6] = some x ∧
    x 0 = 8 / 5 ∧ x 1 = 6 / 5 := by
  have hex : ∃ x : Fin 2 → ℚ, !![(1 : ℚ), 2; 3, 1] *ᵥ x = ![4, 6] := by
    refine ⟨![8 / 5, 6 / 5], ?_⟩
    funext i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  obtain ⟨x, hx⟩ := Elimination.solve_complete !![(1 : ℚ), 2; 3, 1] ![4, 6] hex
  have hsol := Elimination.solve_sound _ _ _ hx
  have h0 : x 0 + 2 * x 1 = 4 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hsol 0
  have h1 : 3 * x 0 + x 1 = 6 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hsol 1
  refine ⟨x, hx, ?_, ?_⟩ <;> linarith

/-! ### 2. Primal–dual two-call reduction: all three branches of `optimize` and `finish` -/

private theorem classicalInfeasibleExists {R C : Type} [Fintype R] [Fintype C]
    (eR : R ≃ Fin (Fintype.card R)) (eC : C ≃ Fin (Fintype.card C))
    (M : Matrix R C ℚ) (r : R → ℚ) (h : ¬ ∃ x, M *ᵥ x ≤ r) :
    ∃ y' : Fin (Fintype.card R) → ℚ,
      0 ≤ y' ∧ (M.submatrix eR.symm eC.symm)ᵀ *ᵥ y' = 0 ∧ (r ∘ eR.symm) ⬝ᵥ y' = -1 ∧
        (Finset.univ.filter fun i => y' i ≠ 0).card ≤ (M.submatrix eR.symm eC.symm).rank + 1 := by
  refine (sparse_alternative (M.submatrix eR.symm eC.symm) (r ∘ eR.symm)).resolve_left ?_
  rintro ⟨x', hx'⟩
  refine h ⟨x' ∘ eC, fun i => ?_⟩
  have hi := hx' (eR i)
  simpa only [Function.comp_apply, Equiv.symm_apply_apply, Matrix.mulVec, dotProduct,
    Matrix.submatrix_apply, ← eC.sum_comp] using hi

private theorem classicalInfeasibleCert {R C : Type} [Fintype R] [Fintype C]
    (eR : R ≃ Fin (Fintype.card R)) (eC : C ≃ Fin (Fintype.card C))
    (M : Matrix R C ℚ) (r : R → ℚ) (y' : Fin (Fintype.card R) → ℚ)
    (hy' : 0 ≤ y' ∧ (M.submatrix eR.symm eC.symm)ᵀ *ᵥ y' = 0 ∧ (r ∘ eR.symm) ⬝ᵥ y' = -1 ∧
      (Finset.univ.filter fun i => y' i ≠ 0).card ≤ (M.submatrix eR.symm eC.symm).rank + 1) :
    SparseCertificate M r (y' ∘ eR) := by
  classical
  obtain ⟨hy'0, hy'A, hy'b, hy'sp⟩ := hy'
  refine ⟨fun i => hy'0 (eR i), ?_, ?_, ?_⟩
  · funext j
    have hj := congrFun hy'A (eC j)
    simpa only [Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.submatrix_apply, Function.comp_apply, Equiv.symm_apply_apply, ← eR.sum_comp] using hj
  · have hb : r ⬝ᵥ (y' ∘ eR) = (r ∘ eR.symm) ⬝ᵥ y' := by
      simpa only [dotProduct, Function.comp_apply, Equiv.apply_symm_apply] using
        (eR.symm.sum_comp fun i => r i * (y' ∘ eR) i).symm
    rw [hb, hy'b]
    norm_num
  · have hcard : (Finset.univ.filter fun i : R => (y' ∘ eR) i ≠ 0).card =
        (Finset.univ.filter fun i : Fin (Fintype.card R) => y' i ≠ 0).card := by
      refine Finset.card_bij (fun i _ => eR i) (fun i hi => ?_) (fun _ _ _ _ h => eR.injective h)
        (fun k hk => ⟨eR.symm k, ?_, eR.apply_symm_apply k⟩)
      · simpa using hi
      · simpa using hk
    have hrank : (M.submatrix eR.symm eC.symm).rank = M.rank := by
      rw [← Matrix.reindex_apply, Matrix.rank_reindex]
    omega

private noncomputable def classicalFeasibilitySolver {R C : Type} [Fintype R] [Fintype C]
    (M : Matrix R C ℚ) (r : R → ℚ) : FeasibilityReply M r :=
  open Classical in
  if h : ∃ x, M *ᵥ x ≤ r then .feasible h.choose h.choose_spec
  else
    let eR := Fintype.equivFin R
    let eC := Fintype.equivFin C
    let hcert := classicalInfeasibleExists eR eC M r h
    .infeasible (hcert.choose ∘ eR)
      (classicalInfeasibleCert eR eC M r hcert.choose hcert.choose_spec)

private theorem ex_opt_primal :
    !![(1 : ℚ), 2; 3, 1; -1, 0; 0, -1] *ᵥ ![(8 / 5 : ℚ), 6 / 5] ≤ ![4, 6, 0, 0] := by
  intro i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem ex_opt_dual :
    !![(1 : ℚ), 2; 3, 1; -1, 0; 0, -1]ᵀ *ᵥ ![(1 / 5 : ℚ), 3 / 5, 0, 0] = ![2, 1] := by
  funext j
  fin_cases j <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- `finish` and `optimize` on `max 2 x₀ + x₁` s.t. `x₀ + 2 x₁ ≤ 4`, `3 x₀ + x₁ ≤ 6`, `x ≥ 0`:
both yield `OptimizationReply.optimal` with exact optimal value `22 / 5` in at most `2` calls. -/
example :
    let A : Matrix (Fin 4) (Fin 2) ℚ := !![1, 2; 3, 1; -1, 0; 0, -1]
    let b : Fin 4 → ℚ := ![4, 6, 0, 0]
    let c : Fin 2 → ℚ := ![2, 1]
    let z : Fin 2 ⊕ Fin 4 → ℚ := Sum.elim ![8 / 5, 6 / 5] ![1 / 5, 3 / 5, 0, 0]
    let res := (optimize A b c).run classicalFeasibilitySolver
    (∃ hz : jointMatrix A b c *ᵥ z ≤ jointRhs b c,
      match finish A b c ![8 / 5, 6 / 5] ex_opt_primal (.feasible z hz) with
      | .optimal _ _ val _ _ _ _ _ _ _ => val = 22 / 5
      | _ => False) ∧
    res.2 ≤ 2 ∧
    match res.1 with
    | .optimal _ _ val _ _ _ _ _ _ _ => val = 22 / 5
    | _ => False := by
  intro A b c z res
  have hz : jointMatrix A b c *ᵥ z ≤ jointRhs b c := by
    rw [joint_feasible_iff]
    refine ⟨ex_opt_primal, ?_, ex_opt_dual, ?_⟩
    · intro i; fin_cases i <;> norm_num [z]
    · norm_num [b, c, z, dotProduct, Fin.sum_univ_two, Fin.sum_univ_four]
  refine ⟨⟨hz, ?_⟩, optimize_calls_le_two A b c classicalFeasibilitySolver, ?_⟩
  · change c ⬝ᵥ ![(8 / 5 : ℚ), 6 / 5] = 22 / 5
    norm_num [c, dotProduct, Fin.sum_univ_two]
  · cases hres : res.1 with
    | infeasible y hy => exact False.elim (hy.excludes ![8 / 5, 6 / 5] ex_opt_primal)
    | optimal x y val hx hy hdual hpx hdy hmax hmin =>
      have hge : 22 / 5 ≤ val := by
        have h1 := hmax ![8 / 5, 6 / 5] ex_opt_primal
        have h2 : c ⬝ᵥ ![(8 / 5 : ℚ), 6 / 5] = 22 / 5 := by
          norm_num [c, dotProduct, Fin.sum_univ_two]
        linarith
      have hle : val ≤ 22 / 5 := by
        have h1 := hmin ![1 / 5, 3 / 5, 0, 0] (by intro i; fin_cases i <;> norm_num) ex_opt_dual
        have h2 : b ⬝ᵥ ![(1 / 5 : ℚ), 3 / 5, 0, 0] = 22 / 5 := by
          norm_num [b, dotProduct, Fin.sum_univ_four]
        linarith
      exact le_antisymm hle hge
    | unbounded x₀ v hx₀ hray hgain =>
      obtain ⟨x, hx, hgt⟩ := ray_exceeds A b c x₀ v hx₀ hray hgain (22 / 5)
      have hbd := weak_duality_transpose hx (by intro i; fin_cases i <;> norm_num) ex_opt_dual
      have h2 : b ⬝ᵥ ![(1 / 5 : ℚ), 3 / 5, 0, 0] = 22 / 5 := by
        norm_num [b, dotProduct, Fin.sum_univ_four]
      linarith

/-- `optimize` on the infeasible LP `x ≤ 0, -x ≤ -1` returns `OptimizationReply.infeasible` in
at most `2` calls. -/
example :
    let A : Matrix (Fin 2) (Fin 1) ℚ := !![1; -1]
    let b : Fin 2 → ℚ := ![0, -1]
    let c : Fin 1 → ℚ := ![1]
    let res := (optimize A b c).run classicalFeasibilitySolver
    res.2 ≤ 2 ∧
    match res.1 with
    | .infeasible y _ => SparseCertificate A b y
    | _ => False := by
  intro A b c res
  refine ⟨optimize_calls_le_two A b c classicalFeasibilitySolver, ?_⟩
  cases hres : res.1 with
  | infeasible y hy => exact hy
  | optimal x _ _ hx _ _ _ _ _ _ =>
    have h0 : x 0 ≤ 0 := by simpa [A, b, Matrix.mulVec, dotProduct] using hx 0
    have h1 : -x 0 ≤ -1 := by simpa [A, b, Matrix.mulVec, dotProduct] using hx 1
    linarith
  | unbounded x₀ _ hx₀ _ _ =>
    have h0 : x₀ 0 ≤ 0 := by simpa [A, b, Matrix.mulVec, dotProduct] using hx₀ 0
    have h1 : -x₀ 0 ≤ -1 := by simpa [A, b, Matrix.mulVec, dotProduct] using hx₀ 1
    linarith

/-- `optimize` on the unbounded LP `max x` s.t. `-x ≤ 0` returns `OptimizationReply.unbounded`
with a unit-gain recession ray `v` (`v 0 = 1`) in at most `2` calls. -/
example :
    let A : Matrix (Fin 1) (Fin 1) ℚ := !![-1]
    let b : Fin 1 → ℚ := ![0]
    let c : Fin 1 → ℚ := ![1]
    let res := (optimize A b c).run classicalFeasibilitySolver
    res.2 ≤ 2 ∧
    match res.1 with
    | .unbounded _ v _ _ _ => v 0 = 1
    | _ => False := by
  intro A b c res
  refine ⟨optimize_calls_le_two A b c classicalFeasibilitySolver, ?_⟩
  cases hres : res.1 with
  | infeasible y hy =>
    exact False.elim (hy.excludes ![0] (by intro i; fin_cases i; norm_num [A, b, Matrix.mulVec]))
  | optimal _ y _ _ hy hdual _ _ _ _ =>
    have hy0 : 0 ≤ y 0 := hy 0
    have hd0 : -y 0 = 1 := by simpa [A, c, Matrix.mulVec, dotProduct] using congrFun hdual 0
    linarith
  | unbounded _ v _ _ hgain =>
    simpa [c, dotProduct] using hgain

/-! ### 3. Concrete `(m + 1)`-query witness recovery (`solveLP`): feasible and infeasible -/

/-- Feasible `solveLP`: on `x₀ + 2 x₁ ≤ 4, 3 x₀ + x₁ ≤ 6`, `solveLP` makes exactly `3`
subspace decisions and returns a verified primal feasible point `x`. -/
example (decide : Presentation ℚ 3 → Bool)
    (horacle : ∀ u, decide u = true ↔ ∃ x ∈ u.denote, 0 ≤ x ∧ 0 < x 0) :
    let A : Matrix (Fin 2) (Fin 2) ℚ := !![1, 2; 3, 1]
    let b : Fin 2 → ℚ := ![4, 6]
    let r := solveLP decide A b
    r.queries.length = 3 ∧ ∃ x, r.value = some (.inl x) ∧ A *ᵥ x ≤ b := by
  intro A b r
  obtain ⟨hlen, hres⟩ := solveLP_spec decide A b horacle
  refine ⟨hlen, ?_⟩
  rcases hres with hprimal | ⟨y, _, hy0, hyA, hyb, _⟩
  · exact hprimal
  · have hx : A *ᵥ ![(0 : ℚ), 0] ≤ b := by
      intro i; fin_cases i <;> norm_num [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hbd := weak_duality_transpose hx hy0 hyA
    rw [zero_dotProduct, hyb] at hbd
    norm_num at hbd

/-- Infeasible `solveLP`: on `x ≤ 0, -x ≤ -1`, `solveLP` makes exactly `3` subspace decisions
and returns a normalized sparse Farkas certificate (`b ⬝ᵥ y = -1`, `|supp y| ≤ A.rank + 1`). -/
example (decide : Presentation ℚ 3 → Bool)
    (horacle : ∀ u, decide u = true ↔ ∃ x ∈ u.denote, 0 ≤ x ∧ 0 < x 0) :
    let A : Matrix (Fin 2) (Fin 1) ℚ := !![1; -1]
    let b : Fin 2 → ℚ := ![0, -1]
    let r := solveLP decide A b
    r.queries.length = 3 ∧
      ∃ y, r.value = some (.inr y) ∧ SparseCertificate A b y ∧ b ⬝ᵥ y = -1 := by
  intro A b r
  obtain ⟨hlen, hres⟩ := solveLP_spec decide A b horacle
  refine ⟨hlen, ?_⟩
  rcases hres with ⟨x, _, hx⟩ | ⟨y, hval, hy0, hyA, hyb, hsp⟩
  · have h0 : x 0 ≤ 0 := by simpa [A, b, Matrix.mulVec, dotProduct] using hx 0
    have h1 : -x 0 ≤ -1 := by simpa [A, b, Matrix.mulVec, dotProduct] using hx 1
    linarith
  · exact ⟨y, hval, ⟨hy0, hyA, by rw [hyb]; norm_num, hsp⟩, hyb⟩

/-! ### 4. Frank–Wolfe descent, dyadic search, `roundedPower`, and `RAM.Trace` with `scalarBound` -/

/-- Three open-loop Frank–Wolfe steps on the non-diagonal rank-1 orthogonal projector
`Q = !![1 / 2, -1 / 2; -1 / 2, 1 / 2]` move from initial energy `1 / 32` to `1 / 72 < 1 / 32`
at `![1 / 2, 2 / 3]` while remaining inside `InLabelBox 0`. -/
theorem ex_fw_descent :
    let Q : Matrix (Fin 2) (Fin 2) ℚ := !![1 / 2, -1 / 2; -1 / 2, 1 / 2]
    fwEnergy Q (fwIterate Q 0 0) = 1 / 32 ∧
      fwEnergy Q (fwIterate Q 0 3) = 1 / 72 ∧
      InLabelBox (0 : Fin 2) (fwIterate Q 0 3) := by
  intro Q
  have h1 : fwIterate Q 0 1 = ![(1 / 4 : ℚ), 1] := by
    funext j
    fin_cases j <;>
      norm_num [Q, fwIterate, fwStep, fwCorner, fwLower, Matrix.mulVec, Matrix.vecMul,
        dotProduct, Fin.sum_univ_two]
  have h2 : fwIterate Q 0 2 = ![(3 / 4 : ℚ), 1 / 3] := by
    funext j
    fin_cases j <;>
      norm_num [Q, fwIterate, h1, fwStep, fwCorner, fwLower, Matrix.mulVec, Matrix.vecMul,
        dotProduct, Fin.sum_univ_two]
  have h3 : fwIterate Q 0 3 = ![(1 / 2 : ℚ), 2 / 3] := by
    funext j
    fin_cases j <;>
      norm_num [Q, fwIterate, h2, fwStep, fwCorner, fwLower, Matrix.mulVec, Matrix.vecMul,
        dotProduct, Fin.sum_univ_two]
  refine ⟨?_, ?_, fwIterate_mem Q 0 3⟩
  · norm_num [Q, fwEnergy, fwIterate, fwLower, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [h3]
    norm_num [Q, fwEnergy, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Executable `decide` checks on `dyadicSearch` and `RAM.polyBound`. -/
theorem ex_dyadicSearch_polyBound :
    (dyadicSearch (fun p k => decide (3 * p ≤ 2 * 2 ^ k)) 4).1 = 10 ∧
      polyBound 2 3 4 = 250 := by
  decide

/-- Underflow cutoff and approximation accuracy for `roundedPower` at negative exponents:
`roundedPower (-5) 4 = 0` and `|(roundedPower (-1) 4 : ℝ) - 2 ^ (-1 : ℝ)| ≤ 1 / 16`. -/
theorem ex_roundedPower_neg :
    roundedPower (-5 : ℚ) 4 = 0 ∧
      |((roundedPower (-1 : ℚ) 4 : ℚ) : ℝ) - (2 : ℝ) ^ (-1 : ℝ)| ≤ (1 / 2 : ℝ) ^ 4 := by
  refine ⟨?_, by simpa using roundedPower_error (θ := (-1 : ℚ)) (by norm_num) 4⟩
  norm_num [roundedPower, roundedPowerNumerator]

private theorem scalarBound_putData {B : ℕ} {s : State ℚ} {a : ℕ} {x : ℚ}
    (hs : scalarBound B s) (hx : ratBits x ≤ B) : scalarBound B (s.putData a x) := by
  intro j
  by_cases hj : j = a
  · subst hj
    simpa [State.putData] using hx
  · simpa [State.putData, hj] using hs j

/-- Concrete 3-step `RAM.Trace` loading `1 / 2`, adding it to input `data[0] = 3 / 2`, halting
with output tag `0` and `data[2] = 2`, and satisfying `scalarBound 6` at every trace state. -/
theorem ex_ram_trace_scalarBound :
    let prog : Program := [.const 1 (1 / 2), .add 2 0 1, .halt 0]
    let s0 : State ℚ := start [1, 1] [3 / 2]
    let s1 : State ℚ := s0.putData 1 (1 / 2)
    let s2 : State ℚ := s1.putData 2 2
    let s3 : State ℚ := { s2 with output := some 0 }
    let t : Fin 4 → State ℚ := ![s0, s1, s2, s3]
    Trace prog s0 3 t ∧ s3.output = some 0 ∧ s3.data 2 = 2 ∧ ∀ i, scalarBound 6 (t i) := by
  intro prog s0 s1 s2 s3 t
  have h0b : ratBits (0 : ℚ) ≤ 6 := by norm_num [ratBits]
  have h32b : ratBits (3 / 2 : ℚ) ≤ 6 := by
    have hnum : (3 / 2 : ℚ).num.natAbs = 3 := by norm_num
    have hden : (3 / 2 : ℚ).den = 2 := by norm_num
    rw [ratBits, hnum, hden]
    decide
  have h12b : ratBits (1 / 2 : ℚ) ≤ 6 := by
    have hnum : (1 / 2 : ℚ).num.natAbs = 1 := by norm_num
    have hden : (1 / 2 : ℚ).den = 2 := by norm_num
    rw [ratBits, hnum, hden]
    decide
  have h2b : ratBits (2 : ℚ) ≤ 6 := by
    have hnum : (2 : ℚ).num.natAbs = 2 := by norm_num
    have hden : (2 : ℚ).den = 1 := by norm_num
    rw [ratBits, hnum, hden]
    decide
  have hs0 : scalarBound 6 s0 := fun j => by
    by_cases h0 : j = 0
    · subst h0
      simpa [s0, start] using h32b
    · have : s0.data j = 0 := by simp [s0, start, h0]
      rw [this]
      exact h0b
  have hs1 : scalarBound 6 s1 := scalarBound_putData hs0 h12b
  have hs2 : scalarBound 6 s2 := scalarBound_putData hs1 h2b
  refine ⟨⟨rfl, fun i => ?_⟩, rfl, ?_, fun i => ?_⟩
  · fin_cases i
    · rfl
    · change execInstr (.add 2 0 1) s1 = some s2
      simp only [execInstr, s1, s2, s0, State.putData, start]
      congr 1
      ext j
      · rfl
      · simp only [Function.update_apply]
        by_cases h2 : j = 2
        · subst h2; norm_num
        · simp [h2]
      · rfl
      · rfl
    · rfl
  · simp [s3, s2, State.putData]
  · fin_cases i
    · exact hs0
    · exact hs1
    · exact hs2
    · exact hs2

end CslibFrontierTests.Algorithms.LinearProgramming.StronglyPolynomial
