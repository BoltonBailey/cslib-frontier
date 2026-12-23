/-
Copyright (c) 2026 Samuel Schlesinger, Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Edward Lockhart
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.AlgebraicGeometry.RealDefinableFacts
import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Init
import CslibFrontier.Foundations.AlgebraicGeometry.AlgebraicSard
-- `import all` so `#print axioms` resolves Mathlib's private `dist_nonneg'` leaked through
-- `PseudoMetricSpace.edist` under `backward.privateInPublic` in Lean 4.38.
import all Mathlib.Topology.MetricSpace.Pseudo.Defs -- shake: keep

/-!
# Real definable sets and algebraic Sard theorem tests

Consolidated tests and axiom audits for real semi-algebraic / definable sets and the algebraic
Sard theorem.
-/

set_option linter.privateModule false

/-! ## First-order real-definable sets, dimension, and `RealDefinableFacts`: checked witnesses -/
namespace CslibFrontierTests.Foundations.AlgebraicGeometry.RealDefinable

open Cslib MvPolynomial

section EmptyAndZeroDim

example : IsRealDefinable (∅ : Set (PEmpty → ℝ)) := IsRealDefinable.empty

example : IsRealDefinable (Set.univ : Set (PEmpty → ℝ)) := IsRealDefinable.univ

example : DimLT (∅ : Set (PEmpty → ℝ)) 0 := dimLT_empty 0

example : DimGE (Set.univ : Set (PEmpty → ℝ)) 0 :=
  dimGE_zero_iff.mpr ⟨PEmpty.elim, Set.mem_univ _⟩

example : DimLT (Set.univ : Set (PEmpty → ℝ)) 1 :=
  dimLT_of_card_lt (by simp only [Fintype.card_pempty, Nat.zero_lt_one])

example : DimGE (Set.univ : Set (PEmpty → ℝ)) (Fintype.card PEmpty) :=
  dimGE_card_iff.mpr (by rw [interior_univ]; exact ⟨PEmpty.elim, Set.mem_univ _⟩)

example : DimLT (∅ : Set (PEmpty → ℝ)) (Fintype.card PEmpty) :=
  dimLT_card_iff.mpr interior_empty

example : DimGE (Metric.ball (0 : Fin 0 → ℝ) 1) 0 := by
  simpa only [Fintype.card_fin] using dimGE_ball (0 : Fin 0 → ℝ) zero_lt_one

example : DimLT (Metric.ball (0 : Fin 0 → ℝ) 1) 1 :=
  dimLT_of_card_lt (by simp only [Fintype.card_fin, Nat.zero_lt_one])

example : DimLT (Metric.ball (0 : Fin 0 → ℝ) 0) 0 := by
  rw [Metric.ball_zero]
  exact dimLT_empty 0

-- Verify non-vacuity of `RealDefinableFacts.sard` on `PEmpty`: every map on `PEmpty → ℝ` has
-- surjective `fderiv`, so the critical-value set is empty and satisfies `DimLT _ 0`.
example (Φ : (PEmpty → ℝ) → (PEmpty → ℝ)) :
    DimLT {y : PEmpty → ℝ | ∃ x ∈ (Set.univ : Set (PEmpty → ℝ)),
      Φ x = y ∧ ¬ Function.Surjective (fderiv ℝ Φ x)} (Fintype.card PEmpty) := by
  have hempty : {y : PEmpty → ℝ | ∃ x ∈ (Set.univ : Set (PEmpty → ℝ)),
      Φ x = y ∧ ¬ Function.Surjective (fderiv ℝ Φ x)} = ∅ := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and, not_not]
    intro x _ _ w
    exact ⟨PEmpty.elim, Subsingleton.elim _ w⟩
  rw [hempty]
  exact dimLT_empty _

-- Verify non-vacuity of `RealDefinableFacts.analytic_outside_dimLT` on `PEmpty` unconditionally.
example (g : (PEmpty → ℝ) → ℝ) :
    ∃ Z : Set (PEmpty → ℝ), Z ⊆ Set.univ ∧ IsRealDefinable Z ∧
      DimLT Z (Fintype.card PEmpty) ∧ AnalyticOnNhd ℝ g (Set.univ \ Z) := by
  refine ⟨∅, Set.empty_subset _, IsRealDefinable.empty, dimLT_empty _, ?_⟩
  have hconst : g = fun _ => g PEmpty.elim := funext fun x => congrArg g (Subsingleton.elim x _)
  rw [hconst]
  exact analyticOnNhd_const

end EmptyAndZeroDim

section OneDimAndBridge

private def unitIntervalOpen : Set (Fin 1 → ℝ) :=
  {x | 0 < x 0 ∧ x 0 < 1}

example : IsSemialgebraic unitIntervalOpen := by
  have h1 : IsSemialgebraic {x : Fin 1 → ℝ | 0 < eval x (X 0)} := IsSemialgebraic.setOf_pos (X 0)
  have h2 : IsSemialgebraic {x : Fin 1 → ℝ | eval x (X 0) < eval x (1 : MvPolynomial (Fin 1) ℝ)} :=
    IsSemialgebraic.setOf_lt (X 0) 1
  convert h1.inter h2 using 1
  ext x
  simp only [unitIntervalOpen, Set.mem_inter_iff, Set.mem_ofPred_eq, eval_X, map_one]

example : IsRealDefinable unitIntervalOpen := by
  have h1 : IsSemialgebraic {x : Fin 1 → ℝ | 0 < eval x (X 0)} := IsSemialgebraic.setOf_pos (X 0)
  have h2 : IsSemialgebraic {x : Fin 1 → ℝ | eval x (X 0) < eval x (1 : MvPolynomial (Fin 1) ℝ)} :=
    IsSemialgebraic.setOf_lt (X 0) 1
  have hSA : IsSemialgebraic unitIntervalOpen := by
    have heq : {x : Fin 1 → ℝ | 0 < eval x (X 0)} ∩
        {x : Fin 1 → ℝ | eval x (X 0) < eval x (1 : MvPolynomial (Fin 1) ℝ)} =
        unitIntervalOpen := by
      ext x
      simp only [unitIntervalOpen, Set.mem_inter_iff, Set.mem_ofPred_eq, eval_X, map_one]
    exact heq ▸ h1.inter h2
  exact hSA.isRealDefinable

example : DimGE unitIntervalOpen 1 := by
  have hsub : Metric.ball (fun _ : Fin 1 => (1 / 2 : ℝ)) (1 / 2) ⊆ unitIntervalOpen := by
    intro x hx
    rw [Metric.mem_ball, dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 2)] at hx
    have h0 := hx 0
    rw [Real.dist_eq, abs_lt] at h0
    exact ⟨by linarith, by linarith⟩
  have hball : DimGE (Metric.ball (fun _ : Fin 1 => (1 / 2 : ℝ)) (1 / 2)) 1 := by
    simpa only [Fintype.card_fin] using
      dimGE_ball (fun _ : Fin 1 => (1 / 2 : ℝ)) (by norm_num : (0 : ℝ) < 1 / 2)
  exact hball.mono hsub

example : DimLT unitIntervalOpen 2 :=
  dimLT_of_card_lt (by simp only [Fintype.card_fin]; omega)

example : DimGE ({0} : Set (Fin 1 → ℝ)) 0 ∧ DimLT ({0} : Set (Fin 1 → ℝ)) 1 :=
  ⟨dimGE_zero_iff.mpr (Set.singleton_nonempty _), dimLT_singleton _⟩

-- Existential projection (S1) of the parabola `{(x, y) | y = x²}` equals `{y | 0 ≤ y ()}`.
example : IsRealDefinable {y : Unit → ℝ | 0 ≤ y ()} := by
  have hpar : IsRealDefinable {z : Option Unit → ℝ | z (some ()) = (z none) ^ 2} := by
    refine (IsRealDefinable.setOf_eq (X (some ())) ((X none) ^ 2)).congr fun z => ?_
    simp only [Set.mem_ofPred_eq, eval_X, map_pow]
  refine (IsRealDefinable.exists_option hpar).congr fun y => ?_
  simp only [Set.mem_ofPred_eq, Option.elim'_some, Option.elim'_none]
  constructor
  · rintro ⟨t, ht⟩
    rw [ht]
    exact sq_nonneg t
  · intro hy
    exact ⟨Real.sqrt (y ()), (Real.sq_sqrt hy).symm⟩

-- Topological closure, interior, and frontier of `(0, 1)` are real-definable.
example : IsRealDefinable (closure unitIntervalOpen) ∧
    IsRealDefinable (interior unitIntervalOpen) ∧
    IsRealDefinable (frontier unitIntervalOpen) := by
  have hdef : IsRealDefinable unitIntervalOpen := by
    refine ((IsRealDefinable.setOf_pos (X (0 : Fin 1))).inter
      (IsRealDefinable.setOf_lt (X (0 : Fin 1)) 1)).congr fun x => ?_
    simp only [unitIntervalOpen, Set.mem_inter_iff, Set.mem_ofPred_eq, eval_X, map_one]
  exact ⟨hdef.closure, hdef.interior, hdef.frontier⟩

end OneDimAndBridge

section TwoDimCurveAndDerivatives

private def parabolaGraph : Set (Fin 2 → ℝ) :=
  {p | p 1 = (p 0) ^ 2}

example : IsRealDefinable parabolaGraph := by
  refine (IsRealDefinable.setOf_eq (X (1 : Fin 2)) ((X 0) ^ 2)).congr fun p => ?_
  simp only [parabolaGraph, Set.mem_ofPred_eq, eval_X, map_pow]

-- The parabola graph in `ℝ²` has dimension ≥ 1 (projects onto all of `ℝ` along coord 0)
-- AND dimension < 2 (empty interior in `ℝ²`).
example : DimGE parabolaGraph 1 ∧ DimLT parabolaGraph 2 := by
  constructor
  · rw [dimGE_iff]
    refine ⟨fun _ => (0 : Fin 2), fun i j _ => Subsingleton.elim i j, ?_⟩
    have himg : (fun v : Fin 2 → ℝ => v ∘ fun _ : Fin 1 => (0 : Fin 2)) '' parabolaGraph =
        Set.univ := by
      ext w
      simp only [Set.mem_image, Set.mem_univ, iff_true]
      refine ⟨![w 0, (w 0) ^ 2], ?_, ?_⟩
      · simp only [parabolaGraph, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
      · funext i
        rw [Subsingleton.elim i 0]
        rfl
    rw [himg, interior_univ]
    exact ⟨0, Set.mem_univ _⟩
  · change DimLT parabolaGraph (Fintype.card (Fin 2))
    rw [dimLT_card_iff, ← Set.not_nonempty_iff_eq_empty]
    rintro ⟨p, hp⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
    let q : Fin 2 → ℝ := ![p 0, p 1 + r / 2]
    have hq_ball : q ∈ Metric.ball p r := by
      rw [Metric.mem_ball, dist_pi_lt_iff hr]
      intro i
      match i with
      | ⟨0, _⟩ =>
        change dist (p 0) (p 0) < r
        rw [dist_self]
        exact hr
      | ⟨1, _⟩ =>
        change dist (p 1 + r / 2) (p 1) < r
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]
        linarith
    have hp_mem : p ∈ parabolaGraph := interior_subset hp
    have hq_mem : q ∈ parabolaGraph := hball hq_ball
    simp only [parabolaGraph, Set.mem_ofPred_eq, q, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hp_mem hq_mem
    linarith

example : DimGE (Metric.ball (0 : Fin 2 → ℝ) 1) 2 ∧ DimLT (Metric.ball (0 : Fin 2 → ℝ) 1) 3 := by
  constructor
  · simpa only [Fintype.card_fin] using dimGE_ball (0 : Fin 2 → ℝ) zero_lt_one
  · exact dimLT_of_card_lt (by simp only [Fintype.card_fin]; omega)

-- Unconditional definability of critical values on the concrete map `Φ(x) = x²` on `Fin 1 → ℝ`.
example : IsRealDefinable {y : Fin 1 → ℝ |
    ∃ x ∈ (Set.univ : Set (Fin 1 → ℝ)),
      (fun (_ : Fin 1) => (x 0) ^ 2) = y ∧
      ¬ Function.Surjective (fderiv ℝ (fun (u : Fin 1 → ℝ) (_ : Fin 1) => (u 0) ^ 2) x)} := by
  have hΦ : IsRealDefinableFunOn (Set.univ : Set (Fin 1 → ℝ))
      (fun (u : Fin 1 → ℝ) (_ : Fin 1) => (u 0) ^ 2) := by
    refine (IsRealDefinableFunOn.eval_mvPolynomial IsRealDefinable.univ
      (fun _ => (X (0 : Fin 1)) ^ 2)).congr fun u _ => ?_
    funext i
    simp only [map_pow, eval_X]
  exact hΦ.criticalValues isOpen_univ

-- Conditional helpers from `RealDefinableFacts` compose cleanly on concrete definable data.
example (hF : RealDefinableFacts) :
    ∃ (x₀ : Fin 1 → ℝ) (r ε : ℝ), 0 < r ∧ 0 < ε ∧
      Metric.ball x₀ r ⊆ unitIntervalOpen ∧
      ∀ x ∈ Metric.ball x₀ r, ε ≤ x 0 := by
  have hO : IsOpen unitIntervalOpen := by
    have heq : unitIntervalOpen =
        (fun x : Fin 1 → ℝ => x 0) ⁻¹' Set.Ioo 0 1 := rfl
    rw [heq]
    exact isOpen_Ioo.preimage (continuous_apply 0)
  have hdef : IsRealDefinable unitIntervalOpen := by
    refine ((IsRealDefinable.setOf_pos (X (0 : Fin 1))).inter
      (IsRealDefinable.setOf_lt (X (0 : Fin 1)) 1)).congr fun x => ?_
    simp only [unitIntervalOpen, Set.mem_inter_iff, Set.mem_ofPred_eq, eval_X, map_one]
  exact hF.exists_ball_pos_lower_bound hO hO
    ⟨fun _ => 1 / 2, by norm_num, by norm_num⟩ subset_rfl
    (IsRealDefinableOn.coord hdef 0) (fun _ hx => hx.1)

end TwoDimCurveAndDerivatives

section AxiomChecks

/--
info: 'Cslib.IsSemialgebraic.isRealDefinable'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.IsSemialgebraic.isRealDefinable

/--
info: 'Cslib.IsRealDefinable.exists_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.IsRealDefinable.exists_sum

/--
info: 'Cslib.IsRealDefinable.closure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.IsRealDefinable.closure

/--
info: 'Cslib.IsRealDefinable.sSup_option' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.IsRealDefinable.sSup_option

/--
info: 'Cslib.IsRealDefinableFunOn.criticalValues'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.IsRealDefinableFunOn.criticalValues

/--
info: 'Cslib.dimGE_card_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.dimGE_card_iff

/--
info: 'Cslib.IsRealDefinable.setOf_dimGE_fiber'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.IsRealDefinable.setOf_dimGE_fiber

/--
info: 'Cslib.RealDefinableFacts.dimLT_union'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.RealDefinableFacts.dimLT_union

/--
info: 'Cslib.RealDefinableFacts.dimGE_image_of_injOn'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.RealDefinableFacts.dimGE_image_of_injOn

/--
info: 'Cslib.RealDefinableFacts.exists_ball_finite_fiber_analytic_graphs'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.RealDefinableFacts.exists_ball_finite_fiber_analytic_graphs

end AxiomChecks

end CslibFrontierTests.Foundations.AlgebraicGeometry.RealDefinable

/-! ## Tests for the algebraic Sard theorem for polynomial maps -/
namespace CslibFrontierTests.Foundations.AlgebraicGeometry.AlgebraicSard

open MvPolynomial Cslib.ForMathlib.MvPolynomial

-- Characteristic-zero algebraic Sard over ℚ for the fold map (x, y) ↦ (x, y ^ 2):
-- the annihilating polynomial vanishes on every critical value (t, 0).
example : ∃ H : MvPolynomial (Fin 2) ℚ, H ≠ 0 ∧ ∀ t : ℚ, eval ![t, 0] H = 0 := by
  let f : Fin 2 → MvPolynomial (Fin 2) ℚ := ![X 0, X 1 ^ 2]
  obtain ⟨H, hHne, hH⟩ := exists_nonzero_poly_vanishing_on_jacobianCriticalValues f
  refine ⟨H, hHne, fun t => ?_⟩
  have hcrit : ¬ Function.Surjective ((jacobianMatrix f).map (eval ![t, 0])).mulVec :=
    fun hsurj => by
      obtain ⟨v, hv⟩ := hsurj ![0, 1]
      have h1 := congrFun hv 1
      simp [jacobianMatrix, f, Matrix.mulVec, dotProduct, pderiv_X] at h1
  have hval : (fun j : Fin 2 => eval ![t, 0] (f j)) = ![t, 0] := by
    ext j; fin_cases j <;> simp [f]
  simpa only [hval] using hH ![t, 0] hcrit

-- Classical Sard empty-interior consequence over ℝ.
example (f : Fin 2 → MvPolynomial (Fin 3) ℝ) : interior (criticalValues f) = ∅ :=
  interior_criticalValues_eq_empty f

-- Arbitrarily small regular shift of X₀² inside (-1, 1) avoids the critical value 0.
example : ∃ δ : Fin 1 → ℝ, (∀ i, (-1 : ℝ) < δ i ∧ δ i < 1) ∧ δ 0 ≠ 0 ∧
    IsRegularFamily fun i : Fin 1 => (![X 0 ^ 2] : Fin 1 → MvPolynomial (Fin 1) ℝ) i - C (δ i) := by
  obtain ⟨δ, hbox, hreg⟩ := exists_regular_shift (![X 0 ^ 2] : Fin 1 → MvPolynomial (Fin 1) ℝ)
    (fun _ => -1) (fun _ => 1) fun _ => by norm_num
  refine ⟨δ, hbox, fun h0 => ?_, hreg⟩
  obtain ⟨v, hv⟩ := hreg Finset.univ 0 (fun i _ => by fin_cases i; simp [h0]) (fun _ => 1)
  have h1 := congrFun hv ⟨0, Finset.mem_univ 0⟩
  rw [fderiv_tuple_apply (f := fun j : (Finset.univ : Finset (Fin 1)) =>
    (![X 0 ^ 2] : Fin 1 → MvPolynomial (Fin 1) ℝ) j.val - C (δ j.val))] at h1
  simp at h1

/--
info: 'Cslib.ForMathlib.MvPolynomial.exists_nonzero_poly_vanishing_on_jacobianCriticalValues'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_nonzero_poly_vanishing_on_jacobianCriticalValues

/--
info: 'Cslib.ForMathlib.MvPolynomial.exists_nonzero_poly_vanishing_on_criticalValues' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_nonzero_poly_vanishing_on_criticalValues

/--
info: 'Cslib.ForMathlib.MvPolynomial.interior_criticalValues_eq_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms interior_criticalValues_eq_empty

/--
info: 'Cslib.ForMathlib.MvPolynomial.exists_regular_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_regular_shift

end CslibFrontierTests.Foundations.AlgebraicGeometry.AlgebraicSard
