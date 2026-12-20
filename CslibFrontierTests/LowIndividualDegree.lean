/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PCP.TwoProverGame.LowIndividualDegree.AxisCollision
import CslibFrontier.Computability.PCP.TwoProverGame.LowIndividualDegree.ClassicalSoundness
import CslibFrontier.Computability.PCP.TwoProverGame.LowIndividualDegree.InductionBase
import CslibFrontier.Computability.PCP.TwoProverGame.LowIndividualDegree.OneCoordinate
import CslibFrontier.Computability.PCP.TwoProverGame.LowIndividualDegree.PointCommutativity
import CslibFrontier.Computability.PCP.TwoProverGame.LowIndividualDegree.RestrictedStrategy
import CslibFrontier.Computability.PCP.TwoProverGame.LowIndividualDegree.SliceCommutativity
import CslibFrontier.Computability.PCP.TwoProverGame.LowIndividualDegree.Soundness
import CslibFrontier.Computability.PCP.TwoProverGame.LowIndividualDegree.VerifierPasting
import CslibFrontier.Foundations.Quantum.Algebra.OutcomeCommutator
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontierTests.QubitMeasurementFixture
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots

/-! # Tests for the low individual degree test, pasting, and slices -/

set_option linter.privateModule false

/-! ## LowIndividualDegree.lean -/

section
namespace Merged.LowIndividualDegree

open Cslib.PCP Cslib.PCP.LowIndividualDegree Cslib.Quantum
open scoped MatrixOrder ComplexOrder BigOperators Matrix.Norms.L2Operator Real

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private noncomputable def prodVars : MvPolynomial (Fin 2) (ZMod 3) :=
  MvPolynomial.X 0 * MvPolynomial.X 1

private theorem prodVars_degree (i : Fin 2) : prodVars.degreeOf i ≤ 1 := by
  refine (MvPolynomial.degreeOf_mul_le i _ _).trans ?_
  fin_cases i <;> simp [MvPolynomial.degreeOf_X]

/-- The verifier accepts a polynomial of individual degree one and total degree two. -/
example : (game (F := ZMod 3) 1 1).winProb (honest prodVars) (honest prodVars) = 1 :=
  winProb_honest prodVars prodVars_degree

/-- The diagonal law includes a singleton line, with its point and line on opposite roles. -/
example (u : Point (ZMod 3) 2) :
    (Question.diagonal (linePoints u 0), Question.point u) ∈
      (diagonalQuestions (F := ZMod 3) 1).support := by
  refine mem_diagonalQuestions_support.mpr ⟨u, 0, 0, true, ?_⟩
  simp


private noncomputable def honestProductStrategy :
    QuantumStrategy (Question (ZMod 3) 2) (Question (ZMod 3) 2)
      (Answer (ZMod 3) 2) (Answer (ZMod 3) 2) (Fin 1) (Fin 1) := by
  classical
  exact QuantumStrategy.ofDeterministic (honest prodVars) (honest prodVars)

private theorem honestProductBranchScore (b : Branch) :
    (branchGame (F := ZMod 3) 1 1 b).commutingWinProb honestProductStrategy.toCommuting = 1 := by
  rw [TwoProverGame.commutingWinProb_toCommuting]
  unfold honestProductStrategy
  rw [TwoProverGame.quantumWinProb_ofDeterministic]
  exact winProb_branch_honest prodVars prodVars_degree b

/-- For the honest product polynomial on two coordinates, the decoded vertical
measurements and the endpoint measurements have zero state distance. -/
example : let S := honestProductStrategy.toCommuting
    (𝔼 u : Point (ZMod 3) 1, 𝔼 t : ZMod 3, ∑ a, S.state.norm
      ((decodedPoint S.bob (Fin.snoc u t)).effect a -
        ((decodedVertical S.bob 1 u).map (fun f => f.value t)).effect a) ^ 2) ≤ 0 := by
  intro S
  classical
  simpa only [S, honestProductBranchScore, sub_self, mul_zero, add_zero] using
    bob_vertical_stateDist_le S 1

/-- Conditioning on any prefix with Alice in the point role preserves perfect
diagonal acceptance of the honest product polynomial. -/
example (i : Fin 2) :
    (𝔼 u : Point (ZMod 3) 2, 𝔼 v : Fin (i.val + 1) → ZMod 3,
      (1 - acceptScore honestProductStrategy.toCommuting 1
        (.point u) (.diagonal (linePoints u (prefixDirection i v))))) ≤ 0 := by
  simpa only [honestProductBranchScore, sub_self, mul_zero] using
    diagonalPointLossAt_le 1 1 honestProductStrategy.toCommuting i

/-- The diagonal commutator estimate gives zero for the honest product-polynomial strategy. -/
example : let S := honestProductStrategy.toCommuting
    (𝔼 u : Point (ZMod 3) 2, 𝔼 v : Point (ZMod 3) 2,
      Measurement.pairCommutatorDefect S.state (decodedPoint S.alice u) (decodedPoint S.alice v))
      ≤ 0 := by
  intro S
  classical
  have hPoint (u : Point (ZMod 3) 2) : (S.alice (.point u)).IsProjective := by
    intro a
    simp only [S, honestProductStrategy, QuantumStrategy.toCommuting,
      QuantumStrategy.ofDeterministic, QuantumStrategy.leftMeasurement, POVM.const]
    split_ifs <;> simp
  have hLine (L : Finset (Point (ZMod 3) 2)) : (S.bob (.diagonal L)).IsProjective := by
    intro a
    simp only [S, honestProductStrategy, QuantumStrategy.toCommuting,
      QuantumStrategy.ofDeterministic, QuantumStrategy.rightMeasurement, POVM.const]
    split_ifs <;> simp
  have hscore : (branchGame (F := ZMod 3) 1 1 .diagonal).commutingWinProb S = 1 :=
    honestProductBranchScore .diagonal
  have h := decodedPoint_pairCommutatorDefect_le (F := ZMod 3) (n := 1) S hPoint hLine 1
  rwa [hscore, sub_self, mul_zero] at h

private def shiftedSuccess (t : ZMod 3) (a : Answer (ZMod 3) 2) : Option (ZMod 3) :=
  if t = 0 then none else some (decodePoint a + 1)

/-- Compare the actual successful mismatch events when the first decoder may fail. -/
example : let S := honestProductStrategy.toCommuting
    (𝔼 u : Point (ZMod 3) 1, 𝔼 t : ZMod 3,
      ((S.answers (.point (Fin.snoc u t)) (.axis (verticalLine u))).toOuterMeasure
        {ab | ∃ a, shiftedSuccess t ab.1 = some a ∧
          a ≠ (decodeVertical 1 u ab.2).value t}).toReal) ≤
      (𝔼 u : Point (ZMod 3) 1, 𝔼 t : ZMod 3,
        ((S.answers (.point (Fin.snoc u t)) (.point (Fin.snoc u t))).toOuterMeasure
          {ab | ∃ a, shiftedSuccess t ab.1 = some a ∧ a ≠ decodePoint ab.2}).toReal) := by
  intro S
  classical
  let P (u : Point (ZMod 3) 1) (t : ZMod 3) :=
    (S.alice (.point (Fin.snoc u t))).map (shiftedSuccess t)
  have h := successfulMismatch_vertical_le (F := ZMod 3) (n := 1) S 1 P
  simp only [P, decodedPoint, decodedVertical, Measurement.map_map, Function.comp_apply,
    CommutingStrategy.successfulMismatch_map_map_eq_event] at h
  simpa only [S, honestProductBranchScore, sub_self, mul_zero, add_zero, Real.sqrt_zero] using h

end Merged.LowIndividualDegree
end

/-! ## LowIndividualDegreeAxisCollision.lean -/

section
namespace Merged.LowIndividualDegreeAxisCollision

open Cslib.PCP Cslib.PCP.LowIndividualDegree Cslib.Quantum Finset Function MvPolynomial
open scoped BigOperators ComplexOrder

private abbrev F := ZMod 3

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private noncomputable def identityPoly : BoundedPolynomial F 1 1 :=
  ⟨X 0, by intro i; fin_cases i; simp⟩

private noncomputable abbrev zeroPoly : MvPolynomial (Fin 1) F := 0

private noncomputable def strategy (φ : AlgState ℂ) :
    CommutingStrategy (Question F 1) (Question F 1) (Answer F 1) (Answer F 1) ℂ where
  state := φ
  alice q := Measurement.const (honest zeroPoly q)
  bob q := Measurement.const (honest zeroPoly q)
  commute _ _ _ _ := Commute.all _ _

private noncomputable def zeroAnswer : PolynomialFunction F 1 :=
  .ofPolynomial 0 (by simp)

private theorem zeroAnswer_value (t : F) : zeroAnswer.value t = 0 := by
  rw [PolynomialFunction.value_eq_eval]
  exact (PolynomialFunction.eval_ofPolynomial (0 : Polynomial F) _ _).trans
    Polynomial.eval_zero

private theorem coordinateLine_eq_univ (u : Point F 1) : coordinateLine u 0 = univ :=
  (coordinateLine_eq u 0).trans (linePoints_single_eq_univ u 0)

private theorem decodeCoordinate_honest_zero (u : Point F 1) :
    decodeCoordinate 1 u 0 (honest zeroPoly (.axis (coordinateLine u 0))) = zeroAnswer := by
  apply PolynomialFunction.value_injective
  funext t
  let v := update u 0 t
  have hq : ((.axis (coordinateLine v 0), .point v) : Question F 1 × Question F 1) ∈
      (branchQuestions 0 .axis).support := by
    simp only [branchQuestions_axis, axisQuestions_one, coordinateLine_eq_univ,
      PMF.mem_support_bind_iff, assignLineRoles, PMF.support_map, Set.mem_image,
      Cslib.Probability.PMF.mem_support_uniformOfFintype, true_and]
    exact ⟨v, true, rfl⟩
  have h := decodeCoordinate_agrees v 0
    (accepts_honest_of_mem_branch (d := 1) zeroPoly (fun _ => by simp) .axis hq)
  simpa only [v, decodeCoordinate_update, update_self, coordinateLine_eq_univ, zeroAnswer_value,
    honest_point, decodePoint_inl, zeroPoly, map_zero] using h

private theorem measurement_map_const {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (f : α → β) (a : α) :
    (Measurement.const (A := ℂ) a).map f = Measurement.const (f a) := by
  apply Measurement.ext
  intro b
  rw [Measurement.map_effect, sum_filter, sum_eq_single_of_mem a (mem_univ a)]
  · simp [Measurement.const, eq_comm]
  · intro a' _ hne
    simp [Measurement.const, hne]

private theorem decoded_zero (φ : AlgState ℂ) (u : Point F 1) :
    decodedCoordinate (strategy φ).bob 1 u 0 = Measurement.const zeroAnswer := by
  rw [decodedCoordinate]
  change (Measurement.const (honest zeroPoly (.axis (coordinateLine u 0)))).map
    (decodeCoordinate 1 u 0) = _
  rw [measurement_map_const, decodeCoordinate_honest_zero]

private noncomputable def weight : Measurement (BoundedPolynomial F 1 1) ℂ :=
  Measurement.const identityPoly

private noncomputable def collisionMass (φ : AlgState ℂ) : ℝ :=
  𝔼 u : Point F 1, ∑ g,
    let B := decodedCoordinate (strategy φ).bob 1 u 0
    let D := (B.map (fun f => f.value (u 0))).effect (eval u g.val) -
      B.effect (axisRestriction u 0 g)
    ((strategy φ).state (star D * weight.effect g * D)).re

private theorem collisionMass_eq (φ : AlgState ℂ) : collisionMass φ = 1 / 3 := by
  classical
  have heval (u : Point F 1) : eval u identityPoly.val = u 0 := eval_X _
  have hpoint (u : Point F 1) : (∑ g,
      let B := decodedCoordinate (strategy φ).bob 1 u 0
      let D := (B.map (fun f => f.value (u 0))).effect (eval u g.val) -
        B.effect (axisRestriction u 0 g)
      ((strategy φ).state (star D * weight.effect g * D)).re) = if u 0 = 0 then (1 : ℝ) else 0 := by
    have hne : axisRestriction u 0 identityPoly ≠ zeroAnswer := by
      intro h
      have hv := congrArg (fun f : PolynomialFunction F 1 => f.value 1) h
      simp [value_axisRestriction, identityPoly, zeroAnswer_value] at hv
    rw [sum_eq_single_of_mem identityPoly (mem_univ _)]
    · dsimp only
      rw [decoded_zero, measurement_map_const, zeroAnswer_value]
      by_cases h : u 0 = 0 <;>
        simp [weight, Measurement.const, heval, hne, h, strategy, AlgState.map_one]
    · intro g _ hne
      simp [weight, Measurement.const, hne]
  unfold collisionMass
  simp only [hpoint]
  rw [Fintype.expect_eq_sum_div_card, sum_boole]
  have hz : (univ.filter fun u : Point F 1 => u 0 = 0) = {0} := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun hu => funext fun i => (congrArg u (Subsingleton.elim i 0)).trans hu,
      fun hu => congrFun hu 0⟩
  rw [hz]
  simp [ZMod.card]

/-- The projective collision theorem is sharp for the zero line and the identity polynomial. -/
example (φ : AlgState ℂ) : collisionMass φ = 1 / 3 ∧ collisionMass φ ≤ 1 / 3 := by
  have h := average_axisCollision_le (strategy φ) 1 weight
    (fun L => Measurement.isProjective_const (honest zeroPoly (.axis L)))
    (fun _ _ _ _ => Commute.all _ _) 0
  change collisionMass φ ≤ ((1 : ℕ) : ℝ) / Fintype.card F at h
  exact ⟨collisionMass_eq φ, by simpa only [ZMod.card, Nat.cast_ofNat, Nat.cast_one] using h⟩

end Merged.LowIndividualDegreeAxisCollision
end

/-! ## LowIndividualDegreeDegreeZero.lean -/

section
namespace Merged.LowIndividualDegreeDegreeZero

open Cslib.PCP Cslib.PCP.LowIndividualDegree Cslib.Quantum Matrix
open scoped BigOperators MatrixOrder ComplexOrder

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private noncomputable def constantPoly : MvPolynomial (Fin 2) (ZMod 3) := MvPolynomial.C 2

private noncomputable def strategy :
    QuantumStrategy (Question (ZMod 3) 2) (Question (ZMod 3) 2)
      (Answer (ZMod 3) 2) (Answer (ZMod 3) 2) (Fin 1) (Fin 1) := by
  classical
  exact QuantumStrategy.ofDeterministic (honest constantPoly) (honest constantPoly)

private theorem strategy_projective (q : Question (ZMod 3) 2) :
    (strategy.alice q).toMeasurement.IsProjective := by
  classical
  intro a
  unfold strategy
  simp only [QuantumStrategy.ofDeterministic, POVM.toMeasurement_effect, POVM.const]
  split_ifs <;> simp

private theorem strategy_branch_score (b : Branch) :
    (branchGame (F := ZMod 3) 1 0 b).commutingWinProb strategy.toCommuting = 1 := by
  classical
  rw [TwoProverGame.commutingWinProb_toCommuting]
  unfold strategy
  rw [TwoProverGame.quantumWinProb_ofDeterministic]
  exact winProb_branch_honest constantPoly
    (fun i => (MvPolynomial.degreeOf_C (2 : ZMod 3) i).le) b

/-- The constant-polynomial strategy has zero axis and consistency loss, and the
extracted local measurement matches the honest point answers with mass at least one. -/
example :
    ∃ G : POVM (Option (BoundedPolynomial (ZMod 3) 2 0)) (Fin 1),
      1 ≤ 𝔼 u : Point (ZMod 3) 2, ∑ g : BoundedPolynomial (ZMod 3) 2 0,
        (strategy.toCommuting.state
          ((QuantumStrategy.rightMeasurement (ι := Fin 1) G).effect (some g) *
            (decodedPoint strategy.toCommuting.alice u).effect
              (MvPolynomial.eval u g.val))).re := by
  have hBob : strategy.bob = strategy.alice := rfl
  obtain ⟨G, hG⟩ :=
    exists_degree_zero_polynomial_POVM strategy (fun u => strategy_projective (.point u)) (by
      rw [hBob]
      exact fun u => strategy_projective (.point u))
  refine ⟨G, ?_⟩
  have hAxis := strategy_branch_score .axis
  have hCons := strategy_branch_score .consistency
  rw [hAxis, hCons] at hG
  simpa only [sub_self, mul_zero, add_zero, sub_zero] using hG

private theorem strategy_score : (game (F := ZMod 3) 1 0).quantumWinProb strategy = 1 := by
  rw [← TwoProverGame.commutingWinProb_toCommuting (game 1 0)]
  change (game (F := ZMod 3) 1 0).answersWinProb strategy.toCommuting.answers = 1
  rw [answersWinProb_game]
  change ((branchGame (F := ZMod 3) 1 0 .axis).commutingWinProb strategy.toCommuting +
    (branchGame (F := ZMod 3) 1 0 .consistency).commutingWinProb strategy.toCommuting +
    (branchGame (F := ZMod 3) 1 0 .diagonal).commutingWinProb strategy.toCommuting) / 3 = 1
  rw [strategy_branch_score .axis, strategy_branch_score .consistency,
    strategy_branch_score .diagonal]
  norm_num

private theorem soundnessErrors_at_zero :
    (soundnessErrors 2 (10 ^ 30) 0 0).point ≤ 1 / 2 ∧
    (soundnessErrors 2 (10 ^ 30) 0 0).polynomial ≤ 1 / 2 := by
  let x : ℝ := 3125000000000000000000000
  let σ := 320000 * (4 * Real.exp (-x))
  let ζ := σ + Real.sqrt (4 * σ)
  have he : Real.exp (-x) ≤ 1 / (x + 1) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by dsimp [x]; positivity) (Real.add_one_le_exp x)
  have hσ : σ ≤ 1 / 1000000000000 := by
    calc
      _ ≤ 320000 * (4 * (1 / (x + 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by norm_num)) (by norm_num)
      _ ≤ _ := by norm_num [x]
  have hroot : Real.sqrt (4 * σ) ≤ 1 / 250000 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith only [hσ]
  have hζ : ζ ≤ 1 / 200000 := by
    dsimp only [ζ]
    linarith only [hσ, hroot]
  have hroot' : Real.sqrt (18 * ζ) ≤ 1 / 100 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith only [hζ]
  have hroot'' : Real.sqrt (8 * ζ + 4 * Real.sqrt (18 * ζ)) ≤ 1 / 4 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith only [hζ, hroot']
  constructor <;> (conv_lhs => norm_num [soundnessErrors, dimensionInductionError,
    inductionLossTerm, Real.zero_rpow, -Real.sqrt_mul, -Real.sqrt_mul'])
  · change σ + Real.sqrt (8 * ζ + 4 * Real.sqrt (18 * ζ)) ≤ 1 / 2
    linarith only [hσ, hroot'']
  · change ζ + 2 * Real.sqrt (18 * ζ) ≤ 1 / 2
    linarith only [hζ, hroot']

open Classical in
/-- Classical extraction finds a constant polynomial matching both raw point answers on at least
half the points. -/
example :
    ∃ g : BoundedPolynomial (ZMod 3) 2 0,
      (𝔼 u : Point (ZMod 3) 2,
        if honest constantPoly (.point u) = Sum.inl (MvPolynomial.eval u g.val) ∧
          honest constantPoly (.point u) = Sum.inl (MvPolynomial.eval u g.val)
        then (0 : ℝ) else 1) ≤ 1 / 2 := by
  obtain ⟨g, hg⟩ := exists_polynomial_of_classical_winProb
    (n := 1) (d := 0) (k := 10 ^ 30) (honest constantPoly) (honest constantPoly) (by simp)
  have hs : (game (F := ZMod 3) 1 0).winProb (honest constantPoly) (honest constantPoly) = 1 :=
    winProb_honest constantPoly (fun i => (MvPolynomial.degreeOf_C (2 : ZMod 3) i).le)
  simp only [hs, sub_self, mul_zero, add_zero, Nat.cast_zero, zero_div, Nat.cast_one,
    one_add_one_eq_two] at hg
  exact ⟨g, hg.trans soundnessErrors_at_zero.1⟩

/-- The honest two-coordinate strategy supplies projective polynomial
measurements that agree with probability at least one half. -/
example :
    ∃ (P Q : POVM (BoundedPolynomial (ZMod 3) 2 0) (Fin 1)),
      P.toMeasurement.IsProjective ∧ Q.toMeasurement.IsProjective ∧
      1 / 2 ≤ Measurement.agreement strategy.toCommuting.state
        (QuantumStrategy.leftMeasurement (κ := Fin 1) P)
        (QuantumStrategy.rightMeasurement (ι := Fin 1) Q) := by
  have hBob : strategy.bob = strategy.alice := rfl
  obtain ⟨P, Q, hP, hQ, _, _, hpair⟩ :=
    exists_projective_polynomial_POVMs_of_winProb (k := 10 ^ 30) (n := 1) (d := 0)
      (by simp) strategy strategy_projective (by rw [hBob]; exact strategy_projective)
  simp only [strategy_score, sub_self, Nat.cast_zero, zero_div, Nat.cast_one,
    one_add_one_eq_two] at hpair
  have h := hpair.trans soundnessErrors_at_zero.2
  exact ⟨P, Q, hP, hQ, by linarith⟩

open scoped Kronecker

private noncomputable def weight {A : Type*} [DecidableEq A] (a b x : A) (i : Bool) : ℝ :=
  if i then ((if x = a then 1 else 0) + (if x = b then 1 else 0)) / 2
  else if x = a then 1 else 0

private noncomputable def enlargedPOVM {A : Type*} [Fintype A] [DecidableEq A]
    (a b : A) : POVM A Bool where
  effect x := Matrix.diagonal (fun i => (weight a b x i : ℂ))
  posSemidef x := Matrix.posSemidef_diagonal_iff.mpr fun i => Complex.zero_le_real.mpr (by
    unfold weight
    split_ifs <;> norm_num)
  sum_effect := by
    have hw (i : Bool) : (∑ x, weight a b x i) = 1 := by
      cases i
      · simp [weight, Finset.sum_ite_eq']
      · change (∑ x, (((if x = a then 1 else 0) + (if x = b then 1 else 0)) : ℝ) / 2) = 1
        rw [← Finset.sum_div, Finset.sum_add_distrib]
        simp [Finset.sum_ite_eq']
    ext i j
    by_cases h : i = j
    · subst j
      simpa only [Matrix.sum_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
        ← Complex.ofReal_sum, Complex.ofReal_one] using congrArg Complex.ofReal (hw i)
    · simp [Matrix.sum_apply, h]

private noncomputable def enlargedStrategy :
    QuantumStrategy (Question (ZMod 3) 2) (Question (ZMod 3) 2)
      (Answer (ZMod 3) 2) (Answer (ZMod 3) 2) Bool (Fin 1) := by
  classical
  exact {
    state := EuclideanSpace.single (false, 0) 1
    norm_state := by simp
    alice := fun q => enlargedPOVM (honest constantPoly q) (.inl 0)
    bob := strategy.bob }

private theorem enlarged_not_projective :
    ¬ (enlargedStrategy.alice (.point 0)).toMeasurement.IsProjective := by
  classical
  intro h
  have hm := congrArg (fun M : Matrix Bool Bool ℂ => M true true) (h (.inl 2))
  have hne : Sum.inl (2 : ZMod 3) ≠ (Sum.inl 0 : Answer (ZMod 3) 2) := by decide
  norm_num [enlargedStrategy, enlargedPOVM, POVM.toMeasurement_effect,
    weight, honest_point, constantPoly, hne] at hm

private theorem enlarged_answers (x y : Question (ZMod 3) 2) :
    enlargedStrategy.answers x y = strategy.answers x y := by
  classical
  unfold strategy
  rw [QuantumStrategy.answers_ofDeterministic]
  ext ⟨a, b⟩
  rw [QuantumStrategy.answers_apply, PMF.pure_apply]
  have he : (star enlargedStrategy.state.ofLp ⬝ᵥ
      (((enlargedStrategy.alice x).effect a ⊗ₖ (enlargedStrategy.bob y).effect b) *ᵥ
        enlargedStrategy.state.ofLp)).re =
        if a = honest constantPoly x ∧ b = honest constantPoly y then 1 else 0 := by
    let p : Bool × Fin 1 := (false, 0)
    have hstar : star (Pi.single (M := fun _ => ℂ) p 1) = Pi.single p 1 := by
      funext j
      by_cases hj : j = p <;> simp [hj]
    change (star (Pi.single (M := fun _ => ℂ) p 1) ⬝ᵥ
      (((enlargedStrategy.alice x).effect a ⊗ₖ (enlargedStrategy.bob y).effect b) *ᵥ
        Pi.single p 1)).re = _
    rw [hstar, single_dotProduct, Matrix.mulVec_single_one]
    by_cases hb : b = honest constantPoly y <;>
      simp [p, enlargedStrategy, enlargedPOVM, weight, strategy, QuantumStrategy.ofDeterministic,
        POVM.const, Matrix.col_apply, hb]
  rw [he]
  by_cases ha : a = honest constantPoly x <;> by_cases hb : b = honest constantPoly y <;>
    simp [ha, hb]

/-- A genuinely nonprojective finite tensor strategy has the honest score on
its supported basis coordinates. Soundness returns polynomial POVMs on the
original unequal local spaces with agreement at least one half. -/
example :
    ¬ (enlargedStrategy.alice (.point 0)).toMeasurement.IsProjective ∧
    ∃ (P : POVM (BoundedPolynomial (ZMod 3) 2 0) Bool)
      (Q : POVM (BoundedPolynomial (ZMod 3) 2 0) (Fin 1)),
      1 / 2 ≤ Measurement.agreement enlargedStrategy.toCommuting.state
        (QuantumStrategy.leftMeasurement (κ := Fin 1) P)
        (QuantumStrategy.rightMeasurement (ι := Bool) Q) := by
  refine ⟨enlarged_not_projective, ?_⟩
  have hs : (game (F := ZMod 3) 1 0).quantumWinProb enlargedStrategy = 1 := by
    rw [← strategy_score, TwoProverGame.quantumWinProb, TwoProverGame.quantumWinProb]
    congr 1
    exact funext fun x => funext (enlarged_answers x)
  obtain ⟨P, Q, _, _, hp⟩ := exists_polynomial_POVMs_of_winProb
    (k := 10 ^ 30) (n := 1) (d := 0) (by simp) enlargedStrategy
  simp only [hs, sub_self, Nat.cast_zero, zero_div, Nat.cast_one, one_add_one_eq_two] at hp
  have h := hp.trans soundnessErrors_at_zero.2
  exact ⟨P, Q, by linarith⟩

end Merged.LowIndividualDegreeDegreeZero
end

/-! ## LowIndividualDegreeOneCoordinate.lean -/

section
namespace Merged.LowIndividualDegreeOneCoordinate

open Cslib.PCP Cslib.PCP.LowIndividualDegree Cslib.Quantum
open Cslib.Probability.PMF (uniformOfFintype)
open scoped BigOperators MatrixOrder ComplexOrder

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private noncomputable def identityPoly : MvPolynomial (Fin 1) (ZMod 3) := MvPolynomial.X 0

private noncomputable def strategy :
    QuantumStrategy (Question (ZMod 3) 1) (Question (ZMod 3) 1)
      (Answer (ZMod 3) 1) (Answer (ZMod 3) 1) (Fin 1) (Fin 1) :=
  open Classical in
  QuantumStrategy.ofDeterministic (honest identityPoly) (honest identityPoly)

private theorem strategy_axis_score :
  (branchGame (F := ZMod 3) 0 1 .axis).commutingWinProb strategy.toCommuting = 1 := by
  classical
  rw [TwoProverGame.commutingWinProb_toCommuting]
  unfold strategy
  rw [TwoProverGame.quantumWinProb_ofDeterministic]
  exact winProb_branch_honest identityPoly (by intro i; fin_cases i; simp [identityPoly]) .axis

/-- Evaluating the extracted polynomial measurements attains perfect agreement for this
nonconstant honest strategy. -/
example :
    let S := strategy.toCommuting
    ∃ (P R : Measurement (PolynomialFunction (ZMod 3) 1)
        (Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ)),
      1 ≤ ∑ u, (uniformOfFintype (Point (ZMod 3) 1) u).toReal *
        ((Measurement.agreement S.state ((S.alice (.point u)).map decodePoint)
            (R.map fun f => f.eval u) +
          Measurement.agreement S.state (P.map fun f => f.eval u)
            ((S.bob (.point u)).map decodePoint)) / 2) := by
  intro S
  classical
  obtain ⟨P, R, _, _, h⟩ := exists_polynomial_measurements_one S 1
  exact ⟨P, R, strategy_axis_score ▸ h⟩

/-- The same honest strategy witnesses perfect matching mass in the local induction format. -/
example :
    ∃ G : POVM (Option (BoundedPolynomial (ZMod 3) 1 1)) (Fin 1),
      1 ≤ 𝔼 u : Point (ZMod 3) 1, ∑ g : BoundedPolynomial (ZMod 3) 1 1,
        (strategy.toCommuting.state
          ((QuantumStrategy.rightMeasurement (ι := Fin 1) G).effect (some g) *
            (decodedPoint strategy.toCommuting.alice u).effect
              (MvPolynomial.eval u g.val))).re := by
  have hs (a b : Fin 1) : strategy.state.ofLp (a, b) = strategy.state.ofLp (b, a) := by
    rw [Subsingleton.elim a b]
  obtain ⟨G, hG⟩ := exists_one_coordinate_polynomial_POVM strategy rfl hs 1
  exact ⟨G, strategy_axis_score ▸ hG⟩

end Merged.LowIndividualDegreeOneCoordinate
end

/-! ## LowIndividualDegreePasting.lean -/

section
namespace Merged.LowIndividualDegreePasting

open Cslib.PCP Cslib.PCP.LowIndividualDegree Cslib.Quantum MvPolynomial Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator BigOperators Real
open Matrix CslibFrontierTests.QubitMeasurementFixture

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private abbrev F := ZMod 3

private def nodes : Fin 3 ↪ F := (ZMod.finEquiv 3).toEquiv.toEmbedding

private noncomputable def zeroSlice : BoundedPolynomial F 1 1 := ⟨0, by simp⟩

private noncomputable def linearSlice : BoundedPolynomial F 1 1 := ⟨X 0, by
  intro i
  simp [Subsingleton.elim i 0]⟩

private noncomputable def productPoly : BoundedPolynomial F 2 1 :=
  ⟨X (Fin.last 1) * X (Fin.castSucc (0 : Fin 1)), fun i => by
    apply (degreeOf_mul_le _ _ _).trans
    fin_cases i <;> simp [degreeOf_X]⟩

private noncomputable def partialSlices (i : Fin 3) : Option (BoundedPolynomial F 1 1) :=
  if i = 0 then some zeroSlice else if i = 1 then some linearSlice else none

/-- Two compatible slices and one failure recover the bivariate product. -/
example : pasteOutcome nodes partialSlices = some productPoly := by
  apply (pasteOutcome_eq_some_iff _ _ _).mpr
  constructor
  · have hs : successfulSlices partialSlices = {0, 1} := by
      ext i
      fin_cases i <;> simp [partialSlices]
    rw [hs]
    decide
  · unfold FitsSlices
    intro i q h
    fin_cases i
    · have hq : q = zeroSlice := by simpa [partialSlices, eq_comm] using h
      subst q
      apply Subtype.ext
      change specializeLast (0 : F) productPoly.val = _
      change specializeLast (0 : F) (X (Fin.last 1) * X (Fin.castSucc (0 : Fin 1))) = 0
      rw [map_mul, specializeLast_X_last, specializeLast_X_castSucc, map_zero, zero_mul]
    · have hq : q = linearSlice := by simpa [partialSlices, eq_comm] using h
      subst q
      apply Subtype.ext
      change specializeLast (1 : F) productPoly.val = _
      change specializeLast (1 : F) (X (Fin.last 1) * X (Fin.castSucc (0 : Fin 1))) = X 0
      rw [map_mul, specializeLast_X_last, specializeLast_X_castSucc, map_one, one_mul]
    · simp [partialSlices] at h

private noncomputable def inconsistentSlices (i : Fin 3) :
    Option (BoundedPolynomial F 1 1) :=
  if i = 2 then some linearSlice else some zeroSlice

/-- Once two zero slices force the zero polynomial, an incompatible third slice fails. -/
private theorem inconsistentSlices_fail : pasteOutcome nodes inconsistentSlices = none := by
  cases h : pasteOutcome nodes inconsistentSlices with
  | none => rfl
  | some p =>
    exfalso
    have hf := (pasteOutcome_eq_some_iff _ _ _).mp h
    have hzero : p.val = 0 := by
      apply Cslib.ForMathlib.MvPolynomial.eq_of_specializeLast_eq (s := ({0, 1} : Finset (Fin 3)))
        nodes.injective.injOn
      · exact (p.prop (Fin.last 1)).trans_lt (by decide)
      · simp
      · intro j hj
        have hne : j ≠ 2 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl <;> decide
        have hv := hf.2 j zeroSlice (by simp [inconsistentSlices, hne])
        change specializeLast (nodes j) p.val = specializeLast (nodes j) (0 : MvPolynomial _ _)
        rw [map_zero]
        exact congrArg Subtype.val hv
    have hv := hf.2 (2 : Fin 3) linearSlice (by simp [inconsistentSlices])
    have hv' : specializeLast (nodes (2 : Fin 3)) p.val = X 0 := congrArg Subtype.val hv
    rw [hzero, map_zero] at hv'
    exact (X_ne_zero (R := F) (0 : Fin 1)) hv'.symm


open scoped Classical in
/-- The three incompatible slices can agree with a line at at most one prefix. -/
example :
    (Finset.univ.filter fun u => LocallyInterpolable nodes inconsistentSlices u).card ≤ 1 := by
  have hcard : 1 < (successfulSlices inconsistentSlices).card := by
    have h : successfulSlices inconsistentSlices = Finset.univ := by
      ext i
      by_cases hi : i = 2 <;> simp [inconsistentSlices, hi]
    rw [h, Finset.card_univ]
    decide
  have h := card_locallyInterpolable_mul_card_le nodes inconsistentSlices hcard
    inconsistentSlices_fail
  simp only [ZMod.card, Nat.pow_one, Nat.one_mul] at h
  omega

private def twoNodes : Fin 2 ↪ F :=
  (Fin.castSuccEmb (n := 2)).trans nodes

private noncomputable def zeroTranscript (_ : Fin 2) : Option (BoundedPolynomial F 1 1) :=
  some zeroSlice

/-- A zero readout differs from the line `t ↦ t` at the unsampled coordinate two.
The mismatch bound charges the disagreement on the sampled coordinate one. -/
example :
    ((PMF.pure (zeroTranscript, ())).map (Prod.map (pasteOutcome twoNodes) id)).toOuterMeasure
        (pastedLineMismatch (d := 1) (m := 1) (0 : Fin 1 → F) 2 (fun (_ : Unit) t => t)) = 1 ∧
      (∑ i : Fin 2, ((PMF.pure (zeroTranscript, ())).toOuterMeasure
        (sliceLineMismatch (0 : Fin 1 → F) twoNodes (fun (_ : Unit) t => t) i)).toReal) = 1 := by
  classical
  let p : BoundedPolynomial F 2 1 := ⟨0, by simp⟩
  have hp : pasteOutcome twoNodes zeroTranscript = some p := by
    apply (pasteOutcome_eq_some_iff _ _ _).mpr
    constructor
    · have hs : successfulSlices zeroTranscript = Finset.univ := by
        ext i
        simp [zeroTranscript]
      rw [hs]
      decide
    · intro i q h
      have he : q = zeroSlice := (Option.some.inj h).symm
      subst q
      apply Subtype.ext
      change specializeLast _ (0 : MvPolynomial (Fin 2) F) = 0
      exact map_zero _
  constructor
  · rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_pure_apply]
    have hm : (Prod.map (pasteOutcome twoNodes) id (zeroTranscript, ())) ∈
        pastedLineMismatch (d := 1) (0 : Fin 1 → F) 2 (fun (_ : Unit) t => t) := by
      unfold pastedLineMismatch
      refine ⟨p, hp, ?_⟩
      change eval (Fin.snoc (0 : Fin 1 → F) (2 : F)) (0 : MvPolynomial (Fin 2) F) ≠ 2
      rw [map_zero]
      decide
    exact ite_eq_left hm
  · rw [Fin.sum_univ_two]
    have hzero :
        (zeroTranscript, ()) ∉ sliceLineMismatch (0 : Fin 1 → F) twoNodes
          (fun (_ : Unit) t => t) (0 : Fin 2) := by
      rintro ⟨q, he, hne⟩
      have hq : q = zeroSlice := (Option.some.inj he).symm
      subst q
      apply hne
      change eval (0 : Fin 1 → F) (0 : MvPolynomial (Fin 1) F) = 0
      exact map_zero _
    have hone :
        (zeroTranscript, ()) ∈ sliceLineMismatch (0 : Fin 1 → F) twoNodes
          (fun (_ : Unit) t => t) (1 : Fin 2) := by
      refine ⟨zeroSlice, rfl, ?_⟩
      change eval (0 : Fin 1 → F) (0 : MvPolynomial (Fin 1) F) ≠ 1
      rw [map_zero]
      exact zero_ne_one
    simp only [PMF.toOuterMeasure_pure_apply, hzero, hone, ↓reduceIte,
      ENNReal.toReal_zero, ENNReal.toReal_one, zero_add]
private noncomputable def zeroConstant : BoundedPolynomial F 0 0 := ⟨0, fun i => Fin.elim0 i⟩
private noncomputable def zeroPaste : BoundedPolynomial F 1 0 := ⟨0, by simp⟩

private noncomputable def singleSlice (x : F) :
    Measurement (Option (BoundedPolynomial F 0 0)) ℂ := by
  classical
  exact Measurement.const (if x = 0 then some zeroConstant else none)

private theorem singleSlice_projective (x : F) : (singleSlice x).IsProjective := by
  classical
  exact Measurement.isProjective_const _

private def singletonEmbedding (x : F) : Fin 1 ↪ F :=
  ⟨fun _ => x, fun _ _ _ => Subsingleton.elim _ _⟩

private def singletonEquiv : (Fin 1 ↪ F) ≃ F where
  toFun x := x 0
  invFun := singletonEmbedding
  left_inv x := by
    ext i
    rw [Subsingleton.elim i 0]
    rfl
  right_inv _ := rfl

private theorem fixed_single_slice_effect (x : Fin 1 ↪ F) (p : BoundedPolynomial F 1 0) :
    (pasteProjectiveSlices x singleSlice singleSlice_projective).effect (some p) =
      if p = zeroPaste ∧ x 0 = 0 then 1 else 0 := by
  classical
  let g (_ : Fin 1) := some zeroConstant
  have hg : pasteOutcome x g = some zeroPaste := by
    apply (pasteOutcome_eq_some_iff _ _ _).mpr
    refine ⟨Finset.card_pos.mpr ⟨0, by simp [g]⟩, ?_⟩
    intro i q h
    have hq := Option.some.inj h
    subst q
    apply Subtype.ext
    change specializeLast (x i) (0 : MvPolynomial (Fin 1) F) = 0
    exact map_zero _
  have hread : (0 < (successfulSlices g).card ∧ FitsSlices x g p) ↔ p = zeroPaste := by
    rw [← pasteOutcome_eq_some_iff, hg, Option.some.injEq, eq_comm]
  rw [pasteProjectiveSlices_effect_some]
  simp only [Measurement.sequentialProjective_effect_one, sum_filter]
  by_cases hx : x 0 = 0
  · rw [sum_eq_single_of_mem g (mem_univ g)]
    · by_cases hp : p = zeroPaste
      · rw [ite_eq_left (hread.mpr hp), ite_eq_left ⟨hp, hx⟩]
        simp [singleSlice, Measurement.const, g, hx]
      · rw [ite_eq_right (fun h => hp (hread.mp h))]
        simp [hp]
    · intro w _ hne
      have hw : w 0 ≠ some zeroConstant := fun he => hne (by
        funext i
        simpa only [Subsingleton.elim i (0 : Fin 1), g] using he)
      simp [singleSlice, Measurement.const, hx, hw]
  · simp only [hx, and_false, ite_false]
    refine sum_eq_zero fun w _ => ?_
    by_cases hw : w 0 = none
    · have hnone : successfulSlices w = ∅ := by
        ext i
        simp [Subsingleton.elim i (0 : Fin 1), hw]
      simp [hnone]
    · simp [singleSlice, Measurement.const, hx, hw]

private instance : Nonempty (Fin 1 ↪ F) := ⟨singletonEmbedding 0⟩

private theorem averaged_single_slice_effect (p : BoundedPolynomial F 1 0) :
    (pasteSlices 1 singleSlice singleSlice_projective).effect (some p) =
      if p = zeroPaste then 1 / 3 else 0 := by
  classical
  let _ : Fintype (Fin 1 ↪ F) := Fintype.ofFinite _
  rw [pasteSlices_effect]
  have hcard : Fintype.card (Fin 1 ↪ F) = 3 :=
    (Fintype.card_congr singletonEquiv).trans (ZMod.card 3)
  simp only [fixed_single_slice_effect, Cslib.Probability.PMF.uniformOfFintype_apply, hcard,
    ENNReal.toReal_inv]
  let term (t : F) : ℂ := (3 : ℝ)⁻¹ • (if p = zeroPaste ∧ t = 0 then 1 else 0)
  change (∑ x : Fin 1 ↪ F, term (singletonEquiv x)) = _
  rw [Equiv.sum_comp]
  by_cases hp : p = zeroPaste
  · simp [term, hp, one_div, Algebra.smul_def]
  · simp [term, hp]

private theorem averaged_single_slice_failure :
    (pasteSlices 1 singleSlice singleSlice_projective).effect none = 2 / 3 := by
  classical
  have h := (pasteSlices 1 singleSlice singleSlice_projective).sum_effect
  rw [Fintype.sum_option] at h
  simp only [averaged_single_slice_effect, sum_ite_eq', mem_univ, ite_true] at h
  linear_combination h

/-- The first measurement sandwiches the second, with distinct values for the
off-diagonal entry when the order is reversed. -/
example :
    let D := binary diagonalProjection diagonalProjection_star diagonalProjection_sq
    let U := binary uniformProjection uniformProjection_star uniformProjection_sq
    let hD := binary_projective _ diagonalProjection_star diagonalProjection_sq
    let hU := binary_projective _ uniformProjection_star uniformProjection_sq
    ((Measurement.sequentialProjective ![D, U] (pair_projective D U hD hU)).effect
      (fun _ => true)) 0 1 = 0 ∧
    ((Measurement.sequentialProjective ![U, D] (pair_projective U D hU hD)).effect
      (fun _ => true)) 0 1 = 1 / 4 := by
  intro D U hD hU
  constructor
  · rw [Measurement.sequentialProjective_effect_succ, Measurement.sequentialProjective_effect_one]
    change (diagonalProjection * uniformProjection * diagonalProjection) 0 1 = 0
    norm_num [diagonalProjection, uniformProjection, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [Measurement.sequentialProjective_effect_succ, Measurement.sequentialProjective_effect_one]
    change (uniformProjection * diagonalProjection * uniformProjection) 0 1 = 1 / 4
    norm_num [diagonalProjection, uniformProjection, Matrix.mul_apply, Fin.sum_univ_two]

private noncomputable def zeroVerifier (φ : AlgState ℂ) :
    CommutingStrategy (Question F 1) (Question F 1) (Answer F 1) (Answer F 1) ℂ := by
  classical
  exact {
    state := φ
    alice q := Measurement.const (honest zeroPaste.val q)
    bob q := Measurement.const (honest zeroPaste.val q)
    commute _ _ _ _ := Commute.all _ _ }

private theorem zeroVerifier_score (φ : AlgState ℂ) (b : Branch) :
    (branchGame (F := F) 0 0 b).commutingWinProb (zeroVerifier φ) = 1 := by
  classical
  let reply := honest zeroPaste.val
  have h (x y : Question F 1) :
      (zeroVerifier φ).answers x y = PMF.pure (reply x, reply y) := by
    ext ⟨a, c⟩
    rw [CommutingStrategy.answers_apply, PMF.pure_apply]
    by_cases ha : a = reply x <;> by_cases hc : c = reply y <;>
      simp [zeroVerifier, CommutingStrategy.prob, Measurement.const, reply, ha, hc]
  calc
    _ = (branchGame (F := F) 0 0 b).quantumWinProb
        (QuantumStrategy.ofDeterministic reply reply) := by
      rw [TwoProverGame.commutingWinProb, TwoProverGame.quantumWinProb]
      congr 1
      funext x y
      rw [h, QuantumStrategy.answers_ofDeterministic]
    _ = 1 := by
      rw [TwoProverGame.quantumWinProb_ofDeterministic]
      exact winProb_branch_honest zeroPaste.val zeroPaste.prop b

private theorem singleSlice_mismatch_zero (φ : AlgState ℂ) (u : Point F 0) (t : F) :
    Measurement.successfulMismatch φ (evaluatePolynomialMeasurement (singleSlice t) u)
      (decodedPoint (zeroVerifier φ).bob (Fin.snoc u t)) = 0 := by
  classical
  rw [evaluatePolynomialMeasurement, decodedPoint, Measurement.successfulMismatch_map_map]
  refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
  by_cases ht : t = 0
  · have hv : honest zeroPaste.val (.point (Fin.snoc u 0)) = Sum.inl (0 : F) := by
      rw [honest_point]
      simp [zeroPaste]
    have hz : eval u zeroConstant.val = 0 := by simp [zeroConstant]
    by_cases ha : a = some zeroConstant <;> by_cases hb : b = Sum.inl (0 : F) <;>
      simp [singleSlice, zeroVerifier, Measurement.const, hv, hz, ht, ha, hb]
  · by_cases ha : a = none <;>
      simp [singleSlice, Measurement.const, ht, ha]

/-- A one-slice paste passes the degree-zero threshold. The successful effect has
mass one third and agrees with the honest point answer. The two thirds of failure
mass contribute zero to the verifier-pasting mismatch bound. -/
example (φ : AlgState ℂ) :
    (pasteSlices 1 singleSlice singleSlice_projective).effect (some zeroPaste) = 1 / 3 ∧
    (pasteSlices 1 singleSlice singleSlice_projective).effect none = 2 / 3 ∧
    (𝔼 u : Point F 0, 𝔼 t : F, Measurement.successfulMismatch φ
      (evaluatePolynomialMeasurement (pasteSlices 1 singleSlice singleSlice_projective)
        (Fin.snoc u t)) (decodedPoint (zeroVerifier φ).bob (Fin.snoc u t))) ≤ 0 := by
  classical
  refine ⟨by simp [averaged_single_slice_effect], averaged_single_slice_failure, ?_⟩
  have hpair : (𝔼 x : F, 𝔼 y : F,
      Measurement.successfulPairDefect φ (singleSlice x) (singleSlice y)) ≤ 0 := by
    simp [Measurement.successfulPairDefect, mul_comm]
  have hcopy : (𝔼 x : F, Measurement.successfulCopyDefect φ (singleSlice x) (singleSlice x)) ≤ 0 :=
    by simp [Measurement.successfulCopyDefect]
  have hp : (𝔼 u : Point F 0, 𝔼 t : F, Measurement.successfulMismatch φ
      (evaluatePolynomialMeasurement (singleSlice t) u)
      (decodedPoint (zeroVerifier φ).bob (Fin.snoc u t))) ≤ 0 := by
    simp [singleSlice_mismatch_zero]
  have h := average_pastedPointMismatch_le_of_verifier 1 (zeroVerifier φ)
    singleSlice singleSlice singleSlice_projective singleSlice_projective
    (fun _ _ _ _ => Commute.all _ _) (fun _ _ _ _ => Commute.all _ _)
    hpair hcopy hp
  norm_num [zeroVerifier_score] at h ⊢
  exact h

open scoped Classical in
/-- Even a successful slice cannot meet the degree-one threshold on a single
sample. Completion puts the resulting unit failure effect on the chosen polynomial. -/
example :
    let M (_ : F) : Measurement (Option (BoundedPolynomial F 1 1)) ℂ :=
      Measurement.const (some zeroSlice)
    let hp (_ : F) := Measurement.isProjective_const (A := ℂ) (some zeroSlice)
    (pasteSlices 1 M hp).effect none = 1 ∧
      (completedPaste 1 M hp productPoly).effect productPoly = 1 := by
  intro M hp
  have hs (p : BoundedPolynomial F 2 1) : (pasteSlices 1 M hp).effect (some p) = 0 := by
    rw [pasteSlices_effect]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [pasteProjectiveSlices_effect_some]
    suffices hempty : (Finset.univ.filter fun g : Fin 1 → Option (BoundedPolynomial F 1 1) =>
        1 < (successfulSlices g).card ∧ FitsSlices x g p) = ∅ by
      rw [hempty, Finset.sum_empty, smul_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro g hg
    have hcard := Finset.card_le_univ (successfulSlices g)
    simp only [Fintype.card_fin] at hcard
    exact (not_lt_of_ge hcard) (Finset.mem_filter.mp hg).2.1
  have hf : (pasteSlices 1 M hp).effect none = 1 := by
    rw [Measurement.effect_none_eq_one_sub_successfulEffect]
    simp [Measurement.successfulEffect, hs]
  exact ⟨hf, by rw [completedPaste_effect]; simp [hf, hs]⟩

end Merged.LowIndividualDegreePasting
end

/-! ## LowIndividualDegreeSliceBoundedness.lean -/

section
open Cslib.PCP Cslib.PCP.LowIndividualDegree Cslib.Quantum Matrix Finset
open CslibFrontierTests.QubitMeasurementFixture
open scoped BigOperators Real MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace CslibFrontierTests.LowIndividualDegreeSliceBoundedness

private abbrev F := ZMod 2

private noncomputable def zeroSlice : BoundedPolynomial F 0 0 := ⟨0, fun i => Fin.elim0 i⟩

private noncomputable def P : Measurement (Option (BoundedPolynomial F 0 0)) Mat :=
  open Classical in
  (binary diagonalProjection diagonalProjection_star diagonalProjection_sq).map
    (fun b => if b then some zeroSlice else none)

private noncomputable def N : Measurement (Option Unit) Mat :=
  (binary uniformProjection uniformProjection_star uniformProjection_sq).map
    (fun b => if b then some () else none)

private noncomputable def B (_ : Point F 0) : Measurement F Mat := Measurement.const 0

private theorem commute_const_effect {α : Type*} [Fintype α] [DecidableEq α]
    (e : Mat) (a b : α) : Commute e ((Measurement.const a : Measurement α Mat).effect b) := by
  simp only [Measurement.const]
  split_ifs
  · exact Commute.one_right _
  · exact Commute.zero_right _

private noncomputable def failureTerm : ℝ :=
  𝔼 u : Point F 0, ∑ a : Unit, ∑ b : F,
    (φ (N.effect (some a) * (evaluatePolynomialMeasurement P u).effect (some b) *
      N.effect (some a) * P.effect none * (B u).effect b)).re

private theorem failureTerm_bound : |failureTerm| ≤ √((φ (P.effect none * 1)).re) := by
  classical
  exact abs_average_evaluated_sandwich_failure_le φ P N
    ((binary_projective _ _ _).map _) ((binary_projective _ _ _).map _)
    B 1 zero_le_one (fun g => (averagePolynomialPointEffect_mem_Icc B g).2)
    (fun _ _ b => commute_const_effect _ 0 b)
    (fun _ _ b => commute_const_effect _ 0 b)
    (fun _ => Commute.one_right _) (fun _ => Commute.one_right _)

/-- The example has a genuine nonzero failure contribution and the public bound applies. -/
example : failureTerm = 1 / 4 ∧ |failureTerm| ≤ √((φ (P.effect none * 1)).re) := by
  refine ⟨?_, failureTerm_bound⟩
  classical
  have hP (u : Point F 0) :
      (evaluatePolynomialMeasurement P u).effect (some 0) = diagonalProjection := by
    simp [evaluatePolynomialMeasurement, P, Measurement.map_map, Measurement.map_effect,
      binary, sum_filter, zeroSlice]
  have hPnone : P.effect none = 1 - diagonalProjection := by
    simp [P, Measurement.map_effect, binary, sum_filter]
  have hN : N.effect (some ()) = uniformProjection := by
    simp [N, Measurement.map_effect, binary, sum_filter]
  have hconst (u : Point F 0) :
      (∑ b : F, (φ (N.effect (some ()) *
        (evaluatePolynomialMeasurement P u).effect (some b) * N.effect (some ()) *
        P.effect none * (B u).effect b)).re) =
        (φ (uniformProjection * diagonalProjection * uniformProjection *
          (1 - diagonalProjection))).re := by
    rw [sum_eq_single_of_mem 0 (mem_univ 0)]
    · simp [B, Measurement.const, hP, hPnone, hN]
    · intro b _ hb
      simp [B, Measurement.const, hb]
  simp only [failureTerm, Fintype.sum_unique, hconst, Fintype.expect_const]
  norm_num [φ, AlgState.vector_apply, basisVector, EuclideanSpace.single, Matrix.mul_apply,
    Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_two, uniformProjection,
    diagonalProjection,
    Matrix.one_apply]

private noncomputable def slices (x : F) : Measurement (Option (BoundedPolynomial F 0 0)) Mat :=
  if x = 0 then P else N.map (Option.map fun _ => zeroSlice)

private theorem slices_projective (x : F) : (slices x).IsProjective := by
  classical
  by_cases hx : x = 0
  · simpa only [slices, ite_eq_left hx, P] using
      (binary_projective diagonalProjection diagonalProjection_star diagonalProjection_sq).map
        (fun b => if b then some zeroSlice else none)
  · simpa only [slices, ite_eq_right hx, N] using
      ((binary_projective uniformProjection uniformProjection_star uniformProjection_sq).map
        (fun b => if b then some () else none)).map (Option.map fun _ => zeroSlice)

private noncomputable def verifier :
    CommutingStrategy (Question F 1) (Question F 1) (Answer F 1) (Answer F 1) Mat where
  state := φ
  alice _ := Measurement.const (.inl 0)
  bob _ := Measurement.const (.inl 0)
  commute _ _ _ _ := by
    simp only [Measurement.const]
    split_ifs <;> first | exact Commute.one_right _ | exact Commute.zero_right _

private theorem verifier_decodedPoint (w : Point F 1) :
    decodedPoint verifier.alice w = (Measurement.const 0 : Measurement F Mat) := by
  classical
  ext a
  simp only [decodedPoint, verifier, Measurement.map_effect, sum_filter, Measurement.const]
  rw [sum_eq_single_of_mem (.inl 0 : Answer F 1) (mem_univ _)]
  · simp [eq_comm]
  · intro b _ hb
    simp [hb]

/-- The two slices have noncommuting successful projections. Their commutator
defect is nevertheless bounded by the public theorem with its actual hypotheses. -/
example :
    ¬ Commute ((slices 0).effect (some zeroSlice)) ((slices 1).effect (some zeroSlice)) ∧
    (𝔼 u : Point F 1, 𝔼 v : Point F 1, Measurement.successfulPairDefect φ
      (evaluatePolynomialMeasurement (slices (u 0)) (Fin.init u))
      (evaluatePolynomialMeasurement (slices (v 0)) (Fin.init v))) ≤
      2 * (4 * √2 + 2 * √(64 * (1 - (branchGame (F := F) 0 0 .diagonal).commutingWinProb
        verifier)) + 2 + 2) := by
  classical
  constructor
  · intro h
    have hP : (slices 0).effect (some zeroSlice) = diagonalProjection := by
      simp [slices, P, binary, Measurement.map_effect, sum_filter]
    have hN : (slices 1).effect (some zeroSlice) = uniformProjection := by
      simp [slices, N, binary, Measurement.map_map, Measurement.map_effect, sum_filter]
    rw [hP, hN] at h
    have he := congrArg (fun a : Mat => a 0 1) h.eq
    norm_num [diagonalProjection, uniformProjection, Matrix.mul_apply, Fin.sum_univ_two] at he
  · let copy (_ : F) : Measurement (Option (BoundedPolynomial F 0 0)) Mat :=
      Measurement.const none
    have hcopy : (𝔼 x, Measurement.successfulCopyDefect φ (slices x) (copy x)) ≤ 1 := by
      apply expect_le univ_nonempty
      intro x _
      simpa only [Measurement.successfulCopyDefect, copy, Measurement.const, reduceCtorEq,
        ite_false, sub_zero, mul_one, AlgState.norm_one, one_pow] using
        Measurement.sum_norm_some_effect_mul_sq_le φ (slices x) (slices_projective x) 1
    have hmismatch (w : Point F 1) :
        Measurement.successfulMismatch φ
          (evaluatePolynomialMeasurement (slices (w (Fin.last 0))) (Fin.init w))
          (decodedPoint verifier.alice w) ≤ 1 := by
      let E := evaluatePolynomialMeasurement (slices (w (Fin.last 0))) (Fin.init w)
      rw [verifier_decodedPoint]
      unfold Measurement.successfulMismatch
      calc
        _ ≤ ∑ a : F, (φ (E.effect (some a))).re := by
          refine sum_le_sum fun a _ => ?_
          rw [mul_sub, mul_one, map_sub, Complex.sub_re]
          exact sub_le_self _ (φ.re_apply_nonneg (Commute.mul_nonneg (E.nonneg _)
            ((Measurement.const (0 : F)).nonneg a) (commute_const_effect _ 0 a)))
        _ ≤ 1 := by
          simp only [← Complex.re_sum, ← map_sum]
          exact φ.re_apply_le_one E.successfulEffect_mem_Icc.2
    have h := evaluatedSlice_successfulPairDefect_le verifier
      (fun _ => Measurement.isProjective_const _) (fun _ => Measurement.isProjective_const _)
      0 slices slices_projective (fun _ => 1) (fun _ => zero_le_one)
      (fun x g => (averagePolynomialPointEffect_mem_Icc _ g).2)
      (fun x w g a => by rw [verifier_decodedPoint]; exact commute_const_effect _ 0 a)
      (fun _ _ _ => Commute.one_right _) copy (fun _ => Measurement.isProjective_const _)
      (fun _ _ _ _ => commute_const_effect _ none _) (ξ := 1) (ζ := 1) (η := 1)
      hcopy
      (expect_le univ_nonempty fun x _ => by
        rw [mul_one]
        exact φ.re_apply_le_one ((slices x).effect_le_one none))
      (expect_le univ_nonempty fun w _ => hmismatch w)
    simpa [verifier, show (Fin.last 0 : Fin 1) = 0 by decide] using h

/-- Coarsening two deterministic measurements to the same successful outcome
reduces their squared copy defect from two to zero. -/
example :
    let L : Measurement (Option Bool) Mat := Measurement.const (some false)
    let R : Measurement (Option Bool) Mat := Measurement.const (some true)
    let f : Bool → Unit := fun _ => ()
    Measurement.successfulCopyDefect φ L R = 2 ∧
    Measurement.successfulCopyDefect φ (L.map (Option.map f)) (R.map (Option.map f)) = 0 ∧
    Measurement.successfulCopyDefect φ (L.map (Option.map f)) (R.map (Option.map f)) ≤
      Measurement.successfulCopyDefect φ L R := by
  intro L R f
  refine ⟨?_, ?_, Measurement.successfulCopyDefect_map_le φ L R
    (Measurement.isProjective_const _) (Measurement.isProjective_const _)
    (fun _ _ => commute_const_effect _ _ _) f⟩
  · norm_num [Measurement.successfulCopyDefect, L, R, Measurement.const, AlgState.norm_neg]
  · simp [Measurement.successfulCopyDefect, L, R, f, Measurement.map_effect, Measurement.const]

/-- One of two relabelings merges both outcomes, and the other distinguishes them.
The recovery estimate applies to the computational and uniform qubit measurements. -/
example :
    let L := (binary diagonalProjection diagonalProjection_star diagonalProjection_sq).map some
    let Q := (binary uniformProjection uniformProjection_star uniformProjection_sq).map some
    let R : Measurement (Option Bool) Mat := Measurement.const (some false)
    let f (u a : Bool) := u && a
    (𝔼 u : Bool, if f u false = f u true then (1 : ℝ) else 0) = 1 / 2 ∧
    Measurement.successfulPairDefect φ L Q ≤
      4 * (𝔼 u : Bool, Measurement.successfulPairDefect φ (L.map (Option.map (f u))) Q) +
        6 * Measurement.successfulCopyDefect φ L R + 2 := by
  intro L Q R f
  have hcollision (a a' : Bool) (hne : a ≠ a') :
      (𝔼 u : Bool, if f u a' = f u a then (1 : ℝ) else 0) = 1 / 2 := by
    cases a <;> cases a' <;> norm_num [f, Fintype.expect_eq_sum_div_card, Fintype.sum_bool] at *
  refine ⟨hcollision true false (by decide), ?_⟩
  have h := Measurement.successfulPairDefect_le_average_map φ L R Q
    ((binary_projective _ _ _).map _) (Measurement.isProjective_const _)
    ((binary_projective _ _ _).map _) (fun _ _ => commute_const_effect _ _ _)
    (fun _ _ => (commute_const_effect _ _ _).symm) f (κ := 1 / 2)
    (by norm_num) (fun a a' hne => (hcollision a a' hne).le)
  norm_num at h
  exact h

end CslibFrontierTests.LowIndividualDegreeSliceBoundedness
end

/-! ## LowIndividualDegreeSlices.lean -/

section
namespace Merged.LowIndividualDegreeSlices

open Cslib.PCP Cslib.PCP.LowIndividualDegree Cslib.Quantum Polynomial
open Cslib.Probability.PMF (uniformOfFintype)
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private abbrev F := ZMod 3
private abbrev L := linePoints (0 : Point F 1) (1 : Point F 1)

private def square (u : L) : F := (u.val 0) ^ 2

private theorem degree_two : LineHasDegree square 2 := by
  refine ⟨0, 1, rfl, X ^ 2, by simp, fun t => ?_⟩
  simp [square, Pi.smul_apply, smul_eq_mul]

private theorem not_degree_one : ¬ LineHasDegree square 1 := by
  intro h
  obtain ⟨p, hp, he⟩ := h.exists_polynomial
  have hEval (t : F) : p.eval t = ((X : Polynomial F) ^ 2).eval t := by
    simpa [square, Pi.smul_apply, smul_eq_mul] using (he t).symm
  have hEq : p = (X : Polynomial F) ^ 2 := by
    apply eq_of_natDegree_lt_card_of_eval_eq p _ Function.injective_id hEval
    rw [natDegree_X_pow, ZMod.card]
    omega
  rw [hEq, natDegree_X_pow] at hp
  omega

private theorem quadratic_accepted_on_lifted_line :
    lineAgrees 2 (appendLine (0 : F) L) (appendPoint 0 0) (appendLineAnswer 0 ⟨L, square⟩) 0 := by
  apply (lineAgrees_appendLineAnswer_iff 0 L 0 2 ⟨L, square⟩ 0).mpr
  refine ⟨rfl, degree_two, ?_⟩
  have hzero : (0 : Point F 1) ∈ L := by
    simpa using mem_linePoints (0 : Point F 1) (1 : Point F 1) (0 : F)
  exact ⟨hzero, by simp [square]⟩

/-- For `d = 1` the two-coordinate cap is two and the one-coordinate cap is one.
The larger diagonal predicate accepts the quadratic answer, but the smaller one rejects it. -/
example :
    accepts 1 (.diagonal (appendLine (0 : F) L)) (.point (appendPoint 0 0))
        (.inr (appendLineAnswer 0 ⟨L, square⟩)) (.inl 0) ∧
      ¬ accepts 1 (.diagonal L) (.point 0) (.inr ⟨L, square⟩) (.inl 0) := by
  exact ⟨quadratic_accepted_on_lifted_line, fun h => not_degree_one h.2.1⟩

/-- Holding the diagonal cap at two preserves acceptance of the same quadratic answer,
including when the point question goes to the first player. -/
example :
    acceptsWithDiagonalCap 1 2 (.point (0 : Point F 1)) (.diagonal L)
      (restrictAnswer (0 : F) (.inl 0))
      (restrictAnswer 0 (.inr (appendLineAnswer 0 ⟨L, square⟩))) := by
  exact acceptsWithDiagonalCap_restrict 0 1 2 (.point 0) (.diagonal L) _ _
    quadratic_accepted_on_lifted_line

private abbrev Observables := Matrix (Fin 1) (Fin 1) ℂ

private noncomputable def honestMeasurement (q : Question F 2) :
    Measurement (Answer F 2) Observables :=
  Measurement.const (honest (MvPolynomial.X 0) q)

private noncomputable def honestStrategy :
    CommutingStrategy (Question F 2) (Question F 2) (Answer F 2) (Answer F 2) Observables where
  state := AlgState.vector (EuclideanSpace.single 0 1) (by simp)
  alice := honestMeasurement
  bob := honestMeasurement
  commute x y a b := by
    unfold honestMeasurement
    simp only [Measurement.const]
    split_ifs <;> simp

private theorem honestMeasurement_isProjective (q : Question F 2) :
    (honestMeasurement q).IsProjective :=
  Measurement.isProjective_const _

/-- On each slice the restricted strategy for the first coordinate keeps its state and
projective measurements. Its mean diagonal loss obeys the fixed-cap bound. -/
example :
    (∀ x : F, (restrictStrategy x honestStrategy).state = honestStrategy.state ∧
      (∀ q, ((restrictStrategy x honestStrategy).alice q).IsProjective) ∧
      (∀ q, ((restrictStrategy x honestStrategy).bob q).IsProjective)) ∧
    (∑ x : F, (uniformOfFintype F x).toReal *
        (1 - (branchGameWithDiagonalCap 0 1 2 .diagonal).commutingWinProb
          (restrictStrategy x honestStrategy))) ≤
      2 * (1 - (branchGameWithDiagonalCap 1 1 2 .diagonal).commutingWinProb honestStrategy) := by
  have hA (q : Question F 2) : (honestStrategy.alice q).IsProjective :=
    honestMeasurement_isProjective q
  have hB (q : Question F 2) : (honestStrategy.bob q).IsProjective :=
    honestMeasurement_isProjective q
  refine ⟨?_, ?_⟩
  · intro x
    refine ⟨restrictStrategy_state (m := 1) x honestStrategy, ?_⟩
    have h := restrictStrategy_isProjective (m := 1) x honestStrategy hA hB
    exact h
  · simpa using commutingBranchLoss_restrict_le 0 1 2 .diagonal honestStrategy

end Merged.LowIndividualDegreeSlices
end
