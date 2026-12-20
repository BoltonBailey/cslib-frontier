/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.TwoProverGame.LowIndividualDegree.PastingConsistency
public import CslibFrontier.Computability.PCP.TwoProverGame.LowIndividualDegree.PointCommutativity
import CslibFrontier.Foundations.Quantum.Algebra.GatedAgreement
import CslibFrontier.Foundations.Data.Finset.Expect

/-!
# Transferring point agreement and boundedness to evaluated slices

Evaluating a projective polynomial measurement preserves success and failure.
Its agreement with a point measurement controls state distance after multiplying
the point effects by the success projection. A positive operator dominating the
averaged point effects controls the term with the failure projection, as in
[Ji, Natarajan, Vidick, Wright and Yuen, Equation (95) and Claims 11.2–11.3]
[JNVWY2020LowIndividualDegree].

## Main results

* `Cslib.PCP.LowIndividualDegree.evaluatedSlice_gated_stateDist_eq` converts
  agreement on successful outcomes into a gated state-distance identity.
* `Cslib.PCP.LowIndividualDegree.abs_average_evaluated_sandwich_failure_le` bounds
  the failure term sandwiched by a second slice's effects.
* `Cslib.PCP.LowIndividualDegree.abs_average_evaluated_failure_pointProduct_le`
  bounds the failure term with two point measurements using the diagonal test.
-/

public section

namespace Cslib.PCP.LowIndividualDegree

open Finset Cslib.Quantum MvPolynomial
open scoped BigOperators Real

variable {F A : Type*} {m d : ℕ} [Field F] [Fintype F] [DecidableEq F]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Agreement of the successful evaluated slice with the point measurement gives the
squared state distance from the point measurement multiplied by the slice success effect. -/
theorem evaluatedSlice_gated_stateDist_eq
    (φ : AlgState A) (P : Measurement (Option (BoundedPolynomial F m d)) A)
    (B : Measurement F A) (hp : P.IsProjective) (hb : B.IsProjective)
    (hc : ∀ a b, Commute (P.effect a) (B.effect b)) (u : (Fin m → F)) :
    (∑ a, φ.norm ((evaluatePolynomialMeasurement P u).effect (some a) -
      P.successfulEffect * B.effect a) ^ 2) =
        2 * Measurement.successfulMismatch φ (evaluatePolynomialMeasurement P u) B := by
  simpa only [evaluatePolynomialMeasurement_successfulEffect] using
    Measurement.sum_norm_sub_success_mul_sq_eq φ (evaluatePolynomialMeasurement P u) B
      (hp.map _) hb fun a b =>
        (Measurement.commute_map_right P _ _ (fun g => (hc g b).symm) a).symm

/-- A positive common majorant of the averaged point effects controls the failure term
after sandwiching an evaluated slice by the successful effects of a second measurement.
This is the fixed-slice estimate underlying Claim 11.2. -/
theorem abs_average_evaluated_sandwich_failure_le {β : Type*} [Fintype β]
    (φ : AlgState A) (P : Measurement (Option (BoundedPolynomial F m d)) A)
    (N : Measurement (Option β) A) (hp : P.IsProjective) (hn : N.IsProjective)
    (B : (Fin m → F) → Measurement F A) (Z : A) (hZ : 0 ≤ Z)
    (hbound : ∀ g : BoundedPolynomial F m d, averagePolynomialPointEffect B g ≤ Z)
    (hpB : ∀ a u b, Commute (P.effect a) ((B u).effect b))
    (hnB : ∀ a u b, Commute (N.effect a) ((B u).effect b))
    (hpZ : ∀ a, Commute (P.effect a) Z) (hnZ : ∀ a, Commute (N.effect a) Z) :
    |𝔼 u : (Fin m → F), ∑ a : β, ∑ b : F, (φ
        (N.effect (some a) * (evaluatePolynomialMeasurement P u).effect (some b) *
          N.effect (some a) * P.effect none * (B u).effect b)).re| ≤
      √((φ (P.effect none * Z)).re) := by
  classical
  let K (p : β × BoundedPolynomial F m d) := P.effect (some p.2) * N.effect (some p.1)
  have hKTerm (a : β) (g : BoundedPolynomial F m d) :
      star (K (a, g)) * K (a, g) = N.effect (some a) * P.effect (some g) * N.effect (some a) := by
    rw [star_mul, (P.nonneg _).isSelfAdjoint.star_eq, (N.nonneg _).isSelfAdjoint.star_eq,
      ← mul_assoc, mul_assoc (N.effect (some a)), hp]
  simp_rw [mul_assoc, sum_re_mul_evaluatePolynomialMeasurement_some, ← mul_assoc, ← hKTerm]
  simpa only [Fintype.sum_prod_type, expect_sum_comm,
    expect_re_mul_effect_eq_averagePolynomialPointEffect] using
    φ.abs_sum_failure_mul_le K (fun p => averagePolynomialPointEffect B p.2)
      (P.effect none) Z (P.nonneg none).isSelfAdjoint (hp none)
      ((Fintype.sum_prod_type _).trans_le (Measurement.sum_successful_product_sq_le P N hp hn))
      (fun p => averagePolynomialPointEffect_mem_Icc B p.2) hZ (fun p => hbound p.2)
      (fun p => commute_averagePolynomialPointEffect B p.2 _ fun u b =>
        (hpB _ u b).mul_left (hnB _ u b))
      (fun p => (hpZ _).mul_left (hnZ _))
      (fun p => commute_averagePolynomialPointEffect B p.2 _ (hpB none)) (hpZ none)

/-- After moving the varying point effect to the right, the same majorant controls
the failure term with a second fixed point measurement. -/
theorem abs_average_evaluated_failure_rightPoint_le {β : Type*} [Fintype β]
    (φ : AlgState A) (P : Measurement (Option (BoundedPolynomial F m d)) A)
    (N : Measurement (Option β) A) (hp : P.IsProjective) (hn : N.IsProjective)
    (B : (Fin m → F) → Measurement F A) (hB : ∀ u, (B u).IsProjective)
    (C : Measurement β A) (hC : C.IsProjective) (Z : A) (hZ : 0 ≤ Z)
    (hbound : ∀ g : BoundedPolynomial F m d, averagePolynomialPointEffect B g ≤ Z)
    (hpB : ∀ a u b, Commute (P.effect a) ((B u).effect b))
    (hnB : ∀ a u b, Commute (N.effect a) ((B u).effect b))
    (hpC : ∀ a b, Commute (P.effect a) (C.effect b))
    (hnC : ∀ a b, Commute (N.effect a) (C.effect b))
    (hpZ : ∀ a, Commute (P.effect a) Z) (hnZ : ∀ a, Commute (N.effect a) Z) :
    |𝔼 u : (Fin m → F), ∑ a : F, ∑ b : β, (φ
        ((evaluatePolynomialMeasurement P u).effect (some a) * N.effect (some b) *
          P.effect none * (C.effect b * (B u).effect a))).re| ≤
      √((φ (P.effect none * Z)).re) := by
  classical
  let K (p : β × BoundedPolynomial F m d) := P.effect (some p.2) * N.effect (some p.1)
  let L (p : β × BoundedPolynomial F m d) := P.effect (some p.2) * C.effect p.1
  let Y (u : Fin m → F) (p : β × BoundedPolynomial F m d) :=
    K p * P.effect none * (B u).effect (eval u p.2.val)
  have hsum (u : Fin m → F) :
      (∑ a : F, ∑ b : β, (φ ((evaluatePolynomialMeasurement P u).effect (some a) *
        N.effect (some b) * P.effect none * (C.effect b * (B u).effect a))).re) =
        ∑ p, (φ (star (L p) * Y u p)).re := by
    rw [sum_comm, Fintype.sum_prod_type]
    refine sum_congr rfl fun b _ => ?_
    rw [show (∑ a : F, (φ ((evaluatePolynomialMeasurement P u).effect (some a) * N.effect (some b) *
        P.effect none * (C.effect b * (B u).effect a))).re) = _ by
      simpa only [one_mul, mul_assoc] using sum_re_mul_evaluatePolynomialMeasurement_some φ P u
        (fun _ => 1) fun a => N.effect (some b) * (P.effect none * (C.effect b * (B u).effect a))]
    refine sum_congr rfl fun g _ => congrArg (fun x => (φ x).re) ?_
    simp only [L, Y, K, star_mul, (P.nonneg _).isSelfAdjoint.star_eq,
      (C.nonneg _).isSelfAdjoint.star_eq, mul_assoc]
    rw [← mul_assoc (P.effect (some g)) (P.effect (some g)), hp,
      (hpC (some g) b).symm.left_comm, (hnC (some b) b).symm.left_comm,
      (hpC none b).symm.left_comm]
  have hY (u : Fin m → F) (p : β × BoundedPolynomial F m d) :
      φ.norm (Y u p) ^ 2 = (φ (star (K p * P.effect none) *
        (B u).effect (eval u p.2.val) * (K p * P.effect none))).re := by
    rw [show Y u p = K p * P.effect none * (B u).effect (eval u p.2.val) from rfl, AlgState.norm_sq,
      (((hpB _ _ _).mul_left (hnB _ _ _)).mul_left (hpB none _ _)).eq, star_mul,
      ((B u).nonneg _).isSelfAdjoint.star_eq, mul_assoc,
      ← mul_assoc ((B u).effect _) ((B u).effect _), hB, ← mul_assoc]
  simp only [hsum]
  refine ((abs_expect_le _ _).trans (expect_le_expect fun u _ =>
    φ.abs_sum_re_star_mul_le_of_normalized L (Y u) (by
      rw [Fintype.sum_prod_type, sum_comm]
      simpa only [L, (hpC _ _).eq, Measurement.sum_norm_effect_mul_sq φ C hC, mul_one,
        AlgState.norm_one, one_pow] using
        Measurement.sum_norm_some_effect_mul_sq_le φ P hp 1))).trans <|
    (Fintype.expect_sqrt_le_sqrt_expect _ fun _ => by positivity).trans (Real.sqrt_le_sqrt ?_)
  simp_rw [expect_sum_comm, hY, ← φ.re_apply_uniformAverage, ← sum_mul, ← mul_sum,
    ← smul_mul_assoc, smul_mul_assoc _ (star _), ← mul_smul_comm,
    ← averagePolynomialPointEffect_eq, ← Complex.re_sum, ← map_sum]
  exact φ.re_apply_mono <| sum_failure_conjugate_le K
    (fun p => averagePolynomialPointEffect B p.2) (P.effect none) Z
    (P.nonneg none).isSelfAdjoint (hp none)
    ((Fintype.sum_prod_type _).trans_le (Measurement.sum_successful_product_sq_le P N hp hn))
    hZ (fun p => hbound p.2) (fun p => (hpZ _).mul_left (hnZ _)) (hpZ none)

/-- Swapping two decoded point effects inside the evaluated-slice failure term is
controlled by the diagonal verifier's loss. The preceding projective effects may
depend on either of the independently sampled points. -/
theorem abs_average_failure_pointOrder_sub_le_atDegrees {n : ℕ}
    (S : CommutingStrategy (Question F (n + 1)) (Question F (n + 1))
      (Answer F (n + 1)) (Answer F (n + 1)) A)
    (hPoint : ∀ u, (S.alice (.point u)).IsProjective)
    (hLine : ∀ L, (S.bob (.diagonal L)).IsProjective) (degree D : ℕ)
    (P : Point F (n + 1) → Measurement (Option F) A) (hP : ∀ u, (P u).IsProjective) :
    |𝔼 u : Point F (n + 1), 𝔼 v : Point F (n + 1),
        ((∑ a : F, ∑ b : F, (S.state ((P u).effect (some a) * (P v).effect (some b) *
            (P u).effect none *
              ((decodedPoint S.alice u).effect a * (decodedPoint S.alice v).effect b))).re) -
          (∑ a : F, ∑ b : F, (S.state ((P u).effect (some a) * (P v).effect (some b) *
            (P u).effect none *
              ((decodedPoint S.alice v).effect b * (decodedPoint S.alice u).effect a))).re))| ≤
      √(64 * (n + 1 : ℝ) *
        (1 - (branchGameWithDiagonalCap (F := F) n degree D .diagonal).commutingWinProb S)) := by
  refine le_trans ?_ (Real.sqrt_le_sqrt <|
    decodedPoint_pairCommutatorDefect_le_atDegrees S hPoint hLine degree D)
  refine ((abs_expect_le _ _).trans <| expect_le_expect fun u _ => (abs_expect_le _ _).trans <|
    expect_le_expect fun v _ => Measurement.abs_sum_failure_pointOrder_sub_le S.state
      (P u) (P v) (hP u) (hP v) _ _).trans ?_
  simpa only [Fintype.expect_prod_type] using Fintype.expect_sqrt_le_sqrt_expect
    (fun p : Point F (n + 1) × Point F (n + 1) =>
      Measurement.pairCommutatorDefect S.state
        (decodedPoint S.alice p.1) (decodedPoint S.alice p.2))
    fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

/-- Swapping two decoded point effects inside the evaluated-slice failure term is
controlled by the diagonal verifier's loss. The preceding projective effects may
depend on either of the independently sampled points. -/
theorem abs_average_failure_pointOrder_sub_le {n : ℕ}
    (S : CommutingStrategy (Question F (n + 1)) (Question F (n + 1))
      (Answer F (n + 1)) (Answer F (n + 1)) A)
    (hPoint : ∀ u, (S.alice (.point u)).IsProjective)
    (hLine : ∀ L, (S.bob (.diagonal L)).IsProjective) (degree : ℕ)
    (P : Point F (n + 1) → Measurement (Option F) A) (hP : ∀ u, (P u).IsProjective) :
    |𝔼 u : Point F (n + 1), 𝔼 v : Point F (n + 1),
        ((∑ a : F, ∑ b : F, (S.state ((P u).effect (some a) * (P v).effect (some b) *
            (P u).effect none *
              ((decodedPoint S.alice u).effect a * (decodedPoint S.alice v).effect b))).re) -
          (∑ a : F, ∑ b : F, (S.state ((P u).effect (some a) * (P v).effect (some b) *
            (P u).effect none *
              ((decodedPoint S.alice v).effect b * (decodedPoint S.alice u).effect a))).re))| ≤
      √(64 * (n + 1 : ℝ) *
        (1 - (branchGame (F := F) n degree .diagonal).commutingWinProb S)) :=
  branchGame_eq_withDiagonalCap (F := F) n degree .diagonal ▸
    abs_average_failure_pointOrder_sub_le_atDegrees S hPoint hLine degree ((n + 1) * degree) P hP

/-- The evaluated-slice term with a failure projection is bounded by the slice
majorants and the diagonal test, as in Claim 11.3. -/
theorem abs_average_evaluated_failure_pointProduct_le_atDegrees
    (S : CommutingStrategy (Question F (m + 1)) (Question F (m + 1))
      (Answer F (m + 1)) (Answer F (m + 1)) A)
    (hPoint : ∀ u, (S.alice (.point u)).IsProjective)
    (hLine : ∀ L, (S.bob (.diagonal L)).IsProjective) (degree D : ℕ)
    (M : F → Measurement (Option (BoundedPolynomial F m d)) A) (hM : ∀ x, (M x).IsProjective)
    (Z : F → A) (hZ : ∀ x, 0 ≤ Z x)
    (hbound : ∀ x (g : BoundedPolynomial F m d),
      averagePolynomialPointEffect (fun u => decodedPoint S.alice (Fin.snoc u x)) g ≤ Z x)
    (hMP : ∀ x w g a, Commute ((M x).effect g) ((decodedPoint S.alice w).effect a))
    (hMZ : ∀ x y g, Commute ((M x).effect g) (Z y)) {ζ : ℝ}
    (hfail : (𝔼 x : F, (S.state ((M x).effect none * Z x)).re) ≤ ζ) :
    let P (w : Point F (m + 1)) :=
      evaluatePolynomialMeasurement (M (w (Fin.last m))) (Fin.init w)
    |𝔼 u : Point F (m + 1), 𝔼 v : Point F (m + 1), ∑ a : F, ∑ b : F,
      (S.state ((P u).effect (some a) * (P v).effect (some b) * (P u).effect none *
        ((decodedPoint S.alice u).effect a * (decodedPoint S.alice v).effect b))).re| ≤
      √(64 * (m + 1 : ℝ) *
        (1 - (branchGameWithDiagonalCap (F := F) m degree D .diagonal).commutingWinProb S)) +
        √ζ := by
  intro P
  let Q (u : Point F (m + 1)) := decodedPoint S.alice u
  let reordered (u v : Point F (m + 1)) :=
    ∑ a : F, ∑ b : F, (S.state ((P u).effect (some a) * (P v).effect (some b) *
      (P u).effect none * ((Q v).effect b * (Q u).effect a))).re
  have hP (u : Point F (m + 1)) : (P u).IsProjective := (hM _).map _
  have hQ (u : Point F (m + 1)) : (Q u).IsProjective := (hPoint u).map decodePoint
  have hswap := abs_average_failure_pointOrder_sub_le_atDegrees S hPoint hLine degree D P hP
  simp only [expect_sub_distrib] at hswap
  have hremaining : |𝔼 u, 𝔼 v, reordered u v| ≤ √ζ := by
    rw [expect_comm univ univ]
    refine (abs_expect_le _ _).trans <| (expect_le_expect fun v _ => ?_).trans_eq
      (Fintype.expect_const _)
    rw [Fintype.expect_eq_expect_snoc (fun u => reordered u v)]
    refine ((abs_expect_le _ _).trans (expect_le_expect fun x _ => ?_)).trans <|
      (Fintype.expect_sqrt_le_sqrt_expect _ fun x => S.state.re_apply_nonneg
        (Commute.mul_nonneg ((M x).nonneg none) (hZ x) (hMZ x x none))).trans
        (Real.sqrt_le_sqrt hfail)
    have hnQ b w a : Commute ((P v).effect b) ((Q w).effect a) :=
      (Measurement.commute_map_right (M _) _ _ (fun g => (hMP _ _ g a).symm) b).symm
    simpa only [reordered, P, Fin.snoc_last, Fin.init_snoc,
      evaluatePolynomialMeasurement_effect_none] using
      abs_average_evaluated_failure_rightPoint_le S.state (M x) (P v) (hM x) (hP v)
        (fun u => Q (Fin.snoc u x)) (fun _ => hQ _) (Q v) (hQ v) (Z x) (hZ x) (hbound x)
        (fun g u a => hMP x _ g a) (fun b u a => hnQ b _ a) (fun g b => hMP x v g b)
        (fun b a => hnQ b v a) (fun g => hMZ x x g)
        (fun b => (Measurement.commute_map_right (M _) _ _ (fun g => (hMZ _ _ g).symm) b).symm)
  exact le_trans (by simpa only [sub_zero] using abs_sub_le _ (𝔼 u, 𝔼 v, reordered u v) 0)
    (add_le_add hswap hremaining)

/-- The evaluated-slice term with a failure projection is bounded by the slice
majorants and the diagonal test, as in Claim 11.3. -/
theorem abs_average_evaluated_failure_pointProduct_le
    (S : CommutingStrategy (Question F (m + 1)) (Question F (m + 1))
      (Answer F (m + 1)) (Answer F (m + 1)) A)
    (hPoint : ∀ u, (S.alice (.point u)).IsProjective)
    (hLine : ∀ L, (S.bob (.diagonal L)).IsProjective) (degree : ℕ)
    (M : F → Measurement (Option (BoundedPolynomial F m d)) A) (hM : ∀ x, (M x).IsProjective)
    (Z : F → A) (hZ : ∀ x, 0 ≤ Z x)
    (hbound : ∀ x (g : BoundedPolynomial F m d),
      averagePolynomialPointEffect (fun u => decodedPoint S.alice (Fin.snoc u x)) g ≤ Z x)
    (hMP : ∀ x w g a, Commute ((M x).effect g) ((decodedPoint S.alice w).effect a))
    (hMZ : ∀ x y g, Commute ((M x).effect g) (Z y)) {ζ : ℝ}
    (hfail : (𝔼 x : F, (S.state ((M x).effect none * Z x)).re) ≤ ζ) :
    let P (w : Point F (m + 1)) :=
      evaluatePolynomialMeasurement (M (w (Fin.last m))) (Fin.init w)
    |𝔼 u : Point F (m + 1), 𝔼 v : Point F (m + 1), ∑ a : F, ∑ b : F,
      (S.state ((P u).effect (some a) * (P v).effect (some b) * (P u).effect none *
        ((decodedPoint S.alice u).effect a * (decodedPoint S.alice v).effect b))).re| ≤
      √(64 * (m + 1 : ℝ) *
        (1 - (branchGame (F := F) m degree .diagonal).commutingWinProb S)) +
        √ζ :=
  branchGame_eq_withDiagonalCap (F := F) m degree .diagonal ▸
    abs_average_evaluated_failure_pointProduct_le_atDegrees S hPoint hLine degree
      ((m + 1) * degree) M hM Z hZ hbound hMP hMZ hfail

end Cslib.PCP.LowIndividualDegree
