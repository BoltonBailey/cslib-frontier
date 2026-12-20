/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.TwoProverGame.LowIndividualDegree.VerifierSelfImprovement
import CslibFrontier.Foundations.Quantum.Algebra.MaxEntangled
import CslibFrontier.Foundations.Quantum.Algebra.TensorState
import CslibFrontier.Foundations.Quantum.POVM.Optimization

/-!
# Tensor-product self-improvement

The local self-improvement program supplies a polynomial POVM and a dual
majorant. Both embed in the two players' matrix algebras, where the verifier
bounds apply to the corresponding sandwiched measurements.

## Main results

* `Cslib.PCP.LowIndividualDegree.exists_selfImprovement_trace_certificate`
  gives the optimal primal and dual solutions for the finite matrix problem.
* `Cslib.PCP.LowIndividualDegree.exists_tensorSelfImprovement` constructs the
  polynomial POVM and majorant and proves the four verifier bounds.
* `Cslib.PCP.LowIndividualDegree.exists_symmetricSelfImprovement` obtains
  one local polynomial submeasurement for a symmetric strategy.
-/

public section

namespace Cslib.PCP.LowIndividualDegree

open Cslib.Quantum Matrix Finset
open scoped BigOperators Kronecker MatrixOrder ComplexOrder Real Matrix.Norms.L2Operator

section SDP

variable {F ι : Type*} {m d : ℕ} [Field F] [Fintype F] [DecidableEq F]
  [Fintype ι] [DecidableEq ι]

/-- The self-improvement SDP has a complete polynomial measurement and a positive dual
majorant with complementary slackness and equal primal and dual values. The primal
variables range over polynomial submeasurements, represented with a failure outcome.
The dual variables range over all common majorants of the averaged point effects. -/
theorem exists_selfImprovement_trace_certificate
    (B : (Fin m → F) → Measurement F (Matrix ι ι ℂ)) :
    ∃ (T : Measurement (BoundedPolynomial F m d) (Matrix ι ι ℂ)) (Z : Matrix ι ι ℂ),
      0 ≤ Z ∧ (∀ g : BoundedPolynomial F m d, averagePolynomialPointEffect B g ≤ Z) ∧
      (∀ g, T.effect g * Z = T.effect g * averagePolynomialPointEffect B g) ∧
      (∑ g, (T.effect g * averagePolynomialPointEffect B g).trace) = Z.trace ∧
      (∀ G : Measurement (Option (BoundedPolynomial F m d)) (Matrix ι ι ℂ),
        ∑ g, (G.effect (some g) * averagePolynomialPointEffect B g).trace ≤ Z.trace) ∧
      (∀ W : Matrix ι ι ℂ,
        (∀ g : BoundedPolynomial F m d, averagePolynomialPointEffect B g ≤ W) →
          Z.trace ≤ W.trace) := by
  let _ : Nonempty (BoundedPolynomial F m d) := ⟨⟨0, by simp⟩⟩
  have hH (g : BoundedPolynomial F m d) : (averagePolynomialPointEffect B g).PosSemidef :=
    (averagePolynomialPointEffect_mem_Icc B g).1.posSemidef
  obtain ⟨T, Z, hZ, hle, hcomp, htrace⟩ := POVM.exists_optimal_trace_certificate _ hH
  exact ⟨T.toMeasurement, Z, hZ.nonneg, hle, hcomp, htrace,
    fun G => POVM.sum_trace_mul_le_trace_of_le _ _ Z (fun g => (G.nonneg _).posSemidef)
      (((le_add_of_nonneg_left (G.nonneg none)).trans_eq (Fintype.sum_option _).symm).trans_eq
        G.sum_effect) hZ hle,
    fun W hW => htrace ▸ POVM.sum_trace_mul_le_trace_of_le T.effect _ W T.posSemidef
      T.sum_effect.le ((hH ⟨0, by simp⟩).nonneg.trans (hW _)).posSemidef hW⟩

end SDP

variable {F ι κ : Type*} {n d : ℕ} [Field F] [Fintype F] [DecidableEq F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "Q" => Question F (n + 1)
local notation "Ans" => Answer F (n + 1)
local notation "Poly" => BoundedPolynomial F (n + 1) d
local notation "Local" => Matrix ι ι ℂ
local notation "Joint" => Matrix (ι × κ) (ι × κ) ℂ

/-- The averaged point effect of a polynomial embeds into the joint algebra
by tensoring with the identity. -/
theorem averagePolynomialPointEffect_leftMeasurement
    (M : Q → POVM Ans ι) (g : Poly) :
    (averagePolynomialPointEffect (decodedPoint (fun q => (M q).toMeasurement)) g ⊗ₖ
      (1 : Matrix κ κ ℂ)) =
      averagePolynomialPointEffect (decodedPoint (fun q => QuantumStrategy.leftMeasurement
        (M q))) g := by
  rw [averagePolynomialPointEffect_eq, averagePolynomialPointEffect_eq]
  change ((kroneckerOne (κ := κ)).toAlgHom.restrictScalars ℝ) _ = _
  simp only [map_smul, map_sum, AlgHom.coe_restrictScalars', StarAlgHom.coe_toAlgHom,
    decodedPoint, Measurement.map_effect]
  rfl

/-- For a finite-dimensional strategy with projective point and axis effects,
the local SDP constructs sandwiched polynomial measurements whose successful
mass, point disagreement, dual gap and strong self-consistency are controlled
by the input agreement and the verifier losses. -/
theorem exists_tensorSelfImprovement
    (S : QuantumStrategy Q Q Ans Ans ι ι) (G : POVM (Option Poly) ι) (η : ℝ)
    (hLpoint : ∀ u, (S.toCommuting.bob (.point u)).IsProjective)
    (hRpoint : ∀ u, (S.toCommuting.alice (.point u)).IsProjective)
    (hLaxis : ∀ L, (S.toCommuting.bob (.axis L)).IsProjective)
    (hRaxis : ∀ L, (S.toCommuting.alice (.axis L)).IsProjective)
    (hinput : 1 - η ≤ 𝔼 u : Point F (n + 1), ∑ g : Poly,
      (S.toCommuting.state ((QuantumStrategy.rightMeasurement G).effect (some g) *
        (decodedPoint S.toCommuting.alice u).effect (MvPolynomial.eval u g.val))).re) :
    let C := S.toCommuting
    let δ (C' : CommutingStrategy Q Q Ans Ans (Matrix (ι × ι) (ι × ι) ℂ)) :=
      1 - (branchGame (F := F) n d .consistency).commutingWinProb C'
    let ε (C' : CommutingStrategy Q Q Ans Ans (Matrix (ι × ι) (ι × ι) ℂ)) :=
      1 - (branchGame (F := F) n d .axis).commutingWinProb C'
    let ξ C' := (n + 1 : ℝ) * (6 * (2 * δ C' + 4 * ε C' + (d : ℝ) / Fintype.card F))
    ∃ (T : POVM Poly ι) (Z : Local),
      let L := decodedPoint C.bob
      let R := decodedPoint C.alice
      let P := sandwichedPolynomialMeasurement L (QuantumStrategy.rightMeasurement T)
      let H := sandwichedPolynomialMeasurement R (QuantumStrategy.leftMeasurement T)
      let W := Z ⊗ₖ (1 : Local)
      0 ≤ Z ∧
      (∀ g : Poly, averagePolynomialPointEffect
        (decodedPoint fun q => (S.alice q).toMeasurement) g ≤ Z) ∧
      1 - η - 3 * √(2 * δ C) ≤ (C.state H.successfulEffect).re ∧
      (𝔼 u : Point F (n + 1), Measurement.successfulMismatch C.state
        (evaluatePolynomialMeasurement H u) (L u)) ≤ 2 * √(2 * δ C) + 2 * √(ξ C) ∧
      (C.state W).re - (𝔼 u : Point F (n + 1), ∑ b,
        (C.state ((evaluatePolynomialMeasurement H u).effect (some b) * (L u).effect b)).re) ≤
          5 * √(2 * δ C) + 2 * √(ξ C) ∧
      (C.state P.successfulEffect).re -
        ∑ g, (C.state (P.effect (some g) * H.effect (some g))).re ≤
          5 * √(2 * δ C) + 5 * √(ξ C) + 2 * √(ξ C.swap) +
            (n + 1 : ℝ) * d / Fintype.card F := by
  classical
  intro C δ ε ξ
  obtain ⟨T, Z, hZ, hlocal, hslack₀, -, -, -⟩ := exists_selfImprovement_trace_certificate (d := d)
    (decodedPoint fun q => (S.alice q).toMeasurement)
  let V := QuantumStrategy.leftMeasurement (κ := ι) T.toPOVM
  let W := Z ⊗ₖ (1 : Local)
  have hle (g : Poly) : averagePolynomialPointEffect (decodedPoint C.alice) g ≤ W :=
    averagePolynomialPointEffect_leftMeasurement (κ := ι) S.alice g ▸
      OrderHomClass.mono (kroneckerOne (κ := ι)) (hlocal g)
  have hslack (g : Poly) : V.effect g * W =
      V.effect g * averagePolynomialPointEffect (decodedPoint C.alice) g :=
    averagePolynomialPointEffect_leftMeasurement (κ := ι) S.alice g ▸
      (map_mul (kroneckerOne (κ := ι)) _ _).symm.trans
        ((congrArg (kroneckerOne (κ := ι)) (hslack₀ g)).trans (map_mul _ _ _))
  let hc {X Y : Local} := commute_kroneckerOne_oneKronecker (κ := ι) X Y
  obtain ⟨hpoint, hgap⟩ := sandwichedPolynomial_point_bounds_of_verifier C d V W hLpoint hLaxis
    (fun _ _ _ => hc) hslack
  have hcopy : (𝔼 u : Point F (n + 1), Measurement.copyDefect C.state
      (decodedPoint C.alice u) (decodedPoint C.bob u)) ≤ 2 * δ C :=
    (expect_congr rfl fun _ _ => Measurement.copyDefect_comm C.state _ _).trans_le
      (decodedPoint_stateDist_le C d)
  exact ⟨T.toPOVM, Z, hZ, hlocal,
    le_trans (by gcongr) <| successfulMass_sandwichedPolynomial_lower_bound C.state
      (decodedPoint C.bob) (decodedPoint C.alice) V (fun u => (hLpoint u).map _)
      (fun u g b => (Measurement.commute_map_right _ _ _ (fun _ => hc) b).symm)
      (QuantumStrategy.rightMeasurement G) W hle hslack (fun _ => hc.symm)
      (fun _ _ b => Measurement.commute_map_right _ _ _ (fun _ => hc.symm) b),
    hpoint, hgap, successfulMass_sub_sandwichedAgreement_le_of_verifier
      C d (QuantumStrategy.rightMeasurement (ι := ι) T.toPOVM) V W hLpoint hRpoint hLaxis hRaxis
      (fun _ _ _ => hc) (fun _ _ _ => hc.symm) (fun _ _ => hc.symm) (fun _ _ => hc.symm)
      (fun _ => hc.symm) hle hslack⟩

private theorem sandwichedPolynomial_lift {J : Type*} [CStarAlgebra J]
    [PartialOrder J] [StarOrderedRing J]
    (e : Local →⋆ₐ[ℂ] J) (M : Q → POVM Ans ι) (T : POVM Poly ι)
    (M' : Q → Measurement Ans J) (T' : Measurement Poly J) (H : Measurement (Option Poly) J)
    (hM : ∀ q a, (M' q).effect a = e ((M q).effect a))
    (hT : ∀ g, T'.effect g = e (T.effect g))
    (hH : ∀ a, H.effect a = e ((sandwichedPolynomialMeasurement
      (decodedPoint fun q => (M q).toMeasurement) T.toMeasurement).effect a)) :
    sandwichedPolynomialMeasurement (decodedPoint M') T' = H := by
  have hsome (g : Poly) : (sandwichedPolynomialMeasurement (decodedPoint M') T').effect (some g) =
      H.effect (some g) := by
    rw [hH, sandwichedPolynomialMeasurement_effect_some,
      sandwichedPolynomialMeasurement_effect_some]
    change _ = (e.toAlgHom.restrictScalars ℝ) _
    simp only [map_smul, map_sum, map_mul, StarAlgHom.coe_toAlgHom, AlgHom.coe_restrictScalars',
      decodedPoint, Measurement.map_effect, hM, hT, POVM.toMeasurement_effect]
  refine Measurement.ext fun | none => ?_ | some g => hsome g
  simp only [Measurement.effect_none_eq_one_sub_successfulEffect,
    Measurement.successfulEffect, hsome]

/-- The four nonprojective self-improvement bounds for a symmetric strategy
[JNVWY2020LowIndividualDegree, Lemma 9.1]. Both players use the same local
submeasurement, with an extra outcome recording failure. The common error
bound uses the actual axis and point-consistency losses. -/
theorem exists_symmetricSelfImprovement
    (S : QuantumStrategy Q Q Ans Ans ι ι) (G : POVM (Option Poly) ι) (η : ℝ)
    (hM : S.bob = S.alice)
    (hψ : ∀ a b, S.state.ofLp (a, b) = S.state.ofLp (b, a))
    (hprojective : ∀ q, ((S.alice q).toMeasurement).IsProjective)
    (hinput : 1 - η ≤ 𝔼 u : Point F (n + 1), ∑ g : Poly,
      (S.toCommuting.state ((QuantumStrategy.rightMeasurement G).effect (some g) *
        (decodedPoint S.toCommuting.alice u).effect (MvPolynomial.eval u g.val))).re) :
    let C := S.toCommuting
    let δ := 1 - (branchGame (F := F) n d .consistency).commutingWinProb C
    let ε := 1 - (branchGame (F := F) n d .axis).commutingWinProb C
    let ζ := 100 * (n + 1 : ℝ) * (√ε + √δ + √((d : ℝ) / Fintype.card F))
    ∃ (H : POVM (Option Poly) ι) (Z : Local),
      let L := QuantumStrategy.leftMeasurement (κ := ι) H
      let R := QuantumStrategy.rightMeasurement (ι := ι) H
      let A := decodedPoint C.alice
      0 ≤ Z ∧
      (∀ g : Poly, averagePolynomialPointEffect
        (decodedPoint fun q => (S.alice q).toMeasurement) g ≤ Z) ∧
      1 - η - ζ ≤ (C.state L.successfulEffect).re ∧
      (𝔼 u : Point F (n + 1), Measurement.successfulMismatch C.state
        (evaluatePolynomialMeasurement R u) (A u)) ≤ ζ ∧
      (C.state (Z ⊗ₖ (1 : Local))).re - (𝔼 u : Point F (n + 1), ∑ b,
        (C.state ((A u).effect b * (evaluatePolynomialMeasurement R u).effect (some b))).re) ≤ ζ ∧
      (C.state L.successfulEffect).re -
        ∑ g, (C.state (L.effect (some g) * R.effect (some g))).re ≤ ζ := by
  classical
  intro C δ ε ζ
  let m := (n + 1 : ℝ)
  let r := (d : ℝ) / Fintype.card F
  let t := √ε + √δ + √r
  let ξ := m * (6 * (2 * δ + 4 * ε + r))
  have hm : 1 ≤ m := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hδ : 0 ≤ δ := sub_nonneg.mpr (TwoProverGame.commutingWinProb_le_one _ _)
  have hε : 0 ≤ ε := sub_nonneg.mpr (TwoProverGame.commutingWinProb_le_one _ _)
  have hr : 0 ≤ r := by positivity
  have hζ : ζ = 100 * (m * t) := mul_assoc _ _ _
  have hδsqrt : √(2 * δ) ≤ 2 * √δ :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [Real.sq_sqrt hδ]⟩
  have hξsqrt : √ξ ≤ 6 * m * t := Real.sqrt_le_iff.2 ⟨by positivity, by
    have : 6 * (2 * δ + 4 * ε + r) ≤ (6 * t) ^ 2 := by
      nlinarith [Real.sq_sqrt hδ, Real.sq_sqrt hε, Real.sq_sqrt hr,
        Real.sqrt_nonneg ε, Real.sqrt_nonneg δ, Real.sqrt_nonneg r]
    nlinarith [show m ≤ m ^ 2 by nlinarith, sq_nonneg (6 * t)]⟩
  have hmt : t ≤ m * t := le_mul_of_one_le_left (by positivity) hm
  have hbd5 : 5 * √(2 * δ) + 2 * √ξ ≤ ζ := by
    linarith [Real.sqrt_nonneg ε, Real.sqrt_nonneg δ, Real.sqrt_nonneg r]
  have hR (q : Q) : (C.bob q).IsProjective := by
    simpa only [C, QuantumStrategy.toCommuting, hM] using
      QuantumStrategy.rightMeasurement_isProjective (S.alice q) (hprojective q)
  obtain ⟨T, Z, hZ, hmajor, hmass, hpoint, hgap, hstrong⟩ := exists_tensorSelfImprovement S G η
    (fun _ => hR _) (fun _ => QuantumStrategy.leftMeasurement_isProjective _ (hprojective _))
    (fun _ => hR _) (fun _ => QuantumStrategy.leftMeasurement_isProjective _ (hprojective _)) hinput
  let H := sandwichedPolynomialMeasurement (decodedPoint fun q => (S.alice q).toMeasurement)
    T.toMeasurement
  let L := QuantumStrategy.leftMeasurement (κ := ι) H.toPOVM
  let R := QuantumStrategy.rightMeasurement (ι := ι) H.toPOVM
  have hbob (q : Q) (a : Ans) : (C.bob q).effect a = oneKronecker ((S.alice q).effect a) := by
    simp [C, QuantumStrategy.toCommuting, hM, QuantumStrategy.rightMeasurement]
  have hleft := sandwichedPolynomial_lift (kroneckerOne (κ := ι)) S.alice T C.alice
    (QuantumStrategy.leftMeasurement T) L (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hright := sandwichedPolynomial_lift (oneKronecker (ι := ι)) S.alice T C.bob
    (QuantumStrategy.rightMeasurement T) R hbob (fun _ => rfl) (fun _ => rfl)
  have hswap := AlgState.vector_kronecker_swap S.state S.norm_state hψ
  let D u b := (decodedPoint (fun q => (S.alice q).toMeasurement) u).effect b
  have hd (e : Local →⋆ₐ[ℂ] Matrix (ι × ι) (ι × ι) ℂ) (M' : Q → Measurement Ans _)
      (hM' : ∀ q a, (M' q).effect a = e ((S.alice q).effect a)) (u b) :
      (decodedPoint M' u).effect b = e (D u b) := by
    simpa only [D, decodedPoint, Measurement.map_effect, hM', POVM.toMeasurement_effect] using
      (map_sum e _ _).symm
  have hdL := hd (kroneckerOne (κ := ι)) C.alice fun _ _ => rfl
  have hdR := hd (oneKronecker (ι := ι)) C.bob hbob
  have hswap_eval (u : Point F (n + 1)) (a : F) (y : Local) :
      C.state ((evaluatePolynomialMeasurement L u).effect (some a) * oneKronecker y) =
        C.state ((evaluatePolynomialMeasurement R u).effect (some a) * kroneckerOne y) := by
    simp only [evaluatePolynomialMeasurement_effect_some, sum_mul, map_sum]
    exact sum_congr rfl fun g _ => by
      simpa only [C, QuantumStrategy.toCommuting, L, R, QuantumStrategy.leftMeasurement,
        QuantumStrategy.rightMeasurement, kroneckerOne_apply, oneKronecker_apply,
        ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul] using
        hswap (H.toPOVM.effect (some g)) y
  rw [hleft] at hmass hpoint hgap
  rw [hleft, hright] at hstrong
  refine ⟨H.toPOVM, Z, hZ, hmajor,
    by linarith [Real.sqrt_nonneg (2 * δ), Real.sqrt_nonneg ξ], ?_, ?_, ?_⟩
  · refine (expect_congr rfl fun u _ => sum_congr rfl fun b _ => congrArg Complex.re <| by
      simpa only [map_sub, map_one, ← hdL, ← hdR] using (hswap_eval u b (1 - D u b)).symm).trans_le
      (hpoint.trans (by linarith [Real.sqrt_nonneg (2 * δ)]))
  · have hcommR u b := (evaluatePolynomialMeasurement_effect_some R u b ▸
      Commute.sum_right _ _ _ fun _ _ => commute_kroneckerOne_oneKronecker (D u b) _).eq
    simpa only [show QuantumStrategy.rightMeasurement (ι := ι) H.toPOVM = R from rfl,
      show S.toCommuting = C from rfl, hdL, hdR, hcommR, ← hswap_eval] using hgap.trans hbd5
  · have hxy (g : Poly) : Commute (L.effect (some g)) (R.effect (some g)) :=
      commute_kroneckerOne_oneKronecker _ _
    have htrace : S.toCommuting.state R.successfulEffect = S.toCommuting.state L.successfulEffect :=
      (map_sum ..).trans <| (sum_congr rfl fun _ _ => hswap 1 _).trans (map_sum ..).symm
    simp only [htrace, ← (hxy _).eq, TwoProverGame.commutingWinProb_swap_of_symmetric _ S hM hψ,
      mul_div_assoc] at hstrong
    by_cases hsmall : r ≤ 1
    · nlinarith [(Real.le_sqrt hr hr).2 (by nlinarith), hm,
        Real.sqrt_nonneg ε, Real.sqrt_nonneg δ, Real.sqrt_nonneg r]
    · linarith [C.state.re_apply_le_one L.successfulEffect_mem_Icc.2,
        sum_nonneg (s := univ) fun g _ => C.state.re_apply_nonneg
          ((hxy g).mul_nonneg (L.nonneg _) (R.nonneg _)),
        Real.one_le_sqrt.2 (show 1 ≤ r by linarith),
        Real.sqrt_nonneg ε, Real.sqrt_nonneg δ, Real.sqrt_nonneg r]

end Cslib.PCP.LowIndividualDegree
