/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.TwoProverGame.LowIndividualDegree.TensorSelfImprovement
import CslibFrontier.Foundations.Quantum.Algebra.CompletionConsistency
import CslibFrontier.Foundations.Quantum.Algebra.MaxEntangled
import CslibFrontier.Foundations.Quantum.Algebra.TensorState
import CslibFrontier.Foundations.Quantum.Orthogonalization

/-!
# Projective self-improvement

Complete the nonprojective output with its failure outcome, and apply
same-space orthogonalization with the state's local marginal. The completed
agreement controls relabeling by polynomial evaluation, allowing the four
bounds to pass to the projective output.

## Main results

* `Cslib.PCP.LowIndividualDegree.exists_projectiveSymmetricSelfImprovement`
  proves the symmetric self-improvement theorem with projective output.
-/

public section

namespace Cslib.PCP.LowIndividualDegree

open Cslib.Quantum Matrix Finset
open scoped BigOperators Kronecker MatrixOrder ComplexOrder Real Matrix.Norms.L2Operator

variable {F ι : Type*} {n d : ℕ} [Field F] [Fintype F] [DecidableEq F]
  [Fintype ι] [DecidableEq ι]

local notation "Q" => Question F (n + 1)
local notation "Ans" => Answer F (n + 1)
local notation "Poly" => BoundedPolynomial F (n + 1) d
local notation "Local" => Matrix ι ι ℂ

private theorem exists_projective_approx_of_symmetric_successfulGap
    {α : Type*} [Fintype α]
    (ψ : EuclideanSpace ℂ (ι × ι)) (hψ : ‖ψ‖ = 1)
    (hswap : ∀ a b, ψ.ofLp (a, b) = ψ.ofLp (b, a))
    (H : POVM (Option α) ι) (ζ : ℝ)
    (hgap : let φ := AlgState.vector ψ hψ
      let L := QuantumStrategy.leftMeasurement (κ := ι) H
      let R := QuantumStrategy.rightMeasurement (ι := ι) H
      (φ L.successfulEffect).re - ∑ a, (φ (L.effect (some a) * R.effect (some a))).re ≤ ζ) :
    ∃ P : POVM (Option α) ι, P.toMeasurement.IsProjective ∧
      let φ := AlgState.vector ψ hψ
      let L := QuantumStrategy.leftMeasurement (κ := ι) H
      let R := QuantumStrategy.rightMeasurement (ι := ι) H
      1 - 2 * ζ ≤ Measurement.agreement φ L R ∧
      (∑ a : Option α, φ.norm (L.effect a - (QuantumStrategy.leftMeasurement P).effect a) ^ 2) ≤
        18 * ζ ∧
      (∑ a : Option α, φ.norm (R.effect a - (QuantumStrategy.rightMeasurement P).effect a) ^ 2) ≤
        18 * ζ := by
  classical
  let φ := AlgState.vector ψ hψ
  let L := QuantumStrategy.leftMeasurement (κ := ι) H
  let R := QuantumStrategy.rightMeasurement (ι := ι) H
  have hLR (x : Local) :
      (φ (kroneckerOne (κ := ι) x)).re = (φ (oneKronecker (ι := ι) x)).re :=
    congrArg Complex.re (AlgState.vector_kronecker_swap ψ hψ hswap x 1)
  have hc (a b : Option α) : Commute (L.effect a) (R.effect b) :=
    commute_kroneckerOne_oneKronecker _ _
  have hcomplete : 1 - 2 * ζ ≤ Measurement.agreement φ L R := by
    linarith only [Measurement.one_sub_agreement_le_two_mul_successfulGap φ L R hc (by
      simp only [Measurement.successfulEffect, map_sum, Complex.re_sum]
      exact sum_congr rfl fun _ _ => hLR _), hgap]
  have hlocal : 1 - 2 * ζ ≤ ∑ a, (φ (kroneckerOne (κ := ι)
      (H.toMeasurement.effect a * H.toMeasurement.effect a))).re :=
    hcomplete.trans <| (Measurement.agreement_le_sum_effect_sq_of_equal φ L R (fun a => hc a a)
      fun a => by
        simpa only [L, R, QuantumStrategy.leftMeasurement, QuantumStrategy.rightMeasurement,
          ← kroneckerOne_apply, ← oneKronecker_apply, ← map_mul] using hLR _).trans_eq <|
      sum_congr rfl fun _ _ =>
        congrArg (fun x => (φ x).re) (map_mul (kroneckerOne (κ := ι)) _ _).symm
  obtain ⟨P, hP, hround⟩ := Measurement.exists_isProjective_sum_norm_map_sub_sq_le_of_le
    φ (kroneckerOne (κ := ι)) H.toMeasurement hlocal
  replace hround := hround.trans_eq (show 9 * (2 * ζ) = 18 * ζ by ring)
  refine ⟨P.toPOVM, hP, hcomplete, hround, (sum_congr rfl fun a _ => ?_).symm.trans_le hround⟩
  simpa only [L, R, QuantumStrategy.leftMeasurement, QuantumStrategy.rightMeasurement,
    AlgState.norm_sq, Measurement.toPOVM_effect, POVM.toMeasurement_effect, ← kroneckerOne_apply,
    ← oneKronecker_apply, ← map_sub, ← map_star, ← map_mul] using
    hLR (star (H.effect a - P.effect a) * (H.effect a - P.effect a))

private theorem boundedness_le_evaluatedGap
    (φ : AlgState (Matrix (ι × ι) (ι × ι) ℂ))
    (A : Point F (n + 1) → Measurement F (Matrix (ι × ι) (ι × ι) ℂ))
    (P : Measurement (Option Poly) (Matrix (ι × ι) (ι × ι) ℂ))
    (Z : Matrix (ι × ι) (ι × ι) ℂ)
    (hmajor : ∀ g : Poly, averagePolynomialPointEffect A g ≤ Z)
    (hcomm : ∀ g u b, Commute (P.effect g) ((A u).effect b))
    (hZ : ∀ g, Commute (P.effect g) Z) :
    (φ (Z * P.effect none)).re ≤ (φ Z).re -
      𝔼 u : Point F (n + 1), ∑ b,
        (φ ((A u).effect b * (evaluatePolynomialMeasurement P u).effect (some b))).re := by
  have hscore (u : Point F (n + 1)) :=
    sum_re_mul_evaluatePolynomialMeasurement_some φ P u (A u).effect (fun _ => 1)
  simp only [mul_one] at hscore
  simp_rw [hscore, expect_sum_comm, expect_re_effect_mul_eq_averagePolynomialPointEffect]
  rw [P.effect_none_eq_one_sub_successfulEffect, mul_sub, mul_one, map_sub, Complex.sub_re,
    Measurement.successfulEffect, mul_sum, map_sum, Complex.re_sum]
  exact sub_le_sub_left (sum_le_sum fun g _ => φ.re_apply_mono <| by
    simpa only [sub_mul, sub_nonneg] using ((hZ (some g)).sub_right
      (commute_averagePolynomialPointEffect A g _ (hcomm (some g)))).symm.mul_nonneg
      (sub_nonneg.mpr (hmajor g)) (P.nonneg _)) _

private theorem exists_roundedSymmetricSelfImprovement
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
    let s := √(18 * ζ)
    let t := √(16 * ζ + 4 * s)
    ∃ (P : POVM (Option Poly) ι) (Z : Local),
      let L := QuantumStrategy.leftMeasurement (κ := ι) P
      let R := QuantumStrategy.rightMeasurement (ι := ι) P
      let A := decodedPoint C.alice
      P.toMeasurement.IsProjective ∧ 0 ≤ Z ∧
      (∀ g : Poly, averagePolynomialPointEffect
        (decodedPoint fun q => (S.alice q).toMeasurement) g ≤ Z) ∧
      1 - η - (ζ + s) ≤ (C.state L.successfulEffect).re ∧
      (𝔼 u : Point F (n + 1), Measurement.successfulMismatch C.state
        (evaluatePolynomialMeasurement R u) (A u)) ≤ ζ + s + t ∧
      (C.state ((Z ⊗ₖ (1 : Local)) * R.effect none)).re ≤ ζ + t ∧
      Measurement.successfulCopyDefect C.state L R ≤ 4 * ζ + 4 * s := by
  classical
  intro C δ ε ζ s t
  obtain ⟨H, Z, hZ, hmajor, hmass, hpoint, hgap, hstrong⟩ :=
    exists_symmetricSelfImprovement S G η hM hψ hprojective hinput
  let HL := QuantumStrategy.leftMeasurement (κ := ι) H
  let HR := QuantumStrategy.rightMeasurement (ι := ι) H
  obtain ⟨P, hP, hcomplete, haL, haR⟩ :=
    exists_projective_approx_of_symmetric_successfulGap S.state S.norm_state hψ H ζ hstrong
  let A := decodedPoint C.alice
  let PL := QuantumStrategy.leftMeasurement (κ := ι) P
  let PR := QuantumStrategy.rightMeasurement (ι := ι) P
  have hmassClose (L R : Measurement (Option Poly) (Matrix (ι × ι) (ι × ι) ℂ))
      (h : (∑ a, C.state.norm (L.effect a - R.effect a) ^ 2) ≤ 18 * ζ) :
      |(C.state L.successfulEffect).re - (C.state R.successfulEffect).re| ≤ s :=
    (Measurement.abs_successfulMass_sub_le C.state L R).trans <| Real.le_sqrt_of_sq_le <|
      (C.state.norm_sub_comm _ _ ▸ single_le_sum (fun a _ => sq_nonneg (C.state.norm
        (L.effect a - R.effect a))) (mem_univ (none : Option Poly))).trans h
  have hscore_mean :
      (𝔼 u, ∑ b, (C.state ((A u).effect b * (evaluatePolynomialMeasurement HR u).effect
        (some b))).re) - (𝔼 u, ∑ b, (C.state ((A u).effect b *
          (evaluatePolynomialMeasurement PR u).effect (some b))).re) ≤ t := by
    rw [← expect_sub_distrib]
    refine (expect_le_expect fun u _ => (abs_le.mp ?_).2).trans_eq (Fintype.expect_const _)
    simpa only [Measurement.agreement_map_left] using
      (Measurement.abs_agreement_sub_right_le C.state ((A u).map some)
        (evaluatePolynomialMeasurement HR u) (evaluatePolynomialMeasurement PR u)).trans <|
        Real.sqrt_le_sqrt <| by
          simpa only [evaluatePolynomialMeasurement,
            show (8 : ℝ) * (2 * ζ) = 16 * ζ by ring] using
            Measurement.sum_norm_sub_sq_map_le_of_agreement C.state HL HR PR
              (Option.map fun g => MvPolynomial.eval u g.val)
              (fun _ _ => commute_kroneckerOne_oneKronecker _ _)
              (fun _ _ => commute_kroneckerOne_oneKronecker _ _) hcomplete haR
  have hA (N : POVM (Option Poly) ι) (a : Option Poly) (u : Point F (n + 1)) (b : F) :
      Commute ((decodedPoint S.toCommuting.alice u).effect b)
        ((QuantumStrategy.rightMeasurement (ι := ι) N).effect a) :=
    (Measurement.commute_map_right _ _ _
      (fun _ => (commute_kroneckerOne_oneKronecker _ _).symm) b).symm
  refine ⟨P, Z, hP, hZ, hmajor, by linarith only [hmass, (abs_le.mp (hmassClose HL PL haL)).2],
    ?_, ?_, ?_⟩
  · have hmass_ev (M : Measurement (Option Poly) _) (u) :
        (∑ b, (S.toCommuting.state ((evaluatePolynomialMeasurement M u).effect (some b))).re) =
          (S.toCommuting.state M.successfulEffect).re := by
      simp only [← Complex.re_sum, ← map_sum]
      exact congrArg (fun x => (S.toCommuting.state x).re)
        (evaluatePolynomialMeasurement_successfulEffect M u)
    have hcomm_ev (N : POVM (Option Poly) ι) (u b) :=
      (evaluatePolynomialMeasurement_effect_some (QuantumStrategy.rightMeasurement (ι := ι) N)
        u b ▸ Commute.sum_right _ _ _ fun _ _ => hA N _ u b).symm.eq
    simp only [C, Measurement.successfulMismatch, mul_sub, mul_one, map_sub, Complex.sub_re,
      sum_sub_distrib, expect_sub_distrib, hmass_ev, hcomm_ev, Fintype.expect_const] at hpoint ⊢
    linarith only [hpoint, (abs_le.mp (hmassClose HR PR haR)).1, hscore_mean]
  · linarith only [hgap, hscore_mean, boundedness_le_evaluatedGap C.state A PR (Z ⊗ₖ (1 : Local))
      (fun g => averagePolynomialPointEffect_leftMeasurement (κ := ι) S.alice g ▸
        OrderHomClass.mono (kroneckerOne (κ := ι)) (hmajor g))
      (fun g u b => (hA P g u b).symm) (fun _ => (commute_kroneckerOne_oneKronecker _ _).symm)]
  · exact (le_add_of_nonneg_left (sq_nonneg _)).trans <| (Fintype.sum_option _).symm.trans_le <|
      Measurement.sum_norm_sub_sq_le_of_agreement C.state PL PR
        (fun _ => commute_kroneckerOne_oneKronecker _ _) (ε := 2 * ζ + 2 * s) (by
          linarith only [Measurement.one_sub_agreement_le_of_close C.state HL HR PL PR
            hcomplete haL haR]) |>.trans_eq (by ring)

private theorem projective_budget (m ε δ r : ℝ) (hm : 1 ≤ m)
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    let ζ := 100 * m * (√ε + √δ + √r)
    let s := √(18 * ζ)
    let t := √(16 * ζ + 4 * s)
    let κ := 3000 * m * (ε ^ (1 / 32 : ℝ) + δ ^ (1 / 32 : ℝ) + r ^ (1 / 32 : ℝ))
    ζ + s ≤ κ ∧ ζ + s + t ≤ κ ∧ ζ + t ≤ κ ∧ 4 * ζ + 4 * s ≤ κ := by
  intro ζ s t κ
  rcases hε, hδ, hr with ⟨⟨hε₀, hε₁⟩, ⟨hδ₀, hδ₁⟩, ⟨hr₀, hr₁⟩⟩
  let v := max ε (max δ r)
  let u := v ^ (1 / 32 : ℝ)
  have hv : 0 ≤ v := hε₀.trans (le_max_left _ _)
  have hu : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := Real.rpow_le_one hv (max_le hε₁ (max_le hδ₁ hr₁)) (by norm_num)
  have hpow {a b : ℕ} (h : a ≤ b) : u ^ b ≤ u ^ a := pow_le_pow_of_le_one hu hu1 h
  have hle {n : ℕ} (h : 1 ≤ n) : u ^ n ≤ u := (hpow h).trans_eq (pow_one u)
  have hm2 : m ≤ m ^ 2 := by nlinarith
  have hζ : ζ ≤ 300 * m * u ^ 16 := by
    have hv_pow : √v = u ^ 16 := (Real.sqrt_eq_rpow v).trans <|
      (congrArg (v ^ ·) (by norm_num : (1 / 2 : ℝ) = 1 / 32 * (16 : ℕ))).trans <|
        (Real.rpow_mul hv _ _).trans (Real.rpow_natCast u 16)
    nlinarith [Real.sqrt_le_sqrt (le_max_left ε (max δ r)),
      Real.sqrt_le_sqrt ((le_max_left δ r).trans (le_max_right ε _)),
      Real.sqrt_le_sqrt ((le_max_right δ r).trans (le_max_right ε _))]
  have hs : s ≤ 74 * m * u ^ 8 := Real.sqrt_le_iff.2 ⟨by positivity, by
    nlinarith [show 0 ≤ u ^ 16 by positivity,
      show (74 * m * u ^ 8) ^ 2 = 5476 * m ^ 2 * u ^ 16 by ring]⟩
  have ht : t ≤ 72 * m * u ^ 4 := Real.sqrt_le_iff.2 ⟨by positivity, by
    nlinarith [hpow (show 8 ≤ 16 by norm_num), show 0 ≤ u ^ 8 by positivity,
      show (72 * m * u ^ 4) ^ 2 = 5184 * m ^ 2 * u ^ 8 by ring]⟩
  have hsum : u ≤ ε ^ (1 / 32 : ℝ) + δ ^ (1 / 32 : ℝ) + r ^ (1 / 32 : ℝ) := by
    rcases max_choice ε (max δ r) with h1 | h1
    · simpa only [u, v, h1] using by
        linarith [Real.rpow_nonneg hδ₀ (1 / 32 : ℝ), Real.rpow_nonneg hr₀ (1 / 32 : ℝ)]
    · rcases max_choice δ r with h2 | h2 <;> simpa only [u, v, h1, h2] using by
        linarith [Real.rpow_nonneg hε₀ (1 / 32 : ℝ), Real.rpow_nonneg hδ₀ (1 / 32 : ℝ),
          Real.rpow_nonneg hr₀ (1 / 32 : ℝ)]
  have htot : 4 * ζ + 4 * s + t ≤ κ := by
    nlinarith [mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 3000 * m),
      hle (by norm_num : 1 ≤ 16), hle (by norm_num : 1 ≤ 8), hle (by norm_num : 1 ≤ 4)]
  have hnn : 0 ≤ ζ ∧ 0 ≤ s ∧ 0 ≤ t := ⟨by positivity, by positivity, by positivity⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Projective self-improvement for the symmetric low individual degree test
[JNVWY2020LowIndividualDegree, Theorem 9.4]. The failure outcome completes
the projective submeasurement. Strong self-consistency compares the successful
effects on opposite sides, and the majorant bounds the mass on failure. -/
theorem exists_projectiveSymmetricSelfImprovement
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
    let r := (d : ℝ) / Fintype.card F
    let κ := 3000 * (n + 1 : ℝ) * (ε ^ (1 / 32 : ℝ) + δ ^ (1 / 32 : ℝ) + r ^ (1 / 32 : ℝ))
    ∃ (P : POVM (Option Poly) ι) (Z : Local),
      let L := QuantumStrategy.leftMeasurement (κ := ι) P
      let R := QuantumStrategy.rightMeasurement (ι := ι) P
      let A := decodedPoint C.alice
      P.toMeasurement.IsProjective ∧ 0 ≤ Z ∧
      (∀ g : Poly, averagePolynomialPointEffect
        (decodedPoint fun q => (S.alice q).toMeasurement) g ≤ Z) ∧
      1 - η - κ ≤ (C.state L.successfulEffect).re ∧
      (𝔼 u : Point F (n + 1), Measurement.successfulMismatch C.state
        (evaluatePolynomialMeasurement R u) (A u)) ≤ κ ∧
      (C.state ((Z ⊗ₖ (1 : Local)) * R.effect none)).re ≤ κ ∧
      Measurement.successfulCopyDefect C.state L R ≤ κ := by
  classical
  intro C δ ε r κ
  let mk (b : Branch) : 1 - (branchGame (F := F) n d b).commutingWinProb C ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (TwoProverGame.commutingWinProb_le_one _ _),
      sub_le_self _ (TwoProverGame.commutingWinProb_nonneg _ _)⟩
  have hr : 0 ≤ r := by positivity
  have hm : 1 ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  by_cases hr1 : r ≤ 1
  · obtain ⟨P, Z, hP, hZ, hmajor, hmass, hpoint, hgap, hcopy⟩ :=
      exists_roundedSymmetricSelfImprovement S G η hM hψ hprojective hinput
    obtain ⟨h1, h2, h3, h4⟩ := projective_budget (n + 1) ε δ r hm (mk .axis) (mk .consistency)
      ⟨hr, hr1⟩
    exact ⟨P, Z, hP, hZ, hmajor, by linarith, hpoint.trans h2, hgap.trans h3, hcopy.trans h4⟩
  · have hκ : 1 ≤ κ := by
      nlinarith [Real.one_le_rpow (show 1 ≤ r by linarith) (by norm_num : (0 : ℝ) ≤ 1 / 32),
        Real.rpow_nonneg (mk .axis).1 (1 / 32 : ℝ),
        Real.rpow_nonneg (mk .consistency).1 (1 / 32 : ℝ)]
    have hscore : (𝔼 u : Point F (n + 1), ∑ g : Poly,
        (C.state ((QuantumStrategy.rightMeasurement G).effect (some g) *
          (decodedPoint C.alice u).effect (MvPolynomial.eval u g.val))).re) ≤ 1 :=
      (expect_le_expect fun u _ => by
        simpa [Measurement.agreement_map_left, Fintype.sum_option, Measurement.map_effect,
          sum_filter] using Measurement.agreement_le_one C.state
            ((QuantumStrategy.rightMeasurement G).map
              (Option.map fun g => MvPolynomial.eval u g.val))
            ((decodedPoint C.alice u).map some) (Measurement.commute_map_map _ _ (fun _ _ =>
              Measurement.commute_map_right _ _ _
                (fun _ => (commute_kroneckerOne_oneKronecker _ _).symm) _) _ _)).trans_eq
        (Fintype.expect_const _)
    refine ⟨POVM.const none, 1,
      (by rintro (_ | _) <;> simp [POVM.const, POVM.toMeasurement_effect]),
      zero_le_one, fun g => (averagePolynomialPointEffect_mem_Icc _ g).2, ?_, ?_, ?_, ?_⟩
    · simpa [Measurement.successfulEffect, QuantumStrategy.leftMeasurement, POVM.const] using by
        linarith [hinput.trans hscore]
    · simpa [Measurement.successfulMismatch, evaluatePolynomialMeasurement_effect_some,
        QuantumStrategy.rightMeasurement, POVM.const] using by linarith
    · simpa [QuantumStrategy.rightMeasurement, POVM.const, one_kronecker_one] using hκ
    · simpa [Measurement.successfulCopyDefect, QuantumStrategy.leftMeasurement,
        QuantumStrategy.rightMeasurement, POVM.const] using by linarith

end Cslib.PCP.LowIndividualDegree
