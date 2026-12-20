/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.TwoProverGame.LowIndividualDegree.InductionError
import CslibFrontier.Computability.PCP.TwoProverGame.LowIndividualDegree.InductionBase
import CslibFrontier.Foundations.Quantum.Algebra.MaxEntangled

/-!
# Dimension induction for symmetric low-individual-degree soundness

The one-coordinate measurement initializes the induction. Restricting the game to
each last coordinate keeps the diagonal cutoff fixed. The slice loss bounds and
Jensen's inequality control the average error passed to self-improvement and
pasting. This follows the dimension induction in [JNVWY2020LowIndividualDegree, §6.2].
-/

public section

namespace Cslib.PCP.LowIndividualDegree

open Cslib.Quantum Finset Matrix
open scoped BigOperators Real MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]

local notation "Joint" => Matrix (ι × ι) (ι × ι) ℂ

private theorem exists_matchingMass_of_complete {n d : ℕ}
    (S : QuantumStrategy (Question F (n + 1)) (Question F (n + 1))
      (Answer F (n + 1)) (Answer F (n + 1)) ι ι)
    (H : POVM (BoundedPolynomial F (n + 1) d) ι) {s : ℝ}
    (h : (𝔼 u : Point F (n + 1), (1 - Measurement.agreement S.toCommuting.state
      ((QuantumStrategy.rightMeasurement H).map fun g => MvPolynomial.eval u g.val)
      (decodedPoint S.toCommuting.alice u))) ≤ s) :
    ∃ G : POVM (Option (BoundedPolynomial F (n + 1) d)) ι,
      1 - s ≤ 𝔼 u : Point F (n + 1), ∑ g : BoundedPolynomial F (n + 1) d,
        (S.toCommuting.state ((QuantumStrategy.rightMeasurement (ι := ι) G).effect (some g) *
          (decodedPoint S.toCommuting.alice u).effect (MvPolynomial.eval u g.val))).re := by
  classical
  refine ⟨(H.toMeasurement.map some).toPOVM, ?_⟩
  simp only [Measurement.agreement_map_left, expect_sub_distrib, Fintype.expect_const,
    QuantumStrategy.rightMeasurement] at h
  simp only [QuantumStrategy.rightMeasurement, Measurement.toPOVM_effect, Measurement.map_effect,
    POVM.toMeasurement_effect, Option.some.injEq, sum_filter, sum_ite_eq', mem_univ, ↓reduceIte]
  linarith

private theorem losses_mem_Icc {n : ℕ}
    (S : CommutingStrategy (Question F (n + 1)) (Question F (n + 1))
      (Answer F (n + 1)) (Answer F (n + 1)) Joint) (d D : ℕ) :
    1 - (branchGame (F := F) n d .axis).commutingWinProb S ∈ Set.Icc (0 : ℝ) 1 ∧
      1 - (branchGame (F := F) n d .consistency).commutingWinProb S ∈ Set.Icc (0 : ℝ) 1 ∧
      1 - (branchGameWithDiagonalCap (F := F) n d D .diagonal).commutingWinProb S ∈
        Set.Icc (0 : ℝ) 1 :=
  let mk (G : TwoProverGame (Question F (n + 1)) (Question F (n + 1))
      (Answer F (n + 1)) (Answer F (n + 1))) : 1 - G.commutingWinProb S ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (G.commutingWinProb_le_one S), sub_le_self _ (G.commutingWinProb_nonneg S)⟩
  ⟨mk _, mk _, mk _⟩

/-- For a symmetric projective tensor strategy, the measurement supplied by the
induction agrees with Alice's decoded point answers up to the explicit
dimension-dependent bound. The sampling parameter can be any `k` between
`400 * (n + 1) * d` and the field cardinality, with `k > 0`. -/
private theorem exists_polynomial_POVM_of_symmetric_in_range
    {n d k : ℕ} (D : ℕ) (hk : 0 < k) (hsize : 400 * (n + 1) * d ≤ k)
    (hfield : k ≤ Fintype.card F) (hd₀ : d ≠ 0)
    (S : QuantumStrategy (Question F (n + 1)) (Question F (n + 1))
      (Answer F (n + 1)) (Answer F (n + 1)) ι ι)
    (hM : S.bob = S.alice) (hψ : ∀ a b, S.state.ofLp (a, b) = S.state.ofLp (b, a))
    (hP : ∀ q, (S.alice q).toMeasurement.IsProjective) :
    let C := S.toCommuting
    let ε := 1 - (branchGame (F := F) n d .axis).commutingWinProb C
    let δ := 1 - (branchGame (F := F) n d .consistency).commutingWinProb C
    let γ :=
      1 - (branchGameWithDiagonalCap (F := F) n d D .diagonal).commutingWinProb C
    let r := (d : ℝ) / Fintype.card F
    ∃ G : POVM (Option (BoundedPolynomial F (n + 1) d)) ι,
      1 - dimensionInductionError (n + 1) k ε δ γ r ≤
        𝔼 u : Point F (n + 1), ∑ g : BoundedPolynomial F (n + 1) d,
          (C.state ((QuantumStrategy.rightMeasurement (ι := ι) G).effect (some g) *
            (decodedPoint C.alice u).effect (MvPolynomial.eval u g.val))).re := by
  classical
  intro C ε δ γ r
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
  -- The positive-degree induction retains the sampling length and the diagonal cutoff.
  induction n with
  | zero =>
    obtain ⟨G, hG⟩ := exists_one_coordinate_polynomial_POVM S hM hψ d
    obtain ⟨hε, hδ, hγ⟩ := losses_mem_Icc C d D
    refine ⟨G, le_trans ?_ hG⟩
    rw [Nat.cast_zero, zero_add]
    linarith only [baseError_le_dimensionInductionError (m := 1) (r := r) le_rfl hk hε hδ hγ.1
      (by positivity), hε.1, hδ.1]
  | succ n ih =>
    let m := (n + 1 : ℝ)
    have hm : 1 ≤ m := by linarith [Nat.cast_nonneg (α := ℝ) n]
    let θ : ℝ := 1 / (200 * (m + 1))
    have hs : 2 * (d : ℝ) ≤ θ * k := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith [show (400 * (n + 2) * d : ℝ) ≤ k by exact_mod_cast hsize]
    have hrq : 1 / (Fintype.card F : ℝ) ≤ r :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.pos_of_ne_zero hd₀) hq.le
    have hr : r ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hq).2 <| by
      exact_mod_cast ((Nat.le_mul_of_pos_left d (by positivity)).trans hsize).trans hfield⟩
    let e (x : F) := 1 - (branchGame (F := F) n d .axis).commutingWinProb (restrictStrategy x C)
    let f (x : F) :=
      1 - (branchGame (F := F) n d .consistency).commutingWinProb (restrictStrategy x C)
    let g (x : F) := 1 - (branchGameWithDiagonalCap (F := F) n d D .diagonal).commutingWinProb
      (restrictStrategy x C)
    let σ (x : F) := dimensionInductionError m k (e x) (f x) (g x) r
    choose G hG using fun x : F => ih (by nlinarith) (restrictSliceTensor S x)
      (restrictSliceTensor_bob_eq_alice S x hM)
      (by simpa only [restrictSliceTensor_state] using hψ)
      (restrictSliceTensor_alice_isProjective S x hP)
    let _ : Nonempty (Fin k ↪ F) :=
      Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin] using hfield)
    obtain ⟨H, hH⟩ := exists_paste_of_slice_agreement S D k hk hM hψ hP G σ θ (by positivity)
      ((div_lt_one (by positivity)).2 (by linarith)) hs fun x => by
        have h := hG x
        rw [restrictSliceTensor_joint_state] at h
        simpa only [restrictSliceTensor_toCommuting, decodedPoint_restrictSlice] using h
    have hM2 : (n + 2 : ℝ) = m + 1 := by linarith
    obtain ⟨hε, hδ, hγ⟩ := losses_mem_Icc C d D
    have hloss x := losses_mem_Icc (restrictStrategy x C) d D
    have hav := mul_expect_inductionLossTerm_le (e := e) (f := f) (g := g)
      (by positivity) (by linarith : m ≤ m + 1) hr.1
      (fun x => (hloss x).1.1) (fun x => (hloss x).2.1.1) (fun x => (hloss x).2.2.1)
      (by simpa only [m, hM2, e, axisWinProbAtDegrees_eq] using average_slice_axis_loss_le C d D)
      (by simpa only [f, consistencyWinProbAtDegrees_eq] using
        average_slice_consistency_loss_le C d D)
      (by simpa only [m, hM2, g] using average_slice_diagonal_loss_le C d D)
    exact exists_matchingMass_of_complete S H <| hH.trans <| by
      simpa only [Nat.cast_add, Nat.cast_one, hM2] using
        slicePastingError_le_dimensionInductionError hm hk hrq hε hδ hγ hr <| by
          simp only [σ, dimensionInductionError, ← mul_expect, expect_add_distrib,
            Fintype.expect_const, mul_assoc (100000 * (k : ℝ) ^ 2)]
          gcongr

private theorem exists_complete_of_matchingMass {n d : ℕ}
    (S : QuantumStrategy (Question F (n + 1)) (Question F (n + 1))
      (Answer F (n + 1)) (Answer F (n + 1)) ι ι)
    (G : POVM (Option (BoundedPolynomial F (n + 1) d)) ι) {s : ℝ}
    (h : 1 - s ≤ 𝔼 u : Point F (n + 1), ∑ g : BoundedPolynomial F (n + 1) d,
      (S.toCommuting.state ((QuantumStrategy.rightMeasurement (ι := ι) G).effect (some g) *
        (decodedPoint S.toCommuting.alice u).effect (MvPolynomial.eval u g.val))).re) :
    ∃ H : POVM (BoundedPolynomial F (n + 1) d) ι,
      (𝔼 u : Point F (n + 1), (1 - Measurement.agreement S.toCommuting.state
        ((QuantumStrategy.rightMeasurement H).map fun g => MvPolynomial.eval u g.val)
        (decodedPoint S.toCommuting.alice u))) ≤ s := by
  classical
  let H := (G.toMeasurement.map (Option.getD · ⟨0, by simp⟩)).toPOVM
  have hH : QuantumStrategy.rightMeasurement (ι := ι) H =
      (QuantumStrategy.rightMeasurement (ι := ι) G).map (Option.getD · ⟨0, by simp⟩) :=
    Measurement.ext fun _ => by
      simpa only [H, QuantumStrategy.rightMeasurement, Measurement.toPOVM_effect,
        Measurement.map_effect, POVM.toMeasurement_effect, oneKronecker_apply] using
        map_sum (oneKronecker (ι := ι)) _ _
  refine ⟨H, ?_⟩
  simp only [hH, Measurement.map_map, Measurement.agreement_map_left, expect_sub_distrib,
    Fintype.expect_const, Fintype.sum_option]
  refine le_trans (sub_le_sub_left (h.trans <| expect_le_expect fun u _ => le_add_of_nonneg_left <|
    S.toCommuting.state.re_apply_nonneg <| Commute.mul_nonneg
      ((QuantumStrategy.rightMeasurement G).nonneg none)
      ((decodedPoint S.toCommuting.alice u).nonneg _)
      (Measurement.commute_map_right _ decodePoint _
        (fun _ => (commute_kroneckerOne_oneKronecker _ _).symm) _)) 1) (by linarith)

/-- A quantitative variant of [JNVWY2020LowIndividualDegree, Theorem 6.1]
for symmetric projective tensor strategies. It follows the same dimension induction
with a different explicit error bound.

Every sampling parameter `k ≥ (n + 1) * d` yields a complete local polynomial
measurement. Its mean disagreement with Alice's decoded point answers is
bounded by the sum of a polynomial in the dimension and sample count times
the `1/128` powers of the branch losses and degree ratio, and an exponential
sampling error. The estimate works with an independent diagonal cutoff `D`. The verifier
in Figure 2 uses `D = (n + 1) * d`. -/
theorem exists_polynomial_POVM_of_symmetric
    {n d k : ℕ} (D : ℕ) (hk : (n + 1) * d ≤ k)
    (S : QuantumStrategy (Question F (n + 1)) (Question F (n + 1))
      (Answer F (n + 1)) (Answer F (n + 1)) ι ι)
    (hM : S.bob = S.alice) (hψ : ∀ a b, S.state.ofLp (a, b) = S.state.ofLp (b, a))
    (hP : ∀ q, (S.alice q).toMeasurement.IsProjective) :
    let C := S.toCommuting
    let ε := 1 - (branchGame (F := F) n d .axis).commutingWinProb C
    let δ := 1 - (branchGame (F := F) n d .consistency).commutingWinProb C
    let γ :=
      1 - (branchGameWithDiagonalCap (F := F) n d D .diagonal).commutingWinProb C
    let r := (d : ℝ) / Fintype.card F
    ∃ H : POVM (BoundedPolynomial F (n + 1) d) ι,
      (𝔼 u : Point F (n + 1), (1 - Measurement.agreement C.state
        ((QuantumStrategy.rightMeasurement H).map fun g => MvPolynomial.eval u g.val)
        (decodedPoint C.alice u))) ≤
        160000 * dimensionInductionError (n + 1) k ε δ γ r := by
  classical
  intro C ε δ γ r
  let m := (n + 1 : ℝ)
  let B := dimensionInductionError m k ε δ γ r
  obtain ⟨hε, hδ, hγ⟩ := losses_mem_Icc C d D
  have hm : 1 ≤ m := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hr : 0 ≤ r := by positivity
  have htrivial (h : 1 ≤ B) := exists_complete_of_matchingMass (d := d) (s := 160000 * B) S
    (POVM.const none) (by simpa [QuantumStrategy.rightMeasurement, POVM.const] using by linarith)
  by_cases hk₀ : k = 0
  · exact htrivial <| by
      simpa [B, dimensionInductionError, hk₀] using one_le_pow₀ hm (n := 2)
  have hpos := Nat.pos_of_ne_zero hk₀
  by_cases hd : d = 0
  · subst d
    obtain ⟨G, hG⟩ := exists_degree_zero_polynomial_POVM S (fun u => hP (.point u))
      (fun u => hM ▸ hP (.point u))
    exact exists_complete_of_matchingMass S G <| (sub_le_sub_left (by
      nlinarith [baseError_le_dimensionInductionError hm hpos hε hδ hγ.1 hr, hε.1, hδ.1]) 1).trans
      hG
  let K := max k (400 * (n + 1) * d)
  have hK : K ≤ 400 * k := max_le (by omega)
    (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 400 hk)
  by_cases hfield : K ≤ Fintype.card F
  · obtain ⟨G, hG⟩ := exists_polynomial_POVM_of_symmetric_in_range D
      (hpos.trans_le (le_max_left _ _)) (le_max_right _ _) hfield hd S hM hψ hP
    exact exists_complete_of_matchingMass S G <| (sub_le_sub_left
      (dimensionInductionError_pad (by positivity) hε.1 hδ.1 hγ.1 hr (le_max_left _ _) hK) 1).trans
      hG
  · apply htrivial
    have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
    exact one_le_dimensionInductionError_of_large_ratio hm hpos hε.1 hδ.1 hγ.1 <|
      (div_le_div_of_nonneg_left zero_le_one hq
        (by exact_mod_cast (Nat.lt_of_not_ge hfield).le.trans hK)).trans
        (div_le_div_of_nonneg_right (mod_cast Nat.pos_of_ne_zero hd) hq.le)

end Cslib.PCP.LowIndividualDegree
