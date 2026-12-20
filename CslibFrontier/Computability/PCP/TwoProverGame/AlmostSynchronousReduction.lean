/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.TwoProverGame.SchmidtReduction
public import CslibFrontier.Computability.PCP.TwoProverGame.AlmostSynchronous
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Canonical purification and the synchrony deficit

Cauchy–Schwarz bounds a strategy's diagonal answer agreement by the square root of the
agreement in the canonical purification of Alice's reduced state. This is the reduction
to symmetric strategies used in [Vidick, Corollary 3.2][Vidick2022]. Finite projective
spectral mixtures for either party recover that party's original reduced state exactly
and bound the error of its measurements in the original local basis.
-/

public section

open Matrix Finset Cslib.Quantum
open scoped MatrixOrder ComplexOrder

namespace Cslib.PCP.QuantumStrategy

variable {ι κ X A : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Fintype A]

omit [DecidableEq ι] in
private theorem sum_spectrum_support (d : ι → ℝ) (f : ι → ℝ)
    (hf : ∀ i, d i = 0 → f i = 0) :
    (∑ i, f i) = ∑ i : {i : ι // d i ≠ 0}, f i.val := by
  classical
  rw [← Finset.sum_subtype (univ.filter fun i => d i ≠ 0) (by simp)]
  exact (Finset.sum_subset (subset_univ _) fun i _ hi => hf i (by simpa using hi)).symm

/-- Agreement for a paired Schmidt vector is at most the square root of the agreement
of Alice's measurement with its transpose on the canonical purification. -/
private theorem sum_prob_same_le_sqrt_schmidtAgreement (S : QuantumStrategy X X A A ι κ)
    (d : ι → ℝ) (e : {i : ι // d i ≠ 0} ↪ κ) (hd : ∀ i, 0 ≤ d i)
    (htrace : ∑ i, d i = 1)
    (hψ : ∀ i k, S.state.ofLp (i, k) =
      if hi : d i ≠ 0 then if k = e ⟨i, hi⟩ then (Real.sqrt (d i) : ℂ) else 0 else 0)
    (x : X) :
    (∑ a, S.prob x x a a) ≤ Real.sqrt ((S.alice x).toMeasurement.schmidtAgreement d) := by
  let P := {i : ι // d i ≠ 0}
  let M := (S.alice x).toMeasurement
  let N := (S.bob x).toMeasurement.principalSubmatrix e
  let w (i j : P) := Real.sqrt (d i.val) * Real.sqrt (d j.val)
  let u (p : (P × P) × A) := Real.sqrt (w p.1.1 p.1.2) * ‖M.effect p.2 p.1.1.val p.1.2.val‖
  let v (p : (P × P) × A) := Real.sqrt (w p.1.1 p.1.2) * ‖N.effect p.2 p.1.1 p.1.2‖
  have hleft : (∑ p, u p ^ 2) = M.schmidtAgreement d := by
    rw [Measurement.schmidtAgreement, sum_spectrum_support d _ fun i hi => by simp [hi]]
    simp only [u, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ w _ _), Fintype.sum_prod_type, w,
      ← mul_sum]
    exact sum_congr rfl fun i _ => by rw [sum_spectrum_support d _ fun j hj => by simp [hj]]
  have hright : (∑ p, v p ^ 2) ≤ 1 := by
    simpa only [v, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ w _ _), Fintype.sum_prod_type, w,
      Measurement.schmidtAgreement, ← mul_sum] using
      N.schmidtAgreement_le_one (fun i => d i.val) (fun i => hd i.val)
        (by rw [← sum_spectrum_support d d fun _ h => h, htrace])
  calc
    _ ≤ ∑ p, u p * v p := by
      conv_rhs => rw [Fintype.sum_prod_type, sum_comm]
      simp only [prob_eq_sum_paired_schmidt S d e hψ, Fintype.sum_prod_type]
      refine sum_le_sum fun a _ => sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      simp only [u, v, M, N, w, POVM.toMeasurement_effect,
        Measurement.principalSubmatrix_effect_apply, mul_mul_mul_comm,
        Real.mul_self_sqrt (by positivity : 0 ≤ Real.sqrt (d i.val) * Real.sqrt (d j.val)),
        ← norm_mul]
      gcongr
      exact Complex.re_le_norm _
    _ ≤ Real.sqrt (∑ p, u p ^ 2) * Real.sqrt (∑ p, v p ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt univ u v
    _ ≤ Real.sqrt (M.schmidtAgreement d) := by
      rw [hleft]
      exact mul_le_of_le_one_right (by positivity) (Real.sqrt_le_one.mpr hright)

variable [Fintype X]

/-- The defect of Alice's canonical purification is at most twice the original defect,
averaged over a finite question distribution. -/
private theorem schmidtAgreement_defect_le_two_mul (S : QuantumStrategy X X A A ι κ)
    (ν : PMF X) (d : ι → ℝ) (e : {i : ι // d i ≠ 0} ↪ κ) (hd : ∀ i, 0 ≤ d i)
    (htrace : ∑ i, d i = 1)
    (hψ : ∀ i k, S.state.ofLp (i, k) =
      if hi : d i ≠ 0 then if k = e ⟨i, hi⟩ then (Real.sqrt (d i) : ℂ) else 0 else 0) :
    (∑ x, (ν x).toReal * (1 - (S.alice x).toMeasurement.schmidtAgreement d)) ≤
      2 * ∑ x, (ν x).toReal * (1 - ∑ a, S.prob x x a a) := by
  let q (x : X) := ∑ a, S.prob x x a a
  let p (x : X) := (S.alice x).toMeasurement.schmidtAgreement d
  have hp (x : X) : 0 ≤ p x := by
    unfold p Measurement.schmidtAgreement
    positivity
  have havg : (∑ x, (ν x).toReal * q x) ≤ Real.sqrt (∑ x, (ν x).toReal * p x) := calc
    _ ≤ ∑ x, (ν x).toReal * Real.sqrt (p x) := by
      gcongr with x
      exact S.sum_prob_same_le_sqrt_schmidtAgreement d e hd htrace hψ x
    _ ≤ _ := by
      simpa only [smul_eq_mul] using Real.strictConcaveOn_sqrt.concaveOn.le_map_sum
        (t := univ) (fun _ _ => ENNReal.toReal_nonneg) (Cslib.Probability.PMF.sum_toReal ν)
        (fun x _ => hp x)
  have hsq : (∑ x, (ν x).toReal * q x) ^ 2 ≤ ∑ x, (ν x).toReal * p x :=
    (Real.le_sqrt (sum_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg
      (sum_nonneg fun a _ => S.prob_nonneg x x a a))
      (sum_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg (hp x))).mp havg
  simp only [mul_sub, mul_one, sum_sub_distrib, Cslib.Probability.PMF.sum_toReal]
  nlinarith [sq_nonneg ((∑ x, (ν x).toReal * q x) - 1)]

/-- The weighted probability of different answers when both players receive the same question. -/
noncomputable def synchronyDefect (S : QuantumStrategy X X A A ι κ) (ν : PMF X) : ℝ :=
  ∑ x, (ν x).toReal * (1 - ∑ a, S.prob x x a a)

/-- Express the diagonal synchrony defect as an average of conditional defects. -/
theorem synchronyDefect_eq_sum (S : QuantumStrategy X X A A ι κ) (ν : PMF X) :
    S.synchronyDefect ν = ∑ x, (ν x).toReal * (1 - ∑ a, S.prob x x a a) := by
  rfl

@[simp] theorem synchronyDefect_swap (S : QuantumStrategy X X A A ι κ) (ν : PMF X) :
    S.swap.synchronyDefect ν = S.synchronyDefect ν := by
  simp only [synchronyDefect, prob_swap]

local notation "Cuts" => {s : Finset ι // Finset.Nonempty s}

/-- The projective spectral mixture for the Alice marginal of an arbitrary strategy.
The cut states and extended effects are moved back to Alice's original basis.
This is the Alice case of the nonsymmetric reduction in
[Vidick, Corollary 3.2][Vidick2022]. -/
theorem exists_alice_projective_spectral_mixture (S : QuantumStrategy X X A A ι κ) :
    ∃ (d : ι → ℝ) (U : Matrix ι ι ℂ), U ∈ unitaryGroup ι ℂ ∧
    ∀ ν : PMF X,
      ∃ (T : (s : Cuts) → QuantumStrategy X X A A {i : ι // i ∈ s.val} {i : ι // i ∈ s.val}),
      (∀ s x a, ((T s).alice x).effect a * ((T s).alice x).effect a = ((T s).alice x).effect a) ∧
      (∀ s x a, ((T s).bob x).effect a * ((T s).bob x).effect a = ((T s).bob x).effect a) ∧
      (∀ s x a b, a ≠ b → (T s).prob x x a b = 0) ∧
      (∀ s x y a b, (T s).prob x y a b =
        (s.val.card : ℝ)⁻¹ *
          (Matrix.trace (((T s).alice x).effect a * ((T s).alice y).effect b)).re) ∧
      (∀ s : Cuts, extendCutMatrix s.val (partialTraceRight (pureState (T s).state)) =
        spectralCutDensity s) ∧
      (∀ s : Cuts, 0 ≤ spectralCutWeight d s) ∧
      (∑ s : Cuts, spectralCutWeight d s) = 1 ∧
      partialTraceRight (pureState S.state) =
        ∑ s : Cuts, spectralCutWeight d s • (U * spectralCutDensity s * Uᴴ) ∧
      (∑ x, (ν x).toReal * ∑ s : Cuts, spectralCutWeight d s *
        ∑ a, let E := (S.alice x).effect a -
                      U * extendCutMatrix s.val (((T s).alice x).effect a) * Uᴴ
             (Matrix.trace (E * E * (U * spectralCutDensity s * Uᴴ))).re) ≤
        18 * S.synchronyDefect ν + 20 * Real.sqrt (S.synchronyDefect ν) := by
  obtain ⟨d, e, U, V, hU, hV, hd, htrace, hψ⟩ := S.exists_changeBasis_schmidt
  refine ⟨d, U, hU, fun ν => ?_⟩
  let Q := S.changeBasis U V hU hV
  let C := ofSchmidt d hd htrace Q.alice
  have hδ : C.synchronyDefect ν ≤ 2 * S.synchronyDefect ν := by
    simpa only [synchronyDefect, C, Q, sum_prob_same_ofSchmidt, prob_changeBasis] using
      Q.schmidtAgreement_defect_le_two_mul ν d e hd htrace hψ
  obtain ⟨T, hTa, hTb, hsync, hprob, hcut, hw, hsum, hρ, herr⟩ :=
    exists_projective_spectral_mixture d hd htrace Q.alice ν
  let π := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℂ) ⟨U, hU⟩
  have hπ (P : Matrix ι ι ℂ) : π P = U * P * Uᴴ := by
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
  have hπ_symm (P : Matrix ι ι ℂ) : π.symm P = Uᴴ * P * U := by
    rw [Unitary.conjStarAlgAut_symm_apply, star_eq_conjTranspose]
  refine ⟨T, hTa, hTb, hsync, hprob, hcut, hw, hsum, ?_, ?_⟩
  · have h : partialTraceRight (pureState S.state) = π (partialTraceRight (pureState C.state)) := by
      rw [← π.apply_symm_apply (partialTraceRight (pureState S.state)), hπ_symm,
        ← partialTraceRight_pureState_changeBasis S U V hU hV]
      congr 1
      rw [partialTraceRight_pureState_of_paired_schmidt Q.state d e hd hψ,
        ofSchmidt_state, partialTraceRight_pureState_schmidtVector d hd]
    rw [h, hρ]
    simp_rw [map_sum, map_smul, hπ]
  · have htr (P : Matrix ι ι ℂ) : (π P).trace = P.trace := by
      rw [Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]
    have hQ (x : X) (a : A) : (S.alice x).effect a = π ((Q.alice x).effect a) := by
      simp only [Q, changeBasis_alice_effect, ← hπ_symm, π.apply_symm_apply]
    simp only [← hπ, hQ, ← map_sub, ← map_mul, htr]
    have hb : Real.sqrt (2 * C.synchronyDefect ν) ≤ 2 * Real.sqrt (S.synchronyDefect ν) :=
      (Real.sqrt_le_sqrt (by linarith : 2 * C.synchronyDefect ν ≤ 4 * S.synchronyDefect ν)).trans_eq
        (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by positivity),
          Real.sqrt_sq zero_le_two])
    refine herr.trans ?_
    change 9 * C.synchronyDefect ν + 10 * Real.sqrt (2 * C.synchronyDefect ν) ≤ _
    linarith

local notation "BobCuts" => {s : Finset κ // Finset.Nonempty s}

/-- The Bob marginal version of the projective spectral mixture,
by exchanging the two players. -/
theorem exists_bob_projective_spectral_mixture (S : QuantumStrategy X X A A ι κ) :
    ∃ (d : κ → ℝ) (U : Matrix κ κ ℂ), U ∈ unitaryGroup κ ℂ ∧
    ∀ ν : PMF X,
      ∃ (T : (s : BobCuts) → QuantumStrategy X X A A {i : κ // i ∈ s.val} {i : κ // i ∈ s.val}),
      (∀ s x a, ((T s).alice x).effect a * ((T s).alice x).effect a = ((T s).alice x).effect a) ∧
      (∀ s x a, ((T s).bob x).effect a * ((T s).bob x).effect a = ((T s).bob x).effect a) ∧
      (∀ s x a b, a ≠ b → (T s).prob x x a b = 0) ∧
      (∀ s x y a b, (T s).prob x y a b =
        (s.val.card : ℝ)⁻¹ *
          (Matrix.trace (((T s).alice x).effect a * ((T s).alice y).effect b)).re) ∧
      (∀ s : BobCuts, extendCutMatrix s.val (partialTraceRight (pureState (T s).state)) =
        spectralCutDensity s) ∧
      (∀ s : BobCuts, 0 ≤ spectralCutWeight d s) ∧
      (∑ s : BobCuts, spectralCutWeight d s) = 1 ∧
      partialTraceLeft (pureState S.state) =
        ∑ s : BobCuts, spectralCutWeight d s • (U * spectralCutDensity s * Uᴴ) ∧
      (∑ x, (ν x).toReal * ∑ s : BobCuts, spectralCutWeight d s *
        ∑ a, let E := (S.bob x).effect a -
                      U * extendCutMatrix s.val (((T s).alice x).effect a) * Uᴴ
             (Matrix.trace (E * E * (U * spectralCutDensity s * Uᴴ))).re) ≤
        18 * S.synchronyDefect ν + 20 * Real.sqrt (S.synchronyDefect ν) := by
  simpa only [swap_alice, partialTraceRight_pureState_swap, synchronyDefect_swap] using
    S.swap.exists_alice_projective_spectral_mixture

end Cslib.PCP.QuantumStrategy
