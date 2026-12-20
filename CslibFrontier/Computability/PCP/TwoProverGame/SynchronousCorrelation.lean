/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.TwoProverGame.AlmostSynchronousReduction
import CslibFrontier.Computability.PCP.TwoProverGame.Commuting
import CslibFrontier.Computability.PCP.TwoProverGame.Naimark
import CslibFrontier.Foundations.Quantum.Algebra.DensityState
import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import CslibFrontier.Foundations.Quantum.POVM.Density
import CslibFrontier.Foundations.Quantum.POVM.DirectSum
import CslibFrontier.Foundations.Quantum.Algebra.MeasurementDistance
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Correlation estimates for almost-synchronous strategies

Moving a projective measurement to Bob's space changes the joint probabilities by at most
twice the state-dependent distance to its replacement. With Bob's original measurement as
the replacement, consistency bounds the average error by the diagonal synchrony defect.

The resulting sequential weights are linear in Bob's reduced density. When that density
is decomposed into components and the rounded projections commute with their component
densities, their mixture of product weights can be compared to the sequential weights.
Applying these estimates to the spectral rounding of Bob's system and preserving the input
correlation by Naimark dilation gives the finite form of [Vidick, Corollary 3.3][Vidick2022].
-/

public section

open Cslib.Quantum Matrix Finset
open scoped MatrixOrder Kronecker ComplexOrder

namespace Cslib.PCP.QuantumStrategy

variable {ι κ X Y A B : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Fintype A] [Fintype B]

/-- A nearly synchronous strategy with projective Alice measurements is close to the
sequential experiment that applies Bob's measurements for the two questions on his system.
The loss depends only on the synchrony defect under Alice's marginal. -/
private theorem sum_abs_prob_sub_bob_sequential_le [Fintype X] (S : QuantumStrategy X X A A ι κ)
    (μ : PMF (X × X))
    (hP : ∀ x a, (S.alice x).effect a * (S.alice x).effect a = (S.alice x).effect a) :
    (∑ q, (μ q).toReal * ∑ a, ∑ b, |S.prob q.1 q.2 a b -
        (((S.bob q.1).effect a * (S.bob q.2).effect b * (S.bob q.1).effect a) *
          partialTraceLeft (pureState S.state)).trace.re|) ≤
      2 * √(2 * S.synchronyDefect (μ.map Prod.fst)) := by
  have hproj (x : X) : (S.toCommuting.alice x).IsProjective := fun a => by
    simp [toCommuting, leftMeasurement, ← Matrix.mul_kronecker_mul, hP x a]
  have hbob (x y : X) (a b : A) :
      S.toCommuting.state ((S.toCommuting.bob x).effect a * (S.toCommuting.bob y).effect b *
        (S.toCommuting.bob x).effect a) =
        (((S.bob x).effect a * (S.bob y).effect b * (S.bob x).effect a) *
          partialTraceLeft (pureState S.state)).trace := by
    simp only [toCommuting, rightMeasurement, AlgState.vector_apply, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, ← trace_mul_pureState, trace_one_kronecker_mul]
  let E (x : X) := ∑ a, S.toCommuting.state.norm
    ((S.toCommuting.alice x).effect a - (S.toCommuting.bob x).effect a) ^ 2
  calc
    _ ≤ ∑ q : X × X, (μ q).toReal * (2 * √(E q.1)) := by
      gcongr with q
      simp_rw [← S.prob_toCommuting, ← hbob]
      exact (S.toCommuting.bob q.2).sum_abs_re_apply_effect_mul_sub_conjugation_le
        S.toCommuting.state (S.toCommuting.alice q.1) (S.toCommuting.bob q.1)
        (hproj q.1) (S.toCommuting.commute q.1 q.2)
    _ = 2 * ∑ x, ((μ.map Prod.fst) x).toReal * √(E x) := by
      simp only [mul_left_comm _ (2 : ℝ), ← mul_sum, Cslib.Probability.PMF.sum_map_mul]
    _ ≤ 2 * √(∑ x, ((μ.map Prod.fst) x).toReal * E x) := by
      gcongr
      simpa only [smul_eq_mul, E] using Real.strictConcaveOn_sqrt.concaveOn.le_map_sum
        (t := univ) (fun _ _ => ENNReal.toReal_nonneg) (Cslib.Probability.PMF.sum_toReal _)
        (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ _ := by
      gcongr
      rw [synchronyDefect_eq_sum, mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [mul_left_comm]
      gcongr
      have hcons := Measurement.sum_norm_sub_sq_le S.toCommuting.state
        (S.toCommuting.alice x) (S.toCommuting.bob x) fun a => S.toCommuting.commute x x a a
      have hagree : Measurement.agreement S.toCommuting.state
          (S.toCommuting.alice x) (S.toCommuting.bob x) = ∑ a, S.prob x x a a :=
        sum_congr rfl fun a _ => S.prob_toCommuting x x a a
      linarith

open scoped ComplexOrder in
/-- Bound the error of replacing sequential weights by a mixture of product weights
on invariant density components. The two question coordinates have the same marginal. -/
private theorem sum_abs_sequential_sub_mixture_le {σ : Type*} [Fintype σ] [Fintype X]
    (P : X → POVM A κ) (Q : σ → X → POVM A κ)
    (ρ : σ → Matrix κ κ ℂ) (hρ : ∀ s, IsDensityMatrix (ρ s))
    (p : PMF σ) (μ : PMF (X × X)) (hμ : μ.map Prod.snd = μ.map Prod.fst)
    (hP : ∀ x, (P x).toMeasurement.IsProjective)
    (hQ : ∀ s x, (Q s x).toMeasurement.IsProjective)
    (hc : ∀ s x a, Commute ((Q s x).effect a) (ρ s)) :
    (∑ q, (μ q).toReal * ∑ a, ∑ b,
      |(((P q.1).effect a * (P q.2).effect b * (P q.1).effect a) *
          (∑ s, (p s).toReal • ρ s)).trace.re -
        ∑ s, (p s).toReal * (((Q s q.1).effect a * (Q s q.2).effect b) * ρ s).trace.re|) ≤
      4 * √(∑ x, ((μ.map Prod.fst) x).toReal * ∑ s, (p s).toReal * ∑ a,
        (((P x).effect a - (Q s x).effect a) * ((P x).effect a - (Q s x).effect a) *
          ρ s).trace.re) := by
  let E (x : X) (s : σ) := ∑ a, (((P x).effect a - (Q s x).effect a) *
    ((P x).effect a - (Q s x).effect a) * ρ s).trace.re
  have hE (x : X) (s : σ) : 0 ≤ E x s := sum_nonneg fun a _ => by
    simpa only [AlgState.norm_sq, AlgState.ofDensityMatrix_apply, star_eq_conjTranspose,
      (((P x).posSemidef a).isHermitian.sub ((Q s x).posSemidef a).isHermitian).eq] using
      sq_nonneg ((AlgState.ofDensityMatrix (ρ s) (hρ s)).norm ((P x).effect a - (Q s x).effect a))
  let M := μ.map Prod.fst
  let V (x : X) := ∑ s, (p s).toReal * √(E x s)
  let W (x : X) := ∑ s, (p s).toReal * E x s
  calc
    _ ≤ ∑ q : X × X, (μ q).toReal * (2 * (V q.1 + V q.2)) := by
      gcongr with q
      let L (s : σ) (a b : A) :=
        (((P q.1).effect a * (P q.2).effect b * (P q.1).effect a) * ρ s).trace.re
      let R (s : σ) (a b : A) := (((Q s q.1).effect a * (Q s q.2).effect b) * ρ s).trace.re
      calc
        _ ≤ ∑ a, ∑ b, ∑ s, (p s).toReal * |L s a b - R s a b| := by
          gcongr with a _ b _
          simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Complex.re_sum,
            Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul, ← sum_sub_distrib,
            ← mul_sub]
          simpa only [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] using
            abs_sum_le_sum_abs (fun s => (p s).toReal * (L s a b - R s a b)) univ
        _ = ∑ s, (p s).toReal * ∑ a, ∑ b, |L s a b - R s a b| := by
          simp only [mul_sum]
          exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
        _ ≤ ∑ s, (p s).toReal * (2 * √(E q.1 s) + 2 * √(E q.2 s)) := by
          gcongr with s
          exact POVM.sum_abs_trace_sequential_sub_product_le (hρ s) (P q.1) (P q.2) (Q s q.1)
            (Q s q.2) (hQ s q.1) (hP q.2) (hQ s q.2) (hc s q.1)
        _ = _ := by simp only [V, mul_add, mul_sum, sum_add_distrib, mul_left_comm _ (2 : ℝ)]
    _ = 4 * ∑ x, (M x).toReal * V x := by
      simp only [mul_left_comm _ (2 : ℝ), ← mul_sum, mul_add, sum_add_distrib]
      rw [← Cslib.Probability.PMF.sum_map_mul μ Prod.fst V,
        ← Cslib.Probability.PMF.sum_map_mul μ Prod.snd V, hμ]
      ring
    _ ≤ 4 * ∑ x, (M x).toReal * √(W x) := by
      gcongr with x
      simpa only [smul_eq_mul, V, W] using Real.strictConcaveOn_sqrt.concaveOn.le_map_sum
        (t := univ) (fun _ _ => ENNReal.toReal_nonneg) (Cslib.Probability.PMF.sum_toReal p)
        (fun s _ => hE x s)
    _ ≤ _ := by
      gcongr
      simpa only [smul_eq_mul] using Real.strictConcaveOn_sqrt.concaveOn.le_map_sum
        (t := univ) (fun _ _ => ENNReal.toReal_nonneg) (Cslib.Probability.PMF.sum_toReal M)
        (fun x _ => sum_nonneg fun s _ => mul_nonneg ENNReal.toReal_nonneg (hE x s))

section Cut

open scoped ComplexOrder

local notation "Cuts" => {s : Finset κ // Finset.Nonempty s}

private abbrev cutEquiv (s : Finset κ) := Equiv.Set.sumCompl (s : Set κ)

private noncomputable def cutLift [DecidableEq A] (s : Finset κ) (a₀ : A)
    (M : POVM A {i : κ // i ∈ s}) : POVM A κ :=
  (M.directSum (POVM.const a₀)).reindex (cutEquiv s)

private theorem extendCutMatrix_eq_reindex (s : Finset κ) (M : Matrix s s ℂ) :
    extendCutMatrix s M = reindexAlgEquiv ℂ ℂ (cutEquiv s) (fromBlocks M 0 0 0) := by
  ext i j
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
    simp [extendCutMatrix, cutEquiv, Equiv.Set.sumCompl, Equiv.sumCompl, hi, hj]

omit [Fintype κ] in
private theorem spectralCutDensity_eq_extend (s : Cuts) :
    spectralCutDensity s = (s.val.card : ℝ)⁻¹ • extendCutMatrix s.val 1 := by
  ext i j
  by_cases hij : i = j <;> by_cases hi : i ∈ s.val <;> by_cases hj : j ∈ s.val <;>
    simp [spectralCutDensity, extendCutMatrix, hij, hi, hj, Subtype.ext_iff]

private theorem exists_lifted_cut_measurements (s : Cuts) (a₀ : A)
    (M : X → POVM A s.val) (hM : ∀ x, (M x).toMeasurement.IsProjective)
    (U : Matrix κ κ ℂ) (hU : U ∈ unitaryGroup κ ℂ) :
    let ρ := U * spectralCutDensity s * Uᴴ
    ∃ L : X → POVM A κ,
      (∀ x, (L x).toMeasurement.IsProjective) ∧
      (∀ x a, Commute ((L x).effect a) ρ) ∧
      (∀ x y a b, (((L x).effect a * (L y).effect b) * ρ).trace.re =
        (s.val.card : ℝ)⁻¹ * ((M x).effect a * (M y).effect b).trace.re) ∧
      ∀ x a (P : Matrix κ κ ℂ),
        let E := P - (L x).effect a
        let F := P - U * extendCutMatrix s.val ((M x).effect a) * Uᴴ
        (E * E * ρ).trace = (F * F * ρ).trace := by
  classical
  intro ρ
  let L := reindexAlgEquiv ℂ ℂ (cutEquiv s.val)
  let π := Unitary.conjStarAlgAut ℂ (Matrix κ κ ℂ) ⟨U, hU⟩
  have hπ (B : Matrix κ κ ℂ) : π B = U * B * Uᴴ := by
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
  have ht (B : Matrix κ κ ℂ) : (π B).trace = B.trace := by
    rw [Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]
  let Q (x : X) := (cutLift s.val a₀ (M x)).comap Uᴴ
    (by simpa only [← star_eq_conjTranspose] using Unitary.star_mem hU)
  have hQ (x : X) (a : A) : (Q x).effect a = π ((cutLift s.val a₀ (M x)).effect a) := by
    simp [Q, POVM.comap, hπ]
  have hcut (x : X) (a : A) :
      (cutLift s.val a₀ (M x)).effect a =
        L (fromBlocks ((M x).effect a) 0 0 ((POVM.const a₀).effect a)) :=
    congrArg L (POVM.directSum_effect ..)
  have hdens : spectralCutDensity s = (s.val.card : ℝ)⁻¹ • L (fromBlocks 1 0 0 0) := by
    rw [spectralCutDensity_eq_extend, extendCutMatrix_eq_reindex]
  have hL_trace (B : Matrix s.val s.val ℂ) : (L (fromBlocks B 0 0 0)).trace = B.trace := by
    change (∑ i, fromBlocks B 0 0 0 ((cutEquiv s.val).symm i) ((cutEquiv s.val).symm i)) = B.trace
    rw [Equiv.sum_comp (cutEquiv s.val).symm fun i => fromBlocks B 0 0 0 i i]
    simp [Fintype.sum_sum_type, Matrix.trace, diag_apply]
  refine ⟨Q, fun x a => ?_, fun x a => ?_, fun x y a b => ?_, fun x a P => ?_⟩
  · simp only [POVM.toMeasurement_effect, hQ, ← map_mul, hcut, fromBlocks_multiply,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      show (M x).effect a * (M x).effect a = (M x).effect a from hM x a]
    congr 2
    dsimp only [POVM.const]
    split_ifs <;> simp
  · change (Q x).effect a * ρ = ρ * (Q x).effect a
    simp only [hQ, ρ, ← hπ, ← map_mul, hdens, hcut, Matrix.mul_smul, Matrix.smul_mul,
      fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      Matrix.mul_one, Matrix.one_mul]
  · simp only [hQ, ρ, ← hπ, ← map_mul, ht, hdens, hcut, Matrix.mul_smul, fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
      Matrix.trace_smul, hL_trace, Complex.real_smul, Complex.re_ofReal_mul]
  · obtain ⟨P', hP'⟩ := (show Function.Surjective π from π.surjective) P
    have hE : (P' - (cutLift s.val a₀ (M x)).effect a) * spectralCutDensity s =
        (P' - extendCutMatrix s.val ((M x).effect a)) * spectralCutDensity s := by
      simp only [Matrix.sub_mul, hdens, hcut, extendCutMatrix_eq_reindex, Matrix.mul_smul, L,
        ← map_mul, fromBlocks_multiply, Matrix.mul_zero, add_zero, Matrix.mul_one]
    have hE' : spectralCutDensity s * (P' - (cutLift s.val a₀ (M x)).effect a) =
        spectralCutDensity s * (P' - extendCutMatrix s.val ((M x).effect a)) := by
      simp only [Matrix.mul_sub, hdens, hcut, extendCutMatrix_eq_reindex, Matrix.smul_mul, L,
        ← map_mul, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.one_mul]
    simp only [← hP', hQ, ρ, ← hπ, ← map_sub, ← map_mul, ht]
    rw [Matrix.mul_assoc, hE, Matrix.trace_mul_comm, Matrix.mul_assoc, hE', ← Matrix.mul_assoc]
    exact Matrix.trace_mul_cycle _ _ _

private theorem nonempty_answers_of_marginal (S : QuantumStrategy X X A A ι κ)
    (ν : PMF X) : Nonempty A :=
  not_isEmpty_iff.mp fun _ => by
    have x := ν.support_nonempty.choose
    simpa using S.sum_prob x x

/-- A projective strategy is close in average joint answer probabilities to a mixture of
synchronous projective strategies on spectral cuts of the second system. The common question
marginal determines the synchrony defect, and the bound is independent of the dimensions and
answer count. -/
private theorem exists_synchronous_cut_correlation_mixture [Fintype X]
    (S : QuantumStrategy X X A A ι κ) (ν : PMF X)
    (hP : ∀ x, (S.alice x).toMeasurement.IsProjective)
    (hR : ∀ x, (S.bob x).toMeasurement.IsProjective) :
    let δ := S.synchronyDefect ν
    ∃ (p : PMF Cuts) (T : (s : Cuts) → QuantumStrategy X X A A s.val s.val),
      (∀ s x, ((T s).alice x).toMeasurement.IsProjective) ∧
      (∀ s x, ((T s).bob x).toMeasurement.IsProjective) ∧
      (∀ s x a b, a ≠ b → (T s).prob x x a b = 0) ∧
      (∀ s x y a b, (T s).prob x y a b =
        (s.val.card : ℝ)⁻¹ *
          (((T s).alice x).effect a * ((T s).alice y).effect b).trace.re) ∧
      ∀ μ : PMF (X × X), μ.map Prod.fst = ν → μ.map Prod.snd = ν →
      (∑ q, (μ q).toReal * ∑ a, ∑ b,
        |S.prob q.1 q.2 a b - ∑ s, (p s).toReal * (T s).prob q.1 q.2 a b|) ≤
        2 * √(2 * δ) + 4 * √(18 * δ + 20 * √δ) := by
  classical
  intro δ
  obtain ⟨d, U, hU, hexists⟩ := S.exists_bob_projective_spectral_mixture
  obtain ⟨T, hTa, hTb, hsync, hprob, _, hw, hsum, hρ, herr⟩ := hexists ν
  let p : PMF Cuts := PMF.ofFintype (fun s => ENNReal.ofReal (spectralCutWeight d s)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => hw s), hsum, ENNReal.ofReal_one])
  have hp (s : Cuts) : (p s).toReal = spectralCutWeight d s := by
    simp only [p, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw s)]
  let a₀ := Classical.choice (nonempty_answers_of_marginal S ν)
  choose L hL hLc hLp hLe using fun s =>
    exists_lifted_cut_measurements s a₀ (T s).alice (hTa s) U hU
  refine ⟨p, T, hTa, hTb, hsync, hprob, fun μ hfst hsnd => ?_⟩
  have hSpectral := sum_abs_sequential_sub_mixture_le S.bob L
    (fun s => U * spectralCutDensity s * Uᴴ)
    (fun s => (spectralCutDensity_isDensityMatrix s).conj_unitary hU) p μ
    (hsnd.trans hfst.symm) hR hL hLc
  simp_rw [fun s x y a b => (hLp s x y a b).trans (hprob s x y a b).symm] at hSpectral
  simp only [hp, ← hρ, hfst] at hSpectral
  simp_rw [fun s x a => congrArg Complex.re (hLe s x a ((S.bob x).effect a))] at hSpectral
  have hSwitch := S.sum_abs_prob_sub_bob_sequential_le μ hP
  rw [hfst] at hSwitch
  refine le_trans ?_ (add_le_add hSwitch <| hSpectral.trans <|
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt herr) (by positivity : (0 : ℝ) ≤ 4))
  simp only [← sum_add_distrib, ← mul_add, hp]
  gcongr
  exact abs_sub_le _ _ _

end Cut

section Dilation

open scoped ComplexOrder

local notation "DilatedCuts" => {s : Finset (κ × A) // Finset.Nonempty s}

/-- Vidick's correlation approximation [Vidick2022, Corollary 3.3, arXiv v3, pp. 12–13].
For a finite tensor strategy and a fixed question marginal, one finite convex mixture of
projective synchronous correlations approximates its joint answer probabilities for every
coupling of the marginal with itself.
The approximation is dimension- and answer-independent. Naimark dilation preserves the
probabilities exactly, so the measurements of the original strategy may be arbitrary POVMs. -/
theorem exists_synchronous_correlation_mixture [Fintype X] [DecidableEq A]
    (S : QuantumStrategy X X A A ι κ) (ν : PMF X) :
    let δ := S.synchronyDefect ν
    ∃ (p : PMF DilatedCuts) (T : (s : DilatedCuts) → QuantumStrategy X X A A s.val s.val),
      (∀ s x, ((T s).alice x).toMeasurement.IsProjective) ∧
      (∀ s x, ((T s).bob x).toMeasurement.IsProjective) ∧
      (∀ s x a b, a ≠ b → (T s).prob x x a b = 0) ∧
      (∀ s x y a b, (T s).prob x y a b =
        (s.val.card : ℝ)⁻¹ *
          (((T s).alice x).effect a * ((T s).alice y).effect b).trace.re) ∧
      ∀ μ : PMF (X × X), μ.map Prod.fst = ν → μ.map Prod.snd = ν →
      (∑ q, (μ q).toReal * ∑ a, ∑ b,
        |S.prob q.1 q.2 a b - ∑ s, (p s).toReal * (T s).prob q.1 q.2 a b|) ≤
        2 * √(2 * δ) + 4 * √(18 * δ + 20 * √δ) := by
  classical
  let a₀ := Classical.choice (nonempty_answers_of_marginal S ν)
  have h := (S.dilate a₀ a₀).exists_synchronous_cut_correlation_mixture ν
    (S.isProjective_alice_dilate a₀ a₀) (S.isProjective_bob_dilate a₀ a₀)
  simpa only [synchronyDefect_eq_sum, prob_dilate] using h

end Dilation

end Cslib.PCP.QuantumStrategy
