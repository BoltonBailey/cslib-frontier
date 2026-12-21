/-
Copyright (c) 2026 Karn Seth, Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Davide Paglieri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
public import CslibFrontier.Foundations.Quantum.HadamardTransform
public import CslibFrontier.Foundations.Quantum.POVM.OutcomeVector
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockDiagonal
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefKernel
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropyDomination
import CslibFrontier.Foundations.Quantum.Naimark
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maassen–Uffink and Coles–Colbeck–Yu–Zwolak Mixed-State Entropic Uncertainty Relations

This file formalizes mixed-state entropic uncertainty relations for general POVMs, rank-1 POVMs,
unitary orthonormal bases, mutually unbiased bases (MUBs), and the `n`-qubit Hadamard transform
[MaassenUffink1988], [ColesColbeckYuZwolak2012] via orthogonal-projector pinching and Kraus data
processing of quantum relative entropy.

## Main results

* **Orthogonal-projector pinching**:
  `ProjectorFamily` and the pinching channel `pinch`; support domination `supportLE_pinch`; the
  exact pinching relative-entropy identity `relativeEntropyReal_pinch`
  (`D(σ ‖ P(σ)) = (S(P(σ)) - S(σ)) * log 2`); and monotonicity of von Neumann entropy under
  pinching (`vonNeumannEntropy_le_vonNeumannEntropy_pinch`).
* **General-POVM CCYZ master inequality** [ColesColbeckYuZwolak2012]:
  via Naimark isometric dilation (`POVM.naimarkIsometry`), ancilla pinching, and Kraus relative
  entropy data processing (`relativeEntropy_kraus_le`, `relativeEntropy_le_add_log_of_le_smul`),
  defines the post-measurement classical-quantum state (`POVM.postMeasurementState`,
  `POVM.postMeasurementState_apply`, `POVM.isDensityMatrix_postMeasurementState`) and proves
  `entropicUncertainty_povm_postMeasurement`:
  `-log₂(∑ x, p x * c x) + S(ρ) ≤ S(B(ρ)) + H(N(ρ))` for arbitrary POVMs `M, N` whenever
  `√(M x) * N y * √(M x) ≤ c x • 1`.
* **Rank-1 POVMs, unitary bases, general-POVM concavity, and counterexample**
  [MaassenUffink1988], [ColesColbeckYuZwolak2012]:
  * `POVM.IsRankOne`, `ccyz_rankOne`, and `maassenUffink_rankOne`:
    `-log₂(∑ x, p x * c x) + S(ρ) ≤ H(M(ρ)) + H(N(ρ))` for every rank-1 POVM `M` and arbitrary
    POVM `N`.
  * Unitary-basis CCYZ and Maassen–Uffink (`ccyz_unitary_basis`, `maassenUffink_ccyz`,
    `maassenUffink_ccyz_sup`, `maassenUffink`):
    `-2 * log₂ c + S(ρ) ≤ H_U(ρ) + H_V(ρ)` and `-2 * log₂ c ≤ H_U(ρ) + H_V(ρ)`.
  * General (possibly higher-rank) POVMs via pure-state rank-1 reduction and concavity of Shannon
    entropy (`entropicUncertainty_general_povm_pure`, `entropicUncertainty_general_povm`),
    together with `exists_higherRank_povm_violates_ccyz` showing `+ S(ρ)` fails for higher-rank
    POVMs.
* **Mutually unbiased bases, `hadamardN n`, and exact BB84 tightness**:
  `IsMutuallyUnbiased`, `entropicUncertainty_mub` (`log₂ |ι| + S(ρ) ≤ H_U(ρ) + H_V(ρ)`),
  `entropicUncertainty_hadamardN` (`n + S(ρ) ≤ H_Z(ρ) + H_X(ρ)`), and exact equality on
  computational basis states `ket z`, Hadamard basis states `hadamardN n *ᵥ ket z`, and the
  maximally mixed state `2⁻ⁿ • 1`.

## References

* [H. Maassen, J. B. M. Uffink, *Generalized Entropic Uncertainty Relations*][MaassenUffink1988].
* [P. J. Coles, R. Colbeck, L. Yu, M. Zwolak, *Uncertainty Relations from Simple Entropic
  Properties*][ColesColbeckYuZwolak2012].
-/

public section

open Cslib.ForMathlib.Matrix (mulVec_sum_smul_eq_zero_iff)

namespace Cslib.Quantum

open Matrix
open scoped MatrixOrder ComplexOrder

/-! ### Private Matrix, Trace, and Entropy Helpers -/

private theorem trace_mul_re_le_of_le {ι : Type*} [Fintype ι]
    {A B R : Matrix ι ι ℂ} (hAB : A ≤ B) (hR : R.PosSemidef) :
    (A * R).trace.re ≤ (B * R).trace.re := by
  have hnn : 0 ≤ ((B - A) * R).trace.re :=
    (Complex.nonneg_iff.mp ((Matrix.le_iff.mp hAB).trace_mul_nonneg hR)).1
  rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at hnn
  linarith

private theorem diagonal_real_le_diagonal_real {α : Type*} [DecidableEq α]
    {p q : α → ℝ} (h : ∀ a, p a ≤ q a) :
    (Matrix.diagonal fun a => (p a : ℂ)) ≤ Matrix.diagonal fun a => (q a : ℂ) := by
  rw [Matrix.le_iff, show (Matrix.diagonal fun a => (q a : ℂ)) -
      (Matrix.diagonal fun a => (p a : ℂ)) =
      Matrix.diagonal fun a => ((q a - p a : ℝ) : ℂ) by
    ext i j
    by_cases hij : i = j <;> simp [hij]]
  exact Matrix.PosSemidef.diagonal fun a =>
    show (0 : ℂ) ≤ ((q a - p a : ℝ) : ℂ) from Complex.zero_le_real.mpr (sub_nonneg.mpr (h a))

private theorem relativeEntropyReal_diagonal_real {α : Type*} [Fintype α] [DecidableEq α]
    (p q : α → ℝ) :
    relativeEntropyReal (Matrix.diagonal fun a => (p a : ℂ))
        (Matrix.diagonal fun a => (q a : ℂ)) =
      ∑ a, p a * (Real.log (p a) - Real.log (q a)) := by
  have hcfc (r : α → ℝ) : cfc Real.log (Matrix.diagonal fun a => (r a : ℂ)) =
      Matrix.diagonal fun a => (Real.log (r a) : ℂ) := by
    simpa only [RCLike.ofReal_eq_complex_ofReal] using
      Cslib.ForMathlib.Matrix.cfc_diagonal_real (𝕜 := ℂ) Real.log r
  rw [relativeEntropyReal, hcfc p, hcfc q,
    Matrix.mul_sub, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
    Matrix.trace_sub, Matrix.trace_diagonal, Matrix.trace_diagonal,
    Complex.sub_re, Complex.re_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [← Complex.ofReal_mul, Complex.ofReal_re, mul_sub]

private theorem supportLE_diagonal_real_of_pos {α : Type*} [Fintype α] [DecidableEq α]
    (p q : α → ℝ) (hq : ∀ a, 0 < q a) :
    SupportLE (Matrix.diagonal fun a => (p a : ℂ)) (Matrix.diagonal fun a => (q a : ℂ)) := by
  intro v hv
  funext a
  have ha := congrFun hv a
  simp only [Matrix.mulVec_diagonal, Pi.zero_apply, mul_eq_zero,
    Complex.ofReal_eq_zero, (hq a).ne', false_or] at ha
  simp [Matrix.mulVec_diagonal, ha]

private theorem vonNeumannEntropy_blockDiagonal {ι X : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype X] [DecidableEq X] (A : X → Matrix ι ι ℂ) (hA : ∀ x, (A x).IsHermitian) :
    vonNeumannEntropy (Matrix.blockDiagonal A) = ∑ x, vonNeumannEntropy (A x) := by
  unfold vonNeumannEntropy
  rw [Cslib.ForMathlib.Matrix.cfc_blockDiagonal Real.log A hA, ← Matrix.blockDiagonal_mul,
    Matrix.trace_blockDiagonal, Complex.re_sum, ← Finset.sum_neg_distrib, Finset.sum_div]

private theorem exists_unit_smul_eq {ι : Type*} [Fintype ι]
    {v : EuclideanSpace ℂ ι} (hv : v ≠ 0) :
    ∃ u : EuclideanSpace ℂ ι, ‖u‖ = 1 ∧ v = ‖v‖ • u := by
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  exact ⟨(‖v‖⁻¹ : ℝ) • v,
    by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne'],
    by rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]⟩

private theorem vonNeumannEntropy_pureState_general {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℂ ι) :
    vonNeumannEntropy (pureState v) = Real.negMulLog (‖v‖ ^ 2) / Real.log 2 := by
  by_cases hv : v = 0
  · subst hv
    simp [pureState_zero]
  · obtain ⟨u, hu, hv_eq⟩ := exists_unit_smul_eq hv
    conv_lhs => rw [hv_eq, pureState_real_smul]
    exact vonNeumannEntropy_smul_pureState (‖v‖ ^ 2) hu

private theorem entropy_measureDensity_eq {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (M : POVM A ι) (ρ : Matrix ι ι ℂ) (hρ : IsDensityMatrix ρ) :
    Cslib.Probability.PMF.entropy (M.measureDensity ρ hρ) =
      (∑ a, Real.negMulLog (M.densityProb ρ a)) / Real.log 2 := by
  rw [Cslib.Probability.PMF.entropy_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [POVM.measureDensity_apply, ENNReal.toReal_ofReal (M.densityProb_nonneg hρ.posSemidef a)]

/-! ### Section 1: Orthogonal-Projector Pinching Channel and Pinching Identity -/

/-- A finite complete family of pairwise orthogonal Hermitian projectors on `Matrix ι ι ℂ`. -/
structure ProjectorFamily (A ι : Type*) [Fintype A] [Fintype ι] [DecidableEq ι] where
  /-- The projector corresponding to outcome `a`. -/
  proj : A → Matrix ι ι ℂ
  /-- Each projector is Hermitian. -/
  isHermitian : ∀ a, (proj a).IsHermitian
  /-- Each projector is idempotent. -/
  mul_self : ∀ a, proj a * proj a = proj a
  /-- Distinct projectors are mutually orthogonal. -/
  mul_of_ne : ∀ {a b}, a ≠ b → proj a * proj b = 0
  /-- The projectors resolve the identity. -/
  sum_proj : ∑ a, proj a = 1

/-- The pinching channel `σ ↦ ∑ a, P a * σ * P a` associated with an orthogonal projector family. -/
@[expose] noncomputable def pinch {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (P : ProjectorFamily A ι) (σ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ a, P.proj a * σ * P.proj a

/-- Pinching preserves positive semidefiniteness. -/
theorem pinch_posSemidef {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (P : ProjectorFamily A ι) {σ : Matrix ι ι ℂ} (hσ : σ.PosSemidef) :
    (pinch P σ).PosSemidef := by
  refine Matrix.posSemidef_sum Finset.univ fun a _ => ?_
  have h := hσ.conjTranspose_mul_mul_same (P.proj a)
  rw [(P.isHermitian a).eq] at h
  exact h

/-- Pinching preserves trace. -/
theorem pinch_trace {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (P : ProjectorFamily A ι) (σ : Matrix ι ι ℂ) :
    (pinch P σ).trace = σ.trace := by
  unfold pinch
  rw [Matrix.trace_sum]
  have hterm : ∀ a, (P.proj a * σ * P.proj a).trace = (P.proj a * σ).trace := by
    intro a
    rw [Matrix.trace_mul_cycle, P.mul_self a]
  simp only [hterm, ← Matrix.trace_sum, ← Finset.sum_mul, P.sum_proj, Matrix.one_mul]

/-- Pinching maps density matrices to density matrices. -/
theorem isDensityMatrix_pinch {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (P : ProjectorFamily A ι) {σ : Matrix ι ι ℂ} (hσ : IsDensityMatrix σ) :
    IsDensityMatrix (pinch P σ) :=
  ⟨pinch_posSemidef P hσ.posSemidef, by rw [pinch_trace, hσ.trace_eq_one]⟩

/-- The support of any positive semidefinite matrix `σ` is contained in that of `pinch P σ`. -/
theorem supportLE_pinch {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (P : ProjectorFamily A ι) {σ : Matrix ι ι ℂ} (hσ : σ.PosSemidef) :
    SupportLE σ (pinch P σ) := by
  intro v hv
  have hpsd (a : A) : (P.proj a * σ * P.proj a).PosSemidef := by
    simpa only [(P.isHermitian a).eq] using hσ.conjTranspose_mul_mul_same (P.proj a)
  have hv' : (∑ a : A, (1 : ℝ) • (P.proj a * σ * P.proj a)) *ᵥ v = 0 := by
    simpa only [pinch, one_smul] using hv
  have hterm := (mulVec_sum_smul_eq_zero_iff Finset.univ (fun _ : A => (1 : ℝ))
    (fun a => P.proj a * σ * P.proj a) (fun _ _ => zero_le_one) (fun a _ => hpsd a) v).mp hv'
  have hzero (a : A) : σ *ᵥ (P.proj a *ᵥ v) = 0 := by
    apply hσ.dotProduct_mulVec_zero_iff.mp
    have ha := congrArg (star v ⬝ᵥ ·) (hterm a (Finset.mem_univ a) one_ne_zero)
    rw [dotProduct_zero, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec] at ha
    rwa [Matrix.star_mulVec, (P.isHermitian a).eq]
  calc σ *ᵥ v = σ *ᵥ ((∑ a : A, P.proj a) *ᵥ v) := by rw [P.sum_proj, Matrix.one_mulVec]
    _ = ∑ a : A, σ *ᵥ (P.proj a *ᵥ v) := by rw [Matrix.sum_mulVec, Matrix.mulVec_sum]
    _ = 0 := Finset.sum_eq_zero fun a _ => hzero a

/-- The pinched state `pinch P σ` commutes with every projector `P.proj a`. -/
theorem commute_pinch {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (P : ProjectorFamily A ι) (σ : Matrix ι ι ℂ) (a : A) :
    Commute (pinch P σ) (P.proj a) := by
  unfold Commute SemiconjBy pinch
  rw [Finset.sum_mul, Finset.mul_sum,
    Finset.sum_eq_single a
      (fun b _ hb => by rw [Matrix.mul_assoc (P.proj b * σ), P.mul_of_ne hb, Matrix.mul_zero])
      (by simp),
    Finset.sum_eq_single a
      (fun b _ hb => by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, P.mul_of_ne hb.symm, Matrix.zero_mul,
          Matrix.zero_mul])
      (by simp),
    Matrix.mul_assoc (P.proj a * σ), P.mul_self a, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    P.mul_self a]

/-- For any real function `f`, `tr(σ * f(pinch P σ)) = tr(pinch P σ * f(pinch P σ))`. -/
theorem trace_mul_cfc_pinch {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (P : ProjectorFamily A ι) (σ : Matrix ι ι ℂ) (f : ℝ → ℝ) :
    (σ * cfc f (pinch P σ)).trace = (pinch P σ * cfc f (pinch P σ)).trace := by
  symm
  conv_lhs =>
    arg 1
    arg 1
    unfold pinch
  rw [Finset.sum_mul, Matrix.trace_sum]
  have hterm : ∀ a : A,
      (P.proj a * σ * P.proj a * cfc f (pinch P σ)).trace =
        (P.proj a * (σ * cfc f (pinch P σ))).trace := by
    intro a
    rw [Matrix.mul_assoc (P.proj a * σ), ((commute_pinch P σ a).cfc_real f).symm.eq,
      ← Matrix.mul_assoc, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      P.mul_self a, Matrix.mul_assoc]
  simp only [hterm, ← Matrix.trace_sum, ← Finset.sum_mul, P.sum_proj, Matrix.one_mul]

/-- Exact pinching relative-entropy identity [ColesColbeckYuZwolak2012]:
`D(σ ‖ pinch P σ) = (S(pinch P σ) - S(σ)) * log 2`. -/
theorem relativeEntropyReal_pinch {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (P : ProjectorFamily A ι) (σ : Matrix ι ι ℂ) :
    relativeEntropyReal σ (pinch P σ) =
      (vonNeumannEntropy (pinch P σ) - vonNeumannEntropy σ) * Real.log 2 := by
  unfold relativeEntropyReal vonNeumannEntropy
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, trace_mul_cfc_pinch P σ Real.log]
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hlog2]
  ring

/-- Pinching never decreases von Neumann entropy: `S(σ) ≤ S(pinch P σ)`. -/
theorem vonNeumannEntropy_le_vonNeumannEntropy_pinch {A ι : Type*} [Fintype A] [Fintype ι]
    [DecidableEq ι] (P : ProjectorFamily A ι) {σ : Matrix ι ι ℂ} (hσ : IsDensityMatrix σ) :
    vonNeumannEntropy σ ≤ vonNeumannEntropy (pinch P σ) := by
  have hnn := relativeEntropyReal_nonneg hσ (isDensityMatrix_pinch P hσ)
    (supportLE_pinch P hσ.posSemidef)
  rw [relativeEntropyReal_pinch] at hnn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

/-! ### Section 2: General-POVM CCYZ Master Inequality via Naimark Pinching -/

private def ancillaProjectorFamily (ι A : Type*) [Fintype ι] [DecidableEq ι] [Fintype A]
    [DecidableEq A] : ProjectorFamily A (ι × A) where
  proj a := ancillaProj (ι := ι) a
  isHermitian a := isHermitian_ancillaProj a
  mul_self a := ancillaProj_mul_self a
  mul_of_ne {a b} hab := by
    rw [ancillaProj, ancillaProj, ← Matrix.mul_kronecker_mul]
    have h0 : Matrix.single a a (1 : ℂ) * Matrix.single b b (1 : ℂ) = 0 := by
      ext x y
      simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases h1 : a = j
      · subst h1
        simp [hab.symm]
      · simp [h1]
    ext ⟨i, x⟩ ⟨j, y⟩
    simp [h0, Matrix.kroneckerMap_apply]
  sum_proj := sum_ancillaProj

/-- The post-measurement classical-quantum block-diagonal state for a POVM `M` on state `ρ`. -/
noncomputable def POVM.postMeasurementState {A ι : Type*} [Fintype A] [DecidableEq A]
    [Fintype ι] [DecidableEq ι] (M : POVM A ι) (ρ : Matrix ι ι ℂ) :
    Matrix (ι × A) (ι × A) ℂ :=
  Matrix.blockDiagonal fun x => M.sqrtEffect x * ρ * M.sqrtEffect x

/-- Entrywise evaluation of `M.postMeasurementState ρ`: diagonal blocks hold
`√(M x) * ρ * √(M x)` and off-diagonal blocks vanish. -/
theorem POVM.postMeasurementState_apply {A ι : Type*} [Fintype A] [DecidableEq A]
    [Fintype ι] [DecidableEq ι] (M : POVM A ι) (ρ : Matrix ι ι ℂ) (i j : ι) (x y : A) :
    M.postMeasurementState ρ (i, x) (j, y) =
      if x = y then (M.sqrtEffect x * ρ * M.sqrtEffect x) i j else 0 := by
  simp only [POVM.postMeasurementState, Matrix.blockDiagonal_apply]

private theorem ancillaProj_mul_naimarkIsometry {A ι : Type*} [Fintype A] [DecidableEq A]
    [Fintype ι] [DecidableEq ι] (M : POVM A ι) (a : A) :
    ancillaProj a * M.naimarkIsometry =
      Matrix.of fun p j => if p.2 = a then M.sqrtEffect a p.1 j else 0 := by
  ext ⟨i, c⟩ j
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply]
  by_cases hc : c = a
  · subst hc
    simp [ancillaProj, Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.one_apply,
      POVM.naimarkIsometry]
  · simp [ancillaProj, Matrix.kroneckerMap_apply, hc, Ne.symm hc]

private theorem pinch_ancilla_naimark {A ι : Type*} [Fintype A] [DecidableEq A]
    [Fintype ι] [DecidableEq ι] (M : POVM A ι) (ρ : Matrix ι ι ℂ) :
    pinch (ancillaProjectorFamily ι A) (M.naimarkIsometry * ρ * M.naimarkIsometryᴴ) =
      M.postMeasurementState ρ := by
  have hterm (a : A) (i j : ι) (x y : A) :
      (ancillaProj (ι := ι) a * (M.naimarkIsometry * ρ * M.naimarkIsometryᴴ) *
        ancillaProj (ι := ι) a) (i, x) (j, y) =
      if x = a ∧ y = a then (M.sqrtEffect a * ρ * M.sqrtEffect a) i j else 0 := by
    have heq : ancillaProj (ι := ι) a * (M.naimarkIsometry * ρ * M.naimarkIsometryᴴ) *
        ancillaProj (ι := ι) a =
        (ancillaProj (ι := ι) a * M.naimarkIsometry) * ρ *
          (ancillaProj (ι := ι) a * M.naimarkIsometry)ᴴ := by
      rw [Matrix.conjTranspose_mul, (isHermitian_ancillaProj a).eq]
      simp only [Matrix.mul_assoc]
    rw [heq, ancillaProj_mul_naimarkIsometry]
    by_cases hx : x = a <;> by_cases hy : y = a
    · subst hx hy
      simp only [and_self, ↓reduceIte, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply]
      refine Finset.sum_congr rfl fun k _ => congrArg _ ?_
      rw [← Matrix.conjTranspose_apply, M.conjTranspose_sqrtEffect]
    · simp [hx, hy, Matrix.mul_apply]
    · simp [hx, hy, Matrix.mul_apply]
    · simp [hx, hy, Matrix.mul_apply]
  ext ⟨i, x⟩ ⟨j, y⟩
  rw [pinch, Matrix.sum_apply, POVM.postMeasurementState_apply]
  simp only [ancillaProjectorFamily, hterm]
  by_cases hxy : x = y
  · subst hxy
    simp
  · simp only [hxy, ↓reduceIte]
    exact Finset.sum_eq_zero fun a _ => ite_eq_right fun ⟨hx, hy⟩ => hxy (hx.trans hy.symm)

/-- The post-measurement classical-quantum state `M.postMeasurementState ρ` of a density matrix
`ρ` is itself a density matrix. -/
theorem POVM.isDensityMatrix_postMeasurementState {A ι : Type*} [Fintype A] [DecidableEq A]
    [Fintype ι] [DecidableEq ι] (M : POVM A ι) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (M.postMeasurementState ρ) := by
  rw [← pinch_ancilla_naimark M ρ]
  exact isDensityMatrix_pinch (ancillaProjectorFamily ι A)
    (hρ.conj_isometry M.conjTranspose_naimarkIsometry_mul)

private noncomputable def ccyzKraus {A B ι : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [Fintype ι] [DecidableEq ι] [DecidableEq B] (M : POVM A ι) (N : POVM B ι) :
    (B × ι) ⊕ (ι × A) → Matrix (Option B) (ι × A) ℂ
  | Sum.inl p => Matrix.single (some p.1) p.2 (1 : ℂ) * (N.sqrtEffect p.1 * M.naimarkIsometryᴴ)
  | Sum.inr q => Matrix.single none q (1 : ℂ) * (1 - M.naimarkIsometry * M.naimarkIsometryᴴ)

private theorem ccyzKraus_sum_conjTranspose_mul {A B ι : Type*} [Fintype A] [Fintype B]
    [Fintype ι] [DecidableEq ι] [DecidableEq B] [DecidableEq A] (M : POVM A ι) (N : POVM B ι) :
    ∑ k : (B × ι) ⊕ (ι × A), (ccyzKraus M N k)ᴴ * ccyzKraus M N k = 1 := by
  let V := M.naimarkIsometry
  let Q := (1 : Matrix (ι × A) (ι × A) ℂ) - V * Vᴴ
  have hQ_herm : Qᴴ = Q := by
    simp [Q, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
  have hQ_idem : Q * Q = Q := by
    have hVV : (V * Vᴴ) * (V * Vᴴ) = V * Vᴴ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, M.conjTranspose_naimarkIsometry_mul,
        Matrix.one_mul]
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hVV, sub_self,
      sub_zero]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp_rw [ccyzKraus, sum_conjTranspose_single_mul_self]
  have hinl : ∑ y : B, (N.sqrtEffect y * Vᴴ)ᴴ * (N.sqrtEffect y * Vᴴ) = V * Vᴴ := by
    have hterm (y : B) : (N.sqrtEffect y * Vᴴ)ᴴ * (N.sqrtEffect y * Vᴴ) = V * N.effect y * Vᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, N.conjTranspose_sqrtEffect,
        Matrix.mul_assoc, ← Matrix.mul_assoc (N.sqrtEffect y), N.sqrtEffect_mul_self,
        ← Matrix.mul_assoc]
    simp_rw [hterm]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, N.sum_effect, Matrix.mul_one]
  rw [hinl, hQ_herm, hQ_idem, add_sub_cancel]

private theorem ccyzKraus_apply {A B ι : Type*} [Fintype A] [Fintype B] [Fintype ι]
    [DecidableEq ι] [DecidableEq B] [DecidableEq A] (M : POVM A ι) (N : POVM B ι)
    {X : Matrix (ι × A) (ι × A) ℂ} (hX : X.PosSemidef) :
    ∑ k : (B × ι) ⊕ (ι × A), ccyzKraus M N k * X * (ccyzKraus M N k)ᴴ =
      Matrix.diagonal fun o : Option B =>
        ((Option.elim o
          (((1 - M.naimarkIsometry * M.naimarkIsometryᴴ) * X *
            (1 - M.naimarkIsometry * M.naimarkIsometryᴴ)).trace.re)
          (fun y => (N.effect y * (M.naimarkIsometryᴴ * X * M.naimarkIsometry)).trace.re) : ℝ) :
            ℂ) := by
  let V := M.naimarkIsometry
  let Q := (1 : Matrix (ι × A) (ι × A) ℂ) - V * Vᴴ
  have hQ_herm : Qᴴ = Q := by simp [Q, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
  let d (o : Option B) : ℂ :=
    ((Option.elim o ((Q * X * Q).trace.re)
      (fun y => (N.effect y * (Vᴴ * X * V)).trace.re) : ℝ) : ℂ)
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp_rw [ccyzKraus, sum_single_mul_conj_eq_single_trace]
  change (∑ y : B, Matrix.single (some y) (some y) _) + Matrix.single none none _ =
    Matrix.diagonal d
  rw [← Matrix.sum_single_eq_diagonal d, Fintype.sum_option, add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine congrArg (Matrix.single (none : Option B) none) ?_
    change (Q * X * Qᴴ).trace = ((Q * X * Q).trace.re : ℂ)
    have hQXQ : (Q * X * Q).PosSemidef := by
      simpa only [hQ_herm] using hX.conjTranspose_mul_mul_same Q
    rw [hQ_herm]
    exact hQXQ.isHermitian.ofReal_re_trace.symm
  · refine Finset.sum_congr rfl fun y _ => congrArg (Matrix.single (some y) (some y)) ?_
    have htr : ((N.sqrtEffect y * Vᴴ) * X * (N.sqrtEffect y * Vᴴ)ᴴ).trace =
        (N.effect y * (Vᴴ * X * V)).trace := by
      calc ((N.sqrtEffect y * Vᴴ) * X * (N.sqrtEffect y * Vᴴ)ᴴ).trace
          = (N.sqrtEffect y * (Vᴴ * X * V) * N.sqrtEffect y).trace := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              N.conjTranspose_sqrtEffect]
            simp only [Matrix.mul_assoc]
        _ = (N.effect y * (Vᴴ * X * V)).trace := by
            rw [Matrix.trace_mul_cycle, N.sqrtEffect_mul_self]
    exact htr.trans (Cslib.ForMathlib.Matrix.IsHermitian.ofReal_re_trace_mul
      (N.posSemidef y).isHermitian (hX.conjTranspose_mul_mul_same V).isHermitian).symm

private theorem conj_naimark_postMeasurement {A ι : Type*} [Fintype A] [DecidableEq A]
    [Fintype ι] [DecidableEq ι] (M : POVM A ι) (ρ : Matrix ι ι ℂ) :
    M.naimarkIsometryᴴ * M.postMeasurementState ρ * M.naimarkIsometry =
      ∑ x : A, M.sqrtEffect x * (M.sqrtEffect x * ρ * M.sqrtEffect x) * M.sqrtEffect x := by
  rw [← pinch_ancilla_naimark M ρ, pinch, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only [ancillaProjectorFamily]
  have h : M.naimarkIsometryᴴ *
      (ancillaProj x * (M.naimarkIsometry * ρ * M.naimarkIsometryᴴ) * ancillaProj x) *
      M.naimarkIsometry =
      (M.naimarkIsometryᴴ * ancillaProj x * M.naimarkIsometry) * ρ *
        (M.naimarkIsometryᴴ * ancillaProj x * M.naimarkIsometry) := by
    simp only [Matrix.mul_assoc]
  rw [h, M.naimarkIsometry_compress x, ← M.sqrtEffect_mul_self x]
  simp only [Matrix.mul_assoc]

private theorem trace_effect_postMeasurement_le {A B ι : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [Fintype ι] [DecidableEq ι] (M : POVM A ι) (N : POVM B ι)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) {c : A → ℝ}
    (hc : ∀ x y, M.sqrtEffect x * N.effect y * M.sqrtEffect x ≤ c x • (1 : Matrix ι ι ℂ))
    (y : B) :
    (N.effect y * (M.naimarkIsometryᴴ * M.postMeasurementState ρ * M.naimarkIsometry)).trace.re ≤
      ∑ x : A, M.densityProb ρ x * c x := by
  rw [conj_naimark_postMeasurement, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have hcyc :
      (N.effect y * (M.sqrtEffect x * (M.sqrtEffect x * ρ * M.sqrtEffect x) *
        M.sqrtEffect x)).trace =
      ((M.sqrtEffect x * N.effect y * M.sqrtEffect x) *
        (M.sqrtEffect x * ρ * M.sqrtEffect x)).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  have hRx : (M.sqrtEffect x * ρ * M.sqrtEffect x).PosSemidef := by
    simpa only [M.conjTranspose_sqrtEffect x] using hρ.conjTranspose_mul_mul_same (M.sqrtEffect x)
  rw [hcyc]
  refine (trace_mul_re_le_of_le (hc x y) hRx).trans_eq ?_
  rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul,
    Matrix.trace_mul_cycle, M.sqrtEffect_mul_self x, mul_comm]
  rfl

private theorem povm_nonempty_outcome {B ι : Type*} [Fintype B] [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (N : POVM B ι) : Nonempty B := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h0 : (1 : Matrix ι ι ℂ) = 0 := by
    rw [← N.sum_effect, Finset.univ_eq_empty, Finset.sum_empty]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h1 := congrFun (congrFun h0 i₀) i₀
  simp only [Matrix.one_apply_eq, Matrix.zero_apply, one_ne_zero] at h1

private theorem avgOverlap_pos_of_bound {A B ι : Type*} [Fintype A] [Fintype B] [Fintype ι]
    [DecidableEq ι] (M : POVM A ι) (N : POVM B ι) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    {c : A → ℝ}
    (hc : ∀ x y, M.sqrtEffect x * N.effect y * M.sqrtEffect x ≤ c x • (1 : Matrix ι ι ℂ)) :
    0 < ∑ x : A, M.densityProb ρ x * c x := by
  have : Nonempty ι := nonempty_of_isDensityMatrix hρ
  have : Nonempty B := povm_nonempty_outcome N
  have hc_nn : ∀ x : A, 0 ≤ c x := by
    intro x
    obtain ⟨y₀⟩ := ‹Nonempty B›
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hpsd : (M.sqrtEffect x * N.effect y₀ * M.sqrtEffect x).PosSemidef := by
      have h := (N.posSemidef y₀).conjTranspose_mul_mul_same (M.sqrtEffect x)
      rw [M.conjTranspose_sqrtEffect x] at h
      exact h
    have h0le : (0 : Matrix ι ι ℂ) ≤ c x • (1 : Matrix ι ι ℂ) :=
      le_trans (Matrix.le_iff.mpr (by simpa only [sub_zero] using hpsd)) (hc x y₀)
    have hdiag := (Matrix.le_iff.mp h0le).diag_nonneg (i := i₀)
    simp only [sub_zero, Matrix.smul_apply, Matrix.one_apply_eq, Complex.real_smul, mul_one,
      Complex.nonneg_iff, Complex.ofReal_re] at hdiag
    exact hdiag.left
  have hex : ∃ x₀ : A, 0 < M.densityProb ρ x₀ := by
    by_contra hall
    push Not at hall
    have hsum_p : ∑ x : A, M.densityProb ρ x = 1 := by
      rw [M.sum_densityProb, hρ.trace_eq_one, Complex.one_re]
    have h0 : ∑ x : A, M.densityProb ρ x = 0 :=
      Finset.sum_eq_zero fun x _ => le_antisymm (hall x) (M.densityProb_nonneg hρ.posSemidef x)
    linarith
  obtain ⟨x₀, hx₀⟩ := hex
  have hMle : M.effect x₀ ≤ ((Fintype.card B : ℝ) * c x₀) • (1 : Matrix ι ι ℂ) := by
    have hsum_le : ∑ y : B, M.sqrtEffect x₀ * N.effect y * M.sqrtEffect x₀ ≤
        ∑ _y : B, c x₀ • (1 : Matrix ι ι ℂ) := by
      rw [Matrix.le_iff, ← Finset.sum_sub_distrib]
      exact Matrix.posSemidef_sum Finset.univ fun y _ => Matrix.le_iff.mp (hc x₀ y)
    have hlhs : ∑ y : B, M.sqrtEffect x₀ * N.effect y * M.sqrtEffect x₀ = M.effect x₀ := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, N.sum_effect, Matrix.mul_one, M.sqrtEffect_mul_self]
    have hrhs : ∑ _y : B, c x₀ • (1 : Matrix ι ι ℂ) =
        ((Fintype.card B : ℝ) * c x₀) • (1 : Matrix ι ι ℂ) := by
      rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    rwa [hlhs, hrhs] at hsum_le
  have hp_le : M.densityProb ρ x₀ ≤ (Fintype.card B : ℝ) * c x₀ := by
    have htr := trace_mul_re_le_of_le hMle hρ.posSemidef
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, hρ.trace_eq_one, Complex.real_smul,
      mul_one, Complex.ofReal_re] at htr
    exact htr
  have hBpos : (0 : ℝ) < (Fintype.card B : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcx₀ : 0 < c x₀ := by nlinarith
  calc 0 < M.densityProb ρ x₀ * c x₀ := mul_pos hx₀ hcx₀
    _ ≤ ∑ x : A, M.densityProb ρ x * c x :=
      Finset.single_le_sum (fun x _ => mul_nonneg (M.densityProb_nonneg hρ.posSemidef x) (hc_nn x))
        (Finset.mem_univ x₀)

private theorem ccyzKraus_apply_naimark {A B ι : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype ι] [DecidableEq ι] (M : POVM A ι) (N : POVM B ι)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    ∑ k, ccyzKraus M N k * (M.naimarkIsometry * ρ * M.naimarkIsometryᴴ) * (ccyzKraus M N k)ᴴ =
      Matrix.diagonal fun o : Option B =>
        ((Option.elim o (0 : ℝ) (fun y => N.densityProb ρ y) : ℝ) : ℂ) := by
  let V := M.naimarkIsometry
  have hV : Vᴴ * V = 1 := M.conjTranspose_naimarkIsometry_mul
  rw [ccyzKraus_apply M N (hρ.mul_mul_conjTranspose_same V)]
  congr 1
  funext o
  cases o with
  | none =>
    have hQσ : (1 - V * Vᴴ) * (V * ρ * Vᴴ) = 0 := by
      simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul, sub_self]
    rw [hQσ, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]
    rfl
  | some y =>
    have hVσV : Vᴴ * (V * ρ * Vᴴ) * V = ρ := by
      simp only [← Matrix.mul_assoc, hV, Matrix.one_mul]
      rw [Matrix.mul_assoc, hV, Matrix.mul_one]
    rw [hVσV]
    rfl

private theorem ccyz_diagonal_le_smul {A B ι : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype ι] [DecidableEq ι] (M : POVM A ι) (N : POVM B ι)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) {c : A → ℝ}
    (hc : ∀ x y, M.sqrtEffect x * N.effect y * M.sqrtEffect x ≤ c x • (1 : Matrix ι ι ℂ))
    (hCpos : 0 < ∑ x, M.densityProb ρ x * c x) :
    let V := M.naimarkIsometry
    let Bmat := M.postMeasurementState ρ
    let Cavg := ∑ x, M.densityProb ρ x * c x
    let rNone := ((1 - V * Vᴴ) * Bmat * (1 - V * Vᴴ)).trace.re
    (Matrix.diagonal fun o : Option B =>
        ((Option.elim o rNone (fun y => (N.effect y * (Vᴴ * Bmat * V)).trace.re) : ℝ) : ℂ)) ≤
      Cavg • Matrix.diagonal fun o : Option B =>
        ((Option.elim o (max (1 : ℝ) (rNone / Cavg)) (fun _ => (1 : ℝ)) : ℝ) : ℂ) := by
  intro V Bmat Cavg rNone
  have hsmul : Cavg • Matrix.diagonal (fun o : Option B =>
        ((Option.elim o (max (1 : ℝ) (rNone / Cavg)) (fun _ => (1 : ℝ)) : ℝ) : ℂ)) =
      Matrix.diagonal fun o : Option B =>
        ((Cavg * Option.elim o (max (1 : ℝ) (rNone / Cavg)) (fun _ => (1 : ℝ)) : ℝ) : ℂ) := by
    rw [← Matrix.diagonal_smul]
    congr 1
    funext o
    simp [Complex.real_smul]
  rw [hsmul]
  refine diagonal_real_le_diagonal_real fun o => ?_
  cases o with
  | none =>
    simp only [Option.elim_none]
    linarith [(div_le_iff₀ hCpos).mp (le_max_right (1 : ℝ) (rNone / Cavg))]
  | some y =>
    simp only [Option.elim_some, mul_one]
    exact trace_effect_postMeasurement_le M N hρ hc y

private theorem relativeEntropyReal_option_diagonal {B ι : Type*} [Fintype B] [DecidableEq B]
    [Fintype ι] [DecidableEq ι] (N : POVM B ι) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (Mnone : ℝ) :
    relativeEntropyReal
        (Matrix.diagonal fun o : Option B =>
          ((Option.elim o (0 : ℝ) (fun y => N.densityProb ρ y) : ℝ) : ℂ))
        (Matrix.diagonal fun o : Option B =>
          ((Option.elim o Mnone (fun _ => (1 : ℝ)) : ℝ) : ℂ)) =
      -Cslib.Probability.PMF.entropy (N.measureDensity ρ hρ) * Real.log 2 := by
  rw [relativeEntropyReal_diagonal_real, Fintype.sum_option, entropy_measureDensity_eq]
  simp only [Option.elim_none, Option.elim_some, zero_mul, zero_add, Real.log_one, sub_zero]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp [hlog2]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Real.negMulLog]
  ring

private theorem ccyz_relativeEntropy_chain {A B ι : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype ι] [DecidableEq ι] (M : POVM A ι) (N : POVM B ι) {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) {c : A → ℝ}
    (hc : ∀ x y, M.sqrtEffect x * N.effect y * M.sqrtEffect x ≤ c x • (1 : Matrix ι ι ℂ)) :
    let Cavg := ∑ x, M.densityProb ρ x * c x
    let rNone := ((1 - M.naimarkIsometry * M.naimarkIsometryᴴ) * M.postMeasurementState ρ *
      (1 - M.naimarkIsometry * M.naimarkIsometryᴴ)).trace.re
    let Mnone := max (1 : ℝ) (rNone / Cavg)
    relativeEntropy
        (Matrix.diagonal fun o : Option B =>
          ((Option.elim o (0 : ℝ) (fun y => N.densityProb ρ y) : ℝ) : ℂ))
        (Matrix.diagonal fun o : Option B =>
          ((Option.elim o Mnone (fun _ => (1 : ℝ)) : ℝ) : ℂ)) ≤
      relativeEntropy (M.naimarkIsometry * ρ * M.naimarkIsometryᴴ) (M.postMeasurementState ρ) +
        (Real.log Cavg : WithTop ℝ) := by
  intro Cavg rNone Mnone
  let V := M.naimarkIsometry
  let σ := V * ρ * Vᴴ
  let Bmat := M.postMeasurementState ρ
  have hσ_psd : σ.PosSemidef := hρ.posSemidef.mul_mul_conjTranspose_same V
  have hB_psd : Bmat.PosSemidef := (M.isDensityMatrix_postMeasurementState hρ).posSemidef
  have hCpos : 0 < Cavg := avgOverlap_pos_of_bound M N hρ hc
  have hMnone_pos : 0 < Mnone := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  let Φσ := Matrix.diagonal fun o : Option B =>
    ((Option.elim o (0 : ℝ) (fun y => N.densityProb ρ y) : ℝ) : ℂ)
  let ΦB := Matrix.diagonal fun o : Option B =>
    ((Option.elim o rNone (fun y => (N.effect y * (Vᴴ * Bmat * V)).trace.re) : ℝ) : ℂ)
  let τ := Matrix.diagonal fun o : Option B =>
    ((Option.elim o Mnone (fun _ => (1 : ℝ)) : ℝ) : ℂ)
  have hΦσ_dm : IsDensityMatrix Φσ := by
    refine ⟨Matrix.PosSemidef.diagonal fun o => ?_, ?_⟩
    · cases o with
      | none => simp
      | some y =>
        exact show (0 : ℂ) ≤ (N.densityProb ρ y : ℂ) from
          Complex.zero_le_real.mpr (N.densityProb_nonneg hρ.posSemidef y)
    · rw [Matrix.trace_diagonal, Fintype.sum_option]
      simp only [Option.elim_none, Option.elim_some, Complex.ofReal_zero, zero_add,
        ← Complex.ofReal_sum, N.sum_densityProb, hρ.trace_eq_one, Complex.one_re,
        Complex.ofReal_one]
  have hΦB_psd : ΦB.PosSemidef := by
    dsimp only [ΦB, rNone, V, Bmat]
    rw [← ccyzKraus_apply M N hB_psd]
    exact Matrix.posSemidef_sum Finset.univ fun k _ => hB_psd.mul_mul_conjTranspose_same _
  have hτ_psd : τ.PosSemidef := Matrix.PosSemidef.diagonal fun o => by
    cases o <;> simp [hMnone_pos.le]
  have hdpi : relativeEntropy Φσ ΦB ≤ relativeEntropy σ Bmat := by
    dsimp only [Φσ, ΦB, σ, Bmat, rNone, V]
    rw [← ccyzKraus_apply_naimark M N hρ.posSemidef, ← ccyzKraus_apply M N hB_psd]
    exact relativeEntropy_kraus_le Finset.univ (ccyzKraus M N)
      (ccyzKraus_sum_conjTranspose_mul M N) hσ_psd hB_psd
  exact (relativeEntropy_le_add_log_of_le_smul hΦσ_dm hΦB_psd hτ_psd hCpos
    (ccyz_diagonal_le_smul M N hρ.posSemidef hc hCpos)).trans (add_le_add hdpi le_rfl)

/-- General-POVM CCYZ master entropic uncertainty relation [ColesColbeckYuZwolak2012] (in terms
of the post-measurement classical-quantum state `M.postMeasurementState ρ`): if
`√(M x) * N y * √(M x) ≤ c x • 1` for all outcomes `x, y`, then
`-log₂ (∑ x, p_M(x) * c x) + S(ρ) ≤ S(M.postMeasurementState ρ) + H(N(ρ))`. -/
theorem entropicUncertainty_povm_postMeasurement {A B ι : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [Fintype ι] [DecidableEq ι]
    (M : POVM A ι) (N : POVM B ι) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    {c : A → ℝ}
    (hc : ∀ x y, M.sqrtEffect x * N.effect y * M.sqrtEffect x ≤ c x • (1 : Matrix ι ι ℂ)) :
    -Real.logb 2 (∑ x, M.densityProb ρ x * c x) + vonNeumannEntropy ρ ≤
      vonNeumannEntropy (M.postMeasurementState ρ) +
        Cslib.Probability.PMF.entropy (N.measureDensity ρ hρ) := by
  classical
  let V := M.naimarkIsometry
  let σ := V * ρ * Vᴴ
  let Bmat := M.postMeasurementState ρ
  let Cavg := ∑ x, M.densityProb ρ x * c x
  let rNone := ((1 - V * Vᴴ) * Bmat * (1 - V * Vᴴ)).trace.re
  let Mnone := max (1 : ℝ) (rNone / Cavg)
  have hσ_psd : σ.PosSemidef := hρ.posSemidef.mul_mul_conjTranspose_same V
  have hB_eq : pinch (ancillaProjectorFamily ι A) σ = Bmat := pinch_ancilla_naimark M ρ
  have hchain := ccyz_relativeEntropy_chain M N hρ hc
  dsimp only at hchain
  have hsuppL : SupportLE
      (Matrix.diagonal fun o : Option B =>
        ((Option.elim o (0 : ℝ) (fun y => N.densityProb ρ y) : ℝ) : ℂ))
      (Matrix.diagonal fun o : Option B =>
        ((Option.elim o Mnone (fun _ => (1 : ℝ)) : ℝ) : ℂ)) :=
    supportLE_diagonal_real_of_pos
      (fun o : Option B => Option.elim o (0 : ℝ) (fun y => N.densityProb ρ y))
      (fun o : Option B => Option.elim o Mnone (fun _ => (1 : ℝ))) fun o => by
      cases o
      · exact lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
      · exact zero_lt_one
  have hsuppR : SupportLE σ Bmat := hB_eq ▸ supportLE_pinch (ancillaProjectorFamily ι A) hσ_psd
  rw [relativeEntropy_of_supportLE hsuppL, relativeEntropy_of_supportLE hsuppR,
    ← WithTop.coe_add, WithTop.coe_le_coe, relativeEntropyReal_option_diagonal N hρ Mnone,
    ← hB_eq, relativeEntropyReal_pinch, hB_eq,
    vonNeumannEntropy_conj_isometry M.conjTranspose_naimarkIsometry_mul
      hρ.posSemidef.isHermitian] at hchain
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv := (div_le_div_iff_of_pos_right hlog2).mpr hchain
  rw [Real.logb]
  have hne : Real.log 2 ≠ 0 := hlog2.ne'
  rw [mul_div_cancel_right₀ _ hne, add_div, mul_div_cancel_right₀ _ hne] at hdiv
  linarith

/-! ### Section 3: Rank-1 POVMs, Unitary Bases, General POVMs, and Counterexample -/

/-- A POVM `M` is rank-1 if every effect has the form `pureState v = |v⟩⟨v|` for some (possibly
unnormalized or zero) vector `v`. -/
@[expose] def POVM.IsRankOne {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (M : POVM A ι) : Prop :=
  ∀ a : A, ∃ v : EuclideanSpace ℂ ι, M.effect a = pureState v

private theorem sqrtEffect_pureState {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (M : POVM A ι) (a : A) {v : EuclideanSpace ℂ ι} (hv : M.effect a = pureState v) :
    ∃ u : EuclideanSpace ℂ ι, ‖u‖ = 1 ∧
      M.sqrtEffect a = ‖v‖ • pureState u ∨ v = 0 ∧ M.sqrtEffect a = 0 := by
  by_cases h0 : v = 0
  · refine ⟨0, Or.inr ⟨h0, ?_⟩⟩
    rw [POVM.sqrtEffect, hv, h0, pureState_zero, CFC.sqrt_zero]
  · obtain ⟨u, hu, hv_eq⟩ := exists_unit_smul_eq h0
    refine ⟨u, Or.inl ⟨hu, ?_⟩⟩
    rw [POVM.sqrtEffect, hv]
    refine CFC.sqrt_unique ?_ ((posSemidef_pureState u).smul (norm_nonneg v)).nonneg
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pureState_mul_self_of_norm_eq_one u hu, ← sq]
    conv_rhs => rw [hv_eq, pureState_real_smul]

private theorem vonNeumannEntropy_postMeasurement_rankOne {A ι : Type*} [Fintype A] [DecidableEq A]
    [Fintype ι] [DecidableEq ι] {M : POVM A ι} (hM : M.IsRankOne) {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) :
    vonNeumannEntropy (M.postMeasurementState ρ) =
      Cslib.Probability.PMF.entropy (M.measureDensity ρ hρ) := by
  unfold POVM.postMeasurementState
  rw [vonNeumannEntropy_blockDiagonal _ fun x => by
    simpa only [M.conjTranspose_sqrtEffect x] using
      (hρ.posSemidef.conjTranspose_mul_mul_same (M.sqrtEffect x)).isHermitian,
    entropy_measureDensity_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  obtain ⟨v, hv⟩ := hM x
  obtain ⟨u, ⟨hunorm, hsq⟩ | ⟨_, hsq0⟩⟩ := sqrtEffect_pureState M x hv
  · have hblk : M.sqrtEffect x * ρ * M.sqrtEffect x = M.densityProb ρ x • pureState u := by
      have hpure : pureState u * ρ * pureState u =
          (star u.ofLp ⬝ᵥ ρ *ᵥ u.ofLp) • pureState u := by
        have hp : pureState u = Matrix.vecMulVec u.ofLp (star u.ofLp) := by
          ext i j
          exact pureState_apply u i j
        rw [hp, Matrix.mul_assoc, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul_vecMulVec]
        ext i j
        simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
        ring
      let c : ℂ := ((‖v‖ ^ 2 : ℝ) : ℂ) * (star u.ofLp ⬝ᵥ ρ *ᵥ u.ofLp)
      have hform : M.sqrtEffect x * ρ * M.sqrtEffect x = c • pureState u := by
        rw [hsq, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hpure, smul_smul, ← sq,
          ← Complex.coe_smul, smul_smul]
      have htr : c = (M.densityProb ρ x : ℂ) := by
        have h1 : (M.sqrtEffect x * ρ * M.sqrtEffect x).trace = c := by
          rw [hform, Matrix.trace_smul, trace_pureState, hunorm, one_pow, Complex.ofReal_one,
            smul_eq_mul, mul_one]
        rw [← h1, Matrix.trace_mul_cycle, M.sqrtEffect_mul_self x]
        exact (Cslib.ForMathlib.Matrix.IsHermitian.ofReal_re_trace_mul
          (M.posSemidef x).isHermitian hρ.posSemidef.isHermitian).symm
      rw [hform, htr, Complex.coe_smul]
    rw [hblk, vonNeumannEntropy_smul_pureState (M.densityProb ρ x) hunorm]
  · have hdp : M.densityProb ρ x = 0 := by
      rw [POVM.densityProb, ← M.sqrtEffect_mul_self x, hsq0, Matrix.zero_mul, Matrix.zero_mul,
        Matrix.trace_zero, Complex.zero_re]
    rw [hsq0, Matrix.zero_mul, Matrix.zero_mul, hdp, Real.negMulLog_zero, zero_div,
      vonNeumannEntropy_zero]

/-- Coles–Colbeck–Yu–Zwolak (CCYZ) mixed-state entropic uncertainty relation for any rank-1 POVM `M`
and arbitrary POVM `N` [ColesColbeckYuZwolak2012]:
`-log₂ (∑ x, p_M(x) * c x) + S(ρ) ≤ H(M(ρ)) + H(N(ρ))`. -/
theorem ccyz_rankOne {A B ι : Type*} [Fintype A] [Fintype B]
    [Fintype ι] [DecidableEq ι] {M : POVM A ι} (hM : M.IsRankOne) (N : POVM B ι)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) {c : A → ℝ}
    (hc : ∀ x y, M.sqrtEffect x * N.effect y * M.sqrtEffect x ≤ c x • (1 : Matrix ι ι ℂ)) :
    -Real.logb 2 (∑ x, M.densityProb ρ x * c x) + vonNeumannEntropy ρ ≤
      Cslib.Probability.PMF.entropy (M.measureDensity ρ hρ) +
        Cslib.Probability.PMF.entropy (N.measureDensity ρ hρ) := by
  classical
  have h := entropicUncertainty_povm_postMeasurement M N hρ hc
  rwa [vonNeumannEntropy_postMeasurement_rankOne hM hρ] at h

/-- Maassen–Uffink / CCYZ uniform-overlap bound for a rank-1 POVM `M` and arbitrary POVM `N`
[MaassenUffink1988], [ColesColbeckYuZwolak2012]. -/
theorem maassenUffink_rankOne {A B ι : Type*} [Fintype A] [Fintype B]
    [Fintype ι] [DecidableEq ι] {M : POVM A ι} (hM : M.IsRankOne) (N : POVM B ι)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) {c : ℝ}
    (hc : ∀ x y, M.sqrtEffect x * N.effect y * M.sqrtEffect x ≤ c • (1 : Matrix ι ι ℂ)) :
    -Real.logb 2 c + vonNeumannEntropy ρ ≤
      Cslib.Probability.PMF.entropy (M.measureDensity ρ hρ) +
        Cslib.Probability.PMF.entropy (N.measureDensity ρ hρ) := by
  have h := ccyz_rankOne hM N hρ (c := fun _ => c) hc
  have hsum : ∑ x : A, M.densityProb ρ x * c = c := by
    rw [← Finset.sum_mul, M.sum_densityProb, hρ.trace_eq_one, Complex.one_re, one_mul]
  rwa [hsum] at h

/-- Every unitary-basis POVM `POVM.basis.comap U hU` is rank-1. -/
theorem isRankOne_basis_comap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    (POVM.basis.comap U hU).IsRankOne := by
  intro x
  refine ⟨WithLp.toLp 2 (Uᴴ *ᵥ (ket x).ofLp), ?_⟩
  have hsingle : Matrix.single x x (1 : ℂ) = pureState (ket x) := by
    ext i j
    by_cases hi : x = i <;> by_cases hj : x = j <;>
      simp [Matrix.single_apply, pureState_apply, ket_apply, hi, hj, eq_comm]
  simpa only [POVM.comap, POVM.basis_effect, hsingle, Matrix.conjTranspose_conjTranspose] using
    mul_pureState_mul_conjTranspose Uᴴ (ket x)

private theorem basis_comap_sqrtEffect_eq_effect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) (x : ι) :
    (POVM.basis.comap U hU).sqrtEffect x = (POVM.basis.comap U hU).effect x := by
  rw [POVM.sqrtEffect]
  refine CFC.sqrt_unique ?_ ((POVM.basis.comap U hU).posSemidef x).nonneg
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  simp only [POVM.comap, POVM.basis_effect]
  calc Uᴴ * Matrix.single x x (1 : ℂ) * U * (Uᴴ * Matrix.single x x (1 : ℂ) * U)
      = Uᴴ * (Matrix.single x x (1 : ℂ) * (U * Uᴴ) * Matrix.single x x (1 : ℂ)) * U := by
        simp only [Matrix.mul_assoc]
    _ = Uᴴ * Matrix.single x x (1 : ℂ) * U := by
        rw [hUU, Matrix.mul_one, Matrix.single_mul_single_same, one_mul]

private theorem basis_comap_overlap_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hV : V ∈ Matrix.unitaryGroup ι ℂ)
    (x y : ι) :
    (POVM.basis.comap U hU).sqrtEffect x * (POVM.basis.comap V hV).effect y *
        (POVM.basis.comap U hU).sqrtEffect x =
      (‖(U * Vᴴ) x y‖ ^ 2 : ℝ) • (POVM.basis.comap U hU).effect x := by
  rw [basis_comap_sqrtEffect_eq_effect]
  simp only [POVM.comap, POVM.basis_effect]
  have hmid :
      Matrix.single x x (1 : ℂ) * (U * Vᴴ) * Matrix.single y y (1 : ℂ) * (V * Uᴴ) *
        Matrix.single x x (1 : ℂ) =
      (‖(U * Vᴴ) x y‖ ^ 2 : ℝ) • Matrix.single x x (1 : ℂ) := by
    have hsplit : Matrix.single x x (1 : ℂ) * (U * Vᴴ) * Matrix.single y y (1 : ℂ) * (V * Uᴴ) *
        Matrix.single x x (1 : ℂ) =
        (Matrix.single x x (1 : ℂ) * (U * Vᴴ) * Matrix.single y y (1 : ℂ)) *
          (Matrix.single y y (1 : ℂ) * (V * Uᴴ) * Matrix.single x x (1 : ℂ)) := by
      calc _ = Matrix.single x x (1 : ℂ) * (U * Vᴴ) *
            (Matrix.single y y (1 : ℂ) * Matrix.single y y (1 : ℂ)) * (V * Uᴴ) *
            Matrix.single x x (1 : ℂ) := by rw [Matrix.single_mul_single_same, one_mul]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [hsplit, Matrix.single_mul_mul_single, Matrix.single_mul_mul_single, one_mul, mul_one,
      one_mul, mul_one, Matrix.single_mul_single_same]
    have hconj : (V * Uᴴ) y x = star ((U * Vᴴ) x y) := by
      rw [← Matrix.conjTranspose_apply, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    rw [hconj, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
    ext i j
    simp [Matrix.single_apply, Matrix.smul_apply, Complex.real_smul]
  calc Uᴴ * Matrix.single x x (1 : ℂ) * U * (Vᴴ * Matrix.single y y (1 : ℂ) * V) *
        (Uᴴ * Matrix.single x x (1 : ℂ) * U)
      = Uᴴ * (Matrix.single x x (1 : ℂ) * (U * Vᴴ) * Matrix.single y y (1 : ℂ) * (V * Uᴴ) *
          Matrix.single x x (1 : ℂ)) * U := by simp only [Matrix.mul_assoc]
    _ = (‖(U * Vᴴ) x y‖ ^ 2 : ℝ) • (Uᴴ * Matrix.single x x (1 : ℂ) * U) := by
        rw [hmid, Matrix.mul_smul, Matrix.smul_mul]

private theorem basis_comap_overlap_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hV : V ∈ Matrix.unitaryGroup ι ℂ)
    (x y : ι) {r : ℝ} (hr : ‖(U * Vᴴ) x y‖ ^ 2 ≤ r) :
    (POVM.basis.comap U hU).sqrtEffect x * (POVM.basis.comap V hV).effect y *
        (POVM.basis.comap U hU).sqrtEffect x ≤
      r • (1 : Matrix ι ι ℂ) := by
  rw [basis_comap_overlap_eq U V hU hV x y]
  have hle1 : (POVM.basis.comap U hU).effect x ≤ 1 := by
    rw [Matrix.le_iff, ← (POVM.basis.comap U hU).sum_effect,
      ← eq_sub_of_add_eq (Finset.sum_erase_add _ _ (Finset.mem_univ x))]
    exact Matrix.posSemidef_sum _ fun a _ => (POVM.basis.comap U hU).posSemidef a
  calc ‖(U * Vᴴ) x y‖ ^ 2 • (POVM.basis.comap U hU).effect x
      ≤ ‖(U * Vᴴ) x y‖ ^ 2 • (1 : Matrix ι ι ℂ) := Matrix.le_iff.mpr <| by
        rw [← smul_sub]
        exact (Matrix.le_iff.mp hle1).smul (sq_nonneg _)
    _ ≤ r • (1 : Matrix ι ι ℂ) := Matrix.le_iff.mpr <| by
        rw [← sub_smul]
        exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hr)

/-- CCYZ weighted-overlap mixed-state entropic uncertainty relation for unitary orthonormal bases
`U` and `V` [ColesColbeckYuZwolak2012]. -/
theorem ccyz_unitary_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hV : V ∈ Matrix.unitaryGroup ι ℂ)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) {c : ι → ℝ}
    (hc : ∀ x y, ‖(U * Vᴴ) x y‖ ^ 2 ≤ c x) :
    -Real.logb 2 (∑ x, (POVM.basis.comap U hU).densityProb ρ x * c x) + vonNeumannEntropy ρ ≤
      Cslib.Probability.PMF.entropy ((POVM.basis.comap U hU).measureDensity ρ hρ) +
        Cslib.Probability.PMF.entropy ((POVM.basis.comap V hV).measureDensity ρ hρ) :=
  ccyz_rankOne (isRankOne_basis_comap U hU) (POVM.basis.comap V hV) hρ fun x y =>
    basis_comap_overlap_le U V hU hV x y (hc x y)

/-- Mixed-state Maassen–Uffink / CCYZ entropic uncertainty relation for unitary bases `U` and `V`
[MaassenUffink1988], [ColesColbeckYuZwolak2012]:
`-2 * log₂ c + S(ρ) ≤ H_U(ρ) + H_V(ρ)` whenever `‖(U * Vᴴ) x y‖ ≤ c` for all `x, y`. -/
theorem maassenUffink_ccyz {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hV : V ∈ Matrix.unitaryGroup ι ℂ)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) {c : ℝ}
    (hc : ∀ x y, ‖(U * Vᴴ) x y‖ ≤ c) :
    -2 * Real.logb 2 c + vonNeumannEntropy ρ ≤
      Cslib.Probability.PMF.entropy ((POVM.basis.comap U hU).measureDensity ρ hρ) +
        Cslib.Probability.PMF.entropy ((POVM.basis.comap V hV).measureDensity ρ hρ) := by
  have hc_nn : 0 ≤ c := by
    obtain ⟨x₀⟩ := nonempty_of_isDensityMatrix hρ
    exact le_trans (norm_nonneg _) (hc x₀ x₀)
  have h := maassenUffink_rankOne (isRankOne_basis_comap U hU) (POVM.basis.comap V hV) hρ
    (c := c ^ 2) fun x y =>
      basis_comap_overlap_le U V hU hV x y (by nlinarith [hc x y, norm_nonneg ((U * Vᴴ) x y)])
  rw [Real.logb_pow, Nat.cast_ofNat] at h
  linarith

/-- Classic Maassen–Uffink entropic uncertainty relation without the `+ S(ρ)` term
[MaassenUffink1988]: `-2 * log₂ c ≤ H_U(ρ) + H_V(ρ)`. -/
theorem maassenUffink {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hV : V ∈ Matrix.unitaryGroup ι ℂ)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) {c : ℝ}
    (hc : ∀ x y, ‖(U * Vᴴ) x y‖ ≤ c) :
    -2 * Real.logb 2 c ≤
      Cslib.Probability.PMF.entropy ((POVM.basis.comap U hU).measureDensity ρ hρ) +
        Cslib.Probability.PMF.entropy ((POVM.basis.comap V hV).measureDensity ρ hρ) :=
  le_trans (le_add_of_nonneg_right (vonNeumannEntropy_nonneg hρ))
    (maassenUffink_ccyz U V hU hV hρ hc)

/-- Maximum basis overlap `max_{x, y} ‖(U * Vᴴ) x y‖` between two bases on a nonempty index type. -/
@[expose] noncomputable def maxBasisOverlap {ι : Type*} [Fintype ι] [Nonempty ι]
    (U V : Matrix ι ι ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : ι × ι => ‖(U * Vᴴ) (Prod.fst p) (Prod.snd p)‖

/-- Parameter-free Maassen–Uffink / CCYZ entropic uncertainty relation using `maxBasisOverlap`
[MaassenUffink1988], [ColesColbeckYuZwolak2012]. -/
theorem maassenUffink_ccyz_sup {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (U V : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hV : V ∈ Matrix.unitaryGroup ι ℂ)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    -2 * Real.logb 2 (maxBasisOverlap U V) + vonNeumannEntropy ρ ≤
      Cslib.Probability.PMF.entropy ((POVM.basis.comap U hU).measureDensity ρ hρ) +
        Cslib.Probability.PMF.entropy ((POVM.basis.comap V hV).measureDensity ρ hρ) :=
  maassenUffink_ccyz U V hU hV hρ fun x y =>
    Finset.le_sup' (f := fun p : ι × ι => ‖(U * Vᴴ) (Prod.fst p) (Prod.snd p)‖)
      (Finset.mem_univ (x, y))

/-- General-POVM pure-state entropic uncertainty relation (valid for arbitrary higher-rank POVMs)
[ColesColbeckYuZwolak2012]: `-log₂ c ≤ H(M(|ψ⟩⟨ψ|)) + H(N(|ψ⟩⟨ψ|))`. -/
theorem entropicUncertainty_general_povm_pure {A B ι : Type*}
    [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    (M : POVM A ι) (N : POVM B ι) {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) {c : ℝ}
    (hc : ∀ x y, M.sqrtEffect x * N.effect y * M.sqrtEffect x ≤ c • (1 : Matrix ι ι ℂ)) :
    -Real.logb 2 c ≤
      Cslib.Probability.PMF.entropy
          (M.measureDensity (pureState ψ) (isDensityMatrix_pureState hψ)) +
        Cslib.Probability.PMF.entropy
          (N.measureDensity (pureState ψ) (isDensityMatrix_pureState hψ)) := by
  classical
  have hdm := isDensityMatrix_pureState hψ
  have h := entropicUncertainty_povm_postMeasurement M N hdm (c := fun _ => c) hc
  have hsum : ∑ x : A, M.densityProb (pureState ψ) x * c = c := by
    rw [← Finset.sum_mul, M.sum_densityProb, hdm.trace_eq_one, Complex.one_re, one_mul]
  have hS0 : vonNeumannEntropy (pureState ψ) = 0 := vonNeumannEntropy_pureState hψ
  have hsq : ∀ x : A,
      M.sqrtEffect x * pureState ψ * M.sqrtEffect x =
        pureState (WithLp.toLp 2 ((M.sqrtEffect x).mulVec ψ.ofLp)) := fun x => by
    simpa only [M.conjTranspose_sqrtEffect x] using
      mul_pureState_mul_conjTranspose (M.sqrtEffect x) ψ
  have hB : vonNeumannEntropy (M.postMeasurementState (pureState ψ)) =
      Cslib.Probability.PMF.entropy (M.measureDensity (pureState ψ) hdm) := by
    unfold POVM.postMeasurementState
    rw [vonNeumannEntropy_blockDiagonal _ fun x => by
      rw [hsq]
      exact (posSemidef_pureState _).isHermitian]
    rw [entropy_measureDensity_eq, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hsq, vonNeumannEntropy_pureState_general]
    congr 2
    have htr : ((‖WithLp.toLp 2 ((M.sqrtEffect x).mulVec ψ.ofLp)‖ ^ 2 : ℝ) : ℂ) =
        (M.effect x * pureState ψ).trace := by
      rw [← trace_pureState, ← hsq, Matrix.trace_mul_cycle, M.sqrtEffect_mul_self x]
    exact (congrArg Complex.re htr).trans rfl
  rw [hsum, hS0, add_zero, hB] at h
  exact h

private theorem entropy_measureDensity_spectral_le {A ι : Type*} [Fintype A] [Fintype ι]
    [DecidableEq ι] (M : POVM A ι) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    ∑ i : ι, hρ.posSemidef.isHermitian.eigenvalues i *
        Cslib.Probability.PMF.entropy
          (M.measureDensity (pureState (hρ.posSemidef.isHermitian.eigenvectorBasis i))
            (isDensityMatrix_pureState
              (hρ.posSemidef.isHermitian.eigenvectorBasis.orthonormal.norm_eq_one i))) ≤
      Cslib.Probability.PMF.entropy (M.measureDensity ρ hρ) := by
  let hH := hρ.posSemidef.isHermitian
  let w : ι → ℝ := hH.eigenvalues
  let u : ι → EuclideanSpace ℂ ι := fun i => hH.eigenvectorBasis i
  have hw_nn : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ w i := fun i _ =>
    hρ.posSemidef.eigenvalues_nonneg i
  have hw_sum : ∑ i ∈ (Finset.univ : Finset ι), w i = 1 := eigenvalues_sum_of_density hρ
  have hdp_eq : ∀ a : A, M.densityProb ρ a = ∑ i : ι, w i * M.densityProb (pureState (u i)) a := by
    intro a
    unfold POVM.densityProb
    conv_lhs => rw [hermitian_eq_sum_pureState hH]
    rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have hconc : ∀ a : A,
      ∑ i : ι, w i * Real.negMulLog (M.densityProb (pureState (u i)) a) ≤
        Real.negMulLog (M.densityProb ρ a) := by
    intro a
    rw [hdp_eq a]
    exact Real.concaveOn_negMulLog.le_map_sum hw_nn hw_sum fun i _ =>
      M.densityProb_nonneg (posSemidef_pureState (u i)) a
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [entropy_measureDensity_eq]
  have hlhs' :
      ∑ i : ι, w i * Cslib.Probability.PMF.entropy
        (M.measureDensity (pureState (u i))
          (isDensityMatrix_pureState (hH.eigenvectorBasis.orthonormal.norm_eq_one i))) =
      (∑ a : A, ∑ i : ι, w i * Real.negMulLog (M.densityProb (pureState (u i)) a)) /
        Real.log 2 := by
    have h1 : ∀ i : ι,
        w i * Cslib.Probability.PMF.entropy
          (M.measureDensity (pureState (u i))
            (isDensityMatrix_pureState (hH.eigenvectorBasis.orthonormal.norm_eq_one i))) =
        (∑ a : A, w i * Real.negMulLog (M.densityProb (pureState (u i)) a)) / Real.log 2 := by
      intro i
      rw [entropy_measureDensity_eq, ← mul_div_assoc, Finset.mul_sum]
    simp only [h1, ← Finset.sum_div]
    rw [Finset.sum_comm]
  rw [hlhs']
  exact (div_le_div_iff_of_pos_right hlog2).mpr (Finset.sum_le_sum fun a _ => hconc a)

/-- General (possibly higher-rank) POVM mixed-state entropic uncertainty relation
[ColesColbeckYuZwolak2012]:
`-log₂ c ≤ H(M(ρ)) + H(N(ρ))` for arbitrary POVMs `M, N` and arbitrary density matrices `ρ`. -/
theorem entropicUncertainty_general_povm {A B ι : Type*}
    [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    (M : POVM A ι) (N : POVM B ι) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) {c : ℝ}
    (hc : ∀ x y, M.sqrtEffect x * N.effect y * M.sqrtEffect x ≤ c • (1 : Matrix ι ι ℂ)) :
    -Real.logb 2 c ≤
      Cslib.Probability.PMF.entropy (M.measureDensity ρ hρ) +
        Cslib.Probability.PMF.entropy (N.measureDensity ρ hρ) := by
  let hH := hρ.posSemidef.isHermitian
  let w : ι → ℝ := hH.eigenvalues
  let u : ι → EuclideanSpace ℂ ι := fun i => hH.eigenvectorBasis i
  have hw_sum : ∑ i : ι, w i = 1 := eigenvalues_sum_of_density hρ
  have hM := entropy_measureDensity_spectral_le M hρ
  have hN := entropy_measureDensity_spectral_le N hρ
  calc -Real.logb 2 c
      = ∑ i : ι, w i * (-Real.logb 2 c) := by rw [← Finset.sum_mul, hw_sum, one_mul]
    _ ≤ ∑ i : ι, w i *
          (Cslib.Probability.PMF.entropy
              (M.measureDensity (pureState (u i))
                (isDensityMatrix_pureState (hH.eigenvectorBasis.orthonormal.norm_eq_one i))) +
            Cslib.Probability.PMF.entropy
              (N.measureDensity (pureState (u i))
                (isDensityMatrix_pureState (hH.eigenvectorBasis.orthonormal.norm_eq_one i)))) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (entropicUncertainty_general_povm_pure M N
            (hH.eigenvectorBasis.orthonormal.norm_eq_one i) hc)
          (hρ.posSemidef.eigenvalues_nonneg i)
    _ = (∑ i : ι, w i * Cslib.Probability.PMF.entropy
            (M.measureDensity (pureState (u i))
              (isDensityMatrix_pureState (hH.eigenvectorBasis.orthonormal.norm_eq_one i)))) +
          (∑ i : ι, w i * Cslib.Probability.PMF.entropy
            (N.measureDensity (pureState (u i))
              (isDensityMatrix_pureState (hH.eigenvectorBasis.orthonormal.norm_eq_one i)))) := by
        simp only [mul_add, Finset.sum_add_distrib]
    _ ≤ Cslib.Probability.PMF.entropy (M.measureDensity ρ hρ) +
          Cslib.Probability.PMF.entropy (N.measureDensity ρ hρ) := add_le_add hM hN

/-- Sharpness of the rank-1 hypothesis in CCYZ: for higher-rank POVMs (`M = N = {I}` on a qubit
and `ρ = I / 2`), the `+ S(ρ)` lower bound fails strictly (`0 < 1`). -/
theorem exists_higherRank_povm_violates_ccyz :
    ∃ (M N : POVM Unit Bool) (ρ : Matrix Bool Bool ℂ) (hρ : IsDensityMatrix ρ) (c : ℝ),
      (∀ x y, M.sqrtEffect x * N.effect y * M.sqrtEffect x ≤ c • (1 : Matrix Bool Bool ℂ)) ∧
      Cslib.Probability.PMF.entropy (M.measureDensity ρ hρ) +
        Cslib.Probability.PMF.entropy (N.measureDensity ρ hρ) <
      -Real.logb 2 c + vonNeumannEntropy ρ := by
  let M : POVM Unit Bool := {
    effect := fun _ => 1
    posSemidef := fun _ => Matrix.PosSemidef.one
    sum_effect := by simp only [Fintype.sum_unique]
  }
  let ρ : Matrix Bool Bool ℂ := ((Fintype.card Bool : ℝ)⁻¹ : ℂ) • (1 : Matrix Bool Bool ℂ)
  have hρ : IsDensityMatrix ρ := by
    simpa only [ρ, Complex.ofReal_inv, Complex.ofReal_natCast] using
      (isDensityMatrix_invCard_smul_one (ι := Bool))
  refine ⟨M, M, ρ, hρ, 1, ?_, ?_⟩
  · intro x y
    have hsq : M.sqrtEffect x = 1 :=
      CFC.sqrt_unique (Matrix.one_mul 1) Matrix.PosSemidef.one.nonneg
    simp only [hsq, M, Matrix.one_mul, one_smul]
    exact le_rfl
  · have hH : Cslib.Probability.PMF.entropy (M.measureDensity ρ hρ) = 0 := by
      rw [entropy_measureDensity_eq, Fintype.sum_unique]
      have hdp : M.densityProb ρ () = 1 := by
        unfold POVM.densityProb
        simp only [M, Matrix.one_mul, hρ.trace_eq_one, Complex.one_re]
      rw [hdp, Real.negMulLog_one, zero_div]
    have hS : vonNeumannEntropy ρ = 1 := by
      have h := vonNeumannEntropy_maximallyMixed (ι := Bool)
      simp only [Fintype.card_bool, Nat.cast_ofNat] at h
      rw [Real.logb_self_eq_one (by norm_num)] at h
      simpa only [ρ, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_ofNat,
        Fintype.card_bool, Nat.cast_ofNat] using h
    rw [hH, hS, Real.logb_one]
    norm_num

/-! ### Section 4: Mutually Unbiased Bases, `hadamardN n`, and Exact BB84 Tightness -/

/-- Two unitary bases `U, V` on `ι` are mutually unbiased if every overlap entry has magnitude
`|ι|^{-1/2}`. -/
structure IsMutuallyUnbiased {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : Matrix ι ι ℂ) : Prop where
  /-- `U` is unitary. -/
  mem_unitary_left : U ∈ Matrix.unitaryGroup ι ℂ
  /-- `V` is unitary. -/
  mem_unitary_right : V ∈ Matrix.unitaryGroup ι ℂ
  /-- Every overlap entry has uniform magnitude `|ι|^{-1/2}`. -/
  norm_mul_conjTranspose : ∀ x y : ι, ‖(U * Vᴴ) x y‖ = (Real.sqrt (Fintype.card ι))⁻¹

/-- Entropic uncertainty relation for mutually unbiased bases [MaassenUffink1988],
[ColesColbeckYuZwolak2012]: `log₂ |ι| + S(ρ) ≤ H_U(ρ) + H_V(ρ)`. -/
theorem entropicUncertainty_mub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U V : Matrix ι ι ℂ} (hMUB : IsMutuallyUnbiased U V)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    Real.logb 2 (Fintype.card ι) + vonNeumannEntropy ρ ≤
      Cslib.Probability.PMF.entropy
          ((POVM.basis.comap U hMUB.mem_unitary_left).measureDensity ρ hρ) +
        Cslib.Probability.PMF.entropy
          ((POVM.basis.comap V hMUB.mem_unitary_right).measureDensity ρ hρ) := by
  have h := maassenUffink_ccyz U V hMUB.mem_unitary_left hMUB.mem_unitary_right hρ
    (c := (Real.sqrt (Fintype.card ι))⁻¹)
    (fun x y => le_of_eq (hMUB.norm_mul_conjTranspose x y))
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) :=
    Nat.cast_pos.mpr (@Fintype.card_pos ι _ (nonempty_of_isDensityMatrix hρ))
  have hlog : -2 * Real.logb 2 (Real.sqrt (Fintype.card ι))⁻¹ = Real.logb 2 (Fintype.card ι) := by
    rw [Real.logb_inv, neg_mul_neg]
    have hsq : Real.logb 2 (Real.sqrt (Fintype.card ι) ^ 2) = Real.logb 2 (Fintype.card ι) := by
      rw [Real.sq_sqrt (le_of_lt hcard_pos)]
    rw [Real.logb_pow, Nat.cast_ofNat] at hsq
    exact hsq
  rwa [hlog] at h

private theorem card_bitString_real (n : ℕ) :
    (Fintype.card (Cslib.BitString n) : ℝ) = (2 : ℝ) ^ n := by
  simp only [Cslib.BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat]

private theorem norm_signVal_complex (b : Bool) : ‖(Cslib.BitString.signVal b : ℂ)‖ = 1 := by
  cases b <;> norm_num [Cslib.BitString.signVal]

private theorem norm_sq_hadamardN_mulVec_ket (n : ℕ) (z x : Cslib.BitString n) :
    ‖((hadamardN n).mulVec (ket z).ofLp) x‖ ^ 2 = ((2 : ℝ) ^ n)⁻¹ := by
  have hmv : (hadamardN n).mulVec (ket z).ofLp x = hadamardN n x z := by
    simp only [Matrix.mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hmv, hadamardN_apply, norm_mul, norm_signVal_complex, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), inv_pow, Real.sq_sqrt (by positivity)]

private theorem norm_hadamardN_mulVec_ket (n : ℕ) (z : Cslib.BitString n) :
    ‖(WithLp.toLp 2 ((hadamardN n).mulVec (ket z).ofLp) :
      EuclideanSpace ℂ (Cslib.BitString n))‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 ((hadamardN n).mulVec (ket z).ofLp) :
      EuclideanSpace ℂ (Cslib.BitString n))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [norm_sq_hadamardN_mulVec_ket, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, card_bitString_real]
    exact mul_inv_cancel₀ (pow_ne_zero n two_ne_zero)
  nlinarith [norm_nonneg (WithLp.toLp 2 ((hadamardN n).mulVec (ket z).ofLp) :
    EuclideanSpace ℂ (Cslib.BitString n))]

/-- The computational basis `1` and the `n`-qubit Hadamard basis `hadamardN n` are mutually
unbiased. -/
theorem isMutuallyUnbiased_one_hadamardN (n : ℕ) :
    IsMutuallyUnbiased (1 : Matrix (Cslib.BitString n) (Cslib.BitString n) ℂ) (hadamardN n) := by
  refine ⟨OneMemClass.one_mem _, hadamardN_mem_unitaryGroup n, fun x y => ?_⟩
  rw [Matrix.one_mul, (hadamardN_isHermitian n).eq, hadamardN_apply,
    norm_mul, norm_signVal_complex, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), card_bitString_real]

/-- `n`-qubit computational-vs-Hadamard (BB84 / `hadamardN n`) mixed-state entropic uncertainty
relation [MaassenUffink1988], [ColesColbeckYuZwolak2012]: `n + S(ρ) ≤ H_Z(ρ) + H_X(ρ)`. -/
theorem entropicUncertainty_hadamardN (n : ℕ)
    {ρ : Matrix (Cslib.BitString n) (Cslib.BitString n) ℂ} (hρ : IsDensityMatrix ρ) :
    (n : ℝ) + vonNeumannEntropy ρ ≤
      Cslib.Probability.PMF.entropy
          ((POVM.basis.comap (1 : Matrix (Cslib.BitString n) (Cslib.BitString n) ℂ)
            (OneMemClass.one_mem _)).measureDensity ρ hρ) +
        Cslib.Probability.PMF.entropy
          ((POVM.basis.comap (hadamardN n) (hadamardN_mem_unitaryGroup n)).measureDensity
            ρ hρ) := by
  have h := entropicUncertainty_mub (isMutuallyUnbiased_one_hadamardN n) hρ
  have hcard : Real.logb 2 (Fintype.card (Cslib.BitString n)) = (n : ℝ) := by
    rw [card_bitString_real, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  rwa [hcard] at h

private theorem entropy_uniform_bitstring {n : ℕ}
    {M : POVM (Cslib.BitString n) (Cslib.BitString n)}
    {ρ : Matrix (Cslib.BitString n) (Cslib.BitString n) ℂ} (hρ : IsDensityMatrix ρ)
    (hunif : ∀ x : Cslib.BitString n, M.densityProb ρ x = ((2 : ℝ) ^ n)⁻¹) :
    Cslib.Probability.PMF.entropy (M.measureDensity ρ hρ) = (n : ℝ) := by
  rw [entropy_measureDensity_eq]
  simp only [hunif, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_bitString_real,
    Real.negMulLog, Real.log_inv, Real.log_pow]
  have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [h2n, hlog2]

private theorem densityProb_basis_comap_pureState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) (x : ι) :
    (POVM.basis.comap U hU).densityProb (pureState ψ) x = ‖(U.mulVec ψ.ofLp) x‖ ^ 2 := by
  rw [POVM.densityProb_comap, densityConj_apply, mul_pureState_mul_conjTranspose,
    POVM.densityProb_basis, pureState_apply, WithLp.ofLp_toLp, Complex.star_def,
    Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Exact tightness of `entropicUncertainty_hadamardN` on every computational basis state `ket z`:
`H_Z(|z⟩) + H_X(|z⟩) = n + S(|z⟩) = n`. -/
theorem entropicUncertainty_hadamardN_tight_ket (n : ℕ) (z : Cslib.BitString n) :
    Cslib.Probability.PMF.entropy
        ((POVM.basis.comap (1 : Matrix (Cslib.BitString n) (Cslib.BitString n) ℂ)
          (OneMemClass.one_mem _)).measureDensity (pureState (ket z))
          (isDensityMatrix_pureState (norm_ket z))) +
      Cslib.Probability.PMF.entropy
        ((POVM.basis.comap (hadamardN n) (hadamardN_mem_unitaryGroup n)).measureDensity
          (pureState (ket z)) (isDensityMatrix_pureState (norm_ket z))) =
      (n : ℝ) + vonNeumannEntropy (pureState (ket z)) := by
  have hdm := isDensityMatrix_pureState (norm_ket z)
  have hZ : Cslib.Probability.PMF.entropy
      ((POVM.basis.comap (1 : Matrix (Cslib.BitString n) (Cslib.BitString n) ℂ)
        (OneMemClass.one_mem _)).measureDensity (pureState (ket z)) hdm) = 0 := by
    rw [entropy_measureDensity_eq, Finset.sum_eq_zero, zero_div]
    intro x _
    rw [densityProb_basis_comap_pureState, Matrix.one_mulVec, ket_apply]
    by_cases hxz : x = z
    · subst hxz
      simp only [ite_true, norm_one, one_pow, Real.negMulLog_one]
    · simp only [hxz, ite_false, norm_zero, zero_pow two_ne_zero, Real.negMulLog_zero]
  have hX : Cslib.Probability.PMF.entropy
      ((POVM.basis.comap (hadamardN n) (hadamardN_mem_unitaryGroup n)).measureDensity
        (pureState (ket z)) hdm) = (n : ℝ) :=
    entropy_uniform_bitstring hdm fun x => by
      rw [densityProb_basis_comap_pureState, norm_sq_hadamardN_mulVec_ket]
  rw [hZ, hX, vonNeumannEntropy_pureState (norm_ket z), zero_add, add_zero]

/-- Exact tightness of `entropicUncertainty_hadamardN` on every Hadamard basis state
`hadamardN n *ᵥ ket z`: `H_Z(H_n|z⟩) + H_X(H_n|z⟩) = n + S(H_n|z⟩) = n`. -/
theorem entropicUncertainty_hadamardN_tight_hadamardKet (n : ℕ) (z : Cslib.BitString n) :
    let ψ : EuclideanSpace ℂ (Cslib.BitString n) :=
      WithLp.toLp 2 ((hadamardN n).mulVec (ket z).ofLp)
    ∃ hψ : ‖ψ‖ = 1,
      Cslib.Probability.PMF.entropy
          ((POVM.basis.comap (1 : Matrix (Cslib.BitString n) (Cslib.BitString n) ℂ)
            (OneMemClass.one_mem _)).measureDensity (pureState ψ) (isDensityMatrix_pureState hψ)) +
        Cslib.Probability.PMF.entropy
          ((POVM.basis.comap (hadamardN n) (hadamardN_mem_unitaryGroup n)).measureDensity
            (pureState ψ) (isDensityMatrix_pureState hψ)) =
        (n : ℝ) + vonNeumannEntropy (pureState ψ) := by
  let ψ : EuclideanSpace ℂ (Cslib.BitString n) :=
    WithLp.toLp 2 ((hadamardN n).mulVec (ket z).ofLp)
  have hψ : ‖ψ‖ = 1 := norm_hadamardN_mulVec_ket n z
  refine ⟨hψ, ?_⟩
  have hdm := isDensityMatrix_pureState hψ
  have hZ : Cslib.Probability.PMF.entropy
      ((POVM.basis.comap (1 : Matrix (Cslib.BitString n) (Cslib.BitString n) ℂ)
        (OneMemClass.one_mem _)).measureDensity (pureState ψ) hdm) = (n : ℝ) :=
    entropy_uniform_bitstring hdm fun x => by
      rw [densityProb_basis_comap_pureState, Matrix.one_mulVec]
      exact norm_sq_hadamardN_mulVec_ket n z x
  have hX : Cslib.Probability.PMF.entropy
      ((POVM.basis.comap (hadamardN n) (hadamardN_mem_unitaryGroup n)).measureDensity
        (pureState ψ) hdm) = 0 := by
    rw [entropy_measureDensity_eq, Finset.sum_eq_zero, zero_div]
    intro x _
    rw [densityProb_basis_comap_pureState]
    have hinv : (hadamardN n).mulVec ψ.ofLp = (ket z).ofLp := by
      simp only [ψ, Matrix.mulVec_mulVec, hadamardN_mul_self, Matrix.one_mulVec]
    rw [hinv, ket_apply]
    by_cases hxz : x = z
    · subst hxz
      simp only [ite_true, norm_one, one_pow, Real.negMulLog_one]
    · simp only [hxz, ite_false, norm_zero, zero_pow two_ne_zero, Real.negMulLog_zero]
  rw [hZ, hX, vonNeumannEntropy_pureState hψ, add_zero]

/-- Exact tightness of `entropicUncertainty_hadamardN` on the maximally mixed `n`-qubit state
`2⁻ⁿ • 1`: `H_Z(I/2ⁿ) + H_X(I/2ⁿ) = n + S(I/2ⁿ) = 2n`. -/
theorem entropicUncertainty_hadamardN_tight_maximallyMixed (n : ℕ) :
    let ρ : Matrix (Cslib.BitString n) (Cslib.BitString n) ℂ :=
      ((Fintype.card (Cslib.BitString n) : ℝ)⁻¹ : ℂ) • 1
    ∃ hρ : IsDensityMatrix ρ,
      Cslib.Probability.PMF.entropy
          ((POVM.basis.comap (1 : Matrix (Cslib.BitString n) (Cslib.BitString n) ℂ)
            (OneMemClass.one_mem _)).measureDensity ρ hρ) +
        Cslib.Probability.PMF.entropy
          ((POVM.basis.comap (hadamardN n) (hadamardN_mem_unitaryGroup n)).measureDensity ρ hρ) =
        (n : ℝ) + vonNeumannEntropy ρ := by
  let ρ : Matrix (Cslib.BitString n) (Cslib.BitString n) ℂ :=
    ((Fintype.card (Cslib.BitString n) : ℝ)⁻¹ : ℂ) • 1
  have hρ : IsDensityMatrix ρ := by
    simpa only [ρ, Complex.ofReal_inv, Complex.ofReal_natCast] using
      (isDensityMatrix_invCard_smul_one (ι := Cslib.BitString n))
  refine ⟨hρ, ?_⟩
  have hdp_unif : ∀ (U : Matrix (Cslib.BitString n) (Cslib.BitString n) ℂ)
      (hU : U ∈ Matrix.unitaryGroup (Cslib.BitString n) ℂ) (x : Cslib.BitString n),
      (POVM.basis.comap U hU).densityProb ρ x = ((2 : ℝ) ^ n)⁻¹ := by
    intro U hU x
    unfold POVM.densityProb
    simp only [ρ, POVM.comap, POVM.basis_effect, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
      smul_eq_mul]
    have htr : (Uᴴ * Matrix.single x x (1 : ℂ) * U).trace = 1 := by
      rw [Matrix.trace_mul_cycle, ← Matrix.star_eq_conjTranspose,
        Matrix.mem_unitaryGroup_iff.mp hU, Matrix.one_mul, Matrix.trace_single_eq_same]
    rw [htr, mul_one, ← Complex.ofReal_inv, Complex.ofReal_re, card_bitString_real]
  have hZ : Cslib.Probability.PMF.entropy
      ((POVM.basis.comap (1 : Matrix (Cslib.BitString n) (Cslib.BitString n) ℂ)
        (OneMemClass.one_mem _)).measureDensity ρ hρ) = (n : ℝ) :=
    entropy_uniform_bitstring hρ (hdp_unif 1 (OneMemClass.one_mem _))
  have hX : Cslib.Probability.PMF.entropy
      ((POVM.basis.comap (hadamardN n) (hadamardN_mem_unitaryGroup n)).measureDensity ρ hρ) =
        (n : ℝ) :=
    entropy_uniform_bitstring hρ (hdp_unif (hadamardN n) (hadamardN_mem_unitaryGroup n))
  have hS : vonNeumannEntropy ρ = (n : ℝ) := by
    have h := vonNeumannEntropy_maximallyMixed (ι := Cslib.BitString n)
    have hlog : Real.logb 2 (Fintype.card (Cslib.BitString n) : ℝ) = (n : ℝ) := by
      rw [card_bitString_real, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    rw [hlog] at h
    simpa only [ρ, Complex.ofReal_inv, Complex.ofReal_natCast] using h
  rw [hZ, hX, hS]

end Cslib.Quantum
