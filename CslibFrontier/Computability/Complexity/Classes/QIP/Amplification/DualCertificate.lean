/-
Copyright (c) 2026 Karn Seth, Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.QIP.Basic
public import CslibFrontier.Computability.Complexity.Classes.QIP.Amplification.PrimalChannels
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import CslibFrontier.Tactic.SumRing

/-!
# Hahn–Banach SDP Strong Duality and Dual Certificates for 3-Message QIP

This module establishes the single-copy semidefinite-programming dual certificate
`Cslib.Quantum.QIP3DualCertificate` for a fixed finite-dimensional 3-message verifier `V`
([KitaevWatrous2000], [Watrous2008]).

Building on the primal feasibility bound `re_trace_le_sqrt_of_block_posSemidef` in
`CslibFrontier/Computability/Complexity/Classes/QIP/Amplification/PrimalChannels.lean`, we prove
that the block-SDP cone `qip3BlockCone` is closed and convex while `K₁ × K₂ × {λ}` is compact and
convex. For every `λ > √s`, geometric Hahn–Banach separation produces a separating real linear
functional; Riesz representation on Hermitian matrices and a Schur-complement shift upgrade it to
strictly positive definite matrices `(Z₁, Z₂)` with `Z₂⁻¹ ≼ Z₁` and `μ₁ * μ₂ ≤ λ ^ 2`.

## Main definitions

* `Cslib.Quantum.QIP3DualCertificate`: strictly positive definite SDP dual certificate
  `(Z₁, Z₂, μ₁, μ₂)` with `Z₂⁻¹ ≼ Z₁`.

## Main results

* `Cslib.Quantum.exists_dual_witness`: whenever `qipUnitaryValue V ≤ s` and `√s < λ`, there
  exists `w : QIP3DualCertificate V` with `w.μ₁ * w.μ₂ ≤ λ ^ 2`.

## Implementation notes

The separating functional on `(VReg → VReg → ℂ) × (VReg → VReg → ℂ) × ℝ` is decomposed via
`LinearMap.inl` and `LinearMap.inr` rather than ad-hoc linear-map constructors, and its
Hermitian Riesz weights are bundled into `BlockConeRieszWeights` to avoid deeply nested
existential tuples. Matrix inverses and positive-definite perturbation lemmas reuse Mathlib's
`Matrix.PosDef.inv`, `Matrix.PosDef.isUnit`, and `Matrix.PosDef.posSemidef_add` directly.

## References

* [A. Kitaev, J. Watrous, *Parallelization, Amplification, and Exponential Time Simulation of
  Quantum Interactive Proof Systems*][KitaevWatrous2000]
* [J. Watrous, *Quantum Computational Complexity*][Watrous2008]
* [J. Watrous, *The Theory of Quantum Information*][Watrous2018]
-/

public section

namespace Cslib.Quantum

open Finset Matrix
open scoped Kronecker InnerProductSpace ComplexOrder MatrixOrder

section HahnBanachDual

variable {VReg MReg : Type*} [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]

/-- Compactness of the set of density matrices in `ι → ι → ℂ`. -/
private theorem isCompact_densityMatrices {ι : Type*} [Fintype ι] :
    IsCompact {ρ : ι → ι → ℂ | IsDensityMatrix (Matrix.of ρ)} := by
  have hclosed : IsClosed {ρ : ι → ι → ℂ | IsDensityMatrix (Matrix.of ρ)} :=
    (Set.ext fun _ => ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩ :
        {ρ : ι → ι → ℂ | IsDensityMatrix (Matrix.of ρ)} =
          {ρ | (Matrix.of ρ).PosSemidef} ∩ {ρ | (Matrix.of ρ).trace = 1}) ▸
      (isClosed_setOfPred_posSemidef (n := ι)).inter (isClosed_eq
        (show Continuous (fun ρ : ι → ι → ℂ => (Matrix.of ρ).trace) by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
          fun_prop) continuous_const)
  refine (isCompact_closedBall (0 : ι → ι → ℂ) 1).of_isClosed_subset hclosed fun ρ hρ =>
    Metric.mem_closedBall.mpr <| (dist_zero_right _).trans_le <|
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
        (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
  have hdiag (k : ι) : (ρ k k).re ≤ 1 :=
    (by simpa [Matrix.trace] using congrArg Complex.re hρ.trace_eq_one :
        ∑ l : ι, (ρ l l).re = 1) ▸
      Finset.single_le_sum
        (fun l _ => (Complex.nonneg_iff.mp (hρ.posSemidef.diag_nonneg (i := l))).left) (mem_univ k)
  exact (hρ.posSemidef.norm_apply_le_sqrt_mul_sqrt i j).trans <| by
    simpa using mul_le_mul (Real.sqrt_le_one.mpr (hdiag i)) (Real.sqrt_le_one.mpr (hdiag j))
      (Real.sqrt_nonneg _) zero_le_one

/-- Real linear functional on `ι → ι → ℂ` represented as `Re Tr(Y * A)` on Hermitian matrices. -/
private noncomputable def rieszHermitian {ι : Type*} [DecidableEq ι]
    (g : (ι → ι → ℂ) →ₗ[ℝ] ℝ) : Matrix ι ι ℂ :=
  fun i j =>
    (((g (Matrix.single j i (1 : ℂ)) + g (Matrix.single i j (1 : ℂ))) / 2 : ℝ) : ℂ) +
      Complex.I *
        (((g (Matrix.single i j Complex.I) - g (Matrix.single j i Complex.I)) / 2 : ℝ) : ℂ)

private theorem rieszHermitian_isHermitian {ι : Type*} [DecidableEq ι]
    (g : (ι → ι → ℂ) →ₗ[ℝ] ℝ) : (rieszHermitian g).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, rieszHermitian, star_add, star_mul', Complex.star_def,
    Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private theorem re_trace_rieszHermitian_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → ι → ℂ) →ₗ[ℝ] ℝ) {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (rieszHermitian g * A).trace.re = g (fun i j => A i j) := by
  let F (i j : ι) : ℝ :=
    (A i j).re * g (Matrix.single i j 1) + (A i j).im * g (Matrix.single i j Complex.I)
  have hdecomp : (fun i j => A i j) = ∑ i : ι, ∑ j : ι,
      ((A i j).re • (fun a b => Matrix.single i j (1 : ℂ) a b) +
       (A i j).im • (fun a b => Matrix.single i j Complex.I a b)) := by
    funext i j
    simp [Matrix.single, Finset.sum_add_distrib, Complex.real_smul, ite_and, Complex.re_add_im]
  have hterm (i j : ι) : (rieszHermitian g i j * A j i).re = (F i j + F j i) / 2 := by
    simp only [rieszHermitian, F, ← hA.apply j i, Complex.star_def, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.conj_re, Complex.conj_im]
    ring
  conv_rhs => rw [hdecomp]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum, map_sum, map_add,
    map_smul, smul_eq_mul, hterm, add_div, Finset.sum_add_distrib, ← Finset.sum_div]
  rw [show ∑ i : ι, ∑ j : ι, F j i = ∑ i : ι, ∑ j : ι, F i j from Finset.sum_comm]
  simp only [F, Finset.sum_add_distrib]
  ring

/-- Cone of triples `(A₁, A₂, t)` admitting an off-diagonal block `X` with `[[A₁, X], [Xᴴ, A₂]] ≥ 0`
and `t ≤ Re Tr(X)`. -/
private def qip3BlockCone (VReg : Type*) [Fintype VReg] :
    Set ((VReg → VReg → ℂ) × (VReg → VReg → ℂ) × ℝ) :=
  {p | ∃ X : Matrix VReg VReg ℂ,
    (block2x2 (Matrix.of p.1) (Matrix.of p.2.1) X).PosSemidef ∧ p.2.2 ≤ X.trace.re}

omit [DecidableEq VReg] in
private theorem convex_qip3BlockCone : Convex ℝ (qip3BlockCone VReg) := by
  rintro ⟨A₁, A₂, t⟩ ⟨X, hX, ht⟩ ⟨B₁, B₂, u⟩ ⟨Y, hY, hu⟩ a b ha hb _
  refine ⟨(a : ℂ) • X + (b : ℂ) • Y, ?_, ?_⟩
  · change (block2x2 ((a : ℂ) • Matrix.of A₁ + (b : ℂ) • Matrix.of B₁)
      ((a : ℂ) • Matrix.of A₂ + (b : ℂ) • Matrix.of B₂) _).PosSemidef
    rw [block2x2_add, block2x2_smul, block2x2_smul]
    exact (hX.smul (Complex.zero_le_real.mpr ha)).add (hY.smul (Complex.zero_le_real.mpr hb))
  · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, Matrix.trace_add, Matrix.trace_smul,
      Complex.add_re, Complex.re_ofReal_mul]
    nlinarith

omit [DecidableEq VReg] in
private theorem isClosed_qip3BlockCone : IsClosed (qip3BlockCone VReg) := by
  rw [← isSeqClosed_iff_isClosed]
  rintro seq ⟨A₁, A₂, t⟩ hseq htend
  choose Xseq hXpsd hXt using hseq
  have hA1 := (continuous_fst.tendsto _).comp htend
  have hA2 := ((continuous_fst.comp continuous_snd).tendsto _).comp htend
  have ht := ((continuous_snd.comp continuous_snd).tendsto _).comp htend
  obtain ⟨M₁, hM₁⟩ := hA1.cauchySeq.isBounded_range.subset_closedBall 0
  obtain ⟨M₂, hM₂⟩ := hA2.cauchySeq.isBounded_range.subset_closedBall 0
  have hX_mem (n : ℕ) : (fun i j => Xseq n i j) ∈
      Metric.closedBall (0 : VReg → VReg → ℂ) (Real.sqrt M₁ * Real.sqrt M₂) := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
    refine fun i => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    have hbd {f : ℕ → VReg → VReg → ℂ} {C : ℝ}
        (hC : Set.range f ⊆ Metric.closedBall 0 C) (k : VReg) : (f n k k).re ≤ C :=
      (Complex.re_le_norm _).trans ((norm_le_pi_norm _ k).trans
        ((norm_le_pi_norm _ k).trans (by simpa [dist_zero_right] using hC ⟨n, rfl⟩)))
    exact ((hXpsd n).norm_apply_le_sqrt_mul_sqrt (false, i) (true, j)).trans
      (mul_le_mul (Real.sqrt_le_sqrt (hbd hM₁ i)) (Real.sqrt_le_sqrt (hbd hM₂ j))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  obtain ⟨Xlim, -, φ, hφ_mono, hX_tend⟩ :=
    (isCompact_closedBall (0 : VReg → VReg → ℂ) _).tendsto_subseq hX_mem
  refine ⟨Matrix.of Xlim,
    isClosed_setOfPred_posSemidef.mem_of_tendsto
      (((show Continuous (fun q : (VReg → VReg → ℂ) × (VReg → VReg → ℂ) × (VReg → VReg → ℂ) =>
          (block2x2 (Matrix.of q.1) (Matrix.of q.2.1) (Matrix.of q.2.2) :
            (Bool × VReg) → (Bool × VReg) → ℂ)) by
          refine continuous_pi fun ⟨b₁, i⟩ => continuous_pi fun ⟨b₂, j⟩ => ?_
          cases b₁ <;> cases b₂ <;> simp only [block2x2, Matrix.of_apply, conjTranspose_apply] <;>
            fun_prop).tendsto _).comp
        ((hA1.comp hφ_mono.tendsto_atTop).prodMk_nhds
          ((hA2.comp hφ_mono.tendsto_atTop).prodMk_nhds hX_tend)))
      (Filter.Eventually.of_forall fun n => hXpsd (φ n)),
    le_of_tendsto_of_tendsto (ht.comp hφ_mono.tendsto_atTop)
      (((show Continuous (fun X : VReg → VReg → ℂ => (Matrix.of X).trace.re) by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, Complex.re_sum]
          fun_prop).tendsto _).comp hX_tend)
      (Filter.Eventually.of_forall fun n => hXt (φ n))⟩

private theorem convex_qip3StateSet1 (V : QIPVerifier 3 VReg MReg) :
    Convex ℝ {ρ : VReg → VReg → ℂ | Matrix.of ρ ∈ qip3StateSet1 V} := by
  rintro ρ₁ ⟨σ₁, hσ₁, h1⟩ ρ₂ ⟨σ₂, hσ₂, h2⟩ a b ha hb hab
  refine ⟨(a : ℂ) • σ₁ + (b : ℂ) • σ₂,
    ⟨(hσ₁.posSemidef.smul (Complex.zero_le_real.mpr ha)).add
        (hσ₂.posSemidef.smul (Complex.zero_le_real.mpr hb)), by
      simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, hσ₁.trace_eq_one,
        hσ₂.trace_eq_one, mul_one, ← Complex.ofReal_add, hab, Complex.ofReal_one]⟩, ?_⟩
  simp only [qip3Channel1, kronecker_add, kronecker_smul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, partialTraceRight_add, partialTraceRight_smul]
  rw [← qip3Channel1, ← qip3Channel1, h1, h2]
  rfl

private theorem convex_qip3StateSet2 (V : QIPVerifier 3 VReg MReg) :
    Convex ℝ {ρ : VReg → VReg → ℂ | Matrix.of ρ ∈ qip3StateSet2 V} := by
  rintro ρ₁ ⟨τ₁, ⟨hτ₁, hacc₁⟩, h1⟩ ρ₂ ⟨τ₂, ⟨hτ₂, hacc₂⟩, h2⟩ a b ha hb hab
  refine ⟨(a : ℂ) • τ₁ + (b : ℂ) • τ₂,
    ⟨⟨(hτ₁.posSemidef.smul (Complex.zero_le_real.mpr ha)).add
        (hτ₂.posSemidef.smul (Complex.zero_le_real.mpr hb)), by
      simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, hτ₁.trace_eq_one,
        hτ₂.trace_eq_one, mul_one, ← Complex.ofReal_add, hab, Complex.ofReal_one]⟩, by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hacc₁, hacc₂]⟩,
    ?_⟩
  simp only [qip3Channel2, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    partialTraceRight_add, partialTraceRight_smul]
  rw [← qip3Channel2, ← qip3Channel2, h1, h2]
  rfl

private theorem isCompact_qip3StateSet1 (V : QIPVerifier 3 VReg MReg) :
    IsCompact {ρ : VReg → VReg → ℂ | Matrix.of ρ ∈ qip3StateSet1 V} :=
  isCompact_densityMatrices.image
    (f := fun σ : MReg → MReg → ℂ => (qip3Channel1 V (Matrix.of σ) : VReg → VReg → ℂ)) <|
    continuous_pi fun _ => continuous_pi fun _ => by
      simp only [qip3Channel1, partialTraceRight_apply, Matrix.mul_apply, kroneckerMap_apply,
        Matrix.of_apply]
      fun_prop

private theorem isCompact_qip3StateSet2 (V : QIPVerifier 3 VReg MReg) :
    IsCompact {ρ : VReg → VReg → ℂ | Matrix.of ρ ∈ qip3StateSet2 V} :=
  ((Set.ext fun _ => ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩ :
      {τ : (VReg × MReg) → (VReg × MReg) → ℂ | IsAcceptingDensity V (Matrix.of τ)} =
        {τ | IsDensityMatrix (Matrix.of τ)} ∩
          {τ | ((qip3AccProj V * Matrix.of τ * qip3AccProj V) :
            (VReg × MReg) → (VReg × MReg) → ℂ) = τ}) ▸
    isCompact_densityMatrices.inter_right (isClosed_eq
      (show Continuous (fun τ : (VReg × MReg) → (VReg × MReg) → ℂ =>
          ((qip3AccProj V * Matrix.of τ * qip3AccProj V) : (VReg × MReg) → (VReg × MReg) → ℂ)) by
        refine continuous_pi fun _ => continuous_pi fun _ => ?_
        simp only [Matrix.mul_apply, Matrix.of_apply]
        fun_prop) continuous_id)).image
    (f := fun τ : (VReg × MReg) → (VReg × MReg) → ℂ =>
      (qip3Channel2 V (Matrix.of τ) : VReg → VReg → ℂ)) <|
    continuous_pi fun _ => continuous_pi fun _ => by
      simp only [qip3Channel2, partialTraceRight_apply, Matrix.mul_apply, Matrix.of_apply]
      fun_prop

/-- Positive semidefinite Riesz weights `(W₁, W₂, α)` representing a linear functional
nonpositive on `qip3BlockCone VReg`. -/
private structure BlockConeRieszWeights (VReg : Type*) [Fintype VReg]
    (f : ((VReg → VReg → ℂ) × (VReg → VReg → ℂ) × ℝ) →ₗ[ℝ] ℝ) where
  W₁ : Matrix VReg VReg ℂ
  W₂ : Matrix VReg VReg ℂ
  α : ℝ
  posSemidef₁ : W₁.PosSemidef
  posSemidef₂ : W₂.PosSemidef
  alpha_nonneg : 0 ≤ α
  eval_hermitian :
    ∀ {A₁ A₂ : VReg → VReg → ℂ},
      (Matrix.of A₁).IsHermitian → (Matrix.of A₂).IsHermitian → ∀ t : ℝ,
      f (A₁, A₂, t) = α * t - (W₁ * Matrix.of A₁).trace.re - (W₂ * Matrix.of A₂).trace.re
  quad_bound :
    ∀ x y : VReg → ℂ,
      α * (star y ⬝ᵥ x).re ≤ (star x ⬝ᵥ (W₁ *ᵥ x)).re + (star y ⬝ᵥ (W₂ *ᵥ y)).re

omit [DecidableEq VReg] in
/-- Extract positive semidefinite Riesz weights `(W₁, W₂, α)` representing a real linear functional
that is nonpositive on `qip3BlockCone VReg`. -/
private theorem riesz_of_blockCone_functional
    (f : ((VReg → VReg → ℂ) × (VReg → VReg → ℂ) × ℝ) →ₗ[ℝ] ℝ)
    (hf : ∀ a ∈ qip3BlockCone VReg, f a ≤ 0) :
    Nonempty (BlockConeRieszWeights VReg f) := by
  classical
  let E₁ := VReg → VReg → ℂ
  let g₁ : E₁ →ₗ[ℝ] ℝ := -f.comp (LinearMap.inl ℝ E₁ (E₁ × ℝ))
  let g₂ : E₁ →ₗ[ℝ] ℝ := -f.comp ((LinearMap.inr ℝ E₁ (E₁ × ℝ)).comp (LinearMap.inl ℝ E₁ ℝ))
  let α : ℝ := f (0, 0, 1)
  let W₁ : Matrix VReg VReg ℂ := rieszHermitian g₁
  let W₂ : Matrix VReg VReg ℂ := rieszHermitian g₂
  have hf_eval {A₁ A₂ : E₁} (hA₁ : (Matrix.of A₁).IsHermitian)
      (hA₂ : (Matrix.of A₂).IsHermitian) (t : ℝ) :
      f (A₁, A₂, t) = α * t - (W₁ * Matrix.of A₁).trace.re - (W₂ * Matrix.of A₂).trace.re := by
    rw [show (A₁, A₂, t) = (A₁, (0 : E₁), (0 : ℝ)) + ((0 : E₁), A₂, (0 : ℝ)) +
        t • ((0 : E₁), (0 : E₁), (1 : ℝ)) by simp, map_add, map_add, map_smul, smul_eq_mul,
      re_trace_rieszHermitian_mul g₁ hA₁, re_trace_rieszHermitian_mul g₂ hA₂]
    change _ = α * t - -f (A₁, 0, 0) - -f (0, A₂, 0)
    ring
  have htr_outer (W : Matrix VReg VReg ℂ) (x : VReg → ℂ) :
      (W * Matrix.of (vecMulVec x (star x))).trace = star x ⬝ᵥ (W *ᵥ x) := by
    change (W * vecMulVec x (star x)).trace = _
    sum_ring [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec_apply,
      dotProduct, Matrix.mulVec, Pi.star_apply]
  have hquad (x y : VReg → ℂ) :
      α * (star y ⬝ᵥ x).re ≤ (star x ⬝ᵥ (W₁ *ᵥ x)).re + (star y ⬝ᵥ (W₂ *ᵥ y)).re := by
    have hle := hf (vecMulVec x (star x), vecMulVec y (star y), (star y ⬝ᵥ x).re)
      ⟨vecMulVec x (star y), posSemidef_block2x2_outer x y, le_of_eq <| congrArg Complex.re <| by
        sum_ring [Matrix.trace, Matrix.diag_apply, vecMulVec_apply, dotProduct, Pi.star_apply]⟩
    rw [hf_eval (A₁ := vecMulVec x (star x)) (A₂ := vecMulVec y (star y))
      (posSemidef_vecMulVec_self_star x).isHermitian
      (posSemidef_vecMulVec_self_star y).isHermitian, htr_outer, htr_outer] at hle
    linarith
  have hα_nonneg : 0 ≤ α := by
    have hle := hf ((-1 : ℝ) • ((0 : E₁), (0 : E₁), (1 : ℝ)))
      ⟨0, by simpa [block2x2_zero] using PosSemidef.zero (R := ℂ) (n := Bool × VReg), by simp⟩
    rw [map_smul, smul_eq_mul] at hle
    linarith
  exact ⟨⟨W₁, W₂, α,
    Matrix.PosSemidef.of_re_dotProduct_mulVec_nonneg (rieszHermitian_isHermitian g₁)
      fun x => by simpa using hquad x 0,
    Matrix.PosSemidef.of_re_dotProduct_mulVec_nonneg (rieszHermitian_isHermitian g₂)
      fun y => by simpa using hquad 0 y,
    hα_nonneg, fun h1 h2 t => hf_eval h1 h2 t, hquad⟩⟩

/-- Schur-complement domination: if `Y₁, Y₂` are positive definite and
`Re⟨y, x⟩ ≤ Re⟨x, Y₁ x⟩ + Re⟨y, Y₂ y⟩` for all `x, y`, then `2 Y₁ - (2 Y₂)⁻¹ ≽ 0`. -/
private theorem posDef_double_sub_inv_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Y₁ Y₂ : Matrix ι ι ℂ} (hY₁ : Y₁.PosDef) (hY₂ : Y₂.PosDef)
    (hquad : ∀ x y : ι → ℂ,
      (star y ⬝ᵥ x).re ≤ (star x ⬝ᵥ (Y₁ *ᵥ x)).re + (star y ⬝ᵥ (Y₂ *ᵥ y)).re) :
    ((2 : ℂ) • Y₁ - ((2 : ℂ) • Y₂)⁻¹).PosSemidef := by
  have h2 : (0 : ℂ) < 2 := Complex.zero_lt_real.mpr two_pos
  have hZ₂ : ((2 : ℂ) • Y₂).PosDef := hY₂.smul h2
  refine Matrix.PosSemidef.of_re_dotProduct_mulVec_nonneg
    ((hY₁.smul h2).isHermitian.sub hZ₂.inv.isHermitian) fun x => ?_
  let y : ι → ℂ := ((2 : ℂ) • Y₂)⁻¹ *ᵥ x
  have h2y : (2 : ℂ) • (Y₂ *ᵥ y) = x := by
    rw [← Matrix.smul_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hZ₂.isUnit), Matrix.one_mulVec]
  have hyx : star y ⬝ᵥ x = star x ⬝ᵥ (((2 : ℂ) • Y₂)⁻¹ *ᵥ x) := by
    rw [Matrix.star_mulVec, dotProduct_mulVec, hZ₂.inv.isHermitian.eq]
  have hre2 : (star y ⬝ᵥ x).re = 2 * (star y ⬝ᵥ (Y₂ *ᵥ y)).re := by
    simpa [dotProduct_smul] using congrArg Complex.re (congrArg (star y ⬝ᵥ ·) h2y.symm)
  rw [RCLike.re_to_complex, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, ← hyx,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    show ((2 : ℂ) * (star x ⬝ᵥ (Y₁ *ᵥ x))).re = 2 * (star x ⬝ᵥ (Y₁ *ᵥ x)).re by simp]
  linarith [hquad x y]

/-- A strictly positive definite SDP dual certificate for a 3-message QIP verifier `V`,
witnessing `qipUnitaryValue V ≤ μ₁ * μ₂` and lifting multiplicatively to `k`-fold parallel
repetition. -/
structure QIP3DualCertificate (V : QIPVerifier 3 VReg MReg) where
  /-- Dual weight on the round-1 verifier state set `qip3StateSet1 V`. -/
  Z₁ : Matrix VReg VReg ℂ
  /-- Dual weight on the accepting-round verifier state set `qip3StateSet2 V`. -/
  Z₂ : Matrix VReg VReg ℂ
  /-- Strict positive definiteness of `Z₁`. -/
  posDef₁ : Z₁.PosDef
  /-- Strict positive definiteness of `Z₂`. -/
  posDef₂ : Z₂.PosDef
  /-- Upper bound on `Re Tr(Z₁ ρ₁)` over `qip3StateSet1 V`. -/
  μ₁ : ℝ
  /-- Upper bound on `Re Tr(Z₂ ρ₂)` over `qip3StateSet2 V`. -/
  μ₂ : ℝ
  /-- Strict positivity of `μ₁`. -/
  pos₁ : 0 < μ₁
  /-- Strict positivity of `μ₂`. -/
  pos₂ : 0 < μ₂
  /-- Operator domination `Z₂⁻¹ ≼ Z₁`. -/
  dom : (Z₁ - Z₂⁻¹).PosSemidef
  /-- Dual feasibility on `qip3StateSet1 V`. -/
  bound₁ : ∀ ρ₁ ∈ qip3StateSet1 V, (Z₁ * ρ₁).trace.re ≤ μ₁
  /-- Dual feasibility on `qip3StateSet2 V`. -/
  bound₂ : ∀ ρ₂ ∈ qip3StateSet2 V, (Z₂ * ρ₂).trace.re ≤ μ₂

/-- Construct a strictly positive definite `QIP3DualCertificate` with `μ₁ * μ₂ ≤ lam ^ 2` from
separating PSD weights `(W₁, W₂, α)` with `0 < α` and strict separation margin `0 < v`. -/
private theorem dualWitness_of_separating_weights (V : QIPVerifier 3 VReg MReg)
    {W₁ W₂ : Matrix VReg VReg ℂ} (hW1 : W₁.PosSemidef) (hW2 : W₂.PosSemidef)
    {α v lam : ℝ} (hα : 0 < α) (hv : 0 < v)
    {ρ₁₀ ρ₂₀ : Matrix VReg VReg ℂ} (h1₀ : ρ₁₀ ∈ qip3StateSet1 V) (h2₀ : ρ₂₀ ∈ qip3StateSet2 V)
    (hdm1 : ∀ ρ₁ ∈ qip3StateSet1 V, IsDensityMatrix ρ₁)
    (hdm2 : ∀ ρ₂ ∈ qip3StateSet2 V, IsDensityMatrix ρ₂)
    (hquad : ∀ x y : VReg → ℂ,
      α * (star y ⬝ᵥ x).re ≤ (star x ⬝ᵥ (W₁ *ᵥ x)).re + (star y ⬝ᵥ (W₂ *ᵥ y)).re)
    (hsep : ∀ ρ₁ ∈ qip3StateSet1 V, ∀ ρ₂ ∈ qip3StateSet2 V,
      v < α * lam - (W₁ * ρ₁).trace.re - (W₂ * ρ₂).trace.re) :
    ∃ w : QIP3DualCertificate V, w.μ₁ * w.μ₂ ≤ lam ^ 2 := by
  let ε : ℝ := (v / α) / 4
  have hε_pos : 0 < ε := by positivity
  let Y₁ : Matrix VReg VReg ℂ := ((α⁻¹ : ℝ) : ℂ) • W₁ + (ε : ℂ) • 1
  let Y₂ : Matrix VReg VReg ℂ := ((α⁻¹ : ℝ) : ℂ) • W₂ + (ε : ℂ) • 1
  have hpd {W : Matrix VReg VReg ℂ} (hW : W.PosSemidef) :
      (((α⁻¹ : ℝ) : ℂ) • W + (ε : ℂ) • (1 : Matrix VReg VReg ℂ)).PosDef :=
    Matrix.PosDef.posSemidef_add
      (hW.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hα.le)))
      (Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr hε_pos))
  have hshift_quad (W : Matrix VReg VReg ℂ) (x : VReg → ℂ) :
      (star x ⬝ᵥ (W *ᵥ x)).re ≤
        α * (star x ⬝ᵥ ((((α⁻¹ : ℝ) : ℂ) • W + (ε : ℂ) • 1) *ᵥ x)).re := by
    have hxx : 0 ≤ (star x ⬝ᵥ x).re := by
      simpa only [Matrix.one_mulVec, RCLike.re_to_complex] using
        Matrix.PosSemidef.one.re_dotProduct_nonneg x
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]
    nlinarith [mul_nonneg hε_pos.le hxx]
  have hshift_tr (W ρ : Matrix VReg VReg ℂ) (hρ : IsDensityMatrix ρ) :
      ((((α⁻¹ : ℝ) : ℂ) • W + (ε : ℂ) • 1) * ρ).trace.re = α⁻¹ * (W * ρ).trace.re + ε := by
    simp [Matrix.add_mul, hρ.trace_eq_one]
  have hY_sum_le : ∀ ρ₁ ∈ qip3StateSet1 V, ∀ ρ₂ ∈ qip3StateSet2 V,
      (Y₁ * ρ₁).trace.re + (Y₂ * ρ₂).trace.re ≤ lam := fun ρ₁ h1 ρ₂ h2 => by
    rw [hshift_tr W₁ _ (hdm1 ρ₁ h1), hshift_tr W₂ _ (hdm2 ρ₂ h2)]
    refine le_of_mul_le_mul_left ?_ hα
    dsimp only [ε]
    field_simp [hα.ne']
    linarith [hsep ρ₁ h1 ρ₂ h2]
  let s₁ : ℝ := sSup ((fun ρ₁ => (Y₁ * ρ₁).trace.re) '' qip3StateSet1 V)
  have hs₁_ge {ρ₁} (h1 : ρ₁ ∈ qip3StateSet1 V) : (Y₁ * ρ₁).trace.re ≤ s₁ :=
    le_csSup ⟨lam, by
      rintro _ ⟨ρ, hρ, rfl⟩
      have : 0 ≤ (Y₂ * ρ₂₀).trace.re :=
        (hpd hW2).posSemidef.re_trace_mul_nonneg (hdm2 ρ₂₀ h2₀).posSemidef
      linarith [hY_sum_le ρ hρ ρ₂₀ h2₀]⟩ ⟨ρ₁, h1, rfl⟩
  have hs₂_ge {ρ₂} (h2 : ρ₂ ∈ qip3StateSet2 V) : (Y₂ * ρ₂).trace.re ≤ lam - s₁ := by
    have : s₁ ≤ lam - (Y₂ * ρ₂).trace.re :=
      csSup_le ⟨_, ρ₁₀, h1₀, rfl⟩ fun _ ⟨ρ₁, h1, hr⟩ => hr ▸ by linarith [hY_sum_le ρ₁ h1 ρ₂ h2]
    linarith
  have hpos_tr {W ρ : Matrix VReg VReg ℂ} (hW : W.PosSemidef) (hρ : IsDensityMatrix ρ) :
      0 < ((((α⁻¹ : ℝ) : ℂ) • W + (ε : ℂ) • 1) * ρ).trace.re := by
    have : 0 ≤ (W * ρ).trace.re := hW.re_trace_mul_nonneg hρ.posSemidef
    rw [hshift_tr W ρ hρ]
    positivity
  have htwo_tr (Y ρ : Matrix VReg VReg ℂ) :
      (((2 : ℂ) • Y) * ρ).trace.re = 2 * (Y * ρ).trace.re := by
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, sub_zero]
  refine ⟨⟨(2 : ℂ) • Y₁, (2 : ℂ) • Y₂, (hpd hW1).smul (Complex.zero_lt_real.mpr two_pos),
    (hpd hW2).smul (Complex.zero_lt_real.mpr two_pos), 2 * s₁, 2 * (lam - s₁),
    by linarith [(hpos_tr hW1 (hdm1 ρ₁₀ h1₀)).trans_le (hs₁_ge h1₀)],
    by linarith [(hpos_tr hW2 (hdm2 ρ₂₀ h2₀)).trans_le (hs₂_ge h2₀)],
    posDef_double_sub_inv_posSemidef (hpd hW1) (hpd hW2) fun x y => le_of_mul_le_mul_left
      (by linarith [hquad x y, hshift_quad W₁ x, hshift_quad W₂ y]) hα,
    fun ρ₁ h1 => (htwo_tr Y₁ ρ₁).trans_le (mul_le_mul_of_nonneg_left (hs₁_ge h1) two_pos.le),
    fun ρ₂ h2 => (htwo_tr Y₂ ρ₂).trans_le (mul_le_mul_of_nonneg_left (hs₂_ge h2) two_pos.le)⟩, ?_⟩
  change (2 * s₁) * (2 * (lam - s₁)) ≤ lam ^ 2
  nlinarith [sq_nonneg (2 * s₁ - lam)]

/-- **Hahn–Banach dual certificate for a 3-message QIP verifier**: if `qipUnitaryValue V ≤ s`,
then for every `λ > √s` there exists a strictly positive definite dual certificate
`w : QIP3DualCertificate V` with `w.μ₁ * w.μ₂ ≤ λ ^ 2`. -/
theorem exists_dual_witness (V : QIPVerifier 3 VReg MReg)
    {s lam : ℝ} (hs : qipUnitaryValue V ≤ s) (hlam : Real.sqrt s < lam) :
    ∃ w : QIP3DualCertificate V, w.μ₁ * w.μ₂ ≤ lam ^ 2 := by
  let Bset : Set ((VReg → VReg → ℂ) × (VReg → VReg → ℂ) × ℝ) :=
    {ρ : VReg → VReg → ℂ | Matrix.of ρ ∈ qip3StateSet1 V} ×ˢ
      ({ρ : VReg → VReg → ℂ | Matrix.of ρ ∈ qip3StateSet2 V} ×ˢ {lam})
  obtain ⟨f, u, v, hfA, huv, hfB⟩ :=
    geometric_hahn_banach_closed_compact (convex_qip3BlockCone (VReg := VReg))
      (isClosed_qip3BlockCone (VReg := VReg))
      ((convex_qip3StateSet1 V).prod ((convex_qip3StateSet2 V).prod (convex_singleton lam)))
      ((isCompact_qip3StateSet1 V).prod ((isCompact_qip3StateSet2 V).prod isCompact_singleton))
      (Set.disjoint_left.mpr fun ⟨_, _, _⟩ ⟨_, hX, ht⟩ ⟨h1, h2, hlam_eq⟩ => by
        subst hlam_eq
        linarith [re_trace_le_sqrt_of_block_posSemidef V hs h1 h2 hX])
  have hfA_le_zero : ∀ a ∈ qip3BlockCone VReg, f a ≤ 0 := by
    rintro ⟨A₁, A₂, t⟩ ⟨X, hX, ht⟩
    by_contra! hpos
    let r : ℝ := (max u 0 + 1) / f (A₁, A₂, t)
    have hr_pos : 0 < r := div_pos (by linarith [le_max_right u 0]) hpos
    have hlt := hfA (r • (A₁, A₂, t)) ⟨(r : ℂ) • X, by
      change (block2x2 ((r : ℂ) • Matrix.of A₁) ((r : ℂ) • Matrix.of A₂) _).PosSemidef
      rw [block2x2_smul]
      exact hX.smul (Complex.zero_le_real.mpr hr_pos.le), by
      simp only [Prod.smul_snd, smul_eq_mul, Matrix.trace_smul, Complex.re_ofReal_mul]
      exact mul_le_mul_of_nonneg_left ht hr_pos.le⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at hlt
    linarith [le_max_left u 0]
  have hv_pos : 0 < v := by
    simpa using (hfA 0 ⟨0, block2x2_zero (ι := VReg) ▸ PosSemidef.zero, by simp⟩).trans huv
  obtain ⟨rw_w⟩ := riesz_of_blockCone_functional f.toLinearMap hfA_le_zero
  by_cases hBne : Bset.Nonempty
  · obtain ⟨⟨ρ₁₀, ρ₂₀, _⟩, h1₀, h2₀, _⟩ := hBne
    dsimp only at h1₀ h2₀
    have hdm1 : ∀ ρ₁ ∈ qip3StateSet1 V, IsDensityMatrix ρ₁ :=
      fun _ ⟨_, hσ, h⟩ => h ▸ isDensityMatrix_qip3Channel1 V hσ
    have hdm2 : ∀ ρ₂ ∈ qip3StateSet2 V, IsDensityMatrix ρ₂ :=
      fun _ ⟨_, ⟨hτ, _⟩, h⟩ => h ▸ isDensityMatrix_qip3Channel2 V hτ
    have hsep : ∀ ρ₁ ∈ qip3StateSet1 V, ∀ ρ₂ ∈ qip3StateSet2 V,
        v < rw_w.α * lam - (rw_w.W₁ * ρ₁).trace.re - (rw_w.W₂ * ρ₂).trace.re := fun ρ₁ h1 ρ₂ h2 =>
      (hfB (ρ₁, ρ₂, lam) ⟨h1, h2, rfl⟩).trans_eq <|
        rw_w.eval_hermitian (hdm1 ρ₁ h1).posSemidef.isHermitian
          (hdm2 ρ₂ h2).posSemidef.isHermitian lam
    have hα_pos : 0 < rw_w.α := by
      by_contra hle
      have h1 : 0 ≤ (rw_w.W₁ * Matrix.of ρ₁₀).trace.re :=
        rw_w.posSemidef₁.re_trace_mul_nonneg (hdm1 _ h1₀).posSemidef
      have h2 : 0 ≤ (rw_w.W₂ * Matrix.of ρ₂₀).trace.re :=
        rw_w.posSemidef₂.re_trace_mul_nonneg (hdm2 _ h2₀).posSemidef
      linarith [hsep (Matrix.of ρ₁₀) h1₀ (Matrix.of ρ₂₀) h2₀,
        mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle)
          (lt_of_le_of_lt (Real.sqrt_nonneg s) hlam).le]
    exact dualWitness_of_separating_weights V rw_w.posSemidef₁ rw_w.posSemidef₂ hα_pos hv_pos
      h1₀ h2₀ hdm1 hdm2 rw_w.quad_bound hsep
  · have hdom : (1 - (1 : Matrix VReg VReg ℂ)⁻¹).PosSemidef := by
      rw [inv_one, sub_self]
      exact PosSemidef.zero
    refine ⟨⟨1, 1, Matrix.PosDef.one, Matrix.PosDef.one, 1, lam ^ 2, zero_lt_one,
      sq_pos_of_pos (lt_of_le_of_lt (Real.sqrt_nonneg s) hlam), hdom,
      fun _ ⟨_, hσ, h1⟩ => by
        rw [← h1, Matrix.one_mul, (isDensityMatrix_qip3Channel1 V hσ).trace_eq_one, Complex.one_re],
      fun ρ₂ h2 => False.elim <| hBne ⟨(qip3Channel1 V (pureState (ket V.m0)), ρ₂, lam),
        ⟨_, isDensityMatrix_pureState (norm_ket _), rfl⟩, h2, rfl⟩⟩, by rw [one_mul]⟩

end HahnBanachDual

end Cslib.Quantum
