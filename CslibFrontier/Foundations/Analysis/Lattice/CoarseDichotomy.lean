/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Lattice.NormalizedDet
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing
import CslibFrontier.Tactic.LinarithCast

/-!
# Coarse dichotomy and lattice restart bounds

This module formalizes the tensor-space primal/dual dichotomy and restart-operator geometry of
Section 7.2 of Anthropic, *Public-key encryption from GapSVP within Õ(n), classically* (2026)
(Proposition 7.3 and Lemma 7.5), together with their bridge to `ZLattice.minNormalizedDet` and
`ZLattice.minimum` on row-generated lattices (`ZLattice.CoarseDichotomy.rowLattice`).

Given a positive semidefinite operator `Q` on `ℝⁿ ⊗ ℝᶠ` (`Matrix (Fin n × Fin f) (Fin n × Fin f) ℝ`)
and a slack threshold `Ψ`, the projected subgradient method (`prop_dichotomy`, Proposition 7.3)
establishes that either:

* **Primal**: there exists `0 ⪯ S ⪯ I` with `tr₁ S ⪯ 2 f I` and `tr((I - Q) S) ≥ Ψ / 2`; or
* **Dual**: there exists `Z ⪰ 0` with `f tr Z + tr((I - Q - I ⊗ Z)₊) ≤ Ψ`.

In the dual case, forming `Υ = tr₂((I - Q - I ⊗ Z)₊)` and the stretch operator
`P = I + (I - b_*⁻¹ Υ)₊` (`stretch`) yields:

* **Lemma 7.5(a)** (`lo_dim`, `aboveEigenspace_eq`): the high-eigenvalue subspace
  `𝒜 = span{v | Υ v = μ v, μ > b_*/2}` has dimension at most `f / (50 h)` (and equals the span of
  eigenvectors of `P` with eigenvalue below `3/2`), `P ⪰ I`, and `‖P w‖ ≥ (3/2) ‖w‖` on `𝒜ᗮ`.
* **Lemma 7.5(b)** (`lo_short`): for a unit vector `u` and a subspace `𝓕 ⊆ ℝᶠ` of dimension at
  least `d₁ = ⌈f / h⌉`, if `Q` is at most `1 / (2 t²)` on rank-one tensors `u ⊗ z` for every unit
  vector `z ∈ 𝓕`, then `‖Υ‖ ≥ b_*` and `‖P u‖² ≤ 1 + 12 / t²`.
* **Approximate restarts and lattice bridge** (`DualStep.restart`,
  `minNormalizedDet_le_rowLattice_mul_transpose`, `dualStep_restart_short_vector`): any restart
  `P' ⪰ P` within operator-norm error `ς` preserves `P' ⪰ I`, expands `𝒜ᗮ`, cannot decrease
  `ZLattice.minNormalizedDet` on the transformed row lattice `B P'ᵀ`, and controls the norm of
  short flat lattice vectors across restarts.

## Main definitions

* `ZLattice.CoarseDichotomy.slack`: the tensor-space slack operator `I - Q - I ⊗ Z`.
* `ZLattice.CoarseDichotomy.Primal`, `ZLattice.CoarseDichotomy.Dual`: primal and dual certificates
  of Proposition 7.3 (requiring `Q.IsHermitian`).
* `ZLattice.CoarseDichotomy.projZ`: Frobenius projection onto `{Z ⪰ 0 | ‖Z‖_F ≤ 2 n}`
  (evaluating to `0` at `n = 0`).
* `ZLattice.CoarseDichotomy.ups`, `ZLattice.CoarseDichotomy.stretch`: the partial-trace operator
  `Υ = tr₂((I - Q - I ⊗ Z)₊)` and stretch matrix `I + (I - b_*⁻¹ Υ)₊`.
* `ZLattice.CoarseDichotomy.aboveEigenspace`, `ZLattice.CoarseDichotomy.ExpandsOn`,
  `ZLattice.CoarseDichotomy.DualStep`: eigenspace, expansion, and approximate dual-step predicates.
* `ZLattice.CoarseDichotomy.rowLattice`: the `ℤ`-lattice spanned by the rows of a real matrix.

## Main results

* `ZLattice.CoarseDichotomy.projZ_spec`, `ZLattice.CoarseDichotomy.projZ_closest`: optimality and
  non-expansiveness of the Frobenius projection onto `{Z ⪰ 0 | ‖Z‖_F ≤ 2 n}` for all `n : ℕ`.
* `ZLattice.CoarseDichotomy.regret_le`, `ZLattice.CoarseDichotomy.primal_of_regret`,
  `ZLattice.CoarseDichotomy.subgradient_method`, `ZLattice.CoarseDichotomy.prop_dichotomy`:
  projected subgradient regret bound and Proposition 7.3.
* `ZLattice.CoarseDichotomy.lo_dim`, `ZLattice.CoarseDichotomy.aboveEigenspace_eq`:
  Lemma 7.5(a).
* `ZLattice.CoarseDichotomy.lo_short`: Lemma 7.5(b).
* `ZLattice.CoarseDichotomy.DualStep.restart`: approximate restart guarantees for `P'`.
* `ZLattice.CoarseDichotomy.minNormalizedDet_le_rowLattice_mul_transpose`,
  `ZLattice.CoarseDichotomy.minNormalizedDet_le_dualStep_restart`,
  `ZLattice.CoarseDichotomy.dualStep_restart_short_vector`: lattice monotonicity of
  `ZLattice.minNormalizedDet` and short-vector norm control across restarts.

## References

* Anthropic, *Public-key encryption from GapSVP within Õ(n), classically: an adaptive reduction to
  decision LWE in dimension kn with exponential modulus* (2026), Section 7.2 (Proposition 7.3,
  Lemma 7.5) and Sections 7.3–7.4, `anthropics/formal-math` (`lattices` package, commit
  `6bb031d7ecd6f25331359cd20e5d4333f389da9b`, Apache-2.0).
-/

public section

open Matrix Finset Real Cslib.Quantum
open scoped MatrixOrder Kronecker InnerProductSpace

namespace ZLattice.CoarseDichotomy

/-! ### Parameters and partial traces -/

/-- The scale parameter `t = 16 h` of equation (7.2). -/
@[expose] def tt (h : ℕ) : ℕ := 16 * h

/-- The flat-subspace dimension threshold `d₁ = ⌈f / h⌉` of equation (7.2). -/
@[expose] def flatDim (f h : ℕ) : ℕ := ⌈(f : ℚ) / h⌉₊

/-- The half-dimension threshold `d₂ = ⌈d₁ / 2⌉` of equation (7.2). -/
@[expose] def halfFlatDim (f h : ℕ) : ℕ := ⌈(flatDim f h : ℚ) / 2⌉₊

/-- The spectral threshold `b_* = d₂ / t²` of equation (7.2). -/
@[expose] def upsThreshold (f h : ℕ) : ℚ := (halfFlatDim f h : ℚ) / (tt h : ℚ) ^ 2

/-- The dichotomy gap `Ψ = f d₁ / (200 h t²)` of equation (7.2). -/
@[expose] def dichotomyGap (f h : ℕ) : ℚ :=
  (f * flatDim f h : ℚ) / (200 * h * (tt h : ℚ) ^ 2)

private theorem le_halfFlatDim (f h : ℕ) : (flatDim f h : ℝ) / 2 ≤ halfFlatDim f h := by
  simpa [halfFlatDim] using (Rat.cast_le (K := ℝ)).mpr (Nat.le_ceil ((flatDim f h : ℚ) / 2))

private theorem flatDim_pos {f h : ℕ} (hf : 0 < f) (hh : 0 < h) : 0 < flatDim f h :=
  Nat.ceil_pos.mpr (div_pos (by exact_mod_cast hf) (by exact_mod_cast hh))

private theorem halfFlatDim_pos {f h : ℕ} (hf : 0 < f) (hh : 0 < h) : 0 < halfFlatDim f h :=
  Nat.ceil_pos.mpr (div_pos (by exact_mod_cast flatDim_pos hf hh) two_pos)

private theorem tt_pos {h : ℕ} (hh : 0 < h) : (0 : ℝ) < tt h := by
  have h1 : 0 < tt h := by
    rw [tt]
    omega
  exact_mod_cast h1

/-- Positivity of the spectral threshold `b_* = d₂ / t²` for `f, h > 0`. -/
theorem upsThreshold_pos {f h : ℕ} (hf : 0 < f) (hh : 0 < h) : (0 : ℝ) < upsThreshold f h := by
  have h1 : (0 : ℝ) < halfFlatDim f h := by exact_mod_cast halfFlatDim_pos hf hh
  have h2 : (0 : ℝ) < tt h := tt_pos hh
  simpa [upsThreshold] using div_pos h1 (pow_pos h2 2)

/-- Positivity of the dichotomy gap `Ψ = f d₁ / (200 h t²)` for `f, h > 0`. -/
theorem dichotomyGap_pos {f h : ℕ} (hf : 0 < f) (hh : 0 < h) : (0 : ℝ) < dichotomyGap f h := by
  have hf' : (0 : ℝ) < f := by exact_mod_cast hf
  have hd1 : (0 : ℝ) < flatDim f h := by exact_mod_cast flatDim_pos hf hh
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have ht : (0 : ℝ) < tt h := tt_pos hh
  simpa [dichotomyGap] using div_pos (mul_pos hf' hd1) (by positivity)

/-- The tensor-space slack operator `I - Q - I ⊗ Z` of Section 7.2. -/
@[expose] def slack {α β R : Type*} [DecidableEq α] [DecidableEq β] [CommRing R]
    (Q : Matrix (α × β) (α × β) R) (Z : Matrix β β R) : Matrix (α × β) (α × β) R :=
  1 - Q - (1 : Matrix α α R) ⊗ₖ Z

private theorem posSemidef_partialTraceLeft_real {α β : Type*} [Fintype α]
    {S : Matrix (α × β) (α × β) ℝ} (hS : S.PosSemidef) : (partialTraceLeft S).PosSemidef :=
  partialTraceLeft_eq_sum_submatrix S ▸ Matrix.posSemidef_sum _ fun _ _ => hS.submatrix _

private theorem partialTraceLeft_le {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    {S : Matrix (α × β) (α × β) ℝ} (hS : S ≤ 1) :
    partialTraceLeft S ≤ (Fintype.card α : ℝ) • (1 : Matrix β β ℝ) := by
  rw [Matrix.le_iff] at hS ⊢
  convert posSemidef_partialTraceLeft_real hS using 1
  ext a b
  by_cases hab : a = b <;> simp [partialTraceLeft_apply, hab]

/-- The slack operator `I - Q - I ⊗ Z` is Hermitian whenever `Q` and `Z` are Hermitian. -/
theorem isHermitian_slack {α β : Type*} [DecidableEq α] [DecidableEq β]
    {Q : Matrix (α × β) (α × β) ℝ} {Z : Matrix β β ℝ} (hQ : Q.IsHermitian) (hZ : Z.IsHermitian) :
    (slack Q Z).IsHermitian :=
  (Matrix.isHermitian_one.sub hQ).sub <| by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hZ.eq]

/-! ### Private spectral and Frobenius helpers -/

private theorem isHermitian_smul {ι : Type*} {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (c : ℝ) :
    (c • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.eq]

section BasicHelpers

variable {ι : Type*} [Fintype ι]

private theorem dotProduct_self_eq_norm_sq (x : ι → ℝ) :
    x ⬝ᵥ x = ‖WithLp.toLp 2 x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

private theorem orthonormal_dotProduct_self {α : Type*} {w : α → EuclideanSpace ℝ ι}
    (hw : Orthonormal ℝ w) (i : α) : (w i).ofLp ⬝ᵥ (w i).ofLp = 1 := by
  rw [dotProduct_self_eq_norm_sq, hw.1 i, one_pow]

private theorem tensor_dotProduct {α β : Type*} [Fintype α] [Fintype β]
    (a b : α → ℝ) (z : β → ℝ) :
    (fun p : α × β => a p.1 * z p.2) ⬝ᵥ (fun p => b p.1 * z p.2) = (a ⬝ᵥ b) * (z ⬝ᵥ z) := by
  simp only [dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem trace_mul_le_of_le {A B C : Matrix ι ι ℝ} (hAB : A ≤ B) (hC : C.PosSemidef) :
    (A * C).trace ≤ (B * C).trace := by
  have h0 : 0 ≤ ((B - A) * C).trace := (Matrix.le_iff.mp hAB).trace_mul_nonneg hC
  rw [Matrix.sub_mul, Matrix.trace_sub] at h0
  linarith

private theorem trace_transpose_mul_self_nonneg (A : Matrix ι ι ℝ) : 0 ≤ (Aᵀ * A).trace := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.posSemidef_conjTranspose_mul_self A).trace_nonneg

private theorem frobSq_sub_eq {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((A - B)ᵀ * (A - B)).trace = (Aᵀ * A).trace - 2 * (A * B).trace + (Bᵀ * B).trace := by
  have hAt : Aᵀ = A := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA
  have hBt : Bᵀ = B := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hB
  rw [Matrix.transpose_sub, hAt, hBt, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm B A]
  ring

private theorem trace_mul_le_sqrt_frobSq {A B : Matrix ι ι ℝ} (hB : B.IsHermitian) :
    (A * B).trace ≤ √(Aᵀ * A).trace * √(Bᵀ * B).trace := by
  have hsq := Matrix.sq_re_trace_mul_conjTranspose_le A B
  rw [Matrix.trace_mul_comm A Aᴴ, Matrix.trace_mul_comm B Bᴴ] at hsq
  nth_rw 1 [hB.eq] at hsq
  simp only [RCLike.re_to_real, Matrix.conjTranspose_eq_transpose_of_trivial] at hsq
  rw [← Real.sqrt_mul (trace_transpose_mul_self_nonneg A)]
  exact Real.le_sqrt_of_sq_le hsq

private theorem span_eigenvectors_eq_of_basis {A : Matrix ι ι ℝ}
    (e : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (d : ι → ℝ)
    (heig : ∀ i, A *ᵥ (e i).ofLp = d i • (e i).ofLp) (S : Set ℝ) :
    Submodule.span ℝ {v : ι → ℝ | ∃ μ ∈ S, A *ᵥ v = μ • v} =
      Submodule.span ℝ ((fun i => (e i).ofLp) '' {i : ι | d i ∈ S}) := by
  let ef : ι → (ι → ℝ) := fun i => (e i).ofLp
  have hef_li : LinearIndependent ℝ ef :=
    e.toBasis.linearIndependent.map' (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap
      (LinearMap.ker_eq_bot.mpr (WithLp.linearEquiv 2 ℝ (ι → ℝ)).injective)
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro v ⟨μ, hμS, hv⟩
    let c : ι → ℝ := fun i => ⟪e i, WithLp.toLp 2 v⟫_ℝ
    have hv_eq : v = ∑ i, c i • ef i := by
      have h := congrArg WithLp.ofLp (e.sum_repr' (WithLp.toLp 2 v)).symm
      simpa [ef, c] using h
    have hAv : A *ᵥ v = ∑ i, (d i * c i) • ef i := by
      rw [hv_eq, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mulVec_smul, heig i, smul_smul, mul_comm]
    have hdiff : ∑ i, ((d i - μ) * c i) • ef i = 0 := by
      have h1 : A *ᵥ v - μ • v = 0 := sub_eq_zero.mpr hv
      rw [hAv, hv_eq, Finset.smul_sum, ← Finset.sum_sub_distrib] at h1
      exact (Finset.sum_congr rfl fun i _ => by rw [smul_smul, sub_mul, sub_smul]).trans h1
    have hcoeff := Fintype.linearIndependent_iff.mp hef_li _ hdiff
    rw [hv_eq]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : d i = μ
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, show d i ∈ S from hi ▸ hμS, rfl⟩)
    · have hc0 : c i = 0 := (mul_eq_zero.mp (hcoeff i)).resolve_left (sub_ne_zero.mpr hi)
      rw [hc0, zero_smul]
      exact Submodule.zero_mem _
  · rintro _ ⟨i, hi, rfl⟩
    exact Submodule.subset_span ⟨d i, hi, heig i⟩

end BasicHelpers

section SpectralHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem posPart_eq_cfc (A : Matrix ι ι ℝ) : A⁺ = cfc (fun x : ℝ => max x 0) A := by
  rw [CFC.posPart_def, cfcₙ_eq_cfc]
  rfl

private theorem isHermitian_mul_posPart {f : ℕ} {A : Matrix (Fin f) (Fin f) ℝ}
    (hA : A.IsHermitian) : A * A⁺ = A⁺ * A⁺ := by
  have hcont : ContinuousOn (fun x : ℝ => max x 0) (spectrum ℝ A) := by
    rw [continuousOn_iff_continuous_domRestrict]
    fun_prop
  rw [posPart_eq_cfc]
  nth_rw 1 [← cfc_id ℝ A hA.isSelfAdjoint]
  rw [← cfc_mul id (fun x : ℝ => max x 0) A continuousOn_id hcont,
    ← cfc_mul (fun x : ℝ => max x 0) (fun x : ℝ => max x 0) A hcont hcont]
  refine cfc_congr fun x _ => ?_
  rcases le_total x 0 with hx | hx <;> simp [hx]

private theorem norm_sq_mulVec_le_quad {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (hA1 : A ≤ 1)
    (x : ι → ℝ) : ‖WithLp.toLp 2 (A *ᵥ x)‖ ^ 2 ≤ x ⬝ᵥ (A *ᵥ x) := by
  have hH := hA.isHermitian
  have hmul : A * A ≤ A := by
    have hsq : A * A = cfc (fun t : ℝ => t ^ 2) A := by
      rw [← sq, cfc_pow_id (R := ℝ) A 2 hH.isSelfAdjoint]
    rw [hsq]
    nth_rw 2 [← cfc_id ℝ A hH.isSelfAdjoint]
    rw [hH.cfc_le_cfc_iff]
    intro i
    have h0 := hA.eigenvalues_nonneg i
    have hA1' : A ≤ (1 : ℝ) • (1 : Matrix ι ι ℝ) := by simpa only [one_smul] using hA1
    have h1 := hH.le_smul_one_iff_eigenvalues_le.mp hA1' i
    dsimp only [id]
    nlinarith
  have hnn := (Matrix.le_iff.mp hmul).dotProduct_mulVec_nonneg x
  have hlhs : ‖WithLp.toLp 2 (A *ᵥ x)‖ ^ 2 = x ⬝ᵥ ((A * A) *ᵥ x) := by
    have h1 := Matrix.sum_norm_sq_mulVec_eq_re_dotProduct A x
    rw [hH.eq] at h1
    simpa [EuclideanSpace.real_norm_sq_eq, RCLike.re_to_real, Real.norm_eq_abs, sq_abs,
      star_trivial] using h1
  simp only [Matrix.sub_mulVec, dotProduct_sub, star_trivial] at hnn
  linarith

private theorem finrank_span_eigenvectors_gt {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (c : ℝ) :
    Module.finrank ℝ (Submodule.span ℝ {v : ι → ℝ | ∃ μ, c < μ ∧ A *ᵥ v = μ • v}) =
      #{i : ι | c < hA.eigenvalues i} := by
  let ef : ι → (ι → ℝ) := fun i => (hA.eigenvectorBasis i).ofLp
  have hef_li : LinearIndependent ℝ ef :=
    hA.eigenvectorBasis.toBasis.linearIndependent.map'
      (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap
      (LinearMap.ker_eq_bot.mpr (WithLp.linearEquiv 2 ℝ (ι → ℝ)).injective)
  have hspan : Submodule.span ℝ {v : ι → ℝ | ∃ μ, c < μ ∧ A *ᵥ v = μ • v} =
      Submodule.span ℝ (Set.range (ef ∘ (Subtype.val : {i : ι | c < hA.eigenvalues i} → ι))) := by
    have h1 := span_eigenvectors_eq_of_basis hA.eigenvectorBasis hA.eigenvalues
      hA.mulVec_eigenvectorBasis (Set.Ioi c)
    have hrange : Set.range (ef ∘ (Subtype.val : {i : ι | c < hA.eigenvalues i} → ι)) =
        ef '' {i : ι | hA.eigenvalues i ∈ Set.Ioi c} := by
      ext
      simp
    rw [hrange]
    exact h1
  rw [hspan, finrank_span_eq_card (hef_li.comp Subtype.val Subtype.val_injective),
    Fintype.card_ofFinset (univ.filter fun i : ι => c < hA.eigenvalues i) (by simp)]

private theorem sum_sq_eigenvectorUnitary_mulVec {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (x : ι → ℝ) :
    ∑ i : ι, ((hA.eigenvectorUnitary : Matrix ι ι ℝ)ᴴ *ᵥ x) i ^ 2 = x ⬝ᵥ x := by
  have hUU : ((hA.eigenvectorUnitary : Matrix ι ι ℝ)ᴴ)ᴴ *
      (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact Unitary.coe_mul_star_self hA.eigenvectorUnitary
  simpa [RCLike.re_to_real, Real.norm_eq_abs, sq_abs, star_trivial] using
    Matrix.sum_norm_sq_isometry_mulVec hUU x

private theorem norm_sq_cfc_mulVec {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {g : ℝ → ℝ}
    (hg : Continuous g) (u : ι → ℝ) :
    ‖WithLp.toLp 2 (cfc g A *ᵥ u)‖ ^ 2 =
      ∑ i : ι, g (hA.eigenvalues i) ^ 2 *
        ((hA.eigenvectorUnitary : Matrix ι ι ℝ)ᴴ *ᵥ u) i ^ 2 := by
  have hH : (cfc g A).IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose, ← cfc_star]
    rfl
  have hsq : cfc g A * cfc g A = cfc (fun x => g x ^ 2) A := by
    rw [← sq, ← cfc_pow (f := g) (a := A) 2 hg.continuousOn]
  have h1 := Matrix.sum_norm_sq_mulVec_eq_re_dotProduct (cfc g A) u
  rw [hH.eq, hsq] at h1
  simpa [EuclideanSpace.real_norm_sq_eq, RCLike.re_to_real, Real.norm_eq_abs, sq_abs,
    star_trivial] using h1.trans (hA.re_star_dotProduct_cfc_mulVec _ u)

private theorem opNorm_toEuclideanCLM_le_iff_eigenvalues {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {c : ℝ} (hc : 0 ≤ c) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ≤ c ↔ ∀ i : ι, |hA.eigenvalues i| ≤ c := by
  constructor
  · intro h i
    let x := hA.eigenvectorBasis i
    have hx1 : ‖x‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
    have hAx : Matrix.toEuclideanCLM (𝕜 := ℝ) A x = hA.eigenvalues i • x := by
      ext j
      simpa [Matrix.ofLp_toEuclideanCLM, x] using congrFun (hA.mulVec_eigenvectorBasis i) j
    have hle := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℝ) A) x
    rw [hAx, norm_smul, Real.norm_eq_abs, hx1, mul_one, mul_one] at hle
    exact hle.trans h
  · intro h
    refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
    have hlhs : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ ^ 2 =
        ∑ i : ι, hA.eigenvalues i ^ 2 *
          ((hA.eigenvectorUnitary : Matrix ι ι ℝ)ᴴ *ᵥ x.ofLp) i ^ 2 := by
      have h1 := norm_sq_cfc_mulVec hA continuous_id x.ofLp
      rw [cfc_id ℝ A hA.isSelfAdjoint] at h1
      simpa [EuclideanSpace.real_norm_sq_eq, Matrix.ofLp_toEuclideanCLM] using h1
    have hparseval : ∑ i : ι, ((hA.eigenvectorUnitary : Matrix ι ι ℝ)ᴴ *ᵥ x.ofLp) i ^ 2 =
        ‖x‖ ^ 2 := by
      rw [sum_sq_eigenvectorUnitary_mulVec hA x.ofLp, dotProduct_self_eq_norm_sq]
    refine le_of_sq_le_sq ?_ (mul_nonneg hc (norm_nonneg x))
    rw [hlhs, mul_pow, ← hparseval, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs (hA.eigenvalues i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2

end SpectralHelpers

/-! ### Proposition 7.3: the projected subgradient dichotomy -/

section Dichotomy

variable {n f h : ℕ} {Q S P : Matrix (Fin n × Fin f) (Fin n × Fin f) ℝ}
variable {X Z : Matrix (Fin f) (Fin f) ℝ}

/-- Primal certificate of Proposition 7.3: for a Hermitian operator `Q` on `ℝⁿ ⊗ ℝᶠ`, an operator
`0 ⪯ S ⪯ I` with bounded first-system partial trace `tr₁ S ⪯ 2 f I` and pairing
`tr((I - Q) S) ≥ Ψ / 2`. -/
structure Primal (h : ℕ) (Q S : Matrix (Fin n × Fin f) (Fin n × Fin f) ℝ) : Prop where
  /-- `Q` is Hermitian (symmetric). -/
  q_herm : Q.IsHermitian
  /-- `S` is positive semidefinite. -/
  psd : S.PosSemidef
  /-- `S ≤ I` in the Loewner order. -/
  le_one : S ≤ 1
  /-- The partial trace of `S` over the first factor is bounded by `2 f I`. -/
  tr_le : partialTraceLeft S ≤ (2 * f : ℝ) • (1 : Matrix (Fin f) (Fin f) ℝ)
  /-- `S` achieves at least half the dichotomy gap against `I - Q`. -/
  big : (dichotomyGap f h : ℝ) / 2 ≤ ((1 - Q) * S).trace

/-- Dual certificate of Proposition 7.3: for a Hermitian operator `Q` on `ℝⁿ ⊗ ℝᶠ`, an operator
`Z ⪰ 0` on `ℝᶠ` with `f tr Z + tr((I - Q - I ⊗ Z)₊) ≤ Ψ`. Requiring `Q.IsHermitian` ensures that
`slack Q Z` is Hermitian so `(slack Q Z)⁺` is its genuine spectral positive part rather than the
`0` fallback of `CFC.posPart` on non-Hermitian inputs. -/
structure Dual (h : ℕ) (Q : Matrix (Fin n × Fin f) (Fin n × Fin f) ℝ)
    (Z : Matrix (Fin f) (Fin f) ℝ) : Prop where
  /-- `Q` is Hermitian (symmetric). -/
  q_herm : Q.IsHermitian
  /-- `Z` is positive semidefinite. -/
  psd : Z.PosSemidef
  /-- The dual objective `f tr Z + tr((I - Q - I ⊗ Z)₊)` is at most the dichotomy gap `Ψ`. -/
  small : (f : ℝ) * Z.trace + (slack Q Z)⁺.trace ≤ dichotomyGap f h

/-- The Frobenius projection onto `{Z ⪰ 0 | ‖Z‖_F ≤ 2 n}`. At `n = 0`, the feasible set is `{0}`,
so `projZ 0 X = 0`. -/
@[expose] noncomputable def projZ (n : ℕ) (X : Matrix (Fin f) (Fin f) ℝ) :
    Matrix (Fin f) (Fin f) ℝ :=
  if n = 0 then 0 else (max 1 (√((X⁺)ᵀ * X⁺).trace / (2 * n)))⁻¹ • X⁺

end Dichotomy

end ZLattice.CoarseDichotomy

section CoarseDichotomyAPI

open ZLattice.CoarseDichotomy

namespace Cslib.ForMathlib.ZLattice.CoarseDichotomy

/-- At `n = 0`, the feasible set `{Z ⪰ 0 | ‖Z‖_F ≤ 0}` is `{0}`, so `projZ 0 X = 0`. -/
@[simp, scoped grind =]
theorem projZ_zero {f : ℕ} (X : Matrix (Fin f) (Fin f) ℝ) : projZ 0 X = 0 := by
  simp [projZ]

/-- Projecting the zero matrix onto `{Z ⪰ 0 | ‖Z‖_F ≤ 2 n}` yields `0` for every `n`. -/
@[simp, scoped grind =]
theorem projZ_zero_matrix {f : ℕ} (n : ℕ) : projZ n (0 : Matrix (Fin f) (Fin f) ℝ) = 0 := by
  simp [projZ, CFC.posPart_zero]

/-- Explicit scaling formula for `projZ n X` when `n ≠ 0`. -/
@[scoped grind =]
theorem projZ_of_ne_zero {f n : ℕ} (hn : n ≠ 0) (X : Matrix (Fin f) (Fin f) ℝ) :
    projZ n X = (max 1 (√((X⁺)ᵀ * X⁺).trace / (2 * n)))⁻¹ • X⁺ := by
  simp [projZ, hn]

/-- Every `Dual` certificate implies that `slack Q Z` is Hermitian, so `(slack Q Z)⁺` is its
spectral positive part rather than the `0` fallback of `CFC.posPart`. -/
theorem isHermitian_slack_of_dual {n f h : ℕ} {Q : Matrix (Fin n × Fin f) (Fin n × Fin f) ℝ}
    {Z : Matrix (Fin f) (Fin f) ℝ} (hZ : Dual h Q Z) : (slack Q Z).IsHermitian :=
  isHermitian_slack hZ.q_herm hZ.psd.isHermitian

end Cslib.ForMathlib.ZLattice.CoarseDichotomy

end CoarseDichotomyAPI

namespace ZLattice.CoarseDichotomy

section Dichotomy

variable {n f h : ℕ} {Q S P : Matrix (Fin n × Fin f) (Fin n × Fin f) ℝ}
variable {X Z : Matrix (Fin f) (Fin f) ℝ}

private theorem posSemidef_projZ (n : ℕ) (X : Matrix (Fin f) (Fin f) ℝ) :
    (projZ n X).PosSemidef := by
  by_cases hn : n = 0
  · subst hn
    rw [Cslib.ForMathlib.ZLattice.CoarseDichotomy.projZ_zero]
    exact Matrix.PosSemidef.zero
  · rw [Cslib.ForMathlib.ZLattice.CoarseDichotomy.projZ_of_ne_zero hn]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.posPart_nonneg X)).smul (by positivity)

private theorem frob_projZ_le (n : ℕ) (X : Matrix (Fin f) (Fin f) ℝ) :
    √((projZ n X)ᵀ * projZ n X).trace ≤ 2 * n := by
  by_cases hn : n = 0
  · subst hn
    simp [Cslib.ForMathlib.ZLattice.CoarseDichotomy.projZ_zero]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  set t := max (1 : ℝ) (√((X⁺)ᵀ * X⁺).trace / (2 * n))
  have ht : 0 < t := by positivity
  have hn' : (0 : ℝ) < 2 * n := by positivity
  have htr : ((projZ n X)ᵀ * projZ n X).trace = (t⁻¹) ^ 2 * ((X⁺)ᵀ * X⁺).trace := by
    simp only [Cslib.ForMathlib.ZLattice.CoarseDichotomy.projZ_of_ne_zero hn, Matrix.transpose_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, sq, t]
    ring
  rw [htr, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr ht.le),
    inv_mul_le_iff₀ ht, ← div_le_iff₀ hn']
  exact le_max_right 1 _

private theorem projZ_pythagoras (hX : X.IsHermitian) (hZ : Z.PosSemidef)
    (hZ' : √(Zᵀ * Z).trace ≤ 2 * n) :
    ((X - projZ n X)ᵀ * (X - projZ n X)).trace + ((projZ n X - Z)ᵀ * (projZ n X - Z)).trace ≤
      ((X - Z)ᵀ * (X - Z)).trace := by
  by_cases hn : n = 0
  · subst hn
    have hZ0 : Z = 0 := by
      have hsqrt0 : √(Zᵀ * Z).trace = 0 :=
        le_antisymm (by simpa using hZ') (Real.sqrt_nonneg _)
      have htr0 : (Zᵀ * Z).trace = 0 :=
        (Real.sqrt_eq_zero (trace_transpose_mul_self_nonneg Z)).mp hsqrt0
      exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
        (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using htr0)
    simp [Cslib.ForMathlib.ZLattice.CoarseDichotomy.projZ_zero, hZ0]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  set t := max (1 : ℝ) (√((X⁺)ᵀ * X⁺).trace / (2 * n)) with ht_def
  set p := projZ n X
  have hp_eq : p = t⁻¹ • X⁺ := Cslib.ForMathlib.ZLattice.CoarseDichotomy.projZ_of_ne_zero hn X
  have hp : p.PosSemidef := posSemidef_projZ n X
  have ht : 0 < t := by positivity
  have hXpos : X⁺ = t • p := by
    rw [hp_eq]
    exact (smul_inv_smul₀ ht.ne' _).symm
  have hself : (X * p).trace = t * (pᵀ * p).trace := by
    refine mul_left_cancel₀ ht.ne' ?_
    have hmul := congrArg Matrix.trace (isHermitian_mul_posPart hX)
    have hpt : pᵀ = p := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hp.isHermitian
    rw [hXpos, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hmul
    rw [hpt]
    linarith
  have hother : (X * Z).trace ≤ t * (p * Z).trace := by
    have h := trace_mul_le_of_le (CFC.le_posPart (a := X) hX.isSelfAdjoint) hZ
    simpa [hXpos, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] using h
  have hexcess : (t - 1) * (p * Z).trace ≤ (t - 1) * (pᵀ * p).trace := by
    rcases max_cases (1 : ℝ) (√((X⁺)ᵀ * X⁺).trace / (2 * n)) with ⟨h1, -⟩ | ⟨h2, -⟩
    · simp [ht_def, h1]
    · have hbd : √(pᵀ * p).trace = 2 * n := by
        have htr : ((X⁺)ᵀ * X⁺).trace = t ^ 2 * (pᵀ * p).trace := by
          simp only [hXpos, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.trace_smul, smul_eq_mul, sq]
          ring
        have hsq : √((X⁺)ᵀ * X⁺).trace = t * √(pᵀ * p).trace := by
          rw [htr, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht.le]
        have hn' : (0 : ℝ) < 2 * n := by positivity
        have heq : t = t * √(pᵀ * p).trace / (2 * n) := by rw [← hsq, ht_def, h2]
        have hmul := (eq_div_iff hn'.ne').mp heq
        exact mul_left_cancel₀ ht.ne' (by linarith)
      refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (le_max_left 1 _))
      calc (p * Z).trace ≤ √(pᵀ * p).trace * √(Zᵀ * Z).trace :=
            trace_mul_le_sqrt_frobSq hZ.isHermitian
        _ ≤ √(pᵀ * p).trace * (2 * n) := mul_le_mul_of_nonneg_left hZ' (Real.sqrt_nonneg _)
        _ = (pᵀ * p).trace := by
            rw [← hbd, Real.mul_self_sqrt (trace_transpose_mul_self_nonneg p)]
  rw [frobSq_sub_eq hX hp.isHermitian, frobSq_sub_eq hp.isHermitian hZ.isHermitian,
    frobSq_sub_eq hX hZ.isHermitian]
  linarith

/-- Non-expansiveness and feasibility of `projZ n X` on `{Z ⪰ 0 | ‖Z‖_F ≤ 2 n}` for all `n : ℕ`
(including `n = 0`, where the feasible set is `{0}`). -/
theorem projZ_spec (hX : X.IsHermitian) :
    (projZ n X).PosSemidef ∧ √((projZ n X)ᵀ * projZ n X).trace ≤ 2 * n ∧
      ∀ Z : Matrix (Fin f) (Fin f) ℝ, Z.PosSemidef → √(Zᵀ * Z).trace ≤ 2 * n →
        ((projZ n X - Z)ᵀ * (projZ n X - Z)).trace ≤ ((X - Z)ᵀ * (X - Z)).trace := by
  refine ⟨posSemidef_projZ n X, frob_projZ_le n X, fun Z hZ hZ' => ?_⟩
  linarith [projZ_pythagoras hX hZ hZ', trace_transpose_mul_self_nonneg (X - projZ n X)]

/-- `projZ n X` is strictly closer to `X` than any other point of `{Z ⪰ 0 | ‖Z‖_F ≤ 2 n}`. -/
theorem projZ_closest (hX : X.IsHermitian) (hZ : Z.PosSemidef)
    (hZ' : √(Zᵀ * Z).trace ≤ 2 * n) (hne : Z ≠ projZ n X) :
    ((X - projZ n X)ᵀ * (X - projZ n X)).trace < ((X - Z)ᵀ * (X - Z)).trace := by
  have hpos : 0 < ((projZ n X - Z)ᵀ * (projZ n X - Z)).trace := by
    refine lt_of_le_of_ne (trace_transpose_mul_self_nonneg _) fun h0 => hne ?_
    have hzero : projZ n X - Z = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
      (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h0.symm)
    exact (sub_eq_zero.mp hzero).symm
  linarith [projZ_pythagoras hX hZ hZ']

/-- The subgradient `Δ(P) = f I - tr₁ P` of the dual objective. -/
@[expose] def subgrad (P : Matrix (Fin n × Fin f) (Fin n × Fin f) ℝ) :
    Matrix (Fin f) (Fin f) ℝ :=
  (f : ℝ) • (1 : Matrix (Fin f) (Fin f) ℝ) - partialTraceLeft P

private theorem isHermitian_subgrad (hP : P.PosSemidef) : (subgrad P).IsHermitian :=
  (isHermitian_smul Matrix.isHermitian_one _).sub (posSemidef_partialTraceLeft_real hP).isHermitian

/-- Frobenius bound `‖Δ(P)‖_F² ≤ f n²` for `0 ⪯ P ⪯ I` with `f ≤ n`. -/
theorem frobSq_subgrad_le (hf : f ≤ n) (hP : P.PosSemidef) (hP1 : P ≤ 1) :
    ((subgrad P)ᵀ * subgrad P).trace ≤ f * n ^ 2 := by
  have hH := isHermitian_subgrad hP
  have hupper : subgrad P ≤ (n : ℝ) • (1 : Matrix (Fin f) (Fin f) ℝ) :=
    (sub_le_self _ (Matrix.nonneg_iff_posSemidef.mpr (posSemidef_partialTraceLeft_real hP))).trans
      (smul_le_smul_of_nonneg_right (by exact_mod_cast hf)
        (Matrix.nonneg_iff_posSemidef.mpr Matrix.PosSemidef.one))
  have hlower : -subgrad P ≤ (n : ℝ) • (1 : Matrix (Fin f) (Fin f) ℝ) := by
    have htr := partialTraceLeft_le hP1
    rw [Fintype.card_fin] at htr
    rw [subgrad, neg_sub]
    exact (sub_le_self _ (Matrix.nonneg_iff_posSemidef.mpr
      (Matrix.PosSemidef.one.smul (Nat.cast_nonneg f)))).trans htr
  have hsq : ((subgrad P)ᵀ * subgrad P).trace = ∑ i : Fin f, hH.eigenvalues i ^ 2 := by
    have ht : (subgrad P)ᵀ = subgrad P := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hH
    simpa [ht, RCLike.re_to_real] using hH.re_trace_mul_self_eq_sum_eigenvalues_sq
  have heig_le := hH.le_smul_one_iff_eigenvalues_le.mp hupper
  have hneg_le : ∀ i : Fin f, -hH.eigenvalues i ≤ n := fun i => by
    have hv := (Matrix.le_iff.mp hlower).dotProduct_mulVec_nonneg (hH.eigenvectorBasis i).ofLp
    have hunit := orthonormal_dotProduct_self hH.eigenvectorBasis.orthonormal i
    simp only [sub_neg_eq_add, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, hH.mulVec_eigenvectorBasis i, smul_eq_mul, hunit,
      mul_one, star_trivial] at hv
    linarith
  rw [hsq]
  calc ∑ i : Fin f, hH.eigenvalues i ^ 2
      ≤ ∑ _ : Fin f, (n : ℝ) ^ 2 := Finset.sum_le_sum fun i _ => by
          have := heig_le i
          have := hneg_le i
          nlinarith
    _ = f * n ^ 2 := by simp

/-- Projected subgradient regret bound with optional per-step projection error `ξ`. -/
theorem regret_le (hf : f ≤ n) {Zs : ℕ → Matrix (Fin f) (Fin f) ℝ}
    {Ps : ℕ → Matrix (Fin n × Fin f) (Fin n × Fin f) ℝ} (h₀ : Zs 0 = 0) {l : ℕ}
    (hZ : ∀ i < l, (Zs i).IsHermitian) (hP : ∀ i < l, (Ps i).PosSemidef ∧ Ps i ≤ 1)
    {Y : Matrix (Fin f) (Fin f) ℝ} (hY : Y.IsHermitian) {c ξ : ℝ}
    (step : ∀ i < l, ((Zs (i + 1) - Y)ᵀ * (Zs (i + 1) - Y)).trace ≤
      ((Zs i - c • subgrad (Ps i) - Y)ᵀ * (Zs i - c • subgrad (Ps i) - Y)).trace + ξ) :
    ((Zs l - Y)ᵀ * (Zs l - Y)).trace + 2 * c * ∑ i ∈ range l, ((Zs i - Y) * subgrad (Ps i)).trace ≤
      (Yᵀ * Y).trace + l * (c ^ 2 * (f * n ^ 2) + ξ) := by
  induction l with
  | zero => simp [h₀]
  | succ l ih =>
    rw [Nat.forall_lt_succ_right] at hZ hP step
    have hstep : ((Zs (l + 1) - Y)ᵀ * (Zs (l + 1) - Y)).trace ≤
        ((Zs l - Y)ᵀ * (Zs l - Y)).trace - 2 * (c * ((Zs l - Y) * subgrad (Ps l)).trace) +
          c ^ 2 * ((subgrad (Ps l))ᵀ * subgrad (Ps l)).trace + ξ := by
      have h1 := step.2
      rw [sub_right_comm (Zs l) (c • subgrad (Ps l)) Y,
        frobSq_sub_eq (hZ.2.sub hY) (isHermitian_smul (isHermitian_subgrad hP.2.1) c)] at h1
      simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul] at h1
      linarith
    have hgrad := frobSq_subgrad_le hf hP.2.1 hP.2.2
    have hih := ih hZ.1 hP.1 step.1
    rw [Finset.sum_range_succ]
    cast_nlinarith [sq_nonneg c]

/-- Minimax criterion for `Primal`: `0 ⪯ S ⪯ I` is primal whenever
`Ψ / 2 ≤ tr((I - Q) S) + tr(Z Δ(S))` for all `Z ⪰ 0` with `‖Z‖_F ≤ 2 n`. -/
private theorem primal_of_forall (hn : 0 < n) (hf : 0 < f) (hh : 0 < h) (hQ : Q.PosSemidef)
    (hS : S.PosSemidef) (hS1 : S ≤ 1)
    (hlarge : ∀ Z : Matrix (Fin f) (Fin f) ℝ, Z.PosSemidef → √(Zᵀ * Z).trace ≤ 2 * n →
      (dichotomyGap f h : ℝ) / 2 ≤ ((1 - Q) * S).trace + (Z * subgrad S).trace) :
    Primal h Q S := by
  refine ⟨hQ.isHermitian, hS, hS1, ?_, by simpa using hlarge 0 Matrix.PosSemidef.zero (by simp)⟩
  have hT := (posSemidef_partialTraceLeft_real hS).isHermitian
  rw [hT.le_smul_one_iff_eigenvalues_le]
  intro i
  by_contra hlt
  push Not at hlt
  let z : Fin f → ℝ := (hT.eigenvectorBasis i).ofLp
  have hz1 : z ⬝ᵥ z = 1 := orthonormal_dotProduct_self hT.eigenvectorBasis.orthonormal i
  let Z : Matrix (Fin f) (Fin f) ℝ := (2 * n : ℝ) • Matrix.vecMulVec z z
  have hZfrob : √(Zᵀ * Z).trace ≤ 2 * n := by
    have htr : (Zᵀ * Z).trace = (2 * n : ℝ) ^ 2 := by
      simp only [Z, Matrix.transpose_smul, Matrix.transpose_vecMulVec, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.trace_smul, Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec,
        dotProduct_smul, smul_eq_mul, hz1, mul_one, sq]
    rw [htr, Real.sqrt_sq (by positivity)]
  have hfirst : ((1 - Q) * S).trace ≤ n * f := by
    have h1 : ((1 - Q) * S).trace ≤ S.trace := by
      simpa [Matrix.one_mul] using trace_mul_le_of_le
        (sub_le_self (1 : Matrix (Fin n × Fin f) _ ℝ) (Matrix.nonneg_iff_posSemidef.mpr hQ)) hS
    have h2 : S.trace ≤ (1 : Matrix (Fin n × Fin f) (Fin n × Fin f) ℝ).trace := by
      simpa [Matrix.mul_one] using trace_mul_le_of_le hS1 Matrix.PosSemidef.one
    simpa [Fintype.card_prod] using h1.trans h2
  have hsecond : (Z * subgrad S).trace = 2 * n * (f - hT.eigenvalues i) := by
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm,
      Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm, subgrad, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, hT.mulVec_eigenvectorBasis i, dotProduct_sub,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hz1, mul_one, mul_one]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hf_pos : (0 : ℝ) < f := by exact_mod_cast hf
  have hvv_psd : (Matrix.vecMulVec z z).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star z
  have hlarge' := hlarge Z (hvv_psd.smul (by positivity)) hZfrob
  have hgap := dichotomyGap_pos hf hh
  nlinarith

/-- Extracting a `Primal` certificate from average subgradient regret (Proposition 7.3). -/
theorem primal_of_regret (hn : 0 < n) (hf : 0 < f) (hh : 0 < h) (hQ : Q.PosSemidef) {l : ℕ}
    (hl : 0 < l) (Ps : Fin l → Matrix (Fin n × Fin f) (Fin n × Fin f) ℝ)
    (Zs : Fin l → Matrix (Fin f) (Fin f) ℝ) (hP : ∀ i, (Ps i).PosSemidef ∧ Ps i ≤ 1)
    {a b : ℝ} (hab : 1 / 2 ≤ a - 1 / 4 - b)
    (eqP : ∀ i, (slack Q (Zs i))⁺.trace - (dichotomyGap f h : ℝ) / 4 ≤
      (slack Q (Zs i) * Ps i).trace)
    (notDual : ∀ i, a * dichotomyGap f h ≤ f * (Zs i).trace + (slack Q (Zs i))⁺.trace)
    (regret : ∀ Y : Matrix (Fin f) (Fin f) ℝ, Y.PosSemidef → √(Yᵀ * Y).trace ≤ 2 * n →
      (1 : ℝ) / l * ∑ i, ((Zs i - Y) * subgrad (Ps i)).trace ≤ b * dichotomyGap f h) :
    Primal h Q ((l : ℝ)⁻¹ • ∑ i, Ps i) := by
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast hl
  have hsum_psd : ((l : ℝ)⁻¹ • ∑ i, Ps i).PosSemidef :=
    (Matrix.posSemidef_sum _ fun i _ => (hP i).1).smul (by positivity)
  have hsum_le : (l : ℝ)⁻¹ • ∑ i, Ps i ≤ 1 := by
    calc (l : ℝ)⁻¹ • ∑ i, Ps i
        ≤ (l : ℝ)⁻¹ • ∑ _ : Fin l, (1 : Matrix (Fin n × Fin f) (Fin n × Fin f) ℝ) :=
          smul_le_smul_of_nonneg_left (Finset.sum_le_sum fun i _ => (hP i).2) (by positivity)
      _ = 1 := by simp [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hl_pos.ne']
  refine primal_of_forall hn hf hh hQ hsum_psd hsum_le fun Y hY hY' => ?_
  have heach (i : Fin l) :
      (a - 1 / 4) * dichotomyGap f h ≤ ((1 - Q) * Ps i).trace + (Zs i * subgrad (Ps i)).trace := by
    have hsplit : (slack Q (Zs i) * Ps i).trace + f * (Zs i).trace =
        ((1 - Q) * Ps i).trace + (Zs i * subgrad (Ps i)).trace := by
      rw [slack, Matrix.sub_mul _ (_ ⊗ₖ _), Matrix.trace_sub, trace_one_kronecker_mul, subgrad,
        Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
        smul_eq_mul]
      ring
    linarith [eqP i, notDual i]
  have hmean : (Y * subgrad ((l : ℝ)⁻¹ • ∑ i, Ps i)).trace =
      (1 : ℝ) / l * ∑ i, (Y * subgrad (Ps i)).trace := by
    rw [subgrad, partialTraceLeft_smul, partialTraceLeft_sum, Matrix.mul_sub, Matrix.trace_sub,
      Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
      Matrix.mul_sum, Matrix.trace_sum, smul_eq_mul, smul_eq_mul]
    simp only [subgrad, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, one_div]
    field_simp [hl_pos.ne']
  have hcomb : (1 : ℝ) / l * ∑ i, (((1 - Q) * Ps i).trace + (Zs i * subgrad (Ps i)).trace) -
      (1 : ℝ) / l * ∑ i, ((Zs i - Y) * subgrad (Ps i)).trace =
      ((1 - Q) * ((l : ℝ)⁻¹ • ∑ i, Ps i)).trace +
        (Y * subgrad ((l : ℝ)⁻¹ • ∑ i, Ps i)).trace := by
    rw [hmean]
    simp only [Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul,
      Matrix.sub_mul, Matrix.trace_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, one_div]
    ring
  calc (dichotomyGap f h : ℝ) / 2
      ≤ (1 : ℝ) / l * ∑ _ : Fin l, (a - 1 / 4) * dichotomyGap f h - b * dichotomyGap f h := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div,
          inv_mul_cancel_left₀ hl_pos.ne']
        nlinarith [dichotomyGap_pos hf hh]
    _ ≤ (1 : ℝ) / l * ∑ i, (((1 - Q) * Ps i).trace + (Zs i * subgrad (Ps i)).trace) -
          (1 : ℝ) / l * ∑ i, ((Zs i - Y) * subgrad (Ps i)).trace :=
        sub_le_sub (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => heach i)
          (by positivity)) (regret Y hY hY')
    _ = ((1 - Q) * ((l : ℝ)⁻¹ • ∑ i, Ps i)).trace +
          (Y * subgrad ((l : ℝ)⁻¹ • ∑ i, Ps i)).trace := hcomb

private noncomputable def posProj (Q : Matrix (Fin n × Fin f) (Fin n × Fin f) ℝ)
    (Z : Matrix (Fin f) (Fin f) ℝ) : Matrix (Fin n × Fin f) (Fin n × Fin f) ℝ :=
  cfc (fun x : ℝ => if 0 < x then (1 : ℝ) else 0) (slack Q Z)

private theorem posProj_spec (hQ : Q.IsHermitian) (hZ : Z.IsHermitian) :
    ((posProj Q Z).PosSemidef ∧ posProj Q Z ≤ 1) ∧ slack Q Z * posProj Q Z = (slack Q Z)⁺ := by
  have hS := isHermitian_slack hQ hZ
  have hcont : ContinuousOn (fun x : ℝ => if 0 < x then (1 : ℝ) else 0) (spectrum ℝ (slack Q Z)) :=
    by
      rw [continuousOn_iff_continuous_domRestrict]
      fun_prop
  have hpsd : (posProj Q Z).PosSemidef := by
    rw [← Matrix.nonneg_iff_posSemidef, posProj, ← cfc_const_zero ℝ (slack Q Z),
      hS.cfc_le_cfc_iff]
    intro i
    split_ifs <;> norm_num
  have hle1 : posProj Q Z ≤ 1 := by
    rw [posProj, ← cfc_const_one ℝ (slack Q Z) (ha := hS.isSelfAdjoint), hS.cfc_le_cfc_iff]
    intro i
    split_ifs <;> norm_num
  have hmul : slack Q Z * posProj Q Z = (slack Q Z)⁺ := by
    rw [posProj, posPart_eq_cfc]
    nth_rw 1 [← cfc_id ℝ (slack Q Z) hS.isSelfAdjoint]
    rw [← cfc_mul id _ (slack Q Z) continuousOn_id hcont]
    refine cfc_congr fun x _ => ?_
    by_cases hx : 0 < x
    · simp [hx, max_eq_left hx.le]
    · simp [hx, max_eq_right (not_lt.mp hx)]
  exact ⟨⟨hpsd, hle1⟩, hmul⟩

private noncomputable def subgradIter (Q : Matrix (Fin n × Fin f) (Fin n × Fin f) ℝ) (c : ℝ) :
    ℕ → Matrix (Fin f) (Fin f) ℝ
  | 0 => 0
  | i + 1 => projZ n (subgradIter Q c i - c • subgrad (posProj Q (subgradIter Q c i)))

private theorem posSemidef_subgradIter {Zs : ℕ → Matrix (Fin f) (Fin f) ℝ}
    {Ps : ℕ → Matrix (Fin n × Fin f) (Fin n × Fin f) ℝ} {c : ℝ}
    (h₀ : Zs 0 = 0) (step : ∀ i, Zs (i + 1) = projZ n (Zs i - c • subgrad (Ps i))) :
    ∀ i, (Zs i).PosSemidef
  | 0 => h₀ ▸ Matrix.PosSemidef.zero
  | i + 1 => step i ▸ posSemidef_projZ n _

private theorem mean_regret_le (hf : 0 < f) (hfn : f ≤ n) {l : ℕ} (hl : 0 < l)
    {Zs : ℕ → Matrix (Fin f) (Fin f) ℝ}
    {Ps : ℕ → Matrix (Fin n × Fin f) (Fin n × Fin f) ℝ}
    (h₀ : Zs 0 = 0)
    (step : ∀ i, Zs (i + 1) = projZ n (Zs i - (2 / √(f * l)) • subgrad (Ps i)))
    (hP : ∀ i, (Ps i).PosSemidef ∧ Ps i ≤ 1)
    {Y : Matrix (Fin f) (Fin f) ℝ} (hY : Y.PosSemidef) (hY' : √(Yᵀ * Y).trace ≤ 2 * n) :
    (1 : ℝ) / l * ∑ i : Fin l, ((Zs i - Y) * subgrad (Ps i)).trace ≤ 2 * n ^ 2 * √f / √l := by
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast hl
  have hf_pos : (0 : ℝ) < f := by exact_mod_cast hf
  have hsymm (i) : (Zs i).IsHermitian := (posSemidef_subgradIter h₀ step i).isHermitian
  set c := 2 / √(f * l)
  have hc_pos : 0 < c := by positivity
  have hcloser (i) : ((Zs (i + 1) - Y)ᵀ * (Zs (i + 1) - Y)).trace ≤
      ((Zs i - c • subgrad (Ps i) - Y)ᵀ * (Zs i - c • subgrad (Ps i) - Y)).trace + 0 := by
    rw [add_zero, step i]
    exact (projZ_spec
      ((hsymm i).sub (isHermitian_smul (isHermitian_subgrad (hP i).1) c))).2.2 Y hY hY'
  have hreg := regret_le hfn h₀ (l := l) (fun i _ => hsymm i) (fun i _ => hP i) hY.isHermitian
    (ξ := 0) fun i _ => hcloser i
  have hYsq : (Yᵀ * Y).trace ≤ (2 * n) ^ 2 := by
    rw [← Real.sq_sqrt (trace_transpose_mul_self_nonneg Y)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hY' 2
  have hsum_le : ∑ i ∈ range l, ((Zs i - Y) * subgrad (Ps i)).trace ≤
      ((2 * n) ^ 2 + l * (c ^ 2 * (f * n ^ 2))) / (2 * c) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [trace_transpose_mul_self_nonneg (Zs l - Y)]
  rw [Fin.sum_univ_eq_sum_range fun j => ((Zs j - Y) * subgrad (Ps j)).trace]
  calc (1 : ℝ) / l * ∑ i ∈ range l, ((Zs i - Y) * subgrad (Ps i)).trace
      ≤ (1 : ℝ) / l * (((2 * n) ^ 2 + l * (c ^ 2 * (f * n ^ 2))) / (2 * c)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 2 * n ^ 2 * √f / √l := by
        have hc2 : c ^ 2 = 4 / ((f : ℝ) * l) := by
          dsimp only [c]
          rw [div_pow, Real.sq_sqrt (by positivity)]
          norm_num
        have hfl : √((f : ℝ) * l) = √f * √l := Real.sqrt_mul hf_pos.le l
        rw [hc2]
        simp only [c, hfl]
        field_simp [hl_pos.ne', hf_pos.ne', (Real.sqrt_pos.mpr hf_pos).ne',
          (Real.sqrt_pos.mpr hl_pos).ne']
        rw [Real.sq_sqrt hl_pos.le]
        ring

/-- Projected subgradient dichotomy given any iterates `Zs, Ps` satisfying the approximate
positive-projection condition. -/
theorem subgradient_method (hf : 0 < f) (hfn : f ≤ n) (hh : 0 < h) (hQ : Q.PosSemidef) {l : ℕ}
    (hl : (8 * (n : ℝ) ^ 2 * √f / dichotomyGap f h) ^ 2 ≤ l)
    {Zs : ℕ → Matrix (Fin f) (Fin f) ℝ}
    {Ps : ℕ → Matrix (Fin n × Fin f) (Fin n × Fin f) ℝ}
    (h₀ : Zs 0 = 0)
    (step : ∀ i, Zs (i + 1) = projZ n (Zs i - (2 / √(f * l)) • subgrad (Ps i)))
    (hP : ∀ i, (Ps i).PosSemidef ∧ Ps i ≤ 1)
    (eqP : ∀ i : Fin l, (slack Q (Zs i))⁺.trace - (dichotomyGap f h : ℝ) / 4 ≤
      (slack Q (Zs i) * Ps i).trace) :
    (∃ i < l, Dual h Q (Zs i)) ∨ Primal h Q ((l : ℝ)⁻¹ • ∑ i : Fin l, Ps i) := by
  refine or_iff_not_imp_left.mpr fun hnoDual => ?_
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hf.trans_le hfn
  have hf_pos : (0 : ℝ) < f := by exact_mod_cast hf
  have hgap_pos : (0 : ℝ) < dichotomyGap f h := dichotomyGap_pos hf hh
  have hl_pos : 0 < l := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hl)
  refine primal_of_regret (hf.trans_le hfn) hf hh hQ hl_pos (fun i => Ps i) (fun i => Zs i)
    (fun i => hP i) (a := 1) (b := 1 / 4) (by norm_num) eqP (fun i => ?_) fun Y hY hY' => ?_
  · rw [one_mul]
    exact le_of_not_ge fun hle =>
      hnoDual ⟨i, i.isLt, hQ.isHermitian, posSemidef_subgradIter h₀ step i, hle⟩
  · have hmean := mean_regret_le hf hfn hl_pos h₀ step hP hY hY'
    have hsqrt : 8 * (n : ℝ) ^ 2 * √f / dichotomyGap f h ≤ √l := Real.le_sqrt_of_sq_le hl
    have hbound : 2 * (n : ℝ) ^ 2 * √f / √l ≤ 1 / 4 * dichotomyGap f h := by
      have hsqrt_pos : (0 : ℝ) < √l := Real.sqrt_pos.mpr (by exact_mod_cast hl_pos)
      rw [div_le_iff₀ hgap_pos] at hsqrt
      rw [div_le_iff₀ hsqrt_pos]
      linarith
    exact hmean.trans hbound

/-- Proposition 7.3: every positive semidefinite operator `Q` on `ℝⁿ ⊗ ℝᶠ` admits either a
`Primal` certificate `S` or a `Dual` certificate `Z`. -/
theorem prop_dichotomy (hf : 0 < f) (hh : 0 < h) (hQ : Q.PosSemidef) :
    (∃ S, Primal h Q S) ∨ ∃ Z, Dual h Q Z := by
  by_cases hfn : f ≤ n
  · obtain ⟨l, hl⟩ := exists_nat_ge ((8 * (n : ℝ) ^ 2 * √f / dichotomyGap f h) ^ 2)
    set Zs := subgradIter Q (2 / √(f * l))
    have hspec (i) := posProj_spec hQ.isHermitian
      (posSemidef_subgradIter (Zs := Zs) rfl (fun _ => rfl) i).isHermitian
    have heqP (i : Fin l) : (slack Q (Zs i))⁺.trace - (dichotomyGap f h : ℝ) / 4 ≤
        (slack Q (Zs i) * posProj Q (Zs i)).trace := by
      rw [(hspec i).2]
      linarith [dichotomyGap_pos hf hh]
    rcases subgradient_method hf hfn hh hQ hl (Zs := Zs) rfl (fun _ => rfl)
        (fun i => (hspec i).1) heqP with ⟨i, -, hdual⟩ | hprimal
    · exact Or.inr ⟨Zs i, hdual⟩
    · exact Or.inl ⟨_, hprimal⟩
  · have hspec := posProj_spec hQ.isHermitian Matrix.isHermitian_zero
    have hslack0 : slack Q 0 = 1 - Q := by simp [slack]
    rcases le_or_gt (slack Q 0)⁺.trace (dichotomyGap f h) with hle | hgt
    · exact Or.inr ⟨0, hQ.isHermitian, Matrix.PosSemidef.zero, by simpa using hle⟩
    · refine Or.inl ⟨posProj Q 0, hQ.isHermitian, hspec.1.1, hspec.1.2, ?_, ?_⟩
      · have htr := partialTraceLeft_le hspec.1.2
        rw [Fintype.card_fin] at htr
        exact htr.trans (smul_le_smul_of_nonneg_right (by cast_linarith)
          (Matrix.nonneg_iff_posSemidef.mpr Matrix.PosSemidef.one))
      · have hmul : ((1 - Q) * posProj Q 0).trace = (slack Q 0)⁺.trace := by
          rw [← hslack0, hspec.2]
        linarith [dichotomyGap_pos hf hh]

end Dichotomy

/-! ### Lemma 7.5: the dual-case stretch operator -/

section DualCase

variable {n f h : ℕ} {Q : Matrix (Fin n × Fin f) (Fin n × Fin f) ℝ}
variable {Z : Matrix (Fin f) (Fin f) ℝ}

/-- The partial trace `Υ = tr₂((I - Q - I ⊗ Z)₊)` of Section 7.2. -/
@[expose] noncomputable def ups (Q : Matrix (Fin n × Fin f) (Fin n × Fin f) ℝ)
    (Z : Matrix (Fin f) (Fin f) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  partialTraceRight (slack Q Z)⁺

/-- The stretch matrix `P = I + (I - b_*⁻¹ Υ)₊` of Lemma 7.5. -/
@[expose] noncomputable def stretch (h : ℕ) (Q : Matrix (Fin n × Fin f) (Fin n × Fin f) ℝ)
    (Z : Matrix (Fin f) (Fin f) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 + (1 - (upsThreshold f h : ℝ)⁻¹ • ups Q Z)⁺

/-- Span of eigenvectors of `Y` with eigenvalues strictly greater than `c`. -/
@[expose] noncomputable def aboveEigenspace {ι : Type*} [Fintype ι] (Y : Matrix ι ι ℝ) (c : ℝ) :
    Submodule ℝ (ι → ℝ) :=
  Submodule.span ℝ {v | ∃ μ, c < μ ∧ Y *ᵥ v = μ • v}

/-- `P` expands every vector orthogonal to `𝒜` by at least a factor of `3 / 2`. -/
@[expose] def ExpandsOn {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) (𝒜 : Submodule ℝ (ι → ℝ)) :
    Prop :=
  ∀ w : ι → ℝ, (∀ a ∈ 𝒜, a ⬝ᵥ w = 0) →
    (3 / 2 : ℝ) * ‖WithLp.toLp 2 w‖ ≤ ‖WithLp.toLp 2 (P *ᵥ w)‖

/-- Approximate output specification of step 2 of Algorithm 7.11 in the dual case. -/
@[expose] def DualStep (c ς : ℝ) (h : ℕ) (Q : Matrix (Fin n × Fin f) (Fin n × Fin f) ℝ)
    (Z : Matrix (Fin f) (Fin f) ℝ) : Option (Matrix (Fin n) (Fin n) ℝ) → Prop
  | none => ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (ups Q Z)‖ < upsThreshold f h
  | some P' =>
      c * upsThreshold f h ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (ups Q Z)‖ ∧
        stretch h Q Z ≤ P' ∧
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (P' - stretch h Q Z)‖ ≤ ς

/-- The partial trace `Υ = tr₂((I - Q - I ⊗ Z)₊)` is positive semidefinite. -/
theorem posSemidef_ups (Q : Matrix (Fin n × Fin f) (Fin n × Fin f) ℝ)
    (Z : Matrix (Fin f) (Fin f) ℝ) : (ups Q Z).PosSemidef := by
  rw [ups, partialTraceRight_eq_sum_submatrix]
  exact Matrix.posSemidef_sum _ fun _ _ =>
    (Matrix.nonneg_iff_posSemidef.mp (CFC.posPart_nonneg _)).submatrix _

private theorem stretch_eq_cfc (h : ℕ) (Q : Matrix (Fin n × Fin f) (Fin n × Fin f) ℝ)
    (Z : Matrix (Fin f) (Fin f) ℝ) :
    stretch h Q Z = cfc (fun x : ℝ => 1 + max (1 - (upsThreshold f h : ℝ)⁻¹ * x) 0) (ups Q Z) := by
  have hU := (posSemidef_ups Q Z).isHermitian
  have haff : (1 : Matrix (Fin n) (Fin n) ℝ) - (upsThreshold f h : ℝ)⁻¹ • ups Q Z =
      cfc (fun x : ℝ => 1 + (-(upsThreshold f h : ℝ)⁻¹) * x) (ups Q Z) := by
    rw [hU.cfc_affine 1 (-(upsThreshold f h : ℝ)⁻¹), one_smul, neg_smul, sub_eq_add_neg]
  have hcont1 : ContinuousOn (fun x : ℝ => max x 0)
      ((fun x : ℝ => 1 + (-(upsThreshold f h : ℝ)⁻¹) * x) '' spectrum ℝ (ups Q Z)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    fun_prop
  have hcont2 : ContinuousOn (fun x : ℝ => 1 + (-(upsThreshold f h : ℝ)⁻¹) * x)
      (spectrum ℝ (ups Q Z)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    fun_prop
  have hcont3 : ContinuousOn (fun x : ℝ => max (1 - (upsThreshold f h : ℝ)⁻¹ * x) 0)
      (spectrum ℝ (ups Q Z)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    fun_prop
  rw [stretch, posPart_eq_cfc, haff,
    ← cfc_comp' (fun x : ℝ => max x 0) (fun x : ℝ => 1 + (-(upsThreshold f h : ℝ)⁻¹) * x)
      (ups Q Z) hcont1 hcont2 hU.isSelfAdjoint,
    cfc_const_add (1 : ℝ) _ (ups Q Z) hcont3 hU.isSelfAdjoint, Algebra.algebraMap_eq_smul_one,
    one_smul]
  congr 1
  refine cfc_congr fun x _ => ?_
  simp only [neg_mul, sub_eq_add_neg]

private theorem le_norm_mulVec_of_quad {ι : Type*} [Fintype ι] {P : Matrix ι ι ℝ} {w : ι → ℝ}
    {c : ℝ} (h : c * (w ⬝ᵥ w) ≤ w ⬝ᵥ (P *ᵥ w)) :
    c * ‖WithLp.toLp 2 w‖ ≤ ‖WithLp.toLp 2 (P *ᵥ w)‖ := by
  rcases (norm_nonneg (WithLp.toLp 2 w)).eq_or_lt with h0 | hpos
  · simp [← h0]
  refine le_of_mul_le_mul_left ?_ hpos
  have hcs : |w ⬝ᵥ (P *ᵥ w)| ≤ ‖WithLp.toLp 2 w‖ * ‖WithLp.toLp 2 (P *ᵥ w)‖ := by
    simpa [PiLp.inner_apply, dotProduct, mul_comm] using
      abs_real_inner_le_norm (WithLp.toLp 2 w) (WithLp.toLp 2 (P *ᵥ w))
  calc ‖WithLp.toLp 2 w‖ * (c * ‖WithLp.toLp 2 w‖) = c * (w ⬝ᵥ w) := by
        rw [dotProduct_self_eq_norm_sq]
        ring
    _ ≤ |w ⬝ᵥ (P *ᵥ w)| := h.trans (le_abs_self _)
    _ ≤ ‖WithLp.toLp 2 w‖ * ‖WithLp.toLp 2 (P *ᵥ w)‖ := hcs

private theorem expandsOn_of_le (hf : 0 < f) (hh : 0 < h) {P' : Matrix (Fin n) (Fin n) ℝ}
    (hle : stretch h Q Z ≤ P') :
    ExpandsOn P' (aboveEigenspace (ups Q Z) (upsThreshold f h / 2)) := by
  intro w horth
  have hmono : w ⬝ᵥ (stretch h Q Z *ᵥ w) ≤ w ⬝ᵥ (P' *ᵥ w) := by
    have hnn := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg w
    simp only [Matrix.sub_mulVec, dotProduct_sub, star_trivial] at hnn
    linarith
  refine le_norm_mulVec_of_quad (le_trans ?_ hmono)
  have hU := (posSemidef_ups Q Z).isHermitian
  let U : Matrix (Fin n) (Fin n) ℝ := hU.eigenvectorUnitary
  have hquad : w ⬝ᵥ (stretch h Q Z *ᵥ w) =
      ∑ i : Fin n, (1 + max (1 - (upsThreshold f h : ℝ)⁻¹ * hU.eigenvalues i) 0) *
        ‖(Uᴴ *ᵥ w) i‖ ^ 2 := by
    simpa [RCLike.re_to_real, star_trivial, stretch_eq_cfc, U] using
      hU.re_star_dotProduct_cfc_mulVec
        (fun x : ℝ => 1 + max (1 - (upsThreshold f h : ℝ)⁻¹ * x) 0) w
  have hparseval : w ⬝ᵥ w = ∑ i : Fin n, ‖(Uᴴ *ᵥ w) i‖ ^ 2 := by
    simpa [U, Real.norm_eq_abs, sq_abs] using (sum_sq_eigenvectorUnitary_mulVec hU w).symm
  rw [hquad, hparseval, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases lt_or_ge ((upsThreshold f h : ℝ) / 2) (hU.eigenvalues i) with hlarge | hsmall
  · have hzero : (Uᴴ *ᵥ w) i = 0 := by
      have hdot := horth _ (Submodule.subset_span ⟨hU.eigenvalues i, hlarge,
        hU.mulVec_eigenvectorBasis i⟩)
      have hcol : (Uᴴ *ᵥ w) i = (hU.eigenvectorBasis i).ofLp ⬝ᵥ w := by
        simp [U, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
          Matrix.IsHermitian.eigenvectorUnitary_apply]
      rwa [hcol]
    rw [hzero]
    simp
  · have hhalf : (upsThreshold f h : ℝ)⁻¹ * hU.eigenvalues i ≤ 1 / 2 :=
      (inv_mul_le_iff₀ (upsThreshold_pos hf hh)).mpr (by linarith)
    exact mul_le_mul_of_nonneg_right
      (by linarith [le_max_left (1 - (upsThreshold f h : ℝ)⁻¹ * hU.eigenvalues i) 0])
      (sq_nonneg _)

/-- Lemma 7.5(a): the high-eigenvalue subspace of `Υ` has dimension at most `f / (50 h)`,
`stretch` is Hermitian and `≥ 1`, and `stretch` expands the orthogonal complement by `3 / 2`. -/
theorem lo_dim (hf : 0 < f) (hh : 0 < h) (hZ : Dual h Q Z) :
    (Module.finrank ℝ (aboveEigenspace (ups Q Z) (upsThreshold f h / 2)) : ℝ) ≤ f / (50 * h) ∧
      (stretch h Q Z).IsHermitian ∧ 1 ≤ stretch h Q Z ∧
      ExpandsOn (stretch h Q Z) (aboveEigenspace (ups Q Z) (upsThreshold f h / 2)) := by
  refine ⟨?_, Matrix.isHermitian_one.add
      (Matrix.nonneg_iff_posSemidef.mp (CFC.posPart_nonneg _)).isHermitian,
    le_add_of_nonneg_right (CFC.posPart_nonneg _), expandsOn_of_le hf hh le_rfl⟩
  have hU := (posSemidef_ups Q Z).isHermitian
  have hU_psd := posSemidef_ups Q Z
  have hcard := finrank_span_eigenvectors_gt hU ((upsThreshold f h : ℝ) / 2)
  have hmarkov : (upsThreshold f h : ℝ) / 2 *
      (Module.finrank ℝ (aboveEigenspace (ups Q Z) (upsThreshold f h / 2)) : ℝ) ≤
      dichotomyGap f h := by
    rw [aboveEigenspace, hcard]
    calc (upsThreshold f h : ℝ) / 2 *
            (#{i : Fin n | (upsThreshold f h : ℝ) / 2 < hU.eigenvalues i} : ℝ)
        = ∑ _ ∈ univ.filter (fun i : Fin n => (upsThreshold f h : ℝ) / 2 < hU.eigenvalues i),
            ((upsThreshold f h : ℝ) / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ univ.filter (fun i : Fin n => (upsThreshold f h : ℝ) / 2 < hU.eigenvalues i),
            hU.eigenvalues i := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2.le
      _ ≤ ∑ i : Fin n, hU.eigenvalues i :=
          Finset.sum_le_univ_sum_of_nonneg fun i => hU_psd.eigenvalues_nonneg i
      _ = (ups Q Z).trace := by simpa using hU.trace_eq_sum_eigenvalues.symm
      _ = (slack Q Z)⁺.trace := trace_partialTraceRight _
      _ ≤ dichotomyGap f h :=
          (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg f) hZ.psd.trace_nonneg)).trans
            hZ.small
  have hb_pos : (0 : ℝ) < upsThreshold f h := upsThreshold_pos hf hh
  have hh_pos : (0 : ℝ) < h := by exact_mod_cast hh
  have ht_pos : (0 : ℝ) < tt h := tt_pos hh
  have hd2_pos : (0 : ℝ) < halfFlatDim f h := by exact_mod_cast halfFlatDim_pos hf hh
  have hd12 : (flatDim f h : ℝ) ≤ 2 * halfFlatDim f h := by linarith [le_halfFlatDim f h]
  calc (Module.finrank ℝ (aboveEigenspace (ups Q Z) (upsThreshold f h / 2)) : ℝ)
      ≤ 2 * dichotomyGap f h / upsThreshold f h := by
        rw [le_div_iff₀ hb_pos]
        linarith
    _ = f * flatDim f h / (100 * h * halfFlatDim f h) := by
        simp only [dichotomyGap, upsThreshold, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
          Rat.cast_natCast, Rat.cast_ofNat]
        field_simp [hh_pos.ne', ht_pos.ne', hd2_pos.ne']
        ring
    _ ≤ f * (2 * halfFlatDim f h) / (100 * h * halfFlatDim f h) := by gcongr
    _ = f / (50 * h) := by
        field_simp [hh_pos.ne', hd2_pos.ne']
        ring

/-- The high-eigenvalue subspace `𝒜` of `ups Q Z` (eigenvalues strictly above `b_* / 2`) equals the
span of eigenvectors of `stretch h Q Z` with eigenvalues strictly below `3 / 2`. -/
theorem aboveEigenspace_eq (hf : 0 < f) (hh : 0 < h)
    (Q : Matrix (Fin n × Fin f) (Fin n × Fin f) ℝ) (Z : Matrix (Fin f) (Fin f) ℝ) :
    aboveEigenspace (ups Q Z) (upsThreshold f h / 2) =
      Submodule.span ℝ {v : Fin n → ℝ | ∃ μ : ℝ, μ < 3 / 2 ∧ stretch h Q Z *ᵥ v = μ • v} := by
  have hU := (posSemidef_ups Q Z).isHermitian
  let d' : Fin n → ℝ := fun k => 1 + max (1 - (upsThreshold f h : ℝ)⁻¹ * hU.eigenvalues k) 0
  have hU_eig (i : Fin n) :
      stretch h Q Z *ᵥ (hU.eigenvectorBasis i).ofLp = d' i • (hU.eigenvectorBasis i).ofLp := by
    have hdiag : stretch h Q Z = (hU.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        diagonal d' * (hU.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᴴ := by
      simpa [stretch_eq_cfc, d', Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
        Matrix.star_eq_conjTranspose, Function.comp_def] using hU.cfc_eq _
    rw [hdiag, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hcol : (hU.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᴴ *ᵥ
        (hU.eigenvectorBasis i).ofLp = Pi.single i 1 := by
      simpa [Matrix.star_eq_conjTranspose] using hU.star_eigenvectorUnitary_mulVec i
    rw [hcol, Matrix.diagonal_mulVec_single, mul_one, Matrix.mulVec_single]
    ext j
    simp [mul_comm]
  have hspan_U := span_eigenvectors_eq_of_basis hU.eigenvectorBasis hU.eigenvalues
    hU.mulVec_eigenvectorBasis (Set.Ioi ((upsThreshold f h : ℝ) / 2))
  have hspan_S := span_eigenvectors_eq_of_basis hU.eigenvectorBasis d' hU_eig (Set.Iio (3 / 2))
  have hset : {i : Fin n | hU.eigenvalues i ∈ Set.Ioi ((upsThreshold f h : ℝ) / 2)} =
      {i : Fin n | d' i ∈ Set.Iio (3 / 2)} := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi, Set.mem_Iio, d', ← lt_sub_iff_add_lt', max_lt_iff,
      sub_lt_comm, lt_inv_mul_iff₀ (upsThreshold_pos hf hh)]
    exact ⟨fun hlt => ⟨by linarith, by norm_num⟩, fun hlt => by linarith [hlt.1]⟩
  change Submodule.span ℝ {v : Fin n → ℝ | ∃ μ ∈ Set.Ioi ((upsThreshold f h : ℝ) / 2),
      ups Q Z *ᵥ v = μ • v} =
    Submodule.span ℝ {v : Fin n → ℝ | ∃ μ ∈ Set.Iio (3 / 2), stretch h Q Z *ᵥ v = μ • v}
  rw [hspan_U, hspan_S, hset]

private theorem sum_quad_orthonormal_le_trace {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {k : ℕ} {w : Fin k → EuclideanSpace ℝ ι}
    (hw : Orthonormal ℝ w) :
    ∑ j : Fin k, (w j).ofLp ⬝ᵥ (A *ᵥ (w j).ofLp) ≤ A.trace := by
  classical
  have hH := hA.isHermitian
  have hquad (j : Fin k) : (w j).ofLp ⬝ᵥ (A *ᵥ (w j).ofLp) =
      ∑ i : ι, hH.eigenvalues i * ⟪hH.eigenvectorBasis i, w j⟫_ℝ ^ 2 := by
    have h1 := hH.re_star_dotProduct_cfc_mulVec id (w j).ofLp
    rw [cfc_id ℝ _ hH.isSelfAdjoint] at h1
    simp only [RCLike.re_to_real, star_trivial, Real.norm_eq_abs, sq_abs] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      Matrix.IsHermitian.eigenvectorUnitary_apply, PiLp.inner_apply, mul_comm]
  have htr : A.trace = ∑ i : ι, hH.eigenvalues i := by simpa using hH.trace_eq_sum_eigenvalues
  rw [Finset.sum_congr rfl fun j _ => hquad j, Finset.sum_comm, htr]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.mul_sum]
  have hbessel : ∑ j : Fin k, ⟪hH.eigenvectorBasis i, w j⟫_ℝ ^ 2 ≤ 1 := by
    have hb := hw.tsum_inner_products_le (hH.eigenvectorBasis i)
    rw [tsum_fintype, hH.eigenvectorBasis.orthonormal.1 i, one_pow] at hb
    simpa [real_inner_comm, Real.norm_eq_abs, sq_abs] using hb
  exact (mul_le_mul_of_nonneg_left hbessel (hA.eigenvalues_nonneg i)).trans_eq (mul_one _)

private theorem sum_quad_tensor_le {Y : Matrix (Fin n × Fin f) (Fin n × Fin f) ℝ}
    (hY : Y.PosSemidef) (a : Fin n → ℝ) {k : ℕ} {w : Fin k → EuclideanSpace ℝ (Fin f)}
    (hw : Orthonormal ℝ w) :
    ∑ j : Fin k, (fun p : Fin n × Fin f => a p.1 * (w j).ofLp p.2) ⬝ᵥ
      (Y *ᵥ fun p => a p.1 * (w j).ofLp p.2) ≤ a ⬝ᵥ (partialTraceRight Y *ᵥ a) := by
  let E : Matrix (Fin f) (Fin n × Fin f) ℝ := Matrix.of fun b p => if p.2 = b then a p.1 else 0
  have hslice (j : Fin k) : (fun p : Fin n × Fin f => a p.1 * (w j).ofLp p.2) ⬝ᵥ
      (Y *ᵥ fun p => a p.1 * (w j).ofLp p.2) = (w j).ofLp ⬝ᵥ ((E * Y * Eᵀ) *ᵥ (w j).ofLp) := by
    conv_rhs =>
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec,
        (Matrix.mulVec_transpose E _).symm,
        show Eᵀ *ᵥ (w j).ofLp = fun p => a p.1 * (w j).ofLp p.2 from
          funext fun ⟨_, _⟩ => by simp [E, Matrix.mulVec, dotProduct]]
  have htr : (E * Y * Eᵀ).trace = a ⬝ᵥ (partialTraceRight Y *ᵥ a) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, E,
      Matrix.of_apply, Fintype.sum_prod_type, mul_ite, mul_zero, ite_mul, zero_mul, dotProduct,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.mulVec, partialTraceRight_apply,
      Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  exact (Finset.sum_congr rfl fun j _ => hslice j).trans_le
    ((sum_quad_orthonormal_le_trace (hY.mul_mul_conjTranspose_same E) hw).trans_eq htr)

/-- First half of Lemma 7.5(b): given a `Dual` certificate `Z` and a subspace `𝓕` of dimension at
least `d₁`, there exist `k ≥ d₂` orthonormal vectors in `𝓕` with `zⱼᵀ Z zⱼ ≤ 1 / (2 t²)`. -/
private theorem Dual.exists_small_orthonormal (hZ : Dual h Q Z) (hf : 0 < f) (hh : 0 < h)
    (𝓕 : Submodule ℝ (EuclideanSpace ℝ (Fin f))) (h𝓕 : flatDim f h ≤ Module.finrank ℝ 𝓕) :
    ∃ (k : ℕ) (w : Fin k → EuclideanSpace ℝ (Fin f)),
      halfFlatDim f h ≤ k ∧ Orthonormal ℝ w ∧
      ∀ j, w j ∈ 𝓕 ∧ (w j).ofLp ⬝ᵥ (Z *ᵥ (w j).ofLp) ≤ 1 / (2 * (tt h : ℝ) ^ 2) := by
  let e := stdOrthonormalBasis ℝ 𝓕
  let lam : Fin (Module.finrank ℝ 𝓕) → ℝ := fun j =>
    (e j : EuclideanSpace ℝ (Fin f)).ofLp ⬝ᵥ (Z *ᵥ (e j : EuclideanSpace ℝ (Fin f)).ofLp)
  have he_orth : Orthonormal ℝ fun j => (e j : EuclideanSpace ℝ (Fin f)) :=
    orthonormal_iff_ite.mpr fun i j => by
      simpa [Submodule.coe_inner] using orthonormal_iff_ite.mp e.orthonormal i j
  let large := univ.filter fun j : Fin (Module.finrank ℝ 𝓕) => 1 / (2 * (tt h : ℝ) ^ 2) < lam j
  have hmarkov : 1 / (2 * (tt h : ℝ) ^ 2) * (#large : ℝ) ≤ (dichotomyGap f h : ℝ) / f :=
    calc _ = ∑ _ ∈ large, (1 / (2 * (tt h : ℝ) ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ j ∈ large, lam j := Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2.le
      _ ≤ ∑ j, lam j := Finset.sum_le_univ_sum_of_nonneg fun j => by
          simpa [lam, star_trivial] using hZ.psd.dotProduct_mulVec_nonneg (e j).val.ofLp
      _ ≤ Z.trace := sum_quad_orthonormal_le_trace hZ.psd he_orth
      _ ≤ (dichotomyGap f h : ℝ) / f := (le_div_iff₀ (Nat.cast_pos.mpr hf)).mpr <| by
          have hnn : 0 ≤ (slack Q Z)⁺.trace :=
            (Matrix.nonneg_iff_posSemidef.mp (CFC.posPart_nonneg _)).trace_nonneg
          linarith [hZ.small]
  have hfew : (#large : ℝ) ≤ (flatDim f h : ℝ) / 2 :=
    calc (#large : ℝ) ≤ 2 * (tt h : ℝ) ^ 2 * ((dichotomyGap f h : ℝ) / f) := by
          rwa [one_div, inv_mul_le_iff₀ (mul_pos two_pos (sq_pos_of_pos (tt_pos hh)))] at hmarkov
      _ = (flatDim f h : ℝ) / (100 * h) := by
          simp only [dichotomyGap, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast,
            Rat.cast_ofNat]
          field_simp [(Nat.cast_pos.mpr hf).ne', (tt_pos hh).ne', (Nat.cast_pos.mpr hh).ne']
          ring
      _ ≤ (flatDim f h : ℝ) / 2 := div_le_div_of_nonneg_left (Nat.cast_nonneg _) two_pos
          (by exact_mod_cast (show 2 ≤ 100 * h by omega))
  have htot : (#large : ℝ) + (#(largeᶜ) : ℝ) = Module.finrank ℝ 𝓕 := by
    exact_mod_cast (Finset.card_add_card_compl large).trans (Fintype.card_fin _)
  let emb := (largeᶜ).orderEmbOfFin rfl
  refine ⟨#(largeᶜ), fun j => (e (emb j) : EuclideanSpace ℝ (Fin f)),
    Nat.ceil_le.mpr ((Rat.cast_le (K := ℝ)).mp (by
      simpa [halfFlatDim] using (show (flatDim f h : ℝ) / 2 ≤ #(largeᶜ) by
        linarith [show (flatDim f h : ℝ) ≤ Module.finrank ℝ 𝓕 by exact_mod_cast h𝓕]))),
    he_orth.comp emb emb.injective, fun j => ⟨(e (emb j)).property,
      not_lt.mp fun hlt => Finset.mem_compl.mp ((largeᶜ).orderEmbOfFin_mem rfl j)
        (Finset.mem_filter.mpr ⟨mem_univ _, hlt⟩)⟩⟩

private theorem norm_sub_posPart_le (hQ : Q.IsHermitian) (hZ : Z.IsHermitian)
    (hle1 : (slack Q Z)⁺ ≤ 1) {u : Fin n → ℝ} {z : Fin f → ℝ} {t : ℝ} (ht : 0 < t)
    (hu : u ⬝ᵥ u = 1) (hz : z ⬝ᵥ z = 1)
    (hsmallQ : (fun p : Fin n × Fin f => u p.1 * z p.2) ⬝ᵥ
      (Q *ᵥ fun p => u p.1 * z p.2) ≤ 1 / (2 * t ^ 2))
    (hsmallZ : z ⬝ᵥ (Z *ᵥ z) ≤ 1 / (2 * t ^ 2)) :
    ‖WithLp.toLp 2 ((1 - (slack Q Z)⁺) *ᵥ fun p : Fin n × Fin f => u p.1 * z p.2)‖ ≤ 1 / t := by
  let uz : Fin n × Fin f → ℝ := fun p => u p.1 * z p.2
  have huz1 : uz ⬝ᵥ uz = 1 := by rw [tensor_dotProduct, hu, hz, mul_one]
  have hkron : ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Z) *ᵥ uz = fun p => u p.1 * (Z *ᵥ z) p.2 := by
    simpa [uz, Matrix.one_mulVec] using
      Cslib.ForMathlib.Matrix.kronecker_mulVec_mul (1 : Matrix (Fin n) (Fin n) ℝ) Z u z
  have hquad_kron : uz ⬝ᵥ (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Z) *ᵥ uz) = z ⬝ᵥ (Z *ᵥ z) := by
    rw [hkron, ← one_mul (z ⬝ᵥ (Z *ᵥ z)), ← hu]
    simp only [uz, dotProduct, Fintype.sum_prod_type, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hpos_ge : 1 - 1 / t ^ 2 ≤ uz ⬝ᵥ ((slack Q Z)⁺ *ᵥ uz) := by
    have hle := (Matrix.le_iff.mp (CFC.le_posPart (a := slack Q Z)
      (isHermitian_slack hQ hZ).isSelfAdjoint)).dotProduct_mulVec_nonneg uz
    simp only [Matrix.sub_mulVec, dotProduct_sub, star_trivial] at hle
    nth_rw 2 [slack] at hle
    rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_sub,
      huz1, hquad_kron] at hle
    have hsub : 1 - 1 / t ^ 2 = 1 - 1 / (2 * t ^ 2) - 1 / (2 * t ^ 2) := by ring
    linarith
  have hsq_le := norm_sq_mulVec_le_quad (Matrix.le_iff.mp hle1)
    (sub_le_self (1 : Matrix (Fin n × Fin f) _ ℝ) (CFC.posPart_nonneg _)) uz
  refine le_of_sq_le_sq (hsq_le.trans ?_) (by positivity)
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, huz1, div_pow, one_pow]
  linarith

/-- Core projection bound of Lemma 7.5(b): for a unit vector `u` flat on unit vectors `z ∈ 𝓕`,
if `aᵀ Υ a ≤ b_* ‖a‖²`, then `a ⬝ᵥ u ≤ (2 / t) ‖a‖`. -/
private theorem Dual.dot_le_of_ups_quad_le (hZ : Dual h Q Z) (hf : 0 < f) (hh : 0 < h)
    (hQ : Q.PosSemidef) {u : Fin n → ℝ} (hu : u ⬝ᵥ u = 1)
    (𝓕 : Submodule ℝ (EuclideanSpace ℝ (Fin f))) (h𝓕 : flatDim f h ≤ Module.finrank ℝ 𝓕)
    (hv : ∀ z ∈ 𝓕, ‖z‖ = 1 → (fun p : Fin n × Fin f => u p.1 * z.ofLp p.2) ⬝ᵥ
      (Q *ᵥ fun p => u p.1 * z.ofLp p.2) ≤ 1 / (2 * (tt h : ℝ) ^ 2))
    {a : Fin n → ℝ} (ha : a ⬝ᵥ (ups Q Z *ᵥ a) ≤ (upsThreshold f h : ℝ) * (a ⬝ᵥ a)) :
    a ⬝ᵥ u ≤ 2 / tt h * ‖WithLp.toLp 2 a‖ := by
  obtain ⟨k, w, hmany, horth, hsmall⟩ := hZ.exists_small_orthonormal hf hh 𝓕 h𝓕
  have : Nonempty (Fin k) := ⟨⟨0, lt_of_lt_of_le (halfFlatDim_pos hf hh) hmany⟩⟩
  set Y := (slack Q Z)⁺
  have hYpsd : Y.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.posPart_nonneg _)
  have hYle1 : Y ≤ 1 := by
    have hS := Cslib.ForMathlib.ZLattice.CoarseDichotomy.isHermitian_slack_of_dual hZ
    have hSle1 : slack Q Z ≤ (1 : ℝ) • (1 : Matrix (Fin n × Fin f) (Fin n × Fin f) ℝ) := by
      rw [one_smul, slack, sub_sub]
      exact sub_le_self _ (Matrix.nonneg_iff_posSemidef.mpr
        (hQ.add (Matrix.PosSemidef.one.kronecker hZ.psd)))
    rw [show Y = cfc (fun x : ℝ => max x 0) (slack Q Z) from posPart_eq_cfc _,
      ← cfc_const_one ℝ (slack Q Z) (ha := hS.isSelfAdjoint), hS.cfc_le_cfc_iff]
    exact fun i => max_le (hS.le_smul_one_iff_eigenvalues_le.mp hSle1 i) zero_le_one
  have hsum_le : ∑ j : Fin k, (fun p : Fin n × Fin f => a p.1 * (w j).ofLp p.2) ⬝ᵥ
      (Y *ᵥ fun p => a p.1 * (w j).ofLp p.2) ≤ k * (1 / tt h * ‖WithLp.toLp 2 a‖) ^ 2 := by
    refine ((sum_quad_tensor_le hYpsd a horth).trans ha).trans ?_
    rw [dotProduct_self_eq_norm_sq, show (upsThreshold f h : ℝ) * ‖WithLp.toLp 2 a‖ ^ 2 =
        halfFlatDim f h * (1 / tt h * ‖WithLp.toLp 2 a‖) ^ 2 by
      simp only [upsThreshold, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast]
      ring]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmany) (sq_nonneg _)
  obtain ⟨j, -, hleast⟩ := Finset.exists_le_of_sum_le (s := (univ : Finset (Fin k))) univ_nonempty
    (hsum_le.trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
  let z := (w j).ofLp
  have hz1 : z ⬝ᵥ z = 1 := orthonormal_dotProduct_self horth j
  let uz : Fin n × Fin f → ℝ := fun p => u p.1 * z p.2
  let az : Fin n × Fin f → ℝ := fun p => a p.1 * z p.2
  have hnear : ‖WithLp.toLp 2 ((1 - Y) *ᵥ uz)‖ ≤ 1 / tt h :=
    norm_sub_posPart_le hQ.isHermitian hZ.psd.isHermitian hYle1 (tt_pos hh) hu hz1
      (hv (w j) (hsmall j).1 (horth.1 j)) (hsmall j).2
  have himg : ‖WithLp.toLp 2 (Y *ᵥ az)‖ ≤ 1 / tt h * ‖WithLp.toLp 2 a‖ :=
    le_of_sq_le_sq ((norm_sq_mulVec_le_quad hYpsd hYle1 az).trans hleast)
      (mul_nonneg (by positivity) (norm_nonneg _))
  have hnorm_ten (v : Fin n → ℝ) :
      ‖WithLp.toLp 2 (fun p : Fin n × Fin f => v p.1 * z p.2)‖ = ‖WithLp.toLp 2 v‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      simp only [← dotProduct_self_eq_norm_sq, tensor_dotProduct, hz1, mul_one]
  have hu_norm : ‖WithLp.toLp 2 u‖ = 1 :=
    (sq_eq_one_iff.mp (by rw [← dotProduct_self_eq_norm_sq, hu])).resolve_right
      (by linarith [norm_nonneg (WithLp.toLp 2 u)])
  have hsplit : a ⬝ᵥ u = (Y *ᵥ az) ⬝ᵥ uz + az ⬝ᵥ ((1 - Y) *ᵥ uz) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
      show az ⬝ᵥ uz = a ⬝ᵥ u by rw [tensor_dotProduct, hz1, mul_one], dotProduct_mulVec,
      ← Matrix.mulVec_transpose, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      hYpsd.isHermitian.eq]
    ring
  have hcs (x y : Fin n × Fin f → ℝ) : x ⬝ᵥ y ≤ ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ := by
    simpa [PiLp.inner_apply, dotProduct, mul_comm] using
      real_inner_le_norm (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  have h1 := hcs (Y *ᵥ az) uz
  have h2 := hcs az ((1 - Y) *ᵥ uz)
  rw [hnorm_ten u, hu_norm, mul_one] at h1
  rw [hnorm_ten a] at h2
  have htwo : 1 / (tt h : ℝ) + 1 / tt h = 2 / tt h := by ring
  nlinarith [norm_nonneg (WithLp.toLp 2 a)]

/-- Lemma 7.5(b): for a unit vector `u` and a subspace `𝓕` of dimension at least `d₁`, if `Q` is at
most `1 / (2 t²)` on rank-one tensors `u ⊗ z` for every unit vector `z ∈ 𝓕`, then `‖Υ‖ ≥ b_*` and
`‖P u‖² ≤ 1 + 12 / t²`. -/
theorem lo_short (hf : 0 < f) (hh : 0 < h) (hQ : Q.PosSemidef) (hZ : Dual h Q Z)
    {u : Fin n → ℝ} (hu : ‖WithLp.toLp 2 u‖ = 1)
    (𝓕 : Submodule ℝ (EuclideanSpace ℝ (Fin f))) (h𝓕 : flatDim f h ≤ Module.finrank ℝ 𝓕)
    (hv : ∀ z ∈ 𝓕, ‖z‖ = 1 → (fun p : Fin n × Fin f => u p.1 * z.ofLp p.2) ⬝ᵥ
      (Q *ᵥ fun p => u p.1 * z.ofLp p.2) ≤ 1 / (2 * (tt h : ℝ) ^ 2)) :
    (upsThreshold f h : ℝ) ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (ups Q Z)‖ ∧
      ‖WithLp.toLp 2 (stretch h Q Z *ᵥ u)‖ ^ 2 ≤ 1 + 12 / (tt h : ℝ) ^ 2 := by
  have hu1 : u ⬝ᵥ u = 1 := by rw [dotProduct_self_eq_norm_sq, hu, one_pow]
  have hU := (posSemidef_ups Q Z).isHermitian
  let U : Matrix (Fin n) (Fin n) ℝ := hU.eigenvectorUnitary
  have hU_orth : Uᴴ * U = 1 := Unitary.coe_star_mul_self hU.eigenvectorUnitary
  set c := Uᴴ *ᵥ u
  let low : Fin n → ℝ := fun i => if hU.eigenvalues i < upsThreshold f h then c i else 0
  let g : ℝ → ℝ := fun x => 1 + max (1 - (upsThreshold f h : ℝ)⁻¹ * x) 0
  have htotal : ∑ i : Fin n, c i ^ 2 = 1 := (sum_sq_eigenvectorUnitary_mulVec hU u).trans hu1
  have hcomp : ∑ i : Fin n, low i ^ 2 ≤ (2 / (tt h : ℝ)) ^ 2 := by
    let a := U *ᵥ low
    have ha_dot : a ⬝ᵥ a = ∑ i : Fin n, low i ^ 2 := by
      simpa [dotProduct, sq, RCLike.re_to_real, Real.norm_eq_abs, sq_abs, star_trivial, a] using
        Matrix.sum_norm_sq_isometry_mulVec hU_orth low
    have hUa : Uᴴ *ᵥ a = low := by rw [Matrix.mulVec_mulVec, hU_orth, Matrix.one_mulVec]
    have hdot_eq : a ⬝ᵥ u = ∑ i : Fin n, low i ^ 2 := by
      rw [dotProduct_comm, dotProduct_mulVec, ← Matrix.mulVec_transpose, show Uᵀ = Uᴴ from rfl]
      exact Finset.sum_congr rfl fun i _ => by
        by_cases hlt : hU.eigenvalues i < upsThreshold f h <;> simp [c, low, hlt, sq]
    have ha_quad : a ⬝ᵥ (ups Q Z *ᵥ a) ≤ (upsThreshold f h : ℝ) * (a ⬝ᵥ a) := by
      have h1 := hU.re_star_dotProduct_cfc_mulVec id a
      rw [cfc_id ℝ _ hU.isSelfAdjoint, hUa] at h1
      simp only [RCLike.re_to_real, Real.norm_eq_abs, sq_abs, star_trivial] at h1
      rw [h1, ha_dot, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        by_cases hlt : hU.eigenvalues i < upsThreshold f h
        · exact mul_le_mul_of_nonneg_right hlt.le (sq_nonneg _)
        · simp [low, hlt]
    have hle := hZ.dot_le_of_ups_quad_le hf hh hQ hu1 𝓕 h𝓕 hv ha_quad
    rw [hdot_eq, ← ha_dot, dotProduct_self_eq_norm_sq] at hle
    nlinarith [sq_nonneg (‖WithLp.toLp 2 a‖ - 2 / (tt h : ℝ)), ha_dot, dotProduct_self_eq_norm_sq a]
  constructor
  · by_contra hlt
    push Not at hlt
    have hall : low = c := funext fun i => ite_eq_left_iff.mpr fun hge => False.elim <| hge <|
      ((le_abs_self _).trans ((opNorm_toEuclideanCLM_le_iff_eigenvalues hU
        (norm_nonneg _)).mp le_rfl i)).trans_lt hlt
    rw [hall, htotal] at hcomp
    linarith [pow_lt_one₀ (by positivity : (0 : ℝ) ≤ 2 / tt h)
      ((div_lt_one (tt_pos hh)).mpr (by exact_mod_cast (show 2 < 16 * h by omega))) two_ne_zero]
  · have heach (i : Fin n) : g (hU.eigenvalues i) ^ 2 * c i ^ 2 ≤ c i ^ 2 + 3 * low i ^ 2 := by
      by_cases hlt : hU.eigenvalues i < upsThreshold f h
      · have h0 := mul_nonneg (inv_nonneg.mpr (upsThreshold_pos hf hh).le)
          ((posSemidef_ups Q Z).eigenvalues_nonneg i)
        have hsq4 : g (hU.eigenvalues i) ^ 2 ≤ 4 := by
          dsimp only [g]
          nlinarith [le_max_right (1 - (upsThreshold f h : ℝ)⁻¹ * hU.eigenvalues i) 0,
            max_le (sub_le_self 1 h0) zero_le_one]
        simp only [low, hlt, ↓reduceIte]
        nlinarith [sq_nonneg (c i)]
      · simp only [g, low, hlt, ↓reduceIte, max_eq_right (sub_nonpos.mpr
          ((one_le_inv_mul₀ (upsThreshold_pos hf hh)).mpr (not_lt.mp hlt))), add_zero, one_mul,
          sq, mul_zero, le_rfl]
    calc ‖WithLp.toLp 2 (stretch h Q Z *ᵥ u)‖ ^ 2
        = ∑ i : Fin n, g (hU.eigenvalues i) ^ 2 * c i ^ 2 := by
          rw [stretch_eq_cfc, norm_sq_cfc_mulVec hU (by fun_prop)]
      _ ≤ ∑ i : Fin n, (c i ^ 2 + 3 * low i ^ 2) := Finset.sum_le_sum fun i _ => heach i
      _ ≤ 1 + 12 / (tt h : ℝ) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, htotal]
          nlinarith [show 3 * (2 / (tt h : ℝ)) ^ 2 = 12 / (tt h : ℝ) ^ 2 by ring]

private theorem norm_mulVec_le_of_near_stretch {P' : Matrix (Fin n) (Fin n) ℝ} {ς : ℝ}
    (hnear : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (P' - stretch h Q Z)‖ ≤ ς) (u : Fin n → ℝ) :
    ‖WithLp.toLp 2 (P' *ᵥ u)‖ ≤ (1 + ς) * ‖WithLp.toLp 2 (stretch h Q Z *ᵥ u)‖ := by
  have hone_le : 1 ≤ stretch h Q Z := le_add_of_nonneg_right (CFC.posPart_nonneg _)
  have hexp : ‖WithLp.toLp 2 u‖ ≤ ‖WithLp.toLp 2 (stretch h Q Z *ᵥ u)‖ := by
    have hnn := (Matrix.le_iff.mp hone_le).dotProduct_mulVec_nonneg u
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, star_trivial] at hnn
    simpa using le_norm_mulVec_of_quad (c := 1) (by linarith)
  have hdiff : ‖WithLp.toLp 2 ((P' - stretch h Q Z) *ᵥ u)‖ ≤ ς * ‖WithLp.toLp 2 u‖ := by
    have hclm := ContinuousLinearMap.le_opNorm
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (P' - stretch h Q Z)) (WithLp.toLp 2 u)
    have heq : Matrix.toEuclideanCLM (𝕜 := ℝ) (P' - stretch h Q Z) (WithLp.toLp 2 u) =
        WithLp.toLp 2 ((P' - stretch h Q Z) *ᵥ u) := by
      ext j
      simp [Matrix.sub_mulVec]
    rw [heq] at hclm
    exact hclm.trans (mul_le_mul_of_nonneg_right hnear (norm_nonneg _))
  have htri : ‖WithLp.toLp 2 (P' *ᵥ u)‖ ≤
      ‖WithLp.toLp 2 (stretch h Q Z *ᵥ u)‖ + ‖WithLp.toLp 2 ((P' - stretch h Q Z) *ᵥ u)‖ := by
    have heq : WithLp.toLp 2 (P' *ᵥ u) =
        WithLp.toLp 2 (stretch h Q Z *ᵥ u) + WithLp.toLp 2 ((P' - stretch h Q Z) *ᵥ u) := by
      ext j
      simp [Matrix.sub_mulVec, add_sub_cancel]
    rw [heq]
    exact norm_add_le _ _
  have hς : 0 ≤ ς := (norm_nonneg _).trans hnear
  nlinarith

/-- Approximate restart guarantees for any `P'` satisfying `DualStep c ς h Q Z (some P')`
with `1 / 2 < c`. -/
theorem DualStep.restart (hf : 0 < f) (hh : 0 < h) {c ς : ℝ} (hc : 1 / 2 < c)
    {P' : Matrix (Fin n) (Fin n) ℝ} (hP : DualStep c ς h Q Z (some P')) :
    1 ≤ P' ∧ ExpandsOn P' (aboveEigenspace (ups Q Z) (upsThreshold f h / 2)) ∧
      1 ≤ Module.finrank ℝ (aboveEigenspace (ups Q Z) (upsThreshold f h / 2)) ∧
      ∀ u : Fin n → ℝ,
        ‖WithLp.toLp 2 (P' *ᵥ u)‖ ≤ (1 + ς) * ‖WithLp.toLp 2 (stretch h Q Z *ᵥ u)‖ := by
  obtain ⟨hnorm_ge, hle, hnear⟩ := hP
  have hone_le : 1 ≤ stretch h Q Z := le_add_of_nonneg_right (CFC.posPart_nonneg _)
  refine ⟨hone_le.trans hle, expandsOn_of_le hf hh hle, ?_, norm_mulVec_le_of_near_stretch hnear⟩
  have hhalf_lt : (upsThreshold f h : ℝ) / 2 < ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (ups Q Z)‖ := by
    nlinarith [upsThreshold_pos hf hh]
  have hU := (posSemidef_ups Q Z).isHermitian
  have hex : ∃ i : Fin n, (upsThreshold f h : ℝ) / 2 < hU.eigenvalues i := by
    by_contra hall
    push Not at hall
    have hle_op := (opNorm_toEuclideanCLM_le_iff_eigenvalues hU
      (half_pos (upsThreshold_pos hf hh)).le).mpr fun i => by
        rw [abs_of_nonneg ((posSemidef_ups Q Z).eigenvalues_nonneg i)]
        exact hall i
    linarith
  obtain ⟨i, hi⟩ := hex
  rw [aboveEigenspace, finrank_span_eigenvectors_gt hU ((upsThreshold f h : ℝ) / 2)]
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨mem_univ _, hi⟩⟩

end DualCase

/-! ### Lattice bridge to `ZLattice.minNormalizedDet` and `ZLattice.minimum` -/

section LatticeBridge

/-- The `ℤ`-lattice in `EuclideanSpace ℝ κ` generated by the rows of a real matrix `B`. -/
@[expose] def rowLattice {ι κ : Type*} (B : Matrix ι κ ℝ) : Submodule ℤ (EuclideanSpace ℝ κ) :=
  Submodule.span ℤ (Set.range fun i => WithLp.toLp 2 (B i))

/-- Right-multiplying `B` by `Pᵀ` maps `rowLattice B` by `P` on `EuclideanSpace ℝ κ`. -/
theorem rowLattice_mul_transpose {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix ι κ ℝ) (P : Matrix κ κ ℝ) :
    rowLattice (B * Pᵀ) =
      (rowLattice B).map ((Matrix.toEuclideanCLM (𝕜 := ℝ) P).toLinearMap.restrictScalars ℤ) := by
  rw [rowLattice, rowLattice, Submodule.map_span]
  congr 1
  ext y
  simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
  refine exists_congr fun i => ?_
  have heq : WithLp.toLp 2 ((B * Pᵀ) i) =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) P) (WithLp.toLp 2 (B i)) := by
    ext j
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  exact ⟨fun h => h.symm.trans heq |>.symm, fun h => heq.trans h⟩

/-- Lemma 2.4(a) / Section 7.3 restart monotonicity: transforming any row lattice `rowLattice B` by
a matrix `P` with `1 ≤ Pᵀ * P` does not decrease `ZLattice.minNormalizedDet`. -/
theorem minNormalizedDet_le_rowLattice_mul_transpose {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : Matrix ι κ ℝ} {P : Matrix κ κ ℝ} (hP : 1 ≤ Pᵀ * P) :
    minNormalizedDet (rowLattice B) ≤ minNormalizedDet (rowLattice (B * Pᵀ)) := by
  by_cases hbot : rowLattice B = ⊥
  · rw [rowLattice_mul_transpose, hbot, Submodule.map_bot]
  have hnorm : ∀ x : EuclideanSpace ℝ κ, ‖x‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) P x‖ := by
    intro x
    have hnn := (Matrix.le_iff.mp hP).dotProduct_mulVec_nonneg x.ofLp
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, star_trivial] at hnn
    have hlhs : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) P x‖ ^ 2 = x.ofLp ⬝ᵥ ((Pᵀ * P) *ᵥ x.ofLp) := by
      have h1 := Matrix.sum_norm_sq_mulVec_eq_re_dotProduct P x.ofLp
      simpa [EuclideanSpace.real_norm_sq_eq, Matrix.ofLp_toEuclideanCLM, RCLike.re_to_real,
        Real.norm_eq_abs, sq_abs, star_trivial,
        Matrix.conjTranspose_eq_transpose_of_trivial] using h1
    have hrhs : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := (dotProduct_self_eq_norm_sq x.ofLp).symm
    exact le_of_sq_le_sq (by linarith) (norm_nonneg _)
  rw [rowLattice_mul_transpose]
  exact minNormalizedDet_le_minNormalizedDet_map hbot
    (Matrix.toEuclideanCLM (𝕜 := ℝ) P).toLinearMap fun x _ => hnorm x

private theorem one_le_transpose_mul_of_one_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P' : Matrix ι ι ℝ} (hP : 1 ≤ P') : 1 ≤ P'ᵀ * P' := by
  have hPsd : P'.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (le_trans
    (Matrix.nonneg_iff_posSemidef.mpr Matrix.PosSemidef.one) hP)
  have hH := hPsd.isHermitian
  have hsq : P'ᵀ * P' = cfc (fun x : ℝ => x ^ 2) P' := by
    have ht : P'ᵀ = P' := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hH
    rw [ht, ← sq, cfc_pow_id (R := ℝ) P' 2 hH.isSelfAdjoint]
  rw [hsq, ← cfc_const_one ℝ P' (ha := hH.isSelfAdjoint), hH.cfc_le_cfc_iff]
  intro i
  have hi : 1 ≤ hH.eigenvalues i := by
    have hnn := (Matrix.le_iff.mp hP).dotProduct_mulVec_nonneg (hH.eigenvectorBasis i).ofLp
    have h1 := orthonormal_dotProduct_self hH.eigenvectorBasis.orthonormal i
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hH.mulVec_eigenvectorBasis i,
      dotProduct_smul, smul_eq_mul, h1, mul_one, star_trivial] at hnn
    linarith
  nlinarith

/-- Any dual-step restart `P'` preserves lower bounds on `ZLattice.minNormalizedDet`. -/
theorem minNormalizedDet_le_dualStep_restart {ι : Type*} {n f h : ℕ}
    {Q : Matrix (Fin n × Fin f) (Fin n × Fin f) ℝ} {Z : Matrix (Fin f) (Fin f) ℝ}
    {c ς : ℝ} {B : Matrix ι (Fin n) ℝ} {P' : Matrix (Fin n) (Fin n) ℝ}
    (hP : DualStep c ς h Q Z (some P')) :
    minNormalizedDet (rowLattice B) ≤ minNormalizedDet (rowLattice (B * P'ᵀ)) :=
  minNormalizedDet_le_rowLattice_mul_transpose
    (one_le_transpose_mul_of_one_le
      ((le_add_of_nonneg_right (CFC.posPart_nonneg _)).trans hP.2.1))

/-- YES-instance bridge combining Lemma 7.5(b) (`lo_short`), approximate restarts
(`DualStep.restart`), and `rowLattice`: if `u ∈ rowLattice B` is a nonzero vector whose unit
direction is `1 / (2 t²)`-flat for `Q` on a subspace `𝓕` of dimension at least `d₁`, then step 2
cannot return `none`, and any restart `P'` maps `u` to a nonzero vector in `rowLattice (B * P'ᵀ)`
with squared norm at most `(1 + ς)² (1 + 12 / t²) ‖u‖²`. -/
theorem dualStep_restart_short_vector {ι : Type*} {n f h : ℕ} (hf : 0 < f) (hh : 0 < h)
    {Q : Matrix (Fin n × Fin f) (Fin n × Fin f) ℝ} (hQ : Q.PosSemidef)
    {Z : Matrix (Fin f) (Fin f) ℝ} (hZ : Dual h Q Z) {c ς : ℝ}
    {B : Matrix ι (Fin n) ℝ} {u : EuclideanSpace ℝ (Fin n)} (huL : u ∈ rowLattice B)
    (hu0 : u ≠ 0) (𝓕 : Submodule ℝ (EuclideanSpace ℝ (Fin f)))
    (h𝓕 : flatDim f h ≤ Module.finrank ℝ 𝓕)
    (hflat : ∀ z ∈ 𝓕, ‖z‖ = 1 →
      (fun p : Fin n × Fin f => (‖u‖⁻¹ • u).ofLp p.1 * z.ofLp p.2) ⬝ᵥ
        (Q *ᵥ fun p => (‖u‖⁻¹ • u).ofLp p.1 * z.ofLp p.2) ≤ 1 / (2 * (tt h : ℝ) ^ 2)) :
    ¬ DualStep c ς h Q Z none ∧
      ∀ P' : Matrix (Fin n) (Fin n) ℝ, DualStep c ς h Q Z (some P') →
        let v := WithLp.toLp 2 (P' *ᵥ u.ofLp)
        v ∈ rowLattice (B * P'ᵀ) ∧ v ≠ 0 ∧
          ‖v‖ ^ 2 ≤ (1 + ς) ^ 2 * (1 + 12 / (tt h : ℝ) ^ 2) * ‖u‖ ^ 2 ∧
          minimum (rowLattice (B * P'ᵀ)) ≤ (1 + ς) * √(1 + 12 / (tt h : ℝ) ^ 2) * ‖u‖ := by
  have hunorm : ‖‖u‖⁻¹ • u‖ = 1 := norm_smul_inv_norm hu0
  obtain ⟨hups_ge, hstretch_le⟩ := lo_short hf hh hQ hZ hunorm 𝓕 h𝓕 hflat
  refine ⟨not_lt.mpr hups_ge, fun P' hP => ?_⟩
  have hone_le : 1 ≤ P' := (le_add_of_nonneg_right (CFC.posPart_nonneg _)).trans hP.2.1
  have hnear := norm_mulVec_le_of_near_stretch hP.2.2
  have hv_mem : WithLp.toLp 2 (P' *ᵥ u.ofLp) ∈ rowLattice (B * P'ᵀ) := by
    rw [rowLattice_mul_transpose]
    refine ⟨u, huL, ?_⟩
    ext j
    simp [Matrix.ofLp_toEuclideanCLM]
  have hv_ne : WithLp.toLp 2 (P' *ᵥ u.ofLp) ≠ 0 := by
    intro h0
    have hnn := (Matrix.le_iff.mp hone_le).dotProduct_mulVec_nonneg u.ofLp
    have hP0 : P' *ᵥ u.ofLp = 0 := congrArg WithLp.ofLp h0
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, hP0, zero_sub, dotProduct_neg,
      star_trivial, neg_nonneg] at hnn
    rw [dotProduct_self_eq_norm_sq] at hnn
    exact hu0 (norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg u]) (norm_nonneg u)))
  have hς : 0 ≤ ς := (norm_nonneg _).trans hP.2.2
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hscaled : ‖WithLp.toLp 2 (P' *ᵥ u.ofLp)‖ ^ 2 ≤
      (1 + ς) ^ 2 * (1 + 12 / (tt h : ℝ) ^ 2) * ‖u‖ ^ 2 := by
    have h1 := hnear (‖u‖⁻¹ • u).ofLp
    have hmul : WithLp.toLp 2 (P' *ᵥ u.ofLp) =
        ‖u‖ • WithLp.toLp 2 (P' *ᵥ (‖u‖⁻¹ • u).ofLp) := by
      ext j
      simp [Matrix.mulVec_smul, hu_pos.ne']
    rw [hmul, norm_smul, Real.norm_eq_abs, abs_of_pos hu_pos, mul_pow]
    calc ‖u‖ ^ 2 * ‖WithLp.toLp 2 (P' *ᵥ (‖u‖⁻¹ • u).ofLp)‖ ^ 2
        ≤ ‖u‖ ^ 2 * ((1 + ς) * ‖WithLp.toLp 2 (stretch h Q Z *ᵥ (‖u‖⁻¹ • u).ofLp)‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2) (sq_nonneg _)
      _ = (1 + ς) ^ 2 * ‖WithLp.toLp 2 (stretch h Q Z *ᵥ (‖u‖⁻¹ • u).ofLp)‖ ^ 2 * ‖u‖ ^ 2 := by
          ring
      _ ≤ (1 + ς) ^ 2 * (1 + 12 / (tt h : ℝ) ^ 2) * ‖u‖ ^ 2 := by
          have hst : ‖WithLp.toLp 2 (stretch h Q Z *ᵥ (‖u‖⁻¹ • u).ofLp)‖ ^ 2 ≤
              1 + 12 / (tt h : ℝ) ^ 2 := hstretch_le
          gcongr
  have hmin : minimum (rowLattice (B * P'ᵀ)) ≤
      (1 + ς) * √(1 + 12 / (tt h : ℝ) ^ 2) * ‖u‖ := by
    refine (minimum_le_norm hv_mem hv_ne).trans (le_of_sq_le_sq ?_ (by positivity))
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    exact hscaled
  exact ⟨hv_mem, hv_ne, hscaled, hmin⟩

end LatticeBridge

/-! ### Concrete non-vacuity witnesses -/

/-- Non-vacuity of both `Primal` (at `Q = 0`) and `Dual` (at `Q = 1`) for `n = 2, f = 1, h = 8`. -/
private example :
    Primal 8 (0 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ) 1 ∧
      Dual 8 (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ) 0 := by
  have hceil : flatDim 1 8 = 1 := by
    rw [flatDim]
    exact Nat.ceil_eq_iff (by norm_num) |>.mpr ⟨by norm_num, by norm_num⟩
  refine ⟨⟨Matrix.isHermitian_zero, Matrix.PosSemidef.one, le_rfl, ?_, ?_⟩,
    ⟨Matrix.isHermitian_one, Matrix.PosSemidef.zero, ?_⟩⟩
  · have htr : partialTraceLeft (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ) =
        (2 * (1 : ℕ) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext a b
      fin_cases a
      fin_cases b
      simp [partialTraceLeft_apply]
    exact htr.le
  · have htr : ((1 - (0 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ)) * 1).trace = 2 := by
      simp [Fintype.card_prod]
    rw [htr]
    norm_num [dichotomyGap, hceil, tt]
  · have hslack : slack (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ) 0 = 0 := by
      simp [slack]
    rw [hslack, CFC.posPart_zero]
    norm_num [dichotomyGap, hceil, tt]

/-- Non-vacuity of `minNormalizedDet_le_rowLattice_mul_transpose` on `ℤ²` with `P = diag(2, 1)`. -/
private example :
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    minNormalizedDet (rowLattice B) ≤ minNormalizedDet (rowLattice (B * Pᵀ)) ∧
      minimum (rowLattice (B * Pᵀ)) ≤ 1 := by
  intro B P
  have hP : (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ Pᵀ * P := by
    have hdiag : Pᵀ * P - 1 = Matrix.diagonal ![3, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [P]
      norm_num
    rw [Matrix.le_iff, hdiag, Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  refine ⟨minNormalizedDet_le_rowLattice_mul_transpose hP, ?_⟩
  have hmem : WithLp.toLp 2 ((B * Pᵀ) 1) ∈ rowLattice (B * Pᵀ) := Submodule.subset_span ⟨1, rfl⟩
  have hnorm : ‖WithLp.toLp 2 ((B * Pᵀ) 1)‖ = 1 := by
    have hsq : ‖WithLp.toLp 2 ((B * Pᵀ) 1)‖ ^ 2 = 1 := by
      simp [B, P, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    exact (sq_eq_one_iff.mp hsq).resolve_right
      (by linarith [norm_nonneg (WithLp.toLp 2 ((B * Pᵀ) 1))])
  have hne : WithLp.toLp 2 ((B * Pᵀ) 1) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  exact (minimum_le_norm hmem hne).trans_eq hnorm

end ZLattice.CoarseDichotomy
