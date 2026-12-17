/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Convex.StdSimplex
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.GramLeverage
public import Mathlib.Analysis.Matrix.Order

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quadratic PTF Energy-to-Margin Minimax Duality

This module formalizes the exact semidefinite-programming minimax duality characterizing
arbitrary-rank quadratic polynomial threshold function (PTF) feasibility and optimal
energy-to-margin ratios over any finite feature map `Φ : X → (Fin d → ℝ)`.

For a Boolean function `f : X → Bool` on a finite nonempty domain `X` (`signVal (f x) ∈ {-1, +1}`),
a quadratic PTF decomposition `(P, Q)` consists of real symmetric positive semidefinite matrices
`P, Q ⪰ 0` (`B = P + Q`, `M = P - Q`, so `-B ≤ M ≤ B`) certifying
`signVal (f x) * Φ(x)ᵀ M Φ(x) > 0` and `Φ(x)ᵀ B Φ(x) ≤ ρ * |Φ(x)ᵀ M Φ(x)|` everywhere on `X`.
Dually, for each distribution `μ ∈ StdSimplex ℝ X`, `quadSpecCorr Φ f μ` is the smallest
`γ ≥ 0` satisfying `-γ G_μ ≤ M_{f,μ} ≤ γ G_μ`, where `G_μ = ∑ x, μ(x) Φ(x) Φ(x)ᵀ` and
`M_{f,μ} = ∑ x, μ(x) signVal (f x) Φ(x) Φ(x)ᵀ`.

## Main definitions

* `Cslib.QuadPTF.signedCorrMatrix`: signed correlation matrix
  `M_{f,μ} = Matrix.gramMatrix Φ (fun x => μ.weights x * signVal (f x))`.
* `Cslib.QuadPTF.QuadPTFCert`: explicit PSD certificate `(P, Q)` achieving margin positivity and
  energy-to-margin ratio at most `ρ`.
* `Cslib.QuadPTF.HasQuadPTF`: existence of a quadratic PTF certificate for `f` over `Φ`.
* `Cslib.QuadPTF.quadSpecCorr`, `Cslib.QuadPTF.minQuadSpecCorr`: generalized spectral correlation at
  `μ` and its minimax optimum `λ*_Φ(f)` over the standard simplex.
* `Cslib.QuadPTF.optQuadRatio`: optimal arbitrary-rank quadratic energy-to-margin ratio `ρ*_Φ(f)`.

## Main results

* `Cslib.QuadPTF.quadSpecCorr_mem_Icc`, `Cslib.QuadPTF.quadSpecCorr_attained`:
  `quadSpecCorr Φ f μ ∈ [0, 1]` is attained for every `μ`.
* `Cslib.QuadPTF.exists_isMin_quadSpecCorr`: compactness attainment of `minQuadSpecCorr Φ f` at
  some `μ* ∈ StdSimplex ℝ X`.
* `Cslib.QuadPTF.weak_duality_quadPTF`: weak duality `1 / ρ ≤ quadSpecCorr Φ f μ`.
* `Cslib.QuadPTF.strong_duality_quadPTF`: strong duality via hyperplane separation on
  `Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ`.
* `Cslib.QuadPTF.minQuadSpecCorr_inv_eq_optQuadRatio`: exact identity
  `(minQuadSpecCorr Φ f)⁻¹ = optQuadRatio Φ f` whenever `0 < minQuadSpecCorr Φ f`.
* `Cslib.QuadPTF.hasQuadPTF_iff_minQuadSpecCorr_pos`,
  `Cslib.QuadPTF.hasQuadPTF_iff_forall_signedCorrMatrix_ne_zero`: feasibility equivalences.
-/

public section

namespace Cslib.QuadPTF

open _root_.Matrix Cslib.BitString Convexity Finset
open scoped BigOperators Matrix MatrixOrder

section Definitions

variable {X : Type*} {d : ℕ}

/-- Signed correlation matrix `M_{f,μ} = ∑ x, μ(x) signVal (f x) Φ(x) Φ(x)ᵀ`. -/
@[expose] noncomputable def signedCorrMatrix [Fintype X] (Φ : X → (Fin d → ℝ)) (f : X → Bool)
    (μ : StdSimplex ℝ X) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.gramMatrix Φ (fun x => μ.weights x * signVal (f x))

/-- An arbitrary-rank quadratic PTF certificate `(P, Q)` (`B = P + Q`, `M = P - Q`) achieving
energy-to-margin ratio at most `ρ` for `f` over feature map `Φ`. -/
structure QuadPTFCert (Φ : X → (Fin d → ℝ)) (f : X → Bool) (ρ : ℝ) where
  /-- Positive semidefinite positive part `P = (B + M) / 2`. -/
  P : Matrix (Fin d) (Fin d) ℝ
  /-- Positive semidefinite negative part `Q = (B - M) / 2`. -/
  Q : Matrix (Fin d) (Fin d) ℝ
  /-- `P` is symmetric positive semidefinite. -/
  posSemidef_P : P.PosSemidef
  /-- `Q` is symmetric positive semidefinite. -/
  posSemidef_Q : Q.PosSemidef
  /-- Strict sign margin on every input `x : X`. -/
  margin_pos : ∀ x : X, 0 < signVal (f x) * (Φ x ⬝ᵥ ((P - Q) *ᵥ Φ x))
  /-- Pointwise energy-to-margin ratio bound `≤ ρ`. -/
  ratio_le : ∀ x : X,
    Φ x ⬝ᵥ ((P + Q) *ᵥ Φ x) ≤ ρ * (signVal (f x) * (Φ x ⬝ᵥ ((P - Q) *ᵥ Φ x)))

/-- Predicate that `f` admits a quadratic PTF certificate over `Φ` for some finite ratio `ρ ≥ 1`. -/
@[expose] def HasQuadPTF (Φ : X → (Fin d → ℝ)) (f : X → Bool) : Prop :=
  ∃ ρ : ℝ, 1 ≤ ρ ∧ Nonempty (QuadPTFCert Φ f ρ)

/-- Generalized spectral correlation `λ_Φ(f, μ) = inf {γ ≥ 0 | -γ G_μ ≤ M_{f,μ} ≤ γ G_μ}`. -/
@[expose] noncomputable def quadSpecCorr [Fintype X] (Φ : X → (Fin d → ℝ)) (f : X → Bool)
    (μ : StdSimplex ℝ X) : ℝ :=
  sInf {γ : ℝ | 0 ≤ γ ∧
    -(γ • Matrix.gramMatrix Φ μ.weights) ≤ signedCorrMatrix Φ f μ ∧
    signedCorrMatrix Φ f μ ≤ γ • Matrix.gramMatrix Φ μ.weights}

/-- Minimax generalized spectral correlation `λ*_Φ(f) = inf_{μ ∈ Δ(X)} λ_Φ(f, μ)`. -/
@[expose] noncomputable def minQuadSpecCorr [Fintype X] (Φ : X → (Fin d → ℝ)) (f : X → Bool) :
    ℝ :=
  sInf (Set.range (quadSpecCorr Φ f))

/-- Optimal arbitrary-rank quadratic energy-to-margin ratio. If no certificate exists, the
set of ratios is empty and `Real.sInf_empty` gives the fallback value zero. -/
@[expose] noncomputable def optQuadRatio (Φ : X → (Fin d → ℝ)) (f : X → Bool) : ℝ :=
  sInf {ρ : ℝ | 1 ≤ ρ ∧ Nonempty (QuadPTFCert Φ f ρ)}

end Definitions

section Helpers

variable {X : Type*} [Fintype X] {d : ℕ}

private theorem posSemidef_vecMulVec_self {d : ℕ} (v : Fin d → ℝ) :
    (vecMulVec v v).PosSemidef := by
  simpa using Matrix.posSemidef_vecMulVec_self_star v

private theorem gramMatrix_add_sub_signedCorr_posSemidef (Φ : X → (Fin d → ℝ)) (f : X → Bool)
    (μ : StdSimplex ℝ X) :
    (Matrix.gramMatrix Φ μ.weights + signedCorrMatrix Φ f μ).PosSemidef ∧
      (Matrix.gramMatrix Φ μ.weights - signedCorrMatrix Φ f μ).PosSemidef := by
  have h1 : Matrix.gramMatrix Φ μ.weights + signedCorrMatrix Φ f μ =
      Matrix.gramMatrix Φ (fun x => μ.weights x * (1 + signVal (f x))) := by
    rw [signedCorrMatrix, ← Matrix.gramMatrix_add]
    congr 1; funext x; simp only [Pi.add_apply]; ring
  have h2 : Matrix.gramMatrix Φ μ.weights - signedCorrMatrix Φ f μ =
      Matrix.gramMatrix Φ (fun x => μ.weights x * (1 - signVal (f x))) := by
    rw [signedCorrMatrix, sub_eq_add_neg, ← neg_one_smul ℝ, ← Matrix.gramMatrix_smul,
      ← Matrix.gramMatrix_add]
    congr 1; funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  refine ⟨h1 ▸ Matrix.gramMatrix_posSemidef Φ fun x =>
      mul_nonneg (μ.nonneg x) (by cases f x <;> norm_num),
    h2 ▸ Matrix.gramMatrix_posSemidef Φ fun x =>
      mul_nonneg (μ.nonneg x) (by cases f x <;> norm_num)⟩

private theorem isClosed_posSemidef_pair (d : ℕ) :
    IsClosed {p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ |
      p.1.PosSemidef ∧ p.2.PosSemidef} :=
  (isClosed_setOfPred_posSemidef.preimage continuous_fst).inter
    (isClosed_setOfPred_posSemidef.preimage continuous_snd)

private theorem continuous_gramMatrix_simplex (Φ : X → (Fin d → ℝ)) :
    Continuous (fun μ : StdSimplex ℝ X => Matrix.gramMatrix Φ μ.weights) :=
  (Matrix.continuous_gramMatrix Φ).comp
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ X).continuous

private theorem continuous_signedCorrMatrix (Φ : X → (Fin d → ℝ)) (f : X → Bool) :
    Continuous (signedCorrMatrix Φ f) :=
  (Matrix.continuous_gramMatrix Φ).comp
    (continuous_pi fun x => ((continuous_apply x).comp
      (StdSimplex.isEmbedding_toFun_comp_weights ℝ X).continuous).mul continuous_const)

end Helpers

section MinimaxDuality

section BasicCert

variable {X : Type*} {d : ℕ}

private theorem QuadPTFCert.abs_margin_le_energy {Φ : X → (Fin d → ℝ)} {f : X → Bool} {ρ : ℝ}
    (cert : QuadPTFCert Φ f ρ) (x : X) :
    signVal (f x) * (Φ x ⬝ᵥ ((cert.P - cert.Q) *ᵥ Φ x)) ≤
      Φ x ⬝ᵥ ((cert.P + cert.Q) *ᵥ Φ x) := by
  have hQ : 0 ≤ Φ x ⬝ᵥ (cert.Q *ᵥ Φ x) := by
    simpa using cert.posSemidef_Q.dotProduct_mulVec_nonneg (Φ x)
  have hP : 0 ≤ Φ x ⬝ᵥ (cert.P *ᵥ Φ x) := by
    simpa using cert.posSemidef_P.dotProduct_mulVec_nonneg (Φ x)
  have hsub : Φ x ⬝ᵥ ((cert.P - cert.Q) *ᵥ Φ x) =
      Φ x ⬝ᵥ (cert.P *ᵥ Φ x) - Φ x ⬝ᵥ (cert.Q *ᵥ Φ x) := by
    simp only [Matrix.sub_mulVec, dotProduct_sub]
  have hadd : Φ x ⬝ᵥ ((cert.P + cert.Q) *ᵥ Φ x) =
      Φ x ⬝ᵥ (cert.P *ᵥ Φ x) + Φ x ⬝ᵥ (cert.Q *ᵥ Φ x) := by
    simp only [Matrix.add_mulVec, dotProduct_add]
  rw [hsub, hadd]
  cases f x <;> simp only [signVal_false, signVal_true] <;> linarith

/-- Every `QuadPTFCert` yields a Loewner-bounded pair `(B, M) = (P + Q, P - Q)` with `1 ≤ ρ`
whenever `X` is nonempty. -/
theorem QuadPTFCert.one_le_ratio [Nonempty X] {Φ : X → (Fin d → ℝ)} {f : X → Bool} {ρ : ℝ}
    (cert : QuadPTFCert Φ f ρ) : 1 ≤ ρ := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have hm := cert.margin_pos x
  have hr := cert.ratio_le x
  have hle := cert.abs_margin_le_energy x
  nlinarith

/-- Build a `QuadPTFCert` from a Loewner pair `-B ≤ M ≤ B`. -/
theorem quadPTFCert_of_loewner {Φ : X → (Fin d → ℝ)} {f : X → Bool} {ρ : ℝ}
    {B M : Matrix (Fin d) (Fin d) ℝ} (hBM_lo : -B ≤ M) (hBM_hi : M ≤ B)
    (hm : ∀ x : X, 0 < signVal (f x) * (Φ x ⬝ᵥ (M *ᵥ Φ x)))
    (hr : ∀ x : X, Φ x ⬝ᵥ (B *ᵥ Φ x) ≤ ρ * (signVal (f x) * (Φ x ⬝ᵥ (M *ᵥ Φ x)))) :
    Nonempty (QuadPTFCert Φ f ρ) := by
  let P := (1 / 2 : ℝ) • (B + M)
  let Q := (1 / 2 : ℝ) • (B - M)
  have hP : P.PosSemidef := by
    have hBM : (B + M).PosSemidef := by
      rw [show B + M = M - (-B) by abel]
      exact Matrix.le_iff.mp hBM_lo
    exact hBM.smul (by norm_num)
  have hQ : Q.PosSemidef := (Matrix.le_iff.mp hBM_hi).smul (by norm_num)
  have hPQ_add : P + Q = B := by
    ext i j; simp only [P, Q, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  have hPQ_sub : P - Q = M := by
    ext i j; simp only [P, Q, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  refine ⟨⟨P, Q, hP, hQ, by simpa only [hPQ_sub] using hm,
    by simpa only [hPQ_add, hPQ_sub] using hr⟩⟩

end BasicCert

variable {X : Type*} [Fintype X] {d : ℕ}

private theorem loewner_bound_set_closed (Φ : X → (Fin d → ℝ)) (f : X → Bool)
    (μ : StdSimplex ℝ X) :
    IsClosed {γ : ℝ | 0 ≤ γ ∧
      -(γ • Matrix.gramMatrix Φ μ.weights) ≤ signedCorrMatrix Φ f μ ∧
      signedCorrMatrix Φ f μ ≤ γ • Matrix.gramMatrix Φ μ.weights} := by
  have heq : {γ : ℝ | 0 ≤ γ ∧
      -(γ • Matrix.gramMatrix Φ μ.weights) ≤ signedCorrMatrix Φ f μ ∧
      signedCorrMatrix Φ f μ ≤ γ • Matrix.gramMatrix Φ μ.weights} =
      Set.Ici 0 ∩
        ((fun γ : ℝ => (γ • Matrix.gramMatrix Φ μ.weights + signedCorrMatrix Φ f μ,
          γ • Matrix.gramMatrix Φ μ.weights - signedCorrMatrix Φ f μ)) ⁻¹'
          {p | p.1.PosSemidef ∧ p.2.PosSemidef}) := by
    ext γ
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ici, Set.mem_preimage, Matrix.le_iff,
      sub_neg_eq_add, add_comm (signedCorrMatrix Φ f μ)]
  rw [heq]
  refine isClosed_Ici.inter ((isClosed_posSemidef_pair d).preimage ?_)
  exact Continuous.prodMk ((continuous_id.smul continuous_const).add continuous_const)
    ((continuous_id.smul continuous_const).sub continuous_const)

private theorem one_mem_loewner_set (Φ : X → (Fin d → ℝ)) (f : X → Bool) (μ : StdSimplex ℝ X) :
    (1 : ℝ) ∈ {γ : ℝ | 0 ≤ γ ∧
      -(γ • Matrix.gramMatrix Φ μ.weights) ≤ signedCorrMatrix Φ f μ ∧
      signedCorrMatrix Φ f μ ≤ γ • Matrix.gramMatrix Φ μ.weights} := by
  obtain ⟨hp, hm⟩ := gramMatrix_add_sub_signedCorr_posSemidef Φ f μ
  exact ⟨zero_le_one, by rw [Matrix.le_iff, one_smul, sub_neg_eq_add, add_comm]; exact hp,
    by rw [Matrix.le_iff, one_smul]; exact hm⟩

/-- For every `μ ∈ StdSimplex ℝ X`, `quadSpecCorr Φ f μ ∈ [0, 1]`. -/
theorem quadSpecCorr_mem_Icc (Φ : X → (Fin d → ℝ)) (f : X → Bool) (μ : StdSimplex ℝ X) :
    quadSpecCorr Φ f μ ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 := one_mem_loewner_set Φ f μ
  exact ⟨le_csInf ⟨1, h1⟩ fun _ hγ => hγ.1, csInf_le ⟨0, fun _ hγ => hγ.1⟩ h1⟩

/-- The infimum defining `quadSpecCorr Φ f μ` is attained at `γ = quadSpecCorr Φ f μ`. -/
theorem quadSpecCorr_attained (Φ : X → (Fin d → ℝ)) (f : X → Bool) (μ : StdSimplex ℝ X) :
    0 ≤ quadSpecCorr Φ f μ ∧
      -(quadSpecCorr Φ f μ • Matrix.gramMatrix Φ μ.weights) ≤ signedCorrMatrix Φ f μ ∧
      signedCorrMatrix Φ f μ ≤ quadSpecCorr Φ f μ • Matrix.gramMatrix Φ μ.weights :=
  (loewner_bound_set_closed Φ f μ).csInf_mem ⟨1, one_mem_loewner_set Φ f μ⟩ ⟨0, fun _ h => h.1⟩

/-- Upper bound criterion for `quadSpecCorr Φ f μ`. -/
theorem quadSpecCorr_le_of_loewner {Φ : X → (Fin d → ℝ)} {f : X → Bool} {μ : StdSimplex ℝ X}
    {γ : ℝ} (hγ : 0 ≤ γ) (hlo : -(γ • Matrix.gramMatrix Φ μ.weights) ≤ signedCorrMatrix Φ f μ)
    (hhi : signedCorrMatrix Φ f μ ≤ γ • Matrix.gramMatrix Φ μ.weights) :
    quadSpecCorr Φ f μ ≤ γ :=
  csInf_le ⟨0, fun _ h => h.1⟩ ⟨hγ, hlo, hhi⟩

private theorem isClosed_quadSpecCorr_sublevel (Φ : X → (Fin d → ℝ)) (f : X → Bool) (γ : ℝ) :
    IsClosed {ν : StdSimplex ℝ X | quadSpecCorr Φ f ν ≤ γ} := by
  by_cases hγ0 : 0 ≤ γ
  · have heq : {ν : StdSimplex ℝ X | quadSpecCorr Φ f ν ≤ γ} =
        (fun ν : StdSimplex ℝ X => (γ • Matrix.gramMatrix Φ ν.weights + signedCorrMatrix Φ f ν,
          γ • Matrix.gramMatrix Φ ν.weights - signedCorrMatrix Φ f ν)) ⁻¹'
          {p | p.1.PosSemidef ∧ p.2.PosSemidef} := by
      ext ν
      simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      constructor
      · intro hle
        have ⟨_, hlo, hhi⟩ := quadSpecCorr_attained Φ f ν
        have hsub : ((γ - quadSpecCorr Φ f ν) • Matrix.gramMatrix Φ ν.weights).PosSemidef :=
          (Matrix.gramMatrix_posSemidef Φ ν.nonneg).smul (sub_nonneg.mpr hle)
        have hdiff : (γ - quadSpecCorr Φ f ν) • Matrix.gramMatrix Φ ν.weights =
            γ • Matrix.gramMatrix Φ ν.weights -
              quadSpecCorr Φ f ν • Matrix.gramMatrix Φ ν.weights := sub_smul _ _ _
        have h1 : (quadSpecCorr Φ f ν • Matrix.gramMatrix Φ ν.weights +
            signedCorrMatrix Φ f ν).PosSemidef := by
          rw [add_comm, ← sub_neg_eq_add]
          exact Matrix.le_iff.mp hlo
        have hlo' := h1.add (hdiff ▸ hsub)
        rw [show quadSpecCorr Φ f ν • Matrix.gramMatrix Φ ν.weights + signedCorrMatrix Φ f ν +
          (γ • Matrix.gramMatrix Φ ν.weights -
            quadSpecCorr Φ f ν • Matrix.gramMatrix Φ ν.weights) =
          γ • Matrix.gramMatrix Φ ν.weights + signedCorrMatrix Φ f ν by abel] at hlo'
        have hhi' := (Matrix.le_iff.mp hhi).add (hdiff ▸ hsub)
        rw [show quadSpecCorr Φ f ν • Matrix.gramMatrix Φ ν.weights - signedCorrMatrix Φ f ν +
          (γ • Matrix.gramMatrix Φ ν.weights -
            quadSpecCorr Φ f ν • Matrix.gramMatrix Φ ν.weights) =
          γ • Matrix.gramMatrix Φ ν.weights - signedCorrMatrix Φ f ν by abel] at hhi'
        exact ⟨hlo', hhi'⟩
      · intro ⟨hp, hm⟩
        refine quadSpecCorr_le_of_loewner hγ0 ?_ ?_
        · rw [Matrix.le_iff, sub_neg_eq_add, add_comm]; exact hp
        · rw [Matrix.le_iff]; exact hm
    rw [heq]
    exact (isClosed_posSemidef_pair d).preimage
      (Continuous.prodMk (((continuous_gramMatrix_simplex Φ).const_smul γ).add
        (continuous_signedCorrMatrix Φ f))
        (((continuous_gramMatrix_simplex Φ).const_smul γ).sub (continuous_signedCorrMatrix Φ f)))
  · have hemt : {ν : StdSimplex ℝ X | quadSpecCorr Φ f ν ≤ γ} = ∅ := by
      ext ν
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le (not_le.mp hγ0) (quadSpecCorr_mem_Icc Φ f ν).1
    rw [hemt]
    exact isClosed_empty

/-- `quadSpecCorr Φ f` is lower semicontinuous on `StdSimplex ℝ X`, hence attains its minimum
`minQuadSpecCorr Φ f` over the compact standard simplex. -/
theorem exists_isMin_quadSpecCorr [Nonempty X] (Φ : X → (Fin d → ℝ)) (f : X → Bool) :
    ∃ μ₀ : StdSimplex ℝ X,
      (∀ μ : StdSimplex ℝ X, minQuadSpecCorr Φ f ≤ quadSpecCorr Φ f μ) ∧
      minQuadSpecCorr Φ f = quadSpecCorr Φ f μ₀ := by
  have hLSC : LowerSemicontinuous (quadSpecCorr Φ f) :=
    lowerSemicontinuous_iff_isClosed_preimage.mpr (isClosed_quadSpecCorr_sublevel Φ f)
  obtain ⟨μ₀, -, hmin⟩ :=
    LowerSemicontinuousOn.exists_isMinOn Set.univ_nonempty isCompact_univ
      (hLSC.lowerSemicontinuousOn Set.univ)
  have hbdd : BddBelow (Set.range (quadSpecCorr Φ f)) :=
    ⟨0, Set.forall_mem_range.mpr fun μ => (quadSpecCorr_mem_Icc Φ f μ).1⟩
  have heq : minQuadSpecCorr Φ f = quadSpecCorr Φ f μ₀ :=
    le_antisymm (csInf_le hbdd ⟨μ₀, rfl⟩)
      (le_csInf (Set.range_nonempty _) (Set.forall_mem_range.mpr fun μ => hmin (Set.mem_univ μ)))
  exact ⟨μ₀, fun μ => heq ▸ hmin (Set.mem_univ μ), heq⟩

/-- `minQuadSpecCorr Φ f ∈ [0, 1]`. -/
theorem minQuadSpecCorr_mem_Icc [Nonempty X] (Φ : X → (Fin d → ℝ)) (f : X → Bool) :
    minQuadSpecCorr Φ f ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨μ₀, -, heq⟩ := exists_isMin_quadSpecCorr Φ f
  rw [heq]
  exact quadSpecCorr_mem_Icc Φ f μ₀

omit [Fintype X] in
private theorem stdSimplex_exists_pos (μ : StdSimplex ℝ X) : ∃ x : X, 0 < μ.weights x := by
  by_contra h; push Not at h
  have hz : μ.weights = 0 := Finsupp.ext fun x => le_antisymm (h x) (μ.nonneg x)
  have h1 := μ.total; simp [hz] at h1

private theorem trace_energy_pos_of_cert {Φ : X → (Fin d → ℝ)} {f : X → Bool}
    {ρ : ℝ} (cert : QuadPTFCert Φ f ρ) (μ : StdSimplex ℝ X) :
    0 < ((cert.P + cert.Q) * Matrix.gramMatrix Φ μ.weights).trace := by
  rw [Matrix.trace_mul_gramMatrix]
  obtain ⟨x₀, hx₀⟩ := stdSimplex_exists_pos μ
  refine sum_pos' (fun x _ => mul_nonneg (μ.nonneg x) (by
      simpa using (cert.posSemidef_P.add cert.posSemidef_Q).dotProduct_mulVec_nonneg (Φ x)))
    ⟨x₀, mem_univ x₀, mul_pos hx₀ (lt_of_lt_of_le (cert.margin_pos x₀)
      (cert.abs_margin_le_energy x₀))⟩

/-- **Weak duality**: every feasible quadratic PTF certificate with ratio `ρ` and every
distribution `μ ∈ StdSimplex ℝ X` satisfy `1 / ρ ≤ quadSpecCorr Φ f μ`. -/
theorem weak_duality_quadPTF {Φ : X → (Fin d → ℝ)} {f : X → Bool} {ρ : ℝ}
    (cert : QuadPTFCert Φ f ρ) (μ : StdSimplex ℝ X) :
    1 / ρ ≤ quadSpecCorr Φ f μ := by
  have : Nonempty X := ⟨(stdSimplex_exists_pos μ).choose⟩
  set γ := quadSpecCorr Φ f μ
  obtain ⟨_, hlo, hhi⟩ := quadSpecCorr_attained Φ f μ
  have htrP : 0 ≤ (cert.P * (γ • Matrix.gramMatrix Φ μ.weights - signedCorrMatrix Φ f μ)).trace :=
    cert.posSemidef_P.trace_mul_nonneg (Matrix.le_iff.mp hhi)
  have htrQ : 0 ≤ (cert.Q * (γ • Matrix.gramMatrix Φ μ.weights + signedCorrMatrix Φ f μ)).trace :=
    cert.posSemidef_Q.trace_mul_nonneg (by
      rw [add_comm, ← sub_neg_eq_add]; exact Matrix.le_iff.mp hlo)
  have hcomb : ((cert.P - cert.Q) * signedCorrMatrix Φ f μ).trace ≤
      γ * ((cert.P + cert.Q) * Matrix.gramMatrix Φ μ.weights).trace := by
    simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.sub_mul, Matrix.add_mul,
      Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] at htrP htrQ ⊢
    linarith
  have hB_pos := trace_energy_pos_of_cert cert μ
  have hratio_avg : ((cert.P + cert.Q) * Matrix.gramMatrix Φ μ.weights).trace ≤
      ρ * ((cert.P - cert.Q) * signedCorrMatrix Φ f μ).trace := by
    rw [signedCorrMatrix, Matrix.trace_mul_gramMatrix, Matrix.trace_mul_gramMatrix, Finset.mul_sum]
    refine sum_le_sum fun x _ => ?_
    calc μ.weights x * (Φ x ⬝ᵥ ((cert.P + cert.Q) *ᵥ Φ x))
        ≤ μ.weights x * (ρ * (signVal (f x) * (Φ x ⬝ᵥ ((cert.P - cert.Q) *ᵥ Φ x)))) :=
          mul_le_mul_of_nonneg_left (cert.ratio_le x) (μ.nonneg x)
      _ = ρ * (μ.weights x * signVal (f x) * (Φ x ⬝ᵥ ((cert.P - cert.Q) *ᵥ Φ x))) := by ring
  have hρ_pos : 0 < ρ := by linarith [cert.one_le_ratio]
  have hmul_le := hratio_avg.trans (mul_le_mul_of_nonneg_left hcomb hρ_pos.le)
  have h1 : 1 ≤ ρ * γ := by nlinarith
  rwa [div_le_iff₀ hρ_pos, mul_comm]

private noncomputable def conePolytope (Φ : X → (Fin d → ℝ)) (f : X → Bool)
    (γ : ℝ) : Set (Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ) :=
  (fun μ : StdSimplex ℝ X =>
    (γ • Matrix.gramMatrix Φ μ.weights - signedCorrMatrix Φ f μ,
     γ • Matrix.gramMatrix Φ μ.weights + signedCorrMatrix Φ f μ)) '' Set.univ

private theorem convex_conePolytope (Φ : X → (Fin d → ℝ)) (f : X → Bool) (γ : ℝ) :
    Convex ℝ (conePolytope Φ f γ) := by
  rintro _ ⟨μ₁, -, rfl⟩ _ ⟨μ₂, -, rfl⟩ a b ha hb hab
  let μ : StdSimplex ℝ X := StdSimplex.ofFintype (fun x => a * μ₁.weights x + b * μ₂.weights x)
    (fun x => add_nonneg (mul_nonneg ha (μ₁.nonneg x)) (mul_nonneg hb (μ₂.nonneg x)))
    (by
      trans a * (∑ x, μ₁.weights x) + b * (∑ x, μ₂.weights x)
      · sum_ring
      · simp [hab])
  refine ⟨μ, Set.mem_univ μ, ?_⟩
  have hG : Matrix.gramMatrix Φ μ.weights =
      a • Matrix.gramMatrix Φ μ₁.weights + b • Matrix.gramMatrix Φ μ₂.weights := by
    rw [← Matrix.gramMatrix_smul, ← Matrix.gramMatrix_smul, ← Matrix.gramMatrix_add]
    congr 1
  have hM : signedCorrMatrix Φ f μ =
      a • signedCorrMatrix Φ f μ₁ + b • signedCorrMatrix Φ f μ₂ := by
    rw [signedCorrMatrix, signedCorrMatrix, signedCorrMatrix, ← Matrix.gramMatrix_smul,
      ← Matrix.gramMatrix_smul, ← Matrix.gramMatrix_add]
    congr 1
    funext x
    simp only [μ, StdSimplex.weights_ofFintype, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  ext i j <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, hG, hM,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] <;> ring

private theorem isCompact_conePolytope (Φ : X → (Fin d → ℝ)) (f : X → Bool) (γ : ℝ) :
    IsCompact (conePolytope Φ f γ) :=
  isCompact_univ.image
    ((((continuous_gramMatrix_simplex Φ).const_smul γ).sub (continuous_signedCorrMatrix Φ f)).prodMk
      (((continuous_gramMatrix_simplex Φ).const_smul γ).add (continuous_signedCorrMatrix Φ f)))

private theorem convex_posSemidef_pair (d : ℕ) :
    Convex ℝ {p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ |
      p.1.PosSemidef ∧ p.2.PosSemidef} :=
  fun _ hp₁ _ hp₂ _ _ ha hb _ => ⟨(hp₁.1.smul ha).add (hp₂.1.smul hb),
    (hp₁.2.smul ha).add (hp₂.2.smul hb)⟩

private theorem matrix_sum_single {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) :
    U = ∑ i : Fin d, ∑ j : Fin d, U i j • Matrix.single i j (1 : ℝ) := by
  ext r s
  simp [Matrix.single_apply, ite_and, Finset.sum_ite_eq']

private theorem matrix_pair_functional_repr {d : ℕ}
    (L : StrongDual ℝ (Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ)) :
    ∃ P₀ Q₀ : Matrix (Fin d) (Fin d) ℝ,
      ∀ U W : Matrix (Fin d) (Fin d) ℝ, L (U, W) = (P₀ * U).trace + (Q₀ * W).trace := by
  let P₀ : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => L (Matrix.single j i 1, 0)
  let Q₀ : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => L (0, Matrix.single j i 1)
  refine ⟨P₀, Q₀, fun U W => ?_⟩
  have hsplit : (U, W) =
      (∑ i : Fin d, ∑ j : Fin d,
        U i j • (Matrix.single i j (1 : ℝ), (0 : Matrix (Fin d) (Fin d) ℝ))) +
      (∑ i : Fin d, ∑ j : Fin d,
        W i j • ((0 : Matrix (Fin d) (Fin d) ℝ), Matrix.single i j (1 : ℝ))) := by
    ext1
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero,
        Finset.sum_const_zero, add_zero]
      exact matrix_sum_single U
    · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_zero,
        Finset.sum_const_zero, zero_add]
      exact matrix_sum_single W
  rw [hsplit, map_add, map_sum, map_sum]
  simp_rw [map_sum, map_smul, smul_eq_mul]
  congr 1
  · sum_ring [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, P₀]
  · sum_ring [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, Q₀]

private theorem trace_symmetrize_eq {d : ℕ} (P₀ U : Matrix (Fin d) (Fin d) ℝ)
    (hU : U.IsHermitian) :
    (((1 / 2 : ℝ) • (P₀ + P₀ᵀ)) * U).trace = (P₀ * U).trace := by
  have hUT : Uᵀ = U := by
    simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hU
  have hT : (P₀ᵀ * U).trace = (P₀ * U).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, hUT, Matrix.transpose_transpose,
      Matrix.trace_mul_comm]
  rw [Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add, hT, smul_eq_mul]
  ring

private theorem posSemidef_of_trace_nonneg {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hH : P.IsHermitian) (h : ∀ v : Fin d → ℝ, 0 ≤ (P * vecMulVec v v).trace) :
    P.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v => ?_
  simpa [Matrix.trace_mul_vecMulVec_self] using h v

private theorem symmetrize_isHermitian {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ((1 / 2 : ℝ) • (A + Aᵀ)).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    smul_eq_mul, star_trivial]
  ring

private theorem exists_separating_psd_pair [Nonempty X] (Φ : X → (Fin d → ℝ)) (f : X → Bool)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ_lt : γ < minQuadSpecCorr Φ f) :
    ∃ P Q : Matrix (Fin d) (Fin d) ℝ, P.PosSemidef ∧ Q.PosSemidef ∧
      ∀ U W : Matrix (Fin d) (Fin d) ℝ, (U, W) ∈ conePolytope Φ f γ →
        U.IsHermitian → W.IsHermitian → (P * U).trace + (Q * W).trace < 0 := by
  classical
  let K : Set (Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ) :=
    {p | p.1.PosSemidef ∧ p.2.PosSemidef}
  have hdisj : Disjoint (conePolytope Φ f γ) K := by
    rw [Set.disjoint_left]
    rintro _ ⟨μ, -, rfl⟩ ⟨h1, h2⟩
    have hlo : -(γ • Matrix.gramMatrix Φ μ.weights) ≤ signedCorrMatrix Φ f μ := by
      rw [Matrix.le_iff, sub_neg_eq_add, add_comm]; exact h2
    have hle := quadSpecCorr_le_of_loewner hγ_pos.le hlo (Matrix.le_iff.mpr h1)
    obtain ⟨-, hmin, -⟩ := exists_isMin_quadSpecCorr Φ f
    linarith [hmin μ]
  have : LocallyConvexSpace ℝ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (LocallyConvexSpace ℝ (Fin d → Fin d → ℝ))
  obtain ⟨L, u, v, hC, huv, hK⟩ := geometric_hahn_banach_compact_closed
    (convex_conePolytope Φ f γ) (isCompact_conePolytope Φ f γ)
    (convex_posSemidef_pair d) (isClosed_posSemidef_pair d) hdisj
  have hv_neg : v < 0 := by
    have h0 : v < L 0 := hK (0, 0) ⟨Matrix.PosSemidef.zero, Matrix.PosSemidef.zero⟩
    rwa [map_zero] at h0
  have hK_nonneg : ∀ p ∈ K, 0 ≤ L p := by
    intro p hp; by_contra hlt; push Not at hlt
    have ht0 : 0 ≤ (v - 1) / L p := (div_pos_of_neg_of_neg (by linarith) hlt).le
    have hLtp := hK (((v - 1) / L p) • p) ⟨hp.1.smul ht0, hp.2.smul ht0⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hlt.ne] at hLtp; linarith
  obtain ⟨P₀, Q₀, hL⟩ := matrix_pair_functional_repr L
  refine ⟨(1 / 2 : ℝ) • (P₀ + P₀ᵀ), (1 / 2 : ℝ) • (Q₀ + Q₀ᵀ),
    posSemidef_of_trace_nonneg (symmetrize_isHermitian P₀) fun w => ?_,
    posSemidef_of_trace_nonneg (symmetrize_isHermitian Q₀) fun w => ?_,
    fun U W hUW hUH hWH => ?_⟩
  · have hnn := hK_nonneg (vecMulVec w w, 0) ⟨posSemidef_vecMulVec_self w, Matrix.PosSemidef.zero⟩
    rwa [hL, Matrix.mul_zero, Matrix.trace_zero, add_zero,
      ← trace_symmetrize_eq P₀ _ (posSemidef_vecMulVec_self w).isHermitian] at hnn
  · have hnn := hK_nonneg (0, vecMulVec w w) ⟨Matrix.PosSemidef.zero, posSemidef_vecMulVec_self w⟩
    rwa [hL, Matrix.mul_zero, Matrix.trace_zero, zero_add,
      ← trace_symmetrize_eq Q₀ _ (posSemidef_vecMulVec_self w).isHermitian] at hnn
  · have h1 := (hC _ hUW).trans (by linarith : u < 0)
    rwa [hL, ← trace_symmetrize_eq P₀ U hUH, ← trace_symmetrize_eq Q₀ W hWH] at h1

/-- **Strong duality**: for every `0 < γ < minQuadSpecCorr Φ f`, there exists a feasible
quadratic PTF certificate `QuadPTFCert Φ f (1 / γ)` with ratio `1 / γ`. -/
theorem strong_duality_quadPTF [Nonempty X] (Φ : X → (Fin d → ℝ)) (f : X → Bool)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ_lt : γ < minQuadSpecCorr Φ f) :
    Nonempty (QuadPTFCert Φ f (1 / γ)) := by
  classical
  obtain ⟨P, Q, hP, hQ, hsep⟩ := exists_separating_psd_pair Φ f hγ_pos hγ_lt
  have hpt : ∀ x : X,
      γ * (Φ x ⬝ᵥ ((P + Q) *ᵥ Φ x)) <
        signVal (f x) * (Φ x ⬝ᵥ ((P - Q) *ᵥ Φ x)) := by
    intro x
    let μx : StdSimplex ℝ X := StdSimplex.ofFintype (fun y => if y = x then 1 else 0)
      (fun y => by split_ifs <;> norm_num) (by simp)
    have hG : Matrix.gramMatrix Φ μx.weights = vecMulVec (Φ x) (Φ x) := by
      simp [Matrix.gramMatrix, μx]
    have hM : signedCorrMatrix Φ f μx = signVal (f x) • vecMulVec (Φ x) (Φ x) := by
      simp [signedCorrMatrix, Matrix.gramMatrix, μx]
    have hvecH := (posSemidef_vecMulVec_self (Φ x)).isHermitian
    have h1H : (γ • Matrix.gramMatrix Φ μx.weights - signedCorrMatrix Φ f μx).IsHermitian := by
      rw [hG, hM, ← sub_smul]
      exact hvecH.smul (IsSelfAdjoint.all _)
    have h2H : (γ • Matrix.gramMatrix Φ μx.weights + signedCorrMatrix Φ f μx).IsHermitian := by
      rw [hG, hM, ← add_smul]
      exact hvecH.smul (IsSelfAdjoint.all _)
    have hLu := hsep _ _ ⟨μx, Set.mem_univ μx, rfl⟩ h1H h2H
    rw [hG, hM] at hLu
    simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_vecMulVec_self, Matrix.add_mulVec,
      Matrix.sub_mulVec, dotProduct_add, dotProduct_sub] at hLu ⊢
    linarith
  refine ⟨⟨P, Q, hP, hQ, fun x => ?_, fun x => ?_⟩⟩
  · have hBnn : 0 ≤ Φ x ⬝ᵥ ((P + Q) *ᵥ Φ x) := by
      simpa using (hP.add hQ).dotProduct_mulVec_nonneg (Φ x)
    have hx := hpt x
    nlinarith
  · have hx := hpt x
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hγ_pos, mul_comm]
    exact hx.le

section OptRatio

variable {Y : Type*} {d' : ℕ}

/-- Upper bound on `optQuadRatio`: every certificate with `1 ≤ ρ` bounds
`optQuadRatio Φ f ≤ ρ`. -/
theorem optQuadRatio_le_of_cert {Φ : Y → (Fin d' → ℝ)} {f : Y → Bool} {ρ : ℝ}
    (hρ : 1 ≤ ρ) (hcert : Nonempty (QuadPTFCert Φ f ρ)) :
    optQuadRatio Φ f ≤ ρ := by
  unfold optQuadRatio
  exact csInf_le ⟨1, fun _ h => h.1⟩ ⟨hρ, hcert⟩

/-- Lower bound for `optQuadRatio` from pointwise certificate bounds. -/
theorem le_optQuadRatio {Φ : Y → (Fin d' → ℝ)} {f : Y → Bool} {c : ℝ}
    (hhas : HasQuadPTF Φ f)
    (hc : ∀ ρ : ℝ, 1 ≤ ρ → Nonempty (QuadPTFCert Φ f ρ) → c ≤ ρ) :
    c ≤ optQuadRatio Φ f := by
  unfold optQuadRatio
  obtain ⟨ρ₀, hρ₀, hcert₀⟩ := hhas
  exact le_csInf ⟨ρ₀, hρ₀, hcert₀⟩ fun ρ ⟨h1, hcert⟩ => hc ρ h1 hcert

end OptRatio

/-- Strict positivity of the minimax spectral correlation gives a feasible certificate. -/
private theorem hasQuadPTF_of_minQuadSpecCorr_pos [Nonempty X] (Φ : X → (Fin d → ℝ)) (f : X → Bool)
    (hpos : 0 < minQuadSpecCorr Φ f) : HasQuadPTF Φ f := by
  have hhalf_pos : 0 < minQuadSpecCorr Φ f / 2 := half_pos hpos
  have h1_lt : 1 ≤ 1 / (minQuadSpecCorr Φ f / 2) := by
    rw [one_div, one_le_inv₀ hhalf_pos]
    linarith [(minQuadSpecCorr_mem_Icc Φ f).2]
  exact ⟨1 / (minQuadSpecCorr Φ f / 2), h1_lt,
    strong_duality_quadPTF Φ f hhalf_pos (half_lt_self hpos)⟩

/-- **Exact minimax identity**: whenever `0 < minQuadSpecCorr Φ f`,
`(minQuadSpecCorr Φ f)⁻¹ = optQuadRatio Φ f`. -/
theorem minQuadSpecCorr_inv_eq_optQuadRatio [Nonempty X] (Φ : X → (Fin d → ℝ)) (f : X → Bool)
    (hpos : 0 < minQuadSpecCorr Φ f) :
    (minQuadSpecCorr Φ f)⁻¹ = optQuadRatio Φ f := by
  have h1_inv : 1 ≤ (minQuadSpecCorr Φ f)⁻¹ :=
    (one_le_inv₀ hpos).mpr (minQuadSpecCorr_mem_Icc Φ f).2
  have hUpper : ∀ r : ℝ, (minQuadSpecCorr Φ f)⁻¹ < r →
      optQuadRatio Φ f ≤ r := by
    intro r hr
    have hr_pos : 0 < r := lt_of_le_of_lt zero_le_one (h1_inv.trans_lt hr)
    have hcert := strong_duality_quadPTF Φ f (inv_pos.mpr hr_pos) ((inv_lt_comm₀ hpos hr_pos).mp hr)
    rw [one_div, inv_inv] at hcert
    exact optQuadRatio_le_of_cert (h1_inv.trans_lt hr).le hcert
  refine le_antisymm ?_ (le_of_forall_gt_imp_ge_of_dense hUpper)
  refine le_optQuadRatio (hasQuadPTF_of_minQuadSpecCorr_pos Φ f hpos) fun ρ hρ ⟨cert⟩ => ?_
  obtain ⟨μ₀, -, hmin⟩ := exists_isMin_quadSpecCorr Φ f
  have hw := weak_duality_quadPTF cert μ₀
  rw [← hmin, one_div] at hw
  exact (inv_le_comm₀ (by linarith : 0 < ρ) hpos).mp hw

/-- **Feasibility equivalence**: `f` admits a quadratic PTF over `Φ` iff `0 < minQuadSpecCorr Φ f`,
equivalently iff `signedCorrMatrix Φ f μ ≠ 0` for every distribution `μ ∈ StdSimplex ℝ X`. -/
theorem hasQuadPTF_iff_minQuadSpecCorr_pos [Nonempty X] (Φ : X → (Fin d → ℝ)) (f : X → Bool) :
    HasQuadPTF Φ f ↔ 0 < minQuadSpecCorr Φ f := by
  refine ⟨?_, hasQuadPTF_of_minQuadSpecCorr_pos Φ f⟩
  rintro ⟨ρ, hρ, ⟨cert⟩⟩
  obtain ⟨μ₀, -, hmin⟩ := exists_isMin_quadSpecCorr Φ f
  have hw := weak_duality_quadPTF cert μ₀
  rw [← hmin] at hw
  exact lt_of_lt_of_le (one_div_pos.mpr (by linarith)) hw

/-- Dual zero-correlation characterization: `HasQuadPTF Φ f` holds iff no distribution
`μ ∈ StdSimplex ℝ X` makes `signedCorrMatrix Φ f μ = 0`. -/
theorem hasQuadPTF_iff_forall_signedCorrMatrix_ne_zero [Nonempty X]
    (Φ : X → (Fin d → ℝ)) (f : X → Bool) :
    HasQuadPTF Φ f ↔ ∀ μ : StdSimplex ℝ X, signedCorrMatrix Φ f μ ≠ 0 := by
  rw [hasQuadPTF_iff_minQuadSpecCorr_pos]
  have hzero (μ : StdSimplex ℝ X) : quadSpecCorr Φ f μ = 0 ↔ signedCorrMatrix Φ f μ = 0 := by
    constructor
    · intro hz
      obtain ⟨-, hlo, hhi⟩ := quadSpecCorr_attained Φ f μ
      rw [hz, zero_smul] at hlo hhi
      rw [neg_zero] at hlo
      exact le_antisymm hhi hlo
    · intro hz
      refine le_antisymm ?_ (quadSpecCorr_mem_Icc Φ f μ).1
      refine quadSpecCorr_le_of_loewner le_rfl ?_ ?_
      · simp [hz]
      · simp [hz]
  obtain ⟨μ₀, hmin, heq⟩ := exists_isMin_quadSpecCorr Φ f
  constructor
  · intro hpos μ hM
    have hz : quadSpecCorr Φ f μ = 0 := (hzero μ).mpr hM
    linarith [hmin μ]
  · intro hne
    have hne0 : quadSpecCorr Φ f μ₀ ≠ 0 := fun hz => hne μ₀ ((hzero μ₀).mp hz)
    have hge0 := (quadSpecCorr_mem_Icc Φ f μ₀).1
    rw [heq]
    exact lt_of_le_of_ne hge0 hne0.symm

end MinimaxDuality
end Cslib.QuadPTF
