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

private theorem loewner_abs_iff {d : ℕ} {B M : Matrix (Fin d) (Fin d) ℝ} :
    (-B ≤ M ∧ M ≤ B) ↔ (B - M).PosSemidef ∧ (B + M).PosSemidef := by
  simp only [Matrix.le_iff, sub_neg_eq_add, add_comm M B, and_comm]

private theorem posSemidef_vecMulVec_self {d : ℕ} (v : Fin d → ℝ) :
    (vecMulVec v v).PosSemidef := by
  simpa using Matrix.posSemidef_vecMulVec_self_star v

private theorem isClosed_posSemidef_pair (d : ℕ) :
    IsClosed {p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ |
      p.1.PosSemidef ∧ p.2.PosSemidef} :=
  (isClosed_setOfPred_posSemidef.preimage continuous_fst).inter
    (isClosed_setOfPred_posSemidef.preimage continuous_snd)

private noncomputable def loewnerMap (Φ : X → (Fin d → ℝ)) (f : X → Bool) (γ : ℝ)
    (μ : StdSimplex ℝ X) : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ :=
  (γ • Matrix.gramMatrix Φ μ.weights - signedCorrMatrix Φ f μ,
   γ • Matrix.gramMatrix Φ μ.weights + signedCorrMatrix Φ f μ)

private theorem loewnerMap_eq_gramMatrix (Φ : X → (Fin d → ℝ)) (f : X → Bool) (γ : ℝ)
    (μ : StdSimplex ℝ X) :
    γ • Matrix.gramMatrix Φ μ.weights - signedCorrMatrix Φ f μ =
        Matrix.gramMatrix Φ (fun x => μ.weights x * (γ - signVal (f x))) ∧
      γ • Matrix.gramMatrix Φ μ.weights + signedCorrMatrix Φ f μ =
        Matrix.gramMatrix Φ (fun x => μ.weights x * (γ + signVal (f x))) :=
  ⟨Matrix.ext fun i j => by
      simp only [signedCorrMatrix, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.gramMatrix_apply, smul_eq_mul, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring,
    Matrix.ext fun i j => by
      simp only [signedCorrMatrix, Matrix.add_apply, Matrix.smul_apply,
        Matrix.gramMatrix_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring⟩

private theorem continuous_loewnerMap (Φ : X → (Fin d → ℝ)) (f : X → Bool) (γ : ℝ) :
    Continuous (loewnerMap Φ f γ) := by
  have hG : Continuous (fun μ : StdSimplex ℝ X => Matrix.gramMatrix Φ μ.weights) :=
    (Matrix.continuous_gramMatrix Φ).comp (StdSimplex.isEmbedding_toFun_comp_weights ℝ X).continuous
  have hM : Continuous (signedCorrMatrix Φ f) := (Matrix.continuous_gramMatrix Φ).comp
    (continuous_pi fun x => ((continuous_apply x).comp
      (StdSimplex.isEmbedding_toFun_comp_weights ℝ X).continuous).mul continuous_const)
  exact ((hG.const_smul γ).sub hM).prodMk ((hG.const_smul γ).add hM)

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
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add]
  cases f x <;> simp only [signVal_false, signVal_true] <;> linarith

/-- Every `QuadPTFCert` yields a Loewner-bounded pair `(B, M) = (P + Q, P - Q)` with `1 ≤ ρ`
whenever `X` is nonempty. -/
theorem QuadPTFCert.one_le_ratio [Nonempty X] {Φ : X → (Fin d → ℝ)} {f : X → Bool} {ρ : ℝ}
    (cert : QuadPTFCert Φ f ρ) : 1 ≤ ρ := by
  obtain ⟨x⟩ := ‹Nonempty X›
  nlinarith [cert.margin_pos x, cert.ratio_le x, cert.abs_margin_le_energy x]

/-- Build a `QuadPTFCert` from a Loewner pair `-B ≤ M ≤ B`. -/
theorem quadPTFCert_of_loewner {Φ : X → (Fin d → ℝ)} {f : X → Bool} {ρ : ℝ}
    {B M : Matrix (Fin d) (Fin d) ℝ} (hBM_lo : -B ≤ M) (hBM_hi : M ≤ B)
    (hm : ∀ x : X, 0 < signVal (f x) * (Φ x ⬝ᵥ (M *ᵥ Φ x)))
    (hr : ∀ x : X, Φ x ⬝ᵥ (B *ᵥ Φ x) ≤ ρ * (signVal (f x) * (Φ x ⬝ᵥ (M *ᵥ Φ x)))) :
    Nonempty (QuadPTFCert Φ f ρ) := by
  obtain ⟨hsub, hadd⟩ := loewner_abs_iff.mp ⟨hBM_lo, hBM_hi⟩
  have hsum : (1 / 2 : ℝ) • (B + M) + (1 / 2 : ℝ) • (B - M) = B :=
    Matrix.ext fun i j => by
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
  have hdiff : (1 / 2 : ℝ) • (B + M) - (1 / 2 : ℝ) • (B - M) = M :=
    Matrix.ext fun i j => by
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
  exact ⟨⟨(1 / 2 : ℝ) • (B + M), (1 / 2 : ℝ) • (B - M), hadd.smul (by norm_num),
    hsub.smul (by norm_num), by simpa only [hdiff] using hm, by simpa only [hsum, hdiff] using hr⟩⟩

end BasicCert

variable {X : Type*} [Fintype X] {d : ℕ}

private theorem one_mem_loewner_set (Φ : X → (Fin d → ℝ)) (f : X → Bool) (μ : StdSimplex ℝ X) :
    (1 : ℝ) ∈ {γ : ℝ | 0 ≤ γ ∧
      -(γ • Matrix.gramMatrix Φ μ.weights) ≤ signedCorrMatrix Φ f μ ∧
      signedCorrMatrix Φ f μ ≤ γ • Matrix.gramMatrix Φ μ.weights} := by
  obtain ⟨h1, h2⟩ := loewnerMap_eq_gramMatrix Φ f 1 μ
  exact ⟨zero_le_one, loewner_abs_iff.mpr
    ⟨h1.symm ▸ Matrix.gramMatrix_posSemidef Φ fun x =>
        mul_nonneg (μ.nonneg x) (by cases f x <;> norm_num),
      h2.symm ▸ Matrix.gramMatrix_posSemidef Φ fun x =>
        mul_nonneg (μ.nonneg x) (by cases f x <;> norm_num)⟩⟩

/-- For every `μ ∈ StdSimplex ℝ X`, `quadSpecCorr Φ f μ ∈ [0, 1]`. -/
theorem quadSpecCorr_mem_Icc (Φ : X → (Fin d → ℝ)) (f : X → Bool) (μ : StdSimplex ℝ X) :
    quadSpecCorr Φ f μ ∈ Set.Icc (0 : ℝ) 1 :=
  have h1 := one_mem_loewner_set Φ f μ
  ⟨le_csInf ⟨1, h1⟩ fun _ hγ => hγ.1, csInf_le ⟨0, fun _ hγ => hγ.1⟩ h1⟩

/-- The infimum defining `quadSpecCorr Φ f μ` is attained at `γ = quadSpecCorr Φ f μ`. -/
theorem quadSpecCorr_attained (Φ : X → (Fin d → ℝ)) (f : X → Bool) (μ : StdSimplex ℝ X) :
    0 ≤ quadSpecCorr Φ f μ ∧
      -(quadSpecCorr Φ f μ • Matrix.gramMatrix Φ μ.weights) ≤ signedCorrMatrix Φ f μ ∧
      signedCorrMatrix Φ f μ ≤ quadSpecCorr Φ f μ • Matrix.gramMatrix Φ μ.weights := by
  have heq : {γ : ℝ | 0 ≤ γ ∧
      -(γ • Matrix.gramMatrix Φ μ.weights) ≤ signedCorrMatrix Φ f μ ∧
      signedCorrMatrix Φ f μ ≤ γ • Matrix.gramMatrix Φ μ.weights} =
      Set.Ici 0 ∩ (fun γ : ℝ => loewnerMap Φ f γ μ) ⁻¹' {p | p.1.PosSemidef ∧ p.2.PosSemidef} := by
    ext γ
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ici, Set.mem_preimage, loewnerMap,
      loewner_abs_iff]
  exact (heq ▸ isClosed_Ici.inter ((isClosed_posSemidef_pair d).preimage (by
    unfold loewnerMap
    fun_prop))).csInf_mem ⟨1, one_mem_loewner_set Φ f μ⟩ ⟨0, fun _ h => h.1⟩

/-- Upper bound criterion for `quadSpecCorr Φ f μ`. -/
theorem quadSpecCorr_le_of_loewner {Φ : X → (Fin d → ℝ)} {f : X → Bool} {μ : StdSimplex ℝ X}
    {γ : ℝ} (hγ : 0 ≤ γ) (hlo : -(γ • Matrix.gramMatrix Φ μ.weights) ≤ signedCorrMatrix Φ f μ)
    (hhi : signedCorrMatrix Φ f μ ≤ γ • Matrix.gramMatrix Φ μ.weights) :
    quadSpecCorr Φ f μ ≤ γ :=
  csInf_le ⟨0, fun _ h => h.1⟩ ⟨hγ, hlo, hhi⟩

private theorem isClosed_quadSpecCorr_sublevel (Φ : X → (Fin d → ℝ)) (f : X → Bool) (γ : ℝ) :
    IsClosed {ν : StdSimplex ℝ X | quadSpecCorr Φ f ν ≤ γ} := by
  by_cases hγ0 : 0 ≤ γ
  · suffices {ν : StdSimplex ℝ X | quadSpecCorr Φ f ν ≤ γ} =
        loewnerMap Φ f γ ⁻¹' {p | p.1.PosSemidef ∧ p.2.PosSemidef} from
      this ▸ (isClosed_posSemidef_pair d).preimage (continuous_loewnerMap Φ f γ)
    ext ν
    refine ⟨fun hle => ?_, fun h =>
      let ⟨hlo, hhi⟩ := loewner_abs_iff.mpr h
      quadSpecCorr_le_of_loewner hγ0 hlo hhi⟩
    obtain ⟨_, hlo, hhi⟩ := quadSpecCorr_attained Φ f ν
    have hG : quadSpecCorr Φ f ν • Matrix.gramMatrix Φ ν.weights ≤
        γ • Matrix.gramMatrix Φ ν.weights :=
      Matrix.le_iff.mpr <| sub_smul γ (quadSpecCorr Φ f ν) (Matrix.gramMatrix Φ ν.weights) ▸
        (Matrix.gramMatrix_posSemidef Φ ν.nonneg).smul (sub_nonneg.mpr hle)
    exact loewner_abs_iff.mp ⟨(neg_le_neg hG).trans hlo, hhi.trans hG⟩
  · exact (Set.eq_empty_of_forall_notMem
      (s := {ν : StdSimplex ℝ X | quadSpecCorr Φ f ν ≤ γ}) fun ν h =>
      hγ0 ((quadSpecCorr_mem_Icc Φ f ν).1.trans h)).symm ▸ isClosed_empty

/-- `quadSpecCorr Φ f` is lower semicontinuous on `StdSimplex ℝ X`, hence attains its minimum
`minQuadSpecCorr Φ f` over the compact standard simplex. -/
theorem exists_isMin_quadSpecCorr [Nonempty X] (Φ : X → (Fin d → ℝ)) (f : X → Bool) :
    ∃ μ₀ : StdSimplex ℝ X,
      (∀ μ : StdSimplex ℝ X, minQuadSpecCorr Φ f ≤ quadSpecCorr Φ f μ) ∧
      minQuadSpecCorr Φ f = quadSpecCorr Φ f μ₀ := by
  obtain ⟨μ₀, -, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn Set.univ_nonempty isCompact_univ
    ((lowerSemicontinuous_iff_isClosed_preimage.mpr
      (isClosed_quadSpecCorr_sublevel Φ f)).lowerSemicontinuousOn _)
  have heq : minQuadSpecCorr Φ f = quadSpecCorr Φ f μ₀ :=
    le_antisymm
      (csInf_le ⟨0, Set.forall_mem_range.mpr fun μ => (quadSpecCorr_mem_Icc Φ f μ).1⟩ ⟨μ₀, rfl⟩)
      (le_csInf (Set.range_nonempty _) (Set.forall_mem_range.mpr fun μ => hmin (Set.mem_univ μ)))
  exact ⟨μ₀, fun μ => heq ▸ hmin (Set.mem_univ μ), heq⟩

/-- `minQuadSpecCorr Φ f ∈ [0, 1]`. -/
theorem minQuadSpecCorr_mem_Icc [Nonempty X] (Φ : X → (Fin d → ℝ)) (f : X → Bool) :
    minQuadSpecCorr Φ f ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨μ₀, -, heq⟩ := exists_isMin_quadSpecCorr Φ f
  exact heq ▸ quadSpecCorr_mem_Icc Φ f μ₀

/-- **Weak duality**: every feasible quadratic PTF certificate with ratio `ρ` and every
distribution `μ ∈ StdSimplex ℝ X` satisfy `1 / ρ ≤ quadSpecCorr Φ f μ`. -/
theorem weak_duality_quadPTF {Φ : X → (Fin d → ℝ)} {f : X → Bool} {ρ : ℝ}
    (cert : QuadPTFCert Φ f ρ) (μ : StdSimplex ℝ X) :
    1 / ρ ≤ quadSpecCorr Φ f μ := by
  have ⟨x₀, hx₀⟩ : ∃ x : X, 0 < μ.weights x := by
    by_contra h
    push Not at h
    linarith [Finset.sum_nonpos (s := Finset.univ) fun x _ => h x, μ.total_of_fintype]
  have : Nonempty X := ⟨x₀⟩
  set γ := quadSpecCorr Φ f μ
  obtain ⟨hsub, hadd⟩ := loewner_abs_iff.mp (quadSpecCorr_attained Φ f μ).2
  have htrP := cert.posSemidef_P.trace_mul_nonneg hsub
  have htrQ := cert.posSemidef_Q.trace_mul_nonneg hadd
  have hB_pos : 0 < ((cert.P + cert.Q) * Matrix.gramMatrix Φ μ.weights).trace := by
    rw [Matrix.trace_mul_gramMatrix]
    refine sum_pos' (fun x _ => mul_nonneg (μ.nonneg x) (by
        simpa using (cert.posSemidef_P.add cert.posSemidef_Q).dotProduct_mulVec_nonneg (Φ x)))
      ⟨x₀, mem_univ x₀, mul_pos hx₀ ((cert.margin_pos x₀).trans_le (cert.abs_margin_le_energy x₀))⟩
  have hratio : ((cert.P + cert.Q) * Matrix.gramMatrix Φ μ.weights).trace ≤
      ρ * ((cert.P - cert.Q) * signedCorrMatrix Φ f μ).trace := by
    rw [signedCorrMatrix, Matrix.trace_mul_gramMatrix, Matrix.trace_mul_gramMatrix, Finset.mul_sum]
    exact sum_le_sum fun x _ =>
      (mul_le_mul_of_nonneg_left (cert.ratio_le x) (μ.nonneg x)).trans_eq (by ring)
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.sub_mul, Matrix.add_mul,
    Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] at htrP htrQ hB_pos hratio
  rw [div_le_iff₀ (by linarith [cert.one_le_ratio]), mul_comm]
  nlinarith [cert.one_le_ratio]

private theorem convex_range_loewnerMap (Φ : X → (Fin d → ℝ)) (f : X → Bool) (γ : ℝ) :
    Convex ℝ (Set.range (loewnerMap Φ f γ)) := by
  rintro _ ⟨μ₁, rfl⟩ _ ⟨μ₂, rfl⟩ a b ha hb hab
  let μ : StdSimplex ℝ X := StdSimplex.ofFintype (fun x => a * μ₁.weights x + b * μ₂.weights x)
    (fun x => add_nonneg (mul_nonneg ha (μ₁.nonneg x)) (mul_nonneg hb (μ₂.nonneg x)))
    (by simp [sum_add_distrib, ← mul_sum, hab])
  refine ⟨μ, ?_⟩
  simp only [loewnerMap, (loewnerMap_eq_gramMatrix Φ f γ _).1, (loewnerMap_eq_gramMatrix Φ f γ _).2]
  refine Prod.ext (Matrix.ext fun i j => ?_) (Matrix.ext fun i j => ?_) <;>
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Matrix.add_apply,
        Matrix.smul_apply, Matrix.gramMatrix_apply, smul_eq_mul, mul_sum, ← sum_add_distrib, μ,
        StdSimplex.weights_ofFintype]
      exact sum_congr rfl fun _ _ => by ring

private theorem matrix_pair_functional_repr {d : ℕ}
    (L : StrongDual ℝ (Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ)) :
    ∃ P Q : Matrix (Fin d) (Fin d) ℝ, P.IsHermitian ∧ Q.IsHermitian ∧
      ∀ U W : Matrix (Fin d) (Fin d) ℝ, U.IsHermitian → W.IsHermitian →
        L (U, W) = (P * U).trace + (Q * W).trace := by
  have hlin (g : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ) :
      ∃ P : Matrix (Fin d) (Fin d) ℝ, P.IsHermitian ∧
        ∀ U : Matrix (Fin d) (Fin d) ℝ, U.IsHermitian → g U = (P * U).trace := by
    let A : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => g (Matrix.single j i 1)
    refine ⟨(1 / 2 : ℝ) • (A + Aᵀ), Matrix.ext fun i j => by simp [smul_eq_mul, mul_add, add_comm],
      fun U hU => ?_⟩
    have hA : g U = (A * U).trace := by
      conv_lhs => rw [show U = ∑ i, ∑ j, U i j • Matrix.single i j (1 : ℝ) from
        Matrix.ext fun r s => by simp [Matrix.single_apply, ite_and, Finset.sum_ite_eq']]
      simp only [map_sum, map_smul, smul_eq_mul, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.of_apply, A]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hT : (Aᵀ * U).trace = (A * U).trace := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, hU.isSymm.eq, Matrix.transpose_transpose,
        Matrix.trace_mul_comm]
    rw [Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add, hT, ← hA, smul_eq_mul]
    ring
  obtain ⟨P, hPH, hP⟩ := hlin (L.toLinearMap.comp (LinearMap.inl ℝ _ _))
  obtain ⟨Q, hQH, hQ⟩ := hlin (L.toLinearMap.comp (LinearMap.inr ℝ _ _))
  exact ⟨P, Q, hPH, hQH, fun U W hU hW => by
    rw [show (U, W) = (U, 0) + (0, W) by simp, map_add]
    exact congrArg₂ (· + ·) (hP U hU) (hQ W hW)⟩

private theorem exists_separating_psd_pair [Nonempty X] (Φ : X → (Fin d → ℝ)) (f : X → Bool)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ_lt : γ < minQuadSpecCorr Φ f) :
    ∃ P Q : Matrix (Fin d) (Fin d) ℝ, P.PosSemidef ∧ Q.PosSemidef ∧
      ∀ μ : StdSimplex ℝ X,
        (P * (γ • Matrix.gramMatrix Φ μ.weights - signedCorrMatrix Φ f μ)).trace +
          (Q * (γ • Matrix.gramMatrix Φ μ.weights + signedCorrMatrix Φ f μ)).trace < 0 := by
  classical
  let K : Set (Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ) :=
    {p | p.1.PosSemidef ∧ p.2.PosSemidef}
  have hdisj : Disjoint (Set.range (loewnerMap Φ f γ)) K :=
    Set.disjoint_left.mpr fun _ ⟨μ, hμ⟩ hK => by
      obtain ⟨hlo, hhi⟩ := loewner_abs_iff.mpr (hμ ▸ hK)
      obtain ⟨-, hmin, -⟩ := exists_isMin_quadSpecCorr Φ f
      linarith [hmin μ, quadSpecCorr_le_of_loewner hγ_pos.le hlo hhi]
  have : LocallyConvexSpace ℝ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (LocallyConvexSpace ℝ (Fin d → Fin d → ℝ))
  obtain ⟨L, u, v, hC, huv, hK⟩ := geometric_hahn_banach_compact_closed
    (convex_range_loewnerMap Φ f γ) (isCompact_range (continuous_loewnerMap Φ f γ))
    (show Convex ℝ K from fun _ hp₁ _ hp₂ _ _ ha hb _ => ⟨(hp₁.1.smul ha).add (hp₂.1.smul hb),
      (hp₁.2.smul ha).add (hp₂.2.smul hb)⟩)
    (isClosed_posSemidef_pair d) hdisj
  have hv_neg : v < 0 := by simpa using hK 0 ⟨.zero, .zero⟩
  have hK_nonneg : ∀ p ∈ K, 0 ≤ L p := fun p hp => by
    by_contra hlt
    push Not at hlt
    have hLtp := hK (((v - 1) / L p) • p)
      ⟨hp.1.smul (div_pos_of_neg_of_neg (by linarith) hlt).le,
       hp.2.smul (div_pos_of_neg_of_neg (by linarith) hlt).le⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hlt.ne] at hLtp
    linarith
  obtain ⟨P, Q, hPH, hQH, hL⟩ := matrix_pair_functional_repr L
  refine ⟨P, Q,
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hPH fun w => by
      simpa [← Matrix.trace_mul_vecMulVec_self,
        hL _ _ (posSemidef_vecMulVec_self w).isHermitian Matrix.isHermitian_zero] using
        hK_nonneg (vecMulVec w w, 0) ⟨posSemidef_vecMulVec_self w, .zero⟩,
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hQH fun w => by
      simpa [← Matrix.trace_mul_vecMulVec_self,
        hL _ _ Matrix.isHermitian_zero (posSemidef_vecMulVec_self w).isHermitian] using
        hK_nonneg (0, vecMulVec w w) ⟨.zero, posSemidef_vecMulVec_self w⟩,
    fun μ => ?_⟩
  obtain ⟨h1, h2⟩ := loewnerMap_eq_gramMatrix Φ f γ μ
  rw [← hL _ _ (h1.symm ▸ Matrix.gramMatrix_isHermitian Φ _)
    (h2.symm ▸ Matrix.gramMatrix_isHermitian Φ _)]
  exact (hC _ ⟨μ, rfl⟩).trans (by linarith)

/-- **Strong duality**: for every `0 < γ < minQuadSpecCorr Φ f`, there exists a feasible
quadratic PTF certificate `QuadPTFCert Φ f (1 / γ)` with ratio `1 / γ`. -/
theorem strong_duality_quadPTF [Nonempty X] (Φ : X → (Fin d → ℝ)) (f : X → Bool)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ_lt : γ < minQuadSpecCorr Φ f) :
    Nonempty (QuadPTFCert Φ f (1 / γ)) := by
  classical
  obtain ⟨P, Q, hP, hQ, hsep⟩ := exists_separating_psd_pair Φ f hγ_pos hγ_lt
  have hpt (x : X) :
      γ * (Φ x ⬝ᵥ ((P + Q) *ᵥ Φ x)) < signVal (f x) * (Φ x ⬝ᵥ ((P - Q) *ᵥ Φ x)) := by
    let μx : StdSimplex ℝ X := StdSimplex.ofFintype (fun y => if y = x then 1 else 0)
      (fun y => by split_ifs <;> norm_num) (by simp)
    have hLu := hsep μx
    rw [show Matrix.gramMatrix Φ μx.weights = vecMulVec (Φ x) (Φ x) by simp [Matrix.gramMatrix, μx],
      show signedCorrMatrix Φ f μx = signVal (f x) • vecMulVec (Φ x) (Φ x) by
        simp [signedCorrMatrix, Matrix.gramMatrix, μx]] at hLu
    simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_vecMulVec_self, Matrix.add_mulVec,
      Matrix.sub_mulVec, dotProduct_add, dotProduct_sub] at hLu ⊢
    linarith
  refine ⟨⟨P, Q, hP, hQ, fun x => ?_, fun x => ?_⟩⟩
  · nlinarith [hpt x, show 0 ≤ Φ x ⬝ᵥ ((P + Q) *ᵥ Φ x) by
      simpa using (hP.add hQ).dotProduct_mulVec_nonneg (Φ x)]
  · rw [one_div, inv_mul_eq_div, le_div_iff₀ hγ_pos, mul_comm]
    exact (hpt x).le

section OptRatio

variable {Y : Type*} {d' : ℕ}

/-- Upper bound on `optQuadRatio`: every certificate with `1 ≤ ρ` bounds
`optQuadRatio Φ f ≤ ρ`. -/
theorem optQuadRatio_le_of_cert {Φ : Y → (Fin d' → ℝ)} {f : Y → Bool} {ρ : ℝ}
    (hρ : 1 ≤ ρ) (hcert : Nonempty (QuadPTFCert Φ f ρ)) :
    optQuadRatio Φ f ≤ ρ :=
  csInf_le ⟨1, fun _ h => h.1⟩ ⟨hρ, hcert⟩

/-- Lower bound for `optQuadRatio` from pointwise certificate bounds. -/
theorem le_optQuadRatio {Φ : Y → (Fin d' → ℝ)} {f : Y → Bool} {c : ℝ}
    (hhas : HasQuadPTF Φ f)
    (hc : ∀ ρ : ℝ, 1 ≤ ρ → Nonempty (QuadPTFCert Φ f ρ) → c ≤ ρ) :
    c ≤ optQuadRatio Φ f :=
  let ⟨ρ₀, hρ₀, hcert₀⟩ := hhas
  le_csInf ⟨ρ₀, hρ₀, hcert₀⟩ fun ρ ⟨h1, hcert⟩ => hc ρ h1 hcert

end OptRatio

/-- Strict positivity of the minimax spectral correlation gives a feasible certificate. -/
private theorem hasQuadPTF_of_minQuadSpecCorr_pos [Nonempty X] (Φ : X → (Fin d → ℝ)) (f : X → Bool)
    (hpos : 0 < minQuadSpecCorr Φ f) : HasQuadPTF Φ f :=
  ⟨1 / (minQuadSpecCorr Φ f / 2), by
    rw [one_div, one_le_inv₀ (half_pos hpos)]
    linarith [(minQuadSpecCorr_mem_Icc Φ f).2],
    strong_duality_quadPTF Φ f (half_pos hpos) (half_lt_self hpos)⟩

/-- **Exact minimax identity**: whenever `0 < minQuadSpecCorr Φ f`,
`(minQuadSpecCorr Φ f)⁻¹ = optQuadRatio Φ f`. -/
theorem minQuadSpecCorr_inv_eq_optQuadRatio [Nonempty X] (Φ : X → (Fin d → ℝ)) (f : X → Bool)
    (hpos : 0 < minQuadSpecCorr Φ f) :
    (minQuadSpecCorr Φ f)⁻¹ = optQuadRatio Φ f := by
  have h1_inv : 1 ≤ (minQuadSpecCorr Φ f)⁻¹ :=
    (one_le_inv₀ hpos).mpr (minQuadSpecCorr_mem_Icc Φ f).2
  refine le_antisymm ?_ (le_of_forall_gt_imp_ge_of_dense fun r hr => ?_)
  · refine le_optQuadRatio (hasQuadPTF_of_minQuadSpecCorr_pos Φ f hpos) fun ρ hρ ⟨cert⟩ => ?_
    obtain ⟨μ₀, -, hmin⟩ := exists_isMin_quadSpecCorr Φ f
    have hw := weak_duality_quadPTF cert μ₀
    rw [← hmin, one_div] at hw
    exact (inv_le_comm₀ (by linarith : 0 < ρ) hpos).mp hw
  · have hr_pos : 0 < r := lt_of_le_of_lt zero_le_one (h1_inv.trans_lt hr)
    have hcert := strong_duality_quadPTF Φ f (inv_pos.mpr hr_pos) ((inv_lt_comm₀ hpos hr_pos).mp hr)
    rw [one_div, inv_inv] at hcert
    exact optQuadRatio_le_of_cert (h1_inv.trans_lt hr).le hcert

/-- **Feasibility equivalence**: `f` admits a quadratic PTF over `Φ` iff `0 < minQuadSpecCorr Φ f`,
equivalently iff `signedCorrMatrix Φ f μ ≠ 0` for every distribution `μ ∈ StdSimplex ℝ X`. -/
theorem hasQuadPTF_iff_minQuadSpecCorr_pos [Nonempty X] (Φ : X → (Fin d → ℝ)) (f : X → Bool) :
    HasQuadPTF Φ f ↔ 0 < minQuadSpecCorr Φ f := by
  refine ⟨fun ⟨ρ, hρ, ⟨cert⟩⟩ => ?_, hasQuadPTF_of_minQuadSpecCorr_pos Φ f⟩
  obtain ⟨μ₀, -, hmin⟩ := exists_isMin_quadSpecCorr Φ f
  exact (one_div_pos.mpr (by linarith)).trans_le (hmin ▸ weak_duality_quadPTF cert μ₀)

/-- Dual zero-correlation characterization: `HasQuadPTF Φ f` holds iff no distribution
`μ ∈ StdSimplex ℝ X` makes `signedCorrMatrix Φ f μ = 0`. -/
theorem hasQuadPTF_iff_forall_signedCorrMatrix_ne_zero [Nonempty X]
    (Φ : X → (Fin d → ℝ)) (f : X → Bool) :
    HasQuadPTF Φ f ↔ ∀ μ : StdSimplex ℝ X, signedCorrMatrix Φ f μ ≠ 0 := by
  rw [hasQuadPTF_iff_minQuadSpecCorr_pos]
  have hzero (μ : StdSimplex ℝ X) : quadSpecCorr Φ f μ = 0 ↔ signedCorrMatrix Φ f μ = 0 :=
    ⟨fun hz => by
      obtain ⟨-, hlo, hhi⟩ := quadSpecCorr_attained Φ f μ
      exact le_antisymm (by simpa [hz] using hhi) (by simpa [hz] using hlo),
    fun hz => le_antisymm (quadSpecCorr_le_of_loewner le_rfl (by simp [hz]) (by simp [hz]))
      (quadSpecCorr_mem_Icc Φ f μ).1⟩
  obtain ⟨μ₀, hmin, heq⟩ := exists_isMin_quadSpecCorr Φ f
  exact ⟨fun hpos μ hM => by linarith [hmin μ, (hzero μ).mpr hM],
    fun hne => heq ▸ lt_of_le_of_ne (quadSpecCorr_mem_Icc Φ f μ₀).1
      (fun hz => hne μ₀ ((hzero μ₀).mp hz.symm))⟩

end MinimaxDuality
end Cslib.QuadPTF
