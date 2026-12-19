/-
Copyright (c) 2026 Mayank Rathee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mayank Rathee
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.SIS.Ell2
import CslibFrontier.Crypto.Computational.Lattice.ShortestVector
import CslibFrontier.Crypto.Computational.SIS.Ajtai
import CslibFrontier.Tactic.PPT
import CslibFrontier.Crypto.Computational.Lattice.MR07Shorten

/-!
# Lattice MR07 Shortening and GIVP/SIS Ell2 Tests

Consolidated ordinary-import concrete lattice tests for Micciancio–Regev shortening and
GIVP/SIS ell2 reductions.
-/

set_option linter.privateModule false

section

namespace CslibFrontierTests.Crypto.LatticeGIVPSISEll2

open ZLattice Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal _root_.Matrix

/- ### 1. `GIVP`, `GDD`, and `IncGDD` witnesses -/

/-- The standard Euclidean lattice `ℤ² ⊂ EuclideanSpace ℝ (Fin 2)`. -/
private noncomputable abbrev stdEuc : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)

private theorem finrank_stdEuc : Module.finrank ℤ stdEuc = 2 := by
  rw [ZLattice.rank ℝ stdEuc, finrank_euclideanSpace_fin]

private theorem norm_basisFun (i : Fin 2) :
    ‖EuclideanSpace.basisFun (Fin 2) ℝ i‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 i

private theorem stdEuc_ne_bot : stdEuc ≠ ⊥ :=
  (Submodule.ne_bot_iff _).2
    ⟨(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0, Submodule.subset_span ⟨0, rfl⟩,
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ne_zero 0⟩

private theorem one_le_norm_stdEuc {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ stdEuc)
    (hv0 : v ≠ 0) : 1 ≤ ‖v‖ := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv0 (by ext i; exact h i)
  obtain ⟨k, hk⟩ := ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.mem_span_iff_repr_mem ℤ v).1 hv i
  have hvi : (k : ℝ) = v i := by
    simpa [EuclideanSpace.basisFun_repr] using hk
  have hk0 : k ≠ 0 := by
    intro h
    subst h
    exact hi (by simpa using hvi.symm)
  calc (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    _ = ‖v i‖ := by rw [hvi, Real.norm_eq_abs]
    _ ≤ ‖v‖ := PiLp.norm_apply_le v i

private theorem minimum_stdEuc : minimum stdEuc = 1 :=
  le_antisymm
    (by
      have h0 : ‖(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0‖ = 1 := by
        simp
      exact h0 ▸ minimum_le_norm (Submodule.subset_span ⟨0, rfl⟩)
        ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ne_zero 0))
    ((le_minimum_iff stdEuc_ne_bot).2 fun _ => one_le_norm_stdEuc)

/-- The standard basis solves `GIVP^{λ₂}_1` on `ℤ²`, which is definitionally `SIVP_1`
(`SIVP.IsSolution`), and `SIVP.IsSolution.mono` / `SIVP.IsSolution.one_le` apply directly. -/
example :
    GIVP.IsSolution (fun L => successiveMinimum L (Module.finrank ℤ L)) 1 stdEuc
      (fun i => EuclideanSpace.basisFun (Fin 2) ℝ (Fin.cast finrank_stdEuc i)) ∧
    SIVP.IsSolution 2 stdEuc
      (fun i => EuclideanSpace.basisFun (Fin 2) ℝ (Fin.cast finrank_stdEuc i)) := by
  have hmin : 1 ≤ successiveMinimum stdEuc (Module.finrank ℤ stdEuc) := by
    rw [finrank_stdEuc]
    calc (1 : ℝ) = minimum stdEuc := minimum_stdEuc.symm
      _ ≤ _ := minimum_le_successiveMinimum stdEuc stdEuc_ne_bot (by norm_num) (by simp)
  have hSIVP :
      SIVP.IsSolution 1 stdEuc
        (fun i => EuclideanSpace.basisFun (Fin 2) ℝ (Fin.cast finrank_stdEuc i)) := by
    refine ⟨(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.linearIndependent.comp _
      (Fin.cast_injective _), fun i => Submodule.subset_span ⟨_, rfl⟩, fun i => ?_⟩
    rw [one_mul, norm_basisFun]
    exact hmin
  have _ : (1 : ℝ) ≤ 1 := hSIVP.one_le (by simp)
  exact ⟨hSIVP, hSIVP.mono (by norm_num)⟩

/-- `GIVP.IsSolution.mono` and `GIVP.IsSolution.of_param_le` transfer bounds across parameters. -/
example :
    GIVP.IsSolution (fun _ => (1 / 2 : ℝ)) 4 stdEuc
      (fun i => EuclideanSpace.basisFun (Fin 2) ℝ (Fin.cast finrank_stdEuc i)) := by
  have hbase : GIVP.IsSolution (fun _ => (1 : ℝ)) 1 stdEuc
      (fun i => EuclideanSpace.basisFun (Fin 2) ℝ (Fin.cast finrank_stdEuc i)) :=
    ⟨(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.linearIndependent.comp _ (Fin.cast_injective _),
      fun i => Submodule.subset_span ⟨_, rfl⟩, fun i => by rw [one_mul, norm_basisFun]⟩
  have hmono := hbase.mono (by norm_num) (by norm_num : (1 : ℝ) ≤ 2)
  simpa [show (2 : ℝ) * 2 = 4 by norm_num] using
    hmono.of_param_le (ψ := fun _ => (1 / 2 : ℝ)) (c := 2) (by norm_num) (by norm_num)

/-- Off-lattice `GDD` witness on `ℤ²`: `0 ∈ ℤ²` lies within distance `5/12 ≤ 1 · (1/2)` of
`(1/3, 1/4)`, and monotonicity widens the factor from `1` to `2`. -/
example :
    let t : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 3, 1 / 4]
    GDD.IsSolution (fun _ => (1 / 2 : ℝ)) 1 stdEuc t 0 ∧
    GDD.IsSolution (fun _ => (1 / 2 : ℝ)) 2 stdEuc t 0 := by
  intro t
  have hnorm : ‖(0 : EuclideanSpace ℝ (Fin 2)) - t‖ ≤ 1 * (1 / 2 : ℝ) := by
    rw [zero_sub, norm_neg, ← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq]
    simp only [t, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    norm_num
  have h1 : GDD.IsSolution (fun _ => (1 / 2 : ℝ)) 1 stdEuc t 0 := ⟨stdEuc.zero_mem, hnorm⟩
  exact ⟨h1, h1.mono (by norm_num) (by norm_num)⟩

/-- Non-isotropic `IncGDD` witness on `ℤ²` with `S = ![(2, 0), (0, 3)]`: its Pi supremum norm is
`‖S‖ = 3`, `(stdEuc, S, 2)` is valid for `γ = 1, φ = 1`, and `0 ∈ ℤ²` solves `IncGDD` at
`g = 3`, `t = (1/2, 5/2)` with `r < ‖0 - t‖ ≤ ‖S‖ / 3 + r = 3`. -/
example :
    let S2 : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![(2 : ℝ) • EuclideanSpace.basisFun (Fin 2) ℝ 0,
        (3 : ℝ) • EuclideanSpace.basisFun (Fin 2) ℝ 1]
    let S : Fin (Module.finrank ℤ stdEuc) → EuclideanSpace ℝ (Fin 2) :=
      S2 ∘ Fin.cast finrank_stdEuc
    let t : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 5 / 2]
    ‖S‖ = 3 ∧
      IncGDD.IsValidInstance (fun _ => (1 : ℝ)) 1 stdEuc S 2 ∧
      IncGDD.IsSolution 3 stdEuc S t 2 0 := by
  intro S2 S t
  have hS2_0 : ‖S2 0‖ = 2 := by simp [S2, norm_smul]
  have hS2_1 : ‖S2 1‖ = 3 := by simp [S2, norm_smul]
  have hS2_le : ∀ j : Fin 2, ‖S2 j‖ ≤ 3 := fun j => by
    fin_cases j
    · exact hS2_0.le.trans (by norm_num)
    · exact hS2_1.le
  have hSnorm : ‖S‖ = 3 := by
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      exact hS2_le (Fin.cast finrank_stdEuc i)
    · calc (3 : ℝ) = ‖S (Fin.cast finrank_stdEuc.symm 1)‖ := by
              change (3 : ℝ) = ‖S2 (Fin.cast finrank_stdEuc (Fin.cast finrank_stdEuc.symm 1))‖
              simpa using hS2_1.symm
        _ ≤ ‖S‖ := norm_le_pi_norm S _
  have hS2lin : LinearIndependent ℝ S2 := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : (∑ i : Fin 2, c i • S2 i) 0 = 0 := by rw [hc]; rfl
    have h1 : (∑ i : Fin 2, c i • S2 i) 1 = 0 := by rw [hc]; rfl
    simp [Fin.sum_univ_two, S2] at h0 h1
    intro i
    fin_cases i
    · simpa using h0
    · simpa using h1
  have hS2mem : ∀ j : Fin 2, S2 j ∈ stdEuc := fun j => by
    fin_cases j
    · simpa [S2, ← Int.cast_smul_eq_zsmul ℝ (2 : ℤ)] using
        stdEuc.smul_mem (2 : ℤ) (Submodule.subset_span ⟨0, rfl⟩)
    · simpa [S2, ← Int.cast_smul_eq_zsmul ℝ (3 : ℤ)] using
        stdEuc.smul_mem (3 : ℤ) (Submodule.subset_span ⟨1, rfl⟩)
  have hSmem : ∀ i, S i ∈ stdEuc := fun i => hS2mem (Fin.cast finrank_stdEuc i)
  have hdist : ‖(0 : EuclideanSpace ℝ (Fin 2)) - t‖ ≤ ‖S‖ / 3 + 2 := by
    rw [hSnorm, zero_sub, norm_neg, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
      EuclideanSpace.norm_sq_eq]
    simp only [t, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    norm_num
  exact ⟨hSnorm, ⟨hS2lin.comp _ (Fin.cast_injective _), hSmem, by norm_num⟩,
    ⟨stdEuc.zero_mem, hdist⟩⟩

/-- Rank-`0` boundary check: on `⊥ : Submodule ℤ (EuclideanSpace ℝ (Fin 0))`, the empty family `S₀`
has `‖S₀‖ = 0` and satisfies `GIVP`, `IncGDD.IsValidInstance`, and `IncGDD.IsSolution`. -/
example :
    let L₀ : Submodule ℤ (EuclideanSpace ℝ (Fin 0)) := ⊥
    let S₀ : Fin (Module.finrank ℤ L₀) → EuclideanSpace ℝ (Fin 0) := 0
    ‖S₀‖ = 0 ∧
      GIVP.IsSolution (fun _ => 0) 1 L₀ S₀ ∧
      IncGDD.IsValidInstance (fun _ => 0) 1 L₀ S₀ 1 ∧
      IncGDD.IsSolution 2 L₀ S₀ 0 1 0 := by
  intro L₀ S₀
  have hrank : Module.finrank ℤ L₀ = 0 := by simp [L₀]
  have hempty : IsEmpty (Fin (Module.finrank ℤ L₀)) := by
    rw [hrank]
    infer_instance
  refine ⟨by simp [S₀],
    ⟨linearIndependent_empty_type, fun i => hempty.elim i, fun i => hempty.elim i⟩,
    ⟨linearIndependent_empty_type, fun i => hempty.elim i, by norm_num⟩,
    ⟨L₀.zero_mem, by simp [S₀]⟩⟩

/- ### 2. `ℓ₂`-SIS, MR07 Lemma 5.2, sharpness, nonvacuity, and Ajtai CRHF client -/

private abbrev toyMat : Matrix (Fin 1) (Fin 2) (ZMod 3) := !![1, 2]

/-- Concrete instantiation of MR07 Lemma 5.2 (`SIS.exists_isEll2Solution`): for `n = 1, m = 2,
q = 3`, `√2 · 3^{1/2} = √6`, so `toyMat` admits an `ℓ₂`-SIS solution of norm at most `√6`. -/
theorem exists_isEll2Solution_toyMat :
    ∃ z : Fin 2 → ℤ, SIS.IsEll2Solution !![(1 : ZMod 3), 2] (Real.sqrt 6) z := by
  refine SIS.exists_isEll2Solution (by norm_num : 0 < 2) toyMat ?_
  have h3 : (3 : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt 3 := by
    rw [Real.sqrt_eq_rpow]
  rw [Nat.cast_ofNat, Nat.cast_one, Nat.cast_ofNat, h3, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- `SIS.isEll2Solution_nat_iff` gives a decidable integer check for natural-number bounds:
`![1, 1]` has `1² + 1² = 2 ≤ 2²`, so it solves `ℓ₂`-SIS at bound `2`. -/
example : SIS.IsEll2Solution toyMat (2 : ℕ) ![1, 1] :=
  (SIS.isEll2Solution_nat_iff toyMat 2 ![1, 1]).2 (by decide)

/-- Sharpness separation between `ℓ_∞` and `ℓ₂`: `![1, 1]` is an `ℓ_∞`-SIS solution at bound `1`
and an `ℓ₂`-SIS solution at non-integer real bound `√2`, but not an `ℓ₂`-SIS solution at bound
`1`. -/
example :
    SIS.IsSolution toyMat 1 ![1, 1] ∧
    SIS.IsEll2Solution toyMat (Real.sqrt 2) ![1, 1] ∧
    ¬SIS.IsEll2Solution toyMat 1 ![1, 1] := by
  have hinf : SIS.IsSolution toyMat 1 ![1, 1] := by decide
  have hell2 : SIS.IsEll2Solution toyMat (Real.sqrt 2) ![1, 1] := by
    simpa using hinf.isEll2Solution
  have hnot : ¬SIS.IsEll2Solution toyMat 1 ![1, 1] := by
    rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, SIS.isEll2Solution_nat_iff]
    decide
  exact ⟨hinf, hell2, hnot⟩

/-- Non-integer real-bound monotonicity of `sisEll2Advantage` and comparison with `sisExperiment`
success probability. -/
example (S : Matrix (Fin 1) (Fin 2) (ZMod 3) → ProbComp (Fin 2 → ℤ)) :
    sisEll2Advantage 3 1 S ≤ sisEll2Advantage 3 (Real.sqrt 2) S ∧
    Game.succProbability (ProbComp.eval (sisExperiment 3 1 S)) ≤
      sisEll2Advantage 3 (Real.sqrt 2) S :=
  ⟨sisEll2Advantage_mono 3 (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num) S,
    sisAdvantage_le_sisEll2Advantage 3 (by simp) S⟩

/-- Negative Euclidean bounds admit no `ℓ₂`-SIS solutions. -/
example (z : Fin 2 → ℤ) : ¬SIS.IsEll2Solution toyMat (-1) z := fun hz =>
  not_lt_of_ge hz.2.1 (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (norm_nonneg _))

/-- Trivial regime `q ≤ β`: `![3, 0]` solves `ℓ₂`-SIS at bound `q = 3` for every `1 × 2` matrix
over `ZMod 3`. -/
example (A : Matrix (Fin 1) (Fin 2) (ZMod 3)) : SIS.IsEll2Solution A (3 : ℕ) ![3, 0] := by
  rw [SIS.isEll2Solution_nat_iff]
  refine ⟨by decide, by decide, ?_⟩
  have hzero : (Int.cast ∘ (![3, 0] : Fin 2 → ℤ) : Fin 2 → ZMod 3) = 0 := by decide
  rw [Cslib.Crypto.InKernelLattice, hzero, Matrix.mulVec_zero]

/-- Polynomial `SISParams` family with `m = (κ + 1)(κ + 3)` and Euclidean bound `β = κ + 3 ≥ √m`,
so `SISEll2` directly implies `ℓ_∞`-`SIS` at bound `1` and Ajtai collision resistance. -/
private def ajtaiPolySISEll2 : SISParams where
  n κ := κ + 1
  m κ := (κ + 1) * (κ + 3)
  q κ := (κ + 2) ^ 2
  β κ := κ + 3
  hq _ := ⟨by positivity⟩

/-- Chaining `SISEll2.toSIS` directly into `SIS.collisionResistantForOn_ajtaiWordHash` with zero
parameter-family conversions. -/
example (h : SISEll2 ajtaiPolySISEll2) :
    let P₁ : SISParams := { ajtaiPolySISEll2 with β := fun _ => 1 }
    CollisionResistantForOn P₁.encInput (ajtaiSetup P₁) (ajtaiWordHash P₁)
      (fun _ d s => s.length == P₁.m d.secParam) := by
  have hβ : ∀ κ, Real.sqrt (ajtaiPolySISEll2.m κ) * (1 : ℕ) ≤ ajtaiPolySISEll2.β κ := fun κ => by
    simp only [ajtaiPolySISEll2, Nat.cast_one, mul_one]
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    push_cast
    nlinarith
  exact (h.toSIS (β₁ := fun _ => 1) hβ).collisionResistantForOn_ajtaiWordHash
    (show ComputableInPolyTime (fun κ => (κ + 1) * (κ + 3)) encUnary encUnary by fun_prop)
    fun _ => le_rfl

/-- `SIS.toSISEll2` transfers `ℓ_∞`-SIS hardness to `ℓ₂`-SIS on the same parameter family. -/
example (h : SIS ajtaiPolySISEll2) : SISEll2 ajtaiPolySISEll2 := h.toSISEll2

end CslibFrontierTests.Crypto.LatticeGIVPSISEll2

end

section

namespace CslibFrontierTests.Crypto.LatticeMR07Shorten

open Cslib.Algorithms.LatticeReduction Cslib.Crypto Cslib.Crypto.MR07Shorten Module
open scoped RealInnerProductSpace

/-- Concrete `shortenRoundBound` evaluation in dimension 0. -/
example : shortenRoundBound 0 101 = 0 := rfl

/-- Concrete `shortenRoundBound` evaluation in dimension 2 with `B = 101`. -/
example : shortenRoundBound 2 101 = 28 := by decide

/-- Dim 1 (`0 × 1` `omitRowTable` edge case): `S1 = ![![5]]` in `ℚ¹`. -/
private def S1 : Fin 1 → Fin 1 → ℚ := ![![5]]

example :
    (∀ j, j ≠ maxSqNormIndex S1 →
      ⟪toEuclidean (ratOrthoTarget S1), toEuclidean (S1 j)⟫ = 0) ∧
    (1 / 2 : ℝ) * ‖fun j => toEuclidean (S1 j)‖ < ‖toEuclidean (ratOrthoTarget S1)‖ ∧
    ‖toEuclidean (ratOrthoTarget S1)‖ ≤ (9 / 16 : ℝ) * ‖fun j => toEuclidean (S1 j)‖ := by
  refine ratOrthoTarget_spec S1 ?_
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h0 : c 0 * (5 : ℝ) = 0 := by
    simpa [S1, toEuclidean] using congr_arg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) hc
  fin_cases i
  change c 0 = 0
  linarith

/-- Concrete 2-D skewed lattice basis `S2 = ![![1, 0], ![10, 1]]` in `ℚ²`. -/
private def S2 : Fin 2 → Fin 2 → ℚ := ![![1, 0], ![10, 1]]

private theorem S2_linearIndependent : LinearIndependent ℝ (fun j => toEuclidean (S2 j)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hc
  have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hc
  simp [Fin.sum_univ_two, S2, toEuclidean] at h0 h1
  intro i
  fin_cases i
  · change c 0 = 0; linarith
  · change c 1 = 0; linarith

private theorem maxSqNormIndex_S2 : maxSqNormIndex S2 = 1 := by
  simp only [maxSqNormIndex, sqNormRat, S2, List.finRange, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num

example :
    (∀ j, j ≠ maxSqNormIndex S2 →
      ⟪toEuclidean (ratOrthoTarget S2), toEuclidean (S2 j)⟫ = 0) ∧
    (1 / 2 : ℝ) * ‖fun j => toEuclidean (S2 j)‖ < ‖toEuclidean (ratOrthoTarget S2)‖ ∧
    ‖toEuclidean (ratOrthoTarget S2)‖ ≤ (9 / 16 : ℝ) * ‖fun j => toEuclidean (S2 j)‖ :=
  ratOrthoTarget_spec S2 S2_linearIndependent

/-- Concrete 3-D skewed lattice basis `S3 = ![![1, 0, 0], ![0, 1, 0], ![7, 5, 1]]` in `ℚ³`:
exercises multi-row `(2 × 3)` `ratKernelBasis` orthogonality and rational scaling. -/
private def S3 : Fin 3 → Fin 3 → ℚ := ![![1, 0, 0], ![0, 1, 0], ![7, 5, 1]]

example : maxSqNormIndex S3 = 2 := by
  simp only [maxSqNormIndex, sqNormRat, S3, List.finRange, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num

example :
    (∀ j, j ≠ maxSqNormIndex S3 →
      ⟪toEuclidean (ratOrthoTarget S3), toEuclidean (S3 j)⟫ = 0) ∧
    (1 / 2 : ℝ) * ‖fun j => toEuclidean (S3 j)‖ < ‖toEuclidean (ratOrthoTarget S3)‖ ∧
    ‖toEuclidean (ratOrthoTarget S3)‖ ≤ (9 / 16 : ℝ) * ‖fun j => toEuclidean (S3 j)‖ := by
  refine ratOrthoTarget_spec S3 ?_
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hc
  have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hc
  have h2 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hc
  simp [Fin.sum_univ_three, S3, toEuclidean] at h0 h1 h2
  intro i
  fin_cases i
  · change c 0 = 0; linarith
  · change c 1 = 0; linarith
  · change c 2 = 0; linarith

/-- End-to-end concrete 2-D one-round shortening check on `S2`: replacing `![10, 1]` by
`u = ![0, ±5]` matching the sign of `ratOrthoTarget S2` preserves linear independence,
preserves `‖S'‖ ≤ ‖S‖`, and strictly contracts `sqNormProd` by `≤ (13/16)^2`. -/
example :
    let S := fun j => toEuclidean (S2 j)
    let i := maxSqNormIndex S2
    let t := toEuclidean (ratOrthoTarget S2)
    let u := if (0 : ℝ) ≤ t 1 then toEuclidean ![0, 5] else toEuclidean ![0, -5]
    LinearIndependent ℝ (Function.update S i u) ∧
      ‖Function.update S i u‖ ≤ ‖S‖ ∧
      sqNormProd (Function.update S i u) ≤ (13 / 16 : ℝ) ^ 2 * sqNormProd S := by
  intro S i t u
  have hli : LinearIndependent ℝ S := S2_linearIndependent
  have ⟨horth, hlo, hhi⟩ := ratOrthoTarget_spec S2 hli
  have hi_eq : ‖S i‖ = ‖S‖ := norm_maxSqNormIndex_eq_pi_norm S2
  have hS_norm_sq : ‖S‖ ^ 2 = 101 := by
    rw [← hi_eq, show i = 1 from maxSqNormIndex_S2, ← sqNormRat_cast_eq_norm_sq]
    norm_num [S2, sqNormRat, Fin.sum_univ_two]
  have hS_norm_ge : (10 : ℝ) ≤ ‖S‖ := by nlinarith [norm_nonneg S]
  have hS_norm_le : ‖S‖ ≤ (10.1 : ℝ) := by nlinarith [norm_nonneg S]
  have ht0 : t 0 = 0 := by
    have hne : (0 : Fin 2) ≠ maxSqNormIndex S2 := by rw [maxSqNormIndex_S2]; decide
    have h := horth 0 hne
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [t, S2, toEuclidean, Fin.sum_univ_two] using h
  have ht_norm_eq : ‖t‖ = |t 1| := by
    have hsq : ‖t‖ ^ 2 = (t 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, ht0]
      simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg t, abs_nonneg (t 1), sq_abs (t 1)]
  have hu_dist : ‖u - t‖ ≤ (1 / 4 : ℝ) * ‖S‖ := by
    have h5_lo : (5 : ℝ) < |t 1| := by rw [← ht_norm_eq]; linarith
    have h5_hi : |t 1| ≤ (6 : ℝ) := by rw [← ht_norm_eq]; linarith
    have hdist_sq : ∀ c : ℚ, ‖toEuclidean ![0, c] - t‖ ^ 2 = ((c : ℝ) - t 1) ^ 2 := by
      intro c
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [toEuclidean, ht0, Real.norm_eq_abs]
    dsimp only [u]
    split_ifs with hsgn
    · have ht1 : (5 : ℝ) < t 1 ∧ t 1 ≤ 6 := by
        rw [abs_of_nonneg hsgn] at h5_lo h5_hi; exact ⟨h5_lo, h5_hi⟩
      have hsq : ‖toEuclidean ![0, 5] - t‖ ^ 2 = (5 - t 1) ^ 2 := by
        simpa using hdist_sq 5
      nlinarith [norm_nonneg (toEuclidean ![0, 5] - t)]
    · push Not at hsgn
      have ht1 : (-6 : ℝ) ≤ t 1 ∧ t 1 < -5 := by
        rw [abs_of_neg hsgn] at h5_lo h5_hi; constructor <;> linarith
      have hsq : ‖toEuclidean ![0, -5] - t‖ ^ 2 = (-5 - t 1) ^ 2 := by
        simpa using hdist_sq (-5)
      nlinarith [norm_nonneg (toEuclidean ![0, -5] - t)]
  exact ⟨shortenStep_linearIndependent hli horth hlo.le hu_dist,
    shortenStep_pi_norm_le hhi hu_dist,
    shortenStep_sqNormProd_le hi_eq hhi hu_dist⟩

private theorem fin_cast_two_cases {n : ℕ} (hn : n = 2) (j : Fin n) :
    j = Fin.cast hn.symm 0 ∨ j = Fin.cast hn.symm 1 := by
  have hjlt := j.isLt
  by_cases h : j.val = 0
  · left; exact Fin.ext (by simpa using h)
  · right; exact Fin.ext (by simp; omega)

/-- End-to-end concrete `shortenLoop_isSolution_givp` and `shortenGuardedIter_isSolution_givp`
checks on `L = ℤ² ⊂ EuclideanSpace ℝ (Fin 2)` with `φ _ = 1`, `γ = 1` and coordinatewise rounding
oracle starting from `S2 = ![![1, 0], ![10, 1]]`. -/
example :
    let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun j =>
      WithLp.toLp 2 (fun k => if j = k then (1 : ℝ) else 0)
    let L : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℤ (Set.range e)
    ∃ (S₀ : Fin (finrank ℤ L) → EuclideanSpace ℝ (Fin 2))
      (stepTarget : (Fin (finrank ℤ L) → EuclideanSpace ℝ (Fin 2)) →
        Fin (finrank ℤ L) × EuclideanSpace ℝ (Fin 2))
      (oracle : ℕ → (Fin (finrank ℤ L) → EuclideanSpace ℝ (Fin 2)) →
        EuclideanSpace ℝ (Fin 2) → ℝ → Option (EuclideanSpace ℝ (Fin 2)))
      (seq : ℕ → Fin (finrank ℤ L) → EuclideanSpace ℝ (Fin 2)),
      let K := shortenRoundBound (finrank ℤ L) 101
      let S_out := shortenLoop L stepTarget oracle K S₀
      (GIVP.IsSolution (fun _ => (1 : ℝ)) 8 L S_out ∧ ‖S_out‖ ≤ ‖S₀‖) ∧
        (GIVP.IsSolution (fun _ => (1 : ℝ)) 8 L (seq K) ∧ ‖seq K‖ ≤ ‖seq 0‖) := by
  classical
  intro e L
  have he_li : LinearIndependent ℝ e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v i) hc
    fin_cases i <;> simpa [e, Fin.sum_univ_two] using hi
  have hrank : finrank ℤ L = 2 := by
    let b : Basis (Fin 2) ℤ L := Basis.span (he_li.restrict_scalars' ℤ)
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  let S₀ : Fin (finrank ℤ L) → EuclideanSpace ℝ (Fin 2) := fun i =>
    toEuclidean (S2 (Fin.cast hrank i))
  let stepTarget : (Fin (finrank ℤ L) → EuclideanSpace ℝ (Fin 2)) →
      Fin (finrank ℤ L) × EuclideanSpace ℝ (Fin 2) := fun S =>
    if h : ∃ i : Fin (finrank ℤ L), ‖S i‖ = ‖S‖ ∧
        ∃ t : EuclideanSpace ℝ (Fin 2),
          (∀ j, j ≠ i → ⟪t, S j⟫ = 0) ∧ (1 / 2 : ℝ) * ‖S‖ ≤ ‖t‖ ∧ ‖t‖ ≤ (9 / 16 : ℝ) * ‖S‖ then
      (h.choose, h.choose_spec.2.choose)
    else (Fin.cast hrank.symm 0, 0)
  have hTarget : ValidTargetOracle L stepTarget := by
    intro S hS_li _
    have hmax : ∃ i : Fin (finrank ℤ L), ‖S i‖ = ‖S‖ := by
      have hne : (Finset.univ : Finset (Fin (finrank ℤ L))).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨Fin.cast hrank.symm 0⟩
      obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖S j‖) hne
      refine ⟨i, le_antisymm (norm_le_pi_norm S i) ?_⟩
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      exact fun j => hi j (Finset.mem_univ j)
    obtain ⟨i, hi⟩ := hmax
    have hj_other : ∃ j : Fin (finrank ℤ L), j ≠ i := by
      let j0 : Fin (finrank ℤ L) := Fin.cast hrank.symm 0
      let j1 : Fin (finrank ℤ L) := Fin.cast hrank.symm 1
      by_cases h : i = j0
      · refine ⟨j1, fun heq => ?_⟩
        have := congr_arg Fin.val (heq.trans h)
        simp [j0, j1] at this
      · exact ⟨j0, Ne.symm h⟩
    obtain ⟨j, hji⟩ := hj_other
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(S j 1), S j 0]
    have hv_orth : ⟪v, S j⟫ = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [v, dotProduct, Fin.sum_univ_two]
      ring
    have hv_norm : ‖v‖ = ‖S j‖ := by
      have hsq : ‖v‖ ^ 2 = ‖S j‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
          Fin.sum_univ_two]
        simp [v, Real.norm_eq_abs]
        ring
      nlinarith [norm_nonneg v, norm_nonneg (S j)]
    have hv_pos : 0 < ‖v‖ := by
      rw [hv_norm]; exact norm_pos_iff.mpr (hS_li.ne_zero j)
    let t : EuclideanSpace ℝ (Fin 2) := ((1 / 2 : ℝ) * ‖S‖ / ‖v‖) • v
    have ht_norm : ‖t‖ = (1 / 2 : ℝ) * ‖S‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hv_pos.ne']
    have hex : ∃ i' : Fin (finrank ℤ L), ‖S i'‖ = ‖S‖ ∧
        ∃ t' : EuclideanSpace ℝ (Fin 2),
          (∀ k, k ≠ i' → ⟪t', S k⟫ = 0) ∧ (1 / 2 : ℝ) * ‖S‖ ≤ ‖t'‖ ∧
            ‖t'‖ ≤ (9 / 16 : ℝ) * ‖S‖ := by
      refine ⟨i, hi, t, ?_, by linarith, by linarith [norm_nonneg S]⟩
      intro k hki
      have hkj : k = j := by
        apply Fin.ext
        have hklt := k.isLt; have hilt := i.isLt; have hjlt := j.isLt
        have hki' : k.val ≠ i.val := fun h => hki (Fin.ext h)
        have hji' : j.val ≠ i.val := fun h => hji (Fin.ext h)
        omega
      subst hkj
      rw [inner_smul_left, hv_orth, mul_zero]
    dsimp only [stepTarget]
    simp only [hex, ↓reduceDIte]
    exact ⟨hex.choose_spec.1, hex.choose_spec.2.choose_spec⟩
  let roundVec : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun t =>
    WithLp.toLp 2 (fun k => (round (t k) : ℝ))
  let oracle : ℕ → (Fin (finrank ℤ L) → EuclideanSpace ℝ (Fin 2)) →
      EuclideanSpace ℝ (Fin 2) → ℝ → Option (EuclideanSpace ℝ (Fin 2)) :=
    fun _ _ t _ => some (roundVec t)
  have hround_mem : ∀ t, roundVec t ∈ L := by
    intro t
    have heq : roundVec t = round (t 0) • e 0 + round (t 1) • e 1 := by
      ext k; fin_cases k <;> simp [roundVec, e]
    rw [heq]
    exact L.add_mem (L.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
      (L.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩))
  have hround_dist : ∀ t, ‖roundVec t - t‖ ≤ 1 := by
    intro t
    have hsq : ‖roundVec t - t‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h0 : |((round (t 0) : ℤ) : ℝ) - t 0| ≤ 1 / 2 := by
        simpa [abs_sub_comm] using abs_sub_round (t 0)
      have h1 : |((round (t 1) : ℤ) : ℝ) - t 1| ≤ 1 / 2 := by
        simpa [abs_sub_comm] using abs_sub_round (t 1)
      have h0sq : ((round (t 0) : ℝ) - t 0) ^ 2 ≤ 1 / 4 := by
        nlinarith [sq_abs ((round (t 0) : ℝ) - t 0), abs_nonneg ((round (t 0) : ℝ) - t 0)]
      have h1sq : ((round (t 1) : ℝ) - t 1) ^ 2 ≤ 1 / 4 := by
        nlinarith [sq_abs ((round (t 1) : ℝ) - t 1), abs_nonneg ((round (t 1) : ℝ) - t 1)]
      simp only [WithLp.ofLp_sub, Pi.sub_apply, roundVec, Real.norm_eq_abs, sq_abs]
      linarith
    nlinarith [norm_nonneg (roundVec t - t)]
  have he_gram : HasIntegralGram e := by
    intro i j
    refine ⟨if i = j then 1 else 0, ?_⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    fin_cases i <;> fin_cases j <;> simp [e, dotProduct]
  have hL_gram : ∀ x ∈ L, ∀ y ∈ L, ∃ z : ℤ, ⟪x, y⟫ = z :=
    fun _ hx _ hy => exists_int_inner_of_mem_span he_gram hx hy
  have hS₀_li : LinearIndependent ℝ S₀ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hc
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hc
    have hsum : ∀ f : Fin (finrank ℤ L) → ℝ,
        ∑ i, f i = f (Fin.cast hrank.symm 0) + f (Fin.cast hrank.symm 1) := by
      intro f
      rw [← Equiv.sum_comp (finCongr hrank.symm), Fin.sum_univ_two]
      rfl
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      WithLp.ofLp_zero, Pi.zero_apply] at h0 h1
    rw [hsum] at h0 h1
    simp [S₀, S2, toEuclidean] at h0 h1
    intro i
    rcases fin_cast_two_cases hrank i with rfl | rfl <;> linarith
  have hS₀_mem : ∀ j, S₀ j ∈ L := by
    intro j
    rcases fin_cast_two_cases hrank j with rfl | rfl
    · have : S₀ (Fin.cast hrank.symm 0) = e 0 := by
        ext k; fin_cases k <;> simp [S₀, S2, toEuclidean, e]
      rw [this]; exact Submodule.subset_span ⟨0, rfl⟩
    · have : S₀ (Fin.cast hrank.symm 1) = (10 : ℤ) • e 0 + e 1 := by
        ext k; fin_cases k <;> simp [S₀, S2, toEuclidean, e]
      rw [this]
      exact L.add_mem (L.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.subset_span ⟨1, rfl⟩)
  have hB : ∀ j, ‖S₀ j‖ ^ 2 ≤ (101 : ℕ) := by
    intro j
    rcases fin_cast_two_cases hrank j with rfl | rfl
    · simp only [S₀, Fin.cast_cast, Fin.cast_eq_self, ← sqNormRat_cast_eq_norm_sq]
      norm_num [S2, sqNormRat, Fin.sum_univ_two]
    · simp only [S₀, Fin.cast_cast, Fin.cast_eq_self, ← sqNormRat_cast_eq_norm_sq]
      norm_num [S2, sqNormRat, Fin.sum_univ_two]
  have hround_sol : ∀ S, IncGDD.IsValidInstance (fun _ => (1 : ℝ)) 1 L S (‖S‖ / 8) →
      IncGDD.IsSolution 8 L S (stepTarget S).2 (‖S‖ / 8) (roundVec (stepTarget S).2) := by
    intro S hval
    refine ⟨hround_mem _, ?_⟩
    have hr : (1 : ℝ) < ‖S‖ / 8 := by simpa using hval.radius_gt
    linarith [hround_dist (stepTarget S).2, norm_nonneg S]
  have hres1 := shortenLoop_isSolution_givp (fun _ => (1 : ℝ)) 1 L stepTarget oracle hTarget
    hL_gram 101 S₀ hS₀_li hS₀_mem hB fun k _ hval =>
      ⟨roundVec (stepTarget (shortenLoop L stepTarget oracle k S₀)).2, rfl, hround_sol _ hval⟩
  let seq : ℕ → Fin (finrank ℤ L) → EuclideanSpace ℝ (Fin 2) :=
    Nat.rec S₀ fun _ Sk => shortenGuardedStep L Sk (stepTarget Sk).1 (roundVec (stepTarget Sk).2)
  have hres2 := shortenGuardedIter_isSolution_givp (fun _ => (1 : ℝ)) 1 L stepTarget hTarget
    hL_gram 101 seq (fun k => roundVec (stepTarget (seq k)).2) hS₀_li hS₀_mem hB
    (fun _ _ => rfl) (fun k _ hval => hround_sol (seq k) hval)
  exact ⟨S₀, stepTarget, oracle, seq, by simpa using hres1, by simpa using hres2⟩

/-- External `module` clients can unfold all four `GapSVP` definitions (`IsYes`, `IsNo`,
`IsCorrect`, `decideOfSVP`) directly under plain `import`. -/
example {E : Type*} [NormedAddCommGroup E] (γ d : ℝ) (L : Submodule ℤ E) (b : Bool) (v : E) :
    (GapSVP.IsYes L d ↔ ZLattice.minimum L ≤ d) ∧
      (GapSVP.IsNo γ L d ↔ γ * d < ZLattice.minimum L) ∧
      (GapSVP.IsCorrect γ L d b ↔
        (GapSVP.IsYes L d → b = true) ∧ (GapSVP.IsNo γ L d → b = false)) ∧
      (GapSVP.decideOfSVP γ d v = @decide (‖v‖ ≤ γ * d) (Classical.propDecidable _)) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl, rfl⟩

end CslibFrontierTests.Crypto.LatticeMR07Shorten

end
