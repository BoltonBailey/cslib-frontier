/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RingTheory.Polynomial.Chebyshev
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockCFC
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unitary Block-Encodings, LCU, Products, and Chebyshev-Walk Reflections

This module formalizes unitary block-encodings and their core arithmetic over finite-dimensional
complex matrix algebras following Gilyén–Su–Low–Wiebe ([GilyenSuLowWiebe2019], §4.1–4.4,
Definitions 43–44, 51 and Lemmas 52–54), together with the Halmos unitary dilation and the
qubitized Chebyshev-walk reflection block-encoding of bounded Hermitian matrices:

1. **Block-encodings (`IsBlockEncoding`, `IsQubitBlockEncoding`):** an
   `(α, κ, k₀, ε)`-block-encoding of `A : Matrix ι ι ℂ` is a unitary `U ∈ unitaryGroup (κ × ι) ℂ`
   whose distinguished-ancilla compression `blockExtract k₀ U` approximates `A / α` in
   `L2Operator` norm: `‖A - (α : ℂ) • blockExtract k₀ U‖ ≤ ε`. Every such `A` satisfies
   `‖A‖ ≤ α + ε` (`IsBlockEncoding.norm_le`), and every unitary `U` is a `(1, 0, 0)`-block-encoding
   of itself (`IsBlockEncoding.trivial`, [GilyenSuLowWiebe2019], Definition 44).
2. **Linear combination of block-encoded matrices (`IsStatePrepPair`, `lcuUnitary`,
   `IsBlockEncoding.lcu`):** for a `(β, S, ε₁)`-state-preparation pair `(P_L, P_R)` and
   `(α, κ, k₀, ε₂)`-block-encodings `U_g` of `A_g`, the Prepare–Select unitary `lcuUnitary`
   block-encodes `∑ g ∈ S, y g • A_g` with scale `α * β` and sharp error `α * ε₁ + β * ε₂`
   ([GilyenSuLowWiebe2019], Lemma 52; Lemma 52 in [GilyenSuLowWiebe2019] prints `α ε₁ + α β ε₂`
   from an extra `α` factor in its third triangle-inequality line, whereas `α ε₁ + β ε₂` holds for
   all `α ≥ 0` and implies `α ε₁ + α β ε₂` when `1 ≤ α`).
3. **Products of block-encodings (`prodBlockUnitary`, `IsBlockEncoding.prod`,
   `IsBlockEncoding.prod_unitary_reuse`):** independent-ancilla matrix multiplication gives an
   `(α * β, κ₁ × κ₂, (k₁, k₂), α * ε + β * δ + δ * ε)`-block-encoding of `A * B` (and
   `α * ε + β * δ` when `‖B‖ ≤ β`, matching [GilyenSuLowWiebe2019], Lemma 53), while reusing a
   shared ancilla on block-encoded unitaries yields error `δ + ε + 2 √(δ ε)`
   ([GilyenSuLowWiebe2019], Lemma 54).
4. **Halmos unitary dilation and Chebyshev-walk reflection block-encoding (`halmosUnitary`,
   `chebyshevWalk`):** any matrix `A` with `‖A‖ ≤ α` admits an exact `(α, Bool, false, 0)` unitary
   block-encoding via `Cslib.ForMathlib.Matrix.fromBlocks_dilation_unitary`; when `A` is Hermitian,
   `halmosUnitary A α` is a Hermitian involution, and powers of
   `chebyshevWalk A α = (pauliZ ⊗ₖ 1) * halmosUnitary A α` give exact `(1, Bool, false, 0)`-
   block-encodings of `T_d(α⁻¹ • A)` (`chebyshevWalk_pow_blockExtract`), yielding `‖T_d(A)‖ ≤ 1`
   for Hermitian contractions (`‖A‖ ≤ 1`).

## Main definitions

* `Cslib.Quantum.QSVT.ancillaKet`, `Cslib.Quantum.QSVT.blockExtract`,
  `Cslib.Quantum.QSVT.ancillaProj`: isometric ancilla embedding `|k₀⟩ ⊗ I`, top-left block
  extraction `(⟨k₀| ⊗ I) U (|k₀⟩ ⊗ I)`, and ancilla projector `|k₀⟩⟨k₀| ⊗ I`.
* `Cslib.Quantum.QSVT.IsBlockEncoding`, `Cslib.Quantum.QSVT.IsQubitBlockEncoding`: general
  `(α, κ, k₀, ε)` and `a`-qubit `(α, a, ε)` unitary block-encoding predicates.
* `Cslib.Quantum.QSVT.IsStatePrepPair`, `Cslib.Quantum.QSVT.lcuSelect`,
  `Cslib.Quantum.QSVT.lcuUnitary`: state-preparation pairs and LCU Prepare–Select unitaries.
* `Cslib.Quantum.QSVT.prodBlockUnitary`: independent-ancilla product of two block-encodings.
* `Cslib.Quantum.QSVT.halmosUnitary`, `Cslib.Quantum.QSVT.chebyshevWalk`: Halmos dilation
  block-encoding and qubitized Chebyshev walk operator.

## Main results

* `Cslib.Quantum.QSVT.IsBlockEncoding.norm_le`: `‖A‖ ≤ α + ε` ([GilyenSuLowWiebe2019], §4.1).
* `Cslib.Quantum.QSVT.IsBlockEncoding.trivial`: trivial `(1, 0, 0)`-block-encoding
  ([GilyenSuLowWiebe2019], Definition 44).
* `Cslib.Quantum.QSVT.IsBlockEncoding.lcu`: LCU block-encoding of `∑ g ∈ S, y g • A_g`
  ([GilyenSuLowWiebe2019], Lemma 52).
* `Cslib.Quantum.QSVT.IsBlockEncoding.prod`,
  `Cslib.Quantum.QSVT.IsBlockEncoding.prod_of_norm_le_right`: product of block-encoded matrices
  ([GilyenSuLowWiebe2019], Lemma 53).
* `Cslib.Quantum.QSVT.IsBlockEncoding.prod_unitary_reuse`: ancilla-reusing product of
  block-encoded unitaries ([GilyenSuLowWiebe2019], Lemma 54).
* `Cslib.Quantum.QSVT.halmosUnitary_isBlockEncoding`,
  `Cslib.Quantum.QSVT.chebyshevWalk_pow_blockExtract`,
  `Cslib.Quantum.QSVT.l2_opNorm_aeval_chebyshevT_le_one`: exact Halmos and Chebyshev-walk
  block-encodings and `‖T_d(A)‖ ≤ 1` for Hermitian contractions.

## References

* [A. Gilyén, Y. Su, G. H. Low, N. Wiebe, *Quantum singular value transformation and beyond:
  exponential improvements for quantum matrix arithmetics*][GilyenSuLowWiebe2019], §4.1–4.4.
-/

public section

namespace Cslib.Quantum.QSVT

open Matrix Finset
open scoped BigOperators Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open scoped InnerProductSpace
open Cslib.ForMathlib.Matrix (l2_opNorm_le_one_of_mem_unitaryGroup)

/-! ### Ancilla Embeddings, Top-Left Block Extraction, and Block-Encoding Predicate -/

section Core

variable {κ ι : Type*}

/-- Isometric ancilla embedding `|k₀⟩ ⊗ I : Matrix (κ × ι) ι ℂ` mapping system state `|ψ⟩` to
`|k₀⟩ ⊗ |ψ⟩`. -/
@[expose] def ancillaKet [DecidableEq κ] [DecidableEq ι] (k₀ : κ) : Matrix (κ × ι) ι ℂ :=
  fun (k, i) j => if k = k₀ ∧ i = j then 1 else 0

/-- Coordinate evaluation of `ancillaKet`. -/
@[simp]
theorem ancillaKet_apply [DecidableEq κ] [DecidableEq ι] (k₀ : κ) (k : κ) (i j : ι) :
    ancillaKet k₀ (k, i) j = if k = k₀ ∧ i = j then 1 else 0 :=
  rfl

/-- Top-left block extraction `(⟨k₀| ⊗ I) U (|k₀⟩ ⊗ I)` at ancilla basis state `k₀`. -/
@[expose] def blockExtract (k₀ : κ) (U : Matrix (κ × ι) (κ × ι) ℂ) : Matrix ι ι ℂ :=
  fun i j => U (k₀, i) (k₀, j)

/-- Coordinate evaluation of `blockExtract`. -/
@[simp]
theorem blockExtract_apply (k₀ : κ) (U : Matrix (κ × ι) (κ × ι) ℂ) (i j : ι) :
    blockExtract k₀ U i j = U (k₀, i) (k₀, j) :=
  rfl

/-- Orthogonal ancilla projector `|k₀⟩⟨k₀| ⊗ I` on `κ × ι`. -/
@[expose] noncomputable def ancillaProj [DecidableEq κ] [DecidableEq ι] (k₀ : κ) :
    Matrix (κ × ι) (κ × ι) ℂ :=
  (diagonal fun k => if k = k₀ then (1 : ℂ) else 0) ⊗ₖ (1 : Matrix ι ι ℂ)

/-- Coordinate evaluation of `ancillaProj`. -/
@[simp]
theorem ancillaProj_apply [DecidableEq κ] [DecidableEq ι] (k₀ : κ) (p q : κ × ι) :
    ancillaProj k₀ p q = if p.1 = k₀ ∧ p = q then 1 else 0 := by
  rcases p with ⟨k₁, i₁⟩
  rcases q with ⟨k₂, i₂⟩
  simp only [ancillaProj, kroneckerMap_apply, diagonal_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h₁ : k₁ = k₀ <;> by_cases h₂ : k₁ = k₂ <;> by_cases h₃ : i₁ = i₂ <;>
    simp [h₁, h₂, h₃]

@[simp]
theorem blockExtract_conjTranspose (k₀ : κ) (U : Matrix (κ × ι) (κ × ι) ℂ) :
    blockExtract k₀ Uᴴ = (blockExtract k₀ U)ᴴ := by
  ext i j
  simp [blockExtract_apply, conjTranspose_apply]

variable [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- `ancillaKet k₀` is a left isometry: `(ancillaKet k₀)ᴴ * ancillaKet k₀ = 1`. -/
@[simp]
theorem conjTranspose_ancillaKet_mul_ancillaKet (k₀ : κ) :
    (ancillaKet k₀ (ι := ι))ᴴ * ancillaKet k₀ (ι := ι) = (1 : Matrix ι ι ℂ) := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, ancillaKet_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k₀ (fun k _ hk => by simp [hk]) (fun hk => absurd (mem_univ k₀) hk)]
  rw [Finset.sum_eq_single i (fun r _ hr => by simp [hr]) (fun hr => absurd (mem_univ i) hr)]
  by_cases hij : i = j <;> simp [hij]

omit [Fintype κ] in
/-- `ancillaKet k₀ * (ancillaKet k₀)ᴴ = ancillaProj k₀`. -/
theorem ancillaKet_mul_conjTranspose (k₀ : κ) :
    ancillaKet k₀ (ι := ι) * (ancillaKet k₀ (ι := ι))ᴴ = ancillaProj k₀ := by
  ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
  simp only [Matrix.mul_apply, conjTranspose_apply, ancillaKet_apply, ancillaProj_apply,
    Prod.mk.injEq]
  rw [Finset.sum_eq_single i₁ (fun r _ hr => by simp [Ne.symm hr])
    (fun hr => absurd (mem_univ i₁) hr)]
  by_cases hk₁ : k₁ = k₀ <;> by_cases hk₂ : k₂ = k₀ <;> by_cases hi : i₁ = i₂ <;>
    simp [hk₁, hk₂, hi, Ne.symm]

/-- Top-left block extraction equals isometric compression by `ancillaKet k₀`. -/
theorem blockExtract_eq_conjTranspose_mul (k₀ : κ) (U : Matrix (κ × ι) (κ × ι) ℂ) :
    blockExtract k₀ U = (ancillaKet k₀ (ι := ι))ᴴ * U * ancillaKet k₀ (ι := ι) := by
  ext i j
  simp only [blockExtract_apply, Matrix.mul_apply, conjTranspose_apply, ancillaKet_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k₀ (fun k _ hk => by simp [hk]) (fun hk => absurd (mem_univ k₀) hk)]
  rw [Finset.sum_eq_single j (fun r _ hr => by simp [hr]) (fun hr => absurd (mem_univ j) hr)]
  simp only [and_self, ↓reduceIte, mul_one]
  rw [Finset.sum_eq_single k₀ (fun k _ hk => by simp [hk]) (fun hk => absurd (mem_univ k₀) hk)]
  rw [Finset.sum_eq_single i (fun r _ hr => by simp [hr]) (fun hr => absurd (mem_univ i) hr)]
  simp

omit [Fintype κ] [Fintype ι] in
/-- `ancillaProj k₀` is Hermitian. -/
theorem ancillaProj_isHermitian (k₀ : κ) : (ancillaProj k₀ (ι := ι)).IsHermitian := by
  ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
  by_cases hk1 : k₁ = k₀ <;> by_cases hk2 : k₂ = k₀ <;> by_cases hi : i₁ = i₂ <;>
    simp [conjTranspose_apply, ancillaProj_apply, hk1, hk2, hi, Ne.symm]

/-- `ancillaProj k₀` is idempotent. -/
theorem ancillaProj_mul_self (k₀ : κ) :
    ancillaProj k₀ (ι := ι) * ancillaProj k₀ = ancillaProj k₀ := by
  rw [← ancillaKet_mul_conjTranspose, Matrix.mul_assoc (ancillaKet k₀ (ι := ι)),
    ← Matrix.mul_assoc (ancillaKet k₀ (ι := ι))ᴴ, conjTranspose_ancillaKet_mul_ancillaKet,
    Matrix.one_mul]

private lemma norm_ancillaKet_mulVec (k₀ : κ) (v : EuclideanSpace ℂ ι) :
    ‖((toEuclideanLin (𝕜 := ℂ)).trans LinearMap.toContinuousLinearMap
        (ancillaKet k₀ (ι := ι))) v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  change ∑ p : κ × ι, ‖(ancillaKet k₀ (ι := ι) *ᵥ v.ofLp) p‖ ^ 2 = ∑ i : ι, ‖v.ofLp i‖ ^ 2
  simpa only [re_star_dotProduct_self] using
    sum_norm_sq_isometry_mulVec (conjTranspose_ancillaKet_mul_ancillaKet (κ := κ) (ι := ι) k₀)
      v.ofLp

/-- The isometric embedding `ancillaKet k₀` has `L2Operator` norm at most `1`. -/
theorem l2_opNorm_ancillaKet_le_one (k₀ : κ) : ‖ancillaKet k₀ (ι := ι)‖ ≤ 1 := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul, norm_ancillaKet_mulVec]

/-- Compressing `M` to its `k₀` block does not increase its `L2Operator` norm. -/
theorem l2_opNorm_blockExtract_le (k₀ : κ) (M : Matrix (κ × ι) (κ × ι) ℂ) :
    ‖blockExtract k₀ M‖ ≤ ‖M‖ := by
  rw [blockExtract_eq_conjTranspose_mul]
  have hk := l2_opNorm_ancillaKet_le_one (κ := κ) (ι := ι) k₀
  calc ‖(ancillaKet k₀)ᴴ * M * ancillaKet k₀‖
      ≤ ‖(ancillaKet k₀)ᴴ * M‖ * ‖ancillaKet k₀‖ := l2_opNorm_mul _ _
    _ ≤ (‖(ancillaKet k₀)ᴴ‖ * ‖M‖) * ‖ancillaKet k₀‖ :=
        mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
    _ = ‖ancillaKet k₀‖ * ‖M‖ * ‖ancillaKet k₀‖ := by rw [l2_opNorm_conjTranspose]
    _ ≤ 1 * ‖M‖ * 1 := by gcongr
    _ = ‖M‖ := by ring

/-- The top-left block extraction of a unitary matrix has `L2Operator` norm at most `1`. -/
theorem norm_blockExtract_le_one {U : Matrix (κ × ι) (κ × ι) ℂ}
    (hU : U ∈ unitaryGroup (κ × ι) ℂ) (k₀ : κ) :
    ‖blockExtract k₀ U‖ ≤ 1 :=
  (l2_opNorm_blockExtract_le k₀ U).trans (l2_opNorm_le_one_of_mem_unitaryGroup hU)

/-- Unitary `(α, κ, k₀, ε)`-block-encoding of `A : Matrix ι ι ℂ` ([GilyenSuLowWiebe2019],
Definition 43, p. 41): `U` is unitary on `κ × ι`, `0 ≤ α`, and
`‖A - (α : ℂ) • blockExtract k₀ U‖ ≤ ε` in `L2Operator` norm (which implies `0 ≤ ε`). -/
structure IsBlockEncoding (U : Matrix (κ × ι) (κ × ι) ℂ) (k₀ : κ) (A : Matrix ι ι ℂ)
    (α ε : ℝ) : Prop where
  /-- The dilated matrix `U` is unitary. -/
  unitary : U ∈ unitaryGroup (κ × ι) ℂ
  /-- The subnormalization factor `α` is nonnegative. -/
  scale_nonneg : 0 ≤ α
  /-- The scaled top-left block approximates `A` within `ε` in `L2Operator` norm. -/
  approx : ‖A - (α : ℂ) • blockExtract k₀ U‖ ≤ ε

/-- The approximation error tolerance `ε` of a block-encoding is nonnegative. -/
theorem IsBlockEncoding.err_nonneg {U : Matrix (κ × ι) (κ × ι) ℂ} {k₀ : κ} {A : Matrix ι ι ℂ}
    {α ε : ℝ} (h : IsBlockEncoding U k₀ A α ε) : 0 ≤ ε :=
  (norm_nonneg _).trans h.approx

/-- Standard `a`-qubit `(α, a, ε)`-block-encoding predicate ([GilyenSuLowWiebe2019], Definition 43)
with `a`-qubit ancilla register `Fin a → Bool` at `|0⟩^⊗a = fun _ => false`. -/
abbrev IsQubitBlockEncoding (a : ℕ) (U : Matrix ((Fin a → Bool) × ι) ((Fin a → Bool) × ι) ℂ)
    (A : Matrix ι ι ℂ) (α ε : ℝ) : Prop :=
  IsBlockEncoding U (fun _ : Fin a => false) A α ε

/-- Operator norm bound for block-encoded matrices ([GilyenSuLowWiebe2019], §4.1, p. 41):
if `U` is an `(α, κ, k₀, ε)`-block-encoding of `A`, then `‖A‖ ≤ α + ε`. -/
theorem IsBlockEncoding.norm_le {U : Matrix (κ × ι) (κ × ι) ℂ} {k₀ : κ} {A : Matrix ι ι ℂ}
    {α ε : ℝ} (h : IsBlockEncoding U k₀ A α ε) : ‖A‖ ≤ α + ε := by
  have htri : ‖A‖ ≤ ‖(α : ℂ) • blockExtract k₀ U‖ + ‖A - (α : ℂ) • blockExtract k₀ U‖ := by
    calc ‖A‖ = ‖(α : ℂ) • blockExtract k₀ U + (A - (α : ℂ) • blockExtract k₀ U)‖ := by
          simp only [add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
  have hsc : ‖(α : ℂ) • blockExtract k₀ U‖ ≤ α := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h.scale_nonneg]
    exact mul_le_of_le_one_right h.scale_nonneg (norm_blockExtract_le_one h.unitary k₀)
  linarith [h.approx]

/-- Exact block-encodings satisfy `A = (α : ℂ) • blockExtract k₀ U`. -/
theorem IsBlockEncoding.eq_of_exact {U : Matrix (κ × ι) (κ × ι) ℂ} {k₀ : κ}
    {A : Matrix ι ι ℂ} {α : ℝ} (h : IsBlockEncoding U k₀ A α 0) :
    A = (α : ℂ) • blockExtract k₀ U :=
  sub_eq_zero.mp (norm_le_zero_iff.mp h.approx)

/-- **Trivial block-encoding** ([GilyenSuLowWiebe2019], Definition 44, p. 41): any unitary `U` is a
`(1, 0, 0)`-block-encoding of itself via `(1 : Matrix (Fin 0 → Bool) _ ℂ) ⊗ₖ U`. -/
theorem IsBlockEncoding.trivial {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) :
    IsQubitBlockEncoding 0 ((1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ) ⊗ₖ U) U 1 0 where
  unitary := kronecker_mem_unitary (by simp : (1 : Matrix (Fin 0 → Bool) _ ℂ) ∈ unitaryGroup _ ℂ) hU
  scale_nonneg := zero_le_one
  approx := by
    have hblk : blockExtract (fun _ : Fin 0 => false)
        ((1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ) ⊗ₖ U) = U := by
      ext i j
      simp [blockExtract_apply, kroneckerMap_apply]
    simp [hblk]

end Core

/-! ### Linear Combination of Block-Encoded Matrices (Prepare / Select LCU) -/

section LCU

variable {γ κ ι : Type*} [Fintype γ] [Fintype κ] [Fintype ι]
  [DecidableEq γ] [DecidableEq κ] [DecidableEq ι]

/-- **State-preparation pair** ([GilyenSuLowWiebe2019], Definition 51, p. 46): unitaries
`(PL, PR)` on `γ` preparing column vectors `c g = PL g g₀` and `d g = PR g g₀` such that
`∑ g ∈ S, ‖(β : ℂ) * (star (c g) * d g) - y g‖ ≤ ε`, `∑ g ∈ S, ‖y g‖ ≤ β`, and
`star (c g) * d g = 0` outside `S`. -/
structure IsStatePrepPair (PL PR : Matrix γ γ ℂ) (g₀ : γ) (S : Finset γ) (y : γ → ℂ)
    (β ε : ℝ) : Prop where
  /-- Left state-preparation unitary `P_L`. -/
  unitaryL : PL ∈ unitaryGroup γ ℂ
  /-- Right state-preparation unitary `P_R`. -/
  unitaryR : PR ∈ unitaryGroup γ ℂ
  /-- `ℓ¹` bound `∑ g ∈ S, ‖y g‖ ≤ β`. -/
  l1_le : ∑ g ∈ S, ‖y g‖ ≤ β
  /-- Prepared amplitudes cancel outside the active coefficient support `S`. -/
  off_support : ∀ g : γ, g ∉ S → star (PL g g₀) * PR g g₀ = 0
  /-- `ℓ¹` approximation bound on `S`. -/
  approx : ∑ g ∈ S, ‖(β : ℂ) * (star (PL g g₀) * PR g g₀) - y g‖ ≤ ε

/-- The coefficient norm bound `β` of a state-preparation pair is nonnegative. -/
theorem IsStatePrepPair.scale_nonneg {PL PR : Matrix γ γ ℂ} {g₀ : γ} {S : Finset γ} {y : γ → ℂ}
    {β ε : ℝ} (h : IsStatePrepPair PL PR g₀ S y β ε) : 0 ≤ β :=
  (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans h.l1_le

/-- The preparation error bound `ε` of a state-preparation pair is nonnegative. -/
theorem IsStatePrepPair.err_nonneg {PL PR : Matrix γ γ ℂ} {g₀ : γ} {S : Finset γ} {y : γ → ℂ}
    {β ε : ℝ} (h : IsStatePrepPair PL PR g₀ S y β ε) : 0 ≤ ε :=
  (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans h.approx

/-- Select operator `∑ g, |g⟩⟨g| ⊗ U g` acting on `γ × α`. -/
@[expose] def lcuSelect {α : Type*} (U : γ → Matrix α α ℂ) : Matrix (γ × α) (γ × α) ℂ :=
  fun (g₁, x₁) (g₂, x₂) => if g₁ = g₂ then U g₁ x₁ x₂ else 0

omit [Fintype γ] [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] in
/-- Coordinate evaluation of `lcuSelect`. -/
@[simp]
theorem lcuSelect_apply {α : Type*} (U : γ → Matrix α α ℂ) (g₁ g₂ : γ) (x₁ x₂ : α) :
    lcuSelect U (g₁, x₁) (g₂, x₂) = if g₁ = g₂ then U g₁ x₁ x₂ else 0 :=
  rfl

omit [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] in
/-- `lcuSelect U` is unitary whenever each `U g` is unitary. -/
theorem lcuSelect_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α]
    {U : γ → Matrix α α ℂ} (hU : ∀ g : γ, U g ∈ unitaryGroup α ℂ) :
    lcuSelect U ∈ unitaryGroup (γ × α) ℂ := by
  rw [mem_unitaryGroup_iff]
  ext ⟨g₁, x₁⟩ ⟨g₂, x₂⟩
  simp only [Matrix.mul_apply, lcuSelect_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Prod.mk.injEq]
  by_cases hg : g₁ = g₂
  · subst hg
    rw [Finset.sum_eq_single g₁ (fun g _ h => by simp [Ne.symm h])
      (fun h => absurd (mem_univ g₁) h)]
    have hmul : (U g₁ * star (U g₁)) x₁ x₂ = (1 : Matrix α α ℂ) x₁ x₂ := by
      rw [(mem_unitaryGroup_iff).mp (hU g₁)]
    simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, Fintype.sum_prod_type] using
      hmul
  · simp [hg]

/-- Prepare–Select unitary `(PLᴴ ⊗ I) * Select(U) * (PR ⊗ I)` reindexed onto `(γ × κ) × ι`. -/
@[expose] def lcuUnitary (PL PR : Matrix γ γ ℂ) (U : γ → Matrix (κ × ι) (κ × ι) ℂ) :
    Matrix ((γ × κ) × ι) ((γ × κ) × ι) ℂ :=
  ((PLᴴ ⊗ₖ (1 : Matrix (κ × ι) (κ × ι) ℂ)) * lcuSelect U *
      (PR ⊗ₖ (1 : Matrix (κ × ι) (κ × ι) ℂ))).reindex
    (Equiv.prodAssoc γ κ ι).symm (Equiv.prodAssoc γ κ ι).symm

/-- `lcuUnitary` is unitary when `PL`, `PR`, and each `U g` are unitary. -/
theorem lcuUnitary_mem_unitaryGroup {PL PR : Matrix γ γ ℂ} {U : γ → Matrix (κ × ι) (κ × ι) ℂ}
    (hL : PL ∈ unitaryGroup γ ℂ) (hR : PR ∈ unitaryGroup γ ℂ)
    (hU : ∀ g : γ, U g ∈ unitaryGroup (κ × ι) ℂ) :
    lcuUnitary PL PR U ∈ unitaryGroup ((γ × κ) × ι) ℂ := by
  have hPLH : PLᴴ ∈ unitaryGroup γ ℂ := by
    rw [← star_eq_conjTranspose]
    exact Unitary.star_mem hL
  have h1 : (1 : Matrix (κ × ι) (κ × ι) ℂ) ∈ unitaryGroup (κ × ι) ℂ := by simp
  have hL1 : PLᴴ ⊗ₖ (1 : Matrix (κ × ι) (κ × ι) ℂ) ∈ unitaryGroup (γ × (κ × ι)) ℂ :=
    kronecker_mem_unitary hPLH h1
  have hR1 : PR ⊗ₖ (1 : Matrix (κ × ι) (κ × ι) ℂ) ∈ unitaryGroup (γ × (κ × ι)) ℂ :=
    kronecker_mem_unitary hR h1
  have hprod : (PLᴴ ⊗ₖ (1 : Matrix (κ × ι) (κ × ι) ℂ)) * lcuSelect U *
      (PR ⊗ₖ (1 : Matrix (κ × ι) (κ × ι) ℂ)) ∈ unitaryGroup (γ × (κ × ι)) ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hL1 (lcuSelect_mem_unitaryGroup hU)) hR1
  exact submatrix_equiv_mem_unitary.mpr hprod

/-- Top-left block extraction of `lcuUnitary` equals the `PL, PR`-weighted sum of the blocks
`blockExtract k₀ (U g)`. -/
theorem blockExtract_lcuUnitary (PL PR : Matrix γ γ ℂ) (U : γ → Matrix (κ × ι) (κ × ι) ℂ)
    (g₀ : γ) (k₀ : κ) :
    blockExtract (g₀, k₀) (lcuUnitary PL PR U) =
      ∑ g : γ, (star (PL g g₀) * PR g g₀) • blockExtract k₀ (U g) := by
  ext i j
  simp only [blockExtract_apply, lcuUnitary, reindex_apply, submatrix_apply,
    Equiv.symm_symm, Equiv.prodAssoc_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, conjTranspose_apply,
    Matrix.one_apply, lcuSelect_apply]
  refine sum_congr rfl fun g _ => ?_
  rw [Finset.sum_eq_single k₀ (fun k _ hk => by simp [hk]) (fun h => absurd (mem_univ k₀) h),
    Finset.sum_eq_single j (fun r _ hr => by simp [hr]) (fun h => absurd (mem_univ j) h),
    Finset.sum_eq_single g (fun g' _ hg => by simp [hg]) (fun h => absurd (mem_univ g) h),
    Finset.sum_eq_single k₀ (fun k _ hk => by simp [hk.symm]) (fun h => absurd (mem_univ k₀) h),
    Finset.sum_eq_single i (fun r _ hr => by simp [hr.symm]) (fun h => absurd (mem_univ i) h)]
  simp
  ring

/-- **Linear combination of block-encoded matrices (LCU)** ([GilyenSuLowWiebe2019], Lemma 52,
p. 46): given a `(β, S, ε₁)`-state-preparation pair `(P_L, P_R)` for `y` and
`(α, κ, k₀, ε₂)`-block-encodings `U g` of `A g` for `g ∈ S` (with `U g = 1` outside `S`),
`lcuUnitary PL PR U` is an `(α * β, γ × κ, (g₀, k₀), α * ε₁ + β * ε₂)`-block-encoding of
`∑ g ∈ S, y g • A g`. (Note: Lemma 52 in [GilyenSuLowWiebe2019] prints `α ε₁ + α β ε₂` from an
extra `α` factor in its third triangle-inequality line; the sharp bound proved here is
`α ε₁ + β ε₂` for all `α ≥ 0`.) -/
theorem IsBlockEncoding.lcu {PL PR : Matrix γ γ ℂ} {g₀ : γ} {S : Finset γ} {y : γ → ℂ}
    {β ε₁ α ε₂ : ℝ} {k₀ : κ} {U : γ → Matrix (κ × ι) (κ × ι) ℂ} {A : γ → Matrix ι ι ℂ}
    (hPrep : IsStatePrepPair PL PR g₀ S y β ε₁)
    (hU : ∀ g ∈ S, IsBlockEncoding (U g) k₀ (A g) α ε₂)
    (hU_off : ∀ g, g ∉ S → U g = 1) (hα : 0 ≤ α) (hε₂ : 0 ≤ ε₂) :
    IsBlockEncoding (lcuUnitary PL PR U) (g₀, k₀) (∑ g ∈ S, y g • A g)
      (α * β) (α * ε₁ + β * ε₂) where
  unitary := lcuUnitary_mem_unitaryGroup hPrep.unitaryL hPrep.unitaryR fun g => by
    by_cases hg : g ∈ S
    · exact (hU g hg).unitary
    · rw [hU_off g hg]; simp
  scale_nonneg := mul_nonneg hα hPrep.scale_nonneg
  approx := by
    rw [blockExtract_lcuUnitary]
    have hsplit : ((α * β : ℝ) : ℂ) •
        ∑ g : γ, (star (PL g g₀) * PR g g₀) • blockExtract k₀ (U g) =
        ∑ g ∈ S, ((β : ℂ) * (star (PL g g₀) * PR g g₀)) •
          ((α : ℂ) • blockExtract k₀ (U g)) := by
      rw [smul_sum, ← Finset.sum_subset (Finset.subset_univ S)]
      · refine sum_congr rfl fun g _ => ?_
        rw [Complex.ofReal_mul, smul_smul, smul_smul]
        congr 1; ring
      · intro g _ hgS; rw [hPrep.off_support g hgS, zero_smul, smul_zero]
    rw [hsplit, ← Finset.sum_sub_distrib]
    have hdecomp : ∑ g ∈ S, (y g • A g -
        ((β : ℂ) * (star (PL g g₀) * PR g g₀)) • ((α : ℂ) • blockExtract k₀ (U g))) =
        ∑ g ∈ S, (y g - (β : ℂ) * (star (PL g g₀) * PR g g₀)) • ((α : ℂ) • blockExtract k₀ (U g)) +
        ∑ g ∈ S, y g • (A g - (α : ℂ) • blockExtract k₀ (U g)) := by
      rw [← Finset.sum_add_distrib]
      refine sum_congr rfl fun g _ => ?_
      rw [sub_smul, smul_sub]; abel
    rw [hdecomp]
    have h1 : ‖∑ g ∈ S, (y g - (β : ℂ) * (star (PL g g₀) * PR g g₀)) •
        ((α : ℂ) • blockExtract k₀ (U g))‖ ≤ α * ε₁ := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ g ∈ S, ‖(y g - (β : ℂ) * (star (PL g g₀) * PR g g₀)) •
            ((α : ℂ) • blockExtract k₀ (U g))‖
          ≤ ∑ g ∈ S, ‖(β : ℂ) * (star (PL g g₀) * PR g g₀) - y g‖ * α := by
            refine sum_le_sum fun g hg => ?_
            rw [norm_smul, norm_sub_rev, norm_smul, Complex.norm_real, Real.norm_of_nonneg hα]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            exact mul_le_of_le_one_right hα (norm_blockExtract_le_one (hU g hg).unitary k₀)
        _ = α * ∑ g ∈ S, ‖(β : ℂ) * (star (PL g g₀) * PR g g₀) - y g‖ := by
            rw [Finset.mul_sum]; exact sum_congr rfl fun g _ => mul_comm _ _
        _ ≤ α * ε₁ := mul_le_mul_of_nonneg_left hPrep.approx hα
    have h2 : ‖∑ g ∈ S, y g • (A g - (α : ℂ) • blockExtract k₀ (U g))‖ ≤ β * ε₂ := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ g ∈ S, ‖y g • (A g - (α : ℂ) • blockExtract k₀ (U g))‖
          ≤ ∑ g ∈ S, ‖y g‖ * ε₂ := by
            refine sum_le_sum fun g hg => ?_
            rw [norm_smul]
            exact mul_le_mul_of_nonneg_left (hU g hg).approx (norm_nonneg _)
        _ = (∑ g ∈ S, ‖y g‖) * ε₂ := (Finset.sum_mul _ _ _).symm
        _ ≤ β * ε₂ := mul_le_mul_of_nonneg_right hPrep.l1_le hε₂
    exact (norm_add_le _ _).trans (add_le_add h1 h2)

end LCU

/-! ### Products of Block-Encoded Matrices and Block-Encoded Unitaries -/

section Product

variable {κ₁ κ₂ κ ι : Type*} [Fintype κ₁] [Fintype κ₂] [Fintype κ] [Fintype ι]
  [DecidableEq κ₁] [DecidableEq κ₂] [DecidableEq κ] [DecidableEq ι]

/-- Product unitary `(I_{κ₂} ⊗ U) (I_{κ₁} ⊗ V)` on `(κ₁ × κ₂) × ι` for independent-ancilla
multiplication of block-encoded matrices ([GilyenSuLowWiebe2019], Lemma 53, p. 47). -/
@[expose] def prodBlockUnitary (U : Matrix (κ₁ × ι) (κ₁ × ι) ℂ)
    (V : Matrix (κ₂ × ι) (κ₂ × ι) ℂ) : Matrix ((κ₁ × κ₂) × ι) ((κ₁ × κ₂) × ι) ℂ :=
  let e : (κ₂ × (κ₁ × ι)) ≃ (κ₁ × (κ₂ × ι)) :=
    { toFun := fun ⟨k₂, k₁, i⟩ => (k₁, (k₂, i))
      invFun := fun ⟨k₁, k₂, i⟩ => (k₂, (k₁, i))
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  (((1 : Matrix κ₂ κ₂ ℂ) ⊗ₖ U).reindex e e * ((1 : Matrix κ₁ κ₁ ℂ) ⊗ₖ V)).reindex
    (Equiv.prodAssoc κ₁ κ₂ ι).symm (Equiv.prodAssoc κ₁ κ₂ ι).symm

/-- `prodBlockUnitary U V` is unitary when `U` and `V` are unitary. -/
theorem prodBlockUnitary_mem_unitaryGroup {U : Matrix (κ₁ × ι) (κ₁ × ι) ℂ}
    {V : Matrix (κ₂ × ι) (κ₂ × ι) ℂ} (hU : U ∈ unitaryGroup (κ₁ × ι) ℂ)
    (hV : V ∈ unitaryGroup (κ₂ × ι) ℂ) :
    prodBlockUnitary U V ∈ unitaryGroup ((κ₁ × κ₂) × ι) ℂ := by
  have h1Ur : ((1 : Matrix κ₂ κ₂ ℂ) ⊗ₖ U).reindex
      ({ toFun := fun ⟨k₂, k₁, i⟩ => (k₁, (k₂, i))
         invFun := fun ⟨k₁, k₂, i⟩ => (k₂, (k₁, i))
         left_inv := fun ⟨_, _, _⟩ => rfl, right_inv := fun ⟨_, _, _⟩ => rfl } :
        (κ₂ × (κ₁ × ι)) ≃ (κ₁ × (κ₂ × ι)))
      ({ toFun := fun ⟨k₂, k₁, i⟩ => (k₁, (k₂, i))
         invFun := fun ⟨k₁, k₂, i⟩ => (k₂, (k₁, i))
         left_inv := fun ⟨_, _, _⟩ => rfl, right_inv := fun ⟨_, _, _⟩ => rfl } :
        (κ₂ × (κ₁ × ι)) ≃ (κ₁ × (κ₂ × ι))) ∈
      unitaryGroup (κ₁ × (κ₂ × ι)) ℂ :=
    submatrix_equiv_mem_unitary.mpr (kronecker_mem_unitary (by simp) hU)
  have h1V : (1 : Matrix κ₁ κ₁ ℂ) ⊗ₖ V ∈ unitaryGroup (κ₁ × (κ₂ × ι)) ℂ :=
    kronecker_mem_unitary (by simp) hV
  exact submatrix_equiv_mem_unitary.mpr (Submonoid.mul_mem _ h1Ur h1V)

omit [DecidableEq ι] in
/-- Top-left block extraction of `prodBlockUnitary U V` equals
`blockExtract k₁ U * blockExtract k₂ V`. -/
theorem blockExtract_prodBlockUnitary (U : Matrix (κ₁ × ι) (κ₁ × ι) ℂ)
    (V : Matrix (κ₂ × ι) (κ₂ × ι) ℂ) (k₁ : κ₁) (k₂ : κ₂) :
    blockExtract (k₁, k₂) (prodBlockUnitary U V) =
      blockExtract k₁ U * blockExtract k₂ V := by
  ext i j
  simp only [blockExtract_apply, prodBlockUnitary, reindex_apply, submatrix_apply,
    Equiv.symm_symm, Equiv.prodAssoc_apply, Equiv.coe_fn_symm_mk,
    Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single k₁ _ (fun ha => absurd (mem_univ k₁) ha)]
  · rw [Finset.sum_eq_single k₂ _ (fun hb => absurd (mem_univ k₂) hb)]
    · exact sum_congr rfl fun r _ => by simp
    · intro b _ hb; simp [hb.symm]
  · intro a _ ha; simp [ha]

private lemma prod_approx_le {A A' B B' : Matrix ι ι ℂ} {α δ ε normB : ℝ}
    (hα : 0 ≤ α) (hδ : 0 ≤ δ) (hA' : ‖A'‖ ≤ α) (hB : ‖B‖ ≤ normB)
    (hAA' : ‖A - A'‖ ≤ δ) (hBB' : ‖B - B'‖ ≤ ε) :
    ‖A * B - A' * B'‖ ≤ α * ε + normB * δ := by
  have hsplit : A * B - A' * B' = (A - A') * B + A' * (B - B') := by noncomm_ring
  rw [hsplit]
  calc ‖(A - A') * B + A' * (B - B')‖
      ≤ ‖(A - A') * B‖ + ‖A' * (B - B')‖ := norm_add_le _ _
    _ ≤ ‖A - A'‖ * ‖B‖ + ‖A'‖ * ‖B - B'‖ := add_le_add (l2_opNorm_mul _ _) (l2_opNorm_mul _ _)
    _ ≤ δ * normB + α * ε := add_le_add
        (mul_le_mul hAA' hB (norm_nonneg _) hδ)
        (mul_le_mul hA' hBB' (norm_nonneg _) hα)
    _ = α * ε + normB * δ := by ring

private lemma prod_blockEncoding_approx_le {U : Matrix (κ₁ × ι) (κ₁ × ι) ℂ}
    {V : Matrix (κ₂ × ι) (κ₂ × ι) ℂ} {k₁ : κ₁} {k₂ : κ₂} {A B : Matrix ι ι ℂ}
    {α β δ ε normB : ℝ} (hU : IsBlockEncoding U k₁ A α δ) (hV : IsBlockEncoding V k₂ B β ε)
    (hB : ‖B‖ ≤ normB) :
    ‖A * B - ((α * β : ℝ) : ℂ) • blockExtract (k₁, k₂) (prodBlockUnitary U V)‖ ≤
      α * ε + normB * δ := by
  rw [blockExtract_prodBlockUnitary,
    show ((α * β : ℝ) : ℂ) • (blockExtract k₁ U * blockExtract k₂ V) =
      ((α : ℂ) • blockExtract k₁ U) * ((β : ℂ) • blockExtract k₂ V) by
      simp only [smul_mul_smul_comm, Complex.ofReal_mul]]
  have hA' : ‖(α : ℂ) • blockExtract k₁ U‖ ≤ α := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hU.scale_nonneg]
    exact mul_le_of_le_one_right hU.scale_nonneg (norm_blockExtract_le_one hU.unitary k₁)
  exact prod_approx_le hU.scale_nonneg hU.err_nonneg hA' hB hU.approx hV.approx

/-- **Product of block-encoded matrices** ([GilyenSuLowWiebe2019], Lemma 53, p. 47): if `U` is an
`(α, κ₁, k₁, δ)`-block-encoding of `A` and `V` is a `(β, κ₂, k₂, ε)`-block-encoding of `B`,
then `prodBlockUnitary U V` is an `(α * β, κ₁ × κ₂, (k₁, k₂), α * ε + β * δ + δ * ε)`-
block-encoding of `A * B`. (The `δ * ε` term arises from `‖B‖ ≤ β + ε`; see
`IsBlockEncoding.prod_of_norm_le_right` for the `α * ε + β * δ` bound when `‖B‖ ≤ β`.) -/
theorem IsBlockEncoding.prod {U : Matrix (κ₁ × ι) (κ₁ × ι) ℂ} {V : Matrix (κ₂ × ι) (κ₂ × ι) ℂ}
    {k₁ : κ₁} {k₂ : κ₂} {A B : Matrix ι ι ℂ} {α β δ ε : ℝ}
    (hU : IsBlockEncoding U k₁ A α δ) (hV : IsBlockEncoding V k₂ B β ε) :
    IsBlockEncoding (prodBlockUnitary U V) (k₁, k₂) (A * B)
      (α * β) (α * ε + β * δ + δ * ε) where
  unitary := prodBlockUnitary_mem_unitaryGroup hU.unitary hV.unitary
  scale_nonneg := mul_nonneg hU.scale_nonneg hV.scale_nonneg
  approx := (prod_blockEncoding_approx_le hU hV hV.norm_le).trans_eq (by ring)

/-- Sharp Lemma 53 product bound ([GilyenSuLowWiebe2019], Lemma 53, p. 47) when `‖B‖ ≤ β`
(for example when `V` is an exact block-encoding or `B` is already subnormalized by `β`):
error is `α * ε + β * δ`. -/
theorem IsBlockEncoding.prod_of_norm_le_right {U : Matrix (κ₁ × ι) (κ₁ × ι) ℂ}
    {V : Matrix (κ₂ × ι) (κ₂ × ι) ℂ} {k₁ : κ₁} {k₂ : κ₂} {A B : Matrix ι ι ℂ} {α β δ ε : ℝ}
    (hU : IsBlockEncoding U k₁ A α δ) (hV : IsBlockEncoding V k₂ B β ε) (hB : ‖B‖ ≤ β) :
    IsBlockEncoding (prodBlockUnitary U V) (k₁, k₂) (A * B) (α * β) (α * ε + β * δ) where
  unitary := prodBlockUnitary_mem_unitaryGroup hU.unitary hV.unitary
  scale_nonneg := mul_nonneg hU.scale_nonneg hV.scale_nonneg
  approx := prod_blockEncoding_approx_le hU hV hB

private lemma l2_opNorm_one_sub_ancillaProj_mul_ket_le {U : Matrix (κ × ι) (κ × ι) ℂ}
    (hU : U ∈ unitaryGroup (κ × ι) ℂ) (k₀ : κ) {A : Matrix ι ι ℂ}
    (hA : A ∈ unitaryGroup ι ℂ) {ε : ℝ} (happrox : ‖A - blockExtract k₀ U‖ ≤ ε) :
    ‖(1 - ancillaProj k₀) * U * ancillaKet k₀‖ ≤ Real.sqrt (2 * ε) := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans happrox
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun ψ => ?_
  let Kclm :=
    (toEuclideanLin (𝕜 := ℂ)).trans LinearMap.toContinuousLinearMap (ancillaKet k₀ (ι := ι))
  let u : EuclideanSpace ℂ (κ × ι) := toEuclideanCLM (𝕜 := ℂ) U (Kclm ψ)
  let P : EuclideanSpace ℂ (κ × ι) →L[ℂ] EuclideanSpace ℂ (κ × ι) :=
    toEuclideanCLM (𝕜 := ℂ) (ancillaProj k₀ (ι := ι))
  have hPu : P u = Kclm (toEuclideanCLM (𝕜 := ℂ) (blockExtract k₀ U) ψ) := by
    apply WithLp.ofLp_injective 2
    change ancillaProj k₀ *ᵥ (U *ᵥ (ancillaKet k₀ *ᵥ ψ.ofLp)) =
      ancillaKet k₀ *ᵥ (blockExtract k₀ U *ᵥ ψ.ofLp)
    rw [← ancillaKet_mul_conjTranspose, mulVec_mulVec, mulVec_mulVec,
      Matrix.mul_assoc (ancillaKet k₀ (ι := ι)),
      Matrix.mul_assoc (ancillaKet k₀ (ι := ι)) ((ancillaKet k₀ (ι := ι))ᴴ * U),
      ← blockExtract_eq_conjTranspose_mul, ← mulVec_mulVec]
  have horth : inner ℂ (P u) (u - P u) = 0 := by
    have hP_herm : ContinuousLinearMap.adjoint P = P :=
      ContinuousLinearMap.isSelfAdjoint_iff'.mp <|
        ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr <|
          Matrix.isSymmetric_toEuclideanLin_iff.mpr (ancillaProj_isHermitian k₀)
    have hPP : P (P u) = P u := by
      change (toEuclideanCLM (𝕜 := ℂ) (ancillaProj k₀ (ι := ι)) *
        toEuclideanCLM (𝕜 := ℂ) (ancillaProj k₀ (ι := ι))) u = P u
      rw [← map_mul, ancillaProj_mul_self]
    rw [← ContinuousLinearMap.adjoint_inner_right, hP_herm, map_sub, hPP, sub_self,
      inner_zero_right]
  have hpyth : ‖u - P u‖ ^ 2 = ‖ψ‖ ^ 2 - ‖toEuclideanCLM (𝕜 := ℂ) (blockExtract k₀ U) ψ‖ ^ 2 := by
    have hadd := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (P u) (u - P u) horth
    rw [add_sub_cancel, show ‖u‖ = ‖ψ‖ from
        (mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U).mp hU _ |>.trans
          (norm_ancillaKet_mulVec k₀ ψ),
      show ‖P u‖ = ‖toEuclideanCLM (𝕜 := ℂ) (blockExtract k₀ U) ψ‖ from by
        rw [hPu, norm_ancillaKet_mulVec]] at hadd
    linarith
  have hLHS : ‖((toEuclideanLin (𝕜 := ℂ)).trans LinearMap.toContinuousLinearMap
      ((1 - ancillaProj k₀) * U * ancillaKet k₀)) ψ‖ = ‖u - P u‖ := by
    refine congrArg norm (WithLp.ofLp_injective 2 ?_)
    simp only [u, P, Kclm, LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap',
      toLpLin_apply, toEuclideanCLM_toLp, WithLp.ofLp_sub]
    rw [Matrix.mul_assoc (1 - ancillaProj k₀), Matrix.sub_mul, Matrix.one_mul,
      sub_mulVec, mulVec_mulVec, mulVec_mulVec]
  rw [hLHS, ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
    mul_pow, Real.sq_sqrt (by positivity), hpyth]
  by_cases hε1 : ε ≤ 1
  · have hdiff := ((toEuclideanCLM (𝕜 := ℂ) (A - blockExtract k₀ U)).le_opNorm ψ).trans
      (mul_le_mul_of_nonneg_right happrox (norm_nonneg ψ))
    rw [map_sub] at hdiff
    change ‖toEuclideanCLM (𝕜 := ℂ) A ψ - toEuclideanCLM (𝕜 := ℂ) (blockExtract k₀ U) ψ‖ ≤
      ε * ‖ψ‖ at hdiff
    have hlow : (1 - ε) * ‖ψ‖ ≤ ‖toEuclideanCLM (𝕜 := ℂ) (blockExtract k₀ U) ψ‖ := by
      have htri := norm_sub_norm_le (toEuclideanCLM (𝕜 := ℂ) A ψ)
        (toEuclideanCLM (𝕜 := ℂ) (blockExtract k₀ U) ψ)
      rw [(mem_unitaryGroup_iff_forall_norm_toEuclideanCLM A).mp hA ψ] at htri
      linarith
    have hsq_low := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hε1) (norm_nonneg ψ)) hlow 2
    nlinarith [sq_nonneg ε, sq_nonneg ‖ψ‖]
  · nlinarith [sq_nonneg ‖ψ‖, sq_nonneg ‖toEuclideanCLM (𝕜 := ℂ) (blockExtract k₀ U) ψ‖]

/-- **Product of two block-encoded unitaries reusing ancilla qubits** ([GilyenSuLowWiebe2019],
Lemma 54, p. 47): if `U` is a `(1, κ, k₀, δ)`-block-encoding of a unitary `A` and `V` is a
`(1, κ, k₀, ε)`-block-encoding of a unitary `B` sharing the same ancilla register `(κ, k₀)`,
then `U * V` is a `(1, κ, k₀, δ + ε + 2 * Real.sqrt (δ * ε))`-block-encoding of `A * B`. -/
theorem IsBlockEncoding.prod_unitary_reuse {U V : Matrix (κ × ι) (κ × ι) ℂ} {k₀ : κ}
    {A B : Matrix ι ι ℂ} {δ ε : ℝ} (hA : A ∈ unitaryGroup ι ℂ) (hB : B ∈ unitaryGroup ι ℂ)
    (hU : IsBlockEncoding U k₀ A 1 δ) (hV : IsBlockEncoding V k₀ B 1 ε) :
    IsBlockEncoding (U * V) k₀ (A * B) 1 (δ + ε + 2 * Real.sqrt (δ * ε)) where
  unitary := Submonoid.mul_mem _ hU.unitary hV.unitary
  scale_nonneg := zero_le_one
  approx := by
    have hU' : ‖A - blockExtract k₀ U‖ ≤ δ := by simpa using hU.approx
    have hV' : ‖B - blockExtract k₀ V‖ ≤ ε := by simpa using hV.approx
    let X : Matrix (κ × ι) ι ℂ := (1 - ancillaProj k₀) * Uᴴ * ancillaKet k₀
    let Y : Matrix (κ × ι) ι ℂ := (1 - ancillaProj k₀) * V * ancillaKet k₀
    have hblk : blockExtract k₀ (U * V) = blockExtract k₀ U * blockExtract k₀ V + Xᴴ * Y := by
      let K : Matrix (κ × ι) ι ℂ := ancillaKet k₀ (ι := ι)
      let P : Matrix (κ × ι) (κ × ι) ℂ := ancillaProj k₀
      have hP2 : (1 - P) * (1 - P) = 1 - P := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
          ancillaProj_mul_self, sub_self, sub_zero, P]
      have hUV : U * V = U * P * V + U * (1 - P) * V := by
        calc U * V = U * (P + (1 - P)) * V := by rw [add_sub_cancel, Matrix.mul_one]
          _ = U * P * V + U * (1 - P) * V := by noncomm_ring
      rw [blockExtract_eq_conjTranspose_mul, blockExtract_eq_conjTranspose_mul,
        blockExtract_eq_conjTranspose_mul]
      change Kᴴ * (U * V) * K = (Kᴴ * U * K) * (Kᴴ * V * K) + Xᴴ * Y
      rw [hUV, Matrix.mul_add, Matrix.add_mul]
      congr 1
      · dsimp only [P, K]; rw [← ancillaKet_mul_conjTranspose k₀]; simp only [Matrix.mul_assoc]
      · calc Kᴴ * (U * (1 - P) * V) * K
            = (Kᴴ * U * (1 - P)) * ((1 - P) * V * K) := by
              simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (1 - P) (1 - P), hP2]
          _ = Xᴴ * Y := by
              dsimp only [X, Y, K, P]
              rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
                ((isHermitian_one).sub (ancillaProj_isHermitian k₀)).eq]
              simp only [Matrix.mul_assoc]
    have hmain : ‖A * B - blockExtract k₀ U * blockExtract k₀ V‖ ≤ δ + ε := by
      simpa [add_comm] using prod_approx_le zero_le_one hU.err_nonneg
        (norm_blockExtract_le_one hU.unitary k₀)
        (l2_opNorm_le_one_of_mem_unitaryGroup hB) hU' hV'
    have hUH : Uᴴ ∈ unitaryGroup (κ × ι) ℂ := by
      rw [← star_eq_conjTranspose]; exact Unitary.star_mem hU.unitary
    have hAH : Aᴴ ∈ unitaryGroup ι ℂ := by
      rw [← star_eq_conjTranspose]; exact Unitary.star_mem hA
    have hU'H : ‖Aᴴ - blockExtract k₀ Uᴴ‖ ≤ δ := by
      rwa [blockExtract_conjTranspose, ← conjTranspose_sub, l2_opNorm_conjTranspose]
    have hX := l2_opNorm_one_sub_ancillaProj_mul_ket_le hUH k₀ hAH hU'H
    have hY := l2_opNorm_one_sub_ancillaProj_mul_ket_le hV.unitary k₀ hB hV'
    have hXY : ‖Xᴴ * Y‖ ≤ 2 * Real.sqrt (δ * ε) := by
      calc ‖Xᴴ * Y‖ ≤ ‖X‖ * ‖Y‖ := (l2_opNorm_mul _ _).trans_eq (by rw [l2_opNorm_conjTranspose])
        _ ≤ Real.sqrt (2 * δ) * Real.sqrt (2 * ε) :=
            mul_le_mul hX hY (norm_nonneg _) (Real.sqrt_nonneg _)
        _ = 2 * Real.sqrt (δ * ε) := by
            rw [← Real.sqrt_mul (by linarith [hU.err_nonneg]),
              show (2 * δ) * (2 * ε) = 2 ^ 2 * (δ * ε) by ring,
              Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
    simp only [Complex.ofReal_one, one_smul]
    rw [hblk, ← sub_sub]
    exact (norm_sub_le _ _).trans (add_le_add hmain hXY)

end Product

/-! ### Halmos Unitary Dilation and Chebyshev-Walk Reflection Block-Encoding -/

section ChebyshevWalk

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma scaledMat_norm_le_one {A : Matrix ι ι ℂ} {α : ℝ} (hA : ‖A‖ ≤ α) :
    ‖((α⁻¹ : ℝ) : ℂ) • A‖ ≤ 1 := by
  have hα : 0 ≤ α := (norm_nonneg A).trans hA
  by_cases h0 : α = 0
  · simp [h0]
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hα),
      inv_mul_le_one₀ (lt_of_le_of_ne hα (Ne.symm h0))]
    exact hA

private lemma conjTranspose_mul_self_le_one_of_l2_opNorm_le_one {A : Matrix ι ι ℂ}
    (hA : ‖A‖ ≤ 1) : Aᴴ * A ≤ 1 := by
  have hnn : (0 : Matrix ι ι ℂ) ≤ Aᴴ * A :=
    Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self A)
  refine (CStarAlgebra.norm_le_one_iff_of_nonneg (Aᴴ * A) hnn).mp ?_
  rw [Matrix.l2_opNorm_conjTranspose_mul_self]
  nlinarith [norm_nonneg A]

/-- **Halmos unitary dilation** of `A / α` on `Bool × ι`, built from
`Cslib.ForMathlib.Matrix.fromBlocks_dilation_unitary` and reindexed via `Equiv.boolProdEquivSum`. -/
noncomputable def halmosUnitary (A : Matrix ι ι ℂ) (α : ℝ) : Matrix (Bool × ι) (Bool × ι) ℂ :=
  let A' : Matrix ι ι ℂ := ((α⁻¹ : ℝ) : ℂ) • A
  (fromBlocks A' (CFC.sqrt (1 - A' * A'ᴴ)) (CFC.sqrt (1 - A'ᴴ * A')) (-A'ᴴ)).reindex
    (Equiv.boolProdEquivSum ι).symm (Equiv.boolProdEquivSum ι).symm

/-- `halmosUnitary A α` is unitary whenever `‖A‖ ≤ α`. -/
theorem halmosUnitary_mem_unitaryGroup {A : Matrix ι ι ℂ} {α : ℝ} (hA : ‖A‖ ≤ α) :
    halmosUnitary A α ∈ unitaryGroup (Bool × ι) ℂ := by
  let A' : Matrix ι ι ℂ := ((α⁻¹ : ℝ) : ℂ) • A
  have hU := Cslib.ForMathlib.Matrix.fromBlocks_dilation_unitary
    (conjTranspose_mul_self_le_one_of_l2_opNorm_le_one (scaledMat_norm_le_one hA))
  exact submatrix_equiv_mem_unitary.mpr (mem_unitaryGroup_iff.mpr hU.2)

private lemma blockExtract_halmosUnitary_scaledMat (A : Matrix ι ι ℂ) (α : ℝ) :
    blockExtract false (halmosUnitary A α) = ((α⁻¹ : ℝ) : ℂ) • A := by
  ext i j
  simp [blockExtract_apply, halmosUnitary, Equiv.boolProdEquivSum]

/-- Exact top-left block of `halmosUnitary A α` equals `(Complex.ofReal α⁻¹) • A`. -/
@[simp]
theorem blockExtract_halmosUnitary_of_ne_zero (A : Matrix ι ι ℂ) {α : ℝ} (_hα : α ≠ 0) :
    blockExtract false (halmosUnitary A α) = (Complex.ofReal α⁻¹) • A :=
  blockExtract_halmosUnitary_scaledMat A α

/-- `halmosUnitary A α` is an exact `(α, Bool, false, 0)`-block-encoding of `A` whenever
`‖A‖ ≤ α`. -/
theorem halmosUnitary_isBlockEncoding {A : Matrix ι ι ℂ} {α : ℝ} (hA : ‖A‖ ≤ α) :
    IsBlockEncoding (halmosUnitary A α) false A α 0 where
  unitary := halmosUnitary_mem_unitaryGroup hA
  scale_nonneg := (norm_nonneg A).trans hA
  approx := by
    rw [blockExtract_halmosUnitary_scaledMat]
    by_cases h0 : α = 0
    · subst h0
      have hAz : A = 0 := norm_le_zero_iff.mp hA
      simp [hAz]
    · rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ h0, Complex.ofReal_one, one_smul,
        sub_self, norm_zero]

/-- `halmosUnitary A α` is Hermitian when `A` is Hermitian. -/
theorem halmosUnitary_isHermitian {A : Matrix ι ι ℂ} (hHerm : A.IsHermitian) (α : ℝ) :
    (halmosUnitary A α).IsHermitian := by
  let A' : Matrix ι ι ℂ := ((α⁻¹ : ℝ) : ℂ) • A
  have hA' : A'.IsHermitian := by
    change (((α⁻¹ : ℝ) : ℂ) • A)ᴴ = ((α⁻¹ : ℝ) : ℂ) • A
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hHerm.eq]
  have hXh : (CFC.sqrt (1 - A' * A')).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have hblk :
      (fromBlocks A' (CFC.sqrt (1 - A' * A'ᴴ)) (CFC.sqrt (1 - A'ᴴ * A')) (-A'ᴴ)).IsHermitian := by
    change (fromBlocks _ _ _ _)ᴴ = _
    rw [fromBlocks_conjTranspose, conjTranspose_neg, conjTranspose_conjTranspose, hA'.eq, hXh.eq]
  exact hblk.submatrix ⇑(Equiv.boolProdEquivSum ι)

/-- `halmosUnitary A α` squares to `1` when `A` is Hermitian and `‖A‖ ≤ α`. -/
theorem halmosUnitary_mul_self {A : Matrix ι ι ℂ} (hHerm : A.IsHermitian) {α : ℝ} (hA : ‖A‖ ≤ α) :
    halmosUnitary A α * halmosUnitary A α = 1 := by
  have hU := halmosUnitary_mem_unitaryGroup hA
  have hH := halmosUnitary_isHermitian hHerm α
  conv_lhs => lhs; rw [← hH.eq]
  exact (mem_unitaryGroup_iff').mp hU

/-- **Chebyshev walk operator** associated with a bounded Hermitian matrix `A`:
`W = (pauliZ ⊗ₖ 1) * halmosUnitary A α`. -/
@[expose] noncomputable def chebyshevWalk (A : Matrix ι ι ℂ) (α : ℝ) :
    Matrix (Bool × ι) (Bool × ι) ℂ :=
  (Cslib.Quantum.pauliZ ⊗ₖ (1 : Matrix ι ι ℂ)) * halmosUnitary A α

/-- `chebyshevWalk A α` is unitary whenever `‖A‖ ≤ α`. -/
theorem chebyshevWalk_mem_unitaryGroup {A : Matrix ι ι ℂ} {α : ℝ} (hA : ‖A‖ ≤ α) :
    chebyshevWalk A α ∈ unitaryGroup (Bool × ι) ℂ :=
  Submonoid.mul_mem _
    (kronecker_mem_unitary Cslib.Quantum.pauliZ_mem_unitaryGroup (by simp))
    (halmosUnitary_mem_unitaryGroup hA)

private lemma chebyshevWalk_pow_reindex {A : Matrix ι ι ℂ} (hHerm : A.IsHermitian) {α : ℝ}
    (hA : ‖A‖ ≤ α) (d : ℕ) :
    let A' : Matrix ι ι ℂ := (Complex.ofReal α⁻¹) • A
    let B : Matrix ι ι ℂ := CFC.sqrt (1 - A' * A')
    ((chebyshevWalk A α) ^ d).reindex (Equiv.boolProdEquivSum ι) (Equiv.boolProdEquivSum ι) =
      fromBlocks (Polynomial.aeval A' (Polynomial.Chebyshev.T ℂ d))
        (Polynomial.aeval A' (Polynomial.Chebyshev.U ℂ (d - 1)) * B)
        (-(Polynomial.aeval A' (Polynomial.Chebyshev.U ℂ (d - 1)) * B))
        (Polynomial.aeval A' (Polynomial.Chebyshev.T ℂ d)) := by
  intro A' B
  have hA'_herm : A'.IsHermitian := by
    change ((Complex.ofReal α⁻¹) • A)ᴴ = _
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hHerm.eq]
  have hle : A' * A' ≤ 1 := by
    have hle' := conjTranspose_mul_self_le_one_of_l2_opNorm_le_one (scaledMat_norm_le_one hA)
    change A'ᴴ * A' ≤ 1 at hle'
    rwa [hA'_herm.eq] at hle'
  have hcomm : A' * B = B * A' := by
    rw [show B = CFC.sqrt (1 - A' * A') from rfl, CFC.sqrt_eq_cfc]
    exact (Commute.cfc_nnreal
      ((Commute.one_left A').sub_left ((Commute.refl A').mul_left (Commute.refl A')))
      NNReal.sqrt).symm.eq
  have hB2 : B * B = 1 - A' * A' := CFC.sqrt_mul_sqrt_self (1 - A' * A') (sub_nonneg.mpr hle)
  have hstep : reindexAlgEquiv ℂ ℂ (Equiv.boolProdEquivSum ι) (chebyshevWalk A α) =
      fromBlocks A' B (-B) A' := by
    have hZ : reindexAlgEquiv ℂ ℂ (Equiv.boolProdEquivSum ι)
        (Cslib.Quantum.pauliZ ⊗ₖ (1 : Matrix ι ι ℂ)) =
        fromBlocks (1 : Matrix ι ι ℂ) 0 0 (-1) := by
      ext (i | i) (j | j) <;> simp [Cslib.Quantum.pauliZ_apply]
    have hR : reindexAlgEquiv ℂ ℂ (Equiv.boolProdEquivSum ι) (halmosUnitary A α) =
        fromBlocks A' B B (-A') := by
      change (halmosUnitary A α).reindex (Equiv.boolProdEquivSum ι) (Equiv.boolProdEquivSum ι) = _
      simp only [halmosUnitary, reindex_apply, submatrix_submatrix, Equiv.symm_comp_self,
        submatrix_id_id]
      change fromBlocks A' (CFC.sqrt (1 - A' * A'ᴴ)) (CFC.sqrt (1 - A'ᴴ * A')) (-A'ᴴ) = _
      rw [hA'_herm.eq]
    rw [chebyshevWalk, map_mul, hZ, hR]
    simp [fromBlocks_multiply]
  change reindexAlgEquiv ℂ ℂ (Equiv.boolProdEquivSum ι) ((chebyshevWalk A α) ^ d) = _
  rw [map_pow, hstep]
  induction d with
  | zero => simp [Polynomial.Chebyshev.T_zero, Polynomial.Chebyshev.U_neg_one]
  | succ d ih =>
      rw [pow_succ, ih, fromBlocks_multiply]
      have hT := congrArg (Polynomial.aeval A') (show Polynomial.Chebyshev.T ℂ ((d + 1 : ℕ) : ℤ) =
          Polynomial.Chebyshev.T ℂ d * Polynomial.X -
            Polynomial.Chebyshev.U ℂ ((d : ℤ) - 1) * (1 - Polynomial.X ^ 2) by
        have hrec := Polynomial.Chebyshev.T_eq_X_mul_T_sub_pol_U ℂ ((d : ℤ) - 1)
        rw [show ((d : ℤ) - 1 + 2 : ℤ) = ((d + 1 : ℕ) : ℤ) by omega,
          show ((d : ℤ) - 1 + 1 : ℤ) = (d : ℤ) by omega] at hrec; rw [hrec]; ring)
      simp only [map_sub, map_mul, map_one, Polynomial.aeval_X, sq, ← hB2] at hT
      have hU := congrArg (fun p => Polynomial.aeval A' p * B)
        (show Polynomial.Chebyshev.U ℂ (((d + 1 : ℕ) : ℤ) - 1) =
          Polynomial.Chebyshev.T ℂ d + Polynomial.Chebyshev.U ℂ ((d : ℤ) - 1) * Polynomial.X by
        have hrec := Polynomial.Chebyshev.U_eq_X_mul_U_add_T ℂ ((d : ℤ) - 1)
        rw [show ((d : ℤ) - 1 + 1 : ℤ) = (d : ℤ) by omega] at hrec
        rw [show (((d + 1 : ℕ) : ℤ) - 1 : ℤ) = (d : ℤ) by omega, hrec]; ring)
      simp only [map_add, map_mul, Polynomial.aeval_X, add_mul, Matrix.mul_assoc, hcomm] at hU
      congr 1 <;> [rw [hT]; rw [hU]; rw [hU]; rw [hT]] <;> noncomm_ring

/-- **Chebyshev-walk power block-encoding**: for a Hermitian matrix `A` with `‖A‖ ≤ α` (`0 < α`)
and every `d : ℕ`, the `d`-th power `(chebyshevWalk A α) ^ d` is an exact `(1, Bool, false, 0)`-
block-encoding of `Polynomial.aeval (Complex.ofReal α⁻¹ • A) (Polynomial.Chebyshev.T ℂ d)`. -/
theorem chebyshevWalk_pow_blockExtract {A : Matrix ι ι ℂ} (hHerm : A.IsHermitian) {α : ℝ}
    (_hα : 0 < α) (hA : ‖A‖ ≤ α) (d : ℕ) :
    IsBlockEncoding (chebyshevWalk A α ^ d) false
      (Polynomial.aeval (Complex.ofReal α⁻¹ • A) (Polynomial.Chebyshev.T ℂ d)) 1 0 where
  unitary := Submonoid.pow_mem _ (chebyshevWalk_mem_unitaryGroup hA) d
  scale_nonneg := zero_le_one
  approx := by
    have hblk : blockExtract false (chebyshevWalk A α ^ d) =
        Polynomial.aeval (Complex.ofReal α⁻¹ • A) (Polynomial.Chebyshev.T ℂ d) := by
      ext i j
      have hij := congrFun (congrFun (chebyshevWalk_pow_reindex hHerm hA d)
        (Sum.inl i)) (Sum.inl j)
      simpa [blockExtract_apply, reindex_apply, submatrix_apply, Equiv.boolProdEquivSum] using hij
    simp [hblk]

/-- Operator-norm bound for Chebyshev matrix polynomials via the Chebyshev-walk block-encoding:
for every Hermitian contraction `A : Matrix ι ι ℂ` (`‖A‖ ≤ 1`) and every `d : ℕ`,
`‖Polynomial.aeval A (Polynomial.Chebyshev.T ℂ d)‖ ≤ 1`. -/
theorem l2_opNorm_aeval_chebyshevT_le_one {A : Matrix ι ι ℂ} (hHerm : A.IsHermitian)
    (hA : ‖A‖ ≤ 1) (d : ℕ) :
    ‖Polynomial.aeval A (Polynomial.Chebyshev.T ℂ d)‖ ≤ 1 := by
  have hbe := chebyshevWalk_pow_blockExtract hHerm zero_lt_one hA d
  simpa only [inv_one, Complex.ofReal_one, one_smul, add_zero] using hbe.norm_le

end ChebyshevWalk

end Cslib.Quantum.QSVT
