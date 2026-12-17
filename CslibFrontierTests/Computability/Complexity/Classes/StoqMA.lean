/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Foundations.Quantum.PerturbationProjection
public import CslibFrontier.Foundations.Quantum.StoquasticHamiltonian
public import CslibFrontier.Computability.Complexity.Classes.StoqMA
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Boundary Tests for KKR, Stoquastic Hamiltonians, and `StoqMA`

Strict `module` client using ordinary `import` (no `import all`, no `native_decide`, no `sorry`).
Exercises the public APIs on concrete client-constructed witnesses:
1. Perturbative gadget witnesses exercising `Cslib.Quantum.kkr_projection_lemma`:
   a 2×2 Hermitian gadget (`Δ = 10, J = 2, λ_S = 1`) and a 3-qubit 2-local mediator gadget
   (`Δ = 10, J = 2, λ_S = -1`).
2. Stoquastic vs. frustrated Hamiltonian witnesses exercising `collatzWielandt_lower`,
   `collatzWielandt_upper`, and `stoquastic_irreducible_unique_pos_groundState`:
   the irreducible 2-qubit TFIM (`-Z₁Z₂ - X₁ - X₂`, ground energy `-√5`, unique strictly positive
   ground state) contrasted with the non-stoquastic frustrated triangle (`groundEnergy = -1`,
   2-fold degeneracy, and strict sign-problem gap `0 ≤ Re ⟪ψ, H ψ⟫` for nonnegative real states).
3. Concrete `UniformStoqVerifierFamily` and `StoqMA` witnesses exercising `acceptProb_eq_sum_pairs`,
   `acceptProb_le_absState`, `acceptProb_ge_half_of_nonneg`, `PromiseStoqMAAt_subset_PromiseQMAAt`,
   `PromiseStoqMA_subset_PromiseQMA`, `MA_subset_StoqMA`, and `StoqMA_subset_QMA`.
-/

public section

namespace CslibFrontierTests.Computability.Complexity.Classes.StoqMA

open Cslib.Quantum Cslib.Complexity Matrix Finset
open scoped InnerProductSpace

private theorem star_mul_self_eq_norm_sq_test (z : ℂ) :
    star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-! ### Witness 1: Explicit 2×2 Hermitian gadget (`Δ = 10`, `J = 2`, `λS = 1`) -/

/-- Penalty matrix `diag(0, 10)` on `Fin 2` with gap `Δ = 10`. -/
noncomputable def gadget2x2H₁ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i => if i = 0 then (0 : ℂ) else (10 : ℂ)

/-- Perturbation matrix `Z + X = [[1, 1], [1, -1]]` on `Fin 2` with `‖H₂‖ = √2 ≤ 2`. -/
noncomputable def gadget2x2H₂ : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => if i = 0 then 1 else if j = 0 then 1 else -1

private noncomputable def gadget2x2PMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i => if i = 0 then (1 : ℂ) else (0 : ℂ)

private noncomputable def gadget2x2P :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) gadget2x2PMat

theorem gadget2x2H₁_isHermitian : gadget2x2H₁.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gadget2x2H₁, Matrix.conjTranspose_apply]

theorem gadget2x2H₂_isHermitian : gadget2x2H₂.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gadget2x2H₂, Matrix.conjTranspose_apply]

private theorem gadget2x2PMat_isHermitian : gadget2x2PMat.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gadget2x2PMat, Matrix.conjTranspose_apply]

/-- Concrete 2×2 perturbative gadget enclosure via `kkr_projection_lemma`:
with `Δ = 10`, `J = 2`, `λ_S = 1`, we obtain `1/3 ≤ groundEnergy (H₁ + H₂) ≤ 1`. -/
theorem gadget2x2_groundEnergy_bounds :
    (1 / 3 : ℝ) ≤ groundEnergy (gadget2x2H₁_isHermitian.add gadget2x2H₂_isHermitian) ∧
      groundEnergy (gadget2x2H₁_isHermitian.add gadget2x2H₂_isHermitian) ≤ 1 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hP_idemp : gadget2x2P * gadget2x2P = gadget2x2P := by
    rw [gadget2x2P, ← map_mul]
    refine congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ)) ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gadget2x2PMat, Matrix.mul_apply, Matrix.diagonal_apply]
  have hP_sa : ContinuousLinearMap.adjoint gadget2x2P = gadget2x2P :=
    adjoint_toEuclideanCLM gadget2x2PMat_isHermitian
  have hH₁_ker : ∀ u, Matrix.toEuclideanCLM (𝕜 := ℂ) gadget2x2H₁ (gadget2x2P u) = 0 := fun u => by
    ext i
    fin_cases i <;>
      simp [gadget2x2H₁, gadget2x2P, gadget2x2PMat, Matrix.mulVec, dotProduct,
        Matrix.diagonal_apply]
  have hgap : ∀ v, gadget2x2P v = 0 →
      (10 : ℝ) * ‖v‖ ^ 2 ≤ (⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) gadget2x2H₁ v⟫_ℂ).re := by
    intro v hv
    have hv0 : v.ofLp 0 = 0 := by
      have h0 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) => x.ofLp 0) hv
      simp only [gadget2x2P, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
        gadget2x2PMat, Matrix.diagonal_apply, Fin.sum_univ_two, ↓reduceIte, one_mul,
        Fin.zero_ne_one, zero_mul, add_zero, WithLp.ofLp_zero, Pi.zero_apply] at h0
      exact h0
    rw [PiLp.norm_sq_eq_of_L2, inner_toEuclideanCLM_eq_sum, Complex.re_sum]
    simp only [Fin.sum_univ_two, gadget2x2H₁, Matrix.diagonal_apply, ↓reduceIte,
      Fin.zero_ne_one, h10, hv0, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
      zero_add, mul_zero, zero_mul, Complex.zero_re]
    have hprod : (star (v.ofLp 1) * (10 : ℂ) * v.ofLp 1).re = 10 * ‖v.ofLp 1‖ ^ 2 := by
      calc (star (v.ofLp 1) * (10 : ℂ) * v.ofLp 1).re
          = (((10 : ℝ) : ℂ) * (star (v.ofLp 1) * v.ofLp 1)).re := by congr 1; push_cast; ring
        _ = ((((10 : ℝ) * ‖v.ofLp 1‖ ^ 2 : ℝ) : ℂ)).re := by
              rw [star_mul_self_eq_norm_sq_test, ← Complex.ofReal_mul]
        _ = 10 * ‖v.ofLp 1‖ ^ 2 := Complex.ofReal_re _
    linarith
  have hH₂_norm : ∀ ψ, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) gadget2x2H₂ ψ‖ ≤ 2 * ‖ψ‖ := by
    intro ψ
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) gadget2x2H₂ ψ‖ ^ 2 ≤ (2 * ‖ψ‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2]
      simp only [Fin.sum_univ_two, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
        gadget2x2H₂, ↓reduceIte, one_mul, h10, neg_mul]
      have hpar : ‖ψ.ofLp 0 + ψ.ofLp 1‖ ^ 2 + ‖ψ.ofLp 0 + -ψ.ofLp 1‖ ^ 2 =
          2 * (‖ψ.ofLp 0‖ ^ 2 + ‖ψ.ofLp 1‖ ^ 2) := by
        have hp := parallelogram_law_with_norm ℂ (ψ.ofLp 0) (ψ.ofLp 1)
        rw [← sub_eq_add_neg]
        nlinarith
      nlinarith [sq_nonneg ‖ψ.ofLp 0‖, sq_nonneg ‖ψ.ofLp 1‖]
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) gadget2x2H₂ ψ), norm_nonneg ψ]
  have hlamS_le : ∀ u, gadget2x2P u = u →
      (1 : ℝ) * ‖u‖ ^ 2 ≤ (⟪u, Matrix.toEuclideanCLM (𝕜 := ℂ) gadget2x2H₂ u⟫_ℂ).re := by
    intro u hu
    have hu1 : u.ofLp 1 = 0 := by
      have h1 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) => x.ofLp 1) hu
      simp only [gadget2x2P, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
        gadget2x2PMat, Matrix.diagonal_apply, Fin.sum_univ_two, h10,
        ↓reduceIte, zero_mul, add_zero] at h1
      exact h1.symm
    rw [PiLp.norm_sq_eq_of_L2, inner_toEuclideanCLM_eq_sum, Complex.re_sum]
    simp only [Fin.sum_univ_two, gadget2x2H₂, ↓reduceIte, h10, hu1, norm_zero,
      zero_pow (by norm_num : 2 ≠ 0), add_zero, mul_zero, star_zero, zero_mul,
      Complex.zero_re, mul_one]
    rw [star_mul_self_eq_norm_sq_test, Complex.ofReal_re]
    linarith
  have hlamS_att : ∃ u : EuclideanSpace ℂ (Fin 2), ‖u‖ = 1 ∧ gadget2x2P u = u ∧
      (⟪u, Matrix.toEuclideanCLM (𝕜 := ℂ) gadget2x2H₂ u⟫_ℂ).re = 1 := by
    refine ⟨EuclideanSpace.basisFun (Fin 2) ℂ 0,
      (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.1 0, ?_, ?_⟩
    · ext i
      fin_cases i <;>
        simp [gadget2x2P, gadget2x2PMat, Matrix.mulVec, dotProduct, Matrix.diagonal_apply,
          EuclideanSpace.basisFun_apply]
    · rw [inner_toEuclideanCLM_eq_sum, Complex.re_sum]
      simp [gadget2x2H₂, Fin.sum_univ_two, EuclideanSpace.basisFun_apply]
  have h := kkr_projection_lemma gadget2x2H₁_isHermitian gadget2x2H₂_isHermitian
    gadget2x2P hP_idemp hP_sa hH₁_ker (Δ := 10) (J := 2) (lamS := 1)
    (by norm_num) hgap hH₂_norm hlamS_le hlamS_att
  norm_num at h
  exact h

/-! ### Witness 2: Explicit 3-qubit 2-local mediator gadget (`Δ = 10`, `J = 2`, `λS = -1`) -/

private def flipMediator (x : Fin 3 → Bool) : Fin 3 → Bool :=
  Function.update x 2 (!x 2)

private theorem flipMediator_involutive : Function.Involutive flipMediator := by
  intro x; funext k; by_cases hk : k = 2
  · subst hk; simp [flipMediator]
  · simp [flipMediator, hk]

private theorem flipMediator_eq_iff (x y : Fin 3 → Bool) :
    x = flipMediator y ↔ flipMediator x = y := by
  constructor <;> intro h
  · rw [h, flipMediator_involutive]
  · rw [← h, flipMediator_involutive]

private def flipMediatorEquiv : (Fin 3 → Bool) ≃ (Fin 3 → Bool) :=
  flipMediator_involutive.toPerm

noncomputable def mediatorGadgetH₁ : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ :=
  Matrix.diagonal fun x => if x 2 then (10 : ℂ) else 0

private noncomputable def mediatorGadgetZZ : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ :=
  Matrix.diagonal fun x => if xor (x 0) (x 1) then (-1 : ℂ) else 1

private noncomputable def mediatorGadgetZX : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ :=
  fun x y => if y = flipMediator x then (if x 1 then (-1 : ℂ) else 1) else 0

noncomputable def mediatorGadgetH₂ : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ :=
  mediatorGadgetZZ + mediatorGadgetZX

private noncomputable def mediatorGadgetPMat : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ :=
  Matrix.diagonal fun x => if x 2 then 0 else (1 : ℂ)

private noncomputable def mediatorGadgetP :
    EuclideanSpace ℂ (Fin 3 → Bool) →L[ℂ] EuclideanSpace ℂ (Fin 3 → Bool) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) mediatorGadgetPMat

theorem mediatorGadgetH₁_isHermitian : mediatorGadgetH₁.IsHermitian := by
  ext x y; by_cases hxy : x = y
  · subst hxy
    simp only [mediatorGadgetH₁, Matrix.conjTranspose_apply, Matrix.diagonal_apply, ↓reduceIte]
    cases x 2 <;> simp
  · simp [mediatorGadgetH₁, Matrix.conjTranspose_apply, hxy, Ne.symm hxy]

private theorem mediatorGadgetZZ_isHermitian : mediatorGadgetZZ.IsHermitian := by
  ext x y; by_cases hxy : x = y
  · subst hxy
    simp only [mediatorGadgetZZ, Matrix.conjTranspose_apply, Matrix.diagonal_apply, ↓reduceIte]
    cases xor (x 0) (x 1) <;> simp
  · simp [mediatorGadgetZZ, Matrix.conjTranspose_apply, hxy, Ne.symm hxy]

private theorem mediatorGadgetZX_isHermitian : mediatorGadgetZX.IsHermitian := by
  ext x y; simp only [mediatorGadgetZX, Matrix.conjTranspose_apply]
  by_cases h : y = flipMediator x
  · have hx : x = flipMediator y := ((flipMediator_eq_iff y x).mp h).symm
    have h1 : y 1 = x 1 := by rw [h]; simp [flipMediator]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hx), ite_eq_left_of_eq_true _ _ (eq_true h), h1]
    cases x 1 <;> simp
  · have hx : ¬ x = flipMediator y := fun h' => h ((flipMediator_eq_iff x y).mp h').symm
    rw [ite_eq_right_of_eq_false _ _ (eq_false hx), ite_eq_right_of_eq_false _ _ (eq_false h)]
    simp

theorem mediatorGadgetH₂_isHermitian : mediatorGadgetH₂.IsHermitian :=
  mediatorGadgetZZ_isHermitian.add mediatorGadgetZX_isHermitian

private theorem mediatorGadgetPMat_isHermitian : mediatorGadgetPMat.IsHermitian := by
  ext x y; by_cases hxy : x = y
  · subst hxy
    simp only [mediatorGadgetPMat, Matrix.conjTranspose_apply, Matrix.diagonal_apply, ↓reduceIte]
    cases x 2 <;> simp
  · simp [mediatorGadgetPMat, Matrix.conjTranspose_apply, hxy, Ne.symm hxy]

private theorem norm_mediatorGadgetZZ (ψ : EuclideanSpace ℂ (Fin 3 → Bool)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) mediatorGadgetZZ ψ‖ = ‖ψ‖ := by
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) mediatorGadgetZZ ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Matrix.ofLp_toEuclideanCLM, mediatorGadgetZZ, Matrix.mulVec_diagonal]
    cases xor (x 0) (x 1) <;> simp
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) mediatorGadgetZZ ψ), norm_nonneg ψ]

private theorem norm_mediatorGadgetZX (ψ : EuclideanSpace ℂ (Fin 3 → Bool)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) mediatorGadgetZX ψ‖ = ‖ψ‖ := by
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) mediatorGadgetZX ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    have hterm : ∀ x : Fin 3 → Bool,
        ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) mediatorGadgetZX ψ).ofLp x‖ ^ 2 =
          ‖ψ.ofLp (flipMediator x)‖ ^ 2 := fun x => by
      simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, mediatorGadgetZX,
        ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      cases x 1 <;> simp
    simp_rw [hterm]
    exact Fintype.sum_equiv flipMediatorEquiv _ _ fun _ => rfl
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) mediatorGadgetZX ψ), norm_nonneg ψ]

/-- Concrete 3-qubit 2-local mediator gadget enclosure via `kkr_projection_lemma`:
`-5/3 ≤ groundEnergy (mediatorGadgetH₁ + mediatorGadgetH₂) ≤ -1`. -/
theorem mediatorGadget_groundEnergy_bounds :
    (-5 / 3 : ℝ) ≤ groundEnergy (mediatorGadgetH₁_isHermitian.add mediatorGadgetH₂_isHermitian) ∧
      groundEnergy (mediatorGadgetH₁_isHermitian.add mediatorGadgetH₂_isHermitian) ≤ -1 := by
  have hP_idemp : mediatorGadgetP * mediatorGadgetP = mediatorGadgetP := by
    rw [mediatorGadgetP, ← map_mul]
    refine congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ)) ?_
    ext x y
    simp only [mediatorGadgetPMat, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy; cases x 2 <;> simp
    · simp [hxy]
  have hP_sa : ContinuousLinearMap.adjoint mediatorGadgetP = mediatorGadgetP :=
    adjoint_toEuclideanCLM mediatorGadgetPMat_isHermitian
  have hH₁_ker : ∀ u, Matrix.toEuclideanCLM (𝕜 := ℂ) mediatorGadgetH₁ (mediatorGadgetP u) = 0 :=
    fun u => by
      ext x
      simp only [mediatorGadgetP, Matrix.ofLp_toEuclideanCLM, mediatorGadgetH₁, mediatorGadgetPMat,
        Matrix.mulVec_diagonal, WithLp.ofLp_zero, Pi.zero_apply]
      cases x 2 <;> simp
  have hgap : ∀ v, mediatorGadgetP v = 0 →
      (10 : ℝ) * ‖v‖ ^ 2 ≤ (⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) mediatorGadgetH₁ v⟫_ℂ).re := by
    intro v hv
    have hv_false : ∀ x, x 2 = false → v.ofLp x = 0 := fun x hx => by
      have h := congrArg (fun w : EuclideanSpace ℂ (Fin 3 → Bool) => w.ofLp x) hv
      simp only [mediatorGadgetP, Matrix.ofLp_toEuclideanCLM, mediatorGadgetPMat,
        Matrix.mulVec_diagonal, hx, Bool.false_eq_true, ↓reduceIte, one_mul,
        WithLp.ofLp_zero, Pi.zero_apply] at h
      exact h
    rw [PiLp.norm_sq_eq_of_L2, inner_toEuclideanCLM_eq_sum, Complex.re_sum, Finset.mul_sum]
    refine le_of_eq (Finset.sum_congr rfl fun x _ => ?_)
    simp only [mediatorGadgetH₁, Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    cases hx : x 2
    · rw [hv_false x hx]; simp
    · simp only [↓reduceIte]
      calc 10 * ‖v.ofLp x‖ ^ 2 = ((((10 : ℝ) * ‖v.ofLp x‖ ^ 2 : ℝ) : ℂ)).re :=
            (Complex.ofReal_re _).symm
        _ = (((10 : ℝ) : ℂ) * (star (v.ofLp x) * v.ofLp x)).re := by
            rw [star_mul_self_eq_norm_sq_test, ← Complex.ofReal_mul]
        _ = (star (v.ofLp x) * (10 : ℂ) * v.ofLp x).re := by congr 1; push_cast; ring
  have hH₂_norm : ∀ ψ, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) mediatorGadgetH₂ ψ‖ ≤ 2 * ‖ψ‖ := fun ψ => by
    rw [mediatorGadgetH₂, map_add, add_apply]
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) mediatorGadgetZZ ψ +
            Matrix.toEuclideanCLM (𝕜 := ℂ) mediatorGadgetZX ψ‖
        ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) mediatorGadgetZZ ψ‖ +
            ‖Matrix.toEuclideanCLM (𝕜 := ℂ) mediatorGadgetZX ψ‖ := norm_add_le _ _
      _ = ‖ψ‖ + ‖ψ‖ := by rw [norm_mediatorGadgetZZ, norm_mediatorGadgetZX]
      _ = 2 * ‖ψ‖ := by ring
  have hlamS_le : ∀ u, mediatorGadgetP u = u →
      (-1 : ℝ) * ‖u‖ ^ 2 ≤ (⟪u, Matrix.toEuclideanCLM (𝕜 := ℂ) mediatorGadgetH₂ u⟫_ℂ).re := by
    intro u hu
    have hu_true : ∀ x, x 2 = true → u.ofLp x = 0 := fun x hx => by
      have h := congrArg (fun w : EuclideanSpace ℂ (Fin 3 → Bool) => w.ofLp x) hu
      simp only [mediatorGadgetP, Matrix.ofLp_toEuclideanCLM, mediatorGadgetPMat,
        Matrix.mulVec_diagonal, hx, ↓reduceIte, zero_mul] at h
      exact h.symm
    have hZX_zero : ⟪u, Matrix.toEuclideanCLM (𝕜 := ℂ) mediatorGadgetZX u⟫_ℂ = 0 := by
      rw [inner_toEuclideanCLM_eq_sum]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      simp only [mediatorGadgetZX]
      by_cases h : y = flipMediator x
      · simp only [h, ↓reduceIte]
        cases hx : x 2
        · rw [hu_true (flipMediator x) (by simp [flipMediator, hx]), mul_zero]
        · rw [hu_true x hx, star_zero, zero_mul, zero_mul]
      · simp only [h, ↓reduceIte, mul_zero, zero_mul]
    rw [mediatorGadgetH₂, map_add, add_apply, inner_add_right, hZX_zero,
      add_zero, PiLp.norm_sq_eq_of_L2, inner_toEuclideanCLM_eq_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    simp only [mediatorGadgetZZ, Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    cases xor (x 0) (x 1)
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
      rw [star_mul_self_eq_norm_sq_test, Complex.ofReal_re]
      nlinarith [sq_nonneg ‖u.ofLp x‖]
    · simp only [↓reduceIte, mul_neg, mul_one, neg_mul, Complex.neg_re]
      rw [star_mul_self_eq_norm_sq_test, Complex.ofReal_re]
      linarith
  have hlamS_att : ∃ u : EuclideanSpace ℂ (Fin 3 → Bool), ‖u‖ = 1 ∧ mediatorGadgetP u = u ∧
      (⟪u, Matrix.toEuclideanCLM (𝕜 := ℂ) mediatorGadgetH₂ u⟫_ℂ).re = -1 := by
    let x₀ : Fin 3 → Bool := ![true, false, false]
    refine ⟨EuclideanSpace.basisFun (Fin 3 → Bool) ℂ x₀,
      (EuclideanSpace.basisFun (Fin 3 → Bool) ℂ).orthonormal.1 x₀, ?_, ?_⟩
    · ext x
      simp only [mediatorGadgetP, Matrix.ofLp_toEuclideanCLM, mediatorGadgetPMat,
        Matrix.mulVec_diagonal, EuclideanSpace.basisFun_apply, PiLp.ofLp_single]
      by_cases hx : x = x₀
      · subst hx; simp [x₀]
      · simp [Pi.single_eq_of_ne hx]
    · rw [inner_toEuclideanCLM_eq_sum]
      have hsingle : ∀ x : Fin 3 → Bool,
          (EuclideanSpace.basisFun (Fin 3 → Bool) ℂ x₀).ofLp x = if x = x₀ then 1 else 0 :=
        fun x => by simp only [EuclideanSpace.basisFun_apply, PiLp.ofLp_single, Pi.single_apply]
      simp_rw [hsingle]
      simp only [apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hne : x₀ ≠ flipMediator x₀ := fun h => by
        have h2 := congrFun h 2; simp [flipMediator, x₀] at h2
      simp [mediatorGadgetH₂, mediatorGadgetZZ, mediatorGadgetZX, x₀, hne]
  have ⟨hlo, hhi⟩ := kkr_projection_lemma mediatorGadgetH₁_isHermitian mediatorGadgetH₂_isHermitian
    mediatorGadgetP hP_idemp hP_sa hH₁_ker (Δ := 10) (J := 2) (lamS := -1)
    (by norm_num) hgap hH₂_norm hlamS_le hlamS_att
  exact ⟨by linarith, hhi⟩

/-! ### Witness 3: 2-qubit TFIM `-Z₁Z₂ - X₁ - X₂` via Collatz–Wielandt & Perron–Frobenius -/

noncomputable def tfim2Qubit : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  fun p q =>
    if p = q then (if p.fst = p.snd then (-1 : ℂ) else 1)
    else if (p.fst = !q.fst ∧ p.snd = q.snd) ∨ (p.fst = q.fst ∧ p.snd = !q.snd) then -1
    else 0

theorem tfim2Qubit_isStoquastic : IsStoquastic tfim2Qubit where
  isHermitian := by
    ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
    cases p₁ <;> cases p₂ <;> cases q₁ <;> cases q₂ <;>
      simp [tfim2Qubit, Matrix.conjTranspose_apply]
  im_eq_zero := fun ⟨p₁, p₂⟩ ⟨q₁, q₂⟩ => by
    cases p₁ <;> cases p₂ <;> cases q₁ <;> cases q₂ <;> simp [tfim2Qubit]
  offDiag_re_nonpos := fun ⟨p₁, p₂⟩ ⟨q₁, q₂⟩ hpq => by
    cases p₁ <;> cases p₂ <;> cases q₁ <;> cases q₂ <;>
      first | exact absurd rfl hpq | simp [tfim2Qubit]

private theorem tfim2Qubit_isIrreducible : IsIrreducible tfim2Qubit := by
  have hflip1 : ∀ b₁ b₂ : Bool, OffDiagAdj tfim2Qubit (b₁, b₂) (!b₁, b₂) := fun b₁ b₂ => by
    cases b₁ <;> cases b₂ <;> simp [OffDiagAdj, tfim2Qubit]
  have hflip2 : ∀ b₁ b₂ : Bool, OffDiagAdj tfim2Qubit (b₁, b₂) (b₁, !b₂) := fun b₁ b₂ => by
    cases b₁ <;> cases b₂ <;> simp [OffDiagAdj, tfim2Qubit]
  rintro ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  have h1 : Relation.ReflTransGen (OffDiagAdj tfim2Qubit) (p₁, p₂) (q₁, p₂) := by
    by_cases h : p₁ = q₁
    · subst h; exact Relation.ReflTransGen.refl
    · have hq : q₁ = !p₁ := by cases p₁ <;> cases q₁ <;> simp_all
      subst hq; exact Relation.ReflTransGen.single (hflip1 p₁ p₂)
  have h2 : Relation.ReflTransGen (OffDiagAdj tfim2Qubit) (q₁, p₂) (q₁, q₂) := by
    by_cases h : p₂ = q₂
    · subst h; exact Relation.ReflTransGen.refl
    · have hq : q₂ = !p₂ := by cases p₂ <;> cases q₂ <;> simp_all
      subst hq; exact Relation.ReflTransGen.single (hflip2 q₁ p₂)
  exact h1.trans h2

private theorem tfim2Qubit_groundEnergy :
    groundEnergy tfim2Qubit_isStoquastic.isHermitian = -Real.sqrt 5 := by
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  let x : Bool × Bool → ℝ := fun p => if p.fst = p.snd then φ else 1
  have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hφ_pos : 0 < φ := by simp only [φ]; linarith
  have hx_pos : ∀ p : Bool × Bool, 0 < x p := fun p => by
    simp only [x]; split_ifs
    · exact hφ_pos
    · norm_num
  have hratio : ∀ p : Bool × Bool, (realMatrix tfim2Qubit *ᵥ x) p / x p = -Real.sqrt 5 := by
    intro ⟨p₁, p₂⟩
    have hsum_pair (f : Bool × Bool → ℝ) :
        ∑ q : Bool × Bool, f q =
          f (false, false) + f (false, true) + f (true, false) + f (true, true) := by
      rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool]; ring
    cases p₁ <;> cases p₂
    · have hnum : (realMatrix tfim2Qubit *ᵥ x) (false, false) = -φ - 2 := by
        rw [Matrix.mulVec, dotProduct, hsum_pair]; simp only [realMatrix, tfim2Qubit, x]
        norm_num; ring
      rw [hnum]; simp only [x, ↓reduceIte]; rw [div_eq_iff (ne_of_gt hφ_pos)]
      simp only [φ]; nlinarith [hsq5]
    · have hnum : (realMatrix tfim2Qubit *ᵥ x) (false, true) = 1 - 2 * φ := by
        rw [Matrix.mulVec, dotProduct, hsum_pair]; simp only [realMatrix, tfim2Qubit, x]
        norm_num; ring
      rw [hnum]; simp only [x, Bool.false_eq_true, ↓reduceIte, div_one, φ]; ring
    · have hnum : (realMatrix tfim2Qubit *ᵥ x) (true, false) = 1 - 2 * φ := by
        rw [Matrix.mulVec, dotProduct, hsum_pair]; simp only [realMatrix, tfim2Qubit, x]
        norm_num; ring
      rw [hnum]; simp only [x, Bool.true_eq_false, ↓reduceIte, div_one, φ]; ring
    · have hnum : (realMatrix tfim2Qubit *ᵥ x) (true, true) = -φ - 2 := by
        rw [Matrix.mulVec, dotProduct, hsum_pair]; simp only [realMatrix, tfim2Qubit, x]
        norm_num; ring
      rw [hnum]; simp only [x, ↓reduceIte]; rw [div_eq_iff (ne_of_gt hφ_pos)]
      simp only [φ]; nlinarith [hsq5]
  have hlo := collatzWielandt_lower tfim2Qubit_isStoquastic hx_pos
  have hhi := collatzWielandt_upper tfim2Qubit_isStoquastic hx_pos
  have hinf :
      Finset.univ.inf' Finset.univ_nonempty (fun p => (realMatrix tfim2Qubit *ᵥ x) p / x p) =
        -Real.sqrt 5 :=
    le_antisymm
      ((Finset.inf'_le (fun p => (realMatrix tfim2Qubit *ᵥ x) p / x p)
        (Finset.mem_univ (false, false))).trans_eq (hratio (false, false)))
      (Finset.le_inf' _ _ fun p _ => le_of_eq (hratio p).symm)
  have hsup :
      Finset.univ.sup' Finset.univ_nonempty (fun p => (realMatrix tfim2Qubit *ᵥ x) p / x p) =
        -Real.sqrt 5 :=
    le_antisymm
      (Finset.sup'_le _ _ fun p _ => le_of_eq (hratio p))
      ((hratio (false, false)).symm.trans_le
        (Finset.le_sup' (fun p => (realMatrix tfim2Qubit *ᵥ x) p / x p)
          (Finset.mem_univ (false, false))))
  rw [hinf] at hlo
  rw [hsup] at hhi
  exact le_antisymm hhi hlo

/-- Perron–Frobenius consequence for the 2-qubit TFIM: unique strictly positive unit ground state
at exact energy `-√5 < -2`. -/
theorem tfim2Qubit_perron_frobenius_witness :
    groundEnergy tfim2Qubit_isStoquastic.isHermitian < -2 ∧
      ∃ ψ₀ : EuclideanSpace ℂ (Bool × Bool),
        ‖ψ₀‖ = 1 ∧
        IsPosRealState ψ₀ ∧
        Matrix.toEuclideanCLM (𝕜 := ℂ) tfim2Qubit ψ₀ = ((-Real.sqrt 5 : ℝ) : ℂ) • ψ₀ ∧
        ∀ φ : EuclideanSpace ℂ (Bool × Bool),
          Matrix.toEuclideanCLM (𝕜 := ℂ) tfim2Qubit φ = ((-Real.sqrt 5 : ℝ) : ℂ) • φ →
          φ = ⟪ψ₀, φ⟫_ℂ • ψ₀ := by
  refine ⟨?_, ?_⟩
  · rw [tfim2Qubit_groundEnergy]
    have h5 : (2 : ℝ) < Real.sqrt 5 := by
      simpa using Real.sqrt_lt_sqrt (by norm_num) (show (2 : ℝ) ^ 2 < 5 by norm_num)
    linarith
  · have h := stoquastic_irreducible_unique_pos_groundState
      tfim2Qubit_isStoquastic tfim2Qubit_isIrreducible
    rwa [tfim2Qubit_groundEnergy] at h

/-! ### Witness 4: Frustrated non-stoquastic `+X` triangle (`3 × 3`) -/

noncomputable def frustratedTriangle : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => if i = j then 0 else 1

theorem frustratedTriangle_isHermitian : frustratedTriangle.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frustratedTriangle, Matrix.conjTranspose_apply]

private theorem frustratedTriangle_not_isStoquastic : ¬ IsStoquastic frustratedTriangle := by
  intro h
  have h01 := h.offDiag_re_nonpos (0 : Fin 3) (1 : Fin 3) (by decide)
  simp only [frustratedTriangle, show (0 : Fin 3) ≠ 1 by decide, ↓reduceIte, Complex.one_re] at h01
  norm_num at h01

private noncomputable def frustratedGroundState1 : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 fun i => match i with
    | ⟨0, _⟩ => ((1 / Real.sqrt 2 : ℝ) : ℂ)
    | ⟨1, _⟩ => ((-1 / Real.sqrt 2 : ℝ) : ℂ)
    | ⟨2, _⟩ => 0

private noncomputable def frustratedGroundState2 : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 fun i => match i with
    | ⟨0, _⟩ => ((1 / Real.sqrt 6 : ℝ) : ℂ)
    | ⟨1, _⟩ => ((1 / Real.sqrt 6 : ℝ) : ℂ)
    | ⟨2, _⟩ => ((-2 / Real.sqrt 6 : ℝ) : ℂ)

private theorem frustratedTriangle_mulVec_of_sum_zero {ψ : EuclideanSpace ℂ (Fin 3)}
    (hsum : ψ.ofLp 0 + ψ.ofLp 1 + ψ.ofLp 2 = 0) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) frustratedTriangle ψ = ((-1 : ℝ) : ℂ) • ψ := by
  ext i
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    frustratedTriangle, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_neg,
    Complex.ofReal_one]
  fin_cases i
  · change (if (0 : Fin 3) = 0 then (0 : ℂ) else 1) * ψ.ofLp 0 +
      (if (0 : Fin 3) = 1 then (0 : ℂ) else 1) * ψ.ofLp 1 +
      (if (0 : Fin 3) = 2 then (0 : ℂ) else 1) * ψ.ofLp 2 = -1 * ψ.ofLp 0
    simp only [↓reduceIte, zero_mul, zero_add, show (0 : Fin 3) ≠ 1 by decide,
      show (0 : Fin 3) ≠ 2 by decide, one_mul]
    linear_combination hsum
  · change (if (1 : Fin 3) = 0 then (0 : ℂ) else 1) * ψ.ofLp 0 +
      (if (1 : Fin 3) = 1 then (0 : ℂ) else 1) * ψ.ofLp 1 +
      (if (1 : Fin 3) = 2 then (0 : ℂ) else 1) * ψ.ofLp 2 = -1 * ψ.ofLp 1
    simp only [↓reduceIte, zero_mul, add_zero, show (1 : Fin 3) ≠ 0 by decide,
      show (1 : Fin 3) ≠ 2 by decide, one_mul]
    linear_combination hsum
  · change (if (2 : Fin 3) = 0 then (0 : ℂ) else 1) * ψ.ofLp 0 +
      (if (2 : Fin 3) = 1 then (0 : ℂ) else 1) * ψ.ofLp 1 +
      (if (2 : Fin 3) = 2 then (0 : ℂ) else 1) * ψ.ofLp 2 = -1 * ψ.ofLp 2
    simp only [↓reduceIte, zero_mul, add_zero, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide, one_mul]
    linear_combination hsum

private theorem frustratedTriangle_rayleigh_add_norm_sq (ψ : EuclideanSpace ℂ (Fin 3)) :
    (⟪ψ, Matrix.toEuclideanCLM (𝕜 := ℂ) frustratedTriangle ψ⟫_ℂ).re + ‖ψ‖ ^ 2 =
      ‖ψ.ofLp 0 + ψ.ofLp 1 + ψ.ofLp 2‖ ^ 2 := by
  have hnorm_sum :
      ‖ψ.ofLp 0 + ψ.ofLp 1 + ψ.ofLp 2‖ ^ 2 =
        (star (ψ.ofLp 0 + ψ.ofLp 1 + ψ.ofLp 2) * (ψ.ofLp 0 + ψ.ofLp 1 + ψ.ofLp 2)).re := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hnorm_i (i : Fin 3) : ‖ψ.ofLp i‖ ^ 2 = (star (ψ.ofLp i) * ψ.ofLp i).re := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hnorm_sum, PiLp.norm_sq_eq_of_L2, inner_toEuclideanCLM_eq_sum, Complex.re_sum]
  simp only [Fin.sum_univ_three, hnorm_i, frustratedTriangle, ↓reduceIte,
    show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
    mul_zero, zero_mul, mul_one, zero_add, add_zero]
  simp only [star_add]
  have hexpand :
      (star (ψ.ofLp 0) + star (ψ.ofLp 1) + star (ψ.ofLp 2)) *
          (ψ.ofLp 0 + ψ.ofLp 1 + ψ.ofLp 2) =
        star (ψ.ofLp 0) * ψ.ofLp 1 + star (ψ.ofLp 0) * ψ.ofLp 2 +
        (star (ψ.ofLp 1) * ψ.ofLp 0 + star (ψ.ofLp 1) * ψ.ofLp 2) +
        (star (ψ.ofLp 2) * ψ.ofLp 0 + star (ψ.ofLp 2) * ψ.ofLp 1) +
        (star (ψ.ofLp 0) * ψ.ofLp 0 + star (ψ.ofLp 1) * ψ.ofLp 1 +
          star (ψ.ofLp 2) * ψ.ofLp 2) := by
    ring
  rw [hexpand]
  simp only [Complex.add_re]

private theorem frustratedGroundState1_norm : ‖frustratedGroundState1‖ = 1 := by
  have hsq : ‖frustratedGroundState1‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_three, frustratedGroundState1, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, div_pow,
      one_pow, neg_div, neg_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  nlinarith [norm_nonneg frustratedGroundState1]

private theorem frustratedGroundState2_norm : ‖frustratedGroundState2‖ = 1 := by
  have hsq : ‖frustratedGroundState2‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_three, frustratedGroundState2, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, neg_div, neg_sq, div_pow, one_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    norm_num
  nlinarith [norm_nonneg frustratedGroundState2]

private theorem frustratedTriangle_groundEnergy :
    groundEnergy frustratedTriangle_isHermitian = -1 := by
  have heig1 : Matrix.toEuclideanCLM (𝕜 := ℂ) frustratedTriangle frustratedGroundState1 =
      ((-1 : ℝ) : ℂ) • frustratedGroundState1 := by
    apply frustratedTriangle_mulVec_of_sum_zero
    simp only [frustratedGroundState1, add_zero]
    push_cast; ring
  refine groundEnergy_eq_of_rayleigh frustratedTriangle_isHermitian (fun ψ => ?_)
    frustratedGroundState1_norm ?_
  · linarith [frustratedTriangle_rayleigh_add_norm_sq ψ,
      sq_nonneg ‖ψ.ofLp 0 + ψ.ofLp 1 + ψ.ofLp 2‖]
  · rw [heig1, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, inner_self_eq_norm_sq_to_K, frustratedGroundState1_norm]
    simp

/-- Frustrated triangle separation: non-stoquastic, exact ground energy `-1`, 2-fold ground-state
degeneracy, and strict sign-problem gap `0 ≤ Re ⟪ψ, H ψ⟫` for every nonnegative real state. -/
theorem frustratedTriangle_sign_problem_witness :
    ¬ IsStoquastic frustratedTriangle ∧
      groundEnergy frustratedTriangle_isHermitian = -1 ∧
      (∃ ψ₁ ψ₂ : EuclideanSpace ℂ (Fin 3),
        ‖ψ₁‖ = 1 ∧ ‖ψ₂‖ = 1 ∧ ⟪ψ₁, ψ₂⟫_ℂ = 0 ∧
        Matrix.toEuclideanCLM (𝕜 := ℂ) frustratedTriangle ψ₁ =
          (groundEnergy frustratedTriangle_isHermitian : ℂ) • ψ₁ ∧
        Matrix.toEuclideanCLM (𝕜 := ℂ) frustratedTriangle ψ₂ =
          (groundEnergy frustratedTriangle_isHermitian : ℂ) • ψ₂) ∧
      (∀ ψ : EuclideanSpace ℂ (Fin 3), ‖ψ‖ = 1 → IsNonnegRealState ψ →
        groundEnergy frustratedTriangle_isHermitian <
          (⟪ψ, Matrix.toEuclideanCLM (𝕜 := ℂ) frustratedTriangle ψ⟫_ℂ).re) := by
  refine ⟨frustratedTriangle_not_isStoquastic, frustratedTriangle_groundEnergy, ?_, ?_⟩
  · refine ⟨frustratedGroundState1, frustratedGroundState2,
      frustratedGroundState1_norm, frustratedGroundState2_norm, ?_, ?_, ?_⟩
    · rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Fin.sum_univ_three, frustratedGroundState1, frustratedGroundState2,
        Pi.star_apply, Complex.star_def, Complex.conj_ofReal, map_zero, mul_zero, add_zero]
      push_cast; ring
    · rw [frustratedTriangle_groundEnergy]
      apply frustratedTriangle_mulVec_of_sum_zero
      simp only [frustratedGroundState1, add_zero]; push_cast; ring
    · rw [frustratedTriangle_groundEnergy]
      apply frustratedTriangle_mulVec_of_sum_zero
      simp only [frustratedGroundState2]; push_cast; ring
  · intro ψ hψ hnn
    have hge0 : 0 ≤ (⟪ψ, Matrix.toEuclideanCLM (𝕜 := ℂ) frustratedTriangle ψ⟫_ℂ).re := by
      rw [inner_toEuclideanCLM_eq_sum, Complex.re_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_nonneg fun j _ => ?_
      have hHre : frustratedTriangle i j = ((frustratedTriangle i j).re : ℂ) := by
        fin_cases i <;> fin_cases j <;> simp [frustratedTriangle]
      have hH0 : 0 ≤ (frustratedTriangle i j).re := by
        fin_cases i <;> fin_cases j <;> simp [frustratedTriangle]
      have hterm : (star (ψ.ofLp i) * frustratedTriangle i j * ψ.ofLp j).re =
          (frustratedTriangle i j).re * ((ψ.ofLp i).re * (ψ.ofLp j).re) := by
        calc (star (ψ.ofLp i) * frustratedTriangle i j * ψ.ofLp j).re
            = (((frustratedTriangle i j).re : ℂ) * (star (ψ.ofLp i) * ψ.ofLp j)).re := by
                congr 1; nth_rw 1 [hHre]; ring
          _ = (frustratedTriangle i j).re * (star (ψ.ofLp i) * ψ.ofLp j).re := by
                rw [Complex.re_ofReal_mul]
          _ = (frustratedTriangle i j).re * ((ψ.ofLp i).re * (ψ.ofLp j).re) := by
                simp [(hnn i).1, (hnn j).1]
      rw [hterm]
      exact mul_nonneg hH0 (mul_nonneg (hnn i).2 (hnn j).2)
    rw [frustratedTriangle_groundEnergy]
    linarith

/-! ### Witness 5: Concrete `UniformStoqVerifierFamily` and `StoqMA` inclusion witnesses -/

/-- Minimal 1-witness-qubit stoquastic verifier (`width = n + 1`, `witnessLength = 1`,
`plusAncillas = 0`, `gates = []`): on empty input `[]`, qubit `0` is the witness qubit itself, so
`X`-basis measurement accepts `|+⟩` with probability `1` and `|-⟩` with probability `0`. -/
@[expose] def trivialStoqVerifier : UniformStoqVerifierFamily where
  width n := n + 1
  witnessLength _ := 1
  plusAncillas _ := 0
  gates _ := []
  computableInPolyTime_width := by fun_prop
  computableInPolyTime_witnessLength := by fun_prop
  computableInPolyTime_plusAncillas := by fun_prop
  computableInPolyTime_gates := by fun_prop
  width_pos _ := Nat.succ_pos _
  layout_le _ := le_rfl
  isClassical _ _ hg := nomatch hg

/-- Concrete witness exercising `UniformStoqVerifierFamily.acceptProb_le_absState` and
`UniformStoqVerifierFamily.acceptProb_ge_half_of_nonneg` on `trivialStoqVerifier` and the empty
input `[]`, alongside `MA_subset_StoqMA` and `StoqMA_subset_QMA`. -/
theorem trivialStoqVerifier_witness :
    let ψ₀ : Qubits 1 := ket (fun _ => false)
    (1 / 2 : ℝ) ≤ trivialStoqVerifier.acceptProb [] ψ₀ ∧
    trivialStoqVerifier.acceptProb [] ψ₀ ≤ trivialStoqVerifier.acceptProb [] (absState ψ₀) ∧
    (∀ A : Set (List Bool), A ∈ MA (Function.Embedding.refl _) →
      A ∈ StoqMA (Function.Embedding.refl _) ∧ A ∈ QMA (Function.Embedding.refl _)) := by
  intro ψ₀
  have hnn : IsNonnegRealState ψ₀ := fun y => by
    simp only [ψ₀, ket_apply]
    split_ifs <;> simp
  refine ⟨trivialStoqVerifier.acceptProb_ge_half_of_nonneg [] ψ₀ hnn (norm_ket _),
    trivialStoqVerifier.acceptProb_le_absState [] ψ₀,
    fun A hA => ⟨MA_subset_StoqMA hA, StoqMA_subset_QMA (MA_subset_StoqMA hA)⟩⟩

end CslibFrontierTests.Computability.Complexity.Classes.StoqMA

end
