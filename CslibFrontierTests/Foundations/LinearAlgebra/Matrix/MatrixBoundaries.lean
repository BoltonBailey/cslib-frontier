/-
Copyright (c) 2026 Samuel Schlesinger, Aviv Bar Natan, Christian Reitwiessner,
Edward Lockhart, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Aviv Bar Natan, Christian Reitwiessner, Edward Lockhart, Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.LinearAlgebra.Matrix.AutonneTakagi
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Compound
import CslibFrontier.Foundations.LinearAlgebra.Matrix.GaussJordan
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PartialTranspose
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Pfaffian
import CslibFrontier.Foundations.LinearAlgebra.Matrix.QuadPTFMinimax
import CslibFrontier.Foundations.LinearAlgebra.Matrix.RectPermanent
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.SpikyRank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UpperTriangularQuadratic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Boundary and Executable Matrix Tests

Consolidated concrete executable (`decide`) and boundary/counterexample checks for:
- `Matrix.GaussJordan`: staged elimination and rank over `ZMod 2`.
- `Matrix.PartialTranspose`: asymmetric Kronecker factors distinguishing `partialTransposeRight`,
  `partialTransposeLeft`, and full transpose, plus Hermiticity preservation.
- `Matrix.Pfaffian` and `Pfaffian.Wick`: exact `4 × 4` Pfaffian/Cayley checks, Wick expansion,
  and characteristic-`2` (`ZMod 2`) nonzero-diagonal counterexamples.
- `Matrix.RectPermanent`: concrete `rectPerm`/`rectPermSurj` and Binet–Minc evaluations.
- `Matrix.UpperTriangularQuadratic`: canonical upper-triangular quadratic representatives over
  `ZMod 2` and `ℤ`, plus negative witnesses for dropping transpose or lower-triangular zeroing.
- `Matrix.Compound`: asymmetric `3 × 3` `compoundMatrix 2` minor check distinguishing an entry
  from its transpose (`-6` vs `-35`).
- `Matrix.QuadPTFMinimax`: concrete positive (`optQuadRatio = 1`, `minQuadSpecCorr = 1`) and
  negative (`¬ HasQuadPTF`) `QuadPTFCert` witnesses.
- `Cslib.ForMathlib.Matrix.spikyRank`: negative boundary witnesses showing why
  `[NonAssocSemiring K]` and `[Finite m]` are required for finite spiky decompositions (non-unital
  zero multiplication and infinite block-diagonal Sylvester–Hadamard), plus an exact
  `spikyRank M = 1` witness on `Fin 2 × ℕ`.
- `Matrix.AutonneTakagi`: explicit `2 × 2` Autonne–Takagi factorization of `!![0, 1; 1, 0]`,
  `exists_takagi` on non-Hermitian symmetric `!![0, I; I, 0]`, zero-matrix and `Fin 0`
  boundaries, and negative witness for Hermitian non-symmetric `!![1, I; -I, 1]`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.LinearAlgebra.MatrixBoundaries

section GaussJordan

open _root_.Matrix _root_.Matrix.GaussJordan

/-- A rank-`2` matrix over `ZMod 2`: the third row is the sum of the first two. -/
private def gf2Example : _root_.Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  !![1, 1, 0; 0, 1, 1; 1, 0, 1]

example : pivotRow gf2Example 0 = some 0 := by
  decide +kernel

example : reduce gf2Example = !![1, 0, 1; 0, 1, 1; 0, 0, 0] := by
  decide +kernel

example : gf2Example.rank = 2 := by
  rw [rank_eq_card_reduce_ne_zero]
  decide +kernel

example : reduce (1 : _root_.Matrix (Fin 3) (Fin 3) (ZMod 2)) = 1 := by
  decide +kernel

example : reduce !![(1 : ZMod 2), 1] = !![1, 1] ∧ (!![(1 : ZMod 2), 1]).rank = 1 := by
  refine ⟨by decide +kernel, ?_⟩
  rw [rank_eq_card_reduce_ne_zero]
  decide +kernel

example : stage gf2Example 0 2 0 = 0 := by
  rw [stage_apply_zmod_two]
  decide +kernel

end GaussJordan

section PartialTranspose

open _root_.Matrix Cslib.ForMathlib.Matrix
open scoped Kronecker _root_.Matrix

/-- Concrete asymmetric `2 × 2` Kronecker factors distinguish `partialTransposeRight`,
`partialTransposeLeft`, and full transpose `ᵀ`. -/
example :
    let A : _root_.Matrix (Fin 2) (Fin 2) ℤ := !![1, 2; 0, 3]
    let B : _root_.Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 0]
    partialTransposeRight (A ⊗ₖ B) (0, 1) (1, 0) = 2 ∧
    partialTransposeLeft (A ⊗ₖ B) (0, 1) (1, 0) = 0 ∧
    partialTransposeLeft (A ⊗ₖ B) (1, 0) (0, 1) = 2 ∧
    (A ⊗ₖ B)ᵀ (1, 0) (0, 1) = -2 ∧
    partialTransposeRight (A ⊗ₖ B) ≠ partialTransposeLeft (A ⊗ₖ B) ∧
    partialTransposeRight (A ⊗ₖ B) ≠ (A ⊗ₖ B)ᵀ ∧
    partialTransposeLeft (A ⊗ₖ B) ≠ (A ⊗ₖ B)ᵀ ∧
    (partialTransposeRight (A ⊗ₖ B)).trace = (A ⊗ₖ B).trace := by
  intro A B
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_,
    partialTransposeRight_trace (A ⊗ₖ B)⟩
  · intro h
    have h0 := congrFun (congrFun h (0, 1)) (1, 0)
    exact absurd h0 (by decide)
  · intro h
    have h0 := congrFun (congrFun h (0, 1)) (1, 0)
    exact absurd h0 (by decide)
  · intro h
    have h0 := congrFun (congrFun h (1, 0)) (0, 1)
    exact absurd h0 (by decide)

/-- A concrete symmetric `4 × 4` bipartite matrix preserves Hermiticity under both partial
transposes while differing from its partial transposes on off-diagonal blocks. -/
example :
    let E : _root_.Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 0, 0]
    let H : _root_.Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ := E ⊗ₖ Eᵀ + Eᵀ ⊗ₖ E
    H.IsHermitian ∧
    (partialTransposeRight H).IsHermitian ∧
    (partialTransposeLeft H).IsHermitian ∧
    partialTransposeRight H ≠ H := by
  intro E H
  have hH : H.IsHermitian := by
    ext ⟨i, j⟩ ⟨i', j'⟩
    fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;> decide
  refine ⟨hH, isHermitian_partialTransposeRight hH, isHermitian_partialTransposeLeft hH, ?_⟩
  intro h
  have h0 := congrFun (congrFun h (0, 0)) (1, 1)
  exact absurd h0 (by decide)

end PartialTranspose

section PfaffianAndWick

open _root_.Matrix Cslib.ForMathlib.Matrix Cslib.Pfaffian

private def alt4Int : _root_.Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℤ :=
  _root_.Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 1 => 2   | 1, 0 => -2
    | 0, 2 => 3   | 2, 0 => -3
    | 0, 3 => 5   | 3, 0 => -5
    | 1, 2 => 7   | 2, 1 => -7
    | 1, 3 => 11  | 3, 1 => -11
    | 2, 3 => 13  | 3, 2 => -13
    | _, _ => 0

private theorem pfaffian_alt4Int : pfaffian alt4Int = 28 := by
  simp only [pfaffian, show List.finRange (2 * 2) = [0, 1, 2, 3] from rfl,
    wick_cons, contract_cons, contract_nil, wick_nil]
  decide

example : pfaffian alt4Int = 28 ∧ alt4Int.det = 784 ∧
    pfaffian (alt4Int.submatrix (Equiv.swap 0 1) (Equiv.swap 0 1)) = -28 := by
  have hpf : pfaffian alt4Int = 28 := pfaffian_alt4Int
  have hskew : alt4Intᵀ = -alt4Int := by decide
  have hdiag : ∀ i : Fin (2 * 2), alt4Int i i = 0 := by decide
  have hsq := pfaffian_sq hskew hdiag
  rw [hpf] at hsq
  have hswap := pfaffian_submatrix_perm hskew (Equiv.swap (0 : Fin (2 * 2)) 1)
  rw [hpf, Equiv.Perm.sign_swap (by decide)] at hswap
  exact ⟨hpf, by omega, by simpa using hswap⟩

private def alt4ZMod2 : _root_.Matrix (Fin (2 * 2)) (Fin (2 * 2)) (ZMod 2) :=
  alt4Int.map (Int.castRingHom (ZMod 2))

example : pfaffian alt4ZMod2 = 0 ∧ alt4ZMod2.det = 0 ∧
    pfaffian (stdSkew (R := ZMod 2) 2) = 1 ∧ (stdSkew (R := ZMod 2) 2).det = 1 := by
  have hpf : pfaffian alt4ZMod2 = 0 := by
    rw [alt4ZMod2, pfaffian_map, pfaffian_alt4Int]
    decide
  have hskew : alt4ZMod2ᵀ = -alt4ZMod2 := by decide
  have hdiag : ∀ i : Fin (2 * 2), alt4ZMod2 i i = 0 := by decide
  have hsq := pfaffian_sq hskew hdiag
  rw [hpf] at hsq
  have hstd_pf : pfaffian (stdSkew (R := ZMod 2) 2) = 1 := pfaffian_stdSkew 2
  have hstd_sq := pfaffian_sq (stdSkew_transpose (R := ZMod 2) 2) (stdSkew_diag (R := ZMod 2) 2)
  rw [hstd_pf] at hstd_sq
  exact ⟨hpf, by simpa using hsq.symm, hstd_pf, by simpa using hstd_sq.symm⟩

/-- Boundary counterexample over `ZMod 2`: `I₂ᵀ = -I₂` without `∀ i, A i i = 0` violates
`Pf(I₂)² = det(I₂)` (`0 ≠ 1`). -/
example :
    ((1 : _root_.Matrix (Fin (2 * 1)) (Fin (2 * 1)) (ZMod 2))ᵀ =
      -(1 : _root_.Matrix (Fin (2 * 1)) (Fin (2 * 1)) (ZMod 2))) ∧
    pfaffian (1 : _root_.Matrix (Fin (2 * 1)) (Fin (2 * 1)) (ZMod 2)) ^ 2 ≠
      (1 : _root_.Matrix (Fin (2 * 1)) (Fin (2 * 1)) (ZMod 2)).det := by
  have hpf : pfaffian (1 : _root_.Matrix (Fin (2 * 1)) (Fin (2 * 1)) (ZMod 2)) = 0 := by
    simp only [pfaffian, show List.finRange (2 * 1) = [0, 1] from rfl, wick_pair]
    decide
  rw [hpf]
  decide

/-- Wick expansion of four entries matches the `4 × 4` Pfaffian formula. -/
example {α R : Type*} [CommRing R] (k : α → α → R) (a b c d : α) :
    wick k [a, b, c, d] = k a b * k c d - k a c * k b d + k a d * k b c := by
  simp only [wick_cons, contract_cons, contract_nil, wick_nil]
  ring

/-- Characteristic-`2` counterexample showing the zero-diagonal hypothesis of
`wick_eq_zero_of_not_nodup` cannot be dropped. -/
example : wick (fun _ _ : Unit => (1 : ZMod 2)) [(), ()] = 1 ∧
    ∀ x y : Unit, (fun _ _ : Unit => (1 : ZMod 2)) y x = -(fun _ _ : Unit => 1) x y :=
  ⟨wick_pair _ () (), by decide⟩

end PfaffianAndWick

section RectPermanent

open Equiv Equiv.Perm Finset _root_.Matrix Cslib.ForMathlib.Matrix

example : rectPerm !![(2 : ℤ), 3] = 5 ∧ rectPermSurj {0} !![(2 : ℤ), 3] = 2 := by
  refine ⟨by rw [rectPerm_eq_sum_injective]; decide, by rw [rectPermSurj_eq_sum_injective]; decide⟩

example : rectPerm !![(1 : ℤ), 2, 3; 4, 5, 6] = 58 ∧
    rectPermSurj {2} !![(1 : ℤ), 2, 3; 4, 5, 6] = 45 ∧
    rectPermSurj {0, 2} !![(1 : ℤ), 2, 3; 4, 5, 6] = 18 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [rectPerm_eq_sum_sign_prod_sameCycle]; decide
  · rw [rectPermSurj_eq_sum_sign_prod_sameCycle]; decide
  · rw [rectPermSurj_eq_sum_sign_prod_sameCycle]; decide

example : ∑ π : Perm (Fin 2), sign π • ∏ q : Quotient (SameCycle.setoid π),
      ∑ j, ∏ r with Quotient.mk _ r = q, !![(1 : ℤ), 2, 3; 4, 5, 6] r j = 58 := by
  decide

end RectPermanent

section UpperTriangularQuadratic

open _root_.Matrix Cslib.ForMathlib.Matrix

private def gf2Matrix : _root_.Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  !![1, 1, 1; 0, 0, 0; 1, 1, 1]

private def gf2ExpectedUpper : _root_.Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  !![1, 1, 0; 0, 0, 1; 0, 0, 1]

private def gf2WithoutTranspose : _root_.Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  !![1, 1, 1; 0, 0, 0; 0, 0, 1]

private def gf2WithoutZeroing : _root_.Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  !![1, 1, 0; 0, 0, 0; 0, 1, 1]

example :
    gf2Matrixᵀ ≠ gf2Matrix ∧
    upperQuadratic gf2Matrix = gf2ExpectedUpper ∧
    (upperQuadratic gf2Matrix).IsUpperTriangular ∧
    (upperQuadratic gf2Matrix).toQuadraticForm' = gf2Matrix.toQuadraticForm' ∧
    (upperQuadratic gf2Matrix).toQuadraticForm' ![1, 1, 1] = 0 ∧
    (upperQuadratic gf2Matrix).toQuadraticForm' ![0, 0, 1] = 1 := by
  refine ⟨by decide, by decide, isUpperTriangular_upperQuadratic gf2Matrix,
    toQuadraticForm'_upperQuadratic gf2Matrix, ?_, ?_⟩ <;>
    · rw [Cslib.ForMathlib.Matrix.toQuadraticForm'_apply]
      decide

/-- Uniqueness via `IsAlt` and via `toQuadraticForm'`. -/
example : gf2ExpectedUpper = upperQuadratic gf2Matrix := by
  refine eq_upperQuadratic_of_isUpperTriangular_of_toQuadraticForm'_eq (by decide) ?_
  ext v
  fin_cases v <;> decide

/-- Negative witness: dropping the transpose contribution changes the quadratic form. -/
example :
    gf2WithoutTranspose.IsUpperTriangular ∧
    gf2WithoutTranspose.toQuadraticForm' ≠ gf2Matrix.toQuadraticForm' ∧
    ¬ (_root_.Matrix.toLinearMap₂' (ZMod 2) (S₁ := ZMod 2) (S₂ := ZMod 2)
        (gf2WithoutTranspose - gf2Matrix)).IsAlt ∧
    gf2WithoutTranspose ≠ upperQuadratic gf2Matrix := by
  refine ⟨by decide, ?_, ?_, by decide⟩
  · intro h
    have hv := DFunLike.congr_fun h ![0, 1, 1]
    simp only [Cslib.ForMathlib.Matrix.toQuadraticForm'_apply] at hv
    exact absurd hv (by decide)
  · intro hAlt
    exact absurd (eq_upperQuadratic_of_isUpperTriangular_of_isAlt (by decide) hAlt) (by decide)

/-- Negative witness: dropping lower-triangular zeroing keeps the quadratic form but breaks
upper triangularity. -/
example :
    (_root_.Matrix.toLinearMap₂' (ZMod 2) (S₁ := ZMod 2) (S₂ := ZMod 2)
        (gf2WithoutZeroing - gf2Matrix)).IsAlt ∧
    gf2WithoutZeroing.toQuadraticForm' = gf2Matrix.toQuadraticForm' ∧
    ¬ gf2WithoutZeroing.IsUpperTriangular ∧
    gf2WithoutZeroing ≠ upperQuadratic gf2Matrix := by
  have hAlt : (_root_.Matrix.toLinearMap₂' (ZMod 2) (S₁ := ZMod 2) (S₂ := ZMod 2)
      (gf2WithoutZeroing - gf2Matrix)).IsAlt := by
    refine isAlt_toLinearMap₂'_iff.mpr ⟨by decide, by decide⟩
  refine ⟨hAlt, toQuadraticForm'_eq_iff_isAlt_toLinearMap₂'_sub.mpr hAlt, by decide, by decide⟩

/-- Characteristic-zero concrete check over `ℤ`. -/
example :
    let A : _root_.Matrix (Fin 3) (Fin 3) ℤ := !![1, 2, -1; 3, 4, 5; 0, -2, 7]
    upperQuadratic A = !![1, 5, -1; 0, 4, 3; 0, 0, 7] ∧
    upperQuadratic (upperQuadratic A) = upperQuadratic A ∧
    (upperQuadratic A).toQuadraticForm' = A.toQuadraticForm' := by
  intro A
  refine ⟨by decide, upperQuadratic_upperQuadratic A, toQuadraticForm'_upperQuadratic A⟩

end UpperTriangularQuadratic

section Compound

open _root_.Matrix

private theorem coe_ofFinEmbEquiv_symm_pair {a b : Fin 3} (hab : a < b)
    (hc : ({a, b} : Finset (Fin 3)).card = 2) :
    (Set.powersetCard.ofFinEmbEquiv.symm ⟨{a, b}, hc⟩ : Fin 2 → Fin 3) = ![a, b] := by
  have hf : StrictMono (![a, b] : Fin 2 → Fin 3) := fun i j h => by
    fin_cases i <;> fin_cases j <;> simp_all
  let e : Fin 2 ↪o Fin 3 := OrderEmbedding.ofStrictMono ![a, b] hf
  have hS : (⟨{a, b}, hc⟩ : Set.powersetCard (Fin 3) 2) = Set.powersetCard.ofFinEmbEquiv e := by
    apply Subtype.ext
    ext x
    simp [e, Set.powersetCard.ofFinEmbEquiv, Fin.exists_fin_two, eq_comm]
  rw [hS, Equiv.symm_apply_apply]
  rfl

/-- Concrete asymmetric `compoundMatrix 2` boundary check on a non-diagonal `3 × 3` integer matrix:
the `({0, 2}, {1, 2})` minor of `!![1, 2, 3; 0, 4, 5; 7, 8, 9]` is `2 * 9 - 3 * 8 = -6` (vs `-35`
for the transposed indices). -/
example :
    let M : _root_.Matrix (Fin 3) (Fin 3) ℤ := !![1, 2, 3; 0, 4, 5; 7, 8, 9]
    let S : Set.powersetCard (Fin 3) 2 :=
      ⟨{0, 2}, show ({0, 2} : Finset (Fin 3)).card = 2 by decide⟩
    let T : Set.powersetCard (Fin 3) 2 :=
      ⟨{1, 2}, show ({1, 2} : Finset (Fin 3)).card = 2 by decide⟩
    M.compoundMatrix 2 S T = -6 := by
  intro M S T
  rw [compoundMatrix, coe_ofFinEmbEquiv_symm_pair (by decide) _,
    coe_ofFinEmbEquiv_symm_pair (by decide) _, det_fin_two]
  simp [M]

end Compound

section QuadPTFMinimax

open _root_.Matrix Cslib.BitString Cslib.QuadPTF Convexity Finset
open scoped MatrixOrder

/-- Positive witness for `QuadPTFCert`: `id : Bool → Bool` over `Φ b = ![1, signVal b]` achieves
exact minimax ratio `optQuadRatio Φ id = 1` and `minQuadSpecCorr Φ id = 1`. -/
example :
    let boolFeature : Bool → (Fin 2 → ℝ) := fun b => ![1, signVal b]
    HasQuadPTF boolFeature id ∧
      optQuadRatio boolFeature id = 1 ∧ minQuadSpecCorr boolFeature id = 1 := by
  intro boolFeature
  let P : _root_.Matrix (Fin 2) (Fin 2) ℝ := vecMulVec ![1, 1] ![1, 1]
  let Q : _root_.Matrix (Fin 2) (Fin 2) ℝ := vecMulVec ![1, -1] ![1, -1]
  have hP : P.PosSemidef := by
    simpa [P] using _root_.Matrix.posSemidef_vecMulVec_self_star ![(1 : ℝ), 1]
  have hQ : Q.PosSemidef := by
    simpa [Q] using _root_.Matrix.posSemidef_vecMulVec_self_star ![(1 : ℝ), -1]
  have hB : -(P + Q) ≤ P - Q ∧ P - Q ≤ P + Q := by
    rw [_root_.Matrix.le_iff, _root_.Matrix.le_iff]
    constructor
    · rw [sub_neg_eq_add, show (P - Q) + (P + Q) = (2 : ℝ) • P by
        ext i j
        simp
        ring]
      exact hP.smul (by norm_num)
    · rw [show P + Q - (P - Q) = (2 : ℝ) • Q by
        ext i j
        simp
        ring]
      exact hQ.smul (by norm_num)
  have hm : ∀ b : Bool, 0 < signVal (id b) * (boolFeature b ⬝ᵥ ((P - Q) *ᵥ boolFeature b)) := by
    intro b
    cases b <;> simp [P, Q, boolFeature, dotProduct, mulVec, Fin.sum_univ_two]
  have hr : ∀ b : Bool,
      boolFeature b ⬝ᵥ ((P + Q) *ᵥ boolFeature b) ≤
        1 * (signVal (id b) * (boolFeature b ⬝ᵥ ((P - Q) *ᵥ boolFeature b))) := by
    intro b
    cases b <;> simp [P, Q, boolFeature, dotProduct, mulVec, Fin.sum_univ_two]
  obtain ⟨cert⟩ := quadPTFCert_of_loewner hB.1 hB.2 hm hr
  have hhas : HasQuadPTF boolFeature id := ⟨1, le_rfl, ⟨cert⟩⟩
  have hopt_le : optQuadRatio boolFeature id ≤ 1 :=
    optQuadRatio_le_of_cert le_rfl ⟨cert⟩
  have hle_opt : 1 ≤ optQuadRatio boolFeature id :=
    le_optQuadRatio ⟨1, le_rfl, ⟨cert⟩⟩ fun _ hρ _ => hρ
  have hmin_ge : 1 ≤ minQuadSpecCorr boolFeature id := by
    obtain ⟨μ₀, -, heq⟩ := exists_isMin_quadSpecCorr boolFeature id
    rw [heq]
    simpa using weak_duality_quadPTF cert μ₀
  have hmin_le : minQuadSpecCorr boolFeature id ≤ 1 := (minQuadSpecCorr_mem_Icc _ _).2
  exact ⟨hhas, le_antisymm hopt_le hle_opt, le_antisymm hmin_le hmin_ge⟩

/-- Negative witness: `id : Bool → Bool` over constant `Φ _ _ = 1` has zero signed correlation
under uniform `μ`, so `¬ HasQuadPTF (fun _ _ => 1) id`. -/
example : ¬ HasQuadPTF (fun (_ : Bool) (_ : Fin 1) => (1 : ℝ)) id := by
  rw [hasQuadPTF_iff_forall_signedCorrMatrix_ne_zero]
  push Not
  refine ⟨StdSimplex.ofFintype (fun _ => 1 / 2) (fun _ => by norm_num) (by norm_num), ?_⟩
  ext i j
  fin_cases i
  fin_cases j
  simp [signedCorrMatrix, _root_.Matrix.gramMatrix, StdSimplex.weights_ofFintype, vecMulVec]

end QuadPTFMinimax

/-! ### `Cslib.ForMathlib.Matrix.spikyRank` boundary witnesses -/

section SpikyRank

open Matrix Cslib.ForMathlib.Matrix

/-- Negative boundary witness (non-unital scalars): with zero multiplication `a * b = 0` on `ℤ`,
the nonzero `1 × 1` matrix `[[1]]` admits no finite spiky decomposition (explaining why
`Cslib.ForMathlib.Matrix.spikyRank` requires `[NonAssocSemiring K]` rather than bare
`[AddCommMonoid K] [Mul K]`). -/
example :
    let zeroMul : Mul ℤ := ⟨fun _ _ => 0⟩
    let A : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ => 1
    A ≠ 0 ∧ ¬ ∃ (k : ℕ) (S : Fin k → SpikyMatrix (Fin 1) (Fin 1) ℤ),
      (∑ t, @SpikyMatrix.toMatrix (Fin 1) (Fin 1) ℤ zeroMul _ (S t)) = A := by
  intro zeroMul A
  refine ⟨fun h => one_ne_zero (congrFun (congrFun h 0) 0), ?_⟩
  rintro ⟨k, S, hS⟩
  have hzero : ∀ t : Fin k, @SpikyMatrix.toMatrix (Fin 1) (Fin 1) ℤ zeroMul _ (S t) 0 0 = 0 :=
    fun t => by
      simp only [SpikyMatrix.toMatrix_apply]
      split_ifs <;> rfl
  have h0 := congrFun (congrFun hS 0) 0
  rw [Matrix.sum_apply] at h0
  simp only [hzero, Finset.sum_const_zero] at h0
  exact one_ne_zero h0.symm

/-- Negative boundary witness (infinite row index): the infinite block-diagonal Sylvester–Hadamard
matrix over `ℚ` admits no finite spiky decomposition (explaining why
`Cslib.ForMathlib.Matrix.spikyRank` requires `[Finite m]`). -/
example :
    ¬ ∃ (k : ℕ)
      (S : Fin k → SpikyMatrix (Σ d : ℕ, Fin (2 ^ d)) (Σ d : ℕ, Fin (2 ^ d)) ℚ),
      (∑ t, (S t).toMatrix) =
        Matrix.of fun p q =>
          if h : p.1 = q.1 then sylvesterHadamard ℚ p.1 p.2 (h ▸ q.2) else 0 := by
  rintro ⟨k, S, hS⟩
  let d := 6 * k + 1
  let ι : Fin (2 ^ d) → (Σ r : ℕ, Fin (2 ^ r)) := fun i => ⟨d, i⟩
  have hsub : (∑ t : Fin k, ((S t).submatrix ι ι).toMatrix) = sylvesterHadamard ℚ d := by
    ext i j
    have hij := congrFun (congrFun hS (ι i)) (ι j)
    simpa only [Matrix.sum_apply, SpikyMatrix.toMatrix_submatrix, Matrix.submatrix_apply,
      Matrix.of_apply, ι, ↓reduceDIte] using hij
  have hle : spikyRank (sylvesterHadamard ℚ d) ≤ k :=
    spikyRank_le_of_sum_eq (fun t => (S t).submatrix ι ι) hsub
  have hge : d ≤ 6 * spikyRank (sylvesterHadamard ℚ d) := sylvesterHadamard_spikyRank_ge ℚ d
  omega

/-- Positive boundary witness (finite rows, infinite columns): the nonzero rank-1 spiky matrix
`M i j = (i + 1) * (j + 1)` on `Fin 2 × ℕ` over `ℚ` has exact `spikyRank M = 1` (distinguishing it
from `0`). -/
example :
    spikyRank (Matrix.of fun (i : Fin 2) (j : ℕ) => ((i.val + 1) * (j + 1) : ℚ)) = 1 := by
  let M : Matrix (Fin 2) ℕ ℚ := Matrix.of fun i j => ((i.val + 1) * (j + 1) : ℚ)
  have hspiky : IsSpiky M :=
    ⟨⟨fun _ => 0, fun _ => 0, fun i => (i.val + 1 : ℚ), fun j => (j + 1 : ℚ)⟩, by
      ext i j
      simp [M, SpikyMatrix.toMatrix_apply]⟩
  have hle : spikyRank M ≤ 1 := spikyRank_le_one_of_isSpiky hspiky
  have hne : M ≠ 0 := fun h => by
    have h0 := congrFun (congrFun h 0) 0
    simp [M] at h0
  have hpos : 0 < spikyRank M :=
    Nat.pos_of_ne_zero fun hz => hne (spikyRank_eq_zero_iff.mp hz)
  exact le_antisymm hle hpos

end SpikyRank

section AutonneTakagi

open _root_.Matrix

/-- Concrete `2 × 2` Autonne–Takagi witness for the swap matrix `A = !![0, 1; 1, 0]` with explicit
unitary `U = (1 / √2) • !![1, I; 1, -I]` and Takagi values `d = ![1, 1]`, checking `A.IsSymm`,
unitarity of `U`, factorization `A = U * diagonal d * Uᵀ`, Frobenius norm squared `2`,
`A.traceNorm = 2`, `‖A.det‖ = 1`, `A.rank = 2`, and `(A * Aᴴ * A).traceNorm = 2`. -/
example :
    let A : _root_.Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), 1; 1, 0]
    let U : _root_.Matrix (Fin 2) (Fin 2) ℂ :=
      ((Real.sqrt 2)⁻¹ : ℂ) • !![(1 : ℂ), Complex.I; 1, -Complex.I]
    let d : Fin 2 → ℝ := ![1, 1]
    A.IsSymm ∧
    U ∈ unitaryGroup (Fin 2) ℂ ∧
    A = U * _root_.Matrix.diagonal (fun i => (d i : ℂ)) * Uᵀ ∧
    ∑ i, ∑ j, ‖A i j‖ ^ 2 = 2 ∧
    A.traceNorm = 2 ∧
    ‖A.det‖ = 1 ∧
    A.rank = 2 ∧
    (A * Aᴴ * A).traceNorm = 2 := by
  intro A U d
  have hSymm : A.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hsq2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hU : U ∈ unitaryGroup (Fin 2) ℂ := by
    rw [_root_.Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, _root_.Matrix.mul_apply, _root_.Matrix.star_apply, Fin.sum_univ_two,
        ← Complex.ofReal_inv] <;>
      ring_nf <;>
      norm_num [hsq2]
  have hEq : A = U * _root_.Matrix.diagonal (fun i => (d i : ℂ)) * Uᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, U, d, _root_.Matrix.mul_apply, _root_.Matrix.vecMul_diagonal, Fin.sum_univ_two,
        ← Complex.ofReal_inv] <;>
      ring_nf <;>
      norm_num [hsq2]
  have hd : ∀ i, 0 ≤ d i := fun i => by fin_cases i <;> norm_num [d]
  have hFrob : ∑ i, ∑ j, ‖A i j‖ ^ 2 = 2 := by
    rw [← Cslib.ForMathlib.Matrix.takagi_sum_sq_eq_frobenius hU hEq]
    norm_num [d, Fin.sum_univ_two]
  have hTrNorm : A.traceNorm = 2 := by
    rw [Cslib.ForMathlib.Matrix.takagi_traceNorm_eq_sum hU hd hEq]
    norm_num [d, Fin.sum_univ_two]
  have hDet : ‖A.det‖ = 1 := by
    rw [Cslib.ForMathlib.Matrix.takagi_norm_det hU hd hEq]
    simp [d, Fin.prod_univ_two]
  have hRank : A.rank = 2 := by
    rw [Cslib.ForMathlib.Matrix.takagi_rank hU hd hEq]
    have hfilt : (Finset.univ.filter fun i : Fin 2 => 0 < d i) = Finset.univ := by
      ext i
      fin_cases i <;> simp [d]
    rw [hfilt, Finset.card_fin]
  have hSch3 : (A * Aᴴ * A).traceNorm = 2 := by
    rw [Cslib.ForMathlib.Matrix.takagi_traceNorm_mul_conjTranspose_mul hU hd hEq]
    norm_num [d, Fin.sum_univ_two]
  exact ⟨hSymm, hU, hEq, hFrob, hTrNorm, hDet, hRank, hSch3⟩

/-- Non-Hermitian complex symmetric matrix `B = !![0, I; I, 0]`: `B.IsSymm` holds,
`¬ B.IsHermitian`, and `Cslib.ForMathlib.Matrix.IsSymm.exists_takagi` yields a unitary `U` and
Takagi values `d` with `d 0 = 1 ∧ d 1 = 1`, `B.traceNorm = 2`, `B.rank = 2`, `‖B.det‖ = 1`, and
`∑ i, ∑ j, ‖B i j‖ ^ 2 = 2`. -/
example :
    let B : _root_.Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), Complex.I; Complex.I, 0]
    B.IsSymm ∧ ¬ B.IsHermitian ∧
    (∃ U ∈ unitaryGroup (Fin 2) ℂ, ∃ d : Fin 2 → ℝ,
      B = U * _root_.Matrix.diagonal (fun i => (d i : ℂ)) * Uᵀ ∧ d 0 = 1 ∧ d 1 = 1) ∧
    B.traceNorm = 2 ∧ B.rank = 2 ∧ ‖B.det‖ = 1 ∧ ∑ i, ∑ j, ‖B i j‖ ^ 2 = 2 := by
  intro B
  have hSymm : B.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hNotHerm : ¬ B.IsHermitian := by
    intro hH
    have h01 := congrArg Complex.im (hH.apply 0 1)
    norm_num [B] at h01
  have hdet : ‖B.det‖ = 1 := by simp [B, _root_.Matrix.det_fin_two]
  have hfrob : ∑ i, ∑ j, ‖B i j‖ ^ 2 = 2 := by norm_num [B, Fin.sum_univ_two]
  obtain ⟨U, d, hU, hd, hB⟩ := Cslib.ForMathlib.Matrix.IsSymm.exists_takagi hSymm
  have hprod : d 0 * d 1 = 1 := by
    simpa [Fin.prod_univ_two, hdet] using
      (Cslib.ForMathlib.Matrix.takagi_norm_det hU hd hB).symm
  have hsq : d 0 ^ 2 + d 1 ^ 2 = 2 := by
    simpa [Fin.sum_univ_two] using
      (Cslib.ForMathlib.Matrix.takagi_sum_sq_eq_frobenius hU hB).trans hfrob
  have hdiff : (d 0 - d 1) ^ 2 = 0 := by
    calc
      (d 0 - d 1) ^ 2 = d 0 ^ 2 + d 1 ^ 2 - 2 * (d 0 * d 1) := by ring
      _ = 0 := by rw [hsq, hprod]; norm_num
  have heq : d 0 = d 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff)
  have hsq1 : d 0 ^ 2 = 1 := by
    calc
      d 0 ^ 2 = d 0 * d 1 := by rw [pow_two, ← heq]
      _ = 1 := hprod
  have hd0 : d 0 = 1 := by
    rcases sq_eq_one_iff.mp hsq1 with h | h
    · exact h
    · exact absurd (h ▸ hd 0) (by norm_num)
  have hd1 : d 1 = 1 := heq.symm.trans hd0
  have hTrNorm : B.traceNorm = 2 := by
    rw [Cslib.ForMathlib.Matrix.takagi_traceNorm_eq_sum hU hd hB, Fin.sum_univ_two, hd0, hd1]
    norm_num
  have hRank : B.rank = 2 := by
    rw [Cslib.ForMathlib.Matrix.takagi_rank hU hd hB]
    have hfilt : (Finset.univ.filter fun i : Fin 2 => 0 < d i) = Finset.univ := by
      ext i
      fin_cases i <;> simp [hd0, hd1]
    rw [hfilt, Finset.card_fin]
  exact ⟨hSymm, hNotHerm, ⟨U, hU, d, hB, hd0, hd1⟩, hTrNorm, hRank, hdet, hfrob⟩

/-- Negative and boundary witnesses: Hermitian non-symmetric `!![1, I; -I, 1]` fails `IsSymm` and
admits no Autonne–Takagi factorization, the zero matrix `0 : Matrix (Fin 2) (Fin 2) ℂ` has rank
`0`, trace norm `0`, and determinant `0`, and `Cslib.ForMathlib.Matrix.IsSymm.exists_takagi` holds
on `Fin 0`. -/
example :
    let C : _root_.Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), Complex.I; -Complex.I, 1]
    let Z : _root_.Matrix (Fin 2) (Fin 2) ℂ := 0
    C.IsHermitian ∧ ¬ C.IsSymm ∧
    (¬ ∃ U ∈ unitaryGroup (Fin 2) ℂ, ∃ d : Fin 2 → ℝ,
      C = U * _root_.Matrix.diagonal (fun i => (d i : ℂ)) * Uᵀ) ∧
    Z.IsSymm ∧ Z.rank = 0 ∧ Z.traceNorm = 0 ∧ ‖Z.det‖ = 0 ∧
    (∃ (U : _root_.Matrix (Fin 0) (Fin 0) ℂ) (d : Fin 0 → ℝ),
      U ∈ unitaryGroup (Fin 0) ℂ ∧ (∀ i : Fin 0, 0 ≤ d i) ∧
      (0 : _root_.Matrix (Fin 0) (Fin 0) ℂ) =
        U * _root_.Matrix.diagonal (fun i => (d i : ℂ)) * Uᵀ) := by
  intro C Z
  have hCH : C.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [C]
  have hCS : ¬ C.IsSymm := by
    intro hS
    have h01 := congrArg Complex.im (hS.apply 0 1)
    norm_num [C] at h01
  have hCno : ¬ ∃ U ∈ unitaryGroup (Fin 2) ℂ, ∃ d : Fin 2 → ℝ,
      C = U * _root_.Matrix.diagonal (fun i => (d i : ℂ)) * Uᵀ := by
    rintro ⟨U, d, _, hEq⟩
    apply hCS
    rw [hEq, _root_.Matrix.IsSymm, _root_.Matrix.transpose_mul, _root_.Matrix.transpose_mul,
      _root_.Matrix.transpose_transpose, _root_.Matrix.diagonal_transpose, _root_.Matrix.mul_assoc]
  have hZ : Z.IsSymm := by ext i j; simp [Z]
  have hFin0 := Cslib.ForMathlib.Matrix.IsSymm.exists_takagi
    (_root_.Matrix.IsSymm.ext (A := (0 : _root_.Matrix (Fin 0) (Fin 0) ℂ)) fun i => Fin.elim0 i)
  exact ⟨hCH, hCS, hCno, hZ, by simp [Z], _root_.Matrix.traceNorm_zero, by simp [Z], hFin0⟩

end AutonneTakagi

end CslibFrontierTests.Foundations.LinearAlgebra.MatrixBoundaries
