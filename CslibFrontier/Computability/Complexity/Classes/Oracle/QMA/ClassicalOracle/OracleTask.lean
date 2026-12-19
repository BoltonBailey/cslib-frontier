/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.HadamardTransform
public import Mathlib.Analysis.Matrix.PosDef
import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.OperatorBound
import CslibFrontier.Foundations.Quantum.TableRegister
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Forrelation Task and Classical Oracle Encoding

This module defines the Spectral Forrelation operators, promise predicates, and classical-oracle
language encoding of [Bostanci, Haferkamp, Nirkhe, and
Zhandry][BostanciHaferkampNirkheZhandry2026], Sections 5.4, 7, and 14:

* **Spectral Forrelation operators (`indicatorProj`, `forrelationOp`,
  `spectralForrelationMatrix`):** for Boolean indicator functions `S, U : BitString n → Bool`, the
  operator `Π_U H^{⊗ n} Π_S` has squared norm equal to the quadratic form of the Hermitian matrix
  `M^{S, U} = Π_S H^{⊗ n} Π_U H^{⊗ n} Π_S`.
* **Promise predicates (`IsAtLeastForrelated`, `IsAtMostForrelated`, `IsStrongYesInstance`):**
  spectral-norm thresholds and strong-yes robustness under subsets `Δ ⊆ S` of size at most `v`.
* **Classical oracle encoding (`oracleS`, `oracleU`, `plantSU`, `IsSpectralForrelationOracle`,
  `spectralForrelationLanguage`):** encodes length-`n` pairs `(S_n, U_n)` into a single classical
  language `A : Set (List Bool)` via `false :: x ∈ A ↔ S_n x = true` and
  `true :: y ∈ A ↔ U_n y = true`, defining the unary promise language
  `L^A = {1^n | n ≥ 1 ∧ (S_n, U_n) is at least 59/100-spectrally Forrelated}`.

## Main definitions

* `Cslib.Complexity.ClassicalOracleQMA.indicatorProj`,
  `Cslib.Complexity.ClassicalOracleQMA.forrelationOp`,
  `Cslib.Complexity.ClassicalOracleQMA.spectralForrelationMatrix`.
* `Cslib.Complexity.ClassicalOracleQMA.IsAtLeastForrelated`,
  `Cslib.Complexity.ClassicalOracleQMA.IsAtMostForrelated`,
  `Cslib.Complexity.ClassicalOracleQMA.IsStrongYesInstance`.
* `Cslib.Complexity.ClassicalOracleQMA.oracleS`, `Cslib.Complexity.ClassicalOracleQMA.oracleU`,
  `Cslib.Complexity.ClassicalOracleQMA.plantSU`,
  `Cslib.Complexity.ClassicalOracleQMA.IsSpectralForrelationOracle`,
  `Cslib.Complexity.ClassicalOracleQMA.spectralForrelationLanguage`.

## References

* [J. Bostanci, J. Haferkamp, C. Nirkhe, and M. Zhandry, *Separating QMA from QCMA with a
  Classical Oracle*][BostanciHaferkampNirkheZhandry2026], Sections 5.4, 7, and 14
-/

public section

namespace Cslib.Complexity.ClassicalOracleQMA

open Finset Matrix Cslib.BitString Cslib.Quantum Cslib.Quantum.CompressedOracle
open scoped BigOperators InnerProductSpace

/-! ### Spectral Forrelation matrices and promise predicates -/

section ForrelationPredicates

/-- Diagonal subset projector `Π_S = ∑_{x : S x} |x⟩⟨x|` on `BitString n`. -/
@[expose] def indicatorProj {n : ℕ} (S : BitString n → Bool) :
    Matrix (BitString n) (BitString n) ℂ :=
  diagonal fun x => if S x then (1 : ℂ) else 0

theorem indicatorProj_isHermitian {n : ℕ} (S : BitString n → Bool) :
    (indicatorProj S).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, indicatorProj, diagonal_apply]
  by_cases h : x = y
  · subst h
    cases S x <;> simp
  · simp [h, Ne.symm h]

private theorem indicatorProj_mul_self {n : ℕ} (S : BitString n → Bool) :
    indicatorProj S * indicatorProj S = indicatorProj S := by
  simp only [indicatorProj, diagonal_mul_diagonal]
  congr 1
  funext x
  cases S x <;> simp

/-- The Forrelation operator `Π_U H^{⊗ n} Π_S` on `n`-qubit states. -/
@[expose] noncomputable def forrelationOp {n : ℕ} (S U : BitString n → Bool) :
    Matrix (BitString n) (BitString n) ℂ :=
  indicatorProj U * hadamardN n * indicatorProj S

/-- The Hermitian Spectral Forrelation matrix `M^{S, U} = Π_S H^{⊗ n} Π_U H^{⊗ n} Π_S`. -/
@[expose] noncomputable def spectralForrelationMatrix {n : ℕ} (S U : BitString n → Bool) :
    Matrix (BitString n) (BitString n) ℂ :=
  indicatorProj S * hadamardN n * indicatorProj U * hadamardN n * indicatorProj S

private theorem spectralForrelationMatrix_eq_conjTranspose_mul {n : ℕ} (S U : BitString n → Bool) :
    spectralForrelationMatrix S U = (forrelationOp S U)ᴴ * forrelationOp S U := by
  simp only [forrelationOp, spectralForrelationMatrix, conjTranspose_mul,
    (indicatorProj_isHermitian S).eq, (indicatorProj_isHermitian U).eq,
    (hadamardN_isHermitian n).eq, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (indicatorProj U) (indicatorProj U), indicatorProj_mul_self]

/-- The squared norm `‖Π_U H^{⊗ n} Π_S ψ‖^2` equals the quadratic form `Re ⟨ψ, M^{S, U} ψ⟩`. -/
theorem norm_sq_forrelationOp_eq_re_inner {n : ℕ} (S U : BitString n → Bool)
    (ψ : EuclideanSpace ℂ (BitString n)) :
    ‖(forrelationOp S U).toEuclideanLin ψ‖ ^ 2 =
      (⟪ψ, (spectralForrelationMatrix S U).toEuclideanLin ψ⟫_ℂ).re := by
  have h1 : (⟪(forrelationOp S U).toEuclideanLin ψ, (forrelationOp S U).toEuclideanLin ψ⟫_ℂ).re =
      ‖(forrelationOp S U).toEuclideanLin ψ‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    norm_cast
  rw [← h1, inner_toEuclideanLin_left, ← toEuclideanLin_mul_apply,
    ← spectralForrelationMatrix_eq_conjTranspose_mul]

/-- Entrywise formula for `H^{⊗ n} D H^{⊗ n}` when `D` is diagonal. -/
theorem hadamardN_mul_diagonal_mul_hadamardN_apply {n : ℕ} (d : BitString n → ℝ)
    (x x' : BitString n) :
    (hadamardN n * diagonal (fun y => (d y : ℂ)) * hadamardN n) x x' =
      ((((2 : ℝ) ^ n)⁻¹ *
        ∑ y : BitString n, d y * signVal ((x + x') ⬝ᵥ y) : ℝ) : ℂ) := by
  rw [Matrix.mul_apply]
  have hsqrt : ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ =
      ((2 : ℝ) ^ n)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mul_diagonal, hadamardN_apply, hadamardN_apply]
  have hsign : signVal (x ⬝ᵥ y) * signVal (y ⬝ᵥ x') = signVal ((x + x') ⬝ᵥ y) := by
    rw [dotProduct_comm y x', ← signVal_xor, add_dotProduct]
    rfl
  rw [← hsqrt, ← hsign]
  push_cast
  ring

/-- Explicit entries of `M^{S, U} = Π_S H^{⊗ n} Π_U H^{⊗ n} Π_S`. -/
theorem spectralForrelationMatrix_apply {n : ℕ} (S U : BitString n → Bool) (x x' : BitString n) :
    spectralForrelationMatrix S U x x' =
      if S x && S x' then
        ((((2 : ℝ) ^ n)⁻¹ *
          ∑ y : BitString n, (if U y then (1 : ℝ) else 0) * signVal ((x + x') ⬝ᵥ y) : ℝ) : ℂ)
      else 0 := by
  have hreassoc : spectralForrelationMatrix S U =
      indicatorProj S *
        (hadamardN n * diagonal (fun y => ((if U y then (1 : ℝ) else 0 : ℝ) : ℂ)) * hadamardN n) *
        indicatorProj S := by
    simp only [spectralForrelationMatrix, indicatorProj, Matrix.mul_assoc]
    congr 2
    congr 1
    congr 1
    funext y
    cases U y <;> simp
  rw [hreassoc]
  simp only [indicatorProj, diagonal_mul, mul_diagonal]
  rw [hadamardN_mul_diagonal_mul_hadamardN_apply]
  cases S x <;> cases S x' <;> simp

/-- `(S, U)` is at least `t`-spectrally Forrelated if `‖Π_U H^{⊗ n} Π_S‖^2 ≥ t`
([BostanciHaferkampNirkheZhandry2026], Section 5.4 / Definition 5.7). -/
@[expose] def IsAtLeastForrelated {n : ℕ} (t : ℝ) (S U : BitString n → Bool) : Prop :=
  ∃ ψ : EuclideanSpace ℂ (BitString n), ‖ψ‖ = 1 ∧ t ≤ ‖(forrelationOp S U).toEuclideanLin ψ‖ ^ 2

/-- `(S, U)` is at most `t`-spectrally Forrelated if `‖Π_U H^{⊗ n} Π_S‖^2 ≤ t`
([BostanciHaferkampNirkheZhandry2026], Section 5.4 / Definition 5.7). -/
@[expose] def IsAtMostForrelated {n : ℕ} (t : ℝ) (S U : BitString n → Bool) : Prop :=
  ∀ ψ : EuclideanSpace ℂ (BitString n), ‖ψ‖ = 1 → ‖(forrelationOp S U).toEuclideanLin ψ‖ ^ 2 ≤ t

/-- `(S, U)` is a `(t₁, t₂, v)`-strong yes instance if `(S, U)` is at least `t₂`-spectrally
Forrelated and every subset `Δ ⊆ S` of size at most `v` is at most `t₁`-spectrally Forrelated with
`U` ([BostanciHaferkampNirkheZhandry2026], Definition 7.1). -/
@[expose] def IsStrongYesInstance {n : ℕ} (t₁ t₂ : ℝ) (v : ℕ) (S U : BitString n → Bool) : Prop :=
  IsAtLeastForrelated t₂ S U ∧
    ∀ Δ : BitString n → Bool,
      (∀ x, Δ x = true → S x = true) →
      (univ.filter fun x => Δ x = true).card ≤ v →
      IsAtMostForrelated t₁ Δ U

theorem not_isAtLeastForrelated_and_isAtMostForrelated {n : ℕ} {t₁ t₂ : ℝ} (ht : t₁ < t₂)
    {S U : BitString n → Bool} :
    ¬(IsAtLeastForrelated t₂ S U ∧ IsAtMostForrelated t₁ S U) := by
  rintro ⟨⟨ψ, hψ, hge⟩, hle⟩
  linarith [hle ψ hψ]

theorem isAtMostForrelated_false {n : ℕ} {t : ℝ} (ht : 0 ≤ t) (U : BitString n → Bool) :
    IsAtMostForrelated t (fun _ => false) U := by
  intro ψ _
  have hzero : forrelationOp (fun _ => false) U = 0 := by
    simp only [forrelationOp, indicatorProj]
    have hdiag : (diagonal fun _ : BitString n => if false = true then (1 : ℂ) else 0) = 0 := by
      ext x y
      simp [diagonal_apply]
    rw [hdiag, Matrix.mul_zero]
  rw [hzero, map_zero, LinearMap.zero_apply, norm_zero, zero_pow (by norm_num)]
  exact ht

theorem isAtLeastForrelated_true {n : ℕ} {t : ℝ} (ht : t ≤ 1) :
    IsAtLeastForrelated (n := n) t (fun _ => true) (fun _ => true) := by
  refine ⟨ket (0 : BitString n), norm_ket _, ?_⟩
  have h1 : indicatorProj (fun _ : BitString n => true) = 1 := by
    ext x y
    simp [indicatorProj, diagonal_apply, Matrix.one_apply]
  have hH : forrelationOp (fun _ : BitString n => true) (fun _ : BitString n => true) =
      hadamardN n := by
    simp [forrelationOp, h1]
  rw [hH, norm_toEuclideanLin_of_mem_unitaryGroup (hadamardN_mem_unitaryGroup n), norm_ket, one_pow]
  exact ht

theorem IsStrongYesInstance.mono {n : ℕ} {t₁ t₁' t₂ t₂' : ℝ} {v : ℕ} {S U : BitString n → Bool}
    (h : IsStrongYesInstance t₁ t₂ v S U) (h1 : t₁ ≤ t₁') (h2 : t₂' ≤ t₂) :
    IsStrongYesInstance t₁' t₂' v S U := by
  refine ⟨?_, ?_⟩
  · obtain ⟨ψ, hψ, hge⟩ := h.1
    exact ⟨ψ, hψ, h2.trans hge⟩
  · intro Δ hsub hcard ψ hψ
    exact (h.2 Δ hsub hcard ψ hψ).trans h1

/-! ### Classical oracle encoding of `(S_n, U_n)` -/

open Classical in
/-- The `S_n` oracle encoded in a classical language `A : Set (List Bool)` on words `false :: x`.
-/
@[expose] noncomputable def oracleS (A : Set (List Bool)) (n : ℕ) (x : BitString n) : Bool :=
  decide (false :: List.ofFn x ∈ A)

open Classical in
/-- The `U_n` oracle encoded in a classical language `A : Set (List Bool)` on words `true :: y`. -/
@[expose] noncomputable def oracleU (A : Set (List Bool)) (n : ℕ) (y : BitString n) : Bool :=
  decide (true :: List.ofFn y ∈ A)

/-- Promise condition for a classical Spectral Forrelation oracle: at every length `n ≥ 1`, the
pair `(oracleS A n, oracleU A n)` is either at least `59/100`- or at most `57/100`-spectrally
Forrelated ([BostanciHaferkampNirkheZhandry2026], Section 14). -/
@[expose] def IsSpectralForrelationOracle (A : Set (List Bool)) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    IsAtLeastForrelated (59 / 100) (oracleS A n) (oracleU A n) ∨
      IsAtMostForrelated (57 / 100) (oracleS A n) (oracleU A n)

/-- Unary Spectral Forrelation language `L^A = {1^n | n ≥ 1 ∧ (S_n, U_n) is ≥ 59/100-Forrelated}`.
-/
@[expose] def spectralForrelationLanguage (A : Set (List Bool)) : Set (List Bool) :=
  {x | 1 ≤ x.length ∧ (∀ b ∈ x, b = true) ∧
    IsAtLeastForrelated (59 / 100) (oracleS A x.length) (oracleU A x.length)}

/-- Replace the length-`(n + 1)` slice of classical oracle `A` with `(S, U)`, leaving all other
word lengths unchanged. -/
@[expose] def plantSU (A : Set (List Bool)) (n : ℕ) (S U : BitString n → Bool) : Set (List Bool) :=
  {w |
    if h : w.length = n + 1 then
      match w, h with
      | false :: t, h' => S (fun i => t.get ⟨i.val, by simp at h'; omega⟩) = true
      | true :: t, h' => U (fun i => t.get ⟨i.val, by simp at h'; omega⟩) = true
      | [], h' => False
    else w ∈ A}

@[simp]
theorem mem_plantSU_of_length_ne {A : Set (List Bool)} {n : ℕ} {S U : BitString n → Bool}
    {w : List Bool} (hw : w.length ≠ n + 1) :
    w ∈ plantSU A n S U ↔ w ∈ A := by
  simp [plantSU, hw]

@[simp]
theorem false_cons_ofFn_mem_plantSU {A : Set (List Bool)} {n : ℕ} {S U : BitString n → Bool}
    (x : BitString n) :
    false :: List.ofFn x ∈ plantSU A n S U ↔ S x = true := by
  have hlen : (false :: List.ofFn x).length = n + 1 := by simp
  simp only [plantSU, Set.mem_ofPred_eq, hlen, ↓reduceDIte]
  have hfn : (fun i : Fin n => (List.ofFn x).get ⟨i.val, by simp⟩) = x := by
    funext i
    simp
  simp only [hfn]

@[simp]
theorem true_cons_ofFn_mem_plantSU {A : Set (List Bool)} {n : ℕ} {S U : BitString n → Bool}
    (y : BitString n) :
    true :: List.ofFn y ∈ plantSU A n S U ↔ U y = true := by
  have hlen : (true :: List.ofFn y).length = n + 1 := by simp
  simp only [plantSU, Set.mem_ofPred_eq, hlen, ↓reduceDIte]
  have hfn : (fun i : Fin n => (List.ofFn y).get ⟨i.val, by simp⟩) = y := by
    funext i
    simp
  simp only [hfn]

end ForrelationPredicates

/-- Non-vacuity check: `(fun _ => true, fun _ => true)` is at least `59/100`-Forrelated and
`(fun _ => false, fun _ => false)` is at most `57/100`-Forrelated, so both YES and NO instances
exist at every length `n`. -/
private example (n : ℕ) :
    IsAtLeastForrelated (n := n) (59 / 100) (fun _ => true) (fun _ => true) ∧
      IsAtMostForrelated (n := n) (57 / 100) (fun _ => false) (fun _ => false) :=
  ⟨isAtLeastForrelated_true (by norm_num), isAtMostForrelated_false (by norm_num) _⟩

end Cslib.Complexity.ClassicalOracleQMA
