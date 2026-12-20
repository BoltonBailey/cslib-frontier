/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.TwoProverGame.PauliBraidingDefect
public import CslibFrontier.Foundations.Quantum.PauliEPR
import CslibFrontier.Computability.PCP.TwoProverGame.Naimark
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker

/-!
# Joint extraction for the Pauli braiding game

After applying both local isometries, consistency of the rounded measurements
and the generator intertwining estimates give agreement of the two ideal Pauli
families. Their paired average projects onto the EPR subspace.

The same isometries compare each player's measured basis observables, averaged
over the dummy as in [Natarajan and Vidick, equation (11)][NatarajanVidick2017]
(arXiv:1610.03574v1, p. 18), with the corresponding ideal observables on the
extracted registers. When returning from the dilation to the original spaces,
a local ancilla projection commutes with the opposite player's rounded
observable. The part in the projection's range is bounded by the rounding
error. The orthogonal part is bounded by the disagreement between the players'
rounded observables. Their squared norms add before the Pauli intertwining
error is included.

## Main results

* `Cslib.PCP.norm_sub_extractedEprProjection_sq_le`: squared norm outside the EPR subspace
  from a pair of local intertwining estimates.
* `Cslib.PCP.exists_pauliBraidingExtraction`: one pair of local isometries controls
  the EPR leakage and the two players' observable errors for arbitrary
  finite-dimensional tensor-product strategies.

## References

* [A. Natarajan and T. Vidick, *A quantum linearity test for robustly verifying
  entanglement*][NatarajanVidick2017]
-/

public section

namespace Cslib.PCP

open Matrix Finset Quantum
open scoped BigOperators Kronecker ComplexOrder InnerProductSpace MatrixOrder
  Matrix.Norms.L2Operator Real

private abbrev BraidingAnswer := (Bool × Bool) ⊕ Bool

private theorem isometry_kronecker {I K L M : Type*} [Fintype L] [Fintype M]
    [DecidableEq I] [DecidableEq K]
    {V : Matrix L I ℂ} {W : Matrix M K ℂ} (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1) :
    (V ⊗ₖ W)ᴴ * (V ⊗ₖ W) = 1 := by
  simp only [conjTranspose_kronecker, ← mul_kronecker_mul, hV, hW, one_kronecker_one]

private theorem squared_disagreement_after_local_isometries
    {I K L M : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]
    (ψ : EuclideanSpace ℂ (I × K)) (hψ : ‖ψ‖ = 1)
    (V : Matrix L I ℂ) (W : Matrix M K ℂ) (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1)
    (A : Matrix I I ℂ) (B : Matrix K K ℂ) (A' : Matrix L L ℂ) (B' : Matrix M M ℂ) :
    let T := V ⊗ₖ W
    let D := (kroneckerOne A' - oneKronecker B') * T
    let DA := V * A - A' * V
    let DB := W * B - B' * W
    let φ := AlgState.vector ψ hψ
    ‖(WithLp.toLp 2 (D *ᵥ ψ.ofLp) : EuclideanSpace ℂ (L × M))‖ ^ 2 ≤
      3 * ((φ (kroneckerOne (DAᴴ * DA))).re +
        φ.norm (kroneckerOne A - oneKronecker B) ^ 2 +
        (φ (oneKronecker (DBᴴ * DB))).re) := by
  intro T D DA DB φ
  let C := kroneckerOne (κ := K) A - oneKronecker (ι := I) B
  have hD : D = T * C + V ⊗ₖ DB - DA ⊗ₖ W := by
    simp only [D, T, C, DA, DB, Matrix.sub_mul, Matrix.mul_sub, sub_kronecker, kronecker_sub,
      kroneckerOne_apply, oneKronecker_apply, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    abel
  let f (E : Matrix (L × M) (I × K) ℂ) : EuclideanSpace ℂ (L × M) := WithLp.toLp 2 (E *ᵥ ψ.ofLp)
  have htri : ‖f (T * C) + f (V ⊗ₖ DB) - f (DA ⊗ₖ W)‖ ^ 2 ≤
      3 * (‖f (DA ⊗ₖ W)‖ ^ 2 + ‖f (T * C)‖ ^ 2 + ‖f (V ⊗ₖ DB)‖ ^ 2) := by
    have hs := (norm_sub_le (f (T * C) + f (V ⊗ₖ DB)) (f (DA ⊗ₖ W))).trans
      (add_le_add_left (norm_add_le _ _) _)
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hs 2,
      sq_nonneg (‖f (DA ⊗ₖ W)‖ - ‖f (T * C)‖), sq_nonneg (‖f (DA ⊗ₖ W)‖ - ‖f (V ⊗ₖ DB)‖),
      sq_nonneg (‖f (T * C)‖ - ‖f (V ⊗ₖ DB)‖)]
  have hu : ‖f (DA ⊗ₖ W)‖ ^ 2 = (φ (kroneckerOne (DAᴴ * DA))).re := by
    rw [norm_toLp_mulVec_sq_eq, AlgState.vector_apply, conjTranspose_kronecker,
      ← mul_kronecker_mul, hW, kroneckerOne_apply]
  have hv : ‖f (T * C)‖ ^ 2 = φ.norm C ^ 2 := by
    dsimp only [f]
    rw [← mulVec_mulVec,
      Cslib.ForMathlib.Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self
        (isometry_kronecker hV hW) (WithLp.toLp 2 (C *ᵥ ψ.ofLp)), AlgState.norm_vector]
  have hw : ‖f (V ⊗ₖ DB)‖ ^ 2 = (φ (oneKronecker (DBᴴ * DB))).re := by
    rw [norm_toLp_mulVec_sq_eq, AlgState.vector_apply, conjTranspose_kronecker,
      ← mul_kronecker_mul, hV, oneKronecker_apply]
  simpa only [f, hD, sub_mulVec, add_mulVec, WithLp.toLp_sub, WithLp.toLp_add, hu, hv, hw, C]
    using htri

private theorem norm_compressed_action_sub_sq_le
    {I H : Type*} [Fintype I] [Fintype H]
    (ψ : EuclideanSpace ℂ I) (E : Matrix H I ℂ)
    (P A B R : Matrix H H ℂ) (hP : Pᴴ = P) (hPP : P * P = P)
    (hPE : P * E = E) (hPB : Commute P B)
    (A₀ : Matrix I I ℂ) (hA₀ : P * A * E = E * A₀) :
    let ψ' : EuclideanSpace ℂ H := WithLp.toLp 2 (E *ᵥ ψ.ofLp)
    ‖(WithLp.toLp 2 ((E * A₀ - R * E) *ᵥ ψ.ofLp) : EuclideanSpace ℂ H)‖ ^ 2 ≤
      ‖(WithLp.toLp 2 ((A - R) *ᵥ ψ'.ofLp) : EuclideanSpace ℂ H)‖ ^ 2 +
        ‖(WithLp.toLp 2 ((R - B) *ᵥ ψ'.ofLp) : EuclideanSpace ℂ H)‖ ^ 2 := by
  classical
  intro ψ'
  let Q := 1 - P
  have hPQ : P * Q = 0 := by simp [Q, Matrix.mul_sub, hPP]
  have hsplit : E * A₀ - R * E = (P * (A - R) - Q * (R - B)) * E := by
    have hPB' : P * (B * E) = B * E := by rw [← Matrix.mul_assoc, hPB.eq, Matrix.mul_assoc, hPE]
    have hPA : P * (A * E) = E * A₀ := by rwa [← Matrix.mul_assoc]
    simp only [Q, Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, hPA, hPB']
    abel
  let u : EuclideanSpace ℂ H := WithLp.toLp 2 ((A - R) *ᵥ ψ'.ofLp)
  let v : EuclideanSpace ℂ H := WithLp.toLp 2 ((R - B) *ᵥ ψ'.ofLp)
  have horth (x y : EuclideanSpace ℂ H) :
      inner ℂ (WithLp.toLp 2 (P *ᵥ x.ofLp)) (WithLp.toLp 2 (Q *ᵥ y.ofLp)) = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, star_mulVec,
      ← dotProduct_mulVec, mulVec_mulVec, hP, hPQ, zero_mulVec, dotProduct_zero]
  have hpyth (x : EuclideanSpace ℂ H) :
      ‖(WithLp.toLp 2 (P *ᵥ x.ofLp) : EuclideanSpace ℂ H)‖ ^ 2 +
        ‖(WithLp.toLp 2 (Q *ᵥ x.ofLp) : EuclideanSpace ℂ H)‖ ^ 2 = ‖x‖ ^ 2 := by
    have hsum : (WithLp.toLp 2 (P *ᵥ x.ofLp) : EuclideanSpace ℂ H) +
        WithLp.toLp 2 (Q *ᵥ x.ofLp) = x := by
      simp [← WithLp.toLp_add, ← add_mulVec, Q]
    simpa [hsum, horth x x] using (norm_add_sq (𝕜 := ℂ)
      (WithLp.toLp 2 (P *ᵥ x.ofLp) : EuclideanSpace ℂ H) (WithLp.toLp 2 (Q *ᵥ x.ofLp))).symm
  have hsub : ‖(WithLp.toLp 2 ((E * A₀ - R * E) *ᵥ ψ.ofLp) : EuclideanSpace ℂ H)‖ ^ 2 =
      ‖(WithLp.toLp 2 (P *ᵥ u.ofLp) : EuclideanSpace ℂ H)‖ ^ 2 +
        ‖(WithLp.toLp 2 (Q *ᵥ v.ofLp) : EuclideanSpace ℂ H)‖ ^ 2 := by
    rw [show (WithLp.toLp 2 ((E * A₀ - R * E) *ᵥ ψ.ofLp) : EuclideanSpace ℂ H) =
        WithLp.toLp 2 (P *ᵥ u.ofLp) - WithLp.toLp 2 (Q *ᵥ v.ofLp) by
      simp only [hsplit, u, v, ψ', ← mulVec_mulVec, sub_mulVec, WithLp.toLp_sub]]
    simpa [horth u v] using norm_sub_sq (𝕜 := ℂ)
      (WithLp.toLp 2 (P *ᵥ u.ofLp) : EuclideanSpace ℂ H) (WithLp.toLp 2 (Q *ᵥ v.ofLp))
  linarith [hpyth u, hpyth v,
    sq_nonneg ‖(WithLp.toLp 2 (Q *ᵥ u.ofLp) : EuclideanSpace ℂ H)‖,
    sq_nonneg ‖(WithLp.toLp 2 (P *ᵥ v.ofLp) : EuclideanSpace ℂ H)‖]

private theorem expect_norm_compressed_action_sub_sq_le
    {I H K F : Type*} [Fintype I] [Fintype H] [DecidableEq H] [Fintype K] [Fintype F]
    (ψ : EuclideanSpace ℂ I) (E : Matrix H I ℂ)
    (D : Matrix K H ℂ) (hD : Dᴴ * D = 1)
    (P : Matrix H H ℂ) (hP : Pᴴ = P) (hPP : P * P = P) (hPE : P * E = E)
    (A B R : F → Matrix H H ℂ) (A₀ : F → Matrix I I ℂ) (C : F → Matrix K K ℂ)
    (hPB : ∀ x, Commute P (B x)) (hA₀ : ∀ x, P * A x * E = E * A₀ x)
    {δ η ξ : ℝ}
    (hψ' : ‖(WithLp.toLp 2 (E *ᵥ ψ.ofLp) : EuclideanSpace ℂ H)‖ = 1)
    (hr : let φ := AlgState.vector (WithLp.toLp 2 (E *ᵥ ψ.ofLp)) hψ'
      (𝔼 x, φ.norm (A x - R x) ^ 2) ≤ δ)
    (hc : let φ := AlgState.vector (WithLp.toLp 2 (E *ᵥ ψ.ofLp)) hψ'
      (𝔼 x, φ.norm (R x - B x) ^ 2) ≤ η)
    (exactIntertwines : Bool)
    (he : exactIntertwines → ∀ x, D * R x = C x * D)
    (hi : ¬exactIntertwines → let φ := AlgState.vector (WithLp.toLp 2 (E *ᵥ ψ.ofLp)) hψ'
      (𝔼 x, let M := D * R x - C x * D
        (φ (Mᴴ * M)).re) ≤ ξ) :
    (𝔼 x, ‖(WithLp.toLp 2 (((D * E) * A₀ x - C x * (D * E)) *ᵥ ψ.ofLp) :
      EuclideanSpace ℂ K)‖ ^ 2) ≤ if exactIntertwines then δ + η else 2 * (δ + η + ξ) := by
  simp only [AlgState.norm_vector] at hr hc
  let before (x : F) : EuclideanSpace ℂ H := WithLp.toLp 2 ((E * A₀ x - R x * E) *ᵥ ψ.ofLp)
  let after (x : F) : EuclideanSpace ℂ K := WithLp.toLp 2 ((D * R x - C x * D) *ᵥ (E *ᵥ ψ.ofLp))
  have hb : (𝔼 x, ‖before x‖ ^ 2) ≤ δ + η :=
    (expect_le_expect fun x _ => norm_compressed_action_sub_sq_le ψ E P (A x) (B x) (R x)
      hP hPP hPE (hPB x) (A₀ x) (hA₀ x)).trans ((expect_add_distrib ..).le.trans (add_le_add hr hc))
  have hsplit (x : F) :
      (WithLp.toLp 2 (((D * E) * A₀ x - C x * (D * E)) *ᵥ ψ.ofLp) : EuclideanSpace ℂ K) =
        WithLp.toLp 2 (D *ᵥ (before x).ofLp) + after x := by
    rw [show (D * E) * A₀ x - C x * (D * E) =
        D * (E * A₀ x - R x * E) + (D * R x - C x * D) * E by
      simp only [Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul]
      abel]
    simp only [before, after, add_mulVec, WithLp.toLp_add, ← mulVec_mulVec]
  simp_rw [hsplit]
  split_ifs with hexact
  · simpa only [after, he hexact, sub_self, zero_mulVec, WithLp.toLp_zero, add_zero,
      Cslib.ForMathlib.Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self hD] using hb
  · have hi' : (𝔼 x, ‖after x‖ ^ 2) ≤ ξ :=
      (expect_congr rfl fun x _ =>
        norm_toLp_mulVec_sq_eq _ (WithLp.toLp 2 (E *ᵥ ψ.ofLp))).le.trans (hi hexact)
    refine (expect_le_expect fun x _ => (by
      have hs := norm_add_le (WithLp.toLp 2 (D *ᵥ (before x).ofLp) : EuclideanSpace ℂ K) (after x)
      rw [Cslib.ForMathlib.Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self hD] at hs
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hs 2, sq_nonneg (‖before x‖ - ‖after x‖)] :
      ‖WithLp.toLp 2 (D *ᵥ (before x).ofLp) + after x‖ ^ 2 ≤
        2 * (‖before x‖ ^ 2 + ‖after x‖ ^ 2))).trans ?_
    rw [← mul_expect, expect_add_distrib]
    linarith only [hb, hi']

section Game

universe u v

variable {n : ℕ} {I : Type u} {K : Type v} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

/-- Local Pauli intertwining and consistency bound the squared norm outside the
extracted EPR subspace for the tensor product of the two isometries. -/
theorem norm_sub_extractedEprProjection_sq_le
    {J : Type u} {L : Type v} [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
    (ψ : EuclideanSpace ℂ (I × K)) (hψ : ‖ψ‖ = 1)
    (P : Bool → (Fin n → Bool) → Matrix I I ℂ)
    (Q : Bool → (Fin n → Bool) → Matrix K K ℂ)
    (V : Matrix ((Fin n → Bool) × J) I ℂ) (W : Matrix ((Fin n → Bool) × L) K ℂ)
    {δ ξ η : ℝ}
    (hA : PauliBraidingLocalCompression
      ((AlgState.vector ψ hψ).comap kroneckerOne (OrderHomClass.mono _)) (P false) (P true) V δ ξ)
    (hB : PauliBraidingLocalCompression
      ((AlgState.vector ψ hψ).comap oneKronecker (OrderHomClass.mono _)) (Q false) (Q true) W δ ξ)
    (hcross : ∀ b, let φ := AlgState.vector ψ hψ
      (𝔼 x, φ.norm (kroneckerOne (P b x) - oneKronecker (Q b x)) ^ 2) ≤ η) :
    let T := V ⊗ₖ W
    let E := extractedEprProjection (Q := Fin n → Bool) (J := J) (K := L)
    ‖(WithLp.toLp 2 (((E - 1) * T) *ᵥ ψ.ofLp) :
      EuclideanSpace ℂ (((Fin n → Bool) × J) × (Fin n → Bool) × L))‖ ^ 2 ≤
      3 * ξ + 2 * η := by
  intro T E
  have hT : Tᴴ * T = 1 := isometry_kronecker hA.isometry hB.isometry
  let ψ' : EuclideanSpace ℂ (((Fin n → Bool) × J) × (Fin n → Bool) × L) :=
    WithLp.toLp 2 (T *ᵥ ψ.ofLp)
  have hψ' : ‖ψ'‖ = 1 :=
    (Cslib.ForMathlib.Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self hT ψ).trans hψ
  let ρ := AlgState.vector ψ' hψ'
  let e := extractedRegisterEmbedding (Q := Fin n → Bool) (J := J) (K := L)
  let σ := ρ.comap e (OrderHomClass.mono _)
  let I₁ (x : Fin n → Bool) := pauliXPow x ⊗ₖ (1 : Matrix J J ℂ)
  let I₂ (x : Fin n → Bool) := pauliXPow x ⊗ₖ (1 : Matrix L L ℂ)
  let φ := AlgState.vector ψ hψ
  have hX : (𝔼 x, σ.norm (kroneckerOne (pauliXPow x) - oneKronecker (pauliXPow x)) ^ 2) ≤
      3 * ((𝔼 x, (φ (kroneckerOne ((V * P false x - I₁ x * V)ᴴ * (V * P false x - I₁ x * V)))).re) +
        (𝔼 x, φ.norm (kroneckerOne (P false x) - oneKronecker (Q false x)) ^ 2) +
        𝔼 x, (φ (oneKronecker ((W * Q false x - I₂ x * W)ᴴ * (W * Q false x - I₂ x * W)))).re) := by
    rw [← expect_add_distrib, ← expect_add_distrib, mul_expect]
    refine expect_le_expect fun x _ => ?_
    simp only [σ, AlgState.norm_comap, map_sub, e, extractedRegisterEmbedding_left,
      extractedRegisterEmbedding_right, ρ, AlgState.norm_vector, ψ', mulVec_mulVec]
    exact squared_disagreement_after_local_isometries ψ hψ V W hA.isometry hB.isometry
      (P false x) (Q false x) (I₁ x) (I₂ x)
  have hZ : (𝔼 x, σ.norm (kroneckerOne (pauliZPow x) - oneKronecker (pauliZPow x)) ^ 2) =
      𝔼 x, φ.norm (kroneckerOne (P true x) - oneKronecker (Q true x)) ^ 2 :=
    expect_congr rfl fun x _ => by
      have hDC : (kroneckerOne (pauliZPow x ⊗ₖ (1 : Matrix J J ℂ)) -
          oneKronecker (pauliZPow x ⊗ₖ (1 : Matrix L L ℂ))) * T =
          T * (kroneckerOne (P true x) - oneKronecker (Q true x)) := by
        simp only [T, Matrix.sub_mul, Matrix.mul_sub, kroneckerOne_apply,
          oneKronecker_apply, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
          ← hA.intertwinesZ x, ← hB.intertwinesZ x]
      simp only [σ, AlgState.norm_comap, map_sub, e, extractedRegisterEmbedding_left,
        extractedRegisterEmbedding_right, ρ, φ, AlgState.norm_vector, ψ', mulVec_mulVec, hDC]
      rw [← mulVec_mulVec,
        Cslib.ForMathlib.Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self hT (WithLp.toLp 2 _)]
  have hA0 : (𝔼 x, (φ (kroneckerOne ((V * P false x - I₁ x * V)ᴴ *
      (V * P false x - I₁ x * V)))).re) ≤ ξ := hA.intertwinesX
  have hB0 : (𝔼 x, (φ (oneKronecker ((W * Q false x - I₂ x * W)ᴴ *
      (W * Q false x - I₂ x * W)))).re) ≤ ξ := hB.intertwinesX
  have hbound : σ.norm (pureState (maxEntangled (Fin n → Bool)) - 1) ^ 2 ≤ 3 * ξ + 2 * η := by
    linarith only [norm_sub_eprProjector_sq_le σ, hX, hZ, hA0, hB0, hcross false, hcross true]
  simp only [σ, AlgState.norm_comap, map_sub, map_one, ρ, AlgState.norm_vector, ψ',
    mulVec_mulVec] at hbound
  exact hbound

variable [Nonempty (Fin n)]

/-- The same pair of isometries certifies the EPR subspace and both players'
basis observables from the verifier, averaged over the dummy string.
All comparisons are made on the original strategy's state. -/
structure PauliBraidingExtraction
    {J : Type u} {L : Type v} [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
    (S : QuantumStrategy (PauliBraidingQuestion n Bool) (PauliBraidingQuestion n Bool)
      ((Bool × Bool) ⊕ Bool) ((Bool × Bool) ⊕ Bool) I K)
    (V : Matrix ((Fin n → Bool) × J) I ℂ) (W : Matrix ((Fin n → Bool) × L) K ℂ)
    (ε : ℝ) : Prop where
  /-- Alice's local map has orthonormal columns. -/
  alice_isometry : Vᴴ * V = 1
  /-- Bob's local map has orthonormal columns. -/
  bob_isometry : Wᴴ * W = 1
  /-- The extracted state has little squared norm outside the EPR subspace. -/
  epr : let E := extractedEprProjection (Q := Fin n → Bool) (J := J) (K := L)
    ‖(WithLp.toLp 2 (((E - 1) * (V ⊗ₖ W)) *ᵥ S.state.ofLp) :
      EuclideanSpace ℂ (((Fin n → Bool) × J) × (Fin n → Bool) × L))‖ ^ 2 ≤
      3 * pauliBraidingTwistedCommutationError (3 * ε) +
        2 * pauliBraidingRoundedConsistencyError (3 * ε)
  /-- Alice's dummy-averaged observable acts as the corresponding extracted Pauli. -/
  alice : ∀ b,
    let A (x : Fin n → Bool) := 𝔼 d, pauliBraidingBasisObservable S.toCommuting.alice b x d
    let C (x : Fin n → Bool) := kroneckerOne
      ((cond b (pauliZPow x) (pauliXPow x)) ⊗ₖ (1 : Matrix J J ℂ))
    let T := V ⊗ₖ W
    (𝔼 x, ‖(WithLp.toLp 2 ((T * A x - C x * T) *ᵥ S.state.ofLp) :
      EuclideanSpace ℂ (((Fin n → Bool) × J) × (Fin n → Bool) × L))‖ ^ 2) ≤
      if b then pauliBraidingRoundingError (3 * ε) + pauliBraidingRoundedConsistencyError (3 * ε)
      else 2 * (pauliBraidingRoundingError (3 * ε) + pauliBraidingRoundedConsistencyError (3 * ε) +
        pauliBraidingTwistedCommutationError (3 * ε))
  /-- Bob's dummy-averaged observable acts as the corresponding extracted Pauli. -/
  bob : ∀ b,
    let B (x : Fin n → Bool) := 𝔼 d, pauliBraidingBasisObservable S.toCommuting.bob b x d
    let C (x : Fin n → Bool) := oneKronecker
      ((cond b (pauliZPow x) (pauliXPow x)) ⊗ₖ (1 : Matrix L L ℂ))
    let T := V ⊗ₖ W
    (𝔼 x, ‖(WithLp.toLp 2 ((T * B x - C x * T) *ᵥ S.state.ofLp) :
      EuclideanSpace ℂ (((Fin n → Bool) × J) × (Fin n → Bool) × L))‖ ^ 2) ≤
      if b then pauliBraidingRoundingError (3 * ε) + pauliBraidingRoundedConsistencyError (3 * ε)
      else 2 * (pauliBraidingRoundingError (3 * ε) + pauliBraidingRoundedConsistencyError (3 * ε) +
        pauliBraidingTwistedCommutationError (3 * ε))

omit [Nonempty (Fin n)] in
private theorem expect_norm_extracted_side_sq_le
    {η J' H₀ H₁ H₂ : Type*} [Fintype η] [DecidableEq η] [Fintype J'] [DecidableEq J']
    [Fintype H₀] [DecidableEq H₀] [Fintype H₁] [DecidableEq H₁] [Fintype H₂] [DecidableEq H₂]
    (a₀ : BraidingAnswer) (ψ : EuclideanSpace ℂ H₀) (F : Matrix H₁ H₀ ℂ) (D : Matrix H₂ H₁ ℂ)
    (hD : Dᴴ * D = 1) (hψ' : ‖(WithLp.toLp 2 (F *ᵥ ψ.ofLp) : EuclideanSpace ℂ H₁)‖ = 1)
    (eS : Matrix η η ℂ →⋆ₐ[ℂ] Matrix H₀ H₀ ℂ)
    (eT : Matrix (η × BraidingAnswer) (η × BraidingAnswer) ℂ →⋆ₐ[ℂ] Matrix H₁ H₁ ℂ)
    (eOut : Matrix ((Fin n → Bool) × J') ((Fin n → Bool) × J') ℂ →⋆ₐ[ℂ] Matrix H₂ H₂ ℂ)
    (M₀ : PauliBraidingQuestion n Bool → POVM BraidingAnswer η)
    (MS : PauliBraidingQuestion n Bool → Measurement BraidingAnswer (Matrix H₀ H₀ ℂ))
    (MT : PauliBraidingQuestion n Bool → Measurement BraidingAnswer (Matrix H₁ H₁ ℂ))
    (hMS : ∀ q a, (MS q).effect a = eS ((M₀ q).toMeasurement.effect a))
    (hMT : ∀ q a, (MT q).effect a = eT (((M₀ q).dilate a₀).toMeasurement.effect a))
    (P : Bool → Measurement (Fin n → Bool) (Matrix (η × BraidingAnswer) (η × BraidingAnswer) ℂ))
    (O : (Fin n → Bool) → Matrix H₁ H₁ ℂ) {δ η_err ξ : ℝ} (b : Bool)
    (hComm : ∀ x, Commute (eT (ancillaEmbed a₀ * (ancillaEmbed a₀)ᴴ)) (O x))
    (hEmbed : ∀ X, eT (ancillaEmbed a₀ * (ancillaEmbed a₀)ᴴ * X) * F =
      F * eS ((ancillaEmbed a₀)ᴴ * X * ancillaEmbed a₀))
    (hZ : ∀ x, D * eT ((P true).charObs x) = eOut (pauliZPow x ⊗ₖ (1 : Matrix J' J' ℂ)) * D) :
    let φ := AlgState.vector (WithLp.toLp 2 (F *ᵥ ψ.ofLp)) hψ'
    (𝔼 x, φ.norm ((𝔼 d, pauliBraidingBasisObservable MT b x d) - eT ((P b).charObs x)) ^ 2) ≤ δ →
    (𝔼 x, φ.norm (eT ((P b).charObs x) - O x) ^ 2) ≤ η_err →
    (𝔼 x, let N := D * eT ((P false).charObs x) - eOut (pauliXPow x ⊗ₖ (1 : Matrix J' J' ℂ)) * D
      (φ (Nᴴ * N)).re) ≤ ξ →
    (𝔼 x, ‖(WithLp.toLp 2 (((D * F) * (𝔼 d, pauliBraidingBasisObservable MS b x d) -
        eOut ((cond b (pauliZPow x) (pauliXPow x)) ⊗ₖ (1 : Matrix J' J' ℂ)) * (D * F)) *ᵥ ψ.ofLp) :
      EuclideanSpace ℂ H₂)‖ ^ 2) ≤ if b then δ + η_err else 2 * (δ + η_err + ξ) := by
  intro φ hclose hcross hinterX
  let e := ancillaEmbed (ι := η) a₀
  let G := eT (e * eᴴ)
  have hG : Gᴴ = G := by
    rw [← Matrix.star_eq_conjTranspose, ← map_star, Matrix.star_eq_conjTranspose,
      conjTranspose_mul, conjTranspose_conjTranspose]
  have hGG : G * G = G := by
    dsimp only [G, e]
    rw [← map_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (ancillaEmbed a₀)ᴴ,
      conjTranspose_ancillaEmbed_mul, Matrix.one_mul]
  have hGF : G * F = F := by
    simpa only [G, e, Matrix.mul_one, Matrix.one_mul, conjTranspose_ancillaEmbed_mul, map_one]
      using hEmbed 1
  have hcompress (x : Fin n → Bool) :
      G * (𝔼 d, pauliBraidingBasisObservable MT b x d) * F =
        F * (𝔼 d, pauliBraidingBasisObservable MS b x d) := by
    simp only [Finset.expect, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    congr 1
    refine sum_congr rfl fun d _ => ?_
    simp only [pauliBraidingBasisObservable, Measurement.observable_map, Matrix.mul_sum,
      Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hMT, hMS, G, e, ← map_mul, hEmbed,
      POVM.toMeasurement_effect, POVM.compress_dilate]
  exact expect_norm_compressed_action_sub_sq_le ψ F D hD G hG hGG hGF
    (fun x => 𝔼 d, pauliBraidingBasisObservable MT b x d) O (fun x => eT ((P b).charObs x))
    (fun x => 𝔼 d, pauliBraidingBasisObservable MS b x d)
    (fun x => eOut ((cond b (pauliZPow x) (pauliXPow x)) ⊗ₖ (1 : Matrix J' J' ℂ)))
    hComm hcompress hψ' hclose hcross b
    (fun hb x => by subst hb; exact hZ x)
    (fun hb => by obtain rfl := Bool.eq_false_iff.2 hb; exact hinterX)

/-- A strategy near the optimal CHSH braiding score has one pair of local isometries
certifying the EPR state and the dummy-averaged basis observables. The conclusion applies
to arbitrary finite-dimensional POVMs, with errors independent of the width. -/
theorem exists_pauliBraidingExtraction
    (S : QuantumStrategy (PauliBraidingQuestion n Bool) (PauliBraidingQuestion n Bool)
      ((Bool × Bool) ⊕ Bool) ((Bool × Bool) ⊕ Bool) I K)
    {ε : ℝ}
    (hwin : (2 + Real.cos (π / 8) ^ 2) / 3 - ε ≤
      (pauliBraidingGame n TwoProverGame.chsh id (fun _ => id)).quantumWinProb S) :
    ∃ (J : Type u) (_ : Fintype J) (_ : DecidableEq J)
      (L : Type v) (_ : Fintype L) (_ : DecidableEq L)
      (V : Matrix ((Fin n → Bool) × J) I ℂ)
      (W : Matrix ((Fin n → Bool) × L) K ℂ),
      PauliBraidingExtraction S V W ε := by
  let a₀ : BraidingAnswer := .inl (false, false)
  let T := S.dilate a₀ a₀
  obtain ⟨P, Q, _, hclose, hcross, ⟨J, _, _, V, hV⟩, ⟨L, _, _, W, hW⟩⟩ :=
    exists_local_pauliCompression_of_pauliBraidingGame T
      (fun b q => S.isProjective_alice_dilate a₀ a₀ (.basis b q))
      (fun b q => S.isProjective_bob_dilate a₀ a₀ (.basis b q))
      (by
        rwa [show (pauliBraidingGame n TwoProverGame.chsh id (fun _ => id)).quantumWinProb T =
            (pauliBraidingGame n TwoProverGame.chsh id (fun _ => id)).quantumWinProb S by
          rw [SeededGame.quantumWinProb, SeededGame.quantumWinProb]
          exact congrArg _ (funext₂ (S.answers_dilate a₀ a₀))])
  let D := V ⊗ₖ W
  let F := QuantumStrategy.dilateEmbed (ι := I) (κ := K) a₀ a₀
  have hD : Dᴴ * D = 1 := isometry_kronecker hV.isometry hW.isometry
  have hDF : D * F = (V * ancillaEmbed a₀) ⊗ₖ (W * ancillaEmbed a₀) :=
    (mul_kronecker_mul V (ancillaEmbed a₀) W (ancillaEmbed a₀)).symm
  refine ⟨J, inferInstance, inferInstance, L, inferInstance, inferInstance,
    V * ancillaEmbed a₀, W * ancillaEmbed a₀, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV.isometry,
      Matrix.one_mul, conjTranspose_ancillaEmbed_mul]
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW.isometry,
      Matrix.one_mul, conjTranspose_ancillaEmbed_mul]
  · dsimp only
    rw [← hDF, ← Matrix.mul_assoc, ← mulVec_mulVec]
    exact norm_sub_extractedEprProjection_sq_le T.state T.norm_state
      (fun b => (P b).charObs) (fun b => (Q b).charObs) V W hV hW hcross
  · intro b
    rw [← hDF]
    exact expect_norm_extracted_side_sq_le a₀ S.state F D hD T.norm_state
      kroneckerOne kroneckerOne kroneckerOne S.alice S.toCommuting.alice T.toCommuting.alice
      (fun _ _ => rfl) (fun _ _ => rfl) P (fun x => oneKronecker ((Q b).charObs x)) b
      (fun _ => commute_kroneckerOne_oneKronecker _ _)
      (fun _ => by simp only [F, QuantumStrategy.dilateEmbed, kroneckerOne_apply,
        ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc])
      (fun _ => by simp only [D, kroneckerOne_apply, ← mul_kronecker_mul, Matrix.mul_one,
        Matrix.one_mul, hV.intertwinesZ])
      (hclose b).1 (hcross b)
      ((expect_congr rfl fun x _ => congrArg (fun M => (T.toCommuting.state M).re) (by
        simp only [D, kroneckerOne_apply, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
          ← sub_kronecker, conjTranspose_kronecker, hW.isometry])).trans_le hV.intertwinesX)
  · intro b
    rw [← hDF]
    exact expect_norm_extracted_side_sq_le a₀ S.state F D hD T.norm_state
      oneKronecker oneKronecker oneKronecker S.bob S.toCommuting.bob T.toCommuting.bob
      (fun _ _ => rfl) (fun _ _ => rfl) Q (fun x => kroneckerOne ((P b).charObs x)) b
      (fun _ => (commute_kroneckerOne_oneKronecker _ _).symm)
      (fun _ => by simp only [F, QuantumStrategy.dilateEmbed, oneKronecker_apply,
        ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc])
      (fun _ => by simp only [D, oneKronecker_apply, ← mul_kronecker_mul, Matrix.mul_one,
        Matrix.one_mul, hW.intertwinesZ])
      (hclose b).2
      ((expect_congr rfl fun _ _ => congrArg (· ^ 2)
        (T.toCommuting.state.norm_sub_comm _ _)).trans_le (hcross b))
      ((expect_congr rfl fun x _ => congrArg (fun M => (T.toCommuting.state M).re) (by
        simp only [D, oneKronecker_apply, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
          ← kronecker_sub, conjTranspose_kronecker, hV.isometry])).trans_le hW.intertwinesX)

end Game

end Cslib.PCP
