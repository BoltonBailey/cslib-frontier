/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.CompressedSensing.NullSpaceAndCoherence
public import CslibFrontier.Init
import CslibFrontier.Foundations.Analysis.CompressedSensing.SharpRIPAndIterativeRecovery.Internal
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# RIP Monotonicity and Restricted-Adjoint Operator Bounds

Monotonicity of the Restricted Isometry Property (`HasRIP.mono`) and restricted-adjoint operator
contraction (`HasRIP.restricted_adj_sub_le`) and noise amplification
(`HasRIP.restricted_adj_noise_le`) bounds on `Fin N → ℝ` ([FoucartRauhut2013]).

## Main results

* `Cslib.CompressedSensing.HasRIP.mono`: RIP monotonicity in sparsity order and constant.
* `Cslib.CompressedSensing.HasRIP.restricted_adj_sub_le`: off-diagonal restricted-adjoint
  contraction `‖(u - Aᵀ A u)_S‖₂ ≤ δ ‖u‖₂`.
* `Cslib.CompressedSensing.HasRIP.restricted_adj_noise_le`: restricted-adjoint noise bound
  `‖(Aᵀ e)_S‖₂ ≤ √(1 + δ) ‖e‖₂`.

## References

* [FoucartRauhut2013]
-/

assert_not_exists Complex

public section

namespace Cslib.CompressedSensing

open Finset Cslib.CompressedSensing.SharpRIPInternal
open scoped BigOperators

private lemma mulVec_adjoint {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ)
    (w : Fin N → ℝ) (e : Fin m → ℝ) :
    ∑ j : Fin N, w j * A.transpose.mulVec e j = ∑ i : Fin m, A.mulVec w i * e i := by
  sum_ring [Matrix.mulVec, dotProduct, Matrix.transpose_apply]

private lemma sum_restrictSupport_mul {N : ℕ} (S : Finset (Fin N)) (x y : Fin N → ℝ) :
    ∑ j : Fin N, restrictSupport S x j * y j = ∑ j ∈ S, x j * y j := by
  simp only [restrictSupport, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]

/-- Monotonicity of the Restricted Isometry Property in sparsity order and RIP constant. -/
theorem HasRIP.mono {m N s₁ s₂ : ℕ} {A : Matrix (Fin m) (Fin N) ℝ} {δ₁ δ₂ : ℝ}
    (hrip : HasRIP A s₂ δ₁) (hs : s₁ ≤ s₂) (hδ : δ₁ ≤ δ₂) :
    HasRIP A s₁ δ₂ := by
  obtain ⟨hδ₁, hbound⟩ := hrip
  refine ⟨hδ₁.trans hδ, fun x ⟨S, hS, h0⟩ => ?_⟩
  obtain ⟨hlo, hhi⟩ := hbound x ⟨S, hS.trans hs, h0⟩
  constructor <;> nlinarith [l2NormSq_nonneg x]

private lemma l2NormSq_polarization {N : ℕ} (u v : Fin N → ℝ) :
    l2NormSq (u + v) - l2NormSq (u - v) = 4 * ∑ j : Fin N, u j * v j ∧
      l2NormSq (u + v) + l2NormSq (u - v) = 2 * (l2NormSq u + l2NormSq v) := by
  constructor <;> sum_ring [l2NormSq, Pi.add_apply, Pi.sub_apply]

/-- **RIP restricted-adjoint contraction** ([FoucartRauhut2013]): `‖(u - Aᵀ A u)_S‖₂ ≤ δ ‖u‖₂`
when `S ∪ supp(u)` fits inside a set `W` of size `≤ K`. -/
theorem HasRIP.restricted_adj_sub_le {m N K : ℕ} {A : Matrix (Fin m) (Fin N) ℝ} {δ : ℝ}
    (hrip : HasRIP A K δ) (S : Finset (Fin N)) (u : Fin N → ℝ)
    (hcard : ∃ W : Finset (Fin N), W.card ≤ K ∧ S ⊆ W ∧ ∀ j : Fin N, j ∉ W → u j = 0) :
    l2Norm (restrictSupport S (u - A.transpose.mulVec (A.mulVec u))) ≤ δ * l2Norm u := by
  obtain ⟨hδ, hripB⟩ := hrip
  obtain ⟨W, hWK, hSW, huW⟩ := hcard
  set w := restrictSupport S (u - A.transpose.mulVec (A.mulVec u))
  by_cases hw0 : l2Norm w = 0
  · rw [hw0]
    exact mul_nonneg hδ (l2Norm_nonneg u)
  have hw_pos : 0 < l2Norm w := lt_of_le_of_ne (l2Norm_nonneg w) (Ne.symm hw0)
  have hu_pos : 0 < l2Norm u := lt_of_le_of_ne (l2Norm_nonneg u) fun h0 => hw0 <| by
    have hu_eq := (l2Norm_eq_zero_iff u).mp h0.symm
    exact (l2Norm_eq_zero_iff w).mpr <| funext fun j => by
      simp only [w, hu_eq, Matrix.mulVec_zero, sub_self, restrictSupport, Pi.zero_apply, ite_self]
  let t : ℝ := l2Norm u / l2Norm w
  let v : Fin N → ℝ := t • w
  have hv_normSq : l2NormSq v = l2NormSq u := by
    simp only [v, t, l2NormSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [← l2NormSq, ← l2NormSq, ← l2Norm_sq w, ← l2Norm_sq u]
    field_simp [hw_pos.ne']
  have hvW : ∀ j, j ∉ W → v j = 0 := fun j hj => by
    simp only [v, Pi.smul_apply, w, restrictSupport_of_notMem fun h => hj (hSW h), smul_zero]
  have hlo := (hripB (u + v) (isSparse_add_of_vanish hWK huW hvW)).1
  have hhi := (hripB (u - v) (isSparse_sub_of_vanish hWK huW hvW)).2
  obtain ⟨hpol_x, hpol_sum⟩ := l2NormSq_polarization u v
  have hpol_Ax := (l2NormSq_polarization (A.mulVec u) (A.mulVec v)).1
  rw [← Matrix.mulVec_add, ← Matrix.mulVec_sub] at hpol_Ax
  have hinner : ∑ j : Fin N, u j * v j - ∑ i : Fin m, A.mulVec u i * A.mulVec v i =
      l2Norm u * l2Norm w := by
    have h1 : ∑ i : Fin m, A.mulVec u i * A.mulVec v i =
        ∑ j : Fin N, v j * A.transpose.mulVec (A.mulVec u) j := by
      rw [mulVec_adjoint]
      sum_ring
    have h2 : l2NormSq w = ∑ j : Fin N, w j * (u - A.transpose.mulVec (A.mulVec u)) j := by
      rw [l2NormSq_restrictSupport_eq, sum_restrictSupport_mul]
      sum_ring
    have h3 : ∑ j : Fin N, u j * v j - ∑ i : Fin m, A.mulVec u i * A.mulVec v i =
        t * l2NormSq w := by
      rw [h1, h2]
      sum_ring [v, Pi.smul_apply, Pi.sub_apply]
    rw [h3, ← l2Norm_sq w]
    dsimp only [t]
    field_simp [hw_pos.ne']
  have hsq : l2Norm u ^ 2 = l2NormSq u := l2Norm_sq u
  nlinarith

/-- **RIP restricted-adjoint noise bound** ([FoucartRauhut2013]): `‖(Aᵀ e)_S‖₂ ≤ √(1 + δ) ‖e‖₂`
for `S.card ≤ K`. -/
theorem HasRIP.restricted_adj_noise_le {m N K : ℕ} {A : Matrix (Fin m) (Fin N) ℝ} {δ : ℝ}
    (hrip : HasRIP A K δ) {S : Finset (Fin N)} (hS : S.card ≤ K) (e : Fin m → ℝ) :
    l2Norm (restrictSupport S (A.transpose.mulVec e)) ≤ Real.sqrt (1 + δ) * l2Norm e := by
  set w := restrictSupport S (A.transpose.mulVec e)
  have hAw := l2Norm_mulVec_le_of_hasRIP hrip (isSparse_restrictSupport hS (A.transpose.mulVec e))
  have hsq : l2Norm w ^ 2 = ∑ i : Fin m, A.mulVec w i * e i := by
    rw [l2Norm_sq, ← mulVec_adjoint, sum_restrictSupport_mul, l2NormSq_restrictSupport_eq]
    sum_ring
  have hcs : l2Norm w ^ 2 ≤ l2Norm (A.mulVec w) * l2Norm e :=
    hsq.le.trans (sum_mul_le_l2Norm (A.mulVec w) e)
  nlinarith [mul_le_mul_of_nonneg_right hAw (l2Norm_nonneg e),
    l2Norm_nonneg w, mul_nonneg (Real.sqrt_nonneg (1 + δ)) (l2Norm_nonneg e)]

end Cslib.CompressedSensing
