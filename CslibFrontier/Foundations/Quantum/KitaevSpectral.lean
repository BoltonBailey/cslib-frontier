/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.JordanProjectors
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Order.Chebyshev

/-!
# Kitaev's Geometrical Lemma, Path-Laplacian Gap, and Clock-Space Soundness

This module formalizes the spectral lower-bound machinery underlying Kitaev's circuit-to-Hamiltonian
clock construction ([KitaevShenVyalyi2002], Section 14.4, Lemma 14.4):

1. **Kitaev's Geometrical Lemma** (`ProjectorPair.norm_sq_P0_add_P1_le`,
   `ProjectorPair.kitaev_geometrical_lemma`, `ProjectorPair.kitaev_geometrical_lemma_of_norm_mul`):
   for orthogonal projections `P0, P1` on a complex Hilbert space whose range angle satisfies
   `‖⟪P0 ψ, P1 ψ⟫_ℂ‖ ≤ c * ‖P0 ψ‖ * ‖P1 ψ‖` (in particular, when `‖P1 (P0 u)‖ ≤ c * ‖u‖`),
   every state `ψ` obeys `‖P0 ψ‖² + ‖P1 ψ‖² ≤ (1 + c) * ‖ψ‖²` and hence
   `(1 - c) * ‖ψ‖² ≤ ‖(1 - P0) ψ‖² + ‖(1 - P1) ψ‖²`.
2. **Vector-Valued Path-Laplacian Spectral Gap** (`pathMean`, `pathLaplacian_var_le`,
   `pathLaplacian_spectral_gap`): an elementary telescoping Cauchy–Schwarz bound showing that any
   sequence `v : Fin (T + 1) → V` in a complex inner product space satisfies
   `(1 / (T + 1)²) * ∑ i, ‖v i - pathMean v‖² ≤ (1 / 2) * ∑ k : Fin T, ‖v k.succ - v k.castSucc‖²`.
3. **Combined Kitaev Clock-Space Soundness** (`kitaev_clock_soundness`): combining the geometrical
   lemma on clock-register histories with the path-Laplacian gap yields the `Ω((1 - √s) / (T + 1)³)`
   ground-energy lower bound for history-state Hamiltonians with endpoint projections `P0, P1`
   satisfying `‖P1 (P0 φ)‖ ≤ √s * ‖φ‖`.

## Main definitions

* `Cslib.Quantum.pathMean`: uniform average `(T + 1)⁻¹ • ∑ t, v t` of a path `v : Fin (T + 1) → V`.

## Main results

* `Cslib.Quantum.ProjectorPair.norm_sq_P0_add_P1_le`: `‖P0 ψ‖² + ‖P1 ψ‖² ≤ (1 + c) * ‖ψ‖²`.
* `Cslib.Quantum.ProjectorPair.kitaev_geometrical_lemma`:
  `(1 - c) * ‖ψ‖² ≤ ‖(1 - P0) ψ‖² + ‖(1 - P1) ψ‖²` ([KitaevShenVyalyi2002], Lemma 14.4).
* `Cslib.Quantum.ProjectorPair.kitaev_geometrical_lemma_of_norm_mul`: operator-norm corollary of
  Kitaev's geometrical lemma.
* `Cslib.Quantum.pathLaplacian_var_le`, `Cslib.Quantum.pathLaplacian_spectral_gap`: elementary
  `Ω(1 / (T + 1)²)` Poincaré / path-Laplacian spectral gap in any complex inner product space.
* `Cslib.Quantum.kitaev_clock_soundness`: combined `((1 - √s) / (2 (T + 1)³)) * ∑ ‖v t‖²` lower
  bound for Kitaev clock-space Hamiltonians.

## References

* [A. Yu. Kitaev, A. H. Shen, M. N. Vyalyi, *Classical and Quantum Computation*]
  [KitaevShenVyalyi2002], Section 14.4, Lemma 14.4.
-/

public section

namespace Cslib.Quantum

open Finset
open scoped InnerProductSpace

/-! ### Elementary inner-product helpers -/

section Helpers

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Finite-sum Cauchy–Schwarz inequality for complex inner products. -/
private theorem sq_norm_sum_inner_le {ι : Type*} [Fintype ι] (a b : ι → V) :
    ‖∑ t : ι, ⟪a t, b t⟫_ℂ‖ ^ 2 ≤ (∑ t : ι, ‖a t‖ ^ 2) * (∑ t : ι, ‖b t‖ ^ 2) :=
  (pow_le_pow_left₀ (norm_nonneg _)
    ((norm_sum_le univ _).trans (sum_le_sum fun t _ => norm_inner_le_norm (a t) (b t))) 2).trans
    (sum_mul_sq_le_sq_mul_sq univ (fun t => ‖a t‖) (fun t => ‖b t‖))

private theorem sum_norm_sub_sq_eq {ι : Type*} [Fintype ι] (v u : ι → V)
    (hu : ∑ t, (⟪v t, u t⟫_ℂ).re = ∑ t, ‖u t‖ ^ 2) :
    ∑ t, ‖v t - u t‖ ^ 2 = ∑ t, ‖v t‖ ^ 2 - ∑ t, ‖u t‖ ^ 2 := by
  simp_rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, hu]
  ring

/-- Abstract finite-sum projection bound: if `u, w` satisfy `∑ Re ⟪v t, u t⟫ = ∑ ‖u t‖²`,
`∑ Re ⟪v t, w t⟫ = ∑ ‖w t‖²`, and `‖∑ ⟪u t, w t⟫‖² ≤ c² (∑ ‖u t‖²) (∑ ‖w t‖²)` with `0 ≤ c`,
then `∑ ‖u t‖² + ∑ ‖w t‖² ≤ (1 + c) * ∑ ‖v t‖²`. -/
private theorem sum_norm_sq_add_le {ι : Type*} [Fintype ι] (v u w : ι → V) {c : ℝ} (hc : 0 ≤ c)
    (hu : ∑ t, (⟪v t, u t⟫_ℂ).re = ∑ t, ‖u t‖ ^ 2)
    (hw : ∑ t, (⟪v t, w t⟫_ℂ).re = ∑ t, ‖w t‖ ^ 2)
    (hcross : ‖∑ t, ⟪u t, w t⟫_ℂ‖ ^ 2 ≤ c ^ 2 * (∑ t, ‖u t‖ ^ 2) * (∑ t, ‖w t‖ ^ 2)) :
    ∑ t, ‖u t‖ ^ 2 + ∑ t, ‖w t‖ ^ 2 ≤ (1 + c) * ∑ t, ‖v t‖ ^ 2 := by
  set Sv := ∑ t, ‖v t‖ ^ 2
  set Su := ∑ t, ‖u t‖ ^ 2
  set Sw := ∑ t, ‖w t‖ ^ 2
  have hSv0 : 0 ≤ Sv := sum_nonneg fun _ _ => sq_nonneg _
  have hSu0 : 0 ≤ Su := sum_nonneg fun _ _ => sq_nonneg _
  have hSw0 : 0 ≤ Sw := sum_nonneg fun _ _ => sq_nonneg _
  have hre_cross : 2 * ∑ t, (⟪u t, w t⟫_ℂ).re ≤ c * (Su + Sw) := by
    have h1 : ∑ t, (⟪u t, w t⟫_ℂ).re ≤ ‖∑ t, ⟪u t, w t⟫_ℂ‖ := by
      rw [← Complex.re_sum]
      exact Complex.re_le_norm _
    have h2 : (2 * ‖∑ t, ⟪u t, w t⟫_ℂ‖) ^ 2 ≤ (c * (Su + Sw)) ^ 2 := by
      nlinarith [hcross, sq_nonneg (Su - Sw), sq_nonneg c]
    nlinarith [h1, h2, norm_nonneg (∑ t, ⟪u t, w t⟫_ℂ), mul_nonneg hc (add_nonneg hSu0 hSw0)]
  have hsum_add : ∑ t, ‖u t + w t‖ ^ 2 ≤ (1 + c) * (Su + Sw) := by
    simp_rw [norm_add_sq (𝕜 := ℂ), RCLike.re_to_complex, sum_add_distrib, ← mul_sum]
    linarith
  have hcs : (Su + Sw) ^ 2 ≤ Sv * ∑ t, ‖u t + w t‖ ^ 2 := by
    have hle : Su + Sw ≤ ‖∑ t, ⟪v t, u t + w t⟫_ℂ‖ := by
      simpa only [Complex.re_sum, inner_add_right, Complex.add_re, sum_add_distrib, hu, hw] using
        Complex.re_le_norm (∑ t, ⟪v t, u t + w t⟫_ℂ)
    exact (pow_le_pow_left₀ (by linarith) hle 2).trans (sq_norm_sum_inner_le v (fun t => u t + w t))
  rcases eq_or_lt_of_le (add_nonneg hSu0 hSw0) with h0 | hpos
  · rw [← h0]
    positivity
  · nlinarith [mul_le_mul_of_nonneg_left hsum_add hSv0, hcs]

end Helpers

/-! ### Kitaev's Geometrical Lemma -/

namespace ProjectorPair

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem proj_idem {P : H →L[ℂ] H} (hIdem : P * P = P) (x : H) : P (P x) = P x :=
  congrArg (fun f : H →L[ℂ] H => f x) hIdem

private theorem inner_eq_inner_proj {P : H →L[ℂ] H} (hIdem : P * P = P) (hSA : IsSelfAdjoint P)
    (u v : H) : ⟪u, P v⟫_ℂ = ⟪P u, P v⟫_ℂ := by
  have hadj : ContinuousLinearMap.adjoint P = P := hSA
  calc ⟪u, P v⟫_ℂ = ⟪u, (ContinuousLinearMap.adjoint P) (P v)⟫_ℂ := by rw [hadj, proj_idem hIdem]
    _ = ⟪P u, P v⟫_ℂ := ContinuousLinearMap.adjoint_inner_right P u (P v)

private theorem norm_sq_one_sub_proj {P : H →L[ℂ] H} (hIdem : P * P = P) (hSA : IsSelfAdjoint P)
    (ψ : H) : ‖(1 - P) ψ‖ ^ 2 = ‖ψ‖ ^ 2 - ‖P ψ‖ ^ 2 := by
  change ‖ψ - P ψ‖ ^ 2 = _
  rw [norm_sub_sq (𝕜 := ℂ), inner_eq_inner_proj hIdem hSA, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  ring

/-- **Kitaev's projection sum bound** ([KitaevShenVyalyi2002], Lemma 14.4):
if orthogonal projections `P0, P1` satisfy `‖⟪P0 ψ, P1 ψ⟫_ℂ‖ ≤ c * ‖P0 ψ‖ * ‖P1 ψ‖` with `0 ≤ c`,
then `‖P0 ψ‖² + ‖P1 ψ‖² ≤ (1 + c) * ‖ψ‖²` for every `ψ`. -/
theorem norm_sq_P0_add_P1_le (π : ProjectorPair H) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ ψ : H, ‖⟪π.P0 ψ, π.P1 ψ⟫_ℂ‖ ≤ c * ‖π.P0 ψ‖ * ‖π.P1 ψ‖) (ψ : H) :
    ‖π.P0 ψ‖ ^ 2 + ‖π.P1 ψ‖ ^ 2 ≤ (1 + c) * ‖ψ‖ ^ 2 := by
  have hcross : ‖⟪π.P0 ψ, π.P1 ψ⟫_ℂ‖ ^ 2 ≤ c ^ 2 * ‖π.P0 ψ‖ ^ 2 * ‖π.P1 ψ‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (h ψ) 2
  simpa only [Fintype.sum_unique] using
    sum_norm_sq_add_le (ι := Unit) (fun _ => ψ) (fun _ => π.P0 ψ) (fun _ => π.P1 ψ) hc
      (by rw [Fintype.sum_unique, Fintype.sum_unique,
        inner_eq_inner_proj π.isIdemp_P0 π.isSelfAdjoint_P0, ← RCLike.re_to_complex,
        ← norm_sq_eq_re_inner (𝕜 := ℂ)])
      (by rw [Fintype.sum_unique, Fintype.sum_unique,
        inner_eq_inner_proj π.isIdemp_P1 π.isSelfAdjoint_P1, ← RCLike.re_to_complex,
        ← norm_sq_eq_re_inner (𝕜 := ℂ)])
      (by simpa only [Fintype.sum_unique] using hcross)

/-- **Kitaev's Geometrical Lemma** ([KitaevShenVyalyi2002], Lemma 14.4):
if orthogonal projections `P0, P1` satisfy `‖⟪P0 ψ, P1 ψ⟫_ℂ‖ ≤ c * ‖P0 ψ‖ * ‖P1 ψ‖` with `0 ≤ c`,
then `(1 - c) * ‖ψ‖² ≤ ‖(1 - P0) ψ‖² + ‖(1 - P1) ψ‖²` for every `ψ`. -/
theorem kitaev_geometrical_lemma (π : ProjectorPair H) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ ψ : H, ‖⟪π.P0 ψ, π.P1 ψ⟫_ℂ‖ ≤ c * ‖π.P0 ψ‖ * ‖π.P1 ψ‖) (ψ : H) :
    (1 - c) * ‖ψ‖ ^ 2 ≤ ‖(1 - π.P0) ψ‖ ^ 2 + ‖(1 - π.P1) ψ‖ ^ 2 := by
  rw [norm_sq_one_sub_proj π.isIdemp_P0 π.isSelfAdjoint_P0,
    norm_sq_one_sub_proj π.isIdemp_P1 π.isSelfAdjoint_P1]
  linarith [π.norm_sq_P0_add_P1_le hc h ψ]

private theorem norm_inner_P0_P1_le_of_norm_mul (π : ProjectorPair H) {c : ℝ}
    (h : ∀ u : H, ‖π.P1 (π.P0 u)‖ ≤ c * ‖u‖) (φ : H) :
    ‖⟪π.P0 φ, π.P1 φ⟫_ℂ‖ ≤ c * ‖π.P0 φ‖ * ‖π.P1 φ‖ := by
  have hP1P0 : ‖π.P1 (π.P0 φ)‖ ≤ c * ‖π.P0 φ‖ := by
    simpa only [proj_idem π.isIdemp_P0] using h (π.P0 φ)
  rw [inner_eq_inner_proj π.isIdemp_P1 π.isSelfAdjoint_P1]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hP1P0 (norm_nonneg _))

/-- Operator-norm form of Kitaev's geometrical lemma ([KitaevShenVyalyi2002], Lemma 14.4):
if `‖P1 (P0 u)‖ ≤ c * ‖u‖` for all `u` with `0 ≤ c`, then
`(1 - c) * ‖ψ‖² ≤ ‖(1 - P0) ψ‖² + ‖(1 - P1) ψ‖²` for every `ψ`. -/
theorem kitaev_geometrical_lemma_of_norm_mul (π : ProjectorPair H) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ u : H, ‖π.P1 (π.P0 u)‖ ≤ c * ‖u‖) (ψ : H) :
    (1 - c) * ‖ψ‖ ^ 2 ≤ ‖(1 - π.P0) ψ‖ ^ 2 + ‖(1 - π.P1) ψ‖ ^ 2 :=
  π.kitaev_geometrical_lemma hc (π.norm_inner_P0_P1_le_of_norm_mul h) ψ

end ProjectorPair

/-! ### Vector-Valued Path-Laplacian Spectral Gap -/

/-- Uniform path average `((T + 1) : ℂ)⁻¹ • ∑ t : Fin (T + 1), v t`. -/
@[expose] noncomputable def pathMean {V : Type*} [AddCommGroup V] [Module ℂ V] {T : ℕ}
    (v : Fin (T + 1) → V) : V :=
  (((T + 1 : ℝ) : ℂ)⁻¹) • ∑ t : Fin (T + 1), v t

section PathLaplacian

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private theorem sum_sub_pathMean {T : ℕ} (v : Fin (T + 1) → V) :
    ∑ t : Fin (T + 1), (v t - pathMean v) = 0 := by
  have hne : ((T : ℂ) + 1) ≠ 0 := by exact_mod_cast (show (T + 1 : ℝ) ≠ 0 by positivity)
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
    pathMean, smul_smul, Nat.cast_add, Nat.cast_one, Complex.ofReal_add, Complex.ofReal_natCast,
    Complex.ofReal_one, mul_inv_cancel₀ hne, one_smul, sub_self]

/-- Pairwise-difference variance identity:
`∑ i, ∑ j, ‖v i - v j‖² = 2 * (T + 1) * ∑ i, ‖v i - pathMean v‖²`. -/
private theorem sum_pair_norm_sub_sq {T : ℕ} (v : Fin (T + 1) → V) :
    ∑ i : Fin (T + 1), ∑ j : Fin (T + 1), ‖v i - v j‖ ^ 2 =
      2 * (T + 1 : ℝ) * ∑ i : Fin (T + 1), ‖v i - pathMean v‖ ^ 2 := by
  let x : Fin (T + 1) → V := fun i => v i - pathMean v
  have hcross : ∑ i : Fin (T + 1), ∑ j : Fin (T + 1), (⟪x i, x j⟫_ℂ).re = 0 := by
    have h1 : ∑ i, ∑ j, ⟪x i, x j⟫_ℂ = 0 := by
      dsimp only [x]
      simp_rw [← inner_sum, ← sum_inner, sum_sub_pathMean v, inner_zero_left]
    simpa only [Complex.re_sum, Complex.zero_re] using congrArg Complex.re h1
  have hpair : ∑ i : Fin (T + 1), ∑ j : Fin (T + 1), ‖v i - v j‖ ^ 2 =
      2 * (T + 1 : ℝ) * (∑ i : Fin (T + 1), ‖x i‖ ^ 2) -
        2 * ∑ i : Fin (T + 1), ∑ j : Fin (T + 1), (⟪x i, x j⟫_ℂ).re := by
    have hsub (i j : Fin (T + 1)) : v i - v j = x i - x j :=
      (sub_sub_sub_cancel_right (v i) (v j) (pathMean v)).symm
    sum_ring [hsub, norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex, card_univ, Fintype.card_fin,
      Nat.cast_add, Nat.cast_one]
  rw [hpair, hcross, mul_zero, sub_zero]

omit [InnerProductSpace ℂ V] in
/-- Every pairwise squared difference along a path is bounded by `T` times the path energy. -/
private theorem norm_sub_sq_le_mul_energy {T : ℕ} (v : Fin (T + 1) → V) (i j : Fin (T + 1)) :
    ‖v i - v j‖ ^ 2 ≤ (T : ℝ) * ∑ k : Fin T, ‖v k.succ - v k.castSucc‖ ^ 2 := by
  have hle_of_le (a b : Fin (T + 1)) (hab : a.val ≤ b.val) :
      ‖v b - v a‖ ^ 2 ≤ (T : ℝ) * ∑ k : Fin T, ‖v k.succ - v k.castSucc‖ ^ 2 := by
    let f : ℕ → V := fun k => if hk : k < T + 1 then v ⟨k, hk⟩ else 0
    have htele : v b - v a = ∑ k ∈ Ico a.val b.val, (f (k + 1) - f k) := by
      rw [sum_Ico_eq_sub _ hab, sum_range_sub, sum_range_sub]
      simp only [f, a.isLt, b.isLt, ↓reduceDIte, sub_sub_sub_cancel_right]
    have hcard : ((Ico a.val b.val).card : ℝ) ≤ T := by
      rw [Nat.card_Ico]; exact_mod_cast (by omega : b.val - a.val ≤ T)
    have hE : ∑ k : Fin T, ‖v k.succ - v k.castSucc‖ ^ 2 =
        ∑ k ∈ range T, ‖f (k + 1) - f k‖ ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact sum_congr rfl fun k _ => by
        simp only [f, Nat.succ_lt_succ k.isLt, Nat.lt_succ_of_lt k.isLt, ↓reduceDIte]
        rfl
    have hsum_le : ∑ k ∈ Ico a.val b.val, ‖f (k + 1) - f k‖ ^ 2 ≤
        ∑ k : Fin T, ‖v k.succ - v k.castSucc‖ ^ 2 := by
      rw [hE]
      exact sum_le_sum_of_subset_of_nonneg
        (fun k hk => mem_range.mpr (by have := (mem_Ico.mp hk).2; omega))
        fun _ _ _ => sq_nonneg _
    calc ‖v b - v a‖ ^ 2
        ≤ (∑ k ∈ Ico a.val b.val, ‖f (k + 1) - f k‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (htele ▸ norm_sum_le _ _) 2
      _ ≤ ((Ico a.val b.val).card : ℝ) * ∑ k ∈ Ico a.val b.val, ‖f (k + 1) - f k‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ (T : ℝ) * ∑ k : Fin T, ‖v k.succ - v k.castSucc‖ ^ 2 :=
          mul_le_mul hcard hsum_le (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg T)
  rcases le_total i.val j.val with hij | hji
  · rw [norm_sub_rev]; exact hle_of_le i j hij
  · exact hle_of_le j i hji

/-- **Path-Laplacian variance bound**: for any sequence `v : Fin (T + 1) → V` in a complex inner
product space, the total squared deviation from `pathMean v` is bounded by
`((T * (T + 1)) / 2)` times the path-Laplacian Dirichlet energy. -/
theorem pathLaplacian_var_le {T : ℕ} (v : Fin (T + 1) → V) :
    ∑ i : Fin (T + 1), ‖v i - pathMean v‖ ^ 2 ≤
      ((T * (T + 1) : ℝ) / 2) * ∑ k : Fin T, ‖v k.succ - v k.castSucc‖ ^ 2 := by
  have hpair : ∑ i : Fin (T + 1), ∑ j : Fin (T + 1), ‖v i - v j‖ ^ 2 ≤
      ((T + 1 : ℝ) * (T + 1 : ℝ)) * ((T : ℝ) * ∑ k : Fin T, ‖v k.succ - v k.castSucc‖ ^ 2) := by
    calc ∑ i : Fin (T + 1), ∑ j : Fin (T + 1), ‖v i - v j‖ ^ 2
        ≤ ∑ _i : Fin (T + 1), ∑ _j : Fin (T + 1),
            ((T : ℝ) * ∑ k : Fin T, ‖v k.succ - v k.castSucc‖ ^ 2) :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => norm_sub_sq_le_mul_energy v i j
      _ = _ := by sum_ring [card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  rw [sum_pair_norm_sub_sq v] at hpair
  nlinarith only [hpair, show (0 : ℝ) < T + 1 by positivity]

/-- **Vector-valued path-Laplacian spectral gap `Ω(1 / (T + 1)²)`**:
for any sequence `v : Fin (T + 1) → V` in a complex inner product space,
`(1 / (T + 1)²) * ∑ i, ‖v i - pathMean v‖² ≤ (1 / 2) * ∑ k : Fin T, ‖v k.succ - v k.castSucc‖²`. -/
theorem pathLaplacian_spectral_gap {T : ℕ} (v : Fin (T + 1) → V) :
    ((1 : ℝ) / ((T + 1 : ℝ) ^ 2)) * ∑ i : Fin (T + 1), ‖v i - pathMean v‖ ^ 2 ≤
      (1 / 2 : ℝ) * ∑ k : Fin T, ‖v k.succ - v k.castSucc‖ ^ 2 := by
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  have hE0 : 0 ≤ ∑ k : Fin T, ‖v k.succ - v k.castSucc‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  nlinarith [pathLaplacian_var_le v, hE0, Nat.cast_nonneg (α := ℝ) T]

end PathLaplacian

/-! ### Combined Kitaev Clock-Space Soundness Theorem -/

/-- **Combined Kitaev Clock-Space Soundness Theorem** ([KitaevShenVyalyi2002], Section 14.4):
for orthogonal endpoint projections `P0, P1` on a complex Hilbert space `V` satisfying the
soundness bound `‖P1 (P0 φ)‖ ≤ √s * ‖φ‖` (`0 ≤ s ≤ 1`) and any clock horizon `1 ≤ T`, every
history vector `v : Fin (T + 1) → V` satisfies
`((1 - √s) / (2 * (T + 1)³)) * ∑ t, ‖v t‖² ≤ ‖(1 - P0) (v 0)‖² + ‖(1 - P1) (v T)‖² +
(1 / 2) * ∑ k, ‖v k.succ - v k.castSucc‖²`. -/
theorem kitaev_clock_soundness {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (π : ProjectorPair V) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hsound : ∀ φ : V, ‖π.P1 (π.P0 φ)‖ ≤ Real.sqrt s * ‖φ‖)
    {T : ℕ} (hT : 1 ≤ T) (v : Fin (T + 1) → V) :
    ((1 - Real.sqrt s) / (2 * ((T + 1 : ℝ) ^ 3))) * ∑ t : Fin (T + 1), ‖v t‖ ^ 2 ≤
      ‖(1 - π.P0) (v ⟨0, Nat.zero_lt_succ T⟩)‖ ^ 2 +
      ‖(1 - π.P1) (v (Fin.last T))‖ ^ 2 +
      (1 / 2 : ℝ) * ∑ k : Fin T, ‖v k.succ - v k.castSucc‖ ^ 2 := by
  let t0 : Fin (T + 1) := ⟨0, Nat.zero_lt_succ T⟩
  let tT : Fin (T + 1) := Fin.last T
  have ht0_ne_tT : t0 ≠ tT := fun h => by
    have := congrArg Fin.val h
    simp only [t0, tT, Fin.val_last] at this
    omega
  let m : V := pathMean v
  let P : Fin (T + 1) → V →L[ℂ] V := fun t => if t = t0 then π.P0 else if t = tT then π.P1 else 1
  have hP (t : Fin (T + 1)) : P t * P t = P t ∧ IsSelfAdjoint (P t) := by
    dsimp only [P]
    split_ifs
    · exact ⟨π.isIdemp_P0, π.isSelfAdjoint_P0⟩
    · exact ⟨π.isIdemp_P1, π.isSelfAdjoint_P1⟩
    · exact ⟨mul_one 1, IsSelfAdjoint.one _⟩
  let u : Fin (T + 1) → V := fun _ => m
  let w : Fin (T + 1) → V := fun t => P t (v t)
  let uTilde : Fin (T + 1) → V := fun t => P t m
  have hu : ∑ t, (⟪v t, u t⟫_ℂ).re = ∑ t, ‖u t‖ ^ 2 := by
    have h0 : ∑ t, ⟪v t - m, m⟫_ℂ = 0 := by rw [← sum_inner, sum_sub_pathMean, inner_zero_left]
    have hre := congrArg Complex.re h0
    simp only [inner_sub_left, Complex.re_sum, Complex.sub_re, Complex.zero_re, sum_sub_distrib,
      sub_eq_zero] at hre
    simpa only [← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ)] using hre
  have hw : ∑ t, (⟪v t, w t⟫_ℂ).re = ∑ t, ‖w t‖ ^ 2 :=
    sum_congr rfl fun t _ => by
      rw [ProjectorPair.inner_eq_inner_proj (hP t).1 (hP t).2, ← RCLike.re_to_complex,
        ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hsplit (f : Fin (T + 1) → ℝ) (hf : ∀ t, t ≠ t0 → t ≠ tT → f t = 0) :
      ∑ t, f t = f t0 + f tT :=
    sum_eq_add t0 tT ht0_ne_tT (fun t _ ⟨h0, hL⟩ => hf t h0 hL) (by simp) (by simp)
  have hdiff_w : ∑ t, ‖v t - w t‖ ^ 2 = ‖(1 - π.P0) (v t0)‖ ^ 2 + ‖(1 - π.P1) (v tT)‖ ^ 2 := by
    rw [hsplit _ fun t h0 hL => by simp [w, P, h0, hL]]
    simp only [w, P, ht0_ne_tT.symm, ↓reduceIte]
    rfl
  have hsum_uTilde_le :
      ∑ t, ‖uTilde t‖ ^ 2 ≤ (((T : ℝ) + Real.sqrt s) / (T + 1 : ℝ)) * ∑ t, ‖u t‖ ^ 2 := by
    have hP0P1 := π.norm_sq_P0_add_P1_le (Real.sqrt_nonneg s)
      (π.norm_inner_P0_P1_le_of_norm_mul hsound) m
    have hd := hsplit (fun t => ‖uTilde t‖ ^ 2 - ‖m‖ ^ 2) fun t h0 hL => by simp [uTilde, P, h0, hL]
    simp only [uTilde, P, ht0_ne_tT.symm, ↓reduceIte, sum_sub_distrib, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hd
    simp only [u, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [hP0P1, hd]
  set r : ℝ := ((T : ℝ) + Real.sqrt s) / (T + 1 : ℝ)
  have hr0 : 0 ≤ r := by positivity
  have hcross : ‖∑ t, ⟪u t, w t⟫_ℂ‖ ^ 2 ≤
      (Real.sqrt r) ^ 2 * (∑ t, ‖u t‖ ^ 2) * (∑ t, ‖w t‖ ^ 2) := by
    have hiuw : ∑ t, ⟪u t, w t⟫_ℂ = ∑ t, ⟪uTilde t, w t⟫_ℂ :=
      sum_congr rfl fun t _ => ProjectorPair.inner_eq_inner_proj (hP t).1 (hP t).2 m (v t)
    rw [hiuw, Real.sq_sqrt hr0]
    exact (sq_norm_sum_inner_le uTilde w).trans
      (mul_le_mul_of_nonneg_right hsum_uTilde_le (sum_nonneg fun _ _ => sq_nonneg _))
  have hgeom : (1 - Real.sqrt r) * ∑ t, ‖v t‖ ^ 2 ≤
      ∑ t, ‖v t - m‖ ^ 2 + (‖(1 - π.P0) (v t0)‖ ^ 2 + ‖(1 - π.P1) (v tT)‖ ^ 2) := by
    have hadd := sum_norm_sq_add_le v u w (Real.sqrt_nonneg r) hu hw hcross
    have hdu := sum_norm_sub_sq_eq v u hu
    have hdw := sum_norm_sub_sq_eq v w hw
    linarith [hdiff_w]
  have h1sub : (1 - Real.sqrt s) / (2 * (T + 1 : ℝ)) ≤ 1 - Real.sqrt r := by
    have hsq1 : Real.sqrt s ≤ 1 := by nlinarith [Real.sq_sqrt hs0, Real.sqrt_nonneg s]
    have hsq : Real.sqrt r ^ 2 ≤ (1 - (1 - Real.sqrt s) / (2 * (T + 1 : ℝ))) ^ 2 := by
      rw [Real.sq_sqrt hr0]
      have hdiff : (1 - (1 - Real.sqrt s) / (2 * (T + 1 : ℝ))) ^ 2 - r =
          ((1 - Real.sqrt s) / (2 * (T + 1 : ℝ))) ^ 2 := by
        simp only [r]
        field_simp
        ring
      nlinarith [sq_nonneg ((1 - Real.sqrt s) / (2 * (T + 1 : ℝ)))]
    have hpos : 0 ≤ 1 - (1 - Real.sqrt s) / (2 * (T + 1 : ℝ)) :=
      sub_nonneg.mpr (div_le_one_of_le₀ (by linarith [Real.sqrt_nonneg s]) (by positivity))
    nlinarith [hsq, Real.sqrt_nonneg r, hpos]
  have hinv_le : (1 : ℝ) / ((T + 1 : ℝ) ^ 2) ≤ 1 :=
    div_le_one_of_le₀ (by nlinarith [Nat.cast_nonneg (α := ℝ) T]) (by positivity)
  have hscaled := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right h1sub (sum_nonneg fun _ _ => sq_nonneg _)).trans hgeom)
    (by positivity : 0 ≤ (1 : ℝ) / ((T + 1 : ℝ) ^ 2))
  have hlhs : ((1 : ℝ) / ((T + 1 : ℝ) ^ 2)) *
      (((1 - Real.sqrt s) / (2 * (T + 1 : ℝ))) * ∑ t, ‖v t‖ ^ 2) =
      ((1 - Real.sqrt s) / (2 * ((T + 1 : ℝ) ^ 3))) * ∑ t, ‖v t‖ ^ 2 := by field_simp
  nlinarith [hscaled, hlhs, pathLaplacian_spectral_gap v, hinv_le,
    sq_nonneg ‖(1 - π.P0) (v t0)‖, sq_nonneg ‖(1 - π.P1) (v tT)‖]

end Cslib.Quantum
