/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Quantum.Algebra.AlgState
public import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Quantum.Algebra.Approx

/-!
# Averages in a state

Rigidity arguments average over questions, group elements and outcomes. Mathlib's uniform average
`𝔼 i ∈ s, f i` (`Finset.expect`) handles these averages, and the state norm `‖·‖_φ` behaves under
it like a norm:

* the triangle inequality, `‖∑ a_i‖_φ ≤ ∑ ‖a_i‖_φ` and `‖𝔼 a_i‖_φ ≤ 𝔼 ‖a_i‖_φ`
  (`Cslib.Quantum.AlgState.norm_sum_le`, `Cslib.Quantum.AlgState.norm_expect_le`);
* **Jensen**, `‖𝔼 a_i‖²_φ ≤ 𝔼 ‖a_i‖²_φ` (`Cslib.Quantum.AlgState.norm_expect_sq_le`);
* **Jensen with contractions**, `‖𝔼 u_i d_i‖²_φ ≤ 𝔼 ‖d_i‖²_φ` when every `u_i` is a contraction
  (`Cslib.Quantum.AlgState.norm_expect_mul_sq_le`). This is the core step of twirling and of the
  compression of regular representations.

## Main results

* `Cslib.Quantum.AlgState.norm_expect_sq_le`: Jensen for the state norm.
* `Cslib.Quantum.AlgState.norm_expect_mul_sq_le`: Jensen with contractions.
-/

public section

open Finset
open scoped BigOperators

namespace Cslib.Quantum.AlgState

variable {A : Type*} [Ring A] [StarRing A] [PartialOrder A] [StarOrderedRing A] [Algebra ℂ A]
  [StarModule ℂ A] [SelfAdjointDecompose A] (φ : AlgState A) {ι : Type*} (s : Finset ι)

/-- The triangle inequality over finite sums. -/
theorem norm_sum_le (a : ι → A) : φ.norm (∑ i ∈ s, a i) ≤ ∑ i ∈ s, φ.norm (a i) := by
  simpa [norm, map_sum] using _root_.norm_sum_le s fun i => φ.toPreGNS (a i)

/-- Squared state-norm distance through an intermediate operator. -/
theorem norm_sub_sq_le_through (a b c : A) :
    φ.norm (a - c) ^ 2 ≤ 2 * φ.norm (a - b) ^ 2 + 2 * φ.norm (b - c) ^ 2 := by
  simpa only [sub_add_sub_cancel, mul_add] using φ.norm_add_sq_le (a - b) (b - c)

/-- Averaged squared state-norm distance through an intermediate family. -/
theorem expect_norm_sub_sq_le_through (a b c : ι → A) :
    (𝔼 i ∈ s, φ.norm (a i - c i) ^ 2) ≤
      2 * (𝔼 i ∈ s, φ.norm (a i - b i) ^ 2) + 2 * (𝔼 i ∈ s, φ.norm (b i - c i) ^ 2) := by
  have h := expect_le_expect (s := s) fun i _ => φ.norm_sub_sq_le_through (a i) (b i) (c i)
  rwa [expect_add_distrib, ← mul_expect, ← mul_expect] at h

variable [Module ℚ≥0 A]

omit [StarRing A] [StarOrderedRing A] [StarModule ℂ A] [SelfAdjointDecompose A] in
/-- The real expectation in a state commutes with finite uniform averaging. -/
theorem re_apply_expect (f : ι → A) :
    (φ (𝔼 i ∈ s, f i)).re = 𝔼 i ∈ s, (φ (f i)).re := by
  have hcast (q : ℚ≥0) : (q : ℂ) = ((q : ℝ) : ℂ) := by norm_cast
  simp only [Finset.expect, ← NNRat.cast_smul_eq_nnqsmul ℂ, ← NNRat.cast_smul_eq_nnqsmul ℝ,
    map_smul, map_sum, smul_eq_mul, hcast, Complex.re_ofReal_mul, Complex.re_sum]

theorem norm_nnqsmul (q : ℚ≥0) (a : A) : φ.norm (q • a) = q * φ.norm a := by
  simp [← NNRat.cast_smul_eq_nnqsmul ℂ, norm_smul]

/-- The triangle inequality for averages. -/
theorem norm_expect_le (a : ι → A) : φ.norm (𝔼 i ∈ s, a i) ≤ 𝔼 i ∈ s, φ.norm (a i) :=
  le_expect_of_subadditive φ.norm_zero φ.norm_add_le fun n a => by
    rw [norm_nnqsmul, NNRat.smul_def]

/-- **Jensen** for the state norm: `‖𝔼_i a_i‖²_φ ≤ 𝔼_i ‖a_i‖²_φ`. -/
theorem norm_expect_sq_le (a : ι → A) :
    φ.norm (𝔼 i ∈ s, a i) ^ 2 ≤ 𝔼 i ∈ s, φ.norm (a i) ^ 2 :=
  (pow_le_pow_left₀ (φ.norm_nonneg _) (φ.norm_expect_le s a) 2).trans
    (s.sq_expect_le_expect_sq _)

/-- Squared distance to a fixed operator is convex under a nonempty finite average. -/
theorem norm_sub_expect_sq_le (hs : s.Nonempty) (a : A) (b : ι → A) :
    φ.norm (a - (𝔼 i ∈ s, b i)) ^ 2 ≤ 𝔼 i ∈ s, φ.norm (a - b i) ^ 2 := by
  simpa only [expect_sub_distrib, Finset.expect_const hs] using
    φ.norm_expect_sq_le s fun i => a - b i

/-- Squared distance from a finite average to a fixed operator. -/
theorem norm_expect_sub_sq_le (hs : s.Nonempty) (a : ι → A) (b : A) :
    φ.norm ((𝔼 i ∈ s, a i) - b) ^ 2 ≤ 𝔼 i ∈ s, φ.norm (a i - b) ^ 2 := by
  simpa only [expect_sub_distrib, Finset.expect_const hs] using
    φ.norm_expect_sq_le s fun i => a i - b

/-- If either family is first sampled on a subset of at least half the indices and compared
with the other on all indices, the two resulting distances control the distance of the full
averages. The common restricted averages supply the intermediate operators. -/
theorem norm_expect_sub_expect_sq_le_of_half [Fintype ι] [Nonempty ι]
    (hs : s.Nonempty) (hd : (1 / 2 : ℝ) ≤ s.dens) (a b : ι → A) :
    φ.norm ((𝔼 i, a i) - (𝔼 i, b i)) ^ 2 ≤
      12 * (𝔼 i ∈ s, 𝔼 j, φ.norm (a i - b j) ^ 2) +
      2 * (𝔼 j ∈ s, 𝔼 i, φ.norm (a i - b j) ^ 2) := by
  classical
  let aR := 𝔼 i ∈ s, a i
  let bR := 𝔼 j ∈ s, b j
  have hfwd : φ.norm (aR - 𝔼 i, b i) ^ 2 ≤ 𝔼 i ∈ s, 𝔼 j, φ.norm (a i - b j) ^ 2 :=
    (φ.norm_expect_sub_sq_le s hs a _).trans <|
      expect_le_expect fun i _ => φ.norm_sub_expect_sq_le univ univ_nonempty (a i) b
  have hrev : φ.norm ((𝔼 i, a i) - bR) ^ 2 ≤ 𝔼 j ∈ s, 𝔼 i, φ.norm (a i - b j) ^ 2 :=
    (φ.norm_sub_expect_sq_le s hs _ b).trans <|
      expect_le_expect fun j _ => φ.norm_expect_sub_sq_le univ univ_nonempty a (b j)
  have hrest (i : ι) :
      (𝔼 j ∈ s, φ.norm (a i - b j) ^ 2) ≤ 2 * 𝔼 j, φ.norm (a i - b j) ^ 2 := by
    have hmask : (s.dens : ℝ) * (𝔼 j ∈ s, φ.norm (a i - b j) ^ 2) ≤
        𝔼 j, φ.norm (a i - b j) ^ 2 := by
      rw [← NNRat.smul_def, ← Fintype.expect_ite_mem]
      exact expect_le_expect fun j _ => by split_ifs <;> simp [sq_nonneg]
    linarith [mul_le_mul_of_nonneg_right hd
      (expect_nonneg (s := s) fun j _ => sq_nonneg (φ.norm (a i - b j)))]
  have hmid : φ.norm (bR - aR) ^ 2 ≤ 2 * 𝔼 i ∈ s, 𝔼 j, φ.norm (a i - b j) ^ 2 := by
    rw [φ.norm_sub_comm, Finset.mul_expect]
    exact (φ.norm_expect_sub_sq_le s hs a bR).trans <| expect_le_expect fun i _ =>
      (φ.norm_sub_expect_sq_le s hs (a i) b).trans (hrest i)
  linarith [φ.norm_sub_sq_le_through (𝔼 i, a i) bR (𝔼 i, b i),
    φ.norm_sub_sq_le_through bR aR (𝔼 i, b i)]

/-- **Jensen with contractions**: `‖𝔼_i u_i d_i‖²_φ ≤ 𝔼_i ‖d_i‖²_φ` when every `u_i` is a
contraction. -/
theorem norm_expect_mul_sq_le {u d : ι → A} (hu : ∀ i ∈ s, star (u i) * u i ≤ 1) :
    φ.norm (𝔼 i ∈ s, u i * d i) ^ 2 ≤ 𝔼 i ∈ s, φ.norm (d i) ^ 2 :=
  (φ.norm_expect_sq_le s _).trans <| expect_le_expect fun i hi =>
    pow_le_pow_left₀ (φ.norm_nonneg _) (φ.norm_mul_le_of_star_mul_self_le_one (hu i hi) _) 2

end Cslib.Quantum.AlgState
