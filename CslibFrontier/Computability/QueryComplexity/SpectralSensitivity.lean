/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Huang
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import CslibFrontier.Foundations.Data.BitString.Flip

/-!
# Spectral sensitivity

The *sensitivity graph* `G_f` of a Boolean function `f` is the subgraph of the cube whose edges join
neighbors `x` and `x ⊕ eᵢ` with `f(x) ≠ f(x ⊕ eᵢ)` (`BitString.sensitivityGraph`). The
*spectral sensitivity* `λ(f)` is the spectral norm of its adjacency matrix `A_f`, the operator norm
on `ℓ²` of the cube (`BitString.spectralSensitivity`) [AaronsonBenDavidKothariRaoTal2021]. A
vertex of `G_f` has as many neighbors as `f` has sensitive coordinates there, so `λ(f) ≤ s(f)`
(`BitString.spectralSensitivity_le_sensitivity`).

Huang's proof of the sensitivity theorem shows `deg(f) ≤ λ(f)²`
(`QueryComplexity.degree_le_spectralSensitivity_sq`). A Fourier coefficient on a set `S` of
`deg(f)` coordinates gives a set `V` of more than half of the points in which every edge in a
direction of `S` is sensitive (`BitString.exists_two_pow_lt_two_mul_card_forall_isSensitiveCoord`).
Huang's eigenvector bound (`BitString.exists_nonneg_ne_zero_sqrt_card_mul_le_sum`) gives a nonzero
nonnegative `v` with `√|S| v ≤ A_f v` pointwise, so `√deg(f) ‖v‖² ≤ ⟨v, A_f v⟩ ≤ λ(f) ‖v‖²`.

Two criteria bound `λ(f)` in terms of the bilinear form
`⟨u, A_f w⟩ = ∑_x ∑_{i sensitive at x} u(x) w(x ⊕ eᵢ)`: from below by a nonnegative `v` with
`c v ≤ A_f v` (`BitString.le_spectralSensitivity_of_le_sum`), and from above by its values at
nonnegative unit vectors (`BitString.spectralSensitivity_le_of_forall_sum_le`), since `A_f` has
nonnegative entries. The second is how the adversary bound
`Cslib.Quantum.one_sub_mul_spectralSensitivity_le` bounds `λ(f)` by quantum queries.

**Source mapping** (numbering of arXiv:2010.12629v1). `sensitivityGraph` and
`spectralSensitivity` are Definition 7. `spectralSensitivity_le_sensitivity` is the second step
of Huang's proof as stated in §3 ("the spectral norm of an adjacency matrix is at most the maximum
degree"), and `degree_le_spectralSensitivity_sq` is Theorem 1. The source restricts `f` to a
subcube of dimension `deg(f)` and applies Huang's signing of the whole subcube; here the signing
along the directions of `S` (`BitString.signedAdjacency`) avoids the restriction.

## Main definitions

* `Cslib.BitString.sensitivityGraph`: the sensitivity graph `G_f`.
* `Cslib.BitString.spectralSensitivity`: the spectral sensitivity `λ(f) = ‖A_f‖`.

## Main results

* `Cslib.BitString.adjMatrix_sensitivityGraph_mulVec_apply`: `(A_f v)(x)` sums `v` over the
  neighbors of `x` across sensitive coordinates.
* `Cslib.BitString.inner_toEuclideanCLM_adjMatrix_sensitivityGraph`: the bilinear form
  `⟨u, A_f v⟩ = ∑_x ∑_{i sensitive at x} u(x) v(x ⊕ eᵢ)`.
* `Cslib.BitString.le_spectralSensitivity_of_le_sum`,
  `Cslib.BitString.spectralSensitivity_le_of_forall_sum_le`: lower and upper criteria for `λ(f)`.
* `Cslib.BitString.spectralSensitivity_le_sensitivity`: `λ(f) ≤ s(f)`.
* `Cslib.QueryComplexity.degree_le_spectralSensitivity_sq`: `deg(f) ≤ λ(f)²`.

## References

* [S. Aaronson, S. Ben-David, R. Kothari, S. Rao, A. Tal, *Degree vs. approximate degree and
  quantum implications of Huang's sensitivity theorem*][AaronsonBenDavidKothariRaoTal2021]
* [H. Huang, *Induced subgraphs of hypercubes and a proof of the Sensitivity
  Conjecture*][Huang2019]
-/

public section

namespace Cslib

open Finset Function
open scoped Matrix

variable {n : ℕ}

namespace BitString

/-- A coordinate `i` is sensitive at `x` exactly when it is sensitive at `x ⊕ eᵢ`, the other end
of the edge. -/
theorem isSensitiveCoord_update_not_iff {f : BooleanFunction n} {x : BitString n} {i : Fin n} :
    IsSensitiveCoord f (update x i (!x i)) i ↔ IsSensitiveCoord f x i := by
  simp only [IsSensitiveCoord, update_self, Bool.not_not, update_idem, update_eq_self, ne_comm]

/-- **Summing over the sensitive edges from either end**: each edge of the sensitivity graph in
direction `i` is counted once from each of its ends. -/
theorem sum_sum_sensitiveCoords_update {M : Type*} [AddCommMonoid M] (f : BooleanFunction n)
    (g : Fin n → BitString n → M) :
    ∑ x, ∑ i ∈ sensitiveCoords f x, g i (update x i (!x i)) =
      ∑ x, ∑ i ∈ sensitiveCoords f x, g i x := by
  simp only [sensitiveCoords, sum_filter]
  rw [sum_comm, sum_comm (f := fun x i => if IsSensitiveCoord f x i then g i x else 0)]
  exact sum_congr rfl fun i _ => by
    simpa only [isSensitiveCoord_update_not_iff] using
      sum_update_not i fun x => if IsSensitiveCoord f x i then g i x else 0

/-- The **sensitivity graph** `G_f` of `f` [AaronsonBenDavidKothariRaoTal2021]: the subgraph of
the cube joining `x` and `x ⊕ eᵢ` when `i` is sensitive for `f` at `x`, that is, when
`f(x) ≠ f(x ⊕ eᵢ)`. -/
def sensitivityGraph (f : BooleanFunction n) : SimpleGraph (BitString n) where
  Adj x y := ∃ i, IsSensitiveCoord f x i ∧ update x i (!x i) = y
  symm := ⟨by
    rintro x y ⟨i, hi, rfl⟩
    exact ⟨i, isSensitiveCoord_update_not_iff.2 hi, by
      simp only [update_self, Bool.not_not, update_idem, update_eq_self]⟩⟩
  loopless := ⟨by
    rintro x ⟨i, -, h⟩
    have := congrFun h i
    simp only [update_self] at this
    cases x i <;> simp at this⟩

/-- `x` and `y` are adjacent in the sensitivity graph when `y = x ⊕ eᵢ` for a coordinate `i`
sensitive at `x`. -/
theorem sensitivityGraph_adj {f : BooleanFunction n} {x y : BitString n} :
    (sensitivityGraph f).Adj x y ↔ ∃ i, IsSensitiveCoord f x i ∧ update x i (!x i) = y :=
  Iff.rfl

/-- Adjacency in the sensitivity graph is decidable. -/
instance instDecidableRelSensitivityGraphAdj (f : BooleanFunction n) :
    DecidableRel (sensitivityGraph f).Adj := fun x y =>
  inferInstanceAs (Decidable (∃ i, IsSensitiveCoord f x i ∧ update x i (!x i) = y))

/-- The neighbors of `x` in the sensitivity graph are its neighbors across sensitive
coordinates. -/
theorem neighborFinset_sensitivityGraph (f : BooleanFunction n) (x : BitString n) :
    (sensitivityGraph f).neighborFinset x =
      (sensitiveCoords f x).image fun i => update x i (!x i) :=
  Finset.ext fun _ => by simp [sensitivityGraph_adj]

/-- The adjacency matrix of the sensitivity graph sums over the neighbors across sensitive
coordinates: `(A_f v)(x) = ∑_{i sensitive at x} v(x ⊕ eᵢ)`. -/
theorem adjMatrix_sensitivityGraph_mulVec_apply (f : BooleanFunction n) (v : BitString n → ℝ)
    (x : BitString n) :
    ((sensitivityGraph f).adjMatrix ℝ *ᵥ v) x =
      ∑ i ∈ sensitiveCoords f x, v (update x i (!x i)) := by
  rw [SimpleGraph.adjMatrix_mulVec_apply, neighborFinset_sensitivityGraph,
    sum_image fun i _ j _ h => update_not_injective x h]

/-- The **spectral sensitivity** `λ(f)` [AaronsonBenDavidKothariRaoTal2021]: the spectral norm of
the adjacency matrix `A_f` of the sensitivity graph, its operator norm on the Euclidean space of
real functions on the cube. By `Matrix.l2_opNorm_toEuclideanCLM` it is the norm of `A_f` for the
scoped `ℓ²` operator norm on matrices (`Matrix.Norms.L2Operator`). -/
noncomputable def spectralSensitivity (f : BooleanFunction n) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((sensitivityGraph f).adjMatrix ℝ)‖

/-- Spectral sensitivity is the operator norm of the adjacency matrix of the sensitivity graph on
the Euclidean space of real functions on the cube. -/
theorem spectralSensitivity_eq_opNorm (f : BooleanFunction n) :
    spectralSensitivity f =
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((sensitivityGraph f).adjMatrix ℝ)‖ := by
  unfold spectralSensitivity
  rfl

/-- Spectral sensitivity is nonnegative. -/
theorem spectralSensitivity_nonneg (f : BooleanFunction n) : 0 ≤ spectralSensitivity f :=
  norm_nonneg _

open scoped RealInnerProductSpace in
/-- **The bilinear form of `A_f`**: `⟨u, A_f v⟩ = ∑_x ∑_{i sensitive at x} u(x) v(x ⊕ eᵢ)`. -/
theorem inner_toEuclideanCLM_adjMatrix_sensitivityGraph (f : BooleanFunction n)
    (u v : BitString n → ℝ) :
    ⟪WithLp.toLp 2 u, Matrix.toEuclideanCLM (𝕜 := ℝ) ((sensitivityGraph f).adjMatrix ℝ)
      (WithLp.toLp 2 v)⟫ =
      ∑ x, ∑ i ∈ sensitiveCoords f x, u x * v (update x i (!x i)) := by
  simp only [Matrix.inner_toEuclideanCLM, dotProduct, adjMatrix_sensitivityGraph_mulVec_apply,
    mul_sum]

/-- **Lower criterion**: a nonzero nonnegative `v` with `c v(x) ≤ (A_f v)(x)` at every point
witnesses `c ≤ λ(f)`. -/
theorem le_spectralSensitivity_of_le_sum {f : BooleanFunction n} {v : BitString n → ℝ} {c : ℝ}
    (hv : 0 ≤ v) (hv0 : v ≠ 0)
    (h : ∀ x, c * v x ≤ ∑ i ∈ sensitiveCoords f x, v (update x i (!x i))) :
    c ≤ spectralSensitivity f := by
  set A := Matrix.toEuclideanCLM (𝕜 := ℝ) ((sensitivityGraph f).adjMatrix ℝ)
  set w : EuclideanSpace ℝ (BitString n) := WithLp.toLp 2 v
  have hw : 0 < ‖w‖ := norm_pos_iff.2 fun h0 => hv0 (congrArg WithLp.ofLp h0)
  have h₁ : c * ‖w‖ ^ 2 ≤ inner ℝ w (A w) := by
    rw [EuclideanSpace.real_norm_sq_eq, inner_toEuclideanCLM_adjMatrix_sensitivityGraph, mul_sum]
    exact sum_le_sum fun x _ => by
      rw [← mul_sum, sq, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (h x) (hv x)
  rw [spectralSensitivity_eq_opNorm]
  exact le_of_mul_le_mul_right (h₁.trans <| (real_inner_le_norm _ _).trans <| by
    nlinarith [A.le_opNorm w, norm_nonneg w]) (by positivity)

/-- **Upper criterion**: `λ(f) ≤ K` if `⟨u, A_f w⟩ ≤ K` for all nonnegative unit vectors `u`
and `w`. Since `A_f` has nonnegative entries, replacing a pair of unit vectors by their absolute
values does not decrease the form. -/
theorem spectralSensitivity_le_of_forall_sum_le {f : BooleanFunction n} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ u w : BitString n → ℝ, 0 ≤ u → 0 ≤ w → ∑ x, u x ^ 2 = 1 → ∑ x, w x ^ 2 = 1 →
      ∑ x, ∑ i ∈ sensitiveCoords f x, u x * w (update x i (!x i)) ≤ K) :
    spectralSensitivity f ≤ K := by
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun z => ?_
  set y := Matrix.toEuclideanCLM (𝕜 := ℝ) ((sensitivityGraph f).adjMatrix ℝ) z
  rcases (norm_nonneg y).eq_or_lt with ha | ha
  · exact ha ▸ by positivity
  have hb : 0 < ‖z‖ := (norm_nonneg z).lt_of_ne' fun h0 => by simp [y, norm_eq_zero.1 h0] at ha
  have h₁ : ‖y‖ ^ 2 ≤ ∑ x, ∑ i ∈ sensitiveCoords f x,
      |y.ofLp x| * |z.ofLp (update x i (!x i))| :=
    real_inner_self_eq_norm_sq y ▸
      (inner_toEuclideanCLM_adjMatrix_sensitivityGraph f y.ofLp z.ofLp).symm ▸
      sum_le_sum fun x _ => sum_le_sum fun i _ =>
        abs_mul (y.ofLp x) (z.ofLp (update x i (!x i))) ▸ le_abs_self _
  have hsq (v : EuclideanSpace ℝ (BitString n)) (hv : 0 < ‖v‖) :
      ∑ x, (|v.ofLp x| / ‖v‖) ^ 2 = 1 := by
    simpa only [div_pow, sq_abs, ← sum_div, ← EuclideanSpace.real_norm_sq_eq] using
      div_self (pow_pos hv 2).ne'
  have h₂ := h (fun x => |y.ofLp x| / ‖y‖) (fun x => |z.ofLp x| / ‖z‖)
    (fun _ => by positivity) (fun _ => by positivity) (hsq y ha) (hsq z hb)
  simp only [div_mul_div_comm, ← sum_div, div_le_iff₀ (by positivity : 0 < ‖y‖ * ‖z‖)] at h₂
  nlinarith

/-- **Spectral sensitivity is at most sensitivity**: `λ(f) ≤ s(f)`, the second step of Huang's
proof [AaronsonBenDavidKothariRaoTal2021]. By `2 u(x) w(y) ≤ u(x)² + w(y)²`, the form at unit
vectors is at most half the sum of `s_x(f) u(x)²` and `s_y(f) w(y)²` over the points. -/
theorem spectralSensitivity_le_sensitivity (f : BooleanFunction n) :
    spectralSensitivity f ≤ sensitivity f := by
  refine spectralSensitivity_le_of_forall_sum_le (by positivity) fun u w _ _ hu1 hw1 => ?_
  have hdeg (v : BitString n → ℝ) (hv1 : ∑ x, v x ^ 2 = 1) :
      ∑ x, ∑ _i ∈ sensitiveCoords f x, v x ^ 2 ≤ sensitivity f :=
    (sum_le_sum fun x _ => by
      simpa only [sum_const, nsmul_eq_mul, sensitivityAt] using mul_le_mul_of_nonneg_right
        (Nat.cast_le.2 (sensitivityAt_le_sensitivity f x)) (sq_nonneg (v x))).trans_eq
      (by rw [← mul_sum, hv1, mul_one])
  have h₃ : 2 * ∑ x, ∑ i ∈ sensitiveCoords f x, u x * w (update x i (!x i)) ≤
      ∑ x, ∑ _i ∈ sensitiveCoords f x, u x ^ 2 +
        ∑ x, ∑ i ∈ sensitiveCoords f x, w (update x i (!x i)) ^ 2 := by
    simpa only [mul_sum, ← sum_add_distrib] using sum_le_sum fun x _ =>
      sum_le_sum fun i _ => (by nlinarith [sq_nonneg (u x - w (update x i (!x i)))] :
        2 * (u x * w (update x i (!x i))) ≤ u x ^ 2 + w (update x i (!x i)) ^ 2)
  linarith [hdeg u hu1, sum_sum_sensitiveCoords_update f (fun _ y => w y ^ 2) ▸ hdeg w hw1]

end BitString

namespace QueryComplexity

open BitString

/-- **Huang's sensitivity theorem, spectral form**: the degree of a Boolean function is at most the
square of its spectral sensitivity, `deg(f) ≤ λ(f)²` [AaronsonBenDavidKothariRaoTal2021],
Theorem 1, from the proof of [Huang2019]. -/
theorem degree_le_spectralSensitivity_sq (f : BooleanFunction n) :
    (degree f : ℝ) ≤ spectralSensitivity f ^ 2 := by
  rcases Nat.eq_zero_or_pos (degree f) with h0 | hpos
  · simpa [h0] using sq_nonneg (spectralSensitivity f)
  rw [degree_eq_totalDegree_signVal] at hpos ⊢
  obtain ⟨S, hS, hne⟩ := exists_card_eq_totalDegree_fourierCoeff_ne_zero hpos.ne'
  obtain ⟨V, hV, hsens⟩ := exists_two_pow_lt_two_mul_card_forall_isSensitiveCoord hne
  obtain ⟨v, hv, hv0, hvV, hvS⟩ := exists_nonneg_ne_zero_sqrt_card_mul_le_sum
    (by rwa [Fintype.card_fin]) S
  have h : √(#S : ℝ) ≤ spectralSensitivity f := le_spectralSensitivity_of_le_sum hv hv0 fun x =>
    if hx : x ∈ V then (hvS x).trans <| sum_le_sum_of_subset_of_nonneg
      (fun i hi => mem_sensitiveCoords.2 (hsens x hx i (mem_filter.1 hi).1 (mem_filter.1 hi).2))
      fun _ _ _ => hv _
    else by
      simpa only [hvV x hx, mul_zero] using
        sum_nonneg fun i (_ : i ∈ sensitiveCoords f x) => hv (update x i (!x i))
  rw [← hS, ← Real.sq_sqrt (Nat.cast_nonneg #S)]
  gcongr

end QueryComplexity

end Cslib
