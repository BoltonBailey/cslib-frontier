/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.Walk
import CslibFrontier.Foundations.Data.Finset.Expect

/-!
# The hitting property of expander walks

A random walk on a good expander is unlikely to stay inside a small set of vertices for long.
The study of this *hitting property* began with [Ajtai, Komlós and
Szemerédi][AjtaiKomlosSzemeredi1987]; the sharp bound is due to [Kahale][Kahale1995], as credited
in [Vadhan, Section 4.6][Vadhan2012]. We follow the operator-decomposition proof of Vadhan
(Theorem 4.17), allowing a different set at each step and retaining the initial density factor.
If the sets `B 0, B 1, …` all have density
at most `μ` and `λ = λ(G)`, a walk of length `t` from a uniformly random vertex has
`vᵢ ∈ B i` for all `i ≤ t` with probability at most `μ (μ + λ (1 - μ)) ^ t`
(`Cslib.RotationMap.dens_filter_forall_walkAt_mem_le`). The `t + 1` vertices of the walk are
sampled from a seed space of cardinality `|V| * |D| ^ t`, against `|V| ^ (t + 1)` for
independent vertices. When `μ < 1` and `λ < 1`, the probability of remaining in the sets
decays exponentially in `t`. This is the probabilistic estimate underlying expander-walk
error reduction for one-sided error; no machine-level error-reduction theorem is asserted here.

The expected product of weights `h i` at the vertices of a walk from `v` is computed by alternating
the walk operator with multiplication by the weights (`Cslib.RotationMap.weightedWalk`,
`Cslib.RotationMap.expect_prod_walkAt`). For indicator weights, each step multiplies the second
moment of a function supported on a set of density at most `μ` by at most
`((1 - λ) μ + λ) ^ 2`: the walk operator is `(1 - λ)` times the projection onto the constants plus
an operator of norm at most `λ`
(`Cslib.RotationMap.expect_walk_sub_one_sub_spectralExpansion_sq_le`), and the projection of a
function supported on a small set is small (`Cslib.RotationMap.expect_ite_mem_walk_sq_le`).

## Main definitions

* `Cslib.RotationMap.weightedWalk`: the expected product of weights along a random walk.

## Main results

* `Cslib.RotationMap.expect_prod_walkAt`: the expected product of weights along a walk from a
  vertex is the weighted walk.
* `Cslib.RotationMap.expect_walk_sub_one_sub_spectralExpansion_sq_le`: subtracting `(1 - λ)` times
  the mean from `G.walk x` leaves second moment at most `λ ^ 2` times the second moment of `x`.
* `Cslib.RotationMap.expect_ite_mem_walk_sq_le`: one step of a walk restricted to a small set.
* `Cslib.RotationMap.dens_filter_forall_walkAt_mem_le`: the hitting property.
* `Cslib.RotationMap.dens_filter_forall_walkAt_mem_le_pow`: the usual power bound for remaining
  in sets of density at most `μ`.
* `Cslib.RotationMap.dens_filter_forall_walkAt_notMem_le`: a walk misses a set of density `δ`
  with probability at most `(1 - δ) (1 - (1 - λ) δ) ^ t`.

## References

* [M. Ajtai, J. Komlós, E. Szemerédi, *Deterministic simulation in
  LOGSPACE*][AjtaiKomlosSzemeredi1987]
* [N. Kahale, *Eigenvalues and expansion of regular graphs*][Kahale1995]
* [S. P. Vadhan, *Pseudorandomness*][Vadhan2012]
* [S. Hoory, N. Linial, A. Wigderson, *Expander graphs and their
  applications*][HooryLinialWigderson2006]
-/

@[expose] public section

namespace Cslib.RotationMap

open Finset
open scoped BigOperators

variable {V D : Type*} (G : RotationMap V D)

section WeightedWalk

variable [Fintype D]

/-- The *weighted walk* `G.weightedWalk t h`: the function whose value at `v` is the expected
product `∏_{i ≤ t} h i vᵢ` of the weights `h i` at the vertices `v₀ = v, v₁, …, v_t` of a uniformly
random walk of length `t` from `v` (`expect_prod_walkAt`). It multiplies by `h 0` after a step of
the walk operator applied to the weighted walk of the shifted weights. -/
noncomputable def weightedWalk : ℕ → (ℕ → V → ℝ) → V → ℝ
  | 0, h => h 0
  | t + 1, h => h 0 * G.walk (weightedWalk t fun i => h (i + 1))

/-- The weighted walk of length `0` is the weight `h 0`. -/
@[simp]
theorem weightedWalk_zero (h : ℕ → V → ℝ) : G.weightedWalk 0 h = h 0 :=
  rfl

/-- The weighted walk of length `t + 1` multiplies by `h 0` after a step of the walk operator
applied to the weighted walk of length `t` of the shifted weights. -/
theorem weightedWalk_succ (t : ℕ) (h : ℕ → V → ℝ) :
    G.weightedWalk (t + 1) h = h 0 * G.walk (G.weightedWalk t fun i => h (i + 1)) :=
  rfl

/-- The expected product of the weights `h i` at the vertices of a uniformly random walk of length
`t` from `v` is the weighted walk at `v`. -/
theorem expect_prod_walkAt (t : ℕ) (h : ℕ → V → ℝ) (v : V) :
    𝔼 k : Fin t → D, ∏ i ∈ range (t + 1), h i (G.walkAt (v, k) i) = G.weightedWalk t h v := by
  induction t generalizing h v with
  | zero => simp
  | succ t ih =>
    simp only [Fin.expect_univ_cons, prod_range_succ' _ (t + 1), walkAt_cons_succ, walkAt_zero,
      ← expect_mul, ih (fun i => h (i + 1)), weightedWalk_succ, Pi.mul_apply, walk_apply,
      mul_comm (h 0 v)]

/-- The average of the weighted walk is the expected product of the weights along a uniformly
random walk. -/
theorem expect_weightedWalk [Fintype V] (t : ℕ) (h : ℕ → V → ℝ) :
    𝔼 v, G.weightedWalk t h v = 𝔼 p : V × (Fin t → D), ∏ i ∈ range (t + 1), h i (G.walkAt p i) := by
  rw [Fintype.expect_prod_type]
  exact expect_congr rfl fun v _ => (G.expect_prod_walkAt t h v).symm

end WeightedWalk

section Hitting

variable [Fintype V] [Fintype D]

/-- Subtracting `(1 - λ(G))` times the mean from `G.walk x` leaves second moment at most
`λ(G) ^ 2` times the second moment of `x`. -/
theorem expect_walk_sub_one_sub_spectralExpansion_sq_le [Nonempty V] [Nonempty D]
    (x : V → ℝ) :
    𝔼 v, (G.walk x v - (1 - G.spectralExpansion) * 𝔼 u, x u) ^ 2 ≤
      G.spectralExpansion ^ 2 * 𝔼 v, x v ^ 2 := by
  set ℓ := G.spectralExpansion
  set α := 𝔼 v, x v
  have hw₀ : 𝔼 v, (x v - α) = 0 := Fintype.expect_balance x
  have hyw (v : V) : G.walk x v - (1 - ℓ) * α = ℓ * α + G.walk (fun v => x v - α) v := by
    simp only [walk_apply, expect_sub_distrib, Fintype.expect_const]
    ring
  have hbound := G.expect_walk_sq_le_spectralExpansion_sq_mul hw₀
  simp only [hyw, add_sq, sub_sq, expect_add_distrib, expect_sub_distrib, mul_assoc,
    ← mul_expect, ← expect_mul, G.expect_walk_eq_zero hw₀, Fintype.expect_const, mul_zero,
    add_zero, mul_pow, mul_sub, mul_add] at hbound ⊢
  nlinarith [sq α]

variable [DecidableEq V]

/-- One step of a walk restricted to a small set: if `x` vanishes outside a set `C`, and `B` and `C`
have density at most `μ`, then restricting `G.walk x` to `B` gives second moment at most
`((1 - λ(G)) μ + λ(G)) ^ 2` times that of `x`. -/
theorem expect_ite_mem_walk_sq_le [Nonempty D] {B C : Finset V} {μ : ℝ} (hB : (dens B : ℝ) ≤ μ)
    (hC : (dens C : ℝ) ≤ μ) {x : V → ℝ} (hx : ∀ v ∉ C, x v = 0) :
    𝔼 v, (if v ∈ B then G.walk x v else 0) ^ 2 ≤
      ((1 - G.spectralExpansion) * μ + G.spectralExpansion) ^ 2 * 𝔼 v, x v ^ 2 := by
  rcases isEmpty_or_nonempty V with _ | _
  · simp
  set ℓ := G.spectralExpansion
  have hμ : 0 ≤ μ := (NNRat.cast_nonneg _).trans hB
  simp only [show ∀ v, (if v ∈ B then G.walk x v else 0) =
      (1 - ℓ) * (if v ∈ B then 𝔼 u, x u else 0) +
        1 * (if v ∈ B then G.walk x v - (1 - ℓ) * 𝔼 u, x u else 0) from
    fun _ => by split_ifs <;> simp]
  refine (Fintype.expect_add_sq_le (A := 𝔼 v, x v ^ 2) (sub_nonneg.2 G.spectralExpansion_le_one)
    zero_le_one hμ G.spectralExpansion_nonneg ?_ ?_).trans_eq (by ring)
  · simp only [show ∀ v, (if v ∈ B then 𝔼 u, x u else 0) ^ 2 =
        (if v ∈ B then (1 : ℝ) else 0) * (𝔼 u, x u) ^ 2 from fun _ => by split_ifs <;> simp,
      ← expect_mul, Fintype.expect_boole_mem, pow_two μ, mul_assoc]
    exact mul_le_mul hB ((Fintype.sq_expect_le_dens_mul_expect_sq_of_eq_zero hx).trans
      (mul_le_mul_of_nonneg_right hC (expect_nonneg fun _ _ => sq_nonneg _))) (sq_nonneg _) hμ
  · exact (expect_le_expect fun _ _ => by split_ifs <;> simp [ℓ, sq_nonneg]).trans
      (G.expect_walk_sub_one_sub_spectralExpansion_sq_le x)

omit [Fintype V] in
/-- The indicator-weighted walk vanishes outside `B 0`. -/
private theorem weightedWalk_ite_eq_zero_of_notMem (t : ℕ) (B : ℕ → Finset V) {v : V}
    (hv : v ∉ B 0) :
    G.weightedWalk t (fun i v => if v ∈ B i then (1 : ℝ) else 0) v = 0 := by
  cases t <;> simp [weightedWalk_succ, hv]

/-- The second moment of the indicator-weighted walk decays by `((1 - λ(G)) μ + λ(G)) ^ 2` at each
step when every set `B i` has density at most `μ`. -/
private theorem expect_weightedWalk_ite_sq_le [Nonempty D] {μ : ℝ} (t : ℕ) (B : ℕ → Finset V)
    (hB : ∀ i, (dens (B i) : ℝ) ≤ μ) :
    𝔼 v, G.weightedWalk t (fun i v => if v ∈ B i then (1 : ℝ) else 0) v ^ 2 ≤
      ((1 - G.spectralExpansion) * μ + G.spectralExpansion) ^ (2 * t) * μ := by
  induction t generalizing B with
  | zero =>
    simpa only [weightedWalk_zero, Fintype.expect_boole_mem_sq, mul_zero, pow_zero, one_mul]
      using hB 0
  | succ t ih =>
    simp only [weightedWalk_succ, Pi.mul_apply, boole_mul]
    refine (G.expect_ite_mem_walk_sq_le (hB 0) (hB 1) fun _ =>
      G.weightedWalk_ite_eq_zero_of_notMem t (fun i => B (i + 1))).trans ?_
    exact (mul_le_mul_of_nonneg_left (ih _ fun i => hB (i + 1)) (sq_nonneg _)).trans_eq (by ring)

/-- **The hitting property of expander walks**, following [Vadhan, Theorem 4.17][Vadhan2012]
(the sharp bound is due to [Kahale][Kahale1995]), with varying sets and the initial density
factor retained: if the sets `B i` have density at most
`μ`, a uniformly random walk of length `t` has its `i`-th vertex in `B i` for every `i ≤ t` with
probability at most `μ (μ + λ(G) (1 - μ)) ^ t`. -/
theorem dens_filter_forall_walkAt_mem_le [Nonempty D] {B : ℕ → Finset V} {μ : ℝ}
    (hB : ∀ i, (dens (B i) : ℝ) ≤ μ) (t : ℕ) :
    (dens {p : V × (Fin t → D) | ∀ i ≤ t, G.walkAt p i ∈ B i} : ℝ) ≤
      μ * (μ + G.spectralExpansion * (1 - μ)) ^ t := by
  have hμ : 0 ≤ μ := (NNRat.cast_nonneg _).trans (hB 0)
  rw [show (dens {p : V × (Fin t → D) | ∀ i ≤ t, G.walkAt p i ∈ B i} : ℝ) =
      𝔼 v, G.weightedWalk t (fun i v => if v ∈ B i then 1 else 0) v by
    rw [expect_weightedWalk, ← Fintype.expect_boole]
    exact expect_congr rfl fun _ _ => by simp [prod_ite_zero]]
  refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg hμ (pow_nonneg
    (by nlinarith [G.spectralExpansion_nonneg, G.spectralExpansion_le_one]) t))).2
  refine (Fintype.sq_expect_le_dens_mul_expect_sq_of_eq_zero fun _ =>
    G.weightedWalk_ite_eq_zero_of_notMem t B).trans ?_
  exact (mul_le_mul (hB 0) (G.expect_weightedWalk_ite_sq_le t B hB)
    (expect_nonneg fun _ _ => sq_nonneg _) hμ).trans_eq (by ring)

/-- The usual power form of the hitting bound: the probability that every vertex belongs to its
specified set is at most `(μ + λ(G) (1 - μ)) ^ (t + 1)`. -/
theorem dens_filter_forall_walkAt_mem_le_pow [Nonempty D] {B : ℕ → Finset V} {μ : ℝ}
    (hB : ∀ i, (dens (B i) : ℝ) ≤ μ) (hμ : μ ≤ 1) (t : ℕ) :
    (dens {p : V × (Fin t → D) | ∀ i ≤ t, G.walkAt p i ∈ B i} : ℝ) ≤
      (μ + G.spectralExpansion * (1 - μ)) ^ (t + 1) := by
  have hμ₀ : 0 ≤ μ := (NNRat.cast_nonneg _).trans (hB 0)
  rw [pow_succ']
  exact (G.dens_filter_forall_walkAt_mem_le hB t).trans <| mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (mul_nonneg G.spectralExpansion_nonneg (sub_nonneg.2 hμ)))
    (pow_nonneg (by nlinarith [G.spectralExpansion_nonneg]) t)

/-- A uniformly started walk misses a set of density `δ` with probability at most
`(1 - δ) (1 - (1 - λ(G)) δ) ^ t`. -/
theorem dens_filter_forall_walkAt_notMem_le [Nonempty V] [Nonempty D] (A : Finset V) (t : ℕ) :
    (dens {p : V × (Fin t → D) | ∀ i ≤ t, G.walkAt p i ∉ A} : ℝ) ≤
      (1 - (dens A : ℝ)) * (1 - (1 - G.spectralExpansion) * (dens A : ℝ)) ^ t := by
  have hsum : (dens Aᶜ : ℝ) + dens A = 1 :=
    mod_cast (compl_eq_univ_sdiff (s := A) ▸
      (dens_sdiff_add_dens_eq_dens (subset_univ A)).trans dens_univ)
  simpa only [mem_compl, show 1 - (dens A : ℝ) + G.spectralExpansion * (1 - (1 - dens A)) =
    1 - (1 - G.spectralExpansion) * dens A by ring] using
    G.dens_filter_forall_walkAt_mem_le (B := fun _ => Aᶜ) (μ := 1 - dens A) (fun _ => by linarith) t

end Hitting

end Cslib.RotationMap
