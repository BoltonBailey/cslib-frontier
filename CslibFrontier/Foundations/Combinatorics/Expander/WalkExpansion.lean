/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Expander.Spectrum
import CslibFrontier.Tactic.SumRing

/-!
# Multi-step cut-walk bounds and one-sided spectral edge expansion on rotation maps

For a regular multigraph `G : Cslib.RotationMap V D` of degree `d = |D|` on `n = |V|` vertices
(with parallel edges and self-loops allowed), the one-sided 1-step expander mixing bound
`Cslib.RotationMap.le_card_interedges_compl_of_expect_mul_walk_le` gives
`(1 - λ₂(G)) d |S| |Sᶜ| ≤ n #(G.interedges S Sᶜ)`. When `λ₂(G)` is close to `1`—in particular on
small-degree regular and bipartite Ramanujan graphs where `-1` is an eigenvalue of `G.walk`—higher
powers of `G.walk` yield strictly sharper one-sided edge-expansion bounds because the polynomial
lower bounds remain nonnegative across `[-1, λ₂(G)]`. All multi-step cut-walk inequalities and
sum-of-squares spectral bounds below are original to this formalization:

1. **Combinatorial 2-step and 3-step cut-walk upper bounds
   (`walk_two_le_mul_card_interedges`, `walk_three_le_mul_card_interedges`):**
   Counting `k`-step dart walks from `S` to `Sᶜ` in terms of `#(G.interedges S Sᶜ)`:
   * For `k = 2`, splitting at the middle vertex gives
     `d² n 𝔼 1_S · G.walk² 1_{Sᶜ} ≤ (2 d - 2) #(G.interedges S Sᶜ)`.
   * For `k = 3`, partitioning the middle dart across `S × S`, `Sᶜ × Sᶜ`, `S × Sᶜ`, and `Sᶜ × S`
     bounds the 3-step cut-walk count via the bilinear cut-degree form
     `d(d - a) + d(d - b) + (d - a)(d - b) + a b ≤ 3 d² - 4 d + 2` for `a, b ∈ [1, d]`, giving
     `d³ n 𝔼 1_S · G.walk³ 1_{Sᶜ} ≤ (3 d² - 4 d + 2) #(G.interedges S Sᶜ)`.
2. **One-sided 2-step and 3-step spectral bounds via `orthogonalWalk` and `secondEigenvalue`
   (`walk2_le_card_interedges_compl_of_secondEigenvalue_le`, `walk2_le_card_interedges_compl`,
   `walk3_le_card_interedges_compl_of_secondEigenvalue_le`, `walk3_le_card_interedges_compl`):**
   Expanding the centered cut vector in the orthonormal eigenbasis of `G.orthogonalWalk` on
   `orthogonalSubmodule V` (where every eigenvalue `ν` satisfies `-1 ≤ ν ≤ G.secondEigenvalue`
   without any `μ < 1` or `2 ≤ d` restriction):
   * **2-step bound:** From `(1 - ν²) + (1 - μ)(1 - ν) - 2(1 - μ) = (1 + ν)(μ - ν) ≥ 0` on
     `[-1, μ]`, any `μ ≥ λ₂(G)` satisfies
     `2 (1 - μ) d² |S| |Sᶜ| ≤ ((3 - μ) d - 2) n #(G.interedges S Sᶜ)`.
   * **3-step SOS bound:** From
     `(1 - ν³) - (3 / 4) μ² (1 - ν) - (1 - μ)(1 + μ / 2)² = (μ - ν)(ν + μ / 2)² ≥ 0` for all
     real `ν ≤ μ`, any `μ ≥ λ₂(G)` satisfies
     `(1 - μ) (1 + μ / 2)² d³ |S| |Sᶜ| ≤ ((3 - (3 / 4) μ²) d² - 4 d + 2) n #(G.interedges S Sᶜ)`.

## Dominance regimes vs. 1-step mixing

Let `lam = d μ` (`μ = λ₂(G) < 1`):

* **2-step vs. 1-step:** `walk2_le_card_interedges_compl` multiplies the 1-step bound
  `(d - lam) |S| |Sᶜ| / n` by `2 d / (3 d - 2 - lam)`, strictly improving 1-step iff
  `d - 2 < lam < d` (`1 - 2 / d < μ < 1`), matching 1-step at `lam = d - 2`, and **losing to
  1-step whenever `lam < d - 2`** (in particular on `d`-regular Ramanujan graphs `lam = 2 √(d - 1)`
  for all `d ≥ 7`, while winning for `2 ≤ d ≤ 6`).
* **3-step SOS vs. 1-step and 2-step:** As `μ → 1⁻` (`lam → d⁻`), the 3-step multiplier approaches
  `9 d² / (9 d² - 16 d + 8)`, which strictly beats both 1-step (`1`) and 2-step (`d / (d - 1)`) for
  every `d ≥ 2` (`9 d² (d - 1) - d (9 d² - 16 d + 8) = d (7 d - 8) > 0`). However, at the Ramanujan
  threshold `lam = 2 √(d - 1)`, 3-step beats 2-step and 1-step for `d ∈ {3, 4}`, loses to 2-step at
  `d = 5` (`49 / 180 < 5 / 18`), and is **strictly weaker than 1-step mixing for every `d ≥ 6`**
  (approaching `1 / 3` of the 1-step bound as `d → ∞`).

## Main results

* `Cslib.RotationMap.walk_two_le_mul_card_interedges`: combinatorial 2-step cut-walk upper bound.
* `Cslib.RotationMap.walk_three_le_mul_card_interedges`: combinatorial 3-step cut-walk upper bound.
* `Cslib.RotationMap.walk2_le_card_interedges_compl_of_secondEigenvalue_le`,
  `Cslib.RotationMap.walk2_le_card_interedges_compl`: one-sided 2-step spectral edge expansion.
* `Cslib.RotationMap.walk3_le_card_interedges_compl_of_secondEigenvalue_le`,
  `Cslib.RotationMap.walk3_le_card_interedges_compl`: one-sided 3-step SOS spectral edge expansion.

## References

* [S. Hoory, N. Linial, A. Wigderson, *Expander graphs and their
  applications*][HooryLinialWigderson2006]
-/

public section

namespace Cslib.RotationMap

open Finset
open scoped BigOperators RealInnerProductSpace

variable {V D : Type*} [Fintype V] [Fintype D] (G : RotationMap V D)

section CutWalks

variable [DecidableEq V]

/-- Real `{0, 1}` indicator function of a vertex subset `S`. -/
private def indVec (S : Finset V) (v : V) : ℝ :=
  if v ∈ S then 1 else 0

omit [Fintype D] in
private theorem indVec_add_compl (S : Finset V) (v : V) : indVec S v + indVec Sᶜ v = 1 := by
  by_cases hv : v ∈ S <;> simp [indVec, hv]

omit [Fintype V] [Fintype D] in
private theorem indVec_mul_self (S : Finset V) (v : V) : indVec S v * indVec S v = indVec S v := by
  by_cases hv : v ∈ S <;> simp [indVec, hv]

omit [Fintype D] in
private theorem sum_indVec (S : Finset V) : ∑ v : V, indVec S v = (#S : ℝ) := by
  simp only [indVec, sum_boole, filter_mem_eq_inter, univ_inter]

/-- Number of darts out of `v` whose endpoint lies in `S`. -/
private def dartDeg (S : Finset V) (v : V) : ℝ :=
  (#(univ.filter fun i : D ↦ G.neighbor v i ∈ S) : ℝ)

omit [Fintype V] in
private theorem dartDeg_nonneg (S : Finset V) (v : V) : 0 ≤ G.dartDeg S v :=
  Nat.cast_nonneg _

omit [Fintype V] in
private theorem dartDeg_le_card (S : Finset V) (v : V) : G.dartDeg S v ≤ Fintype.card D :=
  Nat.cast_le.mpr (card_filter_le _ _)

private theorem dartDeg_add_compl (S : Finset V) (v : V) :
    G.dartDeg S v + G.dartDeg Sᶜ v = Fintype.card D := by
  simp only [dartDeg, mem_compl]
  exact_mod_cast card_filter_add_card_filter_not fun i : D ↦ G.neighbor v i ∈ S

omit [Fintype V] in
private theorem card_mul_walk_indVec (S : Finset V) (v : V) :
    (Fintype.card D : ℝ) * G.walk (indVec S) v = G.dartDeg S v := by
  rw [walk_apply, Fintype.card_mul_expect]
  simp only [indVec, sum_boole, dartDeg]

omit [Fintype V] in
private theorem sum_interedges_eq_sum_filter (S T : Finset V) (h : V × D → ℝ) :
    ∑ e ∈ G.interedges S T, h e =
      ∑ x ∈ S, ∑ i ∈ univ.filter (fun i : D ↦ G.neighbor x i ∈ T), h (x, i) := by
  rw [interedges, sum_filter, sum_product]
  exact sum_congr rfl fun x _ ↦ (sum_filter _ _).symm

omit [Fintype V] in
private theorem sum_interedges_rot (S T : Finset V) (h : V × D → ℝ) :
    ∑ e ∈ G.interedges S T, h e = ∑ e ∈ G.interedges T S, h (G.rot e) :=
  sum_equiv (Function.Involutive.toPerm G.rot G.rot_involutive)
    (fun _ ↦ by simp [neighbor, Prod.mk.eta, and_comm]) (fun _ _ ↦ by simp)

omit [Fintype V] in
private theorem sum_interedges_fst (S T : Finset V) (f : V → ℝ) :
    ∑ e ∈ G.interedges S T, f e.fst = ∑ x ∈ S, f x * G.dartDeg T x := by
  simp [sum_interedges_eq_sum_filter, dartDeg, mul_comm]

omit [Fintype V] in
private theorem sum_interedges_neighbor (S T : Finset V) (g : V → ℝ) :
    ∑ e ∈ G.interedges S T, g (G.neighbor e.fst e.snd) = ∑ y ∈ T, g y * G.dartDeg S y := by
  rw [G.sum_interedges_rot, ← G.sum_interedges_fst]
  exact sum_congr rfl fun e _ ↦ by simp [neighbor, Prod.mk.eta]

omit [Fintype V] in
private theorem card_interedges_eq_sum_dartDeg (S T : Finset V) :
    (#(G.interedges S T) : ℝ) = ∑ x ∈ S, G.dartDeg T x := by
  simpa using G.sum_interedges_fst S T fun _ ↦ 1

omit [Fintype V] in
private theorem one_le_dartDeg_of_mem_interedges {S T : Finset V} {e : V × D}
    (he : e ∈ G.interedges S T) :
    1 ≤ G.dartDeg T e.fst ∧ 1 ≤ G.dartDeg S (G.neighbor e.fst e.snd) := by
  rcases e with ⟨x, i⟩
  obtain ⟨hS, hT⟩ := mem_interedges.mp he
  exact ⟨Nat.one_le_cast.mpr (card_pos.mpr ⟨i, by simp [hT]⟩),
    Nat.one_le_cast.mpr (card_pos.mpr ⟨(G.rot (x, i)).snd, by simp [hS]⟩)⟩

private theorem card_mul_expect_indVec_walk_indVec (S T : Finset V) :
    (Fintype.card D : ℝ) * (Fintype.card V : ℝ) *
        (𝔼 v, indVec S v * G.walk (indVec T) v) = (#(G.interedges S T) : ℝ) := by
  rw [mul_assoc, Fintype.card_mul_expect, mul_sum, card_interedges_eq_sum_dartDeg G]
  simp only [indVec, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, card_mul_walk_indVec,
    sum_ite_mem, univ_inter]

/-- **Combinatorial 2-step cut-walk upper bound:** for any regular multigraph
`G : RotationMap V D` of degree `d = |D|` on `n = |V|` vertices (self-loops and parallel edges
allowed) and any `S : Finset V`, the 2-step dart-walk count from `S` to `Sᶜ` is at most
`(2 d - 2) #(G.interedges S Sᶜ)`. -/
theorem walk_two_le_mul_card_interedges (S : Finset V) :
    (Fintype.card D : ℝ) ^ 2 * (Fintype.card V : ℝ) *
        (𝔼 v, (if v ∈ S then (1 : ℝ) else 0) *
          (G.walk ^ 2) (fun w ↦ if w ∈ Sᶜ then 1 else 0) v) ≤
      (2 * (Fintype.card D : ℝ) - 2) * (#(G.interedges S Sᶜ) : ℝ) := by
  have h2 : (Fintype.card D : ℝ) ^ 2 * (Fintype.card V : ℝ) *
        (𝔼 v, indVec S v * (G.walk ^ 2) (indVec Sᶜ) v) =
      ∑ w : V, G.dartDeg S w * G.dartDeg Sᶜ w := by
    simp only [sq G.walk, mul_apply_eq_comp]
    rw [G.expect_mul_walk_comm, mul_assoc, Fintype.card_mul_expect]
    sum_ring [← card_mul_walk_indVec G]
  refine (le_of_eq h2).trans ?_
  rw [← sum_add_sum_compl S, ← sum_interedges_fst G,
    show ∑ y ∈ Sᶜ, G.dartDeg S y * G.dartDeg Sᶜ y =
        ∑ e ∈ G.interedges S Sᶜ, G.dartDeg Sᶜ (G.neighbor e.fst e.snd) by
      simpa only [mul_comm] using (sum_interedges_neighbor G S Sᶜ (G.dartDeg Sᶜ)).symm,
    ← sum_add_distrib]
  refine (sum_le_sum fun e he ↦ ?_).trans_eq (by rw [sum_const, nsmul_eq_mul, mul_comm])
  obtain ⟨ha, hb⟩ := one_le_dartDeg_of_mem_interedges G he
  linarith [dartDeg_add_compl G S e.fst, dartDeg_add_compl G S (G.neighbor e.fst e.snd)]

private theorem walk_three_expect_eq (S : Finset V) :
    (Fintype.card D : ℝ) ^ 3 * (Fintype.card V : ℝ) *
        (𝔼 v, indVec S v * (G.walk ^ 3) (indVec Sᶜ) v) =
      ∑ u : V, ∑ i : D, G.dartDeg S u * G.dartDeg Sᶜ (G.neighbor u i) := by
  rw [pow_succ' G.walk 2, sq G.walk]
  simp only [mul_apply_eq_comp]
  rw [G.expect_mul_walk_comm, mul_assoc, Fintype.card_mul_expect, mul_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [G.walk_apply (G.walk (indVec Sᶜ)) u]
  simp only [← card_mul_walk_indVec G, ← mul_sum, ← Fintype.card_mul_expect]
  ring

/-- **Combinatorial 3-step cut-walk upper bound:** for any regular multigraph
`G : RotationMap V D` of degree `d = |D|` on `n = |V|` vertices (self-loops and parallel edges
allowed) and any `S : Finset V`, the 3-step dart-walk count from `S` to `Sᶜ` is at most
`(3 d² - 4 d + 2) #(G.interedges S Sᶜ)`. -/
theorem walk_three_le_mul_card_interedges (S : Finset V) :
    (Fintype.card D : ℝ) ^ 3 * (Fintype.card V : ℝ) *
        (𝔼 v, (if v ∈ S then (1 : ℝ) else 0) *
          (G.walk ^ 3) (fun w ↦ if w ∈ Sᶜ then 1 else 0) v) ≤
      (3 * (Fintype.card D : ℝ) ^ 2 - 4 * (Fintype.card D : ℝ) + 2) *
        (#(G.interedges S Sᶜ) : ℝ) := by
  set d : ℝ := (Fintype.card D : ℝ)
  let p := G.dartDeg S
  let q := G.dartDeg Sᶜ
  let f (e : V × D) := p e.fst * q (G.neighbor e.fst e.snd)
  have hpart : ∑ u : V, ∑ i : D, f (u, i) =
      (∑ e ∈ G.interedges S S, f e + ∑ e ∈ G.interedges Sᶜ S, f e) +
        (∑ e ∈ G.interedges S Sᶜ, f e + ∑ e ∈ G.interedges Sᶜ Sᶜ, f e) := by
    simp only [sum_interedges_eq_sum_filter, sum_add_sum_compl S, ← sum_add_distrib,
      mem_compl, sum_filter_add_sum_filter_not]
  have hSS : ∑ e ∈ G.interedges S S, f e ≤ ∑ e ∈ G.interedges S Sᶜ, d * p e.fst :=
    (sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_right (dartDeg_le_card G S _)
      (dartDeg_nonneg G Sᶜ _)).trans_eq <| by
      rw [sum_interedges_neighbor G S S (fun y ↦ d * q y),
        sum_interedges_fst G S Sᶜ (fun y ↦ d * p y)]
      exact sum_congr rfl fun _ _ ↦ by ring
  have hScSc : ∑ e ∈ G.interedges Sᶜ Sᶜ, f e ≤
      ∑ e ∈ G.interedges S Sᶜ, d * q (G.neighbor e.fst e.snd) :=
    (sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left (dartDeg_le_card G Sᶜ _)
      (dartDeg_nonneg G S _)).trans_eq <| by
      rw [sum_interedges_fst G Sᶜ Sᶜ (fun x ↦ p x * d),
        sum_interedges_neighbor G S Sᶜ (fun y ↦ d * q y)]
      exact sum_congr rfl fun _ _ ↦ by ring
  have hScS : ∑ e ∈ G.interedges Sᶜ S, f e =
      ∑ e ∈ G.interedges S Sᶜ, q e.fst * p (G.neighbor e.fst e.snd) :=
    (sum_interedges_rot G Sᶜ S f).trans <|
      sum_congr rfl fun ⟨x, i⟩ _ ↦ by simpa only [f, neighbor_def, G.rot_rot] using mul_comm _ _
  refine (le_of_eq (walk_three_expect_eq G S)).trans ?_
  change ∑ u : V, ∑ i : D, f (u, i) ≤ _
  rw [hpart, hScS]
  refine (add_le_add (add_le_add hSS le_rfl) (add_le_add le_rfl hScSc)).trans ?_
  simp only [← sum_add_distrib]
  refine (sum_le_sum fun e he ↦ ?_).trans_eq (by rw [sum_const, nsmul_eq_mul, mul_comm])
  obtain ⟨ha1, hb1⟩ := one_le_dartDeg_of_mem_interedges G he
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr ⟨e.snd⟩)
  nlinarith [dartDeg_add_compl G S e.fst, dartDeg_add_compl G S (G.neighbor e.fst e.snd),
    mul_nonneg (sub_nonneg.mpr (dartDeg_le_card G S (G.neighbor e.fst e.snd))) (sub_nonneg.mpr ha1),
    mul_nonneg (sub_nonneg.mpr hd1) (sub_nonneg.mpr hb1)]

end CutWalks

section SpectralBounds

private theorem coe_orthogonalWalk_pow (k : ℕ) (u : orthogonalSubmodule V) :
    (((G.orthogonalWalk ^ k) u : orthogonalSubmodule V) : EuclideanSpace ℝ V).ofLp =
      (G.walk ^ k) u.val.ofLp := by
  induction k with
  | zero => rfl
  | succ k ih => simp [pow_succ', mul_apply_eq_comp, ih]

private theorem orthogonalWalk_pow_repr {r : ℕ}
    (hr : Module.finrank ℝ (orthogonalSubmodule V) = r) (k : ℕ)
    (u : orthogonalSubmodule V) (i : Fin r) :
    (G.isSymmetric_orthogonalWalk.eigenvectorBasis hr).repr ((G.orthogonalWalk ^ k) u) i =
      (G.isSymmetric_orthogonalWalk.eigenvalues hr i) ^ k *
        (G.isSymmetric_orthogonalWalk.eigenvectorBasis hr).repr u i := by
  induction k with
  | zero => simp
  | succ k ih =>
    simpa [pow_succ', mul_apply_eq_comp, ih, mul_assoc] using
      G.isSymmetric_orthogonalWalk.eigenvectorBasis_apply_self_apply hr ((G.orthogonalWalk ^ k) u) i

private theorem inner_sub_orthogonalWalk_pow_eq {r : ℕ}
    (hr : Module.finrank ℝ (orthogonalSubmodule V) = r) (k : ℕ)
    (u : orthogonalSubmodule V) :
    ⟪u, u - (G.orthogonalWalk ^ k) u⟫ =
      ∑ i : Fin r, (1 - (G.isSymmetric_orthogonalWalk.eigenvalues hr i) ^ k) *
        ((G.isSymmetric_orthogonalWalk.eigenvectorBasis hr).repr u i) ^ 2 := by
  let b := G.isSymmetric_orthogonalWalk.eigenvectorBasis hr
  rw [← b.repr.inner_map_map u, map_sub, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  refine sum_congr rfl fun i _ ↦ ?_
  change (b.repr u i - b.repr ((G.orthogonalWalk ^ k) u) i) * b.repr u i = _
  rw [orthogonalWalk_pow_repr G hr k u i]
  ring

variable [DecidableEq V]

private theorem centered_indVec_expect_zero (S : Finset V) :
    𝔼 v : V, ((Fintype.card V : ℝ) * indVec S v - (#S : ℝ)) = 0 := by
  simp [Fintype.expect_eq_sum_div_card, sum_sub_distrib, ← mul_sum, sum_indVec, mul_comm]

private theorem centered_indVec_sum_sq (S : Finset V) :
    ∑ v : V, ((Fintype.card V : ℝ) * indVec S v - (#S : ℝ)) ^ 2 =
      (Fintype.card V : ℝ) * (#S : ℝ) * (#Sᶜ : ℝ) := by
  simp only [sub_sq, mul_pow, sq (indVec S _), indVec_mul_self, sum_add_distrib, sum_sub_distrib,
    mul_assoc, ← mul_sum, ← sum_mul, sum_indVec, sum_const, card_univ, nsmul_eq_mul,
    card_compl, Nat.cast_sub (card_le_univ S)]
  ring

private theorem inner_centered_sub_orthogonalWalk_pow [Nonempty D] (k : ℕ) (S : Finset V) :
    let u : orthogonalSubmodule V :=
      ⟨WithLp.toLp 2 (fun v ↦ (Fintype.card V : ℝ) * indVec S v - (#S : ℝ)),
        (mem_orthogonalSubmodule_iff _).mpr (centered_indVec_expect_zero S)⟩
    ⟪u, u - (G.orthogonalWalk ^ k) u⟫ =
      (Fintype.card V : ℝ) ^ 3 * 𝔼 v, indVec S v * (G.walk ^ k) (indVec Sᶜ) v := by
  intro u
  set n : ℝ := (Fintype.card V : ℝ)
  have hwalk (v : V) : (G.walk ^ k) u.val.ofLp v = n * (G.walk ^ k) (indVec S) v - (#S : ℝ) := by
    change (G.walk ^ k) (n • indVec S - fun _ ↦ (#S : ℝ)) v = _
    simp [map_sub, map_smul, walk_pow_const]
  have hcompl (v : V) : (G.walk ^ k) (indVec S) v + (G.walk ^ k) (indVec Sᶜ) v = 1 := by
    simpa [map_add, walk_pow_const] using
      congrFun (congrArg (G.walk ^ k) (funext (indVec_add_compl S) : indVec S + indVec Sᶜ = _)) v
  have hsum0 : ∑ v : V, (G.walk ^ k) (indVec S) v = (#S : ℝ) := by
    rw [← Fintype.card_mul_expect, expect_walk_pow, Fintype.card_mul_expect, sum_indVec]
  change ⟪u.val, u.val - ((G.orthogonalWalk ^ k) u : EuclideanSpace ℝ V)⟫ = _
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  simp only [WithLp.ofLp_sub, coe_orthogonalWalk_pow, Pi.sub_apply, hwalk]
  rw [sum_congr rfl fun v _ ↦ show
      (u.val.ofLp v - (n * (G.walk ^ k) (indVec S) v - (#S : ℝ))) * u.val.ofLp v =
        n ^ 2 * (indVec S v * (G.walk ^ k) (indVec Sᶜ) v) -
          n * (#S : ℝ) * (indVec S v - (G.walk ^ k) (indVec S) v) by
      change ((n * indVec S v - (#S : ℝ)) - _) * (n * indVec S v - (#S : ℝ)) = _
      linear_combination n ^ 2 * (indVec_mul_self S v - indVec S v * hcompl v)]
  simp only [sum_sub_distrib, ← mul_sum, sum_indVec, hsum0, sub_self, mul_zero, sub_zero]
  rw [← Fintype.card_mul_expect]
  ring

/-- Master polynomial spectral-to-cut inequality on `G : RotationMap V D`: for `1 ≤ k`, any lower
bound `α ≤ (1 - t ^ k) + c * (1 - t)` valid on `[-1, μ]` (`λ₂(G) ≤ μ`), paired with a `k`-step
cut-walk bound `≤ B * #(G.interedges S Sᶜ)`, yields the corresponding edge-expansion inequality. -/
private theorem spectral_poly_le_card_interedges {k : ℕ} (hk : 1 ≤ k) {μ c α B : ℝ}
    (hμ : G.secondEigenvalue ≤ μ)
    (hpoly : ∀ t : ℝ, -1 ≤ t → t ≤ μ → α ≤ (1 - t ^ k) + c * (1 - t))
    (S : Finset V)
    (hcut : (Fintype.card D : ℝ) ^ k * (Fintype.card V : ℝ) *
          (𝔼 v, indVec S v * (G.walk ^ k) (indVec Sᶜ) v) ≤
        B * (#(G.interedges S Sᶜ) : ℝ)) :
    α * (Fintype.card D : ℝ) ^ k * (#S : ℝ) * (#Sᶜ : ℝ) ≤
      (B + c * (Fintype.card D : ℝ) ^ (k - 1)) * (Fintype.card V : ℝ) *
        (#(G.interedges S Sᶜ) : ℝ) := by
  rcases isEmpty_or_nonempty D with _ | _
  · simp [Fintype.card_eq_zero, zero_pow (by omega : k ≠ 0),
      show G.interedges S Sᶜ = ∅ from eq_empty_of_forall_notMem fun p ↦ isEmptyElim p.snd]
  rcases isEmpty_or_nonempty V with _ | _
  · simp [Subsingleton.elim S ∅]
  set n : ℝ := (Fintype.card V : ℝ)
  set d : ℝ := (Fintype.card D : ℝ)
  let u : orthogonalSubmodule V :=
    ⟨WithLp.toLp 2 (fun v ↦ n * indVec S v - (#S : ℝ)),
      (mem_orthogonalSubmodule_iff _).mpr (centered_indVec_expect_zero S)⟩
  have hspec_low : α * ‖u‖ ^ 2 ≤
      ⟪u, u - (G.orthogonalWalk ^ k) u⟫ + c * ⟪u, u - (G.orthogonalWalk ^ 1) u⟫ := by
    rw [← (G.isSymmetric_orthogonalWalk.eigenvectorBasis rfl).repr.norm_map u,
      EuclideanSpace.real_norm_sq_eq, mul_sum,
      inner_sub_orthogonalWalk_pow_eq G rfl k u, inner_sub_orthogonalWalk_pow_eq G rfl 1 u,
      mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ ↦ (mul_le_mul_of_nonneg_right (by
      simpa only [pow_one] using hpoly _
        (neg_le_of_abs_le
          ((G.abs_orthogonalWalk_eigenvalues_le rfl i).trans G.spectralExpansion_le_one))
        ((G.orthogonalWalk_eigenvalues_le_secondEigenvalue rfl i).trans hμ))
      (sq_nonneg _)).trans_eq (by ring)
  rw [show ‖u‖ ^ 2 = n * (#S : ℝ) * (#Sᶜ : ℝ) from
      (EuclideanSpace.real_norm_sq_eq u.val).trans (centered_indVec_sum_sq S),
    inner_centered_sub_orthogonalWalk_pow G k S,
    inner_centered_sub_orthogonalWalk_pow G 1 S, pow_one] at hspec_low
  have h1step : d ^ k * (c * (n ^ 3 * 𝔼 v, indVec S v * G.walk (indVec Sᶜ) v)) =
      n ^ 2 * (c * d ^ (k - 1) * (#(G.interedges S Sᶜ) : ℝ)) := by
    rw [← card_mul_expect_indVec_walk_indVec G S Sᶜ,
      show d ^ k = d ^ (k - 1) * d by rw [← pow_succ, Nat.sub_add_cancel hk]]
    ring
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.mpr (Fintype.card_pos (α := V)))
  linarith [mul_le_mul_of_nonneg_left hspec_low (pow_nonneg (Nat.cast_nonneg (Fintype.card D)) k),
    mul_le_mul_of_nonneg_left hcut (sq_nonneg n),
    show d ^ k * (n ^ 3 * 𝔼 v, indVec S v * (G.walk ^ k) (indVec Sᶜ) v) =
      n ^ 2 * (d ^ k * n * 𝔼 v, indVec S v * (G.walk ^ k) (indVec Sᶜ) v) by ring]

/-- **One-sided 2-step spectral edge expansion (`G.secondEigenvalue ≤ μ`):** for any regular
multigraph `G : RotationMap V D` (`d = |D|`, `n = |V|`), any `μ ≥ G.secondEigenvalue`, and any
`S : Finset V`,
`2 (1 - μ) d² |S| |Sᶜ| ≤ ((3 - μ) d - 2) n #(G.interedges S Sᶜ)`.

Valid for all eigenvalues in `[-1, μ]` (including bipartite `-1`), with no `μ < 1` or `2 ≤ d`
restriction. Strictly beats 1-step mixing iff `1 - 2 / d < μ < 1` (`d - 2 < d μ < d`), and loses to
1-step whenever `μ < 1 - 2 / d`. -/
theorem walk2_le_card_interedges_compl_of_secondEigenvalue_le {μ : ℝ}
    (hμ : G.secondEigenvalue ≤ μ) (S : Finset V) :
    2 * (1 - μ) * (Fintype.card D : ℝ) ^ 2 * (#S : ℝ) * (#Sᶜ : ℝ) ≤
      ((3 - μ) * (Fintype.card D : ℝ) - 2) * (Fintype.card V : ℝ) *
        (#(G.interedges S Sᶜ) : ℝ) := by
  refine (spectral_poly_le_card_interedges G (k := 2) (by omega) hμ (c := 1 - μ) (α := 2 * (1 - μ))
    (B := 2 * (Fintype.card D : ℝ) - 2) (fun _ _ _ ↦ by nlinarith) S
    (G.walk_two_le_mul_card_interedges S)).trans_eq ?_
  dsimp only [Nat.reduceSub, pow_one]
  ring

/-- **One-sided 2-step spectral edge expansion (`G.secondEigenvalue`):** in any regular multigraph
`G : RotationMap V D` (`d = |D|`, `n = |V|`),
`2 (1 - λ₂(G)) d² |S| |Sᶜ| ≤ ((3 - λ₂(G)) d - 2) n #(G.interedges S Sᶜ)`. -/
theorem walk2_le_card_interedges_compl (S : Finset V) :
    2 * (1 - G.secondEigenvalue) * (Fintype.card D : ℝ) ^ 2 * (#S : ℝ) * (#Sᶜ : ℝ) ≤
      ((3 - G.secondEigenvalue) * (Fintype.card D : ℝ) - 2) * (Fintype.card V : ℝ) *
        (#(G.interedges S Sᶜ) : ℝ) :=
  G.walk2_le_card_interedges_compl_of_secondEigenvalue_le le_rfl S

/-- **One-sided 3-step SOS spectral edge expansion (`G.secondEigenvalue ≤ μ`):** for any regular
multigraph `G : RotationMap V D` (`d = |D|`, `n = |V|`), any `μ ≥ G.secondEigenvalue`, and any
`S : Finset V`,
`(1 - μ) (1 + μ / 2)² d³ |S| |Sᶜ| ≤ ((3 - (3 / 4) μ²) d² - 4 d + 2) n #(G.interedges S Sᶜ)`.

Proved via `(1 - ν³) - (3 / 4) μ² (1 - ν) - (1 - μ)(1 + μ / 2)² = (μ - ν)(ν + μ / 2)² ≥ 0`, which
holds for all real `ν ≤ μ` (including bipartite `-1`) with no `μ < 1` or degree guard. As
`μ → 1⁻`, beats both 1-step and 2-step for every `d ≥ 2`, whereas at Ramanujan `d μ = 2 √(d - 1)`
it wins for `d ∈ {3, 4}`, loses to 2-step at `d = 5`, and loses to 1-step for every `d ≥ 6`. -/
theorem walk3_le_card_interedges_compl_of_secondEigenvalue_le {μ : ℝ}
    (hμ : G.secondEigenvalue ≤ μ) (S : Finset V) :
    (1 - μ) * (1 + μ / 2) ^ 2 * (Fintype.card D : ℝ) ^ 3 * (#S : ℝ) * (#Sᶜ : ℝ) ≤
      ((3 - (3 / 4 : ℝ) * μ ^ 2) * (Fintype.card D : ℝ) ^ 2 -
        4 * (Fintype.card D : ℝ) + 2) * (Fintype.card V : ℝ) *
        (#(G.interedges S Sᶜ) : ℝ) := by
  refine (spectral_poly_le_card_interedges G (k := 3) (by omega) hμ (c := -((3 / 4 : ℝ) * μ ^ 2))
    (α := (1 - μ) * (1 + μ / 2) ^ 2)
    (B := 3 * (Fintype.card D : ℝ) ^ 2 - 4 * (Fintype.card D : ℝ) + 2)
    (fun t _ ht_hi ↦ by nlinarith [mul_nonneg (sub_nonneg.mpr ht_hi) (sq_nonneg (t + μ / 2))])
    S (G.walk_three_le_mul_card_interedges S)).trans_eq ?_
  dsimp only [Nat.reduceSub]
  ring

/-- **One-sided 3-step SOS spectral edge expansion (`G.secondEigenvalue`):** in any regular
multigraph `G : RotationMap V D` (`d = |D|`, `n = |V|`),
`(1 - λ₂(G)) (1 + λ₂(G) / 2)² d³ |S| |Sᶜ| ≤
  ((3 - (3 / 4) λ₂(G)²) d² - 4 d + 2) n #(G.interedges S Sᶜ)`. -/
theorem walk3_le_card_interedges_compl (S : Finset V) :
    (1 - G.secondEigenvalue) * (1 + G.secondEigenvalue / 2) ^ 2 *
        (Fintype.card D : ℝ) ^ 3 * (#S : ℝ) * (#Sᶜ : ℝ) ≤
      ((3 - (3 / 4 : ℝ) * G.secondEigenvalue ^ 2) * (Fintype.card D : ℝ) ^ 2 -
        4 * (Fintype.card D : ℝ) + 2) * (Fintype.card V : ℝ) *
        (#(G.interedges S Sᶜ) : ℝ) :=
  G.walk3_le_card_interedges_compl_of_secondEigenvalue_le le_rfl S

end SpectralBounds

end Cslib.RotationMap

end

