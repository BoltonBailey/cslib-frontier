/-
Copyright (c) 2026 Bolton Bailey, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Tactic.PositivityLemma
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fintype.Prod
import CslibFrontier.Foundations.Data.Finset.Expect

/-!
# Rotation maps and the spectral expansion of regular graphs

A `D`-regular undirected multigraph on `V`, with parallel edges and self-loops allowed, is presented
by its *rotation map* [Reingold, Vadhan and Wigderson, Section 2.1][ReingoldVadhanWigderson2002]
[Arora and Barak, Section 21.3][AroraBarak09]
`rot : V × D → V × D`: `rot (v, i) = (w, j)` when the `i`-th edge at `v` leads to `w` and is the
`j`-th edge at `w`. Following an edge back returns to where it started, so `rot` is an involution;
conversely every involution of `V × D` is the rotation map of a `D`-regular multigraph. Vertices and
labels are types rather than numbers because graph products build graphs whose vertices and labels
are pairs or tuples of those of their factors.

The random walk on `G` moves from `v` along a uniformly random edge. Its action on real functions
is the walk operator `G.walk`, which averages a function over the neighbors of each vertex; it
fixes constants, preserves expectations, is self-adjoint for the uniform inner product
`𝔼 v, f v * g v` and does not increase `𝔼 v, f v ^ 2`.

The spectral expansion `λ(G)` [Arora and Barak, Section 21.1][AroraBarak09] is the operator norm of
the walk operator on the functions orthogonal to the constants
(`spectralExpansion_eq_norm_orthogonalWalk`): the smallest `c ≥ 0` with
`𝔼 v, G.walk f v ^ 2 ≤ c ^ 2 * 𝔼 v, f v ^ 2` for all `f` of expectation zero
(`spectralExpansion_le_iff`), or with `|𝔼 v, f v * G.walk f v| ≤ c * 𝔼 v, f v ^ 2`
(`spectralExpansion_le_iff_abs_expect_mul_walk_le`, `spectralExpansion_eq_ciSup`). It is the
largest absolute value of an eigenvalue of the walk operator on such functions
(`spectralExpansion_eq_ciSup_abs_eigenvalues`), but no spectral theory is needed here: everything
below is proved from these characterizations. `λ(G) ≤ 1` always, and `G` is a good expander when
`λ(G)` is small.

## Main definitions

* `Cslib.RotationMap`: a `D`-regular multigraph on `V`, given by its rotation map.
* `Cslib.RotationMap.neighbor`: the `i`-th neighbor of a vertex.
* `Cslib.RotationMap.ofInvolutive`: the `1`-regular multigraph of an involution.
* `Cslib.RotationMap.interedges`: the edges from one set of vertices to another, as darts.
* `Cslib.RotationMap.edgeCount`: the number of edges from one vertex to another.
* `Cslib.RotationMap.walk`: the walk operator.
* `Cslib.RotationMap.orthogonalSubmodule`: the subspace of `EuclideanSpace ℝ V` orthogonal to the
  constant functions.
* `Cslib.RotationMap.spectralExpansion`: the spectral expansion `λ(G)`.

## Main results

* `Cslib.RotationMap.card_interedges_comm`, `Cslib.RotationMap.edgeCount_comm`,
  `Cslib.RotationMap.sum_edgeCount`: symmetry and degree sum of edge counts.
* `Cslib.RotationMap.expect_expect_neighbor_comm`: every edge is seen once from each of its ends.
* `Cslib.RotationMap.expect_walk`, `Cslib.RotationMap.expect_mul_walk_comm`,
  `Cslib.RotationMap.expect_walk_sq_le`: the walk operator preserves expectations, is
  self-adjoint and does not increase the second moment.
* `Cslib.RotationMap.expect_expect_sub_sq_neighbor`: the mean squared change across a dart
  in terms of the walk correlation.
* `Cslib.RotationMap.sq_walk_le`: Jensen's inequality for the walk.
* `Cslib.RotationMap.spectralExpansion_le_iff`,
  `Cslib.RotationMap.abs_expect_mul_walk_le`,
  `Cslib.RotationMap.spectralExpansion_le_iff_abs_expect_mul_walk_le`,
  `Cslib.RotationMap.spectralExpansion_eq_ciSup`: the second-moment and Rayleigh-quotient
  characterizations of `λ(G)`.
* `Cslib.RotationMap.expect_walk_pow_sq_le_spectralExpansion_pow_mul`: walks of length `t` multiply
  the second moment of a function of expectation zero by at most `λ(G) ^ (2 t)`.
* `Cslib.RotationMap.spectralExpansion_le_one`: `λ(G) ≤ 1`.
* `Cslib.RotationMap.spectralExpansion_eq_of_walk_eq`: two regular multigraphs with the same walk
  operator have the same spectral expansion.

## References

* [O. Reingold, S. Vadhan, A. Wigderson, *Entropy waves, the zig-zag graph product, and new
  constant-degree expanders*][ReingoldVadhanWigderson2002]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [S. Hoory, N. Linial, A. Wigderson, *Expander graphs and their
  applications*][HooryLinialWigderson2006]
-/

@[expose] public section

namespace Cslib

open Finset
open scoped BigOperators

/-- A `D`-regular undirected multigraph on `V`, parallel edges and self-loops allowed, presented by
its rotation map [Reingold, Vadhan and Wigderson, Section 2.1][ReingoldVadhanWigderson2002]
[Arora and Barak, Section 21.3][AroraBarak09]:
`rot (v, i) = (w, j)` when the `i`-th edge at `v` leads to `w` and is the `j`-th edge at `w`. -/
@[ext]
structure RotationMap (V D : Type*) where
  /-- The rotation map, sending the `i`-th edge at `v` to the same edge seen from its other end. -/
  rot : V × D → V × D
  /-- Seeing an edge from its other end twice returns to the original end. -/
  rot_involutive : Function.Involutive rot

namespace RotationMap

variable {V D : Type*} (G : RotationMap V D)

/-- Seeing an edge from its other end twice returns to the original end. -/
@[simp]
theorem rot_rot (p : V × D) : G.rot (G.rot p) = p :=
  G.rot_involutive p

/-- The `i`-th neighbor of `v`: the other end of the `i`-th edge at `v`. -/
def neighbor (v : V) (i : D) : V :=
  (G.rot (v, i)).1

/-- The `i`-th neighbor of `v` is the first component of the rotation map at `(v, i)`. -/
theorem neighbor_def (v : V) (i : D) : G.neighbor v i = (G.rot (v, i)).1 :=
  rfl

/-- The `1`-regular multigraph of an involution `f`: the single edge at `v` leads to `f v`. A fixed
point of `f` carries a self-loop. -/
def ofInvolutive (f : V → V) (hf : Function.Involutive f) : RotationMap V Unit where
  rot p := (f p.1, p.2)
  rot_involutive p := Prod.ext (hf p.1) rfl

/-- The rotation map of the multigraph of an involution `f` applies `f` to the vertex. -/
@[simp]
theorem rot_ofInvolutive (f : V → V) (hf : Function.Involutive f) (p : V × Unit) :
    (ofInvolutive f hf).rot p = (f p.1, p.2) :=
  rfl

/-- The neighbor of `v` in the multigraph of an involution `f` is `f v`. -/
@[simp]
theorem neighbor_ofInvolutive (f : V → V) (hf : Function.Involutive f) (v : V) (i : Unit) :
    (ofInvolutive f hf).neighbor v i = f v :=
  rfl

/-- `v` is the neighbor of its `i`-th neighbor along the same edge. -/
@[simp]
theorem neighbor_neighbor_rot (v : V) (i : D) :
    G.neighbor (G.neighbor v i) (G.rot (v, i)).2 = v := by
  simp [neighbor]

section Interedges

variable [DecidableEq V] [Fintype D]

/-- The edges from `S` to `T`, as the darts `(v, i)` with `v ∈ S` whose `i`-th edge leads into `T`.
An edge between two vertices of `S ∩ T` is counted once from each end, as in the edge counts
`|E(S, T)|` of [Hoory, Linial and Wigderson, Section 2.1][HooryLinialWigderson2006]. -/
def interedges (S T : Finset V) : Finset (V × D) :=
  {p ∈ S ×ˢ univ | G.neighbor p.1 p.2 ∈ T}

variable {G} in
/-- A dart `(v, i)` goes from `S` to `T` when `v ∈ S` and its `i`-th neighbor is in `T`. -/
@[simp]
theorem mem_interedges {S T : Finset V} {p : V × D} :
    p ∈ G.interedges S T ↔ p.1 ∈ S ∧ G.neighbor p.1 p.2 ∈ T := by
  simp [interedges]

/-- No edges leave the empty set. -/
@[simp]
theorem interedges_empty_left (T : Finset V) : G.interedges ∅ T = ∅ := by
  simp [interedges]

/-- No edges enter the empty set. -/
@[simp]
theorem interedges_empty_right (S : Finset V) : G.interedges S ∅ = ∅ := by
  simp [interedges]

/-- Reversing the darts matches the edges from `S` to `T` with those from `T` to `S`. -/
theorem card_interedges_comm (S T : Finset V) : #(G.interedges S T) = #(G.interedges T S) :=
  card_equiv (Function.Involutive.toPerm G.rot G.rot_rot) fun _ => by
    simp [neighbor, Function.Involutive.toPerm, and_comm]

/-- Every edge at a vertex of `S` leads into `T` or into its complement. -/
theorem card_interedges_add_card_interedges_compl [Fintype V] (S T : Finset V) :
    #(G.interedges S T) + #(G.interedges S Tᶜ) = #S * Fintype.card D := by
  simp only [interedges, mem_compl]
  rw [card_filter_add_card_filter_not, card_product, card_univ]

/-- The number of edges of `G` from `v` to `u`, counted with multiplicity; `G.edgeCount v v` is the
number of self-loops at `v`. -/
def edgeCount (v u : V) : ℕ :=
  #{i | G.neighbor v i = u}

/-- `G.edgeCount v u` is the number of labels `i` with `G.neighbor v i = u`. -/
theorem edgeCount_eq_card_filter (v u : V) : G.edgeCount v u = #{i | G.neighbor v i = u} :=
  rfl

/-- At most `|D|` edges join `v` to `u`. -/
theorem edgeCount_le_card (v u : V) : G.edgeCount v u ≤ Fintype.card D :=
  card_filter_le _ _

/-- The edges of `G` from `v` to `u` are the darts between `{v}` and `{u}`. -/
theorem card_interedges_singleton (v u : V) : #(G.interedges {v} {u}) = G.edgeCount v u := by
  simp [interedges, edgeCount, singleton_product, filter_map]

/-- Reversing the darts matches the edges from `v` to `u` with those from `u` to `v`. -/
theorem edgeCount_comm (v u : V) : G.edgeCount v u = G.edgeCount u v := by
  rw [← G.card_interedges_singleton, ← G.card_interedges_singleton, G.card_interedges_comm]

/-- The edge multiplicities out of `v` sum to the degree `|D|`. -/
@[simp]
theorem sum_edgeCount [Fintype V] (v : V) : ∑ u, G.edgeCount v u = Fintype.card D :=
  (card_eq_sum_card_fiberwise (f := G.neighbor v) (t := univ) fun _ _ ↦ mem_univ _).symm

end Interedges

section Expect

variable [Fintype V] [Fintype D] {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M]

/-- Every edge is seen once from each of its ends: averaging `F v (G.neighbor v i)` over the darts
`(v, i)` gives the same as averaging `F (G.neighbor v i) v`. -/
theorem expect_expect_neighbor_comm (F : V → V → M) :
    𝔼 v, 𝔼 i, F v (G.neighbor v i) = 𝔼 v, 𝔼 i, F (G.neighbor v i) v := by
  simp only [← expect_product', univ_product_univ]
  exact Fintype.expect_bijective G.rot G.rot_involutive.bijective _ _ fun p ↦ by simp [neighbor]

/-- The rotation map permutes the darts, so it preserves averages over them. -/
theorem expect_comp_rot (u : V × D → M) : 𝔼 q, u (G.rot q) = 𝔼 q, u q :=
  Fintype.expect_bijective G.rot G.rot_involutive.bijective _ _ fun _ ↦ rfl

/-- Averaging a function of the neighbor over all darts averages it over the vertices. -/
theorem expect_expect_neighbor [Nonempty D] (f : V → M) :
    𝔼 v, 𝔼 i, f (G.neighbor v i) = 𝔼 v, f v := by
  simpa using G.expect_expect_neighbor_comm fun _ w ↦ f w

end Expect

section Walk

variable [Fintype D]

/-- The walk operator of `G`: `G.walk f v` is the average of `f` over the neighbors of `v`, the
expected value of `f` after one step of the random walk from `v`. -/
noncomputable def walk : (V → ℝ) →ₗ[ℝ] V → ℝ where
  toFun f v := 𝔼 i, f (G.neighbor v i)
  map_add' _ _ := funext fun _ ↦ expect_add_distrib _ _ _
  map_smul' c _ := funext fun _ ↦ (smul_expect c _ _).symm

/-- `G.walk f v` is the average of `f` over the neighbors of `v`. -/
theorem walk_apply (f : V → ℝ) (v : V) : G.walk f v = 𝔼 i, f (G.neighbor v i) :=
  rfl

/-- The walk operator fixes constants. -/
@[simp]
theorem walk_const [Nonempty D] (c : ℝ) : G.walk (fun _ ↦ c) = fun _ ↦ c :=
  funext fun _ ↦ Fintype.expect_const c

/-- Walks of every length fix constants. -/
@[simp]
theorem walk_pow_const [Nonempty D] (t : ℕ) (c : ℝ) : (G.walk ^ t) (fun _ ↦ c) = fun _ ↦ c :=
  pow_apply_eq_iterate G.walk t _ ▸ Function.IsFixedPt.iterate (G.walk_const c) t

/-- The walk operator keeps a bound on the absolute values. -/
theorem abs_walk_le {C : ℝ} {f : V → ℝ} (hf : ∀ w, |f w| ≤ C) (v : V) :
    |G.walk f v| ≤ C := by
  rcases isEmpty_or_nonempty D with _ | _
  · simpa [walk_apply] using (abs_nonneg _).trans (hf v)
  · exact (abs_expect_le _ _).trans (expect_le univ_nonempty fun i _ ↦ hf _)

/-- Walks of every length keep a bound on the absolute values. -/
theorem abs_walk_pow_le {C : ℝ} {f : V → ℝ} (hf : ∀ w, |f w| ≤ C) (t : ℕ) (v : V) :
    |(G.walk ^ t) f v| ≤ C := by
  induction t generalizing v with
  | zero => exact hf v
  | succ t ih => exact pow_succ' G.walk t ▸ G.abs_walk_le ih v

/-- **Jensen's inequality for the walk**: the square of an average of neighbors is at most the
average of the squares. -/
theorem sq_walk_le (f : V → ℝ) (v : V) : G.walk f v ^ 2 ≤ G.walk (fun w ↦ f w ^ 2) v :=
  sq_expect_le_expect_sq univ _

variable [Fintype V]

/-- The walk operator preserves expectations. -/
@[simp]
theorem expect_walk [Nonempty D] (f : V → ℝ) : 𝔼 v, G.walk f v = 𝔼 v, f v :=
  G.expect_expect_neighbor f

/-- Walks of every length preserve expectations. -/
@[simp]
theorem expect_walk_pow [Nonempty D] (t : ℕ) (f : V → ℝ) : 𝔼 v, (G.walk ^ t) f v = 𝔼 v, f v := by
  induction t <;> simp [pow_succ', *]

/-- The walk operator preserves expectation zero. -/
theorem expect_walk_eq_zero {f : V → ℝ} (hf : 𝔼 v, f v = 0) : 𝔼 v, G.walk f v = 0 := by
  rcases isEmpty_or_nonempty D with hD | hD
  · simp [walk_apply]
  · rw [expect_walk, hf]

/-- Walks of every length preserve expectation zero. -/
theorem expect_walk_pow_eq_zero {f : V → ℝ} (hf : 𝔼 v, f v = 0) (t : ℕ) :
    𝔼 v, (G.walk ^ t) f v = 0 := by
  induction t <;> simp [pow_succ', mul_apply_eq_comp, G.expect_walk_eq_zero, *]

/-- The walk operator is self-adjoint for the uniform inner product. -/
theorem expect_mul_walk_comm (f g : V → ℝ) :
    𝔼 v, f v * G.walk g v = 𝔼 v, G.walk f v * g v := by
  simp only [walk_apply, mul_expect, expect_mul]
  exact G.expect_expect_neighbor_comm fun v w ↦ f v * g w

/-- For positive degree, the mean squared change across a dart is twice the difference between
the second moment and the walk correlation. -/
theorem expect_expect_sub_sq_neighbor [Nonempty D] (f : V → ℝ) :
    (𝔼 v, 𝔼 i, (f v - f (G.neighbor v i)) ^ 2) =
      2 * ((𝔼 v, f v ^ 2) - 𝔼 v, f v * G.walk f v) := by
  simp only [sub_sq', mul_assoc, expect_sub_distrib, expect_add_distrib, Fintype.expect_const,
    ← mul_expect, G.expect_expect_neighbor (fun v ↦ f v ^ 2), walk_apply]
  ring

/-- The walk operator does not increase the second moment. -/
theorem expect_walk_sq_le (f : V → ℝ) : 𝔼 v, G.walk f v ^ 2 ≤ 𝔼 v, f v ^ 2 := by
  rcases isEmpty_or_nonempty D with hD | hD
  · simpa [walk_apply] using expect_nonneg fun v _ ↦ sq_nonneg (f v)
  exact (expect_le_expect fun v _ ↦ G.sq_walk_le f v).trans_eq (G.expect_walk fun v ↦ f v ^ 2)

end Walk

section SpectralExpansion

variable [Fintype V] [Fintype D]

/-- The subspace of `EuclideanSpace ℝ V` orthogonal to the constant functions. -/
noncomputable def orthogonalSubmodule (V : Type*) [Fintype V] :
    Submodule ℝ (EuclideanSpace ℝ V) :=
  (ℝ ∙ WithLp.toLp 2 (fun _ ↦ 1 : V → ℝ))ᗮ

/-- The **spectral expansion** `λ(G)`: the operator norm, for the Euclidean norm, of the walk
operator on the functions orthogonal to the constants (`spectralExpansion_eq_norm_orthogonalWalk`)
[Arora and Barak, Section 21.1][AroraBarak09].
As the walk operator is self-adjoint, this is the supremum of the absolute Rayleigh quotient
`|𝔼 v, f v * G.walk f v| / 𝔼 v, f v ^ 2` over the nonzero functions `f` of expectation zero
(`spectralExpansion_le_iff_abs_expect_mul_walk_le`, `spectralExpansion_eq_ciSup`) and the largest
absolute value of its eigenvalues on the functions of expectation zero
(`spectralExpansion_eq_ciSup_abs_eigenvalues`), but nothing here depends on spectral theory:
`λ(G)` is used through `spectralExpansion_le_iff`. -/
noncomputable def spectralExpansion : ℝ :=
  ‖(LinearMap.toContinuousLinearMap
      (G.walk.withLpMap 2 : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V)).comp
    (orthogonalSubmodule V).subtypeL‖

/-- The spectral expansion is nonnegative. -/
@[positivity_lemma]
theorem spectralExpansion_nonneg : 0 ≤ G.spectralExpansion := by
  rw [spectralExpansion]
  positivity

variable {G}

/-- The second moment is the squared Euclidean norm, scaled by the number of vertices. -/
theorem card_mul_expect_sq (f : V → ℝ) :
    Fintype.card V * 𝔼 v, f v ^ 2 = ‖(WithLp.toLp 2 f : EuclideanSpace ℝ V)‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, ← nsmul_eq_mul, ← card_univ, card_smul_expect]

/-- A vector in `EuclideanSpace ℝ V` is orthogonal to the constants iff its coordinates have
expectation zero. -/
theorem mem_orthogonalSubmodule_iff (f : V → ℝ) :
    WithLp.toLp 2 f ∈ orthogonalSubmodule V ↔ 𝔼 v, f v = 0 := by
  rcases isEmpty_or_nonempty V with _ | _ <;>
    simp [orthogonalSubmodule, Submodule.mem_orthogonal_singleton_iff_inner_right,
      EuclideanSpace.inner_toLp_toLp, dotProduct, Fintype.expect_eq_sum_div_card]

/-- Comparing Euclidean norms is equivalent to comparing second moments. -/
private theorem norm_toLp_le_iff {c : ℝ} (hc : 0 ≤ c) (g f : V → ℝ) :
    ‖(WithLp.toLp 2 g : EuclideanSpace ℝ V)‖ ≤ c * ‖(WithLp.toLp 2 f : EuclideanSpace ℝ V)‖ ↔
      𝔼 v, g v ^ 2 ≤ c ^ 2 * 𝔼 v, f v ^ 2 := by
  rcases isEmpty_or_nonempty V with _ | _
  · simp [Subsingleton.elim g 0, Subsingleton.elim f 0]
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, mul_pow,
    ← card_mul_expect_sq, ← card_mul_expect_sq, mul_left_comm,
    mul_le_mul_iff_right₀ (Nat.cast_pos.2 Fintype.card_pos)]

/-- On functions of expectation zero, the walk operator multiplies the second moment by at most
`λ(G) ^ 2`. -/
theorem expect_walk_sq_le_spectralExpansion_sq_mul {f : V → ℝ} (hf : 𝔼 v, f v = 0) :
    𝔼 v, G.walk f v ^ 2 ≤ G.spectralExpansion ^ 2 * 𝔼 v, f v ^ 2 :=
  (norm_toLp_le_iff G.spectralExpansion_nonneg (G.walk f) f).1 <|
    ContinuousLinearMap.le_opNorm ((LinearMap.toContinuousLinearMap
        (G.walk.withLpMap 2 : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V)).comp
      (orthogonalSubmodule V).subtypeL)
      ⟨WithLp.toLp 2 f, (mem_orthogonalSubmodule_iff f).2 hf⟩

/-- If the walk operator multiplies the second moment of every function of expectation zero by at
most `c ^ 2`, where `c ≥ 0`, then `λ(G) ≤ c`. -/
theorem spectralExpansion_le {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ f : V → ℝ, 𝔼 v, f v = 0 → 𝔼 v, G.walk f v ^ 2 ≤ c ^ 2 * 𝔼 v, f v ^ 2) :
    G.spectralExpansion ≤ c :=
  ContinuousLinearMap.opNorm_le_bound _ hc fun ⟨x, hx⟩ ↦
    (norm_toLp_le_iff hc (G.walk x.ofLp) x.ofLp).2 (h x.ofLp ((mem_orthogonalSubmodule_iff _).1 hx))

/-- `λ(G) ≤ c`, for `c ≥ 0`, exactly when the walk operator multiplies the second moment of every
function of expectation zero by at most `c ^ 2`. -/
theorem spectralExpansion_le_iff {c : ℝ} (hc : 0 ≤ c) :
    G.spectralExpansion ≤ c ↔
      ∀ f : V → ℝ, 𝔼 v, f v = 0 → 𝔼 v, G.walk f v ^ 2 ≤ c ^ 2 * 𝔼 v, f v ^ 2 :=
  ⟨fun hG _ hf ↦ (expect_walk_sq_le_spectralExpansion_sq_mul hf).trans (by gcongr),
    spectralExpansion_le hc⟩

/-- If `|𝔼 v, f v * G.walk f v| ≤ c * 𝔼 v, f v ^ 2` for every function `f` of expectation zero,
where `c ≥ 0`, then `λ(G) ≤ c`. -/
theorem spectralExpansion_le_of_abs_expect_mul_walk_le {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ f : V → ℝ, 𝔼 v, f v = 0 → |𝔼 v, f v * G.walk f v| ≤ c * 𝔼 v, f v ^ 2) :
    G.spectralExpansion ≤ c := by
  refine spectralExpansion_le hc fun f hf ↦ ?_
  set g : V → ℝ := G.walk f with hg_def
  have hfg : 𝔼 v, f v * G.walk g v = 𝔼 v, g v ^ 2 := by
    simpa only [sq] using G.expect_mul_walk_comm f g
  have hpol (t : ℝ) :
      4 * t * 𝔼 v, g v ^ 2 ≤ 2 * c * (t ^ 2 * 𝔼 v, f v ^ 2 + 𝔼 v, g v ^ 2) := by
    have h₁ := (le_abs_self _).trans <| h (t • f + g) <| by
      simp [expect_add_distrib, ← mul_expect, hf, G.expect_walk_eq_zero hf, g]
    have h₂ := (neg_le_abs _).trans <| h (t • f - g) <| by
      simp [expect_sub_distrib, ← mul_expect, hf, G.expect_walk_eq_zero hf, g]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_add, map_sub,
      map_smul, ← hg_def, add_mul, mul_add, sub_mul, mul_sub, add_sq, sub_sq, mul_pow, mul_assoc,
      expect_add_distrib, expect_sub_distrib, ← mul_expect, hfg] at h₁ h₂
    have hgg : 𝔼 v, g v * (t * g v) = t * 𝔼 v, g v ^ 2 := by
      simp only [mul_left_comm, ← sq, ← mul_expect]
    linarith
  rcases hc.eq_or_lt with rfl | hc
  · linarith [hpol 1]
  · nlinarith [hpol c]

/-- For `f` of expectation zero, the correlation `𝔼 v, f v * G.walk f v` is at most `λ(G)` times
the second moment of `f` in absolute value. -/
theorem abs_expect_mul_walk_le {f : V → ℝ} (hf : 𝔼 v, f v = 0) :
    |𝔼 v, f v * G.walk f v| ≤ G.spectralExpansion * 𝔼 v, f v ^ 2 :=
  abs_le_of_sq_le_sq ((expect_mul_sq_le_sq_mul_sq _ _ _).trans <|
    (mul_le_mul_of_nonneg_left (expect_walk_sq_le_spectralExpansion_sq_mul hf)
      (expect_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq (by ring)) (by positivity)

/-- `λ(G) ≤ c`, for `c ≥ 0`, exactly when `|𝔼 v, f v * G.walk f v| ≤ c * 𝔼 v, f v ^ 2` for every
function `f` of expectation zero. -/
theorem spectralExpansion_le_iff_abs_expect_mul_walk_le {c : ℝ} (hc : 0 ≤ c) :
    G.spectralExpansion ≤ c ↔
      ∀ f : V → ℝ, 𝔼 v, f v = 0 → |𝔼 v, f v * G.walk f v| ≤ c * 𝔼 v, f v ^ 2 :=
  ⟨fun hG _ hf ↦ (abs_expect_mul_walk_le hf).trans (by gcongr),
    spectralExpansion_le_of_abs_expect_mul_walk_le hc⟩

variable (G)

/-- The spectral expansion `λ(G)` is the supremum of the absolute Rayleigh quotient
`|𝔼 v, f v * G.walk f v| / 𝔼 v, f v ^ 2` over the nonzero functions `f` of expectation zero. -/
theorem spectralExpansion_eq_ciSup :
    G.spectralExpansion =
      ⨆ f : {f : V → ℝ // 𝔼 v, f v = 0 ∧ f ≠ 0},
        |𝔼 v, f.val v * G.walk f.val v| / 𝔼 v, f.val v ^ 2 := by
  have hle (f : {f : V → ℝ // 𝔼 v, f v = 0 ∧ f ≠ 0}) :=
    div_le_of_le_mul₀ (expect_nonneg fun _ _ ↦ sq_nonneg _) G.spectralExpansion_nonneg
      (abs_expect_mul_walk_le f.prop.1)
  refine le_antisymm (spectralExpansion_le_of_abs_expect_mul_walk_le
    (Real.iSup_nonneg fun _ ↦ by positivity) fun f hf ↦ ?_)
    (Real.iSup_le hle G.spectralExpansion_nonneg)
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  exact (div_le_iff₀ (Fintype.expect_sq_pos hf0)).1 <|
    le_ciSup ⟨G.spectralExpansion, Set.forall_mem_range.2 hle⟩ ⟨f, hf, hf0⟩

/-- The spectral expansion is at most one. -/
theorem spectralExpansion_le_one : G.spectralExpansion ≤ 1 :=
  spectralExpansion_le zero_le_one fun f _ ↦ by simpa using G.expect_walk_sq_le f

/-- Walks of length `t` multiply the second moment of a function of expectation zero by at most
`λ(G) ^ (2 t)`. -/
theorem expect_walk_pow_sq_le_spectralExpansion_pow_mul {f : V → ℝ}
    (hf : 𝔼 v, f v = 0) (t : ℕ) :
    𝔼 v, (G.walk ^ t) f v ^ 2 ≤ G.spectralExpansion ^ (2 * t) * 𝔼 v, f v ^ 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact (expect_walk_sq_le_spectralExpansion_sq_mul (G.expect_walk_pow_eq_zero hf t)).trans
      ((mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans_eq (by ring))

/-- On at most one vertex the spectral expansion is zero: the only function of expectation zero is
zero. -/
theorem spectralExpansion_eq_zero_of_subsingleton [Subsingleton V] : G.spectralExpansion = 0 :=
  le_antisymm (spectralExpansion_le le_rfl fun f hf ↦ by
    have h0 (v : V) : G.walk f v = 0 :=
      letI := uniqueOfSubsingleton v
      (Fintype.expect_unique _).symm.trans (G.expect_walk_eq_zero hf)
    simp [h0]) G.spectralExpansion_nonneg

variable {G} in
/-- Two regular multigraphs on the same vertices with the same walk operator have the same
spectral expansion, whatever their edge labels. -/
theorem spectralExpansion_eq_of_walk_eq {E : Type*} [Fintype E] {H : RotationMap V E}
    (h : G.walk = H.walk) : G.spectralExpansion = H.spectralExpansion := by
  simp only [spectralExpansion, h]

end SpectralExpansion

end RotationMap

end Cslib
