/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.Spectrum
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Regular bipartite multigraphs, bipartite double covers, and mixing

A `D`-regular bipartite multigraph between left vertices `L` and right vertices `R`—retaining
parallel-edge multiplicities—is presented by a bijection `toRight : L × D ≃ R × D` matching each
left dart `(u, i)` to its right dart `(v, j)` (`Cslib.BipartiteRotationMap`). When `D` is nonempty
and finite, this forces `|L| = |R|` (`card_left_eq_card_right`). Its symmetric rotation map on
`L ⊕ R` is `B.toRotationMap`, and any `D`-regular multigraph `G : RotationMap V D` gives a
bipartite double cover `G.doubleCover : BipartiteRotationMap V V D` whose edges and walk
operators mirror `G`.

The normalized biadjacency walk operator `B.walkLeft : (R → ℝ) →ₗ[ℝ] (L → ℝ)` averages a right-side
function over left-side neighbors, with adjoint `B.walkRight = B.flip.walkLeft`. The **normalized
nontrivial singular value** `B.nontrivialSingularValue` is the operator norm of `B.walkLeft` on
mean-zero functions, equal to `B.flip.nontrivialSingularValue`. It bounds every eigenvalue `μ` of
`B.toRotationMap` orthogonal to both `(1_L, 1_R)` and `(1_L, -1_R)`
(`abs_eigenvalue_le_nontrivialSingularValue_of_isBipartiteBalanced`), equals `G.spectralExpansion`
for `G.doubleCover` (`nontrivialSingularValue_doubleCover`), and yields the **bipartite expander
mixing lemma** (`abs_card_interedges_sub_le`, `abs_card_interedges_sub_le_mul_sqrt`).

## Main definitions

* `Cslib.BipartiteRotationMap`: a `D`-regular bipartite multigraph via its dart bijection.
* `Cslib.BipartiteRotationMap.toRotationMap`, `Cslib.RotationMap.doubleCover`: bipartite double
  covers and symmetric underlying rotation maps.
* `Cslib.BipartiteRotationMap.walkLeft`, `Cslib.BipartiteRotationMap.walkRight`: normalized
  biadjacency walk operators.
* `Cslib.BipartiteRotationMap.nontrivialSingularValue`: the largest nontrivial singular value of the
  normalized biadjacency operator.
* `Cslib.BipartiteRotationMap.interedges`: the edges from a left set `U` to a right set `W`.

## Main results

* `Cslib.BipartiteRotationMap.nontrivialSingularValue_flip`: symmetry of singular values.
* `Cslib.BipartiteRotationMap.nontrivialSingularValue_doubleCover`: the bipartite double cover
  shares the spectral expansion `λ(G)`.
* `Cslib.BipartiteRotationMap.abs_eigenvalue_le_nontrivialSingularValue_of_isBipartiteBalanced`:
  nontrivial eigenvalues of the bipartite graph lie in `[-σ₂, σ₂]`.
* `Cslib.BipartiteRotationMap.abs_card_interedges_sub_le`,
  `Cslib.BipartiteRotationMap.abs_card_interedges_sub_le_mul_sqrt`: the bipartite expander mixing
  lemma.

## References

* [S. Hoory, N. Linial, A. Wigderson, *Expander graphs and their applications*]
  [HooryLinialWigderson2006], May 3, 2006 draft (`expanderbookr1.pdf`). The mixing background
  relies on §2.4 (Lemma 2.5), while §12.3.1 serves strictly as GV coding background. The formalized
  typed bipartite/multigraph and asymmetric generalizations explicitly adapt these arguments to
  multigraphs with parallel-edge multiplicities.
* [M. Sipser, D. A. Spielman, *Expander codes*][SipserSpielman1996], IEEE Trans. Inf. Theory
  42(6):1710–1722 (1996).
-/


public section

namespace Cslib

open Finset RotationMap
open scoped BigOperators RealInnerProductSpace

/-- A `D`-regular bipartite multigraph between left vertices `L` and right vertices `R`, retaining
parallel edges via the dart bijection `toRight : L × D ≃ R × D`. -/
@[ext]
structure BipartiteRotationMap (L R D : Type*) where
  /-- The bijection pairing each left dart `(u, i)` with its opposite right dart `(v, j)`. -/
  toRight : L × D ≃ R × D

namespace BipartiteRotationMap

variable {L R D E : Type*}

/-- Build a `D`-regular bipartite multigraph from left and right edge-port bijections onto a
common edge type `E`. -/
@[expose]
def ofEquiv (eL : L × D ≃ E) (eR : R × D ≃ E) : BipartiteRotationMap L R D :=
  ⟨eL.trans eR.symm⟩

/-- Flip the two sides of a bipartite multigraph. -/
@[expose]
def flip (B : BipartiteRotationMap L R D) : BipartiteRotationMap R L D :=
  ⟨B.toRight.symm⟩

/-- Flipping twice returns the original bipartite rotation map. -/
@[simp]
theorem flip_flip (B : BipartiteRotationMap L R D) : B.flip.flip = B :=
  rfl

/-- The right endpoint reached by left vertex `u` along its `i`-th port. -/
@[expose]
def neighborRight (B : BipartiteRotationMap L R D) (u : L) (i : D) : R :=
  (B.toRight (u, i)).1

/-- The left endpoint reached by right vertex `v` along its `j`-th port. -/
@[expose]
def neighborLeft (B : BipartiteRotationMap L R D) (v : R) (j : D) : L :=
  (B.toRight.symm (v, j)).1

/-- Left neighbors in `B` are right neighbors in `B.flip`. -/
theorem neighborLeft_eq_flip_neighborRight (B : BipartiteRotationMap L R D) (v : R) (j : D) :
    B.neighborLeft v j = B.flip.neighborRight v j :=
  rfl

/-- View a `D`-regular bipartite multigraph as a `D`-regular rotation map on `L ⊕ R`. -/
@[expose]
def toRotationMap (B : BipartiteRotationMap L R D) : RotationMap (L ⊕ R) D where
  rot
    | (.inl u, i) => let q := B.toRight (u, i); (.inr q.1, q.2)
    | (.inr v, j) => let p := B.toRight.symm (v, j); (.inl p.1, p.2)
  rot_involutive p := by
    rcases p with ⟨u | v, i⟩ <;> simp

/-- **Bipartite double cover** of a regular multigraph `G : RotationMap V D`: left vertex `u` is
joined by port `i` to right vertex `(G.rot (u, i)).1` at port `(G.rot (u, i)).2`. -/
@[expose]
def _root_.Cslib.RotationMap.doubleCover {V : Type*} (G : RotationMap V D) :
    BipartiteRotationMap V V D where
  toRight := ⟨G.rot, G.rot, G.rot_involutive, G.rot_involutive⟩

/-- Right neighbors in `G.doubleCover` agree with neighbors in `G`. -/
@[simp]
theorem doubleCover_neighborRight {V : Type*} (G : RotationMap V D) (u : V) (i : D) :
    G.doubleCover.neighborRight u i = G.neighbor u i :=
  rfl

/-- Left neighbors in `G.doubleCover` agree with neighbors in `G`. -/
@[simp]
theorem doubleCover_neighborLeft {V : Type*} (G : RotationMap V D) (v : V) (j : D) :
    G.doubleCover.neighborLeft v j = G.neighbor v j :=
  rfl

/-- When `D` is finite and nonempty, left and right sides have the same cardinality `N`. -/
theorem card_left_eq_card_right (B : BipartiteRotationMap L R D)
    [Fintype L] [Fintype R] [Finite D] [Nonempty D] :
    Fintype.card L = Fintype.card R := by
  let := Fintype.ofFinite D
  exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos
    (by simpa only [Fintype.card_prod] using Fintype.card_congr B.toRight)

section Walk

variable (B : BipartiteRotationMap L R D) [Fintype D]

/-- The left-side normalized biadjacency operator: averages a function `g : R → ℝ` over the `D`
neighbors of each left vertex. -/
@[expose]
noncomputable def walkLeft : (R → ℝ) →ₗ[ℝ] (L → ℝ) where
  toFun g u := 𝔼 i : D, g (B.neighborRight u i)
  map_add' _ _ := funext fun _ => expect_add_distrib _ _ _
  map_smul' c _ := funext fun _ => (smul_expect c _ _).symm

/-- The right-side normalized biadjacency operator: `B.flip.walkLeft`. -/
@[expose]
noncomputable def walkRight : (L → ℝ) →ₗ[ℝ] (R → ℝ) :=
  B.flip.walkLeft

/-- Pointwise formula for `B.walkLeft`. -/
theorem walkLeft_apply (g : R → ℝ) (u : L) :
    B.walkLeft g u = 𝔼 i : D, g (B.neighborRight u i) :=
  rfl

/-- Pointwise formula for `B.walkRight`. -/
theorem walkRight_apply (f : L → ℝ) (v : R) :
    B.walkRight f v = 𝔼 j : D, f (B.neighborLeft v j) :=
  rfl

/-- `B.walkLeft` preserves constant functions. -/
@[simp]
theorem walkLeft_const [Nonempty D] (c : ℝ) : B.walkLeft (fun _ => c) = fun _ => c :=
  funext fun _ => Fintype.expect_const c

/-- `B.walkRight` preserves constant functions. -/
@[simp]
theorem walkRight_const [Nonempty D] (c : ℝ) : B.walkRight (fun _ => c) = fun _ => c :=
  B.flip.walkLeft_const c

/-- On `L ⊕ R`, `B.toRotationMap.walk` sends `(f, g)` to `(walkLeft g, walkRight f)`. -/
@[simp]
theorem toRotationMap_walk_sumElim (f : L → ℝ) (g : R → ℝ) :
    B.toRotationMap.walk (Sum.elim f g) = Sum.elim (B.walkLeft g) (B.walkRight f) :=
  funext fun x => by
    rcases x with u | v <;> simp [RotationMap.walk_apply, RotationMap.neighbor, toRotationMap,
      walkLeft_apply, walkRight_apply, neighborRight, neighborLeft]

/-- Left walk of `G.doubleCover` is `G.walk`. -/
@[simp]
theorem doubleCover_walkLeft {V : Type*} (G : RotationMap V D) :
    G.doubleCover.walkLeft = G.walk :=
  rfl

/-- Right walk of `G.doubleCover` is `G.walk`. -/
@[simp]
theorem doubleCover_walkRight {V : Type*} (G : RotationMap V D) :
    G.doubleCover.walkRight = G.walk :=
  rfl

variable [Fintype L] [Fintype R]

/-- Averaging `B.walkLeft g` over left vertices equals averaging `g` over right vertices. -/
theorem expect_walkLeft [Nonempty D] (g : R → ℝ) :
    𝔼 u : L, B.walkLeft g u = 𝔼 v : R, g v := by
  simpa only [walkLeft_apply, neighborRight, Fintype.expect_prod_type, Fintype.expect_const] using
    Fintype.expect_equiv B.toRight (fun p => g (B.toRight p).1) (fun q => g q.1) fun _ => rfl

/-- `B.walkLeft` and `B.walkRight` are adjoint with respect to uniform expectations on `L` and `R`.
-/
theorem expect_mul_walkLeft (f : L → ℝ) (g : R → ℝ) :
    𝔼 u : L, f u * B.walkLeft g u = 𝔼 v : R, B.walkRight f v * g v := by
  simp only [walkLeft_apply, walkRight_apply, mul_expect, expect_mul, neighborRight, neighborLeft,
    ← expect_product', univ_product_univ, Prod.mk.eta]
  exact Fintype.expect_equiv B.toRight _ _ fun _ => by simp only [Equiv.symm_apply_apply]

/-- `B.walkLeft` preserves mean zero. -/
theorem expect_walkLeft_eq_zero {g : R → ℝ} (hg : 𝔼 v : R, g v = 0) :
    𝔼 u : L, B.walkLeft g u = 0 :=
  (isEmpty_or_nonempty D).elim (fun _ => by simp [walkLeft_apply])
    fun _ => (B.expect_walkLeft g).trans hg

/-- `B.walkRight` preserves mean zero. -/
theorem expect_walkRight_eq_zero {f : L → ℝ} (hf : 𝔼 u : L, f u = 0) :
    𝔼 v : R, B.walkRight f v = 0 :=
  B.flip.expect_walkLeft_eq_zero hf

omit [Fintype L] in
/-- For a centered function `g - 𝔼 g`, `B.walkLeft` commutes with subtracting the mean. -/
theorem walkLeft_sub_expect [Nonempty D] (g : R → ℝ) :
    B.walkLeft (fun v => g v - 𝔼 w, g w) = fun u => B.walkLeft g u - 𝔼 w, g w :=
  (B.walkLeft.map_sub g fun _ ↦ 𝔼 w, g w).trans (congrArg _ (B.walkLeft_const _))

end Walk

section SingularValue

private noncomputable def walkLeftEuclidean (B : BipartiteRotationMap L R D) [Fintype D] :
    EuclideanSpace ℝ R →ₗ[ℝ] EuclideanSpace ℝ L :=
  (WithLp.linearEquiv 2 ℝ (L → ℝ)).symm.toLinearMap.comp
    (B.walkLeft.comp (WithLp.linearEquiv 2 ℝ (R → ℝ)).toLinearMap)

/-- The **normalized nontrivial singular value** `σ₂(B)` of `B`: the operator norm of
`B.walkLeft` on mean-zero functions, equivalently the second singular value of the normalized
biadjacency matrix `A / |D|`. -/
noncomputable def nontrivialSingularValue (B : BipartiteRotationMap L R D)
    [Fintype L] [Fintype R] [Fintype D] : ℝ :=
  ‖(LinearMap.toContinuousLinearMap B.walkLeftEuclidean).comp
    (orthogonalSubmodule R).subtypeL‖

/-- `B.nontrivialSingularValue` is nonnegative. -/
theorem nontrivialSingularValue_nonneg (B : BipartiteRotationMap L R D)
    [Fintype L] [Fintype R] [Fintype D] : 0 ≤ B.nontrivialSingularValue :=
  norm_nonneg ((LinearMap.toContinuousLinearMap B.walkLeftEuclidean).comp
    (orthogonalSubmodule R).subtypeL)

variable [Fintype L] [Fintype R] [Fintype D] {B : BipartiteRotationMap L R D}

/-- On mean-zero right-side functions, `B.walkLeft` shrinks the second moment by at most
`σ₂(B) ^ 2`. -/
theorem expect_walkLeft_sq_le [Nonempty D] {g : R → ℝ} (hg : 𝔼 v : R, g v = 0) :
    𝔼 u : L, B.walkLeft g u ^ 2 ≤ B.nontrivialSingularValue ^ 2 * 𝔼 v : R, g v ^ 2 := by
  rcases isEmpty_or_nonempty R with hR | hR
  · have : IsEmpty L :=
      Fintype.card_eq_zero_iff.1 (B.card_left_eq_card_right.trans Fintype.card_eq_zero)
    simp
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos (α := ℝ).2 (Fintype.card_pos (α := R)))
  rw [← mul_left_comm, card_mul_expect_sq, ← B.card_left_eq_card_right, card_mul_expect_sq,
    ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm
    ((LinearMap.toContinuousLinearMap B.walkLeftEuclidean).comp (orthogonalSubmodule R).subtypeL)
    ⟨WithLp.toLp 2 g, (mem_orthogonalSubmodule_iff g).2 hg⟩) 2

/-- `σ₂(B) ≤ c` (for `c ≥ 0`) iff `𝔼 (B.walkLeft g)^2 ≤ c^2 𝔼 g^2` for all mean-zero `g`. -/
theorem nontrivialSingularValue_le_iff [Nonempty D] {c : ℝ} (hc : 0 ≤ c) :
    B.nontrivialSingularValue ≤ c ↔
      ∀ g : R → ℝ, 𝔼 v : R, g v = 0 →
        𝔼 u : L, B.walkLeft g u ^ 2 ≤ c ^ 2 * 𝔼 v : R, g v ^ 2 := by
  refine ⟨fun hB g hg => (expect_walkLeft_sq_le hg).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ B.nontrivialSingularValue_nonneg hB 2)
      (expect_nonneg fun _ _ => sq_nonneg _)), fun h =>
    ContinuousLinearMap.opNorm_le_bound _ hc fun ⟨y, hy⟩ =>
      (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_⟩
  have h' := mul_le_mul_of_nonneg_left
    (h y.ofLp ((mem_orthogonalSubmodule_iff _).1 (by rwa [WithLp.toLp_ofLp])))
    (Nat.cast_nonneg (α := ℝ) (Fintype.card R))
  rwa [← mul_left_comm, card_mul_expect_sq, ← B.card_left_eq_card_right, card_mul_expect_sq,
    ← mul_pow, WithLp.toLp_ofLp] at h'

/-- By adjointness, `σ₂(B.flip) ≤ σ₂(B)`. -/
theorem nontrivialSingularValue_flip_le [Nonempty D] (B : BipartiteRotationMap L R D) :
    B.flip.nontrivialSingularValue ≤ B.nontrivialSingularValue := by
  refine (nontrivialSingularValue_le_iff B.nontrivialSingularValue_nonneg).2 fun f hf => ?_
  set h := B.flip.walkLeft f
  have hadj : 𝔼 v : R, h v ^ 2 = 𝔼 u : L, f u * B.walkLeft h u := by
    simpa only [h, walkRight, sq] using (B.expect_mul_walkLeft f h).symm
  have hcs := hadj ▸ expect_mul_sq_le_sq_mul_sq univ f (B.walkLeft h)
  have h1 := expect_walkLeft_sq_le (B := B) (g := h) (B.expect_walkRight_eq_zero hf)
  have hf0 : 0 ≤ 𝔼 u : L, f u ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h1 hf0,
    mul_nonneg (sq_nonneg B.nontrivialSingularValue) hf0]

/-- Symmetry of singular values: `σ₂(B.flip) = σ₂(B)`. -/
@[simp]
theorem nontrivialSingularValue_flip [Nonempty D] (B : BipartiteRotationMap L R D) :
    B.flip.nontrivialSingularValue = B.nontrivialSingularValue :=
  le_antisymm (nontrivialSingularValue_flip_le B)
    (by simpa only [flip_flip] using nontrivialSingularValue_flip_le B.flip)

/-- On mean-zero left-side functions, `B.walkRight` shrinks the second moment by at most
`σ₂(B) ^ 2`. -/
theorem expect_walkRight_sq_le [Nonempty D] {f : L → ℝ} (hf : 𝔼 u : L, f u = 0) :
    𝔼 v : R, B.walkRight f v ^ 2 ≤ B.nontrivialSingularValue ^ 2 * 𝔼 u : L, f u ^ 2 := by
  simpa only [nontrivialSingularValue_flip, walkRight] using expect_walkLeft_sq_le (B := B.flip) hf

/-- Squared bilinear correlation bound for mean-zero functions `f : L → ℝ` and `g : R → ℝ`. -/
theorem expect_mul_walkLeft_sq_le [Nonempty D] {f : L → ℝ} {g : R → ℝ}
    (_ : 𝔼 u : L, f u = 0) (hg : 𝔼 v : R, g v = 0) :
    (𝔼 u : L, f u * B.walkLeft g u) ^ 2 ≤
      B.nontrivialSingularValue ^ 2 * (𝔼 u : L, f u ^ 2) * (𝔼 v : R, g v ^ 2) := by
  have hf0 : 0 ≤ 𝔼 u : L, f u ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
  nlinarith [expect_mul_sq_le_sq_mul_sq univ f (B.walkLeft g), expect_walkLeft_sq_le (B := B) hg]

/-- The bipartite double cover of a regular multigraph `G` has the same normalized nontrivial
singular value as `G.spectralExpansion`. -/
@[simp]
theorem nontrivialSingularValue_doubleCover {V : Type*} [Fintype V] [Nonempty D]
    (G : RotationMap V D) :
    G.doubleCover.nontrivialSingularValue = G.spectralExpansion :=
  le_antisymm
    ((nontrivialSingularValue_le_iff G.spectralExpansion_nonneg).2 fun _ hg =>
      G.expect_walk_sq_le_spectralExpansion_sq_mul hg)
    (G.spectralExpansion_le G.doubleCover.nontrivialSingularValue_nonneg fun _ hf =>
      expect_walkLeft_sq_le (B := G.doubleCover) hf)

end SingularValue

section Spectral

/-- A function on `L ⊕ R` is *bipartite-balanced* when its averages on `L` and `R` both vanish
(i.e. orthogonal to both `(1_L, 1_R)` and `(1_L, -1_R)`). -/
@[expose]
def IsBipartiteBalanced [Fintype L] [Fintype R] (f : L ⊕ R → ℝ) : Prop :=
  (𝔼 u : L, f (.inl u) = 0) ∧ (𝔼 v : R, f (.inr v) = 0)

/-- Every eigenfunction `B.toRotationMap.walk f = μ • f` (`f ≠ 0`) that is orthogonal to the
trivial `±1` eigenfunctions `(1_L, ±1_R)` has eigenvalue `|μ| ≤ B.nontrivialSingularValue`. -/
theorem abs_eigenvalue_le_nontrivialSingularValue_of_isBipartiteBalanced
    [Fintype L] [Fintype R] [Fintype D] [Nonempty D]
    (B : BipartiteRotationMap L R D) {f : L ⊕ R → ℝ} {μ : ℝ} (hf0 : f ≠ 0)
    (hf : IsBipartiteBalanced f) (hwalk : B.toRotationMap.walk f = μ • f) :
    |μ| ≤ B.nontrivialSingularValue := by
  have hwalk' : Sum.elim (B.walkLeft (f ∘ .inr)) (B.walkRight (f ∘ .inl)) = μ • f := by
    rw [← toRotationMap_walk_sumElim, Sum.elim_comp_inl_inr, hwalk]
  have h1 := (show B.walkLeft (f ∘ .inr) = μ • (f ∘ .inl) from
    funext fun u => congrFun hwalk' (.inl u)) ▸ expect_walkLeft_sq_le (B := B) hf.2
  have h2 := (show B.walkRight (f ∘ .inl) = μ • (f ∘ .inr) from
    funext fun v => congrFun hwalk' (.inr v)) ▸ expect_walkRight_sq_le (B := B) hf.1
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, mul_pow, ← mul_expect] at h1 h2
  have hpos : 0 < 𝔼 u : L, f (.inl u) ^ 2 + 𝔼 v : R, f (.inr v) ^ 2 :=
    match Function.ne_iff.1 hf0 with
    | ⟨.inl u, hx⟩ => add_pos_of_pos_of_nonneg (Fintype.expect_sq_pos (Function.ne_iff.2 ⟨u, hx⟩))
        (expect_nonneg fun _ _ => sq_nonneg _)
    | ⟨.inr v, hx⟩ => add_pos_of_nonneg_of_pos (expect_nonneg fun _ _ => sq_nonneg _)
        (Fintype.expect_sq_pos (Function.ne_iff.2 ⟨v, hx⟩))
  exact abs_le_of_sq_le_sq (by nlinarith) B.nontrivialSingularValue_nonneg

/-- In the Euclidean space `EuclideanSpace ℝ (L ⊕ R)`, `IsBipartiteBalanced f` holds iff
`WithLp.toLp 2 f` is orthogonal to both `(1_L, 1_R)` and `(1_L, -1_R)`. -/
theorem isBipartiteBalanced_iff_inner_eq_zero [Fintype L] [Fintype R] [Finite D] [Nonempty D]
    (B : BipartiteRotationMap L R D) (hL : 0 < Fintype.card L) (f : L ⊕ R → ℝ) :
    IsBipartiteBalanced f ↔
      ⟪WithLp.toLp 2 (fun _ => 1 : L ⊕ R → ℝ), WithLp.toLp 2 f⟫ = 0 ∧
      ⟪WithLp.toLp 2 (Sum.elim (fun _ => 1) (fun _ => -1) : L ⊕ R → ℝ),
        WithLp.toLp 2 f⟫ = 0 := by
  have hL0 : (Fintype.card L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  have hR0 : (Fintype.card R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (B.card_left_eq_card_right ▸ hL).ne'
  simp only [IsBipartiteBalanced, Fintype.expect_eq_sum_div_card, EuclideanSpace.inner_toLp_toLp,
    dotProduct, Fintype.sum_sum_type, star_trivial, mul_one, Sum.elim_inl, Sum.elim_inr, mul_neg,
    Finset.sum_neg_distrib, div_eq_zero_iff, or_iff_left hL0, or_iff_left hR0]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩

end Spectral

section Mixing

/-- The edges of `B` from left set `U` to right set `W`, represented as left darts `(u, i)` with
`u ∈ U` and `B.neighborRight u i ∈ W`. -/
@[expose]
def interedges [Fintype D] [DecidableEq R]
    (B : BipartiteRotationMap L R D) (U : Finset L) (W : Finset R) : Finset (L × D) :=
  {p ∈ U ×ˢ univ | B.neighborRight p.1 p.2 ∈ W}

/-- Membership in `B.interedges U W` means `p.1 ∈ U` and `B.neighborRight p.1 p.2 ∈ W`. -/
@[simp]
theorem mem_interedges [Fintype D] [DecidableEq R] (B : BipartiteRotationMap L R D)
    {U : Finset L} {W : Finset R} {p : L × D} :
    p ∈ B.interedges U W ↔ p.1 ∈ U ∧ B.neighborRight p.1 p.2 ∈ W := by
  simp [interedges]

/-- No bipartite edges leave the empty left set. -/
@[simp]
theorem interedges_empty_left [Fintype D] [DecidableEq R]
    (B : BipartiteRotationMap L R D) (W : Finset R) :
    B.interedges ∅ W = ∅ := by
  simp [interedges]

/-- No bipartite edges enter the empty right set. -/
@[simp]
theorem interedges_empty_right [Fintype D] [DecidableEq R]
    (B : BipartiteRotationMap L R D) (U : Finset L) :
    B.interedges U ∅ = ∅ := by
  simp [interedges]

/-- The interedge count of `G.doubleCover` agrees with `G.interedges`. -/
@[simp]
theorem card_interedges_doubleCover {V : Type*} [Fintype D] [DecidableEq V]
    (G : RotationMap V D) (U W : Finset V) :
    #(G.doubleCover.interedges U W) = #(G.interedges U W) :=
  rfl

private theorem expect_boole_mem_walkLeft [Fintype L] [Fintype D]
    [DecidableEq L] [DecidableEq R] (B : BipartiteRotationMap L R D)
    (U : Finset L) (W : Finset R) :
    𝔼 u : L, (if u ∈ U then (1 : ℝ) else 0) * B.walkLeft (fun v => if v ∈ W then 1 else 0) u =
      #(B.interedges U W) / (Fintype.card L * Fintype.card D) := by
  simp only [walkLeft_apply, mul_expect, ← expect_product', univ_product_univ,
    ite_zero_mul_ite_zero, mul_one]
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_prod, Nat.cast_mul, sum_boole]
  exact congrArg (fun n : ℕ => (n : ℝ) / _) (congrArg card (ext fun _ => by simp))

/-- **Bipartite expander mixing lemma**, sharper form: for `B : BipartiteRotationMap L R D` with
`d = |D| > 0` and `N = |L| = |R|`, the number of edges from `U ⊆ L` to `W ⊆ R` differs from
`d |U| |W| / N` by at most `σ₂(B) d √(|U| |Uᶜ| |W| |Wᶜ|) / N`. -/
theorem abs_card_interedges_sub_le [Fintype L] [Fintype R] [Fintype D]
    [DecidableEq L] [DecidableEq R] (B : BipartiteRotationMap L R D) [Nonempty L] [Nonempty D]
    (U : Finset L) (W : Finset R) :
    |(#(B.interedges U W) : ℝ) - Fintype.card D * #U * #W / Fintype.card L| ≤
      B.nontrivialSingularValue * Fintype.card D * √((#U : ℝ) * #Uᶜ * #W * #Wᶜ) /
        Fintype.card L := by
  have hLR : Fintype.card L = Fintype.card R := B.card_left_eq_card_right
  have hn : (0 : ℝ) < Fintype.card R := hLR ▸ Nat.cast_pos.2 Fintype.card_pos
  have hd : (0 : ℝ) < Fintype.card D := Nat.cast_pos.2 Fintype.card_pos
  let f : L → ℝ := fun u => if u ∈ U then 1 else 0
  let g : R → ℝ := fun v => if v ∈ W then 1 else 0
  have hbd := expect_mul_walkLeft_sq_le (B := B) (f := fun u => f u - 𝔼 u', f u')
    (g := fun v => g v - 𝔼 v', g v') (Fintype.expect_balance f) (Fintype.expect_balance g)
  rw [Fintype.expect_sub_expect_sq, Fintype.expect_sub_expect_sq, B.walkLeft_sub_expect,
    ← B.expect_walkLeft g, Fintype.expect_sub_expect_mul_sub_expect, B.expect_walkLeft g] at hbd
  simp only [f, g, expect_boole_mem_walkLeft, Fintype.expect_boole_mem,
    Fintype.expect_boole_mem_sq, nnratCast_dens, hLR] at hbd
  have := B.nontrivialSingularValue_nonneg
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [hLR, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), card_compl, card_compl,
    Nat.cast_sub (card_le_univ U), Nat.cast_sub (card_le_univ W), hLR]
  generalize (#(B.interedges U W) : ℝ) = e, (#U : ℝ) = s, (#W : ℝ) = t,
    (Fintype.card R : ℝ) = n, (Fintype.card D : ℝ) = d at hbd hn hd ⊢
  convert mul_le_mul_of_nonneg_left hbd (sq_nonneg (n * d)) using 1 <;> field_simp

/-- **Bipartite expander mixing lemma**: `|e(U, W) - d |U| |W| / N| ≤ σ₂(B) d √(|U| |W|)`. -/
theorem abs_card_interedges_sub_le_mul_sqrt [Fintype L] [Fintype R] [Fintype D]
    [DecidableEq R] (B : BipartiteRotationMap L R D) [Nonempty L] [Nonempty D]
    (U : Finset L) (W : Finset R) :
    |(#(B.interedges U W) : ℝ) - Fintype.card D * #U * #W / Fintype.card L| ≤
      B.nontrivialSingularValue * Fintype.card D * √((#U : ℝ) * #W) := by
  classical
  have := B.nontrivialSingularValue_nonneg
  have hn : (0 : ℝ) < Fintype.card L := Nat.cast_pos.2 Fintype.card_pos
  refine (B.abs_card_interedges_sub_le U W).trans ?_
  rw [div_le_iff₀ hn, mul_assoc _ (√_), ← Real.sqrt_sq hn.le, ← Real.sqrt_mul (by positivity),
    mul_assoc ((#U : ℝ) * #Uᶜ), mul_mul_mul_comm, sq]
  gcongr
  · exact Nat.cast_le.2 (card_le_univ _)
  · exact B.card_left_eq_card_right ▸ Nat.cast_le.2 (card_le_univ Wᶜ)

/-- Upper edge bound for a `d`-regular bipartite graph with singular-value bound `lam`:
`e(U, W) ≤ d |U| |W| / N + lam d √(|U| |W|)`. -/
theorem card_interedges_le_of_nontrivialSingularValue_le [Fintype L] [Fintype R] [Fintype D]
    [DecidableEq R] (B : BipartiteRotationMap L R D) [Nonempty L]
    [Nonempty D] {lam : ℝ} (hlam : B.nontrivialSingularValue ≤ lam) (U : Finset L) (W : Finset R) :
    (#(B.interedges U W) : ℝ) ≤
      Fintype.card D * #U * #W / Fintype.card L + lam * Fintype.card D * √((#U : ℝ) * #W) := by
  have := (le_abs_self _).trans (B.abs_card_interedges_sub_le_mul_sqrt U W)
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card D))
    (Real.sqrt_nonneg ((#U : ℝ) * #W))]

end Mixing

end BipartiteRotationMap

end Cslib
