/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Diagonal-dominant Gram matrices and graph-isomorphism lattice reductions

For a finite simple graph `G : SimpleGraph V` of maximum degree at most `d` and an integer diagonal
shift `c : ℤ`, consider the symmetric integer Gram matrix
`Cslib.ForMathlib.SimpleGraph.latticeGram G c = c • 1 + G.adjMatrix ℤ`.

## Main definitions

* `Cslib.ForMathlib.SimpleGraph.latticeGram`: the symmetric integer Gram matrix
  `c • 1 + G.adjMatrix ℤ`.
* `Cslib.ForMathlib.SimpleGraph.cfiGram`: the `7 I + A` specialization `latticeGram G 7` for
  `3`-regular graphs.

## Main results

* `Cslib.ForMathlib.SimpleGraph.two_mul_dotProduct_gram_eq`: edgewise sum-of-squares identity over
  `[CommRing R]`.
* `Cslib.ForMathlib.SimpleGraph.mul_dotProduct_self_le_latticeGram_int`,
  `Cslib.ForMathlib.SimpleGraph.mul_dotProduct_self_le_latticeGram_real`: integer and real Rayleigh
  lower bounds
  `((c - d : ℤ) : ℝ) * dotProduct x x ≤ dotProduct x ((latticeGram G c).map Int.cast *ᵥ x)`.
* `Cslib.ForMathlib.SimpleGraph.posDef_latticeGram`: positive definiteness of
  `(latticeGram G c).map Int.cast` whenever `d < c`.
* `Cslib.ForMathlib.SimpleGraph.dotProduct_latticeGram_eq_iff`: for `(2 * d + 1 : ℤ) ≤ c`, every
  integer vector `y : V → ℤ` with `dotProduct y (latticeGram G c *ᵥ y) = c` is a signed coordinate
  basis vector `± Pi.single v 1`.
* `Cslib.ForMathlib.SimpleGraph.nonempty_iso_iff_exists_gramIsometry`,
  `Cslib.ForMathlib.SimpleGraph.nonempty_iso_iff_exists_gramCongruence`,
  `Cslib.ForMathlib.SimpleGraph.nonempty_iso_iff_exists_cfiGramIsometry`: when `G₀` has maximum
  degree at most `d` (or is `3`-regular), `G₀` and `G₁` are isomorphic if and only if their
  `latticeGram · c` quadratic forms are equivalent over `ℤ` (equivalently, congruent by a
  unimodular matrix).

## References

* J.-Y. Cai, M. Fürer, and N. Immerman, *An optimal lower bound on the number of variables for graph
  identification*, Combinatorica 12 (1992), no. 4, 389–410 (`CaiFurerImmerman1992`), providing the
  `k`-WL and bounded-degree graph-isomorphism context; the diagonal-dominant `(2d + 1)I + A`
  Gram-matrix reduction formalized here is a standard linear-algebraic encoding.
-/

public section

open SimpleGraph Matrix

namespace Cslib.ForMathlib.SimpleGraph

section Algebraic

section MatrixDef

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Integer Gram matrix `c • 1 + G.adjMatrix ℤ` associated with a finite simple graph `G`. -/
@[expose] def latticeGram (c : ℤ) : Matrix V V ℤ :=
  c • (1 : Matrix V V ℤ) + G.adjMatrix ℤ

/-- The `7 I + A` integer Gram matrix for `3`-regular graphs. -/
abbrev cfiGram : Matrix V V ℤ := latticeGram G 7

/-- `latticeGram G c` equals its own transpose. -/
theorem latticeGram_transpose (c : ℤ) : (latticeGram G c)ᵀ = latticeGram G c := by
  simp [latticeGram]

/-- `latticeGram G c` is a symmetric matrix. -/
theorem isSymm_latticeGram (c : ℤ) : (latticeGram G c).IsSymm :=
  latticeGram_transpose G c

/-- The diagonal entries of `latticeGram G c` equal `c`. -/
@[simp] theorem latticeGram_apply_self (c : ℤ) (v : V) : latticeGram G c v v = c := by
  simp [latticeGram, Matrix.intCast_apply]

/-- Off-diagonal entries of `latticeGram G c` are `1` on edges and `0` on non-edges. -/
@[simp] theorem latticeGram_apply_ne (c : ℤ) {u v : V} (h : u ≠ v) :
    latticeGram G c u v = if G.Adj u v then 1 else 0 := by
  simp [latticeGram, Matrix.intCast_apply, h]

end MatrixDef

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Evaluating the `latticeGram G c` bilinear form on standard basis vectors extracts the
`(u, v)` entry. -/
theorem dotProduct_single_latticeGram_single (c : ℤ) (u v : V) :
    dotProduct (Pi.single u (1 : ℤ)) (latticeGram G c *ᵥ Pi.single v 1) = latticeGram G c u v := by
  rw [Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply]

/-- Edgewise sum-of-squares decomposition for `(c • 1 + G.adjMatrix R)` over any commutative
ring `R`. -/
theorem two_mul_dotProduct_gram_eq {R : Type*} [CommRing R] (c : R) (y : V → R) :
    2 * dotProduct y ((c • (1 : Matrix V V R) + G.adjMatrix R) *ᵥ y) =
      ∑ v : V, 2 * (c - G.degree v) * y v ^ 2 +
        ∑ u : V, ∑ v : V, if G.Adj u v then (y u + y v) ^ 2 else 0 := by
  have h1 : ∑ u, ∑ v, (if G.Adj u v then y u ^ 2 else (0 : R)) = ∑ u, (G.degree u : R) * y u ^ 2 :=
    Finset.sum_congr rfl fun u _ => by
      rw [← G.card_neighborFinset_eq_degree, ← nsmul_eq_mul, ← Finset.sum_const,
        show G.neighborFinset u = Finset.univ.filter (G.Adj u) by ext; simp, Finset.sum_filter]
  have h2 : ∑ u, ∑ v, (if G.Adj u v then y v ^ 2 else (0 : R)) =
      ∑ u, (G.degree u : R) * y u ^ 2 := by
    rw [Finset.sum_comm, ← h1]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp [G.adj_comm]
  have h3 : ∑ u, ∑ v, (if G.Adj u v then (y u + y v) ^ 2 else (0 : R)) =
      ∑ u, ∑ v, (if G.Adj u v then y u ^ 2 else 0) + ∑ u, ∑ v, (if G.Adj u v then y v ^ 2 else 0) +
        2 * dotProduct y (G.adjMatrix R *ᵥ y) := by
    simp only [dotProduct, Matrix.mulVec, adjMatrix_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
  rw [h3, h1, h2, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, dotProduct, mul_add, Finset.mul_sum, Finset.mul_sum,
    ← add_assoc, ← add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

end Algebraic

section Bounds

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem two_mul_rayleigh_le {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d) (c : R) (y : V → R) :
    2 * ((c - d) * dotProduct y y) ≤
      2 * dotProduct y ((c • (1 : Matrix V V R) + G.adjMatrix R) *ᵥ y) := by
  rw [two_mul_dotProduct_gram_eq G c y, dotProduct, Finset.mul_sum, Finset.mul_sum]
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun v _ => ?_)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs <;> [exact sq_nonneg _; exact le_rfl])
  have hdv : (G.degree v : R) ≤ d := Nat.cast_le.mpr (hdeg v)
  nlinarith [sq_nonneg (y v)]

omit [Fintype V] in
private theorem latticeGram_map_intCast (c : ℤ) :
    (latticeGram G c).map Int.cast = (c : ℝ) • (1 : Matrix V V ℝ) + G.adjMatrix ℝ := by
  ext u v
  simp only [latticeGram, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    G.adjMatrix_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Integer Rayleigh lower bound for `latticeGram G c`. -/
theorem mul_dotProduct_self_le_latticeGram_int {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d)
    (c : ℤ) (y : V → ℤ) :
    (c - d) * dotProduct y y ≤ dotProduct y (latticeGram G c *ᵥ y) :=
  le_of_mul_le_mul_left (two_mul_rayleigh_le (G := G) hdeg c y) two_pos

/-- Real Rayleigh lower bound `(c - d) * ‖x‖² ≤ xᵀ (latticeGram G c) x`. -/
theorem mul_dotProduct_self_le_latticeGram_real {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d)
    (c : ℤ) (x : V → ℝ) :
    ((c - d : ℤ) : ℝ) * dotProduct x x ≤ dotProduct x ((latticeGram G c).map Int.cast *ᵥ x) := by
  rw [latticeGram_map_intCast, Int.cast_sub, Int.cast_natCast]
  exact le_of_mul_le_mul_left (two_mul_rayleigh_le (G := G) hdeg (c : ℝ) x) two_pos

/-- Whenever `d < c`, the real Gram matrix `(latticeGram G c).map Int.cast` is positive definite. -/
theorem posDef_latticeGram {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d) {c : ℤ} (hc : (d : ℤ) < c) :
    ((latticeGram G c).map Int.cast : Matrix V V ℝ).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.2 ⟨?_, fun x hx => ?_⟩
  · ext u v
    simpa [Matrix.conjTranspose_apply, Matrix.map_apply] using
      congrArg (Int.cast : ℤ → ℝ) ((isSymm_latticeGram G c).apply u v)
  · obtain ⟨v, hv⟩ := Function.ne_iff.mp hx
    simpa only [star_trivial] using lt_of_lt_of_le
      (mul_pos (Int.cast_pos.mpr (sub_pos.mpr hc))
        (Finset.sum_pos' (fun w _ => mul_self_nonneg (x w))
          ⟨v, Finset.mem_univ v, mul_self_pos.mpr hv⟩))
      (mul_dotProduct_self_le_latticeGram_real hdeg c x)

private theorem dotProduct_self_eq_one_int {y : V → ℤ} (hy : dotProduct y y = 1) :
    ∃ v : V, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ y = s • Pi.single v 1 := by
  rw [dotProduct] at hy
  obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ u, y u * y u ≠ 0)
  have hsplit := Finset.add_sum_erase Finset.univ (fun u => y u * y u) (Finset.mem_univ v)
  have hnn : ∀ u ∈ Finset.univ.erase v, 0 ≤ y u * y u := fun u _ => mul_self_nonneg (y u)
  have htail : 0 ≤ ∑ u ∈ Finset.univ.erase v, y u * y u := Finset.sum_nonneg hnn
  have hvnn : 0 ≤ y v * y v := mul_self_nonneg (y v)
  have hrest : ∀ w ≠ v, y w = 0 := fun w hw => mul_self_eq_zero.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (by omega) w
      (Finset.mem_erase.2 ⟨hw, Finset.mem_univ w⟩)
  refine ⟨v, y v, sq_eq_one_iff.mp ((sq (y v)).trans (by omega)), funext fun w => ?_⟩
  by_cases hwv : w = v
  · simp [hwv]
  · simp [hrest w hwv, hwv]

/-- For `(2 * d + 1 : ℤ) ≤ c`, the vectors of Gram squared-norm `c` are precisely `± e_v`. -/
theorem dotProduct_latticeGram_eq_iff {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d)
    {c : ℤ} (hc : (2 * d + 1 : ℤ) ≤ c) (y : V → ℤ) :
    dotProduct y (latticeGram G c *ᵥ y) = c ↔
      ∃ v : V, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ y = s • Pi.single v 1 := by
  constructor
  · intro hy
    have hray := mul_dotProduct_self_le_latticeGram_int hdeg c y
    have hnorm_nn : 0 ≤ dotProduct y y := Finset.sum_nonneg fun v _ => mul_self_nonneg (y v)
    have hnorm_le : dotProduct y y ≤ 1 := by nlinarith
    have hnorm_ne : dotProduct y y ≠ 0 := fun h0 => by
      have hyvec : y = 0 := funext fun v => mul_self_eq_zero.mp <|
        (Finset.sum_eq_zero_iff_of_nonneg fun u _ => mul_self_nonneg (y u)).mp h0 v (by simp)
      rw [hyvec, zero_dotProduct] at hy
      omega
    exact dotProduct_self_eq_one_int (by omega)
  · rintro ⟨v, s, hs, rfl⟩
    simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      dotProduct_single_latticeGram_single, latticeGram_apply_self]
    rcases hs with rfl | rfl <;> ring

end Bounds

section Isometry

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  {G₀ : SimpleGraph V} {G₁ : SimpleGraph W} [DecidableRel G₀.Adj] [DecidableRel G₁.Adj]

private theorem sigma_inj_of_isometry {V W : Type*} [DecidableEq V] [DecidableEq W]
    {T : (W → ℤ) ≃ₗ[ℤ] (V → ℤ)}
    {σ : W → V} {ε : W → ℤ} (hε : ∀ j, ε j = 1 ∨ ε j = -1)
    (hTe : ∀ j, T (Pi.single j 1) = ε j • Pi.single (σ j) 1) :
    Function.Injective σ := by
  intro j₁ j₂ hσ
  by_contra hne
  have h0 : (ε j₂ • Pi.single j₁ (1 : ℤ) - ε j₁ • Pi.single j₂ 1 : W → ℤ) = 0 := by
    rw [← T.map_eq_zero_iff]
    simp [-zsmul_eq_mul, hTe, hσ, smul_smul, mul_comm (ε j₂)]
  rcases hε j₂ with h | h <;> simpa [hne, h] using congrFun h0 j₁

private theorem dotProduct_add_mulVec_add {U : Type*} [Fintype U]
    {M : Matrix U U ℤ} (hM : M.IsSymm) (a b : U → ℤ) :
    dotProduct (a + b) (M *ᵥ (a + b)) =
      dotProduct a (M *ᵥ a) + 2 * dotProduct a (M *ᵥ b) + dotProduct b (M *ᵥ b) := by
  have hcomm : dotProduct b (M *ᵥ a) = dotProduct a (M *ᵥ b) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq]
  simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, hcomm]
  ring

private theorem sigma_adj_iff_of_isometry {c : ℤ} {T : (W → ℤ) ≃ₗ[ℤ] (V → ℤ)}
    (hT : ∀ y : W → ℤ,
      dotProduct (T y) (latticeGram G₀ c *ᵥ T y) = dotProduct y (latticeGram G₁ c *ᵥ y))
    {σ : W → V} {ε : W → ℤ} (hσ : Function.Injective σ)
    (hε : ∀ j, ε j = 1 ∨ ε j = -1) (hTe : ∀ j, T (Pi.single j 1) = ε j • Pi.single (σ j) 1)
    (j₁ j₂ : W) :
    G₀.Adj (σ j₁) (σ j₂) ↔ G₁.Adj j₁ j₂ := by
  by_cases hj : j₁ = j₂
  · simp [hj]
  · have hpair := hT (Pi.single j₁ 1 + Pi.single j₂ 1)
    rw [map_add, hTe j₁, hTe j₂, dotProduct_add_mulVec_add (isSymm_latticeGram G₀ c),
      dotProduct_add_mulVec_add (isSymm_latticeGram G₁ c)] at hpair
    simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      dotProduct_single_latticeGram_single, latticeGram_apply_self,
      latticeGram_apply_ne G₀ c (hσ.ne hj), latticeGram_apply_ne G₁ c hj] at hpair
    rcases hε j₁ with h1 | h1 <;> rcases hε j₂ with h2 | h2 <;>
      by_cases hg0 : G₀.Adj (σ j₁) (σ j₂) <;> by_cases hg1 : G₁.Adj j₁ j₂ <;>
      simp only [h1, h2, hg0, hg1, ↓reduceIte, iff_true, iff_false] at hpair ⊢ <;> omega

private theorem latticeGram_iso_of_isometry {d : ℕ} {c : ℤ}
    (h₀ : ∀ v, G₀.degree v ≤ d) (hc : (2 * d + 1 : ℤ) ≤ c)
    (T : (W → ℤ) ≃ₗ[ℤ] (V → ℤ))
    (hT : ∀ y : W → ℤ,
      dotProduct (T y) (latticeGram G₀ c *ᵥ T y) = dotProduct y (latticeGram G₁ c *ᵥ y)) :
    Nonempty (G₀ ≃g G₁) := by
  choose σ ε hε hTe using fun j : W =>
    (dotProduct_latticeGram_eq_iff h₀ hc (T (Pi.single j 1))).1 <| by
      rw [hT, dotProduct_single_latticeGram_single, latticeGram_apply_self]
  have hσ_inj := sigma_inj_of_isometry hε hTe
  have hσ_surj : Function.Surjective σ := fun v => by
    obtain ⟨y, hy⟩ := T.surjective (Pi.single v 1)
    by_contra hnot
    have h0 (j : W) : (Pi.single (σ j) (1 : ℤ) : V → ℤ) v = 0 :=
      Pi.single_eq_of_ne (fun h => hnot ⟨j, h.symm⟩) 1
    rw [pi_eq_sum_univ' y] at hy
    simpa [-zsmul_eq_mul, hTe, h0] using congrFun hy v
  let e : V ≃ W := (Equiv.ofBijective σ ⟨hσ_inj, hσ_surj⟩).symm
  exact ⟨⟨e, fun {u v} => by
    simpa only [show ∀ x, σ (e x) = x from e.symm_apply_apply] using
      (sigma_adj_iff_of_isometry hT hσ_inj hε hTe (e u) (e v)).symm⟩⟩

private def equivLinearEquiv (e : G₀ ≃g G₁) : (W → ℤ) ≃ₗ[ℤ] (V → ℤ) where
  toFun y v := y (e v)
  invFun x w := x (e.symm w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv y := by ext w; exact congrArg y (e.apply_symm_apply w)
  right_inv x := by ext v; exact congrArg x (e.symm_apply_apply v)

private theorem equivLinearEquiv_isometry (e : G₀ ≃g G₁) (c : ℤ) (y : W → ℤ) :
    dotProduct (equivLinearEquiv e y) (latticeGram G₀ c *ᵥ equivLinearEquiv e y) =
      dotProduct y (latticeGram G₁ c *ᵥ y) := by
  have hentry (v v' : V) : latticeGram G₀ c v v' = latticeGram G₁ c (e v) (e v') := by
    simp [latticeGram, Matrix.intCast_apply, e.map_adj_iff]
  simp only [dotProduct, Matrix.mulVec, equivLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, hentry]
  rw [← e.toEquiv.sum_comp]
  exact Finset.sum_congr rfl fun v _ =>
    congrArg _ (e.toEquiv.sum_comp fun w' => latticeGram G₁ c (e v) w' * y w')

/-- **Graph isomorphism via integer Gram-lattice isometry.** When `G₀` has maximum degree at most
`d`, `G₀` and `G₁` are isomorphic if and only if for `c ≥ 2 * d + 1` there is a `ℤ`-linear
isomorphism preserving the `latticeGram · c` quadratic form. -/
theorem nonempty_iso_iff_exists_gramIsometry {d : ℕ} {c : ℤ}
    (h₀ : ∀ v, G₀.degree v ≤ d) (hc : (2 * d + 1 : ℤ) ≤ c) :
    Nonempty (G₀ ≃g G₁) ↔
      ∃ T : (W → ℤ) ≃ₗ[ℤ] (V → ℤ),
        ∀ y : W → ℤ,
          dotProduct (T y) (latticeGram G₀ c *ᵥ T y) = dotProduct y (latticeGram G₁ c *ᵥ y) :=
  ⟨fun ⟨e⟩ => ⟨equivLinearEquiv e, equivLinearEquiv_isometry e c⟩,
   fun ⟨T, hT⟩ => latticeGram_iso_of_isometry h₀ hc T hT⟩

/-- **Graph isomorphism via unimodular Gram congruence.** When `G₀` has maximum degree at most `d`,
`G₀` and `G₁` are isomorphic if and only if `latticeGram G₁ c = Uᵀ * latticeGram G₀ c * U` for a
unimodular integer matrix `U : Matrix V W ℤ`. -/
theorem nonempty_iso_iff_exists_gramCongruence {d : ℕ} {c : ℤ}
    (h₀ : ∀ v, G₀.degree v ≤ d) (hc : (2 * d + 1 : ℤ) ≤ c) :
    Nonempty (G₀ ≃g G₁) ↔
      ∃ (U : Matrix V W ℤ) (Uinv : Matrix W V ℤ),
        U * Uinv = 1 ∧ Uinv * U = 1 ∧ Uᵀ * latticeGram G₀ c * U = latticeGram G₁ c := by
  constructor
  · rintro ⟨e⟩
    refine ⟨Matrix.of fun v w => if v = e.symm w then 1 else 0,
      Matrix.of fun w v => if w = e v then 1 else 0, ?_, ?_, ?_⟩
    · ext v₁ v₂
      rw [Matrix.mul_apply]
      simp [Matrix.one_apply]
    · ext w₁ w₂
      rw [Matrix.mul_apply]
      simp [Matrix.one_apply]
    · ext w₁ w₂
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      simp [latticeGram, Matrix.intCast_apply, e.symm.map_adj_iff]
  · rintro ⟨U, Uinv, hUU, hUU', hcong⟩
    refine (nonempty_iso_iff_exists_gramIsometry h₀ hc).2
      ⟨{ toFun := (U *ᵥ ·), invFun := (Uinv *ᵥ ·),
         map_add' := Matrix.mulVec_add U, map_smul' := Matrix.mulVec_smul U,
         left_inv := fun y => by simp [Matrix.mulVec_mulVec, hUU'],
         right_inv := fun x => by simp [Matrix.mulVec_mulVec, hUU] }, fun y => ?_⟩
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← hcong, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec y Uᵀ, Matrix.vecMul_transpose]

/-- Specialization of `nonempty_iso_iff_exists_gramIsometry` to `3`-regular `G₀` and `cfiGram`
(`7 I + A`). -/
theorem nonempty_iso_iff_exists_cfiGramIsometry (h₀ : G₀.IsRegularOfDegree 3) :
    Nonempty (G₀ ≃g G₁) ↔
      ∃ T : (W → ℤ) ≃ₗ[ℤ] (V → ℤ),
        ∀ y : W → ℤ, dotProduct (T y) (cfiGram G₀ *ᵥ T y) = dotProduct y (cfiGram G₁ *ᵥ y) :=
  nonempty_iso_iff_exists_gramIsometry (fun v => (h₀ v).le) (le_refl 7)

end Isometry

section BoundaryWitnesses

private def k33Graph : SimpleGraph (Fin 6) where
  Adj i j := i.val % 2 ≠ j.val % 2
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

private instance : DecidableRel k33Graph.Adj := fun i j =>
  decidable_of_iff (i.val % 2 ≠ j.val % 2) Iff.rfl

private def prism3Graph : SimpleGraph (Fin 6) where
  Adj i j :=
    (i.val / 3 = j.val / 3 ∧ i ≠ j) ∨ (i.val / 3 ≠ j.val / 3 ∧ i.val % 3 = j.val % 3)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ h => by rcases h with ⟨_, hne⟩ | ⟨hne, _⟩ <;> exact hne rfl⟩

private instance : DecidableRel prism3Graph.Adj := fun i j =>
  decidable_of_iff ((i.val / 3 = j.val / 3 ∧ i ≠ j) ∨
    (i.val / 3 ≠ j.val / 3 ∧ i.val % 3 = j.val % 3)) Iff.rfl

private theorem isRegular_of_filter_card {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (h : ∀ x : V, (Finset.univ.filter (G.Adj x)).card = d) : G.IsRegularOfDegree d := fun x => by
  rw [← G.card_neighborFinset_eq_degree, ← h x]
  exact congrArg Finset.card (Finset.ext fun _ => by simp)

private theorem k33Graph_regular : k33Graph.IsRegularOfDegree 3 :=
  isRegular_of_filter_card k33Graph (by decide)

private theorem prism3Graph_regular : prism3Graph.IsRegularOfDegree 3 :=
  isRegular_of_filter_card prism3Graph (by decide)

/-- The `3`-regular graphs `K_{3,3}` and `K_3 □ K_2` have non-isometric `7 I + A` lattices. -/
private example :
    ¬ ∃ T : (Fin 6 → ℤ) ≃ₗ[ℤ] (Fin 6 → ℤ),
      ∀ y : Fin 6 → ℤ, dotProduct (T y) (cfiGram k33Graph *ᵥ T y) =
        dotProduct y (cfiGram prism3Graph *ᵥ y) := by
  rw [← nonempty_iso_iff_exists_cfiGramIsometry k33Graph_regular]
  rintro ⟨e⟩
  have htri : prism3Graph.Adj 0 1 ∧ prism3Graph.Adj 0 2 ∧ prism3Graph.Adj 1 2 := by decide
  have h01 : k33Graph.Adj (e.symm 0) (e.symm 1) := e.symm.map_adj_iff.2 htri.1
  have h02 : k33Graph.Adj (e.symm 0) (e.symm 2) := e.symm.map_adj_iff.2 htri.2.1
  have h12 : k33Graph.Adj (e.symm 1) (e.symm 2) := e.symm.map_adj_iff.2 htri.2.2
  simp only [k33Graph] at h01 h02 h12
  omega

/-- Isomorphic relabelings of `prism3Graph` induce unimodular congruences of `cfiGram`. -/
private example :
    ∃ (U Uinv : Matrix (Fin 6) (Fin 6) ℤ),
      U * Uinv = 1 ∧ Uinv * U = 1 ∧
        Uᵀ * cfiGram prism3Graph * U =
          cfiGram (prism3Graph.map (Equiv.swap (0 : Fin 6) 1).toEmbedding) := by
  let e : prism3Graph ≃g prism3Graph.map (Equiv.swap (0 : Fin 6) 1).toEmbedding :=
    { toEquiv := Equiv.swap 0 1
      map_rel_iff' := by
        intro a b
        simp only [Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨_, x, y, hxy, hx, hy⟩
          have hx' : x = a := Equiv.injective (Equiv.swap (0 : Fin 6) 1) hx
          have hy' : y = b := Equiv.injective (Equiv.swap (0 : Fin 6) 1) hy
          exact hx' ▸ hy' ▸ hxy
        · intro hab
          exact ⟨(Equiv.swap (0 : Fin 6) 1).injective.ne (prism3Graph.ne_of_adj hab),
            a, b, hab, rfl, rfl⟩ }
  exact (nonempty_iso_iff_exists_gramCongruence (fun v => (prism3Graph_regular v).le)
    (le_refl 7)).1 ⟨e⟩

/-- At `c = d = 3`, `latticeGram k33Graph 3` fails positive definiteness (`-3 + 3 = 0`). -/
private example :
    ¬ ((latticeGram k33Graph 3).map Int.cast : Matrix (Fin 6) (Fin 6) ℝ).PosDef := by
  intro hpd
  let v : Fin 6 → ℝ := fun i => if i.val % 2 = 0 then 1 else -1
  have hv0 : v ≠ 0 := fun h => by simpa [v] using congrFun h 0
  have hpos : 0 < dotProduct v ((latticeGram k33Graph 3).map Int.cast *ᵥ v) := by
    simpa only [star_trivial] using hpd.dotProduct_mulVec_pos hv0
  have hzero : 2 * dotProduct v ((latticeGram k33Graph 3).map Int.cast *ᵥ v) = 0 := by
    rw [latticeGram_map_intCast, two_mul_dotProduct_gram_eq k33Graph ((3 : ℤ) : ℝ) v]
    have hd : ∀ u : Fin 6, 2 * ((3 : ℝ) - (k33Graph.degree u : ℝ)) * v u ^ 2 = 0 := fun u => by
      rw [k33Graph_regular u]
      norm_num
    have hadj : ∀ u w : Fin 6, (if k33Graph.Adj u w then (v u + v w) ^ 2 else 0) = 0 :=
      fun u w => by
      split_ifs with h
      · have : u.val % 2 ≠ w.val % 2 := h
        dsimp only [v]
        split_ifs <;> first | omega | norm_num
      · rfl
    simp [hd, hadj]
  linarith

end BoundaryWitnesses

end Cslib.ForMathlib.SimpleGraph
