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

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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
  simp only [latticeGram, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
    G.transpose_adjMatrix]

/-- `latticeGram G c` is a symmetric matrix. -/
theorem isSymm_latticeGram (c : ℤ) : (latticeGram G c).IsSymm :=
  latticeGram_transpose G c

/-- The diagonal entries of `latticeGram G c` equal `c`. -/
@[simp] theorem latticeGram_apply_self (c : ℤ) (v : V) : latticeGram G c v v = c := by
  simp only [latticeGram, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one, G.adjMatrix_apply, G.loopless.irrefl v, ↓reduceIte, add_zero]

/-- Off-diagonal entries of `latticeGram G c` are `1` on edges and `0` on non-edges. -/
@[simp] theorem latticeGram_apply_ne (c : ℤ) {u v : V} (h : u ≠ v) :
    latticeGram G c u v = if G.Adj u v then 1 else 0 := by
  simp only [latticeGram, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne h, smul_eq_mul,
    mul_zero, zero_add, G.adjMatrix_apply]

end MatrixDef

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Evaluating the `latticeGram G c` bilinear form on standard basis vectors extracts the
`(u, v)` entry. -/
theorem dotProduct_single_latticeGram_single (c : ℤ) (u v : V) :
    dotProduct (Pi.single u (1 : ℤ)) (latticeGram G c *ᵥ Pi.single v 1) = latticeGram G c u v := by
  rw [Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply]

omit [DecidableEq V] in
private theorem sum_ite_adj_mul_left {R : Type*} [CommRing R] (f : V → R) :
    ∑ u : V, ∑ v : V, (if G.Adj u v then f u else 0) = ∑ u : V, (G.degree u : R) * f u := by
  refine Finset.sum_congr rfl fun u _ => ?_
  have hset : Finset.univ.filter (G.Adj u) = G.neighborFinset u := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, G.mem_neighborFinset]
  rw [← G.card_neighborFinset_eq_degree, ← hset, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul]

omit [DecidableEq V] in
private theorem sum_ite_adj_mul_right {R : Type*} [CommRing R] (f : V → R) :
    ∑ u : V, ∑ v : V, (if G.Adj u v then f v else 0) = ∑ v : V, (G.degree v : R) * f v := by
  rw [Finset.sum_comm]
  refine Eq.trans ?_ (sum_ite_adj_mul_left G f)
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  simp only [G.adj_comm]

/-- Edgewise sum-of-squares decomposition for `(c • 1 + G.adjMatrix R)` over any commutative
ring `R`. -/
theorem two_mul_dotProduct_gram_eq {R : Type*} [CommRing R] (c : R) (y : V → R) :
    2 * dotProduct y ((c • (1 : Matrix V V R) + G.adjMatrix R) *ᵥ y) =
      ∑ v : V, 2 * (c - G.degree v) * y v ^ 2 +
        ∑ u : V, ∑ v : V, if G.Adj u v then (y u + y v) ^ 2 else 0 := by
  have h1 := sum_ite_adj_mul_left G (fun u => y u ^ 2)
  have h2 := sum_ite_adj_mul_right G (fun v => y v ^ 2)
  have h3 : ∑ u : V, ∑ v : V, (if G.Adj u v then 2 * (y u * y v) else (0 : R)) =
      2 * dotProduct y (G.adjMatrix R *ᵥ y) := by
    simp only [dotProduct, Matrix.mulVec, adjMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  have hsq : ∑ u : V, ∑ v : V, (if G.Adj u v then (y u + y v) ^ 2 else (0 : R)) =
      ∑ v : V, 2 * (G.degree v : R) * y v ^ 2 + 2 * dotProduct y (G.adjMatrix R *ᵥ y) := by
    have hexp : ∀ u v : V, (if G.Adj u v then (y u + y v) ^ 2 else (0 : R)) =
        (if G.Adj u v then y u ^ 2 else 0) +
          ((if G.Adj u v then 2 * (y u * y v) else 0) + (if G.Adj u v then y v ^ 2 else 0)) := by
      intro u v
      split_ifs <;> ring
    simp_rw [hexp, Finset.sum_add_distrib, h1, h2, h3]
    have hsum : (∑ u : V, (G.degree u : R) * y u ^ 2) +
        (2 * dotProduct y (G.adjMatrix R *ᵥ y) + ∑ v : V, (G.degree v : R) * y v ^ 2) =
        ∑ v : V, ((G.degree v : R) * y v ^ 2 + (G.degree v : R) * y v ^ 2) +
          2 * dotProduct y (G.adjMatrix R *ᵥ y) := by
      rw [Finset.sum_add_distrib]
      ring
    rw [hsum]
    congr 1
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hsq]
  have hdiag : dotProduct y ((c • (1 : Matrix V V R) + G.adjMatrix R) *ᵥ y) =
      ∑ v : V, c * y v ^ 2 + dotProduct y (G.adjMatrix R *ᵥ y) := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, dotProduct, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hdiag, mul_add, Finset.mul_sum]
  have hlhs : ∑ v : V, 2 * (c * y v ^ 2) =
      (∑ v : V, 2 * (c - G.degree v) * y v ^ 2) + ∑ v : V, 2 * (G.degree v : R) * y v ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hlhs]
  ring

end Algebraic

section Bounds

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem two_mul_rayleigh_le {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d) (c : R) (y : V → R) :
    2 * ((c - d) * dotProduct y y) ≤
      2 * dotProduct y ((c • (1 : Matrix V V R) + G.adjMatrix R) *ᵥ y) := by
  rw [two_mul_dotProduct_gram_eq G c y]
  have hsum_nn : 0 ≤ ∑ u : V, ∑ v : V, (if G.Adj u v then (y u + y v) ^ 2 else (0 : R)) :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
      split_ifs
      · exact sq_nonneg _
      · exact le_rfl
  have hdiag : 2 * ((c - d) * dotProduct y y) ≤ ∑ v : V, 2 * (c - G.degree v) * y v ^ 2 := by
    rw [dotProduct, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have hdv : (G.degree v : R) ≤ (d : R) := Nat.cast_le.mpr (hdeg v)
    have hcoeff : 2 * (c - d) ≤ 2 * (c - G.degree v) := by linarith
    have hsq : 0 ≤ y v ^ 2 := sq_nonneg (y v)
    have hmul : 2 * (c - d) * y v ^ 2 ≤ 2 * (c - G.degree v) * y v ^ 2 :=
      mul_le_mul_of_nonneg_right hcoeff hsq
    have heq : 2 * ((c - d) * (y v * y v)) = 2 * (c - d) * y v ^ 2 := by ring
    linarith [heq, hmul]
  linarith [hsum_nn, hdiag]

/-- Integer Rayleigh lower bound for `latticeGram G c`. -/
theorem mul_dotProduct_self_le_latticeGram_int {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d)
    (c : ℤ) (y : V → ℤ) :
    (c - d) * dotProduct y y ≤ dotProduct y (latticeGram G c *ᵥ y) := by
  have h2 := two_mul_rayleigh_le (G := G) hdeg c y
  change 2 * ((c - d) * dotProduct y y) ≤ 2 * dotProduct y (latticeGram G c *ᵥ y) at h2
  linarith

/-- Real Rayleigh lower bound `(c - d) * ‖x‖² ≤ xᵀ (latticeGram G c) x`. -/
theorem mul_dotProduct_self_le_latticeGram_real {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d)
    (c : ℤ) (x : V → ℝ) :
    ((c - d : ℤ) : ℝ) * dotProduct x x ≤ dotProduct x ((latticeGram G c).map Int.cast *ᵥ x) := by
  have h2 := two_mul_rayleigh_le (G := G) hdeg (c : ℝ) x
  have hmat : ((c : ℝ) • (1 : Matrix V V ℝ) + G.adjMatrix ℝ) = (latticeGram G c).map Int.cast := by
    ext u v
    simp only [latticeGram, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      G.adjMatrix_apply, smul_eq_mul]
    split_ifs <;> simp only [Int.cast_add, Int.cast_one, Int.cast_zero, mul_one, mul_zero,
      add_zero]
  rw [hmat] at h2
  have hcast : ((c - d : ℤ) : ℝ) = (c : ℝ) - (d : ℝ) := by push_cast; ring
  rw [hcast]
  linarith

/-- Whenever `d < c`, the real Gram matrix `(latticeGram G c).map Int.cast` is positive definite. -/
theorem posDef_latticeGram {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d) {c : ℤ} (hc : (d : ℤ) < c) :
    ((latticeGram G c).map Int.cast : Matrix V V ℝ).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.2 ⟨?_, fun x hx => ?_⟩
  · ext u v
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.map_apply]
    exact congrArg (Int.cast : ℤ → ℝ) ((isSymm_latticeGram G c).apply u v)
  · have hpos : 0 < dotProduct x x := by
      rw [dotProduct]
      obtain ⟨v, hv⟩ := Function.ne_iff.mp hx
      exact Finset.sum_pos' (fun w _ => mul_self_nonneg (x w))
        ⟨v, Finset.mem_univ v, mul_self_pos.mpr hv⟩
    have hcoeff : (0 : ℝ) < ((c - d : ℤ) : ℝ) := Int.cast_pos.mpr (sub_pos.mpr hc)
    have hray := mul_dotProduct_self_le_latticeGram_real (G := G) hdeg c x
    simpa only [star_trivial] using lt_of_lt_of_le (mul_pos hcoeff hpos) hray

private theorem dotProduct_self_eq_one_int {y : V → ℤ} (hy : dotProduct y y = 1) :
    ∃ v : V, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ y = s • Pi.single v 1 := by
  have hnn : ∀ w : V, 0 ≤ y w * y w := fun w => mul_self_nonneg (y w)
  have hex : ∃ v ∈ (Finset.univ : Finset V), 0 < y v * y v := by
    by_contra hnone
    push Not at hnone
    have hzero : dotProduct y y = 0 :=
      Finset.sum_eq_zero fun v hv => le_antisymm (hnone v hv) (hnn v)
    linarith
  obtain ⟨v, _, hvpos⟩ := hex
  have hrest : ∀ w ≠ v, y w = 0 := by
    intro w hw
    have hsum_ge : y v * y v + y w * y w ≤ dotProduct y y := by
      have h2 := Finset.add_sum_erase (Finset.univ : Finset V) (fun u => y u * y u)
        (Finset.mem_univ v)
      have hwmem : w ∈ Finset.univ.erase v := Finset.mem_erase.2 ⟨hw, Finset.mem_univ w⟩
      have h3 := Finset.add_sum_erase (Finset.univ.erase v) (fun u => y u * y u) hwmem
      have htail : 0 ≤ ∑ u ∈ (Finset.univ.erase v).erase w, y u * y u :=
        Finset.sum_nonneg fun u _ => hnn u
      rw [dotProduct]
      linarith
    have hwnn := hnn w
    have hww0 : y w * y w = 0 := by omega
    exact mul_self_eq_zero.mp hww0
  have hvv : y v * y v = 1 := by
    have h2 := Finset.add_sum_erase (Finset.univ : Finset V) (fun u => y u * y u)
      (Finset.mem_univ v)
    have hzero : ∑ u ∈ Finset.univ.erase v, y u * y u = 0 :=
      Finset.sum_eq_zero fun u hu => by rw [hrest u (Finset.ne_of_mem_erase hu), mul_zero]
    rw [dotProduct] at hy
    linarith
  have hs : y v = 1 ∨ y v = -1 := by
    have : (y v - 1) * (y v + 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h <;> omega
  refine ⟨v, y v, hs, ?_⟩
  ext w
  by_cases hwv : w = v
  · subst hwv
    simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  · simp only [hrest w hwv, Pi.smul_apply, Pi.single_eq_of_ne hwv, smul_eq_mul, mul_zero]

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
    have hnorm_ne : dotProduct y y ≠ 0 := by
      intro h0
      have hy0 : ∀ v, y v = 0 := fun v =>
        mul_self_eq_zero.mp (le_antisymm
          (le_trans (Finset.single_le_sum (fun u _ => mul_self_nonneg (y u)) (Finset.mem_univ v))
            h0.le) (mul_self_nonneg (y v)))
      have hyvec : y = 0 := funext hy0
      rw [hyvec, zero_dotProduct] at hy
      omega
    exact dotProduct_self_eq_one_int (by omega)
  · rintro ⟨v, s, hs, rfl⟩
    have hquad : dotProduct (s • Pi.single v (1 : ℤ)) (latticeGram G c *ᵥ (s • Pi.single v 1)) =
        s * s * dotProduct (Pi.single v (1 : ℤ)) (latticeGram G c *ᵥ Pi.single v 1) := by
      simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, mul_assoc]
    rw [hquad, dotProduct_single_latticeGram_single, latticeGram_apply_self]
    have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [hss, one_mul]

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
  have hdiff : T (ε j₂ • Pi.single j₁ (1 : ℤ) - ε j₁ • Pi.single j₂ 1) = 0 := by
    rw [map_sub, map_smul, map_smul, hTe j₁, hTe j₂, hσ]
    simp only [smul_smul, mul_comm (ε j₂) (ε j₁), sub_self]
  have harg0 := T.injective (hdiff.trans (map_zero T).symm)
  have hcoord := congrFun harg0 j₁
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne,
    smul_eq_mul, mul_one, mul_zero, sub_zero, Pi.zero_apply] at hcoord
  rcases hε j₂ with h1 | h1 <;> omega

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
  · subst hj
    simp only [G₀.loopless.irrefl, G₁.loopless.irrefl]
  · have hpair := hT (Pi.single j₁ 1 + Pi.single j₂ 1)
    have hsq : ∀ j : W, ε j * ε j = 1 := fun j => by rcases hε j with h | h <;> simp [h]
    rw [map_add, hTe j₁, hTe j₂, dotProduct_add_mulVec_add (isSymm_latticeGram G₀ c),
      dotProduct_add_mulVec_add (isSymm_latticeGram G₁ c)] at hpair
    simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      dotProduct_single_latticeGram_single, latticeGram_apply_self,
      latticeGram_apply_ne G₀ c (hσ.ne hj), latticeGram_apply_ne G₁ c hj] at hpair
    have hdiag₁ : ε j₁ * (ε j₁ * c) = c := by rw [← mul_assoc, hsq j₁, one_mul]
    have hdiag₂ : ε j₂ * (ε j₂ * c) = c := by rw [← mul_assoc, hsq j₂, one_mul]
    rw [hdiag₁, hdiag₂] at hpair
    rcases hε j₁ with h1 | h1 <;> rcases hε j₂ with h2 | h2 <;>
      by_cases hg0 : G₀.Adj (σ j₁) (σ j₂) <;> by_cases hg1 : G₁.Adj j₁ j₂ <;>
      simp only [h1, h2, hg0, hg1, ↓reduceIte, iff_true, iff_false] at hpair ⊢ <;> omega

private theorem latticeGram_iso_of_isometry {d : ℕ} {c : ℤ}
    (h₀ : ∀ v, G₀.degree v ≤ d) (hc : (2 * d + 1 : ℤ) ≤ c)
    (T : (W → ℤ) ≃ₗ[ℤ] (V → ℤ))
    (hT : ∀ y : W → ℤ,
      dotProduct (T y) (latticeGram G₀ c *ᵥ T y) = dotProduct y (latticeGram G₁ c *ᵥ y)) :
    Nonempty (G₀ ≃g G₁) := by
  have hmin : ∀ j : W, ∃ v : V, ∃ s : ℤ,
      (s = 1 ∨ s = -1) ∧ T (Pi.single j 1) = s • Pi.single v 1 := fun j =>
    (dotProduct_latticeGram_eq_iff h₀ hc (T (Pi.single j 1))).1 <| by
      rw [hT (Pi.single j 1), dotProduct_single_latticeGram_single, latticeGram_apply_self]
  choose σ ε hε hTe using hmin
  have hσ_inj := sigma_inj_of_isometry hε hTe
  have hσ_surj : Function.Surjective σ := by
    intro v
    obtain ⟨y, hy⟩ := T.surjective (Pi.single v 1)
    by_contra hnot
    have hzero : (T y) v = 0 := by
      conv_lhs => rw [pi_eq_sum_univ' y, map_sum]
      simp only [Finset.sum_apply, map_smul, hTe, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_eq_zero fun j _ => by
        rw [Pi.single_eq_of_ne (fun h => hnot ⟨j, h.symm⟩), mul_zero, mul_zero]
    have hv := congrFun hy v
    simp only [hzero, Pi.single_eq_same] at hv
    omega
  let e : V ≃ W := (Equiv.ofBijective σ ⟨hσ_inj, hσ_surj⟩).symm
  refine ⟨⟨e, fun {u v} => ?_⟩⟩
  have h := (sigma_adj_iff_of_isometry hT hσ_inj hε hTe (e u) (e v)).symm
  have hs : ∀ x : V, σ (e x) = x := fun x => e.symm_apply_apply x
  rwa [hs u, hs v] at h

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
  simp only [dotProduct, Matrix.mulVec, equivLinearEquiv, LinearEquiv.coe_mk]
  calc
    ∑ v : V, y (e v) * ∑ v' : V, latticeGram G₀ c v v' * y (e v')
        = ∑ v : V, ∑ v' : V, y (e v) * (latticeGram G₀ c v v' * y (e v')) := by
          simp only [Finset.mul_sum]
    _ = ∑ v : V, ∑ v' : V, y (e v) * (latticeGram G₁ c (e v) (e v') * y (e v')) := by
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ => ?_
          congr 2
          simp only [latticeGram, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
            smul_eq_mul, G₀.adjMatrix_apply, G₁.adjMatrix_apply, e.apply_eq_iff_eq,
            e.map_adj_iff]
    _ = ∑ w : W, ∑ v' : V, y w * (latticeGram G₁ c w (e v') * y (e v')) :=
          e.toEquiv.sum_comp (fun w => ∑ v' : V, y w * (latticeGram G₁ c w (e v') * y (e v')))
    _ = ∑ w : W, ∑ w' : W, y w * (latticeGram G₁ c w w' * y w') := by
          refine Finset.sum_congr rfl fun w _ =>
            e.toEquiv.sum_comp (fun w' => y w * (latticeGram G₁ c w w' * y w'))
    _ = ∑ w : W, y w * ∑ w' : W, latticeGram G₁ c w w' * y w' := by
          simp only [← Finset.mul_sum]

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
    let U : Matrix V W ℤ := fun v w => if e v = w then 1 else 0
    let Uinv : Matrix W V ℤ := fun w v => if e.symm w = v then 1 else 0
    refine ⟨U, Uinv, ?_, ?_, ?_⟩
    · ext v₁ v₂
      rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (e v₁)]
      · simp only [U, Uinv, ↓reduceIte, one_mul, e.symm_apply_apply, eq_comm]
      · intro w _ hne
        simp only [U, hne.symm, ↓reduceIte, zero_mul]
      · simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff]
    · ext w₁ w₂
      rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (e.symm w₁)]
      · simp only [U, Uinv, ↓reduceIte, one_mul, e.apply_symm_apply]
      · intro v _ hne
        simp only [Uinv, hne.symm, ↓reduceIte, zero_mul]
      · simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff]
    · ext w₁ w₂
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.sum_eq_single (e.symm w₂)]
      · rw [Finset.sum_eq_single (e.symm w₁)]
        · simp only [U, e.apply_symm_apply, ↓reduceIte, one_mul, mul_one, latticeGram,
            Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
            G₀.adjMatrix_apply, G₁.adjMatrix_apply, e.symm.injective.eq_iff, e.symm.map_adj_iff]
        · intro v _ hne
          have hv : e v ≠ w₁ := fun h => hne (by rw [← h, e.symm_apply_apply])
          simp only [U, hv, ↓reduceIte, zero_mul]
        · simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff]
      · intro v' _ hne
        have hv' : e v' ≠ w₂ := fun h => hne (by rw [← h, e.symm_apply_apply])
        simp only [U, hv', ↓reduceIte, mul_zero]
      · simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff]
  · rintro ⟨U, Uinv, hUU, hUU', hcong⟩
    let T : (W → ℤ) ≃ₗ[ℤ] (V → ℤ) :=
      { toFun := fun y => U *ᵥ y
        invFun := fun x => Uinv *ᵥ x
        map_add' := Matrix.mulVec_add U
        map_smul' := Matrix.mulVec_smul U
        left_inv := fun y => by
          dsimp only
          rw [Matrix.mulVec_mulVec, hUU', Matrix.one_mulVec]
        right_inv := fun x => by
          dsimp only
          rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec] }
    refine (nonempty_iso_iff_exists_gramIsometry h₀ hc).2 ⟨T, fun y => ?_⟩
    have hTy : T y = U *ᵥ y := rfl
    calc
      dotProduct (T y) (latticeGram G₀ c *ᵥ T y)
          = dotProduct (y ᵥ* Uᵀ) (latticeGram G₀ c *ᵥ (U *ᵥ y)) := by
            rw [hTy, Matrix.vecMul_transpose]
      _ = (y ᵥ* Uᵀ) ᵥ* latticeGram G₀ c ⬝ᵥ (U *ᵥ y) := by
            rw [Matrix.dotProduct_mulVec]
      _ = y ᵥ* (Uᵀ * latticeGram G₀ c) ⬝ᵥ (U *ᵥ y) := by
            rw [Matrix.vecMul_vecMul]
      _ = dotProduct y ((Uᵀ * latticeGram G₀ c * U) *ᵥ y) := by
            rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = dotProduct y (latticeGram G₁ c *ᵥ y) := by
            rw [hcong]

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
  rw [← G.card_neighborFinset_eq_degree]
  convert h x using 2
  ext y
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]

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
  have hv0 : v ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp only [v, Fin.val_zero, Nat.zero_mod, ↓reduceIte, Pi.zero_apply] at h0
    norm_num at h0
  have hpos : 0 < dotProduct v ((latticeGram k33Graph 3).map Int.cast *ᵥ v) := by
    simpa only [star_trivial] using hpd.dotProduct_mulVec_pos hv0
  have hmap : ((latticeGram k33Graph 3).map Int.cast : Matrix (Fin 6) (Fin 6) ℝ) =
      (3 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) + k33Graph.adjMatrix ℝ := by
    ext i j
    simp only [latticeGram, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      SimpleGraph.adjMatrix_apply, smul_eq_mul]
    split_ifs <;> norm_num
  have hzero : 2 * dotProduct v ((latticeGram k33Graph 3).map Int.cast *ᵥ v) = 0 := by
    rw [hmap, two_mul_dotProduct_gram_eq k33Graph (3 : ℝ) v]
    have hd : ∀ u : Fin 6, 2 * ((3 : ℝ) - (k33Graph.degree u : ℝ)) * v u ^ 2 = 0 := fun u => by
      rw [k33Graph_regular u]
      norm_num
    have hadj : ∀ u w : Fin 6,
        (if k33Graph.Adj u w then (v u + v w) ^ 2 else 0) = 0 := fun u w => by
      split_ifs with h
      · have hu : u.val % 2 = 0 ∨ u.val % 2 = 1 := by omega
        have hw : w.val % 2 = 0 ∨ w.val % 2 = 1 := by omega
        have hne : u.val % 2 ≠ w.val % 2 := h
        rcases hu with hu | hu <;> rcases hw with hw | hw
        · exact absurd (hu ▸ hw ▸ rfl) hne
        · simp only [v, hu, hw, Nat.one_ne_zero, ↓reduceIte]; norm_num
        · simp only [v, hu, hw, Nat.one_ne_zero, ↓reduceIte]; norm_num
        · exact absurd (hu ▸ hw ▸ rfl) hne
      · rfl
    simp only [hd, hadj, Finset.sum_const_zero, add_zero]
  linarith

end BoundaryWitnesses

end Cslib.ForMathlib.SimpleGraph
