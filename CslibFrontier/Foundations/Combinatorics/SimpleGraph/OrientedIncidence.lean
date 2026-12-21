/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/SimpleGraph/IncMatrix.lean`)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Laplacian
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
# The oriented incidence matrix of a simple graph

`Cslib.ForMathlib.SimpleGraph.orientedIncMatrix G` is the integer `V × G.edgeSet` matrix whose
column at an edge `e` has `1` in the row of one endpoint of `e`, `-1` in the row of the other, and
`0` elsewhere. The orientation of each edge is the arbitrary but fixed one given by the
representative `Quot.out e` of `e : Sym2 V`. No order on `V` is needed. Mathlib's
`SimpleGraph.incMatrix` is the unoriented incidence matrix.

The Gram matrix of this orientation is the Laplacian: `N * Nᵀ = G.lapMatrix ℤ`
(`Cslib.ForMathlib.SimpleGraph.orientedIncMatrix_mul_transpose`). Each column of `N` sums to zero,
and pairing a column with a vertex function `f` gives the difference of the values of `f` at the
two endpoints (`Cslib.ForMathlib.SimpleGraph.sum_mul_orientedIncMatrix`).

For edge weights `w : Sym2 V → R`, the weighted adjacency matrix
`Cslib.ForMathlib.SimpleGraph.weightedAdjMatrix G w` has entry `w s(u, v)` at adjacent `u`, `v`.
The weighted Gram identity
`N * diagonal w * Nᵀ = (Cslib.ForMathlib.SimpleGraph.weightedAdjMatrix G w).laplacian`
(`Cslib.ForMathlib.SimpleGraph.orientedIncMatrix_map_mul_diagonal_mul_transpose`) generalizes
`Cslib.ForMathlib.SimpleGraph.orientedIncMatrix_mul_transpose`, which is its case of all weights
`1`; here `Matrix.laplacian` is the diagonal matrix of row sums minus the matrix.

## Main definitions

* `Cslib.ForMathlib.SimpleGraph.orientedIncMatrix`: the oriented incidence matrix.
* `Cslib.ForMathlib.SimpleGraph.weightedAdjMatrix`: the weighted adjacency matrix.

## Main results

* `Cslib.ForMathlib.SimpleGraph.sum_mul_orientedIncMatrix`: a vertex function paired with a column
  is the difference of its values at the endpoints.
* `Cslib.ForMathlib.SimpleGraph.orientedIncMatrix_mul_self`,
  `Cslib.ForMathlib.SimpleGraph.orientedIncMatrix_mul_of_ne`: products of two entries in one column.
* `Cslib.ForMathlib.SimpleGraph.orientedIncMatrix_mul_transpose`: `N * Nᵀ = G.lapMatrix ℤ`.
* `Cslib.ForMathlib.SimpleGraph.weightedAdjMatrix_one`,
  `Cslib.ForMathlib.SimpleGraph.lapMatrix_eq_laplacian_adjMatrix`,
  `Cslib.ForMathlib.SimpleGraph.lapMatrix_eq_laplacian_weightedAdjMatrix`: the adjacency matrix is
  the weighted adjacency matrix with all weights `1`, and `G.lapMatrix R` is the Laplacian of
  either.
* `Cslib.ForMathlib.SimpleGraph.orientedIncMatrix_map_mul_diagonal_mul_transpose`: the weighted Gram
  identity `N * diagonal w * Nᵀ = (Cslib.ForMathlib.SimpleGraph.weightedAdjMatrix G w).laplacian`.
-/

public section

open Matrix

namespace Cslib.ForMathlib.SimpleGraph

open _root_.SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- The two endpoints `(Quot.out e).1` and `(Quot.out e).2` of an edge are distinct. -/
theorem out_fst_ne_out_snd_of_mem_edgeSet {e : Sym2 V} (he : e ∈ G.edgeSet) :
    e.out.1 ≠ e.out.2 :=
  fun h => G.not_isDiag_of_mem_edgeSet he
    (Sym2.mk_fst_out_snd_out e ▸ Sym2.mk_isDiag_iff.mpr h)

/-- The **weighted adjacency matrix** of `G` for edge weights `w : Sym2 V → R`: the entry `(u, v)`
is `w s(u, v)` if `u` and `v` are adjacent and `0` otherwise. Only the values of `w` on the edges
of `G` matter. -/
def weightedAdjMatrix {R : Type*} [Zero R] [DecidableRel G.Adj] (w : Sym2 V → R) :
    Matrix V V R :=
  Matrix.of fun u v => if G.Adj u v then w s(u, v) else 0

/-- The entries of the weighted adjacency matrix. -/
@[simp]
theorem weightedAdjMatrix_apply {R : Type*} [Zero R] [DecidableRel G.Adj] (w : Sym2 V → R)
    (u v : V) : weightedAdjMatrix G w u v = if G.Adj u v then w s(u, v) else 0 := by
  rw [weightedAdjMatrix, Matrix.of_apply]

variable [DecidableEq V]

/-- The **oriented incidence matrix** of `G`: the column of an edge `e` is `1` at the endpoint
`(Quot.out e).1`, `-1` at the endpoint `(Quot.out e).2`, and `0` elsewhere. -/
noncomputable def orientedIncMatrix : Matrix V G.edgeSet ℤ := Matrix.of fun v e =>
  (if v = (e : Sym2 V).out.1 then 1 else 0) - (if v = (e : Sym2 V).out.2 then 1 else 0)

variable {G}

/-- The entries of the oriented incidence matrix. -/
theorem orientedIncMatrix_apply (v : V) (e : G.edgeSet) : orientedIncMatrix G v e =
    (if v = (e : Sym2 V).out.1 then 1 else 0) - (if v = (e : Sym2 V).out.2 then 1 else 0) := by
  rw [orientedIncMatrix, Matrix.of_apply]

/-- Pairing a vertex function with a column of the oriented incidence matrix gives the difference
of its values at the two endpoints. In particular every column sums to zero. -/
theorem sum_mul_orientedIncMatrix [Fintype V] (f : V → ℤ) (e : G.edgeSet) :
    ∑ v, f v * orientedIncMatrix G v e = f (e : Sym2 V).out.1 - f (e : Sym2 V).out.2 := by
  simp [orientedIncMatrix_apply, mul_sub, Finset.sum_sub_distrib]

/-- The square of an entry of the oriented incidence matrix is `1` at the endpoints of the edge
and `0` elsewhere. -/
theorem orientedIncMatrix_mul_self (u : V) (e : G.edgeSet) :
    orientedIncMatrix G u e * orientedIncMatrix G u e = if u ∈ (e : Sym2 V) then 1 else 0 := by
  have hne := out_fst_ne_out_snd_of_mem_edgeSet G e.property
  have hmem : u ∈ (e : Sym2 V) ↔ u = (e : Sym2 V).out.1 ∨ u = (e : Sym2 V).out.2 := by
    conv_lhs => rw [← Sym2.mk_fst_out_snd_out (e : Sym2 V)]
    exact Sym2.mem_iff
  simp only [orientedIncMatrix_apply, hmem]
  rcases eq_or_ne u (e : Sym2 V).out.1 with h1 | h1 <;>
    rcases eq_or_ne u (e : Sym2 V).out.2 with h2 | h2 <;> simp_all [Ne.symm]

/-- An entry of the oriented incidence matrix vanishes off the endpoints of its edge. -/
theorem orientedIncMatrix_eq_zero_of_notMem {u : V} {e : G.edgeSet} (hu : u ∉ (e : Sym2 V)) :
    orientedIncMatrix G u e = 0 :=
  mul_self_eq_zero.mp (by simpa [hu] using orientedIncMatrix_mul_self u e)

/-- For distinct vertices `u` and `w`, the product of their entries in the column of `e` is `-1`
when `e` joins them and `0` otherwise. -/
theorem orientedIncMatrix_mul_of_ne {u w : V} (huw : u ≠ w) (e : G.edgeSet) :
    orientedIncMatrix G u e * orientedIncMatrix G w e =
      if (e : Sym2 V) = s(u, w) then -1 else 0 := by
  have hne := out_fst_ne_out_snd_of_mem_edgeSet G e.property
  have he : (e : Sym2 V) = s((e : Sym2 V).out.1, (e : Sym2 V).out.2) :=
    (Sym2.mk_fst_out_snd_out _).symm
  set a := (e : Sym2 V).out.1
  set b := (e : Sym2 V).out.2
  simp only [he, Sym2.eq_iff]
  by_cases h1 : u = a <;> by_cases h2 : u = b <;> by_cases h3 : w = a <;>
    by_cases h4 : w = b <;> simp_all [orientedIncMatrix_apply] <;> grind

variable [Fintype V] [DecidableRel G.Adj]

private theorem weighted_gram {R : Type*} [CommRing R] (w : Sym2 V → R) :
    (orientedIncMatrix G).map (Int.cast : ℤ → R) * diagonal (fun e : G.edgeSet => w e) *
      ((orientedIncMatrix G).map (Int.cast : ℤ → R))ᵀ = (weightedAdjMatrix G w).laplacian := by
  ext u v
  rw [laplacian_apply, Matrix.mul_apply]
  simp only [mul_diagonal, map_apply, transpose_apply, weightedAdjMatrix_apply]
  by_cases huv : u = v
  · subst huv
    have hsq (e : G.edgeSet) : (orientedIncMatrix G u e : R) * w e *
        (orientedIncMatrix G u e : R) = if u ∈ (e : Sym2 V) then w e else 0 := by
      rw [mul_right_comm, ← Int.cast_mul, orientedIncMatrix_mul_self]
      split_ifs <;> simp
    simp only [↓reduceIte, G.loopless.irrefl, sub_zero, hsq, ← Finset.sum_filter]
    refine Finset.sum_bij (fun e he => Sym2.Mem.other (Finset.mem_filter.1 he).2)
      (fun _ _ => by simp [← mem_edgeSet])
      (fun _ he₁ _ he₂ h => Subtype.ext <| by
        rw [← Sym2.other_spec (Finset.mem_filter.1 he₁).2,
          ← Sym2.other_spec (Finset.mem_filter.1 he₂).2, h])
      (fun x hx => ⟨⟨s(u, x), (Finset.mem_filter.1 hx).2⟩, by simp,
        Sym2.congr_right.1 (Sym2.other_spec _)⟩)
      fun _ _ => by rw [Sym2.other_spec]
  · have hoff (e : G.edgeSet) : (orientedIncMatrix G u e : R) * w e *
        (orientedIncMatrix G v e : R) = if (e : Sym2 V) = s(u, v) then -w e else 0 := by
      rw [mul_right_comm, ← Int.cast_mul, orientedIncMatrix_mul_of_ne huv]
      split_ifs <;> simp
    simp only [hoff, huv, ↓reduceIte, zero_sub]
    by_cases hadj : G.Adj u v
    · have hsub : ∀ e : G.edgeSet, (e : Sym2 V) = s(u, v) ↔ e = ⟨s(u, v), hadj⟩ :=
        fun _ => ⟨fun h => Subtype.ext h, fun h => h ▸ rfl⟩
      simp [hsub, hadj]
    · have hne : ∀ e : G.edgeSet, (e : Sym2 V) ≠ s(u, v) :=
        fun e h => hadj (h ▸ e.property : s(u, v) ∈ G.edgeSet)
      simp [hadj, hne]

/-- **The Laplacian is the Gram matrix of the oriented incidence matrix**:
`N * Nᵀ = G.lapMatrix ℤ`, for the orientation of `Cslib.ForMathlib.SimpleGraph.orientedIncMatrix`.
-/
theorem orientedIncMatrix_mul_transpose :
    orientedIncMatrix G * (orientedIncMatrix G)ᵀ = G.lapMatrix ℤ := by
  have h := weighted_gram (G := G) fun _ => (1 : ℤ)
  have hmap : (orientedIncMatrix G).map (Int.cast : ℤ → ℤ) = orientedIncMatrix G := by
    ext
    simp
  rw [hmap, diagonal_one, Matrix.mul_one] at h
  refine h.trans (Matrix.ext fun u v => ?_)
  simp [laplacian_apply, lapMatrix, degMatrix, weightedAdjMatrix_apply, diagonal_apply,
    Finset.sum_boole, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]

omit [Fintype V] [DecidableEq V] in
/-- The adjacency matrix of `G` is its weighted adjacency matrix with all weights `1`. -/
theorem weightedAdjMatrix_one (R : Type*) [Zero R] [One R] :
    weightedAdjMatrix G (fun _ => (1 : R)) = G.adjMatrix R := by
  ext u v
  rw [weightedAdjMatrix_apply, adjMatrix_apply]

/-- The Laplacian of `G` is the Laplacian (`Matrix.laplacian`) of its adjacency matrix. -/
theorem lapMatrix_eq_laplacian_adjMatrix (R : Type*) [AddCommGroupWithOne R] :
    G.lapMatrix R = (G.adjMatrix R).laplacian := by
  ext u v
  rw [laplacian_apply]
  simp only [lapMatrix, degMatrix, adjMatrix_apply, Matrix.sub_apply, diagonal_apply,
    Finset.sum_boole, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]

/-- The Laplacian of `G` is the Laplacian (`Matrix.laplacian`) of its weighted adjacency matrix
with all weights `1`. -/
theorem lapMatrix_eq_laplacian_weightedAdjMatrix (R : Type*) [AddCommGroupWithOne R] :
    G.lapMatrix R = (weightedAdjMatrix G fun _ => (1 : R)).laplacian := by
  rw [weightedAdjMatrix_one, lapMatrix_eq_laplacian_adjMatrix]

/-- **The weighted Laplacian is a weighted Gram matrix of the oriented incidence matrix**:
`N * diagonal w * Nᵀ` is the Laplacian of the weighted adjacency matrix
`Cslib.ForMathlib.SimpleGraph.weightedAdjMatrix G w`, where `N` is
`Cslib.ForMathlib.SimpleGraph.orientedIncMatrix G` cast to `R`. -/
theorem orientedIncMatrix_map_mul_diagonal_mul_transpose {R : Type*} [CommRing R]
    (w : Sym2 V → R) :
    (orientedIncMatrix G).map (Int.cast : ℤ → R) * diagonal (fun e : G.edgeSet => w e) *
      ((orientedIncMatrix G).map (Int.cast : ℤ → R))ᵀ = (weightedAdjMatrix G w).laplacian :=
  weighted_gram w

end Cslib.ForMathlib.SimpleGraph
