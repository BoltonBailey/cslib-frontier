/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Lifting.Multilinear
public import CslibFrontier.Computability.Communication.Protocol
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Computability.Communication.Lifting.DegreeDuality
import CslibFrontier.Computability.Communication.Lifting.ProtocolRank
import CslibFrontier.Computability.Communication.Lifting.RankGap

/-!
# Constant-size index lifting over every field

A search relation on Boolean strings specifies the valid answers for each input.
For every coordinate, Alice supplies an index in a sixteen-element alphabet and
Bob supplies an arbitrary Boolean table. Reading each table at its index gives
the input to the search relation. For a promise problem one can declare every
answer valid outside the promise.

## Main results

* `Cslib.Communication.Lifting.rank_sum_ge_of_no_partition` lower-bounds the
  total rank of any algebraic tiling in terms of the least multilinear degree
  of a partition of unity supported on the answer sets.
* `Cslib.Communication.Lifting.exists_partition_of_index_protocol` converts a
  deterministic protocol into such a partition of degree at most four times
  its depth plus eleven.

These are original bounds. No bound on the number of coordinates, number of
valid answers per input or magnitudes of coefficients is needed.
-/

public section

namespace Cslib.Communication.Lifting

variable {ι I : Type*} [Fintype ι] [Fintype I]

/-- A degree lower bound `d` for the Boolean relation forces an exponential
total rank for tilings of its lift by the sixteen-letter index gadget. Tiles
may overlap, have arbitrary field entries, and repeat answer labels. -/
theorem rank_sum_ge_of_no_partition {F J : Type*} [Field F] [Fintype J]
    (r : (ι → Bool) → I → Prop) {d : ℕ}
    (h : ¬ ∃ e : I → Finset ι → F, (∀ i S, d ≤ S.card → e i S = 0) ∧
      (∀ z i, ¬ r z i → evalMultilinear (e i) z = 0) ∧
      ∀ z, (∑ i, evalMultilinear (e i) z) = 1)
    (T : J → Matrix (ι → Fin 16) (ι → Fin 16 → Bool) F) (label : J → I)
    (hv : ∀ j x y, T j x y ≠ 0 → r (fun a => y a (x a)) (label j))
    (hs : ∑ j, T j = Matrix.of fun _ _ => (1 : F)) :
    2 ^ (d / 4) ≤ 6 * ∑ j, (T j).rank := by
  obtain ⟨c, e, hc, he, hvalid⟩ := exists_degree_gap_of_no_partition h
  obtain ⟨A, hA, x, y, M, N, t, hagree, hrank, hgap⟩ := exists_rank_gap c e hc he
  let W (j : J) := (T j).submatrix x y
  have hw : ∑ j, W j = Matrix.of fun _ _ => (1 : F) := by
    ext a b
    simpa only [Matrix.sum_apply, W, Matrix.submatrix_apply, Matrix.of_apply] using
      congrArg (fun R => R (x a) (y b)) hs
  apply hgap
  refine (rank_le_sum_rank_mul_of_tiling M (fun j => N (label j)) W ?_ hw
    (fun j => hrank (label j))).trans (Nat.mul_le_mul_right _ ?_)
  · intro j a b hj
    exact hagree a b _ (hvalid _ _ (hv j (x a) (y b) hj))
  · exact Finset.sum_le_sum fun j _ => Matrix.rank_submatrix_le_of_finite_width (T j) x y

/-- A deterministic protocol solving a relation lifted by unrestricted sixteen-bit tables
implies a partition of unity for the original relation over any chosen field. Each polynomial
vanishes outside the corresponding answer set and has degree at most `4 * p.depth + 11`. -/
theorem exists_partition_of_index_protocol (F : Type*) [Field F]
    (r : (ι → Bool) → I → Prop)
    (p : Protocol (ι → Fin 16) (ι → Fin 16 → Bool) I)
    (hp : ∀ x y, r (fun j => y j (x j)) (p.run x y)) :
    ∃ e : I → Finset ι → F, (∀ i S, 4 * p.depth + 11 < S.card → e i S = 0) ∧
      (∀ z i, ¬ r z i → evalMultilinear (e i) z = 0) ∧
      ∀ z, (∑ i, evalMultilinear (e i) z) = 1 := by
  by_contra h
  obtain ⟨c, e, hc, he, hvalid⟩ :=
    exists_degree_gap_of_no_partition (d := 4 * p.depth + 12) (r := r) (F := F) h
  obtain ⟨A, hA, x, y, M, N, t, hagree, hrank, hgap⟩ := exists_rank_gap c e hc he
  have hle := hgap p.leafCount (p.rank_le_leafCount_mul x y M N
    (fun a b => hagree a b _ (hvalid _ _ (hp _ _))) hrank)
  rw [show (4 * p.depth + 12) / 4 = 3 + p.depth by omega, pow_add] at hle
  have := p.leafCount_le_two_pow_depth
  have : 0 < 2 ^ p.depth := Nat.two_pow_pos _
  omega

end Cslib.Communication.Lifting
