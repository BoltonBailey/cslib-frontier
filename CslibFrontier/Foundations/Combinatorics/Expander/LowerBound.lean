/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.Basic
import CslibFrontier.Foundations.Data.Finset.Variance
import CslibFrontier.Tactic.LinarithCast

/-!
# A lower bound on the spectral expansion

A `D`-regular multigraph on `N ≥ 2` vertices has spectral expansion
`(N - D) / (D (N - 1)) ≤ λ(G) ^ 2` (`div_le_sq_spectralExpansion`). So no graph of degree below its
number of vertices has `λ(G) = 0` (`spectralExpansion_pos`), and `λ(G) ≥ 1 / √(2 D)` once
`N ≥ 2 D` (`one_div_sqrt_two_mul_le_spectralExpansion`): bounded-degree expanders cannot be
arbitrarily good. The bound is tight for `D = N`: the complete graph with a self-loop at every
vertex, whose walk operator maps every function to its expectation, has `λ = 0`
(`spectralExpansion_complete`).

The proof is the trace argument, phrased without spectral theory. Let `a v u` be the number of
edges from `v` to `u` and test the characterization of `λ(G)` on the functions
`f_u = δ_u - 1 / N` of expectation zero, which have `∑ v, f_u v ^ 2 = 1 - 1 / N`. Summing
`∑ v, (G.walk f_u) v ^ 2 ≤ λ ^ 2 (1 - 1 / N)` over `u` bounds `∑ v u, (a v u / D - 1 / N) ^ 2` by
`λ ^ 2 (N - 1)`, while `a v u ≤ a v u ^ 2` (edge multiplicities are natural numbers) and
`∑ u, a v u = D` bound it below by `N (1 / D - 1 / N)`. Compare the discussion of lower bounds on
the second eigenvalue in [Hoory, Linial and Wigderson, Section 5][HooryLinialWigderson2006].

## Main definitions

* `Cslib.RotationMap.complete`: the complete graph with a self-loop at every vertex.

## Main results

* `Cslib.RotationMap.div_le_sq_spectralExpansion`, `Cslib.RotationMap.sqrt_le_spectralExpansion`:
  `(N - D) / (D (N - 1)) ≤ λ(G) ^ 2`.
* `Cslib.RotationMap.spectralExpansion_pos`: `0 < λ(G)` when `D < N`.
* `Cslib.RotationMap.one_div_sqrt_two_mul_le_spectralExpansion`: `λ(G) ≥ 1 / √(2 D)` when
  `2 D ≤ N`.
* `Cslib.RotationMap.spectralExpansion_complete`: the complete graph with self-loops has
  `λ = 0`.

## References

* [S. Hoory, N. Linial, A. Wigderson, *Expander graphs and their
  applications*][HooryLinialWigderson2006]
-/

@[expose] public section

namespace Cslib

open Finset
open scoped BigOperators

namespace RotationMap

variable {V D : Type*}

/-! ### The complete graph with self-loops -/

/-- The complete graph on `V` with a self-loop at every vertex, as a `|V|`-regular multigraph: the
`u`-th edge at `v` leads to `u` and is the `v`-th edge there. -/
def complete (V : Type*) : RotationMap V V where
  rot := Prod.swap
  rot_involutive := Prod.swap_swap

/-- The rotation map of the complete graph swaps the vertex and the label. -/
@[simp]
theorem rot_complete (p : V × V) : (complete V).rot p = p.swap :=
  rfl

/-- The `u`-th neighbor of every vertex in the complete graph is `u`. -/
@[simp]
theorem neighbor_complete (v u : V) : (complete V).neighbor v u = u :=
  rfl

/-- The complete graph with self-loops has spectral expansion `0`: one step of its walk replaces a
function by its expectation. -/
theorem spectralExpansion_complete [Fintype V] :
    (complete V).spectralExpansion = 0 :=
  le_antisymm (spectralExpansion_le le_rfl fun f hf => by simp [walk_apply, hf])
    (spectralExpansion_nonneg _)

/-! ### The trace bound -/

variable [Fintype V] [Fintype D] [Nonempty D]

/-- **Trace bound.** A `D`-regular multigraph on `N ≥ 2` vertices has
`(N - D) / (D (N - 1)) ≤ λ(G) ^ 2`. -/
theorem div_le_sq_spectralExpansion (G : RotationMap V D) (hV : 2 ≤ Fintype.card V) :
    ((Fintype.card V : ℝ) - Fintype.card D) / ((Fintype.card D : ℝ) * ((Fintype.card V : ℝ) - 1))
      ≤ G.spectralExpansion ^ 2 := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  set N : ℝ := (Fintype.card V : ℝ) with hN
  set d : ℝ := (Fintype.card D : ℝ) with hd
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.2 Fintype.card_pos
  have hcol (u : V) : ∑ v, ((G.edgeCount v u : ℝ) / d - 1 / N) ^ 2 ≤
      G.spectralExpansion ^ 2 * (1 - 1 / N) := by
    let f : V → ℝ := fun v => (if v = u then 1 else 0) - 1 / N
    have h := expect_walk_sq_le_spectralExpansion_sq_mul (G := G) (f := f) (by
      simp [f, Fintype.expect_eq_sum_div_card, hN])
    have hf_sq : ∑ v, f v ^ 2 = 1 - 1 / N := by
      simpa [f, hN] using Fintype.sum_sq_boole_mem_sub_card_div_card ({u} : Finset V)
    have hwalk (v : V) : G.walk f v = (G.edgeCount v u : ℝ) / d - 1 / N := by
      simp [f, walk_apply, edgeCount, expect_sub_distrib, Fintype.expect_eq_sum_div_card, ← hd]
    simp only [Fintype.expect_eq_sum_div_card, hf_sq, hwalk, ← hN, mul_div_assoc'] at h
    exact (div_le_div_iff_of_pos_right hNpos).1 h
  have hrow (v : V) : 1 / d - 1 / N ≤ ∑ u, ((G.edgeCount v u : ℝ) / d - 1 / N) ^ 2 := by
    have h1 : d ≤ ∑ u, (G.edgeCount v u : ℝ) ^ 2 :=
      (by rw [hd, ← G.sum_edgeCount v, Nat.cast_sum] : d = ∑ u, (G.edgeCount v u : ℝ)).trans_le
        (sum_le_sum fun u _ => by exact_mod_cast Nat.le_self_pow two_ne_zero _)
    simp only [sub_sq, div_pow, sum_add_distrib, sum_sub_distrib, ← sum_div, ← mul_sum,
      ← sum_mul, ← Nat.cast_sum, G.sum_edgeCount, sum_const, card_univ, nsmul_eq_mul, ← hN, ← hd]
    field_simp
    nlinarith
  have htot : 1 / d - 1 / N ≤ G.spectralExpansion ^ 2 * (1 - 1 / N) := le_of_mul_le_mul_left (by
    simpa only [sum_const, card_univ, nsmul_eq_mul, ← hN] using (sum_le_sum fun v _ => hrow v).trans
      (sum_comm.trans_le (sum_le_sum fun u _ => hcol u))) hNpos
  rw [div_le_iff₀ (mul_pos hdpos (sub_pos.2 (Nat.one_lt_cast.2 (by omega))))]
  field_simp at htot
  linarith

/-- **Trace bound**, square-root form: a `D`-regular multigraph on `N ≥ 2` vertices has
`√((N - D) / (D (N - 1))) ≤ λ(G)`. -/
theorem sqrt_le_spectralExpansion (G : RotationMap V D) (hV : 2 ≤ Fintype.card V) :
    Real.sqrt (((Fintype.card V : ℝ) - Fintype.card D) /
        ((Fintype.card D : ℝ) * ((Fintype.card V : ℝ) - 1))) ≤ G.spectralExpansion :=
  (Real.sqrt_le_sqrt (G.div_le_sq_spectralExpansion hV)).trans_eq
    (Real.sqrt_sq G.spectralExpansion_nonneg)

/-- A regular multigraph whose degree is below its number of vertices has positive spectral
expansion. -/
theorem spectralExpansion_pos (G : RotationMap V D) (hDV : Fintype.card D < Fintype.card V) :
    0 < G.spectralExpansion := by
  have := Fintype.card_pos (α := D)
  exact (Real.sqrt_pos.2 (div_pos (by cast_linarith)
    (mul_pos (by cast_linarith) (by cast_linarith)))).trans_le
    (G.sqrt_le_spectralExpansion (by omega))

/-- A `D`-regular multigraph on at least `2 D` vertices has `1 / √(2 D) ≤ λ(G)`. -/
theorem one_div_sqrt_two_mul_le_spectralExpansion (G : RotationMap V D)
    (hDV : 2 * Fintype.card D ≤ Fintype.card V) :
    1 / Real.sqrt (2 * Fintype.card D) ≤ G.spectralExpansion := by
  have hD : 1 ≤ Fintype.card D := Fintype.card_pos
  refine (le_of_eq (by rw [one_div, ← Real.sqrt_inv, inv_eq_one_div])).trans
    ((Real.sqrt_le_sqrt ?_).trans (G.sqrt_le_spectralExpansion (by omega)))
  rw [div_le_div_iff₀ (by positivity) (mul_pos (by cast_linarith) (by cast_linarith))]
  nlinarith [show (2 * Fintype.card D : ℝ) ≤ Fintype.card V by exact_mod_cast hDV,
    show (1 : ℝ) ≤ Fintype.card D by exact_mod_cast hD]

end RotationMap

end Cslib
