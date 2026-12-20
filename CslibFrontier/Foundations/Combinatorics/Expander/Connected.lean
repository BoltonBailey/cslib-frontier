/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.Cheeger
public import CslibFrontier.Foundations.Combinatorics.Expander.Hom
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.Finset.Variance
import CslibFrontier.Tactic.LinarithCast

/-!
# Connectivity and spectral expansion

Two facts connect the spectral expansion `λ(G)` of a regular multigraph with its connectivity,
and they are the two ends of Reingold's algorithm for undirected connectivity
[Reingold][Reingold2008] [Arora and Barak, Section 21.4][AroraBarak09].

**A connected graph has a spectral gap.** If `G` is connected, a set `S` of at most half of the
vertices has an edge leaving it, so the edge expansion of `G` is at least `1 / |V|`, and Cheeger's
inequality bounds the second eigenvalue of the walk operator by `1 - 1 / (2 |V|² |D|²)`. When at
least half of the edges at every vertex are self-loops, the walk operator is positive semidefinite
(`expect_mul_walk_nonneg`), so this also bounds `λ(G)`
(`spectralExpansion_le_of_preconnected`). Reingold uses the sharper bound `1 - 1 / (D N²)` for
connected nonbipartite graphs, due to Alon and Sudakov [Reingold, Lemma 2.5][Reingold2008]; any
inverse polynomial gap suffices for his algorithm. Self-loops are often added for this purpose by
passing to the lazy graph (`Cslib.RotationMap.lazy`), whose spectral expansion edge expansion
bounds in the same way
(`Cslib.RotationMap.spectralExpansion_lazy_le_of_mul_card_le_card_interedges_compl`); the bound
here applies to any graph that already has enough self-loops, without relabelling.

**One self-loop per vertex suffices** for an inverse polynomial gap
[Arora and Barak, draft of 2007-01-08, Lemma 7.28][AroraBarak07]: the draft's direct argument
compares the values of a function at the two ends of each edge, without Cheeger's inequality, and
gives `λ(G)² ≤ 1 - 1 / (|D| |V|³)` (`spectralExpansion_sq_le_one_sub_of_preconnected_of_loop`),
hence the draft's `λ(G) ≤ 1 - 1 / (8 |D| |V|³)`
(`spectralExpansion_le_one_sub_of_preconnected_of_loop`). On the connected component of the start
vertex, this makes a walk of `T ≥ 10 d n³ log n` steps end at each vertex of the component with
probability greater than `1 / (2 n)`
[Arora and Barak, draft of 2007-01-08, Corollary 7.30][AroraBarak07]
(`card_pow_lt_two_mul_card_mul_card_filter_neighbor_pow_eq`).

**In a good expander, short walks reach every vertex.** A random walk of length `t` from `u` ends
at `v` with probability within `λ(G) ^ t (1 - 1 / |V|)` of `1 / |V|` (`abs_walk_pow_ite_eq_sub_le`).
So if `λ(G) ^ t (|V| - 1) < 1`, then for any two vertices `u` and `v` some walk of length exactly
`t` leads from `u` to `v` (`exists_neighbor_pow_eq`): the probability is at least
`(1 - λ(G) ^ t (|V| - 1)) / |V| > 0`. So an expander with `λ(G) ≤ c < 1` has diameter
`O(log |V|)` (`exists_walk_length_le_clog_of_spectralExpansion_lt`); Reingold derives this from
vertex expansion instead [Reingold, Proposition 2.2][Reingold2008].

## Main results

* `Cslib.RotationMap.interedges_compl_nonempty`: in a connected graph, an edge leaves every
  nonempty proper set of vertices.
* `Cslib.RotationMap.expect_mul_walk_nonneg`: if at least half of the edges at every vertex are
  self-loops, the walk operator is positive semidefinite.
* `Cslib.RotationMap.spectralExpansion_le_of_preconnected`: a connected graph with at least half
  self-loops at every vertex has `λ(G) ≤ 1 - 1 / (2 |V|² |D|²)`.
* `Cslib.RotationMap.spectralExpansion_sq_le_one_sub_of_preconnected_of_loop`,
  `Cslib.RotationMap.spectralExpansion_le_one_sub_of_preconnected_of_loop`: a connected graph with a
  self-loop at every vertex has `λ(G)² ≤ 1 - 1 / (|D| |V|³)`, so `λ(G) ≤ 1 - 1 / (8 |D| |V|³)`
  (Arora–Barak draft, Lemma 7.28).
* `Cslib.RotationMap.abs_walk_pow_ite_eq_sub_le`: pointwise mixing, the end of a walk of length `t`
  is at each vertex with probability within `λ(G) ^ t (1 - 1 / |V|)` of uniform.
* `Cslib.RotationMap.exists_neighbor_pow_eq`: if `λ(G) ^ t (|V| - 1) < 1`, every vertex is
  reachable from every other by a walk of length exactly `t`.
* `Cslib.RotationMap.card_pow_lt_two_mul_card_mul_card_filter_neighbor_pow_eq`: with a self-loop at
  every vertex, a walk of `T ≥ 10 d n³ log n` steps from `s` ends at every vertex connected to `s`
  with probability greater than `1 / (2 n)` (Arora–Barak draft, Corollary 7.30).
* `Cslib.RotationMap.exists_walk_length_le_clog_of_spectralExpansion_lt`: if `λ(G) < 1 / 4`, the
  simple graph of `G` has diameter at most `⌈log₄ |V|⌉` [Arora and Barak, Theorem 16.35].

## References

* [O. Reingold, *Undirected connectivity in log-space*][Reingold2008]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, web draft of
  2007-01-08][AroraBarak07]
* [S. Hoory, N. Linial, A. Wigderson, *Expander graphs and their
  applications*][HooryLinialWigderson2006]
-/

public section

namespace Cslib.RotationMap

open Finset
open scoped BigOperators

variable {V D : Type*} (G : RotationMap V D)

section Gap

variable [Fintype V] [DecidableEq V] [Fintype D]

/-- In a connected graph, some edge leaves every nonempty proper set of vertices. -/
theorem interedges_compl_nonempty (hG : G.toSimpleGraph.Preconnected) {S : Finset V}
    (hS : S.Nonempty) (hS' : S ≠ univ) : (G.interedges S Sᶜ).Nonempty := by
  by_contra h
  obtain ⟨x, hx⟩ := hS
  exact hS' <| eq_univ_of_forall fun y ↦ G.mem_of_reachable
    (fun v hv i ↦ by_contra fun hvi ↦ h ⟨(v, i), mem_interedges.2 ⟨hv, mem_compl.2 hvi⟩⟩)
    hx (hG x y)

/-- If at least half of the edges at every vertex are self-loops, the walk operator is positive
semidefinite: `0 ≤ 𝔼 v, f v * G.walk f v` for every `f`. -/
theorem expect_mul_walk_nonneg (hG : ∀ v, Fintype.card D ≤ 2 * G.edgeCount v v)
    (f : V → ℝ) : 0 ≤ 𝔼 v, f v * G.walk f v := by
  rcases isEmpty_or_nonempty D with _ | _
  · simp [walk_apply]
  have hpt (v w : V) :
      (if w = v then 2 * f v ^ 2 else 0) - (f v ^ 2 + f w ^ 2) / 2 ≤ f v * f w := by
    by_cases h : w = v <;> simp [h] <;> nlinarith [sq_nonneg (f v + f w)]
  have h1 (v : V) : f v ^ 2 ≤ 𝔼 i, (if G.neighbor v i = v then 2 * f v ^ 2 else 0) := by
    rw [Fintype.expect_eq_sum_div_card, sum_ite, sum_const_zero, add_zero, sum_const,
      nsmul_eq_mul, ← edgeCount_eq_card_filter, le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos)]
    cast_linarith [mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 (hG v)) (sq_nonneg (f v))]
  have hle := expect_le_expect (s := univ) fun v _ ↦
    expect_le_expect (s := univ) fun i _ ↦ hpt v (G.neighbor v i)
  simp only [expect_sub_distrib, ← expect_div, expect_add_distrib, Fintype.expect_const,
    G.expect_expect_neighbor fun v ↦ f v ^ 2, ← mul_expect, ← walk_apply] at hle
  linarith [expect_le_expect (s := univ) fun v _ ↦ h1 v]

/-- **A connected graph has a spectral gap.** If `G` is connected and at least half of the edges at
every vertex are self-loops, then `λ(G) ≤ 1 - 1 / (2 |V|² |D|²)`: an edge leaves every set of at
most half of the vertices, which bounds the second eigenvalue by Cheeger's inequality
[Hoory, Linial and Wigderson, Theorem 2.4][HooryLinialWigderson2006], and the self-loops make the
walk operator positive semidefinite, so that the second eigenvalue is `λ(G)`. Compare the lazy
graph, whose walk is positive semidefinite by construction
(`spectralExpansion_lazy_le_of_mul_card_le_card_interedges_compl`). -/
theorem spectralExpansion_le_of_preconnected [Nonempty V] [Nonempty D]
    (hloop : ∀ v, Fintype.card D ≤ 2 * G.edgeCount v v)
    (hconn : G.toSimpleGraph.Preconnected) :
    G.spectralExpansion ≤ 1 - 1 / (2 * Fintype.card V ^ 2 * Fintype.card D ^ 2) := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · rw [G.spectralExpansion_eq_zero_of_subsingleton, sub_nonneg, div_le_one (by positivity)]
    exact_mod_cast (by positivity : 0 < 2 * Fintype.card V ^ 2 * Fintype.card D ^ 2)
  rw [G.spectralExpansion_eq_secondEigenvalue_of_nonneg (G.expect_mul_walk_nonneg hloop),
    secondEigenvalue_le_iff]
  refine fun f hf ↦ (G.expect_mul_walk_le_of_mul_card_le_card_interedges_compl
    (c := 1 / (Fintype.card V : ℝ)) (by positivity) (fun S hS ↦ ?_) hf).trans_eq (by ring)
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  have hlt : #S < Fintype.card V := by linarith [hne.card_pos]
  exact ((one_div_mul_eq_div (Fintype.card V : ℝ) (#S : ℝ)).trans_le
    ((div_le_one (by positivity)).2 (Nat.cast_le.2 hlt.le))).trans
    (Nat.one_le_cast.2 (G.interedges_compl_nonempty hconn hne fun h ↦ by simp [h] at hlt).card_pos)

end Gap

section OneLoop

variable [Fintype V] [Fintype D]

/-- The draft's argument for **Arora–Barak, Lemma 7.28**: if `G` is connected and has a self-loop
at every vertex, one step of the walk loses at least a `1 / (|D| |V|³)` fraction of the second
moment of a function of expectation zero. Let `Q` be the loss. Every edge `(v, i)` carries at most
`|D| |V|` times the average loss, so, with a self-loop at `v`, the values of `f` at the ends of an
edge differ by at most `2 √(|D| |V| Q)`. A path has fewer than `|V|` edges, so the range of `f` is
at most `2 (|V| - 1) √(|D| |V| Q)`, and a function of expectation zero has second moment at most a
quarter of its squared range. -/
private theorem expect_sq_le_mul_sub_expect_walk_sq (hloop : ∀ v, ∃ i, G.neighbor v i = v)
    (hconn : G.toSimpleGraph.Preconnected) {f : V → ℝ} (hf : 𝔼 v, f v = 0) :
    𝔼 v, f v ^ 2 ≤
      Fintype.card D * Fintype.card V ^ 3 * (𝔼 v, f v ^ 2 - 𝔼 v, G.walk f v ^ 2) := by
  rcases isEmpty_or_nonempty V with _ | hV
  · simp
  have : Nonempty D := hV.elim fun v₀ ↦ ⟨(hloop v₀).choose⟩
  set n : ℝ := (Fintype.card V : ℝ)
  set d : ℝ := (Fintype.card D : ℝ)
  set Q := 𝔼 v, f v ^ 2 - 𝔼 v, G.walk f v ^ 2
  have hQe : 𝔼 v, 𝔼 i, (f (G.neighbor v i) - G.walk f v) ^ 2 = Q := by
    simp only [walk_apply, Fintype.expect_sub_expect_sq, expect_sub_distrib,
      G.expect_expect_neighbor fun w ↦ f w ^ 2, Q]
  have hQ0 : 0 ≤ Q := hQe ▸ expect_nonneg fun _ _ ↦ expect_nonneg fun _ _ ↦ sq_nonneg _
  have hterm (v : V) (i : D) : (f (G.neighbor v i) - G.walk f v) ^ 2 ≤ d * n * Q := by
    rw [← hQe, ← expect_product', univ_product_univ, Fintype.expect_eq_sum_div_card,
      Fintype.card_prod, Nat.cast_mul, mul_comm d, mul_div_cancel₀ _ (by positivity)]
    exact single_le_sum (fun p _ ↦ sq_nonneg (f (G.neighbor p.1 p.2) - G.walk f p.1))
      (mem_univ (v, i))
  set c := √(4 * (d * n * Q)) with hc
  have hadj {v w : V} : G.toSimpleGraph.Adj v w → |f v - f w| ≤ c := fun ⟨_, i, h⟩ ↦
    h ▸ (hloop v).elim fun j hj ↦ Real.abs_le_sqrt <| by
      nlinarith [hterm v i, hj ▸ hterm v j,
        sq_nonneg (f (G.neighbor v i) - G.walk f v + (f v - G.walk f v))]
  have hwalk {u w : V} (p : G.toSimpleGraph.Walk u w) : |f u - f w| ≤ p.length * c := by
    induction p with
    | nil => simp
    | @cons u' v' w' h _ ih =>
      simp only [SimpleGraph.Walk.length_cons, Nat.cast_succ]
      linarith [abs_sub_le (f u') (f v') (f w'), hadj h]
  obtain ⟨u, hu⟩ := Finite.exists_max f
  obtain ⟨w, hw⟩ := Finite.exists_min f
  have hrange : f u - f w ≤ (n - 1) * c := by
    classical
    exact (hconn u w).elim fun p ↦ (le_abs_self _).trans <| (hwalk p.bypass).trans <|
      mul_le_mul_of_nonneg_right (by cast_linarith [p.bypass_isPath.length_lt]) (Real.sqrt_nonneg _)
  have hvar : 𝔼 v, f v ^ 2 ≤ -(f u * f w) :=
    (expect_le_expect (g := fun v ↦ (f u + f w) * f v - f u * f w) fun v _ ↦ by
      nlinarith [hu v, hw v]).trans_eq (by simp [expect_sub_distrib, ← mul_expect, hf])
  have hsq := pow_le_pow_left₀ (sub_nonneg.2 (hw u)) hrange 2
  rw [mul_pow, hc, Real.sq_sqrt (by positivity)] at hsq
  linarith [sq_nonneg (f u + f w), mul_nonneg (show 0 ≤ d * Q by positivity)
    (show 0 ≤ n ^ 3 - (n - 1) ^ 2 * n by cast_nlinarith [Fintype.card_pos (α := V)])]

/-- **A connected graph with self-loops has a spectral gap**, squared form: if `G` is connected and
has a self-loop at every vertex, then `λ(G)² ≤ 1 - 1 / (|D| |V|³)`. This is the bound the proof of
[Arora and Barak, draft of 2007-01-08, Lemma 7.28][AroraBarak07] establishes, with the sharper
constant that the draft's argument gives; Lemma 7.28 itself is
`Cslib.RotationMap.spectralExpansion_le_one_sub_of_preconnected_of_loop`. Unlike
`spectralExpansion_le_of_preconnected`, one self-loop per vertex suffices. -/
theorem spectralExpansion_sq_le_one_sub_of_preconnected_of_loop [Nonempty V]
    (hloop : ∀ v, ∃ i, G.neighbor v i = v) (hconn : G.toSimpleGraph.Preconnected) :
    G.spectralExpansion ^ 2 ≤ 1 - 1 / (Fintype.card D * Fintype.card V ^ 3) := by
  have : Nonempty D := ⟨(hloop (Classical.arbitrary V)).choose⟩
  have h1 : 0 ≤ 1 - 1 / (Fintype.card D * Fintype.card V ^ 3 : ℝ) :=
    sub_nonneg.2 (div_le_one_of_le₀
      (mod_cast (by positivity : 0 < Fintype.card D * Fintype.card V ^ 3)) (by positivity))
  refine (pow_le_pow_left₀ G.spectralExpansion_nonneg
    (G.spectralExpansion_le (Real.sqrt_nonneg _) fun f hf ↦ ?_) 2).trans_eq (Real.sq_sqrt h1)
  rw [Real.sq_sqrt h1, sub_mul, one_div_mul_eq_div, le_sub_iff_add_le, ← le_sub_iff_add_le',
    div_le_iff₀ (by positivity)]
  linarith [G.expect_sq_le_mul_sub_expect_walk_sq hloop hconn hf]

/-- **Arora–Barak, Lemma 7.28**
[Arora and Barak, draft of 2007-01-08, Lemma 7.28, p. 137][AroraBarak07]: a `d`-regular connected
graph on `n` vertices with a self-loop at every vertex has `λ(G) ≤ 1 - 1 / (8 d n³)`. Here `G` is a
regular multigraph given by its rotation map, `d = |D|`, `n = |V|`, and `λ(G)` is the absolute
spectral expansion, as in the draft. The squared form
`spectralExpansion_sq_le_one_sub_of_preconnected_of_loop` is stronger. -/
theorem spectralExpansion_le_one_sub_of_preconnected_of_loop [Nonempty V]
    (hloop : ∀ v, ∃ i, G.neighbor v i = v) (hconn : G.toSimpleGraph.Preconnected) :
    G.spectralExpansion ≤ 1 - 1 / (8 * Fintype.card D * Fintype.card V ^ 3) := by
  have : Nonempty D := ⟨(hloop (Classical.arbitrary V)).choose⟩
  have hN : (1 : ℝ) ≤ Fintype.card D * Fintype.card V ^ 3 :=
    mod_cast (by positivity : 0 < Fintype.card D * Fintype.card V ^ 3)
  refine (pow_le_pow_iff_left₀ G.spectralExpansion_nonneg
    (sub_nonneg.2 (div_le_one_of_le₀ (by linarith) (by positivity))) two_ne_zero).1
    ((G.spectralExpansion_sq_le_one_sub_of_preconnected_of_loop hloop hconn).trans ?_)
  field_simp
  nlinarith

end OneLoop
/-- A walk along the labels `k` in `G` gives a walk of at most `t` steps in the simple graph of
`G`; self-loops are skipped. -/
private theorem exists_walk_length_le_neighbor_pow (t : ℕ) (u : V) (k : Fin t → D) :
    ∃ w : G.toSimpleGraph.Walk u ((G.pow t).neighbor u k), w.length ≤ t := by
  induction t generalizing u with
  | zero => exact ⟨.nil, le_rfl⟩
  | succ t ih =>
    obtain ⟨w, hw⟩ := ih (G.neighbor u (k 0)) (Fin.tail k)
    rw [neighbor_pow_succ]
    by_cases hu : u = G.neighbor u (k 0)
    · exact ⟨w.copy hu.symm rfl, (SimpleGraph.Walk.length_copy ..).trans_le (Nat.le_succ_of_le hw)⟩
    · exact ⟨.cons (G.toSimpleGraph_adj.2 ⟨hu, k 0, rfl⟩) w, Nat.succ_le_succ hw⟩

section Walks

variable [Fintype V] [Fintype D] [Nonempty D]

/-- **Pointwise mixing**: a uniformly random walk of length `t` from `u` ends at `v` with
probability `(G.walk ^ t) 1_{v} u` within `λ(G) ^ t (1 - 1 / |V|)` of `1 / |V|`. This is the mixing
lemma `sq_expect_mul_walk_pow_sub_le` for the indicator functions of `{u}` and `{v}`. -/
theorem abs_walk_pow_ite_eq_sub_le [DecidableEq V] (t : ℕ) (u v : V) :
    |(G.walk ^ t) (fun w ↦ if w = v then 1 else 0) u - 1 / Fintype.card V| ≤
      G.spectralExpansion ^ t * (1 - 1 / Fintype.card V) := by
  have : Nonempty V := ⟨u⟩
  have hmix := G.sq_expect_mul_walk_pow_sub_le t (fun w ↦ if w = u then 1 else 0)
    (fun w ↦ if w = v then 1 else 0)
  simp only [ite_pow, one_pow, zero_pow two_ne_zero, ite_mul, one_mul, zero_mul,
    Fintype.expect_eq_sum_div_card, sum_ite_eq', mem_univ, ite_true, pow_mul'] at hmix
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (by positivity)
    (sub_nonneg.2 (div_le_one_of_le₀ (Nat.one_le_cast.2 Fintype.card_pos) (by positivity))))
  field_simp at hmix ⊢
  nlinarith

/-- **Short walks in an expander reach every vertex.** If `λ(G) ^ t (|V| - 1) < 1`, then from every
vertex `u` some walk of length exactly `t` leads to any given vertex `v`: by pointwise mixing
(`abs_walk_pow_ite_eq_sub_le`), a uniformly random walk of length `t` from `u` ends at `v` with
probability at least `(1 - λ(G) ^ t (|V| - 1)) / |V|`. -/
theorem exists_neighbor_pow_eq {t : ℕ} (h : G.spectralExpansion ^ t * (Fintype.card V - 1) < 1)
    (u v : V) : ∃ k : Fin t → D, (G.pow t).neighbor u k = v := by
  classical
  by_contra hk
  have : Nonempty V := ⟨u⟩
  have hmix := G.abs_walk_pow_ite_eq_sub_le t u v
  rw [show (G.walk ^ t) (fun w ↦ if w = v then 1 else 0) u = 0 from by
    rw [← walk_pow, walk_apply]
    exact expect_eq_zero fun k _ ↦ ite_eq_right (not_exists.1 hk k),
    zero_sub, abs_neg, abs_of_pos (by positivity)] at hmix
  field_simp at hmix
  linarith

/-- **Expanders have logarithmic diameter** [Arora and Barak, Theorem 16.35][AroraBarak09]. If
`λ(G) < 1 / 4`, any two vertices are joined by a walk of at most `⌈log₄ |V|⌉` steps in the
simple graph of `G`. The draft states the bound `O(d log n)` for `d`-regular `n`-vertex graphs;
this bound does not depend on the degree `d = |D|`, so it is stronger. -/
theorem exists_walk_length_le_clog_of_spectralExpansion_lt (h : G.spectralExpansion < 1 / 4)
    (u v : V) : ∃ w : G.toSimpleGraph.Walk u v, w.length ≤ Nat.clog 4 (Fintype.card V) := by
  set t := Nat.clog 4 (Fintype.card V)
  obtain ⟨k, rfl⟩ := G.exists_neighbor_pow_eq (t := t) (by
    have : (1 / 4 : ℝ) ^ t * 4 ^ t = 1 := by simp
    cast_nlinarith [Nat.le_pow_clog (by norm_num : 1 < 4) (Fintype.card V),
      Fintype.card_pos_iff.2 ⟨u⟩, pow_le_pow_left₀ G.spectralExpansion_nonneg h.le t,
      pow_pos (by norm_num : (0 : ℝ) < 1 / 4) t]) u v
  exact G.exists_walk_length_le_neighbor_pow t u k

end Walks

section PointwiseMixing

variable [Fintype V] [Fintype D]

/-- **Arora–Barak, Corollary 7.30**
[Arora and Barak, draft of 2007-01-08, Corollary 7.30, p. 138][AroraBarak07]: let `G` be a
`d`-regular graph on `n` vertices with a self-loop at every vertex, and let `T ≥ 10 d n³ log n`.
Then a random walk of `T` steps from `s` ends at any vertex `j` connected to `s` with probability
greater than `1 / (2 n)`.

Here `G` is a regular multigraph given by its rotation map, `d = |D|` and `n = |V|`. The walk
follows a uniformly random sequence `k` of `T` labels, so the probability is
`#{k | (G.pow T).neighbor s k = j} / d ^ T`, and `log` is the natural logarithm. The draft assumes
the strict `T > 10 d n³ log n`; the bound already holds at equality, and since `log n` is at most
the logarithm to any base below `e`, such as base `2`, those readings are covered too.

The proof is the draft's: on the connected component of `s` (`componentGraph`), which has at most
`n` vertices, `λ² ≤ 1 - 1 / (d n³)` (`spectralExpansion_sq_le_one_sub_of_preconnected_of_loop`), so
`λ ^ T ≤ n⁻⁵`, and pointwise mixing (`abs_walk_pow_ite_eq_sub_le`) on the component gives the bound.
The draft instead uses Lemma 7.28's `λ ≤ 1 - 1 / (8 d n³)`, which only gives `λ ^ T < n^(-5/4)`;
with the natural logarithm that is too weak for small `n` (at `n = 3` the resulting lower bound on
the probability is below `1 / (2 n)`). The squared bound, from the same argument, suffices. -/
theorem card_pow_lt_two_mul_card_mul_card_filter_neighbor_pow_eq [DecidableEq V]
    (hloop : ∀ v, ∃ i, G.neighbor v i = v) {s j : V} (hj : G.toSimpleGraph.Reachable s j) {T : ℕ}
    (hT : 10 * Fintype.card D * Fintype.card V ^ 3 * Real.log (Fintype.card V) ≤ T) :
    Fintype.card D ^ T < 2 * Fintype.card V * #{k : Fin T → D | (G.pow T).neighbor s k = j} := by
  classical
  have : Nonempty D := ⟨(hloop s).choose⟩
  set C := G.componentGraph s
  set s' : {v | G.toSimpleGraph.Reachable s v} := ⟨s, .refl s⟩
  have : Nonempty _ := ⟨s'⟩
  set n : ℝ := (Fintype.card V : ℝ)
  set m : ℝ := (Fintype.card {v | G.toSimpleGraph.Reachable s v} : ℝ) with hm
  set d : ℝ := (Fintype.card D : ℝ) with hd
  have hm1 : 1 ≤ m := Nat.one_le_cast.2 Fintype.card_pos
  have hmn : m ≤ n := Nat.cast_le.2 (Fintype.card_subtype_le _)
  have hn1 : 1 ≤ n := hm1.trans hmn
  have hgap : C.spectralExpansion ^ 2 ≤ 1 - 1 / (d * m ^ 3) :=
    C.spectralExpansion_sq_le_one_sub_of_preconnected_of_loop
      (fun v ↦ ⟨(hloop v).choose, Subtype.ext (hloop v).choose_spec⟩)
      (G.preconnected_componentGraph s)
  have haT : 10 * Real.log n ≤ T * (1 / (d * m ^ 3)) := by
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmn 3)
      (mul_nonneg (by positivity : 0 ≤ 10 * d) (Real.log_nonneg hn1))]
  have hlamT : C.spectralExpansion ^ T ≤ 1 / n ^ 5 :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 <|
      (pow_right_comm C.spectralExpansion T 2 ▸
        (pow_le_pow_left₀ (sq_nonneg _) hgap T).trans
          (Real.one_sub_pow_le_exp (by linarith [sq_nonneg C.spectralExpansion]) haT)).trans_eq
        (by simpa [one_div, ← pow_mul] using Real.exp_neg_natCast_mul_log 10 (by linarith))
  have hmix := (abs_le.1 (C.abs_walk_pow_ite_eq_sub_le T s' ⟨j, hj⟩)).1
  simp only [← walk_pow, walk_apply, Fintype.expect_eq_sum_div_card, sum_boole, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow, Subtype.ext_iff, ← hm, ← hd,
    show ∀ k, ((C.pow T).neighbor s' k).val = (G.pow T).neighbor s k from
      fun k ↦ ((G.componentHom s).neighbor_pow_map T s' k).symm] at hmix
  have hlt : 1 / (2 * n) < 1 / m - 1 / n ^ 5 * (1 - 1 / m) := by
    have : m * n ^ 4 < 2 * (n ^ 5 - m + 1) := by
      nlinarith [pow_le_pow_right₀ hn1 (by norm_num : 2 ≤ 5),
        mul_le_mul_of_nonneg_right hmn (by positivity : 0 ≤ n ^ 4), sq_nonneg (n - 1)]
    field_simp
    nlinarith
  have hP : 1 / (2 * n) < #{k | (G.pow T).neighbor s k = j} / d ^ T := hlt.trans_le <| by
    linarith [mul_le_mul_of_nonneg_right hlamT
      (sub_nonneg.2 (div_le_one_of_le₀ hm1 (by positivity)))]
  rw [← Nat.cast_lt (α := ℝ)]
  cast_linarith [(div_lt_div_iff₀ (by positivity) (by positivity)).1 hP]

end PointwiseMixing

end Cslib.RotationMap
