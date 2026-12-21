/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean`)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Finset.FirstMissing
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
import CslibFrontier.Tactic.UpdateSimp

/-!
# Greedy coloring

A finite graph whose maximum degree is less than `q` has a proper `q`-coloring
(`Cslib.ForMathlib.SimpleGraph.colorable_of_maxDegree_lt`). The proof colors the vertices one at a
time: a vertex has fewer than `q` neighbors, so some color is unused among the neighbors colored so
far. Hence `χ(G) ≤ Δ(G) + 1` (`Cslib.ForMathlib.SimpleGraph.chromaticNumber_le_maxDegree_add_one`).

## Main definitions

* `Cslib.ForMathlib.SimpleGraph.greedyColorNat`: computable greedy vertex coloring in `ℕ` on
  `SimpleGraph (Fin n)`.
* `Cslib.ForMathlib.SimpleGraph.greedyColoring`: computable greedy `(q + 1)`-coloring on
  `SimpleGraph (Fin n)` (with `@[expose]` on its underlying executable helpers
  `Cslib.ForMathlib.SimpleGraph.usedColors`, `Cslib.ForMathlib.SimpleGraph.greedyStage`, and
  `Cslib.ForMathlib.SimpleGraph.greedyColorNat` for cross-module kernel reduction, using
  `Cslib.ForMathlib.Finset.firstMissing`).

## Main results

* `Cslib.ForMathlib.SimpleGraph.colorable_of_maxDegree_lt`: a graph of maximum degree less than `q`
  is `q`-colorable.
* `Cslib.ForMathlib.SimpleGraph.chromaticNumber_le_maxDegree_add_one`: `χ(G) ≤ Δ(G) + 1`.
* `Cslib.ForMathlib.SimpleGraph.greedyColorNat_eq`,
  `Cslib.ForMathlib.SimpleGraph.card_usedColors_le`,
  `Cslib.ForMathlib.SimpleGraph.greedyColorNat_le_degree`,
  `Cslib.ForMathlib.SimpleGraph.greedyColorNat_ne_of_adj`,
  `Cslib.ForMathlib.SimpleGraph.greedyColoring_val`,
  `Cslib.ForMathlib.SimpleGraph.greedyColoring_ne_of_adj`: recursion equations, degree bound, and
  properness of the computable greedy coloring.
-/

public section

namespace Cslib.ForMathlib.SimpleGraph

open _root_.SimpleGraph
open Cslib.ForMathlib.Finset (firstMissing firstMissing_lt firstMissing_notMem)

section MaxDegree

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Greedy coloring**: a finite graph whose maximum degree is less than `q` is
`q`-colorable. -/
theorem colorable_of_maxDegree_lt {q : ℕ} (hq : G.maxDegree < q) : G.Colorable q := by
  classical
  suffices H : ∀ s : Finset V, ∃ x : V → Fin q,
      ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → x u ≠ x v by
    obtain ⟨x, hx⟩ := H Finset.univ
    exact ⟨Coloring.mk x fun {u v} huv => hx u (Finset.mem_univ u) v (Finset.mem_univ v) huv⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0, by omega⟩, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨x, hx⟩ := ih
    have hcard : ((G.neighborFinset a).image x).card < q :=
      (Finset.card_image_le.trans (G.degree_le_maxDegree a)).trans_lt hq
    obtain ⟨c, -, hc⟩ : ∃ c ∈ (Finset.univ : Finset (Fin q)), c ∉ (G.neighborFinset a).image x :=
      Finset.exists_mem_notMem_of_card_lt_card (by simpa using hcard)
    have hc' (v : V) (hv : G.Adj a v) : c ≠ x v := fun h =>
      hc (Finset.mem_image.2 ⟨v, (G.mem_neighborFinset a v).2 hv, h.symm⟩)
    refine ⟨Function.update x a c, fun u hu v hv huv => ?_⟩
    rcases Finset.mem_insert.1 hu with rfl | hu <;> rcases Finset.mem_insert.1 hv with rfl | hv
    · exact absurd rfl (G.ne_of_adj huv)
    · update_simp [G.ne_of_adj huv] using hc' v huv
    · update_simp [G.ne_of_adj huv] using (hc' u huv.symm).symm
    · update_simp [show u ≠ a from fun h => ha (h ▸ hu), show v ≠ a from fun h => ha (h ▸ hv)] using
        hx u hu v hv huv

/-- **Greedy coloring bound**: `χ(G) ≤ Δ(G) + 1`. -/
theorem chromaticNumber_le_maxDegree_add_one : G.chromaticNumber ≤ G.maxDegree + 1 := by
  exact_mod_cast (colorable_of_maxDegree_lt G (Nat.lt_succ_self _)).chromaticNumber_le

end MaxDegree

section ComputableFin

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- Colors `g j` assigned to earlier neighbors `j < i` of `i`. -/
@[expose] def usedColors (g : Fin n → ℕ) (i : Fin n) : Finset ℕ :=
  (Finset.univ.filter fun j ↦ j < i ∧ G.Adj j i).image g

/-- Stage `k` of greedy coloring: vertices `< k` are colored in order with the least color unused
by earlier neighbors. -/
@[expose] def greedyStage : ℕ → Fin n → ℕ
  | 0 => fun _ ↦ 0
  | k + 1 => fun j ↦
    if j.val = k then
      let used := usedColors G (greedyStage k) j
      firstMissing used.card used
    else greedyStage k j

/-- The greedy color assigned to vertex `i` in `ℕ`. -/
@[expose] def greedyColorNat (i : Fin n) : ℕ :=
  greedyStage G (i.val + 1) i

private theorem greedyStage_stable {k : ℕ} {j : Fin n} (h : j.val < k) :
    greedyStage G k j = greedyColorNat G j := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
    · simp [greedyStage, Nat.ne_of_lt h, ih h]
    · subst h
      rfl

/-- Fixed-point equation for `greedyColorNat`: vertex `i` takes the least color absent from
earlier adjacent vertices. -/
theorem greedyColorNat_eq (i : Fin n) :
    greedyColorNat G i =
      firstMissing (usedColors G (greedyColorNat G) i).card
        (usedColors G (greedyColorNat G) i) := by
  have hcongr : usedColors G (greedyStage G i.val) i = usedColors G (greedyColorNat G) i :=
    Finset.image_congr fun j hj ↦
      greedyStage_stable G (Fin.lt_def.1 (Finset.mem_filter.1 hj).2.1)
  rw [← hcongr]
  exact ite_eq_left rfl

/-- The number of colors used by earlier neighbors of `i` is at most the graph degree `G.degree i`.
-/
theorem card_usedColors_le (g : Fin n → ℕ) (i : Fin n) :
    (usedColors G g i).card ≤ G.degree i := by
  refine Finset.card_image_le.trans ?_
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  exact Finset.card_le_card fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact G.adj_symm hj.2

/-- Every vertex's greedy color is at most its graph degree. -/
theorem greedyColorNat_le_degree (i : Fin n) : greedyColorNat G i ≤ G.degree i := by
  rw [greedyColorNat_eq]
  exact (Nat.lt_succ_iff.mp (firstMissing_lt _ _)).trans (card_usedColors_le G _ i)

private theorem greedyColorNat_ne_of_lt {i j : Fin n} (hij : i < j) (h : G.Adj i j) :
    greedyColorNat G i ≠ greedyColorNat G j := by
  intro heq
  have hmem : greedyColorNat G i ∈ usedColors G (greedyColorNat G) j :=
    Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hij, h⟩, rfl⟩
  have hnot := firstMissing_notMem (used := usedColors G (greedyColorNat G) j) le_rfl
  rw [← greedyColorNat_eq, ← heq] at hnot
  exact hnot hmem

/-- `greedyColorNat` is a proper coloring of `G`. -/
theorem greedyColorNat_ne_of_adj {i j : Fin n} (h : G.Adj i j) :
    greedyColorNat G i ≠ greedyColorNat G j := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact greedyColorNat_ne_of_lt G hij h
  · exact absurd h G.irrefl
  · exact (greedyColorNat_ne_of_lt G hij (G.adj_symm h)).symm

/-- Total computable greedy coloring truncated to `Fin (q + 1)` (untruncated whenever every vertex
has degree `≤ q`). -/
@[expose] def greedyColoring (q : ℕ) (i : Fin n) : Fin (q + 1) :=
  ⟨min (greedyColorNat G i) q, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- Under `∀ i, G.degree i ≤ q`, `greedyColoring` is untruncated and matches `greedyColorNat`. -/
theorem greedyColoring_val {q : ℕ} (hdeg : ∀ i, G.degree i ≤ q) (i : Fin n) :
    (greedyColoring G q i).val = greedyColorNat G i :=
  min_eq_left ((greedyColorNat_le_degree G i).trans (hdeg i))

/-- When every vertex has degree `≤ q`, `greedyColoring G q` is a proper `(q + 1)`-coloring. -/
theorem greedyColoring_ne_of_adj {q : ℕ} (hdeg : ∀ i, G.degree i ≤ q) {i j : Fin n}
    (h : G.Adj i j) : greedyColoring G q i ≠ greedyColoring G q j := fun heq ↦
  greedyColorNat_ne_of_adj G h (by
    rw [← greedyColoring_val G hdeg, ← greedyColoring_val G hdeg, heq])

end ComputableFin

end Cslib.ForMathlib.SimpleGraph
