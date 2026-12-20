/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Tseitin

/-!
# 2D Grid and Degree-3 Subdivided Grid Tseitin Formulas

Defines the `(2n + 1) × (2n + 1)` 2D grid graph (`gridEnds`, `gridCharge`, `gridTseitinCNF`,
`4-CNF`) and its degree-3 vertex-split 2-layer grid (`grid3Ends`, `grid3Charge`, `grid3TseitinCNF`,
`3-CNF`), together with degree bounds, odd total diagonal charge, unsatisfiability, and explicit
local incidence-parity identities.
-/

public section

namespace Cslib.Logic.PL.Tseitin

open Finset Cslib.Logic.PL

/-! ### Part 1: The `(2n + 1) × (2n + 1)` 2D grid graph and `4-CNF` Tseitin formula -/

/-- Vertices of the `m × m` 2D grid graph. -/
abbrev GridVertex (m : ℕ) : Type := Fin m × Fin m

/-- Edges of the `m × m` 2D grid graph: `Sum.inl (r, c)` is the horizontal edge between
`(r, c)` and `(r, c + 1)`, and `Sum.inr (r, c)` is the vertical edge between `(r, c)` and
`(r + 1, c)`. -/
abbrev GridEdge (m : ℕ) : Type := (Fin m × Fin (m - 1)) ⊕ (Fin (m - 1) × Fin m)

/-- Endpoint map of the `m × m` 2D grid graph. -/
@[expose] def gridEnds (m : ℕ) : GridEdge m → Sym2 (GridVertex m)
  | .inl (r, c) => s((r, ⟨c.val, by omega⟩), (r, ⟨c.val + 1, by omega⟩))
  | .inr (r, c) => s((⟨r.val, by omega⟩, c), (⟨r.val + 1, by omega⟩, c))

/-- Odd diagonal charge on the `(2n + 1) × (2n + 1)` 2D grid: charge `true` on `(u, u)` and
`false` off the diagonal. -/
@[expose] def gridCharge (n : ℕ) (v : GridVertex (2 * n + 1)) : Bool :=
  decide (v.1 = v.2)

/-- Canonical `4-CNF` Tseitin formula on the `(2n + 1) × (2n + 1)` 2D grid graph with odd
diagonal charge. -/
@[expose] noncomputable def gridTseitinCNF (n : ℕ) : CNF (GridEdge (2 * n + 1)) :=
  CNF.tseitinFormula (gridEnds (2 * n + 1)) (gridCharge n)

/-- Characterization of incidence in `gridEnds m`: since `gridEnds` has no self-loops,
an edge `e` is incident to `v` if and only if `v ∈ gridEnds m e`. -/
theorem mem_incidence_gridEnds_iff {m : ℕ} {v : GridVertex m} {e : GridEdge m} :
    e ∈ Multigraph.incidence (gridEnds m) v ↔ v ∈ gridEnds m e := by
  suffices ¬ (gridEnds m e).IsDiag by simp [Multigraph.incidence, this]
  rcases e with ⟨r, c⟩ | ⟨r, c⟩ <;> simp [gridEnds, Fin.ext_iff]

private theorem mem_dite_singleton_empty {α : Type*} {p : Prop} [Decidable p]
    (a : p → α) (x : α) :
    x ∈ (if h : p then ({a h} : Finset α) else ∅) ↔ ∃ h : p, x = a h := by
  split_ifs <;> simp [*]

private theorem card_dite_singleton_empty_le {α : Type*} {p : Prop} [Decidable p]
    (a : p → α) : #(if h : p then ({a h} : Finset α) else ∅) ≤ 1 := by
  split_ifs <;> simp

private theorem parityOn_dite_singleton_empty {α : Type*} {p : Prop} [Decidable p]
    (a : p → α) (f : α → Bool) :
    parityOn (if h : p then ({a h} : Finset α) else ∅) f = if h : p then f (a h) else false := by
  split_ifs <;> simp

private theorem incidence_gridEnds_eq (m : ℕ) (r c : Fin m) :
    Multigraph.incidence (gridEnds m) (r, c) =
      (if hL : 0 < c.val then {.inl (r, ⟨c.val - 1, by omega⟩)} else ∅) ∪
      (if hR : c.val + 1 < m then {.inl (r, ⟨c.val, by omega⟩)} else ∅) ∪
      (if hU : 0 < r.val then {.inr (⟨r.val - 1, by omega⟩, c)} else ∅) ∪
      (if hD : r.val + 1 < m then {.inr (⟨r.val, by omega⟩, c)} else ∅) := by
  ext e
  rcases e with ⟨r', c'⟩ | ⟨r', c'⟩ <;>
    simp only [mem_incidence_gridEnds_iff, gridEnds, Sym2.mem_iff, Prod.mk.injEq,
      Finset.mem_union, mem_dite_singleton_empty, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
      exists_false, or_false, false_or, exists_prop, Fin.ext_iff] <;>
    grind

/-- Every vertex of the `m × m` 2D grid has degree at most `4`. -/
theorem card_incidence_gridEnds_le (m : ℕ) (v : GridVertex m) :
    #(Multigraph.incidence (gridEnds m) v) ≤ 4 := by
  rcases v with ⟨r, c⟩
  rw [incidence_gridEnds_eq]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (card_dite_singleton_empty_le _) (card_dite_singleton_empty_le _)))
      (card_dite_singleton_empty_le _))) (card_dite_singleton_empty_le _))

private theorem parityOn_eq_true_of_filter_eq_image {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} {f : V → Bool} (g : Fin (2 * n + 1) → V) (hg : Function.Injective g)
    (heq : Finset.univ.filter (fun v : V => f v = true) = Finset.univ.image g) :
    parityOn Finset.univ f = true := by
  rw [parityOn, heq, Finset.card_image_of_injective _ hg, Finset.card_fin]
  simp

/-- Explicit 4-neighbor XOR formula for `parityOn` over the edges incident to `(r, c)` in
`gridEnds m`. -/
theorem parityOn_gridEnds_eq (m : ℕ) (r c : Fin m) (f : GridEdge m → Bool) :
    parityOn (Multigraph.incidence (gridEnds m) (r, c)) f =
      ((if hL : 0 < c.val then f (.inl (r, ⟨c.val - 1, by omega⟩)) else false) ^^
        (if hR : c.val + 1 < m then f (.inl (r, ⟨c.val, by omega⟩)) else false) ^^
        (if hU : 0 < r.val then f (.inr (⟨r.val - 1, by omega⟩, c)) else false) ^^
        (if hD : r.val + 1 < m then f (.inr (⟨r.val, by omega⟩, c)) else false)) := by
  rw [incidence_gridEnds_eq, parityOn_union, parityOn_union, parityOn_union,
    parityOn_dite_singleton_empty, parityOn_dite_singleton_empty,
    parityOn_dite_singleton_empty, parityOn_dite_singleton_empty] <;>
  · rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [Finset.mem_union, mem_dite_singleton_empty] at he1 he2
    grind

/-- The total diagonal charge on the `(2n + 1) × (2n + 1)` 2D grid is odd (`true`). -/
theorem parityOn_gridCharge (n : ℕ) : parityOn Finset.univ (gridCharge n) = true := by
  refine parityOn_eq_true_of_filter_eq_image (fun u : Fin (2 * n + 1) => (u, u))
    (fun _ _ h => (Prod.mk.inj h).1) ?_
  ext ⟨r, c⟩
  simp [gridCharge]

/-- The `4-CNF` 2D grid Tseitin formula `gridTseitinCNF n` is unsatisfiable for every `n`. -/
theorem not_satisfiable_gridTseitinCNF (n : ℕ) : ¬ (gridTseitinCNF n).Satisfiable :=
  CNF.not_satisfiable_tseitinFormula (parityOn_gridCharge n)

/-- Every clause of `gridTseitinCNF n` has width at most `4` (`4-CNF`). -/
theorem width_le_four_gridTseitinCNF {n : ℕ} {c : Clause (GridEdge (2 * n + 1))}
    (hc : c ∈ gridTseitinCNF n) : c.length ≤ 4 :=
  CNF.length_le_of_mem_tseitinFormula (card_incidence_gridEnds_le (2 * n + 1)) hc

/-! ### Part 2: Degree-3 subdivided grid graph and `3-CNF` Tseitin formula -/

/-- Vertices of the degree-3 subdivided `m × m` grid: `(r, c, false)` carries the horizontal edges
and `(r, c, true)` carries the vertical edges, linked by a bridge edge. -/
abbrev Grid3Vertex (m : ℕ) : Type := Fin m × Fin m × Bool

/-- Edges of the degree-3 subdivided `m × m` grid: horizontal/vertical `GridEdge m` edges plus
one bridge edge `Sum.inr (r, c)` per cell. -/
abbrev Grid3Edge (m : ℕ) : Type := GridEdge m ⊕ (Fin m × Fin m)

/-- Endpoint map of the degree-3 subdivided `m × m` grid graph. -/
@[expose] def grid3Ends (m : ℕ) : Grid3Edge m → Sym2 (Grid3Vertex m)
  | .inl (.inl (r, c)) => s((r, ⟨c.val, by omega⟩, false), (r, ⟨c.val + 1, by omega⟩, false))
  | .inl (.inr (r, c)) => s((⟨r.val, by omega⟩, c, true), (⟨r.val + 1, by omega⟩, c, true))
  | .inr (r, c) => s((r, c, false), (r, c, true))

/-- Odd diagonal charge on the degree-3 subdivided `(2n + 1) × (2n + 1)` grid: charge `true` on
`(u, u, false)` and `false` elsewhere. -/
@[expose] def grid3Charge (n : ℕ) : Grid3Vertex (2 * n + 1) → Bool
  | (r, c, b) => decide (r = c ∧ b = false)

/-- Canonical `3-CNF` Tseitin formula on the degree-3 subdivided `(2n + 1) × (2n + 1)` grid. -/
@[expose] noncomputable def grid3TseitinCNF (n : ℕ) : CNF (Grid3Edge (2 * n + 1)) :=
  CNF.tseitinFormula (grid3Ends (2 * n + 1)) (grid3Charge n)

/-- Characterization of incidence in `grid3Ends m`: since `grid3Ends` has no self-loops,
an edge `e` is incident to `v` if and only if `v ∈ grid3Ends m e`. -/
theorem mem_incidence_grid3Ends_iff {m : ℕ} {v : Grid3Vertex m} {e : Grid3Edge m} :
    e ∈ Multigraph.incidence (grid3Ends m) v ↔ v ∈ grid3Ends m e := by
  suffices ¬ (grid3Ends m e).IsDiag by simp [Multigraph.incidence, this]
  rcases e with (⟨r, c⟩ | ⟨r, c⟩) | ⟨r, c⟩ <;> simp [grid3Ends, Fin.ext_iff]

private theorem incidence_grid3Ends_eq (m : ℕ) (r c : Fin m) (b : Bool) :
    Multigraph.incidence (grid3Ends m) (r, c, b) =
      match b with
      | false =>
        (if hL : 0 < c.val then {.inl (.inl (r, ⟨c.val - 1, by omega⟩))} else ∅) ∪
        (if hR : c.val + 1 < m then {.inl (.inl (r, ⟨c.val, by omega⟩))} else ∅) ∪
        {.inr (r, c)}
      | true =>
        (if hU : 0 < r.val then {.inl (.inr (⟨r.val - 1, by omega⟩, c))} else ∅) ∪
        (if hD : r.val + 1 < m then {.inl (.inr (⟨r.val, by omega⟩, c))} else ∅) ∪
        {.inr (r, c)} := by
  ext e
  cases b <;> rcases e with (⟨r', c'⟩ | ⟨r', c'⟩) | ⟨r', c'⟩ <;>
    simp only [mem_incidence_grid3Ends_iff, grid3Ends, Sym2.mem_iff, Prod.mk.injEq,
      Finset.mem_union, Finset.mem_singleton, mem_dite_singleton_empty, Sum.inl.injEq,
      Sum.inr.injEq, reduceCtorEq, exists_false, or_false, false_or, and_false, and_true,
      exists_prop, Fin.ext_iff] <;>
    grind

/-- Explicit 3-neighbor XOR formula for `parityOn` over the edges incident to `(r, c, b)` in
`grid3Ends m`. -/
theorem parityOn_grid3Ends_eq (m : ℕ) (r c : Fin m) (b : Bool) (f : Grid3Edge m → Bool) :
    parityOn (Multigraph.incidence (grid3Ends m) (r, c, b)) f =
      (match b with
      | false =>
        (if hL : 0 < c.val then f (.inl (.inl (r, ⟨c.val - 1, by omega⟩))) else false) ^^
        (if hR : c.val + 1 < m then f (.inl (.inl (r, ⟨c.val, by omega⟩))) else false) ^^
        f (.inr (r, c))
      | true =>
        (if hU : 0 < r.val then f (.inl (.inr (⟨r.val - 1, by omega⟩, c))) else false) ^^
        (if hD : r.val + 1 < m then f (.inl (.inr (⟨r.val, by omega⟩, c))) else false) ^^
        f (.inr (r, c))) := by
  rw [incidence_grid3Ends_eq]
  cases b <;>
    (rw [parityOn_union, parityOn_union, parityOn_dite_singleton_empty,
      parityOn_dite_singleton_empty, parityOn_singleton] <;>
    · rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [Finset.mem_union, Finset.mem_singleton, mem_dite_singleton_empty] at he1 he2
      grind)

/-- Every vertex of the subdivided `m × m` grid has degree at most `3`. -/
theorem card_incidence_grid3Ends_le (m : ℕ) (v : Grid3Vertex m) :
    #(Multigraph.incidence (grid3Ends m) v) ≤ 3 := by
  rcases v with ⟨r, c, b⟩
  rw [incidence_grid3Ends_eq]
  cases b <;>
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (card_dite_singleton_empty_le _) (card_dite_singleton_empty_le _)))
      (Finset.card_singleton _).le)

/-- The total charge on the degree-3 subdivided `(2n + 1) × (2n + 1)` grid is odd (`true`). -/
theorem parityOn_grid3Charge (n : ℕ) : parityOn Finset.univ (grid3Charge n) = true := by
  refine parityOn_eq_true_of_filter_eq_image (fun u : Fin (2 * n + 1) => (u, u, false))
    (fun _ _ h => (Prod.mk.inj h).1) ?_
  ext ⟨r, c, b⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, grid3Charge, decide_eq_true_eq,
    Finset.mem_image, Prod.mk.injEq]
  grind

/-- The `3-CNF` subdivided grid Tseitin formula `grid3TseitinCNF n` is unsatisfiable for every
`n`. -/
theorem not_satisfiable_grid3TseitinCNF (n : ℕ) : ¬ (grid3TseitinCNF n).Satisfiable :=
  CNF.not_satisfiable_tseitinFormula (parityOn_grid3Charge n)

/-- Every clause of `grid3TseitinCNF n` has width at most `3` (`3-CNF`). -/
theorem width_le_three_grid3TseitinCNF {n : ℕ} {c : Clause (Grid3Edge (2 * n + 1))}
    (hc : c ∈ grid3TseitinCNF n) : c.length ≤ 3 :=
  CNF.length_le_of_mem_tseitinFormula (card_incidence_grid3Ends_le (2 * n + 1)) hc

end Cslib.Logic.PL.Tseitin
