/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.CountingPrinciple
public import CslibFrontier.Logics.Propositional.Frege.BoundedDepthTseitin.Grid

/-!
# Diagonal L-Routing from `Count₂(2n + 1)` to Grid Tseitin Formulas

Defines the diagonal L-routing edge-list assignments `gridEdgeList` (for the 2D grid
`gridEnds (2 * n + 1)`) and `grid3EdgeList` (for the degree-3 subdivided grid
`grid3Ends (2 * n + 1)`), and proves their semantic parity and diagonal-coverage properties
under any matching assignment (`IsMatching`) on `CountEdge (2 * n + 1)`.
-/

public section

namespace Cslib.Logic.PL.Tseitin

open Finset Cslib.Logic.PL

/-- Matching (`atMostOne`) condition on a truth assignment `σ : CountEdge (2 * n + 1) → Bool`:
at every vertex `u`, at most one incident `CountEdge` is assigned `true`. -/
@[expose] def IsMatching {n : ℕ} (σ : CountEdge (2 * n + 1) → Bool) : Prop :=
  ∀ u : Fin (2 * n + 1), ∀ e₁ e₂ : CountEdge (2 * n + 1),
    (e₁.val.1 = u ∨ e₁.val.2 = u) → (e₂.val.1 = u ∨ e₂.val.2 = u) → e₁ ≠ e₂ →
    ¬ (σ e₁ = true ∧ σ e₂ = true)

/-- Evaluation of a disjunction of edge variables under a truth assignment `σ`. -/
@[expose] def evalList {n : ℕ} (σ : CountEdge (2 * n + 1) → Bool)
    (ls : List (CountEdge (2 * n + 1))) : Bool :=
  ls.any σ

/-- Horizontal edge list `H(r, c)` for `r ≤ c`: all `CountEdge (2 * n + 1)` edges `{r, v}` with
`c < v`, listed in increasing order of `v`. -/
private def hEdges (n : ℕ) (r : Fin (2 * n + 1)) (c : ℕ) : List (CountEdge (2 * n + 1)) :=
  (List.finRange (2 * n + 1)).filterMap fun v =>
    if _ : r.val ≤ c ∧ c < v.val then
      some (countEdgeOfNe r v (Fin.ne_of_lt (by omega)))
    else none

/-- Vertical edge list `V(r, c)` for `r < c`: all `CountEdge (2 * n + 1)` edges `{u, c}` with
`u ≤ r`, listed in decreasing order of `u`. -/
private def vEdges (n : ℕ) (r : ℕ) (c : Fin (2 * n + 1)) : List (CountEdge (2 * n + 1)) :=
  ((List.finRange (2 * n + 1)).reverse).filterMap fun u =>
    if _ : r < c.val ∧ u.val ≤ r then
      some (countEdgeOfNe u c (Fin.ne_of_lt (by omega)))
    else none

/-- Edge-list assignment for every edge of the `(2n + 1) × (2n + 1)` 2D grid. -/
def gridEdgeList (n : ℕ) : GridEdge (2 * n + 1) → List (CountEdge (2 * n + 1))
  | .inl (r, c) => hEdges n r c.val
  | .inr (r, c) => vEdges n r.val c

/-- Edge-list assignment for every edge of the degree-3 subdivided `(2n + 1) × (2n + 1)` grid. -/
def grid3EdgeList (n : ℕ) : Grid3Edge (2 * n + 1) → List (CountEdge (2 * n + 1))
  | .inl e => gridEdgeList n e
  | .inr (r, c) =>
    if hlt : r.val < c.val then [countEdgeOfNe r c (Fin.ne_of_lt hlt)]
    else if _ : r.val = c.val ∧ 0 < r.val then vEdges n (r.val - 1) c
    else []

/-- Every edge of the `(2n + 1) × (2n + 1)` 2D grid is routed to a disjunction of at most
`2 * n + 1` `CountEdge` variables. -/
theorem length_gridEdgeList_le (n : ℕ) (e : GridEdge (2 * n + 1)) :
    (gridEdgeList n e).length ≤ 2 * n + 1 := by
  rcases e with ⟨r, c⟩ | ⟨r, c⟩ <;>
    exact (List.length_filterMap_le _ _).trans (by simp)

/-- Every edge of the degree-3 subdivided `(2n + 1) × (2n + 1)` grid is routed to a disjunction
of at most `2 * n + 1` `CountEdge` variables. -/
theorem length_grid3EdgeList_le (n : ℕ) (e : Grid3Edge (2 * n + 1)) :
    (grid3EdgeList n e).length ≤ 2 * n + 1 := by
  rcases e with e | ⟨r, c⟩
  · exact length_gridEdgeList_le n e
  · dsimp only [grid3EdgeList]
    split_ifs
    · simp
    · exact (List.length_filterMap_le _ _).trans (by simp)
    · simp

private theorem mem_hEdges_iff {n : ℕ} {r : Fin (2 * n + 1)} {c : ℕ}
    {e : CountEdge (2 * n + 1)} :
    e ∈ hEdges n r c ↔
      ∃ (v : Fin (2 * n + 1)) (h : r.val ≤ c ∧ c < v.val),
        e = countEdgeOfNe r v (Fin.ne_of_lt (Fin.lt_def.mpr (lt_of_le_of_lt h.1 h.2))) := by
  simp only [hEdges, List.mem_filterMap, List.mem_finRange, true_and]
  exact exists_congr fun v => by split_ifs <;> grind

private theorem mem_vEdges_iff {n : ℕ} {r : ℕ} {c : Fin (2 * n + 1)}
    {e : CountEdge (2 * n + 1)} :
    e ∈ vEdges n r c ↔
      ∃ (u : Fin (2 * n + 1)) (h : r < c.val ∧ u.val ≤ r),
        e = countEdgeOfNe u c (Fin.ne_of_lt (Fin.lt_def.mpr (lt_of_le_of_lt h.2 h.1))) := by
  simp only [vEdges, List.mem_filterMap, List.mem_reverse, List.mem_finRange, true_and]
  exact exists_congr fun u => by split_ifs <;> grind

private theorem hEdges_eq_nil {n : ℕ} {r : Fin (2 * n + 1)} {c : ℕ}
    (h : ¬ (r.val ≤ c ∧ c < 2 * n)) : hEdges n r c = [] :=
  List.filterMap_eq_nil_iff.mpr fun v _ => by
    simp only [show ¬ (r.val ≤ c ∧ c < v.val) by omega, ↓reduceDIte]

private theorem vEdges_of_ge {n : ℕ} {r : ℕ} {c : Fin (2 * n + 1)} (h : c.val ≤ r) :
    vEdges n r c = [] :=
  List.filterMap_eq_nil_iff.mpr fun u _ => by
    simp only [show ¬ (r < c.val ∧ u.val ≤ r) by omega, ↓reduceDIte]

private theorem evalList_eq_or_of_mem_iff {n : ℕ} (σ : CountEdge (2 * n + 1) → Bool)
    {x : CountEdge (2 * n + 1)} {l₁ l₂ : List (CountEdge (2 * n + 1))}
    (h : ∀ e, e ∈ l₁ ↔ e = x ∨ e ∈ l₂) :
    evalList σ l₁ = (σ x || evalList σ l₂) := by
  rw [Bool.eq_iff_iff]
  simp only [evalList, Bool.or_eq_true, List.any_eq_true, h]
  grind

private theorem evalList_hEdges_step {n : ℕ} (σ : CountEdge (2 * n + 1) → Bool)
    {r c : Fin (2 * n + 1)} (hrc : r.val < c.val) :
    evalList σ (hEdges n r (c.val - 1)) =
      (σ (countEdgeOfNe r c (Fin.ne_of_lt hrc)) || evalList σ (hEdges n r c.val)) :=
  evalList_eq_or_of_mem_iff σ fun e => by
    simp only [mem_hEdges_iff]
    refine ⟨fun ⟨v, hv, h⟩ => ?_, fun h => ?_⟩
    · rcases eq_or_ne v c with rfl | hvc
      · exact Or.inl h
      · exact Or.inr ⟨v, ⟨hrc.le, by grind⟩, h⟩
    · rcases h with rfl | ⟨v, hv, rfl⟩
      · exact ⟨c, ⟨by omega, by omega⟩, rfl⟩
      · exact ⟨v, ⟨by omega, by omega⟩, rfl⟩

private theorem evalList_vEdges_step {n : ℕ} (σ : CountEdge (2 * n + 1) → Bool)
    {r c : Fin (2 * n + 1)} (hrc : r.val < c.val) :
    evalList σ (vEdges n r.val c) =
      (σ (countEdgeOfNe r c (Fin.ne_of_lt hrc)) ||
        evalList σ (if 0 < r.val then vEdges n (r.val - 1) c else [])) :=
  evalList_eq_or_of_mem_iff σ fun e => by
    split_ifs with h0 <;> simp only [mem_vEdges_iff, List.not_mem_nil, or_false]
    · refine ⟨fun ⟨u, hu, h⟩ => ?_, fun h => ?_⟩
      · rcases eq_or_ne u r with rfl | hur
        · exact Or.inl h
        · exact Or.inr ⟨u, ⟨by omega, by grind⟩, h⟩
      · rcases h with rfl | ⟨u, hu, rfl⟩
        · exact ⟨r, ⟨hrc, le_rfl⟩, rfl⟩
        · exact ⟨u, ⟨hrc, by omega⟩, rfl⟩
    · refine ⟨fun ⟨u, hu, h⟩ => ?_, fun h => h ▸ ⟨r, ⟨hrc, le_rfl⟩, rfl⟩⟩
      obtain rfl : u = r := Fin.ext (by omega)
      exact h

private theorem mem_hEdges_or_vEdges_diag {n : ℕ} (u v : Fin (2 * n + 1)) (huv : u ≠ v) :
    countEdgeOfNe u v huv ∈
      hEdges n u u.val ++ (if 0 < u.val then vEdges n (u.val - 1) u else []) := by
  rw [List.mem_append]
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · exact Or.inl (mem_hEdges_iff.mpr ⟨v, ⟨le_rfl, hlt⟩, rfl⟩)
  · have h0 : 0 < u.val := by omega
    simp only [h0, ↓reduceIte]
    exact Or.inr (mem_vEdges_iff.mpr ⟨v, ⟨by omega, by omega⟩, countEdgeOfNe_comm huv⟩)

private theorem countEdgeOfNe_incident_left {m : ℕ} {u v : Fin m} (h : u ≠ v) :
    (countEdgeOfNe u v h).val.1 = u ∨ (countEdgeOfNe u v h).val.2 = u := by
  unfold countEdgeOfNe
  split_ifs <;> simp

private theorem countEdgeOfNe_incident_right {m : ℕ} {u v : Fin m} (h : u ≠ v) :
    (countEdgeOfNe u v h).val.1 = v ∨ (countEdgeOfNe u v h).val.2 = v :=
  countEdgeOfNe_comm h ▸ countEdgeOfNe_incident_left h.symm

private theorem hEdges_incident {n : ℕ} {r : Fin (2 * n + 1)} {c : ℕ}
    {e : CountEdge (2 * n + 1)} (he : e ∈ hEdges n r c) :
    e.val.1 = r ∨ e.val.2 = r := by
  obtain ⟨_, _, rfl⟩ := mem_hEdges_iff.mp he
  exact countEdgeOfNe_incident_left _

private theorem vEdges_incident {n : ℕ} {r : ℕ} {c : Fin (2 * n + 1)}
    {e : CountEdge (2 * n + 1)} (he : e ∈ vEdges n r c) :
    e.val.1 = c ∨ e.val.2 = c := by
  obtain ⟨_, _, rfl⟩ := mem_vEdges_iff.mp he
  exact countEdgeOfNe_incident_right _

private theorem mem_ite_vEdges_incident {n : ℕ} {p : Prop} [Decidable p] {r : ℕ}
    {c : Fin (2 * n + 1)} {e : CountEdge (2 * n + 1)}
    (he : e ∈ if p then vEdges n r c else []) : e.val.1 = c ∨ e.val.2 = c := by
  split_ifs at he
  · exact vEdges_incident he
  · cases he

private theorem hEdges_disjoint_vEdges_diag {n : ℕ} (u : Fin (2 * n + 1))
    {e₁ e₂ : CountEdge (2 * n + 1)}
    (h1 : e₁ ∈ hEdges n u u.val)
    (h2 : e₂ ∈ (if 0 < u.val then vEdges n (u.val - 1) u else [])) :
    e₁ ≠ e₂ := by
  obtain ⟨_, ⟨_, _⟩, rfl⟩ := mem_hEdges_iff.mp h1
  split_ifs at h2 with h0
  · obtain ⟨_, ⟨_, _⟩, rfl⟩ := mem_vEdges_iff.mp h2
    intro hEq
    rcases (countEdgeOfNe_eq_iff _ _).mp hEq with ⟨_, _⟩ | ⟨_, _⟩ <;> grind
  · cases h2

private theorem not_mem_hEdges_self {n : ℕ} {r c : Fin (2 * n + 1)} (hrc : r.val < c.val) :
    countEdgeOfNe r c (Fin.ne_of_lt hrc) ∉ hEdges n r c.val := by
  intro hm
  obtain ⟨_, ⟨_, _⟩, hEq⟩ := mem_hEdges_iff.mp hm
  rcases (countEdgeOfNe_eq_iff _ _).mp hEq with ⟨_, _⟩ | ⟨_, _⟩ <;> grind

private theorem not_mem_vEdges_self {n : ℕ} {r c : Fin (2 * n + 1)} (hrc : r.val < c.val) :
    countEdgeOfNe r c (Fin.ne_of_lt hrc) ∉
      (if 0 < r.val then vEdges n (r.val - 1) c else []) := by
  split_ifs with h0
  · intro hm
    obtain ⟨_, ⟨_, _⟩, hEq⟩ := mem_vEdges_iff.mp hm
    rcases (countEdgeOfNe_eq_iff _ _).mp hEq with ⟨_, _⟩ | ⟨_, _⟩ <;> grind
  · simp

private theorem evalList_singleton {n : ℕ} (σ : CountEdge (2 * n + 1) → Bool)
    (e : CountEdge (2 * n + 1)) : evalList σ [e] = σ e := by
  simp [evalList]

private theorem evalList_ite_nil {n : ℕ} (σ : CountEdge (2 * n + 1) → Bool)
    (p : Prop) [Decidable p] (ls : List (CountEdge (2 * n + 1))) :
    (if p then evalList σ ls else false) = evalList σ (if p then ls else []) := by
  split_ifs <;> rfl

private theorem ite_evalList_hEdges {n : ℕ} (σ : CountEdge (2 * n + 1) → Bool)
    (r c : Fin (2 * n + 1)) :
    (if c.val + 1 < 2 * n + 1 then evalList σ (hEdges n r c.val) else false) =
      evalList σ (hEdges n r c.val) := by
  split_ifs
  · rfl
  · exact (congrArg (evalList σ) (hEdges_eq_nil (by omega))).symm

private theorem ite_evalList_vEdges {n : ℕ} (σ : CountEdge (2 * n + 1) → Bool)
    (r c : Fin (2 * n + 1)) :
    (if r.val + 1 < 2 * n + 1 then evalList σ (vEdges n r.val c) else false) =
      evalList σ (vEdges n r.val c) := by
  split_ifs
  · rfl
  · exact (congrArg (evalList σ) (vEdges_of_ge (by omega))).symm

private theorem not_both_edge_evalList {n : ℕ} {σ : CountEdge (2 * n + 1) → Bool}
    (hatMost : IsMatching σ)
    {u : Fin (2 * n + 1)} {x : CountEdge (2 * n + 1)} (hx : x.val.1 = u ∨ x.val.2 = u)
    {ls : List (CountEdge (2 * n + 1))} (hls : ∀ e ∈ ls, e.val.1 = u ∨ e.val.2 = u)
    (hnot : x ∉ ls) :
    ¬ (σ x = true ∧ evalList σ ls = true) := by
  rintro ⟨hsx, hls'⟩
  obtain ⟨e, he, hse⟩ := List.any_eq_true.mp hls'
  exact hatMost u x e hx (hls e he) (fun hEq => hnot (hEq ▸ he)) ⟨hsx, hse⟩

private theorem not_both_countEdge_hEdges {n : ℕ} {σ : CountEdge (2 * n + 1) → Bool}
    (hatMost : IsMatching σ) {r c : Fin (2 * n + 1)} (hrc : r.val < c.val) :
    ¬ (σ (countEdgeOfNe r c (Fin.ne_of_lt hrc)) = true ∧ evalList σ (hEdges n r c.val) = true) :=
  not_both_edge_evalList hatMost (countEdgeOfNe_incident_left _)
    (fun _ he => hEdges_incident he) (not_mem_hEdges_self hrc)

private theorem not_both_countEdge_vEdges {n : ℕ} {σ : CountEdge (2 * n + 1) → Bool}
    (hatMost : IsMatching σ) {r c : Fin (2 * n + 1)} (hrc : r.val < c.val) :
    ¬ (σ (countEdgeOfNe r c (Fin.ne_of_lt hrc)) = true ∧
      evalList σ (if 0 < r.val then vEdges n (r.val - 1) c else []) = true) :=
  not_both_edge_evalList hatMost (countEdgeOfNe_incident_right _)
    (fun _ => mem_ite_vEdges_incident) (not_mem_vEdges_self hrc)

/-- Recover a canonical `countEdgeOfNe u v huv` representation from any `CountEdge` incident to
`u`. -/
theorem exists_countEdgeOfNe_of_incident {m : ℕ} {u : Fin m}
    (e : CountEdge m) (he : e.val.1 = u ∨ e.val.2 = u) :
    ∃ (v : Fin m) (huv : u ≠ v), countEdgeOfNe u v huv = e := by
  rcases he with h1 | h2
  · exact ⟨e.val.2, h1 ▸ e.property.ne,
      (countEdgeOfNe_eq_edge_iff _ e).mpr (Or.inl ⟨h1.symm, rfl⟩)⟩
  · exact ⟨e.val.1, h2 ▸ e.property.ne.symm,
      (countEdgeOfNe_eq_edge_iff _ e).mpr (Or.inr ⟨h2.symm, rfl⟩)⟩

private theorem diag_xor_evalList_eq_true {n : ℕ} {σ : CountEdge (2 * n + 1) → Bool}
    (hatMost : IsMatching σ) (r : Fin (2 * n + 1))
    (hex : ∃ e, (e.val.1 = r ∨ e.val.2 = r) ∧ σ e = true) :
    (evalList σ (hEdges n r r.val) ^^
      evalList σ (if 0 < r.val then vEdges n (r.val - 1) r else [])) = true := by
  obtain ⟨e₀, he₀_inc, he₀_true⟩ := hex
  obtain ⟨v, hne, rfl⟩ := exists_countEdgeOfNe_of_incident e₀ he₀_inc
  have hor : evalList σ (hEdges n r r.val) = true ∨
      evalList σ (if 0 < r.val then vEdges n (r.val - 1) r else []) = true :=
    (List.mem_append.mp (mem_hEdges_or_vEdges_diag r v hne)).imp
      (fun hm => List.any_eq_true.mpr ⟨_, hm, he₀_true⟩)
      (fun hm => List.any_eq_true.mpr ⟨_, hm, he₀_true⟩)
  have hnotBoth : ¬ (evalList σ (hEdges n r r.val) = true ∧
      evalList σ (if 0 < r.val then vEdges n (r.val - 1) r else []) = true) := by
    rintro ⟨h1, h2⟩
    obtain ⟨e₁, he₁, hs₁⟩ := List.any_eq_true.mp h1
    obtain ⟨e₂, he₂, hs₂⟩ := List.any_eq_true.mp h2
    exact hatMost r e₁ e₂ (hEdges_incident he₁) (mem_ite_vEdges_incident he₂)
      (hEdges_disjoint_vEdges_diag r he₁ he₂) ⟨hs₁, hs₂⟩
  grind

private theorem evalList_hEdges_pred_eq_false {n : ℕ} (σ : CountEdge (2 * n + 1) → Bool)
    {r c : Fin (2 * n + 1)} (h : c.val ≤ r.val) :
    evalList σ (if 0 < c.val then hEdges n r (c.val - 1) else []) = false := by
  split_ifs
  · exact congrArg (evalList σ) (hEdges_eq_nil (by omega))
  · rfl

private theorem evalList_vEdges_pred_eq_false {n : ℕ} (σ : CountEdge (2 * n + 1) → Bool)
    {r c : Fin (2 * n + 1)} (h : c.val < r.val) :
    evalList σ (if 0 < r.val then vEdges n (r.val - 1) c else []) = false := by
  split_ifs
  · exact congrArg (evalList σ) (vEdges_of_ge (by omega))
  · rfl

/-- Under any matching assignment `σ`, the parity of `evalList σ` across all edges incident to any
vertex of the 2D grid equals `gridCharge n v`, given a `σ`-true edge at diagonal vertices. -/
private theorem parityOn_gridEnds_evalList {n : ℕ} {σ : CountEdge (2 * n + 1) → Bool}
    (hatMost : IsMatching σ) (v : GridVertex (2 * n + 1))
    (hdiag : v.1 = v.2 → ∃ e, (e.val.1 = v.1 ∨ e.val.2 = v.1) ∧ σ e = true) :
    parityOn (Multigraph.incidence (gridEnds (2 * n + 1)) v)
      (fun e => evalList σ (gridEdgeList n e)) = gridCharge n v := by
  rcases v with ⟨r, c⟩
  rw [parityOn_gridEnds_eq]
  simp only [gridEdgeList, dite_eq_ite, ite_evalList_hEdges, ite_evalList_vEdges]
  simp only [evalList_ite_nil]
  rcases lt_trichotomy r.val c.val with hrc | hrc | hrc
  · have hc0 : 0 < c.val := by omega
    have hne : r ≠ c := Fin.ne_of_lt hrc
    simp only [hc0, ↓reduceIte, evalList_hEdges_step σ hrc, evalList_vEdges_step σ hrc,
      gridCharge, hne, decide_false]
    have := not_both_countEdge_hEdges hatMost hrc
    have := not_both_countEdge_vEdges hatMost hrc
    grind
  · obtain rfl : r = c := Fin.ext hrc
    rw [evalList_hEdges_pred_eq_false σ le_rfl, vEdges_of_ge le_rfl]
    simpa only [evalList, List.any_nil, Bool.false_xor, Bool.xor_false, gridCharge,
      decide_true] using diag_xor_evalList_eq_true hatMost r (hdiag rfl)
  · have hne : r ≠ c := Fin.ne_of_gt hrc
    rw [evalList_hEdges_pred_eq_false σ hrc.le, evalList_vEdges_pred_eq_false σ hrc,
      hEdges_eq_nil (by omega), vEdges_of_ge hrc.le]
    simp [evalList, gridCharge, hne]

/-- Same parity identity on the degree-3 subdivided `(2n + 1) × (2n + 1)` grid. -/
private theorem parityOn_grid3Ends_evalList {n : ℕ} {σ : CountEdge (2 * n + 1) → Bool}
    (hatMost : IsMatching σ) (v : Grid3Vertex (2 * n + 1))
    (hdiag : v.1 = v.2.1 ∧ v.2.2 = false →
      ∃ e, (e.val.1 = v.1 ∨ e.val.2 = v.1) ∧ σ e = true) :
    parityOn (Multigraph.incidence (grid3Ends (2 * n + 1)) v)
      (fun e => evalList σ (grid3EdgeList n e)) = grid3Charge n v := by
  rcases v with ⟨r, c, b⟩
  rw [parityOn_grid3Ends_eq]
  cases b
  · simp only [grid3EdgeList, gridEdgeList, dite_eq_ite, ite_evalList_hEdges]
    simp only [evalList_ite_nil]
    rcases lt_trichotomy r.val c.val with hrc | hrc | hrc
    · have hc0 : 0 < c.val := by omega
      have hne : r ≠ c := Fin.ne_of_lt hrc
      simp only [hc0, ↓reduceIte, evalList_hEdges_step σ hrc, hrc, ↓reduceDIte, evalList_singleton,
        grid3Charge, hne, false_and, decide_false]
      have := not_both_countEdge_hEdges hatMost hrc
      by_cases hx : σ (countEdgeOfNe r c hne) = true <;> grind
    · obtain rfl : r = c := Fin.ext hrc
      rw [evalList_hEdges_pred_eq_false σ le_rfl]
      simpa only [Bool.false_xor, grid3Charge, and_self, decide_true, lt_irrefl, ↓reduceDIte,
        true_and] using diag_xor_evalList_eq_true hatMost r (hdiag ⟨rfl, rfl⟩)
    · have hne : r ≠ c := Fin.ne_of_gt hrc
      rw [evalList_hEdges_pred_eq_false σ hrc.le, hEdges_eq_nil (by omega)]
      simp [evalList, grid3Charge, hne, show ¬ r.val < c.val by omega,
        show r.val ≠ c.val by omega]
  · simp only [grid3EdgeList, gridEdgeList, grid3Charge, Bool.true_eq_false, and_false,
      decide_false, dite_eq_ite, ite_evalList_vEdges]
    simp only [evalList_ite_nil]
    rcases lt_trichotomy r.val c.val with hrc | hrc | hrc
    · simp only [evalList_vEdges_step σ hrc, hrc, ↓reduceDIte, evalList_singleton]
      have := not_both_countEdge_vEdges hatMost hrc
      by_cases hx : σ (countEdgeOfNe r c (Fin.ne_of_lt hrc)) = true <;> grind
    · obtain rfl : r = c := Fin.ext hrc
      rw [vEdges_of_ge le_rfl]
      simp [evalList]
    · rw [evalList_vEdges_pred_eq_false σ hrc, vEdges_of_ge hrc.le]
      simp [evalList, show ¬ r.val < c.val by omega, show r.val ≠ c.val by omega]

/-- Diagonal-coverage and matching-parity property of `gridEdgeList n` on `gridEnds (2 * n + 1)`. -/
theorem grid_routing_hpar (n : ℕ) (σ : CountEdge (2 * n + 1) → Bool)
    (hatMost : IsMatching σ) (v : GridVertex (2 * n + 1)) :
    (gridCharge n v = true → ∃ u : Fin (2 * n + 1),
      ∀ (w : Fin (2 * n + 1)) (h : u ≠ w),
        ∃ e ∈ Multigraph.incidence (gridEnds (2 * n + 1)) v,
          countEdgeOfNe u w h ∈ gridEdgeList n e) ∧
    ((gridCharge n v = true →
        ∃ e ∈ Multigraph.incidence (gridEnds (2 * n + 1)) v, evalList σ (gridEdgeList n e) = true) →
      parityOn (Multigraph.incidence (gridEnds (2 * n + 1)) v)
        (fun e => evalList σ (gridEdgeList n e)) = gridCharge n v) := by
  refine ⟨fun hχ => ?_, fun hex => ?_⟩
  · rcases v with ⟨r, c⟩
    obtain rfl : r = c := by simpa [gridCharge] using hχ
    refine ⟨r, fun w hrw => ?_⟩
    rcases List.mem_append.mp (mem_hEdges_or_vEdges_diag r w hrw) with hH | hV
    · obtain ⟨_, ⟨_, _⟩, _⟩ := mem_hEdges_iff.mp hH
      refine ⟨.inl (r, ⟨r.val, by omega⟩), ?_, hH⟩
      rw [mem_incidence_gridEnds_iff]
      simp [gridEnds]
    · split_ifs at hV with hr0
      · refine ⟨.inr (⟨r.val - 1, by omega⟩, r), ?_, hV⟩
        rw [mem_incidence_gridEnds_iff]
        simp only [gridEnds, Sym2.mem_iff, Prod.mk.injEq, Fin.ext_iff]
        grind
      · cases hV
  · refine parityOn_gridEnds_evalList hatMost v fun hrc => ?_
    obtain ⟨e, he_inc, he_ev⟩ := hex (by simp [gridCharge, hrc])
    obtain ⟨x, hx_mem, hx_true⟩ := List.any_eq_true.mp he_ev
    rw [mem_incidence_gridEnds_iff] at he_inc
    rcases v with ⟨r, c⟩
    obtain rfl : r = c := hrc
    rcases e with ⟨r', c'⟩ | ⟨r', c'⟩ <;>
      simp only [gridEnds, Sym2.mem_iff, Prod.mk.injEq] at he_inc
    · exact ⟨x, (by grind : r' = r) ▸ hEdges_incident hx_mem, hx_true⟩
    · exact ⟨x, (by grind : c' = r) ▸ vEdges_incident hx_mem, hx_true⟩

/-- Diagonal-coverage and matching-parity property of `grid3EdgeList n` on
`grid3Ends (2 * n + 1)`. -/
theorem grid3_routing_hpar (n : ℕ) (σ : CountEdge (2 * n + 1) → Bool)
    (hatMost : IsMatching σ) (v : Grid3Vertex (2 * n + 1)) :
    (grid3Charge n v = true → ∃ u : Fin (2 * n + 1),
      ∀ (w : Fin (2 * n + 1)) (h : u ≠ w),
        ∃ e ∈ Multigraph.incidence (grid3Ends (2 * n + 1)) v,
          countEdgeOfNe u w h ∈ grid3EdgeList n e) ∧
    ((grid3Charge n v = true →
        ∃ e ∈ Multigraph.incidence (grid3Ends (2 * n + 1)) v,
          evalList σ (grid3EdgeList n e) = true) →
      parityOn (Multigraph.incidence (grid3Ends (2 * n + 1)) v)
        (fun e => evalList σ (grid3EdgeList n e)) = grid3Charge n v) := by
  refine ⟨fun hχ => ?_, fun hex => ?_⟩
  · rcases v with ⟨r, c, b⟩
    obtain ⟨rfl, rfl⟩ : r = c ∧ b = false := by simpa [grid3Charge] using hχ
    refine ⟨r, fun w hrw => ?_⟩
    rcases List.mem_append.mp (mem_hEdges_or_vEdges_diag r w hrw) with hH | hV
    · obtain ⟨_, ⟨_, _⟩, _⟩ := mem_hEdges_iff.mp hH
      refine ⟨.inl (.inl (r, ⟨r.val, by omega⟩)), ?_, hH⟩
      rw [mem_incidence_grid3Ends_iff]
      simp [grid3Ends]
    · split_ifs at hV with hr0
      · refine ⟨.inr (r, r), ?_,
          by simpa only [grid3EdgeList, lt_irrefl, ↓reduceDIte, true_and, hr0] using hV⟩
        rw [mem_incidence_grid3Ends_iff]
        simp [grid3Ends]
      · cases hV
  · refine parityOn_grid3Ends_evalList hatMost v fun hrc => ?_
    rcases v with ⟨r, c, b⟩
    obtain ⟨rfl, rfl⟩ : r = c ∧ b = false := hrc
    obtain ⟨e, he_inc, he_ev⟩ := hex (by simp [grid3Charge])
    obtain ⟨x, hx_mem, hx_true⟩ := List.any_eq_true.mp he_ev
    rw [mem_incidence_grid3Ends_iff] at he_inc
    rcases e with (⟨r', c'⟩ | ⟨r', c'⟩) | ⟨r', c'⟩ <;>
      simp only [grid3Ends, Sym2.mem_iff, Prod.mk.injEq] at he_inc
    · exact ⟨x, (by grind : r' = r) ▸ hEdges_incident hx_mem, hx_true⟩
    · simp at he_inc
    · obtain ⟨rfl, rfl⟩ : r' = r ∧ c' = r := by grind
      simp only [grid3EdgeList, lt_irrefl, ↓reduceDIte, true_and] at hx_mem
      exact ⟨x, mem_ite_vEdges_incident hx_mem, hx_true⟩

end Cslib.Logic.PL.Tseitin
