/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescentTourBounds
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescentVisit
public import Mathlib.Order.Prod.Lex.Basic

/-!
# The rank of the groups of a descent

The procedures of the descent call each other along the groups of the rows: the route of a group
visits the nodes below it, the edge procedure at such a node calls the row procedures at the group
of the node, and those of a child row run at a smaller budget. The rank of a group orders these
calls: first the budget of its row, then the groups of the row from the last one to the first.
The edge procedure at a node works at the rank of the group that the node belongs to
(`PositionDescent.eRank`): the group of its record or term, the group before a walk, or the group
of the parent record at the first walk of a child row. Every node below a group has a rank at most
that of the group, and the route that a walk node calls has a smaller rank than the node.

## Main definitions

* `PositionDescent.rowBudget`: the budget of the row of some records.
* `PositionDescent.gRank`: the rank of a group of the row of some records.
* `PositionDescent.eRank`: the rank at which the edge procedure works at a node.
* `PositionDescent.routesBack`: the nodes whose predecessor step runs the inverse route.

## Main results

* `PositionDescent.gRank_lt_eRank_walk`: the route called at a walk node has a smaller rank.
* `PositionDescent.eRank_le_of_below`: the nodes below a group have at most its rank.
* `PositionDescent.eRank_lt_of_below`: those whose predecessor step runs the inverse route have a
  smaller rank, except the entry nodes of the group.
* `PositionDescent.eRank_le_root`: the legal nodes have at most the rank of the root.
* `PositionDescent.parentRank_lt_gRank`: the root of a tour from a row of smaller budget ranks
  below the groups of a row.
-/

@[expose] public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

namespace PositionDescent

variable {ρ σ : Type*} {D : PositionDescent ρ σ} {root : ρ} {budget : ρ → ℕ}

variable (D root budget) in
/-- The budget of the row of the records, or `0`. -/
def rowBudget (rs : List Record) : ℕ := (D.row root rs).elim 0 budget

variable (D root budget) in
/-- **The rank of the group `ℓ` of the row of the records `rs`**: the budget of the row, then the
groups of the row from the last one to the first. -/
def gRank (rs : List Record) (ℓ : ℕ) : ℕ ×ₗ ℕ :=
  toLex (D.rowBudget root budget rs, (D.row root rs).elim 0 D.groups - ℓ)

variable (D root budget) in
/-- The rank of the group of the top record of `rs` in the row below it, or a rank above every
group of the root if there is no record. -/
def parentRank : List Record → ℕ ×ₗ ℕ
  | [] => toLex (budget root, D.groups root + 1)
  | r :: rs => D.gRank root budget rs r.code

variable (D root budget) in
/-- **The rank at which the edge procedure works at a node**: that of the group of its record or
term, of the group before a walk, and that of the parent record (`PositionDescent.parentRank`)
at the first walk of a row and at its end. -/
def eRank : Node → ℕ ×ₗ ℕ
  | .walk rs 0 _ | .done rs => D.parentRank root budget rs
  | .walk rs (ℓ + 1) _ => D.gRank root budget rs ℓ
  | .chosen rs ℓ _ | .pop rs ℓ _ => D.gRank root budget rs ℓ
  | .arrived rs r => D.gRank root budget rs r.code
  | .start _ => D.gRank root budget [] 0

/-- The nodes whose predecessor step runs the inverse route of a group: the walks after the first
group of a row and the chosen nodes. The edge procedure at them ranks the predecessor step above
the inverse route. -/
def routesBack : Node → Bool
  | .walk _ (_ + 1) _ | .chosen _ _ _ => true
  | _ => false

variable {slack : ρ → ℕ → ℕ} {α : ℕ} (hB : D.Budgeted budget slack α)
include hB

/-- A child row has a smaller budget than the row of its record. -/
theorem rowBudget_cons_lt {r : Record} {rs : List Record} (hs : D.Stack root (r :: rs))
    (h : (D.row root (r :: rs)).isSome) :
    D.rowBudget root budget (r :: rs) < D.rowBudget root budget rs := by
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨l, hl, q, hq⟩ := row_cons_eq_some.mp hc'
  obtain ⟨c, hc, hlc⟩ := Option.bind_eq_some_iff.mp hl
  have hok := hs.2 c hc
  have := hB.child_le hlc hq
  have := hB.slack_pos hok.1
  simp only [rowBudget, hc, hc', Option.elim]
  omega

omit hB in
/-- The row below the top record of a replayed row is replayed. -/
private theorem row_tail_isSome {r : Record} {rs : List Record}
    (h : (D.row root (r :: rs)).isSome) :
    (D.row root rs).isSome := by
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨l, hl, -⟩ := row_cons_eq_some.mp hc'
  obtain ⟨c, hc, -⟩ := Option.bind_eq_some_iff.mp hl
  exact Option.isSome_iff_exists.mpr ⟨c, hc⟩

/-- The rows of the records opened on top of `rs` have smaller budgets than the row of `rs`. -/
theorem rowBudget_append_lt {e : List Record} {r : Record} {rs : List Record}
    (hs : D.Stack root (e ++ r :: rs)) (h : (D.row root (e ++ r :: rs)).isSome) :
    D.rowBudget root budget (e ++ r :: rs) < D.rowBudget root budget rs := by
  induction e with
  | nil => exact rowBudget_cons_lt hB hs h
  | cons r' e ih => exact (rowBudget_cons_lt hB hs h).trans (ih hs.1 (row_tail_isSome h))

/-- The groups of the rows of a replayed stack have at most the rank of the root above all its
groups. -/
theorem gRank_le_root {rs : List Record} {ℓ : ℕ} (hs : D.Stack root rs)
    (h : (D.row root rs).isSome) : D.gRank root budget rs ℓ ≤ D.parentRank root budget [] := by
  rcases List.eq_nil_or_concat rs with rfl | ⟨e, r, rfl⟩
  · refine Prod.Lex.toLex_le_toLex.mpr (.inr ⟨by simp [rowBudget, row], ?_⟩)
    simp only [row, Option.elim]
    omega
  · have := rowBudget_append_lt hB (rs := []) (e := e) (r := r) (by simpa using hs)
      (by simpa using h)
    exact (Prod.Lex.toLex_lt_toLex.mpr (.inl (by simpa [rowBudget, row] using this))).le

/-- The route that the step calls at a legal walk node has a smaller rank than the node. -/
theorem gRank_lt_eRank_walk {rs : List Record} {ℓ o : ℕ} (hk : D.NodeLegal root (.walk rs ℓ o)) :
    D.gRank root budget rs ℓ < D.eRank root budget (.walk rs ℓ o) := by
  obtain ⟨hs, c, hc, hℓ, -⟩ := hk
  rcases ℓ with _ | ℓ
  · rcases rs with _ | ⟨r, rs⟩
    · obtain rfl : root = c := Option.some.inj hc
      exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨by simp [rowBudget, row], by simp [row]⟩)
    · exact Prod.Lex.toLex_lt_toLex.mpr (.inl (rowBudget_cons_lt hB hs (by simp [hc])))
  · refine Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl, ?_⟩)
    simp only [hc, Option.elim]
    omega

/-- **The nodes below a group have at most its rank**: those of its row at that group or later
ones, and those of the rows opened there at smaller budgets, or at the group of their record. -/
theorem eRank_le_of_below {rs : List Record} {ℓ : ℕ} {k : Node} (hk : D.NodeLegal root k)
    (hb : Below rs ℓ k) : D.eRank root budget k ≤ D.gRank root budget rs ℓ := by
  have hg : ∀ {ℓ'}, ℓ ≤ ℓ' → D.gRank root budget rs ℓ' ≤ D.gRank root budget rs ℓ := fun h =>
    Prod.Lex.toLex_le_toLex.mpr (.inr ⟨rfl, by omega⟩)
  have hlow : ∀ {rs' : List Record} {ℓ' : ℕ}, Ext rs ℓ rs' → D.Stack root rs' →
      (D.row root rs').isSome → D.gRank root budget rs' ℓ' ≤ D.gRank root budget rs ℓ := by
    rintro rs' ℓ' ⟨e, r, rfl, -⟩ hs h
    exact (Prod.Lex.toLex_lt_toLex.mpr (.inl (rowBudget_append_lt hB hs h))).le
  have hpar : ∀ {rs' : List Record}, Ext rs ℓ rs' → D.Stack root rs' →
      (D.row root rs').isSome → D.parentRank root budget rs' ≤ D.gRank root budget rs ℓ := by
    rintro rs' ⟨e, r, rfl, hr⟩ hs h
    rcases e with _ | ⟨r', e⟩
    · exact hg hr
    · exact hlow ⟨e, r, rfl, hr⟩ hs.1 (row_tail_isSome h)
  obtain ⟨c, hc⟩ := row_records hk
  have hsome : (D.row root k.records).isSome := by simp [hc]
  cases k with
  | start => exact hb.elim
  | walk rs' ℓ' o =>
    rcases hb with ⟨rfl, hℓ⟩ | hx
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hℓ
      exact hg (ℓ' := ℓ + m) (by omega)
    · rcases ℓ' with _ | ℓ'
      · exact hpar hx hk.1 hsome
      · exact hlow hx hk.1 hsome
  | chosen rs' ℓ' e | pop rs' ℓ' e =>
    rcases hb with ⟨rfl, hℓ⟩ | hx
    · exact hg hℓ
    · exact hlow hx hk.1 hsome
  | arrived rs' r =>
    rcases hb with ⟨rfl, hℓ⟩ | hx
    · exact hg hℓ
    · exact hlow hx hk.1 hsome
  | done rs' => exact hpar hb hk.1 hsome

/-- **The nodes below a group that run the inverse route have a smaller rank**, except the entry
nodes of the group (`PositionDescent.Entry`): their inverse route is that of a later group of the
row, or of a row opened there at a smaller budget. -/
theorem eRank_lt_of_below {rs : List Record} {ℓ : ℕ} {k : Node} (hk : D.NodeLegal root k)
    (hb : Below rs ℓ k) (he : ¬ Entry rs ℓ k) (hr : routesBack k = true) :
    D.eRank root budget k < D.gRank root budget rs ℓ := by
  have hlow : ∀ {rs' : List Record} {ℓ' : ℕ}, Ext rs ℓ rs' → D.Stack root rs' →
      (D.row root rs').isSome → D.gRank root budget rs' ℓ' < D.gRank root budget rs ℓ := by
    rintro rs' ℓ' ⟨e, r, rfl, -⟩ hs h
    exact Prod.Lex.toLex_lt_toLex.mpr (.inl (rowBudget_append_lt hB hs h))
  obtain ⟨c, hc⟩ := row_records hk
  have hsome : (D.row root k.records).isSome := by simp [hc]
  cases k with
  | walk rs' ℓ' o =>
    rcases ℓ' with _ | ℓ'
    · simp [routesBack] at hr
    obtain ⟨hst, c', hc', hℓ', -⟩ := hk
    rcases hb with ⟨rfl, hℓ⟩ | hx
    · have hne : ℓ' ≠ ℓ := fun h => he ⟨rfl, h⟩
      refine Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl, ?_⟩)
      simp only [hc', Option.elim]
      omega
    · exact hlow hx hst hsome
  | chosen rs' ℓ' e =>
    obtain ⟨hst, c', hc', hℓ', -⟩ := hk
    rcases hb with ⟨rfl, hℓ⟩ | hx
    · have hne : ℓ' ≠ ℓ := fun h => he ⟨rfl, h⟩
      refine Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl, ?_⟩)
      simp only [hc', Option.elim]
      omega
    · exact hlow hx hst hsome
  | _ => simp [routesBack] at hr

/-- **The legal nodes have at most the rank of the root above all its groups**, at which the move
of the tour from the root works. -/
theorem eRank_le_root {k : Node} (hk : D.NodeLegal root k) :
    D.eRank root budget k ≤ D.parentRank root budget [] := by
  obtain ⟨c, hc⟩ := row_records hk
  have hsome : (D.row root k.records).isSome := by simp [hc]
  have hst : D.Stack root k.records := by
    cases k with
    | start => exact trivial
    | walk | chosen | pop | arrived => exact hk.1
    | done => exact hk.1
  have hpar : ∀ {rs : List Record}, D.Stack root rs → (D.row root rs).isSome →
      D.parentRank root budget rs ≤ D.parentRank root budget [] := by
    rintro (_ | ⟨r, rs⟩) hs h
    · exact le_rfl
    · exact gRank_le_root hB hs.1 (row_tail_isSome h)
  cases k with
  | start => exact gRank_le_root hB trivial (by simp [row])
  | walk rs ℓ o =>
    rcases ℓ with _ | ℓ
    · exact hpar hst hsome
    · exact gRank_le_root hB hst hsome
  | chosen rs ℓ e | pop rs ℓ e => exact gRank_le_root hB hst hsome
  | arrived rs r => exact gRank_le_root hB hst hsome
  | done rs => exact hpar hst hsome

omit hB in
/-- **The tours of the lower rows rank below the lines that enter them**: the rank of the root
of a tour from a row `r'` of smaller budget than the row `c` of the records `rs` is below the rank
of every group of `c`, so are all legal nodes of that tour (`eRank_le_root`). -/
theorem parentRank_lt_gRank {r' c : ρ} {rs : List Record} (hc : D.row root rs = some c)
    (hlt : budget r' < budget c) (ℓ : ℕ) :
    D.parentRank r' budget [] < D.gRank root budget rs ℓ :=
  Prod.Lex.toLex_lt_toLex.mpr (.inl (by simpa [rowBudget, hc] using hlt))

end PositionDescent

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
