/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescentTour

/-!
# The region of a restoring visit of the descent tour

A restoring visit (`Turing.CounterProgram.WithCalls.Tour.visit_triple`) runs the descent tour from
a candidate of the group `ℓ` of the row of the records `rs`: a chosen node `chosen rs ℓ e` of that
group, or a walk node `walk rs ℓ' o` of a later group `ℓ < ℓ'`. It stops at the first state that
its stop test accepts. The test here only looks at the number of records of a pop node
(`PositionDescent.stopAt`): a pop onto `rs` itself. The region `PositionDescent.Below rs ℓ`
contains both kinds of entry nodes, and a step from a node of the region that the test rejects
stays in it (`PositionDescent.below_step`). So the run stays in the region until it reaches a
stop, if it reaches one. The region holds the later groups of the row and the rows opened from
them, and it may contain nodes that the run from a given candidate never reaches. The procedures
of the tour are specified on it.

## Main definitions

* `PositionDescent.stopAt`: a pop node with `m` records.
* `PositionDescent.Below`: the region of the visits from the candidates of a group of a row.
* `PositionDescent.Entry`: the entry nodes of these visits.

## Main results

* `PositionDescent.below_step`: a step from a node of the region that the stop test rejects stays
  in the region.
* `PositionDescent.not_entry_of_below_step`: no step from a node of the region reaches an entry
  node, so a visit asks the predecessor step only away from the entry nodes.
-/

@[expose] public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram.WithCalls

namespace PositionDescent

variable {ρ σ : Type*} {D : PositionDescent ρ σ} {root : ρ}

/-- The stop test of a visit: a pop node `pop rs ℓ n` whose stack `rs` holds `m` records, at
`m = 0` a pop `pop [] ℓ n` onto the empty stack. Not every accepted pop follows a close: the step
`pop rs ℓ 2 → pop rs ℓ 1` keeps the stack, and both nodes are accepted. But the first accepted
node that the run from an entry of a visit reaches is the node right after the close of a record on
top of `m` records. -/
def stopAt (m : ℕ) : Node → Bool
  | .pop rs _ _ => rs.length == m
  | _ => false

/-- The records of a run below the group `ℓ` of the row of the records `rs`: a record opened at
a group code at least `ℓ` on top of `rs`, under any further records. -/
def Ext (rs : List Record) (ℓ : ℕ) (rs' : List Record) : Prop :=
  ∃ e r, rs' = e ++ r :: rs ∧ ℓ ≤ r.code

/-- **The region of the visits** from the candidates of the group `ℓ` of the row of the records
`rs`: the walks of the row at groups after `ℓ`, its chosen terms, leaves and pops from the group
`ℓ` on, and every node of a row opened there. It contains the entry nodes of these visits
(`chosen rs ℓ e` and `walk rs ℓ' o` with `ℓ < ℓ'`), and a step from it that the stop test rejects
stays in it (`PositionDescent.below_step`). It need not consist of nodes that a run reaches. -/
def Below (rs : List Record) (ℓ : ℕ) : Node → Prop
  | .start _ => False
  | .walk rs' ℓ' _ => rs' = rs ∧ ℓ < ℓ' ∨ Ext rs ℓ rs'
  | .chosen rs' ℓ' _ | .pop rs' ℓ' _ => rs' = rs ∧ ℓ ≤ ℓ' ∨ Ext rs ℓ rs'
  | .arrived rs' r => rs' = rs ∧ ℓ ≤ r.code ∨ Ext rs ℓ rs'
  | .done rs' => Ext rs ℓ rs'

private theorem ext_cons {rs rs' : List Record} {ℓ : ℕ} {r : Record} (h : Ext rs ℓ rs') :
    Ext rs ℓ (r :: rs') := by
  obtain ⟨e, r', rfl, h⟩ := h
  exact ⟨r :: e, r', rfl, h⟩

/-- **The entry nodes of the visits** from the candidates of the group `ℓ` of the row of the
records `rs` that lie on the route of that group: the chosen nodes `chosen rs ℓ e` and the walk
nodes `walk rs (ℓ + 1) o` of the next group. The predecessor step at them runs the inverse route of
the group `ℓ`, which runs the representative test of that group itself. -/
def Entry (rs : List Record) (ℓ : ℕ) : Node → Prop
  | .walk rs' (ℓ' + 1) _ | .chosen rs' ℓ' _ => rs' = rs ∧ ℓ' = ℓ
  | _ => False

/-- A pop onto the records of a node below `rs`: a stop of the visit, or again below `rs`. -/
private theorem below_pop {rs rs' : List Record} {ℓ ℓ' n : ℕ} {r : Record}
    (h : rs' = rs ∧ ℓ ≤ r.code ∨ Ext rs ℓ (r :: rs')) (hℓ : ℓ' = r.code) :
    Below rs ℓ (.pop rs' ℓ' n) := by
  subst hℓ
  rcases h with ⟨rfl, h⟩ | ⟨e, r', he, h⟩
  · exact .inl ⟨rfl, h⟩
  cases e with
  | nil =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj he
    exact .inl ⟨rfl, h⟩
  | cons r₀ e =>
    obtain ⟨-, rfl⟩ := List.cons.inj he
    exact .inr ⟨e, r', rfl, h⟩

/-- **A visit stays below its group**: a step from a node below `rs` that is not a stop is again
below `rs`. -/
theorem below_step {rs : List Record} {ℓ : ℕ} {z y : σ × Node} (hb : Below rs ℓ z.2)
    (hs : stopAt rs.length z.2 = false) (hy : D.step root z = some y) : Below rs ℓ y.2 := by
  obtain ⟨x, k⟩ := z
  refine step_cases (Q := fun z y => Below rs ℓ z.2 → stopAt rs.length z.2 = false →
      Below rs ℓ y.2) hy (fun _ _ _ h => h.elim) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hb hs
  · rintro _ _ _ _ _ _ _ _ (⟨rfl, hℓ⟩ | h) -
    exacts [.inl ⟨rfl, by omega⟩, .inr h]
  · rintro _ _ _ _ _ _ _ _ (⟨rfl, hℓ⟩ | h) -
    exacts [.inl ⟨rfl, by omega⟩, .inr h]
  · rintro _ _ _ _ _ _ _ _ _ _ (⟨rfl, hℓ⟩ | h) -
    exacts [.inl ⟨rfl, hℓ⟩, .inr h]
  · rintro _ _ _ _ _ _ _ _ _ _ _ _ (⟨rfl, hℓ⟩ | h) -
    exacts [.inr ⟨[], _, rfl, hℓ⟩, .inr (ext_cons h)]
  · rintro _ _ rs' r k _ (rfl | rfl) _ _ _ h -
    · exact below_pop (h.imp_right ext_cons) rfl
    · exact below_pop (.inr h) rfl
  · rintro _ _ _ _ _ (⟨rfl, hℓ⟩ | h) -
    exacts [.inl ⟨rfl, hℓ⟩, .inr h]
  · rintro _ rs' _ _ (⟨rfl, -⟩ | h) hs
    · simp [stopAt] at hs
    · exact h
  · rintro _ rs' ℓ' _ _ (⟨rfl, -⟩ | h) hs
    · simp [stopAt] at hs
    · exact .inr h

/-- **No step from the region of a visit reaches an entry node**: the entry nodes of the group
`ℓ` are reached only from the walks of that group, which are not in the region. -/
theorem not_entry_of_below_step {rs : List Record} {ℓ : ℕ} {z y : σ × Node}
    (hb : Below rs ℓ z.2) (hy : D.step root z = some y) : ¬ Entry rs ℓ y.2 := by
  obtain ⟨x, k⟩ := z
  refine step_cases (Q := fun z y => Below rs ℓ z.2 → ¬ Entry rs ℓ y.2) hy
    (fun _ _ _ hb _ => hb.elim) ?_ ?_ (fun _ _ _ _ _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h) hb
  · rintro _ _ _ _ _ _ _ _ (⟨rfl, hℓ⟩ | ⟨e, r, he, -⟩) ⟨h, rfl⟩
    · omega
    · subst h
      have := congrArg List.length he
      simp only [List.length_append, List.length_cons] at this
      omega
  · rintro _ _ _ _ _ _ _ _ (⟨rfl, hℓ⟩ | ⟨e, r, he, -⟩) ⟨h, rfl⟩
    · omega
    · subst h
      have := congrArg List.length he
      simp only [List.length_append, List.length_cons] at this
      omega

end PositionDescent

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
