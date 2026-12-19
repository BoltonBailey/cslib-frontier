/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.StateGraph.Lattice
public import CslibFrontier.Computability.Circuit.StateGraph.Program
public import Mathlib.Order.Grade
public import Mathlib.Order.ModularLattice

/-!
# Cost as rank growth in the contracted graph

A rank pays exactly the operation cost for each strict extension of a closed state.
This is a local hypothesis on one gate. Removing loops gives a shortest path to each
reachable endpoint. Replay gives the submodular inequality on reachable states.
Every strict gate gives a cover, implying upper semimodularity. For unit paid costs the
normalized rank also grades the order.

The graph description of `ecomplexityFrom` itself needs no rank or completeness hypothesis.
The results are original.
-/

public section

namespace Cslib.Circuits

variable {σ : Signature} {U X : Type*} {I : Interpretation σ U} {w : σ.Op → ℕ}
  {S T : Set U} {k : ℕ} {n m : ℕ} {target : X → Fin m → U} {sources : X → Fin n → U}

/-- A finite budget suffices exactly when a contracted path within the budget makes
all requested outputs available. This includes infeasible tasks and empty tuples. -/
theorem ecomplexityFrom_le_iff_paidPath :
    ecomplexityFrom I w target sources ≤ k ↔
      ∃ T l, PaidPath (I.pointwise X) w (Set.range (fun i x => sources x i)) T l ∧
        l ≤ k ∧ Set.range (fun i x => target x i) ⊆ T := by
  rw [ecomplexityFrom_le_iff_statePath]
  constructor
  · rintro ⟨_, l, p, hl, h⟩
    exact ⟨_, l, p.contract, hl, h.trans ((freeClosure _ _).le_closure _)⟩
  · rintro ⟨T, l, p, hl, h⟩
    obtain ⟨R, q, hr⟩ := (exists_statePath_iff_paidPath
      (Set.finite_range (fun i x => target x i))).mpr ⟨T, p, h⟩
    exact ⟨R, l, q, hl, hr⟩

/-- A potential on states whose increase across a nonredundant gate equals its cost.
Only the values on closed states matter. -/
@[expose] def IsStateRank (I : Interpretation σ U) (w : σ.Op → ℕ) (r : Set U → ℕ) : Prop :=
  ∀ ⦃T⦄, freeClosure I w T = T → ∀ (op : σ.Op) (args : Fin (σ.Arity op) → U),
    (∀ i, args i ∈ T) → 0 < w op → I op args ∉ T →
    r (freeClosure I w (insert (I op args) T)) = r T + w op

namespace IsStateRank

variable {r : Set U → ℕ} (hr : IsStateRank I w r)
include hr

/-- Delete exactly the paid loops. The remaining total cost is the rank difference. -/
theorem tighten (p : PaidPath I w S T k) :
    ∃ l ≤ k, PaidPath I w S T l ∧ r T = r (freeClosure I w S) + l := by
  induction p with
  | refl => exact ⟨0, le_rfl, .refl, rfl⟩
  | @gate T k p op args ha hw ih =>
    obtain ⟨l, hl, q, hq⟩ := ih
    by_cases hx : I op args ∈ T
    · rw [Set.insert_eq_of_mem hx, p.closed]
      exact ⟨l, Nat.le_add_right_of_le hl, q, hq⟩
    · refine ⟨_, Nat.add_le_add_right hl _, q.gate op args ha hw, ?_⟩
      rw [hr p.closed op args ha hw hx, hq, Nat.add_assoc]

/-- A path between two vertices exists within a budget precisely in the forward order
and with sufficient budget for the change in rank. -/
theorem cost_iff {a b : StateVertex I w S} :
    (∃ l ≤ k, PaidPath I w a.carrier b.carrier l) ↔
      a ≤ b ∧ r b.carrier ≤ r a.carrier + k := by
  constructor
  · rintro ⟨l, hl, p⟩
    obtain ⟨j, hj, _, e⟩ := hr.tighten p
    rw [a.closed] at e
    exact ⟨p.subset, e.trans_le (Nat.add_le_add_left (hj.trans hl) _)⟩
  · rintro ⟨hab, h⟩
    obtain ⟨_, p⟩ := StateVertex.le_iff_exists_paidPath.mp hab
    obtain ⟨j, _, q, e⟩ := hr.tighten p
    rw [a.closed] at e
    exact ⟨j, Nat.le_of_add_le_add_left (e.symm.trans_le h), q⟩

theorem strictMono : StrictMono (fun a : StateVertex I w S => r a.carrier) := by
  intro a b h
  obtain ⟨_, p⟩ := StateVertex.le_iff_exists_paidPath.mp h.le
  obtain ⟨j, _, q, e⟩ := hr.tighten p
  rw [a.closed] at e
  have hj : j ≠ 0 := by
    rintro rfl
    exact h.ne (SetLike.coe_injective (q.eq_of_cost_zero.trans a.closed).symm)
  exact (Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero hj)).trans_eq e.symm

/-- A strict gate cannot skip an intermediate vertex. Otherwise replaying it there would
give the same endpoint, leaving no rank increase to reach that intermediate vertex. -/
theorem covBy_of_gate {a b : StateVertex I w S} (op : σ.Op)
    (args : Fin (σ.Arity op) → U) (ha : ∀ i, args i ∈ a)
    (hn : I op args ∉ a) (he : freeClosure I w (insert (I op args) a.carrier) = b.carrier) :
    a ⋖ b := by
  have hb : insert (I op args) a.carrier ⊆ b.carrier := he ▸ (freeClosure I w).le_closure _
  have hx := hb (Set.mem_insert _ _)
  refine ⟨lt_of_le_not_ge ((Set.subset_insert _ _).trans hb) (fun h => hn (h hx)), ?_⟩
  intro c hac hcb
  have hxc : I op args ∉ c := by
    intro h
    apply hcb.not_ge
    change b.carrier ⊆ c.carrier
    rw [← he]
    exact ClosureOperator.closure_min (Set.insert_subset h hac.le)
      ((freeClosure I w).isClosed_iff.2 c.closed)
  have hc : freeClosure I w (insert (I op args) c.carrier) = b.carrier := by
    apply le_antisymm
    · exact ClosureOperator.closure_min (Set.insert_subset hx hcb.le)
        ((freeClosure I w).isClosed_iff.2 b.closed)
    · rw [← he]
      exact (freeClosure I w).monotone (Set.insert_subset_insert hac.le)
  have hp : 0 < w op := Nat.pos_of_ne_zero fun hw =>
    hn (((freeClosure I w).isClosed_iff.2 a.closed) op args ha hw)
  have h₁ := hr a.closed op args ha hp hn
  have h₂ := hr c.closed op args (fun i => hac.le (ha i)) hp hxc
  rw [he] at h₁
  rw [hc] at h₂
  exact (hr.strictMono hac).ne (Nat.add_right_cancel (h₁.symm.trans h₂))

variable (hw : ∀ op, w op ≤ 1)
include hw in
/-- When paid gates have unit cost, rank increases by one on every cover. -/
theorem covBy {a b : StateVertex I w S} (h : a ⋖ b) :
    r a.carrier + 1 = r b.carrier := by
  obtain ⟨op, args, ha, hp, hn, he⟩ := StateVertex.exists_gate_of_covBy h
  rw [← he, hr a.closed op args ha hp hn, Nat.le_antisymm (hw op) hp]

include hw in
/-- The relative rank above the supplied sources grades the reachable order. -/
@[expose, reducible] def gradeMinOrder (S : Set U) : GradeMinOrder ℕ (StateVertex I w S) where
  grade a := r a.carrier - r (freeClosure I w S)
  grade_strictMono := by
    intro a b h
    have h₁ : r (freeClosure I w S) ≤ r a.carrier :=
      hr.strictMono.monotone (bot_le : (⊥ : StateVertex I w S) ≤ a)
    have h₂ : r a.carrier < r b.carrier := hr.strictMono h
    dsimp only
    omega
  covBy_grade := by
    intro a b h
    rw [Order.covBy_iff_add_one_eq]
    have h₁ : r (freeClosure I w S) ≤ r a.carrier :=
      hr.strictMono.monotone (bot_le : (⊥ : StateVertex I w S) ≤ a)
    have h₂ := hr.covBy hw h
    omega
  isMin_grade := by
    intro a ha
    rw [ha.eq_bot, StateVertex.carrier_bot, Nat.sub_self]
    exact isMin_bot

variable [Finite (StateVertex I w S)]

/-- Replaying from a larger state can only reduce the minimum extra cost. -/
theorem submodular (a b : StateVertex I w S) :
    r (a ⊔ b).carrier + r (a ⊓ b).carrier ≤ r a.carrier + r b.carrier := by
  obtain ⟨_, p⟩ := StateVertex.le_iff_exists_paidPath.mp
    (show a ⊓ b ≤ b from inf_le_right)
  obtain ⟨j, _, q, e⟩ := hr.tighten p
  rw [StateVertex.closed] at e
  have h := q.replay (show (a ⊓ b).carrier ⊆ a.carrier from (inf_le_left : a ⊓ b ≤ a))
  have he := (hr.cost_iff (a := a) (b := a ⊔ b)).mp ⟨j, le_rfl, h⟩
  omega

/-- Upper semimodularity follows from replaying a cover over a larger state. -/
theorem isUpperModularLattice : IsUpperModularLattice (StateVertex I w S) where
  covBy_sup_of_inf_covBy {a b} h := by
    obtain ⟨op, args, ha, _, _, he⟩ := StateVertex.exists_gate_of_covBy h
    have hle : (a ⊓ b).carrier ⊆ b.carrier := inf_le_right (a := a)
    have hm : insert (I op args) (a ⊓ b).carrier ⊆ a.carrier :=
      he ▸ (freeClosure I w).le_closure _
    refine hr.covBy_of_gate op args (fun i => hle (ha i)) ?_ ?_
    · intro hx
      have hab : a ≤ b := by
        change a.carrier ⊆ b.carrier
        rw [← he]
        exact ClosureOperator.closure_min (Set.insert_subset hx hle)
          ((freeClosure I w).isClosed_iff.2 b.closed)
      exact h.1.ne (inf_eq_left.mpr hab)
    · rw [StateVertex.carrier_sup]
      apply le_antisymm
      · exact (freeClosure I w).monotone (Set.insert_subset
          (Or.inl (hm (Set.mem_insert _ _))) Set.subset_union_right)
      · apply ClosureOperator.le_closure_iff.mp
        refine Set.union_subset ?_ ((Set.subset_insert _ _).trans ((freeClosure I w).le_closure _))
        rw [← he]
        exact (freeClosure I w).monotone (Set.insert_subset_insert hle)

end IsStateRank

/-- A rank certificate reduces a multi-output circuit budget to a minimum over vertices. -/
theorem ecomplexityFrom_le_iff_stateRank {r : Set (X → U) → ℕ}
    (hr : IsStateRank (I.pointwise X) w r) :
    ecomplexityFrom I w target sources ≤ k ↔
      ∃ a : StateVertex (I.pointwise X) w (Set.range (fun i x => sources x i)),
        Set.range (fun i x => target x i) ⊆ a.carrier ∧
          r a.carrier ≤
            r (freeClosure (I.pointwise X) w (Set.range (fun i x => sources x i))) + k := by
  rw [ecomplexityFrom_le_iff_paidPath]
  constructor
  · rintro ⟨T, l, p, hl, h⟩
    obtain ⟨_, hj, _, e⟩ := hr.tighten p
    exact ⟨⟨T, l, p⟩, h, e.trans_le (Nat.add_le_add_left (hj.trans hl) _)⟩
  · rintro ⟨a, ha, h⟩
    obtain ⟨_, p⟩ := a.reachable
    obtain ⟨j, _, q, e⟩ := hr.tighten p
    exact ⟨_, j, q, Nat.le_of_add_le_add_left (e.symm.trans_le h), ha⟩

end Cslib.Circuits
