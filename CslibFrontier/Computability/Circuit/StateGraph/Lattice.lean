/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.StateGraph.Contraction
public import Mathlib.Order.Cover
public import Mathlib.Data.SetLike.Fintype
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# The order of reachable circuit states

A `StateVertex` records all values available after a finite path of paid operations and
closure under free operations. This original development uses inclusion as the order.

## Main results

* `Cslib.Circuits.PaidPath.replay` replays a computation with more initial values.
* `Cslib.Circuits.StateVertex.le_iff_exists_paidPath` identifies inclusion with reachability.
* `StateVertex.coarsen` is a surjective join homomorphism when more gates become free.
* The join of two vertices is the free closure of their union.
  When the vertex set is finite, the meet is the greatest reachable state contained in the
  intersection. The intersection itself need not be reachable.
-/

public section

namespace Cslib.Circuits

variable {σ : Signature} {U : Type*} {I : Interpretation σ U} {w : σ.Op → ℕ}
  {S T R : Set U} {k l : ℕ}

/-- Repricing a sequence of lines preserves its endpoint. -/
theorem StatePath.reweight (w' : σ.Op → ℕ) (p : StatePath I w S T k) :
    ∃ l, StatePath I w' S T l := by
  induction p with
  | refl => exact ⟨0, .refl⟩
  | gate _ op args ha ih => exact ⟨_, ih.choose_spec.gate op args ha⟩

namespace PaidPath

/-- Following a path from the endpoint retains all earlier values. -/
theorem trans (p : PaidPath I w S T k) (q : PaidPath I w T R l) :
    PaidPath I w S R (k + l) := by
  induction q with
  | refl => rwa [p.closed, Nat.add_zero]
  | gate q op args ha hw ih =>
    rw [← Nat.add_assoc]
    exact ih.gate op args ha hw

/-- Replay the same paid gates from a larger set of sources. The resulting state includes
both the new sources and the previous result, together with their free consequences. -/
theorem replay (p : PaidPath I w S T k) (h : S ⊆ R) :
    PaidPath I w R (freeClosure I w (R ∪ T)) k := by
  obtain ⟨R', q, rfl⟩ := p.lift
  rw [show freeClosure I w (R ∪ freeClosure I w R') = freeClosure I w (R ∪ R') from
    (freeClosure I w).closure_sup_closure_right R R']
  exact (q.replay h).contract

end PaidPath

/-- A reachable state of the circuit graph after contracting free operations. -/
structure StateVertex (I : Interpretation σ U) (w : σ.Op → ℕ) (S : Set U) where
  /-- The available values, including all free consequences. -/
  carrier : Set U
  /-- A finite computation reaches precisely this set. -/
  reachable : ∃ k, PaidPath I w S carrier k

namespace StateVertex

instance : SetLike (StateVertex I w S) U where
  coe := carrier
  coe_injective a b h := by
    cases a
    cases b
    congr

instance : PartialOrder (StateVertex I w S) := .ofSetLike _

variable (a b : StateVertex I w S)

theorem closed : freeClosure I w a.carrier = a.carrier := a.reachable.choose_spec.closed

theorem subset : S ⊆ a.carrier := a.reachable.choose_spec.subset

/-- Among reachable states, inclusion is exactly directed reachability. -/
theorem le_iff_exists_paidPath {a b : StateVertex I w S} :
    a ≤ b ↔ ∃ k, PaidPath I w a.carrier b.carrier k := by
  refine ⟨fun h => ?_, fun ⟨_, p⟩ => p.subset⟩
  obtain ⟨k, p⟩ := b.reachable
  have q := p.replay a.subset
  rw [Set.union_eq_self_of_subset_left (show a.carrier ⊆ b.carrier from h), b.closed] at q
  exact ⟨k, q⟩

/-- If there is no intervening state, one paid gate suffices. -/
theorem exists_gate_of_covBy {a b : StateVertex I w S} (h : a ⋖ b) :
    ∃ (op : σ.Op) (args : Fin (σ.Arity op) → U), (∀ i, args i ∈ a) ∧
      0 < w op ∧ I op args ∉ a ∧
      freeClosure I w (insert (I op args) a.carrier) = b.carrier := by
  obtain ⟨k, p⟩ := le_iff_exists_paidPath.mp h.1.le
  generalize he : b.carrier = T at p
  induction p with
  | refl => exact (h.1.ne (SetLike.coe_injective (he.trans a.closed).symm)).elim
  | @gate T l p op args ha hw ih =>
    let c : StateVertex I w S := ⟨T, _, a.reachable.choose_spec.trans p⟩
    have hcb : c ≤ b := by
      change T ⊆ b.carrier
      rw [he]
      exact (Set.subset_insert _ _).trans ((freeClosure I w).le_closure _)
    rw [← he]
    rcases h.eq_or_eq (c := c) p.subset hcb with hca | hcb'
    · have e : T = a.carrier := congrArg carrier hca
      subst T
      refine ⟨op, args, ha, hw, ?_, he.symm⟩
      intro hx
      change I op args ∈ a.carrier at hx
      rw [Set.insert_eq_of_mem hx, a.closed] at he
      exact h.1.ne (SetLike.coe_injective he.symm)
    · have e : b.carrier = T := congrArg carrier hcb'.symm
      rw [e]
      exact ih e

instance : OrderBot (StateVertex I w S) where
  bot := ⟨freeClosure I w S, 0, .refl⟩
  bot_le a := ClosureOperator.closure_min a.subset ((freeClosure I w).isClosed_iff.2 a.closed)

@[simp] theorem carrier_bot : (⊥ : StateVertex I w S).carrier = freeClosure I w S := rfl

instance : SemilatticeSup (StateVertex I w S) where
  sup a b := ⟨freeClosure I w (a.carrier ∪ b.carrier),
    _, a.reachable.choose_spec.trans (b.reachable.choose_spec.replay a.subset)⟩
  le_sup_left _ _ := Set.Subset.trans Set.subset_union_left ((freeClosure I w).le_closure _)
  le_sup_right _ _ := Set.Subset.trans Set.subset_union_right ((freeClosure I w).le_closure _)
  sup_le _ _ c ha hb := ClosureOperator.closure_min (Set.union_subset ha hb)
    ((freeClosure I w).isClosed_iff.2 c.closed)

@[simp] theorem carrier_sup :
    (a ⊔ b).carrier = freeClosure I w (a.carrier ∪ b.carrier) := rfl

-- The join of all common lower bounds stays below both endpoints.
noncomputable instance [Finite (StateVertex I w S)] : Lattice (StateVertex I w S) where
  inf a b := ({c | c ≤ a ∧ c ≤ b} : Set (StateVertex I w S)).toFinite.toFinset.sup id
  inf_le_left _ _ := Finset.sup_le fun _ hc => ((Set.Finite.mem_toFinset _).mp hc).1
  inf_le_right _ _ := Finset.sup_le fun _ hc => ((Set.Finite.mem_toFinset _).mp hc).2
  le_inf _ _ _ ha hb := Finset.le_sup (f := id) ((Set.Finite.mem_toFinset _).mpr ⟨ha, hb⟩)

variable {w' w'' : σ.Op → ℕ} (h : ∀ op, w op = 0 → w' op = 0)
include h in
/-- If the new prices retain all free gates, saturating twice is the same as applying
the larger closure directly. -/
theorem freeClosure_freeClosure (S : Set U) :
    freeClosure I w' (freeClosure I w S) = freeClosure I w' S := by
  apply le_antisymm
  · apply ClosureOperator.le_closure_iff.mp
    refine ClosureOperator.closure_min ((freeClosure I w').le_closure S) ?_
    intro op args ha hw
    exact (freeClosure I w').isClosed_closure S op args ha (h op hw)
  · exact (freeClosure I w').monotone ((freeClosure I w).le_closure _)

include h in
/-- Making more gates free induces a map of state graphs preserving joins and the
initial state. The weights of the remaining paid gates can change arbitrarily. -/
def coarsen : SupBotHom (StateVertex I w S) (StateVertex I w' S) where
  toFun a := ⟨freeClosure I w' a.carrier, by
    obtain ⟨T, p, he⟩ := a.reachable.choose_spec.lift
    rw [← he, freeClosure_freeClosure h]
    exact ⟨_, (p.reweight w').choose_spec.contract⟩⟩
  map_sup' a b := by
    apply SetLike.coe_injective
    change freeClosure I w' (freeClosure I w (a.carrier ∪ b.carrier)) =
      freeClosure I w' (freeClosure I w' a.carrier ∪ freeClosure I w' b.carrier)
    rw [freeClosure_freeClosure h]
    exact ((freeClosure I w').closure_sup_closure _ _).symm
  map_bot' := SetLike.coe_injective (freeClosure_freeClosure h _)

@[simp] theorem carrier_coarsen : (coarsen h a).carrier = freeClosure I w' a.carrier := by
  rfl

theorem coarsen_surjective : Function.Surjective (coarsen (I := I) (S := S) h) := by
  intro b
  obtain ⟨T, p, he⟩ := b.reachable.choose_spec.lift
  refine ⟨⟨_, _, (p.reweight w).choose_spec.contract⟩, SetLike.coe_injective ?_⟩
  exact (freeClosure_freeClosure h T).trans he

/-- Successive coarsenings agree with contracting all the new free gates in one step. -/
theorem coarsen_coarsen (h' : ∀ op, w' op = 0 → w'' op = 0) :
    coarsen h' (coarsen h a) = coarsen (fun op hw => h' op (h op hw)) a :=
  SetLike.coe_injective (freeClosure_freeClosure h' _)

end StateVertex

end Cslib.Circuits
