/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.StateGraph.Path
public import Mathlib.Order.Closure
public import Mathlib.Data.Set.Finite.Range

/-!
# Contracting free operations

`freeClosure` identifies states up to adjoining zero-cost results. In the contracted graph
a `PaidPath` starts from the free closure of its sources and saturates after each positive-cost
gate. The operation symbols, their costs and the carrier are arbitrary.

`StatePath.contract` and `PaidPath.lift` preserve the exact cost, including paid loops.
Even on infinite carriers a program needs to materialize only finitely many arguments at each
step. This is an original construction.
-/

public section

namespace Cslib.Circuits

universe v u
variable {σ : Signature.{v}} {U : Type u} {I : Interpretation σ U} {w : σ.Op → ℕ}
  {S T R : Set U} {k : ℕ}

private theorem gather (h : T.Finite)
    (ht : ∀ x ∈ T, ∃ R, StatePath I w S R 0 ∧ x ∈ R) :
    ∃ R, StatePath I w S R 0 ∧ T ⊆ R := by
  induction T, h using Set.Finite.induction_on with
  | empty => exact ⟨S, .refl, Set.empty_subset _⟩
  | @insert x T _ _ ih =>
    obtain ⟨R, p, hx⟩ := ht x (Set.mem_insert _ _)
    obtain ⟨R', q, hq⟩ := ih fun y hy => ht y (Or.inr hy)
    exact ⟨_, p.union q, Set.insert_subset (Or.inl hx) (hq.trans Set.subset_union_right)⟩

/-- The values individually obtainable at zero total cost. Closed sets are exactly those
stable under every free operation, including nullary ones. -/
@[expose] def freeClosure (I : Interpretation σ U) (w : σ.Op → ℕ) :
    ClosureOperator (Set U) :=
  ClosureOperator.ofPred (fun S => {x | ∃ T, StatePath I w S T 0 ∧ x ∈ T})
    (fun T => ∀ (op : σ.Op) (args : Fin (σ.Arity op) → U),
      (∀ i, args i ∈ T) → w op = 0 → I op args ∈ T)
    (fun S _ hx => ⟨S, .refl, hx⟩)
    (fun S op args ha hw => by
      obtain ⟨R, p, hR⟩ := gather (I := I) (w := w) (S := S) (Set.finite_range args) (by
        rintro _ ⟨i, rfl⟩
        exact ha i)
      have q := p.gate op args (fun i => hR (Set.mem_range_self i))
      rw [hw] at q
      exact ⟨_, q, Set.mem_insert _ _⟩)
    (by
      rintro S T h ht x ⟨R, p, hx⟩
      suffices R ⊆ T from this hx
      clear hx
      generalize hk : 0 = k at p
      induction p with
      | refl => exact h
      | gate _ op args ha ih =>
        obtain ⟨hk', hw⟩ := Nat.add_eq_zero_iff.mp hk.symm
        exact Set.insert_subset (ht op args (fun i => ih hk'.symm (ha i)) hw) (ih hk'.symm))

/-- Every finite request in a free closure can be realized simultaneously. -/
theorem exists_zero_path_of_subset_freeClosure (h : T.Finite) (ht : T ⊆ freeClosure I w S) :
    ∃ R, StatePath I w S R 0 ∧ T ⊆ R :=
  gather h fun _ hx => ht hx

theorem StatePath.freeClosure_eq (p : StatePath I w S T 0) :
    freeClosure I w T = freeClosure I w S :=
  le_antisymm (ClosureOperator.le_closure_iff.mp fun _ hx => ⟨T, p, hx⟩)
    ((freeClosure I w).monotone p.subset)

/-- Two finite states are identified exactly when they have a common free extension.
This applies even if the free closure itself is infinite. -/
theorem freeClosure_eq_iff_common_extension (hs : S.Finite) (ht : T.Finite) :
    freeClosure I w S = freeClosure I w T ↔
      ∃ R, StatePath I w S R 0 ∧ StatePath I w T R 0 := by
  constructor
  · intro h
    obtain ⟨S', p, hp⟩ := exists_zero_path_of_subset_freeClosure (I := I) (w := w) (S := S)
      ht (h.symm ▸ (freeClosure I w).le_closure T)
    obtain ⟨T', q, hq⟩ := exists_zero_path_of_subset_freeClosure (I := I) (w := w) (S := T)
      hs (h ▸ (freeClosure I w).le_closure S)
    refine ⟨S' ∪ T', p.trans (q.replay hp), ?_⟩
    rw [Set.union_comm]
    exact q.trans (p.replay hq)
  · rintro ⟨_, p, q⟩
    exact p.freeClosure_eq.symm.trans q.freeClosure_eq

/-- In the quotient by free operations every edge is a paid gate followed by saturation. -/
inductive PaidPath (I : Interpretation σ U) (w : σ.Op → ℕ) (S : Set U) : Set U → ℕ → Prop
  /-- Saturate the supplied sources before the first paid operation. -/
  | refl : PaidPath I w S (freeClosure I w S) 0
  /-- Pay for one operation on available arguments and saturate again. -/
  | gate {T : Set U} {k : ℕ} (p : PaidPath I w S T k) (op : σ.Op)
      (args : Fin (σ.Arity op) → U) (ha : ∀ i, args i ∈ T) (hw : 0 < w op) :
      PaidPath I w S (freeClosure I w (insert (I op args) T)) (k + w op)

theorem PaidPath.closed (p : PaidPath I w S T k) : freeClosure I w T = T := by
  cases p <;> exact (freeClosure I w).idempotent _

/-- A path of total cost zero stops at the initial saturation. -/
theorem PaidPath.eq_of_cost_zero (p : PaidPath I w S T 0) : T = freeClosure I w S := by
  generalize hk : 0 = k at p
  cases p with
  | refl => rfl
  | gate _ _ _ _ hw => omega

theorem PaidPath.subset (p : PaidPath I w S T k) : S ⊆ T := by
  induction p with
  | refl => exact (freeClosure I w).le_closure _
  | gate _ _ _ _ _ ih =>
    exact (ih.trans (Set.subset_insert _ _)).trans ((freeClosure I w).le_closure _)

private theorem close_insert (x : U) (T : Set U) :
    freeClosure I w (insert x (freeClosure I w T)) = freeClosure I w (insert x T) := by
  simpa only [Set.singleton_union] using
    (freeClosure I w).closure_sup_closure_right {x} T

/-- Delete free operations, retaining the precise cost and the closure of the final state. -/
theorem StatePath.contract (p : StatePath I w S T k) :
    PaidPath I w S (freeClosure I w T) k := by
  induction p with
  | refl => exact .refl
  | @gate T k _ op args ha ih =>
    rcases Nat.eq_zero_or_pos (w op) with hw | hw
    · have q : StatePath I w T (insert (I op args) T) 0 := by
        simpa only [hw] using (StatePath.refl (I := I) (w := w)).gate op args ha
      rwa [q.freeClosure_eq, hw, Nat.add_zero]
    · rw [← close_insert]
      exact ih.gate op args (fun i => (freeClosure I w).le_closure _ (ha i)) hw

/-- Lift a contracted path to a finite sequence of lines of the same cost. -/
theorem PaidPath.lift (p : PaidPath I w S T k) :
    ∃ R, StatePath I w S R k ∧ freeClosure I w R = T := by
  induction p with
  | refl => exact ⟨S, .refl, rfl⟩
  | @gate T k _ op args ha _ ih =>
    obtain ⟨R, q, rfl⟩ := ih
    obtain ⟨R', q', h⟩ := exists_zero_path_of_subset_freeClosure (I := I) (w := w)
      (S := R) (Set.finite_range args) (Set.range_subset_iff.mpr ha)
    refine ⟨_, (q.trans q').gate op args (fun i => h (Set.mem_range_self i)), ?_⟩
    rw [← close_insert, q'.freeClosure_eq]

/-- The quotient preserves the exact attainable costs of every finite output request. -/
theorem exists_statePath_iff_paidPath (ht : T.Finite) :
    (∃ R, StatePath I w S R k ∧ T ⊆ R) ↔ (∃ R, PaidPath I w S R k ∧ T ⊆ R) := by
  constructor
  · rintro ⟨R, p, h⟩
    exact ⟨_, p.contract, h.trans ((freeClosure I w).le_closure _)⟩
  · rintro ⟨_, p, h⟩
    obtain ⟨R, q, rfl⟩ := p.lift
    obtain ⟨R', r, hh⟩ := exists_zero_path_of_subset_freeClosure ht h
    exact ⟨R', q.trans r, hh⟩

end Cslib.Circuits
