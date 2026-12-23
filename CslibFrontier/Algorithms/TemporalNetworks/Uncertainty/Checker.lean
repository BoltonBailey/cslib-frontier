/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.Controllability
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Order.Group.Int

/-!
# Deciding dynamic controllability

A program that decides whether a simple temporal network with uncertainty is dynamically
controllable. It generates edges round by round, keeping the shortest for each label and endpoints,
until a round changes nothing. The network is controllable exactly when that happens within as many
rounds as the table has entries and the shortest edges, whatever their labels, have no negative
closed walk. Path consistency (`close`) tests the second condition.

`STNU.isDynamicallyControllable_iff_table` states this for the tables as functions.
`STNU.isControllable` computes it for a network with numbered time-points and links. It stores each
table as an array, since composing the rounds as functions would repeat their work exponentially
often.

## Main definitions

* `STNU.isControllable`: the program.

## Main results

* `STNU.isDynamicallyControllable_iff_table`: controllability read off the table of shortest edges.
* `STNU.isControllable_iff`: on a well-formed network, it answers `true` exactly when the network is
  dynamically controllable.

## Relation to the source

The matrix of the shortest edges without their labels is that of the AllMax graph of
[Hunsberger2016][Hunsberger2016], Definitions 37 to 39. That its distance matrix has no negative
diagonal entry is condition (4) of his Theorem 9, for networks where edge generation ends.

Generating edges in rounds and then using that graph is the shape of the algorithm of Morris and
Muscettola (2005), as described there on p. 127. The program here is not a transcription of it, and
it allows `(K + 1) * N ^ 2 + 1` rounds for `N` time-points and `K` links, the last of which only
confirms that nothing changes. The bound in the source is `N ^ 2 + N * K + K` (see `table_succ_eq`).

There is no claim about the running time. Nothing is said about networks that are not well-formed.
For instantaneous reaction, see `STNU.isControllable_slacken_iff` in `InstantaneousReaction`.

## References

* [Hunsberger, *Efficient execution of dynamically controllable simple temporal networks with
  uncertainty*][Hunsberger2016], Section 4: Theorems 7 and 9, Definitions 37 to 39.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks.STNU

open Cslib.Algorithms.ShortestPaths

variable {V K G : Type*} [AddCommGroup G] [LinearOrder G]

section Table

variable [Fintype V] [Fintype K] [DecidableEq V] [DecidableEq K] {N : STNU V K G}

/-- **Controllability read off the table.** A well-formed network is dynamically controllable if and
only if edge generation ends within as many rounds as the table has entries, and path consistency
closes the matrix of the shortest edges that are left. -/
theorem isDynamicallyControllable_iff_table [IsOrderedAddMonoid G] (hN : N.WellFormed)
    {ks : List V} (hks : ∀ v, v ∈ ks) :
    N.IsDynamicallyControllable ↔
      N.table (Fintype.card (Option K × V × V) + 1) = N.table (Fintype.card (Option K × V × V)) ∧
        ∃ D, close (shortest (N.table (Fintype.card (Option K × V × V)))) ks = .inr D := by
  constructor
  · intro h
    have hS := (isDynamicallyControllable_iff_not_hasSRNLoop hN).mp h
    refine ⟨table_succ_eq hN hS, ?_⟩
    cases hc : close (shortest (N.table (Fintype.card (Option K × V × V)))) ks with
    | inl k =>
      obtain ⟨arcs, h, hneg⟩ := exists_isWalk_walkWeight_neg_of_close_eq_inl hc
      exact absurd (walkWeight_shortest_nonneg hS _ h) (not_le.mpr hneg)
    | inr D => exact ⟨D, rfl⟩
  · rintro ⟨hn, hc⟩
    obtain ⟨s, hs⟩ := (exists_isFeasiblePotential_iff_close_eq_inr hks).mpr hc
    obtain ⟨B, hB⟩ := exists_isDerivedBound_of_table_succ_eq hN hn
      fun _ _ h => hs.walkWeight_nonneg h
    exact hB.isDynamicallyControllable hN

/-- Once a round changes nothing, no later one does. -/
private theorem table_add_eq {i : ℕ} (h : N.table (i + 1) = N.table i) (n : ℕ) :
    N.table (i + n) = N.table i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← add_assoc, table, ih]; exact h

end Table

/-! ### Stored functions -/

/-- A function stored as an array, along a numbering of its domain. -/
private def store {α β : Type*} {c : ℕ} (e : α ≃ Fin c) (f : α → β) : Vector β c :=
  .ofFn fun i => f (e.symm i)

/-- The function that an array stores. -/
private def fetch {α β : Type*} {c : ℕ} (e : α ≃ Fin c) (v : Vector β c) (a : α) : β :=
  v[(e a).val]

@[simp]
private theorem fetch_store {α β : Type*} {c : ℕ} (e : α ≃ Fin c) (f : α → β) :
    fetch e (store e f) = f := by
  funext a
  simp [fetch, store]

private theorem store_injective {α β : Type*} {c : ℕ} (e : α ≃ Fin c) :
    Function.Injective (store (β := β) e) :=
  Function.LeftInverse.injective (g := fetch e) (fetch_store e)

/-! ### The program -/

/-- Rounds of edge generation until one changes nothing. The answer is `none` if all of the `n`
rounds allowed change something. -/
private def settle [Fintype V] [Fintype K] [DecidableEq V] [DecidableEq K] {c : ℕ}
    (e : Option K × V × V ≃ Fin c) (N : STNU V K G) :
    ℕ → Vector (WithTop G) c → Option (Vector (WithTop G) c)
  | 0, _ => none
  | n + 1, T =>
    let T' := store e (N.round (fetch e T))
    if T' = T then some T else settle e N n T'

/-- A numbering of the entries of the table. -/
private def entryEquiv (n m : ℕ) : Option (Fin m) × Fin n × Fin n ≃ Fin ((m + 1) * (n * n)) :=
  ((finSuccEquiv m).symm.prodCongr finProdFinEquiv).trans finProdFinEquiv

private theorem settle_store [Fintype V] [Fintype K] [DecidableEq V] [DecidableEq K] {c : ℕ}
    (e : Option K × V × V ≃ Fin c) (N : STNU V K G) (n i : ℕ) :
    settle e N (n + 1) (store e (N.table i)) =
      if N.table (i + n + 1) = N.table (i + n) then some (store e (N.table (i + n))) else none := by
  induction n generalizing i with
  | zero =>
    simp only [settle, fetch_store, (store_injective e).eq_iff, add_zero]
    rfl
  | succ n ih =>
    rw [settle]
    simp only [fetch_store, (store_injective e).eq_iff]
    by_cases h : N.round (N.table i) = N.table i
    · have h' := table_add_eq (N := N) (i := i) h
      rw [ite_eq_left h, add_assoc, h', h', ite_eq_left rfl]
    · rw [ite_eq_right h]
      have := ih (i + 1)
      rwa [show i + 1 + n = i + (n + 1) by omega] at this

/-- Path consistency through every time-point, on a stored matrix. -/
private def closeStored {n : ℕ} (D : Vector (WithTop G) (n * n)) :
    Fin n ⊕ Vector (WithTop G) (n * n) :=
  closeWith (fun D i j => fetch finProdFinEquiv D (i, j))
    (fun D k => store finProdFinEquiv fun p =>
      relax (fun i j => fetch finProdFinEquiv D (i, j)) k p.1 p.2) D (List.finRange n)

private theorem isRight_closeStored {n : ℕ} (D : Fin n → Fin n → WithTop G) :
    (closeStored (store finProdFinEquiv fun p => D p.1 p.2)).isRight = true ↔
      ∃ D', close D (List.finRange n) = .inr D' := by
  have := map_closeWith (entry := fun D i j => fetch finProdFinEquiv D (i, j))
    (step := fun D k => store finProdFinEquiv fun p =>
      relax (fun i j => fetch finProdFinEquiv D (i, j)) k p.1 p.2)
    (fun D k => by simp only [fetch_store])
    (store finProdFinEquiv fun p : Fin n × Fin n => D p.1 p.2) (List.finRange n)
  simp only [fetch_store] at this
  rw [← this, ← Sum.isRight_iff, Sum.isRight_map]
  rfl

/-- Decides whether a well-formed network is dynamically controllable (`isControllable_iff`). -/
def isControllable {n m : ℕ} (N : STNU (Fin n) (Fin m) G) : Bool :=
  match settle (entryEquiv n m) N ((m + 1) * (n * n) + 1) (store (entryEquiv n m) (N.table 0)) with
  | none => false
  | some T => (closeStored (store finProdFinEquiv fun p =>
      shortest (fetch (entryEquiv n m) T) p.1 p.2)).isRight

/-- **The program is correct**: on a well-formed network, it answers `true` exactly when the network
is dynamically controllable. -/
theorem isControllable_iff [IsOrderedAddMonoid G] {n m : ℕ} {N : STNU (Fin n) (Fin m) G}
    (hN : N.WellFormed) : N.isControllable = true ↔ N.IsDynamicallyControllable := by
  have hc : Fintype.card (Option (Fin m) × Fin n × Fin n) = (m + 1) * (n * n) := by simp
  rw [isDynamicallyControllable_iff_table hN (List.mem_finRange (n := n)), hc, isControllable,
    settle_store, zero_add]
  split_ifs with h
  · simp only [fetch_store, isRight_closeStored, h, true_and]
  · simp [h]

/-! ### Examples

A link from `0` to `1` takes between `1` and `3` units, and `2` must come exactly `w` after `1`. -/

private def follow (w : ℤ) : STNU (Fin 3) (Fin 1) ℤ where
  req i j := if i = 1 ∧ j = 2 then w else if i = 2 ∧ j = 1 then (-w : ℤ) else ⊤
  act _ := 0
  tgt _ := 1
  lower _ := 1
  upper _ := 3

private theorem wellFormed_follow (w : ℤ) : (follow w).WellFormed :=
  ⟨by simp [follow], by simp [follow], fun _ _ _ => Subsingleton.elim _ _⟩

/-- The agent can act one unit after what it observes. -/
private example : (follow 1).IsDynamicallyControllable :=
  (isControllable_iff (wellFormed_follow 1)).mp (by decide +kernel)

/-- It cannot act at the same time. -/
private example : ¬ (follow 0).IsDynamicallyControllable := fun h =>
  absurd ((isControllable_iff (wellFormed_follow 0)).mpr h) (by decide +kernel)

/-- There may be no time-points. -/
private example : (⟨fun _ _ => ⊤, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0⟩ :
    STNU (Fin 0) (Fin 0) ℤ).isControllable = true := by decide +kernel

/-- A negative entry on the diagonal cannot be met. -/
private example : (⟨fun _ _ => (-1 : ℤ), Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0⟩ :
    STNU (Fin 1) (Fin 0) ℤ).isControllable = false := by decide +kernel

/-- Neither can a link from a time-point to itself. -/
private example : (⟨fun _ _ => ⊤, fun _ => 0, fun _ => 0, fun _ => 1, fun _ => 2⟩ :
    STNU (Fin 1) (Fin 1) ℤ).isControllable = false := by decide +kernel

end Cslib.Algorithms.TemporalNetworks.STNU
