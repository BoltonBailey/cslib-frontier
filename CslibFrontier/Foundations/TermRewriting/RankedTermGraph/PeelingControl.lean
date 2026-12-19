/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.TermRewriting.RankedTermGraph.Synchronous

/-!
# Control of terminal leaf peeling

Peeling only adds marked vertices. A wave with no changes is a fixed point.
On a finite graph, there is a fixed point by the number of vertices. The
missing-mark and new-mark bits identify completion and stagnation.

## Main results

* `peeled_card_iff_acyclic` shows that the vertex count suffices for the cycle test.
* `peeled_flags_spec` characterizes completion and progress from successive snapshots.
-/

public section

namespace Cslib.TermRewriting.RankedTermGraph

open FirstOrder

variable {L : Language} {V : Type*}

/-- More peeling waves can only add marked vertices. -/
theorem peeled_mono (G : RankedTermGraph L V) : Monotone G.peeled := by
  apply monotone_nat_of_le_succ
  intro k
  induction k with
  | zero =>
    intro v h
    exact h.elim
  | succ k ih =>
    intro v h u hu
    exact ih u (h u hu)

/-- A stationary peeling wave leaves every subsequent wave stationary. -/
theorem peeled_eq_of_stationary {G : RankedTermGraph L V} {k j : ℕ}
    (fixed : G.peeled (k + 1) = G.peeled k) (hj : k ≤ j) :
    G.peeled j = G.peeled k := by
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    calc
      G.peeled (j + 1) = G.peeled (k + 1) := by
        funext parent
        simp only [peeled, ih]
      _ = G.peeled k := fixed

/-- An incomplete fixed point cannot be completed by any number of peeling waves. -/
theorem not_acyclic_of_peeled_stationary [Finite V] {G : RankedTermGraph L V} {k : ℕ}
    (fixed : G.peeled (k + 1) = G.peeled k) (incomplete : ¬∀ v, G.peeled k v) :
    ¬Relation.Acyclic G.Child := by
  intro hac
  obtain ⟨j, hall⟩ := (G.exists_peeled_all_iff_acyclic).mpr hac
  apply incomplete
  rcases le_total j k with hj | hj
  · exact fun v => G.peeled_mono hj v (hall v)
  · exact fun v => G.peeled_eq_of_stationary fixed hj ▸ hall v

open Classical in
private theorem card_le_marked_of_progress [Fintype V] (G : RankedTermGraph L V) (k : ℕ)
    (progress : ∀ i < k, G.peeled (i + 1) ≠ G.peeled i) :
    k ≤ (Finset.univ.filter (G.peeled k)).card := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have strict : Finset.univ.filter (G.peeled k) ⊂
        Finset.univ.filter (G.peeled (k + 1)) := by
      refine (Finset.ssubset_iff_subset_ne).2 ⟨?_, ?_⟩
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact G.peeled_mono (Nat.le_succ k) v hv
      · intro he
        apply progress k (Nat.lt_succ_self k)
        funext v
        have hm : (v ∈ Finset.univ.filter (G.peeled (k + 1))) ↔
            v ∈ Finset.univ.filter (G.peeled k) := by rw [he]
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using propext hm
    exact (ih (fun i hi => progress i (Nat.lt_succ_of_lt hi))).trans_lt
      (Finset.card_lt_card strict)

/-- By the last wave allowed by the vertex count, every vertex has been marked
or that wave added no marks. On the empty graph completion holds at wave zero. -/
theorem peeled_card_complete_or_previous [Finite V] (G : RankedTermGraph L V) :
    (∀ v, G.peeled (Nat.card V) v) ∨
      G.peeled (Nat.card V) = G.peeled (Nat.card V - 1) := by
  classical
  let : Fintype V := Fintype.ofFinite V
  by_cases complete : ∀ v, G.peeled (Nat.card V) v
  · exact Or.inl complete
  · right
    by_contra hNe
    have progress (i : ℕ) (hi : i < Nat.card V) :
        G.peeled (i + 1) ≠ G.peeled i := by
      intro fixed
      have hCard := peeled_eq_of_stationary fixed (Nat.le_of_lt hi)
      have hPrevious := peeled_eq_of_stationary fixed (j := Nat.card V - 1) (by omega)
      exact hNe (hCard.trans hPrevious.symm)
    have hSize := card_le_marked_of_progress G (Nat.card V) progress
    have hAll : Finset.univ.filter (G.peeled (Nat.card V)) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by
        simpa only [Finset.card_univ, Nat.card_eq_fintype_card] using hSize)
    exact complete fun v => (Finset.mem_filter.mp (hAll.symm ▸ Finset.mem_univ v)).2

/-- Peeling has reached a fixed point by the number of vertices. -/
theorem peeled_stationary_card [Finite V] (G : RankedTermGraph L V) :
    G.peeled (Nat.card V + 1) = G.peeled (Nat.card V) := by
  rcases G.peeled_card_complete_or_previous with hall | hfixed
  · funext v
    exact propext ⟨fun _ => hall v, fun h => G.peeled_mono (Nat.le_succ _) v h⟩
  · by_cases hzero : Nat.card V = 0
    · funext v
      let : Nonempty V := ⟨v⟩
      exact (ne_of_gt (Nat.card_pos (α := V)) hzero).elim
    · have hidx : Nat.card V - 1 + 1 = Nat.card V := by omega
      have hstep : G.peeled (Nat.card V - 1 + 1) = G.peeled (Nat.card V - 1) := by
        rwa [hidx]
      exact (peeled_eq_of_stationary hstep (by omega)).trans hfixed.symm

/-- On a finite graph, peeling for as many waves as there are vertices completes
exactly when the child relation is acyclic. -/
theorem peeled_card_iff_acyclic [Finite V] (G : RankedTermGraph L V) :
    (∀ v, G.peeled (Nat.card V) v) ↔ Relation.Acyclic G.Child := by
  constructor
  · intro h
    exact (G.exists_peeled_all_iff_acyclic).mp ⟨_, h⟩
  · intro h
    by_contra incomplete
    exact not_acyclic_of_peeled_stationary (G.peeled_stationary_card) incomplete h

/-- On successive Boolean mark snapshots, reduction by OR of the missing-mark
bits detects incomplete peeling, and OR of the new-mark bits detects progress.
An incomplete wave with no new marks certifies a cycle. -/
theorem peeled_flags_spec [Finite V] {G : RankedTermGraph L V} {k : ℕ}
    {before after : V → Bool} {missing changed : Bool}
    (oldMarks : ∀ v, before v = true ↔ G.peeled k v)
    (newMarks : ∀ v, after v = true ↔ G.peeled (k + 1) v)
    (missingSpec : missing = true ↔ ∃ v, after v = false)
    (changedSpec : changed = true ↔ ∃ v, before v = false ∧ after v = true) :
    (missing = false ↔ ∀ v, G.peeled (k + 1) v) ∧
    (changed = false ↔ G.peeled (k + 1) = G.peeled k) ∧
    (missing = true → changed = false → ¬Relation.Acyclic G.Child) := by
  have missingFalse : missing = false ↔ ∀ v, G.peeled (k + 1) v := by
    rw [← Bool.not_eq_true, missingSpec, not_exists]
    simp only [Bool.not_eq_false, newMarks]
  have changedFalse : changed = false ↔ G.peeled (k + 1) = G.peeled k := by
    rw [← Bool.not_eq_true, changedSpec]
    constructor
    · intro noChange
      funext v
      apply propext
      refine ⟨?_, G.peeled_mono (Nat.le_succ k) v⟩
      intro hn
      by_contra hOld
      have hbit : before v = false := Bool.eq_false_of_not_eq_true fun hb =>
        hOld ((oldMarks v).mp hb)
      exact noChange ⟨v, hbit, (newMarks v).mpr hn⟩
    · intro fixed hChange
      obtain ⟨v, hb, ha⟩ := hChange
      have hOld : before v = true := (oldMarks v).mpr (fixed ▸ (newMarks v).mp ha)
      simp [hb] at hOld
  refine ⟨missingFalse, changedFalse, ?_⟩
  intro hMissing hNoChange
  have fixed := changedFalse.mp hNoChange
  apply not_acyclic_of_peeled_stationary fixed
  intro hAll
  have hFinal : ∀ v, G.peeled (k + 1) v := fixed.symm ▸ hAll
  have hFalse := missingFalse.mpr hFinal
  simp [hMissing] at hFalse

end Cslib.TermRewriting.RankedTermGraph
