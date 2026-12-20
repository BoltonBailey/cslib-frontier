/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (cslib / Mathlib)

public import CslibFrontier.Init
public import Cslib.Foundations.Relation.Defs
public import Mathlib.Data.Finset.Defs
public import Mathlib.Order.RelClasses
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Order.Extension.Linear

/-!
# Finite extrema and topological orders for acyclic relations

Complements `CslibFrontier.Foundations.Relation.Acyclic` (cycles and `ℕ`-valued topological ranks)
with order-theoretic consequences of acyclicity (`Relation.Acyclic r := Std.Irrefl (TransGen r)`):

* Transitive irreflexive relations (`Cslib.ForMathlib.Relation.Acyclic.of_trans_irrefl`) are
  acyclic (well-founded relations are directly acyclic via `WellFounded.transGen` and
  `WellFounded.irrefl`).
* Every nonempty finite set has `TransGen`-minimal
  (`Cslib.ForMathlib.Relation.Acyclic.exists_minimal_mem`) and `TransGen`-maximal
  (`Cslib.ForMathlib.Relation.Acyclic.exists_maximal_mem`) elements under any acyclic relation,
  with no finiteness or decidability assumptions on the ambient type.
* Every finite set admits a duplicate-free topological enumeration along which no `TransGen` path
  points backwards (`Cslib.ForMathlib.Relation.Acyclic.exists_topological_list`).
* Every acyclic relation on an arbitrary type extends to a strict total order by the Szpilrajn
  extension theorem (`Cslib.ForMathlib.Relation.Acyclic.exists_strictTotalOrder`).

## Main results

* `Cslib.ForMathlib.Relation.Acyclic.of_trans_irrefl`: every transitive irreflexive relation is
  acyclic.
* `Cslib.ForMathlib.Relation.Acyclic.exists_minimal_mem`: minimal element of a nonempty `Finset`
  under an acyclic relation.
* `Cslib.ForMathlib.Relation.Acyclic.exists_maximal_mem`: maximal element of a nonempty `Finset`
  under an acyclic relation.
* `Cslib.ForMathlib.Relation.Acyclic.exists_topological_list`: duplicate-free topological
  enumeration of a `Finset`.
* `Cslib.ForMathlib.Relation.Acyclic.exists_strictTotalOrder`: Szpilrajn strict total order
  extension of an acyclic relation.
-/

public section

namespace Cslib.ForMathlib.Relation

open _root_.Relation

variable {α : Type*} {r : α → α → Prop}

/-- Every transitive irreflexive relation (in particular every strict order) is acyclic. -/
theorem Acyclic.of_trans_irrefl [IsTrans α r] [Std.Irrefl r] : Acyclic r :=
  ⟨fun a h => irrefl a (transGen_minimal (fun _ _ hr => hr) a a h)⟩

/-- Every nonempty finite set has a `TransGen`-minimal element under an acyclic relation. -/
theorem Acyclic.exists_minimal_mem (hr : Acyclic r) {s : Finset α} (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ x ∈ s, ¬ TransGen r x m := by
  classical
  let anc (x : α) : ℕ := (s.filter fun y => TransGen r y x).card
  obtain ⟨m, hm, hmin⟩ := s.exists_min_image anc hs
  refine ⟨m, hm, fun x hx hxm => not_lt_of_ge (hmin x hx) (Finset.card_lt_card ?_)⟩
  refine (Finset.ssubset_iff_of_subset fun y hy => ?_).mpr
    ⟨x, Finset.mem_filter.mpr ⟨hx, hxm⟩, fun h => hr.irrefl x (Finset.mem_filter.mp h).2⟩
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2.trans hxm⟩

/-- Every nonempty finite set has a `TransGen`-maximal element under an acyclic relation. -/
theorem Acyclic.exists_maximal_mem (hr : Acyclic r) {s : Finset α} (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ x ∈ s, ¬ TransGen r m x := by
  have hflip : Acyclic (flip r) := ⟨fun a h => hr.irrefl a (transGen_swap.mp h)⟩
  obtain ⟨m, hm, hmin⟩ := Acyclic.exists_minimal_mem hflip hs
  exact ⟨m, hm, fun x hx hmx => hmin x hx (transGen_swap.mpr hmx)⟩

/-- Every finite set admits a duplicate-free topological enumeration along which no `TransGen`
path of an acyclic relation points backwards. -/
theorem Acyclic.exists_topological_list (hr : Acyclic r) (s : Finset α) :
    ∃ l : List α, l.Nodup ∧ (∀ x, x ∈ l ↔ x ∈ s) ∧ l.Pairwise fun a b => ¬ TransGen r b a := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨[], List.nodup_nil, by simp, List.Pairwise.nil⟩
    obtain ⟨m, hm, hmin⟩ := Acyclic.exists_minimal_mem hr hs
    obtain ⟨l, hnd, hmem, hpw⟩ := ih (s.erase m) (Finset.erase_ssubset hm)
    refine ⟨m :: l,
      List.nodup_cons.mpr ⟨fun h => (Finset.mem_erase.mp ((hmem m).mp h)).1 rfl, hnd⟩,
      fun x => ?_,
      List.pairwise_cons.mpr
        ⟨fun b hb => hmin b (Finset.mem_of_mem_erase ((hmem b).mp hb)), hpw⟩⟩
    rw [List.mem_cons, hmem, Finset.mem_erase]
    exact ⟨fun h => h.elim (· ▸ hm) And.right, fun hx =>
      (eq_or_ne x m).imp id fun hxm => ⟨hxm, hx⟩⟩

/-- Every acyclic relation extends to a strict total order (via the Szpilrajn extension theorem
`extend_partialOrder`). -/
theorem Acyclic.exists_strictTotalOrder (hr : Acyclic r) :
    ∃ lt : α → α → Prop, IsStrictTotalOrder α lt ∧ ∀ ⦃a b⦄, r a b → lt a b := by
  have : IsPartialOrder α (ReflTransGen r) :=
    { refl := fun _ => .refl
      trans := fun _ _ _ => ReflTransGen.trans
      antisymm := fun a b hab hba => by
        rcases reflTransGen_iff_eq_or_transGen.mp hab with rfl | hab
        · rfl
        rcases reflTransGen_iff_eq_or_transGen.mp hba with rfl | hba
        · rfl
        exact (hr.irrefl a (hab.trans hba)).elim }
  obtain ⟨s, hs, hrs⟩ := extend_partialOrder (ReflTransGen r)
  refine ⟨fun a b => s a b ∧ a ≠ b,
    { irrefl := fun _ h => h.2 rfl
      trans := fun _ _ _ hab hbc =>
        ⟨hs.trans _ _ _ hab.1 hbc.1, fun hac => hab.2 (hs.antisymm _ _ hab.1 (hac ▸ hbc.1))⟩
      trichotomous := fun a b hab hba => by
        by_contra hne
        rcases hs.total a b with h | h
        · exact hab ⟨h, hne⟩
        · exact hba ⟨h, Ne.symm hne⟩ },
    fun a b hab => ⟨hrs a b (.single hab), by rintro rfl; exact hr.irrefl a (.single hab)⟩⟩

end Cslib.ForMathlib.Relation
