/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.TermRewriting.InfiniteTerm
public import CslibFrontier.Foundations.TermRewriting.TermGraph.Correspondence
import CslibFrontier.Foundations.TermRewriting.RankedTermGraph.Unrestricted
import CslibFrontier.Foundations.TermRewriting.TermGraph.Ranked

/-!
# Unrestricted unification on term graphs

The two inputs are finite terms selected in a valid graph. The classes formed
by identifying them may contain cycles. For example, identifying `x` with
`f(x, x)` forces a class to be its own child.

## Main results

* `Valid.unrestrictedUnifiable_iff` proves Proposition 1 of [DworkKanellakisMitchell1984]
  for substitutions into possibly infinite trees.

## References

* [*On the Sequential Nature of Unification*][DworkKanellakisMitchell1984], §2.2, p. 39.
-/

public section

namespace Cslib.TermRewriting.TermGraph.Valid

open scoped InfiniteTerm

variable {S : Type*} [Inhabited S] {G : TermGraph S} (h : G.Valid)

-- Read the substitution at variable rows. The uniqueness condition on the table
-- guarantees that the name of a variable determines its value.
private theorem realize_values {requests : List (Fin G.rows.length × Fin G.rows.length)}
    {val : Fin G.rows.length → InfiniteTerm (language S) S}
    (model : h.toRanked.Realizes requests InfiniteTerm.func val) :
    ∃ σ : S → InfiniteTerm (language S) S,
      ∀ x : Fin G.rows.length, (h.term x).realize σ = val x := by
  classical
  let names (a : S) (x : Fin G.rows.length) :=
    (G.row x).isVar = true ∧ (G.row x).name = a
  let σ a := if p : ∃ x, names a x then val p.choose else InfiniteTerm.var a
  refine ⟨σ, ?_⟩
  rintro ⟨x, hx⟩
  induction x, hx using h.induction with
  | step y hy ih =>
    rw [h.term_eq hy]
    split
    next hv =>
      have p : ∃ x, names (G.row y).name x := ⟨⟨y, hy⟩, hv, rfl⟩
      obtain ⟨vi, e⟩ := p.choose_spec
      change σ (G.row y).name = _
      exact (dite_eq_left p).trans
        (congrArg val (Fin.ext (h.unique _ p.choose.isLt _ hy vi hv e)))
    next hf =>
      rw [model.app (h.toRanked_app (Bool.eq_false_iff.mpr hf))]
      exact congrArg (InfiniteTerm.func (G.row y).name) (funext fun i => ih i i.isLt)

/-- Proposition 1 of [DworkKanellakisMitchell1984], unrestricted case. The
equivalence laws concern exactly the vertices of the input graph. Corresponding
children of related vertices must be related, and no class may contain two
distinct function symbols. -/
theorem unrestrictedUnifiable_iff {u v : ℕ} (hu : u < G.rows.length) (hv : v < G.rows.length) :
    (∃ σ : S → InfiniteTerm (language S) S, IsUnrestrictedUnifier σ (h.term u) (h.term v)) ↔
      ∃ R : ℕ → ℕ → Prop,
        Equivalence (fun x y : Fin G.rows.length => R x y) ∧
        G.IsCorrespondence R ∧ G.Homogeneous R ∧ R u v := by
  let x : Fin G.rows.length := ⟨u, hu⟩
  let y : Fin G.rows.length := ⟨v, hv⟩
  have criterion := (h.toRanked.exists_infiniteModel_iff_clashFree [(x, y)] S).trans
    (h.toWellFormed.clashFree_iff [(x, y)])
  simp only [List.forall_mem_singleton] at criterion
  rw [← criterion]
  constructor
  · rintro ⟨σ, e⟩
    let value (i : Fin G.rows.length) := (h.term i).realize σ
    refine ⟨value, ?_, ?_⟩
    · intro a n f xs ha
      have val (i : Fin G.rows.length) :
          value i = (h.toRanked.readback h.wellFounded_toRanked i).realize
            (fun j : Fin G.rows.length => σ (G.row j).name) := by
        unfold value
        rw [h.term_eq_readback i.isLt, FirstOrder.Language.Term.realize_relabel]
        rfl
      rw [val, RankedTermGraph.readback_app ha]
      exact congrArg (InfiniteTerm.func f) (funext fun i => (val (xs i)).symm)
    · intro a b ab
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp ab)
      exact e
  · rintro ⟨_, model⟩
    obtain ⟨σ, atRow⟩ := h.realize_values model
    exact ⟨σ, (atRow x).trans ((model.request (List.mem_singleton.mpr rfl)).trans (atRow y).symm)⟩

end Cslib.TermRewriting.TermGraph.Valid
