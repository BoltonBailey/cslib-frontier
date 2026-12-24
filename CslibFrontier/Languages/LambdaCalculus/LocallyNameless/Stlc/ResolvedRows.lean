/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.ArrayCompiler
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Untyped.NodeCount

/-!
# Resolving a fragment into designated rows

Given enough distinct row indices and one owner per enclosing binder,
fill the designated rows in preorder. The construction leaves all other
rows unchanged. It needs a well-scoped input and no typing witness.

## Main results

* `ResolvedLayout.realize` gives a layout on any such list of indices.
* `ResolvedLayout.preorder_length` counts the source rows of any layout.
-/

public section

namespace Cslib.LambdaCalculus.LocallyNameless.Stlc

open Untyped

universe u

variable {Var : Type u} {n : ℕ} {t : Term Var} {rows : Fin n → ScopedRow n}
  {scope : List (Fin n)} {root : Fin n}

namespace ResolvedLayout

/-- Every source occurrence contributes one row in preorder. -/
theorem preorder_length (source : ResolvedLayout rows scope root t) :
    source.preorder.length = Term.nodeCount t := by
  induction source <;> simp [preorder, Term.nodeCount, *]

/-- The layout resolves every occurrence to a binder, leaving no free names. -/
theorem no_free [DecidableEq Var] (source : ResolvedLayout rows scope root t) :
    t.fv = ∅ := by
  induction source <;> simp_all

private theorem replace {other : Fin n → ScopedRow n}
    (source : ResolvedLayout rows scope root t)
    (same : ∀ i ∈ source.preorder, other i = rows i) :
    ∃ fresh : ResolvedLayout other scope root t, fresh.preorder = source.preorder := by
  induction source with
  | bound lookup eq =>
    exact ⟨.bound lookup ((same _ (by simp [preorder])).trans eq), rfl⟩
  | abs eq _ ih =>
    obtain ⟨body, h⟩ := ih (fun i hi => same i (by simp [preorder, hi]))
    refine ⟨.abs ((same _ (by simp [preorder])).trans eq) body, ?_⟩
    simp only [preorder, h]
  | app eq _ _ left right =>
    obtain ⟨f, hf⟩ := left (fun i hi => same i (by simp [preorder, hi]))
    obtain ⟨a, ha⟩ := right (fun i hi => same i (by simp [preorder, hi]))
    refine ⟨.app ((same _ (by simp [preorder])).trans eq) f a, ?_⟩
    simp only [preorder, hf, ha]

/-- Fill a list of fresh physical rows with the scope-resolved preorder traversal.
This is a representation theorem. It involves no assumption about typing. -/
theorem realize [DecidableEq Var] (free : t.fv = ∅) (closedAt : t.LcAt scope.length)
    (places : List (Fin n)) (unique : places.Nodup) (size : places.length = Term.nodeCount t)
    (initial : Fin n → ScopedRow n) :
    ∃ (out : Fin n → ScopedRow n) (root : Fin n) (view : ResolvedLayout out scope root t),
      view.preorder = places ∧ ∀ i ∉ places, out i = initial i := by
  induction t generalizing scope places initial with
  | fvar x => simp at free
  | bvar i =>
    obtain ⟨r, rfl⟩ := List.length_eq_one_iff.mp size
    have hi : i < scope.length := by simpa using closedAt
    let out := Function.update initial r (.bound scope[i])
    refine ⟨out, r, .bound (List.getElem?_eq_getElem hi) (Function.update_self ..), rfl, ?_⟩
    intro j hj
    exact Function.update_of_ne (by simpa using hj) _ _
  | abs body ih =>
    cases places with
    | nil => simp [Term.nodeCount] at size
    | cons r rest =>
      obtain ⟨outside, distinct⟩ := List.nodup_cons.mp unique
      obtain ⟨table, child, view, pre, keep⟩ := ih (scope := r :: scope) free closedAt rest
        distinct (Nat.succ.inj size) initial
      let out := Function.update table r (.abs child)
      obtain ⟨updated, eq⟩ := replace (other := out) view (fun j hj =>
        Function.update_of_ne (fun h : j = r => outside (h ▸ pre ▸ hj)) _ _)
      refine ⟨out, r, .abs (Function.update_self ..) updated,
        by rw [preorder, eq, pre], ?_⟩
      intro j hj
      simp only [List.mem_cons, not_or] at hj
      exact (Function.update_of_ne hj.1 _ _).trans (keep j hj.2)
  | app f a ihf iha =>
    cases places with
    | nil => simp [Term.nodeCount] at size
    | cons r rest =>
      have length : rest.length = Term.nodeCount f + Term.nodeCount a := Nat.succ.inj size
      obtain ⟨outside, distinct⟩ := List.nodup_cons.mp unique
      let left := rest.take (Term.nodeCount f)
      let right := rest.drop (Term.nodeCount f)
      have split : left ++ right = rest := List.take_append_drop _ _
      rw [← split] at distinct
      obtain ⟨ul, ur, apart⟩ := List.nodup_append'.mp distinct
      simp only [Term.fv, Finset.union_eq_empty] at free
      simp only [Term.LcAt, Bool.and_eq_true] at closedAt
      obtain ⟨first, i, vf, pf, kf⟩ := ihf free.1 closedAt.1 left ul
        (List.length_take_of_le (by omega)) initial
      obtain ⟨last, j, va, pa, ka⟩ := iha free.2 closedAt.2 right ur
        (by simp [right, length]) first
      let out := Function.update last r (.app i j)
      have stable {x} (hx : x ∈ rest) : out x = last x :=
        Function.update_of_ne (fun h : x = r => outside (h ▸ hx)) _ _
      rw [← split] at stable
      obtain ⟨fn, hf⟩ := replace (other := out) vf (by
        rw [pf]
        exact fun x hx => (stable (List.mem_append_left _ hx)).trans
          (ka x (List.disjoint_left.mp apart hx)))
      obtain ⟨arg, ha⟩ := replace (other := out) va (by
        rw [pa]
        exact fun x hx => stable (List.mem_append_right _ hx))
      refine ⟨out, r, .app (Function.update_self ..) fn arg,
        by rw [preorder, hf, ha, pf, pa, split], ?_⟩
      intro x hx
      rw [← split, List.mem_cons, List.mem_append, not_or, not_or] at hx
      exact (Function.update_of_ne hx.1 _ _).trans ((ka x hx.2.2).trans (kf x hx.2.1))

end ResolvedLayout

end Cslib.LambdaCalculus.LocallyNameless.Stlc
