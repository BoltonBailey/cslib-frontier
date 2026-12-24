/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Untyped.NodeCount
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.LcAt
import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.Properties

/-!
# Opening and closing a stack of binders

The list is ordered from innermost to outermost. Closing proceeds from its
head and opening reverses this order, preserving the indices of local binders.

## Main results

* `closeStack_spec` relates the scope, free names, size and reopening of a
  term to its representation under a stack of binders.
-/

public section

namespace Cslib.LambdaCalculus.LocallyNameless.Untyped

open Term

variable {Var : Type*} {t : Term Var}

/-- Open enclosing binders, innermost first in the list, beneath `i`
local binders. Process the outermost binder first. -/
@[expose] def openStack : ℕ → List Var → Term Var → Term Var
  | _, [], t => t
  | i, x :: xs, t => openRec i (.fvar x) (openStack (i + 1) xs t)

variable [DecidableEq Var]

/-- Bind the named variables in list order, starting at index `i`. -/
@[expose] def closeStack : ℕ → List Var → Term Var → Term Var
  | _, [], t => t
  | i, x :: xs, t => closeStack (i + 1) xs (closeRec i x t)

/-- Opening cannot introduce a name absent from the term and the stack. -/
theorem fresh_openStack {x : Var} {xs : List Var} (fresh : x ∉ t.fv) (hx : x ∉ xs)
    (i : ℕ) : x ∉ (openStack i xs t).fv := by
  induction xs generalizing i with
  | nil => exact fresh
  | cons a xs ih =>
    rw [List.mem_cons, not_or] at hx
    obtain ⟨ne, rest⟩ := hx
    have earlier := ih rest (i + 1)
    rw [openStack]
    rcases open_preserve_not_fvar i (openStack (i + 1) xs t) (.fvar a) with eq | eq <;>
      simp [eq, earlier, ne]

private theorem close_one {i : ℕ} (lc : t.LcAt i) (x : Var) :
    (closeRec i x t).LcAt (i + 1) ∧
      openRec i (.fvar x) (closeRec i x t) = t := by
  induction t generalizing i with
  | bvar j =>
    have lt : j < i := by simpa using lc
    simp [closeRec_bvar, openRec_bvar, lt.ne', Nat.lt_succ_of_lt lt]
  | fvar y =>
    by_cases h : x = y <;>
      simp [closeRec_fvar, h, openRec_fvar, openRec_bvar]
  | abs body ih =>
    obtain ⟨lc', opened⟩ := ih (i := i + 1) lc
    simp only [closeRec_abs, openRec_abs, LcAt, lc', opened, and_self]
  | app f a left right =>
    simp only [LcAt, Bool.and_eq_true] at lc
    obtain ⟨hf, ofn⟩ := left lc.1
    obtain ⟨ha, oa⟩ := right lc.2
    simp only [closeRec_app, openRec_app, LcAt, hf, ha, ofn, oa, Bool.and_self, and_self]

/-- Resolving the free variables of a locally closed term preserves its size
and syntax up to opening. The bound indices are now in the enlarged scope. -/
theorem closeStack_spec {xs : List Var} {i : ℕ} (lc : t.LcAt i) (declared : t.fv ⊆ xs.toFinset) :
    let s := closeStack i xs t
    s.fv = ∅ ∧ s.LcAt (i + xs.length) ∧ openStack i xs s = t ∧
      s.nodeCount = t.nodeCount := by
  induction xs generalizing t i with
  | nil =>
    simp only [List.toFinset_nil, Finset.subset_empty] at declared
    exact ⟨declared, lc, rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨closed, opened⟩ := close_one lc x
    have count : (closeRec i x t).nodeCount = t.nodeCount := by
      rw [← nodeCount_openRec_fvar _ x i, opened]
    have rest : (closeRec i x t).fv ⊆ xs.toFinset := by
      rw [close_rec_fv]
      intro a ha
      obtain ⟨ne, mem⟩ := Finset.mem_erase.mp ha
      simpa only [List.toFinset_cons, Finset.mem_insert, ne, false_or] using declared mem
    obtain ⟨free, indices, back, length⟩ := ih closed rest
    simp only [closeStack, openStack, List.length_cons, free, back, opened, length, count,
      true_and, and_true]
    rwa [Nat.add_right_comm] at indices

end Cslib.LambdaCalculus.LocallyNameless.Untyped
