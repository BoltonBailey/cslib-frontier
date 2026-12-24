/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Basic
public import Mathlib.Basic.Finite.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Foundations.Data.List.Fold

/-!
# Polynomial-space finite dispatch

Plain finite-tag dispatch for `Turing.MultiTapeTM.ComputableInPolySpace`, mirroring
`Turing.MultiTapeTM.ComputableInPolyTime.finite_cases`. A computed tag in any `Finite` type selects
among certified polynomial-space branches while retaining the full captured input, with arbitrary
tag and output encodings and no default inhabitant requirement.

## Main results

* `Turing.MultiTapeTM.ComputableInPolySpace.finite_cases`: polynomial-space dispatch on a computed
  finite tag, retaining the captured input in each branch.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolySpace

/-- A computed finite tag selects a certified polynomial-space branch while retaining the captured
input. Neither the tag nor the result type requires a default inhabitant. -/
theorem finite_cases
    {α β Tag : Type} [Finite Tag] {input : α ↪ List Bool} {output : β ↪ List Bool}
    {tagEncoding : Tag ↪ List Bool} {tag : α → Tag} {branch : Tag → α → β}
    (htag : ComputableInPolySpace tag input tagEncoding)
    (hbranch : ∀ choice, ComputableInPolySpace (branch choice) input output) :
    ComputableInPolySpace (fun a => branch (tag a) a) input output := by
  classical
  let _ := Fintype.ofFinite Tag
  cases isEmpty_or_nonempty Tag with
  | inl hempty =>
    let : IsEmpty α := ⟨fun a => isEmptyElim (tag a)⟩
    exact of_polyTime (ComputableInPolyTime.of_finite _)
  | inr hnonempty =>
    let fallback := Classical.choice hnonempty
    have heq (choice : Tag) :
        ComputableInPolySpace (fun a => decide (tag a = choice)) input encBool :=
      (of_polyTime (ComputableInPolyTime.decide_eq' .id' (.const choice))).comp htag
    have hselect (tags : List Tag) : ComputableInPolySpace (fun a =>
        tags.foldr (fun choice rest => if tag a = choice then branch choice a else rest)
          (branch fallback a)) input output := by
      induction tags with
      | nil => exact hbranch fallback
      | cons choice tags ih =>
        exact ((heq choice).ite (hbranch choice) ih).congr fun a => by
          simp only [List.foldr_cons, decide_eq_true_eq]
    simpa only [List.foldr_ite_eq_of_mem, Finset.mem_toList, Finset.mem_univ] using
      hselect (Finset.univ.toList : List Tag)

end Turing.MultiTapeTM.ComputableInPolySpace
