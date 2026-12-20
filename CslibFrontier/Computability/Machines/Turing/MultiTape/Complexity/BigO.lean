/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: vendored crei:crei/tidy-universal @7f7c0696 (unsubmitted)
-- vendored: use core's fold homomorphism law for the captured-parameter identity.
-- vendored: retire superseded tidy list combinators; plain rules live in BigO/Lists.

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import Mathlib.Data.List.MinMax
import Mathlib.Order.Nat

/-!
# Charged bounds up to constants

Public entry point combining polynomial-time encoding conversions (`Complexity.PolyTime`), plain
`O`-bound combinators (`Internal.OCombinators`) and degree-bounded list operations
(`Complexity.Lists`), together with `Turing.MultiTapeTM.listMax` for bounding per-round costs over
a list. Machine normalization is confined to the internal construction proofs.

## Main definitions

* `Turing.MultiTapeTM.listMax`: largest value of a natural-valued function on the elements of a
  list, or `0` on the empty list.

## Main results

* `Turing.MultiTapeTM.le_listMax`, `Turing.MultiTapeTM.listMax_le`: universal upper-bound
  characterization of `listMax`.
-/

namespace Turing.MultiTapeTM

/-- The largest value of `f` on the elements of `l`, or `0`. -/
@[expose] public def listMax {α : Type*} (f : α → ℕ) (l : List α) : ℕ := (l.map f).foldr max 0

/-- Every element of `l` has `f`-value at most `listMax f l`. -/
public lemma le_listMax {α : Type*} {f : α → ℕ} {l : List α} {a : α} (ha : a ∈ l) :
    f a ≤ listMax f l :=
  List.le_max_of_le' 0 (List.mem_map_of_mem (f := f) ha) le_rfl

/-- If `f` is bounded above by `b` on every element of `l`, then `listMax f l ≤ b`. -/
public lemma listMax_le {α : Type*} {f : α → ℕ} {l : List α} {b : ℕ} (h : ∀ a ∈ l, f a ≤ b) :
    listMax f l ≤ b :=
  List.max_le_of_forall_le _ _ (List.forall_mem_map.mpr h)

end Turing.MultiTapeTM
