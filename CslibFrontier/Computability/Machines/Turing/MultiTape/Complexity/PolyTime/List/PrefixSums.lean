/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Batteries.Data.List.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import Mathlib.Data.List.SplitLengths
import Batteries.Data.List.Scan
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Foundations.Data.List.FlatMapPositions
import CslibFrontier.Tactic.RealizePPT

/-!
# Polynomial-time prefix sums, `dropLast`, and `splitLengths`

Uniform multi-tape Turing-machine polynomial-time certificates for Batteries' `List.partialSums`
(`Turing.MultiTapeTM.ComputableInPolyTime.partialSums`), `List.dropLast`
(`Turing.MultiTapeTM.ComputableInPolyTime.listDropLast`), and Mathlib's `List.splitLengths`
(`Turing.MultiTapeTM.ComputableInPolyTime.splitLengths`), built over
`Turing.MultiTapeTM.ComputableInPolyTime.unary_sum` and the closed-form identity
`Cslib.ForMathlib.List.splitLengths_eq_zip_partialSums_dropLast`. Placed beside
`PolyTime.List.Range` so unrelated list clients incur no extra dependencies.

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.partialSums`: polynomial-time certificate for
  `List.partialSums`.
* `Turing.MultiTapeTM.ComputableInPolyTime.listDropLast`: polynomial-time certificate for
  `List.dropLast`.
* `Turing.MultiTapeTM.ComputableInPolyTime.splitLengths`: polynomial-time certificate for
  `List.splitLengths`.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

private lemma partialSums_eq_map_range (xs : List ℕ) :
    xs.partialSums = (List.range (xs.length + 1)).map fun i => (xs.take i).sum := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  rw [List.getElem_partialSums hi, List.getElem_map, List.getElem_range]

/-- Uniform polynomial-time certificate for Batteries' `List.partialSums`. -/
@[fun_prop]
theorem partialSums {γ : Type} {encIn : γ ↪ List Bool}
    {xs : γ → List ℕ} (hxs : ComputableInPolyTime xs encIn (encList encUnary)) :
    ComputableInPolyTime (fun a => (xs a).partialSums) encIn (encList encUnary) := by
  have h : ComputableInPolyTime
      (fun a => (List.range ((xs a).length + 1)).map fun i => ((xs a).take i).sum)
      encIn (encList encUnary) := by
    realize_ppt
  exact h.of_enc_eq fun a => congrArg _ (partialSums_eq_map_range (xs a))

/-- Uniform polynomial-time certificate for `List.dropLast` on framed lists. -/
@[fun_prop]
theorem listDropLast {α γ : Type} {encA : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {xs : γ → List α} (hxs : ComputableInPolyTime xs encIn (encList encA)) :
    ComputableInPolyTime (fun a => (xs a).dropLast) encIn (encList encA) := by
  have h : ComputableInPolyTime (fun a => (xs a).take ((xs a).length - 1))
      encIn (encList encA) := by
    realize_ppt
  exact h.of_enc_eq fun a => congrArg _ (List.dropLast_eq_take (l := xs a))

/-- Uniform polynomial-time certificate for Mathlib's `List.splitLengths`. -/
@[fun_prop]
theorem splitLengths {α γ : Type} {encA : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {lens : γ → List ℕ} {xs : γ → List α}
    (hlens : ComputableInPolyTime lens encIn (encList encUnary))
    (hxs : ComputableInPolyTime xs encIn (encList encA)) :
    ComputableInPolyTime (fun a => (lens a).splitLengths (xs a))
      encIn (encList (encList encA)) := by
  have h : ComputableInPolyTime
      (fun a => ((lens a).partialSums.dropLast.zip (lens a)).map fun p =>
        ((xs a).drop p.1).take p.2)
      encIn (encList (encList encA)) := by
    realize_ppt
  exact h.of_enc_eq fun a =>
    congrArg _ (Cslib.ForMathlib.List.splitLengths_eq_zip_partialSums_dropLast (lens a) (xs a))

end Turing.MultiTapeTM.ComputableInPolyTime
