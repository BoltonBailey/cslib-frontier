/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.EditDistance.HirschbergBase
public import CslibFrontier.Algorithms.Lean.EditDistance.HirschbergSplit
public import CslibFrontier.Algorithms.Lean.EditDistance.LCS

/-!
# Pure divide-and-conquer correctness step for Hirschberg alignment

This module establishes only the pure functional divide-and-conquer correctness step toward
Hirschberg's `O(mn)`-time, `O(m + n)`-space alignment and longest-common-subsequence theorem
(after [Hirschberg, Algorithm C, p. 342, and minimum-trace-cost variant, p. 343][Hirschberg1975]
and [Kleinberg–Tardos, §§6.6–6.7, (6.19)–(6.20)][KleinbergTardos2006]), not the cited machine
time and space theorem ([#9553](https://github.com/cslib-community/cslib-frontier/issues/9553)).
Here recursive calls slice `List α` inputs with `List.take`, `List.drop` and `List.reverse` with
no machine time or space model; certifying `O(mn)` time and `O(m + n)` space on the Word-RAM is
tracked in [#9553](https://github.com/cslib-community/cslib-frontier/issues/9553).

`hirschbergAlign` splits the longer input in half, uses the forward and reverse score rows
(`bestSplit`) to find a target column where some optimal alignment crosses the split, solves the
two smaller problems recursively, and joins their scripts without re-traversing them. When it
exchanges the inputs to place the shorter word across the score row, it transposes the costs and
emits operations in the original direction, supporting arbitrary natural-number insertion,
deletion and substitution costs. `hirschbergLCS` keeps the matched letters of an optimal
insertion–deletion alignment.

## Main definitions

* `Cslib.Algorithms.Lean.EditDistance.Costs.transpose`,
  `Cslib.Algorithms.Lean.EditDistance.EditOp.transpose`: reversed-direction letter costs and edit
  operations.
* `Cslib.Algorithms.Lean.EditDistance.hirschbergAlign`: pure divide-and-conquer edit-script
  reconstruction over `List α`.
* `Cslib.Algorithms.Lean.EditDistance.hirschbergLCS`: pure divide-and-conquer longest common
  subsequence reconstruction over `List α`.

## Main results

* `Cslib.Algorithms.Lean.EditDistance.EditScript.transpose_spec`,
  `Cslib.Algorithms.Lean.EditDistance.editDist_transpose`: transposing operations swaps source and
  target under transposed costs and preserves edit distance.
* `Cslib.Algorithms.Lean.EditDistance.hirschbergAlign_spec`: pure functional correctness step
  showing `hirschbergAlign C x y` is a valid script from `x` to `y` of cost `editDist C x y`.
* `Cslib.Algorithms.Lean.EditDistance.hirschbergLCS_spec`: pure functional correctness step showing
  `hirschbergLCS x y` is a common subsequence of length `lcsLength x y`.

## References

* [D. S. Hirschberg, *A linear space algorithm for computing maximal common
  subsequences*][Hirschberg1975]
* [J. Kleinberg and É. Tardos, *Algorithm Design*][KleinbergTardos2006]
-/

public section

namespace Cslib.Algorithms.Lean.EditDistance

variable {α : Type*}

open EditScript

/-- Costs of running an alignment in the opposite direction. -/
@[expose] def Costs.transpose (C : Costs α) : Costs α :=
  ⟨C.ins, C.del, fun a b => C.sub b a⟩

/-- Reverse the direction of a single edit operation. -/
@[expose] def EditOp.transpose : EditOp α → EditOp α
  | .del a => .ins a
  | .ins b => .del b
  | .sub a b => .sub b a

/-- Swapping the sides of each operation exchanges the words consumed and produced and
charges the transposed costs. Operations stay in their original order. -/
theorem EditScript.transpose_spec (C : Costs α) (s : EditScript α) :
    src (s.map EditOp.transpose) = s.tgt ∧ tgt (s.map EditOp.transpose) = s.src ∧
      cost C (s.map EditOp.transpose) = s.cost C.transpose := by
  induction s with
  | nil => simp
  | cons o s ih =>
    obtain ⟨hs, ht, hc⟩ := ih
    cases o <;> simp [EditOp.transpose, EditOp.src, EditOp.tgt, EditOp.cost,
      Costs.transpose, hs, ht, hc]

private theorem editDist_le_transpose (C : Costs α) (x y : List α) :
    editDist C x y ≤ editDist C.transpose y x := by
  let s := optScript C.transpose y x
  obtain ⟨hs, ht, hc⟩ := EditScript.transpose_spec C s
  simpa only [hs, ht, hc, s, src_optScript, tgt_optScript, cost_optScript] using
    editDist_le_cost C (s.map EditOp.transpose)

/-- Swapping the input words preserves edit distance when the costs are transposed as well. -/
theorem editDist_transpose (C : Costs α) (x y : List α) :
    editDist C.transpose y x = editDist C x y :=
  le_antisymm (editDist_le_transpose C.transpose y x) (editDist_le_transpose C x y)

private def buildScript (C : Costs α) (emit : EditOp α → EditOp α) :
    List α → List α → EditScript α → EditScript α
  | [], y, tail => y.foldr (fun b out => emit (.ins b) :: out) tail
  | a :: xs, [], tail => (a :: xs).foldr (fun a out => emit (.del a) :: out) tail
  | [a], b :: ys, tail => (singletonAlign C a (b :: ys)).foldr (fun o out => emit o :: out) tail
  | a :: b :: xs, c :: ys, tail =>
    let x := a :: b :: xs
    let y := c :: ys
    let left := x.take (x.length / 2)
    let right := x.drop (x.length / 2)
    let k := bestSplit C left right y
    buildScript C emit left (y.take k) (buildScript C emit right (y.drop k) tail)
termination_by x _ _ => x.length
decreasing_by all_goals simp; omega

/-- Pure functional divide-and-conquer edit-script reconstruction over `List α` (after
[Hirschberg, p. 343][Hirschberg1975] and [Kleinberg–Tardos, §6.7][KleinbergTardos2006]), slicing
sublists without a machine time or space bound
([#9553](https://github.com/cslib-community/cslib-frontier/issues/9553)). -/
def hirschbergAlign (C : Costs α) (x y : List α) : EditScript α :=
  if y.length ≤ x.length then buildScript C id x y []
  else buildScript C.transpose EditOp.transpose y x []

private theorem buildScript_spec (C : Costs α) (x y : List α) :
    ∃ s : EditScript α, s.src = x ∧ s.tgt = y ∧ s.cost C = editDist C x y ∧
      ∀ emit tail, buildScript C emit x y tail = s.map emit ++ tail := by
  match x, y with
  | [], ys =>
    obtain ⟨hs, ht, hc⟩ := optScript_spec C [] ys
    refine ⟨optScript C [] ys, hs, ht, hc, ?_⟩
    intro emit tail
    simp [buildScript, optScript_nil, List.map_map]
  | a :: xs, [] =>
    have hdel (z : List α) : optScript C z [] = z.map EditOp.del := by
      induction z <;> simp [optScript_nil, optScript_cons_nil, *]
    obtain ⟨hs, ht, hc⟩ := optScript_spec C (a :: xs) []
    refine ⟨optScript C (a :: xs) [], hs, ht, hc, ?_⟩
    intro emit tail
    simp [buildScript, hdel, List.map_map]
  | [a], b :: ys =>
    obtain ⟨hs, ht, hc⟩ := singletonAlign_spec C a (b :: ys)
    refine ⟨singletonAlign C a (b :: ys), hs, ht, hc, ?_⟩
    intro emit tail
    simp [buildScript]
  | a :: b :: xs, c :: ys =>
    let x := a :: b :: xs
    let y := c :: ys
    let left := x.take (x.length / 2)
    let right := x.drop (x.length / 2)
    let k := bestSplit C left right y
    obtain ⟨s, hs, ht, hc, hbuild⟩ := buildScript_spec C left (y.take k)
    obtain ⟨t, hs', ht', hc', hbuild'⟩ := buildScript_spec C right (y.drop k)
    refine ⟨s ++ t, ?_, ?_, ?_, ?_⟩
    · rw [src_append, hs, hs', List.take_append_drop]
    · rw [tgt_append, ht, ht', List.take_append_drop]
    · rw [cost_append, hc, hc', bestSplit_spec, List.take_append_drop]
    · intro emit tail
      simp only [buildScript]
      change buildScript C emit left (y.take k) (buildScript C emit right (y.drop k) tail) = _
      rw [hbuild', hbuild, List.map_append, List.append_assoc]
termination_by x.length
decreasing_by all_goals simp [*]; omega

/-- Pure functional divide-and-conquer correctness step toward Hirschberg's `O(mn)`-time,
`O(m + n)`-space alignment theorem (after [Hirschberg, p. 343][Hirschberg1975] and
[Kleinberg–Tardos, §6.7, (6.19)–(6.20)][KleinbergTardos2006]), not the cited machine time and
space result ([#9553](https://github.com/cslib-community/cslib-frontier/issues/9553)):
`hirschbergAlign C x y` consumes `x`, produces `y`, and attains `editDist C x y` for arbitrary
natural-number letter costs. -/
theorem hirschbergAlign_spec (C : Costs α) (x y : List α) :
    (hirschbergAlign C x y).src = x ∧ (hirschbergAlign C x y).tgt = y ∧
      (hirschbergAlign C x y).cost C = editDist C x y := by
  unfold hirschbergAlign
  split
  · obtain ⟨s, hs, ht, hc, h⟩ := buildScript_spec C x y
    rw [h, List.map_id, List.append_nil]
    exact ⟨hs, ht, hc⟩
  · obtain ⟨s, hs, ht, hc, h⟩ := buildScript_spec C.transpose y x
    obtain ⟨hst, htt, hct⟩ := EditScript.transpose_spec C s
    rw [h, List.append_nil]
    exact ⟨hst.trans ht, htt.trans hs, hct.trans (hc.trans (editDist_transpose C x y))⟩

/-- Pure functional divide-and-conquer longest-common-subsequence reconstruction over `List α`
(after [Hirschberg, Algorithm C, p. 342][Hirschberg1975]), keeping the matched letters of
`hirschbergAlign Costs.indel x y` without a machine time or space bound
([#9553](https://github.com/cslib-community/cslib-frontier/issues/9553)). -/
def hirschbergLCS [DecidableEq α] (x y : List α) : List α :=
  (hirschbergAlign Costs.indel x y).kept

/-- Pure functional divide-and-conquer correctness step toward Hirschberg's `O(mn)`-time,
`O(m + n)`-space longest-common-subsequence theorem (after
[Hirschberg, Algorithm C, p. 342][Hirschberg1975]), not the cited machine time and space result
([#9553](https://github.com/cslib-community/cslib-frontier/issues/9553)): `hirschbergLCS x y` is a
sublist of both inputs and attains `lcsLength x y`. -/
theorem hirschbergLCS_spec [DecidableEq α] (x y : List α) :
    (hirschbergLCS x y).Sublist x ∧ (hirschbergLCS x y).Sublist y ∧
      (hirschbergLCS x y).length = lcsLength x y := by
  let s := hirschbergAlign Costs.indel x y
  obtain ⟨hsrc, htgt, hcost⟩ := hirschbergAlign_spec Costs.indel x y
  change s.src = x at hsrc
  change s.tgt = y at htgt
  change s.cost Costs.indel = editDist Costs.indel x y at hcost
  change s.kept.Sublist x ∧ s.kept.Sublist y ∧ s.kept.length = lcsLength x y
  refine ⟨hsrc ▸ s.kept_sublist_src, htgt ▸ s.kept_sublist_tgt, ?_⟩
  have h := s.cost_indel_add_two_mul
  rw [hcost, hsrc, htgt] at h
  have := editDist_indel_add_two_mul x y
  omega

end Cslib.Algorithms.Lean.EditDistance
