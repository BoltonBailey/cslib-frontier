/-
Copyright (c) 2026 OpenAI, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Foundations.Data.List.CommonPrefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Polynomial-time prefix scans

First-match indices and taking or dropping an initial segment are polynomial-time, including
when the predicate captures the input. The first-match rule is extracted from the native edge-CSP
walk API; the prefix rule also serves its ancestry construction.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

variable {α β : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool}
  {xs : α → List β} {pred : α → β → Bool}

/-- Find the first matching position, in unary; if there is none, return the list length. -/
@[fun_prop] theorem findIdxWithInput
    (hx : ComputableInPolyTime xs enc (encList encB))
    (hp : ComputableInPolyTime (fun p : α × β => pred p.1 p.2) (encProd enc encB) encBool) :
    ComputableInPolyTime (fun a => (xs a).findIdx (pred a)) enc encUnary := by
  have h := (idxOf encBool).comp ((mapWithInput hx hp).prod (const true))
  simpa [List.idxOf, List.findIdx_map, Function.comp_def] using h

/-- Take the maximal prefix passing an input-dependent polynomial-time predicate. -/
@[fun_prop] theorem takeWhileWithInput
    (hx : ComputableInPolyTime xs enc (encList encB))
    (hp : ComputableInPolyTime (fun p : α × β => pred p.1 p.2) (encProd enc encB) encBool) :
    ComputableInPolyTime (fun a => (xs a).takeWhile (pred a)) enc (encList encB) := by
  have hn := findIdxWithInput (pred := fun a b => !(pred a b)) hx (by fun_prop)
  simpa only [List.takeWhile_eq_take_findIdx_not] using
    (ComputableInPolyTime.listTakeWithInput hx hn)

/-- Drop the maximal prefix passing an input-dependent polynomial-time predicate. -/
@[fun_prop] theorem dropWhileWithInput
    (hx : ComputableInPolyTime xs enc (encList encB))
    (hp : ComputableInPolyTime (fun p : α × β => pred p.1 p.2) (encProd enc encB) encBool) :
    ComputableInPolyTime (fun a => (xs a).dropWhile (pred a)) enc (encList encB) := by
  have hn := findIdxWithInput (pred := fun a b => !(pred a b)) hx (by fun_prop)
  simpa only [List.dropWhile_eq_drop_findIdx_not] using
    (ComputableInPolyTime.listDropWithInput hx hn)

private theorem eraseP_eq_take_drop_findIdx {β : Type*} (p : β → Bool) (l : List β) :
    l.eraseP p = l.take (l.findIdx p) ++ l.drop (l.findIdx p + 1) := by
  rw [List.eraseP_eq_eraseIdx, List.findIdx_eq_getD_findIdx?]
  cases l.findIdx? p with
  | none => simp
  | some i => simpa using List.eraseIdx_eq_take_drop_succ l i

/-- Erase the first element satisfying an input-dependent polynomial-time predicate. -/
@[fun_prop] theorem erasePWithInput
    (hx : ComputableInPolyTime xs enc (encList encB))
    (hp : ComputableInPolyTime (fun p : α × β => pred p.1 p.2) (encProd enc encB) encBool) :
    ComputableInPolyTime (fun a => (xs a).eraseP (pred a)) enc (encList encB) := by
  have hk := findIdxWithInput hx hp
  have hk1 : ComputableInPolyTime (fun a => (xs a).findIdx (pred a) + 1) enc encUnary := by
    fun_prop
  have heq : (fun a => (xs a).eraseP (pred a)) = fun a =>
      (xs a).take ((xs a).findIdx (pred a)) ++ (xs a).drop ((xs a).findIdx (pred a) + 1) :=
    funext fun a => eraseP_eq_take_drop_findIdx (pred a) (xs a)
  rw [heq]
  have h1 := listTakeWithInput hx hk
  have h2 := listDropWithInput hx hk1
  exact (listAppend encB).comp (h1.prod h2)

/-- Erase the first occurrence of a polynomial-time element from a polynomial-time list. -/
@[fun_prop] theorem eraseWithInput [DecidableEq β] {y : α → β}
    (hx : ComputableInPolyTime xs enc (encList encB))
    (hy : ComputableInPolyTime y enc encB) :
    ComputableInPolyTime (fun a => (xs a).erase (y a)) enc (encList encB) := by
  have heq : (fun a => (xs a).erase (y a)) = fun a => (xs a).eraseP (y a == ·) :=
    funext fun a => List.erase_eq_eraseP (a := y a) (l := xs a)
  rw [heq]
  exact erasePWithInput hx (by fun_prop)

/-- Erasing a member `a ∈ l` splits the framed list encoding length into the framed element
`delimit (encB a)` and the remaining encoded list. -/
theorem length_encList_erase_of_mem [DecidableEq β] (encB : β ↪ List Bool) {l : List β} {a : β}
    (ha : a ∈ l) :
    (encList encB l).length =
      (Cslib.Encoding.delimit (encB a)).length + (encList encB (l.erase a)).length := by
  have hp := (List.Perm.flatMap_right (Cslib.Encoding.delimit ∘ encB)
    (List.perm_cons_erase ha)).length_eq
  change (encList encB l).length = (encList encB (a :: l.erase a)).length at hp
  simpa only [encList_cons, List.length_append] using hp

/-- Split two polynomial-time lists along their longest common prefix. -/
@[fun_prop] theorem splitCommonPrefix [DecidableEq β] {ys : α → List β}
    (hx : ComputableInPolyTime xs enc (encList encB))
    (hy : ComputableInPolyTime ys enc (encList encB)) :
    ComputableInPolyTime (fun a => Cslib.ForMathlib.List.splitCommonPrefix (xs a) (ys a))
      enc (encProd (encList encB) (encProd (encList encB) (encList encB))) := by
  have heq : (fun a => Cslib.ForMathlib.List.splitCommonPrefix (xs a) (ys a)) =
      fun a =>
        let k := ((xs a).zip (ys a)).findIdx fun p => decide (p.1 ≠ p.2)
        ((xs a).take k, (xs a).drop k, (ys a).drop k) :=
    funext fun a => Cslib.ForMathlib.List.splitCommonPrefix_eq_findIdx (xs a) (ys a)
  rw [heq]
  have hzip : ComputableInPolyTime (fun a => (xs a).zip (ys a)) enc
      (encList (encProd encB encB)) := (zip encB encB).comp (hx.prod hy)
  have hk : ComputableInPolyTime
      (fun a => ((xs a).zip (ys a)).findIdx fun p => decide (p.1 ≠ p.2)) enc encUnary :=
    findIdxWithInput hzip (by fun_prop)
  exact (listTakeWithInput hx hk).prod ((listDropWithInput hx hk).prod (listDropWithInput hy hk))

end Turing.MultiTapeTM.ComputableInPolyTime
