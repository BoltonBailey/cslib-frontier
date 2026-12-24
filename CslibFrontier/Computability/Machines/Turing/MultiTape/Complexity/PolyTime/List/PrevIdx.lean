/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.List.PrevIdx
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.Option

/-!
# Polynomial-time searches for the last matching index

`Cslib.listPrevIdx?` returns the last index before a cutoff at which a list entry satisfies a
predicate. Its polynomial-time form filters the candidate indices below the cutoff and the list
length, and returns the last survivor. The predicate may read the input, the cutoff is binary,
and the answer is an optional binary index.

Several searches combine by taking the maximum of their optional answers, as in
`Cslib.listPrevIdx?_any_mem`. Each step of that fold keeps one of its two arguments, so the
accumulator is always `none` or an entry of the list.

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.option_foldr_max`: the maximum of a list of optional
  binary naturals.
* `Cslib.computableInPolyTime_listPrevIdx?`: the last matching index before a binary cutoff.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

/-- The maximum of two optional binary naturals, where `none` is the least value. -/
private theorem option_max {a b : γ → Option ℕ}
    (ha : ComputableInPolyTime a encIn (encOption encNat))
    (hb : ComputableInPolyTime b encIn (encOption encNat)) :
    ComputableInPolyTime (fun x => max (a x) (b x)) encIn (encOption encNat) := by
  have h : ComputableInPolyTime
      (fun x => (a x).elim (b x) fun va => (b x).elim (some va) fun vb => some (max va vb))
      encIn (encOption encNat) := by
    refine ha.optionElimWithInput hb ?_
    have hb' := hb.comp (fst encIn encNat)
    refine hb'.optionElimWithInput ((optionSome encNat).comp (snd encIn encNat)) ?_
    exact (optionSome encNat).comp
      (binary_max' ((snd encIn encNat).comp (fst (encProd encIn encNat) encNat)) (snd _ _))
  refine h.of_enc_eq fun x => ?_
  cases a x <;> cases b x <;> rfl

/-- The maximum of a list of optional binary naturals, where `none` is the least value. -/
theorem option_foldr_max {l : γ → List (Option ℕ)}
    (hl : ComputableInPolyTime l encIn (encList (encOption encNat))) :
    ComputableInPolyTime (fun x => (l x).foldr max none) encIn (encOption encNat) := by
  have hfold := foldl_inv (encA := encOption encNat) (step := fun acc v => max v acc)
    (listReverseWithInput hl) (const none)
    (option_max (snd _ _) (fst _ _)) (fun x acc => acc = none ∨ acc ∈ l x) (fun _ => .inl rfl)
    (fun _ acc a ha hinv => by
      rcases Option.max_eq_or max_choice (a := a) (b := acc) with h | h <;> rw [h]
      exacts [.inr (List.mem_reverse.mp ha), hinv])
    (size := fun x => (encList (encOption encNat) (l x)).length + (encOption encNat none).length)
    (by growth_poly)
    fun _ _ h => h.elim (fun h => (congrArg (encOption encNat · |>.length) h).trans_le
      (Nat.le_add_left _ _)) fun hm => (length_le_encList_of_mem _ hm).trans (Nat.le_add_right _ _)
  refine hfold.of_enc_eq fun x => ?_
  rw [List.foldl_reverse]

end Turing.MultiTapeTM.ComputableInPolyTime

namespace Cslib

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- The search keeps the indices below the cutoff and the list length that hit, and
returns the last one. -/
private theorem listPrevIdx?_eq_getLast? (l : List ℕ) (P : ℕ → Bool) (k : ℕ) :
    listPrevIdx? l P k =
      ((List.range (min k l.length)).filter fun j => (l[j]?).any P).getLast? := by
  refine ForMathlib.Option.eq_of_exists_mem_ge_iff fun a => ?_
  rw [exists_mem_listPrevIdx?_iff]
  let xs := (List.range (min k l.length)).filter fun m => (l[m]?).any P
  have mem (j : ℕ) : j ∈ xs ↔ j < min k l.length ∧ ∃ w, l[j]? = some w ∧ P w = true := by
    simp [xs, Option.any_eq_true]
  constructor
  · rintro ⟨j, haj, hj, w, hw, hP⟩
    have hlt := (List.getElem?_eq_some_iff.mp hw).1
    have hm := (mem j).mpr ⟨lt_min hj hlt, w, hw, hP⟩
    have hs : xs.Pairwise (· ≤ ·) := (List.pairwise_lt_range.filter _).imp Nat.le_of_lt
    exact ⟨_, List.getLast?_eq_some_getLast (List.ne_nil_of_mem hm),
      haj.trans (hs.rel_getLast hm)⟩
  · rintro ⟨i, hi, hai⟩
    obtain ⟨hlt, hit⟩ := (mem i).mp (List.mem_of_getLast? hi)
    exact ⟨i, hai, (lt_min_iff.mp hlt).1, hit⟩

/-- `listPrevIdx? (l x) (P x) (k x)` is polynomial-time for a polynomial-time list `l` of binary
naturals, a polynomial-time predicate `P` that may read the input, and a binary cutoff `k`. -/
theorem computableInPolyTime_listPrevIdx? {γ : Type} {encIn : γ ↪ List Bool}
    {l : γ → List ℕ} {P : γ → ℕ → Bool} {k : γ → ℕ}
    (hl : ComputableInPolyTime l encIn (encList encNat))
    (hP : ComputableInPolyTime (fun p : γ × ℕ => P p.1 p.2) (encProd encIn encNat) encBool)
    (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime (fun x => listPrevIdx? (l x) (P x) (k x)) encIn (encOption encNat) := by
  have hrange := range_binary' (binary_min_unary' (length_list' hl) hk)
  have hfilt := filterWithInput (test := fun x j => ((l x)[j]?).any (P x)) hrange (by
    have hx := fst encIn encNat
    have hget := listGetElem?_binary_with (hl.comp hx) (snd encIn encNat)
    have hany := hget.optionElimWithInput (body := fun (q : γ × ℕ) v => P q.1 v)
      (const (encOut := encBool) false) (hP.comp ((hx.comp (fst _ _)).prod (snd _ _)))
    refine hany.of_enc_eq fun p => ?_
    dsimp only [Function.comp_apply]
    cases (l p.1)[p.2]? <;> rfl)
  have hlast := (ComputableInPolyTime.head? encNat).comp (listReverseWithInput hfilt)
  refine hlast.of_enc_eq fun x => ?_
  simp only [listPrevIdx?_eq_getLast?, Function.comp_apply, List.head?_reverse,
    Nat.min_comm (k x)]

end Cslib
