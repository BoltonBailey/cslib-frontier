/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Tactic.PolyTime.Init
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time list lookup and binary-indexed update

Provides:

* `Turing.MultiTapeTM.ComputableInPolyTime.listLookup` and `.listLookup_with`: `List.lookup` on a
  computed key and framed association list for any lawful `BEq` key type with a readable encoding.
* `Turing.MultiTapeTM.ComputableInPolyTime.listFindSome?_with`: `List.findSome?` with an
  input-dependent partial map on a framed list.
* `Turing.MultiTapeTM.ComputableInPolyTime.listGetElem?_binary`, `.listGetElem?_binary_with`,
  `.listSet_binary`, and `.listSet_binary_with`: clamped binary-indexed optional lookup (`l[i]?`)
  and update (`l.set i x`) on framed lists.
* `Turing.MultiTapeTM.length_encList_set_eq`: exact encoded-length balance when replacing a valid
  entry of a framed list.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

/-- Looking up a key in an association list of framed key-value pairs is polynomial-time
computable whenever equality of keys is decided via an injective encoding `encK` and a
`LawfulBEq K` instance. -/
theorem listLookup {K V : Type} [BEq K] [LawfulBEq K]
    (encK : K ↪ List Bool) (encV : V ↪ List Bool) :
    ComputableInPolyTime (fun p : K × List (K × V) => p.2.lookup p.1)
      (encProd encK (encList (encProd encK encV))) (encSilentOption encV) := by
  simp only [List.lookup_eq_map_find?]
  have hfind := findWith
    (beq (fst encK (encProd encK encV)) (snd encK (encProd encK encV)).fst')
    (fst encK (encList (encProd encK encV))) (snd encK (encList (encProd encK encV)))
  fun_prop

/-- Polynomial-time association-list lookup for computed keys and framed lists, registered as a
`@[program_certificate]` so `polytime` and `ppt` certify lazy-cache handlers directly. -/
@[program_certificate hlist]
theorem listLookup_with {γ K V : Type} [BEq K] [LawfulBEq K]
    {encIn : γ ↪ List Bool} {encK : K ↪ List Bool} {encV : V ↪ List Bool}
    {key : γ → K} {list : γ → List (K × V)}
    (hlist : ComputableInPolyTime list encIn (encList (encProd encK encV)))
    (hkey : ComputableInPolyTime key encIn encK) :
    ComputableInPolyTime (fun x => (list x).lookup (key x)) encIn (encSilentOption encV) :=
  (listLookup encK encV).comp (hkey.prod hlist)

/-- Polynomial-time `List.findSome?` with an input-dependent partial map on a framed list,
registered as a `@[program_certificate]` so `polytime` and `ppt` certify partial-search passes
directly. -/
@[program_certificate hlist]
theorem listFindSome?_with {γ α β : Type}
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {list : γ → List α} {f : γ → α → Option β}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hf : ComputableInPolyTime (fun p : γ × α => f p.1 p.2)
      (encProd encIn encA) (encSilentOption encB)) :
    ComputableInPolyTime (fun x => (list x).findSome? (f x)) encIn (encSilentOption encB) := by
  have hfind : ComputableInPolyTime (fun x => (list x).find? fun a => (f x a).isSome)
      encIn (encSilentOption encA) :=
    findWithInput hlist (optionIsSome hf)
  refine (optionElimWithInput hfind (const none) hf).of_enc_eq fun x => ?_
  congr 1
  induction list x with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.find?_cons, List.findSome?_cons]
    cases hfa : f x a <;> simp [hfa, ih]

/-- Optional lookup at a binary-encoded index in a framed list, clamping the index to the list
length before invoking unary lookup so out-of-bounds indices return `none` in polynomial time. -/
theorem listGetElem?_binary {α : Type} (encA : α ↪ List Bool) :
    ComputableInPolyTime (fun p : List α × ℕ => p.1[p.2]?)
      (encProd (encList encA) encNat) (encSilentOption encA) := by
  have hlist : ComputableInPolyTime (fun p : List α × ℕ => p.1)
      (encProd (encList encA) encNat) (encList encA) := fst _ _
  have hcap : ComputableInPolyTime (fun p : List α × ℕ => min p.1.length p.2)
      (encProd (encList encA) encNat) encUnary :=
    binary_min_unary' ((length_list encA).comp hlist) (snd _ _)
  refine (getElem? (encA := encA) hlist hcap).of_enc_eq fun p => ?_
  by_cases h : p.2 < p.1.length
  · simp [Nat.min_eq_right h.le]
  · simp [Nat.min_eq_left (Nat.le_of_not_lt h), List.getElem?_eq_none (Nat.le_of_not_lt h)]

/-- Polynomial-time binary-indexed optional list lookup for computed lists and indices, registered
as a `@[program_certificate]` so `polytime` and `ppt` certify binary-handle reads directly. -/
@[program_certificate hlist]
theorem listGetElem?_binary_with {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {list : γ → List α} {idx : γ → ℕ}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hidx : ComputableInPolyTime idx encIn encNat) :
    ComputableInPolyTime (fun x => (list x)[idx x]?) encIn (encSilentOption encA) :=
  (listGetElem?_binary encA).comp (hlist.prod hidx)

/-- Replacing the element at a binary-encoded index in a framed list, clamping the index to the
list length before invoking unary update so out-of-bounds indices leave the list unchanged in
polynomial time. -/
theorem listSet_binary {α : Type} (encA : α ↪ List Bool) :
    ComputableInPolyTime (fun p : (List α × ℕ) × α => p.1.1.set p.1.2 p.2)
      (encProd (encProd (encList encA) encNat) encA) (encList encA) := by
  let encP := encProd (encProd (encList encA) encNat) encA
  have hlist : ComputableInPolyTime (fun p : (List α × ℕ) × α => p.1.1) encP (encList encA) := by
    fun_prop
  have hcap : ComputableInPolyTime (fun p : (List α × ℕ) × α => min p.1.1.length p.1.2)
      encP encUnary := binary_min_unary' ((length_list encA).comp hlist) (by fun_prop)
  refine (listSetWithInput encA hlist hcap (snd _ _)).of_enc_eq fun p => ?_
  by_cases h : p.1.2 < p.1.1.length
  · simp [Nat.min_eq_right h.le]
  · simp [Nat.min_eq_left (Nat.le_of_not_lt h), List.set_eq_of_length_le (Nat.le_of_not_lt h),
      List.set_eq_of_length_le le_rfl]

/-- Polynomial-time binary-indexed list update for computed lists, indices, and values, registered
as a `@[program_certificate]` so `polytime` and `ppt` certify binary-handle updates directly. -/
@[program_certificate hlist]
theorem listSet_binary_with {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {list : γ → List α} {idx : γ → ℕ} {val : γ → α}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hidx : ComputableInPolyTime idx encIn encNat)
    (hval : ComputableInPolyTime val encIn encA) :
    ComputableInPolyTime (fun x => (list x).set (idx x) (val x)) encIn (encList encA) :=
  (listSet_binary encA).comp ((hlist.prod hidx).prod hval)

end Turing.MultiTapeTM.ComputableInPolyTime

namespace Turing.MultiTapeTM

/-- Exact encoded-length balance when replacing a valid entry `l[h]? = some e` of a framed list
with `x`. -/
theorem length_encList_set_eq {α : Type} (enc : α ↪ List Bool) (l : List α) (h : ℕ)
    (e x : α) (he : l[h]? = some e) :
    (encList enc (l.set h x)).length + 2 * (enc e).length =
      (encList enc l).length + 2 * (enc x).length := by
  induction l generalizing h with
  | nil => simp at he
  | cons a _ ih =>
    cases h with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at he
      subst he
      simp only [List.set_cons_zero, length_encList, List.map_cons, List.sum_cons]
      omega
    | succ h =>
      have hrec := ih h he
      simp only [List.set_cons_succ, length_encList, List.map_cons, List.sum_cons] at hrec ⊢
      omega

end Turing.MultiTapeTM
