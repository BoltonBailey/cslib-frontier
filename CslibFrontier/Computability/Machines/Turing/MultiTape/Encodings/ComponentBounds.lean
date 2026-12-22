/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.ComponentBounds.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pi
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary

/-!
# Component bounds without unfolding encodings

Use `simp only [enc_component]` for finite-table entries and syntactic pair projections.
For a list element supply its membership proof, as in `simp only [enc_component, hm]`.
The element rule uses `SizedListEncoding`, so it also applies to readable encodings other than
`encList`. The set is opt-in and does not expand words or replace nonlinear arithmetic.

Simp matching does not in general recover a pair from a reduced concrete projection: use
`length_le_encProd_left ea eb (a, b)` (or the right-hand provider) for concrete pairs.
List counts and suffixes require an explicit element encoding, which is absent from their goals.
Use `SizedListEncoding.length_le (encA := ea) (encL := el) xs` and
`SizedListEncoding.length_drop_le (encA := ea) (encL := el) xs i` directly.
These two class fields are deliberately not registered in the collection.

The sparse CNF compiler uses these rules to obtain element bounds before transporting them
through its enclosing pair and polynomial growth estimates.
-/

attribute [enc_component] Turing.MultiTapeTM.length_le_encProd_left
  Turing.MultiTapeTM.length_le_encProd_right
  Turing.MultiTapeTM.SizedListEncoding.length_elem_le

attribute [enc_component] Turing.MultiTapeTM.length_le_encPi

namespace Turing.MultiTapeTM

/-- For any `SizedListEncoding`, accessing an element via `List.getD` with a zero-length default
(such as `0 : ℕ` under `encNat` or `[]` under `encBits`) has encoding length at most that of the
encoded list. -/
public theorem SizedListEncoding.length_getD_le {α : Type*} {encA : α ↪ List Bool}
    {encL : List α ↪ List Bool} [SizedListEncoding encA encL]
    (l : List α) (i : ℕ) (d : α) (hd : (encA d).length = 0) :
    (encA (l.getD i d)).length ≤ (encL l).length := by
  cases h : l[i]? with
  | none =>
    rw [List.getD_eq_getElem?_getD, h, Option.getD_none, hd]
    exact Nat.zero_le _
  | some a =>
    rw [List.getD_eq_getElem?_getD, h, Option.getD_some]
    exact SizedListEncoding.length_elem_le l a (List.mem_of_getElem? h)

/-- Reading an entry from a framed unary list via `List.getD _ _ 0` is bounded by the encoded
list length. -/
public theorem getD_nat_le_length_encList_unary (l : List ℕ) (i : ℕ) :
    l.getD i 0 ≤ (encList encUnary l).length := by
  have h := SizedListEncoding.length_getD_le (encA := encUnary) (encL := encList encUnary) l i 0
    (by simp only [encUnary_apply, List.length_replicate])
  simpa only [encUnary_apply, List.length_replicate] using h

end Turing.MultiTapeTM
