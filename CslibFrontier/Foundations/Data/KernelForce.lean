/-
Copyright (c) 2026 Samuel Schlesinger, Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Evaluating numbers before they are used in a kernel computation

The kernel substitutes unevaluated terms, so a value that a check reads at many places is computed
many times. `Cslib.forceNat n k` equals `k n`, but the kernel reduces `n` to a literal before it
unfolds `k`; `Cslib.forceInt`, `Cslib.forceRat` and `Cslib.forceList` do the same for integers,
rationals and lists. The `_eq` lemmas state that none of them changes a value, so no checker has to
trust them.

The definitions use the recursors directly, so that the kernel meets no auxiliary `match` function
and no addition on natural numbers. The module imports no part of Mathlib that `CslibFrontier.Init`
does not import: the certificate checkers that use it stay cheap to load.

## Main definitions

* `Cslib.forceNat`, `Cslib.forceInt`, `Cslib.forceRat`, `Cslib.forceList`.

## Main results

* `Cslib.forceNat_eq`, `Cslib.forceInt_eq`, `Cslib.forceRat_eq`, `Cslib.forceList_eq`.
-/

public section

namespace Cslib

/-- `k n`, where the kernel reduces `n` to a literal before it unfolds `k`. -/
@[expose] def forceNat {β : Type*} (n : Nat) (k : Nat → β) : β :=
  Nat.casesOn n (k 0) fun m => k (Nat.succ m)

theorem forceNat_eq {β : Type*} (n : Nat) (k : Nat → β) : forceNat n k = k n := by
  cases n <;> rfl

/-- `k n`, where the kernel reduces `n` to a literal before it unfolds `k`. -/
@[expose] def forceInt {β : Type*} (n : Int) (k : Int → β) : β :=
  Int.casesOn n (fun n => forceNat n fun n => k (.ofNat n))
    fun n => forceNat n fun n => k (.negSucc n)

theorem forceInt_eq {β : Type*} (n : Int) (k : Int → β) : forceInt n k = k n := by
  cases n <;> simp only [forceInt, forceNat_eq]

/-- `k q`, where the kernel reduces the numerator and the denominator of `q` to literals before
it unfolds `k`. -/
@[expose] def forceRat {β : Type*} (q : Rat) (k : Rat → β) : β :=
  forceInt q.num fun n => forceNat q.den fun d =>
    if h : d ≠ 0 ∧ n.natAbs.Coprime d then k ⟨n, d, h.1, h.2⟩ else k q

theorem forceRat_eq {β : Type*} (q : Rat) (k : Rat → β) : forceRat q k = k q := by
  simp only [forceRat, forceInt_eq, forceNat_eq]
  split <;> rfl

/-- `k l`, where the entries of `l` are evaluated by `f` before the kernel unfolds `k`. -/
@[expose] def forceList {α β : Type*} (f : α → (α → β) → β) : List α → (List α → β) → β
  | [], k => k []
  | a :: l, k => f a fun a => forceList f l fun l => k (a :: l)

theorem forceList_eq {α β : Type*} {f : α → (α → β) → β} (hf : ∀ a k, f a k = k a)
    (l : List α) (k : List α → β) : forceList f l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => simp only [forceList, hf, ih]

end Cslib
