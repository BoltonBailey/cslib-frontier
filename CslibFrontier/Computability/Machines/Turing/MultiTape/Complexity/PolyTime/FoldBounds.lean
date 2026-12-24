/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts

/-!
# Invariant-driven polynomial-time folds and compound encoding-length bounds

`Turing.MultiTapeTM.ComputableInPolyTime.foldlWith_spec` tracks a consumed prefix list. When a
fold's accumulator size follows from a pure value invariant (such as remaining below a polynomial
modulus or within a bounded option/list domain), `foldlWith_inv`, `foldl_inv`, and
`foldlWith_nat_le` avoid prefix bookkeeping and manual `Nat.size` conversions. Combined with
`length_encList_le_mul`, `length_encList_unary_le`, and `length_encOption_le`, these rules
eliminate repetitive accumulator-bound proofs across polynomial-time compilers, graph algorithms,
and interactive verifiers.

## Main results

* `Turing.MultiTapeTM.length_encList_le_mul`: length bound for framed lists given length and
  element-size bounds.
* `Turing.MultiTapeTM.length_encList_le_pow`: the same bound when the element size is polynomial in
  the length bound.
* `Turing.MultiTapeTM.length_encList_unary_le`: length bound for framed lists of bounded unary
  naturals.
* `Turing.MultiTapeTM.length_encOption_le`: length bound for optional encoded values.
* `Turing.MultiTapeTM.ComputableInPolyTime.foldlWith_inv`: captured left fold bounded by a pure
  accumulator invariant.
* `Turing.MultiTapeTM.ComputableInPolyTime.foldl_inv`: parameter-free left fold bounded by a pure
  accumulator invariant.
* `Turing.MultiTapeTM.ComputableInPolyTime.foldlWith_nat_le`: captured binary-natural left fold
  whose accumulator stays at most a polynomial-time binary bound.
-/

public section

namespace Turing.MultiTapeTM

/-- A framed list of length at most `n` whose elements each encode in at most `b` bits encodes in
at most `n * (2 * b + 1)` bits. -/
theorem length_encList_le_mul {α : Type} (enc : α ↪ List Bool) {l : List α} {n b : ℕ}
    (hlen : l.length ≤ n) (helem : ∀ a ∈ l, (enc a).length ≤ b) :
    (encList enc l).length ≤ n * (2 * b + 1) :=
  (length_encList_le enc l helem).trans (Nat.mul_le_mul_right _ hlen)

/-- A framed list of at most `S` entries, each at most `c * (S + 1) ^ k` bits long, encodes in at
most `(2 * c + 1) * (S + 1) ^ (k + 1)` bits. -/
theorem length_encList_le_pow {α : Type} (enc : α ↪ List Bool) {l : List α} {S c k : ℕ}
    (hl : l.length ≤ S) (h : ∀ a ∈ l, (enc a).length ≤ c * (S + 1) ^ k) :
    (encList enc l).length ≤ (2 * c + 1) * (S + 1) ^ (k + 1) := by
  have := length_encList_le_mul enc (Nat.le_succ_of_le hl) h
  have : S + 1 ≤ (S + 1) ^ (k + 1) := Nat.le_self_pow (by omega) _
  rw [pow_succ'] at this ⊢
  linarith

/-- A framed list of at most `n` unary naturals, each at most `b`, encodes in at most
`n * (2 * b + 1)` bits. -/
theorem length_encList_unary_le {l : List ℕ} {n b : ℕ}
    (hlen : l.length ≤ n) (helem : ∀ x ∈ l, x ≤ b) :
    (encList encUnary l).length ≤ n * (2 * b + 1) :=
  length_encList_le_mul encUnary hlen fun x hx => by
    simpa only [encUnary_apply, List.length_replicate] using helem x hx

/-- An optional value whose `some` payload encodes in at most `b` bits encodes in at most `b + 1`
bits. -/
theorem length_encOption_le {α : Type} (enc : α ↪ List Bool) {o : Option α} {b : ℕ}
    (ho : ∀ a, o = some a → (enc a).length ≤ b) :
    (encSilentOption enc o).length ≤ b + 1 := by
  cases o with
  | none => simp only [encSilentOption_none, List.length_nil, Nat.zero_le]
  | some a =>
    simp only [encSilentOption_some, List.length_cons]
    exact Nat.add_le_add_right (ho a rfl) 1

namespace ComputableInPolyTime

/-- A captured left fold whose accumulator preserves an input-dependent invariant `inv x acc`
throughout the fold is computable in polynomial time whenever `inv x acc` implies a polynomially
bounded encoded length `size x`. -/
theorem foldlWith_inv {γ α β π : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {encL : List α ↪ List Bool} {encP : π ↪ List Bool}
    [ListEncoding encA encL] [SizedListEncoding encA encL]
    {par : γ → π} {list : γ → List α} {init : γ → β} {step : π → β → α → β}
    (hpar : ComputableInPolyTime par encIn encP)
    (hlist : ComputableInPolyTime list encIn encL)
    (hinit : ComputableInPolyTime init encIn encB)
    (hstep : ComputableInPolyTime (fun p : (π × β) × α => step p.1.1 p.1.2 p.2)
      (encProd (encProd encP encB) encA) encB)
    (inv : γ → β → Prop)
    (hbase : ∀ x, inv x (init x))
    (hstep_inv : ∀ x acc a, a ∈ list x → inv x acc → inv x (step (par x) acc a))
    {size : γ → ℕ} (hsize : PolyBounded (fun x => (encIn x).length) size)
    (hbound : ∀ x acc, inv x acc → (encB acc).length ≤ size x) :
    ComputableInPolyTime (fun x => (list x).foldl (step (par x)) (init x)) encIn encB :=
  (foldlWith_spec hpar hlist hinit hstep (fun x _ acc => inv x acc) hbase
    (fun x _ acc a hpre hinv => hstep_inv x acc a (hpre.subset (by simp)) hinv)
    hsize (fun x _ acc _ hinv => hbound x acc hinv)).1

/-- A parameter-free left fold whose accumulator preserves an input-dependent invariant
`inv x acc` implying a polynomially bounded encoded length `size x` is computable in polynomial
time. -/
theorem foldl_inv {γ α β : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {encL : List α ↪ List Bool}
    [ListEncoding encA encL] [SizedListEncoding encA encL]
    {list : γ → List α} {init : γ → β} {step : β → α → β}
    (hlist : ComputableInPolyTime list encIn encL)
    (hinit : ComputableInPolyTime init encIn encB)
    (hstep : ComputableInPolyTime (fun p : β × α => step p.1 p.2) (encProd encB encA) encB)
    (inv : γ → β → Prop)
    (hbase : ∀ x, inv x (init x))
    (hstep_inv : ∀ x acc a, a ∈ list x → inv x acc → inv x (step acc a))
    {size : γ → ℕ} (hsize : PolyBounded (fun x => (encIn x).length) size)
    (hbound : ∀ x acc, inv x acc → (encB acc).length ≤ size x) :
    ComputableInPolyTime (fun x => (list x).foldl step (init x)) encIn encB :=
  (foldl_spec hlist hinit hstep (fun x _ acc => inv x acc) hbase
    (fun x _ acc a hpre hinv => hstep_inv x acc a (hpre.subset (by simp)) hinv)
    hsize (fun x _ acc _ hinv => hbound x acc hinv)).1

/-- A captured left fold on a binary-natural accumulator bounded throughout by a polynomial-time
binary natural `bound` is computable in polynomial time. -/
theorem foldlWith_nat_le {γ α π : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {encL : List α ↪ List Bool} {encP : π ↪ List Bool}
    [ListEncoding encA encL] [SizedListEncoding encA encL]
    {par : γ → π} {list : γ → List α} {init bound : γ → ℕ} {step : π → ℕ → α → ℕ}
    (hpar : ComputableInPolyTime par encIn encP)
    (hlist : ComputableInPolyTime list encIn encL)
    (hinit : ComputableInPolyTime init encIn encNat)
    (hbound : ComputableInPolyTime bound encIn encNat)
    (hstep : ComputableInPolyTime (fun p : (π × ℕ) × α => step p.1.1 p.1.2 p.2)
      (encProd (encProd encP encNat) encA) encNat)
    (hinit_le : ∀ x, init x ≤ bound x)
    (hstep_le : ∀ x acc a, a ∈ list x → acc ≤ bound x → step (par x) acc a ≤ bound x) :
    ComputableInPolyTime (fun x => (list x).foldl (step (par x)) (init x)) encIn encNat :=
  foldlWith_inv hpar hlist hinit hstep (fun x acc => acc ≤ bound x) hinit_le hstep_le
    hbound.polyBounded_length fun _ _ h => length_encNat_mono h

end ComputableInPolyTime

end Turing.MultiTapeTM
