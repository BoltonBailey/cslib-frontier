/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import CslibFrontier.Foundations.Data.List.GetD

/-!
# Gates and gadgets for succinct formulas

A formula with exponentially many clauses is described here by its *gates*: an operation
(`Cslib.Complexity.CookLevin.Quasilinear.Gate.Op`), an output variable and three argument
variables, the variables numbered by natural numbers
(`Cslib.Complexity.CookLevin.Quasilinear.Gate`). Each gate stands for at most four clauses of three
literals (`Gate.clause`), satisfied exactly when the gate holds (`Gate.forall_clause_iff`): its
output is the conjunction, disjunction, exclusive or, equivalence, negation or selection of its
arguments, or, for the two assertion gates, its first argument is true or implies its second.

Gadgets are lists of gates computing a value into fresh variables numbered from a base `β`:
equality of two bit vectors (`eqGadget`), comparison of two numbers written in binary
(`ltGadget`), adding `1`, subtracting `1` or keeping a number (`addGadget`), and membership of a
tuple of bits in a list of patterns (`tableGadget`). Each comes with the value of its output
variable in every assignment satisfying its gates. Every gate of a gadget defines a fresh variable
from earlier ones, so any assignment of the other variables extends to the fresh variables
(`exists_extension`).

## Main definitions

* `Cslib.Complexity.CookLevin.Quasilinear.Gate`, `Gate.Op`, `Gate.Holds`, `Gate.clause`.
* `Cslib.Complexity.CookLevin.Quasilinear.bitsVal`: a number written in binary by variables.
* `Cslib.Complexity.CookLevin.Quasilinear.eqGadget`, `ltGadget`, `addGadget`, `matchGadget`,
  `tableGadget`.

## Main results

* `Cslib.Complexity.CookLevin.Quasilinear.Gate.forall_clause_iff`: the clauses of a gate.
* `Cslib.Complexity.CookLevin.Quasilinear.eqGadget_out`, `ltGadget_out`, `addGadget_out`,
  `matchGadget_out`, `tableGadget_out`: the values the gadgets compute.
* `Cslib.Complexity.CookLevin.Quasilinear.exists_extension`: assignments extend to the variables
  that gates define.
-/

@[expose] public section

namespace Cslib.Complexity.CookLevin.Quasilinear

open Cslib.Logic.PL

/-- The operation of a gate. The first six define their output variable from their arguments: the
conjunction, disjunction, exclusive or and equivalence of `a` and `b`, the negation of `a`, and
the selection `if c then a else b`. The last two define nothing and only constrain: `assert` says
that `a` is true, and `imp` that `a` implies `b`. -/
inductive Gate.Op
  /-- the output is the conjunction of `a` and `b` -/
  | and
  /-- the output is the disjunction of `a` and `b` -/
  | or
  /-- the output is the exclusive or of `a` and `b` -/
  | xor
  /-- the output is the equivalence of `a` and `b` -/
  | xnor
  /-- the output is the negation of `a` -/
  | not
  /-- the output is `a` if `c` is true and `b` otherwise -/
  | mux
  /-- `a` is true -/
  | assert
  /-- `a` implies `b` -/
  | imp
  deriving DecidableEq, Inhabited

/-- A gate on variables numbered by natural numbers: an operation, an output variable and three
argument variables. The arguments an operation does not use are `0`; `out` is also unused by the
two assertions. -/
structure Gate where
  /-- the operation -/
  op : Gate.Op
  /-- the output variable -/
  out : ℕ
  /-- the first argument -/
  a : ℕ
  /-- the second argument -/
  b : ℕ
  /-- the third argument, the selector of a selection -/
  c : ℕ
  deriving DecidableEq, Inhabited

namespace Gate

/-- Whether an operation defines its output variable from its arguments, rather than asserting. -/
def Op.IsDefining (o : Op) : Prop := o ≠ .assert ∧ o ≠ .imp

/-- The value a defining gate gives its output, from the values of its arguments. The two
assertions define nothing; their value is `false`. -/
def eval (σ : ℕ → Bool) (g : Gate) : Bool :=
  match g.op with
  | .and => σ g.a && σ g.b
  | .or => σ g.a || σ g.b
  | .xor => xor (σ g.a) (σ g.b)
  | .xnor => σ g.a == σ g.b
  | .not => !σ g.a
  | .mux => cond (σ g.c) (σ g.a) (σ g.b)
  | .assert | .imp => false

/-- The constraint a gate imposes on an assignment. -/
def Holds (σ : ℕ → Bool) (g : Gate) : Prop :=
  match g.op with
  | .assert => σ g.a = true
  | .imp => σ g.a = true → σ g.b = true
  | _ => σ g.out = eval σ g

/-- The clauses of a gate, one for each slot `s < 4`; unused slots are tautologies. -/
def clause (g : Gate) (s : ℕ) : Clause ℕ :=
  let o := g.out
  let a := g.a
  let b := g.b
  let c := g.c
  let taut : Clause ℕ := [(o, true), (o, false), (o, false)]
  if g.op = .and then
    if s = 0 then [(o, false), (a, true), (a, true)]
    else if s = 1 then [(o, false), (b, true), (b, true)]
    else if s = 2 then [(o, true), (a, false), (b, false)] else taut
  else if g.op = .or then
    if s = 0 then [(o, true), (a, false), (a, false)]
    else if s = 1 then [(o, true), (b, false), (b, false)]
    else if s = 2 then [(o, false), (a, true), (b, true)] else taut
  else if g.op = .xor then
    if s = 0 then [(o, false), (a, true), (b, true)]
    else if s = 1 then [(o, false), (a, false), (b, false)]
    else if s = 2 then [(o, true), (a, false), (b, true)]
    else [(o, true), (a, true), (b, false)]
  else if g.op = .xnor then
    if s = 0 then [(o, false), (a, false), (b, true)]
    else if s = 1 then [(o, false), (a, true), (b, false)]
    else if s = 2 then [(o, true), (a, true), (b, true)]
    else [(o, true), (a, false), (b, false)]
  else if g.op = .not then
    if s = 0 then [(o, true), (a, true), (a, true)]
    else if s = 1 then [(o, false), (a, false), (a, false)] else taut
  else if g.op = .mux then
    if s = 0 then [(c, false), (a, false), (o, true)]
    else if s = 1 then [(c, false), (a, true), (o, false)]
    else if s = 2 then [(c, true), (b, false), (o, true)]
    else [(c, true), (b, true), (o, false)]
  else if g.op = .assert then
    if s = 0 then [(a, true), (a, true), (a, true)] else [(a, true), (a, false), (a, false)]
  else
    if s = 0 then [(a, false), (b, true), (b, true)] else [(a, true), (a, false), (a, false)]

/-- **The clauses of a gate hold exactly when the gate does.** -/
theorem forall_clause_iff (σ : ℕ → Bool) (g : Gate) :
    (∀ s < 4, Clause.eval σ (g.clause s) = true) ↔ g.Holds σ := by
  obtain ⟨op, o, a, b, c⟩ := g
  cases op <;>
    simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_implies, clause, Holds,
      eval, reduceCtorEq, ite_true, ite_false, Clause.eval, Nat.reduceEqDiff, List.any_cons,
      List.any_nil, Literal.eval] <;>
    grind

/-- An equivalence gate holds when its output is the equivalence of its arguments. -/
theorem holds_xnor (σ : ℕ → Bool) (o a b c : ℕ) :
    Holds σ ⟨.xnor, o, a, b, c⟩ ↔ σ o = (σ a == σ b) := Iff.rfl

/-- A negation gate holds when its output is the negation of its argument. -/
theorem holds_not (σ : ℕ → Bool) (o a b c : ℕ) :
    Holds σ ⟨.not, o, a, b, c⟩ ↔ σ o = !σ a := Iff.rfl

/-- A selection gate holds when its output is the selected argument. -/
theorem holds_mux (σ : ℕ → Bool) (o a b c : ℕ) :
    Holds σ ⟨.mux, o, a, b, c⟩ ↔ σ o = cond (σ c) (σ a) (σ b) := Iff.rfl

/-- An assertion gate holds when its argument is true. -/
theorem holds_assert (σ : ℕ → Bool) (o a b c : ℕ) :
    Holds σ ⟨.assert, o, a, b, c⟩ ↔ σ a = true := Iff.rfl

/-- An implication gate holds when its first argument implies its second. -/
theorem holds_imp (σ : ℕ → Bool) (o a b c : ℕ) :
    Holds σ ⟨.imp, o, a, b, c⟩ ↔ (σ a = true → σ b = true) := Iff.rfl

end Gate

/-! ### Numbers written by variables -/

/-- The number whose binary digits, least significant first, are the values of `f 0, …, f (k - 1)`:
Batteries' `Nat.ofBits` of the first `k` values of `f`. -/
abbrev bitsVal (f : ℕ → Bool) (k : ℕ) : ℕ := Nat.ofBits (fun i : Fin k => f i)

/-- The number of `k + 1` digits is twice that of the digits after the first, plus the first. -/
private theorem bitsVal_cons (f : ℕ → Bool) (k : ℕ) :
    bitsVal f (k + 1) = 2 * bitsVal (fun i => f (i + 1)) k + (f 0).toNat :=
  Nat.ofBits_succ _

/-- The number of `k + 1` digits is that of `k` digits plus the new digit. -/
private theorem bitsVal_succ (f : ℕ → Bool) (k : ℕ) :
    bitsVal f (k + 1) = bitsVal f k + (f k).toNat * 2 ^ k := by
  induction k generalizing f with
  | zero => simp [bitsVal_cons]
  | succ k ih =>
    rw [bitsVal_cons, ih, bitsVal_cons f k, Nat.pow_succ, Nat.mul_add, Nat.add_right_comm,
      Nat.mul_left_comm, Nat.mul_comm 2 (2 ^ k)]

/-- The number written by the first `k` digits depends only on those digits. -/
theorem bitsVal_congr {f g : ℕ → Bool} {k : ℕ} (h : ∀ j < k, f j = g j) :
    bitsVal f k = bitsVal g k :=
  congrArg Nat.ofBits (funext fun i => h i i.isLt)

/-- Splitting the digits of a number at `a`. -/
theorem bitsVal_add (f : ℕ → Bool) (a b : ℕ) :
    bitsVal f (a + b) = bitsVal f a + 2 ^ a * bitsVal (fun i => f (a + i)) b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, bitsVal_succ, ih, bitsVal_succ, Nat.pow_add, Nat.mul_add,
      ← Nat.add_assoc, Nat.mul_left_comm (2 ^ a)]

/-- All digits `false` write `0`. -/
theorem bitsVal_false (k : ℕ) : bitsVal (fun _ => false) k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bitsVal_cons, ih]
    rfl

/-- The digits of a number determine it. -/
theorem bitsVal_testBit (n k : ℕ) (h : n < 2 ^ k) : bitsVal (fun j => n.testBit j) k = n := by
  simpa [Nat.mod_eq_of_lt h] using Nat.ofBits_testBit n k

/-- Equal numbers written by `k` digits have equal digits. -/
theorem bitsVal_injective {f g : ℕ → Bool} {k : ℕ} (h : bitsVal f k = bitsVal g k) :
    ∀ j < k, f j = g j := fun j hj => by
  simpa [Nat.testBit_ofBits_lt _ j hj] using congrArg (·.testBit j) h

/-! ### Gadgets -/

section Gadgets

variable (σ : ℕ → Bool)

/-- A property of every entry of a list is one of every defaulted lookup in range. -/
theorem forall_mem_iff_getD {β : Type*} {l : List β} {d : β} {P : β → Prop} :
    (∀ x ∈ l, P x) ↔ ∀ j < l.length, P (l.getD j d) :=
  ⟨fun h j hj => h _ (List.getD_mem _ hj), fun h x hx => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    simpa [List.getD_eq_getElem?_getD, hj] using h j hj⟩

/-- Equality of the pairs of `ps`, chained from the variable `tt` into fresh variables from `β`:
two gates per pair. -/
def eqGadget (β tt : ℕ) (ps : List (ℕ × ℕ)) : List Gate :=
  (List.range ps.length).flatMap fun i =>
    [⟨.xnor, β + 2 * i, (ps.getD i (0, 0)).1, (ps.getD i (0, 0)).2, 0⟩,
      ⟨.and, β + 2 * i + 1, if i = 0 then tt else β + 2 * i - 1, β + 2 * i, 0⟩]

/-- The output variable of `eqGadget`. -/
def eqOut (β tt m : ℕ) : ℕ := if m = 0 then tt else β + 2 * m - 1

/-- **The value of `eqGadget`**: whether every pair has equal values. -/
theorem eqGadget_out {β tt : ℕ} {ps : List (ℕ × ℕ)}
    (h : ∀ g ∈ eqGadget β tt ps, g.Holds σ) (htt : σ tt = true) :
    σ (eqOut β tt ps.length) = decide (∀ p ∈ ps, σ p.1 = σ p.2) := by
  suffices ∀ k ≤ ps.length, σ (if k = 0 then tt else β + 2 * k - 1) =
      decide (∀ j < k, σ (ps.getD j (0, 0)).1 = σ (ps.getD j (0, 0)).2) by
    rw [eqOut, this ps.length le_rfl]
    exact decide_eq_decide.2
      (forall_mem_iff_getD (l := ps) (d := (0, 0)) (P := fun p => σ p.1 = σ p.2)).symm
  simp only [eqGadget, List.forall_mem_flatMap, List.mem_range, List.forall_mem_cons,
    Gate.Holds, Gate.eval] at h
  intro k hk
  induction k with
  | zero => simp [htt]
  | succ k ih =>
    obtain ⟨hx, hc, -⟩ := h k hk
    simp only [Nat.succ_ne_zero, ↓reduceIte, show β + 2 * (k + 1) - 1 = β + 2 * k + 1 by omega,
      hc, hx, ih (Nat.le_of_succ_le hk), Nat.forall_lt_succ_right]
    grind

/-- Comparison of two numbers written by the pairs of `ps` (first and second components, least
significant first), chained from the variable `ff` into fresh variables from `β`: five gates
per digit. -/
def ltGadget (β ff : ℕ) (ps : List (ℕ × ℕ)) : List Gate :=
  (List.range ps.length).flatMap fun i =>
    [⟨.xnor, β + 5 * i, (ps.getD i (0, 0)).1, (ps.getD i (0, 0)).2, 0⟩,
      ⟨.not, β + 5 * i + 1, (ps.getD i (0, 0)).1, 0, 0⟩,
      ⟨.and, β + 5 * i + 2, β + 5 * i + 1, (ps.getD i (0, 0)).2, 0⟩,
      ⟨.and, β + 5 * i + 3, β + 5 * i, if i = 0 then ff else β + 5 * i - 1, 0⟩,
      ⟨.or, β + 5 * i + 4, β + 5 * i + 2, β + 5 * i + 3, 0⟩]

/-- The output variable of `ltGadget`. -/
def ltOut (β ff m : ℕ) : ℕ := if m = 0 then ff else β + 5 * m - 1

/-- **The value of `ltGadget`**: whether the first number is smaller. -/
theorem ltGadget_out {β ff : ℕ} {ps : List (ℕ × ℕ)}
    (h : ∀ g ∈ ltGadget β ff ps, g.Holds σ) (hff : σ ff = false) :
    σ (ltOut β ff ps.length) =
      decide (bitsVal (fun j => σ (ps.getD j (0, 0)).1) ps.length <
        bitsVal (fun j => σ (ps.getD j (0, 0)).2) ps.length) := by
  suffices ∀ k ≤ ps.length, σ (if k = 0 then ff else β + 5 * k - 1) =
      decide (bitsVal (fun j => σ (ps.getD j (0, 0)).1) k <
        bitsVal (fun j => σ (ps.getD j (0, 0)).2) k) from this ps.length le_rfl
  simp only [ltGadget, List.forall_mem_flatMap, List.mem_range, List.forall_mem_cons,
    Gate.Holds, Gate.eval] at h
  intro k hk
  induction k with
  | zero => simp [hff]
  | succ k ih =>
    obtain ⟨g0, g1, g2, g3, g4, -⟩ := h k hk
    have : bitsVal (fun j => σ (ps.getD j (0, 0)).1) k < 2 ^ k := Nat.ofBits_lt_two_pow _
    have : bitsVal (fun j => σ (ps.getD j (0, 0)).2) k < 2 ^ k := Nat.ofBits_lt_two_pow _
    simp only [Nat.succ_ne_zero, ↓reduceIte, show β + 5 * (k + 1) - 1 = β + 5 * k + 4 by omega,
      g4, g2, g3, g1, g0, ih (Nat.le_of_succ_le hk), bitsVal_succ]
    cases σ (ps.getD k (0, 0)).1 <;> cases σ (ps.getD k (0, 0)).2 <;> grind

/-- The digits of a number plus one, and of a number minus one, least significant first: digit `i`
flips exactly when every lower digit is `true` (for adding) or `false` (for subtracting). -/
def incDigit (f : ℕ → Bool) (i : ℕ) : Bool := xor (f i) (decide (∀ j < i, f j = true))

/-- See `incDigit`. -/
def decDigit (f : ℕ → Bool) (i : ℕ) : Bool := xor (f i) (decide (∀ j < i, f j = false))

/-- The digits of `incDigit f` write the successor, modulo `2 ^ k`. -/
theorem bitsVal_incDigit (f : ℕ → Bool) (k : ℕ) :
    bitsVal (incDigit f) k = (bitsVal f k + 1) % 2 ^ k := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [bitsVal_cons, bitsVal_cons, Nat.pow_succ']
    cases hf0 : f 0
    · rw [bitsVal_congr (g := fun i => f (i + 1)) fun j _ => by
            simp [incDigit, Nat.forall_lt_succ_left, hf0],
        show incDigit f 0 = true by simp [incDigit, hf0], Bool.toNat_true, Bool.toNat_false]
      have : bitsVal (fun i => f (i + 1)) k < 2 ^ k := Nat.ofBits_lt_two_pow _
      exact (Nat.mod_eq_of_lt (by omega)).symm
    · rw [bitsVal_congr (g := incDigit (fun i => f (i + 1))) fun j _ => by
            simp only [incDigit, Nat.forall_lt_succ_left, hf0, true_and],
        ih, show incDigit f 0 = false by simp [incDigit, hf0], ← Nat.mul_mod_mul_left]
      grind

/-- Subtracting one: the successor of `decDigit f` is `f`, plus `2 ^ k` when every digit is
`false`. -/
theorem bitsVal_decDigit_add_one (f : ℕ → Bool) (k : ℕ) :
    bitsVal (decDigit f) k + 1 =
      bitsVal f k + (if ∀ j < k, f j = false then 2 ^ k else 0) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [bitsVal_cons, bitsVal_cons, Nat.pow_succ']
    cases hf0 : f 0
    · rw [bitsVal_congr (g := decDigit (fun i => f (i + 1))) fun j _ => by
            simp only [decDigit, Nat.forall_lt_succ_left, hf0, true_and]]
      have := ih (fun i => f (i + 1))
      simp only [decDigit, Nat.forall_lt_succ_left, hf0]
      grind
    · rw [bitsVal_congr (g := fun i => f (i + 1)) fun j _ => by
            simp [decDigit, Nat.forall_lt_succ_left, hf0]]
      simp [decDigit, Nat.forall_lt_succ_left, hf0]

/-- Adding `1` (when `σ P`), subtracting `1` (when `σ Q` but not `σ P`) or keeping the number
written by the first components of `ps`, and comparing with the number written by the second
components: nine gates per digit, chained from the variable `tt`. -/
def addGadget (β tt P Q : ℕ) (ps : List (ℕ × ℕ)) : List Gate :=
  (List.range ps.length).flatMap fun i =>
    [⟨.xor, β + 9 * i, (ps.getD i (0, 0)).1, if i = 0 then tt else β + 9 * i - 8, 0⟩,
      ⟨.and, β + 9 * i + 1, (ps.getD i (0, 0)).1, if i = 0 then tt else β + 9 * i - 8, 0⟩,
      ⟨.not, β + 9 * i + 2, (ps.getD i (0, 0)).1, 0, 0⟩,
      ⟨.xor, β + 9 * i + 3, (ps.getD i (0, 0)).1, if i = 0 then tt else β + 9 * i - 5, 0⟩,
      ⟨.and, β + 9 * i + 4, β + 9 * i + 2, if i = 0 then tt else β + 9 * i - 5, 0⟩,
      ⟨.mux, β + 9 * i + 5, β + 9 * i + 3, (ps.getD i (0, 0)).1, Q⟩,
      ⟨.mux, β + 9 * i + 6, β + 9 * i, β + 9 * i + 5, P⟩,
      ⟨.xnor, β + 9 * i + 7, (ps.getD i (0, 0)).2, β + 9 * i + 6, 0⟩,
      ⟨.and, β + 9 * i + 8, if i = 0 then tt else β + 9 * i - 1, β + 9 * i + 7, 0⟩]

/-- The output variable of `addGadget`. -/
def addOut (β tt m : ℕ) : ℕ := if m = 0 then tt else β + 9 * m - 1

/-- The digit `addGadget` expects at position `i`. -/
def addTarget (P Q : Bool) (f : ℕ → Bool) (i : ℕ) : Bool :=
  cond P (incDigit f i) (cond Q (decDigit f i) (f i))

/-- The target of an increment depends only on the digits up to its position. -/
theorem addTarget_congr {P Q : Bool} {f f' : ℕ → Bool} {i : ℕ} (h : ∀ j ≤ i, f j = f' j) :
    addTarget P Q f i = addTarget P Q f' i := by
  have h1 : ∀ b, (∀ j < i, f j = b) ↔ ∀ j < i, f' j = b := fun b =>
    forall₂_congr fun j hj => by rw [h j hj.le]
  simp only [addTarget, incDigit, decDigit, h i le_rfl, decide_eq_decide.2 (h1 _)]

/-- **The value of `addGadget`**: whether the second number is the first plus one, minus one or
unchanged, digit by digit. -/
theorem addGadget_out {β tt P Q : ℕ} {ps : List (ℕ × ℕ)}
    (h : ∀ g ∈ addGadget β tt P Q ps, g.Holds σ) (htt : σ tt = true) :
    σ (addOut β tt ps.length) = decide (∀ j < ps.length, σ (ps.getD j (0, 0)).2 =
      addTarget (σ P) (σ Q) (fun j => σ (ps.getD j (0, 0)).1) j) := by
  suffices ∀ k ≤ ps.length,
      σ (if k = 0 then tt else β + 9 * k - 8) = decide (∀ j < k, σ (ps.getD j (0, 0)).1 = true) ∧
      σ (if k = 0 then tt else β + 9 * k - 5) = decide (∀ j < k, σ (ps.getD j (0, 0)).1 = false) ∧
      σ (if k = 0 then tt else β + 9 * k - 1) = decide (∀ j < k, σ (ps.getD j (0, 0)).2 =
        addTarget (σ P) (σ Q) (fun j => σ (ps.getD j (0, 0)).1) j) from
    (this ps.length le_rfl).2.2
  simp only [addGadget, List.forall_mem_flatMap, List.mem_range, List.forall_mem_cons,
    Gate.Holds, Gate.eval] at h
  intro k hk
  induction k with
  | zero => simp [htt]
  | succ k ih =>
    obtain ⟨hc, hd, he⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, -⟩ := h k hk
    simp only [Nat.succ_ne_zero, ↓reduceIte, show β + 9 * (k + 1) - 8 = β + 9 * k + 1 by omega,
      show β + 9 * (k + 1) - 5 = β + 9 * k + 4 by omega,
      show β + 9 * (k + 1) - 1 = β + 9 * k + 8 by omega, g1, g4, g2, g8, g7, g6, g5, g0, g3,
      hc, hd, he, Nat.forall_lt_succ_right, addTarget, incDigit, decDigit]
    grind

/-- Whether every literal of `lits` holds, chained from the variable `tt` into fresh variables
from `β`: two gates per literal. -/
def matchGadget (β tt : ℕ) (lits : List (ℕ × Bool)) : List Gate :=
  (List.range lits.length).flatMap fun i =>
    [⟨.not, β + 2 * i, (lits.getD i (0, true)).1, 0, 0⟩,
      ⟨.and, β + 2 * i + 1, if i = 0 then tt else β + 2 * i - 1,
        if (lits.getD i (0, true)).2 then (lits.getD i (0, true)).1 else β + 2 * i, 0⟩]

/-- The output variable of `matchGadget`. -/
def matchOut (β tt m : ℕ) : ℕ := if m = 0 then tt else β + 2 * m - 1

/-- **The value of `matchGadget`**: whether every literal holds. -/
theorem matchGadget_out {β tt : ℕ} {lits : List (ℕ × Bool)}
    (h : ∀ g ∈ matchGadget β tt lits, g.Holds σ) (htt : σ tt = true) :
    σ (matchOut β tt lits.length) = decide (∀ l ∈ lits, σ l.1 = l.2) := by
  suffices ∀ k ≤ lits.length, σ (if k = 0 then tt else β + 2 * k - 1) =
      decide (∀ j < k, σ (lits.getD j (0, true)).1 = (lits.getD j (0, true)).2) by
    rw [matchOut, this lits.length le_rfl]
    exact decide_eq_decide.2
      (forall_mem_iff_getD (l := lits) (d := (0, true)) (P := fun l => σ l.1 = l.2)).symm
  simp only [matchGadget, List.forall_mem_flatMap, List.mem_range, List.forall_mem_cons,
    Gate.Holds, Gate.eval] at h
  intro k hk
  induction k with
  | zero => simp [htt]
  | succ k ih =>
    obtain ⟨hn, hc, -⟩ := h k hk
    simp only [Nat.succ_ne_zero, ↓reduceIte, show β + 2 * (k + 1) - 1 = β + 2 * k + 1 by omega,
      hc, ih (Nat.le_of_succ_le hk), Nat.forall_lt_succ_right]
    grind

/-- Whether some pattern of `pats` matches: a `matchGadget` of `2 w` gates per pattern, the
pattern `r` placed at `β + 2 * w * r`, then `pats.length` disjunction gates `β + 2 * w * pats.length
+ r`, each an `or` of the previous disjunction (`ff` for the first) with the output of the match
chain of pattern `r`.

**Width contract.** The block of each pattern is reserved `2 * w` addresses, but `matchGadget`
emits two gates per literal. Only when every pattern has exactly `w` literals do the blocks fill
their addresses, so that the gates define the contiguous range `β, β + 1, …`
(`defining_tableGadget`, `length_tableGadget`). A shorter pattern leaves a hole of unused
addresses before the next block. `tableGadget_out` holds for any widths, since it only reads the
outputs, but `Defining` needs exact width. -/
def tableGadget (β tt ff w : ℕ) (pats : List (List (ℕ × Bool))) : List Gate :=
  ((List.range pats.length).flatMap fun r => matchGadget (β + 2 * w * r) tt (pats.getD r [])) ++
    (List.range pats.length).map fun r =>
      ⟨.or, β + 2 * w * pats.length + r, if r = 0 then ff else β + 2 * w * pats.length + r - 1,
        matchOut (β + 2 * w * r) tt (pats.getD r []).length, 0⟩

/-- The output variable of `tableGadget`: the last disjunction gate, or `ff` with no pattern. -/
def tableOut (β ff w R : ℕ) : ℕ := if R = 0 then ff else β + 2 * w * R + R - 1

/-- **The value of `tableGadget`**: whether some pattern matches. -/
theorem tableGadget_out {β tt ff w : ℕ} {pats : List (List (ℕ × Bool))}
    (h : ∀ g ∈ tableGadget β tt ff w pats, g.Holds σ) (htt : σ tt = true) (hff : σ ff = false) :
    σ (tableOut β ff w pats.length) = decide (∃ π ∈ pats, ∀ l ∈ π, σ l.1 = l.2) := by
  suffices ∀ k ≤ pats.length, σ (if k = 0 then ff else β + 2 * w * pats.length + k - 1) =
      decide (∃ s < k, ∀ l ∈ pats.getD s [], σ l.1 = l.2) by
    rw [tableOut, this pats.length le_rfl, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    simpa [not_exists, -List.getD_eq_getElem?_getD] using
      (forall_mem_iff_getD (l := pats) (d := []) (P := fun π => ¬ ∀ l ∈ π, σ l.1 = l.2)).not.symm
  simp only [tableGadget, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at h
  intro k hk
  induction k with
  | zero => simp [hff]
  | succ k ih =>
    have hor := h _ (Or.inr ⟨k, hk, rfl⟩)
    simp only [Gate.Holds, Gate.eval] at hor
    simp only [Nat.succ_ne_zero, ↓reduceIte,
      show β + 2 * w * pats.length + (k + 1) - 1 = β + 2 * w * pats.length + k by omega, hor,
      matchGadget_out σ (fun g hg => h g (Or.inl ⟨k, hk, hg⟩)) htt, ih (Nat.le_of_succ_le hk),
      Nat.exists_lt_succ_right]
    grind

end Gadgets

/-! ### Extending assignments to defined variables -/

/-- The value of a variable, defined by recursion along `rank`: a variable with a defining gate gets
the value of the gate on variables of smaller rank, and any other keeps its value under `σ₀`. -/
private noncomputable def extension (σ₀ : ℕ → Bool) (dfn : ℕ → Option Gate) (rank : ℕ → ℕ) (v : ℕ) :
    Bool :=
  match dfn v with
  | none => σ₀ v
  | some g => Gate.eval (fun u => if _h : rank u < rank v then extension σ₀ dfn rank u else false) g
termination_by rank v
decreasing_by assumption

/-- **Assignments extend to the variables that gates define**, when each defining gate computes
its own output from variables of smaller rank. -/
theorem exists_extension (σ₀ : ℕ → Bool) (dfn : ℕ → Option Gate) (rank : ℕ → ℕ)
    (hdfn : ∀ v g, dfn v = some g → g.op.IsDefining ∧ g.out = v ∧ rank g.a < rank v ∧
      rank g.b < rank v ∧ rank g.c < rank v) :
    ∃ σ : ℕ → Bool, (∀ v, dfn v = none → σ v = σ₀ v) ∧ ∀ v g, dfn v = some g → g.Holds σ := by
  refine ⟨extension σ₀ dfn rank, fun v hv => by rw [extension, hv], fun v g hg => ?_⟩
  obtain ⟨⟨h1, h2⟩, rfl, ha, hb, hc⟩ := hdfn v g hg
  have hv := extension.eq_1 σ₀ dfn rank g.out
  rw [hg] at hv
  cases hop : g.op <;> simp_all [Gate.Holds, Gate.eval]

end Cslib.Complexity.CookLevin.Quasilinear
