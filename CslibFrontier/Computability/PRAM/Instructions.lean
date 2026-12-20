/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Defs

/-!
# Bounded-word PRAM instructions

A processor evaluates a finite instruction tree against a single shared memory snapshot.
A leaf of a lane either submits a write or stays idle. Reads may depend on earlier reads.
An invalid store address, an out-of-range load without a fallback or an overflowing
intermediate value fails the evaluation. Arithmetic uses `WordRAM.BinOp.eval`,
including truncated subtraction, division by zero returning zero and remainder
by zero returning the dividend.

Local steps count the instructions actually executed. The register bound follows
left-to-right evaluation. A binary operation keeps its left operand live while evaluating
the right one. A store keeps the destination live while evaluating its value. Tests charge
the condition, a branch and the selected arm.
-/

public section

namespace Cslib.PRAM

open Cslib.WordRAM (BinOp Fits)

/-- A natural number within the machine's word width. -/
abbrev Word (w : ℕ) := {n : ℕ // Fits w n}

/-- Shared memory with `M` words of width `w`. Every index fits in a word when `M ≤ 2 ^ w`. -/
abbrev Memory (M w : ℕ) := Fin M → Word w

/-- Finite lane expressions built out of word instructions. -/
inductive Expr where
  /-- Load an immediate constant into a local word. -/
  | literal (value : ℕ)
  /-- Read the snapshot at the evaluated address. An explicit fallback handles an
  out-of-bounds address, otherwise evaluation fails. -/
  | load (address : Expr) (fallback : Option ℕ := none)
  /-- Apply a standard Word-RAM binary operation. -/
  | bin (op : BinOp) (lhs rhs : Expr)
  /-- Compare two unsigned words, returning zero or one. -/
  | less (lhs rhs : Expr)
  /-- Compare two words for equality, returning zero or one. -/
  | equal (lhs rhs : Expr)
  /-- Evaluate just the selected branch. Zero is false. -/
  | select (condition yes no : Expr)

/-- Read directly from a fixed address. -/
@[expose]
def Expr.readAt {M : ℕ} (address : Fin M) : Expr := .load (.literal address.val)

/-- Evaluation result of a local instruction tree. -/
structure LocalResult (α : Type) where
  /-- The result value. -/
  value : α
  /-- The number of local instructions used. -/
  steps : ℕ
  /-- Peak number of live local words during this evaluation. -/
  registers : ℕ

private def checkedWord (w n : ℕ) : Option (Word w) :=
  if h : Fits w n then some ⟨n, h⟩ else none

private def binaryResult {w : ℕ} (f : ℕ → ℕ → ℕ) (lhs rhs : LocalResult (Word w)) :
    Option (LocalResult (Word w)) := do
  let value ← checkedWord w (f lhs.value.val rhs.value.val)
  return ⟨value, lhs.steps + rhs.steps + 1, max lhs.registers (rhs.registers + 1)⟩

/-- Execute the word expression against the given snapshot. Overflow or an invalid checked
read gives no result. An intermediate result of a binary instruction remains live while
its second operand is evaluated. -/
def Expr.eval {M w : ℕ} (memory : Memory M w) : Expr → Option (LocalResult (Word w))
  | .literal value => do
      let word ← checkedWord w value
      return ⟨word, 1, 1⟩
  | .load address fallback => do
      let location ← address.eval memory
      let word ← if h : location.value.val < M then some (memory ⟨location.value.val, h⟩)
        else fallback.bind (checkedWord w)
      return ⟨word, location.steps + 1, location.registers⟩
  | .bin op lhs rhs => do
      binaryResult op.eval (← lhs.eval memory) (← rhs.eval memory)
  | .less lhs rhs => do
      binaryResult (fun l r => if l < r then 1 else 0) (← lhs.eval memory) (← rhs.eval memory)
  | .equal lhs rhs => do
      binaryResult (fun l r => if l = r then 1 else 0) (← lhs.eval memory) (← rhs.eval memory)
  | .select condition yes no => do
      let test ← condition.eval memory
      let result ← if test.value.val = 0 then no.eval memory else yes.eval memory
      return ⟨result.value, test.steps + 1 + result.steps, max test.registers result.registers⟩

/-- One submitted write with its evaluated destination and value. -/
structure Write (M w : ℕ) where
  /-- Destination in shared memory. -/
  address : Fin M
  /-- Word to submit. -/
  word : Word w

/-- A lane instruction tree has at most one store on each path. -/
inductive Lane where
  /-- Perform no operation. -/
  | idle
  /-- Compute a write to shared memory. -/
  | store (address value : Expr)
  /-- Choose between lanes using a snapshot expression. Zero is false. -/
  | branch (condition : Expr) (yes no : Lane)

/-- Evaluate a lane against the snapshot. Store addresses are checked. -/
def Lane.eval {M w : ℕ} (memory : Memory M w) : Lane → Option (LocalResult (Option (Write M w)))
  | .idle => some ⟨none, 0, 0⟩
  | .store address value => do
      let location ← address.eval memory
      let result ← value.eval memory
      if h : location.value.val < M then
        return ⟨some ⟨⟨location.value.val, h⟩, result.value⟩,
          location.steps + result.steps + 1, max location.registers (result.registers + 1)⟩
      else none
  | .branch condition yes no => do
      let test ← condition.eval memory
      let result ← if test.value.val = 0 then no.eval memory else yes.eval memory
      return ⟨result.value, test.steps + 1 + result.steps, max test.registers result.registers⟩

/-- A fitting literal evaluates in one step and occupies one local word. -/
theorem Expr.eval_literal {M w : ℕ} (memory : Memory M w) {value : ℕ}
    (fit : Fits w value) :
    (Expr.literal value).eval memory = some ⟨⟨value, fit⟩, 1, 1⟩ := by
  simp [Expr.eval, checkedWord, fit]

/-- A successful address evaluation followed by an in-bounds snapshot read. -/
theorem Expr.eval_load_of_eval {M w : ℕ} {memory : Memory M w} {address : Expr}
    {fallback : Option ℕ} {location : LocalResult (Word w)}
    (heval : address.eval memory = some location) (inBounds : location.value.val < M) :
    (Expr.load address fallback).eval memory =
      some ⟨memory ⟨location.value.val, inBounds⟩, location.steps + 1,
        location.registers⟩ := by
  simp [Expr.eval, heval, inBounds]

/-- An out-of-bounds load uses its fitting fallback word. -/
theorem Expr.eval_load_fallback_of_eval {M w : ℕ} {memory : Memory M w} {address : Expr}
    {fallback : ℕ} {location : LocalResult (Word w)}
    (heval : address.eval memory = some location) (outOfBounds : M ≤ location.value.val)
    (fit : Fits w fallback) :
    (Expr.load address (some fallback)).eval memory =
      some ⟨⟨fallback, fit⟩, location.steps + 1, location.registers⟩ := by
  simp [Expr.eval, heval, Nat.not_lt_of_ge outOfBounds, checkedWord, fit]

/-- A binary word instruction after both operands have evaluated and its result fits. -/
theorem Expr.eval_bin_of_eval {M w : ℕ} {memory : Memory M w} {op : BinOp}
    {left right : Expr} {lhs rhs : LocalResult (Word w)}
    (hleft : left.eval memory = some lhs) (hright : right.eval memory = some rhs)
    (fit : Fits w (op.eval lhs.value.val rhs.value.val)) :
    (Expr.bin op left right).eval memory =
      some ⟨⟨op.eval lhs.value.val rhs.value.val, fit⟩, lhs.steps + rhs.steps + 1,
        max lhs.registers (rhs.registers + 1)⟩ := by
  simp only [Expr.eval, hleft, hright, binaryResult, checkedWord, Option.bind_eq_bind,
    Option.bind_some, dite_eq_left fit, Option.pure_def]

/-- A less-than comparison costs one instruction after evaluating both operands. -/
theorem Expr.eval_less_of_eval {M w : ℕ} {memory : Memory M w}
    {left right : Expr} {lhs rhs : LocalResult (Word w)}
    (hleft : left.eval memory = some lhs) (hright : right.eval memory = some rhs)
    (fit : Fits w (if lhs.value.val < rhs.value.val then 1 else 0)) :
    (Expr.less left right).eval memory =
      some ⟨⟨if lhs.value.val < rhs.value.val then 1 else 0, fit⟩, lhs.steps + rhs.steps + 1,
        max lhs.registers (rhs.registers + 1)⟩ := by
  simp only [Expr.eval, hleft, hright, binaryResult, checkedWord, Option.bind_eq_bind,
    Option.bind_some, dite_eq_left fit, Option.pure_def]

/-- An equality comparison costs one instruction after evaluating both operands. -/
theorem Expr.eval_equal_of_eval {M w : ℕ} {memory : Memory M w}
    {left right : Expr} {lhs rhs : LocalResult (Word w)}
    (hleft : left.eval memory = some lhs) (hright : right.eval memory = some rhs)
    (fit : Fits w (if lhs.value.val = rhs.value.val then 1 else 0)) :
    (Expr.equal left right).eval memory =
      some ⟨⟨if lhs.value.val = rhs.value.val then 1 else 0, fit⟩, lhs.steps + rhs.steps + 1,
        max lhs.registers (rhs.registers + 1)⟩ := by
  simp only [Expr.eval, hleft, hright, binaryResult, checkedWord, Option.bind_eq_bind,
    Option.bind_some, dite_eq_left fit, Option.pure_def]

/-- A selection charges the test, the branch instruction, and the selected value. -/
theorem Expr.eval_select_of_eval {M w : ℕ} {memory : Memory M w}
    {condition yes no : Expr} {test result : LocalResult (Word w)}
    (heval : condition.eval memory = some test)
    (hchosen : (if test.value.val = 0 then no else yes).eval memory = some result) :
    (Expr.select condition yes no).eval memory =
      some ⟨result.value, test.steps + 1 + result.steps, max test.registers result.registers⟩ := by
  by_cases h : test.value.val = 0 <;> simp_all [Expr.eval]

/-- Reading a fixed address uses two instructions and one word of local storage. -/
theorem Expr.eval_readAt {M w : ℕ} (memory : Memory M w) (address : Fin M)
    (fit : Fits w address.val) :
    (Expr.readAt address).eval memory = some ⟨memory address, 2, 1⟩ :=
  Expr.eval_load_of_eval (Expr.eval_literal memory fit) address.isLt

/-- An idle lane has zero cost and submits no write. -/
theorem Lane.eval_idle {M w : ℕ} (memory : Memory M w) :
    Lane.idle.eval memory = some ⟨none, 0, 0⟩ := by
  rw [Lane.eval]

/-- A store after evaluation of the destination and value, with an in-bounds destination. -/
theorem Lane.eval_store_of_eval {M w : ℕ} {memory : Memory M w} {address value : Expr}
    {location result : LocalResult (Word w)}
    (haddress : address.eval memory = some location) (hvalue : value.eval memory = some result)
    (inBounds : location.value.val < M) :
    (Lane.store address value).eval memory =
      some ⟨some ⟨⟨location.value.val, inBounds⟩, result.value⟩,
        location.steps + result.steps + 1, max location.registers (result.registers + 1)⟩ := by
  simp [Lane.eval, haddress, hvalue, inBounds]

/-- A lane branch charges the test, the branch instruction, and the selected lane. -/
theorem Lane.eval_branch_of_eval {M w : ℕ} {memory : Memory M w}
    {condition : Expr} {yes no : Lane} {test : LocalResult (Word w)}
    {result : LocalResult (Option (Write M w))} (heval : condition.eval memory = some test)
    (hchosen : (if test.value.val = 0 then no else yes).eval memory = some result) :
    (Lane.branch condition yes no).eval memory =
      some ⟨result.value, test.steps + 1 + result.steps, max test.registers result.registers⟩ := by
  by_cases h : test.value.val = 0 <;> simp_all [Lane.eval]

end Cslib.PRAM
