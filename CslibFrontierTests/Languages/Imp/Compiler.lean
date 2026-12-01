/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module

public import CslibFrontier.Languages.Imp.Compiler

/-!
# Regression Tests for the IMP Compiler Contract

Exercises the `IMP` compiler contract and state API through ordinary imports:
* `compile_correct` on a state with register `0` holding a paired natural `Nat.pair a b` and
  nonzero (positive and negative) scratch registers `1..4`, for codes that read and overwrite
  scratch space (`.left` and `.pair .succ .right`);
* non-termination via `compile_correct` on a diverging `rfind'` code with nonzero scratch;
* canonical trailing-zero normalization of `State.ofList`;
* ordinary-import access to `IsQuine` and `exists_quine_ge`.
-/

public section

namespace CslibFrontierTests.Languages.Imp.Compiler

open Cslib.Languages.Imp

/-- State storing `x` in register `0` and nonzero integers in scratch registers `1..4`. -/
def dirtyState (x : ℕ) : State :=
  State.ofList [(x : ℤ), 17, -4, 99, -12]

private theorem dirtyState_get_zero (x : ℕ) : (dirtyState x).get 0 = (x : ℤ) := by
  simp [dirtyState]

/-- Verify that `dirtyState` genuinely populates scratch registers `1..4` with nonzero values. -/
example (x : ℕ) :
    (dirtyState x).get 1 = 17 ∧ (dirtyState x).get 2 = -4 ∧
    (dirtyState x).get 3 = 99 ∧ (dirtyState x).get 4 = -12 := by
  simp [dirtyState]

/-- Full biconditional `compile_correct` contract for `.left` on a dirty-scratch state: `.left`
invokes `stmtUnpair 0 1 2 3`, overwriting registers `1..3`, and terminates with `y` in register `0`
iff `y = a`. -/
example (a b y : ℕ) :
    (∃ π, EvalStmt (compile .left) (dirtyState (Nat.pair a b)) π ∧ π.get 0 = y) ↔ y = a := by
  have h := compile_correct .left (dirtyState (Nat.pair a b)) (Nat.pair a b)
    (dirtyState_get_zero _)
  constructor
  · rintro ⟨π, hπ, hπ0⟩
    obtain ⟨y', hy', hy'0⟩ := h.2 π hπ
    simp only [Nat.Partrec.Code.eval, PFun.coe_val, Part.mem_some_iff, Nat.unpair_pair] at hy'
    omega
  · rintro rfl
    exact h.1 y (by simp [Nat.Partrec.Code.eval])

/-- Exact `compile_correct` contract for `.pair .succ .right` on a dirty-scratch state, exercising
`shiftStmt`, `stmtUnpair`, and `stmtPair` together with nonzero scratch registers `1..4`. -/
example (a b y : ℕ) :
    let x := Nat.pair a b
    (∃ π, EvalStmt (compile (.pair .succ .right)) (dirtyState x) π ∧ π.get 0 = y) ↔
      y = Nat.pair (x + 1) b := by
  intro x
  have h := compile_correct (.pair .succ .right) (dirtyState x) x (dirtyState_get_zero x)
  have heval : Nat.pair (x + 1) b ∈ (Nat.Partrec.Code.pair .succ .right).eval x := by
    simp [Nat.Partrec.Code.eval, Seq.seq, Functor.map, x]
  constructor
  · rintro ⟨π, hπ, hπ0⟩
    obtain ⟨y', hy', hy'0⟩ := h.2 π hπ
    have hEq : y' = Nat.pair (x + 1) b := Part.mem_unique hy' heval
    omega
  · rintro rfl
    exact h.1 _ heval

/-- Diverging code `.rfind' (.comp .succ .zero)` fails to halt on any dirty-scratch state. -/
example (x : ℕ) :
    ¬ ∃ π, EvalStmt (compile (.rfind' (.comp .succ .zero))) (dirtyState x) π := by
  rintro ⟨π, hπ⟩
  obtain ⟨y, hy, -⟩ :=
    (compile_correct (.rfind' (.comp .succ .zero)) (dirtyState x) x (dirtyState_get_zero x)).2 π hπ
  simp only [Nat.Partrec.Code.eval, Nat.unpaired, Part.mem_map_iff, Functor.map] at hy
  obtain ⟨d, hd, -⟩ := hy
  obtain ⟨hzero, -⟩ := Nat.mem_rfind.1 hd
  obtain ⟨r, hr, hr0⟩ := (Part.mem_map_iff _).1 hzero
  obtain ⟨k, hk, hk'⟩ := Part.mem_bind_iff.1 hr
  simp [pure, PFun.pure] at hk hk' hr0
  omega

/-- Canonical trailing-zero normalization equates zero-padded lists with `State.init` and
`State.empty`. -/
example : State.ofList [5, 0, 0] = State.init 5 ∧ State.ofList [0, 0] = State.empty := by
  constructor <;> apply State.ext_get <;> intro v <;>
    rcases v with _ | _ | _ | _ <;> simp [State.init, State.get_set_ne]

/-- Ordinary-import client for `exists_quine_ge` unfolding `@[expose] def IsQuine` on a dirty
initial state. -/
example (m x : ℕ) :
    ∃ q : Stmt, m ≤ Encodable.encode q ∧
      ∃ π : State, EvalStmt q (dirtyState x) π ∧ π.get 0 = Encodable.encode q := by
  obtain ⟨q, hq, hm⟩ := exists_quine_ge m
  exact ⟨q, hm, hq (dirtyState x)⟩

end CslibFrontierTests.Languages.Imp.Compiler
