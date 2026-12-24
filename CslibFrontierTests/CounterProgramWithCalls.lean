/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsModules
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsCap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsTourVisit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Tactic.IntervalCases

/-!
# Counter programs with calls: a usability client

The library has one counter program with calls, the catalytic vertex test
(`Cslib.Catalytic.vertexEqBody`). These smaller programs check the interface of
`Turing.CounterProgram.WithCalls`: runs built rule by rule or by the rules of
`Turing.CounterProgram.WithCalls.Triple` and `Turing.CounterProgram.WithCalls.Spec`, and space
bounds from `Turing.CounterProgram.WithCalls.computableInSpace` and
`Turing.CounterProgram.WithCalls.computableInLogSpace`.

* `firstBit`: a procedure stores a global register and calls a second one, which reads the first
  bit of the input.
* `nested`: two nested calls, each caller keeping a nonzero local register across its call and
  using it afterwards; the budget is exactly what the calls charge.
* `length`: the length of the input, by a primitive.
* A call of a procedure that the program does not have returns its first argument.
* `Turing.CounterProgram.WithCalls.Prim.ofEnc` on the unary encoding: its value on a word of the
  encoding, and `0` on a word outside it.
* `log2Length`: `⌊log₂ n⌋` of the length `n` of the input by a recursion of depth `⌊log₂ n⌋`, with
  one local register per frame, in logarithmic space. The width side conditions are closed by the
  tactic `cp_fits`.
* Two modules, proved separately and assembled into one program: `bit` returns the code of an
  input bit, and `count` counts the ones of the input, saturated at `2`, by
  `Turing.CounterProgram.WithCalls.Stmt.countSat` with a call of `bit` at a parameter index as the
  test. Small tests of the other derived forms, of the frame rule and of the transfer of a
  specification to a larger program follow.
* An instance of the nested capped digit (`Turing.CounterProgram.WithCalls.cap_holdsAt`): the
  cursor is a global register below `5`, the move adds the port modulo `5`, and the digit is the
  parity of the cursor plus the argument.
* A visit of a tour (`Turing.CounterProgram.WithCalls.Tour.visit_triple`) whose accepted
  endpoint has an outgoing step beyond the budget of the visit: that step fails `Spec.Call` at
  budget zero, and the visit still runs and restores the counter.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.CounterProgramWithCalls

open Turing CounterProgram WithCalls MultiTapeTM

/-! ### Reading the first bit -/

/-- Procedure `0` stores `1` in global register `0` and calls procedure `1` on the argument `0`;
procedure `1` reads the input at the position in its local register `0`. -/
private def firstBit : WithCalls where
  procs := [.seq (.store 0 (.const 1)) (.call 0 1 [.const 0]), .read 0 (.reg 0)]

private theorem width_readCode (b : Option Bool) : width [readCode b] ≤ 10 := by
  rcases b with _ | _ | _ <;> decide

/-- The specification of `firstBit`: procedure `0` starts without registers, procedure `1` with
the global register `1` and the argument `0`; both end with the global register `1` and the first
bit of the input. -/
private def firstBitSpec (u : List Bool) : Spec where
  pre p g args := (p = 0 ∧ g = [] ∧ args = []) ∨ (p = 1 ∧ g = [1] ∧ args = [0])
  post _ _ _ g' v := g' = [1] ∧ v = readCode u[0]?
  need p _ _ := if p = 0 then 1 else 0

private theorem firstBit_holdsAt (u : List Bool) (p : ℕ) (g args : List ℕ) :
    (firstBitSpec u).HoldsAt firstBit u 10 10 p g args := by
  refine Spec.holdsAt wellFounded_lt (fun p _ _ => 1 - p) (fun p g args hpre hS => ?_) p g args
  rcases hpre with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine .seq (mid := (· = ([1], [])))
      (.store fun g r h => by cases h; exact ⟨by decide, by decide, rfl⟩)
      (Spec.call hS fun g r h => ?_)
    cases h
    refine ⟨by decide, by decide, .inr ⟨rfl, rfl, rfl⟩, by simp [firstBitSpec], ?_⟩
    rintro g' v ⟨rfl, rfl⟩
    exact ⟨⟨(by decide : width [1] ≤ 10), width_readCode _⟩, rfl, rfl⟩
  · exact .read fun g r h => by
      cases h
      exact ⟨⟨by decide, by decide⟩, ⟨(by decide : width [1] ≤ 10), width_readCode _⟩, rfl, rfl⟩

example : ComputableInSpaceWithOutput (fun w : List Bool => readCode w[0]?) encBits encNat
    fun w => 0 + 10 + 10 + 1 + Nat.log2 (encBits w).length := by
  refine firstBit.computableInSpace 0 (glob := fun _ => []) (args := fun _ => [])
    (S := fun _ => 0) (W := fun _ => 10) (G := fun _ => 10) (B := fun _ => 1) (by simp [firstBit])
    (ComputableInSpaceWithOutput.budget_const []) (ComputableInSpaceWithOutput.budget_const []) fun
    w => ?_
  obtain ⟨v, hv, _, -, rfl⟩ :=
    (firstBit_holdsAt (encBits w) 0 [] []).returns (.inl ⟨rfl, rfl, rfl⟩)
  exact hv

/-- The specification of `firstBit` holds in a program that adds a procedure, since the procedures
`0` and `1` reach only each other. -/
example (u : List Bool) :
    (firstBitSpec u).HoldsAt ⟨firstBit.procs ++ [.skip], []⟩ u 10 10 0 [] [] :=
  (firstBit_holdsAt u 0 [] []).of_agreeOn (D := (· < 2)) (fun p hp => by
    interval_cases p <;> exact ⟨rfl, by decide, by simp [firstBit, body, Stmt.prims]⟩) (by decide)

/-! ### Registers kept across nested calls -/

/-- Procedure `0` keeps `5` in its local register `1` across a call of procedure `1`, which keeps
`2` in its local register `1` across a call of procedure `2`, which adds one to its argument. Each
caller adds its kept register to the value of its call, so procedure `0` returns `1 + 2 + 5`. -/
private def nested : WithCalls where
  procs :=
    [.seq (.assign 1 (.const 5)) (.seq (.call 0 1 [.const 0]) (.assign 0 (.add (.reg 0) (.reg 1)))),
      .seq (.assign 1 (.const 2)) (.seq (.call 0 2 [.reg 0]) (.assign 0 (.add (.reg 0) (.reg 1)))),
      .assign 0 (.add (.reg 0) (.const 1))]

/-- The inner call charges the width `6` of the registers `[0, 2]` of procedure `1` plus one, and
the outer call the width `8` of the registers `[0, 5]` of procedure `0` plus one plus the budget
`7` of procedure `1`: the budget `16` is exactly enough. -/
private theorem nested_returns (w : List Bool) : nested.Returns w 16 0 0 [] [] 16 8 := by
  have h₂ : nested.Runs w 16 0 (nested.body 2) ([], [0]) 0 ([], [1]) :=
    .assign ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
  have h₁ : nested.Runs w 16 0 (nested.body 1) ([], [0]) 7 ([], [3, 2]) :=
    .seq (.assign ⟨by decide, by decide⟩ ⟨by decide, by decide⟩)
      (.seq (.call ⟨by decide, by decide⟩ h₂ ⟨by decide, by decide⟩ (by decide))
        (.assign ⟨by decide, by decide⟩ ⟨by decide, by decide⟩))
  exact ⟨_, .seq (.assign ⟨by decide, by decide⟩ ⟨by decide, by decide⟩)
    (.seq (.call ⟨by decide, by decide⟩ h₁ ⟨by decide, by decide⟩ (by decide))
      (.assign ⟨by decide, by decide⟩ ⟨by decide, by decide⟩)), rfl⟩

example : ComputableInSpaceWithOutput (fun _ : List Bool => 8) encBits encNat
    fun w => 0 + 16 + 0 + 16 + Nat.log2 (encBits w).length :=
  nested.computableInSpace 0 (glob := fun _ => []) (args := fun _ => []) (S := fun _ => 0)
    (by simp [nested]) (ComputableInSpaceWithOutput.budget_const [])
    (ComputableInSpaceWithOutput.budget_const [])
    fun w => nested_returns (encBits w)

/-! ### The length of the input -/

/-- The length of the input word, as a primitive. -/
private def inputLength : Prim := ⟨fun x => x.2.length⟩

private theorem inputLength_inSpace {α : Type} (encA : α ↪ List Bool) :
    inputLength.InSpace encA :=
  .of_bits (ComputableInSpaceWithOutput.budget_inputLength (encA := encBits) (.refl _)) encA

/-- Procedure `0` stores the length of the input in its local register `0`. -/
private def length : WithCalls where
  procs := [.prim 0 0 []]
  prims := [inputLength]

example : ComputableInSpaceWithOutput (fun w : List Bool => w.length) encBits encNat
    fun w => 0 + width [w.length] + 0 + 0 + Nat.log2 (encBits w).length :=
  length.computableInSpace 0 (glob := fun _ => []) (args := fun _ => []) (S := fun _ => 0)
    (by simpa [length] using inputLength_inSpace encBits)
    (ComputableInSpaceWithOutput.budget_const [])
    (ComputableInSpaceWithOutput.budget_const []) fun w => by
    obtain ⟨x, hx, hv⟩ := Triple.prim (P := length) (w := encBits w) (i := 0) (k := 0) (args := [])
      (pre := (· = ([], [])))
      (post := fun x => x.2.getD 0 0 = w.length) (fun g r h => by
        cases h
        exact ⟨⟨le_rfl, Nat.zero_le _⟩, ⟨le_rfl, le_rfl⟩, rfl⟩) _ rfl
    exact ⟨x, hx, hv⟩

/-! ### A call of a missing procedure -/

/-- The program has no procedure `7`, so the call runs `skip` and returns its first argument. -/
example (w : List Bool) :
    (⟨[.call 0 7 [.const 3, .const 4]], []⟩ : WithCalls).Returns w 20 0 0 [] [] 1 3 :=
  ⟨_, .call ⟨by decide, by decide⟩ (.skip (n := 0) ⟨by decide, by decide⟩) ⟨by decide, by decide⟩
    (by decide), rfl⟩

/-! ### A primitive on the words of an encoding -/

/-- On the word of `2` in unary, `Prim.ofEnc` has the value of its function at `2`. -/
example : (Prim.ofEnc encUnary fun z => z.2 + 1).f ([], [true, true]) = 3 :=
  Prim.ofEnc_f encUnary _ [] 2

/-- The word `[false]` encodes no number in unary, so `Prim.ofEnc` has value `0` on it. -/
example : (Prim.ofEnc encUnary fun z => z.2 + 1).f ([], [false]) = 0 :=
  Function.extend_apply' _ _ _ fun ⟨n, h⟩ => by
    cases n <;> simp [encUnary_apply, List.replicate_succ] at h

/-! ### `⌊log₂ n⌋` by recursion -/

/-- Procedure `0` stores the length `n` of the input in global register `0` and calls procedure
`1`. Procedure `1` returns `0` if global register `0` holds `m < 2`, and otherwise halves it and
returns one more than its own value. Every frame keeps one local register, cleared before the
call. -/
private def log2Length : WithCalls where
  procs :=
    [.seq (.prim 0 0 []) (.seq (.store 0 (.reg 0)) (.seq (.assign 0 (.const 0)) (.call 0 1 []))),
      .seq (.load 0 0) (.ite (.reg 0) (.const 2) (.assign 0 (.const 0))
        (.seq (.store 0 (.div (.reg 0) (.const 2))) (.seq (.assign 0 (.const 0))
          (.seq (.call 0 1 []) (.assign 0 (.add (.reg 0) (.const 1)))))))]
  prims := [inputLength]

/-- The specification of `log2Length` on an input of length `N`: procedure `1`, started with
`m ≤ N` in global register `0`, returns `⌊log₂ m⌋` and leaves a number at most `N` there, within
the budget `2 ⌊log₂ m⌋`. -/
private def log2Spec (N : ℕ) : Spec where
  pre p g args := args = [] ∧ (p = 0 ∧ g = [] ∨ p = 1 ∧ ∃ m ≤ N, g = [m])
  post p g _ g' v := (∃ m ≤ N, g' = [m]) ∧ v = Nat.log2 (if p = 0 then N else g.getD 0 0)
  need p g _ := 2 * Nat.log2 (if p = 0 then N else g.getD 0 0) + 2 * (1 - p)

/-- The width of one register at most `N`. -/
private abbrev log2Width (N : ℕ) : ℕ := 2 * (encNat N).length + 1

/-- One halving step of `⌊log₂ m⌋`; Mathlib states it only through `Nat.log2_def`. -/
private theorem log2_eq {m : ℕ} (h : 2 ≤ m) : Nat.log2 m = Nat.log2 (m / 2) + 1 := by
  rw [Nat.log2_def]
  simp [h]

private theorem log2_holdsAt (u : List Bool) (p : ℕ) (g args : List ℕ) :
    (log2Spec u.length).HoldsAt log2Length u (log2Width u.length) (log2Width u.length) p g
      args := by
  set N := u.length
  refine Spec.holdsAt wellFounded_lt (fun p g _ => if p = 0 then N + 1 else g.getD 0 0)
    (fun p g args hpre hS => ?_) p g args
  obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, m, hm, rfl⟩⟩ := hpre
  · -- procedure `0`
    refine .seq (mid := (· = ([], [N]))) (.prim fun g r h => by
        cases h
        exact ⟨by cp_fits N [log2Width],
          by cp_fits N [log2Width, log2Length, WithCalls.prim, inputLength], rfl⟩)
      (.seq (mid := (· = ([N], [N]))) (.store fun g r h => by
          cases h
          exact ⟨by cp_fits N [log2Width], by cp_fits N [log2Width], rfl⟩)
        (.seq (mid := (· = ([N], [0]))) (.assign fun g r h => by
            cases h
            exact ⟨by cp_fits N [log2Width], by cp_fits N [log2Width], rfl⟩)
          (Spec.call hS fun g r h => ?_)))
    cases h
    refine ⟨by cp_fits N [log2Width], by simp, ⟨rfl, .inr ⟨rfl, N, le_rfl, rfl⟩⟩,
      by simp [log2Spec]; omega, ?_⟩
    rintro g' v ⟨⟨m', hm', rfl⟩, rfl⟩
    have := Nat.log2_le_self N
    exact ⟨by cp_fits N [log2Width, one_ne_zero, ↓reduceIte], ⟨m', hm', rfl⟩, by simp [write]⟩
  · -- procedure `1`
    refine .seq (mid := (· = ([m], [m]))) (.load fun g r h => by
        cases h
        exact ⟨by cp_fits N [log2Width], by cp_fits N [log2Width], rfl⟩) (.ite ?_ ?_)
    · refine .assign fun g r ⟨h, hlt⟩ => ?_
      cases h
      refine ⟨by cp_fits N [log2Width], by cp_fits N [log2Width], ⟨m, hm, rfl⟩, ?_⟩
      simp only [Expr.eval_reg, Expr.eval_const, List.getD_cons_zero] at hlt
      rw [Nat.log2_def]
      simp [write, show ¬ 2 ≤ m by omega]
    · refine .seq (mid := (· = ([m / 2], [m]) ∧ 2 ≤ m)) (.store fun g r ⟨h, hge⟩ => ?_)
        (.seq (mid := (· = ([m / 2], [0]) ∧ 2 ≤ m)) (.assign fun g r ⟨h, hge⟩ => ?_)
          (.seq (mid := fun x => ∃ m' ≤ N, x = ([m'], [Nat.log2 (m / 2)]) ∧ 2 ≤ m)
            (Spec.call hS fun g r ⟨h, hge⟩ => ?_) (.assign fun g r ⟨m', hm', h, hge⟩ => ?_)))
      · cases h
        simp only [Expr.eval_reg, Expr.eval_const, List.getD_cons_zero] at hge
        exact ⟨by cp_fits N [log2Width], by cp_fits N [log2Width], by simp [write], hge⟩
      · cases h
        exact ⟨by cp_fits N [log2Width], by cp_fits N [log2Width], rfl, hge⟩
      · cases h
        refine ⟨by cp_fits N [log2Width], by simp; omega,
          ⟨rfl, .inr ⟨rfl, m / 2, by omega, rfl⟩⟩, ?_, ?_⟩
        · simp [log2Spec, log2_eq hge]
          omega
        · rintro g' v ⟨⟨m', hm', rfl⟩, rfl⟩
          have := Nat.log2_le_self (m / 2)
          exact ⟨by cp_fits N [log2Width, one_ne_zero, ↓reduceIte], m', hm', by simp [write], hge⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        have := log2_eq hge
        have hle := Nat.log2_le_self m
        refine ⟨by cp_fits N [log2Width], by cp_fits N [log2Width], ⟨m', hm', rfl⟩, ?_⟩
        · simp [write, this]

/-- `⌊log₂ n⌋` of the length `n` of the input in logarithmic space, through the recursion of
`log2Length`. -/
example : ComputableInLogSpace (fun w : List Bool => Nat.log2 w.length) encBits encNat := by
  refine log2Length.computableInLogSpace 0 (glob := fun _ => []) (args := fun _ => [])
    (S := fun _ => 0) (W := fun w => log2Width w.length) (G := fun w => log2Width w.length)
    (B := fun w => 2 * Nat.log2 w.length + 2)
    (by simpa [log2Length] using inputLength_inSpace encBits)
    (ComputableInSpaceWithOutput.budget_const [])
    (ComputableInSpaceWithOutput.budget_const []) (fun w => ?_)
    (.const 0 _) ?_ ?_ ?_
  · obtain ⟨v, hv, -, -, hval⟩ :=
      (log2_holdsAt (encBits w) 0 [] []).returns ⟨rfl, .inl ⟨rfl, rfl⟩⟩
    subst hval
    simpa [log2Spec] using hv
  all_goals
    refine .of_le_linear 4 3 fun w => ?_
    have := length_encNat_le_log2 (le_refl (encBits w).length)
    simp only [log2Width, encBits_apply] at this ⊢
    omega

/-! ### Modules: a saturated count over a test procedure -/

/-- The width of four registers with values at most `n + 2`. -/
private abbrev modW (n : ℕ) : ℕ := 4 * (2 * (encNat (n + 2)).length + 1)

private theorem readCode_le (b : Option Bool) : readCode b ≤ 2 := by
  rcases b with _ | _ | _ <;> decide

private theorem readCode_pos {u : List Bool} {k : ℕ} (hk : k < u.length) :
    0 < readCode u[k]? ↔ u.getD k false = true := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  cases u[k] <;> decide

/-- Module `bit`: one procedure, which returns the code of the input bit at its argument. -/
private def bitBody : Stmt := .read 0 (.reg 0)

/-- The specification of `bit` on the input `u`: from no global registers and an argument
`k < |u|`, it returns `readCode u[k]?` and keeps the global registers. -/
private def bitSpec (u : List Bool) : Spec where
  pre _ g args := g = [] ∧ ∃ k < u.length, args = [k]
  post _ g args g' v := g' = g ∧ v = readCode u[args.getD 0 0]?
  need _ _ _ := 0

/-- `bit` meets its specification in every program that has its body at `p`. -/
private theorem bit_holdsAt {P : WithCalls} {u : List Bool} {W G p : ℕ} (hb : P.body p = bitBody)
    (hW : 2 * (encNat (u.length + 2)).length + 1 ≤ W) (g args : List ℕ) :
    (bitSpec u).HoldsAt P u W G p g args := by
  rintro ⟨rfl, k, hk, rfl⟩
  rw [hb]
  refine .read fun g r h => ?_
  cases h
  have := readCode_le u[k]?
  exact ⟨by cp_fits (u.length + 2), by cp_fits (u.length + 2), rfl, by simp [write]⟩

/-- The numbers that module `count` uses: its own procedure, the procedure it calls as the test,
and the primitive of the length of the input. -/
private structure CountIdx where
  own : ℕ
  bit : ℕ
  len : ℕ

/-- Module `count`: its procedure counts the ones of the input, saturated at `2`, calling `bit`
as the test. Register `3` holds the length of the input, `1` the position and `2` the code of its
bit. -/
private def countBody (a : CountIdx) : Stmt :=
  .seq (.prim 3 a.len []) (.countSat 0 1 2 (.reg 3) (.const 2) (.call 2 a.bit [.reg 1]))

/-- The specification of `count` on the input `u` within the local width `W`. -/
private def countSpec (u : List Bool) (W : ℕ) : Spec where
  pre _ g args := g = [] ∧ args = []
  post _ _ _ g' v := g' = [] ∧ v = min 2 ((List.range u.length).countP (u.getD · false))
  need _ _ _ := W + 1

/-- `count` meets its specification in every program that has its body at `a.own`, the length
of the input at `a.len`, and a procedure that meets the specification of `bit` at `a.bit`. -/
private theorem count_holdsAt {P : WithCalls} {u : List Bool} {W G : ℕ} (a : CountIdx)
    (hb : P.body a.own = countBody a) (hlen : P.prim a.len = inputLength)
    (hbit : ∀ g args, (bitSpec u).HoldsAt P u W G a.bit g args)
    (hW : 4 * (2 * (encNat (u.length + 2)).length + 1) ≤ W) :
    (countSpec u W).HoldsAt P u W G a.own [] [] := by
  rintro -
  rw [hb]
  refine .seq (mid := (· = ([], [0, 0, 0, u.length]))) (.prim fun g r h => ?_)
    ((Triple.countSat (m := u.length) (S := 2) (T := (u.getD · false))
      (I := fun k x => k ≤ u.length ∧ ∃ c t, x = ([], [c, k, t, u.length]) ∧ c ≤ 2 ∧ t ≤ 2)
      (by decide) (fun g r h => ?_) (fun k x h => ?_) fun k hk => ?_).conseq (fun _ h => h) ?_)
  · cases h
    exact ⟨by cp_fits (u.length + 2), by cp_fits (u.length + 2) [hlen, inputLength],
      by simp [hlen, inputLength, write]⟩
  · cases h
    exact ⟨by cp_fits (u.length + 2), by cp_fits (u.length + 2), Nat.zero_le _, 0, 0,
      by simp [write], by omega, by omega⟩
  · obtain ⟨hk, c, t, rfl, hc, ht⟩ := h
    exact ⟨rfl, by cp_fits (u.length + 2)⟩
  · refine Spec.call_of_holdsAt (S := bitSpec u) fun g r ⟨⟨_, c, t, h, hc, ht⟩, _, hcnt⟩ => ?_
    cases h
    simp only [List.getD_cons_zero] at hcnt
    have hr : width [c, k, t, u.length] ≤ W := by cp_fits (u.length + 2)
    refine ⟨by cp_fits (u.length + 2), hbit _ _, ⟨rfl, k, hk, rfl⟩,
      by simp only [bitSpec, countSpec]; omega, ?_⟩
    rintro g' v ⟨rfl, rfl⟩
    have h2 := readCode_le u[k]?
    have hpos := readCode_pos hk
    simp only [List.map_cons, List.map_nil, Expr.eval_reg, List.getD_cons_zero,
      List.getD_cons_succ]
    refine ⟨by cp_fits (u.length + 2), by simp [write], by simp [write, hcnt], rfl,
      by simpa [write] using hpos, by cp_fits (u.length + 2), by omega,
      min 2 ((List.range (k + 1)).countP (u.getD · false)), readCode u[k]?, by simp [write],
      by omega, h2⟩
  · rintro x ⟨⟨-, c, t, rfl, -, -⟩, h⟩
    exact ⟨rfl, h⟩

/-- The two modules assembled: `count` at procedure `0`, `bit` at procedure `1`, and the length
of the input at primitive `0`. -/
private def countProgram : WithCalls where
  procs := [countBody ⟨0, 1, 0⟩, bitBody]
  prims := [inputLength]

private theorem countProgram_holdsAt (u : List Bool) :
    (countSpec u (modW u.length)).HoldsAt countProgram u (modW u.length) 0 0 [] [] :=
  count_holdsAt ⟨0, 1, 0⟩ rfl rfl (bit_holdsAt rfl (by simp only [modW]; omega)) le_rfl

/-- The ones of the input, saturated at `2`, in logarithmic space, through the two modules. -/
example : ComputableInLogSpace
    (fun w => min 2 ((List.range (encBits w).length).countP ((encBits w).getD · false)))
    encBits encNat := by
  refine countProgram.computableInLogSpace 0 (glob := fun _ => []) (args := fun _ => [])
    (S := fun _ => 0) (W := fun w => modW (encBits w).length) (G := fun _ => 0)
    (B := fun w => modW (encBits w).length + 1)
    (by simpa [countProgram] using inputLength_inSpace encBits)
    (ComputableInSpaceWithOutput.budget_const []) (ComputableInSpaceWithOutput.budget_const [])
    (fun w => ?_)
    (.const 0 _) ?_ (.const 0 _) ?_
  · obtain ⟨v, hv, -, -, rfl⟩ := (countProgram_holdsAt (encBits w)).returns ⟨rfl, rfl⟩
    exact hv
  all_goals
    refine .of_le_linear 16 40 fun w => ?_
    have := length_encNat_le_of_le_pow_add_two (r := (encBits w).length + 2)
      (N := (encBits w).length) (d := 1) (by simp)
    simp only [modW]
    omega

/-- `count` stores no global register, so by the frame rule it keeps every global register. -/
example (u : List Bool) :
    countProgram.Triple u (modW u.length) 0 (modW u.length + 1) (· = ([], []))
      (countProgram.body 0) fun y => y.1.getD 7 0 = 0 := by
  refine (Triple.frame (D := (· < 2)) (S := fun _ => False) (fun p hp => ?_) (by decide)
    (by decide) (countProgram_holdsAt u ⟨rfl, rfl⟩)).conseq (fun _ h => h) fun y h => h.2 7 id
  interval_cases p <;> decide

/-! ### Derived forms -/

/-- `forRange` adds `2` to register `0` four times. -/
example (P : WithCalls) (w : List Bool) :
    P.Triple w (2 * (2 * (encNat 8).length + 1)) 0 0 (· = ([], [0]))
      (.forRange 1 (.const 4) (.assign 0 (.add (.reg 0) (.const 2)))) (· = ([], [8, 4])) := by
  refine (Triple.forRange (m := 4) (I := fun k x => k ≤ 4 ∧ x = ([], [2 * k, k]))
    (fun g r h => ?_) (fun k x h => ?_) fun k hk => ?_).conseq (fun _ h => h) fun x h => h.2
  · cases h
    exact ⟨by cp_fits 8, by omega, by simp [write]⟩
  · obtain ⟨hk, rfl⟩ := h
    exact ⟨rfl, by cp_fits 8⟩
  · refine .assign fun g r ⟨⟨_, h⟩, _⟩ => ?_
    cases h
    exact ⟨by cp_fits 8, by cp_fits 8, by simp [write], by omega, by simp [write]; omega⟩

private theorem getD_find_le (T : ℕ → Bool) {k n : ℕ} (hk : k ≤ n) :
    ((List.range k).find? T).getD n ≤ n := by
  cases h : (List.range k).find? T with
  | none => simp
  | some j => have := List.mem_range.mp (List.mem_of_find?_eq_some h); simp; omega

/-- `search` finds the first one of the input, reading the input as the test. -/
example (P : WithCalls) (u : List Bool) :
    P.Triple u (4 * (2 * (encNat (u.length + 2)).length + 1)) 0 0
      (· = ([], [0, 0, 0, u.length])) (.search 0 1 2 (.reg 3) (.read 2 (.reg 1)))
      fun x => x.2.getD 0 0 = ((List.range u.length).find? (u.getD · false)).getD u.length := by
  refine (Triple.search (m := u.length) (T := (u.getD · false))
    (I := fun k x => k ≤ u.length ∧ ∃ a t, x = ([], [a, k, t, u.length]) ∧ a ≤ u.length ∧ t ≤ 2)
    (by decide) (fun g r h => ?_) (fun k x h => ?_) fun k hk => ?_).conseq (fun _ h => h)
    fun x h => h.2
  · cases h
    exact ⟨by simp, by cp_fits (u.length + 2), by cp_fits (u.length + 2), Nat.zero_le _, _, 0,
      by simp [write], le_rfl, by omega⟩
  · obtain ⟨hk, c, t, rfl, hc, ht⟩ := h
    exact ⟨rfl, by cp_fits (u.length + 2)⟩
  · refine .read fun g r ⟨⟨_, a, t, h, ha, ht⟩, _, hfind⟩ => ?_
    cases h
    simp only [List.getD_cons_zero] at hfind
    have h2 := readCode_le u[k]?
    have hpos := readCode_pos hk
    have hle := getD_find_le (u.getD · false) (by omega : k + 1 ≤ u.length)
    simp only [Expr.eval_reg, List.getD_cons_zero, List.getD_cons_succ]
    refine ⟨by cp_fits (u.length + 2), by cp_fits (u.length + 2), by simp [write],
      by simp [write, hfind], by simpa [write] using hpos, by cp_fits (u.length + 2), by omega,
      ((List.range (k + 1)).find? (u.getD · false)).getD u.length, readCode u[k]?,
      by simp [write], hle, h2⟩

/-- `withMoved` adds `3` to global register `0` around a body that reads it; the global register
is restored. -/
example (P : WithCalls) (w : List Bool) :
    P.Triple w (2 * (2 * (encNat 8).length + 1)) (2 * (2 * (encNat 8).length + 1)) 0
      (· = ([5], [])) (.withMoved 0 1 (.const 3) (.load 0 0)) (· = ([5], [8, 8])) :=
  Triple.withMoved (v := 3) (by simp) rfl (by cp_fits 8)
    (.load fun g r h => by
      cases h
      exact ⟨by cp_fits 8, by cp_fits 8, rfl, rfl, by cp_fits 8, rfl⟩)

/-! ### The nested capped digit -/

/-- The move of the cap instance: port `p` adds `p` to a cursor below `5`, modulo `5`, with
token `p`. -/
def capUp (_ p x : ℕ) : Option (ℕ × ℕ) := if x < 5 then some (p, (x + p) % 5) else none

/-- The move procedure of the cap instance: on `[0, p]` it adds `p` to the cursor in global
register `0` modulo `5`, on `[1, q]` it subtracts `q`; its value is the port or token plus one. -/
def capMoveBody : Stmt :=
  .seq (.load 2 0) <| .ite (.reg 0) (.const 1)
    (.seq (.store 0 (.mod (.add (.reg 2) (.reg 1)) (.const 5)))
      (.assign 0 (.add (.reg 1) (.const 1))))
    (.seq (.store 0 (.mod (.sub (.add (.reg 2) (.const 5)) (.reg 1)) (.const 5)))
      (.assign 0 (.add (.reg 1) (.const 1))))

/-- The digit procedure of the cap instance: the parity of the cursor plus the argument. -/
def capDigitBody : Stmt := .seq (.load 1 0) (.assign 0 (.mod (.add (.reg 1) (.reg 0)) (.const 2)))

/-- The specification of the move procedure. -/
def capMoveSpec (J : ℕ) : Spec where
  pre _ g args := ∃ x d e p, g = [x, d] ∧ x < 5 ∧ d ≤ J ∧ args = [e, p] ∧ e ≤ 1 ∧ p < 2
  post _ g args g' v := g' = [if args.getD 0 0 = 0 then (g.getD 0 0 + args.getD 1 0) % 5
      else (g.getD 0 0 + 5 - args.getD 1 0) % 5, g.getD 1 0] ∧ v = args.getD 1 0 + 1
  need _ _ _ := 0

/-- The specification of the digit procedure. -/
def capDigitSpec (J : ℕ) : Spec where
  pre _ g args := ∃ x d b, g = [x, d] ∧ x < 5 ∧ d ≤ J ∧ args = [b] ∧ b ≤ 2
  post _ g args g' v := g' = g ∧ v = (g.getD 0 0 + args.getD 0 0) % 2
  need _ _ _ := 0

/-- The primitive with value `1`, the port of every level. -/
def one : Prim := ⟨fun _ => 1⟩

/-- The cap instance: the nested capped digit at `0`, the move at `1`, the digit at `2`, the port
at primitive `0` and the level in global register `1`. -/
def capProgram (J : ℕ) : WithCalls where
  procs := [capBody ⟨0, 1, 2, 0, 1⟩ J, capMoveBody, capDigitBody]
  prims := [one]

/-- The nested capped digit of the instance restores the global registers and returns `capVal`
within the budget `capCost 2 * (J - d) + capCost 2`. -/
example (J : ℕ) (w : List Bool) (W G : ℕ) (hW : 5 * (2 * (encNat (J + 5)).length + 1) ≤ W)
    (hG : 2 * (2 * (encNat (J + 5)).length + 1) ≤ G) (g args : List ℕ) :
    (capSpec ⟨0, 1, 2, 0, 1⟩ J 2 0 (fun d g x => g = [x, d] ∧ x < 5) capUp (fun _ _ => 1)
      (fun x b => (x + b) % 2)).HoldsAt (capProgram J) w W G 0 g args := by
  have hW' : 5 * (2 * (encNat (2 + J)).length + 1) ≤ W := by
    have := length_encNat_mono (show 2 + J ≤ J + 5 by omega); omega
  have hmove : ∀ g args, (capMoveSpec J).HoldsAt (capProgram J) w W G 1 g args := by
    intro g args
    rintro ⟨x, d, e, p, rfl, hx, hd, rfl, he, hp⟩
    refine .seq (mid := (· = ([x, d], [e, p, x]))) (.load fun _ _ h => ?_) ?_
    · cases h
      exact ⟨by cp_fits (J + 5), by cp_fits (J + 5), by simp [write]⟩
    rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
    · have := Nat.mod_lt (x + p) (show 0 < 5 by omega)
      refine .ite (.seq (mid := (· = ([(x + p) % 5, d], [0, p, x])))
        (.store fun _ _ ⟨h, _⟩ => ?_) (.assign fun _ _ h => ?_)) fun _ ⟨h, hc⟩ => ?_
      · cases h
        exact ⟨by cp_fits (J + 5) [Expr.eval_mod], by cp_fits (J + 5) [Expr.eval_mod],
          by simp [write]⟩
      · cases h
        exact ⟨by cp_fits (J + 5), by cp_fits (J + 5), by simp, by simp [write]⟩
      · subst h; simp at hc
    · have := Nat.mod_lt (x + 5 - p) (show 0 < 5 by omega)
      refine .ite (fun _ ⟨h, hc⟩ => ?_) (.seq (mid := (· = ([(x + 5 - p) % 5, d], [1, p, x])))
        (.store fun _ _ ⟨h, _⟩ => ?_) (.assign fun _ _ h => ?_))
      · subst h; simp at hc
      · cases h
        exact ⟨by cp_fits (J + 5) [Expr.eval_mod], by cp_fits (J + 5) [Expr.eval_mod],
          by simp [write]⟩
      · cases h
        exact ⟨by cp_fits (J + 5), by cp_fits (J + 5), by simp, by simp [write]⟩
  have hdigit : ∀ g args, (capDigitSpec J).HoldsAt (capProgram J) w W G 2 g args := by
    intro g args
    rintro ⟨x, d, b, rfl, hx, hd, rfl, hb⟩
    refine .seq (mid := (· = ([x, d], [b, x]))) (.load fun _ _ h => ?_) (.assign fun _ _ h => ?_)
    · cases h
      exact ⟨by cp_fits (J + 5), by cp_fits (J + 5), by simp [write]⟩
    · cases h
      exact ⟨by cp_fits (J + 5), by cp_fits (J + 5) [Expr.eval_mod], rfl, by simp [write]⟩
  exact cap_holdsAt (K := 2) (S := 2) (SM := capMoveSpec J) (SD := capDigitSpec J)
    (nM := 0) (nD := 0)
    (w := w) (G := G) (Cur := fun d g x => g = [x, d] ∧ x < 5) (up := capUp) (pt := fun _ _ => 1)
    (f := fun x b => (x + b) % 2)
    { level := fun h => by obtain ⟨rfl, -⟩ := h; simp
      descend := fun h _ => by obtain ⟨rfl, hx⟩ := h; exact ⟨by simp [write], hx⟩
      inj := fun h h' => by rw [h.1, h'.1]
      func := fun h h' => by have := h.1.symm.trans h'.1; simp_all
      fits := fun h hd => by obtain ⟨rfl, hx⟩ := h; cp_fits (J + 5)
      port := rfl
      port_lt _ _ := by decide
      K_le := le_rfl
      move := hmove
      up_pre := fun {d g x p} h hd hp => by
        obtain ⟨rfl, hx⟩ := h; exact ⟨⟨x, d, 0, p, rfl, hx, hd.le, rfl, by omega, hp⟩, le_rfl⟩
      up_post := fun {d g x p g' v} h _ _ hq => by
        obtain ⟨rfl, hx⟩ := h
        obtain ⟨rfl, rfl⟩ := hq
        simp only [capUp, hx, ↓reduceIte]
        exact ⟨by simp, by omega, by simp, Nat.mod_lt _ (by omega)⟩
      down_pre := fun {d g x y p q} h hd hp hu => by
        obtain ⟨rfl, hy⟩ := h
        simp only [capUp] at hu
        split at hu
        · obtain ⟨rfl, rfl⟩ := Option.some.inj hu
          exact ⟨⟨_, d, 1, _, rfl, hy, hd.le, rfl, le_rfl, hp⟩, le_rfl⟩
        · cases hu
      down_post := fun {d g x y p q g' v} h _ hp hu hq => by
        obtain ⟨rfl, hy⟩ := h
        simp only [capUp] at hu
        split at hu
        · obtain ⟨rfl, rfl⟩ := Option.some.inj hu
          obtain ⟨rfl, rfl⟩ := hq
          refine ⟨⟨by simp; omega, by assumption⟩, by simp; omega⟩
        · cases hu
      digit := hdigit
      digit_pre := fun {g x b} h hb => by
        obtain ⟨rfl, hx⟩ := h; exact ⟨⟨x, J, b, rfl, hx, le_rfl, rfl, hb⟩, le_rfl⟩
      digit_post := fun {g x b g' v} h _ hq => by
        obtain ⟨rfl, hx⟩ := h
        obtain ⟨rfl, rfl⟩ := hq
        exact ⟨rfl, rfl⟩
      f_le _ _ := by omega } rfl hW' le_rfl le_rfl 0 g args

/-! ### A visit that stops before a step out of its budget

The tour `0 → 1 → 2` on the counter in global register `1`, with the stop test accepting `1`.
The legal states are `0` and `1`. Under the specification `TourVisit.spec` the step out of the
accepted state `1` needs the budget `1`, so its `Spec.Call` fails at the budget `0` of the calls
of the visit (`TourVisit.spec_step_out`). The visit never steps out of an accepted state, so its
hypotheses (`Turing.CounterProgram.WithCalls.Tour.VisitHyp`) hold within the budget `0`, and
`Turing.CounterProgram.WithCalls.Tour.visit_triple` runs it: it acts at `1`, returns `1`, and
restores the counter. -/

namespace TourVisit

open Tour

/-- The tour `0 → 1 → 2`, each state the only predecessor of the next. -/
private def line : Tour Unit ℕ where
  step z := if z.2 < 2 then some ((), z.2 + 1) else none
  pre y _ := if 0 < y.2 ∧ y.2 ≤ 2 then some ((), y.2 - 1) else none
  nc _ := 1
  idx _ := 0
  mark _ := false
  final _ := false

/-- The edge procedure on `[kind, i]`: the step (kind `0`) adds one to global register `1`, the
predecessor (kind `1`) subtracts one, and the index (kind `3`) is `0`. -/
private def edgeBody : Stmt :=
  .ite (.const 0) (.reg 0)
    (.ite (.const 1) (.reg 0) (.assign 0 (.const 0))
      (.seq (.load 2 1) (.seq (.store 1 (.sub (.reg 2) (.const 1))) (.assign 0 (.const 1)))))
    (.seq (.load 2 1) (.seq (.store 1 (.add (.reg 2) (.const 1))) (.assign 0 (.const 1))))

/-- The edge procedure `0`, the stop test `1` (the counter itself, which is `1` exactly at the
accepted legal state) and the action `2` (the constant `0`). -/
private def prog : WithCalls := ⟨[edgeBody, .load 0 1, .assign 0 (.const 0)], []⟩

/-- The specification: the step out of the counter `1` needs the budget `1`, every other call
`0`. -/
private def spec : Spec where
  pre _ _ _ := True
  post p g args g' v :=
    if p = 0 then
      if args.getD 0 0 = 0 then g' = write g 1 (g.getD 1 0 + 1) ∧ v = 1
      else if args.getD 0 0 = 1 then g' = write g 1 (g.getD 1 0 - 1) ∧ v = 1
      else g' = g ∧ v = 0
    else g' = g ∧ v = if p = 1 then g.getD 1 0 else 0
  need p g args := if p = 0 ∧ args.getD 0 0 = 0 ∧ g.getD 1 0 = 1 then 1 else 0

/-- **A call that fails at budget zero**: under this specification the step out of the counter
`1` needs `1` (`Turing.CounterProgram.WithCalls.Spec.need`), so `Spec.Call` of it within the
budget `0` of the calls of the visit does not hold, whatever the postcondition. -/
theorem spec_step_out (s : ℕ) (Q : List ℕ → ℕ → Prop) :
    ¬ spec.Call prog [] 100 20 0 [s, 1] [0, 0] 0 Q :=
  fun h => absurd h.2.2.1 (by simp [spec])

private theorem encNat_eight : (Cslib.Encoding.encNat 8).length = 4 := by decide

/-- The edge procedure meets its specification at the counters `k ≤ 2` and the stacks `s < 8`,
on the kinds `0`, `1` and `3`. -/
private theorem edge_holdsAt {s k c : ℕ} (hs : s < 8) (hk : k ≤ 2) (hc : c = 0 ∨ c = 1 ∨ c = 3) :
    spec.HoldsAt prog [] 100 20 0 [s, k] [c, 0] := by
  intro _
  change prog.Triple _ _ _ _ _ edgeBody _
  rcases hc with rfl | rfl | rfl
  · refine .ite (fun x ⟨hx, hlt⟩ => absurd hlt (by subst hx; simp)) ?_
    refine .seq (mid := (· = ([s, k], [0, 0, k]))) (.load fun g r ⟨h, _⟩ => ?_)
      (.seq (mid := (· = ([s, k + 1], [0, 0, k]))) (.store fun g r h => ?_)
        (.assign fun g r h => ?_))
    all_goals obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    · exact ⟨by cp_fits 8 [encNat_eight], by cp_fits 8 [encNat_eight], by simp [write]⟩
    · exact ⟨by cp_fits 8 [encNat_eight], by cp_fits 8 [encNat_eight], by simp [write]⟩
    · exact ⟨by cp_fits 8 [encNat_eight], by cp_fits 8 [encNat_eight], by simp [spec, write]⟩
  · refine .ite (.ite (fun x ⟨⟨hx, _⟩, hlt⟩ => absurd hlt (by subst hx; simp)) ?_)
      (fun x ⟨hx, hle⟩ => absurd hle (by subst hx; simp))
    refine .seq (mid := (· = ([s, k], [1, 0, k]))) (.load fun g r ⟨⟨h, _⟩, _⟩ => ?_)
      (.seq (mid := (· = ([s, k - 1], [1, 0, k]))) (.store fun g r h => ?_)
        (.assign fun g r h => ?_))
    all_goals obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    · exact ⟨by cp_fits 8 [encNat_eight], by cp_fits 8 [encNat_eight], by simp [write]⟩
    · exact ⟨by cp_fits 8 [encNat_eight], by cp_fits 8 [encNat_eight], by simp [write]⟩
    · exact ⟨by cp_fits 8 [encNat_eight], by cp_fits 8 [encNat_eight], by simp [spec, write]⟩
  · refine .ite (.ite (.assign fun g r ⟨⟨h, _⟩, _⟩ => ?_)
      (fun x ⟨⟨hx, _⟩, hle⟩ => absurd hle (by subst hx; simp)))
      (fun x ⟨hx, hle⟩ => absurd hle (by subst hx; simp))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨by cp_fits 8 [encNat_eight], by cp_fits 8 [encNat_eight], by simp [spec, write]⟩

/-- The stop test and the action meet their specifications. -/
private theorem load_holdsAt {s k : ℕ} (hs : s < 8) (hk : k ≤ 2) :
    spec.HoldsAt prog [] 100 20 1 [s, k] [0] := by
  intro _
  refine .load fun g r h => ?_
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact ⟨by cp_fits 8 [encNat_eight], by cp_fits 8 [encNat_eight], by simp [spec, write]⟩

private theorem act_holdsAt {s k : ℕ} (hs : s < 8) (hk : k ≤ 2) :
    spec.HoldsAt prog [] 100 20 2 [s, k] [0, 0] := by
  intro _
  refine .assign fun g r h => ?_
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact ⟨by cp_fits 8 [encNat_eight], by cp_fits 8 [encNat_eight], by simp [spec, write]⟩

/-- The registers: the stack in global register `0`, the counter in global register `1`. -/
private def R (s : ℕ) (_ : Unit) (g : List ℕ) (z : Unit × ℕ) : Prop := g = [s, z.2]

/-- **The hypotheses of the visit hold within the budget `0`**, at the legal states `0` and `1`,
although the step out of the accepted state `1` needs the budget `1` (`spec_step_out`). -/
private theorem hyp : VisitHyp spec prog [] 100 20 line (fun z => z.2 ≤ 1) R 0 1 2 0 2 8 0 0 0 0
    (fun z => z.2 == 1) (fun θ _ => θ) (fun _ _ => 0) where
  step_legal {x y} hx hs hy := by
    simp only [line, beq_eq_false_iff_ne] at hx hs hy
    split_ifs at hy
    cases hy
    change _ + 1 ≤ 1
    omega
  pre_eq {x y} hx hs hy := by
    obtain ⟨⟨⟩, k⟩ := x
    simp only [line, beq_eq_false_iff_ne] at hx hs hy ⊢
    split_ifs at hy
    cases hy
    simpa using hx
  base_pos := by decide
  idx_lt _ _ := by simp [line]
  vis_eq h := by
    simp only [R] at h
    subst h
    rfl
  write s' h := by
    simp only [R] at h ⊢
    subst h
    rfl
  fits {s θ g z} h hz hs := by
    subst h
    cp_fits 8 [encNat_eight]
  step {s θ g z} h hz hst hs := by
    obtain ⟨⟨⟩, k⟩ := z
    simp only [R, beq_eq_false_iff_ne] at h hz hst
    obtain rfl : k = 0 := by omega
    subst h
    exact ⟨edge_holdsAt hs (by omega) (.inl rfl), trivial, by simp [spec], fun g' v h => by
      simpa [spec, line, R, write] using h⟩
  pre {s θ g x y} h hx hst hy hs := by
    obtain ⟨⟨⟩, k⟩ := x
    simp only [beq_eq_false_iff_ne] at hx hst
    obtain rfl : k = 0 := by omega
    obtain rfl : y = ((), 1) := by simpa [line] using hy.symm
    simp only [R] at h
    subst h
    exact ⟨edge_holdsAt hs (by omega) (.inr (.inl rfl)), trivial, by simp [spec],
      fun g' v h => by simpa [spec, line, R, write] using h⟩
  idx {s θ g z} h hz hst hs := by
    subst h
    exact ⟨edge_holdsAt hs (by omega) (.inr (.inr rfl)), trivial, by simp [spec],
      fun g' v h => by simpa [spec, line] using h⟩
  stop_call {s θ g z} h hz hs := by
    subst h
    refine ⟨load_holdsAt hs (by omega), trivial, by simp [spec], fun g' v h => ?_⟩
    simp only [spec] at h
    refine ⟨h.1, ?_⟩
    rw [h.2]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    obtain h0 | h1 : z.2 = 0 ∨ z.2 = 1 := by omega
    · simp [h0]
    · simp [h1]
  act_call {s θ g z} h hz hs _ := by
    subst h
    exact ⟨act_holdsAt hs (by omega), trivial, by simp [spec], fun g' v h => by
      simpa [spec, R] using h⟩

/-- **The visit runs**: from the counter `0` with the empty stack it acts at the accepted state `1`
(by the constant `0`), returns `1`, and restores the registers. -/
example : prog.Triple [] 100 20 57 (· = ([0, 0], [0, 0, 0])) (visitBody 0 1 2 0 2) fun x =>
    x.1 = [0, 0] ∧ x.2.getD 0 0 = 1 := by
  refine (visit_triple (z₀ := ((), 0)) (θ := ()) (s := 0) (sL := 3) (sV := 3) (N := 1)
    (ye := ((), 1)) hyp (by decide) le_rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun _ _ _ => by decide) rfl (by decide) rfl (.inl rfl)
    (by decide)).conseq (fun _ h => h) ?_
  rintro x (⟨k, y, -, -, -, hR, hv⟩ | ⟨hno, -, -⟩)
  · exact ⟨hR, hv⟩
  · exact absurd (hno 1 ((), 1) rfl) (by decide)

end TourVisit

end CslibFrontierTests.CounterProgramWithCalls
