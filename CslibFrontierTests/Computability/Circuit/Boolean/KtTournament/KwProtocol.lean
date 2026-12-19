/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.KtTournament.KwProtocol
import Mathlib.Tactic.FinCases

/-!
# Checked tests for `KtTournament.KwProtocol`

Exercises concrete boundary behavior in both directions of the paired-polarity circuit/protocol
correspondence over canonical `Cslib.Circuits.Program Boolean.signature`:
* `circuitToKw` followed by `kwToCircuit` on a `4`-gate canonical program whose selected non-sink
  wire `.gate 2` has a parent (`.gate 3`) computing the same function, verifying the recovered
  root/output, canonical portal label, negation gate, rectangle membership, and concrete evaluation
  on both input fibers;
* a custom sparse-portal `ConsistentKwProtocol` with portal label `2 : Fin 3` assigned to its
  unique negation gate at `.gate 0` over `{.and, .not}`, verifying concrete negation count,
  negation gate, portal label, and synthesized circuit outputs on both input fibers.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Boolean.KtTournament.KwProtocol

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.KtTournament

/-- Concrete `1`-input, `4`-gate, `1`-NOT canonical De Morgan program:
gate 0 is `.const false`, gate 1 is `.or (.input 0) (.gate 0)`, gate 2 is `.not (.gate 1)`, and
gate 3 is `.or (.gate 2) (.gate 0)`. -/
private def negConstProgram : Program Boolean.signature 1 4 :=
  (Program.empty : Program Boolean.signature 1 0)
    |>.gate ⟨.const false, Fin.elim0⟩
    |>.gate ⟨.or, ![.input 0, .gate 0]⟩
    |>.gate ⟨.not, ![.gate 1]⟩
    |>.gate ⟨.or, ![.gate 2, .gate 0]⟩

private def negConstFn (x : Fin 1 → Bool) : Bool :=
  !x 0

private theorem negConstProgram_computes (x : Fin 1 → Bool) :
    negConstProgram.trace Boolean.interpretation x (.gate 2) = negConstFn x := by
  have hx : x = fun _ => x 0 := funext fun i => by fin_cases i; rfl
  rw [hx]
  cases x 0 <;> decide

private def negConstProto : ConsistentKwProtocol 1 1 4 negConstFn :=
  circuitToKw negConstProgram (.gate 2) negConstFn negConstProgram_computes

private theorem negConstProto_program :
    (kwToCircuit negConstProto).program = negConstProgram :=
  kwToCircuit_circuitToKw_program ..

private theorem negConstProto_notCount :
    (kwToCircuit negConstProto).notCount = 1 := by
  have h : (kwToCircuit negConstProto).notCount = negConstProgram.notCount := by
    have hp : negConstProto.dag.program = negConstProgram := negConstProto_program
    simp [kwToCircuit, hp]
  exact h.trans (by decide)

/-- Synthesizing from `circuitToKw` recovers the chosen wire `.gate 2` as its sole output and
preserves `negConstProgram` identically. -/
example :
    negConstProto.dag.root = .gate 2 ∧
    (kwToCircuit negConstProto).outputs 0 = negConstProto.dag.root ∧
    (kwToCircuit negConstProto).program = negConstProgram ∧
    (kwToCircuit negConstProto).notCount = 1 :=
  ⟨by simp [negConstProto], by simp [kwToCircuit]; rfl, negConstProto_program,
    negConstProto_notCount⟩

private theorem negConstProto_zero_lt_notCount :
    0 < negConstProto.dag.program.notCount := by
  change 0 < (kwToCircuit negConstProto).notCount
  rw [negConstProto_notCount]
  exact Nat.zero_lt_one

/-- Canonical portal assignment of `circuitToKw` maps the unique negation position `0` (gate `2`)
to portal `0` in `Fin 1`, and the synthesized circuit evaluates to `negConstFn` on both input
fibers. -/
example :
    negConstProto.dag.program.notGate ⟨0, negConstProto_zero_lt_notCount⟩ = ⟨2, by decide⟩ ∧
    (negConstProto.dag.portalOf ⟨0, negConstProto_zero_lt_notCount⟩).val = 0 ∧
    (kwToCircuit negConstProto).eval Boolean.interpretation (fun _ => false) 0 = true ∧
    (kwToCircuit negConstProto).eval Boolean.interpretation (fun _ => true) 0 = false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hprog : negConstProto.dag.program = negConstProgram := negConstProto_program
    generalize negConstProto_zero_lt_notCount = h0
    revert h0
    rw [hprog]
    intro _
    rfl
  · simp [negConstProto]
  · exact (kwToCircuit_computes negConstProto (fun _ => false)).trans rfl
  · exact (kwToCircuit_computes negConstProto (fun _ => true)).trans rfl

/-- Concrete rectangle boundary check via `circuitToKw_rectA_iff`: `x = false` enters the positive
rectangle at `.gate 2` and is excluded from the positive rectangle at the `.const false` gate `0`.
-/
example :
    negConstProto.rectA (.gate 2) .pos (fun _ => false) ∧
    ¬negConstProto.rectA (.gate 0) .pos (fun _ => false) := by
  refine ⟨?_, ?_⟩
  · exact (circuitToKw_rectA_iff negConstProgram (.gate 2) negConstFn
      negConstProgram_computes (.gate 2) .pos (fun _ => false)).mpr
      ⟨rfl, negConstProgram_computes (fun _ => false)⟩
  · intro h
    have hval := ((circuitToKw_rectA_iff negConstProgram (.gate 2) negConstFn
      negConstProgram_computes (.gate 0) .pos (fun _ => false)).mp h).2
    exact Bool.noConfusion hval

/-- Target function `x 0 && !x 1` for a sparse-portal custom protocol with `t = 3` portals
(`portalOf` assigns the single negation gate at gate `0` to portal `2 : Fin 3`). -/
private def andNotFn (x : Fin 2 → Bool) : Bool :=
  x 0 && !x 1

private def sparseProgram : Program Boolean.signature 2 2 :=
  (Program.empty : Program Boolean.signature 2 0)
    |>.gate ⟨.not, ![.input 1]⟩
    |>.gate ⟨.and, ![.input 0, .gate 0]⟩

private def sparseNotDAG : UnpolDAG 2 3 2 where
  program := sparseProgram
  root := .gate 1
  portalOf :=
    ⟨fun _ => ⟨2, by decide⟩,
     fun a b _ => by
       have ha : a.val < 1 := a.isLt
       have hb : b.val < 1 := b.isLt
       exact Fin.ext (by omega)⟩

private def sparseExpectedA (w : Wire 2 2) (σ : Polarity) (x : Fin 2 → Bool) : Prop :=
  andNotFn x = true ∧
    match w, σ with
    | .input ⟨0, _⟩, .pos => x 0 = true
    | .input ⟨0, _⟩, .neg => x 0 = false
    | .input ⟨1, _⟩, .pos => x 1 = true
    | .input ⟨1, _⟩, .neg => x 1 = false
    | .gate ⟨0, _⟩, .pos => x 1 = false
    | .gate ⟨0, _⟩, .neg => x 1 = true
    | .gate ⟨1, _⟩, .pos => True
    | .gate ⟨1, _⟩, .neg => False

private def sparseExpectedB (w : Wire 2 2) (σ : Polarity) (y : Fin 2 → Bool) : Prop :=
  andNotFn y = false ∧
    match w, σ with
    | .input ⟨0, _⟩, .pos => y 0 = false
    | .input ⟨0, _⟩, .neg => y 0 = true
    | .input ⟨1, _⟩, .pos => y 1 = false
    | .input ⟨1, _⟩, .neg => y 1 = true
    | .gate ⟨0, _⟩, .pos => y 1 = true
    | .gate ⟨0, _⟩, .neg => y 1 = false
    | .gate ⟨1, _⟩, .pos => True
    | .gate ⟨1, _⟩, .neg => False

private def sparseProto : ConsistentKwProtocol 2 3 2 andNotFn where
  dag := sparseNotDAG
  rectA := sparseExpectedA
  rectB := sparseExpectedB
  rectA_sub _ _ _ h := h.1
  rectB_sub _ _ _ h := h.1
  root_cover_A x hx := ⟨hx, trivial⟩
  root_cover_B y hy := ⟨hy, trivial⟩
  input_valid i := by
    fin_cases i <;>
      exact ⟨fun _ hx => hx.2, fun _ hy => hy.2, fun _ hx => hx.2, fun _ hy => hy.2⟩
  const_valid u c hg := by
    fin_cases u <;> cases hg
  or_valid u ws hg := by
    fin_cases u <;> cases hg
  and_valid u ws hg := by
    fin_cases u
    · cases hg
    · have h0 : ws 0 = .input 0 := by
        have := congrArg (fun l : Line Boolean.signature 2 2 =>
          match l with | ⟨.and, w⟩ => w 0 | _ => .input 0) hg
        exact this.symm
      have h1 : ws 1 = .gate 0 := by
        have := congrArg (fun l : Line Boolean.signature 2 2 =>
          match l with | ⟨.and, w⟩ => w 1 | _ => .input 0) hg
        exact this.symm
      rw [h0, h1]
      refine ⟨fun x hx => ?_, fun y hy => ?_, fun x hx => False.elim hx.2,
        fun y hy => False.elim hy.2⟩
      · have h01 := Bool.and_eq_true_iff.mp hx.1
        exact ⟨⟨hx.1, h01.1⟩, ⟨hx.1, by simpa using h01.2⟩⟩
      · have h01 := Bool.and_eq_false_iff.mp hy.1
        cases h01 with
        | inl h => exact Or.inl ⟨hy.1, h⟩
        | inr h => exact Or.inr ⟨hy.1, by simpa using h⟩
  not_valid u ws hg σ := by
    fin_cases u
    · have h0 : ws 0 = .input 1 := by
        have := congrArg (fun l : Line Boolean.signature 2 2 =>
          match l with | ⟨.not, w⟩ => w 0 | _ => .input 0) hg
        exact this.symm
      rw [h0]
      cases σ <;> exact ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩
    · cases hg

/-- Sparse-portal boundary witness: exactly `1` negation gate (strictly below `t = 3`), located at
gate `0`, mapped to sparse portal label `2 : Fin 3`, and synthesized to compute `andNotFn` on both
input fibers. -/
example :
    (kwToCircuit sparseProto).notCount = 1 ∧
    (kwToCircuit sparseProto).program.notGate ⟨0, by decide⟩ = ⟨0, by decide⟩ ∧
    sparseProto.dag.portalOf ⟨0, by decide⟩ = ⟨2, by decide⟩ ∧
    (kwToCircuit sparseProto).eval Boolean.interpretation (fun i => decide (i.val = 0)) 0 = true ∧
    (kwToCircuit sparseProto).eval Boolean.interpretation (fun _ => true) 0 = false := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · exact (kwToCircuit_computes sparseProto (fun i => decide (i.val = 0))).trans rfl
  · exact (kwToCircuit_computes sparseProto (fun _ => true)).trans rfl

end CslibFrontierTests.Computability.Circuit.Boolean.KtTournament.KwProtocol
