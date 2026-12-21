/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.RowClock
public import CslibFrontier.Computability.WordRAM.Trace.PublicWiring
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Selector wiring for chronological comparisons

Normalize the running inputs and the terminal padding before invoking the comparison bank.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PublicWiring

open Circuits Circuits.Boolean BinaryChoice Jobs RowAdjacency
open Turing.MultiTapeTM ComputableInPolyTime

/-- Physical running, terminal and rejected inputs before selecting the action. -/
@[expose] def selectorInputs {r k w : ℕ} (y : Row r k) (slot : Slot w) (run : Signals r)
    (c : Column r) (g : ℕ) : Fin 13 → ℕ :=
  Fin.append (input run.action (candidate y) run.arithmetic run.fault c g)
    ![(y .status).val, slot.2.val, slot.1.toNat]

private theorem terminal_input {r : ℕ} (m a : ℕ) (c : Column r) (g : ℕ) (i : Fin 10) :
    input ⟨m, a, 0, 0⟩ ⟨0, fun _ => 0⟩ (fun _ => 0) false c g i =
      (if i = 0 then m else if i = 1 then a else if i = 4 then c.index
       else if i = 9 then g else 0) := by
  fin_cases i <;> cases c <;> simp [input, Column.readReg]

/-- The generated selector recovers exactly the comparison inputs of the native path.
The running circuit's outputs can be arbitrary on inactive slots. -/
theorem normalize_clock {r k w : ℕ} (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Instruction .exact r)) (y : Row r k) (x : Slot w) (ar : Signals r)
    (hr : (y .status).val = 0 → ar = signals family alu w p (candidate y) x)
    (c : Column r) (g : ℕ) :
    let z := clockSignals family alu w p (readRow y) x
    normalize (selectorInputs y x ar c g) =
      input z.action z.current z.arithmetic z.fault c g := by
  dsimp only
  let v := selectorInputs y x ar c g
  have hs : v 10 = (y .status).val := rfl
  have hq : v 11 = x.2.val := rfl
  have hb : v 12 = x.1.toNat := rfl
  have hp : v 5 = (y .value).val := rfl
  have hl : v 4 = c.index := rfl
  have hg : v 9 = g := rfl
  change normalize v = _
  have hslot : x.2 = 0 ∧ x.1 = false ↔ x = (false, 0) :=
    ⟨fun h => Prod.ext h.2 h.1, fun h => h ▸ ⟨rfl, rfl⟩⟩
  funext i
  by_cases hzero : (y .status).val = 0
  · have hcur : readRow y = some (.next (candidate y)) := by simp [readRow, hzero, candidate]
    simp only [normalize, hs, hzero, ite_true, hcur, clockSignals]
    rw [show v (Fin.castLE (by decide) i) =
      input ar.action (candidate y) ar.arithmetic ar.fault c g i from Fin.append_left _ _ _]
    rw [hr hzero, signals_current]
  · rcases hv : (y .status).val with _ | n
    · contradiction
    cases n with
    | zero =>
      by_cases hx : x = (false, 0) <;>
        simp [normalize, hs, hq, hb, hp, hl, hg, hv, hslot, hx, readRow, clockSignals,
          terminal_input]
    | succ n =>
      cases n with
      | zero =>
        by_cases hx : x = (false, 0) <;>
          simp [normalize, hs, hq, hb, hl, hg, hv, hslot, hx, readRow, clockSignals,
            terminal_input]
      | succ n =>
        by_cases hx : x = (false, 0) <;>
          simp [normalize, hs, hq, hb, hl, hg, hv, hslot, hx, readRow, clockSignals,
            terminal_input]

/-- Select the correct ten-word action and then test the actual successor word. -/
@[expose] def comparison (sel : SelectFamily) (cmp : RowAdjacency.Family) (r k : ℕ) :
    Circuit signature (13 * k) 1 :=
  (cmp.circuitry r k).comp (sel.circuitry (0, k))

/-- Native gate-code generation for terminal selection and the downstream comparator. -/
theorem comparison_uniform (sel : SelectFamily) (cmp : RowAdjacency.Family) :
    ComputableInPolyTime (fun p : ℕ × ℕ => (comparison sel cmp p.1 p.2).code)
      (encProd encUnary encUnary) encCode := by
  have hk := snd encUnary encUnary
  have hsel : ComputableInPolyTime (fun p : ℕ × ℕ => (sel.circuitry (0, p.2)).code)
      (encProd encUnary encUnary) encCode := sel.uniform.comp ((const (encOut := encNat) 0).prod hk)
  exact Circuit.computableInPolyTime_code_comp (unary_to_binary.comp (unary_mul' (const 13) hk))
    cmp.uniform hsel

end Cslib.WordRAM.RegisterTrace.Compiler.PublicWiring
