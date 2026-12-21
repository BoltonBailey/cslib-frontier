/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.RowAdjacency

/-!
# Checking a physical successor row

Tap the action and arithmetic outputs of the compiled step. Under the word bounds for the
comparator, its column tests accept exactly the canonical row of the decoded successor.
Induction then identifies the unique sequence passing the physical comparisons.

## Main results

* `signals_successor` relates the tapped outputs to the compiled event.
* `checks_iff` identifies a single accepted row and `checksPath_iff` the whole path.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.RowAdjacency

open Circuits Circuits.Boolean BinaryChoice Jobs PublicControl

/-- The exact inputs selected from the two physical datapath outputs and the running row. -/
structure Signals (r : ℕ) where
  /-- Action and its operand wires. -/
  action : Packet
  /-- Input PC and registers. -/
  current : Registers r
  /-- Arithmetic register output words. -/
  arithmetic : Fin r → ℕ
  /-- Arithmetic fault bit. -/
  fault : Bool

/-- The decoded successor determined by these signals. -/
@[expose] def Signals.successor {r : ℕ} (z : Signals r) : Option (Result r) :=
  (z.action.event z.current (if z.fault then .fault else
    .next ⟨z.current.pc + 1, z.arithmetic⟩)).map Event.next

/-- Read the exact physical partition of the combined packet and arithmetic output wires. -/
@[expose] def tap {r w : ℕ} (s : Registers r)
    (out : BitString ((4 + ((w + 1) + ((w + 1) + (w + 1)))) + (r * w + 1))) : Signals r :=
  let e := unpack w (List.ofFn (fun i => out (Fin.castAdd _ i)))
  let ar := fun i => out (Fin.natAdd _ i)
  ⟨e, s, regWords (Fin.init ar), ar (Fin.last (r * w))⟩

/-- Tap the physical combined instruction circuit at the current state and public slot. -/
@[expose] def signals (family : PublicControl.Family) (alu : ExactArithmetic.Family) {r : ℕ}
    (w : ℕ) (p : List (Instruction .exact r)) (s : Registers r) (x : Slot w) : Signals r :=
  let row := encodeInputs (decoded w (fields p[s.pc]?)) (stateBus w s) x.1
    ((BitString.equivFin w).symm x.2)
  tap s ((joint family alu r w).eval interpretation row)

/-- The signal tap pairs the supplied state with the circuit outputs. -/
@[simp]
theorem signals_current (family : PublicControl.Family) (alu : ExactArithmetic.Family) {r : ℕ}
    (w : ℕ) (p : List (Instruction .exact r)) (s : Registers r) (x : Slot w) :
    (signals family alu w p s x).current = s := rfl

/-- The tapped packet and arithmetic outputs recover the complete compiled tick event. -/
private theorem signals_event (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w : ℕ) (p : List (Instruction .exact r)) (s : Registers r) (x : Slot w) :
    let z := signals family alu w p s x
    z.action.event z.current (if z.fault then .fault else
      .next ⟨z.current.pc + 1, z.arithmetic⟩) = compiledEvent family alu w p s x := by
  have hw (ar : BitString (r * w + 1)) :
      forget (writeOutcome ar s.pc (fun _ => x.2.val)) =
        (if ar (Fin.last (r * w)) then .fault else
          .next ⟨s.pc + 1, regWords (Fin.init ar)⟩) := by
    unfold writeOutcome
    split <;> rfl
  simp only [signals, tap, compiledEvent, outputEvent, hw]
  rfl


/-- The decoded successor of the tapped signals is the successor of the compiled event. -/
theorem signals_successor (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w : ℕ) (p : List (Instruction .exact r)) (s : Registers r) (x : Slot w) :
    (signals family alu w p s x).successor = (compiledEvent family alu w p s x).map Event.next :=
  congrArg (Option.map Event.next) (signals_event family alu w p s x)

/-- Check a guessed state one column at a time using the action and arithmetic wires. -/
@[expose] def Checks (f : Family) {r : ℕ} (k : ℕ) (z : Signals r)
    (y : Column r → Fin (2 ^ k)) : Prop :=
  ∀ c, (f.circuitry r k).eval interpretation
    (encode k (input z.action z.current z.arithmetic z.fault c (y c).val)) 0 = true

/-- Tapped control, index, PC and data lanes, and the required successor values, fit the bus.
The final comparison input is itself a word of the same width. -/
@[expose] def Signals.FitsBus {r : ℕ} (z : Signals r) (k : ℕ) : Prop :=
  (∀ c i, Fits k (input z.action z.current z.arithmetic z.fault c 0 i)) ∧
    ∀ c : Column r, Fits k (c.observe z.successor)

/-- A canonical encoding of the computed successor at the chosen width. -/
def Signals.row {r : ℕ} (z : Signals r) (k : ℕ) : Column r → Fin (2 ^ k) :=
  fun c => Fin.ofNat _ (c.observe z.successor)

/-- The physical constraints accept exactly one claimed row. This includes all untouched
registers and all zero padding on faults, halts and rejected choices. -/
theorem checks_iff (f : Family) {r : ℕ} (k : ℕ) (z : Signals r) (h : z.FitsBus k)
    (y : Column r → Fin (2 ^ k)) :
    Checks f k z y ↔ y = z.row k := by
  have hword (c : Column r) :
      (f.circuitry r k).eval interpretation
        (encode k (input z.action z.current z.arithmetic z.fault c (y c).val)) 0 = true ↔
      c.observe z.successor = (y c).val :=
    f.check_word k _ _ _ _ _ _ fun i => by
      by_cases h9 : i = 9
      · subst h9; exact (y c).isLt
      · have h0 : input z.action z.current z.arithmetic z.fault c (y c).val i =
            input z.action z.current z.arithmetic z.fault c 0 i := by
          fin_cases i <;> simp_all [input]
        exact h0 ▸ h.1 c i
  exact ⟨fun hg => funext fun c => Fin.ext <| by
      simpa [Signals.row, Nat.mod_eq_of_lt (h.2 c)] using ((hword c).mp (hg c)).symm,
    fun hy c => (hword c).mpr <| by simp [hy, Signals.row, Nat.mod_eq_of_lt (h.2 c)]⟩

/-- Interpret the PC and register lanes of a guessed row as running inputs to the datapath. -/
@[expose] def candidate {r k : ℕ} (y : Column r → Fin (2 ^ k)) : Registers r :=
  ⟨(y .value).val, fun i => (y (.reg i)).val⟩

/-- Interpret guessed words as the predecessor of the following physical comparison. -/
@[expose] def readRow {r k : ℕ}
    (y : Column r → Fin (2 ^ k)) : Option (Result r) :=
  match (y .status).val with
  | 0 => some (.next (candidate y))
  | 1 => some (.halt (y .value).val)
  | 2 => some .fault
  | _ => none

/-- Reading the canonical physical successor row recovers the successor decoded from its signals. -/
theorem read_computed {r k : ℕ} (z : Signals r)
    (h : ∀ c : Column r, Fits k (c.observe z.successor)) :
    readRow (z.row k) = z.successor := by
  have hv (c : Column r) : (z.row k c).val = c.observe z.successor := by
    simp [Signals.row, Nat.mod_eq_of_lt (h c)]
  unfold readRow candidate
  simp only [hv]
  cases z.successor with
  | none => rfl
  | some u => cases u <;> rfl

/-- Actual signals along a path, computed from the preceding semantic successor. -/
@[expose] def trajectory {r w : ℕ} (step : Option (Result r) → Slot w → Signals r) :
    (t : ℕ) → (Fin t → Slot w) → Option (Result r) → Fin t → Signals r
  | 0, _, _ => Fin.elim0
  | t + 1, xs, start =>
    let z := step start (xs 0)
    Fin.cons z (trajectory step t (Fin.tail xs) z.successor)

/-- Check each tick using the *guessed* preceding row as input to the next transition. -/
@[expose] def ChecksPath (f : Family) {r k w : ℕ} (step : Option (Result r) → Slot w → Signals r) :
    (t : ℕ) → (Fin t → Slot w) → Option (Result r) → (Fin t → Column r → Fin (2 ^ k)) → Prop
  | 0, _, _, _ => True
  | t + 1, xs, start, ys =>
    Checks f k (step start (xs 0)) (ys 0) ∧
      ChecksPath f step t (Fin.tail xs) (readRow (ys 0)) (Fin.tail ys)

/-- A clock-length sequence of physical comparisons leaves exactly the computed row
sequence. Equality is checked on every column of every guessed predecessor. -/
theorem checksPath_iff (f : Family) {r k w : ℕ} (step : Option (Result r) → Slot w → Signals r)
    (t : ℕ) (xs : Fin t → Slot w) (start : Option (Result r))
    (ys : Fin t → Column r → Fin (2 ^ k))
    (hf : ∀ j, (trajectory step t xs start j).FitsBus k) :
    ChecksPath f step t xs start ys ↔ ys = fun j => (trajectory step t xs start j).row k := by
  induction t generalizing start with
  | zero => exact ⟨fun _ => Subsingleton.elim _ _, fun _ => trivial⟩
  | succ t ih =>
    let z := step start (xs 0)
    have ht (j : Fin t) : (trajectory step t (Fin.tail xs) z.successor j).FitsBus k := by
      simpa only [trajectory, Fin.cons_succ] using hf j.succ
    refine ⟨fun ⟨hfirst, hrest⟩ => ?_, fun hy => ?_⟩
    · have he := (checks_iff f k z (hf 0) (ys 0)).mp hfirst
      rw [he, read_computed z (hf 0).2] at hrest
      have htail := (ih (Fin.tail xs) z.successor (Fin.tail ys) ht).mp hrest
      exact funext <| Fin.cases he fun i => by
        simpa only [trajectory, Fin.cons_succ, Fin.tail, z] using congrFun htail i
    · subst hy
      refine ⟨(checks_iff f k z (hf 0) _).mpr rfl, ?_⟩
      change ChecksPath f step t (Fin.tail xs) (readRow (z.row k)) _
      rw [read_computed z (hf 0).2]
      exact (ih (Fin.tail xs) z.successor _ ht).mpr (funext fun i => rfl)

end Cslib.WordRAM.RegisterTrace.Compiler.RowAdjacency

end
