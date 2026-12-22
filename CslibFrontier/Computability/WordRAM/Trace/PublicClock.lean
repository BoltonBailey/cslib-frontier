/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.OutputBuses
public import CslibFrontier.Computability.WordRAM.Trace.PublicBuses
public import CslibFrontier.Computability.WordRAM.Trace.RowBank

/-!
# A shared instruction clock for the guessed state constraints

One chronological witness supplies the guessed PC, statuses and registers. One shared
instruction lookup supplies every action bus. Terminal selection and adjacency compare the
result against each successor column across the whole clock.
The theorem `sum_circuitry` counts the compiled job paths with one accepted
Boolean row witness for each choice of the input slots.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 14,
  encoding a random access trace][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PublicClock

open Circuits Circuits.Boolean BinaryChoice Jobs RowAdjacency PublicWiring PublicBuses OutputBuses

/-- Wire a clock-sized stream of actions to every comparison on the primary witness. -/
@[expose] def bindActions (sel : SelectFamily) (cmp : RowAdjacency.Family) (r w k t : ℕ)
    (run : Circuit signature (clockWidth (rowWidth r k) (w + 1) t) (t * actionWidth r w)) :
    Circuit signature (clockWidth (rowWidth r k) (w + 1) t) (t * ((r + 2) * 1)) :=
  ((comparisonBank sel cmp r w k).replicate t).comp (join run (rowAux (rowWidth r k) (w + 1) t))

/-- Shared instruction lookup, action dispatch, terminal selection and state checks. -/
@[expose] def circuitry (addr : AddressFamily) (sel : SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family) {r : ℕ}
    (w k t : ℕ) (h : w ≤ k) (p : List (Instruction .exact r)) :
    Circuit signature (clockWidth (rowWidth r k) (w + 1) t) (t * ((r + 2) * 1)) :=
  bindActions sel cmp r w k t (actionClock addr family alu w k t h p)

/-- With one guessed witness and one shared program lookup, every output wire is the
exact comparison required for the semantic predecessor action and guessed successor. -/
theorem block_circuitry (addr : AddressFamily) (sel : SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family) {r w pc t : ℕ}
    (p : List (Instruction .exact r)) (start : Row r (busWidth r w pc t))
    (ys : Fin t → Row r (busWidth r w pc t)) (xs : Fin t → Slot w) (j : Fin t)
    (i : Fin (r + 2)) :
    let k := busWidth r w pc t
    let bits := Fin.append (Fin.append (packedRow start) ((rowBits r k t).symm ys)) (slotBits xs)
    let clk := circuitry addr sel cmp family alu w k t (word_le_busWidth _ _ _ _) p
    let z := clockSignals family alu w p (readRow (previous start ys j)) (xs j)
    let c := columnAt i
    BitString.block (BitString.block (clk.eval interpretation bits) j) i =
      (cmp.circuitry r k).eval interpretation
        (encode k (input z.action z.current z.arithmetic z.fault c (ys j c).val)) := by
  intro k bits clk z c
  let run := actionClock addr family alu w k t (word_le_busWidth _ _ _ _) p
  let pred := previous start ys j
  let out := BitString.block (run.eval interpretation bits) j
  have h : (pred .status).val = 0 → tap (candidate pred) out =
      signals family alu w p (candidate pred) (xs j) := fun h =>
    (actionClock_signals addr family alu (word_le_busWidth _ _ _ _) p xs start ys j).trans
      (actionSignals_running addr family alu p _ xs j h)
  simp only [clk, circuitry, bindActions, Circuit.eval_comp, Circuit.eval_replicate, block_blockMap,
    block_join, bits, block_rowAux]
  exact comparisonBank_correct sel cmp family alu p out pred (ys j) (xs j) i
    (Fits.mono (xs j).2.isLt (word_le_busWidth _ _ _ _)) h

/-- The recursive checks use precisely the preceding guessed row at each tick. -/
theorem checksPath_previous_iff {r k w : ℕ} (cmp : RowAdjacency.Family)
    (step : Option (Result r) → Slot w → Signals r) (t : ℕ) (xs : Fin t → Slot w)
    (start : Row r k) (ys : Fin t → Row r k) :
    ChecksPath cmp step t xs (readRow start) ys ↔
      ∀ j, Checks cmp k (step (readRow (previous start ys j)) (xs j)) (ys j) := by
  induction t generalizing start with
  | zero => simp [ChecksPath]
  | succ t ih =>
    rw [ChecksPath, Fin.forall_fin_succ, ih]
    simp only [previous_tail, Fin.tail]
    rfl

/-- All physical wires of the shared public clock agree with the chronological path predicate. -/
theorem all_circuitry_iff (addr : AddressFamily) (sel : SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family) {r w pc t : ℕ}
    (p : List (Instruction .exact r)) (start : Row r (busWidth r w pc t))
    (ys : Fin t → Row r (busWidth r w pc t)) (xs : Fin t → Slot w) :
    let k := busWidth r w pc t
    let bits := Fin.append (Fin.append (packedRow start) ((rowBits r k t).symm ys)) (slotBits xs)
    let clk := circuitry addr sel cmp family alu w k t (word_le_busWidth _ _ _ _) p
    (∀ j i, BitString.block (BitString.block (clk.eval interpretation bits) j) i 0 = true) ↔
      BankAccepts cmp (clockSignals family alu w p) t xs (readRow start) ys := by
  dsimp only
  rw [bankAccepts_iff, checksPath_previous_iff]
  simp only [block_circuitry, Checks]
  refine forall_congr' fun j => ?_
  constructor
  · intro h c
    obtain ⟨i, rfl⟩ := columnAt_surjective c
    exact h i
  · exact fun h i => h (columnAt i)

/-- Acceptance of the actual shared lookup, opcode, terminal and adjacency gate outputs,
with one raw Boolean row witness and one input slot per tick. -/
@[expose] def Accepts (addr : AddressFamily) (sel : SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family) {r : ℕ}
    (w : ℕ) (p : List (Instruction .exact r)) (t : ℕ) (s : Registers r)
    (xs : Fin t → Slot w) (y : BitString (t * rowWidth r (busWidth r w s.pc t))) : Prop :=
  let k := busWidth r w s.pc t
  let bits := Fin.append (Fin.append (packedRow (initialRow k s)) y) (slotBits xs)
  let clk := circuitry addr sel cmp family alu w k t (word_le_busWidth _ _ _ _) p
  ∀ j i, BitString.block (BitString.block (clk.eval interpretation bits) j) i 0 = true

/-- Given fitting initial registers, the accepted bit string is exactly the encoding of
the trajectory of the shared control and arithmetic signals. -/
theorem accepts_iff (addr : AddressFamily) (sel : SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family) {r : ℕ}
    (w : ℕ) (p : List (Instruction .exact r)) (t : ℕ) (s : Registers r)
    (xs : Fin t → Slot w) (hs : ∀ i, Fits w (s.regs i))
    (y : BitString (t * rowWidth r (busWidth r w s.pc t))) :
    let k := busWidth r w s.pc t
    Accepts addr sel cmp family alu w p t s xs y ↔
      rowBits r k t y = fun j =>
        (trajectory (clockSignals family alu w p) t xs (some (.next s)) j).row k := by
  intro k
  have h := all_circuitry_iff addr sel cmp family alu (pc := s.pc) p
    (initialRow k s) (rowBits r k t y) xs
  dsimp only at h
  rw [read_initialRow w t s hs, (rowBits r k t).symm_apply_apply y, bankAccepts_iff,
    RowAdjacency.checksPath_iff _ _ _ _ _ _ (clock_fits family alu w p t s xs hs)] at h
  exact h

/-- Summing the compiled verifier over every slot and every accepted witness
counts each native path with its terminal state and chronological commands. -/
theorem sum_circuitry {M : Type*} [AddCommMonoid M] (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w : ℕ) (p : List (Instruction .exact r))
    (hp : ∀ pc : ℕ, let f := fields p[pc]?
      Fits w f.first ∧ Fits w f.second ∧ Fits w f.third)
    (t : ℕ) (s : Registers r) (m : ℕ → ℕ) (hs : (s.attach m).data.Bounded w)
    (weight : JobPath r → M) :
    (∑ xs : Fin t → Slot w, ∑ y : BitString (t * rowWidth r (busWidth r w s.pc t)),
      @ite M (Accepts addr sel cmp family alu w p t s xs y) (Classical.propDecidable _)
        ((PublicControl.verifyCompiled family alu w p t xs s m).elim 0 weight) 0) =
      ((OracleComp.interpret (spec := unifSpec) answers
        (nativeJobs w p t (.running (s.attach m)))).map (fun o => o.elim 0 weight)).sum := by
  classical
  rw [← PublicControl.sum_verifyCompiled family alu w p hp t s m hs weight]
  refine Finset.sum_congr rfl fun xs _ => ?_
  let k := busWidth r w s.pc t
  let canonical := fun j => (trajectory (clockSignals family alu w p) t xs
    (some (.next s)) j).row k
  have unique (y : BitString (t * rowWidth r k)) :
      Accepts addr sel cmp family alu w p t s xs y ↔ y = (rowBits r k t).symm canonical :=
    (accepts_iff addr sel cmp family alu w p t s xs hs.1 y).trans
      (rowBits r k t).eq_symm_apply.symm
  simp [unique]

end Cslib.WordRAM.RegisterTrace.Compiler.PublicClock
