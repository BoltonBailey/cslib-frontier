/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PublicControl
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# A uniform circuit for one successor word

The current state, action packet and arithmetic output determine a successor. Each comparison
checks a status, PC/return value, or register word. Halt and fault have canonical zero
registers. The circuit takes ten equal-width words and returns one bit.

## Main definitions

* `Column` selects a status, value or register in the successor row.
* `cell` computes the expected word from the action and arithmetic inputs.
* `Family` packages the comparator circuits with their uniformity and size bounds.

## Main results

* `cell_correct` relates the selected word to the event of a control packet.
* `exists_family` constructs comparators by compiling a polynomial-time tape computation.
* `Family.check_word` characterizes acceptance when the ten inputs fit their buses.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 14,
  encoding a random access trace][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.RowAdjacency

open Circuits Circuits.Boolean BinaryChoice Jobs PublicControl
open Turing.MultiTapeTM ComputableInPolyTime

/-- Columns of a public configuration, including all registers even at a terminal tick. -/
inductive Column (r : ℕ)
  | status
  | value
  | reg (i : Fin r)
  deriving DecidableEq, Fintype

/-- Physical lane number of a column. -/
@[expose] def Column.index {r : ℕ} : Column r → ℕ
  | .status => 0
  | .value => 1
  | .reg i => i.val + 2

/-- The selected register input of an arithmetic or state row. -/
@[expose] def Column.readReg {r : ℕ} (regs : Fin r → ℕ) : Column r → ℕ
  | .reg i => regs i
  | _ => 0

/-- The canonical word in a row, including distinct flags for fault and slot rejection. -/
@[expose] def Column.observe {r : ℕ} : Column r → Option (Result r) → ℕ
  | .status, some (.next _) => 0
  | .status, some (.halt _) => 1
  | .status, some .fault => 2
  | .status, none => 3
  | .value, some (.next s) => s.pc
  | .value, some (.halt v) => v
  | .reg i, some (.next s) => s.regs i
  | _, _ => 0

/-- Compute one canonical word of the successor, from the actual action and arithmetic wires. -/
@[expose] def cell (r mode a b c lane pc old alu fault : ℕ) : ℕ :=
  let pick (lane flag value reg : ℕ) := if lane = 0 then flag else if lane = 1 then value else reg
  let next := fun pc' reg => pick lane 0 pc' reg
  let bad := pick lane 3 0 0
  if mode = 1 then
    if fault = 1 then pick lane 2 0 0 else next (pc + 1) alu
  else if mode = 2 then pick lane 2 0 0
  else if mode = 4 then pick lane 1 a 0
  else if mode = 5 then next a old
  else if mode = 6 ∨ mode = 7 then
    if a < r then next (pc + 1) (if lane = a + 2 then (if mode = 6 then c else b) else old)
    else bad
  else if mode = 3 ∨ (8 ≤ mode ∧ mode ≤ 12) then next (pc + 1) old
  else bad

/-- Each physical register update, PC increment/jump and terminal flag computes the
corresponding projection of the public packet semantics. -/
theorem cell_correct {r : ℕ} (e : Packet) (col : Column r) (s : Registers r)
    (alu : Fin r → ℕ) (fault : Bool) :
    cell r e.mode e.a e.b e.c col.index s.pc (col.readReg s.regs) (col.readReg alu) fault.toNat =
      col.observe ((e.event s (if fault then .fault else .next ⟨s.pc + 1, alu⟩)).map
        Event.next) := by
  rcases e with ⟨m, a, b, c⟩
  by_cases hm : m ≤ 12
  · interval_cases m <;> cases col <;> cases fault <;>
      simp [cell, Packet.event, Column.index, Column.readReg, Column.observe,
        apply_dite (Option.map _)]
    all_goals split <;> simp_all [Function.update_apply, Fin.ext_iff]
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 13 := ⟨m - 13, by omega⟩
    cases col <;> simp [cell, Packet.event, Column.observe, Column.index]

private def readBus (k : ℕ) (u : List Bool) (i : Fin 10) : ℕ :=
  ExactArithmetic.readReg 10 k i.val u

private def onBus (r : ℕ) (v : Fin 10 → ℕ) : Bool :=
  decide (cell r (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) = v 9)

/-- Physical Boolean output on the ten adjacent-row input buses. -/
def cellTape (r k : ℕ) (u : List Bool) : List Bool := [onBus r (readBus k u)]

private theorem run_poly :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => cellTape p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) encBits) encBits := by
  have par := fst (encProd encUnary encUnary) encBits
  have hr := unary_to_binary.comp ((fst encUnary encUnary).comp par)
  have hk := (snd encUnary encUnary).comp par
  have hu := snd (encProd encUnary encUnary) encBits
  have hread (i : Fin 10) : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool => readBus p.1.2 p.2 i)
      (encProd (encProd encUnary encUnary) encBits) encNat :=
    ExactArithmetic.readReg_poly (const 10) hk (const i.val) hu
  have hcell : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool =>
      let v := readBus p.1.2 p.2
      cell p.1.1 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
      (encProd (encProd encUnary encUnary) encBits) encNat := by
    dsimp only
    unfold cell
    dsimp only
    have hh0 := hread 0
    have hh1 := hread 1
    have hh2 := hread 2
    have hh3 := hread 3
    have hh4 := hread 4
    have hh5 := hread 5
    have hh6 := hread 6
    have hh7 := hread 7
    have hh8 := hread 8
    fun_prop
  unfold cellTape onBus
  apply bitsCons _ (const [])
  have hh9 := hread 9
  dsimp only at hcell
  fun_prop

/-- A word comparator with native polynomial-time gate-code generation. -/
structure Family where
  /-- Ten input words, one Boolean comparison output. -/
  circuitry : (r k : ℕ) → Circuit signature (10 * k) 1
  /-- Native gate-list generation. -/
  uniform : ComputableInPolyTime (fun q : ℕ × ℕ => (circuitry q.1 q.2).code)
    (encProd encUnary encUnary) encCode
  /-- One polynomial bounds the generated gates. -/
  bound : Polynomial ℕ
  /-- Gate count against the unary parameters. -/
  size_le : ∀ r k, (circuitry r k).size ≤ bound.eval (2 * r + 1 + k)
  /-- The single gate output compares the physical buses. -/
  correct : ∀ r k x, List.ofFn ((circuitry r k).eval interpretation x) = cellTape r k (List.ofFn x)

/-- Compile the physical comparison, including the PC carry and indexed register updates. -/
theorem exists_family : Nonempty Family := by
  let n := fun q : ℕ × ℕ => 10 * q.2
  have hn : ComputableInPolyTime n (encProd encUnary encUnary) encUnary := by unfold n; fun_prop
  obtain ⟨cs, P, hc, hs, ho⟩ := Complexity.CircuitValue.exists_uniformCircuitFamily_exact
    hn (const (encOut := encUnary) 1) run_poly (fun _ _ _ => rfl)
  refine ⟨⟨fun r k => cs (r, k), hc, P, ?_, ?_⟩⟩
  · intro r k
    simpa [length_encProd, encUnary_apply] using hs (r, k)
  · intro r k x
    simpa only [Complexity.evalCircuitOutputs_code] using ho (r, k) (List.ofFn x) (by simp [n])

/-- Lay out ten equal-width input buses in the order read by the circuit. -/
@[expose] def encode (k : ℕ) (v : Fin 10 → ℕ) : BitString (10 * k) :=
  BitString.blocksEquiv.symm (fun i => word k (v i))

private theorem readBus_encode (k : ℕ) (v : Fin 10 → ℕ) (i : Fin 10) (hf : Fits k (v i)) :
    readBus k (List.ofFn (encode k v)) i = v i := by
  rw [readBus, ExactArithmetic.readReg_ofFn, encode, regWords_blocksEquiv_symm_word]
  exact Nat.mod_eq_of_lt hf

/-- The fixed-width physical comparison is exact on all representable bus inputs. -/
theorem Family.check_iff (f : Family) (r k : ℕ) (v : Fin 10 → ℕ) (hv : ∀ i, Fits k (v i)) :
    (f.circuitry r k).eval interpretation (encode k v) 0 = true ↔
      cell r (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) = v 9 := by
  have h := f.correct r k (encode k v)
  simp only [cellTape, onBus, readBus_encode k v _ (hv _)] at h
  have hbit := congrArg List.head? h
  simpa [List.ofFn_succ] using congrArg (fun x => x = some true) hbit |> Iff.of_eq

/-- Inputs for one word of a guessed successor row. The data lanes select the same
register of the current and arithmetic register buses. -/
@[expose] def input {r : ℕ} (e : Packet) (s : Registers r) (alu : Fin r → ℕ) (fault : Bool)
    (c : Column r) (guess : ℕ) : Fin 10 → ℕ :=
  ![e.mode, e.a, e.b, e.c, c.index, s.pc, c.readReg s.regs, c.readReg alu, fault.toNat, guess]

/-- The compare gate accepts exactly the matching word of the packet's successor. -/
theorem Family.check_word (f : Family) {r : ℕ} (k : ℕ) (e : Packet) (s : Registers r)
    (alu : Fin r → ℕ) (fault : Bool) (c : Column r) (guess : ℕ)
    (hfit : ∀ i, Fits k (input e s alu fault c guess i)) :
    (f.circuitry r k).eval interpretation (encode k (input e s alu fault c guess)) 0 = true ↔
      c.observe ((e.event s (if fault then .fault else .next ⟨s.pc + 1, alu⟩)).map Event.next) =
        guess := by
  rw [f.check_iff r k _ hfit]
  simpa [input] using congrArg (fun x => x = guess) (cell_correct e c s alu fault) |> Iff.of_eq

end Cslib.WordRAM.RegisterTrace.Compiler.RowAdjacency

end
