/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.RowClock
public import CslibFrontier.Computability.WordRAM.Trace.PublicFetchActions
public import CslibFrontier.Computability.WordRAM.Trace.PublicRowInputs

/-!
# Physical buses for the shared-fetch public circuit

The chronological Boolean row witness supplies the status, PC and register words
for the generated address and instruction circuits. The connections discard the high
register bits when the physical row is wider than a RAM word.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 14,
  encoding a random access trace][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler

namespace PublicBuses

open Circuits Circuits.Boolean BinaryChoice Jobs RowAdjacency PublicWiring

/-- Read the two header columns, status and value, at the start of a row. -/
@[expose] def headerPins (r k : ℕ) : Fin (2 * k) → Fin ((r + 2) * k) :=
  Fin.castLE (Nat.mul_le_mul_right k (by omega))

/-- Read the low `w` bits of each register column, after the two header columns. -/
@[expose] def regPins (r w k : ℕ) (h : w ≤ k) : Fin (r * w) → Fin ((r + 2) * k) := fun u =>
  let pair := finProdFinEquiv.symm u
  finProdFinEquiv (pair.1.succ.succ,Fin.castLE h pair.2)

private theorem headerPins_eval {r k : ℕ} (y : Row r k) :
    packedRow y ∘ headerPins r k = header y := by
  funext u
  obtain ⟨⟨j,i⟩,rfl⟩ := finProdFinEquiv.surjective u
  have he : headerPins r k (finProdFinEquiv (j,i)) =
      finProdFinEquiv ((Fin.castLE (by omega) j : Fin (r + 2)),i) := by
    apply Fin.ext
    simp [headerPins, finProdFinEquiv_apply_val]
  simp only [Function.comp_apply, he]
  change BitString.block (packedRow y) _ i = BitString.block (header y) j i
  rw [block_packedRow]
  simp only [header, buses, BitString.block_blocksEquiv_symm]
  fin_cases j
  · simp [columnAt, word, BitString.equivFin_symm_apply]
  · simp only [Fin.mk_one, Fin.isValue, BitString.equivFin_symm_apply, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [show (Fin.castLE (by omega) (1 : Fin 2) : Fin (r + 2)) = (0 : Fin (r + 1)).succ by rfl]
    simp only [columnAt, Fin.cases_succ, Fin.cases_zero]
    simp [word]

private theorem regPins_eval {r w k : ℕ} (h : w ≤ k) (y : Row r k) :
    packedRow y ∘ regPins r w k h = PublicControl.stateBus w (candidate y) := by
  funext u
  obtain ⟨⟨j,i⟩,rfl⟩ := finProdFinEquiv.surjective u
  simp only [Function.comp_apply, regPins, Equiv.symm_apply_apply]
  change BitString.block (packedRow y) j.succ.succ (Fin.castLE h i) =
    BitString.block (PublicControl.stateBus w (candidate y)) j i
  rw [block_packedRow,PublicControl.block_stateBus]
  simp [columnAt, candidate, word, BitString.equivFin_symm_apply,
    Nat.testBit_mod_two_pow, i.isLt]

/-- Project both physical headers and low register words from the same chronological row bits. -/
@[expose] def prepare (r w k t : ℕ) (h : w ≤ k) :
    Circuit signature (t * ((r + 2) * k) + t * (w + 1)) (t * (2 * k) + t * (r * w + (w + 1))) :=
  let rows := Circuit.wiring signature (Fin.castAdd (t * (w + 1)))
  let slots := Circuit.wiring signature (Fin.natAdd (t * ((r + 2) * k)))
  let hs := ((Circuit.wiring signature (headerPins r k)).replicate t).comp rows
  let rs := ((Circuit.wiring signature (regPins r w k h)).replicate t).comp rows
  hs.append (PublicClock.join rs slots)

/-- Preparing all headers, registers and slots uses wires only. -/
theorem size_prepare (r w k t : ℕ) (h : w ≤ k) : (prepare r w k t h).size = 0 := by
  simp [prepare, PublicClock.size_join]

/-- Every physical input of the shared fetch and running datapath comes from the indicated
raw guessed predecessor and its actual public choice/claim slot. -/
theorem eval_prepare {r w k t : ℕ} (h : w ≤ k) (ys : Fin t → Row r k) (xs : Fin t → Slot w) :
    (prepare r w k t h).eval interpretation (Fin.append ((rowBits r k t).symm ys) (slotBits xs)) =
      Fin.append (BitString.blocksEquiv.symm (fun i => header (ys i)))
        (PublicControl.slotsBus (fun i => PublicControl.stateBus w (candidate (ys i))) xs) := by
  let rows := (rowBits r k t).symm ys
  have hr : Fin.append rows (slotBits xs) ∘ Fin.castAdd _ = rows := by funext i; simp
  have hs : Fin.append rows (slotBits xs) ∘ Fin.natAdd _ = slotBits xs := by funext i; simp
  dsimp only [rows] at hr hs
  simp only [prepare, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_replicate,
    Circuit.eval_wiring, hr]
  congr 1
  · apply BitString.blocksEquiv.injective
    funext j
    simp only [BitString.blocksEquiv_apply, block_blockMap, BitString.block_blocksEquiv_symm]
    simp only [Circuit.eval_wiring, block_rowBits_symm, headerPins_eval]
  · apply BitString.blocksEquiv.injective
    funext j
    simp only [BitString.blocksEquiv_apply, PublicClock.block_join, Circuit.eval_comp,
      Circuit.eval_replicate, Circuit.eval_wiring, hr, hs, block_blockMap,
      PublicControl.block_slotsBus]
    simp only [block_rowBits_symm, regPins_eval, slotBits,
      BitString.block_blocksEquiv_symm]

/-- The shared frontend now consumes ordinary packed predecessor words and raw public slots. -/
@[expose] def fromRows (addr : AddressFamily) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family)
    {r : ℕ} (w k t : ℕ) (h : w ≤ k) (p : List (Instruction .exact r)) :
    Circuit signature (t * ((r + 2) * k) + t * (w + 1))
      (t * ((4 + ((w + 1) + ((w + 1) + (w + 1)))) + (r * w + 1))) :=
  (fetchActions addr family alu w k t p).comp (prepare r w k t h)

/-- Packing the native row data adds no gates to the shared instruction frontend. -/
theorem size_fromRows (addr : AddressFamily) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w k t : ℕ) (h : w ≤ k)
    (p : List (Instruction .exact r)) :
    (fromRows addr family alu w k t h p).size = (fetchActions addr family alu w k t p).size := by
  simp [fromRows, size_prepare]

/-- Signals used by the checked public path come from the physical raw-input circuit. -/
theorem fromRows_signals (addr : AddressFamily) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r k w t : ℕ} (h : w ≤ k) (p : List (Instruction .exact r))
    (xs : Fin t → Slot w) (ys : Fin t → Row r k) (j : Fin t) :
    let bits := Fin.append ((rowBits r k t).symm ys) (slotBits xs)
    let out := (fromRows addr family alu w k t h p).eval interpretation bits
    tap (candidate (ys j)) (BitString.block out j) = actionSignals addr family alu p ys xs j := by
  dsimp only
  rw [fromRows, Circuit.eval_comp, eval_prepare]
  rfl

/-- The full action computation starts from one initial state, one guessed successor row
per clock tick, and the public slots; predecessor rows are never supplied twice. -/
@[expose] def actionClock (addr : AddressFamily) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w k t : ℕ) (h : w ≤ k)
    (p : List (Instruction .exact r)) :
    Circuit signature (((r + 2) * k + t * ((r + 2) * k)) + t * (w + 1))
      (t * ((4 + ((w + 1) + ((w + 1) + (w + 1)))) + (r * w + 1))) :=
  (fromRows addr family alu w k t h p).comp (shiftRows ((r + 2) * k) (w + 1) t)

/-- The circuit uses the correct preceding guess at every clock position. -/
theorem actionClock_signals (addr : AddressFamily) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r k w t : ℕ} (h : w ≤ k) (p : List (Instruction .exact r))
    (xs : Fin t → Slot w) (start : Row r k) (ys : Fin t → Row r k) (j : Fin t) :
    let bits := Fin.append (Fin.append (packedRow start) ((rowBits r k t).symm ys)) (slotBits xs)
    let out := (actionClock addr family alu w k t h p).eval interpretation bits
    tap (candidate (previous start ys j)) (BitString.block out j) =
      actionSignals addr family alu p (previous start ys) xs j := by
  dsimp only
  rw [actionClock, Circuit.eval_comp, eval_shiftRows, fromRows_signals]

/-- The clock's explicit bus width has room for every native register word. -/
theorem word_le_busWidth (r w pc t : ℕ) : w ≤ busWidth r w pc t := by
  unfold busWidth
  have hp : 0 < 2 ^ w := Nat.two_pow_pos w
  have hw : 2 ^ w ≤ 16 + 2 ^ (w + 1) + r + 1 + pc + t := by omega
  exact ((Nat.le_log2 (by omega)).mpr hw).trans (Nat.le_succ _)

/-- The initial status, PC and registers, encoded in the public witness's row format. -/
def initialRow {r : ℕ} (k : ℕ) (s : Registers r) : Row r k :=
  fun c => Fin.ofNat _ (c.observe (some (.next s)))

/-- Each word of `initialRow k s` is the observed word of `s`, reduced modulo `2 ^ k`. -/
theorem initialRow_val {r : ℕ} (k : ℕ) (s : Registers r) (c : Column r) :
    (initialRow k s c).val = c.observe (some (.next s)) % 2 ^ k := by
  rw [initialRow, Fin.val_ofNat]

/-- Decoding the encoded initial state at the explicit clock width restores all native words. -/
theorem read_initialRow {r : ℕ} (w t : ℕ) (s : Registers r)
    (hs : ∀ i, Fits w (s.regs i)) :
    readRow (initialRow (busWidth r w s.pc t) s) = some (.next s) := by
  let k := busWidth r w s.pc t
  have hpc : s.pc < 2 ^ k := (Nat.le_add_right_of_le (Nat.le_add_left _ _)).trans_lt
    (show 16 + 2 ^ (w + 1) + r + 1 + s.pc + t < 2 ^ k from Nat.lt_log2_self)
  have hv (c : Column r) : (initialRow k s c).val = c.observe (some (.next s)) := by
    apply Nat.mod_eq_of_lt
    cases c with
    | status => exact Nat.two_pow_pos _
    | value => exact hpc
    | reg i => exact (hs i).trans_le (Nat.pow_le_pow_right (by decide) (word_le_busWidth _ _ _ _))
  change readRow (initialRow k s) = _
  simp only [readRow, candidate, hv, Column.observe]

end PublicBuses

end Cslib.WordRAM.RegisterTrace.Compiler
