/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalOffsetSweep
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalColumnInput
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.BankUpdates
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Cslib.Foundations.Data.Fin.Tuple

/-!
# Native traversal of every successor column

## Main definitions

* `retarget` describes the four writes that select a column.
* `code` runs a supplied column program on every word of the row.

## Main results

* `exec` charges the index preparation and reset for each column and identifies the verdict.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.AllColumns

open RowAdjacency

variable {s : ℕ}

private abbrev columnBank : Fin s → Fin (6 + s) := Fin.natAdd 6
private abbrev head : Fin 6 → Fin (6 + s) := Fin.castAdd s
private abbrev lane : Fin (6 + s) := head 0
private abbrev wordWidth : Fin (6 + s) := head 1
private abbrev arity : Fin (6 + s) := head 2
private abbrev one : Fin (6 + s) := head 3
private abbrev two : Fin (6 + s) := head 4
private abbrev selected : Fin (6 + s) := head 5
variable (arg : Fin 4 → Fin s)

private abbrev dst (i : Fin 4) : Fin (6 + s) := columnBank (arg i)

private def select (s : ℕ) : Code .exact (6 + s) :=
  .branch (.lt lane two) (.op (.copy selected arity))
    (.op (.exactBin .sub selected lane two))

private def place : Code .exact (6 + s) :=
  .seq (.op (.copy (dst arg 0) lane)) <|
    .seq (.op (.exactBin .add (dst arg 1) lane one)) <|
    .seq (.op (.exactBin .mul (dst arg 1) (dst arg 1) wordWidth)) <|
    .seq (.op (.copy (dst arg 2) selected)) (.op (.copy (dst arg 3) selected))

private def prepare : Code .exact (6 + s) := .seq (select s) (place arg)

private def seed (r k : ℕ) (x : Data s) : Data (6 + s) :=
  (⟨![0, k, r, 1, 2, 0], x.mem⟩ : Data 6).banks x.regs

/-- Set the physical word number, end offset and both reader indices. -/
@[expose] def retarget {r : ℕ} (k : ℕ) (x : Data s) (c : Column r) : Data s :=
  let j := ColumnInput.FromRow.registerIndex c
  (((x.set (arg 0) c.index).set (arg 1) ((c.index + 1) * k)).set (arg 2) j).set (arg 3) j

private theorem column_index {r : ℕ} (i : Fin (r + 2)) : (columnAt i).index = i.val := by
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun _ => ?_) j) i <;> rfl

private theorem register_index {r : ℕ} (i : Fin (r + 2)) :
    ColumnInput.FromRow.registerIndex (columnAt i) = if i.val < 2 then r else i.val - 2 := by
  refine Fin.cases rfl (fun j => Fin.cases rfl (fun j => ?_) j) i
  simp [columnAt, ColumnInput.FromRow.registerIndex]

private theorem prepare_exec {m r k : ℕ} (input : Data s) (i : Fin (r + 2))
    (indices : Fits m (r + 2)) (room : Fits m ((r + 2) * k)) :
    ∃ y, ExecWithin m (prepare arg) ((seed r k input).set lane i.val) y 8 ∧
      y.comap columnBank = retarget arg k input (columnAt i) := by
  let x := seed r k input
  let a := x.set lane i.val
  let j := ColumnInput.FromRow.registerIndex (columnAt i)
  let b := a.set selected j
  have hArg : a.regs lane = i.val := Data.set_regs_self _ _ _
  have ar (t : Fin 6) (ht : t ≠ 0) : a.regs (head t) = ![0, k, r, 1, 2, 0] t := by
    rw [show a = x.set lane i.val from rfl, Data.set_regs,
      Function.update_of_ne ((Fin.castAdd_injective 6 s).ne ht)]
    simp only [x, seed, Data.banks, Fin.addCases_left]
  have hK : a.regs wordWidth = k := ar 1 (by decide)
  have hArity : a.regs arity = r := ar 2 (by decide)
  have hOne : a.regs one = 1 := ar 3 (by decide)
  have hTwo : a.regs two = 2 := ar 4 (by decide)
  have hSelect : ExecWithin m (select s) a b 3 := by
    have hej : j = if i.val < 2 then r else i.val - 2 := register_index i
    have hFit : Fits m (i.val - 2) := indices.of_le (by have := i.isLt; omega)
    apply WP.execWithin
    wram_exec [select, hArg, hTwo, hArity, hFit] <;> simp only [b, hej, hc, ↓reduceIte]
  let y := ((((b.set (dst arg 0) i.val).set (dst arg 1) ((i.val + 1) * k)).set
    (dst arg 2) j).set (dst arg 3) j)
  have hPlace : ExecWithin m (place arg) b y 5 := by
    apply WP.execWithin
    wram_exec [place, show b.regs lane = i.val by wram_simp [b, hArg],
      show b.regs wordWidth = k by wram_simp [b, hK],
      show b.regs one = 1 by wram_simp [b, hOne],
      show b.regs selected = j from Data.set_regs_self _ _ _,
      indices.of_le i.isLt, room.of_le (Nat.mul_le_mul_right k i.isLt)]
    wram_simp [y, Data.set, Function.update_idem]
  have inj : (columnBank (s := s)).Injective := Fin.natAdd_injective _ _
  have hView : b.comap columnBank = input := by
    dsimp only [b, a]
    rw [Data.comap_set_of_forall_ne _ _ _ (fun t => (Fin.castAdd_ne_natAdd 5 t).symm),
      Data.comap_set_of_forall_ne _ _ _ (fun t => (Fin.castAdd_ne_natAdd 0 t).symm)]
    exact Data.ext (funext fun _ => by simp only [x, seed, Data.banks, Data.comap_regs,
      Fin.addCases_right]) rfl
  refine ⟨y, hSelect.seq hPlace, ?_⟩
  dsimp only [y, dst]
  simp only [Data.comap_set inj, hView, retarget, column_index, j]

/-- Run the supplied check once per physical word of the configuration row. -/
def code (check : Code .exact s) (result : Fin s) : Code .exact (4 + (6 + s) + (6 + s)) :=
  OffsetSweep.code (.seq (prepare arg) (check.rename columnBank)) lane (columnBank result)

/-- The sweep resets the input before visiting each word. -/
def initial (r k : ℕ) (input : Data s) (scratch : Data (6 + s)) : Data (4 + (6 + s) + (6 + s)) :=
  OffsetSweep.initial (r + 2) (seed r k input) scratch

/-- Pairing this sweep with the event pass preserves their shared input memory. -/
theorem initial_mem (r k : ℕ) (input : Data s) (scratch : Data (6 + s)) :
    (initial r k input scratch).mem = input.mem := by
  change (seed r k input).mem = input.mem
  rfl

/-- Location of a live register in the saved copy of the column input. -/
abbrev saved (i : Fin s) : Fin (4 + (6 + s) + (6 + s)) :=
  Fin.castAdd (6 + s) (Fin.natAdd 4 (Fin.natAdd 6 i))

/-- The saved register contains the input value before the sweep. -/
theorem initial_saved (r k : ℕ) (x : Data s) (scratch : Data (6 + s)) (i : Fin s) :
    (initial r k x scratch).regs (saved i) = x.regs i := by
  simp only [initial, OffsetSweep.initial, seed, saved, Data.banks,
    Fin.addCases_left, Fin.addCases_right]

/-- A change of offset in the input is a single write in the saved bank. -/
theorem initial_set (r k : ℕ) (x : Data s) (scratch : Data (6 + s)) (i : Fin s) (v : ℕ) :
    (initial r k x scratch).set (saved i) v = initial r k (x.set i v) scratch := by
  simp only [initial, OffsetSweep.initial, seed, saved, Data.banks_set_left,
    Data.banks_set_right]
  rfl

/-- Run a preparation step directly in the saved input before copying any column. -/
def inSaved (c : Code .exact s) : Code .exact (4 + (6 + s) + (6 + s)) :=
  ((c.rename (Fin.natAdd 6)).rename (Fin.natAdd 4)).rename (Fin.castAdd (6 + s))

/-- A read-only computation in the saved bank leaves the loop controls intact. -/
theorem inSaved_exec {m T r k : ℕ} {c : Code .exact s} {x y : Data s}
    (scratch : Data (6 + s)) (run : ExecWithin m c x y T) (mem : y.mem = x.mem) :
    ExecWithin m (inSaved c) (initial r k x scratch) (initial r k y scratch) T := by
  have h : ExecWithin m (c.rename (Fin.natAdd 6)) (seed r k x) (seed r k y) T := by
    unfold seed
    rw [mem]
    exact run.banks_right_of_mem_eq _ rfl mem
  have hm : (seed r k y).mem = (seed r k x).mem := mem
  unfold inSaved initial OffsetSweep.initial
  rw [hm]
  exact (h.banks_right_of_mem_eq
    (⟨![0, r + 2, 1, 1], (seed r k x).mem⟩ : Data 4) rfl hm).banks_left scratch.regs

/-- The outer verdict is the conjunction over status, value and all register columns. -/
theorem exec {m r k T : ℕ} (check : Code .exact s) (result : Fin s)
    (input : Data s) (scratch : Data (6 + s)) (accept : Column r → Prop)
    (indices : Fits m (r + 2)) (room : Fits m ((r + 2) * k))
    (run : ∀ c, ∃ z, ExecWithin m check (retarget arg k input c) z T ∧ z.mem = input.mem ∧
      z.regs result ≤ 1 ∧ (z.regs result = 1 ↔ accept c)) :
    ∃ y, ExecWithin m (code arg check result) (initial r k input scratch) y
        ((r + 2) * (8 + T + (6 + s) + 6) + 2) ∧ y.mem = input.mem ∧
      y.regs (OffsetSweep.verdict (6 + s)) ≤ 1 ∧
      (y.regs (OffsetSweep.verdict (6 + s)) = 1 ↔ ∀ c, accept c) := by
  let good (i : ℕ) := ∀ hi : i < r + 2, accept (columnAt ⟨i, hi⟩)
  have all : (∀ i < r + 2, good i) ↔ ∀ c, accept c := by
    refine ⟨fun h c => ?_, fun h _ _ _ => h _⟩
    obtain ⟨i, rfl⟩ := columnAt_surjective c
    exact h i i.isLt i.isLt
  rw [← all]
  apply OffsetSweep.exec (.seq (prepare arg) (check.rename columnBank)) lane (columnBank result)
    good (seed r k input) scratch indices
  intro i hi
  let j : Fin (r + 2) := ⟨i, hi⟩
  obtain ⟨b, hb, hView⟩ := prepare_exec arg input j indices room
  obtain ⟨d, hd, hdm, hdb, hdv⟩ := run (columnAt j)
  have inj : (columnBank (s := s)).Injective := Fin.natAdd_injective _ _
  have read := Data.extend_regs_of_eq inj d b result _ rfl
  exact ⟨d.extend columnBank b, hb.seq ((hView.symm ▸ hd).rename inj), hdm,
    read ▸ hdb, (read ▸ hdv).trans ⟨fun h _ => h, fun h => h hi⟩⟩

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.AllColumns
