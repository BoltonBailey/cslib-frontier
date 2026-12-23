/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalSuccessor
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.FinCases

/-!
# Normalize the live words of a successor comparison

## Main definitions

* `buses` extracts nine raw inputs from the predecessor and the datapath.
* `initial` adds one modulus register to the existing reader and comparator.
* `replay` reduces each input in its own register before reading the proposed word.

## Main results

* `exec_column` compares against the word at the supplied memory address and
  retains the original memory. The input buses themselves need no width bounds.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Normalize

open RowAdjacency Circuits Circuits.Boolean

private abbrev modulus : Fin 31 := Fin.last 30
/-- Register shared by a live input bus and its reduced value. -/
abbrev dst (i : Fin 9) : Fin 31 :=
  Fin.castAdd 1 (Fin.natAdd 8 (Fin.castAdd 12 (Fin.castAdd 1 i)))

private def reduce (i : Fin 9) : Code .exact 31 := .op (.exactBin .mod (dst i) (dst i) modulus)

/-- Normalize the nine supplied words before fetching the tenth from the terminal row. -/
private def code : Code .exact 31 :=
  .seq (reduce 0) <| .seq (reduce 1) <| .seq (reduce 2) <| .seq (reduce 3) <|
    .seq (reduce 4) <| .seq (reduce 5) <| .seq (reduce 6) <| .seq (reduce 7) (reduce 8)

/-- Put the live buses directly into the comparator and the modulus into one extra register. -/
@[expose] def initial (r k atWord : ℕ) (raw : Fin 9 → ℕ) (mem : ℕ → ℕ) : Data 31 :=
  (Successor.FromRow.initial r k atWord (Fin.snoc raw 0) mem).banks (fun _ : Fin 1 => 2 ^ k)

/-- The exact low-bit inputs, with zero in the slot reserved for the claimed word. -/
private def normalized (k : ℕ) (raw : Fin 9 → ℕ) : Fin 10 → ℕ :=
  Fin.snoc (fun i => raw i % 2 ^ k) 0

/-- The runtime normalization installs the comparator's exact register view.
All physical row and payload cells are preserved. -/
private theorem exec {m k : ℕ} (r atWord : ℕ) (raw : Fin 9 → ℕ) (mem : ℕ → ℕ)
    (wide : Fits m (2 ^ k)) :
    ∃ y, ExecWithin m code (initial r k atWord raw mem) y 9 ∧ y.mem = mem ∧
      y.comap (Fin.castAdd 1) =
        Successor.FromRow.initial r k atWord (normalized k raw) mem := by
  have hSrc (i : Fin 9) : (initial r k atWord raw mem).regs (dst i) = raw i := by
    simp only [initial, Data.banks, Fin.addCases_left, dst, Successor.FromRow.initial,
      Fin.addCases_right, Successor.initial]
    exact Fin.snoc_castSucc _ _ _
  have hTop : (initial r k atWord raw mem).regs modulus = 2 ^ k := rfl
  have hp := Nat.two_pow_pos k
  have hFits (i : Fin 9) : Fits m (raw i % 2 ^ k) := (Nat.mod_lt _ hp).trans wide
  apply WP.exists_execWithin
  wram_exec [code, reduce, hSrc, hTop, hp, hFits]
  refine ⟨rfl, Data.ext (funext fun j => ?_) rfl⟩
  fin_cases j <;> rfl

/-- The unnormalized buses of one successor column. The claimed column is left unread here. -/
@[expose] def buses {r : ℕ} (z : Signals r) (c : Column r) : Fin 9 → ℕ :=
  fun i => RowAdjacency.input z.action z.current z.arithmetic z.fault c 0 (Fin.castAdd 1 i)

private theorem normalized_buses {r : ℕ} (k : ℕ) (z : Signals r) (c : Column r) :
    normalized k (buses z c) =
      fun i => RowAdjacency.input z.action z.current z.arithmetic z.fault c 0 i % 2 ^ k := by
  funext i
  induction i using Fin.lastCases with
  | last => simp only [normalized, Fin.snoc_last]; rfl
  | cast j => exact Fin.snoc_castSucc _ _ _

/-- Normalize the live words and check the actual terminal column with the resulting inputs. -/
def replay : Code .exact 31 :=
  .seq code (Successor.FromRow.code.rename (Fin.castAdd 1))

/-- The result of replaying one column. -/
abbrev verdict : Fin 31 := Fin.castAdd 1 Successor.FromRow.verdict

/-- Normalize nine live buses in place and fetch the proposed tenth bus from memory.
The final bit is the Boolean circuit verdict on the same column. -/
theorem exec_column {m r k : ℕ} (f : RowAdjacency.Family) (z : Signals r) (column : Column r)
    (atWord : ℕ) (mem : ℕ → ℕ) (hk : Fits m (2 ^ k))
    (wide : Fits m 3) (address : Fits m (atWord + k)) :
    let claim := BitString.equivFin k (PackedFieldScan.bits mem atWord k)
    ∃ y, ExecWithin m replay (initial r k atWord (buses z column) mem) y (11 * k + 36) ∧
      y.mem = mem ∧ y.regs verdict ≤ 1 ∧ (y.regs verdict = 1 ↔
        (f.circuitry r k).eval interpretation
          (encode k (RowAdjacency.input z.action z.current z.arithmetic z.fault column
            claim.val)) 0 = true) := by
  intro claim
  obtain ⟨a, ha, _, haView⟩ := exec r atWord (buses z column) mem hk
  have h := Successor.FromRow.exec f z column atWord mem hk wide address
  dsimp only at h
  rw [normalized_buses] at haView
  obtain ⟨y, run, ⟨hm, hb, hv⟩, _⟩ :=
    ExecWithin.rename_post (Fin.castAdd_injective 30 1) (haView.symm ▸ h)
  exact ⟨y, (ha.seq run).mono (by omega), hm, hb, hv⟩

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Normalize
