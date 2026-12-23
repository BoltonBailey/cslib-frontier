/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalNormalize
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalRead
import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalHeader
import CslibFrontier.Computability.WordRAM.CopyBankArgs
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.FinCases

/-!
# Replay a physical successor column from caller registers

## Main definitions

* `check` installs the nine live inputs and reads the tenth from the outgoing port.
* `verdict` identifies the comparison bit in the combined register file.

## Main results

* `physical_exec` identifies the bit with the circuit verdict on the actual column,
  preserving every caller register and the entire port image.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Normalize.Caller

open Layers Clock RowAdjacency Circuits Circuits.Boolean

private abbrev wordEnd : Fin 31 := 0

private def locate {s : ℕ} (row endOffset : Fin s) : Code .exact (s + 31) :=
  .op (.exactBin .add (Fin.natAdd s wordEnd) (Fin.castAdd 31 row) (Fin.castAdd 31 endOffset))

/-- Compute the physical endpoint, install the live buses and replay the claimed column. -/
def check {s : ℕ} (source : Fin 9 → Fin s) (row endOffset : Fin s) : Code .exact (s + 31) :=
  .seq (locate row endOffset) <|
    .seq (copyBank (Fin.castAdd 31 ∘ source) (Fin.natAdd s ∘ dst) (Fin.natAdd s wordEnd))
      (replay.rename (Fin.natAdd s))

/-- The column verdict in the enlarged register file. -/
abbrev verdict (s : ℕ) : Fin (s + 31) := Fin.natAdd s Normalize.verdict

private theorem locate_exec {m s r k atWord : ℕ} (row endOffset : Fin s)
    (x : Data s) (hEnd : x.regs row + x.regs endOffset = atWord + k)
    (address : Fits m (atWord + k)) :
    ExecWithin m (locate row endOffset) (x.banks (initial r k 0 (fun _ => 0) x.mem).regs)
      (x.banks (initial r k atWord (fun _ => 0) x.mem).regs) 1 := by
  let a := x.banks (initial r k 0 (fun _ => 0) x.mem).regs
  have run : ExecWithin m (locate row endOffset) a
      (a.set (Fin.natAdd s wordEnd) (atWord + k)) 1 := by
    wram_exec [locate, a, Data.banks, Fin.addCases_left, hEnd, address]
  have eq : a.set (Fin.natAdd s wordEnd) (atWord + k) =
      x.banks (initial r k atWord (fun _ => 0) x.mem).regs := by
    refine Data.ext (funext <| Fin.addCases (fun i => ?_) (fun i => ?_)) rfl
    · simp only [a, Data.set_regs, Function.update_of_ne (Fin.castAdd_ne_natAdd i wordEnd),
        Data.banks, Fin.addCases_left]
    · simp only [a, Data.set_regs, Function.update_apply, (Fin.natAdd_injective 31 s).eq_iff,
        Data.banks, Fin.addCases_right]
      fin_cases i <;> rfl
  exact eq ▸ run

private theorem column_read {h low r k w base : ℕ}
    (column : Column r) (v : Position h) (o : Offset low) (fixedAt pre ticks : ℕ)
    (mem : ℕ → ℕ) (out : Bool → Clock.Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    let atWord := L.current o.val + column.index * k
    let tick := terminalTick v out o
    (∀ b a, mem (P.outBase b + SlotDirection.ordinal a) = (out b a).toNat) →
    BitString.equivFin k (PackedFieldScan.bits mem atWord k) = rowPart tick column := by
  intro L P atWord tick ho
  have image : PackedFieldScan.bits mem (L.current o.val) ((r + 2) * k) =
      tick ∘ Fin.castAdd (EventOutput.outputWidth w) ∘ Fin.castAdd (w + 1) := by
    funext j
    let b : Fin L.stride := Fin.castAdd (memoryWidth h low w)
      (Fin.castAdd (EventOutput.outputWidth w) (Fin.castAdd (w + 1) j))
    have hr := current_read (base := base) v fixedAt pre ticks mem out ho o b
    have read {n : ℕ} {a : Bool} (h : n = a.toNat) : decide (n = 1) = a := by
      cases a <;> simp [h]
    exact read hr
  let j : Fin (r + 2) := match column with
    | .status => 0
    | .value => (0 : Fin (r + 1)).succ
    | .reg i => i.succ.succ
  have hj : column.index = j.val := by cases column <;> rfl
  unfold atWord
  rw [hj, Header.block_read mem tick image j]
  cases column <;> rfl

/-- The register caller supplies actual runtime words. Comparison leaves the caller register
bank and physical memory intact. -/
theorem physical_exec {h low r k w base m s : ℕ} (cmp : RowAdjacency.Family) (z : Signals r)
    (column : Column r) (v : Position h) (o : Offset low) (fixedAt pre ticks : ℕ) (x : Data s)
    (source : Fin 9 → Fin s) (row endOffset : Fin s) (out : Bool → Clock.Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    let atWord := L.current o.val + column.index * k
    let tick := terminalTick v out o
    Fits m (2 ^ k) → Fits m (atWord + k) →
    (∀ b a, x.mem (P.outBase b + SlotDirection.ordinal a) = (out b a).toNat) →
    (∀ i, x.regs (source i) = buses z column i) →
    x.regs row + x.regs endOffset = atWord + k →
    ∃ y, ExecWithin m (check source row endOffset)
        (x.banks (initial r k 0 (fun _ => 0) x.mem).regs) y (11 * k + 47) ∧
      y.mem = x.mem ∧ y.comap (Fin.castAdd 31) = x ∧ y.regs (verdict s) ≤ 1 ∧
      (y.regs (verdict s) = 1 ↔ (cmp.circuitry r k).eval interpretation
        (encode k (RowAdjacency.input z.action z.current z.arithmetic z.fault column
          (rowPart tick column).val)) 0 = true) := by
  intro L P atWord tick hk address ho hSource hEnd
  have depth : 0 < h + low := by have := v.1.isLt; omega
  have wide : Fits m 3 := by
    have span : 3 ≤ L.stride := by
      change 3 ≤ tickWidth r k w + memoryWidth h low w
      unfold tickWidth memoryWidth Memory.fields
      omega
    have pos := Nat.mul_pos (Nat.mul_pos depth depth) (Nat.two_pow_pos low)
    have end_le : 3 ≤ L.terminal :=
      (span.trans (Nat.le_mul_of_pos_left L.stride pos)).trans
        (Nat.le_add_left _ (P.outBase false))
    exact address.of_le (by unfold atWord Layout.current; omega)
  let args := initial r k atWord (buses z column) x.mem
  have load : ExecWithin m (B := .exact)
      (copyBank (Fin.castAdd 31 ∘ source) (Fin.natAdd s ∘ dst) (Fin.natAdd s wordEnd))
      (x.banks (initial r k atWord (fun _ => 0) x.mem).regs) (x.banks args.regs) 10 := by
    refine copyBank_exec_banks wordEnd x _ _ (fun i => ?_) (fun j hj => ?_)
    · rw [hSource]
      fin_cases i <;> rfl
    · fin_cases j <;> first | rfl | exact (show False by revert hj; decide).elim
  obtain ⟨u, hu, hm, hb, hv⟩ := exec_column cmp z column atWord x.mem hk wide address
  rw [column_read (base := base) column v o fixedAt pre ticks x.mem out ho] at hv
  let y := u.extend (Fin.natAdd s) (x.banks args.regs)
  have run := ExecWithin.banks_right x args.regs (b := replay) (v := u)
    (w := m) (T := 11 * k + 36) hu
  have result : y.regs (verdict s) = u.regs Normalize.verdict :=
    Data.extend_regs_of_eq (Fin.natAdd_injective 31 s) u _ _ _ rfl
  have locateRun := locate_exec (r := r) row endOffset x hEnd address
  refine ⟨y, (locateRun.seq (load.seq run)).mono (by omega), hm,
    Data.ext (funext fun i => ?_) hm, result ▸ hb, result ▸ hv⟩
  rw [Data.comap_regs, Data.extend_regs_of_forall_ne u _ _
    (fun j => (Fin.castAdd_ne_natAdd i j).symm)]
  simp only [Data.banks, Fin.addCases_left]

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Normalize.Caller
