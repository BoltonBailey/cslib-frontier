/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalSelector
public import CslibFrontier.Computability.WordRAM.RegisterBanks
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.FinCases

/-!
# Calculate field pointers for two adjacent sorted memory rows

## Main definitions

* `initial` supplies the selector geometry and the public field widths.
* `code` advances addresses to the exclusive ends of the packed fields.
* `output` orders these pointers and the presence bit for the memory check.

## Main results

* `exec` verifies all seven arguments in one read-only call, including the
  global initial row where the preceding fields will be ignored.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.SortedMemoryLocate

private abbrev geo : Fin 13 → Fin 21 := Fin.castAdd 8
private abbrev flag : Fin 21 := geo Chronological.active
private abbrev tagEnd : Fin 21 := geo Chronological.current
private abbrev oldAddr : Fin 21 := geo Chronological.previous
private abbrev tagSpan : Fin 21 := 13
private abbrev addrSpan : Fin 21 := 14
private abbrev addrWidth : Fin 21 := 15
private abbrev wordWidth : Fin 21 := 16
private abbrev addrEnd : Fin 21 := 17
private abbrev valueEnd : Fin 21 := 18
private abbrev startEnd : Fin 21 := 19
private abbrev oldValue : Fin 21 := 20

/-- Tag, address, observed value, initial value, preceding address and value, then presence. -/
@[expose] def output : Fin 7 → Fin 21 := ![11, 17, 18, 19, 12, 20, 10]

private def addresses : Code .exact 21 :=
  ram_exact[tagEnd ← tagEnd + tagSpan; addrEnd ← tagEnd + addrWidth;
    valueEnd ← addrEnd + wordWidth; startEnd ← valueEnd + wordWidth;
    oldAddr ← oldAddr + addrSpan; oldValue ← oldAddr + wordWidth]

private def presence : Code .exact 21 :=
  .branch (.eq (geo 1) (geo 8))
    (.branch (.eq (geo 0) (geo 8)) (.op (.const flag 0)) (.op (.const flag 1)))
    (.op (.const flag 1))

/-- Run the row selector and reuse its outputs for two pointers and the presence bit. -/
def code : Code .exact 21 :=
  .seq (Chronological.code.rename geo) (.seq addresses presence)

/-- Append the public offsets, widths and four scratch registers to the selector. -/
@[expose] def initial (L : Chronological.Layout) (o skip a w : ℕ) (mem : ℕ → ℕ) : Data 21 :=
  (Chronological.initial L o mem).banks ![skip + 1, skip + 1 + a, a, w, 0, 0, 0, 0]

/-- The outputs are the exclusive ends consumed by six packed scans, followed by
the global predecessor bit. The sorted layout starts at global row zero. -/
theorem exec {m o skip a w : ℕ} (L : Chronological.Layout) (mem : ℕ → ℕ)
    (active : L.first ≤ L.origin + o ∧ L.origin + o < L.stop)
    (hAbs : Fits m (L.origin + o))
    (curRoom : Fits m (L.current o + skip + 1 + a + w + w))
    (prevRoom : Fits m (L.previous o + skip + 1 + a + w)) :
    let cur := L.current o + skip
    let prev := L.previous o + skip
    ∃ y, ExecWithin m code (initial L o skip a w mem) y 25 ∧ y.mem = mem ∧
      ∀ i, y.regs (output i) =
        ![cur + 1, cur + 1 + a, cur + 1 + a + w, cur + 1 + a + w + w,
          prev + 1 + a, prev + 1 + a + w, (decide (0 < L.origin ∨ 0 < o)).toNat] i := by
  intro cur prev
  have hOne : Fits m 1 := by fits
  obtain ⟨z, hz, hm, _, ha, hs⟩ := Chronological.exec_from (L := L) (o := o)
    (Chronological.initial L o mem) (fun _ _ => rfl) hAbs (fun _ _ => ⟨by fits, hOne⟩)
  obtain ⟨hc, hp⟩ := hs (ha.mpr active)
  let x := z.banks ![skip + 1, skip + 1 + a, a, w, 0, 0, 0, 0]
  have hGeo (i : Fin 13) : x.regs (geo i) = z.regs i := by
    simp only [x, Data.banks, geo, Fin.addCases_left]
  have hOff : z.regs 0 = o := (hz.regs_eq (Chronological.preserves_inputs 0 (by decide))).trans rfl
  have hOrigin : z.regs 1 = L.origin :=
    (hz.regs_eq (Chronological.preserves_inputs 1 (by decide))).trans rfl
  have hZero : z.regs 8 = 0 :=
    (hz.regs_eq (Chronological.preserves_inputs 8 (by decide))).trans rfl
  have run : ExecWithin m (Chronological.code.rename geo) (initial L o skip a w mem) x 14 :=
    hz.banks_left _
  refine WP.exists_execWithin (WP.seq (WP.of_execWithin run ?_))
  wram_exec [addresses, presence, hGeo, tagEnd, oldAddr, hc, hp, hOff, hOrigin, hZero,
    show x.regs tagSpan = skip + 1 from rfl, show x.regs addrSpan = skip + 1 + a from rfl,
    show x.regs addrWidth = a from rfl, show x.regs wordWidth = w from rfl, hOne, fits_zero m]
  all_goals
    refine ⟨hm, fun i => ?_⟩
    fin_cases i <;> wram_simp [output, Matrix.cons_val] <;>
      simp_all [cur, prev, Nat.pos_iff_ne_zero, Nat.add_assoc]

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.SortedMemoryLocate
