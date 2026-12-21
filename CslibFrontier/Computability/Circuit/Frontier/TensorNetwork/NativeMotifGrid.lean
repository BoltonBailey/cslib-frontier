/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartyGrid
public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Native direction and copy count from a physical motif descriptor

Read the AB and CD widths in columns one and three. The grid construction uses their maximum
to choose its number of copies, then both old widths determine the two direction coordinates.
The selector header length is shared by all eight announced supply fields.

## Main results

* `NativeMotifGrid.exec_reads` computes both directions in at most 17 steps without writing
  memory. Registers 5 and 6 retain the widths and register 1 keeps the resolution.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.NativeMotifGrid

open WordRAM SixPartyLayout

private abbrev row : Fin 13 := 0
private abbrev resolution : Fin 13 := 1
private abbrev power : Fin 13 := 2
private abbrev one : Fin 13 := 3
private abbrev address : Fin 13 := 4
private abbrev ab : Fin 13 := 5
private abbrev cd : Fin 13 := 6
private abbrev maximum : Fin 13 := 7
private abbrev span : Fin 13 := 8
/-- Number of base blocks in this motif. -/
abbrev copies : Fin 13 := 9
/-- Total selector header length. -/
abbrev header : Fin 13 := 10
/-- AB direction in the fixed base grid. -/
abbrev abDir : Fin 13 := 11
/-- CD direction in the fixed base grid. -/
abbrev cdDir : Fin 13 := 12

/-- A fixed read-only query of the two physical demand lengths. -/
def code : Code .exact 13 :=
  ram_exact[one ← #1; address ← row + one; ab ← *address; address ← #3; address ← row + address;
    cd ← *address; if ab < cd then [maximum ← cd] else [maximum ← ab];
    span ← power * resolution; copies ← maximum / span; copies ← copies + one;
    header ← copies * power; abDir ← ab / header; abDir ← abDir + one;
    cdDir ← cd / header; cdDir ← cdDir + one]

/-- Read back both original widths together with the computed copy count, selector header
and directions. These registers feed the admission test for the same motif. -/
theorem exec_reads {w p B N : ℕ} (old : Demand → ℕ) (x : Data 13)
    (base : x.regs 0 = p) (res : x.regs 1 = B) (powAt : x.regs 2 = N)
    (abAt : x.mem (p + 1) = old .ab) (cdAt : x.mem (p + 3) = old .cd)
    (posB : 0 < B) (posN : 0 < N) (addressFit : Fits w (p + 3))
    (spanFit : Fits w (N * B)) (hFit : Fits w (gridCopies old B N * N)) :
    let u := gridCopies old B N
    ∃ y, ExecWithin w code x y 17 ∧ y.mem = x.mem ∧ y.regs copies = u ∧ y.regs header = u * N ∧
      y.regs abDir = gridDirection old B N .ab ∧ y.regs cdDir = gridDirection old B N .cd ∧
      y.regs 5 = old .ab ∧ y.regs 6 = old .cd ∧ y.regs 1 = B := by
  intro u
  let M := max (old .ab) (old .cd)
  have good : N * B ≠ 0 := Nat.mul_ne_zero posN.ne' posB.ne'
  have udef : u = M / (N * B) + 1 := rfl
  have up : 0 < u := Nat.zero_lt_succ _
  have headerPos := Nat.mul_ne_zero up.ne' posN.ne'
  change Fits w (u * N) at hFit
  have copyFit : Fits w u := hFit.of_le (Nat.le_mul_of_pos_right u posN)
  have divFit := copyFit.of_le (show M / (N * B) ≤ u by omega)
  have hB := spanFit.of_le (Nat.le_mul_of_pos_left B posN)
  have cap : M < B * (u * N) := by
    simpa only [udef, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
      Nat.lt_mul_div_succ M (Nat.mul_pos posN posB)
  have fa := addressFit.of_le (show p + 1 ≤ _ by omega)
  have three := addressFit.of_le (Nat.le_add_left 3 p)
  have unit := three.of_le (by decide : 1 ≤ 3)
  have facts (e : Demand) (hw : old e ≤ M) :
      Fits w (old e / (u * N)) ∧ Fits w (old e / (u * N) + 1) := by
    have lt := (Nat.div_lt_iff_lt_mul (Nat.mul_pos up posN)).mpr (hw.trans_lt cap)
    exact ⟨hB.of_le lt.le, hB.of_le lt⟩
  have aFits := facts .ab (le_max_left _ _)
  have cFits := facts .cd (le_max_right _ _)
  by_cases lt : old .ab < old .cd
  · have eq : old .cd = M := (max_eq_right lt.le).symm
    apply WP.exists_execWithin
    wram_exec [code, base, res, powAt, abAt, cdAt, fa, three, unit, addressFit, spanFit, lt,
      eq, good, divFit, copyFit, hFit, headerPos, aFits.1, aFits.2, cFits.1, cFits.2, ← udef]
    exact ⟨rfl, rfl, rfl, rfl, congrArg (fun t => t / (u * N) + 1) eq.symm, rfl, eq.symm, res⟩
  · have eq : old .ab = M := (max_eq_left (Nat.le_of_not_gt lt)).symm
    apply WP.exists_execWithin
    wram_exec [code, base, res, powAt, abAt, cdAt, fa, three, unit, addressFit, spanFit, lt,
      eq, good, divFit, copyFit, hFit, headerPos, aFits.1, aFits.2, cFits.1, cFits.2, ← udef]
    exact ⟨rfl, rfl, rfl, congrArg (fun t => t / (u * N) + 1) eq.symm, rfl, eq.symm, rfl, res⟩

end Cslib.Circuits.Frontier.ShrinkPacking.NativeMotifGrid
