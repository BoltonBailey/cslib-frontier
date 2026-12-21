/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryBundleWidths
public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Native widths and offsets of balanced shrinking pieces

Sum the widths of the original thick wires once by following their arc
ordinals. For each paired motif, the cached total gives the AB offset and
width. A second pair of memory reads gives the CD ordinal and width.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeWidths

open WordRAM ShrinkVertexStep Finset Cslib.ForMathlib.Fin

private abbrev listBase : Fin 16 := 0
private abbrev widths : Fin 16 := 1
private abbrev heavy : Fin 16 := 2
private abbrev index : Fin 16 := 3
private abbrev cursor : Fin 16 := 4
/-- Total width of the heavy prefix. -/
abbrev mass : Fin 16 := 5
private abbrev ptr : Fin 16 := 6
/-- Original ordinal of the selected CD wire. -/
abbrev ordinal : Fin 16 := 7
/-- Width of the selected CD wire. -/
abbrev cdWidth : Fin 16 := 8
private abbrev one : Fin 16 := 9
private abbrev count : Fin 16 := 10
private abbrev quota : Fin 16 := 11
private abbrev remain : Fin 16 := 12
/-- Starting bit of the selected balanced AB field. -/
abbrev offset : Fin 16 := 13
/-- Width of the selected balanced AB field. -/
abbrev abWidth : Fin 16 := 14

private def setup : Code .exact 16 := ram_exact[cursor ← #0; mass ← #0; one ← #1]
private def visit : Code .exact 16 :=
  ram_exact[ptr ← listBase + cursor; ordinal ← *ptr; ptr ← widths + ordinal;
    cdWidth ← *ptr; mass ← mass + cdWidth; cursor ← cursor + one]

/-- The heavy prefix is traversed once for the entire bundle. -/
def sumCode : Code .exact 16 := .seq setup (.loop (.lt cursor heavy) visit)

/-- Compute one balanced pair from an already accumulated heavy width. -/
def piece : Code .exact 16 :=
  ram_exact[count ← #3; count ← count * heavy; quota ← mass / count; remain ← mass % count;
    offset ← index * quota;
    if index < remain then [offset ← offset + index; abWidth ← quota + one]
      else [offset ← offset + remain; abWidth ← quota];
    ptr ← heavy + index; ptr ← listBase + ptr; ordinal ← *ptr; ptr ← widths + ordinal;
    cdWidth ← *ptr]

/-- The prefix sum leaves the list arguments and the caller's destination intact. -/
theorem sum_preserves (h : Fin 16) (lo : h.val < 4 ∨ h = 15) : sumCode.Preserves h :=
  Code.preserves_of_preservesAllPred (P := fun r => r.val < 4 ∨ r = 15) (by decide) h lo

/-- The single-piece query also preserves the cursor, accumulated mass and unit. -/
theorem piece_preserves (h : Fin 16) (lo : h.val < 6 ∨ h = 9 ∨ h = 15) : piece.Preserves h :=
  Code.preserves_of_preservesAllPred (P := fun r => r.val < 6 ∨ r = 9 ∨ r = 15) (by decide) h lo

/-- The accumulator equals the actual width of the concatenated thick wires. -/
theorem sum_exec {w list wb q arcs : ℕ} (x : Data 16)
    (ls : x.regs 0 = list) (ws : x.regs 1 = wb) (nr : x.regs 2 = q)
    (rows : ∀ i < q, x.mem (list + i) < arcs)
    (tableFit : Fits w (list + q)) (widthFit : Fits w (wb + arcs))
    (sumFit : Fits w (heavyWidth x.mem wb list q)) (oneFit : Fits w 1) :
    ∃ y, ExecWithin w sumCode x y (8 * q + 5) ∧ y.mem = x.mem ∧ y.regs 9 = 1 ∧
      y.regs mass = heavyWidth x.mem wb list q := by
  let val := widthAt x.mem wb list
  let acc (k : ℕ) := ∑ i ∈ range k, val i
  have eqSum : acc q = heavyWidth x.mem wb list q :=
    (Fin.sum_univ_eq_sum_range val q).symm
  have bound (k : ℕ) (le : k ≤ q) : Fits w (acc k) := by
    rw [← eqSum] at sumFit
    exact sumFit.of_le (Finset.sum_le_sum_of_subset_of_nonneg (range_mono le)
      (fun _ _ _ => Nat.zero_le _))
  let inv (k : ℕ) (v : Data 16) := v.regs listBase = list ∧ v.regs widths = wb ∧ v.regs heavy = q ∧
    v.regs one = 1 ∧ v.mem = x.mem ∧ v.regs mass = acc k
  have first : ∃ a, ExecWithin w setup x a 3 ∧ inv 0 a ∧ a.regs cursor = 0 := by
    wram_exec [setup, oneFit]
    refine ⟨⟨ls, ws, nr, rfl, rfl, ?_⟩, rfl⟩
    change 0 = acc 0
    simp [acc]
  obtain ⟨a, init, start, zero⟩ := first
  have advance (v : Data 16) (valid : inv (v.regs cursor) v) (hi : v.regs cursor < q) :
      ∃ y, ExecWithin w visit v y 6 ∧ inv (v.regs cursor + 1) y ∧
        y.regs cursor = v.regs cursor + 1 := by
    obtain ⟨rl, rwid, rq, ro, mem, old⟩ := valid
    let i := v.regs cursor
    have hr := rows i hi
    have addr := tableFit.of_le (Nat.add_le_add_left hi.le list)
    have raw := widthFit.of_le (hr.le.trans (Nat.le_add_left _ _))
    have atw := widthFit.of_le (Nat.add_le_add_left hr.le wb)
    have inc := tableFit.of_le (hi.trans_le (Nat.le_add_left _ _))
    have eq : acc i + val i = acc (i + 1) := (sum_range_succ val i).symm
    have next := bound (i + 1) hi
    have fresh : Fits w (acc i + val i) := eq.symm ▸ next
    wram_exec [visit, rl, rwid, ro, mem, old, addr, raw, atw, inc, next, fresh, eq, val, widthAt, i]
    all_goals first | exact fresh | exact ⟨⟨rl, rwid, rq, ro, mem, eq⟩, rfl⟩
  obtain ⟨y, loop, ⟨_, _, _, ro, mem, countAt⟩, _⟩ := ExecWithin.loop_count
    (index := cursor) (limit := heavy) (N := q) (x := a) inv (fun _ h => h.2.2.1)
    advance (by omega) (by rwa [zero])
  exact ⟨y, (init.seq loop).mono (by rw [zero, Nat.sub_zero]; omega), mem, ro,
    countAt.trans eqSum⟩

/-- The scalar query reads a CD record and calculates its balanced AB interval,
including the case of a zero-width piece. -/
theorem piece_exec {w list wb q arcs total : ℕ} (i : Fin (3 * q)) (x : Data 16)
    (ls : x.regs 0 = list) (ws : x.regs 1 = wb) (nr : x.regs 2 = q)
    (idx : x.regs 3 = i.val) (mt : x.regs mass = total) (ro : x.regs 9 = 1)
    (row : x.mem (list + (q + i.val)) < arcs)
    (room : Fits w (list + 4 * q)) (space : Fits w (wb + arcs)) (ft : Fits w total) :
    ∃ y, ExecWithin w piece x y 14 ∧ y.mem = x.mem ∧
      y.regs offset = (∑ t : Fin i.val, balancedBlockSize total (3 * q)
        ⟨t.val, t.isLt.trans i.isLt⟩) ∧
      y.regs abWidth = balancedBlockSize total (3 * q) i ∧
      y.regs ordinal = x.mem (list + (q + i.val)) ∧
      y.regs cdWidth = widthAt x.mem wb list (q + i.val) := by
  let parts := 3 * q
  let a := total / parts
  let r := total % parts
  have hi : i.val < parts := i.isLt
  have three : Fits w 3 := room.of_le (by dsimp [parts] at hi; omega)
  have pos : 0 < parts := Nat.zero_lt_of_lt hi
  have sum : parts * a + r = total := Nat.div_add_mod total parts
  have qa := ft.of_le (Nat.div_le_self total parts)
  have rem := ft.of_le (Nat.mod_le total parts)
  have mult := Nat.mul_le_mul_right a hi.le
  have fm := ft.of_le (show i.val * a ≤ total by omega)
  have raw := space.of_le (row.le.trans (Nat.le_add_left _ _))
  have addr := space.of_le (Nat.add_le_add_left row.le wb)
  have inTable (k : ℕ) (hk : k ≤ list + 4 * q) : Fits w k := room.of_le hk
  have inTotal (k : ℕ) (hk : k ≤ total) : Fits w k := ft.of_le hk
  have quotaLe := Nat.le_mul_of_pos_left a pos
  simp only [balancedBlockSize, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, Finset.sum_boole, Nat.cast_id, Fin.card_filter_val_lt]
  by_cases lt : i.val < r <;>
    wram_exec [piece, ls, ws, nr, idx, mt, ro, three, qa, rem, raw, addr, widthAt, fm,
      inTable, inTotal, lt, a, r, parts]
  · refine ⟨rfl, ?_, ?_, rfl, rfl⟩
    · change i.val * a + i.val = i.val * a + min i.val r
      rw [min_eq_left lt.le]
    · change a + 1 = a + if i.val < r then 1 else 0
      rw [ite_eq_left lt]
  · refine ⟨rfl, ?_, ?_, rfl, rfl⟩
    · change i.val * a + r = i.val * a + min i.val r
      rw [min_eq_right (Nat.le_of_not_gt lt)]
    · change a = a + if i.val < r then 1 else 0
      rw [ite_eq_right lt, Nat.add_zero]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeWidths
