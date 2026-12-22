/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryForbiddenRows
public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeForbiddenRow
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeStepLabels
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.CountingLoop

/-!
# Computing all tag offsets of a selected shrinking summand

A single base-order loop fills the scratch row, selects the least free tag and
stores it at the current vertex. Both the offset array and scratch may start
with arbitrary contents. The time per vertex depends only on the level degree.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ForbiddenRows.NativeOffsets

open BitString (zmodEquivFin)
open WordRAM

private abbrev inputs : Fin 16 → Fin 23 := Fin.castAdd 7
private abbrev cursor : Fin 23 := inputs 0
private abbrev scratch : Fin 23 := inputs 13
private abbrev count : Fin 23 := inputs 14
private abbrev bank : Fin 10 → Fin 23 := ![16, 17, 18, 19, 20, 21, 22, cursor, inputs 5, inputs 15]
private abbrev searchBase : Fin 23 := bank 0

private theorem inputs_inj : Function.Injective inputs := Fin.castAdd_injective _ _

private def visit (j : ℕ) : Code .exact 23 :=
  let d := 2 ^ j
  let len := length d
  .seq ((NativeRow.fill j len).rename inputs) (.seq (.op (.copy searchBase scratch))
    ((NativeFreeLabel.store (2 ^ tagBits d) len).rename bank))

/-- The fixed-degree offset program runs until the base cursor reaches the supplied count. -/
def code (j : ℕ) : Code .exact 23 := .loop (.lt cursor count) (visit j)

/-- Registers for a loop starting at vertex zero. -/
@[expose] def initial (T : Arrays) (n j base : ℕ) (mem : ℕ → ℕ) : Data 23 :=
  ⟨![0, 2 ^ j, T.targets, T.inverse, T.shifts, T.offsets, 2 * 2 ^ j + 1 + j,
    2 ^ tagBits (2 ^ j), 0, 0, 0, 0, 0, base, n, 1, 0, 0, 0, 0, 0, 0, 0], mem⟩

/-- Instruction allowance per loop body, including storage of the new offset. -/
@[expose] def visitTime (j : ℕ) : ℕ :=
  let d := 2 ^ j
  33 * length d + (6 * length d + 4) * 2 ^ tagBits d + 8

private def Config (T : Arrays) (n j base : ℕ) (x : Data 23) : Prop :=
  ∀ i : Fin 16, 0 < i.val → (i.val < 8 ∨ 13 ≤ i.val) →
    x.regs (inputs i) = (initial T n j base x.mem).regs (inputs i)

variable {n j r out w base : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B) {T : Arrays}

private theorem visit_exec (lanes : Fits w (2 ^ shrinkBits j r))
    (parent : NativeRow.Before T n j base)
    (room : Fits w (base + length (2 ^ j))) (x : Data 23) (cfg : Config T n j base x)
    (v : Fin n) (idx : x.regs cursor = v.val) (graph : Graph A T x.mem)
    (earlier : ∀ u : Fin n, u < v → x.mem (T.offsets + u.val) =
      (zmodEquivFin _ (step.geometry.offset u)).val) :
    ∃ y, ExecWithin w (visit j) x y (visitTime j) ∧ Config T n j base y ∧
      y.regs cursor = v.val + 1 ∧
      y.mem (T.offsets + v.val) = (zmodEquivFin _ (step.geometry.offset v)).val ∧
      ∀ z, z ≠ T.offsets + v.val → (z < base ∨ base + length (2 ^ j) ≤ z) →
        y.mem z = x.mem z := by
  let len := length (2 ^ j)
  have arg (i : Fin 16) (pos : 0 < i.val := by decide)
      (bounded : i.val < 8 ∨ 13 ≤ i.val := by decide) := cfg i pos bounded
  have ready : NativeEntry.Ready T j v.val (x.comap inputs) :=
    ⟨idx, arg 1, arg 2, arg 3, arg 4, arg 5, arg 6, arg 7⟩
  obtain ⟨a, rows, ⟨stored, outside⟩, _⟩ := ExecWithin.rename_post inputs_inj
    (NativeRow.fill_exec lanes parent v (x.comap inputs) ready (arg 13) graph
      (fun u hu => (earlier u hu) ▸ (zmodEquivFin _ (step.geometry.offset u)).isLt) len le_rfl room)
  have kept (i : Fin 16) (h : i.val < 8 ∨ 13 ≤ i.val) : a.regs (inputs i) = x.regs (inputs i) :=
    rows.regs_eq (Code.preserves_rename inputs_inj (NativeRow.preserves j len i h))
  let b := a.set searchBase (a.regs scratch)
  have prep : ExecWithin (B := .exact) w (.op (.copy searchBase scratch)) a b 1 := ExecWithin.copy
  let z := b.comap bank
  have address : (z.comap (Fin.castAdd 3)).regs 0 = base :=
    (kept 13 (.inr le_rfl)).trans (arg 13)
  have start := room.of_le (Nat.le_add_right _ _)
  have space : NativeEntry.Space T n j r w := ⟨start.of_le parent.targets,
    start.of_le parent.inverse, start.of_le parent.shifts, start.of_le parent.offsets, lanes⟩
  have prior (i : Fin 16) (h : i.val < 8 ∨ 13 ≤ i.val := by decide) :
      b.regs (inputs i) = x.regs (inputs i) := by
    have ne : inputs i ≠ searchBase := by decide +revert
    exact (Function.update_of_ne ne _ _).trans (kept i h)
  have visit := step.nativeOffsetVisit_exec v (z.comap (Fin.castAdd 3)) address room space.tags
    graph earlier (fun h => stored h h.isLt)
  have save := NativeFreeLabel.store_of_exec z ((prior 0).trans idx)
    ((prior 5).trans (arg 5)) ((prior 15).trans (arg 15))
    (space.offsets.of_le (Nat.add_le_add_left v.isLt.le _))
    (space.offsets.of_le (v.isLt.trans_le (Nat.le_add_left n T.offsets) : v.val < _)) visit
  have inj : Function.Injective bank := by decide
  obtain ⟨y, run, ⟨inc, off, unit, hm⟩, frame⟩ := ExecWithin.rename_post inj save
  change y.mem = Function.update a.mem (T.offsets + v.val)
    (zmodEquivFin _ (step.geometry.offset v)).val at hm
  refine ⟨y, (rows.seq (prep.seq run)).mono (by dsimp [visitTime, len]; omega),
    ?_, inc, ?_, ?_⟩
  · intro i pos h
    by_cases hi : i = 5
    · subst i
      exact off
    by_cases ho : i = 15
    · subst i
      exact unit
    have disjoint : ∀ q, bank q ≠ inputs i := by decide +revert
    exact (frame _ disjoint).trans ((prior i h).trans (cfg i pos h))
  · rw [hm, Function.update_self]
  · intro z hz h
    rw [hm, Function.update_of_ne hz]
    exact outside z h

/-- The offset table starts beyond the directed graph and ends before the scratch row. -/
structure Layout (T : Arrays) (n j base : ℕ) : Prop where
  /-- The destination array ends before the offset table. -/
  targets : T.targets + n * 2 ^ j ≤ T.offsets
  /-- The inverse dart array ends before the offset table. -/
  inverse : T.inverse + n * 2 ^ j ≤ T.offsets
  /-- The displacement array ends before the offset table. -/
  shifts : T.shifts + n * 2 ^ j ≤ T.offsets
  /-- The offset array ends before the scratch row. -/
  offsets : T.offsets + n ≤ base

-- Two vertices of degree two, with adjacent arc tables, offsets and scratch.
private example : Layout ⟨⟨0, 14, 2, 6⟩, 10⟩ 2 1 16 :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- From the actual forward and inverse graph arrays, one native program fills all the
offsets used by this summand. Its clock is linear in the base count at a fixed degree. -/
theorem exec (lanes : 0 < n → Fits w (2 ^ shrinkBits j r)) (layout : Layout T n j base)
    (room : Fits w (base + length (2 ^ j))) (mem : ℕ → ℕ) (graph : Graph A T mem) :
    ∃ y, ExecWithin w (code j) (initial T n j base mem) y (n * (visitTime j + 2) + 2) ∧
      (∀ v : Fin n, y.mem (T.offsets + v.val) = (zmodEquivFin _ (step.geometry.offset v)).val) ∧
      ∀ z, (z < T.offsets ∨ T.offsets + n ≤ z) → (z < base ∨ base + length (2 ^ j) ≤ z) →
        y.mem z = mem z := by
  have lo := layout.offsets
  have bound : T.offsets ≤ base := by omega
  have parent : NativeRow.Before T n j base := ⟨layout.targets.trans bound,
    layout.inverse.trans bound, layout.shifts.trans bound, lo⟩
  let inv (k : ℕ) (x : Data 23) := Config T n j base x ∧ Graph A T x.mem ∧
    (∀ u : Fin n, u.val < k →
      x.mem (T.offsets + u.val) = (zmodEquivFin _ (step.geometry.offset u)).val) ∧
    ∀ z, (z < T.offsets ∨ T.offsets + n ≤ z) → (z < base ∨ base + length (2 ^ j) ≤ z) →
      x.mem z = mem z
  have start : inv 0 (initial T n j base mem) :=
    ⟨fun _ _ _ => rfl, graph, fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ _ => rfl⟩
  have body (x : Data 23) (valid : inv (x.regs cursor) x) (go : x.regs cursor < n) :
      ∃ y, ExecWithin w (visit j) x y (visitTime j) ∧ inv (x.regs cursor + 1) y ∧
        y.regs cursor = x.regs cursor + 1 := by
    obtain ⟨cfg, gx, previous, frame⟩ := valid
    let v : Fin n := ⟨x.regs cursor, go⟩
    obtain ⟨y, run, cy, idx, word, outside⟩ :=
      visit_exec step (lanes (Nat.zero_lt_of_lt go)) parent room x cfg v rfl gx
      (fun u hu => previous u hu)
    have gy := Graph.of_agree (base := T.offsets) (fun z hz =>
      outside z (by omega) (.inl (hz.trans_le bound)))
      layout.targets layout.inverse layout.shifts gx
    refine ⟨y, run, ⟨cy, gy, fun u hu => ?_, fun z hz hs => ?_⟩, idx⟩
    · by_cases h : u = v
      · exact h ▸ word
      · have ne : u.val ≠ v.val := fun e => h (Fin.ext e)
        have lu := u.isLt
        rw [outside _ (by omega) (.inl (by omega))]
        exact previous u (by change u.val ≠ x.regs cursor at ne; omega)
    · exact (outside z (by omega) hs).trans (frame z hz hs)
  obtain ⟨y, run, ⟨_, _, words, frame⟩, _⟩ := ExecWithin.loop_count
    (index := cursor) (limit := count) (N := n) (x := initial T n j base mem) inv
    (fun _ ok => ok.1 14 (by decide) (.inr (by decide))) body (Nat.zero_le _) start
  exact ⟨y, run, fun v => words v v.isLt, frame⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ForbiddenRows.NativeOffsets
