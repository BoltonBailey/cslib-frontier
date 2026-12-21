/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeForbiddenEntry
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.ExactNotation

/-!
# Filling the forbidden row of a shrinking base

Iterating over the fixed incidence and local-slot choices fills a contiguous
scratch row directly from the graph. The row remains available for the
least-free search. All graph data and earlier offsets stay in place.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ForbiddenRows.NativeRow

open WordRAM NativeEntry

/-- The query's inputs are allocated before the reusable row. -/
structure Before (T : Arrays) (n j base : ℕ) : Prop where
  /-- The target vertices precede the scratch row. -/
  targets : T.targets + n * 2 ^ j ≤ base
  /-- The inverse darts precede the scratch row. -/
  inverse : T.inverse + n * 2 ^ j ≤ base
  /-- The lane shifts precede the scratch row. -/
  shifts : T.shifts + n * 2 ^ j ≤ base
  /-- The vertex offsets precede the scratch row. -/
  offsets : T.offsets + n ≤ base

-- Two vertices of degree two with tightly packed input arrays.
private example : Before ⟨⟨0, 2, 4, 8⟩, 12⟩ 2 1 16 :=
  ⟨by decide, by decide, by decide, by decide⟩

variable {n j r w base : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)} {T : Arrays}

private theorem entry_agree {mem mem' : ℕ → ℕ} (g : Graph A T mem) (g' : Graph A T mem')
    (v : Fin n) (earlier : ∀ u : Fin n, u < v → mem' (T.offsets + u.val) = mem (T.offsets + u.val))
    (e : Entry (2 ^ j)) : entryWord T j mem' v.val e = entryWord T j mem v.val e := by
  obtain ⟨i, b | ⟨b, c⟩⟩ := e
  · simp only [entryWord, (arc_eq g v i).1, (arc_eq g' v i).1, local_eq g, local_eq g']
  · simp only [entryWord, (arc_eq g v i).1, (arc_eq g' v i).1, (arc_eq g v i).2,
      (arc_eq g' v i).2, local_eq g, local_eq g']
    split <;> first | rfl | rw [earlier _ (by assumption)]

private abbrev scratch : Fin 16 := 13
private abbrev addr : Fin 16 := 10

private def store (i : ℕ) : Code .exact 16 :=
  ram_exact[⟪.op (.const addr i)⟫; addr ← scratch + addr; *addr ← result]

private def entryAt (j h : ℕ) : Entry (2 ^ j) :=
  if lt : h < length (2 ^ j) then (numbering _).symm ⟨h, lt⟩ else (.inl 0, .inl 0)

/-- Emit the prefix of the row in the numeric order of its candidate slots. -/
def fill (j : ℕ) : ℕ → Code .exact 16
  | 0 => .op (.copy addr addr)
  | k + 1 => .seq (fill j k) (.seq (NativeEntry.code (entryAt j k)) (store k))

/-- Every input register and all three caller registers above the query bank survive. -/
theorem preserves (j k : ℕ) (h : Fin 16) (outside : h.val < 8 ∨ 13 ≤ h.val) :
    (fill j k).Preserves h := by
  have ne : addr ≠ h := fun e => by subst h; rcases outside with lo | hi <;> contradiction
  induction k with
  | zero => exact fun e => ne (Option.some.inj e)
  | succ k ih =>
    exact ⟨ih, NativeEntry.preserves _ h outside, fun e => ne (Option.some.inj e),
      fun e => ne (Option.some.inj e), by simp [Code.Preserves, Op.dest]⟩

/-- Native construction of all requested entries. Each takes at most 33 ticks,
including its store. The graph and all cells outside the written prefix are preserved. -/
theorem fill_exec (lanes : Fits w (2 ^ shrinkBits j r)) (parent : Before T n j base)
    (v : Fin n) (x : Data 16) (cfg : Ready T j v.val x) (start : x.regs 13 = base)
    (graph : Graph A T x.mem)
    (earlier : ∀ u : Fin n, u < v → x.mem (T.offsets + u.val) < 2 ^ tagBits (2 ^ j))
    (k : ℕ) (limit : k ≤ length (2 ^ j)) (room : Fits w (base + k)) :
    ∃ y, ExecWithin w (fill j k) x y (33 * k + 1) ∧
      (∀ h : Fin (length (2 ^ j)), h.val < k →
        y.mem (base + h.val) = entryWord T j x.mem v.val ((numbering _).symm h)) ∧
      ∀ z, (z < base ∨ base + k ≤ z) → y.mem z = x.mem z := by
  induction k with
  | zero =>
    exact ⟨x, ExecWithin.copy_self, fun _ h => by omega, fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨y, run, old, outside⟩ := ih (by omega) (room.of_le (by omega))
    have prior := room.of_le (Nat.le_add_right _ _)
    have space : Space T n j r w := ⟨prior.of_le parent.targets, prior.of_le parent.inverse,
      prior.of_le parent.shifts, prior.of_le parent.offsets, lanes⟩
    have frame (z : ℕ) (hz : z < base) := outside z (.inl hz)
    have gy := Graph.of_agree frame parent.targets parent.inverse parent.shifts graph
    have same (u : Fin n) (_ : u < v) := frame (T.offsets + u.val)
      ((Nat.add_lt_add_left u.isLt _).trans_le parent.offsets)
    let h : Fin (length (2 ^ j)) := ⟨k, by omega⟩
    let e := entryAt j k
    have id : e = (numbering _).symm h := dite_eq_left h.isLt
    obtain ⟨z, query, zm, word⟩ := NativeEntry.exec space v e y
      (cfg.of_agree (fun i hi => run.regs_eq (preserves j k i (.inl hi)))) gy
      (fun u hu => (same u hu) ▸ earlier u hu)
    have sc : z.regs scratch = base :=
      (query.regs_eq (NativeEntry.preserves _ _ (.inr le_rfl))).trans
        ((run.regs_eq (preserves j k _ (.inr le_rfl))).trans start)
    let f := ((z.set addr k).set addr (base + k)).write (base + k) (z.regs result)
    have save : ExecWithin w (store k) z f 3 := by
      apply WP.execWithin
      wram_exec [store, room, sc]
      rfl
    refine ⟨f, (run.seq (query.seq save)).mono (by omega), fun h' lt => ?_, fun a ha => ?_⟩
    · change Function.update z.mem (base + k) (z.regs result) (base + h'.val) = _
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with lt | eq
      · rw [Function.update_of_ne (by omega), zm, old h' lt]
      · have eq' : h' = h := Fin.ext eq
        subst h'
        rw [Function.update_self, word, entry_agree graph gy v same, id]
    · change Function.update z.mem (base + k) (z.regs result) a = _
      rw [Function.update_of_ne (by omega), zm, outside a (by omega)]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ForbiddenRows.NativeRow
