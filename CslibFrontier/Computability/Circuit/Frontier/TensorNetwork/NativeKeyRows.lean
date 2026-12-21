/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPlacementTable
public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.RecordScan

/-!
# Materializing the two-word records for a placement sort

The emitter can read earlier tables below the destination. It writes a pair of
words for each source. Taking the owner and source number as the two words
produces the exact input representation used by the stable counting sort.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable

open WordRAM

/-- A linear scan writes two consecutive words per row and preserves the surrounding memory. -/
theorem scanPairs {B : Basis} {R w src base ticks : ℕ}
    (cursor count : Fin R) (emit : Code B R)
    (left right : Fin src → ℕ) (C : Data R → Prop) (a : Data R) (start : a.regs cursor = 0)
    (config : C a) (count_eq : ∀ v, C v → v.regs count = src)
    (write : ∀ (v : Data R) (u : Fin src), v.regs cursor = u.val → C v →
      (∀ z < base, v.mem z = a.mem z) →
      ∃ y, ExecWithin w emit v y ticks ∧ y.regs cursor = u.val + 1 ∧ C y ∧
        y.mem = Function.update (Function.update v.mem (base + 2 * u.val) (left u))
          (base + 2 * u.val + 1) (right u)) :
    ∃ y, ExecWithin w (.loop (.lt cursor count) emit) a y ((ticks + 2) * src + 2) ∧
      y.regs cursor = src ∧
      (∀ i : Fin src, y.mem (base + 2 * i.val) = left i ∧
        y.mem (base + 2 * i.val + 1) = right i) ∧
      ∀ z, z < base ∨ base + 2 * src ≤ z → y.mem z = a.mem z := by
  obtain ⟨y, run, _, done, cells, frame⟩ := ExecWithin.loop_scatterRows (ticks := ticks)
    emit cursor count a base (Equiv.refl _) (fun i => ![left i, right i]) C config start
    count_eq (by
      intro i v atRow cfg frame
      obtain ⟨y, run, inc, cfg', mem⟩ := write v i atRow cfg (fun z hz => frame z (.inl hz))
      exact ⟨y, run, cfg', inc, mem⟩)
  exact ⟨y, run, done, fun i => ⟨cells i 0, cells i 1⟩, frame⟩

/-- A linear scan materializes the two-word key/source records for the sort. -/
theorem scanKeyRows {B : Basis} {R w src dst base ticks : ℕ}
    (cursor count : Fin R) (emit : Code B R)
    (owner : Fin src → Fin dst) (C : Data R → Prop) (a : Data R) (start : a.regs cursor = 0)
    (config : C a) (count_eq : ∀ v, C v → v.regs count = src)
    (write : ∀ (v : Data R) (u : Fin src), v.regs cursor = u.val → C v →
      (∀ z < base, v.mem z = a.mem z) →
      ∃ y, ExecWithin w emit v y ticks ∧ y.regs cursor = u.val + 1 ∧ C y ∧
        y.mem = Function.update (Function.update v.mem (base + 2 * u.val) (owner u).val)
          (base + 2 * u.val + 1) u.val) :
    ∃ y, ExecWithin w (.loop (.lt cursor count) emit) a y ((ticks + 2) * src + 2) ∧
      y.regs cursor = src ∧ Realization.HoldsRecords 2 base (rows owner) y.mem ∧
      ∀ z, z < base ∨ base + 2 * src ≤ z → y.mem z = a.mem z := by
  obtain ⟨y, run, eq, stored, frame⟩ := scanPairs (base := base) cursor count emit
    (fun i => (owner i).val) Fin.val C a start config count_eq write
  exact ⟨y, run, eq, (holdsRecords_rows_iff owner).mpr stored, frame⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable
