/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeArcComparison
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeArcRows
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.RecordScan
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Cache every physical comparison key in a dense arc-indexed table

The table follows the immutable graph and may also follow the native bundle
lists. Each arc is classified once. Subsequent rank queries share these keys.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable

open WordRAM ShrinkVertexStep

namespace NativeKeyCache

private abbrev cursor : Fin 34 := 0
private abbrev one : Fin 34 := 14
private abbrev count : Fin 34 := 15
private abbrev baseReg : Fin 34 := 16
private abbrev ptr : Fin 34 := 17

private def save : Code .exact 34 :=
  ram_exact[ptr ← baseReg + cursor; *ptr ← NativeComparison.score; cursor ← cursor + one]

private def body : Code .exact 34 := .seq NativeComparison.lookup save

/-- One fixed pass computes every comparison key from the actual graph memory. -/
def scan : Code .exact 34 := .loop (.lt cursor count) body

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} {T : Tables} (step : ShrinkVertexStep A B)

/-- The rank queries' shared arc-key table costs at most 59 ticks per original
arc plus two loop ticks. It preserves every previously allocated cell. -/
theorem scan_exec {w base : ℕ} (x : Data 34) (start : x.regs 0 = 0)
    (cfg : NativeArcRows.Layout T j r (arcCount n j r) base x)
    (alloc : T.Allocated n (2 ^ j) base) (graph : T.Holds step x.mem)
    (src : Fits w (2 * arcCount n j r)) (space : Fits w (base + arcCount n j r)) :
    ∃ y, ExecWithin w scan x y (59 * arcCount n j r + 2) ∧ y.regs 0 = arcCount n j r ∧
      (∀ u : Fin (arcCount n j r),
        y.mem (base + u.val) = step.recordComparison (step.arcGroup u) u) ∧
      ∀ z, z < base ∨ base + arcCount n j r ≤ z → y.mem z = x.mem z := by
  let key := fun u => step.recordComparison (step.arcGroup u) u
  obtain ⟨y, run, _, done, table, saved⟩ := ExecWithin.loop_scatterRows (ticks := 57)
    body cursor count x base (Equiv.refl _) (fun i => ![key i])
    (NativeArcRows.Layout T j r _ base) cfg start (fun _ c => c 15 (by decide) (by decide)) (by
      intro u v idx layout frame
      have cnt : v.regs count = arcCount n j r := layout 15 (by decide) (by decide)
      obtain ⟨z, query, mem, val⟩ := NativeComparison.lookup_exec step u v
        (NativeArcRows.ready_of_layout idx layout) cnt alloc (space.of_le (Nat.le_add_right _ _))
        (graph.of_agree alloc (fun z hz => frame z (.inl hz))) src
      have held (h : Fin 34) (hh : h.val < 18 := by decide) :=
        query.regs_eq (NativeComparison.preserves h hh)
      have arg (h : Fin 34) (lo : 0 < h.val := by decide) (hi : h.val < 17 := by decide) :=
        (held h (by omega)).trans (layout h lo hi)
      have rz : z.regs cursor = u.val := (held 0).trans idx
      have rb : z.regs baseReg = base := arg 16
      have ro : z.regs one = 1 := arg 14
      have addr := space.of_le (Nat.add_le_add_left u.isLt.le base)
      have next := space.of_le (u.isLt.trans_le (Nat.le_add_left _ _))
      let s := (z.set ptr (base + u.val)).write (base + u.val) (z.regs NativeComparison.score)
      have saved : ExecWithin w save z (s.set cursor (u.val + 1)) 3 := by
        apply WP.execWithin
        wram_exec [save, rz, rb, ro, addr, next]
        rfl
      rw [Nat.one_mul]
      refine ⟨_, query.seq saved, ?_, rfl, ?_⟩
      · intro h lo hi
        have hc : h ≠ cursor := fun e => by subst h; contradiction
        have hp : h ≠ ptr := fun e => by subst h; contradiction
        exact (show (s.set cursor (u.val + 1)).regs h = z.regs h by wram_simp [s, hc, hp]).trans
          (arg h lo hi)
      · change Function.update z.mem _ _ = _
        rw [mem, val]
        rfl
  )
  rw [Nat.one_mul] at saved
  refine ⟨y, run, done, fun u => ?_, saved⟩
  simpa only [Equiv.refl_apply, Nat.one_mul, Fin.val_zero, Nat.add_zero, Matrix.cons_val_zero]
    using table u 0

end NativeKeyCache

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable
