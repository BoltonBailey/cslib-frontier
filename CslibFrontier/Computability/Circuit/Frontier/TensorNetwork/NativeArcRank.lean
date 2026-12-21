/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryArcRanks
public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Native rank query on the actual fixed-stride arc lists

Visit the original ordinal in every two-word bundle record, read its cached
comparison key, and count strictly smaller entries. The returned rank is the
position used by the weighted term.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeRank

open WordRAM ShrinkVertexStep Geometry Finset

private abbrev slice : Fin 10 := 0
private abbrev scores : Fin 10 := 1
private abbrev count : Fin 10 := 2
private abbrev wanted : Fin 10 := 3
private abbrev cursor : Fin 10 := 4
/-- Returned index in the ordered heavy and CD list. -/
abbrev rank : Fin 10 := 5
private abbrev ptr : Fin 10 := 6
private abbrev value : Fin 10 := 7
private abbrev one : Fin 10 := 8
private abbrev two : Fin 10 := 9

private def setup : Code .exact 10 := ram_exact[cursor ← #0; rank ← #0; one ← #1; two ← #2]

private def visit : Code .exact 10 :=
  ram_exact[ptr ← two * cursor; ptr ← slice + ptr; ptr ← ptr + one; value ← *ptr;
    ptr ← scores + value; value ← *ptr;
    if value < wanted then [rank ← rank + one] else [rank ← rank];
    cursor ← cursor + one]

/-- Scan one bundle of any runtime length. -/
def scan : Code .exact 10 := .seq setup (.loop (.lt cursor count) visit)

/-- The loop counts exactly the smaller words reachable through the stored arc ordinals. -/
private theorem scan_exec {w base keys len arcs target : ℕ} (x : Data 10)
    (rb : x.regs 0 = base) (rk : x.regs 1 = keys) (rl : x.regs 2 = len)
    (rt : x.regs 3 = target) (row : ∀ i < len, x.mem (base + 2 * i + 1) < arcs)
    (room : Fits w (base + 2 * len)) (keyRoom : Fits w (keys + arcs)) (twoFits : Fits w 2) :
    let f i := x.mem (keys + x.mem (base + 2 * i + 1))
    ∃ y, ExecWithin w scan x y (13 * len + 6) ∧ y.mem = x.mem ∧
      y.regs rank = ((range len).filter (fun i => f i < target)).card := by
  intro f
  let inv (k : ℕ) (v : Data 10) := v.regs slice = base ∧ v.regs scores = keys ∧ v.regs count = len ∧
    v.regs wanted = target ∧ v.regs one = 1 ∧ v.regs two = 2 ∧ v.mem = x.mem ∧
    v.regs rank = Nat.count (fun h => f h < target) k
  have oneFits := twoFits.of_le (by decide : 1 ≤ 2)
  have first : ∃ a, ExecWithin w setup x a 4 ∧ inv 0 a ∧ a.regs cursor = 0 := by
    wram_exec [setup, oneFits, twoFits]
    refine ⟨⟨rb, rk, rl, rt, rfl, rfl, rfl, ?_⟩, rfl⟩
    exact (Nat.count_zero _).symm
  obtain ⟨a, init, start, idx⟩ := first
  have next (v : Data 10) (valid : inv (v.regs cursor) v) (hi : v.regs cursor < len) :
      ∃ y, ExecWithin w visit v y 11 ∧ inv (v.regs cursor + 1) y ∧
        y.regs cursor = v.regs cursor + 1 := by
    obtain ⟨rs, rscores, rc, rtarget, ro, rtwo, mem, prev⟩ := valid
    let i := v.regs cursor
    have ha := row i hi
    have fit (k : ℕ) (hk : k ≤ base + 2 * len) : Fits w k := room.of_le hk
    have atKey := keyRoom.of_le (Nat.add_le_add_left ha.le keys)
    have le := Nat.count_le (n := i) (fun h => f h < target)
    have read : v.mem (keys + x.mem (base + 2 * i + 1)) = f i := by rw [mem]
    by_cases lt : f i < target <;>
      wram_exec [visit, rs, rscores, rtarget, ro, rtwo, fit, atKey,
        mem, read, prev, lt, i, f]
    all_goals
      refine ⟨⟨rs, rscores, rc, rtarget, ro, rtwo, mem, ?_⟩, rfl⟩
      change _ = Nat.count (fun h => f h < target) (i + 1)
      rw [Nat.count_succ]
      simp only [lt, ↓reduceIte, Nat.add_zero]
      wram_simp [prev, ro, i, f]
  obtain ⟨y, loop, ⟨_, _, _, _, _, _, mem, value⟩, _⟩ := ExecWithin.loop_count
    (index := cursor) (limit := count) (N := len) (x := a) inv (fun _ h => h.2.2.1)
    next (by omega) (by rwa [idx])
  exact ⟨y, (init.seq loop).mono (by rw [idx, Nat.sub_zero]; omega), mem,
    value.trans (Nat.count_eq_card_filter_range _ _)⟩

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

/-- From any enumeration of the bundle and its cached comparison words, return the offset of
the selected source in the weighted term's heavy-then-motif order. -/
theorem physical_exec {w base keys len : ℕ} (b : Bundle (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2)
    (BitString r) (2 ^ j)) (x : Data 10)
    (item : Fin len ≃ {u // step.arcGroup u = bundleNumber n j r b})
    (e : {u // step.arcGroup u = bundleNumber n j r b}) :
    let v := bundleNumber n j r b
    x.regs 0 = base → x.regs 1 = keys → x.regs 2 = len →
    x.regs 3 = step.recordComparison v e.val →
    (∀ h : Fin len, x.mem (base + 2 * h.val + 1) = (item h).val.val) →
    (∀ h : Fin len, x.mem (keys + (item h).val.val) = step.recordComparison v (item h).val) →
    Fits w (base + 2 * len) → Fits w (keys + arcCount n j r) →
    ∃ y, ExecWithin w scan x y (13 * len + 6) ∧ y.mem = x.mem ∧
      y.regs rank = ((step.orderedBundle b).symm e).val := by
  intro v rb rk rl rt row cached room keyRoom
  have twoFits : Fits w 2 := room.of_le
    ((Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt (item.symm e).isLt)).trans (Nat.le_add_left ..))
  let key := step.recordComparison v
  let i := (step.orderedBundle b).symm e
  let target := key e.val
  let f (h : ℕ) := x.mem (keys + x.mem (base + 2 * h + 1))
  have entry (h : Fin len) : f h.val = key (item h).val := by
    unfold f
    rw [row, cached]
  obtain ⟨y, run, mem, value⟩ := scan_exec x rb rk rl rt
    (fun h hi => (row ⟨h, hi⟩) ▸ (item ⟨h, hi⟩).val.isLt) room keyRoom twoFits
  refine ⟨y, run, mem, value.trans ?_⟩
  have cnt := step.card_smaller_in_slice b item i
  change Nat.card {h : Fin len // key (item h).val < key ((step.orderedBundle b) i).val} = _ at cnt
  rw [show (step.orderedBundle b) i = e from (step.orderedBundle b).apply_symm_apply e,
    Nat.card_eq_fintype_card, Fintype.card_subtype] at cnt
  change ((range len).filter (fun h => f h < target)).card = _
  have mapped : (univ : Finset (Fin len)).map Fin.valEmbedding = range len :=
    Fin.map_valEmbedding_univ.trans (Nat.Iio_eq_range _)
  rw [← mapped, filter_map, card_map]
  exact (congrArg Finset.card (filter_congr (fun h _ => by
    change f h.val < target ↔ key (item h).val < key e.val
    rw [entry]))).trans cnt

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeRank
