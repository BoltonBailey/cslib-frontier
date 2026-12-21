/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.RecordScan
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.PreservesMask

/-!
# Scattering a strided input field by a permutation

The program reads one input word per row and writes it at the position stored in a
separate table of destination ordinals. Both input reads precede the output region.
The output may be empty and the stride may be zero.

## Main results

* `exec` proves the output lookup, linear clock bound and memory frame.
-/

public section

namespace Cslib.WordRAM.StridedScatter

private abbrev cursor : Fin 10 := 0
private abbrev count : Fin 10 := 1
private abbrev keys : Fin 10 := 2
private abbrev words : Fin 10 := 3
private abbrev stride : Fin 10 := 4
private abbrev dst : Fin 10 := 5
private abbrev one : Fin 10 := 6
private abbrev ptr : Fin 10 := 7
private abbrev address : Fin 10 := 8
private abbrev value : Fin 10 := 9

private def visit : Code .exact 10 :=
  ram_exact[ptr ← keys + cursor; address ← *ptr; address ← dst + address;
    ptr ← cursor * stride; ptr ← words + ptr; value ← *ptr; *address ← value;
    cursor ← cursor + one]

/-- Scatter a strided input field through a physical table of destination ordinals. -/
def code : Code .exact 10 := .loop (.lt cursor count) visit

/-- Initialize the cursor, count, table bases, input stride and unit increment. -/
@[expose] def initial (len keyBase wordBase delta base : ℕ) (mem : ℕ → ℕ) : Data 10 :=
  ⟨![0, len, keyBase, wordBase, delta, base, 1, 0, 0, 0], mem⟩

/-- The output is the permutation of the selected field. Every word outside the output
interval retains its initial value. -/
theorem exec {len w keyBase wordBase delta base : ℕ} (dest : Fin len ≃ Fin len)
    (f : Fin len → ℕ) (mem : ℕ → ℕ)
    (keyAt : ∀ i, mem (keyBase + i.val) = (dest i).val)
    (wordAt : ∀ i, mem (wordBase + i.val * delta) = f i)
    (keyEnd : keyBase + len ≤ base) (wordEnd : ∀ i : Fin len, wordBase + i.val * delta < base)
    (room : Fits w (base + len)) :
    ∃ y, ExecWithin w code (initial len keyBase wordBase delta base mem) y (10 * len + 2) ∧
      (∀ i, y.mem (base + (dest i).val) = f i) ∧
      ∀ k, k < base ∨ base + len ≤ k → y.mem k = mem k := by
  let x := initial len keyBase wordBase delta base mem
  let cfg (v : Data 10) := ∀ k : Fin 10, 0 < k.val ∧ k.val < 7 → v.regs k = x.regs k
  obtain ⟨y, run, _, _, written, frame⟩ := ExecWithin.loop_scatterRows (ticks := 8)
    visit cursor count x base dest (fun i (_ : Fin 1) => f i) cfg (fun _ _ => rfl) rfl
    (fun v h => h count (by decide)) (by
      intro i v cur layout before
      have arg (k : Fin 10) (hk : 0 < k.val ∧ k.val < 7 := by decide) := layout k hk
      have ka : v.regs keys = keyBase := arg keys
      have wa : v.regs words = wordBase := arg words
      have da : v.regs stride = delta := arg stride
      have ba : v.regs dst = base := arg dst
      have un : v.regs one = 1 := arg one
      have kb : keyBase + i.val < base := by have := i.isLt; omega
      have wb := wordEnd i
      have key := (before _ (.inl kb)).trans (keyAt i)
      have word := (before _ (.inl wb)).trans (wordAt i)
      have keyFit := room.of_le (kb.le.trans (Nat.le_add_right ..))
      have wordFit := room.of_le (wb.le.trans (Nat.le_add_right ..))
      have offset := room.of_le (show i.val * delta ≤ base + len by omega)
      have addr := room.of_le (Nat.add_le_add_left (dest i).isLt.le base)
      have succ := room.of_le (i.isLt.trans_le (Nat.le_add_left ..))
      obtain ⟨z, ex, inc, updated⟩ : ∃ z, ExecWithin w visit v z 8 ∧
          z.regs cursor = i.val + 1 ∧ z.mem = Function.update v.mem
            (base + (dest i).val) (f i) := by
        apply WP.exists_execWithin
        wram_exec [visit, cur, ka, wa, da, ba, un, key, word, keyFit, wordFit, offset, addr, succ]
        exact ⟨rfl, rfl⟩
      refine ⟨z, ex, fun k hk => ?_, inc, ?_⟩
      · exact (ex.regs_eq (Code.preserves_of_preservesAllPred
          (P := fun h => 0 < h.val ∧ h.val < 7) (by decide) k hk)).trans (layout k hk)
      · rw [Nat.one_mul]
        exact updated)
  rw [Nat.one_mul] at frame
  refine ⟨y, run, fun i => ?_, frame⟩
  simpa only [Nat.one_mul, Fin.val_zero, Nat.add_zero] using written i 0

end Cslib.WordRAM.StridedScatter
