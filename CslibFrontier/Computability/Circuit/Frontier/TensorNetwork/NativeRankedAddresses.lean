/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.RecordScan
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRankedChildArc
import CslibFrontier.Computability.WordRAM.PreservesMask

/-!
# Writing full child dart numbers from endpoint and rank tables

The position column has two words per scratch arc. The compact rank scan writes one
word at the same scratch ordinal. This pass combines them in either orientation.
The theorem `exec` bounds the cost of `code` and identifies each output address.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeRankedAddresses

open WordRAM ShrinkVertexStep Geometry

private abbrev ix : Fin 14 := 0
private abbrev count : Fin 14 := 1
private abbrev keys : Fin 14 := 2
private abbrev ranks : Fin 14 := 3
private abbrev lanes : Fin 14 := 4
private abbrev degree : Fin 14 := 5
private abbrev dest : Fin 14 := 6
private abbrev one : Fin 14 := 7
private abbrev two : Fin 14 := 8
private abbrev ptr : Fin 14 := 9
private abbrev pos : Fin 14 := 10
private abbrev port : Fin 14 := 11
private abbrev suffix : Fin 14 := 12
private abbrev number : Fin 14 := 13

private def visit : Code .exact 14 :=
  ram_exact[ptr ← ix * two; ptr ← keys + ptr; pos ← *ptr; ptr ← ranks + ix; port ← *ptr;
    suffix ← pos % lanes; number ← pos / lanes; number ← degree * number;
    number ← port + number; number ← lanes * number; number ← suffix + number;
    ptr ← dest + ix; *ptr ← number; ix ← ix + one]

/-- One linear pass works for source and target tables. -/
def code : Code .exact 14 := .loop (.lt ix count) visit

/-- Machine dimensions and addresses for reading endpoint and rank tables in scratch order. -/
@[expose] def initial (len keyBase rankBase span degree base : ℕ) (mem : ℕ → ℕ) : Data 14 :=
  ⟨![0, len, keyBase, rankBase, span, degree, base, 1, 2, 0, 0, 0, 0, 0], mem⟩

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

local notation "U" => n * 2 ^ tagBits (2 ^ j)
local notation "S" => (bundleCount n j r * (3 * quarter (2 ^ j)) *
  (∑ c, cutCounts (2 ^ j) out step.layout c) +
  (U * 2 ^ r) * (out - physicalDegree (2 ^ j) out step.layout))

/-- From the endpoint emitter's key word and the normalized rank at the same scratch row
the pass computes the address of that precise oriented dart in the selected child. -/
theorem exec (outgoing : Bool) {w keyBase rankBase base : ℕ} (mem : ℕ → ℕ)
    (keysAt : ∀ i, mem (keyBase + 2 * i.val) = (step.slotGroup outgoing (step.slotRow i)).val)
    (ranksAt : ∀ i, mem (rankBase + i.val) = (step.rankedEndpoint outgoing (step.slotRow i)).2.val)
    (keyEnd : keyBase + 2 * S ≤ base) (rankEnd : rankBase + S ≤ base)
    (room : Fits w (base + S)) :
    ∃ y, ExecWithin w code (initial S keyBase rankBase (2 ^ r) out base mem) y (16 * S + 2) ∧
      (∀ i, y.mem (base + i.val) =
        (arcNumber _ _ _ (step.slotDart outgoing (step.slotRow i))).val) ∧
      ∀ k, k < base ∨ base + S ≤ k → y.mem k = mem k := by
  let x := initial S keyBase rankBase (2 ^ r) out base mem
  let cfg (z : Data 14) := ∀ k : Fin 14, 0 < k.val ∧ k.val < 9 → z.regs k = x.regs k
  let f (i : Fin S) := (arcNumber _ _ _ (step.slotDart outgoing (step.slotRow i))).val
  obtain ⟨y, run, _, _, written, frame⟩ := ExecWithin.loop_scatterWords (ticks := 14)
    visit ix count x base (Equiv.refl _) f cfg (fun _ _ => rfl) rfl
    (fun _ h => h count (by decide)) (by
      intro i z cursor layout before
      let p := (step.slotGroup outgoing (step.slotRow i)).val
      let h := (step.rankedEndpoint outgoing (step.slotRow i)).2.val
      let l := 2 ^ r
      have positive : 0 < l := Nat.two_pow_pos r
      have arg (k : Fin 14) (hk : 0 < k.val ∧ k.val < 9 := by decide) := layout k hk
      have keyArg : z.regs keys = keyBase := arg keys
      have rankArg : z.regs ranks = rankBase := arg ranks
      have span : z.regs lanes = l := arg lanes
      have deg : z.regs degree = out := arg degree
      have dst : z.regs dest = base := arg dest
      have unit : z.regs one = 1 := arg one
      have pair : z.regs two = 2 := arg two
      have kb : keyBase + i.val * 2 < base := by omega
      have rb : rankBase + i.val < base := by omega
      have key : z.mem (keyBase + i.val * 2) = p := by
        apply (before _ (.inl kb)).trans
        change mem (keyBase + i.val * 2) = _
        rw [Nat.mul_comm i.val 2]
        exact keysAt i
      have portAt : z.mem (rankBase + i.val) = h := (before _ (.inl rb)).trans (ranksAt i)
      have keyFit := room.of_le (kb.le.trans (Nat.le_add_right ..))
      have offFit := room.of_le (show i.val * 2 ≤ base + S by omega)
      have rankFit := room.of_le (rb.le.trans (Nat.le_add_right ..))
      have destFit := room.of_le (Nat.add_le_add_left i.isLt.le base)
      have incFit := room.of_le (i.isLt.trans_le (Nat.le_add_left ..))
      have valueEq : f i = p % l + l * (h + out * (p / l)) := step.slotDart_word outgoing i
      have small : f i < S := by
        rw [slotRow_count n j r out step.layout]
        exact (arcNumber _ _ _ (step.slotDart outgoing (step.slotRow i))).isLt
      have full := room.of_le (small.le.trans (Nat.le_add_left ..))
      have shifted : Fits w (l * (h + out * (p / l))) := full.of_le (by
        rw [valueEq]
        omega)
      have inner := shifted.of_le (Nat.le_mul_of_pos_left _ positive)
      have prod := inner.of_le (Nat.le_add_left ..)
      have degreePos := Nat.zero_lt_of_lt (step.rankedEndpoint outgoing (step.slotRow i)).2.isLt
      have quotient := prod.of_le (Nat.le_mul_of_pos_left _ degreePos)
      obtain ⟨u, ex, next, data⟩ : ∃ u, ExecWithin w visit z u 14 ∧
          u.regs ix = i.val + 1 ∧ u.mem = Function.update z.mem (base + i.val) (f i) := by
        apply WP.exists_execWithin
        wram_exec [visit, cursor, keyArg, rankArg, span, deg, dst, unit, pair, key, portAt,
          keyFit, offFit, rankFit, destFit, incFit, quotient, prod, inner, shifted, ← valueEq,
          full, positive]
        exact ⟨rfl, rfl⟩
      exact ⟨u, ex, fun k hk => (ex.regs_eq (Code.preserves_of_preservesAllPred
        (P := fun k => 0 < k.val ∧ k.val < 9) (by decide) k hk)).trans (layout k hk), next, data⟩)
  exact ⟨y, run, written, frame⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeRankedAddresses
