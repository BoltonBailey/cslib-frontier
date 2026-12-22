/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSlotTable
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeCutTable
public import CslibFrontier.Computability.WordRAM.BankSelection
import CslibFrontier.Computability.WordRAM.RegisterFrame
import Cslib.Foundations.Data.Fin.Tuple

/-!
# Slot records after a computed layout

A prefix leaves a layout bit and a tape of supply widths. The continuation
writes both public count tables and runs the slot scan from the chosen
register bank. All prefix registers survive the two phases.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeSelectedSlots

open WordRAM ShrinkVertexStep Geometry SixPartyLayout

/-- Append public count installation and the two-way dispatch to a layout-producing program. -/
def code {k : ℕ} (p : Code .exact k) (result : Fin k) (d out : ℕ) :
    Code .exact ((k + 3) + 78) :=
  BankSelection.dispatch (p.followedBy (NativeCutTable.code d out)) (Fin.castAdd 3 result)
    NativeSlotTable.code 38

/-- The dispatcher starts with both publicly determined branch configurations. -/
@[expose] def initial {k : ℕ} (x : Data k) (n j r out wb table dst : ℕ) : Data ((k + 3) + 78) :=
  Data.banks (x.banks (![table, 1, 0] : Fin 3 → ℕ))
    (fun i => Fin.addCases (NativeSlotTable.arguments n j r out false wb table dst)
      (NativeSlotTable.arguments n j r out true wb table dst) i)

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

local notation "M" => bundleCount n j r * (3 * quarter (2 ^ j))
local notation "V" => n * 2 ^ tagBits (2 ^ j) * 2 ^ r
local notation "S" => (M * (∑ c, cutCounts (2 ^ j) out step.layout c) +
  V * (out - physicalDegree (2 ^ j) out step.layout))

/-- A computed layout flag and its physical width tape feed the selected slot table.
Both public subdivision tables are installed by the program. -/
theorem exec {K : Type*} [CommSemiring K] (N : A.Network K)
    (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
    {k w t wb table dst : ℕ} {p : Code .exact k} (result : Fin k) {x y : Data k}
    (run : ExecWithin w p x y t) (picked : y.regs result = step.layout.toNat)
    (supply : ∀ (i : Fin M) (c : Fin 8), y.mem (wb + (i.val * 8 + c.val)) =
      term.width (step.motifAt i) (supplyOrder c))
    (before : wb + M * 8 ≤ table) (scratch : table + 16 ≤ dst) (room : Fits w (dst + S * 6))
    (degree : Fits w out)
    (width : ∀ a e, Fits w (term.width a e)) :
    ∃ z, ExecWithin w (code p result (2 ^ j) out) (initial x n j r out wb table dst) z
        (t + (106 * S + 56)) ∧
      (∀ a (c : Fin 6), z.mem (dst + (step.slotRow.symm a).val * 6 + c.val) =
        NativeSlotRecord.fields step term.width a c) ∧
      (∀ k, (k < table ∨ table + 16 ≤ k) → (k < dst ∨ dst + S * 6 ≤ k) →
        z.mem k = y.mem k) ∧ ∀ i, z.regs (Fin.castAdd 78 (Fin.castAdd 3 i)) = y.regs i := by
  let regs : Fin 3 → ℕ := ![table, 1, 0]
  let prep : Data 3 := ⟨regs, y.mem⟩
  have space := room.of_le (scratch.trans (Nat.le_add_right ..))
  obtain ⟨a, put, counts, frame⟩ := NativeCutTable.exec (w := w) (d := 2 ^ j) prep
    (out := out) rfl rfl space degree
  let b := a.extend (Fin.natAdd k) (y.banks regs)
  have both : ExecWithin w (p.followedBy (NativeCutTable.code (2 ^ j) out))
      (x.banks regs) b (t + 50) :=
    (run.banks_left regs).seq (put.banks_right y regs)
  have left (i : Fin k) : b.regs (Fin.castAdd 3 i) = y.regs i := by
    unfold b
    rw [Data.extend_regs_of_forall_ne a _ _ (fun j => (Fin.castAdd_ne_natAdd i j).symm)]
    simp only [Data.banks, Fin.addCases_left]
  have flag := (left result).trans picked
  have keep (k) (hk : k < table ∨ table + 16 ≤ k) : b.mem k = y.mem k := frame k hk
  have supply' (i : Fin M) (c : Fin 8) := (keep (wb + (i.val * 8 + c.val)) (.inl
    (by have := i.isLt; have := c.isLt; omega))).trans (supply i c)
  have last : table + step.layout.toNat * 8 + 8 ≤ dst := by
    cases step.layout <;> simp <;> omega
  obtain ⟨s, visit, slots, old⟩ := NativeSlotTable.exec step N term b.mem supply'
    (counts step.layout) (before.trans (by omega))
    last room width
  let Q (m : ℕ → ℕ) := (∀ a (c : Fin 6), m (dst + (step.slotRow.symm a).val * 6 + c.val) =
      NativeSlotRecord.fields step term.width a c) ∧
    ∀ k, (k < table ∨ table + 16 ≤ k) → (k < dst ∨ dst + S * 6 ≤ k) → m k = y.mem k
  obtain ⟨z, done, ⟨rows, prior⟩, held⟩ := BankSelection.dispatch_exec
    (Fin.castAdd 3 result) 38 (fun b => NativeSlotTable.arguments n j r out b wb table dst)
    rfl both step.layout flag Q ⟨s, visit, slots, fun k hk hs => (old k hs).trans (keep k hk)⟩
  exact ⟨z, done.mono (by omega), rows, prior, fun i => (held _).trans (left i)⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeSelectedSlots
