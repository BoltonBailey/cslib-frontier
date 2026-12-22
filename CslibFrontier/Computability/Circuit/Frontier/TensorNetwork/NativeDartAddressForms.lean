/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChildDartTable
public import CslibFrontier.Computability.WordRAM.LayoutColumns

/-!
# Register expressions for assigning dart numbers after slot ranking

Each orientation places its dart numbers after the rank array. That
address is both a parameter of the numbering pass and an input to the
layout of the next pass.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms

open WordRAM LayoutExpression

variable {α : Type*} {A : Subsemiring (α → ℕ)}

open NativeChildDartTable

variable {base positions arcs : α → ℕ}

/-- The rank and numbered dart arrays are adjacent. Both bases are
expressible from the ranking workspace and the two row counts. -/
theorem dartAddresses (hb : Word A base) (hp : Word A positions) (ha : Word A arcs) :
    Word A (fun x => NativeChildRankProducer.rankBase (base x) (positions x) (arcs x)) ∧
      Word A (fun x => dartBase (base x) (positions x) (arcs x)) := by
  have pair := (Word.literal 2).mul ha
  have ranks := ((((hb.add pair).add hp).add pair).add (Word.literal 1)).add pair
  exact ⟨ranks, ranks.add ha⟩

/-- The last fourteen registers of the dart table producer depend on
the dimensions and workspace, independently of the sorted contents. -/
theorem dartNumberBank (out : ℕ) (mem : α → ℕ → ℕ) {r : α → ℕ}
    (hb : Word A base) (hp : Word A positions) (ha : Word A arcs)
    (span : Word A fun x => 2 ^ r x) :
    Columns A fun x => (NativeRankedAddresses.initial (arcs x) (base x)
      (NativeChildRankProducer.rankBase (base x) (positions x) (arcs x)) (2 ^ r x) out
      (dartBase (base x) (positions x) (arcs x)) (mem x)).regs := by
  obtain ⟨ranks, darts⟩ := dartAddresses hb hp ha
  dsimp only [NativeRankedAddresses.initial]
  repeat' first | apply Word.literal | assumption | apply Columns.constant | apply Columns.cons

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.RegisterForms
