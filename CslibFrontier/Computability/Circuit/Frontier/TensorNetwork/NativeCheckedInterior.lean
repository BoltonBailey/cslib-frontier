/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeCheckedChild
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeInteriorTransition
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChildTapes

/-!
# Checked construction of an interior shrinking child

The prefix decides whether to run and which of the two layouts to use.
On acceptance `exists_checked_labeled_builder` installs the graph and the labels
needed for the next step while retaining the current rows and child tapes.
On rejection both banks are skipped.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeChildGraph

open WordRAM ForbiddenRows Geometry SixPartyLayout ShrinkVertexStep NativeBlock

/-- The program depends only on the next degree exponent. Only a selected branch
has to supply bounds for the two passes and the graph and label arrays. -/
theorem exists_checked_labeled_builder : ∃ (l h C : ℕ)
    (program : ℕ → Code .exact (NativeTerminalChild.Registers l h + 14 + 50)),
    ∀ {K I : Type} [CommSemiring K] {n j next tail newOut w base k t : ℕ}
      {A : Level n (2 ^ j) (shrinkBits j (shrinkBits next tail))} {out₀ : ℕ}
      {B₀ : Level (n * 2 ^ tagBits (2 ^ j)) out₀ (shrinkBits next tail)}
      {source : ShrinkVertexStep A B₀} {T : Tables} (N : A.Network K)
      {B : I → Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ next) (shrinkBits next tail)}
      {D : I → Level (n * 2 ^ tagBits (2 ^ j) * 2 ^ tagBits (2 ^ next)) newOut tail}
      (place : ∀ i, ShrinkVertexStep A (B i)) (later : ∀ i, ShrinkVertexStep (B i) (D i))
      (term : ∀ i, (place i).geometry.PackedTerm ((place i).inputNetwork N) (place i).layout
        (2 ^ next) (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
      (child : ForbiddenRows.Arrays) {p : Code .exact k} {x y : Data k}
      (result layout : Fin k) (choice : Option I),
      ExecWithin w p x y t → x.Bounded w →
      T.Allocated n (2 ^ j) base → T.Holds source x.mem →
      (∀ b < base, y.mem b = x.mem b) → y.regs result = choice.isSome.toNat →
      let r := shrinkBits next tail
      let out := 2 ^ next
      let nodes := n * 2 ^ tagBits (2 ^ j)
      let darts := nodes * out
      let a := arena n j r out base
      let labels := child.inverse + darts
      let tables := NativeNextLabels.output child nodes next labels
      let endAddr := NativeNextLabels.frontier nodes next labels
      let regs := fun flag => arenaRegs l h n j next tail base T flag child
      let zero := ((NativeTerminalChild.zeroReg l h).castAdd 14).castAdd 50
      let u := C * (a.count + nodes * 2 ^ r + 1) + 2 * ((7 * out + 78) * a.count) +
        20 * a.count + 15 * darts + 18 + NativeNextLabels.time nodes next
      let output (i : I) (mem : ℕ → ℕ) :=
        tables.toTables.Allocated nodes out endAddr ∧ tables.toTables.Holds (later i) mem ∧
        ForbiddenRows.Graph (B i) tables mem ∧
        ChildTapes (place i) a.rankBase
          ((place i).outputNumbering.network (term i).network).width mem
      (∀ i, choice = some i → Rows (place i) a (term i).width N y.mem ∧
        y.regs layout = (place i).layout.toNat ∧
        Fits w (NativePairedDarts.wordEnvelope n j r out a.rankBase) ∧
        a.routes + a.count ≤ child.targets ∧ child.targets + darts ≤ child.shifts ∧
        child.shifts + darts ≤ child.inverse ∧ Fits w endAddr) →
      ∃ z, ExecWithin w (BankSelection.checked p result layout (program next) zero)
          (x.banks (Fin.addCases (regs false) (regs true))) z
          (t + (if choice.isSome then u + 3 else 2)) ∧
        (∀ i, z.regs (i.castAdd ((NativeTerminalChild.Registers l h + 14 + 50) +
          (NativeTerminalChild.Registers l h + 14 + 50))) = y.regs i) ∧
        (choice = none → z.mem = y.mem) ∧
        (∀ i, choice = some i → Rows (place i) a (term i).width N z.mem ∧ output i z.mem) ∧
        ∀ b < base, z.mem b = x.mem b := by
  obtain ⟨l, h, C, program, build⟩ := exists_arena_labeled_builder
  refine ⟨l, h, C, program, ?_⟩
  intro K I inst n j next tail newOut w base k t A out₀ B₀ source T N B D place later term child
    p x y result layout choice run small allocated held old bit r out nodes darts a labels tables
    endAddr regs zero u output accepted
  refine checked_child (q := program next) (u := u) N place (fun i => (term i).width)
    result layout zero regs (arenaRegs_zero ..) run small allocated held old choice bit output ?_ ?_
  · exact fun i hit => ⟨(accepted i hit).1, (accepted i hit).2.1⟩
  intro i hit fits rows alloc graph
  obtain ⟨_, _, bound, routes, targets, shifts, room⟩ := accepted i hit
  obtain ⟨z, childRun, ready, hold, image, ws, rs, dep, frame⟩ :=
    build (base := base) (place i) (later i) N (term i) T child y.mem fits rows alloc graph
      bound routes targets shifts room
  exact ⟨z, childRun, ⟨ready, hold, image, ws, rs, dep⟩, frame⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeChildGraph
