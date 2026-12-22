/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeCheckedChild
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeTerminalTransition

/-!
# Terminal tapes after a shrinking decision

The same program works for all terminal shrinking instances. Its two
initial banks are public. The admission bit determines whether to run
either bank, and the computed layout chooses which one to run.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeTerminalChild

open WordRAM Geometry SixPartyLayout ShrinkVertexStep NativeChildDartTable NativeBlock

/-- On acceptance, keep the rows alongside the selected widths, routes and
departure ordinals. On rejection, leave the prefix memory untouched. -/
theorem exists_checked_builder : ∃ (l h C : ℕ) (q : Code .exact (Registers l h)),
    ∀ {K I : Type} [CommSemiring K] {n j r out w base k t : ℕ}
      {A : Level n (2 ^ j) (shrinkBits j r)} {out₀ : ℕ}
      {B₀ : Level (n * 2 ^ tagBits (2 ^ j)) out₀ r}
      {source : ShrinkVertexStep A B₀} {T : Tables} (N : A.Network K)
      {B : I → Level (n * 2 ^ tagBits (2 ^ j)) out r}
      (place : (i : I) → ShrinkVertexStep A (B i))
      (term : ∀ i, (place i).geometry.PackedTerm ((place i).inputNetwork N) (place i).layout out
        (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
      {p : Code .exact k} {x y : Data k} (result layout : Fin k)
      (choice : Option I),
      ExecWithin w p x y t → x.Bounded w →
      T.Allocated n (2 ^ j) base → T.Holds source x.mem →
      (∀ b < base, y.mem b = x.mem b) → y.regs result = choice.isSome.toNat →
      let a := arena n j r out base
      let v := n * 2 ^ tagBits (2 ^ j) * 2 ^ r
      let src := dartBase a.rankBase v a.count
      let regs := arenaRegs l h n j r out base T
      let u := C * (a.count + v + 1) + 2 * ((7 * out + 78) * a.count) + 20 * a.count + 16
      let output (i : I) (mem : ℕ → ℕ) :=
        (∀ e, mem (a.widths + (arcNumber _ _ _ e).val) =
          ((place i).outputNumbering.network (term i).network).width e) ∧
        (∀ e, mem (a.routes + (arcNumber _ _ _ e).val) = (arcNumber _ _ _ ((B i).route e)).val) ∧
        ∀ m, mem (src + m.val) = (arcNumber _ _ _ ((place i).sourceDart m)).val
      (∀ i, choice = some i → Rows (place i) a (term i).width N y.mem ∧
        y.regs layout = (place i).layout.toNat ∧
        Fits w (NativePairedDarts.wordEnvelope n j r out a.rankBase)) →
      ∃ z, ExecWithin w (BankSelection.checked p result layout q (zeroReg l h))
          (x.banks (Fin.addCases (regs false) (regs true))) z
          (t + (if choice.isSome then u + 3 else 2)) ∧
        (∀ i, z.regs (i.castAdd (Registers l h + Registers l h)) = y.regs i) ∧
        (choice = none → z.mem = y.mem) ∧
        (∀ i, choice = some i → Rows (place i) a (term i).width N z.mem ∧ output i z.mem) ∧
        ∀ b < base, z.mem b = x.mem b := by
  obtain ⟨l, h, C, q, build⟩ := exists_arena_builder
  refine ⟨l, h, C, q, ?_⟩
  intro K I inst n j r out w base k t A out₀ B₀ source T N B place term p x y result layout
    choice run small allocated held old bit a v src regs u output accepted
  refine checked_child (q := q) (u := u) N place (fun i => (term i).width) result layout
    (zeroReg l h) regs (arenaRegs_zero ..) run small allocated held old choice bit output ?_ ?_
  · exact fun i hit => ⟨(accepted i hit).1, (accepted i hit).2.1⟩
  intro i hit fits rows alloc graph
  obtain ⟨z, child, widths, routes, departures, frame⟩ :=
    build (base := base) (place i) N (term i) T y.mem fits rows alloc graph
      (accepted i hit).2.2
  exact ⟨z, child, ⟨widths, routes, departures⟩, frame⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeTerminalChild
