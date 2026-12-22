/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeAdmittedChildSlots
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPlacementInputs
public import CslibFrontier.Computability.WordRAM.CheckedDispatch

/-!
# Running a child program after a shrinking decision

A successful prefix has already chosen a layout and installed the slot
records. The selected register bank runs the child at the ranking workspace.
Rejection leaves memory as it was at the end of the prefix.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open WordRAM Geometry SixPartyLayout ShrinkVertexStep

/-- Run either child layout on success. Preserve the admitted rows, the prefix registers
and the input below the arena. Only a selected child needs a correctness proof. -/
theorem checked_child {K I : Type} {n j r out w base k s t u : ℕ}
    {A : Level n (2 ^ j) (shrinkBits j r)} {out₀ : ℕ}
    {B₀ : Level (n * 2 ^ tagBits (2 ^ j)) out₀ r}
    {source : ShrinkVertexStep A B₀} {T : Tables} (network : A.Network K)
    {B : I → Level (n * 2 ^ tagBits (2 ^ j)) out r}
    (place : (i : I) → ShrinkVertexStep A (B i))
    (width : (i : I) → (place i).geometry.Motif → Supply → ℕ)
    {basis : Basis} {p : Code basis k} {q : Code basis s} {x y : Data k}
    (result layout : Fin k) (zero : Fin s) (regs : Bool → Fin s → ℕ)
    (isZero : regs false zero = 0) (run : ExecWithin w p x y t) (small : x.Bounded w)
    (allocated : T.Allocated n (2 ^ j) base) (held : T.Holds source x.mem)
    (old : ∀ b < base, y.mem b = x.mem b)
    (choice : Option I) (bit : y.regs result = choice.isSome.toNat)
    (P : I → (ℕ → ℕ) → Prop) :
    let a := arena n j r out base
    (∀ i, choice = some i → Rows (place i) a (width i) network y.mem ∧
      y.regs layout = (place i).layout.toNat) →
    (∀ i, choice = some i → (∀ b, Fits w (y.mem b)) → Rows (place i) a (width i) network y.mem →
      T.Allocated n (2 ^ j) a.rankBase → T.Holds (place i) y.mem →
      ∃ z, ExecWithin w q ⟨regs (place i).layout, y.mem⟩ z u ∧ P i z.mem ∧
        ∀ b < a.rankBase, z.mem b = y.mem b) →
    ∃ z, ExecWithin w (BankSelection.checked p result layout q zero)
        (Data.banks x (Fin.addCases (regs false) (regs true))) z
        (t + (if choice.isSome then u + 3 else 2)) ∧
      (∀ i, z.regs (i.castAdd (s + s)) = y.regs i) ∧
      (choice = none → z.mem = y.mem) ∧
      (∀ i, choice = some i → Rows (place i) a (width i) network z.mem ∧ P i z.mem) ∧
      ∀ b < base, z.mem b = x.mem b := by
  intro a accepted build
  have le : base ≤ a.rankBase := base_before_rankBase ..
  let Q (i : I) (m : ℕ → ℕ) := (Rows (place i) a (width i) network m ∧ P i m) ∧
    ∀ b < base, m b = x.mem b
  obtain ⟨z, joint, kept, stopped, ok⟩ := BankSelection.checked_exec (q := q)
    result layout zero regs isZero run choice (fun i => (place i).layout) bit Q (by
      intro i yes
      obtain ⟨rows, picked⟩ := accepted i yes
      have graph := (held.of_agree allocated old).of_step (place i)
      obtain ⟨z, child, payload, frame⟩ := build i yes (run.bounded small).2 rows
        (allocated.mono le) graph
      exact ⟨picked, z, child, ⟨rows.of_frame frame, payload⟩,
        fun b hb => (frame b (hb.trans_le le)).trans (old b hb)⟩)
  refine ⟨z, joint, kept, stopped, fun i yes => (ok i yes).1, ?_⟩
  cases read : choice with
  | none => exact fun b hb => (congrFun (stopped read) b).trans (old b hb)
  | some i => exact (ok i read).2

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
