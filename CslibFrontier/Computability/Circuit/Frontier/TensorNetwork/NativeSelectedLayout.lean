/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectedSlots
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOwnedShrinking
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryMotifOrder
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkPayloadExpansion
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeLayoutScore
public import CslibFrontier.Computability.WordRAM.RegisterBanks
import CslibFrontier.Computability.WordRAM.RegisterFrame
import Cslib.Foundations.Data.Fin.Tuple

/-!
# Choosing a shrinking layout from the selected payload rows

An admitted row gives the true supply widths, even though the admission program
clips invalid fields. Reading the rows in physical motif order gives the same
layout decision as the weighted expansion. The decision preserves the memory
and registers of the preceding pass. The selected slot scan uses the same
physical rows to write the child records.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeGraphAdmission

open WordRAM SixPartyLayout Geometry ShrinkVertexStep

/-- An admitted eight-word payload row decodes to the physical term's supply widths. -/
theorem accepted_width {K : Type*} {I : Type} [CommSemiring K] {S : ShrinkGrid K} {m n j r out : ℕ}
    {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
    (step : ShrinkVertexStep A B) (N : A.Network K) {pad}
    (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out pad)
    (grid : S.SelectedGridTerm (step.inputNetwork N) term) (idx : S.GuessIndex m I)
    (child : I) (i : Fin m) (a : step.geometry.Motif) (c : Fin 8) (row : Fin 8 → ℕ)
    (words : (idx.rows child i).val = row)
    (demand : term.order.demandAt (step.inputNetwork N).width a = idx.demand i)
    (payload : ∀ e, ((grid.choice a).val e).val =
      (idx.rows child i).val (supplyOrder.symm e)) :
    let u := gridCopies (idx.demand i) S.resolution S.power
    (u * S.power + if row c ≤ u * (S.shape (idx.direction i)).bound then row c else 0) =
      term.width a (supplyOrder c) := by
  intro u
  have cap := (idx.rows child i).property.1 c
  rw [words] at cap
  have val := payload (supplyOrder c)
  rw [words, Equiv.symm_apply_apply] at val
  rw [ite_eq_left cap, grid.width_eq]
  exact congrArg₂ Nat.add
    (congrArg (fun old => gridCopies old S.resolution S.power * S.power) demand.symm) val.symm

/-- Append the layout pass to the graph admission run on a tape representing the given child.
The new register bank takes only the public width tape address and the number of motifs. -/
theorem selected_layout_exec {K : Type*} {I : Type} [CommSemiring K] {S : ShrinkGrid K}
    {n j r out w R base k ticks : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B) (N : A.Network K)
    {pad} (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out pad)
    (grid : S.SelectedGridTerm (step.inputNetwork N) term)
    (selected : step.layout = cheaperLayout term.width) (bounded : ∀ e, N.width e ≤ R) :
    let m := bundleCount n j r * (3 * quarter (2 ^ j))
    ∀ (idx : S.GuessIndex m I) (child : I) (words : Fin m → Fin 8 → ℕ),
    (∀ i, (idx.rows child i).val = words i) →
    (∀ i, let a := step.motifAt i
      term.order.demandAt (step.inputNetwork N).width a = idx.demand i ∧
      ∀ e, ((grid.choice a).val e).val =
        (idx.rows child i).val (supplyOrder.symm e)) →
    ∀ {p : Code .exact k} {x y : Data k}, ExecWithin w p x y ticks →
    (∀ (i : Fin m) (c : Fin 8), let u := gridCopies (idx.demand i) S.resolution S.power
      y.mem (base + i.val * 8 + c.val) = u * S.power +
        if words i c ≤ u * (S.shape (idx.direction i)).bound then words i c else 0) →
    Fits w (base + m * 8) → Fits w 20 → Fits w (m * (41 * ((R + 1) * S.fieldFactor) ^ 2)) →
    let regs : Fin 10 → ℕ := ![base, m, 0, 0, 0, 0, 0, 0, 0, 0]
    ∃ z, ExecWithin w (p.followedBy NativeLayout.code) (x.banks regs) z
        (ticks + (51 * m + 9)) ∧ z.mem = y.mem ∧
      (∀ a, z.regs (Fin.castAdd 10 a) = y.regs a) ∧
      z.regs (Fin.natAdd k NativeLayout.result) = step.layout.toNat ∧
      ∀ (i : Fin m) (c : Fin 8), z.mem (base + (i.val * 8 + c.val)) =
        term.width (step.motifAt i) (supplyOrder c) := by
  intro m idx child words matchesRows physical p x y run tape space big scores regs
  let input : Data 10 := ⟨regs, y.mem⟩
  have rows (i : Fin m) (c : Fin 8) :
      input.mem (base + 8 * i.val + c.val) =
        term.width (step.motifAt i) (supplyOrder c) := by
    obtain ⟨demand, payload⟩ := physical i
    change y.mem _ = _
    rw [Nat.mul_comm 8, tape]
    exact accepted_width step N term grid idx child i _ c _ (matchesRows i) demand payload
  have maxWidth := step.selected_supply_le N term grid bounded
  obtain ⟨final, layoutRun, frame, answer⟩ := NativeLayout.exec (term.width ∘ step.motifAt)
    input rfl rfl rows (fun i => maxWidth _) (by rwa [Nat.mul_comm 8]) big scores
  rw [cheaperLayout_comp_equiv, ← selected] at answer
  refine ⟨_, (run.banks_left regs).seq (layoutRun.banks_right y regs), frame, ?_, ?_, ?_⟩
  · intro a
    rw [Data.extend_regs_of_forall_ne _ _ _ (fun j => (Fin.castAdd_ne_natAdd a j).symm)]
    simp only [Data.banks, Fin.addCases_left]
  · rw [Data.extend_regs_of_eq (Fin.natAdd_injective 10 k) _ _ NativeLayout.result _ rfl]
    exact answer
  · intro i c
    change final.mem (base + (i.val * 8 + c.val)) = _
    rw [frame, ← Nat.add_assoc, Nat.mul_comm i.val]
    exact rows i c

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeGraphAdmission

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeSelectedSlots

open WordRAM ShrinkVertexStep Geometry SixPartyLayout

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

local notation "M" => bundleCount n j r * (3 * quarter (2 ^ j))
local notation "V" => n * 2 ^ tagBits (2 ^ j) * 2 ^ r
local notation "S" => (M * (∑ c, cutCounts (2 ^ j) out step.layout c) +
  V * (out - physicalDegree (2 ^ j) out step.layout))

/-- An admitted child runs directly from the raw width words emitted by graph admission.
The execution computes the layout, installs the public counts and builds all physical rows. -/
theorem accepted_exec {K : Type*} {I : Type} [CommSemiring K] {gridData : ShrinkGrid K}
    (N : A.Network K)
    (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
    (grid : gridData.SelectedGridTerm (step.inputNetwork N) term)
    (selected : step.layout = cheaperLayout term.width)
    {k w t R wb table dst : ℕ} (bounded : ∀ e, N.width e ≤ R)
    (idx : gridData.GuessIndex M I) (child : I) (words : Fin M → Fin 8 → ℕ)
    (matchesRows : ∀ i, (idx.rows child i).val = words i)
    (physical : ∀ i, let a := step.motifAt i
      term.order.demandAt (step.inputNetwork N).width a = idx.demand i ∧
      ∀ e, ((grid.choice a).val e).val =
        (idx.rows child i).val (supplyOrder.symm e))
    {p : Code .exact k} {x y : Data k} (run : ExecWithin w p x y t)
    (tape : ∀ (i : Fin M) (c : Fin 8),
      let u := gridCopies (idx.demand i) gridData.resolution gridData.power
      y.mem (wb + i.val * 8 + c.val) = u * gridData.power +
        if words i c ≤ u * (gridData.shape (idx.direction i)).bound then words i c else 0)
    (before : wb + M * 8 ≤ table) (scratch : table + 16 ≤ dst) (room : Fits w (dst + S * 6))
    (degree : Fits w out)
    (scores : Fits w (M * (41 * ((R + 1) * gridData.fieldFactor) ^ 2))) :
    let pre := Code.followedBy p NativeLayout.code
    let regs : Fin 10 → ℕ := ![wb, M, 0, 0, 0, 0, 0, 0, 0, 0]
    ∃ z, ExecWithin w (code pre (Fin.natAdd k NativeLayout.result) (2 ^ j) out)
        (initial (Data.banks x regs) n j r out wb table dst) z
        (t + 51 * M + 106 * S + 65) ∧
      (∀ a (c : Fin 6), z.mem (dst + (step.slotRow.symm a).val * 6 + c.val) =
        NativeSlotRecord.fields step term.width a c) ∧
      (∀ k, (k < table ∨ table + 16 ≤ k) → (k < dst ∨ dst + S * 6 ≤ k) →
        z.mem k = y.mem k) ∧
      z.regs (Fin.castAdd 78 (Fin.castAdd 3 (Fin.natAdd k NativeLayout.result))) =
        step.layout.toNat ∧
      ∀ i, z.regs (Fin.castAdd 78 (Fin.castAdd 3 (Fin.castAdd 10 i))) = y.regs i := by
  intro pre regs
  have big : Fits w 20 :=
    (show Fits 5 20 by decide).mono (room.lt_of_pow_le (k := 4) (by omega))
  have access := room.of_le (show wb + M * 8 ≤ dst + S * 6 by omega)
  obtain ⟨b, calcLayout, data, held, answer, rows⟩ :=
    NativeGraphAdmission.selected_layout_exec step N
      term grid selected bounded idx child words matchesRows
      physical run tape access big scores
  have widths (a) (e) : Fits w (term.width a e) := by
    have pos : 0 < M := (step.motifAt.symm a).pos
    apply scores.of_le
    exact (step.selected_supply_le N term grid bounded a e).trans
      ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
        ((Nat.le_mul_of_pos_left _ (by decide : 0 < 41)).trans (Nat.le_mul_of_pos_left _ pos)))
  obtain ⟨z, done, written, frame, keep⟩ := exec step N term (Fin.natAdd k NativeLayout.result)
    calcLayout answer rows before scratch room degree widths
  exact ⟨z, done.mono (by omega), written,
    fun k a b => (frame k a b).trans (congrFun data k),
    (keep _).trans answer,
    fun i => (keep (Fin.castAdd 10 i)).trans (held i)⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeSelectedSlots
