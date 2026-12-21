/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryVertexHistory
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkLocalRecords
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.RefreshLocalRecords

/-!
# Recursive record counts along physical block histories

A packed vertex adds its own records and sums the previous counts over the old
vertices it contains. A restored port adds its local records to the unique
preceding tensor. The resulting bound depends only on the fixed block degrees.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Finset RotationMap PortRefresh

/-- Amplification for a single shrinking degree, including all immediate records. -/
def stepRecordFactor (d out : ℕ) := shrinkRecordBound d out + 2 ^ (2 * d + 1) * d

/-- Product of the local record factors along the fixed shrinking schedule. -/
def prefixRecordFactor (port : ℕ) : List ℕ → ℕ
  | [] => 1
  | j :: js => prefixRecordFactor port js * stepRecordFactor (2 ^ j) (2 ^ js.headD port)

theorem prefixRecordFactor_pos (port : ℕ) (js : List ℕ) : 0 < prefixRecordFactor port js := by
  induction js with
  | nil => exact Nat.zero_lt_one
  | cons j js ih => exact Nat.mul_pos ih (by unfold stepRecordFactor; positivity)

namespace ShrinkVertexStep

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

/-- Count local records and all recursive records of the assigned old vertices,
sharing each old factor across all evaluations of the hidden fields. -/
noncomputable def recordCost (old : Fin n × BitString (shrinkBits j r) → ℕ)
    (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r) : ℕ :=
  Nat.card (step.Records v) + ∑ u : {u // step.place u = v}, old u.val

theorem recordCost_le (old : Fin n × BitString (shrinkBits j r) → ℕ)
    {a : ℕ} (ha : 0 < a) (h : ∀ u, old u ≤ a) (v) :
    step.recordCost old v ≤ stepRecordFactor (2 ^ j) out * a := by
  have hsum := step.record_sum_le v old a h
  apply hsum.trans
  rw [stepRecordFactor, Nat.add_mul]
  apply Nat.add_le_add_right
  exact Nat.le_mul_of_pos_right _ ha

end ShrinkVertexStep

namespace ShrinkVertexHistory

/-- Propagate the old record counts through the chosen layouts. -/
noncomputable def recordCost {port r n : ℕ} {js : List ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port r js)}
    {F : Level (beforeRefresh js n) (2 ^ port) (port + r)}
    (history : ShrinkVertexHistory port r js A F) :
    (Fin n × BitString (laneBits port r js) → ℕ) →
      Fin (beforeRefresh js n) × BitString (port + r) → ℕ :=
  match history with
  | .nil _ => id
  | .cons step rest =>
    let next := recordCost rest
    fun old => next (step.recordCost old)
termination_by structural history

variable {port r n : ℕ} {js : List ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port r js)}
    {F : Level (beforeRefresh js n) (2 ^ port) (port + r)}
    (history : ShrinkVertexHistory port r js A F)

theorem recordCost_le : ∀ old {a : ℕ}, 0 < a → (∀ u, old u ≤ a) → ∀ v,
    history.recordCost old v ≤ prefixRecordFactor port js * a := by
  induction history with
  | nil A =>
    intro old a _ h v
    simpa only [recordCost, prefixRecordFactor, one_mul, id_eq] using h v
  | cons step rest ih =>
    intro old a ha h v
    have hstep := step.recordCost_le old ha h
    simpa only [recordCost, prefixRecordFactor, Nat.mul_assoc] using
      ih (step.recordCost old) (a := stepRecordFactor _ _ * a)
        (Nat.mul_pos (by unfold stepRecordFactor; positivity) ha) hstep v

end ShrinkVertexHistory

namespace BlockVertexHistory

variable {D : Type} [Fintype D] {port d₀ pad r n : ℕ}
    {ports : RotationMap (Fin (2 ^ port)) D} {hn : 2 ≤ 2 ^ port}
    {nl : ∀ j i, ports.neighbor j i ≠ j} {slots : Slot D pad ≃ Fin d₀} {js : List ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port r js)}
    {F : Level (beforeRefresh js n * 2 ^ port) d₀ r}
    (history : BlockVertexHistory ports hn nl slots js A F)

/-- Count the restored vertex's own refresh fields and its unique old tensor. -/
noncomputable def recordCost (old : Fin n × BitString (laneBits port r js) → ℕ)
    (v : Fin (beforeRefresh js n * 2 ^ port) × BitString r) : ℕ :=
  let place := RefreshNumbering.vertices (beforeRefresh js n) port r
  let portNumber := (finProdFinEquiv.symm v.1).2
  Nat.card (ports.RefreshRecord pad portNumber) + history.shrinking.recordCost old (place.symm v)

theorem recordCost_le (old : Fin n × BitString (laneBits port r js) → ℕ) {a : ℕ}
    (ha : 0 < a) (h : ∀ u, old u ≤ a) (v) : history.recordCost old v ≤
      ((refreshRecordCount (2 ^ port) d₀ (Fintype.card D) + 1) *
        prefixRecordFactor port js) * a := by
  dsimp only [recordCost]
  rw [Nat.card_congr (ports.refreshRecordOrder _ (nl _) slots (Fintype.equivFin D)),
    Nat.card_fin, Nat.mul_assoc, Nat.add_mul, one_mul]
  have hprev := history.shrinking.recordCost_le old ha h
  apply Nat.add_le_add _ (hprev _)
  exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (prefixRecordFactor_pos _ _) ha)

end BlockVertexHistory

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
