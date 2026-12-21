/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryVertexPlacement
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryNetworkRefreshNumbering
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryBlockRouting
import CslibFrontier.Foundations.Data.Nat.Card

/-!
# Composing numbered vertex placements within a block

Each shrinking history retains the selected layout and the numbered level at
every step. Its reload at refresh is a bijection on positions. The cardinality
of each terminal fiber is the product of the individual shrinking ratios.

## Main results

* `ShrinkVertexHistory.card_fiber` counts the positions assigned before refresh.
* `BlockVertexHistory.card_fiber` gives the same multiplicity after the port bits move.
* `finalBases_eq` relates the two base counts.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Cslib.ForMathlib.Nat
open PortRefresh RotationMap

/-- Number of base vertices after the shrinking prefix and before the port bits are moved. -/
@[expose] def beforeRefresh : List ℕ → ℕ → ℕ
  | [], n => n
  | j :: js, n => beforeRefresh js (n * 2 ^ tagBits (2 ^ j))

/-- Scaling the initial number of bases scales every shrinking stage by the same factor. -/
theorem beforeRefresh_scale (js : List ℕ) (u n : ℕ) :
    beforeRefresh js (u * n) = u * beforeRefresh js n := by
  induction js generalizing n with
  | nil => rfl
  | cons j js ih => simp only [beforeRefresh, Nat.mul_assoc, ih]

/-- Refresh absorbs the sole remaining port coordinate after the shrinking prefix. -/
theorem finalBases_eq (p : ℕ) (js : List ℕ) (n : ℕ) :
    finalBases p js n = beforeRefresh js n * 2 ^ p := by
  induction js generalizing n with
  | nil => rfl
  | cons j js ih => exact ih _

/-- The selected shrinking layouts along one history, indexed by its actual
numbered input and terminal levels. -/
inductive ShrinkVertexHistory (port suffix : ℕ) :
    (js : List ℕ) → {n : ℕ} →
      Level n (2 ^ js.headD port) (laneBits port suffix js) →
      Level (beforeRefresh js n) (2 ^ port) (port + suffix) → Type
  /-- No shrinking means the terminal phase has the same positions. -/
  | nil {n : ℕ} (A : Level n (2 ^ port) (port + suffix)) :
      ShrinkVertexHistory port suffix [] A A
  /-- Retain the actual layout and continue from the numbered level it produces. -/
  | cons {n j : ℕ} {js : List ℕ}
      {A : Level n (2 ^ j) (shrinkBits j (laneBits port suffix js))}
      {B : Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ js.headD port) (laneBits port suffix js)}
      {C : Level (beforeRefresh js (n * 2 ^ tagBits (2 ^ j))) (2 ^ port) (port + suffix)}
      (step : ShrinkVertexStep A B) (rest : ShrinkVertexHistory port suffix js B C) :
      ShrinkVertexHistory port suffix (j :: js) A C

namespace ShrinkVertexHistory

/-- Assign each initial vertex to its terminal owner before refresh. -/
@[expose] def place {port suffix n : ℕ} {js : List ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {B : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    (history : ShrinkVertexHistory port suffix js A B) :
    (Fin n × BitString (laneBits port suffix js)) →
    Fin (beforeRefresh js n) × BitString (port + suffix) :=
  match history with
  | .nil _ => id
  | .cons step rest =>
    let next := place rest
    next ∘ step.place
termination_by structural history

variable {port suffix n : ℕ} {js : List ℕ}
  {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
  {B : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
  (history : ShrinkVertexHistory port suffix js A B)

/-- Every pre-refresh vertex owns exactly one block divisor's worth of initial tensors. -/
theorem card_fiber : ∀ v, Nat.card {u // history.place u = v} = divisor js := by
  induction history with
  | nil A =>
    intro v
    exact card_fiber_equiv (Equiv.refl _) v
  | cons step rest ih =>
    intro v
    exact (card_fiber_comp rest.place v (fun y _ => step.card_fiber y)).trans
      (congrArg (_ * ·) (ih v))

end ShrinkVertexHistory

/-- One complete placement history, retaining the chosen shrinking layouts and the
physical refresh that produces its stated numbered terminal graph. -/
structure BlockVertexHistory {D : Type} {port d₀ pad suffix : ℕ}
    (ports : RotationMap (Fin (2 ^ port)) D) (hn : 2 ≤ 2 ^ port)
    (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
    (js : List ℕ) {n : ℕ} (A : Level n (2 ^ js.headD port) (laneBits port suffix js))
    (F : Level (beforeRefresh js n * 2 ^ port) d₀ suffix) where
  /-- The pre-refresh graph, including precisely the reserved port coordinates. -/
  middle : Level (beforeRefresh js n) (2 ^ port) (port + suffix)
  /-- The actual shrinking sequence that reaches the pre-refresh graph. -/
  shrinking : ShrinkVertexHistory port suffix js A middle
  /-- The terminal numbered graph is the refresh of the preceding graph. -/
  restored : middle.refresh ports hn nl slots = F

namespace BlockVertexHistory

variable {D : Type} {port d₀ pad suffix n : ℕ}
  {ports : RotationMap (Fin (2 ^ port)) D} {hn : 2 ≤ 2 ^ port}
  {nl : ∀ v i, ports.neighbor v i ≠ v} {slots : Slot D pad ≃ Fin d₀} {js : List ℕ}
  {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
  {F : Level (beforeRefresh js n * 2 ^ port) d₀ suffix}
  (history : BlockVertexHistory ports hn nl slots js A F)

/-- Assign every original position to the numbered restored position containing it. -/
@[expose] def place : (Fin n × BitString (laneBits port suffix js)) →
    Fin (beforeRefresh js n * 2 ^ port) × BitString suffix :=
  RefreshNumbering.vertices (beforeRefresh js n) port suffix ∘ history.shrinking.place

/-- A completed block has precisely the shrinking divisor in every terminal fiber. -/
theorem card_fiber (v : Fin (beforeRefresh js n * 2 ^ port) × BitString suffix) :
    Nat.card {u // history.place u = v} = divisor js := by
  let refresh := RefreshNumbering.vertices (beforeRefresh js n) port suffix
  exact (card_fiber_comp refresh v (fun y _ => history.shrinking.card_fiber y)).trans
    (by rw [card_fiber_equiv, Nat.mul_one])

end BlockVertexHistory

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
