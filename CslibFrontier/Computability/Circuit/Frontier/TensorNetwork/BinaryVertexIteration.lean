/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BlockDimensions
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryVertexHistory

import CslibFrontier.Foundations.Data.Nat.Card

/-!
# Ownership through repeated shrinking and refresh blocks

A selected block maps each original position to the restored position
that owns it. Composing these maps along an iteration gives a uniform
fiber size, the block divisor raised to the number of blocks.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables

open Cslib.ForMathlib.Nat

variable {K D : Type} [Fintype D] (B : BlockTables K D)

/-- The selected graph and layout history of one summand of the iterated contraction. -/
inductive VertexIteration (tables : BlockTables K D) (r : ℕ) :
    (t : ℕ) → {n : ℕ} →
      Level n (2 ^ tables.degrees.headD tables.port)
        (tables.inputLanes r t) →
      Level (tables.outputBases t n) (2 ^ tables.degrees.headD tables.port) r → Type
  /-- At depth zero each original position owns itself. -/
  | nil {n : ℕ} (L : Level n (2 ^ tables.degrees.headD tables.port) r) :
      VertexIteration tables r 0 L L
  /-- Retain the first block's placement and continue from its numbered output graph. -/
  | cons {t n : ℕ}
      {L : Level n (2 ^ tables.degrees.headD tables.port)
        (tables.inputLanes r (t + 1))}
      {A : Level (tables.nextBases n) (2 ^ tables.degrees.headD tables.port)
        (tables.inputLanes r t)}
      {F : Level (tables.outputBases t (tables.nextBases n))
        (2 ^ tables.degrees.headD tables.port) r}
      {hn : 2 ≤ 2 ^ tables.port} {nl : ∀ j i, tables.graph.neighbor j i ≠ j}
      (block : BlockVertexHistory tables.graph hn nl tables.slots tables.degrees L A)
      (rest : VertexIteration tables r t A F) : VertexIteration tables r (t + 1) L F

namespace VertexIteration

variable {B}

/-- The numbered owner of an original tensor in the selected terminal network. -/
def place {r t n : ℕ} {L : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r t)}
    {F : Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r}
    (history : VertexIteration B r t L F) :
    (Fin n × BitString (B.inputLanes r t)) → Fin (B.outputBases t n) × BitString r :=
  match history with
  | .nil _ => id
  | .cons block rest =>
    let next := place rest
    next ∘ block.place
termination_by structural history

variable {r t n : ℕ} {L : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r t)}
  {F : Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r}
  (history : VertexIteration B r t L F)

/-- Each terminal tensor contains exactly the block divisor to the iteration depth
many occurrences of original vertex tensors. -/
theorem card_fiber : ∀ v, Nat.card {u // history.place u = v} = divisor B.degrees ^ t := by
  induction history with
  | nil L =>
    intro v
    exact card_fiber_equiv (Equiv.refl _) v
  | cons block rest ih =>
    intro v
    exact (card_fiber_comp rest.place v (fun y _ => block.card_fiber y)).trans
      ((congrArg (divisor B.degrees * ·) (ih v)).trans (pow_succ' _ _).symm)

end VertexIteration

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
