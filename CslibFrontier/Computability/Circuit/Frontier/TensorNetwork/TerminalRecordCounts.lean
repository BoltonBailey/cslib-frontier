/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryIterationAddresses
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRecordHistory

/-!
# Record counts at terminal positions

A placement history gathers, at each terminal position, the record addresses of its own
stages and those transported from the old positions it owns (`terminalRecords`). The recursive
cost `recordCost` counts the same records by adding the local record count to the costs of the
owned old positions. This file shows that the two agree, along a single shrinking step, a
shrinking history and a block.

Along an iteration of `k` blocks, each block multiplies the largest count by at most the fixed
factor `BlockTables.blockRecordFactor`. So when every original position has at most `a`
records, with `0 < a`, every terminal position has at most `blockRecordFactor ^ k * a` records,
a bound independent of the number of positions and of the widths.

## Main definitions

* `BlockTables.blockRecordFactor`: the record amplification of one block, from its refresh
  records and its shrinking schedule.

## Main results

* `ShrinkVertexStep.card_terminalRecords`, `ShrinkVertexHistory.card_terminalRecords`,
  `BlockVertexHistory.card_terminalRecords`: the number of terminal records is the recursive
  record cost.
* `BlockTables.VertexIteration.card_terminalRecords_le`: after `k` blocks, a terminal position
  has at most `blockRecordFactor ^ k * a` records when every original position has at most `a`,
  with `0 < a`.

## References

* [OpenAI2026EuclideanSpectrum], proof of Lemma “Compressor descriptors”,
  `build/compressor.tex` lines 594–597. The paper bounds the records of each position by a
  constant per level; the bound here composes these constants along an iteration.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open RotationMap PortRefresh

namespace ShrinkVertexStep

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

/-- The number of records at a packed position is its record cost: its immediate records plus
the records of the old positions it owns. -/
theorem card_terminalRecords (old : RecordFamily (NumberedPosition n (shrinkBits j r)))
    (v : NumberedPosition (n * 2 ^ tagBits (2 ^ j)) r) :
    (step.terminalRecords old).card v = step.recordCost old.card v := by
  have (u : {u // step.place u = v}) := old.finite u.val
  simp only [RecordFamily.card, terminalRecords, recordCost, Nat.card_sum, Nat.card_sigma]

end ShrinkVertexStep

namespace ShrinkVertexHistory

/-- The number of records at the end of a shrinking history is its record cost. -/
theorem card_terminalRecords {port r : ℕ} :
    ∀ {js : List ℕ} {n : ℕ} {A : Level n (2 ^ js.headD port) (laneBits port r js)}
      {F : Level (beforeRefresh js n) (2 ^ port) (port + r)}
      (history : ShrinkVertexHistory port r js A F)
      (old : RecordFamily (NumberedPosition n (laneBits port r js)))
      (v : NumberedPosition (beforeRefresh js n) (port + r)),
      (history.terminalRecords old).card v = history.recordCost old.card v
  | [], _, _, _, .nil _, _, _ => rfl
  | _ :: _, _, _, _, .cons step rest, old, v => by
    change (rest.terminalRecords (step.terminalRecords old)).card v =
      rest.recordCost (step.recordCost old.card) v
    rw [card_terminalRecords rest (step.terminalRecords old) v]
    exact congrArg (rest.recordCost · v) (funext (step.card_terminalRecords old))

end ShrinkVertexHistory

namespace BlockVertexHistory

variable {D : Type} {port d₀ pad r n : ℕ}
  {ports : RotationMap (Fin (2 ^ port)) D} {hn : 2 ≤ 2 ^ port}
  {nl : ∀ j i, ports.neighbor j i ≠ j} {slots : Slot D pad ≃ Fin d₀} {js : List ℕ}
  {A : Level n (2 ^ js.headD port) (laneBits port r js)}
  {F : Level (beforeRefresh js n * 2 ^ port) d₀ r}
  (history : BlockVertexHistory ports hn nl slots js A F)

/-- The number of records at a restored port is its record cost: its refresh records plus the
records of its unique old position. -/
theorem card_terminalRecords (old : RecordFamily (NumberedPosition n (laneBits port r js)))
    (v : NumberedPosition (beforeRefresh js n * 2 ^ port) r) :
    (history.terminalRecords old).card v = history.recordCost old.card v := by
  let place := RefreshNumbering.vertices (beforeRefresh js n) port r
  have := (history.terminalRecords old).finite v
  have : Finite (ports.RefreshRecord pad (finProdFinEquiv.symm v.1).2) :=
    Finite.of_injective (β := (history.terminalRecords old).Address v) Sum.inl Sum.inl_injective
  have := (history.shrinking.terminalRecords old).finite (place.symm v)
  simp only [RecordFamily.card, terminalRecords, recordCost, Nat.card_sum]
  exact congrArg (Nat.card (ports.RefreshRecord pad (finProdFinEquiv.symm v.1).2) + ·)
    (history.shrinking.card_terminalRecords old (place.symm v))

end BlockVertexHistory

namespace BlockTables

variable {K D : Type} [Fintype D] (B : BlockTables K D)

/-- The record amplification of one block: the refresh record count of a port plus one, times
the record amplification `prefixRecordFactor` of its shrinking schedule. -/
def blockRecordFactor : ℕ :=
  (refreshRecordCount (2 ^ B.port) (2 ^ B.degrees.headD B.port) (Fintype.card D) + 1) *
    prefixRecordFactor B.port B.degrees

/-- The record amplification of a block is positive. -/
theorem blockRecordFactor_pos : 0 < B.blockRecordFactor :=
  Nat.mul_pos (Nat.succ_pos _) (prefixRecordFactor_pos _ _)

namespace VertexIteration

variable {B} {r t n : ℕ} {L : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r t)}
  {F : Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r}

/-- **Terminal records after `t` blocks.** If every original position has at most `a` records,
with `0 < a`, every terminal position has at most `blockRecordFactor ^ t * a`. -/
theorem card_terminalRecords_le (history : VertexIteration B r t L F)
    (old : RecordFamily (NumberedPosition n (B.inputLanes r t))) {a : ℕ} (ha : 0 < a)
    (hold : ∀ u, old.card u ≤ a) (v : NumberedPosition (B.outputBases t n) r) :
    (history.terminalRecords old).card v ≤ B.blockRecordFactor ^ t * a := by
  induction history generalizing a with
  | nil L =>
    rw [pow_zero, one_mul]
    exact hold v
  | cons block rest ih =>
    have hblock u : (block.terminalRecords old).card u ≤ B.blockRecordFactor * a :=
      (block.card_terminalRecords old u).trans_le (block.recordCost_le old.card ha hold u)
    rw [pow_succ, Nat.mul_assoc]
    exact ih (block.terminalRecords old) (Nat.mul_pos B.blockRecordFactor_pos ha) hblock v

end VertexIteration

end BlockTables

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
