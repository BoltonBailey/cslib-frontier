/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedABSource
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipePieces
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryBundleLists
import CslibFrontier.Foundations.Data.BitString.SliceLists

/-!
# Old half-wires in shrinking demand records

`demandPieces` uses a balanced interval for A and B, one half-wire for C
and D, and no old input for the two auxiliary parties. The theorem
`read_demandPieces` recovers the entire padded word from the half-wire reads.
-/

public section

open Cslib.ForMathlib.Fin

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry Recipe SixPartyLayout

variable {K : Type} {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
  (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
  {count : ℕ} (order : step.Records v ≃ Fin count)

local notation "wide" => WidthNetwork.width (step.inputNetwork N)

variable (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v))

local notation "old" => term.order.demandAt wide m.motif
local notation "len" => targetWidth old m.party

/-- A balanced interval in the thick bundle, which can cross wire boundaries. -/
@[expose] def abSlice (outgoing : Bool) (hp : m.party = abParty outgoing) : Piece :=
  .slice (List.ofFn fun i => (order (step.abHalfKey v m outgoing term.order hp i)).val)
    (Packing.offset (balancedBlockSize (∑ i, term.order.abWidths wide m.motif i)
      (3 * quarter (2 ^ j))) id (term.order.motifOrder.symm m.motif).2) len

/-- The single old half-wire used by a C or D map. -/
@[expose] def cdSlice (atC : Bool) (hp : m.party = cdParty atC) : Piece :=
  .slice [(order (step.cdHalfKey v m atC hp)).val] 0 len

variable [CommSemiring K] (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)

/-- The old demand slice, when present, followed by the padding for all copies. -/
@[expose] def demandPieces : List Piece :=
  let pad := Piece.zero (gridCopies old S.resolution S.power *
    targetWidth (fun e => S.power * (grid.direction m.motif e).val) m.party - len)
  match hp : m.party with
  | .a => [step.abSlice N term v order m true hp, pad]
  | .b => [step.abSlice N term v order m false hp, pad]
  | .c => [step.cdSlice N term v order m true hp, pad]
  | .d => [step.cdSlice N term v order m false hp, pad]
  | .m | .n => [pad]

variable (env : Env)
  (z : step.PreparedHidden N term v)
  (bits : (a : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
    BitString ((step.outputNumbering.network term.network).width a))
  (fields : List (List Piece))

local notation "eval" => step.preparedTerm N term S grid

local notation "word" => step.demandWord v N term (ContractionReads.actual _ _) (Prod.fst z) m

variable (halves : ∀ u s, Src.readAll env (baseField fields (order (step.halfKey v u s)).val) =
    List.ofFn ((step.preparedTerm N term S grid).sourceWord v z bits (step.halfKey v u s)).2)

include halves

private theorem read_abSlice (outgoing : Bool) (hp : m.party = abParty outgoing) :
    Src.readAll env ((step.abSlice N term v order m outgoing hp).resolve fields) =
      List.ofFn word := by
  rw [abSlice, Piece.readAll_slice, List.flatMap_def, List.map_ofFn]
  let words := term.order.abWords wide (extendArgs z.1) m.motif outgoing
  have reads : (List.ofFn fun i => Src.readAll env (baseField fields
      (order (step.abHalfKey v m outgoing term.order hp i)).val)) =
      List.ofFn fun i => List.ofFn (words i) := by
    refine congrArg List.ofFn (funext fun i => (halves _ _).trans ?_)
    exact congrArg (fun a : PreparedWord => List.ofFn a.2)
      (step.sourceWord_abHalf v m outgoing N term S grid z bits hp i)
  erw [reads]
  change _ = List.ofFn (term.order.fieldsAt wide (srcField (extendArgs z.1))
    (dstField (extendArgs z.1)) m.motif m.party)
  rw [hp]
  exact (term.order.ofFn_fieldsAt_ab wide (extendArgs z.1) m.motif outgoing).symm

private theorem read_cdSlice (atC : Bool) (hp : m.party = cdParty atC) :
    Src.readAll env ((step.cdSlice N term v order m atC hp).resolve fields) =
      List.ofFn word := by
  rw [cdSlice, Piece.readAll_slice, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.drop_zero]
  have eq := (halves _ _).trans (congrArg (fun a : PreparedWord => List.ofFn a.2)
    (step.sourceWord_cdHalf v m atC N term S grid z bits hp))
  exact (congrArg (List.take _) eq).trans (List.take_of_length_le (by simp))

/-- The prepared demand word is recovered in any field table that reads the old halves. -/
theorem read_demandPieces :
    Src.readAll env (fieldSrc fields (step.demandPieces N term v order m S grid)) =
      List.ofFn ((eval).sourceWord v z bits (step.partyKey v m (.inr (.inl ())))).2 := by
  change _ = List.ofFn ((step.prepareWord N term v S grid z bits
    (step.partyKey v m (.inr (.inl ())))).getD ⟨0, Fin.elim0⟩).2
  have fit := grid.fits m.motif m.party
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at fit
  rw [step.prepareWord_demand, Option.getD_some]
  dsimp only
  rw [BitString.ofFn_zeroExtend,
    List.take_of_length_le (by simpa only [List.length_ofFn] using fit),
    readAll_fieldSrc]
  dsimp only [demandPieces]
  split <;> simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
    show ∀ w, (Piece.zero w).resolve fields = (Piece.zero w).direct from fun _ => rfl,
    Piece.readAll_zero]
  · erw [step.read_abSlice N term v order m S grid env z bits fields halves]
  · erw [step.read_abSlice N term v order m S grid env z bits fields halves]
  · erw [step.read_cdSlice N term v order m S grid env z bits fields halves]
  · erw [step.read_cdSlice N term v order m S grid env z bits fields halves]
  all_goals
    rename_i hp
    have empty : List.ofFn word = [] :=
      List.eq_nil_of_length_eq_zero (by rw [List.length_ofFn, hp]; rfl)
    rw [empty, List.nil_append]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
