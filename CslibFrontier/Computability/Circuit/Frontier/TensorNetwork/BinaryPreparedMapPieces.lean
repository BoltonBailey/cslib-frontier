/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedShrinking
public import CslibFrontier.Foundations.Data.Fin.BalancedBlocks

/-!
# Retained map supply pieces from the actual prepared child fields

A retained argument of a party map is the concatenation of its selected
subdivisions. Each subdivision reads the original child field at that party's
numbered endpoint, including the arriving endpoint when appropriate.
-/

@[expose] public section

open Cslib.ForMathlib.Fin

namespace Cslib.Circuits.Frontier.ShrinkPacking.Geometry

open SixPartyLayout

variable {X T L : Type*} {d out : ℕ} (G : Geometry X T L d) [AddGroup T]
  [DecidableEq X] [DecidableEq T] [DecidableEq L]
  {first : Bool} (next : Equiv.Perm T) (v : Position X T L)
  (m : G.LocalMap first v) (e : Incident m.party) (i : Fin (keptCount d out first e.val))

/-- The chosen map consumes the indicated subdivision at one of its physical endpoints. -/
def mapPiece : G.IncidentSlots (first := first) (out := out) next v :=
  ⟨.inl ⟨e.val, m.motif, i⟩, by
    rcases e.property with source | target
    · left
      simpa only [paddedEnd, slotEnd, ite_true, source] using m.roleSite_eq
    · right
      simpa only [paddedEnd, slotEnd, Bool.false_eq_true, ite_false, target] using m.roleSite_eq⟩

variable (w : G.Motif → Supply → ℕ) (pos : ∀ e : Shared first, 0 < keptCount d out first e)
  (z : (a : G.IncidentSlots (first := first) (out := out) next v) →
    BitString (G.paddedWidth w a.val))
  (y : G.LocalPrivateFields first w v)

/-- Splitting the actual retained map input recovers exactly the incident child pieces. -/
theorem localMapInput_mapPiece :
    let kept : Shared first := ⟨e.val, retained i⟩
    let pieces := sliceAtWidth _ (sum_balancedBlockSize (w m.motif e.val) (pos kept))
    pieces (G.localMapInput w pos next v z y m e) i = z (G.mapPiece next v m e i) := by
  intro kept pieces
  have eq :
      G.localMapInput w pos next v z y m e =
        pieces.symm (fun k => z (G.mapPiece next v m e k)) := by
    obtain ⟨⟨⟨motif, site⟩, owns⟩, ⟨p, hp⟩⟩ := m
    change SixPartyLayout.site first p = site at hp
    subst site
    dsimp only [localMapInput, readFields]
    rw [dite_eq_right (retained i)]
    change pieces.symm _ = pieces.symm _
    congr 1
    funext k
    have endpoint := (G.mapPiece next v ⟨⟨(motif, SixPartyLayout.site first p), owns⟩, ⟨p, rfl⟩⟩
      e k).property
    let a : G.PaddedSlot first out := .inl ⟨e.val, motif, k⟩
    have incident : G.paddedEnd next first true a = v ∨ G.paddedEnd next first false a = v :=
      endpoint
    change (if ht : G.paddedEnd next first true a = v ∨ G.paddedEnd next first false a = v then
      z ⟨a, ht⟩ else fun _ : Fin (G.paddedWidth w a) => false) = _
    rw [dite_eq_left incident]
    rfl
  rw [eq]
  exact congrFun (pieces.apply_symm_apply _) i

end Cslib.Circuits.Frontier.ShrinkPacking.Geometry

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout

variable {K : Type} [CommSemiring K] {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
  (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)
  (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
  (h : step.PreparedHidden N term v)
  (bits : (e : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
    BitString ((step.outputNumbering.network term.network).width e))
  (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v))
  (e : Incident m.party) (i : Fin (keptCount (2 ^ j) out step.layout e.val))

local notation "next" => cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))
local notation "site" => step.outputNumbering.nodes.symm v
local notation "piece" => step.geometry.mapPiece next site m e i
local notation "widths" =>
  balancedBlockSize (term.width m.motif e.val) (keptCount (2 ^ j) out step.layout e.val)

local notation "key" => step.incidentSlotKey v piece
local notation "eval" => step.preparedTerm N term S grid

/-- Renumbering a family of bit strings preserves each width and word together. -/
private theorem numberedWord_eq {X Y : Type} (f : X ≃ Y) (w : X → ℕ)
    (supplied : (b : Y) → BitString (w (f.symm b))) (a : X) :
    (⟨w a, ((Equiv.piCongrLeft' (fun x => BitString (w x)) f).symm supplied) a⟩ :
      PreparedWord) = ⟨w (f.symm (f a)), supplied (f a)⟩ := by
  rw [Equiv.piCongrLeft'_symm_apply]
  exact Sigma.ext (congrArg w (f.symm_apply_apply a).symm) (by simp)

/-- The immediate prepared departure or arrival record at this piece is the exact numbered
word transported by the output arc numbering. -/
theorem prepare_mapPieceChild :
    (eval).prepare v h bits key =
      some ⟨widths i, step.packedArguments term v bits piece⟩ := by
  let a := step.outputNumbering.edges (piece).val
  let z := B.route a
  have physical : (⟨widths i, step.packedArguments term v bits piece⟩ : PreparedWord) =
      ⟨(step.outputNumbering.network term.network).width a, bits a⟩ :=
    numberedWord_eq step.outputNumbering.edges term.network.width bits (piece).val
  change (step.prepareWord N term v S grid h bits
    (.inl (if BinaryLane.site a = v then .inl a.slot else .inr (Arc.slot z)))) = _
  have atHere : BinaryLane.site a = v ∨ BinaryLane.site z = v := by
    rcases (piece).property with src | dst
    · exact Or.inl ((step.outputNumbering.source_eq (piece).val).trans
        (by rw [src, Equiv.apply_symm_apply]))
    · exact Or.inr ((step.outputNumbering.target_eq (piece).val).trans
        (by rw [dst, Equiv.apply_symm_apply]))
  have eta (b : Arc (n * 2 ^ tagBits (2 ^ j)) out r) (atV : BinaryLane.site b = v) :
      ((v.fst, b.slot), v.snd) = b := by
    subst v
    rfl
  by_cases hs : BinaryLane.site a = v
  · simp only [hs, ite_true]
    change some (⟨_, bits ((v.fst, a.slot), v.snd)⟩ : PreparedWord) = _
    rw [eta a hs]
    exact congrArg some physical.symm
  · simp only [hs, ite_false]
    change some (⟨_, bits (B.route.symm ((v.fst, Arc.slot z), v.snd))⟩ : PreparedWord) = _
    rw [eta z (atHere.resolve_left hs), show B.route.symm z = a from B.route.symm_apply_apply a]
    exact congrArg some physical.symm

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
