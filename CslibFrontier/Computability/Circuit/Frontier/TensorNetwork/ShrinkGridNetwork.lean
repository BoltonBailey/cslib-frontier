/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkGridExpansion
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkEdgeAssignments
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkTensorContraction

/-!
# The fixed grid expands the complete old tensor network

For each admitted joint payload, use the same public geometry, layout, and slots
as in the wire-tensor expansion. Sum each old tensor and all its incident half-wires
inside its packed vertex. Both the wire identity and the vertex expansion use
`targetSlicesAt` and `packedLocalEntry` to read the same labels at each party.

## Main definitions

* `ShrinkGrid.partyEntryLabels` lists the indices, of type `ShrinkGrid.PartyParameters`,
  of the base-table entries that one party map multiplies.

## Main results

* `Expands.network` uses one choice of directions for every assignment of old tensors.
  Each summand contracts the packed tensors on the padded slots.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.ShrinkGrid

open SixPartyLayout Geometry Finset

variable {K : Type*} (S : ShrinkGrid K)

/-- The indices of the base-table entries in the grid direction `z`: a selected term, a party,
its supply slices and its demand slice. -/
abbrev PartyParameters (z : Demand → Fin (S.resolution + 1)) :=
  EntryIndex (S.shape z).width (fun e => S.power * (z e).val)

/-- Entry indices of the copies read by one actual party map, in selector order. -/
def partyEntryLabels {u : ℕ} (old : Demand → ℕ) (z : Demand → Fin (S.resolution + 1))
    (v : PayloadVector u (S.shape z).bound) (p : Party) (x : BitString (targetWidth old p))
    (input : SourceFields (fun e => u * S.power + (v e).val) p) :
    Option (Fin u → S.PartyParameters z) :=
  let base e := S.power * (z e).val
  packedLocalEntry (s := S.power) (S.shape z).width base (fun e => (v e).val) p
    (targetSlicesAt (u := u) old base p x) input

variable [CommSemiring K]

/-- One actual grid map accepting only its own party's old exterior field. -/
def partyEntry {u : ℕ} (old : Demand → ℕ) (z : Demand → Fin (S.resolution + 1))
    (v : PayloadVector u (S.shape z).bound) (p : Party) (x : BitString (targetWidth old p))
    (input : SourceFields (fun e => u * S.power + (v e).val) p) : K :=
  evalEntry (S.scalar z) (S.partyEntryLabels old z v p x input)

variable {X T L : Type*} [AddGroup T] [Fintype X] [Fintype T] [Fintype L]
    [DecidableEq X] [DecidableEq T] [DecidableEq L] {d : ℕ} {G : Geometry X T L d}
    (O : G.BundleOrder) (w : Dart X T L d → ℕ)

open scoped Classical in
/-- A grid expanding the physical half-wires expands every choice of old tensors into
exact packed vertex tensors, with the same public grid directions for all tensors. -/
theorem Expands.network (hexp : S.Expands O w) :
    let old := O.demandAt w
    let u (m : G.Motif) := gridCopies (old m) S.resolution S.power
    ∃ z : G.Motif → Demand → Fin (S.resolution + 1),
      (∀ m e, (z m e).val = gridDirection (old m) S.resolution S.power e) ∧
      (∀ m p, targetWidth (old m) p ≤ ∑ _ : Fin (u m),
          targetWidth (fun e => S.power * (z m e).val) p) ∧
      let I (m : G.Motif) := AdmittedPayload (old m) S.rate S.allowance (u m) S.power
        (S.shape (z m)).bound
      ∀ (original : (a : OldPosition X T L d) → G.OldArgs w a → K) out (next : Equiv.Perm T)
        (pos : ∀ e, 0 < slotCount (2 ^ (2 * d + 1) * d) d out e),
        oldNetwork w original = ∑ k : (m : G.Motif) → I m,
          let widths (m : G.Motif) := (k m).width
          let first := cheaperLayout widths
          let h : ∀ e : Shared first, 0 < keptCount d out first e := fun e => by
            simpa [keptCount, e.property] using pos e.val
          ∑ bits : (a : G.PaddedSlot first out) → BitString (G.paddedWidth widths a),
            ∏ v, packedTensor O w widths h next original
              (fun m => S.partyEntry (old m) (z m) (k m).val) v
              (fun a => bits a.val) := by
  obtain ⟨z, hz, fits, hwire⟩ := hexp
  refine ⟨z, hz, fits, ?_⟩
  dsimp only
  intro original out next pos
  let old := O.demandAt w
  let u (m : G.Motif) := gridCopies (old m) S.resolution S.power
  let I (m : G.Motif) := AdmittedPayload (old m) S.rate S.allowance (u m) S.power
    (S.shape (z m)).bound
  let first (k : (m : G.Motif) → I m) := cheaperLayout (fun m => (k m).width)
  let h (k : (m : G.Motif) → I m) (e : Shared (first k)) : 0 < keptCount d out (first k) e := by
    simpa [keptCount, e.property] using pos e.val
  let mapAt (k : (m : G.Motif) → I m) (m : G.Motif) := S.partyEntry (old m) (z m) (k m).val
  let term (x : (a : OldPosition X T L d) → G.OldArgs w a) (k : (m : G.Motif) → I m) :=
    ∑ bits : (a : G.PaddedSlot (first k) out) → BitString (G.paddedWidth (fun m => (k m).width) a),
      ∏ v, G.localTable (fun m => (k m).width) (h k) next
        (partyMaps O w _ (mapAt k) x) v (fun a => bits a.val)
  have hx (x : (a : OldPosition X T L d) → G.OldArgs w a) :
      (∏ e, PortRefresh.tie (R := K) (srcField x e)
        (G.move.symm_apply_apply e ▸ dstField x (G.move e))) = ∑ k, term x k :=
    hwire (srcField x) (dstField x) out next pos
  unfold oldNetwork
  simp_rw [hx, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  simp only [term, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun bits _ =>
    sum_eq_prod_packedTensor O w _ (h k) next original (mapAt k) bits

end Cslib.Circuits.Frontier.ShrinkPacking.ShrinkGrid
