/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.CompressorFieldBounds
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkPhysicalEnergy
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkGridNetwork
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.VariableWidthNetwork

/-!
# Variable-width network expansion for a shrinking term

Choose directions, payloads and layouts before supplying any tensor coefficients.
The resulting networks sum to the input contraction. Each network satisfies the
physical energy estimate and a linear maximum-width bound.

## Main definitions

* `Geometry.PackedTerm.network` realizes local entries on the regularized graph.
* `ShrinkGrid.SelectedGridTerm` records the chosen maps and their grid directions.
* `ShrinkGrid.JointPayload` indexes the simultaneous choices over all motifs.

## Main results

* `ShrinkGrid.physical_children_widthOnly` uses the same nonempty index for all
  networks with the prescribed widths.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

open Geometry SixPartyLayout Finset Compressor

namespace Geometry

variable {X T L : Type} {K : Type*} {d : ℕ} [AddGroup T] {G : Geometry X T L d}
    [Fintype X] [Fintype T] [Fintype L]

/-- Local tensor network on the actual regularized slots of a selected layout. -/
abbrev OutputNetwork (G : Geometry X T L d) (first : Bool) (out : ℕ) (pad : Equiv.Perm T)
    (K : Type*) := WidthNetwork (G.paddedEnd (out := out) pad first true)
      (G.paddedEnd pad first false) K

section

variable [DecidableEq X] [DecidableEq T] [DecidableEq L]
    {R : Type*} [CommSemiring R] {first : Bool} {out : ℕ}

/-- Fixed numerical and map data of one physical shrinking summand, with the
actual incoming network and selected layout as indices. -/
structure PackedTerm (G : Geometry X T L d) (N : G.InputNetwork R)
    (first : Bool) (out : ℕ) (next : Equiv.Perm T) where
  /-- The bundle order used when reading the original demand arguments. -/
  order : G.BundleOrder
  /-- The announced supply fields of each motif. -/
  width : G.Motif → Supply → ℕ
  /-- Every shared field has a positive number of subdivisions. -/
  kept_pos : ∀ e : Shared first, 0 < keptCount d out first e
  /-- The installed map entry at its own literal demand and supply arguments. -/
  entry : (m : G.Motif) → (p : Party) → BitString (targetWidth (order.demandAt N.width m) p) →
    SourceFields (width m) p → R

namespace PackedTerm

variable {N : G.InputNetwork R} {next : Equiv.Perm T}
    (term : G.PackedTerm N first out next)

/-- The local tensors on the actual regularized slots of this summand. -/
def network : G.OutputNetwork first out next R :=
  WidthNetwork.ofLocal (G.paddedWidth term.width)
    (packedTensor term.order N.width term.width term.kept_pos next
      (G.inputTensor N) term.entry)

end PackedTerm

end

private theorem card_slots (pad : Equiv.Perm T) (first : Bool) (out : ℕ) :
    Fintype.card (G.PaddedSlot first out) = Fintype.card (Position X T L) * out := by
  classical
  let endp := G.paddedEnd (out := out) pad first true
  have count (v : Position X T L) : Fintype.card {a // endp a = v} = out := by
    simpa only [← Nat.card_eq_fintype_card] using G.card_paddedEnd pad first true out v
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv endp), Fintype.card_sigma]
  simp [count]

omit [AddGroup T] in
private theorem card_darts :
    Fintype.card (Dart X T L d) = Fintype.card (OldPosition X T L d) * d := by
  simp only [Dart, ShrinkDart, OldPosition, Fintype.card_prod, Fintype.card_fin]
  ac_rfl

/-- The physical energy estimate applies directly to the network stored for the term. -/
private theorem energy_term {ρ C : ℝ} {rate : ℚ} {A j : ℕ}
    (bound : BundleOrder.PhysicalBound rate A ρ C d j) (O : G.BundleOrder)
    (pad : Equiv.Perm T) (N : G.InputNetwork K) (width : G.Motif → Supply → ℕ)
    (admit : ∀ m, admitsWidths rate A (O.demandAt N.width m) (width m))
    (M : G.OutputNetwork (cheaperLayout width) (2 ^ j) pad K)
    (hw : ∀ e, M.width e = G.paddedWidth width e) :
    M.energy ≤ ρ * N.energy + C * (Fintype.card (OldPosition X T L d) : ℝ) ^ 2 := by
  have cost := bound O N.width width admit
  unfold WidthNetwork.energy
  rw [card_slots pad, card_darts, Nat.cast_mul, Nat.cast_mul]
  simp only [hw]
  simpa only [div_div_eq_mul_div, div_one, ← sum_mul, mul_comm (∑ _, _)] using cost

end Geometry

namespace ShrinkGrid

variable {K : Type*} {X T L : Type} [CommSemiring K] [AddGroup T] {d : ℕ} {G : Geometry X T L d}
    [Fintype X] [Fintype T] [Fintype L] [DecidableEq X] [DecidableEq T] [DecidableEq L]
    (S : ShrinkGrid K)

/-- The actual grid choices and their table entries in a selected physical term. -/
structure SelectedGridTerm (N : G.InputNetwork K) {first : Bool} {out : ℕ} {pad : Equiv.Perm T}
    (term : G.PackedTerm N first out pad) where
  /-- Direction for each actual motif. -/
  direction : G.Motif → Demand → Fin (S.resolution + 1)
  /-- The selected directions are determined by the physical demand widths. -/
  direction_eq : ∀ m e, (direction m e).val =
    gridDirection (term.order.demandAt N.width m) S.resolution S.power e
  /-- The old target fits the padded exterior tape. -/
  fits : ∀ m p, targetWidth (term.order.demandAt N.width m) p ≤
    ∑ _ : Fin (gridCopies (term.order.demandAt N.width m) S.resolution S.power),
      targetWidth (fun e => S.power * (direction m e).val) p
  /-- The actual admitted supply term at each motif. -/
  choice : (m : G.Motif) → AdmittedPayload (term.order.demandAt N.width m) S.rate S.allowance
    (gridCopies (term.order.demandAt N.width m) S.resolution S.power) S.power
    (S.shape (direction m)).bound
  /-- The declared selected widths are the actual packed widths. -/
  width_eq : ∀ m, term.width m = (choice m).width
  /-- Each exact local table value is the grid map on the corresponding words. -/
  entry_eq : ∀ m p x (supply : SourceFields (term.width m) p),
    term.entry m p x supply = S.partyEntry (term.order.demandAt N.width m)
      (direction m) (choice m).val p x
      (cast (congrArg (fun w => SourceFields w p) (width_eq m)) supply)

/-- All legal payload choices for the actual ordered motifs of one shrinking level. -/
abbrev JointPayload (O : G.BundleOrder) (w : Dart X T L d → ℕ)
    (z : G.Motif → Demand → Fin (S.resolution + 1)) :=
  (m : G.Motif) → AdmittedPayload (O.demandAt w m) S.rate S.allowance
    (gridCopies (O.demandAt w m) S.resolution S.power) S.power (S.shape (z m)).bound

variable [Nontrivial K]

open scoped Classical in
/-- Choose grid directions, legal payloads, layouts and child widths before seeing the
input tensors. Every network with widths `w` expands over this same nonempty index. -/
theorem physical_children_widthOnly {j : ℕ} (O : G.BundleOrder)
    (w : Dart X T L d → ℕ) (expands : S.Expands O w) (pad : Equiv.Perm T)
    (pos : ∀ e, 0 < slotCount (2 ^ (2 * d + 1) * d) d (2 ^ j) e)
    {ρ C : ℝ} (bound : BundleOrder.PhysicalBound S.rate S.allowance ρ C d j) :
    ∃ z : G.Motif → Demand → Fin (S.resolution + 1),
      (∀ m e, (z m e).val = gridDirection (O.demandAt w m) S.resolution S.power e) ∧
      Nonempty (S.JointPayload O w z) ∧
      ∃ layout : S.JointPayload O w z → Bool,
      (∀ i, layout i = cheaperLayout fun m => (i m).width) ∧
      ∀ N : G.InputNetwork K, N.width = w →
      ∃ child : (i : S.JointPayload O w z) → G.OutputNetwork (layout i) (2 ^ j) pad K,
        (∀ i, (child i).width = G.paddedWidth fun m => (i m).width) ∧
        N.value = ∑ i, (child i).value ∧
        (∀ i, Nonempty (KernelWidthHistory N.width (child i).width (S.kernelFactor d))) ∧
        (∀ i, ∃ term : G.PackedTerm N (layout i) (2 ^ j) pad,
          child i = term.network ∧ term.order = O ∧ layout i = cheaperLayout term.width ∧
            ∃ data : S.SelectedGridTerm N term,
              ∀ m e, ((data.choice m).val e).val = ((i m).val e).val) ∧
        (∀ i, (child i).energy ≤
          ρ * N.energy + C * (Fintype.card (OldPosition X T L d) : ℝ) ^ 2) ∧
        (∀ W, (∀ e, N.width e ≤ W) → ∀ i e, (child i).width e ≤ (W + 1) * S.fieldFactor) := by
  classical
  let old := O.demandAt w
  obtain ⟨z, direction, fits, h⟩ := expands.network
  let I := S.JointPayload O w z
  let widths (i : I) (m : G.Motif) := (i m).width
  let first (i : I) := cheaperLayout (widths i)
  let keep (i : I) (e : Shared (first i)) : 0 < keptCount d (2 ^ j) (first i) e := by
    simpa [keptCount, e.property] using pos e.val
  let entry (i : I) (m : G.Motif) := S.partyEntry (old m) (z m) (i m).val
  refine ⟨z, direction, ?_, first, fun _ => rfl, ?_⟩
  · obtain ⟨z', direction', fits', wires⟩ := expands
    have same : z' = z := by
      funext m e
      exact Fin.ext ((direction' m e).trans (direction m e).symm)
    subst same
    by_contra none
    rw [not_nonempty_iff] at none
    have identity := wires (fun _ _ => false) (fun _ _ => false) (2 ^ j) pad pos
    rw [Fintype.sum_eq_zero _ fun k => (none.false k).elim] at identity
    have key : ∀ (q e : Dart X T L d) (h : q = e),
        (h ▸ (fun _ => false : BitString (w q)) : BitString (w e)) = fun _ => false := by
      intro q e h
      subst h
      rfl
    refine one_ne_zero ((Finset.prod_eq_one fun e _ => ?_).symm.trans identity)
    unfold PortRefresh.tie
    exact ite_eq_left_iff.mpr fun differ => (differ (key _ _ _).symm).elim
  intro N hN
  subst hN
  let term (i : I) : G.PackedTerm N (first i) (2 ^ j) pad :=
    ⟨O, widths i, keep i, entry i⟩
  let child (i : I) : G.OutputNetwork (first i) (2 ^ j) pad K := (term i).network
  refine ⟨child, fun _ => rfl, ?_,
    fun i => ⟨S.kernelWidths O N.width z i (first i) (2 ^ j)⟩, ?_, ?_, ?_⟩
  · rw [← G.oldNetwork_inputTensor N]
    simp only [WidthNetwork.value_eq_evaluate, WidthNetwork.evaluate]
    exact h (G.inputTensor N) _ pad pos
  · intro i
    exact ⟨term i, rfl, rfl, rfl, ⟨z, direction, fits, i, fun _ => rfl, fun _ _ _ _ => rfl⟩,
      fun _ _ => rfl⟩
  · intro i
    exact energy_term bound O pad N (widths i) (fun m => (i m).property)
      (child i) (fun _ => rfl)
  · intro W hw i e
    exact S.paddedField_le O N.width hw (first i) z i e

end ShrinkGrid

end Cslib.Circuits.Frontier.ShrinkPacking
