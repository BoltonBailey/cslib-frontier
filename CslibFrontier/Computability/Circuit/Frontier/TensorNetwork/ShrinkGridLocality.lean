/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryMotifOrder
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOwnedShrinking
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkNetworkTerms
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkGuessTape

/-!
# Local data determine a shrinking output width

Each motif uses the thick darts of one bundle and its own CD dart.
Their widths determine the grid direction. The numerical payload then
fixes the supply widths, even when comparing two different motifs.
The numbered output reads only its owning motif, or zero for padding.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

open SixPartyLayout

namespace Geometry.BundleOrder

variable {X T L : Type*} {d : ℕ} [AddGroup T] {G : Geometry X T L d} (O : G.BundleOrder)

/-- The old darts whose widths enter the demand of a motif: the thick wires of its bundle and
its own CD wire. -/
def DemandDart (m : G.Motif) (e : Dart X T L d) : Prop :=
  (∃ i, e = O.abArc (O.motifOrder.symm m).1 i) ∨
    e = O.cdArc (O.motifOrder.symm m).1 (O.motifOrder.symm m).2

/-- The demand of a motif reads the widths only on its demand darts. -/
theorem demandAt_congr {w w' : Dart X T L d → ℕ} (m : G.Motif)
    (h : ∀ e, O.DemandDart m e → w e = w' e) : O.demandAt w m = O.demandAt w' m := by
  funext p
  cases p
  · simp only [demandAt, demandWidths, pairWidth, Function.comp_apply]
    exact congrArg (fun s => Cslib.ForMathlib.Fin.balancedBlockSize s _ _)
      (Finset.sum_congr rfl fun i _ => h _ (Or.inl ⟨i, rfl⟩))
  · exact h _ (Or.inr rfl)

end Geometry.BundleOrder

namespace ShrinkGrid

variable {K : Type*} [CommSemiring K] (S : ShrinkGrid K)
  {X T L : Type} [AddGroup T] {d : ℕ} {G : Geometry X T L d}
  {N : G.InputNetwork K} {first : Bool} {out : ℕ} {next : Equiv.Perm T}
  {term : G.PackedTerm N first out next}
  {X' T' L' : Type} [AddGroup T'] {d' : ℕ} {G' : Geometry X' T' L' d'}
  {N' : G'.InputNetwork K} {first' : Bool} {out' : ℕ} {next' : Equiv.Perm T'}
  {term' : G'.PackedTerm N' first' out' next'}
  (data : S.SelectedGridTerm N term) (data' : S.SelectedGridTerm N' term')
  {m : G.Motif} {m' : G'.Motif}

/-- The grid direction of a motif is fixed by its demand, even across geometries. -/
theorem SelectedGridTerm.direction_eq_of_demand
    (hd : term'.order.demandAt N'.width m' = term.order.demandAt N.width m) :
    data'.direction m' = data.direction m :=
  funext fun e => Fin.ext ((data'.direction_eq m' e).trans
    ((congrArg (fun old => gridDirection old S.resolution S.power e) hd).trans
      (data.direction_eq m e).symm))

/-- The selected supply widths of a motif are fixed by its demand and its numerical payload,
even across geometries. -/
theorem SelectedGridTerm.width_eq_of_demand
    (hd : term'.order.demandAt N'.width m' = term.order.demandAt N.width m)
    (hv : ∀ p, ((data'.choice m').val p).val = ((data.choice m).val p).val) :
    term'.width m' = term.width m := by
  rw [data'.width_eq, data.width_eq]
  funext e
  simp only [AdmittedPayload.width, hd, hv]

end ShrinkGrid

namespace BinaryLane.ShrinkVertexStep

open Geometry WidthNetwork

variable {K : Type*} [CommSemiring K] (S : ShrinkGrid K) {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B)

/-- **Output widths of a step are local.** The width of a numbered output dart reads only the
selected supply widths of the motif owning its slot. Padding slots have width zero. -/
private theorem outputWidth_eq {N N' : A.Network K}
    (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
    (term' : step.geometry.PackedTerm (step.inputNetwork N') step.layout out
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
    (e : Arc (n * 2 ^ tagBits (2 ^ j)) out r)
    (h : ∀ s m i, step.outputNumbering.edges.symm e = .inl ⟨s, m, i⟩ →
      term.width m = term'.width m) :
    (step.outputNumbering.network term.network).width e =
      (step.outputNumbering.network term'.network).width e := by
  change step.geometry.paddedWidth term.width (step.outputNumbering.edges.symm e) =
    step.geometry.paddedWidth term'.width (step.outputNumbering.edges.symm e)
  generalize step.outputNumbering.edges.symm e = a at h ⊢
  rcases a with ⟨s, m, i⟩ | p
  · simp only [paddedWidth, h s m i rfl]
  · rfl

/-- The output width of a numbered dart is fixed by the demand and the numerical payload of the
motif owning its slot. -/
theorem outputWidth_eq_of_choice {N N' : A.Network K}
    {term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j))))}
    {term' : step.geometry.PackedTerm (step.inputNetwork N') step.layout out
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j))))}
    (data : S.SelectedGridTerm (step.inputNetwork N) term)
    (data' : S.SelectedGridTerm (step.inputNetwork N') term')
    (e : Arc (n * 2 ^ tagBits (2 ^ j)) out r)
    (h : ∀ s m i, step.outputNumbering.edges.symm e = .inl ⟨s, m, i⟩ →
      term.order.demandAt (step.inputNetwork N).width m =
        term'.order.demandAt (step.inputNetwork N').width m ∧
      ∀ p, ((data.choice m).val p).val = ((data'.choice m).val p).val) :
    (step.outputNumbering.network term.network).width e =
      (step.outputNumbering.network term'.network).width e :=
  step.outputWidth_eq term term' e fun s m i hs =>
    data'.width_eq_of_demand S data (h s m i hs).1 (h s m i hs).2

/-- **Payloads are the stored rows.** If the payload of every motif is stored in its descriptor
row, two selections whose rows agree at a motif have the same numerical payload there. -/
theorem choice_val_eq_of_row {N N' : A.Network K}
    {term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j))))}
    {term' : step.geometry.PackedTerm (step.inputNetwork N') step.layout out
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j))))}
    (data : S.SelectedGridTerm (step.inputNetwork N) term)
    (data' : S.SelectedGridTerm (step.inputNetwork N') term') {R : ℕ}
    (row : Fin (bundleCount n j r * (3 * quarter (2 ^ j))) → Fin R)
    (words words' : PayloadTape R)
    (stored : ∀ i e, ((data.choice (step.motifAt i)).val e).val =
      words (row i) (supplyOrder.symm e))
    (stored' : ∀ i e, ((data'.choice (step.motifAt i)).val e).val =
      words' (row i) (supplyOrder.symm e))
    (m : step.geometry.Motif) (hrow : words (row (step.motifAt.symm m)) =
      words' (row (step.motifAt.symm m))) (p : Supply) :
    ((data.choice m).val p).val = ((data'.choice m).val p).val := by
  have h₁ := stored (step.motifAt.symm m) p
  have h₂ := stored' (step.motifAt.symm m) p
  rw [Equiv.apply_symm_apply] at h₁ h₂
  rw [h₁, h₂, hrow]

end BinaryLane.ShrinkVertexStep

end Cslib.Circuits.Frontier.ShrinkPacking
