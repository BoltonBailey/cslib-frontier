/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PortRefreshStep
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedContraction

/-!
# Reading a refresh port from its announced arc widths

At a fixed port, successful labels determine the original demand, even when
the selector words differ. For each admitted payload, the grouped contraction
sums products of these local values over the actual announced arc words.
-/

@[expose] public section

namespace Cslib.RotationMap

open PartyTensor Circuits.Frontier.Compressor Circuits.Frontier.PortRefresh

variable {V D K : Type} [Fintype V] [DecidableEq V] (G : RotationMap V D)

/-- The exact data used by a selected refresh port table, with its admitted physical widths. -/
structure PortTemplate (old : RefreshTie V → ℕ)
    (announced : V × D → ℕ) (K : Type) where
  /-- An enumeration of the outgoing slots. -/
  finite : Fintype D
  /-- Distinguished outgoing slot whose header is packed. -/
  anchor : D
  /-- Width of one selector code. -/
  headerWidth : ℕ
  /-- Number of copies in the admitted term. -/
  copies : ℕ
  /-- Base demand width vector from the fixed grid direction. -/
  base : RefreshTie V → ℕ
  /-- The actual fixed table at this direction. -/
  table : RefreshTable G base K
  /-- The original demand fits the corresponding padded copy string. -/
  fits : ∀ a, old a ≤ ∑ _ : Fin copies, base a
  /-- The public announced payload of every arc, including nonincident arcs. -/
  payload : V × D → ℕ
  /-- The admitted total width, including the repeated header. -/
  width_eq : ∀ e, announced e = copies * headerWidth + payload e

namespace PortTemplate

variable {G} {old : RefreshTie V → ℕ} {announced : V × D → ℕ}
  (T : G.PortTemplate old announced K)

/-- Encode the fixed base table as the alphabet of scalar references at this region. -/
def parameters : LocalMapParameters K :=
  ⟨T.copies, T.table.PortParameter,
    fun a => T.table.entry a.term a.port a.demand a.supply⟩

/-- Turn the physical argument words into the actual selected scalar references. -/
def select (v : V) (demand : WireEnds tieSrc tieDst old v)
    (bits : (e : G.PortArcs v) → BitString (announced e.val)) :
    Option (Fin T.parameters.copies → T.parameters.Parameter) :=
  letI := T.finite
  T.table.portParameterLabelsAt (u := T.copies) T.anchor old T.payload v
    (fun e => T.width_eq e.val ▸ bits e) demand

/-- A successful list of labels determines the demand at the port. The two incident
word families need not be assumed equal. -/
theorem demand_eq_of_select_eq_some (v : V) {x y : WireEnds tieSrc tieDst old v}
    {b c : (e : G.PortArcs v) → BitString (announced e.val)}
    {labels : Fin T.parameters.copies → T.parameters.Parameter}
    (hx : T.select v x b = some labels) (hy : T.select v y c = some labels) : x = y := by
  let := T.finite
  unfold select RefreshTable.portParameterLabelsAt RefreshTable.portParameterLabels at hx hy
  obtain ⟨f, _, rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨g, _, h⟩ := Option.map_eq_some_iff.mp hy
  funext a j
  apply (Circuits.Frontier.SixPartyLayout.zeroExtend_slices_eq_iff (T.fits a)).mp
  intro i
  have hi := congrFun h i
  injection hi with _ _ hd
  simpa only [demandSlice, Function.update_self] using congrFun (congrFun hd.symm a) j

/-- Only the demand at this port matters when evaluating the physical map on a global
assignment. Failed checks contribute zero. -/
theorem portMap_eq_value [CommMonoid K] [Zero K] (y : (v : V) → WireEnds tieSrc tieDst old v)
    (v : V) (bits : (e : G.PortArcs v) → BitString (announced e.val)) :
    letI := T.finite
    G.portMap (u := T.copies) (s := T.headerWidth) T.anchor T.table.width T.payload
      (fun i k j => T.table.entry k j (demandSlice (u := T.copies) tieSrc tieDst old T.base
        y i j)) v (fun e => T.width_eq e.val ▸ bits e) =
      T.parameters.value (T.select v (y v) bits) := by
  let := T.finite
  rw [T.table.portMap_eq_evalEntry]
  unfold select parameters RefreshTable.portParameterLabelsAt RefreshTable.portParameterLabels
  have localize (i : Fin T.copies) :
      demandSlice tieSrc tieDst old T.base
        (Function.update (fun _ _ _ _ => false) v (y v)) i v =
      demandSlice tieSrc tieDst old T.base y i v := by
    funext a j
    simp only [demandSlice, Function.update_self]
  simp only [localize]
  rfl

section Admitted

variable {n : ℕ} [Fintype D] {H : RotationMap (Fin n) D}
  {w base : RefreshTie (Fin n) → ℕ} {d₀ A u s : ℕ} {rate : ℚ}
  (S : RefreshTable H base K) (anchor : D) (fits : ∀ a, w a ≤ ∑ _ : Fin u, base a)
  (p : BundlePlan.Admitted (D := D) w d₀ rate A u s S.bound)

/-- Install the table and payload selected by a refresh step, at its exact arc widths. -/
def ofAdmitted : H.PortTemplate w p.arcWidth K :=
  ⟨inferInstance, anchor, s, u, base, S, fits, fun e => (p.val e).val, fun _ => rfl⟩

/-- The grouped contraction for an admitted payload reads the selected scalar entries
on shared words of the admitted widths. -/
theorem grouped_eq_sum_value [DecidableEq D] [CommSemiring K]
    (y : (v : Fin n) → WireEnds tieSrc tieDst w v) :
    let T := ofAdmitted S anchor fits p
    S.grouped anchor w u s y (fun e => (p.val e).val) =
      ∑ z : (e : Fin n × D) → BitString (p.arcWidth e),
        ∏ v, T.parameters.value (T.select v (y v) fun e => z e.val) := by
  refine Finset.sum_congr rfl fun z _ => Finset.prod_congr rfl fun v _ => ?_
  exact (ofAdmitted S anchor fits p).portMap_eq_value y v (fun e => z e.val)

end Admitted

end PortTemplate

end Cslib.RotationMap
