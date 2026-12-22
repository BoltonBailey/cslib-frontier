/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeRefreshSelector
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftNumbering
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftRefreshDemand
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftRefreshWidths

/-!
# Refresh selectors under lane translation

The field and demand comparisons fix all physical reads. Matching the
template at the chosen region then fixes the number of copies and the
scalar table, including the addresses of its labels.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open Recipe PortRefresh RotationMap SixPartyLayout

private theorem template_eq {K D : Type} {n : ℕ} {G : RotationMap (Fin n) D}
    {w w' : RefreshTie (Fin n) → ℕ} {u u' : Fin n × D → ℕ}
    {T : G.PortTemplate w u K} {T' : G.PortTemplate w' u' K}
    (hw : w' = w) (hu : u' = u) (ht : HEq T' T) (v : Fin n)
    {m tc b : ℕ} (inc : Fin m ≃ G.PortArcs v)
    (ties : Fin tc ≃ RefreshTable.TieEnd v) (dirs : D ≃ Fin b)
    (number : K → ℕ) :
    T'.base = T.base ∧ ∀ (supply : List (List Src)) (chunks : ℕ → List Src),
    SelectorMap.tabulatedPort T' v (fun x => number (T'.parameters.scalar x)) inc ties dirs
      supply (List.ofFn fun i : Fin T'.copies => chunks i) =
    SelectorMap.tabulatedPort T v (fun x => number (T.parameters.scalar x)) inc ties dirs
      supply (List.ofFn fun i : Fin T.copies => chunks i) := by
  subst w' u'
  rw [eq_of_heq ht]
  exact ⟨rfl, fun _ _ => rfl⟩

variable {K D : Type} {n p r d₀ pad : ℕ}
  (L : Level n (2 ^ p) (p + r)) {N N' : L.Network K}
  (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
  (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
  (v : Fin (n * 2 ^ p) × BitString r) (t : BitString r)

local notation "here" => Equiv.symm (Numbering.nodes (output L ports hn nl slots)) v

local notation "here'" => Equiv.symm (Numbering.nodes (output L ports hn nl slots)) (shiftNum t v)

variable {term : (plan L N).PortTerm (G := ports) (K := K)}
  {term' : (plan L N').PortTerm (G := ports) (K := K)}

variable {count : ℕ} (order : Records (ports := ports) (pad := pad) v ≃ Fin count)

variable {m tc b : ℕ}
  (inc : Fin m ≃ ports.PortArcs (finProdFinEquiv.symm v.1).2)
  (ties : Fin tc ≃ RefreshTable.TieEnd (finProdFinEquiv.symm v.1).2)
  (dirs : D ≃ Fin b)

local notation "T" => BundlePlan.PortTerm.template term (Prod.fst (here))
local notation "T'" => BundlePlan.PortTerm.template term' (Prod.fst (here'))

/-- The local template and incident widths determine the entire translated selector
when scalar values are numbered by the same function. -/
theorem refreshSelector_shift (number : K → ℕ)
    (region : ∀ k j,
      (plan L N').width (shiftNum t (here).1, k) j = (plan L N).width ((here).1, k) j ∧
      (plan L N').width ((base L).symm (shiftNum t (here).1, k)) j =
        (plan L N).width ((base L).symm ((here).1, k)) j)
    (internal : term'.width (shiftNum t (here).1) = term.width (here).1)
    (template : HEq (T') (T)) :
    refreshSelector L N' ports hn nl slots (shiftNum t v) term' order inc ties dirs
        (fun x => number ((T').parameters.scalar x)) =
      refreshSelector L N ports hn nl slots v term order inc ties dirs
        (fun x => number ((T).parameters.scalar x)) := by
  have hw : (plan L N').blockWidth (here').1 = (plan L N).blockWidth (here).1 :=
    blockWidth_shift_of_region L t (here).1 region
  obtain ⟨bases, table⟩ := template_eq hw internal template _ inc ties dirs number
  obtain ⟨fields, demands⟩ := refreshFields_demand_shift L ports hn nl slots v t
    (term := term) (term' := term') order ties region internal (fun q => congrFun bases _)
  unfold refreshSelector
  rw [fields]
  erw [funext demands]
  exact table _ (fun i => fieldSrc (refreshFields L N ports hn nl slots v term order)
    (demandPieces L N ports hn nl slots v term order ties i))

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
