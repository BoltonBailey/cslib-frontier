/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeRefresh
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftNumbering
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.RefreshNetworkContraction
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.RefreshTemplateLocality
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftRefreshDemand
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftRefreshPieces
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftRefreshWidths

/-!
# Refresh selectors under lane translation

The field and demand comparisons fix all physical reads. Matching the
template at the chosen region then fixes the number of copies and the
scalar table, including the addresses of its labels.

## Main results

* `refreshFields_selector_shift` compares field lists and selectors given matching templates.
* `refreshFields_selector_shift_of_indices` derives both comparisons from indexed grid data.
* `refreshRecipe_shift` also compares the hidden interval and the previous owner output.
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

/-- The local template and incident widths determine the translated fields and selector
when scalar values are numbered by the same function. -/
theorem refreshFields_selector_shift (number : K → ℕ)
    (region : ∀ k j,
      (plan L N').width (shiftNum t (here).1, k) j = (plan L N).width ((here).1, k) j ∧
      (plan L N').width ((base L).symm (shiftNum t (here).1, k)) j =
        (plan L N).width ((base L).symm ((here).1, k)) j)
    (internal : term'.width (shiftNum t (here).1) = term.width (here).1)
    (template : HEq (T') (T)) :
    refreshFields L N' ports hn nl slots (shiftNum t v) term' order =
        refreshFields L N ports hn nl slots v term order ∧
      refreshSelector L N' ports hn nl slots (shiftNum t v) term' order inc ties dirs
        (fun x => number ((T').parameters.scalar x)) =
      refreshSelector L N ports hn nl slots v term order inc ties dirs
        (fun x => number ((T).parameters.scalar x)) := by
  have hw : (plan L N').blockWidth (here').1 = (plan L N).blockWidth (here).1 :=
    blockWidth_shift_of_region L t (here).1 region
  obtain ⟨bases, table⟩ := template_eq hw internal template _ inc ties dirs number
  obtain ⟨fields, demands⟩ := refreshFields_demand_shift L ports hn nl slots v t
    (term := term) (term' := term') order ties region internal (fun q => congrFun bases _)
  refine ⟨fields, ?_⟩
  unfold refreshSelector
  rw [fields]
  erw [funext demands]
  exact table _ (fun i => fieldSrc (refreshFields L N ports hn nl slots v term order)
    (demandPieces L N ports hn nl slots v term order ties i))

/-- For terms on the same grid the incident widths, local grid direction and numerical
indices determine both the field list and the selector. -/
theorem refreshFields_selector_shift_of_indices [Fintype D]
    {d d' B s C C' : ℕ} {rate rate' : ℚ}
    {S : (z : RefreshTie (Fin (2 ^ p)) → Fin (B + 1)) →
      RefreshTable ports (fun a => s * (z a).val) K}
    {dir dir' : Fin n × BitString r → RefreshTie (Fin (2 ^ p)) → Fin (B + 1)}
    (ip : term.IndexedPayload d B s rate C) (ip' : term'.IndexedPayload d' B s rate' C')
    {anchor : D} (fg : term.FollowsGrid anchor S dir)
    (fg' : term'.FollowsGrid anchor S dir') (number : K → ℕ)
    (region : ∀ k j,
      (plan L N').width (shiftNum t (here).1, k) j = (plan L N).width ((here).1, k) j ∧
      (plan L N').width ((base L).symm (shiftNum t (here).1, k)) j =
        (plan L N).width ((base L).symm ((here).1, k)) j)
    (same : dir' (shiftNum t (here).1) = dir (here).1)
    (indices : ∀ e,
      ((ip'.indices (shiftNum t (here).1)).val e).val = ((ip.indices (here).1).val e).val) :
    refreshFields L N' ports hn nl slots (shiftNum t v) term' order =
        refreshFields L N ports hn nl slots v term order ∧
      refreshSelector L N' ports hn nl slots (shiftNum t v) term' order inc ties dirs
        (fun x => number ((T').parameters.scalar x)) =
      refreshSelector L N ports hn nl slots v term order inc ties dirs
        (fun x => number ((T).parameters.scalar x)) := by
  have hw : (plan L N').blockWidth (here').1 = (plan L N).blockWidth (here).1 :=
    blockWidth_shift_of_region L t (here).1 region
  obtain ⟨width, template⟩ := BundlePlan.PortTerm.template_heq_of_indexed
    ip' ip fg' fg _ _ hw same indices
  exact refreshFields_selector_shift L ports hn nl slots v t order inc ties dirs number
    region width template

/-- The entire refresh recipe is unchanged when the neighboring widths, the grid
direction and the numerical payload agree. The two admissions may use different
degree, rate and slack parameters. -/
theorem refreshRecipe_shift [Fintype D]
    {d d' B s C C' : ℕ} {rate rate' : ℚ}
    {S : (z : RefreshTie (Fin (2 ^ p)) → Fin (B + 1)) →
      RefreshTable ports (fun a => s * (z a).val) K}
    {dir dir' : Fin n × BitString r → RefreshTie (Fin (2 ^ p)) → Fin (B + 1)}
    (ip : term.IndexedPayload d B s rate C) (ip' : term'.IndexedPayload d' B s rate' C')
    {anchor : D} (fg : term.FollowsGrid anchor S dir)
    (fg' : term'.FollowsGrid anchor S dir') (number : K → ℕ)
    (region : ∀ k j,
      (plan L N').width (shiftNum t (here).1, k) j = (plan L N).width ((here).1, k) j ∧
      (plan L N').width ((base L).symm (shiftNum t (here).1, k)) j =
        (plan L N).width ((base L).symm ((here).1, k)) j)
    (same : dir' (shiftNum t (here).1) = dir (here).1)
    (indices : ∀ e,
      ((ip'.indices (shiftNum t (here).1)).val e).val = ((ip.indices (here).1).val e).val) :
    refreshRecipe L N' ports hn nl slots (shiftNum t v) term' order inc ties dirs
        (fun x => number ((T').parameters.scalar x)) =
      refreshRecipe L N ports hn nl slots v term order inc ties dirs
        (fun x => number ((T).parameters.scalar x)) := by
  obtain ⟨fields, selector⟩ := refreshFields_selector_shift_of_indices L ports hn nl slots v t
    order inc ties dirs ip ip' fg fg' number region same indices
  have hidden := hiddenWidth_shift L ports hn nl slots v t
    (blockWidth_shift_of_region L t (here).1 region)
  unfold refreshRecipe
  rw [fields, selector, hidden]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
