/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.IncidenceContraction
public import CslibFrontier.Computability.GenericRAM.Native.HeavyBranchFold
import Mathlib.Data.List.GetD

/-!
# Coordinates of the incidence selection

The row descriptors name tests by their local position in a residue group. These positions
recover the original equation indices and distinguish the pairs of a shared block.

## Main definitions

* `Cslib.Circuits.Frontier.IncidenceNetwork.equationSelection` recovers the variable names
  selected by each original equation.
* `Cslib.Circuits.Frontier.IncidenceNetwork.equationWeight` multiplies their parity
  coefficients by the weight of the variables outside the selection.

## Main results

* `Cslib.Circuits.Frontier.IncidenceNetwork.sum_blockChoiceWeight_eq_sum_equationWeight`
  removes the grouping into rows and columns while preserving the degree cap.
* `Cslib.Circuits.Frontier.IncidenceNetwork.sum_equationWeight_eq_incidenceSum` identifies
  this sum with the original finite-coordinate incidence expansion.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Lemma D.2, pp. 54–57.
-/

public section

namespace Cslib.Circuits.Frontier.IncidenceNetwork

open Cslib.Complexity Cslib.BitString Cslib.GenericRAM.HeavyBranchFold Finset
open Cslib.ForMathlib.Finset (prodFiber)
open List (residueIndex residueIndex_mod bijective_residueIndex)

/-- The precise block containing a local incidence. Membership in a block records both its test
position and the variable's residue. -/
theorem mem_pairInc_iff {J : ℕ} (sys : List (List (List ℕ))) (g h : Fin J) (p : ℕ × ℕ) :
    p ∈ pairInc J sys g h ↔ ∃ ht : p.1 < (List.residueClass J sys.length g).length,
      p.2 ∈ equationVars (sys.get (residueIndex ⟨g, ⟨p.1, ht⟩⟩)) ∧ p.2 % J = h.val := by
  rcases p with ⟨t, v⟩
  simp only [pairInc, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq,
    List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff, Prod.exists, Prod.mk.injEq]
  refine ⟨fun ⟨_, _, ⟨ht, hi⟩, _, ⟨hv, hmod⟩, rfl, rfl⟩ => ⟨ht, ?_, hmod⟩,
    fun ⟨ht, hv, hmod⟩ => ⟨(List.residueClass J sys.length g)[t], t, ⟨ht, rfl⟩, v, ⟨?_, hmod⟩,
      rfl, rfl⟩⟩
  · rw [← hi, List.getD_eq_getElem _ _ (show (List.residueClass J sys.length g)[t] < sys.length from
      (residueIndex ⟨g, ⟨t, ht⟩⟩).isLt)] at hv
    exact hv
  · rwa [List.getD_eq_getElem _ _ (show (List.residueClass J sys.length g)[t] < sys.length from
      (residueIndex ⟨g, ⟨t, ht⟩⟩).isLt)]

/-- Read the variables selected for each original equation from its row and local position. -/
noncomputable def equationSelection {J : ℕ} (hJ : 0 < J) (sys : List (List (List ℕ)))
    (S : Fin (J * J) → Finset (ℕ × ℕ)) (i : Fin sys.length) : Finset ℕ :=
  let p := (Equiv.ofBijective _ (bijective_residueIndex hJ sys.length)).symm i
  prodFiber (rowSelection S p.1) p.2.val

theorem equationSelection_residueIndex {J : ℕ} (hJ : 0 < J) (sys : List (List (List ℕ)))
    (S : Fin (J * J) → Finset (ℕ × ℕ))
    (p : (g : Fin J) × Fin (List.residueClass J sys.length g).length) :
    equationSelection hJ sys S (residueIndex p) = prodFiber (rowSelection S p.1) p.2.val := by
  dsimp only [equationSelection]
  rw [show residueIndex p = (Equiv.ofBijective _ (bijective_residueIndex hJ sys.length)) p from rfl,
    Equiv.symm_apply_apply]

private def belongsToEquation {J : ℕ} (sys : List (List (List ℕ)))
    (U : Fin sys.length → Finset ℕ) (g : Fin J) (p : ℕ × ℕ) : Prop :=
  ∃ ht : p.1 < (List.residueClass J sys.length g).length,
    p.2 ∈ U (residueIndex ⟨g, ⟨p.1, ht⟩⟩)

/-- Distribute selected equation variables back to their (row group, column group) blocks. -/
noncomputable def blockSelection {J : ℕ} (sys : List (List (List ℕ)))
    (U : Fin sys.length → Finset ℕ) (b : Fin (J * J)) : Finset (ℕ × ℕ) :=
  open scoped Classical in
  (blockScope J sys b).filter (belongsToEquation sys U (finProdFinEquiv.symm b).1)

theorem mem_blockSelection_pair {J : ℕ} (sys : List (List (List ℕ))) (U : Fin sys.length → Finset ℕ)
    (g h : Fin J) (p : ℕ × ℕ) :
    p ∈ blockSelection sys U (finProdFinEquiv (g, h)) ↔
      ∃ ht : p.1 < (List.residueClass J sys.length g).length,
        p.2 ∈ equationVars (sys.get (residueIndex ⟨g, ⟨p.1, ht⟩⟩)) ∧
        p.2 % J = h.val ∧ p.2 ∈ U (residueIndex ⟨g, ⟨p.1, ht⟩⟩) := by
  simp only [blockSelection, belongsToEquation, Equiv.symm_apply_apply, mem_filter, blockScope_pair,
    List.mem_toFinset, mem_pairInc_iff]
  grind

private theorem mem_of_subset_blockScope {J : ℕ} {sys : List (List (List ℕ))}
    {S : Fin (J * J) → Finset (ℕ × ℕ)} (hS : ∀ b, S b ⊆ blockScope J sys b)
    {g h : Fin J} {p : ℕ × ℕ} (hp : p ∈ S (finProdFinEquiv (g, h))) :
    ∃ ht : p.1 < (List.residueClass J sys.length g).length,
      p.2 ∈ equationVars (sys.get (residueIndex ⟨g, ⟨p.1, ht⟩⟩)) ∧ p.2 % J = h.val :=
  (mem_pairInc_iff sys g h p).1 (List.mem_toFinset.1 (blockScope_pair sys g h ▸ hS _ hp))

private theorem equationSelection_subset {J : ℕ} (hJ : 0 < J) (sys : List (List (List ℕ)))
    {S : Fin (J * J) → Finset (ℕ × ℕ)} (hS : ∀ b, S b ⊆ blockScope J sys b)
    (i : Fin sys.length) : equationSelection hJ sys S i ⊆ (equationVars (sys.get i)).toFinset := by
  obtain ⟨⟨g, t⟩, rfl⟩ := (bijective_residueIndex hJ sys.length).surjective i
  intro v hv
  obtain ⟨h, hh⟩ := by simpa [equationSelection_residueIndex, prodFiber, rowSelection] using hv
  exact List.mem_toFinset.2 (mem_of_subset_blockScope hS hh).choose_spec.1

theorem equationSelection_blockSelection {J : ℕ} (hJ : 0 < J) (sys : List (List (List ℕ)))
    {U : Fin sys.length → Finset ℕ} (hU : ∀ i, U i ⊆ (equationVars (sys.get i)).toFinset) :
    equationSelection hJ sys (blockSelection sys U) = U := by
  funext i
  obtain ⟨⟨g, t⟩, rfl⟩ := (bijective_residueIndex hJ sys.length).surjective i
  ext v
  simp only [equationSelection_residueIndex, prodFiber, mem_preimage, rowSelection, mem_biUnion,
    mem_univ, true_and, mem_blockSelection_pair]
  exact ⟨fun ⟨_, _, _, _, hv⟩ => hv,
    fun hv => ⟨⟨v % J, Nat.mod_lt _ hJ⟩, t.isLt, List.mem_toFinset.mp (hU _ hv), rfl, hv⟩⟩

theorem blockSelection_equationSelection {J : ℕ} (hJ : 0 < J) (sys : List (List (List ℕ)))
    {S : Fin (J * J) → Finset (ℕ × ℕ)} (hS : ∀ b, S b ⊆ blockScope J sys b) :
    blockSelection sys (equationSelection hJ sys S) = S := by
  funext b
  obtain ⟨⟨g, h⟩, rfl⟩ := finProdFinEquiv.surjective b
  ext p
  simp only [mem_blockSelection_pair, equationSelection_residueIndex, prodFiber, mem_preimage,
    rowSelection, mem_biUnion, mem_univ, true_and]
  refine ⟨fun ⟨_, _, hmod, h', hh'⟩ => ?_, fun hp => ?_⟩
  · have ⟨_, _, hmod'⟩ := mem_of_subset_blockScope hS hh'
    rwa [show h' = h from Fin.ext (hmod'.symm.trans hmod)] at hh'
  · obtain ⟨ht, hvar, hmod⟩ := mem_of_subset_blockScope hS hp
    exact ⟨ht, hvar, hmod, h, hp⟩

/-- Changing from the block coordinates of the network to the equation coordinates
of the algebraic expansion preserves the total number of incidences. -/
theorem sum_card_equationSelection {J : ℕ} (hJ : 0 < J) (sys : List (List (List ℕ)))
    {S : Fin (J * J) → Finset (ℕ × ℕ)} (hS : ∀ b, S b ⊆ blockScope J sys b) :
    ∑ i, #(equationSelection hJ sys S i) = ∑ b, #(S b) := by
  classical
  rw [← (Equiv.ofBijective _ (bijective_residueIndex hJ sys.length)).sum_comp,
    ← finProdFinEquiv.sum_comp, Fintype.sum_sigma, Fintype.sum_prod_type]
  refine sum_congr rfl fun g _ => ?_
  have hfib (t : ℕ) : #(prodFiber (rowSelection S g) t) = #((rowSelection S g).filter (·.1 = t)) :=
    (card_preimage _ _ _).trans (congrArg Finset.card (ext fun ⟨_, _⟩ => by simp [eq_comm]))
  simp only [Equiv.ofBijective_apply, equationSelection_residueIndex, hfib]
  rw [Fin.sum_univ_eq_sum_range (fun t => #((rowSelection S g).filter (·.1 = t))),
    ← card_eq_sum_card_fiberwise (f := Prod.fst)
    (t := range (List.residueClass J sys.length g).length) fun p hp => by
      obtain ⟨h, _, hh⟩ := mem_biUnion.mp hp
      exact mem_range.mpr (mem_of_subset_blockScope hS hh).choose]
  exact card_biUnion fun h _ h' _ hne => disjoint_left.mpr fun p hp hp' =>
    hne (Fin.ext ((mem_of_subset_blockScope hS hp).choose_spec.2.symm.trans
      (mem_of_subset_blockScope hS hp').choose_spec.2))

private theorem variable_selected_iff {J : ℕ} (hJ : 0 < J) (sys : List (List (List ℕ)))
    {S : Fin (J * J) → Finset (ℕ × ℕ)} (hS : ∀ b, S b ⊆ blockScope J sys b)
    (h : Fin J) (v : ℕ) (hv : v % J = h.val) :
    v ∈ (univ.biUnion fun g : Fin J => S (finProdFinEquiv (g, h))).image Prod.snd ↔
      ∃ i, v ∈ equationSelection hJ sys S i := by
  simp only [mem_image, mem_biUnion, mem_univ, true_and]
  refine ⟨fun ⟨⟨t, v'⟩, ⟨g, hp⟩, hvv⟩ => ?_, fun ⟨i, hi⟩ => ?_⟩
  · subst hvv
    refine ⟨residueIndex ⟨g, ⟨t, (mem_of_subset_blockScope hS hp).choose⟩⟩, ?_⟩
    simpa [equationSelection_residueIndex, prodFiber, rowSelection] using ⟨h, hp⟩
  · obtain ⟨⟨g, t⟩, rfl⟩ := (bijective_residueIndex hJ sys.length).surjective i
    obtain ⟨h', hp⟩ := by simpa [equationSelection_residueIndex, prodFiber, rowSelection] using hi
    have hEq : h' = h := Fin.ext ((mem_of_subset_blockScope hS hp).choose_spec.2.symm.trans hv)
    exact ⟨(t.val, v), ⟨g, hEq ▸ hp⟩, rfl⟩

/-- The ungrouped product of incidence coefficients and the weight for variables not selected
by any original equation. Variable names in the sparse input are natural numbers. -/
noncomputable def equationWeight (P ℓ n : ℕ) (sys : List (List (List ℕ)))
    (U : Fin sys.length → Finset ℕ) : GaloisRingArith.Ring P (truncFl ℓ) :=
  truncRingHom P ℓ (∏ i, parityCoeff ℓ (((sys.get i).map List.toFinset).toFinset) (U i)) *
    ∏ v : Fin n, if ∃ i, v.val ∈ U i then 1 else 2

/-- The grouped and ungrouped incidence weights agree pointwise under the coordinate change. -/
theorem blockChoiceWeight_eq_equationWeight {J : ℕ} (hJ : 0 < J) (P ℓ n : ℕ)
    (sys : List (List (List ℕ))) {S : Fin (J * J) → Finset (ℕ × ℕ)}
    (hS : ∀ b, S b ⊆ blockScope J sys b) :
    blockChoiceWeight P ℓ J n sys S = equationWeight P ℓ n sys (equationSelection hJ sys S) := by
  classical
  rw [blockChoiceWeight, equationWeight]
  congr 1
  · rw [map_prod, ← (Equiv.ofBijective _ (bijective_residueIndex hJ sys.length)).prod_comp,
      Fintype.prod_sigma]
    refine prod_congr rfl fun g _ => ?_
    simp only [Equiv.ofBijective_apply, equationSelection_residueIndex, rowFactor, map_prod,
      prod_range]
    refine prod_congr rfl fun t _ => ?_
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map,
      List.getD_eq_getElem _ _ (show (List.residueClass J sys.length g)[t.val] < sys.length from
        (residueIndex ⟨g, t⟩).isLt)]
    rfl
  · rw [← (Equiv.ofBijective _ (bijective_residueIndex hJ n)).prod_comp, Fintype.prod_sigma]
    refine prod_congr rfl fun h _ => ?_
    have hnd : (List.residueClass J n h).Nodup := List.nodup_range.filter _
    rw [columnFactor, List.prod_toFinset _ hnd]
    conv_lhs => rw [← List.ofFn_get (List.residueClass J n h), List.map_ofFn, List.prod_ofFn]
    exact prod_congr rfl fun t _ => if_congr
      (variable_selected_iff hJ sys hS h _ (residueIndex_mod ⟨h, t⟩)) rfl rfl

/-- Summing over block subsets with a total cap is the same as summing over subsets of
each original equation's scope with the same cap. -/
theorem sum_blockChoiceWeight_eq_sum_equationWeight {J : ℕ} (hJ : 0 < J) (P ℓ n K : ℕ)
    (sys : List (List (List ℕ))) :
    (∑ S ∈ Fintype.piFinset (fun b => (blockScope J sys b).powerset) with ∑ b, #(S b) ≤ K,
      blockChoiceWeight P ℓ J n sys S) =
    ∑ U ∈ Fintype.piFinset (fun i => (equationVars (sys.get i)).toFinset.powerset)
        with ∑ i, #(U i) ≤ K, equationWeight P ℓ n sys U := by
  classical
  refine sum_nbij' (equationSelection hJ sys) (blockSelection sys) ?_ ?_ ?_ ?_ ?_ <;>
    intro X hX <;>
    simp only [mem_filter, Fintype.mem_piFinset, mem_powerset] at hX ⊢
  · exact ⟨equationSelection_subset hJ sys hX.1,
      (sum_card_equationSelection hJ sys hX.1).le.trans hX.2⟩
  · have hbs : ∀ b, blockSelection sys X b ⊆ blockScope J sys b := fun _ => filter_subset _ _
    refine ⟨hbs, ?_⟩
    rw [← sum_card_equationSelection hJ sys hbs, equationSelection_blockSelection hJ sys hX.1]
    exact hX.2
  · exact blockSelection_equationSelection hJ sys hX.1
  · exact equationSelection_blockSelection hJ sys hX.1
  · exact blockChoiceWeight_eq_equationWeight hJ P ℓ n sys hX.1

/-- When every listed variable is in range, forgetting the bounds on the variable names
identifies the ungrouped sum with the finite-coordinate incidence expansion. -/
theorem sum_equationWeight_eq_incidenceSum (P ℓ n K : ℕ) (sys : List (List (List ℕ)))
    (hvars : ∀ eq ∈ sys, ∀ m ∈ eq, ∀ v ∈ m, v < n) :
    (∑ U ∈ Fintype.piFinset (fun i => (equationVars (sys.get i)).toFinset.powerset)
        with ∑ i, #(U i) ≤ K, equationWeight P ℓ n sys U) =
    truncRingHom P ℓ (incidenceSum
      (fun i => equationScope (toFinsetEquation n (sys.get i)))
      (fun i => parityCoeff ℓ (toFinsetEquation n (sys.get i))) K) := by
  classical
  let lift (S : Fin sys.length → Finset (Fin n)) (i : Fin sys.length) := (S i).image Fin.val
  have hv (i : Fin sys.length) := hvars _ (List.get_mem sys i)
  have hinj : Function.Injective lift := fun _ _ h => funext fun i =>
    image_injective Fin.val_injective (congrFun h i)
  simp_rw [← image_equationScope_toFinsetEquation (hv _), powerset_image]
  rw [Fintype.piFinset_image, filter_image, sum_image (g := lift) hinj.injOn, incidenceSum, map_sum]
  refine sum_congr (filter_congr fun S _ => by simp [card_image_of_injective _ Fin.val_injective])
    fun S _ => ?_
  rw [equationWeight, map_mul, map_incidenceWeight]
  refine congrArg₂ (· * ·) (congrArg _ (prod_congr rfl fun i _ => ?_))
    (prod_congr rfl fun v _ => ?_)
  · rw [← image_toFinsetEquation_val (hv i), parityCoeff_image Fin.val_injective]
  · simp [lift, Fin.val_inj]

end Cslib.Circuits.Frontier.IncidenceNetwork
