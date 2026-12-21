/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryNetworkRefresh
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.RefreshLocalRecords
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.AddressedContraction
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedFieldBounds

/-!
# Addressed and prepared records of a numbered refresh term

Both evaluations use the original tensor at the unique old vertex and a single local map.
The addressed evaluation reads each field at its physical key. The prepared contraction
also records the words needed by later stages. A kernel bound on the restored arcs
alone suffices for every prepared word.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open Finset PartyTensor PortRefresh RotationMap

variable {K D : Type} [CommSemiring K] {n p r d₀ pad : ℕ}
  {L : Level n (2 ^ p) (p + r)} {N : L.Network K}
  {ports : RotationMap (Fin (2 ^ p)) D} {hn : 2 ≤ 2 ^ p}
  {nl : ∀ v i, ports.neighbor v i ≠ v} {slots : Slot D pad ≃ Fin d₀}
  (t : (plan L N).PortTerm (G := ports) (K := K))
  (v : Fin (n * 2 ^ p) × BitString r)

/-- Independent half-wires of the original tensor at the physical port. -/
abbrev HiddenArguments :=
  (plan L N).Half ((output L ports hn nl slots).nodes.symm v)

/-- The immediate refresh address family at the selected physical port. -/
abbrev Records := ports.RefreshRecord pad (finProdFinEquiv.symm v.1).2

/-- Read the numbered half-fields before assembling the old tensor or a dense tie. -/
private def addressedHalves (reads : ContractionReads (Records (ports := ports) (pad := pad) v) K)
    (h : HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots) v) :
    HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots) v :=
  ⟨fun j => reads.field (.half 0 j) _ (h.1 j),
    fun j => reads.field (.half 1 j) _ (h.2 j)⟩

/-- Read the actual grouped table with addressed external, tie, and expander fields. -/
private def addressedMap (reads : ContractionReads (Records (ports := ports) (pad := pad) v) K)
    (h : HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots) v)
    (z : BundlePlan.PortArguments t ((output L ports hn nl slots).nodes.symm v)) : K :=
  let physical := (output L ports hn nl slots).nodes.symm v
  let out := reads.field (.bundle 0) _ z.out
  let inc := reads.field (.bundle 1) _ z.inc
  let ends := (plan L N).localEnds physical h out inc
  reads.scalar .localMap (t.entry physical
    (fun e i => reads.field (.tie e i) _ (ends e i))
    (fun e => reads.field (.arc e) _ (z.internal e)))

/-- Evaluate the selected restored tensor using the immediate physical record keys. -/
noncomputable def addressedTerm :
    AddressedEvaluation N (termNetwork L N hn nl slots t) (vertices n p r)
      (Records (ports := ports) (pad := pad)) where
  read v old reads bits :=
    let z := incidentArguments L N hn nl slots t v bits
    ∑ h : HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots) v,
      let oldBits := addressedHalves v reads h
      old (original (n := n) (p := p) (r := r) v) (originalArguments L N hn nl slots v oldBits) *
        addressedMap t v reads oldBits z
  correct v bits := termEvaluation_eq L N hn nl slots t v bits

/-- Prepare every field addressed at a restored port from its literal inputs. -/
@[expose] noncomputable def prepareWord
    (h : HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots) v)
    (bits : (e : Arc (n * 2 ^ p) d₀ r) →
      BitString ((termNetwork L N hn nl slots t).width e)) :
    Records (ports := ports) (pad := pad) v → Option PreparedWord :=
  let z := incidentArguments L N hn nl slots t v bits
  let physical := (output L ports hn nl slots).nodes.symm v
  let network := L.refresh ports hn nl slots
  fun key => match key with
  | .localMap => none
  | .bundle side => if side = 0 then some ⟨_, z.out⟩ else some ⟨_, z.inc⟩
  | .half side slot => if side = 0 then some ⟨_, h.1 slot⟩ else some ⟨_, h.2 slot⟩
  | .restored side slot =>
    if side = 0 then some ⟨_, bits ((v.1, slots slot), v.2)⟩
    else some ⟨_, bits (network.route.symm ((v.1, slots slot), v.2))⟩
  | .tie e j =>
    some ⟨_, (plan L N).localEnds physical h z.out z.inc e j⟩
  | .arc e => some ⟨_, z.internal e⟩

/-- Fix the hidden old half-wires and prepare the actual grouped refresh t. -/
@[expose] noncomputable def preparedTerm :
    PreparedContraction N (termNetwork L N hn nl slots t) (vertices n p r)
      (Records (ports := ports) (pad := pad)) where
  Hidden v := HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots) v
  hiddenFinite _ := inferInstance
  Map _ := Unit
  mapFinite _ := inferInstance
  mapAddress _ _ := .localMap
  oldAssignment v h _ _ := originalArguments L N hn nl slots v h
  mapValue v h bits _ := t.mapFactor _ h (incidentArguments L N hn nl slots t v bits)
  mapParameters v _ := (t.template ((output L ports hn nl slots).nodes.symm v).1).parameters
  selectParameters v h bits _ :=
    let physical := (output L ports hn nl slots).nodes.symm v
    let a := incidentArguments L N hn nl slots t v bits
    (t.template physical.1).select physical.2
      ((plan L N).localEnds physical h a.out a.inc) a.internal
  mapValue_eq _ _ _ _ := rfl
  prepare v := prepareWord t v
  correct v bits := tensor_eq_sum L N hn nl slots t v bits

section

variable (L N hn nl slots)

/-- The prepared refresh records have at most the maximum width of the
restored darts. Every old half-wire lies inside one of their bundles. -/
theorem prepareWord_width_le {maximum : ℕ}
    (newWidths : ∀ a, (termNetwork L N hn nl slots t).width a ≤ maximum)
    (v : Fin (n * 2 ^ p) × BitString r)
    (hidden : HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots) v)
    (bits : (e : Arc (n * 2 ^ p) d₀ r) →
      BitString ((termNetwork L N hn nl slots t).width e))
    (key : Records (ports := ports) (pad := pad) v) :
    ((prepareWord t v hidden bits key).getD ⟨0, Fin.elim0⟩).1 ≤ maximum := by
  let old := plan L N
  let numbered := output L ports hn nl slots
  let physical := numbered.nodes.symm v
  have hRestored (a : (_ × Fin (2 ^ p)) × Slot D pad) :
      old.slotWidth t.width a ≤ maximum := by
    have bound := newWidths (numbered.edges a)
    change old.slotWidth t.width (numbered.edges.symm (numbered.edges a)) ≤ maximum at bound
    rw [Equiv.symm_apply_apply] at bound
    exact bound
  have hOld (e) (i) : old.width e i ≤ maximum :=
    (Finset.single_le_sum (f := old.width e) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans (hRestored (e, .inl ()))
  rcases key with _ | side | ⟨side, slot⟩ | ⟨side, slot⟩ | ⟨tie, half⟩ | a
  · exact Nat.zero_le _
  · simp only [prepareWord]
    split
    · exact hRestored (physical, .inl ())
    · exact hRestored (old.base.symm physical, .inl ())
  · simp only [prepareWord]
    split
    · exact hOld (physical.1, slot) physical.2
    · exact hOld (old.base.symm (physical.1, slot)) _
  · simp only [prepareWord]
    split
    · exact newWidths ((v.1, slots slot), v.2)
    · exact newWidths ((L.refresh ports hn nl slots).route.symm ((v.1, slots slot), v.2))
  · exact old.blockWidth_le hOld physical.1 tie
  · exact hRestored (BundlePlan.internalArc physical.1 a.val)

/-- The actual restored-wire kernel envelope also bounds every prepared
record of this refresh evaluator. -/
theorem preparedTerm_boundsFieldWidths {growth : ℕ}
    (kernel : Compressor.KernelWidthHistory N.width
      (termNetwork L N hn nl slots t).width growth) :
    (preparedTerm (hn := hn) (nl := nl) (slots := slots) t).BoundsFieldWidths growth := by
  intro width positive incoming v hidden bits key
  have outgoing := (kernel.bounds width positive incoming).1
  simp only [PreparedContraction.sourceWord, preparedTerm]
  exact prepareWord_width_le L N hn nl slots t
    (fun e => (Nat.le_succ _).trans (outgoing e)) v hidden bits key

end

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
