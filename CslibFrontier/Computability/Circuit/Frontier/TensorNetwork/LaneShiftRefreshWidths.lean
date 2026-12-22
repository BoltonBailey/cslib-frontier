/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftRefresh
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryNetworkRefresh

/-!
# Lane translation of refresh widths

`planWidth_shift` and `blockWidth_shift` transport the two descriptions
of the input. With agreement on the selected expander widths,
`termNetwork_width_shift` transports every restored arc width.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open PortRefresh RotationMap

variable {K D : Type} {n p r d₀ pad : ℕ} (L : Level n (2 ^ p) (p + r)) (t : BitString r)
  {N N' : L.Network K}

/-- The bundle widths of a translated region, from the input widths. -/
theorem planWidth_shift (hw : ∀ a, N'.width (shiftNum (refreshLaneEmbed p r t) a) = N.width a)
    (y : Fin n × BitString r) (k j : Fin (2 ^ p)) :
    (plan L N').width (shiftNum t y, k) j = (plan L N).width (y, k) j := by
  obtain ⟨x, g⟩ := y
  change N'.width ((x, k), (portSplit p r).symm (j, g + t)) =
    N.width ((x, k), (portSplit p r).symm (j, g))
  rw [portSplit_symm_add_embed]
  exact hw ((x, k), (portSplit p r).symm (j, g))

/-- The input widths at one region and its inverse-base neighbors determine its block. -/
theorem blockWidth_shift_of_region (y : Fin n × BitString r)
    (region : ∀ k j,
      (plan L N').width (shiftNum t y, k) j = (plan L N).width (y, k) j ∧
      (plan L N').width ((base L).symm (shiftNum t y, k)) j =
        (plan L N).width ((base L).symm (y, k)) j) :
    (plan L N').blockWidth (shiftNum t y) = (plan L N).blockWidth y := by
  funext ⟨s, j, k⟩
  simp only [BundlePlan.blockWidth]
  split
  · exact (region k j).1
  · have perm : (plan L N').arrival ((plan L N').base.symm (shiftNum t y, k)) =
        (plan L N).arrival ((plan L N).base.symm (y, k)) :=
      (congrArg (arrival L) (base_symm_shiftNum L t (y, k))).trans
        (arrival_shiftNum L t ((base L).symm (y, k)))
    rw [perm]
    exact (region k _).2

/-- The block widths of a translated region, from the input widths. -/
theorem blockWidth_shift (hw : ∀ a, N'.width (shiftNum (refreshLaneEmbed p r t) a) = N.width a)
    (y : Fin n × BitString r) :
    (plan L N').blockWidth (shiftNum t y) = (plan L N).blockWidth y := by
  apply blockWidth_shift_of_region
  intro k j
  refine ⟨planWidth_shift L t hw y k j, ?_⟩
  rw [base_symm_shiftNum L t (y, k)]
  exact planWidth_shift L t hw _ _ _

variable {ports : RotationMap (Fin (2 ^ p)) D}
  (hn : 2 ≤ 2 ^ p) (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)

-- The restored slot is unchanged.
private theorem outputEdges_symm_shiftNum (a : Arc (n * 2 ^ p) d₀ r) :
    (output L ports hn nl slots).edges.symm (shiftNum t a) =
      let ((y, j), slot) := (output L ports hn nl slots).edges.symm a
      ((shiftNum t y, j), slot) :=
  rfl

variable [CommSemiring K]

/-- The restored widths of a translated level, from the input widths and
the translated expander widths. -/
theorem termNetwork_width_shift
    (hw : ∀ a, N'.width (shiftNum (refreshLaneEmbed p r t) a) = N.width a)
    (term : (plan L N).PortTerm (G := ports) (K := K))
    (term' : (plan L N').PortTerm (G := ports) (K := K))
    (hwidth : ∀ y, term'.width (shiftNum t y) = term.width y) (a : Arc (n * 2 ^ p) d₀ r) :
    (termNetwork L N' hn nl slots term').width (shiftNum t a) =
      (termNetwork L N hn nl slots term).width a := by
  change BundlePlan.slotWidth (plan L N') term'.width
      ((output L ports hn nl slots).edges.symm (shiftNum t a)) =
    BundlePlan.slotWidth (plan L N) term.width ((output L ports hn nl slots).edges.symm a)
  rw [outputEdges_symm_shiftNum]
  generalize (output L ports hn nl slots).edges.symm a = c
  obtain ⟨⟨y, j⟩, s⟩ := c
  rcases s with ⟨⟩ | i | q
  · exact Finset.sum_congr rfl fun k _ => planWidth_shift L t hw y j k
  · exact congrFun (hwidth y) (j, i)
  · rfl

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
