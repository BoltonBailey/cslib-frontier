/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.RefreshPhysicalSlots
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PortRefreshKernel

/-!
# Widths local to a refresh region

A region at an old vertex contains the widths of all its outgoing bundles and
the bundles arriving along the first plan. Equal routing and arrivals then fix
the old block widths. With equal internal widths there, the same region also
determines the width of any slot incident to a restored port.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.PortRefresh.BundlePlan

variable {X : Type*} {n : ℕ}

/-- The widths of the darts at the region of a port: the old darts leaving and entering its old
vertex. -/
def RegionWidthsAgree (P P' : BundlePlan X n) (x : X) : Prop :=
  ∀ k j, P.width (x, k) j = P'.width (x, k) j ∧
    P.width (P.base.symm (x, k)) j = P'.width (P.base.symm (x, k)) j

/-- The old block widths of a region read only the widths of its region. -/
theorem blockWidth_eq {P P' : BundlePlan X n} (hbase : P.base = P'.base)
    (harr : P.arrival = P'.arrival) {x : X} (hw : RegionWidthsAgree P P' x) :
    P.blockWidth x = P'.blockWidth x := by
  obtain ⟨b, a, w⟩ := P
  obtain ⟨b', a', w'⟩ := P'
  change b = b' at hbase
  change a = a' at harr
  subst hbase harr
  funext e
  obtain ⟨s, j, k⟩ := e
  simp only [blockWidth]
  split
  · exact (hw k j).1
  · exact (hw k _).2

variable {D : Type} {pad : ℕ} {G : RotationMap (Fin n) D} {P P' : BundlePlan X n}

/-- **A restored slot incident to a port reads only its region.** A restored dart leaving or
entering the port `y` has the same width in two plans that agree on the widths of the
region of `y` and on its expander widths. -/
theorem slotWidth_eq_of_incident {w w' : X → Fin n × D → ℕ}
    {y : X × Fin n} (hw : RegionWidthsAgree P P' y.1)
    (hwidth : w y.1 = w' y.1) (a : (X × Fin n) × Slot D pad)
    (ha : a.1 = y ∨ (PortRefresh.route P.base G (finRotate n) pad a).1 = y) :
    P.slotWidth w a = P'.slotWidth w' a := by
  obtain ⟨⟨x, j⟩, s⟩ := a
  rcases s with ⟨⟩ | i | q
  · change ∑ k, P.width (x, j) k = ∑ k, P'.width (x, j) k
    rcases ha with ha | ha
    · rw [show (x, j) = y from ha]
      exact Finset.sum_congr rfl fun k _ => (hw y.2 k).1
    · rw [show (x, j) = P.base.symm y from P.base.eq_symm_apply.mpr ha]
      exact Finset.sum_congr rfl fun k _ => (hw y.2 k).2
  · have hx : x = y.1 := by
      rcases ha with h | h <;> exact congrArg Prod.fst h
    change w x (j, i) = w' x (j, i)
    rw [hx, hwidth]
  · rfl

end Cslib.Circuits.Frontier.PortRefresh.BundlePlan
