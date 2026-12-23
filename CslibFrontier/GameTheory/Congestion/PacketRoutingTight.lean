/-
Copyright (c) 2026 Sebastian Senge. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Senge
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Congestion.PacketRouting
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.NormNum

/-!
# A two-layer packet routing instance with ratio 7/5

The network `tightNetwork` has five links of transit time `1` from the source to the relay, and
links of transit times `1, 1, 4, 4, 4` from the relay to the sink. It is used by `11` packets.

* In the state `tightEquilibrium`, the packets spread evenly over the first links and alternate
  between the two short second links. Queues build up there until waiting for a short link takes as
  long as using a free long one. The state is a UFR equilibrium and the last packet arrives at
  time `7`.
* In the state `tightOptimum`, four packets each use the `k`-th link of both layers for `k = 0, 1`,
  and one packet does so for `k = 2, 3, 4`. The last packet arrives at time `5`, and no state is
  faster.

So the price of anarchy of FIFO packet routing on two-layer networks, for UFR equilibria and the
makespan, is at least `7/5`.

The packet routing game with FIFO is studied in [SchmandSchurenbergStrehler2025]. The instance is
original.

## Main definitions

* `Cslib.GameTheory.TwoLayerPacketNetwork.tightNetwork`
* `Cslib.GameTheory.TwoLayerPacketNetwork.tightEquilibrium`
* `Cslib.GameTheory.TwoLayerPacketNetwork.tightOptimum`

## Main results

* `Cslib.GameTheory.TwoLayerPacketNetwork.exists_isUFR_makespan_eq_seven_fifths_mul`: some two-layer
  network has a UFR equilibrium whose makespan is `7/5` times the minimum makespan.

## References

* [SchmandSchurenbergStrehler2025]
-/

public section

namespace Cslib.GameTheory.TwoLayerPacketNetwork

open Finset

/-- Five first links of transit time `1`, and second links of transit times `1, 1, 4, 4, 4`. -/
@[expose] def tightNetwork : TwoLayerPacketNetwork (Fin 5) (Fin 5) where
  firstTransit _ := 1
  secondTransit := ![1, 1, 4, 4, 4]
  one_le_firstTransit _ := le_rfl
  one_le_secondTransit := by decide

/-- The slow equilibrium: packet `i` takes the first link `i mod 5` and the second link
`i mod 2`. -/
@[expose] def tightEquilibrium (i : Fin 11) : Route (Fin 5) (Fin 5) where
  first := ![0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 0] i
  second := ![0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] i

/-- An optimal state: four packets on each of the routes `(0, 0)` and `(1, 1)`, and one packet on
each of the routes `(2, 2)`, `(3, 3)` and `(4, 4)`. -/
@[expose] def tightOptimum (i : Fin 11) : Route (Fin 5) (Fin 5) where
  first := ![0, 0, 0, 0, 1, 1, 1, 1, 2, 3, 4] i
  second := ![0, 0, 0, 0, 1, 1, 1, 1, 2, 3, 4] i

private theorem relayArrival_tightEquilibrium :
    tightNetwork.relayArrival tightEquilibrium = ![1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3] := by
  funext i
  rw [relayArrival_eq]
  revert i
  decide +kernel

private theorem relayDeparture_tightEquilibrium :
    tightNetwork.relayDeparture tightEquilibrium = ![1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6] := by
  change FIFOLink.departure (tightNetwork.relayArrival tightEquilibrium)
    (fun j => (tightEquilibrium j).second) = _
  rw [relayArrival_tightEquilibrium]
  refine (FIFOLink.departure_unique ?_).symm
  decide +kernel

private theorem sinkArrival_tightEquilibrium :
    tightNetwork.sinkArrival tightEquilibrium = ![2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7] := by
  funext i
  rw [sinkArrival, relayDeparture_tightEquilibrium]
  revert i
  decide +kernel

theorem makespan_tightEquilibrium : tightNetwork.makespan tightEquilibrium = 7 := by
  rw [makespan, sinkArrival_tightEquilibrium]
  decide +kernel

theorem isUFR_tightEquilibrium : tightNetwork.IsUFR tightEquilibrium := by
  apply isUFR_of_greedy
  · rw [relayArrival_tightEquilibrium]
    decide +kernel
  · rw [relayArrival_tightEquilibrium, relayDeparture_tightEquilibrium,
      sinkArrival_tightEquilibrium]
    decide +kernel

private theorem relayArrival_tightOptimum :
    tightNetwork.relayArrival tightOptimum = ![1, 2, 3, 4, 1, 2, 3, 4, 1, 1, 1] := by
  funext i
  rw [relayArrival_eq]
  revert i
  decide +kernel

private theorem relayDeparture_tightOptimum :
    tightNetwork.relayDeparture tightOptimum = ![1, 2, 3, 4, 1, 2, 3, 4, 1, 1, 1] := by
  change FIFOLink.departure (tightNetwork.relayArrival tightOptimum)
    (fun j => (tightOptimum j).second) = _
  rw [relayArrival_tightOptimum]
  refine (FIFOLink.departure_unique ?_).symm
  decide +kernel

private theorem sinkArrival_tightOptimum :
    tightNetwork.sinkArrival tightOptimum = ![2, 3, 4, 5, 2, 3, 4, 5, 5, 5, 5] := by
  funext i
  rw [sinkArrival, relayDeparture_tightOptimum]
  revert i
  decide +kernel

theorem makespan_tightOptimum : tightNetwork.makespan tightOptimum = 5 := by
  rw [makespan, sinkArrival_tightOptimum]
  decide +kernel

/-- No state of `11` packets on `tightNetwork` has makespan below `5`: by the cut bound at time `2`,
at most `9` packets can arrive by time `4`. -/
theorem five_le_makespan_tightNetwork (T : Fin 11 → Route (Fin 5) (Fin 5)) :
    5 ≤ tightNetwork.makespan T := by
  by_contra h
  have hcut := tightNetwork.card_le_cut T 2
  have hsmall : ∀ m < 5, ∑ e, (2 - tightNetwork.firstTransit e) +
      ∑ f, (m + 1 - 2 - tightNetwork.secondTransit f) < 11 := by
    decide +kernel
  rw [Fintype.card_fin] at hcut
  exact absurd hcut (not_le.mpr (hsmall _ (not_le.mp h)))

/-- The minimum makespan of `11` packets on `tightNetwork` is `5`. -/
theorem isLeast_makespan_tightNetwork :
    IsLeast (Set.range (tightNetwork.makespan (ι := Fin 11))) 5 :=
  ⟨⟨tightOptimum, makespan_tightOptimum⟩,
    fun _ ⟨T, hT⟩ => hT ▸ five_le_makespan_tightNetwork T⟩

/-- **Lower bound of `7/5` on the price of anarchy.** Some two-layer network, with `11` packets, has
a UFR equilibrium whose makespan is `7/5` times the minimum makespan `opt` over all states. -/
theorem exists_isUFR_makespan_eq_seven_fifths_mul :
    ∃ (N : TwoLayerPacketNetwork (Fin 5) (Fin 5)) (S : Fin 11 → Route (Fin 5) (Fin 5)) (opt : ℕ),
      N.IsUFR S ∧ IsLeast (Set.range (N.makespan (ι := Fin 11))) opt ∧ 0 < opt ∧
        (N.makespan S : ℚ) = 7 / 5 * opt :=
  ⟨tightNetwork, tightEquilibrium, 5, isUFR_tightEquilibrium, isLeast_makespan_tightNetwork,
    by norm_num, by rw [makespan_tightEquilibrium]; norm_num⟩

end Cslib.GameTheory.TwoLayerPacketNetwork
