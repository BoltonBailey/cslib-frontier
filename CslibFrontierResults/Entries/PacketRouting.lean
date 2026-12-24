/-
Copyright (c) 2026 Sebastian Senge. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Senge
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.GameTheory.Congestion.PacketRoutingPoA

/-!
# Result registry entry for FIFO packet routing on two-layer networks
-/

register_result "two-layer-fifo-packet-routing-poa" where
  title := "The price of anarchy of FIFO packet routing on two-layer networks is 7/5"
  topic := "game theory"
  original := true
  sources := []
  theorems := [
    Cslib.GameTheory.TwoLayerPacketNetwork.isGreatest_makespan_ratio,
    Cslib.GameTheory.TwoLayerPacketNetwork.IsUFR.five_mul_makespan_le,
    Cslib.GameTheory.TwoLayerPacketNetwork.IsUFR.three_mul_makespan_le
  ]
  scope := "Library-original result for the packet routing game with FIFO that \
    [SchmandSchurenbergStrehler2025] studies on linear multigraphs. Exactly two layers of \
    finitely many parallel links, integer transit times of at least 1, unit packets that all \
    start at time 0, one departure per link and time step, and ties broken by the packet index. \
    Equilibria are uniformly fastest route equilibria (IsUFR), and the cost is the makespan. \
    Nothing is claimed for three or more layers or for other equilibrium notions."
