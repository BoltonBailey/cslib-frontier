/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.GridRoutes.TileArcs
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.GridRoutes.ColumnArms
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.GridRoutes.FanLinks
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.GridRoutes.Stations
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.GridRoutes.HostSources
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.GridRoutes.Contacts

/-!
# Routes joining the Plesník tiles

Umbrella barrel re-exporting the focused `GridRoutes` submodules:

* `GridRoutes.TileArcs`: oriented tile arcs (`PlacedPatch.Arc`, `PlacedPatch.entryArc`,
  `PlacedPatch.exitArc`) and cross-tile arc contact (`placedPatches_arcs_contact`).
* `GridRoutes.ColumnArms`: clause and relay wall-arm contacts, `ColumnArmJoin`, and
  column-tile outgoing source routes (`ColumnTileSourceRoute`, `columnTileSource_draws_arc`).
* `GridRoutes.FanLinks`: variable-fan links (`fanTileLinkRoute`, `fanRelayLinkRoute`,
  `stationFanLinkRoute`) and fan-tile source routes (`FanTileSourceRoute`,
  `fanTileSource_draws_arc`).
* `GridRoutes.Stations`: unused-station rail arcs, complement tiles
  (`complementStationRoute`, `ComplementTileSourceRoute`), variable bridges, host-cycle
  return (`hostReturnSource`), and signed-station source routes (`SignedVariableSourceRoute`).
* `GridRoutes.HostSources`: clause caps, bridges, turns (`ClauseSourceRoute`), relay host
  connectors (`RelaySourceRoute`), and unified whole-graph coverage (`GridSourceRoute`,
  `gridSource_draws_arc`).
* `GridRoutes.Contacts`: relay-array connectors (`GridRelayConnector`) and variable
  connectors (`GridVariableConnector`) with endpoint-only contact and disjointness theorems.
-/
