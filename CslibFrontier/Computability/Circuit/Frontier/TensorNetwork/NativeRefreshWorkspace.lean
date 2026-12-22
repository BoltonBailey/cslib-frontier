/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshShapeHandoff

/-!
# Laying out the refresh writer after the shrinking tapes

`workspace_layout` supplies the shape and template separation requirements
of the port installer. The two old tapes and admitted indices may overlap
each other because the installer only reads them.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open RefreshNumbering

/-- Addresses of the refreshed network and the auxiliary data needed to start its writer. -/
structure RefreshWorkspace where
  /-- Width and route arrays, including the two templates. -/
  arrays : NativeHandoff.Arrays
  /-- First scratch word for the regional maxima. -/
  maxima : ℕ
  /-- Addresses of the computed copy counts and raw indices. -/
  inputs : NativeIndexedPayload.Sources

/-- Allocate all refresh arrays directly after the terminal routes. -/
@[expose] def workspace (widths routes n port suffix restored edges raw : ℕ) : RefreshWorkspace :=
  let out := 2 ^ port
  let wt := routes + n * out * 2 ^ (port + suffix)
  let rt := wt + out * restored
  let maxima := rt + out * restored
  let regions := n * 2 ^ suffix
  let copies := maxima + regions
  let hdr := copies + regions
  let pay := hdr + 2 * regions
  let width := pay + regions * (out * edges)
  let route := width + n * out * restored * 2 ^ suffix
  ⟨⟨⟨widths, wt, hdr, pay, width⟩, ⟨routes, rt, route⟩⟩, maxima, copies, raw⟩

/-- All source tapes precede the templates. The shape scan, indexed payload
and restored output then occupy consecutive regions. -/
theorem workspace_layout {widths routes n p r d edges raw : ℕ} (before : widths ≤ routes)
    (rawEnd : raw + n * 2 ^ r * (2 ^ p * edges) ≤ routes + n * 2 ^ p * 2 ^ (p + r)) :
    let work := workspace widths routes n p r d edges raw
    let T := work.arrays
    NativeShape.HandoffInputs T work.maxima work.inputs n p r d edges ∧
      T.widths.oldWidth + n * 2 ^ p * 2 ^ (p + r) ≤ T.widths.template ∧
      T.routes.oldRoute + n * 2 ^ p * 2 ^ (p + r) ≤ T.widths.template ∧
      work.inputs.indices + n * 2 ^ r * (2 ^ p * edges) ≤ T.widths.template ∧
      T.widths.template + 2 ^ p * d ≤ T.routes.template := by
  intro work T
  have w : T.widths.oldWidth + n * 2 ^ p * 2 ^ (p + r) ≤ T.widths.template :=
    Nat.add_le_add_right before _
  have tags : T.widths.template + 2 ^ p * d ≤ work.maxima := Nat.le_add_right ..
  have cut : T.widths.template ≤ work.maxima := (Nat.le_add_right ..).trans tags
  exact ⟨⟨⟨w.trans cut, cut⟩, tags, le_rfl, rawEnd.trans cut, le_rfl, le_rfl, le_rfl,
    le_rfl, le_rfl⟩, w, le_rfl, rawEnd, le_rfl⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
