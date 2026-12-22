/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshShape
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIndexedRefreshHandoff
public import CslibFrontier.Computability.WordRAM.RegisterBanks

/-!
# Restore the exact refresh graph from the terminal tapes and admitted indices

The first program computes the physical copy-count tape. The second consumes it
and the actual admitted raw indices to write the selected metadata and numbered
refresh graph.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativeShape

open WordRAM BitString PortRefresh RotationMap ShrinkVertexStep PlacementTable
open NativeIndexedPayload (index_lt)

/-- The accumulator reads the same old tapes as the numbered handoff. -/
@[expose] def scanArrays (T : NativeHandoff.Arrays) (maxima : ℕ) : NativeRegionScan.Arrays :=
  ⟨T.widths.oldWidth, T.routes.oldRoute, maxima⟩

/-- The old graph, templates and raw admitted indices precede the shape scratch banks. -/
structure HandoffInputs (T : NativeHandoff.Arrays) (maxima : ℕ)
    (src : NativeIndexedPayload.Sources) (n p r restored edges : ℕ) : Prop where
  /-- Both old graph arrays precede the scan buffers. -/
  graph : NativeRegionScan.Layout (scanArrays T maxima) (n * 2 ^ p * 2 ^ (p + r))
  /-- Slot tags survive the scan. -/
  widthTemplate : T.widths.template + 2 ^ p * restored ≤ maxima
  /-- Local destinations survive the scan. -/
  routeTemplate : T.routes.template + 2 ^ p * restored ≤ maxima
  /-- Admitted indices survive the scan. -/
  indices : src.indices + (n * 2 ^ r) * (2 ^ p * edges) ≤ maxima
  /-- Maxima precede copy counts. -/
  maximaEnd : maxima + n * 2 ^ r ≤ src.copies
  /-- Copy counts precede headers. -/
  copies : src.copies + n * 2 ^ r ≤ T.widths.header
  /-- Header pairs precede the selected payload. -/
  headers : T.widths.header + 2 * (n * 2 ^ r) ≤ T.widths.payload
  /-- Payload coordinates precede output widths. -/
  payload : T.widths.payload + n * 2 ^ r * (2 ^ p * edges) ≤ T.widths.width
  /-- Output widths precede output routes. -/
  widthEnd : T.widths.width + n * 2 ^ p * restored * 2 ^ r ≤ T.routes.route

-- Two regions with two ports, two restored slots and one payload coordinate per port.
private example : HandoffInputs ⟨⟨0, 16, 32, 36, 40⟩, ⟨8, 20, 48⟩⟩ 28 ⟨30, 24⟩ 2 1 0 2 1 :=
  ⟨⟨by decide, by decide⟩, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩

/-- The physical graph handoff derives its public copy counts on the same memory. -/
def handoffCode : Code .exact 87 :=
  Code.followedBy code NativeIndexedPayload.handoffCode

/-- Independent fixed banks for the shape, selected metadata, and restored graph. -/
@[expose] def handoffInitial (T : NativeHandoff.Arrays) (maxima : ℕ)
    (src : NativeIndexedPayload.Sources) (n p r restored edges B s external : ℕ)
    (mem : ℕ → ℕ) : Data 87 :=
  Data.banks (initial (scanArrays T maxima) src.copies n p r B s mem)
    (NativeIndexedPayload.handoffInitial src T n p r restored edges s external mem).regs

variable {n p r restored pad edges B s C : ℕ} {D K : Type} [CommSemiring K] [Fintype D]
  {rate : ℚ} (L : Level n (2 ^ p) (p + r)) (N : L.Network K)
  (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
  (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin restored)
  (term : (plan L N).PortTerm (G := ports) (K := K))

/-- Produce the exact selected restored widths and routes, with no input copy-count tape. -/
theorem handoff_exec {w : ℕ} (indexed : term.IndexedPayload restored B s rate C)
    (edgeNumbers : D ≃ Fin edges) (T : NativeHandoff.Arrays) (maxima W : ℕ)
    (src : NativeIndexedPayload.Sources) (mem : ℕ → ℕ)
    (inputs : HandoffInputs T maxima src n p r restored edges)
    (indices : ∀ v g (port : Fin (2 ^ p)) (edge : D),
      mem (src.indices + (NativeIndexedPayload.regionNumber v g * (2 ^ p * edges) +
        (port.val * edges + (edgeNumbers edge).val))) =
          ((indexed.indices (v, g)).val (port, edge)).val)
    (oldWidth : ∀ a, mem (T.widths.oldWidth + (arcNumber _ _ _ a).val) = N.width a)
    (oldRoute : ∀ a, mem (T.routes.oldRoute + (arcNumber _ _ _ a).val) =
      (arcNumber _ _ _ (L.route a)).val)
    (widthTable : ∀ (port : Fin (2 ^ p)) (i : D ⊕ Fin pad),
      mem (T.widths.template + (port.val * restored + (slots (.inr i)).val)) =
        NativeWidths.payloadTag slots edgeNumbers port (slots (.inr i)))
    (routeTable : ∀ (port : Fin (2 ^ p)) (i : D ⊕ Fin pad),
      mem (T.routes.template + (port.val * restored + (slots (.inr i)).val)) =
        localDestination ports slots port (slots (.inr i)))
    (den : s * B ≠ 0) (bound : ∀ e, N.width e ≤ W)
    (valueRoom : Fits w (WireEnergyGrid.copies W B s))
    (room : Fits w (T.routes.route + n * 2 ^ p * restored * 2 ^ r))
    (wordFit : ∀ e, Fits w ((termNetwork L N hn nl slots term).width e)) :
    let arcs := n * 2 ^ p * restored * 2 ^ r
    ∃ y, ExecWithin w handoffCode
      (handoffInitial T maxima src n p r restored edges B s (slots (.inl ())).val mem) y
      (time n p r + (NativeIndexedPayload.time n p r edges + ((5 * 2 ^ p + 56) * arcs + 4))) ∧
      NativeWidths.Selected term edgeNumbers T.widths y.mem ∧
      (∀ a, y.mem (T.widths.width + (arcNumber _ _ _ a).val) =
        (termNetwork L N hn nl slots term).width a) ∧
      (∀ a, y.mem (T.routes.route + (arcNumber _ _ _ a).val) =
        (arcNumber _ _ _ ((L.refresh ports hn nl slots).route a)).val) ∧
      ∀ a < maxima, y.mem a = mem a := by
  intro arcs
  have max_le_copies : maxima ≤ src.copies := (Nat.le_add_right ..).trans inputs.maximaEnd
  have copies_le_header : src.copies ≤ T.widths.header :=
    (Nat.le_add_right ..).trans inputs.copies
  have max_le_header := max_le_copies.trans copies_le_header
  have header_le_width : T.widths.header ≤ T.widths.width :=
    ((Nat.le_add_right ..).trans inputs.headers).trans
      ((Nat.le_add_right ..).trans inputs.payload)
  have header_le_route : T.widths.header ≤ T.routes.route :=
    header_le_width.trans ((Nat.le_add_right ..).trans inputs.widthEnd)
  have shapeRoom := room.of_le (inputs.copies.trans (header_le_route.trans (Nat.le_add_right ..)))
  obtain ⟨a, shapeRun, _, copies, shapeFrame⟩ :=
    exec (scanArrays T maxima) src.copies B s W mem oldWidth oldRoute
      inputs.graph inputs.maximaEnd shapeRoom den bound valueRoom
  have keep (k : ℕ) (hk : k < maxima) : a.mem k = mem k :=
    shapeFrame k (.inl hk) (.inl (hk.trans_le max_le_copies))
  have stored : NativeIndexedPayload.Stored indexed edgeNumbers src a.mem := by
    constructor
    · exact copies
    · intro v g port edge
      have below := (Nat.add_lt_add_left (index_lt v g port (edgeNumbers edge))
        src.indices).trans_le inputs.indices
      exact (keep _ below).trans (indices v g port edge)
  have oldW (e : Arc n (2 ^ p) (p + r)) : a.mem (T.widths.oldWidth + (arcNumber _ _ _ e).val) =
      N.width e :=
    (keep _ ((Nat.add_lt_add_left (Fin.isLt _) _).trans_le inputs.graph.width)).trans
      (oldWidth e)
  have oldR (e : Arc n (2 ^ p) (p + r)) : a.mem (T.routes.oldRoute + (arcNumber _ _ _ e).val) =
      (arcNumber _ _ _ (L.route e)).val :=
    (keep _ ((Nat.add_lt_add_left (Fin.isLt _) _).trans_le inputs.graph.route)).trans
      (oldRoute e)
  have key (port : Fin (2 ^ p)) (i : D ⊕ Fin pad) :
      port.val * restored + (slots (.inr i)).val < 2 ^ p * restored := by
    simpa only [Nat.mul_comm restored] using
      Nat.mul_add_lt_mul_of_lt_of_lt port.isLt (slots (.inr i)).isLt
  have widths (port i) :=
    (keep _ ((Nat.add_lt_add_left (key port i) _).trans_le inputs.widthTemplate)).trans
      (widthTable port i)
  have routes (port i) :=
    (keep _ ((Nat.add_lt_add_left (key port i) _).trans_le inputs.routeTemplate)).trans
      (routeTable port i)
  have shape : NativeIndexedPayload.Layout src T.widths n p r edges :=
    ⟨inputs.copies, inputs.indices.trans max_le_header, inputs.headers⟩
  have earlier : NativeIndexedPayload.HandoffLayout T n p r restored edges :=
    ⟨inputs.graph.width.trans max_le_header, inputs.graph.route.trans max_le_header,
      inputs.widthTemplate.trans max_le_header, inputs.routeTemplate.trans max_le_header,
      inputs.payload, inputs.widthEnd⟩
  obtain ⟨b, handoffRun, selected, bWidth, bRoute, frame⟩ :=
    NativeIndexedPayload.handoff_exec L N ports hn nl slots term indexed edgeNumbers src T a.mem
      stored shape earlier oldW (fun v g => oldR (oldDart v g 0)) widths routes room wordFit
  obtain ⟨y, run, view⟩ := shapeRun.followedBy handoffRun rfl
  have memEq : y.mem = b.mem := congrArg Data.mem view
  refine ⟨y, run, memEq.symm ▸ selected, ?_, ?_, ?_⟩
  · rw [memEq]
    exact bWidth
  · rw [memEq]
    exact bRoute
  · intro k hk
    rw [memEq, frame _ (hk.trans_le max_le_header), keep _ hk]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativeShape
