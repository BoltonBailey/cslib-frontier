/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIndexedRefreshPayload
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshHandoff

/-!
# Restore the numbered graph directly from the admitted refresh index tape

First produce the selected headers and width payload. The dense refresh
handoff then consumes those physical cells, keeping the exact same port
term available to the private evaluator.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativeIndexedPayload

open WordRAM BitString PortRefresh RotationMap ShrinkVertexStep

/-- The original graph and fixed public port templates precede the new selected metadata. -/
structure HandoffLayout (T : NativeHandoff.Arrays) (n p r restored edges : ℕ) : Prop where
  /-- The original widths survive metadata installation. -/
  oldWidth : T.widths.oldWidth + n * 2 ^ p * 2 ^ (p + r) ≤ T.widths.header
  /-- The original routes survive metadata installation. -/
  oldRoute : T.routes.oldRoute + n * 2 ^ p * 2 ^ (p + r) ≤ T.widths.header
  /-- The slot tags survive metadata installation. -/
  widthTemplate : T.widths.template + 2 ^ p * restored ≤ T.widths.header
  /-- The local destinations survive metadata installation. -/
  routeTemplate : T.routes.template + 2 ^ p * restored ≤ T.widths.header
  /-- The payload precedes the width output. -/
  payload : T.widths.payload + n * 2 ^ r * (2 ^ p * edges) ≤ T.widths.width
  /-- The widths precede the routes. -/
  widthEnd : T.widths.width + n * 2 ^ p * restored * 2 ^ r ≤ T.routes.route

-- Two nodes with two ports, one internal slot and two header words per region.
private example : HandoffLayout ⟨⟨0, 16, 30, 34, 38⟩, ⟨8, 20, 46⟩⟩ 2 1 0 2 1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- The fixed program materializes both the admitted metadata and the refreshed graph. -/
def handoffCode : Code .exact 60 :=
  Code.followedBy code NativeHandoff.code

/-- Separate banks allow the second phase to read the actual first phase's tape. -/
@[expose] def handoffInitial (src : Sources) (T : NativeHandoff.Arrays)
    (n p r restored edges s external : ℕ) (mem : ℕ → ℕ) : Data 60 :=
  Data.banks (initial src T.widths n p r edges s mem)
    (NativeHandoff.initial T n p r restored edges external mem).regs

variable {n p r restored pad edges B s C : ℕ} {D K : Type} [CommSemiring K] [Fintype D]
  {rate : ℚ} (L : Level n (2 ^ p) (p + r)) (N : L.Network K)
  (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
  (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin restored)
  (term : (plan L N).PortTerm (G := ports) (K := K))

/-- Read raw admitted indices and copy counts, then emit the widths and routes of their
exact selected port term. All original graph and source-index cells are preserved. -/
theorem handoff_exec {w : ℕ} (indexed : term.IndexedPayload restored B s rate C)
    (edgeNumbers : D ≃ Fin edges) (src : Sources) (T : NativeHandoff.Arrays) (mem : ℕ → ℕ)
    (stored : Stored indexed edgeNumbers src mem) (shape : Layout src T.widths n p r edges)
    (before : HandoffLayout T n p r restored edges)
    (oldWidth : ∀ a, mem (T.widths.oldWidth + (arcNumber _ _ _ a).val) = N.width a)
    (oldRoute : ∀ a g, mem (T.routes.oldRoute + (arcNumber _ _ _ (oldDart a g 0)).val) =
      (arcNumber _ _ _ (L.route (oldDart a g 0))).val)
    (widthTable : ∀ (port : Fin (2 ^ p)) (i : D ⊕ Fin pad),
      mem (T.widths.template + (port.val * restored + (slots (.inr i)).val)) =
        NativeWidths.payloadTag slots edgeNumbers port (slots (.inr i)))
    (routeTable : ∀ (port : Fin (2 ^ p)) (i : D ⊕ Fin pad),
      mem (T.routes.template + (port.val * restored + (slots (.inr i)).val)) =
        localDestination ports slots port (slots (.inr i)))
    (room : Fits w (T.routes.route + n * 2 ^ p * restored * 2 ^ r))
    (wordFit : ∀ e, Fits w ((termNetwork L N hn nl slots term).width e)) :
    let arcs := n * 2 ^ p * restored * 2 ^ r
    ∃ y, ExecWithin w handoffCode
      (handoffInitial src T n p r restored edges s (slots (.inl ())).val mem) y
      (time n p r edges + ((5 * 2 ^ p + 56) * arcs + 4)) ∧
      NativeWidths.Selected term edgeNumbers T.widths y.mem ∧
      (∀ a, y.mem (T.widths.width + (arcNumber _ _ _ a).val) =
        (termNetwork L N hn nl slots term).width a) ∧
      (∀ a, y.mem (T.routes.route + (arcNumber _ _ _ a).val) =
        (arcNumber _ _ _ ((L.refresh ports hn nl slots).route a)).val) ∧
      ∀ a < T.widths.header, y.mem a = mem a := by
  intro arcs
  have headers := shape.headers.trans ((Nat.le_add_right ..).trans before.payload)
  have hw := (Nat.le_add_right ..).trans headers
  have layout : NativeHandoff.Layout T n p r restored edges :=
    ⟨⟨before.oldWidth.trans hw, before.widthTemplate.trans hw, headers, before.payload⟩,
      before.oldRoute.trans hw, before.routeTemplate.trans hw, before.widthEnd⟩
  have width_le_route : T.widths.width ≤ T.routes.route :=
    (Nat.le_add_right ..).trans layout.widthEnd
  have metaRoom := room.of_le (layout.widths.payload.trans
    (width_le_route.trans (Nat.le_add_right ..)))
  have one : Fits w 1 := by
    have pos : 0 < 2 ^ p * restored :=
      Nat.mul_pos (Nat.two_pow_pos p) (Fin.pos (slots (.inl ())))
    have h := before.widthTemplate.trans (hw.trans width_le_route)
    exact room.of_le (by omega)
  obtain ⟨b, metadataRun, selected, previous⟩ :=
    exec indexed edgeNumbers src T.widths mem stored shape one metaRoom
  have preserved (a : ℕ) (h : a < T.widths.header) : b.mem a = mem a :=
    previous a (.inl h) (.inl (h.trans_le ((Nat.le_add_right ..).trans shape.headers)))
  have oldWidth' (a) : b.mem (T.widths.oldWidth + (arcNumber _ _ _ a).val) = N.width a :=
    (preserved _ (lt_of_lt_of_le (Nat.add_lt_add_left (Fin.isLt _) _) before.oldWidth)).trans
      (oldWidth a)
  have oldRoute' (a g) :=
    (preserved _ ((Nat.add_lt_add_left
      (arcNumber _ _ _ (oldDart a g 0)).isLt _).trans_le before.oldRoute)).trans (oldRoute a g)
  have key (port : Fin (2 ^ p)) (i : D ⊕ Fin pad) :
      port.val * restored + (slots (.inr i)).val < 2 ^ p * restored := by
    simpa only [Nat.mul_comm restored] using
      Nat.mul_add_lt_mul_of_lt_of_lt port.isLt (slots (.inr i)).isLt
  have widthTable' (port i) :=
    (preserved _ ((Nat.add_lt_add_left (key port i) _).trans_le before.widthTemplate)).trans
      (widthTable port i)
  have routeTable' (port i) :=
    (preserved _ ((Nat.add_lt_add_left (key port i) _).trans_le before.routeTemplate)).trans
      (routeTable port i)
  obtain ⟨z, handoffRun, widths, routes, frame⟩ :=
    NativeHandoff.exec L N ports hn nl slots term edgeNumbers T b.mem oldWidth' oldRoute'
      widthTable' routeTable' selected layout room wordFit
  obtain ⟨y, run, view⟩ := metadataRun.followedBy handoffRun rfl
  have yz : y.mem = z.mem := congrArg Data.mem view
  have early (a : ℕ) (ha : a < T.widths.width) : y.mem a = b.mem a :=
    (congrFun yz a).trans (frame a (.inl ha) (.inl (ha.trans_le width_le_route)))
  have indexedKept : NativeWidths.Selected term edgeNumbers T.widths y.mem := by
    constructor
    · intro v g
      have small := (regionNumber v g).isLt
      simp only [regionNumber] at small
      exact (early _ (by omega)).trans (selected.copies v g)
    · intro v g
      have small := (regionNumber v g).isLt
      simp only [regionNumber] at small
      exact (early _ (by omega)).trans (selected.headerWidth v g)
    · intro v g port edge
      have below := (Nat.add_lt_add_left (index_lt v g port (edgeNumbers edge))
        T.widths.payload).trans_le layout.widths.payload
      exact (early _ below).trans (selected.payload v g port edge)
  refine ⟨y, run, indexedKept, fun e => (congrFun yz _).trans (widths e),
    fun e => (congrFun yz _).trans (routes e), fun a ha => ?_⟩
  exact (early a (ha.trans_le hw)).trans (preserved a ha)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativeIndexedPayload
