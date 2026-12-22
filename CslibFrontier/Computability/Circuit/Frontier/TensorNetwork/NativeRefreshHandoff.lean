/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshRoute
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshWidthTable
public import CslibFrontier.Computability.WordRAM.RegisterBanks

/-!
# Writing the widths and routes of a restored network

The width and route passes use the same preceding numbered graph and preserve
all their inputs. The same selected port term supplies every internal width.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativeHandoff

open WordRAM BitString PortRefresh RotationMap ShrinkVertexStep

/-- Both refresh phase layouts, with separate output arrays. -/
structure Arrays where
  /-- Input tables and output array for widths. -/
  widths : NativeWidths.Arrays
  /-- Input tables and output array for routes. -/
  routes : NativeRoute.Arrays

/-- Widths come first. Both old input arrays and the fixed port tables precede them. -/
structure Layout (T : Arrays) (n p r restored edges : ℕ) : Prop where
  /-- All width inputs precede the width array. -/
  widths : NativeWidths.Below T.widths n p r restored edges
  /-- The original route table survives the width pass. -/
  oldRoute : T.routes.oldRoute + n * 2 ^ p * 2 ^ (p + r) ≤ T.widths.width
  /-- The local destination table survives the width pass. -/
  template : T.routes.template + 2 ^ p * restored ≤ T.widths.width
  /-- The width array ends before the route output. -/
  widthEnd : T.widths.width + n * 2 ^ p * restored * 2 ^ r ≤ T.routes.route

-- Two vertices, two ports and one internal slot. The two outputs occupy [32,40) and [40,48).
private example : Layout ⟨⟨0, 8, 12, 16, 32⟩, ⟨20, 28, 40⟩⟩ 2 1 0 2 1 :=
  ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide⟩

/-- Emit the width and route arrays at their public addresses. -/
def code : Code .exact 45 :=
  NativeWidths.code.followedBy NativeRoute.code

/-- The two passes have disjoint register banks and share the same input memory. -/
@[expose] def initial (T : Arrays) (n p r restored edges externalSlot : ℕ) (mem : ℕ → ℕ) :
    Data 45 :=
  let widths := NativeWidths.initial T.widths n p r restored edges externalSlot mem
  let routes := NativeRoute.initial T.routes n p r restored externalSlot mem
  widths.banks routes.regs

variable {n p r restored pad edges : ℕ} {D K : Type} [CommSemiring K]
  (L : Level n (2 ^ p) (p + r)) (N : L.Network K)
  (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
  (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin restored)
  (term : (plan L N).PortTerm (G := ports) (K := K))

/-- Run the complete dense refresh handoff on the prior numbered widths and routes. -/
theorem exec {w : ℕ} (edgeNumbers : D ≃ Fin edges) (T : Arrays) (mem : ℕ → ℕ)
    (oldWidth : ∀ a, mem (T.widths.oldWidth + (arcNumber _ _ _ a).val) = N.width a)
    (oldRoute : ∀ a g, mem (T.routes.oldRoute + (arcNumber _ _ _ (oldDart a g 0)).val) =
      (arcNumber _ _ _ (L.route (oldDart a g 0))).val)
    (widthTable : ∀ (port : Fin (2 ^ p)) (i : D ⊕ Fin pad),
      mem (T.widths.template + (port.val * restored + (slots (.inr i)).val)) =
        NativeWidths.payloadTag slots edgeNumbers port (slots (.inr i)))
    (routeTable : ∀ (port : Fin (2 ^ p)) (i : D ⊕ Fin pad),
      mem (T.routes.template + (port.val * restored + (slots (.inr i)).val)) =
        localDestination ports slots port (slots (.inr i)))
    (selected : NativeWidths.Selected term edgeNumbers T.widths mem)
    (layout : Layout T n p r restored edges)
    (room : Fits w (T.routes.route + n * 2 ^ p * restored * 2 ^ r))
    (wordFit : ∀ e, Fits w ((termNetwork L N hn nl slots term).width e)) :
    let arcs := n * 2 ^ p * restored * 2 ^ r
    ∃ y, ExecWithin w code (initial T n p r restored edges (slots (.inl ())).val mem) y
      ((5 * 2 ^ p + 56) * arcs + 4) ∧
      (∀ a, y.mem (T.widths.width + (arcNumber _ _ _ a).val) =
        (termNetwork L N hn nl slots term).width a) ∧
      (∀ a, y.mem (T.routes.route + (arcNumber _ _ _ a).val) =
        (arcNumber _ _ _ ((L.refresh ports hn nl slots).route a)).val) ∧
      ∀ a, (a < T.widths.width ∨ T.widths.width + arcs ≤ a) →
        (a < T.routes.route ∨ T.routes.route + arcs ≤ a) → y.mem a = mem a := by
  intro arcs
  have widthRoom := room.of_le (layout.widthEnd.trans (Nat.le_add_right ..))
  obtain ⟨a, widthsRun, widths, wFrame⟩ :=
    NativeWidths.exec L N ports hn nl slots term edgeNumbers T.widths mem
      oldWidth widthTable selected layout.widths widthRoom wordFit
  have split : T.widths.width ≤ T.routes.route :=
    (Nat.le_add_right ..).trans layout.widthEnd
  have keep {base size : ℕ} (before : base + size ≤ T.widths.width)
      {i : ℕ} (hi : i < size) : a.mem (base + i) = mem (base + i) :=
    wFrame _ (.inl ((Nat.add_lt_add_left hi _).trans_le before))
  obtain ⟨b, routesRun, routes, rFrame⟩ := NativeRoute.exec L ports hn nl slots T.routes a.mem
    (fun e g => (keep layout.oldRoute (arcNumber _ _ _ (oldDart e g 0)).isLt).trans (oldRoute e g))
    (fun port i => (keep layout.template (i := port.val * restored + (slots (.inr i)).val)
      (by simpa only [Nat.mul_comm restored] using
        Nat.mul_add_lt_mul_of_lt_of_lt port.isLt (slots (.inr i)).isLt)).trans (routeTable port i))
    (layout.oldRoute.trans split) (layout.template.trans split) room
  obtain ⟨y, run, high⟩ := widthsRun.followedBy routesRun rfl
  have same : y.mem = b.mem := congrArg Data.mem high
  refine ⟨y, run.mono ?_, ?_, ?_, ?_⟩
  · change (5 * 2 ^ p + 33) * arcs + 2 + (23 * arcs + 2) ≤
      (5 * 2 ^ p + 56) * arcs + 4
    simp only [Nat.add_mul]
    omega
  · intro e
    have below := (Nat.add_lt_add_left (arcNumber _ _ _ e).isLt _).trans_le layout.widthEnd
    exact (congrFun same _).trans ((rFrame _ (.inl below)).trans (widths e))
  · exact fun e => (congrFun same _).trans (routes e)
  · exact fun k aw ar => (congrFun same k).trans ((rFrame k ar).trans (wFrame k aw))

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativeHandoff
