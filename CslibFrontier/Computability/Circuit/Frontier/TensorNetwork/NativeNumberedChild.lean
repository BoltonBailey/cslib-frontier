/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChildScatter
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRoutedBase
public import CslibFrontier.Computability.WordRAM.RegisterBanks

/-!
# From ranked child darts to the graph and widths of the next shrinking level

The two scatter passes share their source numbering. Graph extraction then reads the
routing pass's output directly and leaves the numbered widths and earlier records intact.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeNumberedChild

open BitString (zmodEquivFin)
open WordRAM ShrinkVertexStep Geometry

/-- Consecutive width, routing and base extraction passes, all on one memory. -/
def code : Code .exact 34 :=
  Code.followedBy
    (Code.followedBy StridedScatter.code StridedScatter.code)
    ForbiddenRows.NativeRoutedBase.code

/-- Public register banks for two full-dart outputs followed by base extraction. -/
@[expose] def initial (nodes j r keyBase targetBase slotBase wb rb : ℕ) (T : ForbiddenRows.Arrays)
    (mem : ℕ → ℕ) : Data 34 :=
  let lanes := 2 ^ shrinkBits j r
  let baseDarts := nodes * 2 ^ j
  let arcs := baseDarts * lanes
  let widthArgs := StridedScatter.initial arcs keyBase (slotBase + 5) 6 wb mem
  let routeArgs := StridedScatter.initial arcs keyBase targetBase 1 rb mem
  let graphArgs := ForbiddenRows.NativeRoutedBase.initial T rb baseDarts lanes (2 ^ j) mem
  Data.banks (Data.banks widthArgs routeArgs.regs) graphArgs.regs

/-- Number the widths and routes for any child, including the terminal level before refresh. -/
theorem scatter_exec {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)
    {K : Type} [CommSemiring K] (N : A.Network K)
    (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (zmodEquivFin (tagBits (2 ^ j))))) {w keyBase targetBase slotBase wb rb : ℕ}
    (mem : ℕ → ℕ) :
    let arcs := n * 2 ^ tagBits (2 ^ j) * out * 2 ^ r
    let widthArgs := StridedScatter.initial arcs keyBase (slotBase + 5) 6 wb mem
    let routeArgs := StridedScatter.initial arcs keyBase targetBase 1 rb mem
    (∀ i, mem (keyBase + i.val) = (arcNumber _ _ _ (step.sourceDart i)).val) →
    (∀ i, mem (targetBase + i.val) =
      (arcNumber _ _ _ (step.slotDart false (step.slotRow i))).val) →
    (∀ i, mem (slotBase + i.val * 6 + 5) =
      NativeSlotRecord.fields step term.width (step.slotRow i) 5) →
    keyBase + arcs ≤ wb → targetBase + arcs ≤ wb → slotBase + arcs * 6 ≤ wb →
    wb + arcs ≤ rb → Fits w (rb + arcs) →
    ∃ v, ExecWithin w (Code.followedBy StridedScatter.code StridedScatter.code)
        (Data.banks widthArgs routeArgs.regs) v (20 * arcs + 4) ∧
      (∀ a, v.mem (wb + (arcNumber _ _ _ a).val) =
        (step.outputNumbering.network term.network).width a) ∧
      (∀ a, v.mem (rb + (arcNumber _ _ _ a).val) = (arcNumber _ _ _ (B.route a)).val) ∧
      ∀ k < wb, v.mem k = mem k := by
  intro arcs widthArgs routeArgs keys targets lengths keyEnd targetEnd slotEnd widthEnd routeRoom
  have size := slotRow_count n j r out step.layout
  change _ = arcs at size
  have widthRoom := routeRoom.of_le (show wb + arcs ≤ rb + arcs by omega)
  obtain ⟨z, writeWidth, widths, frameW⟩ := NativeChildScatter.width_exec step N term mem keys
    lengths (size.symm ▸ keyEnd) (size.symm ▸ slotEnd) (size.symm ▸ widthRoom)
  have source (i) := (frameW (keyBase + i.val) (.inl (by have := i.isLt; omega))).trans (keys i)
  have target (i) := (frameW (targetBase + i.val)
    (.inl (by have := i.isLt; omega))).trans (targets i)
  obtain ⟨u, writeRoute, routes, frameR⟩ := NativeChildScatter.route_exec step z.mem source
    target (size.symm ▸ (show keyBase + arcs ≤ rb by omega))
    (size.symm ▸ (show targetBase + arcs ≤ rb by omega)) (size.symm ▸ routeRoom)
  rw [size] at writeWidth writeRoute
  obtain ⟨v, both, view⟩ := writeWidth.followedBy writeRoute rfl
  have vu : v.mem = u.mem := congrArg Data.mem view
  refine ⟨v, both.mono (by omega), ?_, fun e => (congrFun vu _).trans (routes e), ?_⟩
  · intro e
    have h : (arcNumber _ _ _ e).val < arcs := (arcNumber _ _ _ e).isLt
    exact (congrFun vu _).trans ((frameR _ (.inl (by omega))).trans (widths e))
  · intro k hk
    exact (congrFun vu _).trans ((frameR _ (.inl (by omega))).trans (frameW _ (.inl hk)))

/-- Actual ranked endpoints and the stored sixth field build the next graph and its widths.
The complete input scratch prefix is preserved. -/
theorem exec {n j next tail : ℕ} {A : Level n (2 ^ j) (shrinkBits j (shrinkBits next tail))}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ next) (shrinkBits next tail)}
    (step : ShrinkVertexStep A B) {K : Type} [CommSemiring K] (N : A.Network K)
    (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout (2 ^ next)
      (cyclicTag (zmodEquivFin (tagBits (2 ^ j))))) {w keyBase targetBase slotBase wb rb : ℕ}
    (T : ForbiddenRows.Arrays) (mem : ℕ → ℕ) :
    let nodes := n * 2 ^ tagBits (2 ^ j)
    let baseDarts := nodes * 2 ^ next
    let arcs := baseDarts * 2 ^ shrinkBits next tail
    (∀ i, mem (keyBase + i.val) = (arcNumber _ _ _ (step.sourceDart i)).val) →
    (∀ i, mem (targetBase + i.val) =
      (arcNumber _ _ _ (step.slotDart false (step.slotRow i))).val) →
    (∀ i, mem (slotBase + i.val * 6 + 5) =
      NativeSlotRecord.fields step term.width (step.slotRow i) 5) →
    keyBase + arcs ≤ wb → targetBase + arcs ≤ wb → slotBase + arcs * 6 ≤ wb →
    wb + arcs ≤ rb → rb + arcs ≤ T.targets → T.targets + baseDarts ≤ T.shifts →
    T.shifts + baseDarts ≤ T.inverse → Fits w (T.inverse + baseDarts) →
    ∃ y, ExecWithin w code (initial nodes next tail keyBase targetBase slotBase wb rb T mem) y
        (20 * arcs + 15 * baseDarts + 6) ∧ ForbiddenRows.Graph B T y.mem ∧
      (∀ a, y.mem (wb + (arcNumber _ _ _ a).val) =
        (step.outputNumbering.network term.network).width a) ∧
      (∀ a, y.mem (rb + (arcNumber _ _ _ a).val) = (arcNumber _ _ _ (B.route a)).val) ∧
      ∀ k < wb, y.mem k = mem k := by
  intro nodes baseDarts arcs keys targets lengths keyEnd targetEnd slotEnd widthEnd routeEnd
    targetSep shiftSep room
  obtain ⟨v, both, widths, routes, frame⟩ := scatter_exec step N term mem keys targets lengths
    keyEnd targetEnd slotEnd widthEnd (room.of_le (show rb + arcs ≤ T.inverse + baseDarts by omega))
  obtain ⟨a, build, graph, frameG⟩ := ForbiddenRows.NativeRoutedBase.exec B T v.mem
    (fun i => by rw [← Level.arcNumber_zero]; exact routes _) routeEnd targetSep shiftSep room
  obtain ⟨y, ex, view⟩ := both.followedBy build rfl
  have ya : y.mem = a.mem := congrArg Data.mem view
  have preserved (k : ℕ) (hk : k < T.targets) : y.mem k = v.mem k :=
    (congrFun ya k).trans (frameG k (.inl hk))
  have clock : (20 * arcs + 4 + (15 * baseDarts + 2)) ≤
      20 * arcs + 15 * baseDarts + 6 := by omega
  refine ⟨y, ex.mono clock, ya.symm ▸ graph, ?_, ?_, ?_⟩
  · intro e
    have small : (arcNumber _ _ _ e).val < arcs := (arcNumber _ _ _ e).isLt
    exact (preserved _ (by omega)).trans (widths e)
  · intro e
    have small : (arcNumber _ _ _ e).val < arcs := (arcNumber _ _ _ e).isLt
    exact (preserved _ (by omega)).trans (routes e)
  · intro k hk
    exact (preserved _ (by omega)).trans (frame k hk)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeNumberedChild
