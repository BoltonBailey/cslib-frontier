/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeNextBlockLabels
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeTerminalArena

/-!
# Linking a decoded network to the next shrinking block

The successful branch supplies complete width and route tapes.
Use the lane-zero darts for graph extraction and retain both full tapes
beside the new owner labels. Rejection leaves every word unchanged.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ForbiddenRows.NativeNextLabels

open WordRAM PlacementTable ShrinkVertexStep

/-- Initialize contiguous graph and label arrays from the tapes of a successful
decision. Only the successful branch must supply the tape contents. -/
theorem checked_link {K : Type} {I : Type*} {n j r out k w t wb rb base : ℕ}
    {A : I → Level n (2 ^ j) (shrinkBits j r)}
    {B : I → Level (n * 2 ^ tagBits (2 ^ j)) out r}
    (source : ∀ i, ShrinkVertexStep (A i) (B i)) (N : ∀ i, (A i).Network K)
    {p : Code .exact k} {x y : Data k} (run : ExecWithin w p x y t)
    (flag : Fin k) (choice : Option I) (bit : y.regs flag = choice.isSome.toNat) :
    let bd := n * 2 ^ j
    let arcs := bd * 2 ^ shrinkBits j r
    let G := NativeChildGraph.rawGraph base bd
    let labels := G.inverse + bd
    let tables := output G n j labels
    let endAddr := frontier n j labels
    let tapes (i : I) (mem : ℕ → ℕ) :=
      (∀ a, mem (wb + (arcNumber _ _ _ a).val) = (N i).width a) ∧
      ∀ a, mem (rb + (arcNumber _ _ _ a).val) = (arcNumber _ _ _ ((A i).route a)).val
    wb + arcs ≤ base → rb + arcs ≤ base → Fits w endAddr →
    (∀ i, choice = some i → tapes i y.mem) →
    ∃ z, ExecWithin w (CheckedChoice.writer p flag (NativeRoutedBase.code.followedBy (code j))
          (Fin.castAdd 50 (0 : Fin 14))) (x.banks (routeRegs G n j r rb)) z
        (t + (if choice.isSome then 15 * bd + 2 + time n j + 1 else 2)) ∧
      z.regs (flag.castAdd (14 + 50)) = choice.isSome.toNat ∧
      (choice = none → z.mem = y.mem) ∧
      (∀ b < base, z.mem b = y.mem b) ∧
      ∀ i, choice = some i → tables.toTables.Allocated n (2 ^ j) endAddr ∧
        tables.toTables.Holds (source i) z.mem ∧ Graph (A i) tables z.mem ∧ tapes i z.mem := by
  intro bd arcs G labels tables endAddr tapes widthEnd routeEnd room stored
  obtain ⟨z, both, verdict, skip, frame, ready⟩ :=
    checked_route source run flag choice bit G (rb := rb) (fun i hit a => by
      rw [← Level.arcNumber_zero]
      exact (stored i hit).2 _) routeEnd le_rfl le_rfl room
  refine ⟨z, both, verdict, skip, frame, ?_⟩
  intro i hit
  obtain ⟨allocated, held, graph⟩ := ready i hit
  obtain ⟨widths, routes⟩ := stored i hit
  refine ⟨allocated, held, graph, ?_, ?_⟩
  · exact fun a => (frame _ ((Nat.add_lt_add_left (arcNumber _ _ _ a).isLt wb).trans_le
      widthEnd)).trans (widths a)
  · exact fun a => (frame _ ((Nat.add_lt_add_left (arcNumber _ _ _ a).isLt rb).trans_le
      routeEnd)).trans (routes a)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ForbiddenRows.NativeNextLabels
