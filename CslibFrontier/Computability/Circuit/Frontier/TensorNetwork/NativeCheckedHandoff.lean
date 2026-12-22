/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshWorkspace
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshPortTableHandoff
public import CslibFrontier.Computability.WordRAM.CheckedChoice

/-!
# Restore the graph only after a successful block decision

The register bank and the address of the refresh workspace are fixed
before the choice is known. The writer reads the terminal graph and
indices from the memory left by the decision. Rejection skips every write.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativePortTables

open WordRAM PortRefresh RotationMap ShrinkVertexStep PlacementTable NativeBlock

/-- Scratch register of the first template installer, initially zero. -/
abbrev writerZero : Fin 93 := Fin.castAdd 87 (Fin.castAdd 3 (0 : Fin 3))

/-- Append the refresh writer to a decision. On success the chosen term supplies the
restored network. On both paths everything below the first template survives. -/
theorem checked_handoff {n p r restored pad edges B s C : ℕ}
    {D K : Type} [CommSemiring K] [Fintype D] {rate : ℚ} {I : Type*}
    (L : I → Level n (2 ^ p) (p + r)) (N : ∀ i, (L i).Network K)
    (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
    (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin restored)
    (term : ∀ i, (plan (L i) (N i)).PortTerm (G := ports) (K := K))
    (indexed : ∀ i, (term i).IndexedPayload restored B s rate C)
    (e : D ≃ Fin edges) {k w t : ℕ} {decideCode : Code .exact k} {x y : Data k}
    (run : ExecWithin w decideCode x y t) (flag : Fin k) (choice : Option I)
    (bit : y.regs flag = choice.isSome.toNat) {widths routes raw : ℕ}
    (before : widths ≤ routes)
    (rawEnd : raw + n * 2 ^ r * (2 ^ p * edges) ≤ routes + n * 2 ^ p * 2 ^ (p + r)) :
    let work := workspace widths routes n p r restored edges raw
    let T := work.arrays
    let regs := (handoffInitial T work.maxima work.inputs n p r restored edges B s
      (slots (.inl ())).val x.mem).regs
    let arcs := n * 2 ^ p * restored * 2 ^ r
    let cost := time p restored + (NativeShape.time n p r +
      (NativeIndexedPayload.time n p r edges + ((5 * 2 ^ p + 56) * arcs + 4)))
    let output (i : I) (mem : ℕ → ℕ) := Stored ports slots e T mem ∧
        NativeWidths.Selected (term i) e T.widths mem ∧
        (∀ a, mem (T.widths.width + (arcNumber _ _ _ a).val) =
          (termNetwork (L i) (N i) hn nl slots (term i)).width a) ∧
        ∀ a, mem (T.routes.route + (arcNumber _ _ _ a).val) =
          (arcNumber _ _ _ (((L i).refresh ports hn nl slots).route a)).val
    (∀ i, choice = some i →
      (∀ v g (port : Fin (2 ^ p)) (edge : D),
        y.mem (raw + (NativeIndexedPayload.regionNumber v g * (2 ^ p * edges) +
          (port.val * edges + (e edge).val))) =
            (((indexed i).indices (v, g)).val (port, edge)).val) ∧
      (∀ a, y.mem (widths + (arcNumber _ _ _ a).val) = (N i).width a) ∧
      (∀ a, y.mem (routes + (arcNumber _ _ _ a).val) = (arcNumber _ _ _ ((L i).route a)).val) ∧
      s * B ≠ 0 ∧ Fits w (T.routes.route + arcs) ∧
      ∀ a, Fits w ((termNetwork (L i) (N i) hn nl slots (term i)).width a)) →
    ∃ z, ExecWithin w (CheckedChoice.writer decideCode flag (handoffCode ports slots e) writerZero)
        (x.banks regs) z (t + (if choice.isSome then cost + 1 else 2)) ∧
      z.regs (flag.castAdd 93) = choice.isSome.toNat ∧
      (choice = none → z = y.banks regs) ∧
      (∀ a < T.widths.template, z.mem a = y.mem a) ∧
      ∀ i, choice = some i → output i z.mem := by
  intro work T regs arcs cost output ready
  have zero : regs writerZero = 0 := by
    simp only [regs, writerZero, handoffInitial, initial, Data.banks, Fin.addCases_left]
    rfl
  obtain ⟨inputs, oldW, oldR, oldI, sep⟩ := workspace_layout (d := restored) before rawEnd
  let P (i : I) (a : Data 93) := output i a.mem ∧ ∀ b < T.widths.template, a.mem b = y.mem b
  obtain ⟨z, both, verdict, skipped, success⟩ := CheckedChoice.exec_writer
    (q := handoffCode ports slots e) (u := cost) flag writerZero regs run zero choice bit P (by
      intro i hit
      obtain ⟨indices, ws, rs, den, room, fits⟩ := ready i hit
      obtain ⟨a, written, tables, selected, widths, routes, kept⟩ :=
        handoff_exec (L i) (N i) ports hn nl slots (term i) (indexed i) e T
          work.maxima work.inputs y.mem inputs oldW oldR oldI sep indices ws rs den room fits
      exact ⟨a, written, ⟨tables, selected, widths, routes⟩, kept⟩)
  refine ⟨z, both, verdict, skipped, ?_, fun i h => (success i h).1⟩
  cases h : choice with
  | none => rw [skipped h]; exact fun _ _ => rfl
  | some i => exact (success i h).2

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativePortTables
