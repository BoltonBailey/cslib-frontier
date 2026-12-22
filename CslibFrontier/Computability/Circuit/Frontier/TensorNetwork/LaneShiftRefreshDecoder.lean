/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinarySelectionDecoder
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftRefreshWidths

/-!
# Decoding a translated refresh tape

`refresh_read_shift` transports an accepted choice together with the
widths of the network it selects. The two enumerations of admitted rows
may have different index types.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open PortRefresh RotationMap

/-- If the input widths translate, a translated table of raw guesses selects
a refresh network whose output widths translate. The index data need only
agree with the raw rows at the chosen source and the possible targets. -/
theorem refresh_read_shift {K D : Type} [CommSemiring K] [Fintype D]
    {n p r d₀ pad B s C : ℕ} {rate : ℚ} {ports : RotationMap (Fin (2 ^ p)) D}
    {S : (z : RefreshTie (Fin (2 ^ p)) → Fin (B + 1)) →
      RefreshTable ports (fun a => s * (z a).val) K}
    {L : Level n (2 ^ p) (p + r)} {N N' : L.Network K} (t : BitString r)
    (hn : 2 ≤ 2 ^ p) (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
    (hw : ∀ a, N'.width (shiftNum (refreshLaneEmbed p r t) a) = N.width a)
    {I J : Type*} (idx : (plan L N).RawIndex S d₀ rate C I)
    (idx' : (plan L N').RawIndex S d₀ rate C J)
    {w : Fin n × BitString r → Fin (2 ^ p) × D → ℕ} {k : I}
    (h : (SelectionDecoder.refresh idx).read w = some k)
    (term : (plan L N).PortTerm (G := ports) (K := K))
    (terms : J → (plan L N').PortTerm (G := ports) (K := K))
    (ip : term.IndexedPayload d₀ B s rate C)
    (ip' : ∀ j, (terms j).IndexedPayload d₀ B s rate C)
    (rows : ∀ x e, ((ip.indices x).val e).val = (idx.rows k x).val e)
    (rows' : ∀ j x e, (((ip' j).indices x).val e).val = (idx'.rows j x).val e) :
    ∃ j, (SelectionDecoder.refresh idx').read (w ∘ shiftNum t) = some j ∧
      ∀ a, (termNetwork L N' hn nl slots (terms j)).width (shiftNum t a) =
        (termNetwork L N hn nl slots term).width a := by
  have block (y : Fin n × BitString r) :
      (plan L N').blockWidth y = (plan L N).blockWidth (shiftNum t y) := by
    rw [← blockWidth_shift L t hw (shiftNum t y), shiftNum_involutive]
  obtain ⟨j, hit, same⟩ := SelectionDecoder.refresh_read_comp idx idx' (shiftNum t) block h
  refine ⟨j, hit, termNetwork_width_shift L t hn nl slots hw term (terms j) ?_⟩
  intro y
  funext e
  rw [((terms j).template (shiftNum t y)).width_eq e, (term.template y).width_eq e,
    ← (ip' j).copies_eq, ← ip.copies_eq, ← (ip' j).header_eq, ← ip.header_eq,
    ← (ip' j).payload_eq, ← ip.payload_eq,
    rows', rows, same, shiftNum_involutive, blockWidth_shift L t hw y]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
