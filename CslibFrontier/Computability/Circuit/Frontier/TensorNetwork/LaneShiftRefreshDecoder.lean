/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinarySelectionDecoder
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftRefreshWidths
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftSelectedShrinks
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftIterationTape

/-!
# Decoding a translated refresh tape

`refresh_read_shift` transports an accepted choice together with the
widths of the network it selects. The two enumerations of admitted rows
may have different index types. For two already selected blocks,
`selectionShift_widths` also compares the shrinking stages, without
requiring enumerations of the legal refresh rows.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open PortRefresh RotationMap

private theorem indexed_widths {K D : Type} [CommSemiring K] [Fintype D]
    {n p r out pad d d' B s C C' : ℕ} {rate rate' : ℚ}
    {ports : RotationMap (Fin (2 ^ p)) D}
    {L : Level n (2 ^ p) (p + r)} {N N' : L.Network K} (t : BitString r)
    (hn : 2 ≤ 2 ^ p) (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin out)
    (hw : ∀ a, N'.width (shiftNum (refreshLaneEmbed p r t) a) = N.width a)
    {term : (plan L N).PortTerm (G := ports) (K := K)}
    {term' : (plan L N').PortTerm (G := ports) (K := K)}
    (ip : term.IndexedPayload d B s rate C) (ip' : term'.IndexedPayload d' B s rate' C')
    (rows : ∀ y e, ((ip'.indices y).val e).val = ((ip.indices (shiftNum t y)).val e).val) :
    ∀ a, (termNetwork L N' hn nl slots term').width (shiftNum t a) =
      (termNetwork L N hn nl slots term).width a := by
  refine termNetwork_width_shift L t hn nl slots hw term term' ?_
  intro y
  funext e
  rw [(term'.template (shiftNum t y)).width_eq e, (term.template y).width_eq e,
    ← ip'.copies_eq, ← ip.copies_eq, ← ip'.header_eq, ← ip.header_eq,
    ← ip'.payload_eq, ← ip.payload_eq, rows, shiftNum_involutive, blockWidth_shift L t hw y]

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
  refine ⟨j, hit, indexed_widths t hn nl slots hw ip (ip' j) ?_⟩
  intro y e
  rw [rows', rows, same]

open NativeOwnerSchedule

/-- Translating both private arrays preserves the chosen shrinking data and the
intermediate and restored widths. No agreement on the scalar templates is needed. -/
theorem selectionShift_widths {K D : Type} [CommSemiring K] [Fintype D]
    (T : BlockTables K D) {n r : ℕ} (t : BitString r)
    (hn : 2 ≤ 2 ^ T.port) (nl : ∀ v i, T.graph.neighbor v i ≠ v)
    {A : Level n (2 ^ T.degrees.headD T.port) (laneBits T.port r T.degrees)}
    {L : Level (beforeRefresh T.degrees n) (2 ^ T.port) (T.port + r)}
    {hist : ShrinkVertexHistory T.port r T.degrees A L}
    {N N' : A.Network K} {M M' : L.Network K}
    {words words' : PayloadTape (guessRows T.port r T.degrees n)}
    (sel : SelectedShrinks T.grid T.port r hist N M words)
    (sel' : SelectedShrinks T.grid T.port r hist N' M' words')
    {term : (plan L M).PortTerm (G := T.graph) (K := K)}
    {term' : (plan L M').PortTerm (G := T.graph) (K := K)}
    {d d' B s C C' : ℕ} {rate rate' : ℚ}
    (ip : term.IndexedPayload d B s rate C) (ip' : term'.IndexedPayload d' B s rate' C')
    (tapes : (words', fun y e => ((ip'.indices y).val e).val) =
      T.selectionShift t (words, fun y e => ((ip.indices y).val e).val))
    (hw : ∀ a, N'.width (shiftNum (BlockVertexHistory.blockLaneEmbed T.port r T.degrees t) a) =
      N.width a) :
    let u := refreshLaneEmbed T.port r t
    sel.ShiftAgree u sel' ∧ (∀ a, M'.width (shiftNum u a) = M.width a) ∧
      ∀ a, (termNetwork L M' hn nl T.slots term').width (shiftNum t a) =
        (termNetwork L M hn nl T.slots term).width a := by
  intro u
  obtain ⟨agree, mid⟩ := SelectedShrinks.shiftAgree_of_rowsPerm u sel sel'
    (congrArg Prod.fst tapes) hw
  exact ⟨agree, mid, indexed_widths t hn nl T.slots mid ip ip'
    (fun y e => congrFun (congrFun (congrArg Prod.snd tapes) y) e)⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
