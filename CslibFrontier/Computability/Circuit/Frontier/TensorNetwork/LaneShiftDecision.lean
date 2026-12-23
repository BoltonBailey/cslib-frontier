/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.WidthOnlyBlockIteration
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryLayoutHistory
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftShrinkDecision
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftRefreshDecoder

/-!
# Decision trees accept translated tapes

A decision tree of an iteration of blocks reads the private tapes of all visited blocks and
returns a summand. Translating the lanes by a terminal lane `s` acts on these tapes by
`BlockTables.tapeShift`. If the input widths are invariant under this translation, then whenever
the tree accepts a tape it also accepts the translate. The two summands have the same layout
bits, hence by `BlockTables.VertexIteration.eq_of_layouts` the same placement history.

The proof compares two decision trees whose input widths agree under translation. For one block,
`ShrinkDecisionTree.read_rowsPerm` transports the shrinking guesses. The equal layout bits
identify the two pre-refresh levels, and `RefreshNumbering.refresh_read_shift` transports the
refresh words of the branch reached. The output widths of the two summands then agree under
translation, which is the input hypothesis of the next block, so an iteration follows by
induction on the first tree.

## Main results

* `BlockTables.IterationDecision.read_tapeShift`: an iteration decision accepts translated tapes.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables

open PortRefresh RefreshNumbering

variable {K D : Type} [CommSemiring K] [Fintype D] [DecidableEq D] {B : BlockTables K D}

/-- `RefreshNumbering.refresh_read_shift` for the refresh branch of a block decision, across two
equal pre-refresh levels. -/
private theorem refresh_read_shift_of_eq (v : B.Valid) {n r : ℕ} (t : BitString r)
    {L L' : Level n (2 ^ B.port) (B.port + r)} (hL : L = L') {N : L.Network K}
    {N' : L'.Network K}
    (hw : ∀ a, N'.width (shiftNum (refreshLaneEmbed B.port r t) a) = N.width a) {J J' : Type}
    (raw : (plan L N).RawIndex B.table (2 ^ B.degrees.headD B.port) B.portRate B.portCharge J)
    (raw' : (plan L' N').RawIndex B.table (2 ^ B.degrees.headD B.port) B.portRate B.portCharge J')
    {out : J → (L.refresh B.graph v.portOrder v.loopless B.slots).Network K}
    {out' : J' → (L'.refresh B.graph v.portOrder v.loopless B.slots).Network K}
    (selected : J → (plan L N).PortTerm (G := B.graph) (K := K))
    (selected' : J' → (plan L' N').PortTerm (G := B.graph) (K := K))
    (agrees : ∀ k, out k = termNetwork L N v.portOrder v.loopless B.slots (selected k))
    (agrees' : ∀ k, out' k = termNetwork L' N' v.portOrder v.loopless B.slots (selected' k))
    (indexed : ∀ k, (selected k).IndexedPayload (2 ^ B.degrees.headD B.port) B.resolution
      B.power B.portRate B.portCharge)
    (indexed' : ∀ k, (selected' k).IndexedPayload (2 ^ B.degrees.headD B.port) B.resolution
      B.power B.portRate B.portCharge)
    (readback : ∀ k x e, (((indexed k).indices x).val e).val = (raw.rows k x).val e)
    (readback' : ∀ k x e, (((indexed' k).indices x).val e).val = (raw'.rows k x).val e)
    {w : Fin n × BitString r → Fin (2 ^ B.port) × D → ℕ} {k : J}
    (h : (SelectionDecoder.refresh raw).read w = some k) :
    ∃ k', (SelectionDecoder.refresh raw').read (w ∘ shiftNum t) = some k' ∧
      ∀ a, (out' k').width (shiftNum t a) = (out k).width a := by
  subst hL
  obtain ⟨k', hk', hout⟩ := refresh_read_shift t v.portOrder v.loopless B.slots hw raw raw' h
    (selected k) selected' (indexed k) indexed' (readback k) readback'
  exact ⟨k', hk', fun a => by rw [agrees', agrees]; exact hout a⟩

/-- Two block decisions on one level, with input widths agreeing under translation by the block
lane of `t`: when the first accepts a tape, the second accepts its translate by `selectionShift`,
with a block of the same layout bits whose output widths agree under translation by `t`. -/
private theorem BlockDecision.read_selectionShift {v : B.Valid} {n r : ℕ} (t : BitString r)
    {L : Level n (2 ^ B.degrees.headD B.port) (laneBits B.port r B.degrees)}
    {N₁ N₂ : L.Network K} {I₁ I₂ : Type}
    {F₁ : I₁ → Level (B.nextBases n) (2 ^ B.degrees.headD B.port) r}
    {F₂ : I₂ → Level (B.nextBases n) (2 ^ B.degrees.headD B.port) r}
    {M₁ : (i : I₁) → (F₁ i).Network K} {M₂ : (i : I₂) → (F₂ i).Network K}
    {P₁ : (i : I₁) → BlockVertexHistory B.graph v.portOrder v.loopless B.slots B.degrees L (F₁ i)}
    {P₂ : (i : I₂) → BlockVertexHistory B.graph v.portOrder v.loopless B.slots B.degrees L (F₂ i)}
    {dec₁ : SelectionDecoder (B.SelectionTape n r) I₁}
    {dec₂ : SelectionDecoder (B.SelectionTape n r) I₂}
    (d₁ : B.BlockDecision v N₁ I₁ F₁ M₁ P₁ dec₁) (d₂ : B.BlockDecision v N₂ I₂ F₂ M₂ P₂ dec₂)
    (hw : ∀ a, N₂.width (shiftNum (BlockVertexHistory.blockLaneEmbed B.port r B.degrees t) a) =
      N₁.width a)
    {w : B.SelectionTape n r} {i : I₁} (h : dec₁.read w = some i) :
    ∃ i', dec₂.read (B.selectionShift t w) = some i' ∧ (P₂ i').layouts = (P₁ i).layouts ∧
      ∀ a, (M₂ i').width (shiftNum t a) = (M₁ i).width a := by
  cases d₁ with
  | pair decision raw selected agrees indexed readback _ =>
  cases d₂ with
  | pair decision' raw' selected' agrees' indexed' readback' _ =>
  obtain ⟨w₁, w₂⟩ := w
  obtain ⟨h₁, h₂⟩ := (SelectionDecoder.pair_read_some _ _ _ _ _).mp h
  obtain ⟨k, hk, hlay, hM⟩ :=
    decision.read_rowsPerm (refreshLaneEmbed B.port r t) rfl decision' hw h₁
  obtain ⟨hF, -⟩ := ShrinkVertexHistory.eq_of_layouts _ _ hlay.symm
  obtain ⟨k', hk', hout⟩ := refresh_read_shift_of_eq v t hF hM (raw i.1) (raw' k)
    (selected i.1) (selected' k) (agrees i.1) (agrees' k) (indexed i.1) (indexed' k)
    (readback i.1) (readback' k) h₂
  exact ⟨⟨k, k'⟩, (SelectionDecoder.pair_read_some _ _ _ _ _).mpr ⟨hk, hk'⟩, hlay, hout⟩

/-- Two iteration decisions on equal levels, with input widths agreeing under translation by the
input lane of `s`: when the first accepts a tape, the second accepts its translate by `tapeShift`,
with a placement history of the same layout bits. -/
private theorem IterationDecision.read_tapeShift_of_eq {v : B.Valid} {r : ℕ} (s : BitString r)
    {t n : ℕ}
    {L₁ : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r t)} {N₁ : L₁.Network K}
    {I₁ : Type} {F₁ : I₁ → Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r}
    {M₁ : (i : I₁) → (F₁ i).Network K} {P₁ : (i : I₁) → VertexIteration B r t L₁ (F₁ i)}
    {dec₁ : SelectionDecoder (B.IterationTape r t n) I₁}
    (d₁ : B.IterationDecision v r t L₁ N₁ I₁ F₁ M₁ P₁ dec₁) :
    ∀ {L₂ : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r t)} {N₂ : L₂.Network K}
      {I₂ : Type} {F₂ : I₂ → Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r}
      {M₂ : (i : I₂) → (F₂ i).Network K} {P₂ : (i : I₂) → VertexIteration B r t L₂ (F₂ i)}
      {dec₂ : SelectionDecoder (B.IterationTape r t n) I₂},
      L₁ = L₂ → B.IterationDecision v r t L₂ N₂ I₂ F₂ M₂ P₂ dec₂ →
      (∀ a, N₂.width (shiftNum (B.iterationLaneEmbed r t s) a) = N₁.width a) →
      ∀ {τ : B.IterationTape r t n} {i : I₁}, dec₁.read τ = some i →
      ∃ i', dec₂.read (B.tapeShift s t n τ) = some i' ∧ (P₂ i').layouts = (P₁ i).layouts := by
  induction d₁ with
  | nil L N =>
    rintro _ _ _ _ _ _ _ rfl d₂ _ _ _ _
    cases d₂
    exact ⟨(), rfl, rfl⟩
  | cons decision _ ih =>
    rintro _ _ _ _ _ _ _ rfl d₂ hw ⟨τ₁, τ₂⟩ x h
    cases d₂ with
    | cons decision' subtrees' =>
    obtain ⟨h₁, h₂⟩ := (SelectionDecoder.pair_read_some _ _ _ _ _).mp h
    obtain ⟨i', hi', hlay, hH⟩ :=
      BlockDecision.read_selectionShift (B.iterationLaneEmbed r _ s) decision decision' hw h₁
    obtain ⟨hA, -⟩ := BlockVertexHistory.eq_of_layouts _ _ hlay.symm
    obtain ⟨j', hj', hlays⟩ := ih x.1 hA (subtrees' i') hH h₂
    exact ⟨⟨i', j'⟩, (SelectionDecoder.pair_read_some _ _ _ _ _).mpr ⟨hi', hj'⟩,
      congrArg₂ List.cons hlay hlays⟩

/-- **An iteration decision accepts translated tapes.** If the input widths are invariant under
translation by the input lane of `s`, then whenever the decoder accepts a tape, it also accepts
its translate by `tapeShift`, with a placement history of the same layout bits. -/
theorem IterationDecision.read_tapeShift {v : B.Valid} {r : ℕ} (s : BitString r) {t n : ℕ}
    {L : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r t)} {N : L.Network K} {I : Type}
    {F : I → Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r}
    {M : (i : I) → (F i).Network K} {P : (i : I) → VertexIteration B r t L (F i)}
    {dec : SelectionDecoder (B.IterationTape r t n) I}
    (d : B.IterationDecision v r t L N I F M P dec)
    (hw : ∀ a, N.width (shiftNum (B.iterationLaneEmbed r t s) a) = N.width a)
    {τ : B.IterationTape r t n} {i : I} (h : dec.read τ = some i) :
    ∃ i', dec.read (B.tapeShift s t n τ) = some i' ∧ (P i').layouts = (P i).layouts :=
  read_tapeShift_of_eq s d rfl d hw h

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
