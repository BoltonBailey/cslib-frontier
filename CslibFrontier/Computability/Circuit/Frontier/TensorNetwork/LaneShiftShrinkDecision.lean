/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryShrinkDecisionTree
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryLayoutHistory
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftTape
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinarySelectionDecoder
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftDemand
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftOutputWidths
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkGridLocality

/-!
# Translating accepted shrinking tapes

`ShrinkDecisionTree.read_rowsPerm` compares two decoders with translated input
widths. At each stage equal demands let the second decoder accept the permuted
row payloads. This identifies the next layout and propagates the width relation.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkDecisionTree

open Geometry SixPartyLayout ShrinkVertexStep

variable {K : Type} [CommSemiring K] {S : ShrinkGrid K} {port suffix : ℕ}

/-- Permuting the rows of an accepted tape preserves the layout history and
translates the output widths, even when the two trees use different index types. -/
theorem read_rowsPerm (s : BitString (port + suffix)) {js : List ℕ} {n : ℕ}
    {A₁ : Level n (2 ^ js.headD port) (laneBits port suffix js)} {N₁ : A₁.Network K} {I₁ : Type}
    {F₁ : I₁ → Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    {H₁ : (i : I₁) → (F₁ i).Network K}
    {P₁ : (i : I₁) → ShrinkVertexHistory port suffix js A₁ (F₁ i)}
    {c₁ : PayloadCodec (guessRows port suffix js n) I₁}
    (d₁ : ShrinkDecisionTree S port suffix js A₁ N₁ I₁ F₁ H₁ P₁ c₁) :
    ∀ {A₂ : Level n (2 ^ js.headD port) (laneBits port suffix js)} {N₂ : A₂.Network K}
      {I₂ : Type} {F₂ : I₂ → Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
      {H₂ : (i : I₂) → (F₂ i).Network K}
      {P₂ : (i : I₂) → ShrinkVertexHistory port suffix js A₂ (F₂ i)}
      {c₂ : PayloadCodec (guessRows port suffix js n) I₂},
      A₁ = A₂ → ShrinkDecisionTree S port suffix js A₂ N₂ I₂ F₂ H₂ P₂ c₂ →
      (∀ a, N₂.width (shiftNum (historyLaneEmbed port suffix js s) a) = N₁.width a) →
      ∀ {w : PayloadTape (guessRows port suffix js n)} {i : I₁}, c₁.read w = some i →
      ∃ i', c₂.read (w ∘ rowsPerm port suffix js n s) = some i' ∧
        (P₂ i').layouts = (P₁ i).layouts ∧ ∀ a, (H₂ i').width (shiftNum s a) = (H₁ i).width a := by
  induction d₁ with
  | nil A N =>
    rintro _ _ _ _ _ _ _ rfl d₂ hw _ _ _
    cases d₂
    exact ⟨(), rfl, rfl, hw⟩
  | @cons j n js A N I B M place idx B₀ source demands terms J F H paths codecs branches
      ih =>
    rintro _ N₂ _ _ _ _ _ rfl d₂ hw w x h
    cases d₂ with
    | @cons _ _ _ _ _ _ B' M' place' idx' _ source' demands' terms' _ _ _ _ codecs' branches' =>
    let t := historyLaneEmbed port suffix js s
    let R := rowShift n j (laneBits port suffix js) (3 * quarter (2 ^ j)) t
    obtain ⟨h₁, h₂⟩ := (SelectionDecoder.pair_read_some _ _ _ _ _).mp h
    have hdem (row) : idx'.demand row = idx.demand (R row) := by
      rw [demands', demands, source.demandAt_motifAt_congr source' N₂ row]
      have eq := source.demandAt_shiftMotif t (N := N) (N' := N₂) hw
        (source.motifAt (R row))
      unfold R at eq
      rw [← source.motifAt_rowShift t, rowShift_involutive] at eq
      exact eq
    obtain ⟨i', read₁, agree⟩ := PayloadCodec.ofIndex_read_comp idx idx' R hdem h₁
    obtain ⟨term, hM, _, hlay, grid, hrows⟩ := terms x.1
    obtain ⟨term', hM', _, hlay', grid', hrows'⟩ := terms' i'
    have hwidth (row) : term'.width ((place' i').motifAt row) =
        term.width ((place x.1).motifAt (R row)) := by
      refine grid.width_eq_of_demand S grid' ((hrows' row).1.trans ((hdem row).trans
        (hrows (R row)).1.symm)) fun p => ((hrows' row).2 p).trans ?_
      rw [agree]
      exact ((hrows (R row)).2 p).symm
    have hlayout := layout_eq_of_rows (place x.1) (place' i') hlay hlay' R hwidth
    obtain ⟨hB, hout⟩ := outputWidth_shift_of_rows (place x.1) (place' i') hlayout.symm t term
      term' hwidth
    have hBM (a) : (M' i').width (shiftNum t a) = (M x.1).width a := by
      rw [hM, hM']
      exact hout a
    obtain ⟨v', hv', hlays, hH⟩ := ih x.1 hB (branches' i') hBM h₂
    let rest := guessRows port suffix js (n * 2 ^ tagBits (2 ^ j))
    let tape := w ∘ rowsPerm port suffix (j :: js) n s
    have first : tape ∘ Fin.castAdd rest = (w ∘ Fin.castAdd rest) ∘ R :=
      funext fun i => congrArg w (rowsPerm_castAdd port suffix j js n s i)
    erw [← first] at read₁
    refine ⟨⟨i', v'⟩, (SelectionDecoder.pair_read_some _ _ _ _ _).mpr ⟨read₁, ?_⟩,
      congrArg₂ List.cons hlayout hlays, hH⟩
    exact (congrArg (codecs' i').read
      (funext fun i => congrArg w (rowsPerm_natAdd port suffix j js n s i))).trans hv'

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkDecisionTree
