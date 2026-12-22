/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinarySelectedShrinks
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftTape
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftDemand
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftOutputWidths
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkGridLocality

/-!
# Selected shrinking terms on translated tapes

`ShiftAgree` records the input widths and chosen supply values at every
stage. `shiftAgree_of_rowsPerm` recovers these data for any two selections
on related tapes and transports the final widths.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeOwnerSchedule.SelectedShrinks

open Geometry SixPartyLayout ShrinkVertexStep

variable {K : Type} [CommSemiring K] {S : ShrinkGrid K} {port suffix : ℕ}
  (s : BitString (port + suffix))

/-- At each stage translation preserves the input widths and every chosen supply value. -/
@[expose] def ShiftAgree : {js : List ℕ} → {n : ℕ} →
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)} →
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)} →
    {hist : ShrinkVertexHistory port suffix js A C} → {N N' : A.Network K} →
    {M M' : C.Network K} → {words words' : PayloadTape (guessRows port suffix js n)} →
    SelectedShrinks S port suffix hist N M words →
    SelectedShrinks S port suffix hist N' M' words' →
    Prop
  | [], _, _, _, _, _, _, _, _, _, _, .nil .., .nil .. => True
  | _ :: js, _, _, _, _, N, N', _, _, _, _, .cons (step := step) _ _ _ grid _ later,
      .cons _ _ _ grid' _ later' =>
    let t := historyLaneEmbed port suffix js s
    ShiftAgree later later' ∧
      (∀ e, WidthNetwork.width (step.inputNetwork N') (shiftDart t e) =
        WidthNetwork.width (step.inputNetwork N) e) ∧
      ∀ m p, ((grid'.choice (step.geometry.shiftMotif t m)).val p).val =
        ((grid.choice m).val p).val

/-- Related initial widths and rows determine the translated selections and final widths. -/
theorem shiftAgree_of_rowsPerm : {js : List ℕ} → {n : ℕ} →
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)} →
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)} →
    {hist : ShrinkVertexHistory port suffix js A C} → {N N' : A.Network K} →
    {M M' : C.Network K} → {words words' : PayloadTape (guessRows port suffix js n)} →
    (sel : SelectedShrinks S port suffix hist N M words) →
    (sel' : SelectedShrinks S port suffix hist N' M' words') →
    words' = words ∘ rowsPerm port suffix js n s →
    (∀ a, N'.width (shiftNum (historyLaneEmbed port suffix js s) a) = N.width a) →
    sel.ShiftAgree s sel' ∧ ∀ a, M'.width (shiftNum s a) = M.width a
  | [], _, _, _, _, _, _, _, _, _, _, .nil .., .nil .., _, hw => ⟨trivial, hw⟩
  | j :: js, n, _, _, _, N, N', _, _, words, words',
      .cons (step := step) term order _ grid stored later,
      .cons term' order' _ grid' stored' later', hwords, hw => by
    let t := historyLaneEmbed port suffix js s
    have hin := step.inputWidth_shiftDart t hw
    have hchoice (mo : step.geometry.Motif) (p : Supply) :
        ((grid'.choice (step.geometry.shiftMotif t mo)).val p).val =
          ((grid.choice mo).val p).val := by
      obtain ⟨i, rfl⟩ := step.motifAt.surjective mo
      erw [← step.motifAt_rowShift t, stored', stored, hwords, Function.comp_apply,
        rowsPerm_castAdd, rowShift_involutive]
      rfl
    have hdemand (m : step.geometry.Motif) :
        term'.order.demandAt (WidthNetwork.width (step.inputNetwork N'))
            (step.geometry.shiftMotif t m) =
          term.order.demandAt (WidthNetwork.width (step.inputNetwork N)) m := by
      rw [order, order']
      exact step.demandAt_shiftMotif t hw m
    have hwidth (m : step.geometry.Motif) :
        term'.width (step.geometry.shiftMotif t m) = term.width m :=
      grid.width_eq_of_demand S grid' (hdemand m) (hchoice m)
    have hwords' : words' ∘ Fin.natAdd _ =
        (words ∘ Fin.natAdd _) ∘ rowsPerm port suffix js (n * 2 ^ tagBits (2 ^ j)) s := by
      funext i
      erw [hwords, Function.comp_apply, Function.comp_apply, rowsPerm_natAdd]
      rfl
    obtain ⟨agree, widths⟩ := shiftAgree_of_rowsPerm later later' hwords'
      (step.outputWidth_shift t hwidth)
    exact ⟨⟨agree, hin, hchoice⟩, widths⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeOwnerSchedule.SelectedShrinks
