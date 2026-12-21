/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryMatchedWidths

/-!
# Selected terms along a shrinking tape

`MatchesGuessTape` asserts that the physical tape matches some choices. The type
`SelectedShrinks` stores those terms and their grid data so a later construction can
inspect the chosen fields at each step. `SelectedShrinks.of_match` supplies a witness
without choosing a distinguished representative.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeOwnerSchedule

open Geometry SixPartyLayout ShrinkVertexStep

variable {K : Type*} [CommSemiring K]

/-- The actual admitted term and grid at each stage of a weighted shrinking summand. -/
inductive SelectedShrinks (S : ShrinkGrid K) (port suffix : ℕ) :
    {js : List ℕ} → {n : ℕ} → {A : Level n (2 ^ js.headD port) (laneBits port suffix js)} →
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)} →
    ShrinkVertexHistory port suffix js A C → A.Network K → C.Network K →
    PayloadTape (guessRows port suffix js n) → Type _
  | nil {n} {A : Level n (2 ^ port) (port + suffix)} (N : A.Network K) (words : PayloadTape 0) :
      SelectedShrinks S port suffix (.nil A) N N words
  | cons {n j : ℕ} {js : List ℕ}
      {A : Level n (2 ^ j) (shrinkBits j (laneBits port suffix js))}
      {B : Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ js.headD port) (laneBits port suffix js)}
      {C : Level (beforeRefresh js (n * 2 ^ tagBits (2 ^ j))) (2 ^ port) (port + suffix)}
      {step : ShrinkVertexStep A B} {rest : ShrinkVertexHistory port suffix js B C}
      {N : A.Network K} {M : C.Network K}
      {words : PayloadTape (guessRows port suffix (j :: js) n)}
      (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout (2 ^ js.headD port)
        (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
      (order : term.order = relativeBundleOrder step.geometry)
      (layout : step.layout = cheaperLayout term.width)
      (grid : S.SelectedGridTerm (step.inputNetwork N) term)
      (stored : ∀ (i : Fin (bundleCount n j (laneBits port suffix js) * (3 * quarter (2 ^ j)))) e,
        ((grid.choice (step.motifAt i)).val e).val =
          words (Fin.castAdd (guessRows port suffix js _) i) (supplyOrder.symm e))
      (later : SelectedShrinks S port suffix rest (step.outputNumbering.network term.network) M
        (words ∘ Fin.natAdd (bundleCount n j (laneBits port suffix js) * (3 * quarter (2 ^ j))))) :
      SelectedShrinks S port suffix (.cons step rest) N M words

/-- The actual decoder provides a selected term witness at every shrinking phase. -/
theorem SelectedShrinks.of_match (S : ShrinkGrid K) {port suffix n : ℕ} {js : List ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    (hist : ShrinkVertexHistory port suffix js A C) (N : A.Network K) (M : C.Network K)
    (words : PayloadTape (guessRows port suffix js n))
    (matched : MatchesGuessTape S hist N M words) :
    Nonempty (SelectedShrinks S port suffix hist N M words) := by
  induction hist with
  | nil A =>
    change M = N at matched
    subst M
    exact ⟨.nil N words⟩
  | cons step tail ih =>
    obtain ⟨term, order, layout, grid, stored, later⟩ := matched
    obtain ⟨chosen⟩ := ih _ _ _ later
    exact ⟨.cons term order layout grid stored chosen⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeOwnerSchedule
