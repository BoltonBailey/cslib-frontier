/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryShrinkGuessTape
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryVertexHistory
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkGuessTape
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOwnedShrinking
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryMotifOrder
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectedLayout

/-!
# Physical words along a typed shrinking history

A public degree schedule determines the number of rows at every depth. Each prefix gives
the actual selected lengths for the current motif order. The remaining rows are interpreted
at the numbered child network produced by that very term.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Geometry SixPartyLayout

/-- At each level the supplied physical prefix gives the payload of the actual selected
term and hence the numbered network at which the suffix must be read. -/
def MatchesGuessTape {K : Type*} [CommSemiring K] (S : ShrinkGrid K) {port suffix : ℕ} :
    {js : List ℕ} → {n : ℕ} → {A : Level n (2 ^ js.headD port) (laneBits port suffix js)} →
    {B : Level (beforeRefresh js n) (2 ^ port) (port + suffix)} →
    ShrinkVertexHistory port suffix js A B →
    A.Network K → B.Network K → PayloadTape (guessRows port suffix js n) → Prop
  | [], _, _, _, .nil _, N, M, _ => M = N
  | j :: js, n, _, _, .cons step after, N, M, tape =>
    let count := ShrinkVertexStep.bundleCount n j (laneBits port suffix js) * (3 * quarter (2 ^ j))
    let tail := guessRows port suffix js (n * 2 ^ tagBits (2 ^ j))
    ∃ term : step.geometry.PackedTerm (step.inputNetwork N) step.layout (2 ^ js.headD port)
        (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))),
      term.order = ShrinkVertexStep.relativeBundleOrder step.geometry ∧
      step.layout = cheaperLayout term.width ∧
      ∃ data : S.SelectedGridTerm (step.inputNetwork N) term,
        (∀ (i : Fin count) e, ((data.choice (step.motifAt i)).val e).val =
          tape (Fin.castAdd tail i) (supplyOrder.symm e)) ∧
        MatchesGuessTape S after (step.outputNumbering.network term.network) M
          (tape ∘ Fin.natAdd count)
termination_by structural history => history

/-- The width bound follows the very networks selected by the tape. Adding one
to each width lets the same factor cover zero widths and the empty history. -/
theorem MatchesGuessTape.width_le {K : Type*} [CommSemiring K] {S : ShrinkGrid K}
    {port suffix n W : ℕ} {js : List ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {B : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    {hist : ShrinkVertexHistory port suffix js A B} {N : A.Network K} {M : B.Network K}
    {words : PayloadTape (guessRows port suffix js n)}
    (matched : MatchesGuessTape S hist N M words) (bound : ∀ e, N.width e ≤ W) :
    ∀ e, M.width e + 1 ≤ (S.fieldFactor + 1) ^ js.length * (W + 1) := by
  induction hist generalizing W with
  | nil A =>
    change M = N at matched
    subst M
    intro e
    simpa only [List.length_nil, pow_zero, Nat.one_mul] using Nat.add_le_add_right (bound e) 1
  | cons step tail ih =>
    obtain ⟨term, _, _, grid, _, later⟩ := matched
    have next := PlacementTable.NativeGraphAdmission.selected_output_le step N term grid bound
    intro e
    refine (ih later next e).trans ?_
    rw [List.length_cons, pow_succ, Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    rw [Nat.add_mul S.fieldFactor, Nat.one_mul, Nat.mul_comm S.fieldFactor]
    exact Nat.add_le_add_left (Nat.succ_pos W) _

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
