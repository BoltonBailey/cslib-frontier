/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkPayloadWords
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkNetworkTerms

/-!
# Expanding one weighted shrinking level over legal row guesses

The input contraction is the sum over complete legal eight-word rows indexed in any chosen
physical motif order. Each row assignment gives one child, its selected payloads, and the
same energy and width bounds. Rows whose child value is zero are included in this index set.

## Main results

* `ShrinkGrid.decodeGuesses` matches word assignments with joint payloads.
* `ShrinkGrid.physical_children_words_widthOnly` transports the expansion and its bounds
  to the physical row indices before the input tensors are chosen.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.ShrinkGrid

open Geometry SixPartyLayout Compressor

variable {K : Type*} {X T L : Type} [AddGroup T] {d count : ℕ} {G : Geometry X T L d}
    (S : ShrinkGrid K)

/-- Public shape of the guesses at a numbered shrinking node and the exact finite index
of its complete family of legal row assignments. -/
structure GuessIndex (S : ShrinkGrid K) (count : ℕ) (I : Type) where
  /-- The two physical demand lengths of each motif. -/
  demand : Fin count → Demand → ℕ
  /-- Coordinates of the fixed base table used by each motif. -/
  direction : Fin count → Demand → Fin (S.resolution + 1)
  /-- Each coordinate is computed from the old widths. -/
  direction_eq : ∀ i e, (direction i e).val = gridDirection (demand i) S.resolution S.power e
  /-- One child index for each complete legal payload assignment. -/
  rows : I ≃ ((i : Fin count) → {words : Fin 8 → ℕ //
    LegalPayload S.rate.num.toNat (-S.rate.num).toNat S.rate.den S.allowance
      (gridCopies (demand i) S.resolution S.power) S.power (S.shape (direction i)).bound
      (demand i) words})

/-- One legal word vector at every numbered motif. The bounds come from the actual grid. -/
abbrev WordAssignments (O : G.BundleOrder) (w : Dart X T L d → ℕ)
    (z : G.Motif → Demand → Fin (S.resolution + 1)) (num : Fin count ≃ G.Motif) :=
  (i : Fin count) → {words : Fin 8 → ℕ // LegalPayload S.rate.num.toNat (-S.rate.num).toNat
    S.rate.den S.allowance (gridCopies (O.demandAt w (num i)) S.resolution S.power) S.power
    (S.shape (z (num i))).bound (O.demandAt w (num i)) words}

-- Numbering the motifs gives the index used in the width-only expansion.
example (O : G.BundleOrder) (w : Dart X T L d → ℕ)
    (z : G.Motif → Demand → Fin (S.resolution + 1)) (num : Fin count ≃ G.Motif)
    (dirs : ∀ m e, (z m e).val = gridDirection (O.demandAt w m) S.resolution S.power e) :
    S.GuessIndex count (S.WordAssignments O w z num) :=
  ⟨fun i => O.demandAt w (num i), fun i => z (num i), fun i => dirs (num i), Equiv.refl _⟩

/-- Decode the numerical row at each motif independently and reindex into the weighted term. -/
def decodeGuesses (O : G.BundleOrder) (w : Dart X T L d → ℕ)
    (z : G.Motif → Demand → Fin (S.resolution + 1)) (num : Fin count ≃ G.Motif) :
    S.WordAssignments O w z num ≃ S.JointPayload O w z :=
  num.piCongr fun i =>
    ((payloadWordsEquiv _ _ _ S.allowance _ S.power _ S.rate.den_pos
      (O.demandAt w (num i))).symm).trans
      (Equiv.subtypeEquivRight fun _ => by
        have hn : (S.rate.num.toNat : ℚ) - (-S.rate.num).toNat = S.rate.num := by
          exact_mod_cast Int.toNat_sub_toNat_neg S.rate.num
        rw [hn, S.rate.num_div_den])

/-- Decoding reads exactly the physical payload column at the corresponding motif. -/
theorem decodeGuesses_read (O : G.BundleOrder) (w : Dart X T L d → ℕ)
    (z : G.Motif → Demand → Fin (S.resolution + 1)) (num : Fin count ≃ G.Motif)
    (row : S.WordAssignments O w z num) (i : Fin count) (e : Supply) :
    (((S.decodeGuesses O w z num row) (num i)).val e).val =
      (row i).val (supplyOrder.symm e) := by
  unfold decodeGuesses
  rw [Equiv.piCongr_apply_apply]
  rfl

variable [CommSemiring K] [Nontrivial K] [Fintype X] [Fintype T] [Fintype L]
  [DecidableEq X] [DecidableEq T] [DecidableEq L]

open scoped Classical in
/-- For fixed widths, legal rows index the children of every input network. Decoding the
rows determines each layout and each child width independently of the input tensors. -/
theorem physical_children_words_widthOnly {j : ℕ} (O : G.BundleOrder)
    (w : Dart X T L d → ℕ) (expands : S.Expands O w) (pad : Equiv.Perm T)
    (num : Fin count ≃ G.Motif)
    (pos : ∀ e, 0 < slotCount (2 ^ (2 * d + 1) * d) d (2 ^ j) e)
    {ρ C : ℝ} (bound : BundleOrder.PhysicalBound S.rate S.allowance ρ C d j) :
    ∃ z : G.Motif → Demand → Fin (S.resolution + 1),
      (∀ m e, (z m e).val = gridDirection (O.demandAt w m) S.resolution S.power e) ∧
      let Rows := S.WordAssignments O w z num
      let width (row : Rows) (m : G.Motif) := (S.decodeGuesses O w z num row m).width
      ∃ (_ : Fintype Rows), Nonempty Rows ∧
      ∃ layout : Rows → Bool, (∀ row, layout row = cheaperLayout (width row)) ∧
      ∀ N : G.InputNetwork K, N.width = w →
      ∃ child : (row : Rows) → G.OutputNetwork (layout row) (2 ^ j) pad K,
        (∀ row, (child row).width = G.paddedWidth (width row)) ∧
        N.value = ∑ row, (child row).value ∧
        (∀ row, Nonempty (KernelWidthHistory N.width (child row).width (S.kernelFactor d))) ∧
        (∀ row, ∃ term : G.PackedTerm N (layout row) (2 ^ j) pad,
          child row = term.network ∧ term.order = O ∧ layout row = cheaperLayout term.width ∧
          ∃ data : S.SelectedGridTerm N term, ∀ i e,
            ((data.choice (num i)).val e).val = (row i).val (supplyOrder.symm e)) ∧
        (∀ row, (child row).energy ≤ ρ * N.energy +
          C * (Fintype.card (OldPosition X T L d) : ℝ) ^ 2) ∧
        (∀ W, (∀ e, N.width e ≤ W) → ∀ row e,
          (child row).width e ≤ (W + 1) * S.fieldFactor) := by
  classical
  obtain ⟨z, dirs, ⟨payload⟩, layout, hlayout, spec⟩ :=
    S.physical_children_widthOnly O w expands pad pos bound
  let decode := S.decodeGuesses O w z num
  let := Fintype.ofEquiv _ decode.symm
  refine ⟨z, dirs, inferInstance, ⟨decode.symm payload⟩, layout ∘ decode,
    fun row => hlayout (decode row), ?_⟩
  intro N hN
  obtain ⟨child, widths, sum, history, terms, energy, width⟩ := spec N hN
  refine ⟨fun row => child (decode row), fun row => widths (decode row),
    sum.trans (decode.sum_comp (fun k => (child k).value)).symm, fun row => history (decode row),
    ?_, fun row => energy (decode row), fun W h row => width W h (decode row)⟩
  intro row
  obtain ⟨term, eq, ord, lay, data, read⟩ := terms (decode row)
  exact ⟨term, eq, ord, lay, data, fun i e =>
    (read (num i) e).trans (S.decodeGuesses_read O w z num row i e)⟩

end Cslib.Circuits.Frontier.ShrinkPacking.ShrinkGrid
