/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Graph.Conditions
public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Lifting.Labeling
public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Graph.Hardness
import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Graph.Strategy

/-!
# A blown-up expander is hard

This is where the proof comes together. On an expander of degree `d`, the liar survives while we
hold a fraction `1 / (10 d)`
of the answers. Tables of a length that depends only on `d` hide these answers in perfect matchings
and in graphs with a
surplus, and leak a smaller fraction than that. So a circuit that tells the two kinds of input apart
has more than `2ᵛ` gates,
where `v` is the number of nodes.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

namespace MonotoneMatching

open _root_.Finset _root_.Equiv

/-! ## The lengths of the tables, in the order in which they are chosen -/

/-- The length `J_H` of the positive tables at the holes. -/
def holeLength (d : ℕ) : ℕ := max 1 (4 * d ^ 3 * tolerance d 1 4 (40 * d) ^ 2)

/-- The length `J_P` of the positive tables at the pigeons. -/
def pigeonLength (d : ℕ) : ℕ :=
    max (holeLength d) (4 * (d * holeLength d ^ d) ^ 3 * tolerance d 1 4 (40 * d) ^ 2)

/-- The length `L` of the negative tables, which is the number of blocks at a node. -/
def blockCount (d : ℕ) : ℕ :=
    max (pigeonLength d) (16 * d ^ 3 * tolerance d (densityBound d (pigeonLength d)) 600 (40
    * d) ^ 2)

variable {A P : Type} [Fintype A] [Fintype P] [DecidableEq P]

/-- The design with these lengths. -/
def design (π : A → Perm P) (h₀ : P) : Design A P where
  π := π
  h₀ := h₀
  JH := holeLength (Fintype.card A)
  JP := pigeonLength (Fintype.card A)
  L := blockCount (Fintype.card A)
  JH_pos := le_max_left 1 _
  JH_le := le_max_left _ _
  JP_le := le_max_left _ _

/-- The positive and negative inputs hide the liar's answers, except for a fraction `1 / (40 d)`. -/
private def graphHiding [AddCommGroup A] [DecidableEq A] (π : A → Perm P) (h₀ : P) {k : ℕ}
    (hk : Fintype.card (P ⊕ P) ≤ 40 * Fintype.card A * (k + 1)) :
    Hiding (Violates π h₀) k (design π h₀).positive (design π h₀).negative where
  lawκ := Cslib.Probability.PMF.pi fun _ => layoutLaw _ _ _
  lawρ := Cslib.Probability.PMF.uniformOfFintype _
  encodePos := (design π h₀).encodePos
  encodeNeg := (design π h₀).encodeNeg
  approximablePos := Design.approximable_encodePos _ hk (le_max_right _ _) (le_max_right _ _)
  approximableNeg := Design.approximable_encodeNeg _ hk (le_max_right _ _)
  conflict κ _ _ ξ hξ _ he := (Design.violates_of_leaves hξ he).imp fun _ violated b x hx absent =>
    violated b x hx fun stays => absent ⟨Design.positive_subset _ κ ξ he, stays⟩

/-- **Proposition 4.8.** A circuit that accepts the positive inputs and rejects the negative ones
has more than `2ᵛ` gates. -/
theorem design_hard [AddCommGroup A] [DecidableEq A] {π : A → Perm P} (expands : Expands π) (h₀ : P)
    (large : 90 * (Fintype.card A + 1) ≤ Fintype.card P) {C : MonotoneCircuit _}
    (accepts : ∀ κ ξ, C.Accepts ((design π h₀).positive κ ξ)) (rejects : ∀ ρ x,
        ¬C.Accepts ((design π h₀).negative ρ x)) :
    2 ^ Fintype.card (P ⊕ P) < C.size := by
  have nodes := Fintype.card_sum (α := P) (β := P)
  -- The DNFs have the width `k = ⌊v / (40 d)⌋`.
  obtain ⟨k, lower, upper⟩ : ∃ k, 40 * Fintype.card A * k ≤ Fintype.card (P ⊕ P) ∧
      Fintype.card (P ⊕ P) ≤ 40 * Fintype.card A * (k + 1) :=
    ⟨_, Nat.mul_div_le _ _, (Nat.lt_mul_div_succ _ (Nat.mul_pos (by omega) Fintype.card_pos)).le⟩
  obtain ⟨liar⟩ := expands.exists_liar h₀ (k := k) (by linarith)
  exact (graphHiding π h₀ upper).size_gt liar (by omega) accepts rejects

/-- The positive inputs are perfect matchings, and the negative inputs have a surplus. -/
private theorem hardToSeparate_design [AddCommGroup A] {π : A → Perm P} (expands : Expands π)
    (h₀ : P) (large : 90 * (Fintype.card A + 1) ≤ Fintype.card P) :
    HardToSeparate (design π h₀).graph (2 ^ Fintype.card (P ⊕ P)) := by
  classical
  exact fun C ⟨accepts, rejects⟩ => design_hard expands h₀ large
    (fun κ ξ => accepts _ (Design.positive_subset _ κ ξ) (Design.positive_isPerfectMatching _ κ ξ))
    fun ρ x => rejects _ (fun _ he => he.1) (Design.negative_hasSurplus _ ρ x)

/-- **Every expander becomes hard when its nodes are blown up by a constant `t`,** which depends
only on its degree. -/
theorem blowUp_hard (A : Type) [Fintype A] [Nonempty A] : ∃ t > 0, ∃ m₀ : ℕ,
    ∀ (P : Type) [Fintype P] [DecidableEq P]
    (π : A → Perm P),
        Expands π → m₀ ≤ Fintype.card P → HardToSeparate (blowUp π (Fin t)) (2 ^ (2
        * Fintype.card P)) := by
  -- Identify the colors with the integers modulo `d`.
  have : NeZero (Fintype.card A) := ⟨Fintype.card_ne_zero⟩
  have : AddCommGroup A := (Fintype.equivOfCardEq (ZMod.card (Fintype.card A)).symm).addCommGroup
  refine ⟨blockCount (Fintype.card A) * (Fintype.card A * pigeonLength (Fintype.card A)) + 1,
      Nat.succ_pos _,
    90 * (Fintype.card A + 1), fun P _ _ π expands large => ?_⟩
  obtain ⟨h₀⟩ : Nonempty P := Fintype.card_pos_iff.1 (by omega)
  have hard := hardToSeparate_design expands h₀ large
  rw [Fintype.card_sum, ← two_mul] at hard
  -- The blocks of a node fit among its `t` vertices.
  have fits (u) : Fin (design π h₀).L × (design π h₀).Q u ↪
      Fin (blockCount (Fintype.card A) * (Fintype.card A * pigeonLength (Fintype.card A)) + 1) := by
    refine (Function.Embedding.nonempty_of_card_le ?_).some
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact Nat.le_succ_of_le (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ((design π h₀).J'_le u)))
  refine hard.embed ⟨fun v => (v.node, fits v.node (v.block, v.destination)), ?_⟩ (fun _ he => he)
    fun _ _ => .inl rfl
  rintro ⟨u, l, q⟩ ⟨u', l', q'⟩ h
  obtain rfl : u = u' := congrArg Prod.fst h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((fits u).injective (congrArg Prod.snd h))
  rfl

end MonotoneMatching

end Cslib.CryptoNotes
