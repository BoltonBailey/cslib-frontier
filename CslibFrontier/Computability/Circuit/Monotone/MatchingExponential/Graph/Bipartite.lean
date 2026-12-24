/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Definitions
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Positivity.Finset

/-!
# Bipartite graphs, side by side

The definitions speak of a simple graph on the union of the two sides. The proofs keep the sides
apart: for them a perfect
matching is a permutation, and a degree is the size of a row or of a column.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

public section

namespace Cslib.CryptoNotes

namespace MonotoneMatching

open _root_.SimpleGraph

variable {V : Type} {Γ X Y M : BipartiteGraph V} {u w : V} {Δ : ℕ}

@[simp] theorem adj_inl_inr : (toSimpleGraph X).Adj (.inl u) (.inr w) ↔ (u, w) ∈ X :=
    by simp [toSimpleGraph]

@[simp] theorem adj_inr_inl : (toSimpleGraph X).Adj (.inr w) (.inl u) ↔ (u, w) ∈ X :=
    by simp [toSimpleGraph]

@[simp] theorem not_adj_inl_inl : ¬(toSimpleGraph X).Adj (.inl u) (.inl w) :=
    by simp [toSimpleGraph]

@[simp] theorem not_adj_inr_inr : ¬(toSimpleGraph X).Adj (.inr u) (.inr w) :=
    by simp [toSimpleGraph]

/-! ## Perfect matchings -/

theorem isPerfectMatching_perm (σ : Equiv.Perm V) : IsPerfectMatching {e : V × V | σ e.1 = e.2} :=
  Subgraph.isPerfectMatching_iff.2 fun
    | .inl u => ⟨.inr (σ u), by simp, by simp⟩
    | .inr w => ⟨.inl (σ.symm w), by simp, by simp [Equiv.eq_symm_apply]⟩

theorem IsPerfectMatching.hasPerfectMatching (h : IsPerfectMatching M) : HasPerfectMatching M := ⟨⊤,
    h⟩

private theorem HasPerfectMatching.mono (h : HasPerfectMatching X) (hXY : X ⊆ Y) :
    HasPerfectMatching Y :=
  let ⟨M, perfect⟩ := h
  ⟨{ M with adj_sub := fun edge =>
      fromEdgeSet_mono (Set.image_mono hXY) (M.adj_sub edge) }, perfect⟩

theorem hasPerfectMatching_iff : HasPerfectMatching X ↔ ∃ σ : Equiv.Perm V, ∀ u, (u, σ u) ∈ X := by
  refine ⟨fun ⟨M, perfect⟩ =>
      ?_, fun ⟨σ, edges⟩ => (isPerfectMatching_perm σ).hasPerfectMatching.mono ?_⟩
  · rw [Subgraph.isPerfectMatching_iff] at perfect
    have left (u) : ∃ w, M.Adj (.inl u) (.inr w) :=
      (Sum.exists.1 (perfect (.inl u)).exists).resolve_left fun ⟨_, edge⟩ =>
          not_adj_inl_inl edge.adj_sub
    have right (w) : ∃ u, M.Adj (.inr w) (.inl u) :=
      (Sum.exists.1 (perfect (.inr w)).exists).resolve_right fun ⟨_, edge⟩ =>
          not_adj_inr_inr edge.adj_sub
    choose f hf using left
    choose g hg using right
    exact ⟨⟨f, g, fun u => Sum.inl_injective ((perfect _).unique (hg _) (hf u).symm),
      fun w =>
          Sum.inr_injective ((perfect _).unique (hf _) (hg w).symm)⟩, fun u =>
          adj_inl_inr.1 (hf u).adj_sub⟩
  · rintro ⟨u, w⟩ (rfl : σ u = w)
    exact edges u

theorem HasPerfectMatching.exists_subset (h : HasPerfectMatching X) : ∃ M ⊆ X,
    IsPerfectMatching M := by
  obtain ⟨σ, edges⟩ := hasPerfectMatching_iff.1 h
  refine ⟨_, ?_, isPerfectMatching_perm σ⟩
  rintro ⟨u, w⟩ (rfl : σ u = w)
  exact edges u

/-- A perfect matching would match the right vertices of a union of components with its left
vertices. -/
theorem HasSurplus.not_hasPerfectMatching (h : HasSurplus X) : ¬HasPerfectMatching X := by
  rw [hasPerfectMatching_iff]
  rintro ⟨σ, edges⟩
  obtain ⟨L, R, closed, surplus⟩ := h
  have : L.card = R.card := Finset.card_equiv σ fun u => closed _ (edges u)
  omega

/-! ## Degrees -/

variable [Fintype V]

theorem degreeAtMost_iff : DegreeAtMost Γ Δ ↔ (∀ u, {w |
    (u, w) ∈ Γ}.ncard ≤ Δ) ∧ ∀ w, {u | (u, w) ∈ Γ}.ncard ≤ Δ := by
  classical
  have degree (a) : (toSimpleGraph Γ).degree a = ((toSimpleGraph Γ).neighborSet a).ncard := by
    rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have row (u) : (toSimpleGraph Γ).neighborSet (.inl u) = .inr '' {w |
      (u, w) ∈ Γ} := by ext (_ | _) <;> simp
  have column (w) : (toSimpleGraph Γ).neighborSet (.inr w) = .inl '' {u |
      (u, w) ∈ Γ} := by ext (_ | _) <;> simp
  trans ∀ a, (toSimpleGraph Γ).degree a ≤ Δ
  · exact ⟨fun h a => (degree_le_maxDegree _ a).trans h, maxDegree_le_of_forall_degree_le _ _⟩
  · simp only [Sum.forall, degree, row, column, Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_image_of_injective _ Sum.inr_injective]

end MonotoneMatching

end Cslib.CryptoNotes
