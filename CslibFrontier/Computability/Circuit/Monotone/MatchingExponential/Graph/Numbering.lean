/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Graph.Hardness
import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Graph.Bipartite
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Positivity.Finset

/-!
# Numbering and padding

A graph with `N` vertices on each side becomes a subgraph of `K_{n,n}` when its vertices are
numbered and `n - N` disjoint edges
are added.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

namespace MonotoneMatching

variable {V : Type} {Γ : BipartiteGraph V} {N n : ℕ} {vertex : ℕ → V}

/-- A number `u < N` stands for `vertex u`. Every other number is joined to its twin on the other
side. -/
def NumberedAdj (Γ : BipartiteGraph V) (N : ℕ) (vertex : ℕ → V) (u w : ℕ) : Prop :=
  u < N ∧ w < N ∧ (vertex u, vertex w) ∈ Γ ∨ N ≤ u ∧ u = w

/-- The resulting graph on the numbers below `n`. -/
def numbered (Γ : BipartiteGraph V) (N : ℕ) (vertex : ℕ → V) (n : ℕ) : BipartiteGraph (Fin n) :=
  {e | NumberedAdj Γ N vertex e.1 e.2}

theorem DegreeAtMost.numbered [Fintype V] {Δ : ℕ} (h : DegreeAtMost Γ Δ) (hΔ : 1 ≤ Δ)
    (injective : ∀ u < N, ∀ w < N,
        vertex u = vertex w → u = w) : DegreeAtMost (numbered Γ N vertex n) Δ := by
  have left (Γ : BipartiteGraph V) (h : ∀ u, {w | (u, w) ∈ Γ}.ncard ≤ Δ) (u : Fin n) :
      {w : Fin n | NumberedAdj Γ N vertex u w}.ncard ≤ Δ := by
    by_cases hu : u < N
    · have old {w : Fin n} (edge : NumberedAdj Γ N vertex u w) := (edge.resolve_right (by omega)).2
      refine le_trans ?_ (h (vertex u))
      exact Set.ncard_le_ncard_of_injOn (fun w : Fin n => vertex w) (fun _ edge => (old edge).2)
        fun _ edge _ edge' same => Fin.ext (injective _ (old edge).1 _ (old edge').1 same)
    · refine le_trans ((Set.ncard_mono fun w edge => ?_).trans (Set.ncard_singleton u).le) hΔ
      exact Fin.ext (edge.resolve_left fun old => hu old.1).2.symm
  rw [degreeAtMost_iff] at h ⊢
  refine ⟨left Γ h.1, fun w =>
      le_of_eq_of_le (congrArg _ (Set.ext fun u => ?_)) (left (Prod.swap ⁻¹' Γ) h.2 w)⟩
  exact or_congr and_left_comm (by dsimp only; omega)

theorem HardToSeparate.numbered [Fintype V] {s : ℕ} (h : HardToSeparate Γ s)
    (injective : ∀ u < N, ∀ w < N,
        vertex u = vertex w → u = w) (card : Fintype.card V = N) (fits : N ≤ n) :
    HardToSeparate (numbered Γ N vertex n) s := by
  let e : Fin N ≃ V := .ofBijective (vertex ·) <| (Fintype.bijective_iff_injective_and_card _).2
    ⟨fun u w same => Fin.ext (injective _ u.isLt _ w.isLt same), by rw [card, Fintype.card_fin]⟩
  have inverse (a : V) : vertex (e.symm a) = a := e.apply_symm_apply a
  refine h.embed (e.symm.toEmbedding.trans (Fin.castLEEmb fits)) ?edges ?twins
  case edges =>
      exact fun ⟨a, b⟩ edge =>
          .inl ⟨(e.symm a).isLt, (e.symm b).isLt, by simpa [inverse] using edge⟩
  case twins => exact fun w new => .inr ⟨not_lt.1 fun old => new ⟨e ⟨w, old⟩, by simp⟩, rfl⟩

end MonotoneMatching

end Cslib.CryptoNotes
