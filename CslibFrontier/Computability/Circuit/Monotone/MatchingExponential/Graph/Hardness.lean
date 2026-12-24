/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Circuits.Projection
import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Circuits.Basic
import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Graph.Bipartite
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Positivity.Finset

/-!
# Telling perfect matchings from graphs with a surplus

A circuit that decides perfect matching solves this problem. Its hardness passes from one graph to
another along projections.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

namespace MonotoneMatching

open _root_.Finset

variable {V W : Type}

/-- A circuit that tells the perfect matchings of `Γ` from its subgraphs with a surplus has more
than `s` gates. -/
def HardToSeparate (Γ : BipartiteGraph V) (s : ℕ) : Prop := ∀ C : MonotoneCircuit (V × V),
    C.Separates Γ → s < C.size

theorem MonotoneCircuit.DecidesWithin.separates {C : MonotoneCircuit (V × V)} {Γ : BipartiteGraph V}
    (h : C.DecidesWithin Γ HasPerfectMatching) : C.Separates Γ :=
  ⟨fun M hM perfect => (h M hM).2 perfect.hasPerfectMatching,
    fun X hX surplus accepts => surplus.not_hasPerfectMatching ((h X hX).1 accepts)⟩

/-- **Reductions.** Hardness passes along a projection that preserves perfect matchings and
surpluses. -/
theorem HardToSeparate.reduce {Γ : BipartiteGraph V} {Γ' : BipartiteGraph W} {s : ℕ} (h :
    HardToSeparate Γ s)
    (Φ : BipartiteGraph V → BipartiteGraph W) (projection : IsProjection Φ) (subgraph : ∀ X ⊆ Γ,
        Φ X ⊆ Γ')
    (matching : ∀ X ⊆ Γ, HasPerfectMatching X → HasPerfectMatching (Φ X)) (surplus : ∀ X,
        HasSurplus X → HasSurplus (Φ X)) :
    HardToSeparate Γ' s := by
  rintro C ⟨accepts, rejects⟩
  obtain ⟨C', size, same⟩ := C.exists_projection projection
  refine size ▸ h C' ⟨fun M hM perfect => ?_, fun X hX hs => ?_⟩
  · obtain ⟨M', hM', perfect'⟩ := (matching M hM perfect.hasPerfectMatching).exists_subset
    exact (same M).2 ((accepts M' (hM'.trans (subgraph M hM)) perfect').mono hM')
  · exact mt (same X).1 (rejects _ (subgraph X hX) (surplus X hs))

/-- A graph is hard if it contains a copy of a hard graph, and joins each of its other vertices to
its twin on the other side. -/
theorem HardToSeparate.embed {Γ : BipartiteGraph V} {Γ' : BipartiteGraph W} {s : ℕ} (h :
    HardToSeparate Γ s)
    (f : V ↪ W) (edges : ∀ e ∈ Γ, (f e.1, f e.2) ∈ Γ') (twins : ∀ w ∉ Set.range f, (w,
        w) ∈ Γ') : HardToSeparate Γ' s := by
  apply h.reduce fun X => {e | (∃ u w, (u, w) ∈ X ∧ e = (f u, f w)) ∨ ∃ w ∉ Set.range f, e = (w, w)}
  case projection =>
    intro e
    by_cases old : ∃ u w, e = (f u, f w)
    · obtain ⟨u, w, rfl⟩ := old
      refine .inr ⟨(u, w), fun X => ⟨?_, fun hX => .inl ⟨u, w, hX, rfl⟩⟩⟩
      rintro (⟨u', w', hX, eq⟩ | ⟨w', new, eq⟩)
      · rwa [f.injective (Prod.mk.inj eq).1, f.injective (Prod.mk.inj eq).2]
      · exact (new ⟨u, (Prod.mk.inj eq).1⟩).elim
    · exact .inl ⟨_, fun X => or_iff_right fun ⟨u, w, _, eq⟩ => old ⟨u, w, eq⟩⟩
  case subgraph =>
    rintro X hX e (⟨u, w, edge, rfl⟩ | ⟨w, new, rfl⟩)
    exacts [edges _ (hX edge), twins w new]
  case matching =>
    simp only [hasPerfectMatching_iff]
    rintro X - ⟨σ, hσ⟩
    refine ⟨σ.viaEmbedding f, fun w => ?_⟩
    by_cases old : w ∈ Set.range f
    · obtain ⟨u, rfl⟩ := old
      exact .inl ⟨u, σ u, hσ u, congrArg _ (σ.viaEmbedding_apply f u)⟩
    · exact .inr ⟨w, old, congrArg _ (σ.viaEmbedding_apply_of_notMem f w old)⟩
  case surplus =>
    rintro X ⟨L, R, closed, surplus⟩
    refine ⟨L.map f, R.map f, ?_, by rwa [card_map, card_map]⟩
    rintro e (⟨u, w, edge, rfl⟩ | ⟨w, new, rfl⟩)
    · simpa using closed _ edge
    · have outside (S : Finset V) : w ∉ S.map f := fun hw =>
        new ((mem_map.1 hw).imp fun _ => And.right)
      exact iff_of_false (outside L) (outside R)

end MonotoneMatching

end Cslib.CryptoNotes
