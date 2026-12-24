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
# Degree three

Each vertex is replaced by a path, and its edges are attached to every other vertex of the path. We
do this for a union of `Δ + 1`
perfect matchings, so that all the paths have the same length.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

namespace MonotoneMatching

open _root_.Finset _root_.Equiv

variable {V : Type} {Δ : ℕ} (σ : Fin (Δ + 1) → Perm V)

/-- The union of the perfect matchings `σ c`. -/
def unionOfPerms : BipartiteGraph V := {e | ∃ c, σ c e.1 = e.2}

/-- A vertex of a path. It is one of `Δ + 1` *ports* (`.inl`), which stay on the side of the old
vertex, or one of the `Δ` *links*
between them (`.inr`), which go to the other side. -/
abbrev PathVertex (Δ : ℕ) := Fin (Δ + 1) ⊕ Fin Δ

/-- The graph that consists of all the paths and of the edges of `X`. An edge of the matching `σ c`
joins two ports with number
`c`. -/
def split (X : BipartiteGraph V) : BipartiteGraph (V × PathVertex Δ) :=
  {e | match e with
    | ((u, .inl c), (w, .inl c')) => (c = c' ∧ σ c u = w) ∧ (u, w) ∈ X
    | ((u, .inl c), (w, .inr l)) |
        ((u, .inr l), (w, .inl c)) => u = w ∧ (c = l.castSucc ∨ c = l.succ)
    | ((_, .inr _), (_, .inr _)) => False}

/-- A proper coloring of the edges of `split σ X`: an edge joins two ports, or a link to the port
before it or after it. -/
private def edgeColor : PathVertex Δ → PathVertex Δ → Fin 3
  | .inl c, .inr l | .inr l, .inl c => if c = l.castSucc then 1 else 2
  | _, _ => 0

theorem degreeAtMost_split [Fintype V] (X : BipartiteGraph V) : DegreeAtMost (split σ X) 3 := by
  have colored {s : Set (V × PathVertex Δ)} (color : V × PathVertex Δ
      → Fin 3) (proper : s.InjOn color) : s.ncard ≤ 3 := by
    simpa [Set.ncard_univ] using Set.ncard_le_ncard_of_injOn (t := Set.univ) color (fun _ _ =>
        trivial) proper
  have injective (c u w) : σ c u = σ c w → u = w := fun h => (σ c).injective h
  refine degreeAtMost_iff.2 ⟨fun a =>
      colored (edgeColor a.2 ·.2) ?_, fun a => colored (edgeColor ·.2 a.2) ?_⟩ <;>
    rcases a with ⟨u, c | l⟩ <;> rintro ⟨w, c₁ | l₁⟩ h₁ ⟨w', c₂ | l₂⟩ h₂ <;>
    simp only [split, Set.mem_ofPred_eq, edgeColor] at h₁ h₂ ⊢ <;> grind

variable {σ} {X : BipartiteGraph V}

/-- A perfect matching uses one port of each path, and the other ports are matched to the links. -/
private theorem HasPerfectMatching.split [Finite V] (h : HasPerfectMatching X)
    (hX : X ⊆ unionOfPerms σ) : HasPerfectMatching (split σ X) := by
  rw [hasPerfectMatching_iff] at h ⊢
  obtain ⟨τ, hτ⟩ := h
  choose used hused using fun u => hX (hτ u)
  let partner : V × PathVertex Δ → V × PathVertex Δ
    | (u, .inl c) =>
        (used u).insertNth (α := fun _ =>
        V × PathVertex Δ) (τ u, .inl (used u)) (fun l => (u, .inr l)) c
    | (w, .inr l) => (w, .inl ((used (τ.symm w)).succAbove l))
  have onto : Function.Surjective partner := by
    rintro ⟨w, c | l⟩
    · obtain rfl | ⟨l, rfl⟩ := (used (τ.symm w)).eq_self_or_eq_succAbove c
      exacts [⟨(τ.symm w, .inl (used (τ.symm w))), by simp [partner]⟩, ⟨(w, .inr l), rfl⟩]
    · exact ⟨(w, .inl ((used w).succAbove l)), by simp [partner]⟩
  have adjacent (c : Fin (Δ + 1)) (l : Fin Δ) : c.succAbove l = l.castSucc ∨ c.succAbove l
      = l.succ := by
    rw [Fin.succAbove]; split_ifs <;> simp
  refine ⟨.ofBijective partner (Finite.surjective_iff_bijective.1 onto), fun a => ?_⟩
  change (a, partner a) ∈ MonotoneMatching.split σ X
  rcases a with ⟨u, c | l⟩
  · obtain rfl | ⟨l, rfl⟩ := (used u).eq_self_or_eq_succAbove c
    · simp only [partner, Fin.insertNth_apply_same]
      exact ⟨⟨rfl, hused u⟩, hτ u⟩
    · simp only [partner, Fin.insertNth_apply_succAbove]
      exact ⟨rfl, adjacent _ l⟩
  · exact ⟨rfl, adjacent _ l⟩

/-- A path has one more port than links, so the union of the paths of a set has the same surplus as
the set. -/
private theorem HasSurplus.split (h : HasSurplus X) : HasSurplus (split σ X) := by
  obtain ⟨L, R, closed, surplus⟩ := h
  let side (ports links : Finset V) : Finset (V × PathVertex Δ) :=
    ((ports ×ˢ univ).disjSum (links ×ˢ univ)).map (prodSumDistrib V (Fin (Δ
        + 1)) (Fin Δ)).symm.toEmbedding
  refine ⟨side L R, side R L, ?_, ?_⟩
  · rintro ⟨⟨u, c | l⟩, ⟨w, c' | l'⟩⟩ edge
    · simpa [side] using closed _ edge.2
    · simp [side, edge.1]
    · simp [side, edge.1]
    · exact edge.elim
  · simp only [side, card_map, card_disjSum, card_product, card_univ, Fintype.card_fin, surplus]
    ring

/-- **Proposition 4.9.** Splitting the vertices into paths keeps a graph hard. -/
theorem HardToSeparate.split [Finite V] {s : ℕ} (h : HardToSeparate (unionOfPerms σ) s) :
    HardToSeparate (split σ Set.univ) s := by
  refine h.reduce (MonotoneMatching.split σ) ?projection ?subgraph (fun _ hX perfect =>
      perfect.split hX) fun _ => .split
  case projection =>
    rintro ⟨⟨u, c | l⟩, ⟨w, c' | l'⟩⟩
    · by_cases edge : c = c' ∧ σ c u = w
      exacts [.inr ⟨(u, w), fun _ =>
          and_iff_right edge⟩, .inl ⟨False, fun _ => iff_false_intro fun h => edge h.1⟩]
    · exact .inl ⟨u = w ∧ (c = l'.castSucc ∨ c = l'.succ), fun _ => .rfl⟩
    · exact .inl ⟨u = w ∧ (c' = l.castSucc ∨ c' = l.succ), fun _ => .rfl⟩
    · exact .inl ⟨False, fun _ => .rfl⟩
  case subgraph =>
    rintro X - ⟨⟨u, c | l⟩, ⟨w, c' | l'⟩⟩ edge
    exacts [⟨edge.1, trivial⟩, edge, edge, edge]

end MonotoneMatching

end Cslib.CryptoNotes
