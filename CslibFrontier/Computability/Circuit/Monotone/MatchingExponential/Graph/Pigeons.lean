/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Definitions
public import CslibFrontier.Foundations.Combinatorics.Expander.Bipartite
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Positivity.Finset

/-!
# Pigeons and holes

Permutations `π i` of `P`, one for each color `i`, describe a regular bipartite multigraph. Its edge
`(p, i)` has the color
`i` and joins the pigeon `p` to the hole `π i p`. Its vertices are called nodes: `.inl p` is a
pigeon and `.inr h` is a hole.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

namespace MonotoneMatching

open _root_.Finset _root_.Equiv

variable {A P : Type}

/-- The other end of the edge of color `i` at a node. -/
def nb (π : A → Perm P) : P ⊕ P → A → P ⊕ P
  | .inl p, i => .inr (π i p)
  | .inr h, i => .inl ((π i).symm h)

/-- Every set of at most a ninth of the nodes of one side has three times as many neighbors: the
graph, from the pigeons to the holes and from the holes to the pigeons, is a vertex expander in
the sense of `Cslib.Bipartite.IsVertexExpander`. -/
def Expands [Fintype A] [Fintype P] [DecidableEq P] (π : A → Perm P) : Prop :=
  _root_.Cslib.Bipartite.IsVertexExpander (fun p h => ∃ i, π i p = h) (Fintype.card P / 9) 3 ∧
    _root_.Cslib.Bipartite.IsVertexExpander (fun h p => ∃ i, π i p = h) (Fintype.card P / 9) 3

/-- Each node `u` selects its edge of color `z u`, except that the closed hole `h₀` selects none. An
edge is violated if it is
selected at only one end. -/
def Violates (π : A → Perm P) (h₀ : P) (z : P ⊕ P → A) (e : P × A) : Prop :=
  ¬(z (.inl e.1) = e.2 ↔ π e.2 e.1 ≠ h₀ ∧ z (.inr (π e.2 e.1)) = e.2)

/-- Each node is replaced by a copy of `T` on either side. A left and a right vertex are adjacent if
their nodes are equal or
adjacent. -/
def blowUp (π : A → Perm P) (T : Type) : BipartiteGraph ((P ⊕ P) × T) := {e |
    (Prod.fst ∘ Prod.fst) e = (Prod.fst ∘ Prod.snd) e ∨
      ∃ i, nb π ((Prod.fst ∘ Prod.fst) e) i = (Prod.fst ∘ Prod.snd) e}

end MonotoneMatching

end Cslib.CryptoNotes
