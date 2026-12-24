/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init -- shake: keep
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Positivity.Finset

/-!
# Definitions

Monotone circuits and bipartite graphs. Perfect matchings, degrees,
connected components
and cliques are those of Mathlib.

An input of a circuit or of a span program is given as the set of the variables that have the value
1. So if the variables
are the possible edges, an input is a graph.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

namespace MonotoneMatching

open _root_.Finset

/-! ## Monotone circuits -/

/-- An input gate, which reads a variable in `ι`, or an AND or OR of any set of gates in `G`. The
AND and the OR of no gates
are the constants 1 and 0. -/
inductive Gate (ι G : Type)
  | input (i : ι)
  | and (children : Set G)
  | or (children : Set G)

/-- The gates that feed a gate. -/
def Gate.children {ι G : Type} : Gate ι G → Set G
  | .input _ => ∅
  | .and s | .or s => s

/-- A monotone circuit with variables in `ι`. Its size is the number of its gates, with the input
gates included. -/
structure MonotoneCircuit (ι : Type) where
  /-- The number of gates, the input gates included. -/
  size : ℕ
  /-- The gate at each position. -/
  gate : Fin size → Gate ι (Fin size)
  acyclic : ∀ g, ∀ g' ∈ (gate g).children, g' < g
  /-- The output gate. -/
  output : Fin size

namespace MonotoneCircuit
variable {ι : Type}

/-- `C.Fires X g` says that the gate `g` has the value 1 on the input `X`. -/
inductive Fires (C : MonotoneCircuit ι) (X : Set ι) : Fin C.size → Prop
  | input {g i} : C.gate g = .input i → i ∈ X → Fires C X g
  | and {g s} : C.gate g = .and s → (∀ g' ∈ s, Fires C X g') → Fires C X g
  | or {g s g'} : C.gate g = .or s → g' ∈ s → Fires C X g' → Fires C X g

/-- The output gate has the value 1. -/
def Accepts (C : MonotoneCircuit ι) (X : Set ι) : Prop := C.Fires X C.output

/-- The circuit decides the property `P`. -/
def Decides (C : MonotoneCircuit ι) (P : Set ι → Prop) : Prop := ∀ X, C.Accepts X ↔ P X

/-- The circuit decides the property `P` for the subsets of `Γ`. -/
def DecidesWithin (C : MonotoneCircuit ι) (Γ : Set ι) (P : Set ι → Prop) : Prop := ∀ X ⊆ Γ,
    (C.Accepts X ↔ P X)

end MonotoneCircuit

/-- Every monotone circuit that performs the `n`-th task has size `2 ^ Ω(n)`. -/
def NeedsExponentialSize {ι : ℕ → Type} (Task : ∀ n, MonotoneCircuit (ι n) → Prop) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ C, Task n C → (2 : ℝ) ^ (c * n) ≤ C.size

/-! ## Bipartite graphs -/

/-- A bipartite graph whose two sides are copies of `V`. The edge `(u, w)` joins `u` on the left to
`w` on the right. -/
abbrev BipartiteGraph (V : Type) := Set (V × V)

section
variable {V : Type}

/-- The same graph, on the disjoint union of its two sides. -/
def toSimpleGraph (X : BipartiteGraph V) : SimpleGraph (V ⊕ V) := .fromEdgeSet ((fun e =>
    s(.inl e.1, .inr e.2)) '' X)

/-- The graph has a perfect matching. -/
def HasPerfectMatching (X : BipartiteGraph V) : Prop := ∃ M : (toSimpleGraph X).Subgraph,
    M.IsPerfectMatching

/-- The whole graph is a perfect matching. -/
def IsPerfectMatching (M : BipartiteGraph V) : Prop :=
    (⊤ : (toSimpleGraph M).Subgraph).IsPerfectMatching

open Classical in
/-- Every vertex, on either side, has at most `Δ` neighbors. -/
def DegreeAtMost [Fintype V] (Γ : BipartiteGraph V) (Δ : ℕ) : Prop :=
    (toSimpleGraph Γ).maxDegree ≤ Δ

/-- Some union of connected components has exactly one more vertex on the right than on the left.
Its left vertices are `L`
and its right vertices are `R`. -/
def HasSurplus (X : BipartiteGraph V) : Prop := ∃ L R : Finset V, (∀ e ∈ X,
    e.1 ∈ L ↔ e.2 ∈ R) ∧ #R = #L + 1

/-- The circuit accepts the perfect matchings of `Γ`, and rejects the subgraphs of `Γ` that have a
surplus. -/
def MonotoneCircuit.Separates (C : MonotoneCircuit (V × V)) (Γ : BipartiteGraph V) : Prop :=
  (∀ M ⊆ Γ, IsPerfectMatching M → C.Accepts M) ∧ ∀ X ⊆ Γ, HasSurplus X → ¬C.Accepts X

end

end MonotoneMatching

end Cslib.CryptoNotes
