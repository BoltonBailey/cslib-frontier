/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Graph.Pigeons
public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Lifting.LongTables
public import Mathlib.GroupTheory.Perm.ViaEmbedding
import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Graph.Bipartite
import CslibFrontier.Tactic.PositivityLemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The graph and the inputs

Each node is replaced by `L` blocks, and each block has a row of vertices with sign `+` and a row
with sign `-`, on opposite
sides of the graph.

A positive input is a perfect matching. It picks `J` external blocks at each node, and joins each of
them to every external
block of every neighbor. Its table holds a permutation for each external block, which gives each
vertex of sign `+` its
destination. The other blocks are matched within themselves.

A negative input consists of the edges that do not leave a set `U`. Its table says of each block
whether `U` misses it or
contains a pair of its vertices. One more vertex, at the closed hole, unbalances `U`.

Here the closed hole has `L` blocks and two tables like any other node. Its external blocks are
fixed, and its negative table
is ignored.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

namespace MonotoneMatching

open _root_.Finset _root_.Equiv

/-- The graph of pigeons and holes, the closed hole, and the lengths of the tables. -/
structure Design (A P : Type) where
  /-- The graph of pigeons and holes, as a family of permutations. -/
  π : A → Perm P
  /-- The closed hole. -/
  h₀ : P
  /-- The length of the positive tables at the holes. -/
  JH : ℕ
  /-- The length of the positive tables at the pigeons. -/
  JP : ℕ
  /-- The length of the negative tables, which is the number of blocks at a node. -/
  L : ℕ
  JH_pos : 0 < JH
  JH_le : JH ≤ JP
  JP_le : JP ≤ L

/-- Whether the vertices of a node that lie on the given side have the sign `+`. At a pigeon, these
are on the right. -/
def isPlus {P : Type} (right : Bool) : P ⊕ P → Bool
  | .inl _ => right
  | .inr _ => !right

/-- The paper's `ψ`: a permutation that joins the two vertices of the allowed pair. -/
def Allowed.perm {Q : Type} [DecidableEq Q] : Allowed (Q × Q) → Perm Q
  | .empty => 1
  | .only w | .either w => swap w.1 w.2

namespace Design

variable {A P : Type} (G : Design A P)

/-- The number of external blocks at a node. -/
@[reducible] def J : P ⊕ P → ℕ
  | .inl _ => G.JP
  | .inr _ => G.JH

/-- The number of external blocks at each of its neighbors. -/
@[reducible] def J' : P ⊕ P → ℕ
  | .inl _ => G.JH
  | .inr _ => G.JP

theorem J_le (u) : G.J u ≤ G.JP := by cases u; exacts [le_rfl, G.JH_le]
theorem J'_le (u) : G.J' u ≤ G.JP := by cases u; exacts [G.JH_le, le_rfl]
instance (u) : Nonempty (Fin (G.J u)) := ⟨0, by
    cases u; exacts [G.JH_pos.trans_le G.JH_le, G.JH_pos]⟩
instance (u) : Nonempty (Fin (G.J' u)) := ⟨0, by
    cases u; exacts [G.JH_pos, G.JH_pos.trans_le G.JH_le]⟩

/-- A destination: a color, which points to a neighbor, and one of that neighbor's external blocks.
Each row of a block has
one vertex for each destination. -/
abbrev Q (u : P ⊕ P) := A × Fin (G.J' u)

/-- A vertex of either side: a node, one of its blocks, and a place in the row of that block. -/
structure Vertex where
  /-- The node of the vertex. -/
  node : P ⊕ P
  /-- The block of the vertex, among the `L` blocks at its node. -/
  block : Fin G.L
  /-- The place of the vertex in the row of its block, which is a destination. -/
  destination : G.Q node

/-- The vertices as dependent triples, which enumerate them. -/
def vertexEquiv : G.Vertex ≃ Σ u, Fin G.L × G.Q u where
  toFun v := ⟨v.node, v.block, v.destination⟩
  invFun | ⟨u, l, q⟩ => ⟨u, l, q⟩
  left_inv _ := rfl
  right_inv | ⟨_, _, _⟩ => rfl

instance [Fintype A] [Fintype P] : Fintype G.Vertex := .ofEquiv _ G.vertexEquiv.symm

/-- The graph `Γ` joins the vertices of equal or adjacent nodes. -/
def graph : BipartiteGraph G.Vertex :=
  {e | e.1.node = e.2.node ∨ ∃ i, nb G.π e.1.node i = e.2.node}

/-- The parameter of a positive input: which blocks are external, and what `U` may contain in the
others. -/
abbrev Kappa := ∀ u, Layout (Fin (G.J u)) (Fin G.L) (G.Q u × G.Q u)

/-- The tables of a positive input, the paper's `Ξ`. -/
abbrev PosTables := ∀ u, Fin (G.J u) → Perm (G.Q u)

/-- The parameter of a negative input: which external block is active, and a permutation that masks
its entry. -/
abbrev Rho := ∀ u, Fin (G.J u) × Perm (G.Q u)

/-- The tables of a negative input, the paper's `Σ`. -/
abbrev NegTables := ∀ u, Fin G.L → Option (G.Q u × G.Q u)

/-- The first `J` blocks. -/
def firstBlocks (u : P ⊕ P) : Fin (G.J u) ↪ Fin G.L := Fin.castLEEmb ((G.J_le u).trans G.JP_le)

instance (u) : Nonempty (Fin (G.J u) ↪ Fin G.L) := ⟨G.firstBlocks u⟩

/-- For each color, the active block of the neighbor in that direction. -/
def activeAt (ρ : G.Rho) : ∀ u, A → Fin (G.J' u)
  | .inl p, i => (ρ (.inr (G.π i p))).1
  | .inr h, i => (ρ (.inl ((G.π i).symm h))).1

theorem activeAt_pigeon (ρ : G.Rho) (p i) : G.activeAt ρ (.inl p) i = (ρ (.inr (G.π i p))).1 := rfl

theorem activeAt_hole (ρ : G.Rho) (p i) : G.activeAt ρ (.inr (G.π i p)) i = (ρ (.inl p)).1 :=
  congrArg (β := Fin G.JP) (fun p => (ρ (.inl p)).1) ((G.π i).symm_apply_apply p)

/-- The paper's `q_u(i)`: the destination that leads along the color `i` to an active block. -/
def toActive (ρ : G.Rho) (u : P ⊕ P) (i : A) : G.Q u := (i, G.activeAt ρ u i)

/-- An external block of a node together with one of its destinations. -/
structure Port where
  /-- The node of the port. -/
  node : P ⊕ P
  /-- The external block, among the external blocks of the node. -/
  block : Fin (G.J node)
  /-- The destination. -/
  destination : G.Q node

/-- The ports as dependent triples. -/
def portEquiv : G.Port ≃ Σ u, Fin (G.J u) × G.Q u where
  toFun t := ⟨t.node, t.block, t.destination⟩
  invFun | ⟨u, j, q⟩ => ⟨u, j, q⟩
  left_inv _ := rfl
  right_inv | ⟨_, _, _⟩ => rfl

/-- The external block to which a destination points, together with the destination that points
back. -/
def mate : G.Port → G.Port
  | ⟨.inl p, j, i, j'⟩ => ⟨.inr (G.π i p), j', i, j⟩
  | ⟨.inr h, j', i, j⟩ => ⟨.inl ((G.π i).symm h), j, i, j'⟩

theorem mate_involutive : G.mate.Involutive := by
  rintro ⟨p | h, j, i, j'⟩ <;> simp [mate]

variable [DecidableEq P]

/-! ## Positive inputs -/

/-- The external blocks of a node. -/
def external (κ : G.Kappa) (u : P ⊕ P) : Fin (G.J u) ↪ Fin G.L :=
    if u = .inr G.h₀ then G.firstBlocks u else (κ u).external

/-- The place of a port among the vertices. -/
def place (κ : G.Kappa) : G.Port ↪ G.Vertex :=
  (G.portEquiv.toEmbedding.trans (.sigmaMap (.refl _) fun u =>
    (G.external κ u).prodMap (.refl _))).trans G.vertexEquiv.symm.toEmbedding

/-- The matching before any permutation is applied. It joins each port to its mate, and each
internal vertex to its twin. -/
def wiring (κ : G.Kappa) : Perm G.Vertex := (G.mate_involutive.toPerm _).viaEmbedding (G.place κ)

variable [DecidableEq A]

/-- The permutation of the vertices of sign `+` in a block. In an external block, it is the entry of
the table. -/
def route (κ : G.Kappa) (ξ : G.PosTables) (u : P ⊕ P) : Fin G.L → Perm (G.Q u) :=
  Function.extend (G.external κ u) (ξ u) fun l => ((κ u).allowed l).perm

/-- The vertex on the given side that is routed to a place in the wiring. -/
def endpoint (κ : G.Kappa) (ξ : G.PosTables) (right : Bool) : Perm G.Vertex :=
  G.vertexEquiv.symm.permCongr <| sigmaCongrRight fun u =>
      prodShear (.refl _) fun l => bif isPlus right u then (G.route κ ξ u l).symm else .refl _

/-- The positive input `M_κ(ξ)`. -/
def positive (κ : G.Kappa) (ξ : G.PosTables) : BipartiteGraph G.Vertex :=
  {e | ((G.endpoint κ ξ false).symm.trans ((G.wiring κ).trans (G.endpoint κ ξ true))) e.1 = e.2}

theorem positive_isPerfectMatching (κ : G.Kappa) (ξ : G.PosTables) : IsPerfectMatching (G.positive κ
    ξ) :=
  isPerfectMatching_perm _

/-- The edges of the positive input, as the paper lists them. -/
@[elab_as_elim] theorem positive_cases {κ : G.Kappa} {ξ : G.PosTables} {motive : G.Vertex × G.Vertex
    → Prop}
    (internal_pigeon : ∀ p l q, l ∉ Set.range (G.external κ (.inl p)) →
      motive (⟨.inl p, l, q⟩, ⟨.inl p, l, (G.route κ ξ (.inl p) l).symm q⟩))
    (internal_hole : ∀ h l q, l ∉ Set.range (G.external κ (.inr h)) →
      motive (⟨.inr h, l, (G.route κ ξ (.inr h) l).symm q⟩, ⟨.inr h, l, q⟩))
    (minus : ∀ p i j j', motive
      (⟨.inl p, G.external κ (.inl p) j, i, j'⟩, ⟨.inr (G.π i p), G.external κ (.inr (G.π i p)) j',
          i, j⟩))
    (plus : ∀ p i j j', motive
      (⟨.inr (G.π i p), G.external κ (.inr (G.π i p)) j', (ξ (.inr (G.π i p)) j').symm (i, j)⟩,
        ⟨.inl p, G.external κ (.inl p) j, (ξ (.inl p) j).symm (i, j')⟩))
    {e} (he : e ∈ G.positive κ ξ) : motive e := by
  obtain ⟨v, rfl⟩ : ∃ v, e = (G.endpoint κ ξ false v, G.endpoint κ ξ true (G.wiring κ v)) :=
    ⟨(G.endpoint κ ξ false).symm e.1, Prod.ext (apply_symm_apply _ _).symm (Eq.symm he)⟩
  have entry (u j) : G.route κ ξ u (G.external κ u j) = ξ u j :=
      (G.external κ u).injective.extend_apply _ _ j
  by_cases external : v ∈ Set.range (G.place κ)
  · obtain ⟨t, rfl⟩ := external
    rw [show G.wiring κ (G.place κ t) = G.place κ (G.mate t) from Perm.viaEmbedding_apply ..]
    obtain ⟨p | h, j, i, j'⟩ := t
    · exact minus p i j j'
    · obtain ⟨p, rfl⟩ := (G.π i).surjective h
      have := plus p i j' j
      rw [← entry, ← entry] at this
      rwa [show G.mate ⟨.inr (G.π i p), j, i, j'⟩ = _ from G.mate_involutive ⟨.inl p, j', i, j⟩]
  · rw [show G.wiring κ v = v from Perm.viaEmbedding_apply_of_notMem _ _ _ external]
    obtain ⟨u, l, q⟩ := v
    have internal : l ∉ Set.range (G.external κ u) := fun ⟨j, hj⟩ => external ⟨⟨u, j, q⟩, hj ▸ rfl⟩
    cases u
    exacts [internal_pigeon _ l q internal, internal_hole _ l q internal]

theorem positive_subset (κ : G.Kappa) (ξ : G.PosTables) : G.positive κ ξ ⊆ G.graph := fun _ he =>
  G.positive_cases (motive := (· ∈ G.graph)) (fun _ _ _ _ => .inl rfl) (fun _ _ _ _ => .inl rfl)
    (fun _ i _ _ => .inr ⟨i, rfl⟩) (fun _ i _ _ => .inr ⟨i, by simp [nb]⟩) he

/-! ## Negative inputs -/

variable [Zero A]

/-- The vertex of `U` with the given sign in a block, if there is one. -/
def marked (ρ : G.Rho) (x : G.NegTables) (plus : Bool) (u : P ⊕ P) (l : Fin G.L) : Option (G.Q u) :=
  if u = .inr G.h₀ then if plus = false ∧ l
      = G.firstBlocks u (ρ u).1 then some (G.toActive ρ u 0) else none
  else (x u l).map fun w => bif plus then w.1 else w.2

/-- The vertex `v` on the given side lies in `U_ρ(x)`. -/
def InU (ρ : G.Rho) (x : G.NegTables) (right : Bool) (v : G.Vertex) : Prop :=
  G.marked ρ x (isPlus right v.node) v.node v.block = some v.destination

/-- The negative input `Γ - δ(U_ρ(x))`. -/
def negative (ρ : G.Rho) (x : G.NegTables) : BipartiteGraph G.Vertex :=
  {e ∈ G.graph | G.InU ρ x false e.1 ↔ G.InU ρ x true e.2}

omit [DecidableEq A] in
/-- Every pair has one vertex on each side, and the vertex at the closed hole is on the right. -/
theorem negative_hasSurplus [Finite A] [Finite P] (ρ : G.Rho) (x : G.NegTables) : HasSurplus
    (G.negative ρ x) := by
  have := Fintype.ofFinite A
  have := Fintype.ofFinite P
  have : DecidableEq A := Classical.decEq A
  let U (right : Bool) : Finset G.Vertex :=
      {v | G.marked ρ x (isPlus right v.node) v.node v.block = some v.destination}
  have count (right) : #(U right) = ∑ u, ∑ l,
      if (G.marked ρ x (isPlus right u) u l).isSome then 1 else 0 := by
    rw [card_filter, ← G.vertexEquiv.symm.sum_comp, Fintype.sum_sigma]
    refine sum_congr rfl fun u _ => (Fintype.sum_prod_type _).trans (sum_congr rfl fun l _ => ?_)
    have one (o : Option (G.Q u)) : (∑ q,
        if o = some q then 1 else 0) = if o.isSome then 1 else 0 := by cases o <;> simp
    exact .trans (sum_congr rfl fun q _ => by congr) (one (G.marked ρ x (isPlus right u) u l))
  refine ⟨U false, U true, fun e he =>
      by simpa only [U, mem_filter, mem_univ, true_and, InU] using he.2, ?_⟩
  rw [count, count, sum_congr rfl (g := fun u =>
    (∑ l, if (G.marked ρ x (isPlus false u) u l).isSome then 1 else 0) + if u
        = .inr G.h₀ then 1 else 0), sum_add_distrib,
    sum_ite_eq', ite_eq_left (mem_univ _)]
  intro u _
  obtain rfl | ordinary := eq_or_ne u (.inr G.h₀)
  · simp [marked, isPlus]
  · simp [marked, ordinary]

end Design

end MonotoneMatching

end Cslib.CryptoNotes
