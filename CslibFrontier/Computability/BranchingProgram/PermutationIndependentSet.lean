/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.NondeterministicSubstitution
public import CslibFrontier.Computability.Complexity.FineGrained.PermutationIndependentSet
import CslibFrontier.Tactic.FinsetCard

/-!
# Read-once nondeterministic branching programs for bipartite permutation independent set

An input to the problem with parameter `n` is a set of conflict edges between pairs in
`[n] × [n]`, given as one bit for each of the `n ^ 4` potential edges
(`Cslib.Complexity.BipartiteEdge`). Every syntactically read-once nondeterministic branching
program deciding Bipartite Permutation Independent Set on these bits has `n ! ≤ 2 * size`
[Glinskih, Theorem 18][Glinskih2024], so its size is `2 ^ Ω(n log n)`.

The proof passes to the complement, the bipartite permutation clique problem
[Glinskih, Lemma 17][Glinskih2024], and counts bottlenecks
[Glinskih, proof of Theorem 18][Glinskih2024]. For permutations `σ`, `τ` the clique graph of
`(σ, τ)` is accepted along a route. Cut the route at the first contact at which the edges tested
positively touch every vertex of the clique. Two cliques cut at the same node and edge can be
recombined into an accepted graph with exactly `n ^ 2` edges, which is again a clique, and this
forces `σ` or `τ` to agree. So each node and edge serve at most `2 * n !` of the `(n !) ^ 2` pairs.

## Main definitions

* `Cslib.Complexity.BipartiteEdge`: a potential conflict edge with parameter `n`.
* `Cslib.Complexity.BipartitePermutationGraph.ofIndicator`: the graph marked by one bit for each
  potential edge.

## Main results

* `Cslib.BranchingPrograms.NBP.factorial_le_of_hasLiveBound_independentSet`: original
  sparse-reread lower bound charging a record of up to `r` live signed tests at the cut.
* `Cslib.BranchingPrograms.NBP.factorial_le_two_mul_size_of_forall_accepts_iff_clique`: the lower
  bound for bipartite permutation clique.
* `Cslib.BranchingPrograms.NBP.factorial_le_two_mul_size_of_forall_accepts_iff_independentSet`:
  the lower bound for bipartite permutation independent set.

## References

* [L. Glinskih, *Circuits and branching programs in meta-complexity*, Chapter 3][Glinskih2024]
-/

public section

namespace Cslib.Complexity

/-- A potential conflict edge of a bipartite permutation graph with parameter `n`, with the left
end `(j, k)` and the right end `(j', k')`: it forbids `π₁ j = k` together with `π₂ j' = k'`. -/
structure BipartiteEdge (n : ℕ) where
  /-- The left end `(j, k)`: the edge forbids `π₁ j = k`. -/
  left : Fin n × Fin n
  /-- The right end `(j', k')`: the edge forbids `π₂ j' = k'`. -/
  right : Fin n × Fin n
  deriving DecidableEq

namespace BipartiteEdge

variable {n : ℕ}

/-- An edge is its left end and its right end, so there are finitely many. -/
instance : Fintype (BipartiteEdge n) :=
  Fintype.ofEquiv ((Fin n × Fin n) × (Fin n × Fin n))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun e => (e.left, e.right)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end BipartiteEdge

namespace BipartitePermutationGraph

variable {n : ℕ}

/-- The graph with parameter `n` whose edges are those marked by `E`. -/
@[expose] def ofIndicator (E : BipartiteEdge n → Bool) : BipartitePermutationGraph :=
  ⟨n, ((((List.finRange n).product (List.finRange n)).product
      ((List.finRange n).product (List.finRange n))).filterMap
    fun ((j, k), (j', k')) =>
      if E ⟨(j, k), (j', k')⟩ then some ((j.val, k.val), (j'.val, k'.val)) else none)⟩

private theorem mem_ofIndicator_snd {E : BipartiteEdge n → Bool}
    {x : (ℕ × ℕ) × (ℕ × ℕ)} :
    x ∈ (ofIndicator E).edges ↔
      ∃ j k j' k' : Fin n, E ⟨(j, k), (j', k')⟩ = true ∧
        ((j.val, k.val), (j'.val, k'.val)) = x := by
  simp [ofIndicator]

/-- The edge with ends `(j, k)` and `(j', k')` is in the graph marked by `E` exactly when `E` marks
it. -/
theorem mem_ofIndicator_snd_iff (E : BipartiteEdge n → Bool) (j k j' k' : Fin n) :
    ((j.val, k.val), (j'.val, k'.val)) ∈ (ofIndicator E).edges ↔ E ⟨(j, k), (j', k')⟩ = true := by
  rw [mem_ofIndicator_snd]
  refine ⟨fun ⟨_, _, _, _, h, he⟩ => ?_, fun h => ⟨j, k, j', k', h, rfl⟩⟩
  simp only [Prod.mk.injEq, Fin.val_inj] at he
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := he
  exact h

/-- The graph marked by `E` is a yes-instance of Bipartite Permutation Independent Set when some
pair of permutations avoids all marked edges. -/
theorem ofIndicator_mem_independentSet_iff (E : BipartiteEdge n → Bool) :
    ofIndicator E ∈ BipartitePermutationIndependentSet ↔
      ∃ π₁ π₂ : Equiv.Perm (Fin n), ∀ j k j' k' : Fin n, E ⟨(j, k), (j', k')⟩ = true →
        ¬ (π₁ j = k ∧ π₂ j' = k') := by
  change (∃ π₁ π₂ : Equiv.Perm (Fin n), (ofIndicator E).Satisfies π₁ π₂) ↔ _
  refine exists_congr fun π₁ => exists_congr fun π₂ =>
    ⟨fun h j k j' k' he ⟨h₁, h₂⟩ => ?_, fun h => ?_⟩
  · exact h _ _ _ _ ((mem_ofIndicator_snd_iff E j k j' k').2 he) j.isLt k.isLt j'.isLt k'.isLt
      h₁ h₂
  · intro u₁ u₂ v₁ v₂ hx hu₁ hu₂ hv₁ hv₂ h₁ h₂
    obtain ⟨a, b, c, d, he, hx⟩ := mem_ofIndicator_snd.1 hx
    simp only [Prod.mk.injEq] at hx
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hx
    exact h a b c d he ⟨h₁, h₂⟩

end BipartitePermutationGraph

end Cslib.Complexity

namespace Cslib.BranchingPrograms.NBP

open Cslib.Complexity

variable {n k : ℕ}

/-- The edges of the clique of `(σ, τ)`: all edges between the pairs `(j, σ j)` and the pairs
`(j', τ j')`. -/
private def cliqueEdges (σ τ : Equiv.Perm (Fin n)) : Finset (BipartiteEdge n) :=
  Finset.univ.filter fun e => e.left.2 = σ e.left.1 ∧ e.right.2 = τ e.right.1

private theorem mem_cliqueEdges {σ τ : Equiv.Perm (Fin n)} {e : BipartiteEdge n} :
    e ∈ cliqueEdges σ τ ↔ e.left.2 = σ e.left.1 ∧ e.right.2 = τ e.right.1 := by
  simp [cliqueEdges]

private theorem card_cliqueEdges (σ τ : Equiv.Perm (Fin n)) :
    (cliqueEdges σ τ).card = n ^ 2 := by
  have h : cliqueEdges σ τ = (Finset.univ : Finset (Fin n × Fin n)).image
      (fun p => (⟨(p.1, σ p.1), (p.2, τ p.2)⟩ : BipartiteEdge n)) := by
    ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
    simp only [mem_cliqueEdges, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists,
      BipartiteEdge.mk.injEq, Prod.mk.injEq]
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨a, c, ⟨rfl, h₁.symm⟩, rfl, h₂.symm⟩,
      fun ⟨_, _, ⟨rfl, h₁⟩, rfl, h₂⟩ => ⟨h₁.symm, h₂.symm⟩⟩
  rw [h, Finset.card_image_of_injective _ fun p q hpq => by
      simp only [BipartiteEdge.mk.injEq, Prod.mk.injEq] at hpq
      exact Prod.ext hpq.1.1 hpq.2.1,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]

/-- A set of edges contains a clique. -/
private def HasClique (H : Finset (BipartiteEdge n)) : Prop :=
  ∃ σ τ : Equiv.Perm (Fin n), cliqueEdges σ τ ⊆ H

private theorem HasClique.sq_le_card {H : Finset (BipartiteEdge n)} (h : HasClique H) :
    n ^ 2 ≤ H.card := by
  obtain ⟨σ, τ, h⟩ := h
  simpa [card_cliqueEdges] using Finset.card_le_card h

private theorem HasClique.eq_cliqueEdges {H : Finset (BipartiteEdge n)} (h : HasClique H)
    (hc : H.card ≤ n ^ 2) : ∃ σ τ : Equiv.Perm (Fin n), H = cliqueEdges σ τ := by
  obtain ⟨σ, τ, h⟩ := h
  exact ⟨σ, τ, (Finset.eq_of_subset_of_card_le h (by rwa [card_cliqueEdges])).symm⟩

/-- The program decides bipartite permutation clique, stated with edge sets. -/
private def DecidesClique (P : NBP (BipartiteEdge n) Bool k) : Prop :=
  ∀ H : Finset (BipartiteEdge n), P.Accepts (fun e => decide (e ∈ H)) ↔ HasClique H

/-- The edges tested positively in a sequence of tests. -/
private def positive (l : List (BipartiteEdge n × Bool)) : Finset (BipartiteEdge n) :=
  Finset.univ.filter fun e => (e, true) ∈ l

private theorem mem_positive {l : List (BipartiteEdge n × Bool)} {e : BipartiteEdge n} :
    e ∈ positive l ↔ (e, true) ∈ l := by
  simp [positive]

private theorem positive_append (a b : List (BipartiteEdge n × Bool)) :
    positive (a ++ b) = positive a ∪ positive b := by
  ext e
  simp [mem_positive]

private theorem positive_cons_true (e : BipartiteEdge n) (l : List (BipartiteEdge n × Bool)) :
    positive ((e, true) :: l) = insert e (positive l) := by
  ext x
  simp [mem_positive]

private theorem positive_cons_false (e : BipartiteEdge n) (l : List (BipartiteEdge n × Bool)) :
    positive ((e, false) :: l) = positive l := by
  ext x
  simp [mem_positive]

/-- A set of edges *touches* the clique of `(σ, τ)` when every vertex of the clique is an end of one
of its edges. -/
private def Touches (σ τ : Equiv.Perm (Fin n)) (Y : Finset (BipartiteEdge n)) : Prop :=
  (∀ j, ∃ e ∈ Y, e.left = (j, σ j)) ∧ ∀ j, ∃ e ∈ Y, e.right = (j, τ j)

private theorem touches_cliqueEdges (σ τ : Equiv.Perm (Fin n)) : Touches σ τ (cliqueEdges σ τ) :=
  ⟨fun j => ⟨⟨(j, σ j), (j, τ j)⟩, by simp [mem_cliqueEdges], rfl⟩,
    fun j => ⟨⟨(j, σ j), (j, τ j)⟩, by simp [mem_cliqueEdges], rfl⟩⟩

/-- If the positive edges of a sequence, added to `Y`, touch the clique and `Y` does not, then there
is a first positive test at which they do. -/
private theorem exists_first_touch {σ τ : Equiv.Perm (Fin n)}
    (l : List (BipartiteEdge n × Bool)) :
    ∀ Y : Finset (BipartiteEdge n), ¬ Touches σ τ Y → Touches σ τ (Y ∪ positive l) →
      ∃ a e b, l = a ++ (e, true) :: b ∧ ¬ Touches σ τ (Y ∪ positive a) ∧
        Touches σ τ (insert e (Y ∪ positive a)) := by
  induction l with
  | nil => exact fun Y h h' => absurd (by simpa [positive] using h') h
  | cons p l ih =>
    intro Y h h'
    obtain ⟨e, _ | _⟩ := p
    · rw [positive_cons_false] at h'
      obtain ⟨a, e', b, rfl, ha, hb⟩ := ih Y h h'
      exact ⟨(e, false) :: a, e', b, rfl, by rwa [positive_cons_false],
        by rwa [positive_cons_false]⟩
    · by_cases he : Touches σ τ (insert e Y)
      · exact ⟨[], e, l, rfl, by simpa [positive] using h, by simpa [positive] using he⟩
      · rw [positive_cons_true, Finset.union_insert, ← Finset.insert_union] at h'
        obtain ⟨a, e', b, rfl, ha, hb⟩ := ih (insert e Y) he h'
        have hu : Y ∪ positive ((e, true) :: a) = insert e Y ∪ positive a := by
          rw [positive_cons_true, Finset.union_insert, Finset.insert_union]
        exact ⟨(e, true) :: a, e', b, rfl, by rwa [hu], by rwa [hu]⟩

/-- The data attached to a clique: an accepting route, cut at the edge `e` and the node `v`. -/
private structure Cut (P : NBP (BipartiteEdge n) Bool k) (σ τ : Equiv.Perm (Fin n)) where
  /-- The tests before the cut. -/
  before : List (BipartiteEdge n × Bool)
  /-- The edge tested at the cut. -/
  edge : BipartiteEdge n
  /-- The tests after it. -/
  after : List (BipartiteEdge n × Bool)
  /-- The node of the cut. -/
  node : Fin k
  contact : (node, (edge, true)) ∈ P.contacts
  suffix_mem : (edge, true) :: after ∈ P.tests node
  glue : ∀ c ∈ P.tests node, before ++ c ∈ P.routes
  pass : ∀ p ∈ before ++ (edge, true) :: after, decide (p.1 ∈ cliqueEdges σ τ) = p.2
  positive_eq : positive (before ++ (edge, true) :: after) = cliqueEdges σ τ
  not_touches : ¬ Touches σ τ (positive before)
  touches : Touches σ τ (insert edge (positive before))

variable {P : NBP (BipartiteEdge n) Bool k} {σ τ : Equiv.Perm (Fin n)}

private theorem Cut.mem_routes (W : Cut P σ τ) :
    W.before ++ (W.edge, true) :: W.after ∈ P.routes :=
  W.glue _ W.suffix_mem

private theorem Cut.edge_mem (W : Cut P σ τ) : W.edge ∈ cliqueEdges σ τ := by
  rw [← W.positive_eq, mem_positive]
  simp

private theorem exists_cut (hn : 1 ≤ n) (h : DecidesClique P)
    (σ τ : Equiv.Perm (Fin n)) : Nonempty (Cut P σ τ) := by
  obtain ⟨l, hl, hpass⟩ := (accepts_iff_exists_mem_routes P _).1
    ((h (cliqueEdges σ τ)).2 ⟨σ, τ, Finset.Subset.refl _⟩)
  have hfull : ∀ e ∈ cliqueEdges σ τ, (e, true) ∈ l := fun e he => by
    by_contra hne
    have hacc : P.Accepts (fun x => decide (x ∈ (cliqueEdges σ τ).erase e)) :=
      (accepts_iff_exists_mem_routes P _).2 ⟨l, hl, fun p hp => by
        have h₁ := hpass p hp
        by_cases hpe : p.1 = e
        · have h₂ : p.2 = true := by rw [← h₁, hpe]; simpa using he
          exact absurd ((Prod.ext hpe h₂ : p = (e, true)) ▸ hp) hne
        · rw [← h₁]
          simp [hpe]⟩
    have h₁ := ((h _).1 hacc).sq_le_card
    have h₂ : 0 < (cliqueEdges σ τ).card := Finset.card_pos.2 ⟨e, he⟩
    rw [Finset.card_erase_of_mem he, card_cliqueEdges] at h₁
    rw [card_cliqueEdges] at h₂
    omega
  have hpos : positive l = cliqueEdges σ τ := by
    ext e
    rw [mem_positive]
    exact ⟨fun he => by simpa using hpass _ he, hfull e⟩
  have h₀ : ¬ Touches σ τ ∅ := fun h => by obtain ⟨e, he, _⟩ := h.1 ⟨0, hn⟩; simp at he
  obtain ⟨a, e, b, rfl, ha, hb⟩ := exists_first_touch l ∅ h₀
    (by rw [Finset.empty_union, hpos]; exact touches_cliqueEdges σ τ)
  rw [Finset.empty_union] at ha hb
  obtain ⟨v, hv, hs, hg⟩ := exists_cut_of_mem_routes P hl
  exact ⟨⟨a, e, b, v, hv, hs, hg, hpass, hpos, ha, hb⟩⟩

private theorem Cut.union_split (W : Cut P σ τ) :
    cliqueEdges σ τ = positive W.before ∪ positive ((W.edge, true) :: W.after) := by
  rw [← positive_append, W.positive_eq]

/-- A shared live record makes the crossed route consistent. The shorter positive prefix
ensures that the crossed graph has no more edges than the second clique. -/
private theorem exists_recombine (h : DecidesClique P)
    {σ₁ τ₁ σ₂ τ₂ : Equiv.Perm (Fin n)} (W₁ : Cut P σ₁ τ₁) (W₂ : Cut P σ₂ τ₂)
    (hv : W₁.node = W₂.node)
    (hle : (positive W₁.before).card ≤ (positive W₂.before).card)
    (hshare : ∀ p, p.1 ∈ (((W₂.edge, true) :: W₂.after).map Prod.fst) →
      (p ∈ W₁.before ↔ p ∈ W₂.before)) :
    ∃ π π' : Equiv.Perm (Fin n),
      positive W₁.before ∪ positive ((W₂.edge, true) :: W₂.after) = cliqueEdges π π' := by
  let b := (W₂.edge, true) :: W₂.after
  have agree (p) (hp : p ∈ W₁.before) (q) (hq : q ∈ b) (he : p.1 = q.1) : p.2 = q.2 := by
    have hp' := (hshare p (he.symm ▸ List.mem_map_of_mem hq)).1 hp
    rw [← W₂.pass p (List.mem_append_left _ hp'), ← W₂.pass q (List.mem_append_right _ hq), he]
  have hpass : ∀ p ∈ W₁.before ++ b, decide (p.1 ∈ positive (W₁.before ++ b)) = p.2 := by
    rintro ⟨e, _ | _⟩ hp
    · rw [decide_eq_false_iff_not, mem_positive]
      intro he
      rcases List.mem_append.mp hp with hp | hp <;> rcases List.mem_append.mp he with he | he
      · exact Bool.false_ne_true ((W₁.pass _ (List.mem_append_left _ hp)).symm.trans
          (W₁.pass _ (List.mem_append_left _ he)))
      · exact Bool.false_ne_true (agree _ hp _ he rfl)
      · exact Bool.false_ne_true (agree _ he _ hp rfl).symm
      · exact Bool.false_ne_true ((W₂.pass _ (List.mem_append_right _ hp)).symm.trans
          (W₂.pass _ (List.mem_append_right _ he)))
    · simpa [mem_positive] using hp
  have hacc := (h _).mp ((accepts_iff_exists_mem_routes P _).mpr
    ⟨_, W₁.glue b (hv ▸ W₂.suffix_mem), hpass⟩)
  rw [positive_append] at hacc
  apply hacc.eq_cliqueEdges
  have hsub : positive W₂.before ∩ positive b ⊆ positive W₁.before ∩ positive b := fun e he => by
    obtain ⟨hl, hr⟩ := Finset.mem_inter.mp he
    exact Finset.mem_inter.mpr ⟨mem_positive.mpr ((hshare _
      (List.mem_map_of_mem (mem_positive.mp hr))).2 (mem_positive.mp hl)), hr⟩
  have hcard : (positive W₂.before ∪ positive b).card = n ^ 2 :=
    congrArg Finset.card W₂.union_split.symm |>.trans (card_cliqueEdges σ₂ τ₂)
  finset_card [hcard]

/-- Select the left (`false`) or right (`true`) endpoint of a bipartite edge. -/
private def endPt (b : Bool) (e : BipartiteEdge n) : Fin n × Fin n :=
  if b then e.right else e.left

/-- Select the left (`false`) or right (`true`) permutation of a clique. -/
private def pickPerm (b : Bool) (σ τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  if b then τ else σ

/-- Build a bipartite edge from its opposite (`!b`) and selected (`b`) endpoints. -/
private def mkSideEdge (b : Bool) (other own : Fin n × Fin n) : BipartiteEdge n :=
  if b then ⟨other, own⟩ else ⟨own, other⟩

/-- If two cliques are cut at the same node and edge, and the beginning of the second route misses
the opposite end (`!b`) of the edge, then the cliques have the same permutation on side `b`. -/
private theorem eq_side (b : Bool) (h : DecidesClique P)
    {σ₁ τ₁ σ₂ τ₂ : Equiv.Perm (Fin n)} (W₁ : Cut P σ₁ τ₁) (W₂ : Cut P σ₂ τ₂)
    (hv : W₁.node = W₂.node) (he : W₁.edge = W₂.edge)
    (hle : (positive W₁.before).card ≤ (positive W₂.before).card)
    (hshare : ∀ p, p.1 ∈ (((W₂.edge, true) :: W₂.after).map Prod.fst) →
      (p ∈ W₁.before ↔ p ∈ W₂.before))
    (hu : ¬ ∃ e ∈ positive W₂.before, endPt (!b) e = endPt (!b) W₂.edge) :
    pickPerm b σ₁ τ₁ = pickPerm b σ₂ τ₂ := by
  obtain ⟨π, π', hH⟩ := exists_recombine h W₁ W₂ hv hle hshare
  have hmem : ∀ {σ τ : Equiv.Perm (Fin n)} {e : BipartiteEdge n},
      e ∈ cliqueEdges σ τ → (endPt b e).2 = pickPerm b σ τ (endPt b e).1 := by
    intro σ τ e he'; cases b
    exacts [(mem_cliqueEdges.1 he').1, (mem_cliqueEdges.1 he').2]
  have h₂ (j : Fin n) : pickPerm b σ₂ τ₂ j = pickPerm b π π' j := by
    let e₀ := mkSideEdge b (endPt (!b) W₂.edge) (j, pickPerm b σ₂ τ₂ j)
    have hm : e₀ ∈ cliqueEdges σ₂ τ₂ := by
      cases b
      · exact mem_cliqueEdges.2 ⟨rfl, (mem_cliqueEdges.1 W₂.edge_mem).2⟩
      · exact mem_cliqueEdges.2 ⟨(mem_cliqueEdges.1 W₂.edge_mem).1, rfl⟩
    have hb : e₀ ∈ positive ((W₂.edge, true) :: W₂.after) :=
      (Finset.mem_union.1 (W₂.union_split ▸ hm)).resolve_left fun h' =>
        hu ⟨_, h', by cases b <;> rfl⟩
    have hown : endPt b e₀ = (j, pickPerm b σ₂ τ₂ j) := by cases b <;> rfl
    have := hmem (hH ▸ Finset.mem_union_right (positive W₁.before) hb)
    rwa [hown] at this
  refine Equiv.ext fun j => ?_
  by_cases hj : (j, pickPerm b σ₁ τ₁ j) = endPt b W₁.edge
  · have := hmem (he ▸ W₂.edge_mem)
    rwa [← hj] at this
  · obtain ⟨e, hm, hj'⟩ := (by cases b; exacts [W₁.touches.1 j, W₁.touches.2 j] :
      ∃ e ∈ insert W₁.edge (positive W₁.before), endPt b e = (j, pickPerm b σ₁ τ₁ j))
    rcases Finset.mem_insert.1 hm with rfl | hm
    · exact absurd hj'.symm hj
    · exact (hj' ▸ hmem (hH ▸ Finset.mem_union_left _ hm)).trans (h₂ j).symm

/-- The beginning of a cut route misses the left or the right end of the edge at the cut. -/
private theorem Cut.untouched (W : Cut P σ τ) :
    (¬ ∃ e ∈ positive W.before, e.left = W.edge.left) ∨
      ¬ ∃ e ∈ positive W.before, e.right = W.edge.right := by
  by_contra h
  rw [not_or, not_not, not_not] at h
  have step {endF : BipartiteEdge n → Fin n × Fin n} {p : Equiv.Perm (Fin n)}
      (ht : ∀ j, ∃ e ∈ insert W.edge (positive W.before), endF e = (j, p j))
      (he : ∃ e' ∈ positive W.before, endF e' = endF W.edge) :
      ∀ j, ∃ e ∈ positive W.before, endF e = (j, p j) := fun j => by
    obtain ⟨e, hm, hj⟩ := ht j
    rcases Finset.mem_insert.1 hm with rfl | hm
    · obtain ⟨e', hm', h'⟩ := he; exact ⟨e', hm', h'.trans hj⟩
    · exact ⟨e, hm, hj⟩
  exact W.not_touches ⟨step W.touches.1 h.1, step W.touches.2 h.2⟩

private theorem factorial_le_of_decidesClique (hn : 1 ≤ n) {r : ℕ} (hP : P.HasLiveBound r)
    (h : DecidesClique P) :
    n.factorial ≤ 2 * P.size * ∑ i ∈ Finset.range (r + 1), (2 * n ^ 4).choose i := by
  classical
  have W : ∀ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n), Cut P p.1 p.2 :=
    fun p => Classical.choice (exists_cut hn h p.1 p.2)
  choose D hsubD hcardD hlive using fun p => hP (W p).before
  let key := fun p => (((W p).node, (W p).edge), D p)
  -- each node, edge, and live record serve at most `2 * n !` pairs of permutations
  have hfib : ∀ c ∈ Finset.univ.image key,
      (Finset.univ.filter fun p => key p = c).card ≤ 2 * n.factorial := fun c _ => by
    set F := Finset.univ.filter fun p => key p = c
    let U (b : Bool) := F.filter fun p =>
      ¬ ∃ e ∈ positive (W p).before, endPt (!b) e = endPt (!b) (W p).edge
    have hsub : F ⊆ U true ∪ U false := fun p hp =>
      (W p).untouched.elim (fun h => Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hp, h⟩))
        (fun h => Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hp, h⟩))
    have side (b : Bool) (p) (hp : p ∈ U b) (q) (hq : q ∈ U b)
        (hle : (positive (W p).before).card ≤ (positive (W q).before).card) :
        pickPerm b p.1 p.2 = pickPerm b q.1 q.2 := by
      obtain ⟨⟨hv, he⟩, hd⟩ := Prod.mk.inj ((Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2.trans
        (Finset.mem_filter.1 (Finset.mem_filter.1 hq).1).2.symm) |> And.imp_left Prod.mk.inj
      exact eq_side b h (W p) (W q) hv he hle
        (fun x hm =>
          ⟨fun hx => hsubD q _ (hd ▸ hlive p _ ((W p).glue _ (hv ▸ (W q).suffix_mem)) x hx hm),
           fun hx => hsubD p _ (hd ▸ hlive q _ (W q).mem_routes x hx hm)⟩)
        (Finset.mem_filter.mp hq).2
    have hcard (b : Bool) : (U b).card ≤ n.factorial :=
      (Finset.card_le_card_of_injOn (t := Finset.univ) (fun p => pickPerm (!b) p.1 p.2)
        (fun _ _ => Finset.mem_univ _) fun p hp q hq e => by
          have hother := (le_total _ _).elim (side b p hp q hq) fun h => (side b q hq p hp h).symm
          cases b
          · exact Prod.ext hother e
          · exact Prod.ext e hother).trans_eq (by simp [Fintype.card_perm])
    finset_card [hcard true, hcard false]
  let labels := P.contacts.toFinset.image fun c => (c.1, c.2.1)
  let records := (Finset.range (r + 1)).biUnion fun i =>
    (Finset.univ : Finset (BipartiteEdge n × Bool)).powersetCard i
  have hkeys : Finset.univ.image key ⊆ labels ×ˢ records := fun _ hc => by
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr
      ⟨_, List.mem_toFinset.mpr (W p).contact, rfl⟩, Finset.mem_biUnion.mpr
      ⟨(D p).card, Finset.mem_range.mpr (Nat.lt_succ_of_le (hcardD p)),
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩⟩
  have hr : records.card ≤ ∑ i ∈ Finset.range (r + 1), (2 * n ^ 4).choose i := by
    have he : Fintype.card (BipartiteEdge n) = n ^ 4 := by
      rw [Fintype.card_congr (⟨fun x => (x.left, x.right), fun x => ⟨x.1, x.2⟩,
        fun _ => rfl, fun _ => rfl⟩ : BipartiteEdge n ≃ (Fin n × Fin n) × (Fin n × Fin n))]
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring
    exact Finset.card_biUnion_le.trans
      (by simp [Finset.card_powersetCard, he, Nat.mul_comm (n ^ 4)])
  have h' := Finset.card_le_mul_card_image Finset.univ _ hfib
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin] at h'
  have hl : labels.card ≤ P.size :=
    Finset.card_image_le.trans ((List.toFinset_card_le _).trans_eq (length_contacts P))
  exact Nat.le_of_mul_le_mul_left (h'.trans ((Nat.mul_le_mul_left _
    (((Finset.card_le_card hkeys).trans_eq (Finset.card_product labels records)).trans
      (Nat.mul_le_mul hl hr))).trans_eq (by ring))) n.factorial_pos

private theorem factorial_le_of_live_clique (hn : 1 ≤ n) {r : ℕ} (hP : P.HasLiveBound r)
    (h : ∀ E : BipartiteEdge n → Bool, P.Accepts E ↔
      ∃ π₁ π₂ : Equiv.Perm (Fin n), ∀ j j', E ⟨(j, π₁ j), (j', π₂ j')⟩ = true) :
    n.factorial ≤ 2 * P.size * ∑ i ∈ Finset.range (r + 1), (2 * n ^ 4).choose i := by
  refine factorial_le_of_decidesClique hn hP fun H => (h _).trans ?_
  refine exists_congr fun σ => exists_congr fun τ => ⟨fun h e he => ?_, fun h j j' => ?_⟩
  · obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := e
    obtain ⟨rfl : b = σ a, rfl : d = τ c⟩ := mem_cliqueEdges.1 he
    simpa using h a c
  · simpa using h (mem_cliqueEdges.2 ⟨rfl, rfl⟩ :
      (⟨(j, σ j), (j', τ j')⟩ : BipartiteEdge n) ∈ cliqueEdges σ τ)

/-- **Bipartite permutation clique** [Glinskih, proof of Theorem 18][Glinskih2024]: a read-once
nondeterministic branching program accepting exactly the graphs with all edges between the pairs
`(j, π₁ j)` and the pairs `(j', π₂ j')` for some permutations has `n ! ≤ 2 * size`. -/
theorem factorial_le_two_mul_size_of_forall_accepts_iff_clique (hn : 1 ≤ n) (hP : P.IsReadOnce)
    (h : ∀ E : BipartiteEdge n → Bool, P.Accepts E ↔
      ∃ π₁ π₂ : Equiv.Perm (Fin n), ∀ j j', E ⟨(j, π₁ j), (j', π₂ j')⟩ = true) :
    n.factorial ≤ 2 * P.size := by
  simpa using factorial_le_of_live_clique hn (hasLiveBound_zero_iff_isReadOnce.2 hP) h

/-- Original sparse-reread lower bound. At each prefix up to `r` signed tests may be
needed by possible continuations. The binomial sum pays both for their identities
among all signed edge tests and for the variable number of live tests. -/
theorem factorial_le_of_hasLiveBound_independentSet (hn : 1 ≤ n)
    {r : ℕ} (hP : P.HasLiveBound r)
    (h : ∀ E : BipartiteEdge n → Bool,
      P.Accepts E ↔
        BipartitePermutationGraph.ofIndicator E ∈ BipartitePermutationIndependentSet) :
    n.factorial ≤ 2 * P.size * ∑ i ∈ Finset.range (r + 1), (2 * n ^ 4).choose i := by
  -- exchange the two literals of every variable
  set τ : BipartiteEdge n × Bool → List (Option (BipartiteEdge n × Bool)) :=
    fun p => [some (p.1, !p.2)] with hτ
  have hQ : (P.mapTests τ).HasLiveBound r :=
    hP.mapValues (Function.Involutive.injective Bool.not_not)
  have hsize : (P.mapTests τ).size ≤ P.size :=
    (size_mapTests_le (k := 1) (fun _ => by simp [hτ]) P).trans_eq (one_mul _)
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hsize))
  refine factorial_le_of_live_clique hn hQ fun E => ?_
  have hacc : (P.mapTests τ).Accepts E ↔ P.Accepts fun e => !E e :=
    accepts_mapTests_of_forall (fun p => by
      simp only [hτ, List.mem_singleton, exists_eq_left, Option.mem_def, Option.some.injEq,
        forall_eq']
      cases E p.1 <;> cases p.2 <;> simp) P
  rw [hacc, h, BipartitePermutationGraph.ofIndicator_mem_independentSet_iff]
  refine exists_congr fun π₁ => exists_congr fun π₂ =>
    ⟨fun h j j' => ?_, fun h j k j' k' he => ?_⟩
  · by_contra hc
    exact h j (π₁ j) j' (π₂ j') (by simpa using hc) ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    simp [h j j'] at he

/-- **Bipartite Permutation Independent Set is hard for read-once nondeterministic branching
programs** [Glinskih, Lemma 17 and Theorem 18][Glinskih2024]: a syntactically read-once program
deciding it, on one bit for each potential edge with parameter `n`, has `n ! ≤ 2 * size`. -/
theorem factorial_le_two_mul_size_of_forall_accepts_iff_independentSet (hn : 1 ≤ n)
    (hP : P.IsReadOnce)
    (h : ∀ E : BipartiteEdge n → Bool,
      P.Accepts E ↔
        BipartitePermutationGraph.ofIndicator E ∈ BipartitePermutationIndependentSet) :
    n.factorial ≤ 2 * P.size := by
  simpa using
    factorial_le_of_hasLiveBound_independentSet hn (hasLiveBound_zero_iff_isReadOnce.2 hP) h

-- Concrete regime & non-vacuity witness at `n = 16`, `r = 2`: a qualifying `HasLiveBound 2`
-- decider exists, and every such decider satisfies the non-trivial lower bound `1218 ≤ P.size`.
private example :
    (∃ (k : ℕ) (P : NBP (BipartiteEdge 16) Bool k), P.HasLiveBound 2 ∧
      ∀ E, P.Accepts E ↔
        BipartitePermutationGraph.ofIndicator E ∈ BipartitePermutationIndependentSet) ∧
    ∀ {k : ℕ} (P : NBP (BipartiteEdge 16) Bool k), P.HasLiveBound 2 →
      (∀ E, P.Accepts E ↔
        BipartitePermutationGraph.ofIndicator E ∈ BipartitePermutationIndependentSet) →
      1218 ≤ P.size := by
  classical
  constructor
  · obtain ⟨k, P, hP, -, -, hacc⟩ := exists_isReadOnce_accepts_iff_mem
      (Finset.univ.filter fun E : BipartiteEdge 16 → Bool =>
        BipartitePermutationGraph.ofIndicator E ∈ BipartitePermutationIndependentSet)
    refine ⟨k, P, fun a => ?_, fun E => by simpa using hacc E⟩
    obtain ⟨D, hsub, hcard, hlive⟩ := hasLiveBound_zero_iff_isReadOnce.2 hP a
    exact ⟨D, hsub, hcard.trans (Nat.zero_le 2), hlive⟩
  · intro k P hP hacc
    have hlb := factorial_le_of_hasLiveBound_independentSet (n := 16) (r := 2) (by omega) hP hacc
    have hfac : Nat.factorial 16 = 20922789888000 := by decide
    have hsum : ∑ i ∈ Finset.range 3, (2 * 16 ^ 4).choose i = 8590000129 := by
      simp [Finset.sum_range_succ, Nat.choose_two_right]
    rw [hfac, hsum] at hlb
    omega

end Cslib.BranchingPrograms.NBP
