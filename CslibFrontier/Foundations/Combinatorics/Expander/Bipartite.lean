/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Data.Fintype.BigOperators

/-!
# Vertex expansion of bipartite graphs

A bipartite graph between left vertices `ι` and right vertices `κ` is a decidable relation
`G : ι → κ → Prop`, with the neighbourhoods `Finset.bipartiteAbove` / `Finset.bipartiteBelow` and
the double-counting lemmas of Mathlib. A set `S` of left vertices has *neighbours* `N(S)`
(`Cslib.Bipartite.neighbors`) and *unique neighbours* `U(S)`
(`Cslib.Bipartite.uniqueNeighbors`), the right vertices adjacent to exactly one vertex of `S`
[GuruswamiRudraSudan2025, Definitions 11.2.1 and 11.3.3]. The graph is a *vertex expander* for
sets of size at most `k` with factor `α` (`Cslib.Bipartite.IsVertexExpander`) when every such `S`
has `α |S| ≤ |N(S)|`; this is the `(n, m, c, γ, α)` bipartite expander of
[GuruswamiRudraSudan2025, Definition 11.2.2] with `k = γ n`, except that we only require left
degrees *at most* `c` (`Cslib.Bipartite.IsLeftBounded`) rather than exactly `c`.

The *unique-neighbour lemma* (`Cslib.Bipartite.IsVertexExpander.le_card_uniqueNeighbors`): if left
degrees are at most `c`, then `(2 α - c) |S| ≤ |U(S)|` for `|S| ≤ k`. For a lossless expander
`α = c (1 - ε)` this is `|U(S)| ≥ c (1 - 2 ε) |S|` [GuruswamiRudraSudan2025, Lemma 11.3.4]
[GuruswamiSharma2010, Lemma 3]. It drives the distance and decoding analysis of expander codes
[SipserSpielman1996] in `CslibFrontier.Foundations.Data.Code.ExpanderCode`.

## Main definitions

* `Cslib.Bipartite.neighbors`, `Cslib.Bipartite.uniqueNeighbors`: neighbours and unique neighbours.
* `Cslib.Bipartite.IsLeftBounded`, `Cslib.Bipartite.IsBiregular`: degree conditions.
* `Cslib.Bipartite.IsVertexExpander`: vertex expansion of small left sets.
* `Cslib.Bipartite.badMaps`: degree-`deg` bipartite maps sending some `s`-subset of `Fin L` into
  some `t`-subset of `Fin R`.

## Main results

* `Cslib.Bipartite.two_mul_card_neighbors_le`: `2 |N(S)| ≤ |U(S)| + c |S|`.
* `Cslib.Bipartite.IsVertexExpander.le_card_uniqueNeighbors`: the unique-neighbour lemma.
* `Cslib.Bipartite.IsBiregular.card_mul_eq`: `n c = m d` for a `(c, d)`-biregular graph.
* `Cslib.Bipartite.card_badMaps_le`: union bound `#(badMaps L R deg s t) ≤ L.choose s * R.choose t *
  (t ^ (deg * s) * R ^ (deg * (L - s)))` for probabilistic existence of bipartite expanders and
  concentrators.

## References

* [V. Guruswami, A. Rudra, M. Sudan, *Essential Coding Theory*][GuruswamiRudraSudan2025], §11.2–11.3
* [V. Guruswami, A. Sharma, *Expander codes and their decoding*][GuruswamiSharma2010]
* [M. Sipser, D. A. Spielman, *Expander codes*][SipserSpielman1996]
-/

@[expose] public section

namespace Cslib.Bipartite

open Finset

variable {ι κ : Type*} [Fintype κ] (G : ι → κ → Prop) [∀ i j, Decidable (G i j)]

/-- The neighbours `N(S)` of a set `S` of left vertices: the right vertices adjacent to some vertex
of `S`. -/
def neighbors (S : Finset ι) : Finset κ :=
  {j | ∃ i ∈ S, G i j}

/-- The unique neighbours `U(S)` of a set `S` of left vertices: the right vertices adjacent to
exactly one vertex of `S` [GuruswamiRudraSudan2025, Definition 11.3.3]. -/
def uniqueNeighbors (S : Finset ι) : Finset κ :=
  {j | #(S.bipartiteBelow G j) = 1}

/-- Every left vertex has at most `c` neighbours. -/
def IsLeftBounded (c : ℕ) : Prop :=
  ∀ i, #(univ.bipartiteAbove G i) ≤ c

/-- The graph is `(c, d)`-biregular: every left vertex has exactly `c` neighbours and every right
vertex exactly `d`. -/
def IsBiregular [Fintype ι] (c d : ℕ) : Prop :=
  (∀ i, #(univ.bipartiteAbove G i) = c) ∧ ∀ j, #(univ.bipartiteBelow G j) = d

/-- **Vertex expansion** [GuruswamiRudraSudan2025, Definition 11.2.2]: every set `S` of at most `k`
left vertices has at least `α |S|` neighbours. -/
def IsVertexExpander (k : ℕ) (α : ℝ) : Prop :=
  ∀ S : Finset ι, #S ≤ k → α * #S ≤ #(neighbors G S)

variable {G}

@[simp] theorem mem_neighbors {S : Finset ι} {j : κ} : j ∈ neighbors G S ↔ ∃ i ∈ S, G i j := by
  simp [neighbors]

theorem mem_uniqueNeighbors {S : Finset ι} {j : κ} :
    j ∈ uniqueNeighbors G S ↔ #(S.bipartiteBelow G j) = 1 := by
  simp [uniqueNeighbors]

/-- A right vertex is a unique neighbour of `S` exactly when it is adjacent to a unique vertex of
`S`. -/
theorem mem_uniqueNeighbors_iff {S : Finset ι} {j : κ} :
    j ∈ uniqueNeighbors G S ↔ ∃ i ∈ S, G i j ∧ ∀ i' ∈ S, G i' j → i' = i := by
  simp [uniqueNeighbors, card_eq_one, eq_singleton_iff_unique_mem, and_assoc]

/-- A unique neighbour of `S'` whose unique neighbour lies in a subset `S ⊆ S'` is a unique
neighbour of `S`. -/
theorem mem_uniqueNeighbors_of_subset {S S' : Finset ι} {i : ι} {j : κ} (hS : S ⊆ S')
    (hi : i ∈ S) (hij : G i j) (huniq : ∀ i' ∈ S', G i' j → i' = i) :
    j ∈ uniqueNeighbors G S :=
  mem_uniqueNeighbors_iff.2 ⟨i, hi, hij, fun i' hi' => huniq i' (hS hi')⟩

/-- The unique neighbours of a union lie in the union of the unique neighbours. -/
theorem uniqueNeighbors_union_subset [DecidableEq ι] [DecidableEq κ] (S₁ S₂ : Finset ι) :
    uniqueNeighbors G (S₁ ∪ S₂) ⊆ uniqueNeighbors G S₁ ∪ uniqueNeighbors G S₂ := fun _ hj =>
  let ⟨_, hi, hij, huniq⟩ := mem_uniqueNeighbors_iff.1 hj
  (mem_union.1 hi).elim
    (fun h => mem_union_left _ (mem_uniqueNeighbors_of_subset subset_union_left h hij huniq))
    (fun h => mem_union_right _ (mem_uniqueNeighbors_of_subset subset_union_right h hij huniq))

@[simp] theorem neighbors_empty : neighbors G (∅ : Finset ι) = ∅ :=
  eq_empty_of_forall_notMem fun _ => by simp

@[simp] theorem uniqueNeighbors_empty : uniqueNeighbors G (∅ : Finset ι) = ∅ :=
  eq_empty_of_forall_notMem fun _ => by simp [mem_uniqueNeighbors_iff]

/-- Unique neighbours are neighbours. -/
theorem uniqueNeighbors_subset_neighbors (S : Finset ι) : uniqueNeighbors G S ⊆ neighbors G S :=
  fun _ hj => mem_neighbors.2 <| (mem_uniqueNeighbors_iff.1 hj).imp fun _ ⟨hi, hij, _⟩ => ⟨hi, hij⟩

/-- A `(c, d)`-biregular graph has left degrees at most `c`. -/
theorem IsBiregular.isLeftBounded [Fintype ι] {c d : ℕ} (hG : IsBiregular G c d) :
    IsLeftBounded G c :=
  fun i => (hG.1 i).le

/-- If left degrees are at most `c`, a set `S` has at most `c |S|` neighbours. -/
theorem card_neighbors_le {c : ℕ} (hG : IsLeftBounded G c) (S : Finset ι) :
    #(neighbors G S) ≤ c * #S := by
  classical
  refine (card_le_card (t := S.biUnion fun i => univ.bipartiteAbove G i) fun _ hj => by
    simpa [mem_bipartiteAbove] using mem_neighbors.1 hj).trans ?_
  simpa only [mul_comm] using card_biUnion_le_card_mul S _ c fun i _ => hG i

/-- The edges leaving `S`, counted at their right endpoints in `N(S)`: at most `c |S|`. -/
theorem sum_card_bipartiteBelow_neighbors_le {c : ℕ} (hG : IsLeftBounded G c) (S : Finset ι) :
    ∑ j ∈ neighbors G S, #(S.bipartiteBelow G j) ≤ c * #S := by
  rw [← sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow, mul_comm, ← smul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun i _ =>
    (card_le_card fun _ hj =>
      (mem_bipartiteAbove G).2 ⟨mem_univ _, ((mem_bipartiteAbove G).1 hj).2⟩).trans (hG i)

/-- Double counting the edges between `S` and `N(S)`: a neighbour that is not unique receives at
least two edges, so `2 |N(S)| ≤ |U(S)| + c |S|`. -/
theorem two_mul_card_neighbors_le {c : ℕ} (hG : IsLeftBounded G c) (S : Finset ι) :
    2 * #(neighbors G S) ≤ #(uniqueNeighbors G S) + c * #S := by
  have hU : (neighbors G S).filter (fun j => #(S.bipartiteBelow G j) = 1) =
      uniqueNeighbors G S := by
    ext j
    simp only [mem_filter, mem_uniqueNeighbors, and_iff_right_iff_imp]
    exact fun h => uniqueNeighbors_subset_neighbors S (mem_uniqueNeighbors.2 h)
  have hsum : 2 * #(neighbors G S) ≤ ∑ j ∈ neighbors G S,
      (#(S.bipartiteBelow G j) + if #(S.bipartiteBelow G j) = 1 then 1 else 0) := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun j hj => ?_
    obtain ⟨i, hi, hij⟩ := mem_neighbors.1 hj
    have : 0 < #(S.bipartiteBelow G j) := card_pos.2 ⟨i, (mem_bipartiteBelow G).2 ⟨hi, hij⟩⟩
    split_ifs <;> omega
  rw [sum_add_distrib, sum_boole, Nat.cast_id, hU] at hsum
  exact hsum.trans <|
    (Nat.add_le_add_right (sum_card_bipartiteBelow_neighbors_le hG S) _).trans_eq (Nat.add_comm _ _)

/-- **The unique-neighbour lemma** [GuruswamiRudraSudan2025, Lemma 11.3.4]
[GuruswamiSharma2010, Lemma 3]. If left degrees are at most `c` and sets of at most `k` left
vertices expand by `α`, then every such set `S` has at least `(2 α - c) |S|` unique neighbours.
With `α = c (1 - ε)` this is the source's `|U(S)| ≥ c (1 - 2 ε) |S|`; the source assumes
`c`-left-regularity, which we weaken to left degrees at most `c`. -/
theorem IsVertexExpander.le_card_uniqueNeighbors {c k : ℕ} {α : ℝ} (hG : IsLeftBounded G c)
    (hE : IsVertexExpander G k α) {S : Finset ι} (hS : #S ≤ k) :
    (2 * α - c) * #S ≤ #(uniqueNeighbors G S) := by
  cast_nlinarith [hE S hS, two_mul_card_neighbors_le hG S]

/-- A `(c, d)`-biregular graph with `n` left and `m` right vertices has `n c = m d` edges. -/
theorem IsBiregular.card_mul_eq [Fintype ι] {c d : ℕ} (hG : IsBiregular G c d) :
    Fintype.card ι * c = Fintype.card κ * d :=
  card_mul_eq_card_mul G (fun i _ => hG.1 i) fun j _ => hG.2 j

end Cslib.Bipartite

end

public section

namespace Cslib.Bipartite

open Finset

private noncomputable def mapsInto (L R deg : ℕ) (S : Finset (Fin L)) (T : Finset (Fin R)) :
    Finset (Fin L → Fin deg → Fin R) :=
  open Classical in
  univ.filter fun f => ∀ u ∈ S, ∀ j : Fin deg, f u j ∈ T

private theorem card_mapsInto {L R deg : ℕ} (S : Finset (Fin L)) (T : Finset (Fin R)) :
    #(mapsInto L R deg S T) = #T ^ (deg * #S) * R ^ (deg * (L - #S)) := by
  classical
  rw [show mapsInto L R deg S T = Fintype.piFinset fun u : Fin L =>
      Fintype.piFinset fun _ : Fin deg => if u ∈ S then T else univ by
    ext f
    simp only [mapsInto, mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    exact ⟨fun h u j => by split_ifs with hu <;> [exact h u hu j; exact mem_univ _],
      fun h u hu j => by simpa [hu] using h u j⟩, Fintype.card_piFinset]
  simp only [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, apply_ite card,
    ite_pow, prod_ite, filter_mem_eq_inter, univ_inter, ← sdiff_eq_filter, ← compl_eq_univ_sdiff,
    card_compl, ← pow_mul]

/-- The set of degree-`deg` bipartite maps `Fin L → Fin deg → Fin R` sending every neighbour of
some `s`-element subset of `Fin L` into some `t`-element subset of `Fin R`. -/
noncomputable def badMaps (L R deg s t : ℕ) : Finset (Fin L → Fin deg → Fin R) :=
  open Classical in
  (univ.powersetCard s ×ˢ univ.powersetCard t).biUnion fun p => mapsInto L R deg p.1 p.2

theorem mem_badMaps {L R deg s t : ℕ} {f : Fin L → Fin deg → Fin R} :
    f ∈ badMaps L R deg s t ↔
      ∃ S : Finset (Fin L), #S = s ∧ ∃ T : Finset (Fin R), #T = t ∧
        ∀ u ∈ S, ∀ j : Fin deg, f u j ∈ T := by
  classical
  simp [badMaps, mapsInto]

/-- Union bound on the number of degree-`deg` bipartite maps collapsing some `s`-subset of `Fin L`
into some `t`-subset of `Fin R`. -/
theorem card_badMaps_le (L R deg s t : ℕ) :
    #(badMaps L R deg s t) ≤ L.choose s * R.choose t * (t ^ (deg * s) * R ^ (deg * (L - s))) := by
  classical
  refine card_biUnion_le.trans ?_
  rw [sum_congr rfl fun p hp => by
    rw [card_mapsInto, (mem_powersetCard.1 (mem_product.1 hp).1).2,
      (mem_powersetCard.1 (mem_product.1 hp).2).2]]
  simp [sum_const]

/-- If the union bound on maps taking some `s`-set into a `t`-set beats the sample
space size, some degree-`deg` map takes every set of size at least `s` to more than
`t` neighbours. -/
theorem exists_bipartite_expander (L R deg s t : ℕ) (ht : t < R)
    (hineq : Nat.choose L s * Nat.choose R t * t ^ (deg * s) < R ^ (deg * s)) :
    ∃ f : Fin L → Fin deg → Fin R,
      ∀ S : Finset (Fin L), s ≤ S.card →
        t < (S.biUnion fun x => Finset.univ.image (f x)).card := by
  classical
  by_cases hs : s ≤ L
  swap
  · exact ⟨fun _ _ => ⟨t, ht⟩, fun S hS => absurd (hS.trans (by simpa using card_le_univ S)) hs⟩
  have hlt : #(badMaps L R deg s t) < #(univ : Finset (Fin L → Fin deg → Fin R)) :=
    (card_badMaps_le L R deg s t).trans_lt <| (Nat.mul_assoc _ _ _ ▸
      Nat.mul_lt_mul_of_pos_right hineq (pow_pos (by omega) _)).trans_eq <| by
        simp [← pow_add, ← mul_add, ← pow_mul, Nat.add_sub_of_le hs]
  obtain ⟨f, -, hf⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨f, fun S hS => lt_of_not_ge fun hle => ?_⟩
  obtain ⟨S', hS'sub, hS'card⟩ := exists_subset_card_eq hS
  obtain ⟨T, hTsub, hTcard⟩ := exists_superset_card_eq
    ((card_le_card (biUnion_subset_biUnion_of_subset_left _ hS'sub)).trans hle)
    (by simpa only [card_univ, Fintype.card_fin] using ht.le)
  exact hf (mem_badMaps.2 ⟨S', hS'card, T, hTcard, fun x hx b =>
    hTsub (mem_biUnion.2 ⟨x, hx, mem_image_of_mem _ (mem_univ b)⟩)⟩)

end Cslib.Bipartite
