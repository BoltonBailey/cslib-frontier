/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Comparability
public import CslibFrontier.Foundations.Order.Mirsky
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
import CslibFrontier.Algorithms.Lean.MaxFlow.Dilworth
import CslibFrontier.Algorithms.Lean.MaxFlow.MinCostFlow
import CslibFrontier.Foundations.Data.Finset.CardCover
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Topology.Instances.Discrete

/-!
# Chain Decompositions: Greene–Kleitman, Cocomparability Perfection, and Infinite Dilworth

Formalizes three classical results on chain and antichain decompositions of partially ordered sets,
building on finite Mirsky (`CslibFrontier.Foundations.Order.Mirsky`), finite Dilworth
(`CslibFrontier.Algorithms.Lean.MaxFlow.Dilworth`), and integral minimum-cost flows with
complementary slackness (`CslibFrontier.Algorithms.Lean.MaxFlow.MinCostFlow`):

1. **Greene–Kleitman theorem (1976)** ([GreeneKleitman1976]; [Schrijver2003], Chapter 14, locators
   not verified against primary sources): for every finite poset `α` and `k : ℕ`, the maximum size
   of a `k`-antichain family (`IsKAntichainFamily k S`, containing no `(k + 1)`-chain, equivalently
   a union of at most `k` antichains) equals the minimum `k`-norm `∑ C ∈ 𝒞, min |C| k` over all
   partitions `𝒞` of `α` into nonempty chains (`exists_isKAntichainFamily_and_chainPartition`,
   `exists_chainPartition_sum_min_le_iff`).
2. **Greene's theorem (1976)** (dual Greene–Kleitman theorem; [Greene1976]; [Schrijver2003],
   Chapter 14, locators not verified against primary sources): for every finite poset `α` and
   `k : ℕ`, the maximum size of a `k`-chain family (`IsKChainFamily k S`, containing no
   `(k + 1)`-antichain, equivalently a union of at most `k` chains) equals the minimum `k`-norm
   `∑ A ∈ 𝒜, min |A| k` over all partitions `𝒜` of `α` into nonempty antichains
   (`exists_isKChainFamily_and_antichainPartition`, `exists_antichainPartition_sum_min_le_iff`).
   Both strong-duality theorems are proved uniformly from integral minimum-cost flows on the split
   poset network: complementary slackness yields strictly antitone integer potentials defining the
   antichain layers, while Fulkerson's matching-to-chains reduction turns the flow on the split
   poset into disjoint chains.
3. **Perfection of cocomparability graphs** ([Dilworth1950]; [Schrijver2003], Chapter 65, locator
   not verified against primary source): `(SimpleGraph.comparabilityGraph α)ᶜ` is perfect
   (`isPerfect_compl_comparabilityGraph`), complementing `SimpleGraph.isPerfect_comparabilityGraph`.
4. **Infinite Dilworth's theorem** ([Dilworth1950], extended from the finite case by compactness):
   an arbitrary (possibly infinite) poset `α` can be covered by `w` chains if and only if every
   finite antichain in `α` has at most `w` elements
   (`exists_chain_coloring_iff_forall_isAntichain_card_le`), proved by Tychonoff compactness on
   `α → Fin w` with the discrete topology on `Fin w`.

## Main definitions

* `Cslib.Algorithms.Lean.MaxFlow.IsKAntichainFamily`,
  `Cslib.Algorithms.Lean.MaxFlow.IsKChainFamily`: subsets containing no `(k + 1)`-chain or no
  `(k + 1)`-antichain.
* `Cslib.Algorithms.Lean.MaxFlow.IsChainPartition`,
  `Cslib.Algorithms.Lean.MaxFlow.IsAntichainPartition`: partitions of a poset into pairwise
  disjoint nonempty chains or antichains.

## Main results

* `Cslib.Algorithms.Lean.MaxFlow.isKAntichainFamily_iff_exists_antichain_coloring`,
  `Cslib.Algorithms.Lean.MaxFlow.isKChainFamily_iff_exists_chain_coloring`: equivalence of
  `k`-families with unions of `k` antichains or `k` chains (via Mirsky and Dilworth).
* `Cslib.Algorithms.Lean.MaxFlow.IsKAntichainFamily.card_le_sum_min`,
  `Cslib.Algorithms.Lean.MaxFlow.IsKChainFamily.card_le_sum_min`: weak duality for `k`-norms.
* `Cslib.Algorithms.Lean.MaxFlow.exists_isKAntichainFamily_and_chainPartition`,
  `Cslib.Algorithms.Lean.MaxFlow.exists_chainPartition_sum_min_le_iff`: **Greene–Kleitman
  theorem** (`k`-antichain families vs chain partitions).
* `Cslib.Algorithms.Lean.MaxFlow.exists_isKChainFamily_and_antichainPartition`,
  `Cslib.Algorithms.Lean.MaxFlow.exists_antichainPartition_sum_min_le_iff`: **Greene's theorem**
  (`k`-chain families vs antichain partitions).
* `Cslib.Algorithms.Lean.MaxFlow.isPerfect_compl_comparabilityGraph`: perfection of
  cocomparability graphs.
* `Cslib.Algorithms.Lean.MaxFlow.exists_chain_coloring_iff_forall_isAntichain_card_le`:
  **Infinite Dilworth's theorem** for arbitrary posets of finite width.

## References

* [R. P. Dilworth, *A decomposition theorem for partially ordered sets*][Dilworth1950]
* [C. Greene, *Some partitions associated with a partially ordered set*][Greene1976]
* [C. Greene and D. J. Kleitman, *The structure of Sperner k-families*][GreeneKleitman1976]
* [A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*][Schrijver2003],
  Chapters 14 and 65 (locators not verified against primary source)
-/

public section

namespace Cslib.Algorithms.Lean.MaxFlow

open Cslib.ForMathlib (exists_antichain_coloring_iff)
open Cslib.ForMathlib.IsAntichain (card_le_of_isChain_fibre)

variable {α : Type*}

/-! ### `k`-antichain families, `k`-chain families, and partitions -/

section Families

variable [PartialOrder α]

/-- A finite subset `S` of a poset is a *`k`-antichain family* (or *`k`-family*) if it contains no
chain of size `k + 1`. By Mirsky's theorem (`isKAntichainFamily_iff_exists_antichain_coloring`),
this is equivalent to `S` being a union of at most `k` antichains. -/
def IsKAntichainFamily (k : ℕ) (S : Finset α) : Prop :=
  ∀ C : Finset α, C ⊆ S → IsChain (· ≤ ·) (C : Set α) → C.card ≤ k

theorem isKAntichainFamily_iff {k : ℕ} {S : Finset α} :
    IsKAntichainFamily k S ↔
      ∀ C : Finset α, C ⊆ S → IsChain (· ≤ ·) (C : Set α) → C.card ≤ k := by
  rfl

/-- A finite subset `S` of a poset is a *`k`-chain family* if it contains no antichain of size
`k + 1`. By Dilworth's theorem (`isKChainFamily_iff_exists_chain_coloring`), this is equivalent to
`S` being a union of at most `k` chains. -/
def IsKChainFamily (k : ℕ) (S : Finset α) : Prop :=
  ∀ A : Finset α, A ⊆ S → IsAntichain (· ≤ ·) (A : Set α) → A.card ≤ k

theorem isKChainFamily_iff {k : ℕ} {S : Finset α} :
    IsKChainFamily k S ↔
      ∀ A : Finset α, A ⊆ S → IsAntichain (· ≤ ·) (A : Set α) → A.card ≤ k := by
  rfl

omit [PartialOrder α] in
/-- Bounding the subsets of `S` satisfying `P` is bounding the finsets of the subtype `S` whose
image satisfies `P`. -/
private theorem forall_subset_card_le_iff {P : Set α → Prop} {S : Finset α} {k : ℕ} :
    (∀ C : Finset α, C ⊆ S → P C → C.card ≤ k) ↔
      ∀ C : Finset S, P (Subtype.val '' (C : Set S)) → C.card ≤ k := by
  classical
  refine ⟨fun h C hC => ?_, fun h C hCS hC => ?_⟩
  · simpa using h (C.map (Function.Embedding.subtype _))
      (fun x hx => by obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hx; exact a.property)
      (by simpa using hC)
  · have hmap := Finset.subtype_map_of_mem (p := (· ∈ S)) hCS
    simpa [Finset.filter_true_of_mem hCS] using
      h (C.subtype (· ∈ S)) (by rw [← hmap, Finset.coe_map] at hC; exact hC)

/-- `S` is a `k`-antichain family iff `S` is covered by `k` antichains (by Mirsky's theorem). -/
theorem isKAntichainFamily_iff_exists_antichain_coloring {k : ℕ} {S : Finset α} :
    IsKAntichainFamily k S ↔ ∃ f : S → Fin k, ∀ i, IsAntichain (· ≤ ·) (f ⁻¹' {i}) := by
  classical
  rw [exists_antichain_coloring_iff, isKAntichainFamily_iff, forall_subset_card_le_iff]
  exact forall_congr' fun C =>
    imp_congr_left (IsChain.image_embedding_iff (φ := OrderEmbedding.subtype _))

/-- `S` is a `k`-chain family iff `S` is covered by `k` chains (by Dilworth's theorem). -/
theorem isKChainFamily_iff_exists_chain_coloring {k : ℕ} {S : Finset α} :
    IsKChainFamily k S ↔ ∃ f : S → Fin k, ∀ i, IsChain (· ≤ ·) (f ⁻¹' {i}) := by
  classical
  rw [exists_chain_coloring_iff, isKChainFamily_iff, forall_subset_card_le_iff]
  exact forall_congr' fun C =>
    imp_congr_left (IsAntichain.image_embedding_iff (φ := OrderEmbedding.subtype _))

omit [PartialOrder α] in
/-- A one-colour colouring is a statement about the whole type. -/
private theorem exists_fin_one_iff {T : Type*} {Q : Set T → Prop} :
    (∃ f : T → Fin 1, ∀ i, Q (f ⁻¹' {i})) ↔ Q Set.univ := by
  refine ⟨fun ⟨f, hf⟩ => ?_,
    fun h => ⟨fun _ => 0, fun i => by simpa [Fin.fin_one_eq_zero i] using h⟩⟩
  rw [← Set.eq_univ_of_forall (s := f ⁻¹' {0}) fun x => Fin.fin_one_eq_zero (f x)]
  exact hf 0

/-- A `1`-antichain family is an antichain. -/
theorem isKAntichainFamily_one_iff {S : Finset α} :
    IsKAntichainFamily 1 S ↔ IsAntichain (· ≤ ·) (S : Set α) := by
  rw [isKAntichainFamily_iff_exists_antichain_coloring, exists_fin_one_iff,
    ← IsAntichain.image_embedding_iff (φ := OrderEmbedding.subtype _)]
  simp

/-- A `1`-chain family is a chain. -/
theorem isKChainFamily_one_iff {S : Finset α} :
    IsKChainFamily 1 S ↔ IsChain (· ≤ ·) (S : Set α) := by
  rw [isKChainFamily_iff_exists_chain_coloring, exists_fin_one_iff,
    ← IsChain.image_embedding_iff (φ := OrderEmbedding.subtype _)]
  simp

/-- A partition of a poset `α` into pairwise disjoint nonempty chains. -/
structure IsChainPartition (𝒞 : Finset (Finset α)) : Prop where
  /-- Every part is a chain. -/
  isChain : ∀ C ∈ 𝒞, IsChain (· ≤ ·) (C : Set α)
  /-- Every part is nonempty. -/
  nonempty : ∀ C ∈ 𝒞, C.Nonempty
  /-- Distinct parts are disjoint. -/
  pairwiseDisjoint : (𝒞 : Set (Finset α)).PairwiseDisjoint id
  /-- Every element belongs to some part. -/
  cover : ∀ x : α, ∃ C ∈ 𝒞, x ∈ C

/-- A partition of a poset `α` into pairwise disjoint nonempty antichains. -/
structure IsAntichainPartition (𝒜 : Finset (Finset α)) : Prop where
  /-- Every part is an antichain. -/
  isAntichain : ∀ A ∈ 𝒜, IsAntichain (· ≤ ·) (A : Set α)
  /-- Every part is nonempty. -/
  nonempty : ∀ A ∈ 𝒜, A.Nonempty
  /-- Distinct parts are disjoint. -/
  pairwiseDisjoint : (𝒜 : Set (Finset α)).PairwiseDisjoint id
  /-- Every element belongs to some part. -/
  cover : ∀ x : α, ∃ A ∈ 𝒜, x ∈ A

/-- The `1`-norm of a chain partition equals its number of chains. -/
theorem IsChainPartition.sum_min_one {𝒞 : Finset (Finset α)} (h𝒞 : IsChainPartition 𝒞) :
    ∑ C ∈ 𝒞, min C.card 1 = 𝒞.card := by
  have h1 : ∀ C ∈ 𝒞, min C.card 1 = 1 := fun C hC =>
    Nat.min_eq_right (Finset.card_pos.mpr (h𝒞.nonempty C hC))
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]

/-- The `1`-norm of an antichain partition equals its number of antichains. -/
theorem IsAntichainPartition.sum_min_one {𝒜 : Finset (Finset α)} (h𝒜 : IsAntichainPartition 𝒜) :
    ∑ A ∈ 𝒜, min A.card 1 = 𝒜.card := by
  have h1 : ∀ A ∈ 𝒜, min A.card 1 = 1 := fun A hA =>
    Nat.min_eq_right (Finset.card_pos.mpr (h𝒜.nonempty A hA))
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]

/-- A chain partition yields a chain colouring with `𝒞.card` colours. -/
theorem IsChainPartition.exists_chain_coloring {𝒞 : Finset (Finset α)} (h𝒞 : IsChainPartition 𝒞) :
    ∃ f : α → Fin 𝒞.card, ∀ i, IsChain (· ≤ ·) (f ⁻¹' {i}) := by
  classical
  choose part hpart hmem using h𝒞.cover
  refine ⟨fun x => 𝒞.equivFin ⟨part x, hpart x⟩, fun i x hx y hy hxy => ?_⟩
  have heq : part x = part y :=
    congrArg Subtype.val (𝒞.equivFin.injective (hx.trans hy.symm))
  exact h𝒞.isChain (part y) (hpart y) (heq ▸ hmem x) (hmem y) hxy

/-- An antichain partition yields an antichain colouring with `𝒜.card` colours. -/
theorem IsAntichainPartition.exists_antichain_coloring {𝒜 : Finset (Finset α)}
    (h𝒜 : IsAntichainPartition 𝒜) :
    ∃ f : α → Fin 𝒜.card, ∀ i, IsAntichain (· ≤ ·) (f ⁻¹' {i}) := by
  classical
  choose part hpart hmem using h𝒜.cover
  refine ⟨fun x => 𝒜.equivFin ⟨part x, hpart x⟩, fun i x hx y hy hxy => ?_⟩
  have heq : part x = part y :=
    congrArg Subtype.val (𝒜.equivFin.injective (hx.trans hy.symm))
  exact h𝒜.isAntichain (part y) (hpart y) (heq ▸ hmem x) (hmem y) hxy

omit [PartialOrder α] in
private theorem card_le_sum_min_of_cover [DecidableEq α] {k : ℕ} {S : Finset α}
    {parts : Finset (Finset α)} (hcover : ∀ x ∈ S, ∃ C ∈ parts, x ∈ C)
    (hcap : ∀ C ∈ parts, (S ∩ C).card ≤ k) :
    S.card ≤ ∑ C ∈ parts, min C.card k :=
  Finset.card_le_sum_of_forall_exists (fun C => S ∩ C)
    (fun x hx => (hcover x hx).imp fun _ ⟨hC, hxC⟩ => ⟨hC, Finset.mem_inter.mpr ⟨hx, hxC⟩⟩)
    fun C hC => le_min (Finset.card_le_card Finset.inter_subset_right) (hcap C hC)

/-- **Weak duality for `k`-antichain families**: any `k`-antichain family `S` covered by a family
`𝒞` of chains has size at most `∑ C ∈ 𝒞, min |C| k`. -/
theorem IsKAntichainFamily.card_le_sum_min {k : ℕ} {S : Finset α}
    (hS : IsKAntichainFamily k S) {𝒞 : Finset (Finset α)}
    (hchain : ∀ C ∈ 𝒞, IsChain (· ≤ ·) (C : Set α)) (hcover : ∀ x ∈ S, ∃ C ∈ 𝒞, x ∈ C) :
    S.card ≤ ∑ C ∈ 𝒞, min C.card k := by
  classical
  exact card_le_sum_min_of_cover hcover fun C hC =>
    hS (S ∩ C) Finset.inter_subset_left
      ((hchain C hC).mono (Finset.coe_subset.mpr Finset.inter_subset_right))

/-- **Weak duality for `k`-chain families**: any `k`-chain family `S` covered by a family `𝒜` of
antichains has size at most `∑ A ∈ 𝒜, min |A| k`. -/
theorem IsKChainFamily.card_le_sum_min {k : ℕ} {S : Finset α}
    (hS : IsKChainFamily k S) {𝒜 : Finset (Finset α)}
    (hanti : ∀ A ∈ 𝒜, IsAntichain (· ≤ ·) (A : Set α)) (hcover : ∀ x ∈ S, ∃ A ∈ 𝒜, x ∈ A) :
    S.card ≤ ∑ A ∈ 𝒜, min A.card k := by
  classical
  exact card_le_sum_min_of_cover hcover fun A hA =>
    hS (S ∩ A) Finset.inter_subset_left
      ((hanti A hA).subset (Finset.coe_subset.mpr Finset.inter_subset_right))

/-- `k`-antichain families are monotone in `k`. -/
private theorem IsKAntichainFamily.mono {k k' : ℕ} {S : Finset α} (hS : IsKAntichainFamily k S)
    (hk : k ≤ k') : IsKAntichainFamily k' S :=
  fun C hCS hC => (hS C hCS hC).trans hk

/-- `k`-chain families are monotone in `k`. -/
private theorem IsKChainFamily.mono {k k' : ℕ} {S : Finset α} (hS : IsKChainFamily k S)
    (hk : k ≤ k') : IsKChainFamily k' S :=
  fun A hAS hA => (hS A hAS hA).trans hk

end Families

/-! ### Shared flow-to-partition helpers -/

section FlowHelpers

/-- If `f : β → ℕ` sums to at most `1`, at most one argument has `f x = 1`. -/
private theorem eq_of_sum_le_one {β : Type*} [Fintype β] {f : β → ℕ} {a b : β}
    (ha : f a = 1) (hb : f b = 1) (hsum : ∑ z : β, f z ≤ 1) : a = b := by
  classical
  by_contra hne
  have hpair : ∑ z ∈ ({a, b} : Finset β), f z ≤ ∑ z : β, f z :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [Finset.sum_pair hne] at hpair
  omega

/-- **Split-poset flow to chain colouring.** A unit-capacity flow through vertex-split arcs
`inV x → outV x` with poset arcs `outV x → inV y` (`x < y`) yields a covering of the active set
`T = {x | fV x = 1}` by `∑ y, fIn y` chains, via Fulkerson's matching-to-chains lemma. -/
private theorem exists_chain_coloring_of_splitFlow [PartialOrder α] [Fintype α]
    {fIn fOut fV : α → ℕ} {fEdge : α → α → ℕ}
    (hfV : ∀ x, fV x ≤ 1) (hEdge_lt : ∀ x y, 0 < fEdge x y → x < y)
    (hIn : ∀ y, fIn y + ∑ x, fEdge x y = fV y) (hOut : ∀ x, fOut x + ∑ y, fEdge x y = fV x) :
    ∃ g : (Finset.univ.filter fun x : α => fV x = 1) → Fin (∑ y, fIn y),
      ∀ i, IsChain (· ≤ ·) (g ⁻¹' {i}) := by
  classical
  set T : Finset α := Finset.univ.filter fun x : α => fV x = 1
  have hEdge_le_out : ∀ x y, fEdge x y ≤ fV x := fun x y =>
    (Finset.single_le_sum (f := fun z => fEdge x z) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ y)).trans (by have := hOut x; omega)
  have hEdge_le_in : ∀ x y, fEdge x y ≤ fV y := fun x y =>
    (Finset.single_le_sum (f := fun z => fEdge z y) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ x)).trans (by have := hIn y; omega)
  have hEdge_le_one : ∀ x y, fEdge x y ≤ 1 := fun x y => (hEdge_le_out x y).trans (hfV x)
  have hEdge_mem : ∀ {x y}, 0 < fEdge x y → x ∈ T ∧ y ∈ T := fun {x y} hpos => by
    have hx := hEdge_le_out x y
    have hy := hEdge_le_in x y
    have hfx := hfV x
    have hfy := hfV y
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
  let M : Finset (T × T) := Finset.univ.filter fun p => fEdge p.1.val p.2.val = 1
  have hM : IsMatching (ltGraph (α := T)) M := by
    refine ⟨fun p hp => ?_, fun x y₁ y₂ h₁ h₂ => ?_, fun x₁ x₂ y h₁ h₂ => ?_⟩
    · have hp1 : fEdge p.1.val p.2.val = 1 := (Finset.mem_filter.mp hp).2
      exact (ltGraph_apply p).mpr (hEdge_lt p.1.val p.2.val (by omega))
    · exact Subtype.ext <| eq_of_sum_le_one (f := fun z => fEdge x.val z)
        (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
        (by have := hOut x.val; have := hfV x.val; omega)
    · exact Subtype.ext <| eq_of_sum_le_one (f := fun z => fEdge z y.val)
        (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
        (by have := hIn y.val; have := hfV y.val; omega)
  have hMcard : M.card = ∑ x : α, ∑ y : α, fEdge x y := by
    have h1 : M.card = ∑ p : T × T, fEdge p.1.val p.2.val := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      have := hEdge_le_one p.1.val p.2.val
      split_ifs <;> omega
    rw [h1, Fintype.sum_prod_type]
    have hinner : ∀ x : α, (∑ y : T, fEdge x y.val) = ∑ y : α, fEdge x y := fun x => by
      rw [Finset.univ_eq_attach, Finset.sum_attach (s := T) (f := fun y => fEdge x y)]
      refine Finset.sum_subset (Finset.subset_univ T) fun y _ hyT => ?_
      by_contra hne
      exact hyT (hEdge_mem (Nat.pos_of_ne_zero hne)).2
    simp_rw [hinner]
    rw [Finset.univ_eq_attach, Finset.sum_attach (s := T) (f := fun x => ∑ y : α, fEdge x y)]
    refine Finset.sum_subset (Finset.subset_univ T) fun x _ hxT => ?_
    refine Finset.sum_eq_zero fun y _ => ?_
    by_contra hne
    exact hxT (hEdge_mem (Nat.pos_of_ne_zero hne)).1
  have hTcard : Fintype.card T = ∑ y : α, fV y := by
    rw [Fintype.card_coe, Finset.card_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    have := hfV y
    split_ifs <;> omega
  have hbal : (∑ y : α, fIn y) + M.card = Fintype.card T := by
    rw [hMcard, hTcard, Finset.sum_comm (f := fEdge), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => hIn y
  obtain ⟨g, hg⟩ := exists_chain_coloring_of_isMatching hM
  have hsub : Fintype.card T - M.card = ∑ y : α, fIn y := by omega
  refine ⟨fun x => finCongr hsub (g x), fun i x hx y hy => ?_⟩
  have heq : g x = g y := (finCongr hsub).injective (hx.trans hy.symm)
  exact hg (g y) heq rfl

/-- Build a pairwise disjoint nonempty partition of `α` satisfying `P` (where `P` holds on
singletons) from a `P`-colouring of a subset `T` using `m` colours together with singletons for
`α \ T`, bounding its `k`-norm by `m * k + (|α| - |T|)`. -/
private theorem exists_partition_of_subset_coloring [Fintype α] [DecidableEq α]
    {P : Set α → Prop} (hPsing : ∀ x : α, P {x}) (T : Finset α) {m k : ℕ}
    (g : T → Fin m) (hg : ∀ i, P (Subtype.val '' (g ⁻¹' {i}))) :
    ∃ parts : Finset (Finset α),
      (∀ C ∈ parts, P (C : Set α)) ∧ (∀ C ∈ parts, C.Nonempty) ∧
      (parts : Set (Finset α)).PairwiseDisjoint id ∧ (∀ x : α, ∃ C ∈ parts, x ∈ C) ∧
      ∑ C ∈ parts, min C.card k ≤ m * k + (Finset.univ \ T).card := by
  -- Colour each `x ∈ T` by `g x` and each `x ∉ T` by itself; the parts are the colour classes.
  let key (x : α) : Fin m ⊕ α := if hx : x ∈ T then .inl (g ⟨x, hx⟩) else .inr x
  let cls (j : Fin m ⊕ α) : Finset α := Finset.univ.filter (key · = j)
  have hmem : ∀ x, x ∈ cls (key x) := fun x => by simp [cls]
  have hinl : ∀ i, (cls (.inl i) : Set α) = Subtype.val '' (g ⁻¹' {i}) := fun i => by
    ext y; by_cases hy : y ∈ T <;> simp [cls, key, hy]
  have hinr : ∀ x, cls (.inr x) = if x ∈ T then ∅ else {x} := fun x => by
    ext y; by_cases hx : x ∈ T <;> by_cases hy : y ∈ T <;> simp [cls, key, hx, hy] <;> grind
  refine ⟨Finset.univ.image (cls ∘ key), Finset.forall_mem_image.mpr fun x _ => ?_,
    Finset.forall_mem_image.mpr fun x _ => ⟨x, hmem x⟩, ?_,
    fun x => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ x), hmem x⟩, ?_⟩
  · by_cases hx : x ∈ T
    · simpa [key, hx, hinl] using hg (g ⟨x, hx⟩)
    · simpa [key, hx, hinr] using hPsing x
  · rw [Finset.coe_image]
    rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ hne
    exact Finset.disjoint_filter.mpr fun z _ hx hy => hne (by simp [Function.comp, ← hx, ← hy])
  · calc ∑ C ∈ Finset.univ.image (cls ∘ key), min C.card k
        ≤ ∑ C ∈ Finset.univ.image cls, min C.card k := by
          rw [← Finset.image_image]
          exact Finset.sum_le_sum_of_subset (Finset.image_subset_image (Finset.subset_univ _))
      _ ≤ ∑ j, min (cls j).card k := Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _
      _ ≤ ∑ _i : Fin m, k + ∑ x : α, if x ∈ T then 0 else 1 := by
          rw [Fintype.sum_sum_type]
          gcongr with i _ x
          · exact min_le_right _ _
          · rw [hinr]; split_ifs <;> simp
      _ = m * k + (Finset.univ \ T).card := by simp [Finset.sum_ite, Finset.filter_not]

/-- A strictly antitone integer potential on `T` taking values in `(lo, hi]` yields an antichain
colouring of `T` using `(hi - lo).toNat` colours. -/
private theorem exists_antichain_coloring_of_strictAnti [PartialOrder α] {T : Finset α}
    {p : α → ℤ} {lo hi : ℤ}
    (hlo : ∀ x ∈ T, lo < p x) (hhi : ∀ x ∈ T, p x ≤ hi)
    (hanti : ∀ x ∈ T, ∀ y ∈ T, x < y → p y < p x) :
    ∃ f : T → Fin (hi - lo).toNat, ∀ i, IsAntichain (· ≤ ·) (f ⁻¹' {i}) := by
  refine ⟨fun x => ⟨(p x.val - lo - 1).toNat, by
      have h1 := hlo x.val x.property
      have h2 := hhi x.val x.property
      omega⟩,
    fun i x hx y hy hxy hle => ?_⟩
  have hlt : x.val < y.val := lt_of_le_of_ne hle fun h => hxy (Subtype.ext h)
  have hp := hanti x.val x.property y.val y.property hlt
  have heq := congrArg Fin.val (hx.trans hy.symm)
  dsimp only at heq
  have hxlo := hlo x.val x.property
  have hylo := hlo y.val y.property
  omega

end FlowHelpers

/-! ### The split-poset network -/

section SplitNetwork

variable [PartialOrder α] [DecidableEq α] [DecidableLT α] {β : Type*} [DecidableEq β]

/-- Split-poset min-cost flow network with terminal vertices `β`: each element `x` is split into
`x⁻ = .inr (.inl x)` and `x⁺ = .inr (.inr x)`, joined by an element arc of capacity `1` and cost
`-1`. Poset arcs `x⁺ → y⁻` (`x < y`), source arcs `src → x⁻` of cost `c`, and sink arcs `x⁺ → snk`
have capacity `2`; arcs between terminals have capacities `capT` and cost `0`; only terminals carry
balances `bal`. -/
@[simps -isSimp]
private def splitNetwork (src snk : β) (c : ℤ) (capT : β → β → ℕ) (bal : β → ℤ) :
    CostNetwork (β ⊕ (α ⊕ α)) ℤ where
  cap
    | .inl s, .inl t => capT s t
    | .inl s, .inr (.inl _) => if s = src then 2 else 0
    | .inr (.inr _), .inl t => if t = snk then 2 else 0
    | .inr (.inl x), .inr (.inr y) => if x = y then 1 else 0
    | .inr (.inr x), .inr (.inl y) => if x < y then 2 else 0
    | _, _ => 0
  cost
    | .inl s, .inr (.inl _) => if s = src then c else 0
    | .inr (.inl x), .inr (.inr y) => if x = y then -1 else 0
    | _, _ => 0
  balance
    | .inl b => bal b
    | .inr _ => 0

variable [Fintype α] [Fintype β] {src snk : β} {c : ℤ} {capT : β → β → ℕ} {bal : β → ℤ}

/-- Arcs of zero capacity carry no flow. -/
private theorem splitNetwork_flow_eq_zero {f : (splitNetwork (α := α) src snk c capT bal).Flow}
    {u v : β ⊕ (α ⊕ α)} (h : (splitNetwork src snk c capT bal).cap u v = 0) : f u v = 0 :=
  Nat.le_zero.mp (h ▸ f.le_cap u v)

/-- **Split-network duality.** Let `f` be a flow on `splitNetwork` with complementary-slackness
potentials `π`, and `m = ∑ x, f src x⁻`. The elements `F` whose element arc carries flow are covered
by `m` chains (Fulkerson); the elements `T = {x | π x⁺ < π x⁻}` are covered by `π src + c - π snk`
antichains (potential layers); and `c m - |F| + ∑ b, bal b π b ≤ |T| - |α|`, because the
reduced-cost sum `f.totalCost + ∑ b, bal b π b` has a nonpositive term on every arc and a term
`≤ -1` on the element arc of each `x ∉ T`. -/
private theorem splitNetwork_duality
    {f : (splitNetwork (α := α) src snk c capT bal).Flow} {π : β ⊕ (α ⊕ α) → ℤ}
    (hcs : (splitNetwork src snk c capT bal).CompSlackness f π) :
    ∃ F T : Finset α,
      (∃ g : F → Fin (∑ x, f (.inl src) (.inr (.inl x))), ∀ i, IsChain (· ≤ ·) (g ⁻¹' {i})) ∧
      (∃ g : T → Fin (π (.inl src) + c - π (.inl snk)).toNat,
        ∀ i, IsAntichain (· ≤ ·) (g ⁻¹' {i})) ∧
      c * ∑ x, (f (.inl src) (.inr (.inl x)) : ℤ) - F.card + ∑ b, bal b * π (.inl b) ≤
        T.card - Fintype.card α := by
  have hfV : ∀ x : α, f (.inr (.inl x)) (.inr (.inr x)) ≤ 1 := fun x => by
    simpa [splitNetwork_cap] using f.le_cap (.inr (.inl x)) (.inr (.inr x))
  have hEdge_lt : ∀ x y : α, 0 < f (.inr (.inr x)) (.inr (.inl y)) → x < y := fun x y hpos => by
    by_contra hlt
    exact hpos.ne' (splitNetwork_flow_eq_zero (by simp [splitNetwork_cap, hlt]))
  -- Conservation at `y⁻` and at `x⁺`.
  have hIn : ∀ y : α, f (.inl src) (.inr (.inl y)) + ∑ x, f (.inr (.inr x)) (.inr (.inl y)) =
      f (.inr (.inl y)) (.inr (.inr y)) := fun y => by
    have hb := f.balance_eq (.inr (.inl y))
    simp only [Fintype.sum_sum_type, splitNetwork_cap, splitNetwork_balance,
      splitNetwork_flow_eq_zero, Nat.cast_zero, Finset.sum_const_zero, zero_add] at hb
    rw [Fintype.sum_eq_single y, Fintype.sum_eq_single src] at hb
    · zify; omega
    all_goals intro x hx; simp [splitNetwork_flow_eq_zero, splitNetwork_cap, hx, Ne.symm hx]
  have hOut : ∀ x : α, f (.inr (.inr x)) (.inl snk) + ∑ y, f (.inr (.inr x)) (.inr (.inl y)) =
      f (.inr (.inl x)) (.inr (.inr x)) := fun x => by
    have hb := f.balance_eq (.inr (.inr x))
    simp only [Fintype.sum_sum_type, splitNetwork_cap, splitNetwork_balance,
      splitNetwork_flow_eq_zero, Nat.cast_zero, Finset.sum_const_zero, add_zero, zero_add] at hb
    rw [Fintype.sum_eq_single snk,
      Fintype.sum_eq_single (f := fun y => (f (.inr (.inl y)) (.inr (.inr x)) : ℤ)) x] at hb
    · zify; omega
    all_goals intro y hy; simp [splitNetwork_flow_eq_zero, splitNetwork_cap, hy]
  -- Complementary slackness on the unsaturated source, sink and poset arcs.
  have hπ_src : ∀ x : α, π (.inr (.inl x)) ≤ π (.inl src) + c := fun x => by
    have h := hcs.1 (.inl src) (.inr (.inl x))
      (by simp [splitNetwork_cap]; have := hIn x; have := hfV x; omega)
    simp [splitNetwork_cost] at h; omega
  have hπ_snk : ∀ x : α, π (.inl snk) ≤ π (.inr (.inr x)) := fun x => by
    have h := hcs.1 (.inr (.inr x)) (.inl snk)
      (by simp [splitNetwork_cap]; have := hOut x; have := hfV x; omega)
    simp [splitNetwork_cost] at h; omega
  have hπ_edge : ∀ x y : α, x < y → π (.inr (.inl y)) ≤ π (.inr (.inr x)) := fun x y hxy => by
    have hle := Finset.single_le_sum (f := fun z => f (.inr (.inr x)) (.inr (.inl z)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)
    have h := hcs.1 (.inr (.inr x)) (.inr (.inl y))
      (by simp [splitNetwork_cap, hxy]; have := hOut x; have := hfV x; omega)
    simp [splitNetwork_cost] at h; omega
  let F : Finset α := Finset.univ.filter fun x => f (.inr (.inl x)) (.inr (.inr x)) = 1
  let T : Finset α := Finset.univ.filter fun x => π (.inr (.inr x)) < π (.inr (.inl x))
  refine ⟨F, T, exists_chain_coloring_of_splitFlow hfV hEdge_lt hIn hOut,
    exists_antichain_coloring_of_strictAnti (p := fun x => π (.inr (.inl x)))
      (fun x hx => (hπ_snk x).trans_lt (Finset.mem_filter.mp hx).2) (fun x _ => hπ_src x)
      (fun x hx y _ hxy => (hπ_edge x y hxy).trans_lt (Finset.mem_filter.mp hx).2), ?_⟩
  -- Reduced-cost accounting.
  set red := fun u v => f u v • ((splitNetwork src snk c capT bal).cost u v + π u - π v)
  have hred_nonpos : ∀ u v, red u v ≤ 0 := fun u v =>
    (f u v).eq_zero_or_pos.elim (fun h => by simp [red, h]) fun h => nsmul_nonpos (hcs.2 u v h) _
  have helem : ∀ x : α, red (.inr (.inl x)) (.inr (.inr x)) ≤ (if x ∈ T then 1 else 0) - 1 :=
    fun x => by
    by_cases hx : x ∈ T
    · simpa [hx] using hred_nonpos (.inr (.inl x)) (.inr (.inr x))
    · have hx' : π (.inr (.inl x)) ≤ π (.inr (.inr x)) := by simpa [T] using hx
      have h1 : f (.inr (.inl x)) (.inr (.inr x)) = 1 := by
        by_contra hne
        have := hcs.1 (.inr (.inl x)) (.inr (.inr x))
          (by simp [splitNetwork_cap]; have := hfV x; omega)
        simp [splitNetwork_cost] at this; omega
      simp [red, hx, h1, splitNetwork_cost]; omega
  have hsum : ∑ u, ∑ v, red u v ≤ T.card - Fintype.card α := calc
    ∑ u, ∑ v, red u v = ∑ p : _ × _, red p.1 p.2 := (Fintype.sum_prod_type' red).symm
    _ ≤ ∑ p ∈ Finset.univ.map ⟨fun x : α => (.inr (.inl x), .inr (.inr x)), fun x y h => by
          simpa using congrArg Prod.fst h⟩, red p.1 p.2 :=
      Finset.sum_le_sum_of_subset_of_nonpos (Finset.subset_univ _) fun p _ _ => hred_nonpos _ _
    _ ≤ ∑ x : α, ((if x ∈ T then 1 else 0) - 1) := by
      rw [Finset.sum_map]; exact Finset.sum_le_sum fun x _ => helem x
    _ = T.card - Fintype.card α := by simp [Finset.sum_sub_distrib, Finset.sum_boole, T]
  have hF : (F.card : ℤ) = ∑ x, (f (.inr (.inl x)) (.inr (.inr x)) : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have := hfV x
    split_ifs <;> omega
  have hcost : f.totalCost = c * ∑ x, (f (.inl src) (.inr (.inl x)) : ℤ) -
      ∑ x, (f (.inr (.inl x)) (.inr (.inr x)) : ℤ) := by
    simp [CostNetwork.Flow.totalCost, splitNetwork_cost, Fintype.sum_sum_type, Finset.sum_mul,
      mul_comm c, sub_eq_add_neg]
  have htel : ∑ u, ∑ v, red u v = f.totalCost + ∑ b, bal b * π (.inl b) := by
    simp only [red, add_sub_assoc, nsmul_add, Finset.sum_add_distrib,
      CostNetwork.sum_balance_smul_potential]
    simp [CostNetwork.Flow.totalCost, Fintype.sum_sum_type, splitNetwork_balance]
  linarith

end SplitNetwork

/-! ### Greene–Kleitman and Greene theorems -/

section GreeneKleitman

/-- **Greene–Kleitman theorem** ([GreeneKleitman1976]; [Schrijver2003], Chapter 14, locators not
verified against primary sources): for every finite poset `α` and `k : ℕ`, there exist a
`k`-antichain family `S` and a partition `𝒞` of `α` into nonempty chains such that
`|S| = ∑ C ∈ 𝒞, min |C| k`. By weak duality (`IsKAntichainFamily.card_le_sum_min`), `S` is a
maximum `k`-antichain family and `𝒞` minimizes `∑ C ∈ 𝒞, min |C| k` over all chain covers. -/
theorem exists_isKAntichainFamily_and_chainPartition [PartialOrder α] [Finite α] (k : ℕ) :
    ∃ (S : Finset α) (𝒞 : Finset (Finset α)),
      IsKAntichainFamily k S ∧ IsChainPartition 𝒞 ∧ S.card = ∑ C ∈ 𝒞, min C.card k := by
  classical
  cases nonempty_fintype α
  -- A circulation through a single hub: every chain pays `k` on leaving the hub.
  obtain ⟨f, π, -, hcs⟩ := CostNetwork.exists_isMinCost_of_feasible
    ⟨CostNetwork.Flow.zero (splitNetwork (α := α) () () k 0 0) fun v => by
      rcases v with _ | _ | _ <;> rfl⟩
  obtain ⟨F, S, ⟨g, hg⟩, ⟨g', hg'⟩, hdual⟩ := splitNetwork_duality hcs
  have hS : IsKAntichainFamily k S :=
    (isKAntichainFamily_iff_exists_antichain_coloring.mpr ⟨g', hg'⟩).mono (by omega)
  obtain ⟨𝒞, h𝒞ch, h𝒞ne, h𝒞disj, h𝒞cov, h𝒞norm⟩ := exists_partition_of_subset_coloring
    (P := IsChain (· ≤ ·)) (k := k) (fun _ => Set.subsingleton_singleton.isChain) F g
    fun i => (hg i).image_of_map_rel _ _ Subtype.val fun _ _ => id
  have h𝒞 : IsChainPartition 𝒞 := ⟨h𝒞ch, h𝒞ne, h𝒞disj, h𝒞cov⟩
  refine ⟨S, 𝒞, hS, h𝒞, le_antisymm (hS.card_le_sum_min h𝒞.isChain fun x _ => h𝒞.cover x) ?_⟩
  rw [Finset.card_univ_sdiff] at h𝒞norm
  have := F.card_le_univ
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at hdual
  zify [this] at h𝒞norm ⊢
  linarith

/-- **Greene–Kleitman theorem**, min–max form: a finite poset admits a chain partition of `k`-norm
at most `m` iff every `k`-antichain family has at most `m` elements. -/
theorem exists_chainPartition_sum_min_le_iff [PartialOrder α] [Finite α] {k m : ℕ} :
    (∃ 𝒞 : Finset (Finset α), IsChainPartition 𝒞 ∧ ∑ C ∈ 𝒞, min C.card k ≤ m) ↔
      ∀ S : Finset α, IsKAntichainFamily k S → S.card ≤ m := by
  constructor
  · rintro ⟨𝒞, h𝒞, hle⟩ S hS
    exact (hS.card_le_sum_min h𝒞.isChain fun x _ => h𝒞.cover x).trans hle
  · intro h
    obtain ⟨S, 𝒞, hS, h𝒞, heq⟩ := exists_isKAntichainFamily_and_chainPartition (α := α) k
    exact ⟨𝒞, h𝒞, heq ▸ h S hS⟩

/-- **Greene's theorem** (dual Greene–Kleitman theorem; [Greene1976]; [Schrijver2003], Chapter 14,
locators not verified against primary sources): for every finite poset `α` and `k : ℕ`, there
exist a `k`-chain family `S` and a partition `𝒜` of `α` into nonempty antichains such that
`|S| = ∑ A ∈ 𝒜, min |A| k`. By weak duality (`IsKChainFamily.card_le_sum_min`), `S` is a maximum
`k`-chain family and `𝒜` minimizes `∑ A ∈ 𝒜, min |A| k` over all antichain covers. -/
theorem exists_isKChainFamily_and_antichainPartition [PartialOrder α] [Finite α] (k : ℕ) :
    ∃ (S : Finset α) (𝒜 : Finset (Finset α)),
      IsKChainFamily k S ∧ IsAntichainPartition 𝒜 ∧ S.card = ∑ A ∈ 𝒜, min A.card k := by
  classical
  cases nonempty_fintype α
  -- `k` units from `src = false` to `snk = true`, through chains or the bypass arc of capacity
  -- `k + 1`.
  let M := splitNetwork (α := α) false true 0 (fun s t => if s < t then k + 1 else 0)
    fun b => if b then -(k : ℤ) else k
  let f₀ : M.Flow :=
    { toFun u v := if u = .inl false ∧ v = .inl true then k else 0
      le_cap := by rintro ((_ | _) | _ | _) ((_ | _) | _ | _) <;> simp [M, splitNetwork_cap]
      balance_eq := by
        rintro ((_ | _) | _ | _) <;> simp [M, splitNetwork_balance] }
  obtain ⟨f, π, -, hcs⟩ := CostNetwork.exists_isMinCost_of_feasible ⟨f₀⟩
  obtain ⟨S, T, ⟨g, hg⟩, ⟨g', hg'⟩, hdual⟩ := splitNetwork_duality hcs
  -- Conservation at the source: the chains and the bypass carry `k` units in total.
  have hsrc : f (.inl false) (.inl true) + ∑ x, f (.inl false) (.inr (.inl x)) = k := by
    zify
    simpa [M, splitNetwork_cap, splitNetwork_balance, Fintype.sum_sum_type,
      splitNetwork_flow_eq_zero] using f.balance_eq (.inl false)
  have hS : IsKChainFamily k S :=
    (isKChainFamily_iff_exists_chain_coloring.mpr ⟨g, hg⟩).mono (by omega)
  have hπ : π (.inl true) ≤ π (.inl false) := by
    have h := hcs.1 (.inl false) (.inl true) (by simp [M, splitNetwork_cap]; omega)
    simp [M, splitNetwork_cost] at h; omega
  obtain ⟨𝒜, h𝒜anti, h𝒜ne, h𝒜disj, h𝒜cov, h𝒜norm⟩ := exists_partition_of_subset_coloring
    (P := IsAntichain (· ≤ ·)) (k := k) (fun _ => Set.subsingleton_singleton.isAntichain _) T g'
    fun i => (hg' i).image Subtype.val fun _ _ => id
  have h𝒜 : IsAntichainPartition 𝒜 := ⟨h𝒜anti, h𝒜ne, h𝒜disj, h𝒜cov⟩
  refine ⟨S, 𝒜, hS, h𝒜, le_antisymm (hS.card_le_sum_min h𝒜.isAntichain fun x _ => h𝒜.cover x) ?_⟩
  rw [Finset.card_univ_sdiff] at h𝒜norm
  have := T.card_le_univ
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true] at hdual
  zify [this] at h𝒜norm ⊢
  rw [Int.toNat_of_nonneg (by omega)] at h𝒜norm
  linarith

/-- **Greene's theorem**, min–max form: a finite poset admits an antichain partition of `k`-norm
at most `m` iff every `k`-chain family has at most `m` elements. -/
theorem exists_antichainPartition_sum_min_le_iff [PartialOrder α] [Finite α] {k m : ℕ} :
    (∃ 𝒜 : Finset (Finset α), IsAntichainPartition 𝒜 ∧ ∑ A ∈ 𝒜, min A.card k ≤ m) ↔
      ∀ S : Finset α, IsKChainFamily k S → S.card ≤ m := by
  constructor
  · rintro ⟨𝒜, h𝒜, hle⟩ S hS
    exact (hS.card_le_sum_min h𝒜.isAntichain fun x _ => h𝒜.cover x).trans hle
  · intro h
    obtain ⟨S, 𝒜, hS, h𝒜, heq⟩ := exists_isKChainFamily_and_antichainPartition (α := α) k
    exact ⟨𝒜, h𝒜, heq ▸ h S hS⟩

end GreeneKleitman


/-! ### Perfection of cocomparability graphs -/

section CocomparabilityPerfection

/-- **Perfection of cocomparability graphs** (from Dilworth's theorem [Dilworth1950];
[Schrijver2003], Chapter 65, locator not verified against primary source): the complement of the
comparability graph of any partial order `α` (the *incomparability* or *cocomparability* graph) is
perfect. Together with `SimpleGraph.isPerfect_comparabilityGraph`, both comparability graphs and
their complements are perfect. -/
theorem isPerfect_compl_comparabilityGraph [PartialOrder α] :
    Cslib.ForMathlib.SimpleGraph.IsPerfect (SimpleGraph.comparabilityGraph α)ᶜ := by
  rw [Cslib.ForMathlib.SimpleGraph.isPerfect_iff_forall_colorable]
  intro S
  rw [SimpleGraph.induce_compl_comparabilityGraph,
    SimpleGraph.colorable_compl_comparabilityGraph_iff, exists_chain_coloring_iff]
  intro A hA
  exact (SimpleGraph.isClique_compl (G := SimpleGraph.comparabilityGraph S)).mpr
    (SimpleGraph.isIndepSet_comparabilityGraph_iff.mpr hA) |>.card_le_cliqueNum

end CocomparabilityPerfection

/-! ### Infinite Dilworth's theorem by compactness -/

section InfiniteDilworth

/-- **Infinite Dilworth's theorem** ([Dilworth1950], extended from the finite case by compactness):
an arbitrary (possibly infinite) partial order `α` can be covered by `w` chains if and only if
every finite antichain in `α` has at most `w` elements. -/
theorem exists_chain_coloring_iff_forall_isAntichain_card_le [PartialOrder α] {w : ℕ} :
    (∃ f : α → Fin w, ∀ i, IsChain (· ≤ ·) (f ⁻¹' {i})) ↔
      ∀ A : Finset α, IsAntichain (· ≤ ·) (A : Set α) → A.card ≤ w := by
  classical
  constructor
  · rintro ⟨f, hf⟩ A hA
    simpa only [Fintype.card_fin] using card_le_of_isChain_fibre hA hf
  · intro hw
    rcases Nat.eq_zero_or_pos w with rfl | hwpos
    · have : IsEmpty α := ⟨fun x => by
        have h := hw {x} (by simp)
        simp at h⟩
      exact ⟨isEmptyElim, fun i => i.elim0⟩
    have : Nonempty (Fin w) := ⟨⟨0, hwpos⟩⟩
    let : TopologicalSpace (Fin w) := ⊥
    have : DiscreteTopology (Fin w) := ⟨rfl⟩
    let C (S : Finset α) : Set (α → Fin w) :=
      {f | ∀ x ∈ S, ∀ y ∈ S, f x = f y → x ≤ y ∨ y ≤ x}
    have hdir : Directed (· ⊇ ·) C := fun S₁ S₂ =>
      ⟨S₁ ∪ S₂,
        fun f hf x hx y hy => hf x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy),
        fun f hf x hx y hy => hf x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy)⟩
    have hne : ∀ S : Finset α, (C S).Nonempty := fun S => by
      have hS : ∀ A : Finset S, IsAntichain (· ≤ ·) (A : Set S) → A.card ≤ w := fun A hA =>
        forall_subset_card_le_iff.mp (fun A _ => hw A) A
          (hA.image_embedding (OrderEmbedding.subtype _))
      obtain ⟨g, hg⟩ := (exists_chain_coloring_iff (α := S)).mpr hS
      refine ⟨fun x => if hx : x ∈ S then g ⟨x, hx⟩ else Classical.arbitrary (Fin w),
        fun x hx y hy hxy => ?_⟩
      simp only [hx, hy, ↓reduceDIte] at hxy
      rcases eq_or_ne x y with rfl | hne
      · exact .inl le_rfl
      · exact hg (g ⟨y, hy⟩) hxy rfl (fun h => hne (congrArg Subtype.val h))
    have hclosed : ∀ S : Finset α, IsClosed (C S) := fun S => by
      have heq : C S = (fun (f : α → Fin w) (x : S) => f x.val) ⁻¹'
          {g : S → Fin w | ∀ a b : S, g a = g b → a.val ≤ b.val ∨ b.val ≤ a.val} := by
        ext f
        simp only [C, Set.mem_preimage, Set.mem_ofPred_eq, Subtype.forall]
      rw [heq]
      exact (isClosed_discrete _).preimage (continuous_pi fun x : S => continuous_apply x.val)
    have hcomp : ∀ S : Finset α, IsCompact (C S) := fun S => (hclosed S).isCompact
    obtain ⟨f, hf⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      C hdir hne hcomp hclosed
    refine ⟨f, fun i x hx y hy _ => ?_⟩
    exact Set.mem_iInter.mp hf {x, y} x (Finset.mem_insert_self _ _)
      y (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (hx.trans hy.symm)

end InfiniteDilworth

end Cslib.Algorithms.Lean.MaxFlow
