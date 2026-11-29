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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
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

/-- A `1`-antichain family is an antichain. -/
theorem isKAntichainFamily_one_iff {S : Finset α} :
    IsKAntichainFamily 1 S ↔ IsAntichain (· ≤ ·) (S : Set α) := by
  classical
  constructor
  · intro hS x hx y hy hxy hle
    have hsub : ({x, y} : Finset α) ⊆ S := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hx
      · exact (Finset.mem_singleton.mp hz) ▸ hy
    have hch : IsChain (· ≤ ·) (({x, y} : Finset α) : Set α) := by
      intro a ha b hb _
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact .inl le_rfl
      · exact .inl hle
      · exact .inr hle
      · exact .inl le_rfl
    have hcard := hS {x, y} hsub hch
    rw [Finset.card_pair hxy] at hcard
    omega
  · intro hA C hCS hC
    exact Finset.card_le_one.mpr fun x hx y hy => by
      by_contra hne
      rcases hC hx hy hne with hle | hle
      · exact hA (hCS hx) (hCS hy) hne hle
      · exact hA (hCS hy) (hCS hx) (Ne.symm hne) hle

/-- A `1`-chain family is a chain. -/
theorem isKChainFamily_one_iff {S : Finset α} :
    IsKChainFamily 1 S ↔ IsChain (· ≤ ·) (S : Set α) := by
  classical
  constructor
  · intro hS x hx y hy hxy
    by_contra h
    push Not at h
    have hsub : ({x, y} : Finset α) ⊆ S := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hx
      · exact (Finset.mem_singleton.mp hz) ▸ hy
    have hanti : IsAntichain (· ≤ ·) (({x, y} : Finset α) : Set α) := by
      intro a ha b hb hab hle
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact hab rfl
      · exact h.1 hle
      · exact h.2 hle
      · exact hab rfl
    have hcard := hS {x, y} hsub hanti
    rw [Finset.card_pair hxy] at hcard
    omega
  · intro hC A hAS hA
    exact Finset.card_le_one.mpr fun x hx y hy => by
      by_contra hne
      rcases hC (hAS hx) (hAS hy) hne with hle | hle
      · exact hA hx hy hne hle
      · exact hA hy hx (Ne.symm hne) hle

/-- `S` is a `k`-antichain family iff `S` is covered by `k` antichains (by Mirsky's theorem). -/
theorem isKAntichainFamily_iff_exists_antichain_coloring {k : ℕ} {S : Finset α} :
    IsKAntichainFamily k S ↔ ∃ f : S → Fin k, ∀ i, IsAntichain (· ≤ ·) (f ⁻¹' {i}) := by
  classical
  rw [exists_antichain_coloring_iff]
  constructor
  · intro hS C hC
    let C' : Finset α := C.map ⟨Subtype.val, Subtype.val_injective⟩
    have hsub : C' ⊆ S := by
      intro x hx
      obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hx
      exact a.property
    have hch : IsChain (· ≤ ·) (C' : Set α) := by
      intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
      exact hC ha hb fun hab => hxy (congrArg Subtype.val hab)
    simpa [C'] using hS C' hsub hch
  · intro h C hCS hC
    let emb : {x : α // x ∈ C} ↪ S :=
      ⟨fun x => ⟨x.val, hCS x.property⟩,
        fun _ _ heq => Subtype.ext (congrArg (Subtype.val : S → α) heq)⟩
    let C' : Finset S := C.attach.map emb
    have hcard : C'.card = C.card := by simp [C']
    have hch : IsChain (· ≤ ·) (C' : Set S) := by
      intro a ha b hb hab
      obtain ⟨⟨x, hx⟩, -, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨⟨y, hy⟩, -, rfl⟩ := Finset.mem_map.mp hb
      exact hC hx hy fun hxy => hab (Subtype.ext hxy)
    exact hcard ▸ h C' hch

/-- `S` is a `k`-chain family iff `S` is covered by `k` chains (by Dilworth's theorem). -/
theorem isKChainFamily_iff_exists_chain_coloring {k : ℕ} {S : Finset α} :
    IsKChainFamily k S ↔ ∃ f : S → Fin k, ∀ i, IsChain (· ≤ ·) (f ⁻¹' {i}) := by
  classical
  rw [exists_chain_coloring_iff]
  constructor
  · intro hS A hA
    let A' : Finset α := A.map ⟨Subtype.val, Subtype.val_injective⟩
    have hsub : A' ⊆ S := by
      intro x hx
      obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hx
      exact a.property
    have hanti : IsAntichain (· ≤ ·) (A' : Set α) := by
      intro x hx y hy hxy hle
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
      exact hA ha hb (fun hab => hxy (congrArg Subtype.val hab)) hle
    simpa [A'] using hS A' hsub hanti
  · intro h A hAS hA
    let emb : {x : α // x ∈ A} ↪ S :=
      ⟨fun x => ⟨x.val, hAS x.property⟩,
        fun _ _ heq => Subtype.ext (congrArg (Subtype.val : S → α) heq)⟩
    let A' : Finset S := A.attach.map emb
    have hcard : A'.card = A.card := by simp [A']
    have hanti : IsAntichain (· ≤ ·) (A' : Set S) := by
      intro a ha b hb hab hle
      obtain ⟨⟨x, hx⟩, -, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨⟨y, hy⟩, -, rfl⟩ := Finset.mem_map.mp hb
      exact hA hx hy (fun hxy => hab (Subtype.ext hxy)) hle
    exact hcard ▸ h A' hanti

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
    S.card ≤ ∑ C ∈ parts, min C.card k := by
  have hsub : S ⊆ parts.biUnion (fun C => S ∩ C) := fun x hx => by
    obtain ⟨C, hC, hxC⟩ := hcover x hx
    exact Finset.mem_biUnion.mpr ⟨C, hC, Finset.mem_inter.mpr ⟨hx, hxC⟩⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun C hC => le_min (Finset.card_le_card Finset.inter_subset_right)
      (hcap C hC)))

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

end Families

/-! ### Shared flow-to-partition and duality helpers -/

section FlowHelpers

/-- Integer flow-potential telescoping identity:
`∑ u, ∑ v, f u v * (π u - π v) = ∑ u, M.balance u * π u`. -/
private theorem sum_flow_mul_potential_diff {V : Type*} [Fintype V] {M : CostNetwork V ℤ}
    (f : M.Flow) (π : V → ℤ) :
    (∑ u : V, ∑ v : V, (f u v : ℤ) * (π u - π v)) = ∑ u : V, M.balance u * π u := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun u v => (f u v : ℤ) * π v), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← sub_mul, f.balance_eq u]

/-- Complementary slackness on any strictly unsaturated arc forces the reduced-cost term to
vanish. -/
private theorem mul_reducedCost_eq_zero_of_lt_cap {V : Type*} [Fintype V] {M : CostNetwork V ℤ}
    {f : M.Flow} {π : V → ℤ} (hcs : M.CompSlackness f π) {u v : V} (hlt : f u v < M.cap u v) :
    (f u v : ℤ) * (M.cost u v + π u - π v) = 0 := by
  rcases Nat.eq_zero_or_pos (f u v) with h0 | hpos
  · simp [h0]
  · have h1 := hcs.1 u v hlt
    have h2 := hcs.2 u v hpos
    have hzero : M.cost u v + π u - π v = 0 := by omega
    rw [hzero, mul_zero]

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
`α \ T`, bounding its `k`-norm by `m * k + (|α| - |T|)` when `1 ≤ k`. -/
private theorem exists_partition_of_subset_coloring [Fintype α] [DecidableEq α]
    {P : Set α → Prop} (hPsing : ∀ x : α, P {x}) (T : Finset α) {m k : ℕ} (hk : 1 ≤ k)
    (g : T → Fin m) (hg : ∀ i, P (Subtype.val '' (g ⁻¹' {i}))) :
    ∃ parts : Finset (Finset α),
      (∀ C ∈ parts, P (C : Set α)) ∧ (∀ C ∈ parts, C.Nonempty) ∧
      (parts : Set (Finset α)).PairwiseDisjoint id ∧ (∀ x : α, ∃ C ∈ parts, x ∈ C) ∧
      ∑ C ∈ parts, min C.card k ≤ m * k + (Finset.univ \ T).card := by
  let fibre (i : Fin m) : Finset α := T.filter fun x => ∃ hx : x ∈ T, g ⟨x, hx⟩ = i
  let big : Finset (Finset α) := (Finset.univ.image fibre).erase ∅
  let sing : Finset (Finset α) := (Finset.univ \ T).image fun x => ({x} : Finset α)
  have hbig_sub : ∀ C ∈ big, C ⊆ T := fun C hC => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hC)
    exact Finset.filter_subset _ T
  have hbig_ne : ∀ C ∈ big, C.Nonempty := fun C hC =>
    Finset.ne_empty_iff_nonempty.mp (Finset.ne_of_mem_erase hC)
  have hdisj_bs : Disjoint big sing := by
    rw [Finset.disjoint_left]
    intro C hCb hCs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hCs
    exact (Finset.mem_sdiff.mp hx).2 (hbig_sub {x} hCb (Finset.mem_singleton_self x))
  have hfibre_coe : ∀ i : Fin m, (fibre i : Set α) = Subtype.val '' (g ⁻¹' {i}) := fun i => by
    ext x
    simp only [fibre, Finset.coe_filter, Set.mem_ofPred_eq, Set.mem_image,
      Set.mem_preimage, Set.mem_singleton_iff, Subtype.exists]
    exact ⟨fun ⟨hx, _, hgx⟩ => ⟨x, hx, hgx, rfl⟩, fun ⟨_, hx, hgx, hval⟩ =>
      hval ▸ ⟨hx, hx, hgx⟩⟩
  refine ⟨big ∪ sing, ?_, ?_, ?_, ?_, ?_⟩
  · intro C hC
    rcases Finset.mem_union.mp hC with hCb | hCs
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hCb)
      rw [hfibre_coe i]
      exact hg i
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hCs
      simpa using hPsing x
  · intro C hC
    rcases Finset.mem_union.mp hC with hCb | hCs
    · exact hbig_ne C hCb
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hCs
      exact Finset.singleton_nonempty x
  · intro C₁ hC₁ C₂ hC₂ hne
    rcases Finset.mem_union.mp hC₁ with h1b | h1s <;>
      rcases Finset.mem_union.mp hC₂ with h2b | h2s
    · obtain ⟨i₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase h1b)
      obtain ⟨i₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase h2b)
      rw [Function.onFun, id, id, Finset.disjoint_left]
      intro x hx₁ hx₂
      have h1 := (Finset.mem_filter.mp hx₁).2
      have h2 := (Finset.mem_filter.mp hx₂).2
      obtain ⟨hxT, hi₁⟩ := h1
      obtain ⟨_, hi₂⟩ := h2
      exact hne (congrArg fibre (hi₁.symm.trans hi₂))
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h2s
      rw [Function.onFun, id, id, Finset.disjoint_singleton_right]
      exact fun hmem => (Finset.mem_sdiff.mp hx).2 (hbig_sub C₁ h1b hmem)
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1s
      rw [Function.onFun, id, id, Finset.disjoint_singleton_left]
      exact fun hmem => (Finset.mem_sdiff.mp hx).2 (hbig_sub C₂ h2b hmem)
    · obtain ⟨x₁, -, rfl⟩ := Finset.mem_image.mp h1s
      obtain ⟨x₂, -, rfl⟩ := Finset.mem_image.mp h2s
      rw [Function.onFun, id, id, Finset.disjoint_singleton]
      exact fun h => hne (congrArg (fun x => ({x} : Finset α)) h)
  · intro x
    by_cases hx : x ∈ T
    · refine ⟨fibre (g ⟨x, hx⟩), Finset.mem_union_left _ ?_, ?_⟩
      · refine Finset.mem_erase.mpr ⟨?_, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
        exact Finset.ne_empty_iff_nonempty.mpr
          ⟨x, Finset.mem_filter.mpr ⟨hx, hx, rfl⟩⟩
      · exact Finset.mem_filter.mpr ⟨hx, hx, rfl⟩
    · exact ⟨{x}, Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩)),
        Finset.mem_singleton_self x⟩
  · rw [Finset.sum_union hdisj_bs]
    have hbig_le : ∑ C ∈ big, min C.card k ≤ m * k := by
      calc ∑ C ∈ big, min C.card k
          ≤ ∑ _C ∈ big, k := Finset.sum_le_sum fun _ _ => Nat.min_le_right _ _
        _ = big.card * k := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ m * k := Nat.mul_le_mul_right k <|
            (Finset.card_erase_le.trans Finset.card_image_le).trans (by simp)
    have hsing_eq : ∑ C ∈ sing, min C.card k = (Finset.univ \ T).card := by
      rw [Finset.sum_image (fun x _ y _ h => Finset.singleton_injective h)]
      have h1 : ∀ x ∈ Finset.univ \ T, min ({x} : Finset α).card k = 1 := fun x _ => by
        rw [Finset.card_singleton, Nat.min_eq_left hk]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
    omega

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

/-- Pointwise complementary-slackness bound on a unit-capacity element arc `(u, v)` of cost `-1`:
its reduced-cost contribution is `≤ 0` when `π v < π u`, and `≤ -1` otherwise. -/
private theorem element_arc_reducedCost_le {V : Type*} [Fintype V] {M : CostNetwork V ℤ}
    {f : M.Flow} {π : V → ℤ} (hcs : M.CompSlackness f π) {u v : V}
    (hcap : M.cap u v = 1) (hcost : M.cost u v = -1) :
    (f u v : ℤ) * (-1 + π u - π v) ≤ if π v < π u then 0 else -1 := by
  by_cases hlt : π v < π u
  · simp only [hlt, ↓reduceIte]
    rcases Nat.eq_zero_or_pos (f u v) with h0 | hpos
    · simp [h0]
    · have h2 := hcs.2 u v hpos
      rw [hcost] at h2
      have : -1 + π u - π v = 0 := by omega
      rw [this, mul_zero]
  · simp only [hlt, ↓reduceIte]
    have hf1 : f u v = 1 := by
      have hle : f u v ≤ 1 := hcap ▸ f.le_cap u v
      by_contra hne
      have h1 := hcs.1 u v (by omega)
      rw [hcost] at h1
      omega
    rw [hf1]
    omega

/-- The singleton partition of a finite type `α` satisfies any predicate holding on singletons. -/
private theorem singleton_partition_spec [Fintype α] [DecidableEq α]
    {P : Set α → Prop} (hPsing : ∀ x : α, P {x}) :
    let parts : Finset (Finset α) := Finset.univ.image fun x : α => ({x} : Finset α)
    (∀ C ∈ parts, P (C : Set α)) ∧ (∀ C ∈ parts, C.Nonempty) ∧
      (parts : Set (Finset α)).PairwiseDisjoint id ∧ (∀ x : α, ∃ C ∈ parts, x ∈ C) := by
  refine ⟨fun C hC => ?_, fun C hC => ?_, fun C₁ h₁ C₂ h₂ hne => ?_, fun x => ?_⟩
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hC
    simpa using hPsing x
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hC
    exact Finset.singleton_nonempty x
  · obtain ⟨x₁, -, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨x₂, -, rfl⟩ := Finset.mem_image.mp h₂
    rw [Function.onFun, id, id, Finset.disjoint_singleton]
    exact fun h => hne (congrArg (fun x => ({x} : Finset α)) h)
  · exact ⟨{x}, Finset.mem_image_of_mem _ (Finset.mem_univ x), Finset.mem_singleton_self x⟩

/-- Counting complement elements via a `{0, -1}` indicator sum. -/
private theorem sum_ite_mem_zero_neg_one [Fintype α] [DecidableEq α] (S : Finset α) :
    (∑ x : α, if x ∈ S then (0 : ℤ) else -1) = -((Finset.univ \ S).card : ℤ) := by
  have hsum : (∑ x : α, if x ∈ S then (0 : ℤ) else -1) =
      -(∑ x : α, if x ∈ S then (0 : ℤ) else 1) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
  rw [hsum, neg_inj]
  have hcnt : (∑ x : α, if x ∈ S then (0 : ℤ) else 1) =
      ((Finset.univ \ S).card : ℤ) := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have h1 : (∑ x : α, ((if x ∈ S then (0 : ℤ) else 1) + (if x ∈ S then 1 else 0))) =
        (Fintype.card α : ℤ) := by
      have : ∀ x : α, (if x ∈ S then (0 : ℤ) else 1) + (if x ∈ S then 1 else 0) = 1 :=
        fun x => by split_ifs <;> simp
      simp [this]
    rw [Finset.sum_add_distrib, Finset.sum_boole] at h1
    have h2 : (Finset.univ.filter fun x : α => x ∈ S) = S := by ext; simp
    rw [h2] at h1
    have hSle : S.card ≤ Fintype.card α := Finset.card_le_univ S
    omega
  exact hcnt

end FlowHelpers

/-! ### Greene–Kleitman theorem (`k`-antichain families vs chain partitions) -/

section GreeneKleitman

/-- Circulation network for the Greene–Kleitman theorem (`k`-antichain families): vertices are
`none` (hub), `some (.inl x)` (`x⁻`), and `some (.inr x)` (`x⁺`). Sending a chain through `x`
pays `k` upon leaving `none` and `-1` on `(x⁻, x⁺)`. -/
private def gkCircNetwork [PartialOrder α] [DecidableEq α] [DecidableLT α] (k : ℕ) :
    CostNetwork (Option (α ⊕ α)) ℤ where
  cap
    | none, some (.inl _) => 2
    | some (.inr _), none => 2
    | some (.inl x), some (.inr y) => if x = y then 1 else 0
    | some (.inr x), some (.inl y) => if x < y then 2 else 0
    | _, _ => 0
  cost
    | none, some (.inl _) => (k : ℤ)
    | some (.inl x), some (.inr y) => if x = y then -1 else 0
    | _, _ => 0
  balance _ := 0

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
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨h1, h2, h3, h4⟩ := singleton_partition_spec (α := α)
      (P := IsChain (· ≤ ·)) fun _ => Set.subsingleton_singleton.isChain
    exact ⟨∅, _, fun C hC _ => by simp [Finset.subset_empty.mp hC], ⟨h1, h2, h3, h4⟩, by simp⟩
  let M := gkCircNetwork (α := α) k
  obtain ⟨f, π, -, hcs⟩ := CostNetwork.exists_isMinCost_of_feasible
    ⟨CostNetwork.Flow.zero M fun _ => rfl⟩
  have hzero_cap : ∀ u v, M.cap u v = 0 → f u v = 0 := fun u v h =>
    Nat.le_zero.mp (h ▸ f.le_cap u v)
  have hfV : ∀ x : α, f (some (.inl x)) (some (.inr x)) ≤ 1 := fun x => by
    simpa [M, gkCircNetwork] using f.le_cap (some (.inl x)) (some (.inr x))
  have hEdge_lt : ∀ x y : α, 0 < f (some (.inr x)) (some (.inl y)) → x < y := fun x y hpos => by
    by_contra hlt
    have h0 := hzero_cap (some (.inr x)) (some (.inl y)) (by simp [M, gkCircNetwork, hlt])
    omega
  have hIn : ∀ y : α, f none (some (.inl y)) +
      ∑ x : α, f (some (.inr x)) (some (.inl y)) = f (some (.inl y)) (some (.inr y)) := fun y => by
    have hb := f.balance_eq (some (.inl y))
    simp only [M, gkCircNetwork, Fintype.sum_option, Fintype.sum_sum_type] at hb
    have hout0 : f (some (.inl y)) none = 0 := hzero_cap _ _ rfl
    have houtL : ∑ x : α, (f (some (.inl y)) (some (.inl x)) : ℤ) = 0 :=
      Finset.sum_eq_zero fun x _ => by rw [hzero_cap _ _ rfl]; rfl
    have houtR : ∑ x : α, (f (some (.inl y)) (some (.inr x)) : ℤ) =
        (f (some (.inl y)) (some (.inr y)) : ℤ) :=
      Finset.sum_eq_single y (fun x _ hne => by
        rw [hzero_cap _ _ (by simp [M, gkCircNetwork, hne.symm])]; rfl) (by simp)
    have hinL : ∑ x : α, (f (some (.inl x)) (some (.inl y)) : ℤ) = 0 :=
      Finset.sum_eq_zero fun x _ => by rw [hzero_cap _ _ rfl]; rfl
    rw [hout0, houtL, houtR, hinL] at hb
    have : ((f none (some (.inl y)) + ∑ x : α, f (some (.inr x)) (some (.inl y)) : ℕ) : ℤ) =
        (f (some (.inl y)) (some (.inr y)) : ℤ) := by
      push_cast; omega
    exact Int.ofNat.inj this
  have hOut : ∀ x : α, f (some (.inr x)) none +
      ∑ y : α, f (some (.inr x)) (some (.inl y)) = f (some (.inl x)) (some (.inr x)) := fun x => by
    have hb := f.balance_eq (some (.inr x))
    simp only [M, gkCircNetwork, Fintype.sum_option, Fintype.sum_sum_type] at hb
    have houtR : ∑ y : α, (f (some (.inr x)) (some (.inr y)) : ℤ) = 0 :=
      Finset.sum_eq_zero fun y _ => by rw [hzero_cap _ _ rfl]; rfl
    have hin0 : f none (some (.inr x)) = 0 := hzero_cap _ _ rfl
    have hinR : ∑ y : α, (f (some (.inr y)) (some (.inr x)) : ℤ) = 0 :=
      Finset.sum_eq_zero fun y _ => by rw [hzero_cap _ _ rfl]; rfl
    have hinL : ∑ y : α, (f (some (.inl y)) (some (.inr x)) : ℤ) =
        (f (some (.inl x)) (some (.inr x)) : ℤ) :=
      Finset.sum_eq_single x (fun y _ hne => by
        rw [hzero_cap _ _ (by simp [M, gkCircNetwork, hne])]; rfl) (by simp)
    rw [houtR, hin0, hinR, hinL] at hb
    have : ((f (some (.inr x)) none + ∑ y : α, f (some (.inr x)) (some (.inl y)) : ℕ) : ℤ) =
        (f (some (.inl x)) (some (.inr x)) : ℤ) := by
      push_cast; omega
    exact Int.ofNat.inj this
  -- Strictly unsaturated arcs: every arc except `(x⁻, x⁺)` has `f u v ≤ 1 < 2 = cap u v`.
  have hlt_root_in : ∀ x : α, f none (some (.inl x)) < M.cap none (some (.inl x)) := fun x => by
    have := hIn x; have := hfV x; change f none (some (.inl x)) < 2; omega
  have hlt_out_root : ∀ x : α, f (some (.inr x)) none < M.cap (some (.inr x)) none := fun x => by
    have := hOut x; have := hfV x; change f (some (.inr x)) none < 2; omega
  have hlt_edge : ∀ x y : α, x < y →
      f (some (.inr x)) (some (.inl y)) < M.cap (some (.inr x)) (some (.inl y)) := fun x y hxy => by
    have hle : f (some (.inr x)) (some (.inl y)) ≤ ∑ z : α, f (some (.inr x)) (some (.inl z)) :=
      Finset.single_le_sum (f := fun z => f (some (.inr x)) (some (.inl z)))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)
    have := hOut x; have := hfV x
    simp only [M, gkCircNetwork, hxy, ↓reduceIte]
    omega
  -- Potential bounds from complementary slackness on unsaturated arcs.
  have hπ_in_le : ∀ x : α, π (some (.inl x)) ≤ π none + (k : ℤ) := fun x => by
    have h := hcs.1 none (some (.inl x)) (hlt_root_in x)
    simp only [M, gkCircNetwork] at h; omega
  have hπ_out_ge : ∀ x : α, π none ≤ π (some (.inr x)) := fun x => by
    have h := hcs.1 (some (.inr x)) none (hlt_out_root x)
    simp only [M, gkCircNetwork] at h; omega
  have hπ_edge : ∀ x y : α, x < y → π (some (.inl y)) ≤ π (some (.inr x)) := fun x y hxy => by
    have h := hcs.1 (some (.inr x)) (some (.inl y)) (hlt_edge x y hxy)
    simp only [M, gkCircNetwork] at h; omega
  -- Construct the `k`-antichain family `S = {x | π x⁺ < π x⁻}`.
  let S : Finset α := Finset.univ.filter fun x : α => π (some (.inr x)) < π (some (.inl x))
  have hS : IsKAntichainFamily k S := by
    rw [isKAntichainFamily_iff_exists_antichain_coloring]
    obtain ⟨g, hg⟩ := exists_antichain_coloring_of_strictAnti (T := S)
      (p := fun x => π (some (.inl x))) (lo := π none) (hi := π none + (k : ℤ))
      (fun x hx => lt_of_le_of_lt (hπ_out_ge x) (Finset.mem_filter.mp hx).2)
      (fun x _ => hπ_in_le x)
      (fun x hx y _ hxy => lt_of_le_of_lt (hπ_edge x y hxy) (Finset.mem_filter.mp hx).2)
    have hk' : (π none + (k : ℤ) - π none).toNat = k := by omega
    exact ⟨fun x => finCongr hk' (g x), fun i a ha b hb =>
      hg (g b) (by simpa using congrArg (finCongr hk').symm (ha.trans hb.symm)) rfl⟩
  -- Construct the chain partition `𝒞` from `f` on `T = {x | f x⁻ x⁺ = 1}` + singletons on `α \ T`.
  let T : Finset α := Finset.univ.filter fun x : α => f (some (.inl x)) (some (.inr x)) = 1
  obtain ⟨gT, hgT⟩ := exists_chain_coloring_of_splitFlow hfV hEdge_lt hIn hOut
  obtain ⟨𝒞, h𝒞ch, h𝒞ne, h𝒞disj, h𝒞cov, h𝒞norm⟩ := exists_partition_of_subset_coloring
    (P := IsChain (· ≤ ·)) (fun x => Set.subsingleton_singleton.isChain) T hk gT
    (fun i _ ⟨a, ha, hae⟩ _ ⟨b, hb, hbe⟩ hab => by
      subst hae; subst hbe
      exact hgT i ha hb (fun h => hab (congrArg Subtype.val h)))
  have h𝒞 : IsChainPartition 𝒞 := ⟨h𝒞ch, h𝒞ne, h𝒞disj, h𝒞cov⟩
  -- Compare `totalCost f` with both `|S| - |α|` (via `π`) and `k * m - |T|` (directly).
  have hcost_eq : f.totalCost =
      (k : ℤ) * (∑ x : α, (f none (some (.inl x)) : ℤ)) - (T.card : ℤ) := by
    have hTsum : (∑ x : α, (f (some (.inl x)) (some (.inr x)) : ℤ)) = (T.card : ℤ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have := hfV x
      split_ifs <;> omega
    have htc : f.totalCost = ∑ u, ∑ v, (f u v : ℤ) * M.cost u v := rfl
    rw [htc]
    simp only [M, gkCircNetwork, Fintype.sum_option, Fintype.sum_sum_type, mul_zero,
      Finset.sum_const_zero, add_zero, zero_add]
    have hdiag : ∀ x : α, (∑ y : α, (f (some (.inl x)) (some (.inr y)) : ℤ) *
        (if x = y then (-1 : ℤ) else 0)) = -(f (some (.inl x)) (some (.inr x)) : ℤ) := fun x => by
      rw [Finset.sum_eq_single x (fun y _ hne => by simp [hne.symm]) (by simp)]
      simp
    simp_rw [hdiag, Finset.sum_neg_distrib, hTsum, ← Finset.sum_mul]
    ring
  have hdual_le : f.totalCost ≤ -((Finset.univ \ S).card : ℤ) := by
    have htel : f.totalCost = ∑ u, ∑ v, (f u v : ℤ) * (M.cost u v + π u - π v) := by
      have hbal0 := sum_flow_mul_potential_diff f π
      simp only [M, gkCircNetwork, zero_mul, Finset.sum_const_zero] at hbal0
      have hsplit : ∀ u v, (f u v : ℤ) * (M.cost u v + π u - π v) =
          (f u v : ℤ) * M.cost u v + (f u v : ℤ) * (π u - π v) := fun _ _ => by ring
      simp_rw [hsplit, Finset.sum_add_distrib, hbal0, add_zero]
      rfl
    rw [htel]
    have hterm : ∀ u v, (f u v : ℤ) * (M.cost u v + π u - π v) =
        match u, v with
        | some (.inl x), some (.inr y) =>
          if x = y then (f (some (.inl x)) (some (.inr x)) : ℤ) *
            (-1 + π (some (.inl x)) - π (some (.inr x))) else 0
        | _, _ => 0 := fun u v => by
      cases u with
      | none =>
        cases v with
        | none => simp [hzero_cap none none rfl]
        | some v =>
          cases v with
          | inl x => exact mul_reducedCost_eq_zero_of_lt_cap hcs (hlt_root_in x)
          | inr x => simp [hzero_cap none (some (.inr x)) rfl]
      | some u =>
        cases u with
        | inl x =>
          cases v with
          | none => simp [hzero_cap (some (.inl x)) none rfl]
          | some v =>
            cases v with
            | inl y => simp [hzero_cap (some (.inl x)) (some (.inl y)) rfl]
            | inr y =>
              by_cases hxy : x = y
              · subst hxy; simp [M, gkCircNetwork]
              · have h0 := hzero_cap (some (.inl x)) (some (.inr y))
                  (by simp [M, gkCircNetwork, hxy])
                simp only [hxy, ↓reduceIte, h0, Nat.cast_zero, zero_mul]
        | inr x =>
          cases v with
          | none => exact mul_reducedCost_eq_zero_of_lt_cap hcs (hlt_out_root x)
          | some v =>
            cases v with
            | inl y =>
              by_cases hlt : x < y
              · exact mul_reducedCost_eq_zero_of_lt_cap hcs (hlt_edge x y hlt)
              · have h0 := hzero_cap (some (.inr x)) (some (.inl y))
                  (by simp [M, gkCircNetwork, hlt])
                simp only [h0, Nat.cast_zero, zero_mul]
            | inr y => simp [hzero_cap (some (.inr x)) (some (.inr y)) rfl]
    simp_rw [hterm]
    simp only [Fintype.sum_option, Fintype.sum_sum_type, Finset.sum_const_zero, add_zero, zero_add]
    have hdiag : ∀ x : α, (∑ y : α, if x = y then (f (some (.inl x)) (some (.inr x)) : ℤ) *
        (-1 + π (some (.inl x)) - π (some (.inr x))) else 0) =
        (f (some (.inl x)) (some (.inr x)) : ℤ) *
          (-1 + π (some (.inl x)) - π (some (.inr x))) := fun x => by
      rw [Finset.sum_eq_single x (fun y _ hne => by simp [hne.symm]) (by simp)]
      simp
    simp_rw [hdiag]
    have hpt : ∀ x : α, (f (some (.inl x)) (some (.inr x)) : ℤ) *
        (-1 + π (some (.inl x)) - π (some (.inr x))) ≤ if x ∈ S then 0 else -1 := fun x => by
      have h := element_arc_reducedCost_le hcs (u := some (.inl x)) (v := some (.inr x))
        (by simp [M, gkCircNetwork]) (by simp [M, gkCircNetwork])
      simpa [S] using h
    exact (Finset.sum_le_sum fun x _ => hpt x).trans (sum_ite_mem_zero_neg_one S).le
  have hS_le : S.card ≤ ∑ C ∈ 𝒞, min C.card k :=
    hS.card_le_sum_min h𝒞.isChain fun x _ => h𝒞.cover x
  have hTle : T.card ≤ Fintype.card α := Finset.card_le_univ T
  have hSle : S.card ≤ Fintype.card α := Finset.card_le_univ S
  have hSdiff : (Finset.univ \ S).card = Fintype.card α - S.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hTdiff : (Finset.univ \ T).card = Fintype.card α - T.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hsum_eq : ∑ C ∈ 𝒞, min C.card k ≤ S.card := by
    have hnormZ : ((∑ C ∈ 𝒞, min C.card k : ℕ) : ℤ) ≤
        (k : ℤ) * (∑ x : α, (f none (some (.inl x)) : ℤ)) + ((Finset.univ \ T).card : ℤ) := by
      have : ∑ C ∈ 𝒞, min C.card k ≤ (∑ x : α, f none (some (.inl x))) * k +
          (Finset.univ \ T).card := h𝒞norm
      have hcast : ((∑ C ∈ 𝒞, min C.card k : ℕ) : ℤ) ≤
          ((∑ x : α, f none (some (.inl x)) : ℕ) : ℤ) * (k : ℤ) + ((Finset.univ \ T).card : ℤ) := by
        exact_mod_cast this
      rw [mul_comm, Nat.cast_sum] at hcast
      simpa only [Nat.cast_sum] using hcast
    omega
  exact ⟨S, 𝒞, hS, h𝒞, le_antisymm hS_le hsum_eq⟩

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

end GreeneKleitman

/-! ### Greene's theorem (`k`-chain families vs antichain partitions) -/

section GreeneDual

/-- Split-poset min-cost flow network for Greene's theorem (`k`-chain families): vertices are
`.inl false` (source, balance `k`), `.inl true` (sink, balance `-k`), `.inr (.inl x)` (`x⁻`), and
`.inr (.inr x)` (`x⁺`). The bypass arc `(src, snk)` has capacity `k + 1` and cost `0`; each
element arc `(x⁻, x⁺)` has capacity `1` and cost `-1`. -/
private def gkSplitNetwork [PartialOrder α] [DecidableEq α] [DecidableLT α] (k : ℕ) :
    CostNetwork (Bool ⊕ (α ⊕ α)) ℤ where
  cap
    | .inl false, .inl true => k + 1
    | .inl false, .inr (.inl _) => 2
    | .inr (.inr _), .inl true => 2
    | .inr (.inl x), .inr (.inr y) => if x = y then 1 else 0
    | .inr (.inr x), .inr (.inl y) => if x < y then 2 else 0
    | _, _ => 0
  cost
    | .inr (.inl x), .inr (.inr y) => if x = y then -1 else 0
    | _, _ => 0
  balance
    | .inl false => (k : ℤ)
    | .inl true => -(k : ℤ)
    | .inr _ => 0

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
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨h1, h2, h3, h4⟩ := singleton_partition_spec (α := α)
      (P := IsAntichain (· ≤ ·)) fun _ => Set.subsingleton_singleton.isAntichain _
    exact ⟨∅, _, fun A hA _ => by simp [Finset.subset_empty.mp hA], ⟨h1, h2, h3, h4⟩, by simp⟩
  let M := gkSplitNetwork (α := α) k
  let f₀ : M.Flow :=
    { toFun := fun u v => match u, v with | .inl false, .inl true => k | _, _ => 0
      le_cap := fun u v => by
        cases u with
        | inl b => cases b <;> cases v with
          | inl b' => cases b' <;> simp [M, gkSplitNetwork]
          | inr _ => simp [M, gkSplitNetwork]
        | inr _ => simp [M, gkSplitNetwork]
      balance_eq := fun v => by
        cases v with
        | inl b => cases b <;> simp [M, gkSplitNetwork, Fintype.sum_sum_type]
        | inr w => cases w <;> simp [M, gkSplitNetwork] }
  obtain ⟨f, π, -, hcs⟩ := CostNetwork.exists_isMinCost_of_feasible ⟨f₀⟩
  have hzero_cap : ∀ u v, M.cap u v = 0 → f u v = 0 := fun u v h =>
    Nat.le_zero.mp (h ▸ f.le_cap u v)
  have hfV : ∀ x : α, f (.inr (.inl x)) (.inr (.inr x)) ≤ 1 := fun x => by
    simpa [M, gkSplitNetwork] using f.le_cap (.inr (.inl x)) (.inr (.inr x))
  have hEdge_lt : ∀ x y : α, 0 < f (.inr (.inr x)) (.inr (.inl y)) → x < y := fun x y hpos => by
    by_contra hlt
    have h0 := hzero_cap (.inr (.inr x)) (.inr (.inl y)) (by simp [M, gkSplitNetwork, hlt])
    omega
  have hSrc : f (.inl false) (.inl true) + ∑ x : α, f (.inl false) (.inr (.inl x)) = k := by
    have hb := f.balance_eq (.inl false)
    simp only [M, gkSplitNetwork, Fintype.sum_sum_type, Fintype.sum_bool] at hb
    have h00 : f (.inl false) (.inl false) = 0 := hzero_cap _ _ rfl
    have h10 : f (.inl true) (.inl false) = 0 := hzero_cap _ _ rfl
    have h0R : ∑ x : α, (f (.inl false) (.inr (.inr x)) : ℤ) = 0 :=
      Finset.sum_eq_zero fun x _ => by rw [hzero_cap _ _ rfl]; rfl
    have hL0 : ∑ x : α, (f (.inr (.inl x)) (.inl false) : ℤ) = 0 :=
      Finset.sum_eq_zero fun x _ => by rw [hzero_cap _ _ rfl]; rfl
    have hR0 : ∑ x : α, (f (.inr (.inr x)) (.inl false) : ℤ) = 0 :=
      Finset.sum_eq_zero fun x _ => by rw [hzero_cap _ _ rfl]; rfl
    rw [h00, h10, h0R, hL0, hR0] at hb
    have : ((f (.inl false) (.inl true) + ∑ x : α, f (.inl false) (.inr (.inl x)) : ℕ) : ℤ) =
        (k : ℤ) := by
      push_cast; omega
    exact Int.ofNat.inj this
  have hIn : ∀ y : α, f (.inl false) (.inr (.inl y)) +
      ∑ x : α, f (.inr (.inr x)) (.inr (.inl y)) = f (.inr (.inl y)) (.inr (.inr y)) := fun y => by
    have hb := f.balance_eq (.inr (.inl y))
    simp only [M, gkSplitNetwork, Fintype.sum_sum_type, Fintype.sum_bool] at hb
    have hout0 : f (.inr (.inl y)) (.inl false) = 0 := hzero_cap _ _ rfl
    have hout1 : f (.inr (.inl y)) (.inl true) = 0 := hzero_cap _ _ rfl
    have houtL : ∑ x : α, (f (.inr (.inl y)) (.inr (.inl x)) : ℤ) = 0 :=
      Finset.sum_eq_zero fun x _ => by rw [hzero_cap _ _ rfl]; rfl
    have houtR : ∑ x : α, (f (.inr (.inl y)) (.inr (.inr x)) : ℤ) =
        (f (.inr (.inl y)) (.inr (.inr y)) : ℤ) :=
      Finset.sum_eq_single y (fun x _ hne => by
        rw [hzero_cap _ _ (by simp [M, gkSplitNetwork, hne.symm])]; rfl) (by simp)
    have hin1 : f (.inl true) (.inr (.inl y)) = 0 := hzero_cap _ _ rfl
    have hinL : ∑ x : α, (f (.inr (.inl x)) (.inr (.inl y)) : ℤ) = 0 :=
      Finset.sum_eq_zero fun x _ => by rw [hzero_cap _ _ rfl]; rfl
    rw [hout0, hout1, houtL, houtR, hin1, hinL] at hb
    have : ((f (.inl false) (.inr (.inl y)) +
        ∑ x : α, f (.inr (.inr x)) (.inr (.inl y)) : ℕ) : ℤ) =
        (f (.inr (.inl y)) (.inr (.inr y)) : ℤ) := by
      push_cast; omega
    exact Int.ofNat.inj this
  have hOut : ∀ x : α, f (.inr (.inr x)) (.inl true) +
      ∑ y : α, f (.inr (.inr x)) (.inr (.inl y)) = f (.inr (.inl x)) (.inr (.inr x)) := fun x => by
    have hb := f.balance_eq (.inr (.inr x))
    simp only [M, gkSplitNetwork, Fintype.sum_sum_type, Fintype.sum_bool] at hb
    have hout0 : f (.inr (.inr x)) (.inl false) = 0 := hzero_cap _ _ rfl
    have houtR : ∑ y : α, (f (.inr (.inr x)) (.inr (.inr y)) : ℤ) = 0 :=
      Finset.sum_eq_zero fun y _ => by rw [hzero_cap _ _ rfl]; rfl
    have hin0 : f (.inl false) (.inr (.inr x)) = 0 := hzero_cap _ _ rfl
    have hin1 : f (.inl true) (.inr (.inr x)) = 0 := hzero_cap _ _ rfl
    have hinR : ∑ y : α, (f (.inr (.inr y)) (.inr (.inr x)) : ℤ) = 0 :=
      Finset.sum_eq_zero fun y _ => by rw [hzero_cap _ _ rfl]; rfl
    have hinL : ∑ y : α, (f (.inr (.inl y)) (.inr (.inr x)) : ℤ) =
        (f (.inr (.inl x)) (.inr (.inr x)) : ℤ) :=
      Finset.sum_eq_single x (fun y _ hne => by
        rw [hzero_cap _ _ (by simp [M, gkSplitNetwork, hne])]; rfl) (by simp)
    rw [hout0, houtR, hin0, hin1, hinR, hinL] at hb
    have : ((f (.inr (.inr x)) (.inl true) +
        ∑ y : α, f (.inr (.inr x)) (.inr (.inl y)) : ℕ) : ℤ) =
        (f (.inr (.inl x)) (.inr (.inr x)) : ℤ) := by
      push_cast; omega
    exact Int.ofNat.inj this
  -- Strictly unsaturated arcs: every arc except `(x⁻, x⁺)`.
  have hlt_bypass : f (.inl false) (.inl true) < M.cap (.inl false) (.inl true) := by
    change f (.inl false) (.inl true) < k + 1; omega
  have hlt_src_in : ∀ x : α, f (.inl false) (.inr (.inl x)) < M.cap (.inl false) (.inr (.inl x)) :=
    fun x => by have := hIn x; have := hfV x; change f (.inl false) (.inr (.inl x)) < 2; omega
  have hlt_out_snk : ∀ x : α, f (.inr (.inr x)) (.inl true) < M.cap (.inr (.inr x)) (.inl true) :=
    fun x => by have := hOut x; have := hfV x; change f (.inr (.inr x)) (.inl true) < 2; omega
  have hlt_edge : ∀ x y : α, x < y →
      f (.inr (.inr x)) (.inr (.inl y)) < M.cap (.inr (.inr x)) (.inr (.inl y)) := fun x y hxy => by
    have hle : f (.inr (.inr x)) (.inr (.inl y)) ≤
        ∑ z : α, f (.inr (.inr x)) (.inr (.inl z)) :=
      Finset.single_le_sum (f := fun z => f (.inr (.inr x)) (.inr (.inl z)))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)
    have := hOut x; have := hfV x
    simp only [M, gkSplitNetwork, hxy, ↓reduceIte]
    omega
  -- Potential bounds from complementary slackness on unsaturated arcs.
  have hπ_st : π (.inl true) ≤ π (.inl false) := by
    have h := hcs.1 (.inl false) (.inl true) hlt_bypass
    simp only [M, gkSplitNetwork] at h; omega
  have hπ_in_le : ∀ x : α, π (.inr (.inl x)) ≤ π (.inl false) := fun x => by
    have h := hcs.1 (.inl false) (.inr (.inl x)) (hlt_src_in x)
    simp only [M, gkSplitNetwork] at h; omega
  have hπ_out_ge : ∀ x : α, π (.inl true) ≤ π (.inr (.inr x)) := fun x => by
    have h := hcs.1 (.inr (.inr x)) (.inl true) (hlt_out_snk x)
    simp only [M, gkSplitNetwork] at h; omega
  have hπ_edge : ∀ x y : α, x < y → π (.inr (.inl y)) ≤ π (.inr (.inr x)) := fun x y hxy => by
    have h := hcs.1 (.inr (.inr x)) (.inr (.inl y)) (hlt_edge x y hxy)
    simp only [M, gkSplitNetwork] at h; omega
  -- Construct the `k`-chain family `S = {x | f x⁻ x⁺ = 1}` via split-flow chain colouring.
  let S : Finset α := Finset.univ.filter fun x : α => f (.inr (.inl x)) (.inr (.inr x)) = 1
  have hS : IsKChainFamily k S := by
    rw [isKChainFamily_iff_exists_chain_coloring]
    obtain ⟨g, hg⟩ := exists_chain_coloring_of_splitFlow hfV hEdge_lt hIn hOut
    have hm : ∑ x : α, f (.inl false) (.inr (.inl x)) ≤ k := by omega
    exact ⟨fun x => Fin.castLE hm (g x), fun i a ha b hb =>
      hg (g b) (Fin.castLE_injective _ (ha.trans hb.symm)) rfl⟩
  -- Construct the antichain partition `𝒜` on `T = {x | π x⁺ < π x⁻}` + singletons on `B = α \ T`.
  let T : Finset α := Finset.univ.filter fun x : α => π (.inr (.inr x)) < π (.inr (.inl x))
  obtain ⟨gT, hgT⟩ := exists_antichain_coloring_of_strictAnti (T := T)
    (p := fun x => π (.inr (.inl x))) (lo := π (.inl true)) (hi := π (.inl false))
    (fun x hx => lt_of_le_of_lt (hπ_out_ge x) (Finset.mem_filter.mp hx).2)
    (fun x _ => hπ_in_le x)
    (fun x hx y _ hxy => lt_of_le_of_lt (hπ_edge x y hxy) (Finset.mem_filter.mp hx).2)
  obtain ⟨𝒜, h𝒜anti, h𝒜ne, h𝒜disj, h𝒜cov, h𝒜norm⟩ := exists_partition_of_subset_coloring
    (P := IsAntichain (· ≤ ·)) (fun x => Set.subsingleton_singleton.isAntichain _) T hk gT
    (fun i _ ⟨a, ha, hae⟩ _ ⟨b, hb, hbe⟩ hab => by
      subst hae; subst hbe
      exact hgT i ha hb (fun h => hab (congrArg Subtype.val h)))
  have h𝒜 : IsAntichainPartition 𝒜 := ⟨h𝒜anti, h𝒜ne, h𝒜disj, h𝒜cov⟩
  -- Strong duality bound from `sum_flow_mul_potential_diff`.
  have hcost_eq : f.totalCost = -(S.card : ℤ) := by
    have hSsum : (∑ x : α, (f (.inr (.inl x)) (.inr (.inr x)) : ℤ)) = (S.card : ℤ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have := hfV x
      split_ifs <;> omega
    have htc : f.totalCost = ∑ u, ∑ v, (f u v : ℤ) * M.cost u v := rfl
    rw [htc]
    simp only [M, gkSplitNetwork, Fintype.sum_sum_type, mul_zero,
      Finset.sum_const_zero, add_zero, zero_add]
    have hdiag : ∀ x : α, (∑ y : α, (f (.inr (.inl x)) (.inr (.inr y)) : ℤ) *
        (if x = y then (-1 : ℤ) else 0)) = -(f (.inr (.inl x)) (.inr (.inr x)) : ℤ) := fun x => by
      rw [Finset.sum_eq_single x (fun y _ hne => by simp [hne.symm]) (by simp)]
      simp
    simp_rw [hdiag, Finset.sum_neg_distrib, hSsum]
  have hdual_le : -(S.card : ℤ) + (k : ℤ) * (π (.inl false) - π (.inl true)) ≤
      -((Finset.univ \ T).card : ℤ) := by
    have htel : -(S.card : ℤ) + (k : ℤ) * (π (.inl false) - π (.inl true)) =
        ∑ u, ∑ v, (f u v : ℤ) * (M.cost u v + π u - π v) := by
      have hbal : (∑ u, M.balance u * π u) =
          -(k : ℤ) * π (.inl true) + (k : ℤ) * π (.inl false) := by
        simp [M, gkSplitNetwork, Fintype.sum_sum_type]
      have hsplit : ∀ u v, (f u v : ℤ) * (M.cost u v + π u - π v) =
          (f u v : ℤ) * M.cost u v + (f u v : ℤ) * (π u - π v) := fun _ _ => by ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      rw [sum_flow_mul_potential_diff f π, hbal]
      change -(S.card : ℤ) + (k : ℤ) * (π (.inl false) - π (.inl true)) =
        f.totalCost + (-(k : ℤ) * π (.inl true) + (k : ℤ) * π (.inl false))
      rw [hcost_eq]
      ring
    rw [htel]
    have hterm : ∀ u v, (f u v : ℤ) * (M.cost u v + π u - π v) =
        match u, v with
        | .inr (.inl x), .inr (.inr y) =>
          if x = y then (f (.inr (.inl x)) (.inr (.inr x)) : ℤ) *
            (-1 + π (.inr (.inl x)) - π (.inr (.inr x))) else 0
        | _, _ => 0 := fun u v => by
      cases u with
      | inl b =>
        cases b with
        | false =>
          cases v with
          | inl b' =>
            cases b' with
            | false => simp [hzero_cap (.inl false) (.inl false) rfl]
            | true => exact mul_reducedCost_eq_zero_of_lt_cap hcs hlt_bypass
          | inr w =>
            cases w with
            | inl x => exact mul_reducedCost_eq_zero_of_lt_cap hcs (hlt_src_in x)
            | inr x => simp [hzero_cap (.inl false) (.inr (.inr x)) rfl]
        | true =>
          cases v with
          | inl b' => cases b' <;> simp [hzero_cap (.inl true) _ rfl]
          | inr w => cases w <;> simp [hzero_cap (.inl true) _ rfl]
      | inr w =>
        cases w with
        | inl x =>
          cases v with
          | inl b' =>
            cases b' with
            | false => simp [hzero_cap (.inr (.inl x)) (.inl false) rfl]
            | true => simp [hzero_cap (.inr (.inl x)) (.inl true) rfl]
          | inr w' =>
            cases w' with
            | inl y => simp [hzero_cap (.inr (.inl x)) (.inr (.inl y)) rfl]
            | inr y =>
              by_cases hxy : x = y
              · subst hxy; simp [M, gkSplitNetwork]
              · have h0 := hzero_cap (.inr (.inl x)) (.inr (.inr y))
                  (by simp [M, gkSplitNetwork, hxy])
                simp only [hxy, ↓reduceIte, h0, Nat.cast_zero, zero_mul]
        | inr x =>
          cases v with
          | inl b' =>
            cases b' with
            | false => simp [hzero_cap (.inr (.inr x)) (.inl false) rfl]
            | true => exact mul_reducedCost_eq_zero_of_lt_cap hcs (hlt_out_snk x)
          | inr w' =>
            cases w' with
            | inl y =>
              by_cases hlt : x < y
              · exact mul_reducedCost_eq_zero_of_lt_cap hcs (hlt_edge x y hlt)
              · have h0 := hzero_cap (.inr (.inr x)) (.inr (.inl y))
                  (by simp [M, gkSplitNetwork, hlt])
                simp only [h0, Nat.cast_zero, zero_mul]
            | inr y => simp [hzero_cap (.inr (.inr x)) (.inr (.inr y)) rfl]
    simp_rw [hterm]
    simp only [Fintype.sum_sum_type, Finset.sum_const_zero, add_zero, zero_add]
    have hdiag : ∀ x : α, (∑ y : α, if x = y then (f (.inr (.inl x)) (.inr (.inr x)) : ℤ) *
        (-1 + π (.inr (.inl x)) - π (.inr (.inr x))) else 0) =
        (f (.inr (.inl x)) (.inr (.inr x)) : ℤ) *
          (-1 + π (.inr (.inl x)) - π (.inr (.inr x))) := fun x => by
      rw [Finset.sum_eq_single x (fun y _ hne => by simp [hne.symm]) (by simp)]
      simp
    simp_rw [hdiag]
    have hpt : ∀ x : α, (f (.inr (.inl x)) (.inr (.inr x)) : ℤ) *
        (-1 + π (.inr (.inl x)) - π (.inr (.inr x))) ≤ if x ∈ T then 0 else -1 := fun x => by
      have h := element_arc_reducedCost_le hcs (u := .inr (.inl x)) (v := .inr (.inr x))
        (by simp [M, gkSplitNetwork]) (by simp [M, gkSplitNetwork])
      simpa [T] using h
    exact (Finset.sum_le_sum fun x _ => hpt x).trans (sum_ite_mem_zero_neg_one T).le
  have hS_le : S.card ≤ ∑ A ∈ 𝒜, min A.card k :=
    hS.card_le_sum_min h𝒜.isAntichain fun x _ => h𝒜.cover x
  have hsum_le : ∑ A ∈ 𝒜, min A.card k ≤ S.card := by
    have hcast : ((∑ A ∈ 𝒜, min A.card k : ℕ) : ℤ) ≤
        (((π (.inl false) - π (.inl true)).toNat : ℕ) : ℤ) * (k : ℤ) +
          ((Finset.univ \ T).card : ℤ) := by
      exact_mod_cast h𝒜norm
    have htoNat : (((π (.inl false) - π (.inl true)).toNat : ℕ) : ℤ) =
        π (.inl false) - π (.inl true) := by omega
    rw [htoNat] at hcast
    have : ((∑ A ∈ 𝒜, min A.card k : ℕ) : ℤ) ≤ (S.card : ℤ) := by linarith
    exact_mod_cast this
  exact ⟨S, 𝒜, hS, h𝒜, le_antisymm hS_le hsum_le⟩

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

end GreeneDual

/-! ### Perfection of cocomparability graphs -/

section CocomparabilityPerfection

/-- **Perfection of cocomparability graphs** (from Dilworth's theorem [Dilworth1950];
[Schrijver2003], Chapter 65, locator not verified against primary source): the complement of the
comparability graph of any partial order `α` (the *incomparability* or *cocomparability* graph) is
perfect. Together with `SimpleGraph.isPerfect_comparabilityGraph`, both comparability graphs and
their complements are perfect. -/
theorem isPerfect_compl_comparabilityGraph [PartialOrder α] :
    (SimpleGraph.comparabilityGraph α)ᶜ.IsPerfect := by
  rw [SimpleGraph.isPerfect_iff_forall_colorable]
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
    simpa only [Fintype.card_fin] using hA.card_le_of_isChain_fibre hf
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
      have hS : ∀ A : Finset S, IsAntichain (· ≤ ·) (A : Set S) → A.card ≤ w := fun A hA => by
        let A' : Finset α := A.map ⟨Subtype.val, Subtype.val_injective⟩
        have hA' : IsAntichain (· ≤ ·) (A' : Set α) := by
          intro x hx y hy hxy hle
          obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
          obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
          exact hA ha hb (fun hab => hxy (congrArg Subtype.val hab)) hle
        simpa [A'] using hw A' hA'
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
