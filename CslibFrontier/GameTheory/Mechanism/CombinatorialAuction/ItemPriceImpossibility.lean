/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.GameTheory.Mechanism.CombinatorialAuction.QueryComplexity
public import CslibFrontier.GameTheory.Mechanism.CombinatorialAuction.Walrasian
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Impossibility of ascending item-price auctions for complementary valuations

This module formalizes Exercise 11.8 of [BlumrosenNisan2007] (p. 299): on two items
`Fin 2` (`0` = `a`, `1` = `b`) and two bidders (`0` = Alice, `1` = Bob), consider the valuation
family parameterized by `0 < α, β < 1` (`itemPriceImpossProfile α β`):

* Alice values `{a, b}` at `2`, `{a}` at `α`, `{b}` at `β`, and `∅` at `0`.
* Bob is unit-demand with value `2` for every nonempty bundle (`{a}`, `{b}`, `{a, b}`) and `0`
  for `∅`.

The socially optimal allocation assigns `{a}` to Alice and `{b}` to Bob (welfare `2 + α`) when
`α > β`, and assigns `{b}` to Alice and `{a}` to Bob (welfare `2 + β`) when `β > α`
(`optimal_itemPriceImposs_of_gt`, `optimal_itemPriceImposs_of_lt`). Yet at any item price vector
`(p_a, p_b)`:

* Alice never demands `{b}` unless `p_b < 1 < p_a`, so outside `{p | p 1 < 1 ∧ 1 < p 0}` her
  entire demand correspondence `IsDemand (aliceImpossVal α β) p` is independent of `β ∈ (0, 1)`
  (`isDemand_aliceImpossVal_iff_of_not_regionB`);
* symmetrically, outside `{p | p 0 < 1 ∧ 1 < p 1}` her demand correspondence is independent of
  `α ∈ (0, 1)` (`isDemand_aliceImpossVal_iff_of_not_regionA`).

An ascending item-price auction (`IsAscendingDemandProg`) is a `FreeM (DemandQuery (Fin 2))`
program whose queried item prices along every execution branch are coordinatewise nondecreasing
(`p ≤ q`). Because `FreeM` represents finite-depth deterministic query trees (uniformly bounded
depth, querying only finitely many price vectors overall), ruling out exact optimality over an
unquantized open real domain `(0, 1)²` would hold even without monotonicity or complementarity.
Accordingly, we prove two non-degenerate impossibility theorems using the quadrant-invariance
lemmas:

* on the 3-point finite grid `{1 / 4, 1 / 2, 3 / 4}²` (`not_exists_ascendingDemandProg_optimal`),
  where finite-tree threshold separation succeeds for non-ascending queries (`4` queries) and for
  ascending queries on the additive gross-substitutes analogue (`2` queries), no ascending
  item-price demand-query auction determines an optimal allocation;
* over `(0, 1)²`, no ascending item-price demand-query auction even achieves additive
  `c`-approximation to optimal welfare for any `c < 1 / 2`
  (`not_exists_ascendingDemandProg_approx`).

**Scope.** `FreeM (DemandQuery M)` models uniformly bounded-depth deterministic decision trees
(not unbounded-depth adaptive ascending processes that terminate only per valid oracle), and
`IsAscendingFrom` enforces coordinatewise monotonicity along every syntactic branch of the tree.

## Main definitions

* `Cslib.GameTheory.CombinatorialAuction.aliceImpossVal`,
  `Cslib.GameTheory.CombinatorialAuction.bobImpossVal`,
  `Cslib.GameTheory.CombinatorialAuction.itemPriceImpossProfile`: the two-bidder, two-item
  valuations of [BlumrosenNisan2007], Exercise 11.8 (p. 299).
* `Cslib.GameTheory.CombinatorialAuction.IsAscendingDemandProg`: predicate stating that a
  `FreeM (DemandQuery M) α` program issues coordinatewise nondecreasing item prices along every
  execution branch.

## Main results

* `Cslib.GameTheory.CombinatorialAuction.approx_itemPriceImposs_of_gt`,
  `Cslib.GameTheory.CombinatorialAuction.approx_itemPriceImposs_of_lt`,
  `Cslib.GameTheory.CombinatorialAuction.optimal_itemPriceImposs_of_gt`,
  `Cslib.GameTheory.CombinatorialAuction.optimal_itemPriceImposs_of_lt`: unique near-optimal and
  optimal allocation characterization when `β < α` vs. `α < β`.
* `Cslib.GameTheory.CombinatorialAuction.isDemand_aliceImpossVal_iff_of_not_regionA`,
  `Cslib.GameTheory.CombinatorialAuction.isDemand_aliceImpossVal_iff_of_not_regionB`: invariance of
  Alice's demand correspondence outside the two incompatible price quadrants.
* `Cslib.GameTheory.CombinatorialAuction.not_exists_ascendingDemandProg_optimal`: **Exercise 11.8**
  ([BlumrosenNisan2007], p. 299): no ascending `FreeM` item-price demand-query auction determines
  the socially efficient allocation on the 3-point finite grid `{1 / 4, 1 / 2, 3 / 4}²`.
* `Cslib.GameTheory.CombinatorialAuction.not_exists_ascendingDemandProg_approx`: no ascending
  `FreeM` item-price demand-query auction achieves additive `c`-approximation for any `c < 1 / 2`
  over `(0, 1)²`.

## References

* [L. Blumrosen and N. Nisan, *Combinatorial Auctions*][BlumrosenNisan2007], Chapter 11, §11.7.1
  and Exercise 11.8, pp. 290–292 and 299.
-/

public section

namespace Cslib.GameTheory.CombinatorialAuction

open Finset Cslib.Query

/-! ### Valuation family of Exercise 11.8 -/

/-- Alice's valuation on two items `Fin 2` (`0 = a`, `1 = b`) in [BlumrosenNisan2007],
Exercise 11.8 (p. 299): `v({a, b}) = 2`, `v({a}) = α`, `v({b}) = β`, `v(∅) = 0`. -/
@[expose] def aliceImpossVal (α β : ℝ) (S : Finset (Fin 2)) : ℝ :=
  if (0 : Fin 2) ∈ S ∧ (1 : Fin 2) ∈ S then 2
  else if (0 : Fin 2) ∈ S then α
  else if (1 : Fin 2) ∈ S then β
  else 0

/-- Bob's unit-demand valuation on two items `Fin 2` in [BlumrosenNisan2007], Exercise 11.8
(p. 299): `v(S) = 2` for every nonempty `S`, and `v(∅) = 0`. -/
@[expose] def bobImpossVal (S : Finset (Fin 2)) : ℝ :=
  if S.Nonempty then 2 else 0

/-- The two-bidder, two-item valuation profile (`0 = Alice`, `1 = Bob`) of
[BlumrosenNisan2007], Exercise 11.8 (p. 299). -/
@[expose] def itemPriceImpossProfile (α β : ℝ) : Fin 2 → Finset (Fin 2) → ℝ
  | 0 => aliceImpossVal α β
  | 1 => bobImpossVal

/-- Swapping the two items `0` and `1` exchanges `α` and `β` in Alice's valuation. -/
private def swapFin2 : Fin 2 ≃ Fin 2 := Equiv.swap 0 1

private theorem aliceImpossVal_map_swap (α β : ℝ) (S : Finset (Fin 2)) :
    aliceImpossVal α β (S.map swapFin2.toEmbedding) = aliceImpossVal β α S := by
  simp only [aliceImpossVal, Finset.mem_map_equiv]
  change (if (1 : Fin 2) ∈ S ∧ (0 : Fin 2) ∈ S then (2 : ℝ) else if (1 : Fin 2) ∈ S then α
    else if (0 : Fin 2) ∈ S then β else 0) = _
  by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S <;> simp [h0, h1]

/-- Every subset of `Fin 2` is one of `∅`, `{0}`, `{1}`, or `Finset.univ`. -/
private theorem finset_fin2_cases (S : Finset (Fin 2)) :
    S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = Finset.univ := by
  by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
  · exact Or.inr (Or.inr (Or.inr (by ext x; fin_cases x <;> simp [h0, h1])))
  · exact Or.inr (Or.inl (by ext x; fin_cases x <;> simp [h0, h1]))
  · exact Or.inr (Or.inr (Or.inl (by ext x; fin_cases x <;> simp [h0, h1])))
  · exact Or.inl (by ext x; fin_cases x <;> simp [h0, h1])

@[simp] theorem aliceImpossVal_empty (α β : ℝ) : aliceImpossVal α β ∅ = 0 := by
  simp [aliceImpossVal]

@[simp] theorem aliceImpossVal_zero (α β : ℝ) : aliceImpossVal α β {0} = α := by
  simp [aliceImpossVal]

@[simp] theorem aliceImpossVal_one (α β : ℝ) : aliceImpossVal α β {1} = β := by
  simp [aliceImpossVal]

@[simp] theorem aliceImpossVal_univ (α β : ℝ) : aliceImpossVal α β Finset.univ = 2 := by
  simp [aliceImpossVal]

/-- Alice's valuation is monotone ("free disposal") whenever `0 ≤ α, β` and `α, β ≤ 2`. -/
theorem aliceImpossVal_mono {α β : ℝ} (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β) (hα2 : α ≤ 2) (hβ2 : β ≤ 2)
    {S T : Finset (Fin 2)} (hST : S ⊆ T) :
    aliceImpossVal α β S ≤ aliceImpossVal α β T := by
  unfold aliceImpossVal
  by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
  · simp [h0, h1, hST h0, hST h1]
  · by_cases h1' : (1 : Fin 2) ∈ T <;> simp [h0, h1, hST h0, h1', hα2]
  · by_cases h0' : (0 : Fin 2) ∈ T <;> simp [h0, h1, hST h1, h0', hβ2]
  · by_cases h0' : (0 : Fin 2) ∈ T <;> by_cases h1' : (1 : Fin 2) ∈ T <;>
      simp [h0, h1, h0', h1', hα0, hβ0]

/-- The allocation giving `{0}` (`a`) to Alice and `{1}` (`b`) to Bob. -/
@[expose] def allocAliceA : Allocation (Fin 2) (Fin 2) where
  bundle | 0 => {0} | 1 => {1}
  disjoint i j hij := by fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- The allocation giving `{1}` (`b`) to Alice and `{0}` (`a`) to Bob. -/
@[expose] def allocAliceB : Allocation (Fin 2) (Fin 2) where
  bundle | 0 => {1} | 1 => {0}
  disjoint i j hij := by fin_cases i <;> fin_cases j <;> simp at hij ⊢

theorem welfare_allocAliceA (α β : ℝ) :
    welfare (itemPriceImpossProfile α β) allocAliceA = α + 2 := by
  simp [welfare, Fin.sum_univ_two, itemPriceImpossProfile, allocAliceA, bobImpossVal]

theorem welfare_allocAliceB (α β : ℝ) :
    welfare (itemPriceImpossProfile α β) allocAliceB = β + 2 := by
  simp [welfare, Fin.sum_univ_two, itemPriceImpossProfile, allocAliceB, bobImpossVal]

/-- Swapping items `0` and `1` across every bidder's bundle. -/
private def swapAlloc (a : Allocation (Fin 2) (Fin 2)) : Allocation (Fin 2) (Fin 2) where
  bundle i := (a.bundle i).map swapFin2.toEmbedding
  disjoint _ _ h := (Finset.disjoint_map _).2 (a.disjoint h)

private theorem swapAlloc_invol (a : Allocation (Fin 2) (Fin 2)) : swapAlloc (swapAlloc a) = a :=
  Allocation.ext (funext fun i => by ext x; simp [swapAlloc, swapFin2])

private theorem welfare_swapAlloc (α β : ℝ) (a : Allocation (Fin 2) (Fin 2)) :
    welfare (itemPriceImpossProfile β α) (swapAlloc a) =
      welfare (itemPriceImpossProfile α β) a := by
  simp only [welfare, Fin.sum_univ_two, itemPriceImpossProfile, swapAlloc,
    aliceImpossVal_map_swap, bobImpossVal, Finset.map_nonempty]

/-- When `c < α`, `c < α - β`, and `c < 2`, every allocation within additive welfare `c` of the
optimum gives Alice `{0}` and Bob `{1}`. -/
theorem approx_itemPriceImposs_of_gt {α β c : ℝ} (hα : c < α) (hβα : c < α - β) (hc2 : c < 2)
    {a : Allocation (Fin 2) (Fin 2)}
    (hopt : ∀ b : Allocation (Fin 2) (Fin 2),
      welfare (itemPriceImpossProfile α β) b - c ≤ welfare (itemPriceImpossProfile α β) a) :
    a = allocAliceA := by
  have hle : α + 2 - c ≤ aliceImpossVal α β (a.bundle 0) + bobImpossVal (a.bundle 1) := by
    have h := hopt allocAliceA
    rw [welfare_allocAliceA] at h
    simpa only [welfare, Fin.sum_univ_two, itemPriceImpossProfile] using h
  have hdisj : Disjoint (a.bundle 0) (a.bundle 1) := a.disjoint (by decide : (0 : Fin 2) ≠ 1)
  have h1_ne : (a.bundle 1).Nonempty := by
    by_contra hemp
    simp only [bobImpossVal, hemp, ↓reduceIte, add_zero] at hle
    rcases finset_fin2_cases (a.bundle 0) with h0 | h0 | h0 | h0 <;> simp [h0] at hle <;> linarith
  have h0_eq : a.bundle 0 = {0} := by
    simp only [bobImpossVal, h1_ne, ↓reduceIte] at hle
    rcases finset_fin2_cases (a.bundle 0) with h0 | h0 | h0 | h0
    · simp [h0] at hle; linarith
    · exact h0
    · simp [h0] at hle; linarith
    · obtain ⟨x, hx⟩ := h1_ne
      exact (Finset.disjoint_left.1 hdisj (h0 ▸ Finset.mem_univ x) hx).elim
  have h1_eq : a.bundle 1 = {1} := by
    obtain ⟨x, hx⟩ := h1_ne
    have h0not : (0 : Fin 2) ∉ a.bundle 1 :=
      Finset.disjoint_left.1 hdisj (h0_eq ▸ Finset.mem_singleton_self 0)
    have h1in : (1 : Fin 2) ∈ a.bundle 1 := by
      fin_cases x <;> first | exact absurd hx h0not | exact hx
    ext y; fin_cases y <;> simp [h0not, h1in]
  exact Allocation.ext (funext fun i => by fin_cases i <;> assumption)

/-- When `c < β`, `c < β - α`, and `c < 2`, every allocation within additive welfare `c` of the
optimum gives Alice `{1}` and Bob `{0}`. -/
theorem approx_itemPriceImposs_of_lt {α β c : ℝ} (hβ : c < β) (hαβ : c < β - α) (hc2 : c < 2)
    {a : Allocation (Fin 2) (Fin 2)}
    (hopt : ∀ b : Allocation (Fin 2) (Fin 2),
      welfare (itemPriceImpossProfile α β) b - c ≤ welfare (itemPriceImpossProfile α β) a) :
    a = allocAliceB := by
  have h : swapAlloc a = allocAliceA :=
    approx_itemPriceImposs_of_gt hβ hαβ hc2 fun b => by
      simpa only [welfare_swapAlloc, swapAlloc_invol] using hopt (swapAlloc b)
  rw [← swapAlloc_invol a, h]
  exact Allocation.ext (funext fun i => by fin_cases i <;> decide)

/-- When `0 < β < α`, every socially optimal allocation gives Alice `{0}` and Bob `{1}`. -/
theorem optimal_itemPriceImposs_of_gt {α β : ℝ} (hα0 : 0 < α) (hβα : β < α)
    {a : Allocation (Fin 2) (Fin 2)}
    (hopt : ∀ b : Allocation (Fin 2) (Fin 2),
      welfare (itemPriceImpossProfile α β) b ≤ welfare (itemPriceImpossProfile α β) a) :
    a = allocAliceA :=
  approx_itemPriceImposs_of_gt hα0 (sub_pos.mpr hβα) (by norm_num) fun b => by
    simpa only [sub_zero] using hopt b

/-- When `0 < α < β`, every socially optimal allocation gives Alice `{1}` and Bob `{0}`. -/
theorem optimal_itemPriceImposs_of_lt {α β : ℝ} (hβ0 : 0 < β) (hαβ : α < β)
    {a : Allocation (Fin 2) (Fin 2)}
    (hopt : ∀ b : Allocation (Fin 2) (Fin 2),
      welfare (itemPriceImpossProfile α β) b ≤ welfare (itemPriceImpossProfile α β) a) :
    a = allocAliceB :=
  approx_itemPriceImposs_of_lt hβ0 (sub_pos.mpr hαβ) (by norm_num) fun b => by
    simpa only [sub_zero] using hopt b

/-! ### Demand-correspondence invariance outside the two incompatible quadrants -/

/-- Outside the quadrant `p 1 < 1 ∧ 1 < p 0`, `{1}` is strictly dominated in Alice's utility by
either `∅` (when `1 ≤ p 1`) or `Finset.univ` (when `p 0 ≤ 1`) whenever `β < 1`. -/
private theorem exists_strict_dom_one_of_not_regionB {α β : ℝ} (hβ1 : β < 1) {p : Fin 2 → ℝ}
    (hreg : ¬ (p 1 < 1 ∧ 1 < p 0)) :
    ∃ U : Finset (Fin 2), U ≠ {1} ∧
      aliceImpossVal α β {1} - ∑ j ∈ ({1} : Finset (Fin 2)), p j <
        aliceImpossVal α β U - ∑ j ∈ U, p j := by
  by_cases hp1 : 1 ≤ p 1
  · refine ⟨∅, by decide, ?_⟩
    simp only [aliceImpossVal_one, aliceImpossVal_empty, Finset.sum_singleton, Finset.sum_empty,
      sub_zero]
    linarith
  · have hp0 : p 0 ≤ 1 := by push Not at hreg hp1; exact hreg hp1
    refine ⟨Finset.univ, by decide, ?_⟩
    simp only [aliceImpossVal_one, aliceImpossVal_univ, Finset.sum_singleton, Fin.sum_univ_two]
    linarith

/-- Outside the quadrant `p 1 < 1 ∧ 1 < p 0`, Alice's demand correspondence is independent of
`β ∈ (0, 1)` ([BlumrosenNisan2007], Exercise 11.8, p. 299). -/
theorem isDemand_aliceImpossVal_iff_of_not_regionB {α β₁ β₂ : ℝ} (hβ₁ : β₁ < 1) (hβ₂ : β₂ < 1)
    {p : Fin 2 → ℝ} (hreg : ¬ (p 1 < 1 ∧ 1 < p 0)) (T : Finset (Fin 2)) :
    IsDemand (aliceImpossVal α β₁) p T ↔ IsDemand (aliceImpossVal α β₂) p T := by
  have hval_ne {γ₁ γ₂ : ℝ} {S : Finset (Fin 2)} (hS : S ≠ {1}) :
      aliceImpossVal α γ₂ S = aliceImpossVal α γ₁ S := by
    rcases finset_fin2_cases S with rfl | rfl | rfl | rfl
    · simp
    · simp
    · exact absurd rfl hS
    · simp
  have hdir {γ₁ γ₂ : ℝ} (hγ₁ : γ₁ < 1) (hγ₂ : γ₂ < 1)
      (hT : IsDemand (aliceImpossVal α γ₁) p T) : IsDemand (aliceImpossVal α γ₂) p T := by
    have hTne : T ≠ {1} := fun heq => by
      obtain ⟨U, -, hlt⟩ := exists_strict_dom_one_of_not_regionB (α := α) hγ₁ hreg
      linarith [hT U, heq ▸ hT U]
    intro S
    rw [hval_ne (γ₁ := γ₁) (γ₂ := γ₂) hTne]
    by_cases hS : S = {1}
    · subst hS
      obtain ⟨U, hUne, hlt⟩ := exists_strict_dom_one_of_not_regionB (α := α) hγ₂ hreg
      exact hlt.le.trans (hval_ne hUne ▸ hT U)
    · rw [hval_ne (γ₁ := γ₁) (γ₂ := γ₂) hS]; exact hT S
  exact ⟨hdir hβ₁ hβ₂, hdir hβ₂ hβ₁⟩

private theorem isDemand_aliceImpossVal_swap_iff (α β : ℝ) (p : Fin 2 → ℝ) (T : Finset (Fin 2)) :
    IsDemand (aliceImpossVal α β) p T ↔
      IsDemand (aliceImpossVal β α) (p ∘ swapFin2) (T.map swapFin2.toEmbedding) := by
  have hsum (q : Fin 2 → ℝ) (S : Finset (Fin 2)) :
      ∑ j ∈ S.map swapFin2.toEmbedding, (q ∘ swapFin2) j = ∑ j ∈ S, q j := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun j _ => congrArg q (Equiv.swap_apply_self _ _ j)
  have hq_inv (q : Fin 2 → ℝ) : (q ∘ swapFin2) ∘ swapFin2 = q :=
    funext fun j => congrArg q (Equiv.swap_apply_self _ _ j)
  have hdir {α' β' : ℝ} {q : Fin 2 → ℝ} {U : Finset (Fin 2)}
      (hU : IsDemand (aliceImpossVal α' β') q U) :
      IsDemand (aliceImpossVal β' α') (q ∘ swapFin2) (U.map swapFin2.toEmbedding) := fun S => by
    have h := hU (S.map swapFin2.toEmbedding)
    rw [aliceImpossVal_map_swap, hsum q U]
    have hS : ∑ j ∈ S.map swapFin2.toEmbedding, q j = ∑ j ∈ S, (q ∘ swapFin2) j := by
      simpa only [hq_inv] using hsum (q ∘ swapFin2) S
    rwa [aliceImpossVal_map_swap, hS] at h
  refine ⟨hdir, fun h => ?_⟩
  have h' := hdir h
  have hT : (T.map swapFin2.toEmbedding).map swapFin2.toEmbedding = T := by
    ext j; simp [swapFin2]
  rwa [hq_inv p, hT] at h'

/-- Outside the quadrant `p 0 < 1 ∧ 1 < p 1`, Alice's demand correspondence is independent of
`α ∈ (0, 1)` ([BlumrosenNisan2007], Exercise 11.8, p. 299). -/
theorem isDemand_aliceImpossVal_iff_of_not_regionA {α₁ α₂ β : ℝ} (hα₁ : α₁ < 1) (hα₂ : α₂ < 1)
    {p : Fin 2 → ℝ} (hreg : ¬ (p 0 < 1 ∧ 1 < p 1)) (T : Finset (Fin 2)) :
    IsDemand (aliceImpossVal α₁ β) p T ↔ IsDemand (aliceImpossVal α₂ β) p T := by
  rw [isDemand_aliceImpossVal_swap_iff α₁ β p T, isDemand_aliceImpossVal_swap_iff α₂ β p T]
  have hreg' : ¬ ((p ∘ swapFin2) 1 < 1 ∧ 1 < (p ∘ swapFin2) 0) := by
    simpa [swapFin2] using hreg
  exact isDemand_aliceImpossVal_iff_of_not_regionB hα₁ hα₂ hreg' (T.map swapFin2.toEmbedding)

/-! ### Ascending item-price demand-query auctions and impossibility -/

/-- A `FreeM (DemandQuery M) α` program is *ascending from lower bound `lb`* if every queried price
vector `p` along every branch satisfies `∀ j, lb j ≤ p j` and the continuation is ascending from
`p`. -/
@[expose] def IsAscendingFrom {M : Type} {α : Type} (lb : Option (M → ℝ)) :
    FreeM (DemandQuery M) α → Prop
  | .pure _ => True
  | .liftBind (.demand p) k =>
    (∀ q, lb = some q → ∀ j, q j ≤ p j) ∧ ∀ ans, IsAscendingFrom (some p) (k ans)

/-- An *ascending item-price demand-query auction* ([BlumrosenNisan2007], §11.7.1, p. 290 and
Exercise 11.8, p. 299): a deterministic `FreeM (DemandQuery M)` program whose queried item prices
are coordinatewise nondecreasing along every execution branch. No lower bound on the initial price
vector is required. -/
@[expose] def IsAscendingDemandProg {M : Type} {α : Type} (prog : FreeM (DemandQuery M) α) : Prop :=
  IsAscendingFrom none prog

/-- The list of item-price vectors queried by `prog` when evaluated against `oracle`. -/
private def queriedPrices {M : Type} {α : Type}
    (oracle : {ι : Type} → DemandQuery M ι → ι) :
    FreeM (DemandQuery M) α → List (M → ℝ)
  | .pure _ => []
  | .liftBind (.demand p) k => p :: queriedPrices oracle (k (oracle (.demand p)))

private theorem isAscendingFrom_all_ge {M : Type} {α : Type}
    (oracle : {ι : Type} → DemandQuery M ι → ι)
    {lb : Option (M → ℝ)} {prog : FreeM (DemandQuery M) α}
    (hasc : IsAscendingFrom lb prog) :
    ∀ q, lb = some q → ∀ p ∈ queriedPrices oracle prog, ∀ j, q j ≤ p j := by
  induction prog generalizing lb with
  | pure _ => intro _ _ p hp; cases hp
  | lift_bind cmd k ih =>
    cases cmd with
    | demand p₀ =>
      intro q hq p hp
      obtain ⟨hge, hnext⟩ := hasc
      rcases List.mem_cons.mp hp with rfl | htail
      · exact hge q hq
      · intro j
        exact (hge q hq j).trans
          (ih (oracle (.demand p₀)) (hnext (oracle (.demand p₀))) p₀ rfl p htail j)

private theorem isAscendingFrom_pairwise {M : Type} {α : Type}
    (oracle : {ι : Type} → DemandQuery M ι → ι)
    {lb : Option (M → ℝ)} {prog : FreeM (DemandQuery M) α}
    (hasc : IsAscendingFrom lb prog) :
    (queriedPrices oracle prog).Pairwise (fun p q => ∀ j, p j ≤ q j) := by
  induction prog generalizing lb with
  | pure _ => exact List.Pairwise.nil
  | lift_bind cmd k ih =>
    cases cmd with
    | demand p₀ =>
      obtain ⟨_, hnext⟩ := hasc
      refine List.pairwise_cons.mpr ⟨?_, ih (oracle (.demand p₀)) (hnext (oracle (.demand p₀)))⟩
      intro p hp
      exact isAscendingFrom_all_ge oracle (hnext (oracle (.demand p₀))) p₀ rfl p hp

private theorem eval_eq_of_oracle_eq_on_queried {M : Type} {α : Type}
    {o₁ o₂ : {ι : Type} → DemandQuery M ι → ι} {prog : FreeM (DemandQuery M) α}
    (heq : ∀ p ∈ queriedPrices o₁ prog, o₁ (.demand p) = o₂ (.demand p)) :
    prog.eval o₁ = prog.eval o₂ := by
  induction prog with
  | pure _ => rfl
  | lift_bind cmd k ih =>
    cases cmd with
    | demand p₀ =>
      have hp₀ : o₁ (.demand p₀) = o₂ (.demand p₀) := heq p₀ List.mem_cons_self
      change (k (o₁ (.demand p₀))).eval o₁ = (k (o₂ (.demand p₀))).eval o₂
      rw [hp₀]
      refine ih (o₂ (.demand p₀)) fun p hp => heq p (List.mem_cons_of_mem p₀ ?_)
      change p ∈ queriedPrices o₁ (k (o₁ (.demand p₀)))
      rwa [hp₀]

/-- Along any coordinatewise nondecreasing list of 2-item price vectors, either no vector lies in
`{p | p 0 < 1 ∧ 1 < p 1}` or no vector lies in `{p | p 1 < 1 ∧ 1 < p 0}`. -/
private theorem pairwise_le_avoids_quadrant {L : List (Fin 2 → ℝ)}
    (hL : L.Pairwise (fun p q => ∀ j, p j ≤ q j)) :
    (∀ p ∈ L, ¬ (p 0 < 1 ∧ 1 < p 1)) ∨ (∀ p ∈ L, ¬ (p 1 < 1 ∧ 1 < p 0)) := by
  by_contra h
  push Not at h
  obtain ⟨⟨p, hpL, hp0, hp1⟩, ⟨q, hqL, hq1, hq0⟩⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpL
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hqL
  rcases lt_trichotomy i j with hij | rfl | hji
  · linarith [List.pairwise_iff_getElem.1 hL i j hi hj hij 1]
  · linarith
  · linarith [List.pairwise_iff_getElem.1 hL j i hj hi hji 0]

/-- Helper: splicing an oracle `o₀` on `queriedPrices o₀ prog` with an auxiliary valid oracle `o₁`
yields a valid oracle whenever `o₀`'s answers on the trace remain valid for the target valuation. -/
private theorem eval_eq_of_avoids_region
    {prog : FreeM (DemandQuery (Fin 2)) (Allocation (Fin 2) (Fin 2))}
    {o₀ : {ι : Type} → DemandQuery (Fin 2) ι → ι}
    {α β c : ℝ}
    (hvalid_trace : ∀ p ∈ queriedPrices o₀ prog, IsDemand (aliceImpossVal α β) p (o₀ (.demand p)))
    (hopt : ∀ (oracle : {ι : Type} → DemandQuery (Fin 2) ι → ι),
      DemandQuery.IsValidOracle (aliceImpossVal α β) oracle →
      ∀ b : Allocation (Fin 2) (Fin 2),
        welfare (itemPriceImpossProfile α β) b - c ≤
          welfare (itemPriceImpossProfile α β) (prog.eval oracle)) :
    ∀ b : Allocation (Fin 2) (Fin 2),
      welfare (itemPriceImpossProfile α β) b - c ≤
        welfare (itemPriceImpossProfile α β) (prog.eval o₀) := by
  classical
  obtain ⟨o₁, ho₁⟩ := DemandQuery.exists_isValidOracle (aliceImpossVal α β)
  let o' : {ι : Type} → DemandQuery (Fin 2) ι → ι := fun
    | .demand p => if p ∈ queriedPrices o₀ prog then o₀ (.demand p) else o₁ (.demand p)
  have hvalid' : DemandQuery.IsValidOracle (aliceImpossVal α β) o' := fun p => by
    dsimp only [o']
    split_ifs with hp
    · exact hvalid_trace p hp
    · exact ho₁ p
  have heq : prog.eval o₀ = prog.eval o' :=
    eval_eq_of_oracle_eq_on_queried fun p hp => by simp [o', hp]
  rw [heq]
  exact hopt o' hvalid'

/-- Core quadrant-avoidance contradiction on the 4-point cross
`{(1 - δ, 1 / 2), (δ, 1 / 2), (1 / 2, δ), (1 / 2, 1 - δ)}` with additive slack `c < 1 / 2 - δ`. -/
private theorem absurd_of_ascendingDemandProg_approx_cross {c δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hgap : c < 1 / 2 - δ)
    {prog : FreeM (DemandQuery (Fin 2)) (Allocation (Fin 2) (Fin 2))}
    (hasc : IsAscendingDemandProg prog)
    (hopt : ∀ α β : ℝ,
      ((α = 1 - δ ∧ β = 1 / 2) ∨ (α = δ ∧ β = 1 / 2) ∨
        (α = 1 / 2 ∧ β = δ) ∨ (α = 1 / 2 ∧ β = 1 - δ)) →
      ∀ (oracle : {ι : Type} → DemandQuery (Fin 2) ι → ι),
        DemandQuery.IsValidOracle (aliceImpossVal α β) oracle →
        ∀ b : Allocation (Fin 2) (Fin 2),
          welfare (itemPriceImpossProfile α β) b - c ≤
            welfare (itemPriceImpossProfile α β) (prog.eval oracle)) : False := by
  obtain ⟨o₀, ho₀⟩ := DemandQuery.exists_isValidOracle (aliceImpossVal (1 / 2) (1 / 2))
  have hAB : allocAliceA = allocAliceB := by
    rcases pairwise_le_avoids_quadrant (isAscendingFrom_pairwise o₀ hasc) with hnoA | hnoB
    · have h1 : prog.eval o₀ = allocAliceA :=
        approx_itemPriceImposs_of_gt (by linarith) (by linarith) (by linarith)
          (eval_eq_of_avoids_region
            (fun p hp => (isDemand_aliceImpossVal_iff_of_not_regionA (by norm_num) (by linarith)
              (hnoA p hp) _).1 (ho₀ p))
            (hopt (1 - δ) (1 / 2) (Or.inl ⟨rfl, rfl⟩)))
      have h2 : prog.eval o₀ = allocAliceB :=
        approx_itemPriceImposs_of_lt (by linarith) (by linarith) (by linarith)
          (eval_eq_of_avoids_region
            (fun p hp => (isDemand_aliceImpossVal_iff_of_not_regionA (by norm_num) (by linarith)
              (hnoA p hp) _).1 (ho₀ p))
            (hopt δ (1 / 2) (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      exact h1.symm.trans h2
    · have h1 : prog.eval o₀ = allocAliceA :=
        approx_itemPriceImposs_of_gt (by linarith) (by linarith) (by linarith)
          (eval_eq_of_avoids_region
            (fun p hp => (isDemand_aliceImpossVal_iff_of_not_regionB (by norm_num) (by linarith)
              (hnoB p hp) _).1 (ho₀ p))
            (hopt (1 / 2) δ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
      have h2 : prog.eval o₀ = allocAliceB :=
        approx_itemPriceImposs_of_lt (by linarith) (by linarith) (by linarith)
          (eval_eq_of_avoids_region
            (fun p hp => (isDemand_aliceImpossVal_iff_of_not_regionB (by norm_num) (by linarith)
              (hnoB p hp) _).1 (ho₀ p))
            (hopt (1 / 2) (1 - δ) (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
      exact h1.symm.trans h2
  exact absurd (congrArg (fun a => a.bundle 0) hAB) (by decide)

/-- **Impossibility of ascending item-price auctions on the 3-point finite grid `{1/4, 1/2, 3/4}`**
([BlumrosenNisan2007], Exercise 11.8, p. 299): no ascending `FreeM` item-price demand-query auction
(even with full knowledge of Bob's fixed valuation) can output a welfare-maximizing allocation for
every `(α, β) ∈ {1 / 4, 1 / 2, 3 / 4}²` and every valid demand oracle for Alice. Restricting
`(α, β)` to this finite grid eliminates the continuous-threshold degeneracy of finite `FreeM` trees
(contrast the 4-query non-ascending solver for `aliceImpossVal` and 2-query ascending solver for the
additive gross-substitutes analogue on the same grid). -/
theorem not_exists_ascendingDemandProg_optimal :
    ¬ ∃ prog : FreeM (DemandQuery (Fin 2)) (Allocation (Fin 2) (Fin 2)),
      IsAscendingDemandProg prog ∧
      ∀ α ∈ ({1 / 4, 1 / 2, 3 / 4} : Set ℝ), ∀ β ∈ ({1 / 4, 1 / 2, 3 / 4} : Set ℝ),
        ∀ (oracle : {ι : Type} → DemandQuery (Fin 2) ι → ι),
          DemandQuery.IsValidOracle (aliceImpossVal α β) oracle →
          ∀ b : Allocation (Fin 2) (Fin 2),
            welfare (itemPriceImpossProfile α β) b ≤
              welfare (itemPriceImpossProfile α β) (prog.eval oracle) := by
  rintro ⟨prog, hasc, hopt⟩
  refine absurd_of_ascendingDemandProg_approx_cross (c := 0) (δ := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) hasc ?_
  intro α β hmem oracle ho b
  have hgrid : α ∈ ({1 / 4, 1 / 2, 3 / 4} : Set ℝ) ∧ β ∈ ({1 / 4, 1 / 2, 3 / 4} : Set ℝ) := by
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      norm_num [Set.mem_insert_iff, Set.mem_singleton_iff]
  simpa only [sub_zero] using hopt α hgrid.1 β hgrid.2 oracle ho b

/-- **Additive approximation impossibility for ascending item-price auctions**
([BlumrosenNisan2007], Exercise 11.8, p. 299): for every `c < 1 / 2`, no ascending `FreeM`
item-price demand-query auction achieves additive `c`-approximation to optimal welfare across all
`(α, β) ∈ (0, 1)²` and every valid demand oracle for Alice. -/
theorem not_exists_ascendingDemandProg_approx {c : ℝ} (hc : c < 1 / 2) :
    ¬ ∃ prog : FreeM (DemandQuery (Fin 2)) (Allocation (Fin 2) (Fin 2)),
      IsAscendingDemandProg prog ∧
      ∀ α β : ℝ, 0 < α → α < 1 → 0 < β → β < 1 →
        ∀ (oracle : {ι : Type} → DemandQuery (Fin 2) ι → ι),
          DemandQuery.IsValidOracle (aliceImpossVal α β) oracle →
          ∀ b : Allocation (Fin 2) (Fin 2),
            welfare (itemPriceImpossProfile α β) b - c ≤
              welfare (itemPriceImpossProfile α β) (prog.eval oracle) := by
  rintro ⟨prog, hasc, hopt⟩
  set δ : ℝ := (1 / 2 - max c 0) / 2 with hδ
  have hmax : max c 0 < 1 / 2 := max_lt hc (by norm_num)
  have h0 : 0 ≤ max c 0 := le_max_right c 0
  have hc_le : c ≤ max c 0 := le_max_left c 0
  refine absurd_of_ascendingDemandProg_approx_cross (c := c) (δ := δ)
    (by linarith) (by linarith) (by linarith) hasc ?_
  intro α β hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact hopt _ _ (by linarith) (by linarith) (by linarith) (by linarith)

end Cslib.GameTheory.CombinatorialAuction
