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
(`p ≤ q`). Because no nondecreasing sequence of price vectors can visit both
`{p | p 0 < 1 ∧ 1 < p 1}` and `{p | p 1 < 1 ∧ 1 < p 0}`, any ascending item-price demand-query
auction (even with complete knowledge of Bob's valuation and arbitrary real price increments) fails
to determine a welfare-maximizing allocation across all `0 < α, β < 1`
(`not_exists_ascendingDemandProg_optimal`).

## Main definitions

* `Cslib.GameTheory.CombinatorialAuction.aliceImpossVal`,
  `Cslib.GameTheory.CombinatorialAuction.bobImpossVal`,
  `Cslib.GameTheory.CombinatorialAuction.itemPriceImpossProfile`: the two-bidder, two-item
  valuations of [BlumrosenNisan2007], Exercise 11.8 (p. 299).
* `Cslib.GameTheory.CombinatorialAuction.IsAscendingDemandProg`: predicate stating that a
  `FreeM (DemandQuery M) α` program issues coordinatewise nondecreasing item prices along every
  execution branch.

## Main results

* `Cslib.GameTheory.CombinatorialAuction.optimal_itemPriceImposs_of_gt`,
  `Cslib.GameTheory.CombinatorialAuction.optimal_itemPriceImposs_of_lt`: unique optimal allocation
  characterization when `β < α` vs. `α < β`.
* `Cslib.GameTheory.CombinatorialAuction.isDemand_aliceImpossVal_iff_of_not_regionA`,
  `Cslib.GameTheory.CombinatorialAuction.isDemand_aliceImpossVal_iff_of_not_regionB`: invariance of
  Alice's demand correspondence outside the two incompatible price quadrants.
* `Cslib.GameTheory.CombinatorialAuction.not_exists_ascendingDemandProg_optimal`: **Exercise 11.8**
  ([BlumrosenNisan2007], p. 299): no ascending item-price demand-query auction determines the
  socially efficient allocation for all `0 < α, β < 1`.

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

/-- Every subset of `Fin 2` is one of `∅`, `{0}`, `{1}`, or `Finset.univ`. -/
private theorem finset_fin2_cases (S : Finset (Fin 2)) :
    S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = Finset.univ := by
  by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
  · refine Or.inr (Or.inr (Or.inr ?_))
    ext x; fin_cases x <;> simp [h0, h1]
  · refine Or.inr (Or.inl ?_)
    ext x; fin_cases x <;> simp [h0, h1]
  · refine Or.inr (Or.inr (Or.inl ?_))
    ext x; fin_cases x <;> simp [h0, h1]
  · refine Or.inl ?_
    ext x; fin_cases x <;> simp [h0, h1]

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
  rcases finset_fin2_cases S with rfl | rfl | rfl | rfl <;>
    rcases finset_fin2_cases T with rfl | rfl | rfl | rfl <;>
    simp_all [Finset.subset_iff]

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

/-- When `0 < β < α`, every socially optimal allocation gives Alice `{0}` and Bob `{1}`. -/
theorem optimal_itemPriceImposs_of_gt {α β : ℝ} (hα0 : 0 < α) (hβα : β < α)
    {a : Allocation (Fin 2) (Fin 2)}
    (hopt : ∀ b : Allocation (Fin 2) (Fin 2),
      welfare (itemPriceImpossProfile α β) b ≤ welfare (itemPriceImpossProfile α β) a) :
    a = allocAliceA := by
  have hle : α + 2 ≤ welfare (itemPriceImpossProfile α β) a := by
    simpa only [welfare_allocAliceA] using hopt allocAliceA
  have hdisj : Disjoint (a.bundle 0) (a.bundle 1) := a.disjoint (by decide : (0 : Fin 2) ≠ 1)
  have h01 : a.bundle 0 = {0} ∧ a.bundle 1 = {1} := by
    rcases finset_fin2_cases (a.bundle 0) with h0 | h0 | h0 | h0 <;>
      rcases finset_fin2_cases (a.bundle 1) with h1 | h1 | h1 | h1 <;>
      simp only [welfare, Fin.sum_univ_two, itemPriceImpossProfile, h0, h1,
        aliceImpossVal_empty, aliceImpossVal_zero, aliceImpossVal_one, aliceImpossVal_univ,
        bobImpossVal, Finset.not_nonempty_empty, Finset.singleton_nonempty,
        Finset.univ_nonempty, ↓reduceIte] at hle hdisj
    all_goals first | exact ⟨h0, h1⟩ | linarith | (exfalso; revert hdisj; decide)
  apply Allocation.ext
  funext i
  fin_cases i
  · exact h01.1
  · exact h01.2

/-- When `0 < α < β`, every socially optimal allocation gives Alice `{1}` and Bob `{0}`. -/
theorem optimal_itemPriceImposs_of_lt {α β : ℝ} (hβ0 : 0 < β) (hαβ : α < β)
    {a : Allocation (Fin 2) (Fin 2)}
    (hopt : ∀ b : Allocation (Fin 2) (Fin 2),
      welfare (itemPriceImpossProfile α β) b ≤ welfare (itemPriceImpossProfile α β) a) :
    a = allocAliceB := by
  have hle : β + 2 ≤ welfare (itemPriceImpossProfile α β) a := by
    simpa only [welfare_allocAliceB] using hopt allocAliceB
  have hdisj : Disjoint (a.bundle 0) (a.bundle 1) := a.disjoint (by decide : (0 : Fin 2) ≠ 1)
  have h01 : a.bundle 0 = {1} ∧ a.bundle 1 = {0} := by
    rcases finset_fin2_cases (a.bundle 0) with h0 | h0 | h0 | h0 <;>
      rcases finset_fin2_cases (a.bundle 1) with h1 | h1 | h1 | h1 <;>
      simp only [welfare, Fin.sum_univ_two, itemPriceImpossProfile, h0, h1,
        aliceImpossVal_empty, aliceImpossVal_zero, aliceImpossVal_one, aliceImpossVal_univ,
        bobImpossVal, Finset.not_nonempty_empty, Finset.singleton_nonempty,
        Finset.univ_nonempty, ↓reduceIte] at hle hdisj
    all_goals first | exact ⟨h0, h1⟩ | linarith | (exfalso; revert hdisj; decide)
  apply Allocation.ext
  funext i
  fin_cases i
  · exact h01.1
  · exact h01.2

/-! ### Demand-correspondence invariance outside the two incompatible quadrants -/

/-- Outside the quadrant `p 1 < 1 ∧ 1 < p 0`, Alice never demands `{1}` for any `β ∈ (0, 1)`. -/
private theorem not_isDemand_one_of_not_regionB {α β : ℝ} (hβ1 : β < 1) {p : Fin 2 → ℝ}
    (hreg : ¬ (p 1 < 1 ∧ 1 < p 0)) :
    ¬ IsDemand (aliceImpossVal α β) p {1} := by
  intro hdem
  by_cases hp1 : 1 ≤ p 1
  · have h := hdem ∅
    simp only [aliceImpossVal_empty, aliceImpossVal_one, Finset.sum_empty,
      Finset.sum_singleton, sub_zero] at h
    linarith
  · have hp0 : p 0 ≤ 1 := by
      push Not at hreg hp1
      exact hreg hp1
    have h := hdem Finset.univ
    simp only [aliceImpossVal_univ, aliceImpossVal_one, Fin.sum_univ_two,
      Finset.sum_singleton] at h
    linarith

/-- Outside the quadrant `p 1 < 1 ∧ 1 < p 0`, Alice's demand correspondence is independent of
`β ∈ (0, 1)` ([BlumrosenNisan2007], Exercise 11.8, p. 299). -/
theorem isDemand_aliceImpossVal_iff_of_not_regionB {α β₁ β₂ : ℝ} (hβ₁ : β₁ < 1) (hβ₂ : β₂ < 1)
    {p : Fin 2 → ℝ} (hreg : ¬ (p 1 < 1 ∧ 1 < p 0)) (T : Finset (Fin 2)) :
    IsDemand (aliceImpossVal α β₁) p T ↔ IsDemand (aliceImpossVal α β₂) p T := by
  have hdir : ∀ {γ₁ γ₂ : ℝ}, γ₁ < 1 → γ₂ < 1 →
      IsDemand (aliceImpossVal α γ₁) p T → IsDemand (aliceImpossVal α γ₂) p T := by
    intro γ₁ γ₂ hγ₁ hγ₂ hT
    have hTne : T ≠ {1} := fun heq => not_isDemand_one_of_not_regionB hγ₁ hreg (heq ▸ hT)
    have hTeq : aliceImpossVal α γ₂ T = aliceImpossVal α γ₁ T := by
      rcases finset_fin2_cases T with rfl | rfl | rfl | rfl
      · simp
      · simp
      · exact (hTne rfl).elim
      · simp
    intro S
    rw [hTeq]
    rcases finset_fin2_cases S with rfl | rfl | rfl | rfl
    · simpa using hT ∅
    · simpa using hT {0}
    · by_cases hp1 : 1 ≤ p 1
      · have h0 := hT ∅
        simp only [aliceImpossVal_empty, aliceImpossVal_one, Finset.sum_empty,
          Finset.sum_singleton, sub_zero] at h0 ⊢
        linarith
      · have hp0 : p 0 ≤ 1 := by push Not at hreg hp1; exact hreg hp1
        have hu := hT Finset.univ
        simp only [aliceImpossVal_univ, aliceImpossVal_one, Fin.sum_univ_two,
          Finset.sum_singleton] at hu ⊢
        linarith
    · simpa using hT Finset.univ
  exact ⟨hdir hβ₁ hβ₂, hdir hβ₂ hβ₁⟩

/-- Swapping the two items `0` and `1` exchanges `α` and `β` in Alice's valuation. -/
private def swapFin2 : Fin 2 ≃ Fin 2 := Equiv.swap 0 1

private theorem aliceImpossVal_map_swap (α β : ℝ) (S : Finset (Fin 2)) :
    aliceImpossVal α β (S.map swapFin2.toEmbedding) = aliceImpossVal β α S := by
  rcases finset_fin2_cases S with rfl | rfl | rfl | rfl
  · simp [swapFin2]
  · have h : ({0} : Finset (Fin 2)).map swapFin2.toEmbedding = {1} := by decide
    rw [h]; simp
  · have h : ({1} : Finset (Fin 2)).map swapFin2.toEmbedding = {0} := by decide
    rw [h]; simp
  · have h : (Finset.univ : Finset (Fin 2)).map swapFin2.toEmbedding = Finset.univ := by decide
    rw [h]; simp

private theorem isDemand_aliceImpossVal_swap_iff (α β : ℝ) (p : Fin 2 → ℝ) (T : Finset (Fin 2)) :
    IsDemand (aliceImpossVal α β) p T ↔
      IsDemand (aliceImpossVal β α) (p ∘ swapFin2) (T.map swapFin2.toEmbedding) := by
  have hsum : ∀ S : Finset (Fin 2),
      ∑ j ∈ S.map swapFin2.toEmbedding, (p ∘ swapFin2) j = ∑ j ∈ S, p j := by
    intro S
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ => ?_
    change p (swapFin2 (swapFin2 j)) = p j
    simp [swapFin2]
  have hval : ∀ S : Finset (Fin 2),
      aliceImpossVal β α (S.map swapFin2.toEmbedding) = aliceImpossVal α β S := by
    intro S
    exact aliceImpossVal_map_swap β α S
  constructor
  · intro hT S
    have hS' : S = (S.map swapFin2.toEmbedding).map swapFin2.toEmbedding := by
      ext j
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      refine ⟨fun hj => ⟨swapFin2 j, ⟨j, hj, rfl⟩, by simp [swapFin2]⟩, ?_⟩
      rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      simpa [swapFin2] using hx
    rw [hval T, hsum T]
    conv_lhs => rw [hS']
    rw [hval (S.map swapFin2.toEmbedding), hsum (S.map swapFin2.toEmbedding)]
    exact hT (S.map swapFin2.toEmbedding)
  · intro hT S
    have h := hT (S.map swapFin2.toEmbedding)
    rwa [hval T, hsum T, hval S, hsum S] at h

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
  induction L with
  | nil => exact Or.inl fun _ h => by cases h
  | cons p₀ rest ih =>
    rcases List.pairwise_cons.mp hL with ⟨hhead, htail⟩
    by_cases hA : p₀ 0 < 1 ∧ 1 < p₀ 1
    · refine Or.inr fun p hp => ?_
      rcases List.mem_cons.mp hp with rfl | hrest
      · intro hB; linarith
      · have hle1 : p₀ 1 ≤ p 1 := hhead p hrest 1
        intro hB; linarith
    · by_cases hB : p₀ 1 < 1 ∧ 1 < p₀ 0
      · refine Or.inl fun p hp => ?_
        rcases List.mem_cons.mp hp with rfl | hrest
        · exact hA
        · have hle0 : p₀ 0 ≤ p 0 := hhead p hrest 0
          intro hA'; linarith
      · rcases ih htail with hnoA | hnoB
        · refine Or.inl fun p hp => ?_
          rcases List.mem_cons.mp hp with rfl | hrest
          · exact hA
          · exact hnoA p hrest
        · refine Or.inr fun p hp => ?_
          rcases List.mem_cons.mp hp with rfl | hrest
          · exact hB
          · exact hnoB p hrest

/-- Helper: splicing an oracle `o₀` on `queriedPrices o₀ prog` with an auxiliary valid oracle `o₁`
yields a valid oracle whenever `o₀`'s answers on the trace remain valid for the target valuation. -/
private theorem eval_eq_of_avoids_region
    {prog : FreeM (DemandQuery (Fin 2)) (Allocation (Fin 2) (Fin 2))}
    {o₀ : {ι : Type} → DemandQuery (Fin 2) ι → ι}
    {α β : ℝ}
    (hvalid_trace : ∀ p ∈ queriedPrices o₀ prog, IsDemand (aliceImpossVal α β) p (o₀ (.demand p)))
    (hopt : ∀ (oracle : {ι : Type} → DemandQuery (Fin 2) ι → ι),
      DemandQuery.IsValidOracle (aliceImpossVal α β) oracle →
      ∀ b : Allocation (Fin 2) (Fin 2),
        welfare (itemPriceImpossProfile α β) b ≤
          welfare (itemPriceImpossProfile α β) (prog.eval oracle)) :
    ∀ b : Allocation (Fin 2) (Fin 2),
      welfare (itemPriceImpossProfile α β) b ≤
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

/-- **Impossibility of ascending item-price auctions for complementary valuations**
([BlumrosenNisan2007], Exercise 11.8, p. 299): no ascending item-price demand-query auction
(even with full knowledge of Bob's fixed valuation) can output a welfare-maximizing allocation for
every `(α, β) ∈ (0, 1)²` and every valid demand oracle for Alice. -/
theorem not_exists_ascendingDemandProg_optimal :
    ¬ ∃ prog : FreeM (DemandQuery (Fin 2)) (Allocation (Fin 2) (Fin 2)),
      IsAscendingDemandProg prog ∧
      ∀ α β : ℝ, 0 < α → α < 1 → 0 < β → β < 1 →
        ∀ (oracle : {ι : Type} → DemandQuery (Fin 2) ι → ι),
          DemandQuery.IsValidOracle (aliceImpossVal α β) oracle →
          ∀ b : Allocation (Fin 2) (Fin 2),
            welfare (itemPriceImpossProfile α β) b ≤
              welfare (itemPriceImpossProfile α β) (prog.eval oracle) := by
  rintro ⟨prog, hasc, hopt⟩
  obtain ⟨o₀, ho₀⟩ := DemandQuery.exists_isValidOracle (aliceImpossVal (1 / 2) (1 / 2))
  have hAB : allocAliceA = allocAliceB := by
    rcases pairwise_le_avoids_quadrant (isAscendingFrom_pairwise o₀ hasc) with hnoA | hnoB
    · have hB : prog.eval o₀ = allocAliceB :=
        optimal_itemPriceImposs_of_lt (by norm_num) (by norm_num)
          (eval_eq_of_avoids_region
            (fun p hp => (isDemand_aliceImpossVal_iff_of_not_regionA (by norm_num) (by norm_num)
              (hnoA p hp) (o₀ (.demand p))).1 (ho₀ p))
            (hopt (1 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)))
      have hA : prog.eval o₀ = allocAliceA :=
        optimal_itemPriceImposs_of_gt (by norm_num) (by norm_num)
          (eval_eq_of_avoids_region
            (fun p hp => (isDemand_aliceImpossVal_iff_of_not_regionA (by norm_num) (by norm_num)
              (hnoA p hp) (o₀ (.demand p))).1 (ho₀ p))
            (hopt (3 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)))
      exact hA.symm.trans hB
    · have hA : prog.eval o₀ = allocAliceA :=
        optimal_itemPriceImposs_of_gt (by norm_num) (by norm_num)
          (eval_eq_of_avoids_region
            (fun p hp => (isDemand_aliceImpossVal_iff_of_not_regionB (by norm_num) (by norm_num)
              (hnoB p hp) (o₀ (.demand p))).1 (ho₀ p))
            (hopt (1 / 2) (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)))
      have hB : prog.eval o₀ = allocAliceB :=
        optimal_itemPriceImposs_of_lt (by norm_num) (by norm_num)
          (eval_eq_of_avoids_region
            (fun p hp => (isDemand_aliceImpossVal_iff_of_not_regionB (by norm_num) (by norm_num)
              (hnoB p hp) (o₀ (.demand p))).1 (ho₀ p))
            (hopt (1 / 2) (3 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)))
      exact hA.symm.trans hB
  have h0 : ({0} : Finset (Fin 2)) = {1} := congrArg (fun a => a.bundle 0) hAB
  exact absurd h0 (by decide)

end Cslib.GameTheory.CombinatorialAuction
