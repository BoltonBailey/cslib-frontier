/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Algorithms.Lean.Query.FreeM
public import CslibFrontier.GameTheory.Market.BalancedFlow.Balanced
import Mathlib.Tactic.Linarith

/-!
# Finding tight sets under uniform price scaling (`Lemmas 5.9–5.11`)

Formalizes Section 5.9 of [Vazirani2007] (pp. 117–118):

* `scaledSubnetwork`, `minTightRatio`, and `tightSetAtMinRatio`: uniform price scaling on active
  goods `A` and the maximal subset `S* ⊆ A` going tight at the minimum ratio `x*`.
* **Lemma 5.9** (`minCut_scaledSubnetwork_of_le_minTightRatio`,
  `not_minCut_and_subset_of_minTightRatio_lt`): characterizes `x ≤ x*` vs. `x > x*` via min-cuts
  of `M.scaledSubnetwork p A x`.
* **Lemma 5.10** (`ssubset_of_minCut_at_avgRatio`): strict progress `A₁ ⊂ A` at the average ratio
  `m(Γ(A)) / p(A) > x*`.
* **Lemma 5.11** (`findTightSetProgram`, `findTightSetProgram_spec`): `Cslib.FreeM` search program
  recovering `(x*, S*)` in at most `A.card` max-flow oracle calls.

## References

* [Vazirani2007]
-/

public section

namespace Cslib.GameTheory.Market.LinearFisherMarket

open Cslib.Algorithms.Lean.MaxFlow Cslib.WeightedCut
open Cslib (FreeM)
open scoped Cslib.GameTheory.Market.LinearFisherMarket

universe u

section FindingTightSets

variable {I G : Type u}

/-- Scaled bipartite equality subnetwork `N(x · p)` restricted to active goods `A` and their
equality neighborhood `M.buyerNeighborhood p A` ([Vazirani2007], Section 5.9, pp. 117–118). When
`0 < x`, `A = Finset.univ`, and `M.buyerNeighborhood p Finset.univ = Finset.univ`, this coincides
with `M.equalityNetwork (x • p)`. -/
noncomputable def scaledSubnetwork [Fintype I] (M : LinearFisherMarket I G) (p : G → ℝ)
    (A : Finset G) (x : ℝ) : FlowVertex I G → FlowVertex I G → ℝ :=
  bipCap A (M.buyerNeighborhood p A) (fun g => x * (p g * M.supply g)) M.budget
    (fun g i => M.IsEqualityEdge p i g)

/-- Capacities of `M.scaledSubnetwork p A x` are nonnegative for `0 ≤ x` and `0 ≤ p` on `A`. -/
theorem scaledSubnetwork_nonneg [Fintype I] {M : LinearFisherMarket I G} {p : G → ℝ}
    {A : Finset G} {x : ℝ} (hx : 0 ≤ x) (hp : ∀ g ∈ A, 0 ≤ p g) (u v : FlowVertex I G) :
    0 ≤ M.scaledSubnetwork p A x u v :=
  bipCap_nonneg (fun g hg => mul_nonneg hx (mul_nonneg (hp g hg) (M.supply_nonneg g)))
    (fun i _ => M.budget_nonneg i) u v

/-- The source-singleton cut in `M.scaledSubnetwork p A x` weighs `x * M.goodValue p A`. -/
theorem cutWeight_scaledSubnetwork_source [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
    (M : LinearFisherMarket I G) (p : G → ℝ) (A : Finset G) (x : ℝ) :
    cutWeight (M.scaledSubnetwork p A x) ({.source} : Finset (FlowVertex I G)) =
      x * M.goodValue p A := by
  rw [scaledSubnetwork, cutWeight_bipCap_source, goodValue, Finset.mul_sum]

/-- On all goods with full buyer coverage and `0 < x`, `scaledSubnetwork` equals
`equalityNetwork (x • p)`. -/
theorem scaledSubnetwork_univ_eq_equalityNetwork [Fintype I] [Fintype G]
    {M : LinearFisherMarket I G} {p : G → ℝ} {x : ℝ} (hx : 0 < x)
    (hcover : M.buyerNeighborhood p Finset.univ = Finset.univ) :
    M.scaledSubnetwork p Finset.univ x = M.equalityNetwork (x • p) := by
  classical
  rw [scaledSubnetwork, equalityNetwork, hcover]
  congr 1
  · funext g
    simp [smul_eq_mul, mul_assoc]
  · funext g i
    exact propext (isEqualityEdge_smul hx i g).symm

private theorem nonempty_powerset_filter {A : Finset G} (hA : A.Nonempty) :
    (A.powerset.filter Finset.Nonempty).Nonempty :=
  ⟨A, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 Finset.Subset.rfl, hA⟩⟩

/-- Minimum ratio `x* = min_{∅ ≠ S ⊆ A} m(Γ(S)) / p(S)` at which a nonempty subset of `A` goes
tight under uniform price scaling ([Vazirani2007], Section 5.9, p. 117). -/
noncomputable def minTightRatio [Fintype I] (M : LinearFisherMarket I G) (p : G → ℝ)
    (A : Finset G) (hA : A.Nonempty) : ℝ :=
  (A.powerset.filter Finset.Nonempty).inf' (nonempty_powerset_filter hA)
    fun S => M.budgetSum (M.buyerNeighborhood p S) / M.goodValue p S

/-- Unique maximal subset `S* ⊆ A` going tight at scale `x* = M.minTightRatio p A hA`
([Vazirani2007], Section 5.9, p. 117). -/
noncomputable def tightSetAtMinRatio [Fintype I] [DecidableEq G] (M : LinearFisherMarket I G)
    (p : G → ℝ) (A : Finset G) (hA : A.Nonempty) : Finset G :=
  open scoped Classical in
  (A.powerset.filter fun S =>
    M.minTightRatio p A hA * M.goodValue p S = M.budgetSum (M.buyerNeighborhood p S)).biUnion id

/-- A nonempty `S ⊆ A` has positive value when every good of `A` has positive value
`p g * M.supply g`. -/
theorem goodValue_pos_of_nonempty {M : LinearFisherMarket I G} {p : G → ℝ}
    {A S : Finset G} (hp : ∀ g ∈ A, 0 < p g * M.supply g) (hSA : S ⊆ A) (hS : S.Nonempty) :
    0 < M.goodValue p S :=
  let ⟨g₀, hg₀⟩ := hS
  (hp g₀ (hSA hg₀)).trans_le (Finset.single_le_sum (fun g hg => (hp g (hSA hg)).le) hg₀)

/-- `M.minTightRatio p A hA` is nonnegative when every good in `A` has positive value. -/
theorem minTightRatio_nonneg [Fintype I] {M : LinearFisherMarket I G} {p : G → ℝ} {A : Finset G}
    (hA : A.Nonempty) (hp : ∀ g ∈ A, 0 < p g * M.supply g) :
    0 ≤ M.minTightRatio p A hA :=
  (Finset.le_inf'_iff _ _).2 fun _ hS =>
    let ⟨hSA, hSne⟩ := Finset.mem_filter.1 hS
    div_nonneg (Finset.sum_nonneg fun i _ => M.budget_nonneg i)
      (goodValue_pos_of_nonempty hp (Finset.mem_powerset.1 hSA) hSne).le

/-- Scaled Invariant at `x* = M.minTightRatio p A hA` for every `S ⊆ A`. -/
theorem minTightRatio_mul_goodValue_le [Fintype I] {M : LinearFisherMarket I G} {p : G → ℝ}
    {A : Finset G} (hA : A.Nonempty) (hp : ∀ g ∈ A, 0 < p g * M.supply g)
    {S : Finset G} (hSA : S ⊆ A) :
    M.minTightRatio p A hA * M.goodValue p S ≤ M.budgetSum (M.buyerNeighborhood p S) := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp [goodValue, budgetSum, buyerNeighborhood, bipNbr_empty]
  · exact (le_div_iff₀ (goodValue_pos_of_nonempty hp hSA hSne)).1
      (Finset.inf'_le _ (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hSA, hSne⟩))

/-- `M.tightSetAtMinRatio p A hA` is a nonempty subset of `A` going tight at `x*` and containing
every subset of `A` tight at `x*`. -/
theorem tightSetAtMinRatio_spec [Fintype I] [DecidableEq G] {M : LinearFisherMarket I G} {p : G → ℝ}
    {A : Finset G} (hA : A.Nonempty) (hp : ∀ g ∈ A, 0 < p g * M.supply g) :
    let xStar := M.minTightRatio p A hA
    let SStar := M.tightSetAtMinRatio p A hA
    SStar ⊆ A ∧ SStar.Nonempty ∧
      xStar * M.goodValue p SStar = M.budgetSum (M.buyerNeighborhood p SStar) ∧
      ∀ S ⊆ A, xStar * M.goodValue p S = M.budgetSum (M.buyerNeighborhood p S) → S ⊆ SStar := by
  classical
  intro xStar SStar
  have hmax_sub : ∀ S ⊆ A,
      xStar * M.goodValue p S = M.budgetSum (M.buyerNeighborhood p S) → S ⊆ SStar :=
    fun S hSA htight _ hg =>
      Finset.mem_biUnion.2 ⟨S, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hSA, htight⟩, hg⟩
  have hne : SStar.Nonempty := by
    obtain ⟨S₀, hS₀_mem, hS₀_eq⟩ := Finset.exists_mem_eq_inf' (nonempty_powerset_filter hA)
      (fun S => M.budgetSum (M.buyerNeighborhood p S) / M.goodValue p S)
    obtain ⟨hS₀A, hS₀ne⟩ := Finset.mem_filter.1 hS₀_mem
    have hS₀A' := Finset.mem_powerset.1 hS₀A
    exact hS₀ne.mono (hmax_sub S₀ hS₀A'
      ((eq_div_iff (goodValue_pos_of_nonempty hp hS₀A' hS₀ne).ne').1 hS₀_eq))
  obtain ⟨hsubA, htight_SStar⟩ := scaled_tight_biUnion
    (fun _ => minTightRatio_mul_goodValue_le hA hp)
    (F := A.powerset.filter fun S =>
      xStar * M.goodValue p S = M.budgetSum (M.buyerNeighborhood p S))
    fun _ hS => ⟨Finset.mem_powerset.1 (Finset.mem_filter.1 hS).1, (Finset.mem_filter.1 hS).2⟩
  exact ⟨hsubA, hne, htight_SStar, hmax_sub⟩

private theorem minTightRatio_and_tightSet_eq_of_subset [Fintype I] [DecidableEq G]
    {M : LinearFisherMarket I G} {p : G → ℝ} {B A₁ : Finset G} (hB : B.Nonempty)
    (hpB : ∀ g ∈ B, 0 < p g * M.supply g) (hA₁B : A₁ ⊆ B)
    (hSStar_sub : M.tightSetAtMinRatio p B hB ⊆ A₁) :
    let hA₁ : A₁.Nonempty := (tightSetAtMinRatio_spec hB hpB).2.1.mono hSStar_sub
    M.minTightRatio p A₁ hA₁ = M.minTightRatio p B hB ∧
      M.tightSetAtMinRatio p A₁ hA₁ = M.tightSetAtMinRatio p B hB := by
  intro hA₁
  obtain ⟨-, hSStar_ne, hSStar_tight, hSStar_max⟩ := tightSetAtMinRatio_spec hB hpB
  have hpA₁ : ∀ g ∈ A₁, 0 < p g * M.supply g := fun g hg => hpB g (hA₁B hg)
  have hxStar_eq : M.minTightRatio p A₁ hA₁ = M.minTightRatio p B hB := le_antisymm
    (by
      have hle := Finset.inf'_le (f := fun T => M.budgetSum (M.buyerNeighborhood p T) /
        M.goodValue p T) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hSStar_sub, hSStar_ne⟩)
      rwa [← hSStar_tight,
        mul_div_cancel_right₀ _ (goodValue_pos_of_nonempty hpA₁ hSStar_sub hSStar_ne).ne'] at hle)
    ((Finset.le_inf'_iff _ _).2 fun _ hT =>
      let ⟨hTA₁, hTne⟩ := Finset.mem_filter.1 hT
      Finset.inf'_le _ (Finset.mem_filter.2
        ⟨Finset.mem_powerset.2 ((Finset.mem_powerset.1 hTA₁).trans hA₁B), hTne⟩))
  obtain ⟨h1_sub, -, h1_tight, h1_max⟩ := tightSetAtMinRatio_spec hA₁ hpA₁
  exact ⟨hxStar_eq, (hSStar_max _ (h1_sub.trans hA₁B) (hxStar_eq ▸ h1_tight)).antisymm
    (h1_max _ hSStar_sub (hxStar_eq.symm ▸ hSStar_tight))⟩

variable [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]

/-- **Lemma 5.9 (part 1)** ([Vazirani2007], Section 5.9, p. 117): if `0 ≤ x ≤ x*`, then the source
cut `({.source}, A ∪ Γ(A) ∪ {.sink})` is a minimum `s`–`t` cut in `N(x · p)`. -/
theorem minCut_scaledSubnetwork_of_le_minTightRatio {M : LinearFisherMarket I G} {p : G → ℝ}
    {A : Finset G} (hA : A.Nonempty) (hp : ∀ g ∈ A, 0 < p g * M.supply g)
    {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ M.minTightRatio p A hA) :
    ↑(cutWeight (M.scaledSubnetwork p A x) ({.source} : Finset (FlowVertex I G))) =
      minRealCutBetween (M.scaledSubnetwork p A x) .source .sink := by
  rw [scaledSubnetwork, source_minCut_bipCap_iff
    (fun g hg => mul_nonneg hx0 (hp g hg).le) (fun i _ => M.budget_nonneg i)]
  intro S hSA
  rw [← Finset.mul_sum, bipNbr_sub_eq_buyerNeighborhood hSA]
  exact (mul_le_mul_of_nonneg_right hx (Finset.sum_nonneg fun g hg => (hp g (hSA hg)).le)).trans
    (minTightRatio_mul_goodValue_le hA hp hSA)

/-- **Lemma 5.9 (part 2)** ([Vazirani2007], Section 5.9, pp. 117–118): if `x > x*`, then
`({.source}, A ∪ Γ(A) ∪ {.sink})` is **not** a minimum `s`–`t` cut in `N(x · p)`, and for **every**
minimum `s`–`t` cut `X` in `N(x · p)`, the maximal tight set `S*` is contained in the goods on the
source side of `X` (`S* ⊆ A.filter (fun g => .good g ∈ X)`). -/
theorem not_minCut_and_subset_of_minTightRatio_lt {M : LinearFisherMarket I G} {p : G → ℝ}
    {A : Finset G} (hA : A.Nonempty) (hp : ∀ g ∈ A, 0 < p g * M.supply g)
    {x : ℝ} (hx : M.minTightRatio p A hA < x) :
    ↑(cutWeight (M.scaledSubnetwork p A x) ({.source} : Finset (FlowVertex I G))) ≠
        minRealCutBetween (M.scaledSubnetwork p A x) .source .sink ∧
      ∀ X : Finset (FlowVertex I G), FlowVertex.source ∈ X → FlowVertex.sink ∉ X →
        ↑(cutWeight (M.scaledSubnetwork p A x) X) =
          minRealCutBetween (M.scaledSubnetwork p A x) .source .sink →
        M.tightSetAtMinRatio p A hA ⊆ A.filter fun g => .good g ∈ X := by
  classical
  have hx0 : 0 ≤ x := (minTightRatio_nonneg hA hp).trans hx.le
  have hax : ∀ g ∈ A, 0 ≤ x * (p g * M.supply g) := fun g hg => mul_nonneg hx0 (hp g hg).le
  obtain ⟨hSStar_sub, hSStar_ne, hSStar_tight, -⟩ := tightSetAtMinRatio_spec hA hp
  set xStar := M.minTightRatio p A hA
  set SStar := M.tightSetAtMinRatio p A hA
  refine ⟨fun hmin => ?_, fun X hs ht hXmin => ?_⟩
  · have hle :=
      (source_minCut_bipCap_iff hax (fun i _ => M.budget_nonneg i)).1 hmin SStar hSStar_sub
    rw [← Finset.mul_sum, bipNbr_sub_eq_buyerNeighborhood hSStar_sub] at hle
    have hlt := mul_lt_mul_of_pos_right hx (goodValue_pos_of_nonempty hp hSStar_sub hSStar_ne)
    linarith [hSStar_tight, show x * M.goodValue p SStar ≤ M.budgetSum (M.buyerNeighborhood p SStar)
      from hle]
  · set B := M.buyerNeighborhood p A
    set A₁ := cutGoods A X
    set B₂ := B \ cutBuyers B X
    have hnc := no_cross_of_minCut hax (fun i _ => M.budget_nonneg i) hs ht hXmin
    set S₂ := SStar \ A₁
    set S₁ := SStar ∩ A₁
    refine Finset.sdiff_eq_empty_iff_subset.1 (by_contra fun hne => ?_)
    have hS₁_sub : S₁ ⊆ A := Finset.inter_subset_left.trans hSStar_sub
    have hS₂_sub : S₂ ⊆ A := Finset.sdiff_subset.trans hSStar_sub
    have hS₂_bound : x * M.goodValue p S₂ ≤ M.budgetSum (M.buyerNeighborhood p S₂ ∩ B₂) := by
      have hle := (minCut_bipCap_add_le hax (fun i _ => M.budget_nonneg i) hs ht hXmin
        (Finset.sdiff_subset_sdiff hSStar_sub Finset.Subset.rfl) Finset.inter_subset_right
        fun g hg i hi hE => (Finset.mem_sdiff.1 hi).2
          (Finset.mem_inter.2 ⟨mem_buyerNeighborhood.2 ⟨g, hg, hE⟩, (Finset.mem_sdiff.1 hi).1⟩)).2
      rwa [← Finset.mul_sum] at hle
    have hS₁_nbr_B₁ : M.buyerNeighborhood p S₁ ⊆ cutBuyers B X := fun i hi => by
      obtain ⟨g, hgS₁, hE⟩ := mem_buyerNeighborhood.1 hi
      exact by_contra fun hnot => hnc g (Finset.mem_inter.1 hgS₁).2 i (by grind) hE
    have hbudget_split : M.budgetSum (M.buyerNeighborhood p S₂ ∩ B₂) +
        M.budgetSum (M.buyerNeighborhood p S₁) ≤ M.budgetSum (M.buyerNeighborhood p SStar) := by
      rw [budgetSum, budgetSum, ← Finset.sum_union
        (Finset.disjoint_sdiff.symm.mono Finset.inter_subset_right hS₁_nbr_B₁)]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.union_subset (Finset.inter_subset_left.trans (bipNbr_mono Finset.sdiff_subset))
          (bipNbr_mono Finset.inter_subset_left))
        fun i _ _ => M.budget_nonneg i
    have hSStar_split : M.goodValue p S₂ + M.goodValue p S₁ = M.goodValue p SStar := by
      simpa only [goodValue, S₁, S₂, Finset.sdiff_inter_self_left] using
        Finset.sum_sdiff (f := fun g => p g * M.supply g) Finset.inter_subset_left
    have hS₂_lt := mul_lt_mul_of_pos_right hx
      (goodValue_pos_of_nonempty hp hS₂_sub (Finset.ne_empty_iff_nonempty.1 hne))
    have hS₁_le := minTightRatio_mul_goodValue_le hA hp hS₁_sub
    linarith [show xStar * M.goodValue p S₂ + xStar * M.goodValue p S₁ =
      M.budgetSum (M.buyerNeighborhood p SStar) by rw [← mul_add, hSStar_split, hSStar_tight]]

/-- **Lemma 5.10** ([Vazirani2007], Section 5.9, p. 118): at `x = m(Γ(A)) / p(A) > x*`, for any
minimum `s`–`t` cut `X` in `N(x · p)`, the source-side goods `A₁ = A.filter (fun g => .good g ∈ X)`
form a **proper** subset of `A` (`A₁ ⊂ A`). -/
theorem ssubset_of_minCut_at_avgRatio {M : LinearFisherMarket I G} {p : G → ℝ}
    {A : Finset G} (hA : A.Nonempty) (hp : ∀ g ∈ A, 0 < p g * M.supply g)
    (hx : M.minTightRatio p A hA < M.budgetSum (M.buyerNeighborhood p A) / M.goodValue p A)
    {X : Finset (FlowVertex I G)} (hs : FlowVertex.source ∈ X) (ht : FlowVertex.sink ∉ X)
    (hXmin : ↑(cutWeight (M.scaledSubnetwork p A
        (M.budgetSum (M.buyerNeighborhood p A) / M.goodValue p A)) X) =
      minRealCutBetween (M.scaledSubnetwork p A
        (M.budgetSum (M.buyerNeighborhood p A) / M.goodValue p A)) .source .sink) :
    A.filter (fun g => .good g ∈ X) ⊂ A := by
  set x := M.budgetSum (M.buyerNeighborhood p A) / M.goodValue p A
  have hx0 : 0 ≤ x := (minTightRatio_nonneg hA hp).trans hx.le
  refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun hEq => ?_⟩
  have hnc := no_cross_of_minCut (fun g hg => mul_nonneg hx0 (hp g hg).le)
    (fun i _ => M.budget_nonneg i) hs ht hXmin
  have hB₁_eq : cutBuyers (M.buyerNeighborhood p A) X = M.buyerNeighborhood p A :=
    (Finset.filter_subset _ _).antisymm fun i hi =>
      let ⟨g, hgA, hE⟩ := mem_buyerNeighborhood.1 hi
      by_contra fun hnot => hnc g (by rwa [cutGoods, hEq]) i (Finset.mem_sdiff.2 ⟨hi, hnot⟩) hE
  have hcwX : cutWeight (M.scaledSubnetwork p A x) X = M.budgetSum (M.buyerNeighborhood p A) := by
    rw [scaledSubnetwork, cutWeight_bipCap_of_no_cross hs ht hnc, hB₁_eq, cutGoods, hEq,
      Finset.sdiff_self, Finset.sum_empty, zero_add]
    rfl
  have hcwSrc : cutWeight (M.scaledSubnetwork p A x) ({.source} : Finset (FlowVertex I G)) =
      M.budgetSum (M.buyerNeighborhood p A) := by
    rw [cutWeight_scaledSubnetwork_source]
    exact div_mul_cancel₀ _ (goodValue_pos_of_nonempty hp Finset.Subset.rfl hA).ne'
  exact (not_minCut_and_subset_of_minTightRatio_lt hA hp hx).1 (by rw [hcwSrc, ← hcwX, hXmin])

/-- Recursive tight-set search loop in `FreeM (MaxFlowQuery I G)` ([Vazirani2007], Section 5.9,
Lemma 5.11, p. 118). -/
private noncomputable def findTightSetLoop (M : LinearFisherMarket I G) (p : G → ℝ) :
    ℕ → Finset G → FreeM (MaxFlowQuery I G) (ℝ × Finset G)
  | 0, A => pure (0, A)
  | k + 1, A => do
      let x := M.budgetSum (M.buyerNeighborhood p A) / M.goodValue p A
      let W := M.scaledSubnetwork p A x
      let F ← FreeM.lift (.maxFlow W)
      if realNetOut F .source = x * M.goodValue p A then
        pure (x, A)
      else
        findTightSetLoop M p k (cutGoods A (maxMinCut W F .sink))

/-- **Tight-set search program** ([Vazirani2007], Section 5.9, Lemma 5.11, p. 118): finds the
minimum tight ratio `x*` and maximal tight set `S*` on `(A, Γ(A))` using at most `A.card` max-flow
oracle calls. -/
noncomputable def findTightSetProgram (M : LinearFisherMarket I G) (p : G → ℝ)
    (A : Finset G) : FreeM (MaxFlowQuery I G) (ℝ × Finset G) :=
  findTightSetLoop M p A.card A

/-- **Lemma 5.11** ([Vazirani2007], Section 5.9, p. 118): for any nonempty `A : Finset G` with
positive good values `∀ g ∈ A, 0 < p g * M.supply g` and any valid max-flow oracle `oracle`,
`M.findTightSetProgram p A` computes `(M.minTightRatio p A hA, M.tightSetAtMinRatio p A hA)` using
at most `A.card` (hence at most `Fintype.card G`) max-flow oracle calls. -/
theorem findTightSetProgram_spec {M : LinearFisherMarket I G} {p : G → ℝ}
    {A : Finset G} (hA : A.Nonempty) (hp : ∀ g ∈ A, 0 < p g * M.supply g)
    {oracle : {ι : Type u} → MaxFlowQuery I G ι → ι}
    (horacle : IsValidMaxFlowOracle oracle) :
    (M.findTightSetProgram p A).eval oracle =
        (M.minTightRatio p A hA, M.tightSetAtMinRatio p A hA) ∧
      (M.findTightSetProgram p A).countQueries oracle ≤ A.card := by
  classical
  suffices ∀ (k : ℕ) (B : Finset G) (hB : B.Nonempty),
      (∀ g ∈ B, 0 < p g * M.supply g) → B.card ≤ k →
      (findTightSetLoop M p k B).eval oracle =
          (M.minTightRatio p B hB, M.tightSetAtMinRatio p B hB) ∧
        (findTightSetLoop M p k B).countQueries oracle ≤ k from this A.card A hA hp le_rfl
  intro k
  induction k with
  | zero =>
    intro B hB _ hcard
    exact absurd (Finset.card_pos.2 hB) (by omega)
  | succ k ih =>
    intro B hB hpB hcard
    set x := M.budgetSum (M.buyerNeighborhood p B) / M.goodValue p B
    have hx_ge : M.minTightRatio p B hB ≤ x :=
      Finset.inf'_le _ (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 Finset.Subset.rfl, hB⟩)
    have hx0 : 0 ≤ x := (minTightRatio_nonneg hB hpB).trans hx_ge
    set W := M.scaledSubnetwork p B x
    have hW_nn : ∀ u v, 0 ≤ W u v :=
      bipCap_nonneg (fun g hg => mul_nonneg hx0 (hpB g hg).le) (fun i _ => M.budget_nonneg i)
    set F := oracle (.maxFlow W)
    obtain ⟨hF, hFmax⟩ := horacle W hW_nn
    have hF_val := (isMaxRealFlow_minRealCutBetween hW_nn (by simp)).mp hFmax
    have hsrc_cw := cutWeight_scaledSubnetwork_source M p B x
    simp only [findTightSetLoop, FreeM.eval_bind, FreeM.eval_lift, FreeM.countQueries_bind,
      FreeM.countQueries_lift]
    change (if realNetOut F .source = x * M.goodValue p B then pure (x, B)
        else findTightSetLoop M p k (cutGoods B (maxMinCut W F .sink))).eval oracle = _ ∧
      1 + (if realNetOut F .source = x * M.goodValue p B then pure (x, B)
        else findTightSetLoop M p k (cutGoods B (maxMinCut W F .sink))).countQueries oracle ≤ k + 1
    split_ifs with hmin
    · have hsrc_min : ↑(cutWeight W ({.source} : Finset (FlowVertex I G))) =
          minRealCutBetween W .source .sink := by rw [hsrc_cw, ← hmin, hF_val]
      have hx_eq : x = M.minTightRatio p B hB := le_antisymm
        (not_lt.1 fun hlt => (not_minCut_and_subset_of_minTightRatio_lt hB hpB hlt).1 hsrc_min)
        hx_ge
      obtain ⟨hS_sub, -, -, hS_max⟩ := tightSetAtMinRatio_spec hB hpB
      have hS_eq : M.tightSetAtMinRatio p B hB = B := hS_sub.antisymm (hS_max B Finset.Subset.rfl
        (hx_eq ▸ div_mul_cancel₀ _ (goodValue_pos_of_nonempty hpB Finset.Subset.rfl hB).ne'))
      simp [hx_eq, hS_eq]
    · have hx_gt : M.minTightRatio p B hB < x := lt_of_le_of_ne hx_ge fun heq => hmin <|
        WithTop.coe_injective <| by
          rw [hF_val, ← hsrc_cw]
          exact (minCut_scaledSubnetwork_of_le_minTightRatio hB hpB hx0 heq.ge).symm
      set S := maxMinCut W F .sink
      set A₁ := cutGoods B S
      obtain ⟨hsS, htS, hS_min, -⟩ := maxMinCut_bipCap_spec
        (fun g hg => mul_nonneg hx0 (hpB g hg).le) (fun _ _ => M.budget_nonneg _) hF hFmax
      have hSStar_sub := (not_minCut_and_subset_of_minTightRatio_lt hB hpB hx_gt).2 S hsS htS hS_min
      have hA₁_ssub : A₁ ⊂ B := ssubset_of_minCut_at_avgRatio hB hpB hx_gt hsS htS hS_min
      obtain ⟨hxStar_eq, hSStar_eq⟩ :=
        minTightRatio_and_tightSet_eq_of_subset hB hpB hA₁_ssub.1 hSStar_sub
      obtain ⟨hih_eval, hih_q⟩ := ih A₁ ((tightSetAtMinRatio_spec hB hpB).2.1.mono hSStar_sub)
        (fun g hg => hpB g (hA₁_ssub.1 hg))
        (Nat.le_of_lt_succ ((Finset.card_lt_card hA₁_ssub).trans_le hcard))
      exact ⟨hih_eval.trans (by rw [hxStar_eq, hSStar_eq]), by omega⟩

end FindingTightSets

end Cslib.GameTheory.Market.LinearFisherMarket
