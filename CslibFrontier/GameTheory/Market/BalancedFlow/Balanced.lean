/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Market.EisenbergGale
public import CslibFrontier.GameTheory.Market.BalancedFlow.BipartiteNetwork
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith

/-!
# Equality networks, tight sets, and balanced-flow definitions in linear Fisher markets

Formalizes Sections 5.3 and 5.6 and the core Section 5.7 definitions of [Vazirani2007]: equality
subgraph and money-flow network `N(p)` (`IsEqualityEdge`, `equalityNetwork`, `IsEqualityFlow`,
`IsMaxEqualityFlow`, **Lemma 5.2**: `isEquilibrium_moneyFlowToAlloc`,
`isEquilibrium_of_isMaxRealFlow`, `exists_isEquilibrium_iff_minCut`), tight sets and the Invariant
(`buyerNeighborhood`, `goodValue`, `budgetSum`, `IsTightSet`, `SatisfiesInvariant`, **Lemma 5.3**:
`satisfiesInvariant_iff`, `isTightSet_union_and_inter`, `maximalTightSet`), and balanced-flow
predicates (`surplus`, `surplusSqNorm`, `IsBalancedFlow`, `isBalancedFlow_iff_sqrt`,
`ResidualReachable`, `SatisfiesPropertyOne`).

## References

* [Vazirani2007]
-/

public section

namespace Cslib.GameTheory.Market.LinearFisherMarket

open Cslib.Algorithms.Lean.MaxFlow Cslib.WeightedCut

/-! ### Section 5.3: Equality subgraph, network `N(p)`, and Lemma 5.2 -/

section EqualityNetwork

variable {I G : Type*}

/-- An **equality edge** between buyer `i` and good `g` at prices `p` ([Vazirani2007],
Section 5.3, p. 108): good `g` maximizes buyer `i`'s bang-per-buck. -/
@[expose] def IsEqualityEdge (M : LinearFisherMarket I G) (p : G → ℝ) (i : I) (g : G) : Prop :=
  ∀ g' : G, M.bangPerBuck p i g' ≤ M.bangPerBuck p i g

/-- Positive uniform scaling of prices preserves equality edges. -/
theorem isEqualityEdge_smul {M : LinearFisherMarket I G} {p : G → ℝ} {c : ℝ} (hc : 0 < c)
    (i : I) (g : G) :
    M.IsEqualityEdge (c • p) i g ↔ M.IsEqualityEdge p i g := by
  have hdiv (g' : G) : M.bangPerBuck (c • p) i g' = c⁻¹ * M.bangPerBuck p i g' := by
    simp only [bangPerBuck_eq, Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_div_div_swap, div_eq_inv_mul]
  simp only [IsEqualityEdge, hdiv, mul_le_mul_iff_right₀ (inv_pos.2 hc)]

/-- Under `hbuyer : ∃ g, 0 < M.utility i g` and positive prices `hp`, every equality edge incident
to buyer `i` has strictly positive marginal utility. -/
theorem utility_pos_of_isEqualityEdge {M : LinearFisherMarket I G} {p : G → ℝ}
    (hp : ∀ g, 0 < p g) {i : I} (hbuyer : ∃ g, 0 < M.utility i g) {g : G}
    (he : M.IsEqualityEdge p i g) : 0 < M.utility i g := by
  obtain ⟨g₀, hg₀⟩ := hbuyer
  have hle : M.utility i g₀ / p g₀ ≤ M.utility i g / p g := by
    simpa only [bangPerBuck_eq] using he g₀
  exact (div_pos_iff_of_pos_right (hp g)).1 ((div_pos hg₀ (hp g₀)).trans_le hle)

variable [Fintype I] [Fintype G]

/-- The bipartite **money-flow network `N(p)`** ([Vazirani2007], Section 5.3.1, p. 108). -/
@[expose] noncomputable def equalityNetwork (M : LinearFisherMarket I G) (p : G → ℝ) :
    FlowVertex I G → FlowVertex I G → ℝ :=
  bipCap Finset.univ Finset.univ (fun g => p g * M.supply g) M.budget
    (fun g i => M.IsEqualityEdge p i g)

/-- Feasible bipartite money flow `f : G → I → ℝ` in `N(p)`. -/
@[expose] def IsEqualityFlow (M : LinearFisherMarket I G) (p : G → ℝ) (f : G → I → ℝ) : Prop :=
  (∀ g i, 0 ≤ f g i) ∧
  (∀ g i, 0 < f g i → M.IsEqualityEdge p i g) ∧
  (∀ g, ∑ i : I, f g i ≤ p g * M.supply g) ∧
  (∀ i, ∑ g : G, f g i ≤ M.budget i)

/-- Equality flows in `N(p)` coincide with bipartite flows on the full vertex sets. -/
theorem isEqualityFlow_iff_isBipFlow (M : LinearFisherMarket I G) (p : G → ℝ)
    (f : G → I → ℝ) :
    M.IsEqualityFlow p f ↔
      IsBipFlow Finset.univ Finset.univ (fun g => p g * M.supply g) M.budget
        (fun g i => M.IsEqualityEdge p i g) f := by
  simp [IsEqualityFlow, IsBipFlow]

/-- Total money value `∑ g, ∑ i, f g i` routed by a bipartite money flow `f`. -/
@[expose] def flowValue (f : G → I → ℝ) : ℝ :=
  ∑ g : G, ∑ i : I, f g i

/-- Allocation `x i g = f g i / p g` induced by a bipartite money flow `f` in `N(p)`. -/
@[expose] noncomputable def moneyFlowToAlloc (f : G → I → ℝ) (p : G → ℝ) (i : I) (g : G) : ℝ :=
  f g i / p g

/-- A bipartite equality flow `f` maximizing `flowValue` over all feasible equality flows. -/
@[expose] def IsMaxEqualityFlow (M : LinearFisherMarket I G) (p : G → ℝ)
    (f : G → I → ℝ) : Prop :=
  M.IsEqualityFlow p f ∧ ∀ f', M.IsEqualityFlow p f' → flowValue f' ≤ flowValue f

/-- Capacities of `M.equalityNetwork p` are nonnegative when `p ≥ 0`. -/
theorem equalityNetwork_nonneg {M : LinearFisherMarket I G} {p : G → ℝ}
    (hp : ∀ g, 0 ≤ p g) (u v : FlowVertex I G) : 0 ≤ M.equalityNetwork p u v :=
  bipCap_nonneg (fun g _ => mul_nonneg (hp g) (M.supply_nonneg g))
    (fun i _ => M.budget_nonneg i) u v

/-- The source-singleton cut in `M.equalityNetwork p` weighs `∑ g, p g * M.supply g`. -/
theorem cutWeight_equalityNetwork_source [DecidableEq I] [DecidableEq G]
    (M : LinearFisherMarket I G) (p : G → ℝ) :
    cutWeight (M.equalityNetwork p) ({.source} : Finset (FlowVertex I G)) =
      ∑ g : G, p g * M.supply g :=
  cutWeight_bipCap_source _ _ _ _ _

/-- The sink-complement cut in `M.equalityNetwork p` weighs `∑ i, M.budget i`. -/
theorem cutWeight_equalityNetwork_sink [DecidableEq I] [DecidableEq G]
    (M : LinearFisherMarket I G) (p : G → ℝ) :
    cutWeight (M.equalityNetwork p) (Finset.univ \ ({.sink} : Finset (FlowVertex I G))) =
      ∑ i : I, M.budget i :=
  cutWeight_bipCap_sink _ _ _ _ _

/-- A money flow on equality edges of `N(p)` saturating every good and buyer induces an equilibrium
allocation `x i g = f g i / p g` at positive prices `p` ([Vazirani2007], Section 5.3.1, p. 109). -/
theorem isEquilibrium_moneyFlowToAlloc {M : LinearFisherMarket I G} {p : G → ℝ}
    (hp : ∀ g, 0 < p g) (hbuyer : ∀ i, ∃ g, 0 < M.utility i g)
    (hgood : ∀ g, ∃ i, 0 < M.utility i g) {f : G → I → ℝ} (hf_nn : ∀ g i, 0 ≤ f g i)
    (hf_supp : ∀ g i, 0 < f g i → M.IsEqualityEdge p i g)
    (hgood_sat : ∀ g, ∑ i : I, f g i = p g * M.supply g)
    (hbuyer_sat : ∀ i, ∑ g : G, f g i = M.budget i) :
    M.IsEquilibrium (moneyFlowToAlloc f p) p := by
  rw [isEquilibrium_iff_bangPerBuck hbuyer hgood]
  refine ⟨hp, fun i g => div_nonneg (hf_nn g i) (hp g).le, fun g => ?_, fun i => ?_,
    fun i g hpos => hf_supp g i ((div_pos_iff_of_pos_right (hp g)).1 hpos)⟩
  · simp only [moneyFlowToAlloc, ← Finset.sum_div, hgood_sat g]
    exact mul_div_cancel_left₀ (M.supply g) (hp g).ne'
  · simp only [expenditure_eq_sum, moneyFlowToAlloc, ← hbuyer_sat i]
    exact Finset.sum_congr rfl fun g _ => mul_div_cancel₀ (f g i) (hp g).ne'

/-- **Lemma 5.2 (allocation recovery)** ([Vazirani2007], Section 5.3.1, p. 109): if both source and
sink cuts are min-cuts in `N(p)` at positive prices `p`, any maximum flow `F` in `N(p)` induces
a market equilibrium allocation. -/
theorem isEquilibrium_of_isMaxRealFlow [DecidableEq I] [DecidableEq G]
    {M : LinearFisherMarket I G} {p : G → ℝ} (hp : ∀ g, 0 < p g)
    (hbuyer : ∀ i, ∃ g, 0 < M.utility i g) (hgood : ∀ g, ∃ i, 0 < M.utility i g)
    (hsrc : ↑(cutWeight (M.equalityNetwork p) ({.source} : Finset (FlowVertex I G))) =
      minRealCutBetween (M.equalityNetwork p) .source .sink)
    (hsink : ↑(cutWeight (M.equalityNetwork p)
        (Finset.univ \ ({.sink} : Finset (FlowVertex I G)))) =
      minRealCutBetween (M.equalityNetwork p) .source .sink)
    {F : FlowVertex I G × FlowVertex I G → ℝ}
    (hF : IsFeasibleRealFlow (M.equalityNetwork p) .source .sink F)
    (hFmax : IsMaxRealFlow (M.equalityNetwork p) .source .sink (realNetOut F .source)) :
    M.IsEquilibrium (moneyFlowToAlloc (ofRealFlow F) p) p := by
  have hval_eq :=
    (isMaxRealFlow_minRealCutBetween (M.equalityNetwork_nonneg fun g => (hp g).le) (by simp)).mp
      hFmax
  obtain ⟨hf_bip, -, -, hval_sum⟩ := isBipFlow_ofRealFlow hF
  have hf := (isEqualityFlow_iff_isBipFlow M p (ofRealFlow F)).2 hf_bip
  exact isEquilibrium_moneyFlowToAlloc hp hbuyer hgood hf.1 hf.2.1
    ((Finset.sum_eq_sum_iff_of_le fun g _ => hf.2.2.1 g).1
      (by rw [← hval_sum, WithTop.coe_injective (hval_eq.trans hsrc.symm),
        cutWeight_equalityNetwork_source]) · (Finset.mem_univ _))
    ((Finset.sum_eq_sum_iff_of_le fun i _ => hf.2.2.2 i).1
      (by rw [Finset.sum_comm, ← hval_sum, WithTop.coe_injective (hval_eq.trans hsink.symm),
        cutWeight_equalityNetwork_sink]) · (Finset.mem_univ _))

/-- **Lemma 5.2 (equilibrium price test)** ([Vazirani2007], Section 5.3.1, p. 109): positive prices
`p` are equilibrium prices iff both source and sink cuts are minimum `s`–`t` cuts in `N(p)`. -/
theorem exists_isEquilibrium_iff_minCut [DecidableEq I] [DecidableEq G]
    {M : LinearFisherMarket I G} {p : G → ℝ} (hp : ∀ g, 0 < p g)
    (hbuyer : ∀ i, ∃ g, 0 < M.utility i g) (hgood : ∀ g, ∃ i, 0 < M.utility i g) :
    (∃ x : I → G → ℝ, M.IsEquilibrium x p) ↔
      ↑(cutWeight (M.equalityNetwork p) ({.source} : Finset (FlowVertex I G))) =
        minRealCutBetween (M.equalityNetwork p) .source .sink ∧
      ↑(cutWeight (M.equalityNetwork p) (Finset.univ \ ({.sink} : Finset (FlowVertex I G)))) =
        minRealCutBetween (M.equalityNetwork p) .source .sink := by
  have hW_nn := M.equalityNetwork_nonneg fun g => (hp g).le
  refine ⟨fun ⟨x, heq⟩ => ?_, fun ⟨hsrc, hsink⟩ =>
    let ⟨F, hF, hFmax⟩ := exists_isMaxRealFlow hW_nn .source .sink
    ⟨moneyFlowToAlloc (ofRealFlow F) p,
      isEquilibrium_of_isMaxRealFlow hp hbuyer hgood hsrc hsink hF hFmax⟩⟩
  obtain ⟨-, hx_nn, hclear, hexp, hmax⟩ := (isEquilibrium_iff_bangPerBuck hbuyer hgood).1 heq
  let f : G → I → ℝ := fun g i => p g * x i g
  have hF := isFeasibleRealFlow_toRealFlow
    (fun g _ => mul_nonneg (hp g).le (M.supply_nonneg g)) (fun i _ => M.budget_nonneg i)
    ((isEqualityFlow_iff_isBipFlow M p f).1
      ⟨fun g i => mul_nonneg (hp g).le (hx_nn i g),
        fun g i hpos => hmax i g (pos_of_mul_pos_right hpos (hp g).le),
        fun g => by simp only [f, ← Finset.mul_sum, hclear g, le_rfl],
        fun i => by simp only [f, ← expenditure_eq_sum, hexp i, le_rfl]⟩)
  have hle_min : ↑(realNetOut (toRealFlow f) .source) ≤
      minRealCutBetween (M.equalityNetwork p) .source .sink :=
    (le_minRealCutBetween_iff _ _).mpr fun _ hs ht =>
      WithTop.coe_le_coe.mpr (hF.realNetOut_le_cutWeight hs ht)
  have hval_src : realNetOut (toRealFlow f) .source =
      cutWeight (M.equalityNetwork p) ({.source} : Finset (FlowVertex I G)) := by
    simp only [realNetOut_toRealFlow, cutWeight_equalityNetwork_source, f, ← Finset.mul_sum, hclear]
  have hval_sink : realNetOut (toRealFlow f) .source =
      cutWeight (M.equalityNetwork p) (Finset.univ \ ({.sink} : Finset (FlowVertex I G))) := by
    rw [realNetOut_toRealFlow, Finset.sum_comm, cutWeight_equalityNetwork_sink]
    simp only [f, ← expenditure_eq_sum, hexp]
  exact ⟨le_antisymm (hval_src ▸ hle_min)
      (minRealCutBetween_le_cutWeight _ (Finset.mem_singleton_self _) (by simp)),
    le_antisymm (hval_sink ▸ hle_min) (minRealCutBetween_le_cutWeight _ (by simp) (by simp))⟩

end EqualityNetwork

/-! ### Section 5.6: Tight sets, the Invariant, Lemma 5.3, and the maximal tight set -/

section TightSets

variable {I G : Type*} [Fintype I]

/-- Equality-subgraph neighborhood `Γ(S)` of goods `S ⊆ G` ([Vazirani2007], Section 5.6, p. 111). -/
@[expose] noncomputable def buyerNeighborhood (M : LinearFisherMarket I G) (p : G → ℝ)
    (S : Finset G) : Finset I :=
  bipNbr Finset.univ (fun g i => M.IsEqualityEdge p i g) S

/-- Membership characterization of `M.buyerNeighborhood p S`. -/
@[scoped grind =] theorem mem_buyerNeighborhood {M : LinearFisherMarket I G} {p : G → ℝ}
    {S : Finset G} {i : I} :
    i ∈ M.buyerNeighborhood p S ↔ ∃ g ∈ S, M.IsEqualityEdge p i g := by
  simp [buyerNeighborhood, mem_bipNbr]

/-- Restricting the ambient buyer set to `M.buyerNeighborhood p A` preserves `Γ(S)` for `S ⊆ A`. -/
theorem bipNbr_sub_eq_buyerNeighborhood {M : LinearFisherMarket I G}
    {p : G → ℝ} {A S : Finset G} (hSA : S ⊆ A) :
    bipNbr (M.buyerNeighborhood p A) (fun g i => M.IsEqualityEdge p i g) S =
      M.buyerNeighborhood p S := by
  ext i
  grind

/-- Total money value `∑ g ∈ S, p g * M.supply g` of goods `S` ([Vazirani2007], Section 5.6). -/
@[expose] def goodValue (M : LinearFisherMarket I G) (p : G → ℝ) (S : Finset G) : ℝ :=
  ∑ g ∈ S, p g * M.supply g

/-- Total money budget `∑ i ∈ T, M.budget i` of buyers `T` ([Vazirani2007], Section 5.6). -/
@[expose] def budgetSum (M : LinearFisherMarket I G) (T : Finset I) : ℝ :=
  ∑ i ∈ T, M.budget i

/-- A subset `S` is **tight** at prices `p` if `M.goodValue p S = M.budgetSum (Γ(S))`. -/
@[expose] def IsTightSet (M : LinearFisherMarket I G) (p : G → ℝ) (S : Finset G) : Prop :=
  M.goodValue p S = M.budgetSum (M.buyerNeighborhood p S)

variable [Fintype G]

/-- **The Invariant** ([Vazirani2007], Section 5.6, p. 111): the source cut is a min-cut in `N(p)`.
-/
@[expose] def SatisfiesInvariant [DecidableEq I] [DecidableEq G] (M : LinearFisherMarket I G)
    (p : G → ℝ) : Prop :=
  ↑(cutWeight (M.equalityNetwork p) ({.source} : Finset (FlowVertex I G))) =
    minRealCutBetween (M.equalityNetwork p) .source .sink

/-- **Lemma 5.3** ([Vazirani2007], Section 5.6, p. 111): for `p ≥ 0`, `N(p)` satisfies the
Invariant iff `M.goodValue p S ≤ M.budgetSum (M.buyerNeighborhood p S)` for every `S : Finset G`.
-/
theorem satisfiesInvariant_iff [DecidableEq I] [DecidableEq G] {M : LinearFisherMarket I G}
    {p : G → ℝ} (hp : ∀ g, 0 ≤ p g) :
    M.SatisfiesInvariant p ↔
      ∀ S : Finset G, M.goodValue p S ≤ M.budgetSum (M.buyerNeighborhood p S) := by
  simpa only [SatisfiesInvariant, equalityNetwork, goodValue, budgetSum, buyerNeighborhood,
    Finset.subset_univ, forall_true_left] using
    source_minCut_bipCap_iff (A := Finset.univ) (B := Finset.univ)
      (a := fun g => p g * M.supply g) (b := M.budget) (E := fun g i => M.IsEqualityEdge p i g)
      (fun g _ => mul_nonneg (hp g) (M.supply_nonneg g)) (fun i _ => M.budget_nonneg i)

omit [Fintype G] in
private theorem budgetSum_buyerNeighborhood_union_add_inter_le [DecidableEq G]
    (M : LinearFisherMarket I G) (p : G → ℝ) (S₁ S₂ : Finset G) :
    M.budgetSum (M.buyerNeighborhood p (S₁ ∪ S₂)) +
        M.budgetSum (M.buyerNeighborhood p (S₁ ∩ S₂)) ≤
      M.budgetSum (M.buyerNeighborhood p S₁) + M.budgetSum (M.buyerNeighborhood p S₂) := by
  classical
  simp only [budgetSum, buyerNeighborhood, bipNbr_union]
  rw [← Finset.sum_union_inter (s₁ := bipNbr Finset.univ (fun g i => M.IsEqualityEdge p i g) S₁)]
  exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg (bipNbr_inter_subset _ _ S₁ S₂)
    fun i _ _ => M.budget_nonneg i)

/-- Under the Invariant, tight sets are closed under union and intersection
([Vazirani2007], Section 5.8, p. 115). -/
theorem isTightSet_union_and_inter [DecidableEq I] [DecidableEq G] {M : LinearFisherMarket I G}
    {p : G → ℝ} (hp : ∀ g, 0 ≤ p g) (hinv : M.SatisfiesInvariant p) {S₁ S₂ : Finset G}
    (h₁ : M.IsTightSet p S₁) (h₂ : M.IsTightSet p S₂) :
    M.IsTightSet p (S₁ ∪ S₂) ∧ M.IsTightSet p (S₁ ∩ S₂) := by
  have hall := (satisfiesInvariant_iff hp).1 hinv
  have hval : M.goodValue p (S₁ ∪ S₂) + M.goodValue p (S₁ ∩ S₂) =
      M.goodValue p S₁ + M.goodValue p S₂ := Finset.sum_union_inter
  have hnbr := budgetSum_buyerNeighborhood_union_add_inter_le M p S₁ S₂
  unfold IsTightSet at h₁ h₂ ⊢
  exact ⟨by linarith [hall (S₁ ∪ S₂), hall (S₁ ∩ S₂)], by linarith [hall (S₁ ∪ S₂), hall (S₁ ∩ S₂)]⟩

omit [Fintype G] in
/-- Under a scaled Invariant `x * p(S) ≤ m(Γ(S))` on subsets of `A`, any finite union of tight
subsets of `A` is tight. -/
theorem scaled_tight_biUnion [DecidableEq G] {M : LinearFisherMarket I G} {p : G → ℝ}
    {A : Finset G} {x : ℝ}
    (hall : ∀ S ⊆ A, x * M.goodValue p S ≤ M.budgetSum (M.buyerNeighborhood p S))
    {F : Finset (Finset G)}
    (hF : ∀ S ∈ F, S ⊆ A ∧ x * M.goodValue p S = M.budgetSum (M.buyerNeighborhood p S)) :
    F.biUnion id ⊆ A ∧
      x * M.goodValue p (F.biUnion id) = M.budgetSum (M.buyerNeighborhood p (F.biUnion id)) := by
  induction F using Finset.induction_on with
  | empty => simp [goodValue, budgetSum, buyerNeighborhood, bipNbr_empty]
  | @insert S F _ ih =>
    obtain ⟨hSA, hSt⟩ := hF S (Finset.mem_insert_self S F)
    obtain ⟨hFA, hFt⟩ := ih fun T hT => hF T (Finset.mem_insert_of_mem hT)
    simp only [Finset.biUnion_insert, id_eq]
    have hval : M.goodValue p (S ∪ F.biUnion id) + M.goodValue p (S ∩ F.biUnion id) =
        M.goodValue p S + M.goodValue p (F.biUnion id) := Finset.sum_union_inter
    exact ⟨Finset.union_subset hSA hFA,
      by linarith [congrArg (x * ·) hval,
        budgetSum_buyerNeighborhood_union_add_inter_le M p S (F.biUnion id),
        hall _ (Finset.union_subset hSA hFA),
        hall _ ((Finset.inter_subset_left (s₂ := F.biUnion id)).trans hSA)]⟩

/-- The union of all tight sets at prices `p` ([Vazirani2007], Section 5.8, p. 115). -/
noncomputable def maximalTightSet [DecidableEq G] (M : LinearFisherMarket I G)
    (p : G → ℝ) : Finset G :=
  open scoped Classical in (Finset.univ.filter fun S : Finset G => M.IsTightSet p S).biUnion id

/-- Under the Invariant at nonnegative prices, `M.maximalTightSet p` is itself tight. -/
theorem isTightSet_maximalTightSet [DecidableEq I] [DecidableEq G] {M : LinearFisherMarket I G}
    {p : G → ℝ} (hp : ∀ g, 0 ≤ p g) (hinv : M.SatisfiesInvariant p) :
    M.IsTightSet p (M.maximalTightSet p) := by
  classical
  have hall := (satisfiesInvariant_iff hp).1 hinv
  simpa [IsTightSet, maximalTightSet] using
    (scaled_tight_biUnion (M := M) (p := p) (A := Finset.univ) (x := 1)
      (fun S _ => by simpa using hall S)
      (F := Finset.univ.filter fun S : Finset G => M.IsTightSet p S)
      fun S hS => ⟨Finset.subset_univ S, by simpa [IsTightSet] using (Finset.mem_filter.1 hS).2⟩).2

/-- Every tight set is contained in `M.maximalTightSet p`. -/
theorem subset_maximalTightSet [DecidableEq G] {M : LinearFisherMarket I G} {p : G → ℝ}
    {S : Finset G} (hS : M.IsTightSet p S) : S ⊆ M.maximalTightSet p := by
  classical
  intro g hg
  exact Finset.mem_biUnion.2 ⟨S, Finset.mem_filter.2 ⟨Finset.mem_univ S, hS⟩, hg⟩

/-- Under the Invariant at `p ≥ 0`, every maximum equality flow saturates every good. -/
theorem IsMaxEqualityFlow.sum_buyer_eq [DecidableEq I] [DecidableEq G] {M : LinearFisherMarket I G}
    {p : G → ℝ} (hp : ∀ g, 0 ≤ p g) (hinv : M.SatisfiesInvariant p)
    {f : G → I → ℝ} (hf : M.IsMaxEqualityFlow p f) (g : G) :
    ∑ i : I, f g i = p g * M.supply g := by
  have hW_nn := M.equalityNetwork_nonneg hp
  obtain ⟨F, hF, hFmax⟩ := exists_isMaxRealFlow hW_nn .source .sink
  obtain ⟨hf0_bip, -, -, hFval⟩ := isBipFlow_ofRealFlow hF
  have hval_eq : flowValue (ofRealFlow F) = ∑ g' : G, p g' * M.supply g' := by
    have hnet := (isMaxRealFlow_minRealCutBetween hW_nn (by simp)).mp hFmax
    rw [← cutWeight_equalityNetwork_source M p,
      WithTop.coe_injective (hinv.trans hnet.symm), hFval]
    rfl
  exact (Finset.sum_eq_sum_iff_of_le fun g' _ => hf.1.2.2.1 g').1
    (le_antisymm (Finset.sum_le_sum fun g' _ => hf.1.2.2.1 g')
      (hval_eq ▸ hf.2 _ ((isEqualityFlow_iff_isBipFlow M p _).2 hf0_bip))) g (Finset.mem_univ g)

end TightSets

/-! ### Section 5.7: Balanced flows, Lemma 5.4, and Theorem 5.5 -/

section BalancedFlows

variable {I G : Type*} [Fintype I] [Fintype G]

/-- Buyer `i`'s surplus money `M.budget i - ∑ g, f g i` ([Vazirani2007], Section 5.7). -/
@[expose] def surplus (M : LinearFisherMarket I G) (f : G → I → ℝ) (i : I) : ℝ :=
  M.budget i - ∑ g : G, f g i

/-- Squared `ℓ₂` norm `∑ i, (M.surplus f i) ^ 2` of the surplus vector ([Vazirani2007], Sec. 5.7).
-/
@[expose] def surplusSqNorm (M : LinearFisherMarket I G) (f : G → I → ℝ) : ℝ :=
  ∑ i : I, (M.surplus f i) ^ 2

/-- A **balanced flow** in `N(p)` ([Vazirani2007], Section 5.7, p. 112): a feasible equality flow
minimizing `surplusSqNorm M f`. -/
@[expose] def IsBalancedFlow (M : LinearFisherMarket I G) (p : G → ℝ) (f : G → I → ℝ) : Prop :=
  M.IsEqualityFlow p f ∧ ∀ f', M.IsEqualityFlow p f' → M.surplusSqNorm f ≤ M.surplusSqNorm f'

/-- Minimizing `surplusSqNorm` is equivalent to minimizing `Real.sqrt (surplusSqNorm)`. -/
theorem isBalancedFlow_iff_sqrt {M : LinearFisherMarket I G} {p : G → ℝ} {f : G → I → ℝ} :
    M.IsBalancedFlow p f ↔
      M.IsEqualityFlow p f ∧
        ∀ f', M.IsEqualityFlow p f' →
          Real.sqrt (M.surplusSqNorm f) ≤ Real.sqrt (M.surplusSqNorm f') :=
  and_congr_right fun _ => forall_congr' fun _ => imp_congr_right fun _ =>
    (Real.sqrt_le_sqrt_iff (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm

/-- **Residual reachability in `R(f) - {s, t}`** ([Vazirani2007], Section 5.7, p. 112). -/
@[expose] def ResidualReachable (M : LinearFisherMarket I G) (p : G → ℝ)
    (f : G → I → ℝ) (j i : I) : Prop :=
  Relation.ReflTransGen (fun u v => ∃ g : G, 0 < f g u ∧ M.IsEqualityEdge p v g) j i

/-- **Property 1 of balanced flows** ([Vazirani2007], Section 5.7, p. 112): no residual path in
`R(f) - {s, t}` goes from strictly smaller surplus to strictly larger surplus. -/
@[expose] def SatisfiesPropertyOne (M : LinearFisherMarket I G) (p : G → ℝ)
    (f : G → I → ℝ) : Prop :=
  ∀ j i : I, M.surplus f j < M.surplus f i → ¬ M.ResidualReachable p f j i

end BalancedFlows

end Cslib.GameTheory.Market.LinearFisherMarket
