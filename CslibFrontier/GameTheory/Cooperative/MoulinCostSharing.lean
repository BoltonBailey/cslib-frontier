/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import CslibFrontier.GameTheory.Cooperative.Basic
public import CslibFrontier.GameTheory.Mechanism.SingleParameter
public import Mathlib.Data.Finset.Piecewise
public import Mathlib.Logic.Relation
public import Mathlib.Order.Bounds.Defs
import Cslib.Foundations.Relation.Preserves
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cross-monotonic cost-sharing schemes, Moulin's mechanism, and submodular games

This module formalizes group-strategyproof cost-sharing mechanisms and primal-dual water-filling on
submodular cost-sharing games ([JainMahdian2007], Sections 15.3 and 15.4.1; Moulin 1999; Dutta and
Ray 1989):

1. **Cost-sharing schemes and cross-monotonicity** (`CostSharingScheme`, `IsBudgetBalanced`,
   `IsCrossMonotone`, [JainMahdian2007], Definitions 15.12 and 15.13) and **Proposition 15.14**
   (`CostSharingScheme.inApproxCore_univ`, `CostSharingScheme.inCore_univ`): every `γ`-budget-
   balanced cross-monotonic scheme induces an allocation in the `γ`-core on the grand coalition.
2. **Moulin's mechanism `moulinMechanism`** (Figure 15.2) and **Proposition 15.15**: synchronous
   iterative pruning `S_{k+1} = {i ∈ S_k | ξ(S_k, i) ≤ b_i}` reaches the unique largest willing
   coalition `S*` (`IsGreatest {S | ∀ i ∈ S, ξ(S, i) ≤ b_i}`); as a derived order-independence
   result (`moulinServiced_eq_of_validPruning`), any finite path of valid partial deletions
   terminating at a willing coalition reaches the same `S*`.
3. **Theorem 15.16 (Moulin 1999)**: if `ξ` is cross-monotone and `γ`-budget-balanced (with
   nonnegative shares for No Positive Transfers), `moulinMechanism ξ` is **group-strategyproof**
   (`moulinMechanism_isGroupStrategyproof`), `γ`-budget-balanced, and satisfies Voluntary
   Participation and Consumer Sovereignty.
4. **Submodular cost-sharing games and `SubmodularCostShare`** ([JainMahdian2007], Definition 15.17,
   Lemma 15.18, Corollary 15.19, Figure 15.3, and **Theorem 15.20**): tight-set uncrossing, the
   unique maximal tight set `maximalTightSet`, and the primal-dual water-filling scheme
   `submodularCostShareScheme`, proved `1`-budget-balanced, nonnegative, and cross-monotone (hence
   yielding a `1`-budget-balanced group-strategyproof Moulin mechanism).

## Main definitions

* `Cslib.GameTheory.CostSharingScheme`: cost-sharing scheme `ξ : Finset A → A → ℝ` with `0` outside
  the serviced coalition ([JainMahdian2007], Definition 15.12).
* `Cslib.GameTheory.CostSharingScheme.IsBudgetBalanced`,
  `Cslib.GameTheory.CostSharingScheme.IsCrossMonotone`,
  `Cslib.GameTheory.CostSharingScheme.IsNonneg`: budget balance and cross-monotonicity
  ([JainMahdian2007], Definitions 15.12 and 15.13).
* `Cslib.GameTheory.CostSharingMechanism`: binary-service cost-sharing mechanism `(serviced,
  payment)`, bridged to `Cslib.GameTheory.SingleParameter.Mechanism` via
  `CostSharingMechanism.toSingleParameterMechanism`.
* `Cslib.GameTheory.CostSharingMechanism.NoPositiveTransfers`,
  `Cslib.GameTheory.CostSharingMechanism.VoluntaryParticipation`,
  `Cslib.GameTheory.CostSharingMechanism.ConsumerSovereignty`,
  `Cslib.GameTheory.CostSharingMechanism.IsBudgetBalanced`,
  `Cslib.GameTheory.CostSharingMechanism.IsGroupStrategyproof`: mechanism axioms of
  [JainMahdian2007], Section 15.3.
* `Cslib.GameTheory.CostSharingScheme.moulinStep`,
  `Cslib.GameTheory.CostSharingScheme.moulinServiced`,
  `Cslib.GameTheory.CostSharingScheme.ValidPruningStep`,
  `Cslib.GameTheory.CostSharingScheme.moulinMechanism`: Moulin's iterative-pruning mechanism
  ([JainMahdian2007], Figure 15.2).
* `Cslib.GameTheory.CostSharingGame.IsSubmodular`,
  `Cslib.GameTheory.CostSharingGame.IsTight`,
  `Cslib.GameTheory.CostSharingGame.maximalTightSet`,
  `Cslib.GameTheory.CostSharingGame.submodularCostShareScheme`: submodular games and the Dutta–Ray /
  Jain–Vazirani primal-dual algorithm `SubmodularCostShare` ([JainMahdian2007], Section 15.4.1,
  Figure 15.3).

## Main results

* `Cslib.GameTheory.CostSharingScheme.inApproxCore_univ`,
  `Cslib.GameTheory.CostSharingScheme.inCore_univ`: **Proposition 15.14** of [JainMahdian2007].
* `Cslib.GameTheory.CostSharingScheme.isGreatest_isWilling_moulinServiced`,
  `Cslib.GameTheory.CostSharingScheme.moulinServiced_eq_of_validPruning`: **Proposition 15.15** of
  [JainMahdian2007] and derived order-independence of valid pruning paths.
* `Cslib.GameTheory.CostSharingScheme.moulinMechanism_isGroupStrategyproof`,
  `Cslib.GameTheory.CostSharingScheme.moulinMechanism_isBudgetBalanced`,
  `Cslib.GameTheory.CostSharingScheme.moulinMechanism_voluntaryParticipation`,
  `Cslib.GameTheory.CostSharingScheme.moulinMechanism_consumerSovereignty`,
  `Cslib.GameTheory.CostSharingScheme.moulinMechanism_noPositiveTransfers`: **Theorem 15.16** of
  [JainMahdian2007] (Moulin 1999).
* `Cslib.GameTheory.CostSharingGame.IsTight.union`,
  `Cslib.GameTheory.CostSharingGame.IsTight.inter`,
  `Cslib.GameTheory.CostSharingGame.isGreatest_maximalTightSet`: **Lemma 15.18** (with derived
  intersection companion `IsTight.inter`) and **Corollary 15.19** of [JainMahdian2007].
* `Cslib.GameTheory.CostSharingGame.submodularCostShareScheme_isCrossMonotone`,
  `Cslib.GameTheory.CostSharingGame.submodularCostShareScheme_isBudgetBalanced`,
  `Cslib.GameTheory.CostSharingGame.submodularCostShareScheme_isNonneg`: **Theorem 15.20** of
  [JainMahdian2007].

## References

* [JainMahdian2007]
-/

public section

namespace Cslib.GameTheory

/-! ## Cost-sharing schemes and cross-monotonicity -/

/-- A **cost-sharing scheme** ([JainMahdian2007], Definition 15.12) assigns to each finite serviced
coalition `S : Finset A` a cost-share vector `share S : A → ℝ` charging `0` to agents outside `S`.
-/
@[ext]
structure CostSharingScheme (A : Type*) where
  /-- Cost share `share S i` charged to agent `i` when `S` is the serviced coalition. -/
  share : Finset A → A → ℝ
  /-- Agents outside `S` pay `0`. -/
  share_eq_zero_of_not_mem : ∀ ⦃S : Finset A⦄ ⦃i : A⦄, i ∉ S → share S i = 0

namespace CostSharingScheme

variable {A : Type*}

/-- Every cost share is nonnegative. -/
@[expose] def IsNonneg (ξ : CostSharingScheme A) : Prop :=
  ∀ (S : Finset A) (i : A), 0 ≤ ξ.share S i

/-- A cost-sharing scheme `ξ` is **`γ`-budget-balanced** with respect to `G` ([JainMahdian2007],
Definition 15.12) if `γ * G.cost S ≤ ∑ i ∈ S, ξ.share S i ≤ G.cost S` for every coalition `S`. -/
@[expose] def IsBudgetBalanced (ξ : CostSharingScheme A) (G : CostSharingGame A) (γ : ℝ) : Prop :=
  ∀ S : Finset A, γ * G.cost S ≤ ∑ i ∈ S, ξ.share S i ∧ ∑ i ∈ S, ξ.share S i ≤ G.cost S

@[simp]
theorem isBudgetBalanced_one_iff (ξ : CostSharingScheme A) (G : CostSharingGame A) :
    ξ.IsBudgetBalanced G 1 ↔ ∀ S : Finset A, ∑ i ∈ S, ξ.share S i = G.cost S := by
  simp only [IsBudgetBalanced, one_mul]
  exact ⟨fun h S => le_antisymm (h S).2 (h S).1, fun h S => ⟨(h S).ge, (h S).le⟩⟩

/-- A cost-sharing scheme `ξ` is **cross-monotone** ([JainMahdian2007], Definition 15.13) if no
member's cost share increases as the serviced coalition grows:
`S ⊆ T → i ∈ S → ξ.share T i ≤ ξ.share S i`. -/
@[expose] def IsCrossMonotone (ξ : CostSharingScheme A) : Prop :=
  ∀ ⦃S T : Finset A⦄, S ⊆ T → ∀ ⦃i : A⦄, i ∈ S → ξ.share T i ≤ ξ.share S i

/-- Equivalence with the union formulation `ξ(i, S ∪ T) ≤ ξ(i, S)` of [JainMahdian2007],
Definition 15.13. -/
theorem isCrossMonotone_iff_union [DecidableEq A] (ξ : CostSharingScheme A) :
    ξ.IsCrossMonotone ↔ ∀ (S T : Finset A), ∀ i ∈ S, ξ.share (S ∪ T) i ≤ ξ.share S i := by
  refine ⟨fun h S T i hi => h Finset.subset_union_left hi, fun h S T hST i hi => ?_⟩
  have hU : S ∪ T = T := Finset.union_eq_right.2 hST
  exact hU ▸ h S T i hi

/-- Cross-monotonicity criterion by single-element insertion: `ξ` is cross-monotone if adding one
new agent never increases any existing member's cost share. -/
theorem IsCrossMonotone.of_insert [DecidableEq A] {ξ : CostSharingScheme A}
    (h : ∀ ⦃S : Finset A⦄ ⦃j : A⦄, j ∉ S → ∀ ⦃i : A⦄, i ∈ S →
      ξ.share (insert j S) i ≤ ξ.share S i) :
    ξ.IsCrossMonotone := by
  intro S T hST i hi
  rw [← Finset.sdiff_union_of_subset hST]
  induction T \ S using Finset.induction_on with
  | empty => simp
  | insert j D _ ih =>
    rw [Finset.insert_union]
    by_cases hj : j ∈ D ∪ S
    · simpa [Finset.insert_eq_of_mem hj] using ih
    · exact (h hj (Finset.mem_union_right D hi)).trans ih

/-- **Proposition 15.14** ([JainMahdian2007], p. 393): if `ξ` is `γ`-budget-balanced for `G` and
cross-monotone, then `ξ.share Finset.univ` lies in the `γ`-core of `G`. -/
theorem inApproxCore_univ [Fintype A] {ξ : CostSharingScheme A} {G : CostSharingGame A} {γ : ℝ}
    (hbb : ξ.IsBudgetBalanced G γ) (hcm : ξ.IsCrossMonotone) :
    G.InApproxCore γ (ξ.share Finset.univ) := by
  refine ⟨hbb Finset.univ, fun S => ?_⟩
  calc
    ∑ i ∈ S, ξ.share Finset.univ i ≤ ∑ i ∈ S, ξ.share S i :=
      Finset.sum_le_sum fun i hi => hcm (Finset.subset_univ S) hi
    _ ≤ G.cost S := (hbb S).2

/-- Exact-budget-balance specialization of **Proposition 15.14** (`γ = 1`). -/
theorem inCore_univ [Fintype A] {ξ : CostSharingScheme A} {G : CostSharingGame A}
    (hbb : ξ.IsBudgetBalanced G 1) (hcm : ξ.IsCrossMonotone) :
    G.InCore (ξ.share Finset.univ) :=
  (G.inApproxCore_one_iff _).1 (ξ.inApproxCore_univ hbb hcm)

end CostSharingScheme

/-! ## Binary cost-sharing mechanisms and Moulin's mechanism -/

/-- A sealed-bid **cost-sharing mechanism** ([JainMahdian2007], Section 15.3, p. 392) elicits a bid
profile `b : A → ℝ` and selects a serviced coalition `serviced b : Finset A` together with payments
`payment b : A → ℝ`. -/
structure CostSharingMechanism (A : Type*) where
  /-- Set of agents receiving the service under bid profile `b`. -/
  serviced : (A → ℝ) → Finset A
  /-- Payment charged to each agent under bid profile `b`. -/
  payment : (A → ℝ) → A → ℝ

namespace CostSharingMechanism

variable {A : Type*}

/-- Embed a binary cost-sharing mechanism into `Cslib.GameTheory.SingleParameter.Mechanism` with
indicator allocation `1` on `serviced b` and `0` outside. -/
def toSingleParameterMechanism [DecidableEq A] (M : CostSharingMechanism A) :
    SingleParameter.Mechanism A where
  allocation b i := if i ∈ M.serviced b then 1 else 0
  payment := M.payment

@[simp]
theorem toSingleParameterMechanism_allocation [DecidableEq A] (M : CostSharingMechanism A)
    (b : A → ℝ) (i : A) :
    M.toSingleParameterMechanism.allocation b i = if i ∈ M.serviced b then 1 else 0 := by
  rfl

@[simp]
theorem toSingleParameterMechanism_payment [DecidableEq A] (M : CostSharingMechanism A)
    (b : A → ℝ) :
    M.toSingleParameterMechanism.payment b = M.payment b := by
  rfl

/-- Quasilinear utility `u_i q_i - p_i` of agent `i` with true value `u i` under bid profile `b`
([JainMahdian2007], Section 15.3, p. 391). -/
def utility [DecidableEq A] (M : CostSharingMechanism A) (u b : A → ℝ) (i : A) : ℝ :=
  (if i ∈ M.serviced b then u i else 0) - M.payment b i

theorem utility_eq [DecidableEq A] (M : CostSharingMechanism A) (u b : A → ℝ) (i : A) :
    M.utility u b i = (if i ∈ M.serviced b then u i else 0) - M.payment b i := by
  rfl

@[simp]
theorem toSingleParameterMechanism_utility [DecidableEq A] (M : CostSharingMechanism A)
    (u b : A → ℝ) (i : A) :
    M.toSingleParameterMechanism.utility i (u i) b = M.utility u b i := by
  simp only [SingleParameter.Mechanism.utility, toSingleParameterMechanism, utility, mul_ite,
    mul_one, mul_zero]

/-- **No Positive Transfers (NPT)** ([JainMahdian2007], p. 392): payments are always nonnegative. -/
@[expose] def NoPositiveTransfers (M : CostSharingMechanism A) : Prop :=
  ∀ (b : A → ℝ) (i : A), 0 ≤ M.payment b i

/-- **Voluntary Participation (VP)** ([JainMahdian2007], p. 392): unserviced agents pay `0`, and
serviced agents pay at most their bid. -/
@[expose] def VoluntaryParticipation (M : CostSharingMechanism A) : Prop :=
  (∀ (b : A → ℝ) (i : A), i ∉ M.serviced b → M.payment b i = 0) ∧
    ∀ (b : A → ℝ) (i : A), i ∈ M.serviced b → M.payment b i ≤ b i

/-- Voluntary Participation implies truthful individual rationality `0 ≤ M.utility u u i`. -/
theorem VoluntaryParticipation.utility_truthful_nonneg [DecidableEq A]
    {M : CostSharingMechanism A} (hvp : M.VoluntaryParticipation) (u : A → ℝ) (i : A) :
    0 ≤ M.utility u u i := by
  simp only [utility]
  by_cases hi : i ∈ M.serviced u
  · simp only [hi, ↓reduceIte, sub_nonneg]
    exact hvp.2 u i hi
  · simp only [hi, ↓reduceIte, hvp.1 u i hi, sub_self, le_rfl]

/-- Under Voluntary Participation, unserviced agents pay `0`, so the total payment across all
agents equals the sum of payments over `M.serviced b`. -/
theorem VoluntaryParticipation.sum_payment_eq_sum_serviced [Fintype A]
    {M : CostSharingMechanism A} (hvp : M.VoluntaryParticipation) (b : A → ℝ) :
    ∑ i : A, M.payment b i = ∑ i ∈ M.serviced b, M.payment b i :=
  (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hvp.1 b i hi).symm

/-- **Consumer Sovereignty (CS)** ([JainMahdian2007], p. 392): every agent `i` has a bid `bStar`
guaranteeing service regardless of the other agents' bids. -/
@[expose] def ConsumerSovereignty [DecidableEq A] (M : CostSharingMechanism A) : Prop :=
  ∀ i : A, ∃ bStar : ℝ, ∀ b : A → ℝ, i ∈ M.serviced (Function.update b i bStar)

/-- **`γ`-Budget Balance** of a cost-sharing mechanism ([JainMahdian2007], p. 392): the total
payment collected across all agents lies between `γ * G.cost (serviced b)` and
`G.cost (serviced b)`. -/
@[expose] def IsBudgetBalanced [Fintype A] (M : CostSharingMechanism A) (G : CostSharingGame A)
    (γ : ℝ) : Prop :=
  ∀ b : A → ℝ,
    γ * G.cost (M.serviced b) ≤ ∑ i : A, M.payment b i ∧
      ∑ i : A, M.payment b i ≤ G.cost (M.serviced b)

/-- **Group-Strategyproofness (GSP)** ([JainMahdian2007], Section 15.3, p. 392): for every
coalition `C`, true valuation profile `u`, and joint misreport `C.piecewise z u`, if every member
of `C` is weakly better off (`utility u u i ≤ utility u (C.piecewise z u) i`), then every member
of `C` receives the exact same utility (`utility u (C.piecewise z u) i = utility u u i`). -/
@[expose] def IsGroupStrategyproof [DecidableEq A] (M : CostSharingMechanism A) : Prop :=
  ∀ (u z : A → ℝ) (C : Finset A),
    (∀ i ∈ C, M.utility u u i ≤ M.utility u (C.piecewise z u) i) →
      ∀ i ∈ C, M.utility u (C.piecewise z u) i = M.utility u u i

/-- Equivalent Pareto-deviation formulation of `IsGroupStrategyproof`: no coalition `C` can
misreport so that every member is weakly happier and at least one member is strictly happier
([JainMahdian2007], p. 392; cf. `Cslib.GameTheory.CostGame.IsStrongNash`). -/
theorem isGroupStrategyproof_iff_not_beneficial [DecidableEq A] (M : CostSharingMechanism A) :
    M.IsGroupStrategyproof ↔
      ∀ (u z : A → ℝ) (C : Finset A),
        ¬ ((∀ i ∈ C, M.utility u u i ≤ M.utility u (C.piecewise z u) i) ∧
          ∃ i ∈ C, M.utility u u i < M.utility u (C.piecewise z u) i) := by
  refine ⟨fun h u z C ⟨hle, i, hi, hlt⟩ => hlt.ne' (h u z C hle i hi), fun h u z C hle i hi => ?_⟩
  refine le_antisymm ?_ (hle i hi)
  by_contra hlt
  exact h u z C ⟨hle, i, hi, lt_of_not_ge hlt⟩

/-- Group-strategyproofness implies unilateral dominant-strategy truthfulness (`IsDSIC` on
`toSingleParameterMechanism`, and in fact over all real profiles). -/
theorem IsGroupStrategyproof.isDSIC [DecidableEq A] {M : CostSharingMechanism A}
    (hgsp : M.IsGroupStrategyproof) : M.toSingleParameterMechanism.IsDSIC := by
  intro i b v _ _
  let u : A → ℝ := Function.update b i v
  have hb : b = ({i} : Finset A).piecewise b u := by
    ext j
    by_cases hj : j = i <;> simp [Finset.piecewise, u, hj]
  change M.toSingleParameterMechanism.utility i v b ≤ M.toSingleParameterMechanism.utility i v u
  rw [← Function.update_self i v b, toSingleParameterMechanism_utility,
    toSingleParameterMechanism_utility]
  by_contra hlt
  have hgt : M.utility u u i < M.utility u (({i} : Finset A).piecewise b u) i := by
    simpa [← hb] using lt_of_not_ge hlt
  exact hgt.ne' (hgsp u b {i}
    (fun j hj => by simpa [Finset.mem_singleton.1 hj] using hgt.le) i (Finset.mem_singleton_self i))

end CostSharingMechanism

namespace CostSharingScheme

section Moulin

variable {A : Type*}

/-- Coalition `S` is **willing** at bid profile `b` if every member `i ∈ S` bids at least its cost
share `ξ.share S i` ([JainMahdian2007], Proposition 15.15). -/
@[expose] def IsWilling (ξ : CostSharingScheme A) (b : A → ℝ) (S : Finset A) : Prop :=
  ∀ i ∈ S, ξ.share S i ≤ b i

theorem isWilling_empty (ξ : CostSharingScheme A) (b : A → ℝ) : ξ.IsWilling b ∅ := by
  simp [IsWilling]

/-- If `ξ` is cross-monotone, willing coalitions are closed under binary union ([JainMahdian2007],
proof of Proposition 15.15, p. 393). -/
theorem IsWilling.union [DecidableEq A] {ξ : CostSharingScheme A} (hcm : ξ.IsCrossMonotone)
    {b : A → ℝ} {S₁ S₂ : Finset A} (h₁ : ξ.IsWilling b S₁) (h₂ : ξ.IsWilling b S₂) :
    ξ.IsWilling b (S₁ ∪ S₂) := by
  intro i hi
  rcases Finset.mem_union.1 hi with hi₁ | hi₂
  · exact (hcm Finset.subset_union_left hi₁).trans (h₁ i hi₁)
  · exact (hcm Finset.subset_union_right hi₂).trans (h₂ i hi₂)

/-- One synchronous pruning step `S ↦ {i ∈ S | ξ(i, S) ≤ b_i}` of Moulin's mechanism
([JainMahdian2007], Figure 15.2). -/
noncomputable def moulinStep (ξ : CostSharingScheme A) (b : A → ℝ) (S : Finset A) :
    Finset A :=
  S.filter (fun i => ξ.share S i ≤ b i)

@[simp]
theorem mem_moulinStep (ξ : CostSharingScheme A) (b : A → ℝ) (S : Finset A) (i : A) :
    i ∈ ξ.moulinStep b S ↔ i ∈ S ∧ ξ.share S i ≤ b i :=
  Finset.mem_filter

theorem moulinStep_subset (ξ : CostSharingScheme A) (b : A → ℝ) (S : Finset A) :
    ξ.moulinStep b S ⊆ S :=
  Finset.filter_subset _ S

theorem moulinStep_eq_self_iff (ξ : CostSharingScheme A) (b : A → ℝ) (S : Finset A) :
    ξ.moulinStep b S = S ↔ ξ.IsWilling b S := by
  simp only [moulinStep, Finset.filter_eq_self, IsWilling]

private theorem iterate_shrinking_fixed {f : Finset A → Finset A} (hf : ∀ S, f S ⊆ S) :
    ∀ (k : ℕ) (S : Finset A), S.card ≤ k → f (f^[k] S) = f^[k] S
  | 0, S, hcard => by
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hcard)]
    exact Finset.subset_empty.1 (hf ∅)
  | k + 1, S, hcard => by
    by_cases heq : f S = S
    · rw [Function.iterate_fixed heq, heq]
    · have hlt : (f S).card < S.card := Finset.card_lt_card (ssubset_of_subset_of_ne (hf S) heq)
      rw [Function.iterate_succ_apply]
      exact iterate_shrinking_fixed hf k (f S) (Nat.le_of_lt_succ (hlt.trans_le hcard))

/-- Serviced coalition returned by Moulin's mechanism `M_ξ` ([JainMahdian2007], Figure 15.2):
iteratively prune `{i ∈ S | ξ(i, S) ≤ b_i}` from `Finset.univ` until convergence (at most
`Fintype.card A` rounds). -/
noncomputable def moulinServiced [Fintype A] (ξ : CostSharingScheme A) (b : A → ℝ) :
    Finset A :=
  (ξ.moulinStep b)^[Fintype.card A] Finset.univ

theorem moulinStep_moulinServiced [Fintype A] (ξ : CostSharingScheme A) (b : A → ℝ) :
    ξ.moulinStep b (ξ.moulinServiced b) = ξ.moulinServiced b :=
  iterate_shrinking_fixed (ξ.moulinStep_subset b) (Fintype.card A) Finset.univ
    (by rw [Finset.card_univ])

theorem isWilling_moulinServiced [Fintype A] (ξ : CostSharingScheme A) (b : A → ℝ) :
    ξ.IsWilling b (ξ.moulinServiced b) :=
  (ξ.moulinStep_eq_self_iff b _).1 (ξ.moulinStep_moulinServiced b)

/-- A valid asynchronous/partial pruning step removes any subset of agents currently unwilling to
pay their share at `S`: `{i ∈ S | ξ(i, S) ≤ b_i} ⊆ S' ⊆ S`. -/
@[expose] def ValidPruningStep (ξ : CostSharingScheme A) (b : A → ℝ) (S S' : Finset A) : Prop :=
  ξ.moulinStep b S ⊆ S' ∧ S' ⊆ S

theorem validPruningStep_moulinStep (ξ : CostSharingScheme A) (b : A → ℝ) (S : Finset A) :
    ξ.ValidPruningStep b S (ξ.moulinStep b S) :=
  ⟨Finset.Subset.refl _, ξ.moulinStep_subset b S⟩

private theorem subset_of_isWilling_of_validPruning {ξ : CostSharingScheme A}
    (hcm : ξ.IsCrossMonotone) {b : A → ℝ} {W S S' : Finset A}
    (hW : ξ.IsWilling b W) (hWS : W ⊆ S) (hstep : ξ.ValidPruningStep b S S') :
    W ⊆ S' := by
  intro i hiW
  refine hstep.1 (Finset.mem_filter.2 ⟨hWS hiW, ?_⟩)
  exact (hcm hWS hiW).trans (hW i hiW)

private theorem subset_of_isWilling_reflTransGen {ξ : CostSharingScheme A}
    (hcm : ξ.IsCrossMonotone) {b : A → ℝ} {W S₀ Q : Finset A}
    (hW : ξ.IsWilling b W) (hWS₀ : W ⊆ S₀)
    (hpath : Relation.ReflTransGen (ξ.ValidPruningStep b) S₀ Q) : W ⊆ Q :=
  (Relation.preserves_reflTransGen_iff (r := ξ.ValidPruningStep b) (P := (W ⊆ ·))).mpr
    (fun _ _ hstep hWS => subset_of_isWilling_of_validPruning hcm hW hWS hstep) hpath hWS₀

/-- **Proposition 15.15** ([JainMahdian2007], p. 393): if `ξ` is cross-monotone, `moulinServiced ξ
b` is the unique largest coalition `S` satisfying `∀ i ∈ S, ξ.share S i ≤ b i`. -/
theorem isGreatest_isWilling_moulinServiced [Fintype A] {ξ : CostSharingScheme A}
    (hcm : ξ.IsCrossMonotone) (b : A → ℝ) :
    IsGreatest {S : Finset A | ξ.IsWilling b S} (ξ.moulinServiced b) := by
  refine ⟨ξ.isWilling_moulinServiced b, fun S hS => ?_⟩
  have hiter : ∀ k : ℕ, Relation.ReflTransGen (ξ.ValidPruningStep b) Finset.univ
      ((ξ.moulinStep b)^[k] Finset.univ) := by
    intro k
    induction k with
    | zero => exact .refl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.tail (ξ.validPruningStep_moulinStep b _)
  exact subset_of_isWilling_reflTransGen hcm hS (Finset.subset_univ S) (hiter (Fintype.card A))

/-- Derived order-independence result for iterative pruning (extending [JainMahdian2007],
Proposition 15.15 and Figure 15.2, p. 393, which analyze synchronous rounds): for a cross-monotone
scheme `ξ`, any finite path of valid partial deletions (`ValidPruningStep`) from `Finset.univ` that
terminates at a willing coalition `Q` reaches `ξ.moulinServiced b`. -/
theorem moulinServiced_eq_of_validPruning [Fintype A] {ξ : CostSharingScheme A}
    (hcm : ξ.IsCrossMonotone) {b : A → ℝ} {Q : Finset A}
    (hpath : Relation.ReflTransGen (ξ.ValidPruningStep b) Finset.univ Q)
    (hQ : ξ.IsWilling b Q) :
    Q = ξ.moulinServiced b :=
  le_antisymm
    ((ξ.isGreatest_isWilling_moulinServiced hcm b).2 hQ)
    (subset_of_isWilling_reflTransGen hcm (ξ.isWilling_moulinServiced b)
      (Finset.subset_univ _) hpath)

theorem moulinServiced_mono [Fintype A] {ξ : CostSharingScheme A} (hcm : ξ.IsCrossMonotone)
    {b₁ b₂ : A → ℝ} (hb : b₁ ≤ b₂) :
    ξ.moulinServiced b₁ ⊆ ξ.moulinServiced b₂ :=
  (ξ.isGreatest_isWilling_moulinServiced hcm b₂).2 fun i hi =>
    (ξ.isWilling_moulinServiced b₁ i hi).trans (hb i)

/-- **Moulin's cost-sharing mechanism `M_ξ`** ([JainMahdian2007], Figure 15.2, p. 393): service
`moulinServiced ξ b` and charge each agent `ξ.share (moulinServiced ξ b) i`. -/
noncomputable def moulinMechanism [Fintype A] (ξ : CostSharingScheme A) :
    CostSharingMechanism A where
  serviced := ξ.moulinServiced
  payment b i := ξ.share (ξ.moulinServiced b) i

@[simp]
theorem moulinMechanism_serviced [Fintype A] (ξ : CostSharingScheme A) (b : A → ℝ) :
    ξ.moulinMechanism.serviced b = ξ.moulinServiced b := by
  rfl

@[simp]
theorem moulinMechanism_payment [Fintype A] (ξ : CostSharingScheme A) (b : A → ℝ) (i : A) :
    ξ.moulinMechanism.payment b i = ξ.share (ξ.moulinServiced b) i := by
  rfl

private theorem moulinMechanism_utility_of_mem [Fintype A] [DecidableEq A]
    (ξ : CostSharingScheme A) {u b : A → ℝ} {j : A} (hj : j ∈ ξ.moulinServiced b) :
    ξ.moulinMechanism.utility u b j = u j - ξ.share (ξ.moulinServiced b) j := by
  simp only [CostSharingMechanism.utility, moulinMechanism, hj, ↓reduceIte]

private theorem moulinMechanism_utility_of_notMem [Fintype A] [DecidableEq A]
    (ξ : CostSharingScheme A) {u b : A → ℝ} {j : A} (hj : j ∉ ξ.moulinServiced b) :
    ξ.moulinMechanism.utility u b j = 0 := by
  simp only [CostSharingMechanism.utility, moulinMechanism, hj, ↓reduceIte,
    ξ.share_eq_zero_of_not_mem hj, sub_self]

theorem moulinMechanism_voluntaryParticipation [Fintype A] (ξ : CostSharingScheme A) :
    ξ.moulinMechanism.VoluntaryParticipation :=
  ⟨fun _ _ hi => ξ.share_eq_zero_of_not_mem hi,
   fun b i hi => ξ.isWilling_moulinServiced b i hi⟩

theorem moulinMechanism_noPositiveTransfers [Fintype A] {ξ : CostSharingScheme A}
    (hnn : ξ.IsNonneg) : ξ.moulinMechanism.NoPositiveTransfers :=
  fun b i => hnn (ξ.moulinServiced b) i

theorem moulinMechanism_consumerSovereignty [Fintype A] [DecidableEq A]
    (ξ : CostSharingScheme A) : ξ.moulinMechanism.ConsumerSovereignty := by
  intro i
  refine ⟨(Finset.univ : Finset (Finset A)).sup' Finset.univ_nonempty (fun S => ξ.share S i),
    fun b => ?_⟩
  suffices ∀ k : ℕ, i ∈ (ξ.moulinStep (Function.update b i _))^[k] Finset.univ from
    this (Fintype.card A)
  intro k
  induction k with
  | zero => exact Finset.mem_univ i
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact Finset.mem_filter.2 ⟨ih, by
      rw [Function.update_self]
      exact Finset.le_sup' (fun S : Finset A => ξ.share S i) (Finset.mem_univ _)⟩

/-- **Theorem 15.16 (budget-balance half)** ([JainMahdian2007], p. 394): if `ξ` is
`γ`-budget-balanced for `G`, then `ξ.moulinMechanism` is `γ`-budget-balanced for `G`. -/
theorem moulinMechanism_isBudgetBalanced [Fintype A] {ξ : CostSharingScheme A}
    {G : CostSharingGame A} {γ : ℝ} (hbb : ξ.IsBudgetBalanced G γ) :
    ξ.moulinMechanism.IsBudgetBalanced G γ := fun b => by
  rw [ξ.moulinMechanism_voluntaryParticipation.sum_payment_eq_sum_serviced b]
  exact hbb (ξ.moulinServiced b)

/-- **Theorem 15.16 (Moulin 1999 — group-strategyproofness)** ([JainMahdian2007], p. 394): if `ξ`
is cross-monotone, then `ξ.moulinMechanism` is group-strategyproof. -/
theorem moulinMechanism_isGroupStrategyproof [Fintype A] [DecidableEq A]
    {ξ : CostSharingScheme A} (hcm : ξ.IsCrossMonotone) :
    ξ.moulinMechanism.IsGroupStrategyproof := by
  intro u z C hle
  let b' := C.piecewise z u
  have hvp := ξ.moulinMechanism_voluntaryParticipation
  have hQ'_willing_u : ξ.IsWilling u (ξ.moulinServiced b') := fun j hj => by
    by_cases hjC : j ∈ C
    · have hben := (hvp.utility_truthful_nonneg u j).trans (hle j hjC)
      rw [ξ.moulinMechanism_utility_of_mem hj] at hben
      linarith
    · simpa [b', hjC] using ξ.isWilling_moulinServiced b' j hj
  have hQ'_sub_Q : ξ.moulinServiced b' ⊆ ξ.moulinServiced u :=
    (ξ.isGreatest_isWilling_moulinServiced hcm u).2 hQ'_willing_u
  intro i hiC
  refine le_antisymm ?_ (hle i hiC)
  by_cases hiQ' : i ∈ ξ.moulinServiced b'
  · rw [ξ.moulinMechanism_utility_of_mem hiQ', ξ.moulinMechanism_utility_of_mem (hQ'_sub_Q hiQ')]
    linarith [hcm hQ'_sub_Q hiQ']
  · rw [ξ.moulinMechanism_utility_of_notMem hiQ']
    exact hvp.utility_truthful_nonneg u i

end Moulin

end CostSharingScheme

/-! ## Submodular cost-sharing games and `SubmodularCostShare` (§15.4.1) -/

namespace CostSharingGame

section Submodular

variable {A : Type*} [DecidableEq A]

/-- A cost-sharing game `(A, c)` is **submodular** ([JainMahdian2007], Definition 15.17) if
`c(S ∪ T) + c(S ∩ T) ≤ c(S) + c(T)` for all `S, T`, reusing
`Cslib.Algorithms.Lean.Submodular.IsSubmodular`. -/
abbrev IsSubmodular (G : CostSharingGame A) : Prop :=
  Cslib.Algorithms.Lean.Submodular.IsSubmodular G.cost

/-- Every submodular cost-sharing game is disjointly subadditive (`c(∅) = 0`). -/
theorem IsSubmodular.isSubadditive {G : CostSharingGame A} (hsub : G.IsSubmodular) :
    G.IsSubadditive := by
  intro S₁ S₂ hdisj
  have h := hsub S₁ S₂
  rwa [Finset.disjoint_iff_inter_eq_empty.1 hdisj, G.cost_empty, add_zero] at h

/-- A coalition `S` is **tight** with respect to `α` ([JainMahdian2007], Section 15.4.1, p. 396)
if `∑ j ∈ S, α j = G.cost S`. -/
@[expose] def IsTight (G : CostSharingGame A) (α : A → ℝ) (S : Finset A) : Prop :=
  ∑ j ∈ S, α j = G.cost S

omit [DecidableEq A] in
@[simp]
theorem isTight_empty (G : CostSharingGame A) (α : A → ℝ) : G.IsTight α ∅ := by
  simp [IsTight]

/-- Uncrossing step for **Lemma 15.18** ([JainMahdian2007], p. 396) and its derived intersection
companion: in a submodular game, if `α` is core-feasible on `T` and `S₁, S₂ ⊆ T` are tight, then
both `S₁ ∪ S₂` and `S₁ ∩ S₂` are tight. -/
private theorem isTight_union_and_inter {G : CostSharingGame A} {T S₁ S₂ : Finset A} {α : A → ℝ}
    (hsub : G.IsSubmodular) (hfeas : G.IsCoreFeasibleOn T α)
    (hS₁ : S₁ ⊆ T) (hS₂ : S₂ ⊆ T)
    (ht₁ : G.IsTight α S₁) (ht₂ : G.IsTight α S₂) :
    G.IsTight α (S₁ ∪ S₂) ∧ G.IsTight α (S₁ ∩ S₂) := by
  have hU_le : ∑ j ∈ S₁ ∪ S₂, α j ≤ G.cost (S₁ ∪ S₂) := hfeas (Finset.union_subset hS₁ hS₂)
  have hI_le : ∑ j ∈ S₁ ∩ S₂, α j ≤ G.cost (S₁ ∩ S₂) :=
    hfeas (Finset.inter_subset_left.trans hS₁)
  have hsum : (∑ j ∈ S₁ ∪ S₂, α j) + ∑ j ∈ S₁ ∩ S₂, α j =
      (∑ j ∈ S₁, α j) + ∑ j ∈ S₂, α j := Finset.sum_union_inter
  have hmod : G.cost (S₁ ∪ S₂) + G.cost (S₁ ∩ S₂) ≤ G.cost S₁ + G.cost S₂ := hsub S₁ S₂
  simp only [IsTight] at ht₁ ht₂ ⊢
  exact ⟨by linarith, by linarith⟩

/-- **Lemma 15.18** ([JainMahdian2007], p. 396): in a submodular game, if `α` is core-feasible on
`T` and `S₁, S₂ ⊆ T` are tight, then `S₁ ∪ S₂` is also tight. -/
theorem IsTight.union {G : CostSharingGame A} {T S₁ S₂ : Finset A} {α : A → ℝ}
    (hsub : G.IsSubmodular) (hfeas : G.IsCoreFeasibleOn T α)
    (hS₁ : S₁ ⊆ T) (hS₂ : S₂ ⊆ T)
    (ht₁ : G.IsTight α S₁) (ht₂ : G.IsTight α S₂) :
    G.IsTight α (S₁ ∪ S₂) :=
  (isTight_union_and_inter hsub hfeas hS₁ hS₂ ht₁ ht₂).1

/-- Derived companion to **Lemma 15.18** ([JainMahdian2007], p. 396): under the same hypotheses,
`S₁ ∩ S₂` is also tight. -/
theorem IsTight.inter {G : CostSharingGame A} {T S₁ S₂ : Finset A} {α : A → ℝ}
    (hsub : G.IsSubmodular) (hfeas : G.IsCoreFeasibleOn T α)
    (hS₁ : S₁ ⊆ T) (hS₂ : S₂ ⊆ T)
    (ht₁ : G.IsTight α S₁) (ht₂ : G.IsTight α S₂) :
    G.IsTight α (S₁ ∩ S₂) :=
  (isTight_union_and_inter hsub hfeas hS₁ hS₂ ht₁ ht₂).2

/-- Union of all tight subsets of `T` ([JainMahdian2007], Corollary 15.19). -/
noncomputable def maximalTightSet (G : CostSharingGame A) (T : Finset A) (α : A → ℝ) :
    Finset A :=
  haveI : DecidablePred (G.IsTight α) := Classical.decPred _
  (T.powerset.filter (G.IsTight α)).biUnion id

theorem maximalTightSet_subset (G : CostSharingGame A) (T : Finset A) (α : A → ℝ) :
    G.maximalTightSet T α ⊆ T := by
  classical
  simp only [maximalTightSet]
  refine Finset.biUnion_subset.2 fun S hS => ?_
  exact Finset.mem_powerset.1 (Finset.mem_filter.1 hS).1

/-- **Corollary 15.19** ([JainMahdian2007], p. 396): for a submodular game and core-feasible `α` on
`T`, `maximalTightSet G T α` is itself tight and contains every tight subset of `T`. -/
theorem isGreatest_maximalTightSet {G : CostSharingGame A} {T : Finset A} {α : A → ℝ}
    (hsub : G.IsSubmodular) (hfeas : G.IsCoreFeasibleOn T α) :
    IsGreatest {S : Finset A | S ⊆ T ∧ G.IsTight α S} (G.maximalTightSet T α) := by
  classical
  have hbiUnion : ∀ Q ⊆ T.powerset.filter (G.IsTight α),
      Q.biUnion id ⊆ T ∧ G.IsTight α (Q.biUnion id) := by
    intro Q
    induction Q using Finset.induction_on with
    | empty => exact fun _ => ⟨Finset.empty_subset T, G.isTight_empty α⟩
    | insert S Q _ ih =>
      intro hQP
      obtain ⟨hS_sub, hS_tight⟩ := Finset.mem_filter.1 (hQP (Finset.mem_insert_self S Q))
      obtain ⟨hQ_sub, hQ_tight⟩ := ih ((Finset.subset_insert S Q).trans hQP)
      rw [Finset.mem_powerset] at hS_sub
      rw [Finset.biUnion_insert, id_eq]
      exact ⟨Finset.union_subset hS_sub hQ_sub,
        hS_tight.union hsub hfeas hS_sub hQ_sub hQ_tight⟩
  exact ⟨hbiUnion _ Finset.Subset.rfl, fun S ⟨hST, hSt⟩ =>
    Finset.subset_biUnion_of_mem id (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hST, hSt⟩)⟩

theorem isTight_maximalTightSet {G : CostSharingGame A} {T : Finset A} {α : A → ℝ}
    (hsub : G.IsSubmodular) (hfeas : G.IsCoreFeasibleOn T α) :
    G.IsTight α (G.maximalTightSet T α) :=
  (G.isGreatest_maximalTightSet hsub hfeas).1.2

theorem subset_maximalTightSet_of_isTight {G : CostSharingGame A} {T S : Finset A} {α : A → ℝ}
    (hsub : G.IsSubmodular) (hfeas : G.IsCoreFeasibleOn T α)
    (hST : S ⊆ T) (ht : G.IsTight α S) :
    S ⊆ G.maximalTightSet T α :=
  (G.isGreatest_maximalTightSet hsub hfeas).2 ⟨hST, ht⟩

private theorem nonempty_attach_activeSubsets {T F : Finset A} (hne : (T \ F).Nonempty) :
    ((T.powerset.filter (fun S => (S \ F).Nonempty)).attach).Nonempty := by
  have hmem : T ∈ T.powerset.filter (fun S => (S \ F).Nonempty) :=
    Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.Subset.refl T), hne⟩
  exact ⟨⟨T, hmem⟩, Finset.mem_attach _ _⟩

/-- Minimum rate increment `δ` until a subset `S ⊆ T` with `(S \ F).Nonempty` goes tight when
increasing `α` uniformly on `T \ F`. -/
private noncomputable def nextFreezeDelta (G : CostSharingGame A) (T F : Finset A)
    (hne : (T \ F).Nonempty) (α : A → ℝ) : ℝ :=
  ((T.powerset.filter (fun S => (S \ F).Nonempty)).attach).inf'
    (nonempty_attach_activeSubsets hne)
    (fun x => (G.cost x.val - ∑ j ∈ x.val, α j) / ((x.val \ F).card : ℝ))

private theorem nextFreezeDelta_le (G : CostSharingGame A) {T F S : Finset A}
    (hne : (T \ F).Nonempty) (α : A → ℝ) (hST : S ⊆ T) (hSF : (S \ F).Nonempty) :
    G.nextFreezeDelta T F hne α ≤ (G.cost S - ∑ j ∈ S, α j) / ((S \ F).card : ℝ) :=
  Finset.inf'_le (s := (T.powerset.filter (fun S => (S \ F).Nonempty)).attach)
    (fun x => (G.cost x.val - ∑ j ∈ x.val, α j) / ((x.val \ F).card : ℝ))
    (Finset.mem_attach _ ⟨S, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hST, hSF⟩⟩)

/-- Raising the unfrozen shares `S \ F` of a core-feasible `α` by `nextFreezeDelta` keeps the
coalition `S ⊆ T` feasible. -/
private theorem mul_nextFreezeDelta_le (G : CostSharingGame A) {T F S : Finset A}
    (hne : (T \ F).Nonempty) {α : A → ℝ} (hfeas : G.IsCoreFeasibleOn T α) (hST : S ⊆ T) :
    ((S \ F).card : ℝ) * G.nextFreezeDelta T F hne α ≤ G.cost S - ∑ j ∈ S, α j := by
  rcases (S \ F).eq_empty_or_nonempty with hSF | hSF
  · simpa [hSF] using hfeas hST
  have hcard_pos : (0 : ℝ) < (S \ F).card := by exact_mod_cast Finset.card_pos.2 hSF
  linarith [(le_div_iff₀ hcard_pos).1 (G.nextFreezeDelta_le hne α hST hSF)]

/-- Uniformly raise `α` by `Δ` on the unfrozen agents `T \ F`. -/
private def shiftOn (T F : Finset A) (α : A → ℝ) (Δ : ℝ) : A → ℝ :=
  fun j => if j ∈ T \ F then α j + Δ else α j

/-- Fuel-bounded primal-dual water-filling loop for `SubmodularCostShare` ([JainMahdian2007],
Figure 15.3). Since `maximalTightSet` grows strictly at each step, `T.card` iterations suffice. -/
private noncomputable def submodularCostShareLoop (G : CostSharingGame A) (T : Finset A) :
    ℕ → (A → ℝ) → A → ℝ
  | 0, α => α
  | fuel + 1, α =>
    let F := G.maximalTightSet T α
    if hne : (T \ F).Nonempty then
      submodularCostShareLoop G T fuel (shiftOn T F α (G.nextFreezeDelta T F hne α))
    else α

private theorem submodularCostShareLoop_of_notMem (G : CostSharingGame A) (T : Finset A) :
    ∀ (fuel : ℕ) (α : A → ℝ) (j : A), j ∉ T →
      G.submodularCostShareLoop T fuel α j = α j
  | 0, _, _, _ => rfl
  | fuel + 1, α, j, hj => by
    dsimp only [submodularCostShareLoop]
    split_ifs with hne
    · rw [submodularCostShareLoop_of_notMem G T fuel _ j hj]
      simp [shiftOn, hj]
    · rfl

/-- **Algorithm `SubmodularCostShare`** ([JainMahdian2007], Figure 15.3, pp. 396–397; Dutta and
Ray 1989; Jain and Vazirani 2002): starting from `α = 0`, raise all unfrozen shares `j ∈ T \ F` at
the same unit rate until a new coalition goes tight, freeze the new maximal tight set, and repeat
until `F = T`. -/
private noncomputable def submodularCostShare (G : CostSharingGame A) (T : Finset A) : A → ℝ :=
  G.submodularCostShareLoop T T.card (fun _ => 0)

private structure WaterFillingState (G : CostSharingGame A) (T : Finset A) (α : A → ℝ)
    (t₀ : ℝ) : Prop where
  t₀_nonneg : 0 ≤ t₀
  feasible : G.IsCoreFeasibleOn T α
  zero_outside : ∀ j ∉ T, α j = 0
  nonneg : ∀ j, 0 ≤ α j
  eq_t₀_unfrozen : ∀ j ∈ T \ G.maximalTightSet T α, α j = t₀
  le_t₀_frozen : ∀ j ∈ G.maximalTightSet T α, α j ≤ t₀
  history : ∀ t : ℝ, 0 ≤ t → t < t₀ →
    G.IsCoreFeasibleOn T (fun j => min (α j) t) ∧
      T.filter (fun j => α j ≤ t) = G.maximalTightSet T (fun j => min (α j) t)

private theorem sum_shift_on_sdiff {T F S : Finset A} (hST : S ⊆ T) (α : A → ℝ) (Δ : ℝ) :
    ∑ j ∈ S, shiftOn T F α Δ j = (∑ j ∈ S, α j) + ((S \ F).card : ℝ) * Δ := by
  have hcongr : ∀ j ∈ S, shiftOn T F α Δ j = α j + if j ∈ S \ F then Δ else 0 := fun j hj => by
    by_cases hjF : j ∈ F <;> simp [shiftOn, hjF, hj, hST hj]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_ite_mem,
    Finset.inter_eq_right.2 Finset.sdiff_subset, Finset.sum_const, nsmul_eq_mul]

/-- Shared shift invariant for water-filling: raising unfrozen shares `T \ F` by any `Δ ≤ δ`
preserves core-feasibility and tightness of `F`, and strictly before `δ` keeps the maximal tight
set equal to `F`. -/
private theorem waterFilling_shift_spec {G : CostSharingGame A} {T : Finset A} {α : A → ℝ}
    {t₀ Δ : ℝ} (hsub : G.IsSubmodular) (st : WaterFillingState G T α t₀)
    (hne : (T \ G.maximalTightSet T α).Nonempty)
    (hΔ : Δ ≤ G.nextFreezeDelta T (G.maximalTightSet T α) hne α) :
    let F := G.maximalTightSet T α
    let α' := shiftOn T F α Δ
    G.IsCoreFeasibleOn T α' ∧ F ⊆ G.maximalTightSet T α' ∧
      (Δ < G.nextFreezeDelta T F hne α → G.maximalTightSet T α' = F) := by
  intro F α'
  have hF_sub_T : F ⊆ T := G.maximalTightSet_subset T α
  have hslack (S : Finset A) (hST : S ⊆ T) :
      (∑ j ∈ S, α' j) + ((S \ F).card : ℝ) * (G.nextFreezeDelta T F hne α - Δ) ≤ G.cost S := by
    rw [sum_shift_on_sdiff hST]
    linarith [G.mul_nextFreezeDelta_le hne st.feasible hST]
  have hfeas : G.IsCoreFeasibleOn T α' := fun S hST => by
    linarith [hslack S hST, mul_nonneg (Nat.cast_nonneg (α := ℝ) (S \ F).card) (sub_nonneg.2 hΔ)]
  have hF_sub : F ⊆ G.maximalTightSet T α' :=
    G.subset_maximalTightSet_of_isTight hsub hfeas hF_sub_T
      (by simpa [IsTight, α', sum_shift_on_sdiff hF_sub_T] using
        G.isTight_maximalTightSet hsub st.feasible)
  refine ⟨hfeas, hF_sub, fun hlt => le_antisymm ?_ hF_sub⟩
  by_contra hnot
  have hcard_pos : (0 : ℝ) < (G.maximalTightSet T α' \ F).card := by
    exact_mod_cast Finset.card_pos.2 (Finset.sdiff_nonempty.2 hnot)
  have htight : ∑ j ∈ G.maximalTightSet T α', α' j = G.cost (G.maximalTightSet T α') :=
    G.isTight_maximalTightSet hsub hfeas
  linarith [hslack _ (G.maximalTightSet_subset T α'), mul_pos hcard_pos (sub_pos.2 hlt)]

private theorem waterFilling_step_history {G : CostSharingGame A} {T : Finset A} {α : A → ℝ}
    {t₀ : ℝ} (hsub : G.IsSubmodular) (st : WaterFillingState G T α t₀)
    (hne : (T \ G.maximalTightSet T α).Nonempty)
    {t : ℝ} (ht0 : 0 ≤ t)
    (htt : t < t₀ + G.nextFreezeDelta T (G.maximalTightSet T α) hne α) :
    let F := G.maximalTightSet T α
    let α' := shiftOn T F α (G.nextFreezeDelta T F hne α)
    G.IsCoreFeasibleOn T (fun j => min (α' j) t) ∧
      T.filter (fun j => α' j ≤ t) = G.maximalTightSet T (fun j => min (α' j) t) := by
  intro F α'
  change t < t₀ + G.nextFreezeDelta T F hne α at htt
  have hF_sub_T : F ⊆ T := G.maximalTightSet_subset T α
  rcases lt_or_ge t t₀ with htt₀ | ht₀t
  · have hmin : (fun j => min (α' j) t) = (fun j => min (α j) t) := funext fun j => by
      by_cases hj : j ∈ T \ F
      · simp [α', shiftOn, hj, st.eq_t₀_unfrozen j hj, min_eq_right htt₀.le, min_eq_right htt.le]
      · simp [α', shiftOn, hj]
    have hfilt : T.filter (fun j => α' j ≤ t) = T.filter (fun j => α j ≤ t) :=
      Finset.filter_congr fun j _ => by
        by_cases hj : j ∈ T \ F
        · simp [α', shiftOn, hj, st.eq_t₀_unfrozen j hj, not_le.2 htt, not_le.2 htt₀]
        · simp [α', shiftOn, hj]
    rw [hmin, hfilt]
    exact st.history t ht0 htt₀
  · have hmin : (fun j => min (α' j) t) = shiftOn T F α (t - t₀) := funext fun j => by
      by_cases hj : j ∈ T \ F
      · simp only [α', shiftOn, hj, ↓reduceIte, st.eq_t₀_unfrozen j hj, min_eq_right htt.le]
        ring
      · simp only [α', shiftOn, hj, ↓reduceIte]
        apply min_eq_left
        by_cases hjT : j ∈ T
        · exact (st.le_t₀_frozen j (by simpa [hjT] using hj)).trans ht₀t
        · exact (st.zero_outside j hjT).trans_le ht0
    have hfilt : T.filter (fun j => α' j ≤ t) = F := by
      ext j
      simp only [Finset.mem_filter, α', shiftOn]
      by_cases hjF : j ∈ F
      · have hjTF : j ∉ T \ F := fun h => (Finset.mem_sdiff.1 h).2 hjF
        simp [hjF, hF_sub_T hjF, hjTF, (st.le_t₀_frozen j hjF).trans ht₀t]
      · by_cases hjT : j ∈ T
        · have hjTF : j ∈ T \ F := Finset.mem_sdiff.2 ⟨hjT, hjF⟩
          simp [hjF, hjT, hjTF, st.eq_t₀_unfrozen j hjTF, not_le.2 htt]
        · simp [hjT, hjF]
    obtain ⟨hfeas, _, hmax⟩ := waterFilling_shift_spec hsub st hne (by linarith : t - t₀ ≤ _)
    rw [hmin, hfilt, hmax (by linarith)]
    exact ⟨hfeas, rfl⟩

private theorem waterFilling_step {G : CostSharingGame A} {T : Finset A} {α : A → ℝ} {t₀ : ℝ}
    (hsub : G.IsSubmodular) (st : WaterFillingState G T α t₀)
    (hne : (T \ G.maximalTightSet T α).Nonempty) :
    let F := G.maximalTightSet T α
    let δ := G.nextFreezeDelta T F hne α
    let α' := shiftOn T F α δ
    0 < δ ∧ F ⊂ G.maximalTightSet T α' ∧ WaterFillingState G T α' (t₀ + δ) := by
  intro F δ α'
  obtain ⟨⟨SStar, hSStar_mem⟩, _, hδ_val⟩ :=
    Finset.exists_mem_eq_inf' (nonempty_attach_activeSubsets hne)
      (fun x : {S // S ∈ T.powerset.filter (fun S => (S \ F).Nonempty)} =>
        (G.cost x.val - ∑ j ∈ x.val, α j) / ((x.val \ F).card : ℝ))
  obtain ⟨hSStar_T, hSStar_SF⟩ := Finset.mem_filter.1 hSStar_mem
  rw [Finset.mem_powerset] at hSStar_T
  have hSStar_F : ¬SStar ⊆ F := Finset.sdiff_nonempty.1 hSStar_SF
  have hcard_pos : (0 : ℝ) < (SStar \ F).card := by exact_mod_cast Finset.card_pos.2 hSStar_SF
  have hδ_pos : 0 < δ := by
    rw [show δ = _ from hδ_val]
    exact div_pos (sub_pos.2 ((st.feasible hSStar_T).lt_of_ne fun heq =>
      hSStar_F (G.subset_maximalTightSet_of_isTight hsub st.feasible hSStar_T heq))) hcard_pos
  obtain ⟨hfeas', hF_sub_F', _⟩ := waterFilling_shift_spec hsub st hne le_rfl
  have hSStar_sub_F' : SStar ⊆ G.maximalTightSet T α' :=
    G.subset_maximalTightSet_of_isTight hsub hfeas' hSStar_T <| by
      rw [IsTight, sum_shift_on_sdiff hSStar_T, show δ = _ from hδ_val,
        mul_div_cancel₀ _ hcard_pos.ne']
      ring
  refine ⟨hδ_pos, ssubset_of_subset_not_subset hF_sub_F' fun h => hSStar_F (hSStar_sub_F'.trans h),
    { t₀_nonneg := by linarith [st.t₀_nonneg]
      feasible := hfeas'
      zero_outside := fun j hj => by simp [α', shiftOn, hj, st.zero_outside j hj]
      nonneg := fun j => by
        simp only [α', shiftOn]
        split_ifs <;> linarith [st.nonneg j]
      eq_t₀_unfrozen := fun j hj => by
        have hjTF : j ∈ T \ F := Finset.mem_sdiff.2
          ⟨(Finset.mem_sdiff.1 hj).1, fun hjF => (Finset.mem_sdiff.1 hj).2 (hF_sub_F' hjF)⟩
        simp only [α', shiftOn, hjTF, ↓reduceIte, st.eq_t₀_unfrozen j hjTF]
      le_t₀_frozen := fun j hjF' => by
        simp only [α', shiftOn]
        split_ifs with hjTF
        · linarith [st.eq_t₀_unfrozen j hjTF]
        · linarith [st.le_t₀_frozen j (by simpa [G.maximalTightSet_subset T α' hjF'] using hjTF)]
      history := fun _ ht0 htt => waterFilling_step_history hsub st hne ht0 htt }⟩

private theorem waterFilling_loop_spec {G : CostSharingGame A} {T : Finset A}
    (hsub : G.IsSubmodular) :
    ∀ (fuel : ℕ) {α : A → ℝ} {t₀ : ℝ},
      WaterFillingState G T α t₀ →
      T.card - (G.maximalTightSet T α).card ≤ fuel →
      let αf := G.submodularCostShareLoop T fuel α
      ∃ tf : ℝ, WaterFillingState G T αf tf ∧ G.maximalTightSet T αf = T
  | 0, α, t₀, st, hfuel =>
    ⟨t₀, st, (Finset.eq_of_subset_of_card_le (G.maximalTightSet_subset T α) (by omega) :)⟩
  | fuel + 1, α, t₀, st, hfuel => by
    dsimp only [submodularCostShareLoop]
    split_ifs with hne
    · obtain ⟨_, hssub, st'⟩ := waterFilling_step hsub st hne
      have hcard_lt := Finset.card_lt_card hssub
      exact waterFilling_loop_spec hsub fuel st' (by omega)
    · exact ⟨t₀, st, (G.maximalTightSet_subset T α).antisymm (by simpa using hne)⟩

private theorem submodularCostShare_waterFilling {G : CostSharingGame A}
    (hsub : G.IsSubmodular) (hnn : G.IsNonneg) (T : Finset A) :
    let α := G.submodularCostShare T
    G.IsCoreFeasibleOn T α ∧ G.IsTight α T ∧ (∀ j ∉ T, α j = 0) ∧ (∀ j, 0 ≤ α j) ∧
      ∀ t : ℝ, 0 ≤ t →
        G.IsCoreFeasibleOn T (fun j => min (α j) t) ∧
          T.filter (fun j => α j ≤ t) = G.maximalTightSet T (fun j => min (α j) t) := by
  have st₀ : WaterFillingState G T (fun _ => 0) 0 :=
    { t₀_nonneg := le_rfl
      feasible := fun S _ => by simp only [Finset.sum_const_zero]; exact hnn S
      zero_outside := fun _ _ => rfl
      nonneg := fun _ => le_rfl
      eq_t₀_unfrozen := fun _ _ => rfl
      le_t₀_frozen := fun _ _ => le_rfl
      history := fun t ht0 htt => absurd htt (not_lt.2 ht0) }
  obtain ⟨tf, stf, hFT⟩ :=
    waterFilling_loop_spec hsub T.card st₀ (Nat.sub_le T.card _)
  change WaterFillingState G T (G.submodularCostShare T) tf at stf
  change G.maximalTightSet T (G.submodularCostShare T) = T at hFT
  set α := G.submodularCostShare T
  have htightT : G.IsTight α T := hFT ▸ G.isTight_maximalTightSet hsub stf.feasible
  refine ⟨stf.feasible, htightT, stf.zero_outside, stf.nonneg, fun t ht0 => ?_⟩
  rcases lt_or_ge t tf with httf | htft
  · exact stf.history t ht0 httf
  · have hle : ∀ j ∈ T, α j ≤ t := fun j hjT =>
      (stf.le_t₀_frozen j (hFT.symm ▸ hjT)).trans htft
    have hmin_eq : (fun j => min (α j) t) = α := funext fun j => min_eq_left <|
      if hjT : j ∈ T then hle j hjT else (stf.zero_outside j hjT).trans_le ht0
    rw [hmin_eq, Finset.filter_true_of_mem hle, hFT]
    exact ⟨stf.feasible, rfl⟩

/-- The cost-sharing scheme defined by `SubmodularCostShare` ([JainMahdian2007], Figure 15.3,
pp. 396–397; Dutta and Ray 1989; Jain and Vazirani 2002): starting from `α = 0`, raise all unfrozen
shares `j ∈ T \ F` at the same unit rate until a new coalition goes tight, freeze the new maximal
tight set, and repeat until `F = T`. -/
noncomputable def submodularCostShareScheme (G : CostSharingGame A) : CostSharingScheme A where
  share := G.submodularCostShare
  share_eq_zero_of_not_mem {T i} hi :=
    G.submodularCostShareLoop_of_notMem T T.card (fun _ => 0) i hi

theorem submodularCostShareScheme_isNonneg {G : CostSharingGame A}
    (hsub : G.IsSubmodular) (hnn : G.IsNonneg) :
    G.submodularCostShareScheme.IsNonneg := fun T i =>
  (G.submodularCostShare_waterFilling hsub hnn T).2.2.2.1 i

/-- `SubmodularCostShare` is `1`-budget-balanced (`∑ i ∈ T, ξ(T, i) = G.cost T` for all `T`,
[JainMahdian2007], p. 396). -/
theorem submodularCostShareScheme_isBudgetBalanced {G : CostSharingGame A}
    (hsub : G.IsSubmodular) (hnn : G.IsNonneg) :
    G.submodularCostShareScheme.IsBudgetBalanced G 1 := by
  rw [CostSharingScheme.isBudgetBalanced_one_iff]
  intro T
  exact (G.submodularCostShare_waterFilling hsub hnn T).2.1

/-- **Theorem 15.20** ([JainMahdian2007], pp. 396–397; Dutta and Ray 1989; Jain and Vazirani 2002):
for any nonnegative submodular cost-sharing game `G`, the cost-sharing scheme defined by
`SubmodularCostShare` is **cross-monotone**. -/
theorem submodularCostShareScheme_isCrossMonotone {G : CostSharingGame A}
    (hsub : G.IsSubmodular) (hnn : G.IsNonneg) :
    G.submodularCostShareScheme.IsCrossMonotone := by
  intro T₁ T₂ hT₁₂ i hiT₁
  set α₁ := G.submodularCostShare T₁
  set α₂ := G.submodularCostShare T₂
  obtain ⟨_, _, _, hnn₁, hhist₁⟩ := G.submodularCostShare_waterFilling hsub hnn T₁
  obtain ⟨_, _, _, _, hhist₂⟩ := G.submodularCostShare_waterFilling hsub hnn T₂
  set t := α₁ i
  obtain ⟨hfeas₁, hF₁_eq⟩ := hhist₁ t (hnn₁ i)
  obtain ⟨hfeas₂, hF₂_eq⟩ := hhist₂ t (hnn₁ i)
  set α₁t : A → ℝ := fun j => min (α₁ j) t
  set α₂t : A → ℝ := fun j => min (α₂ j) t
  set F₁ := T₁.filter (fun j => α₁ j ≤ t)
  set F₂ := T₂.filter (fun j => α₂ j ≤ t)
  have hF₁_tight : ∑ j ∈ F₁, α₁t j = G.cost F₁ :=
    hF₁_eq.symm ▸ G.isTight_maximalTightSet hsub hfeas₁
  have hF₂_tight : ∑ j ∈ F₂, α₂t j = G.cost F₂ :=
    hF₂_eq.symm ▸ G.isTight_maximalTightSet hsub hfeas₂
  have hF₁_sub_T₁ : F₁ ⊆ T₁ := Finset.filter_subset _ T₁
  have hsdiff_le : ∑ j ∈ F₁ \ F₂, α₁t j ≤ ∑ j ∈ F₁ \ F₂, α₂t j :=
    Finset.sum_le_sum fun j hj => by
      obtain ⟨hjF₁, hjF₂⟩ := Finset.mem_sdiff.1 hj
      have hgt : t < α₂ j :=
        not_le.1 fun hle => hjF₂ (Finset.mem_filter.2 ⟨hT₁₂ (hF₁_sub_T₁ hjF₁), hle⟩)
      simp only [α₁t, α₂t, min_eq_right hgt.le, min_le_right]
  have hU_sub_T₂ : F₁ ∪ F₂ ⊆ T₂ :=
    Finset.union_subset (hF₁_sub_T₁.trans hT₁₂) (Finset.filter_subset _ T₂)
  have hU_tight : G.IsTight α₂t (F₁ ∪ F₂) := by
    have hsplit₁ : ∑ j ∈ F₁, α₁t j = (∑ j ∈ F₁ \ F₂, α₁t j) + ∑ j ∈ F₁ ∩ F₂, α₁t j := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter F₁ F₂), Finset.sdiff_union_inter]
    have hsplit₂ : ∑ j ∈ F₁ ∪ F₂, α₂t j = (∑ j ∈ F₁ \ F₂, α₂t j) + ∑ j ∈ F₂, α₂t j := by
      rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_self_eq_union]
    rw [IsTight]
    linarith [hfeas₂ hU_sub_T₂,
      hfeas₁ (Finset.inter_subset_left (s₁ := F₁) (s₂ := F₂) |>.trans hF₁_sub_T₁), hsub F₁ F₂]
  have hU_sub_F₂ : F₁ ∪ F₂ ⊆ F₂ :=
    (G.subset_maximalTightSet_of_isTight hsub hfeas₂ hU_sub_T₂ hU_tight).trans hF₂_eq.symm.subset
  exact (Finset.mem_filter.1 (hU_sub_F₂ (Finset.subset_union_left
    (Finset.mem_filter.2 ⟨hiT₁, le_rfl⟩)))).2

end Submodular

end CostSharingGame

end Cslib.GameTheory
