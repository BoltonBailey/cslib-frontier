/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.InterdomainRouting.GaoRexford
public import CslibFrontier.GameTheory.Mechanism.Indirect
public import CslibFrontier.GameTheory.Strategic.StrongNash
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Policy Consistency, Local Optimality, and Incentive-Compatible BGP Routing

This module formalizes the mechanism-design theory of interdomain routing and distributed
mechanisms from [FeigenbaumSchapiraShenker2007], Chapter 14 (§14.2.1, pp. 366–367; §14.3,
pp. 374–379; Exercises 14.6–14.7, p. 384), building directly on `StablePaths.lean`,
`GaoRexford.lean`, `CslibFrontier/GameTheory/Mechanism/Indirect.lean`, and
`CslibFrontier/GameTheory/Strategic/StrongNash.lean`:

1. **Distributed mechanisms and collusion-proof ex-post Nash** ([FeigenbaumSchapiraShenker2007],
   Definitions 14.4–14.5, pp. 375–376):
   - `DistributedMechanism ι Θ Act Ω` pairs an outcome map `g : (∀ i, Act i) → Ω` with a prescribed
     strategy profile `s^M : ∀ i, Θ i → Act i`, bridging directly to `IncompleteInfoGame`
     (`toIncompleteInfoGame`), `IncompleteInfoGame.IsExPostNash` (`IsExPostNash`), and
     `CostGame.IsStrongNash` (`IsCollusionProofExPostNash`, `IsKCollusionProofExPostNash`).
   - **Two-group replicated distributed VCG with a central enforcer** (§14.2.1, pp. 366–367):
     for any DSIC and IR mechanism `M` (in particular `Mechanism.vcg`), partitioning agents into
     two nonempty computation groups that cross-check outcomes makes honest execution an ex-post
     Nash equilibrium (`replicatedMechanism_isExPostNash`), whereas honest execution is **not** a
     dominant-strategy equilibrium (`not_replicatedMechanism_isDominantStrategy`).
2. **Relation-based dispute-wheel equivalence** ([FeigenbaumSchapiraShenker2007], Definition 14.3,
   p. 374):
   - Defines `SPP.SubpathRel` (`⊖₁`), `SPP.StrictPrefRel` (`⊖₂`), and their reflexive-transitive
     closure `SPP.DisputeRel` (`⊘`), and proves exact equivalence
     `SPP.noDisputeWheelRel_iff_isEmpty_disputeWheel`:
     `NoDisputeWheelRel S ↔ IsEmpty (DisputeWheel S)`.
3. **Real route valuations, policy consistency, local optimality, and Theorem 14.7**
   ([FeigenbaumSchapiraShenker2007], §14.3.2–14.3.3, Definition 14.6, Theorem 14.7, Lemma 14.8,
   Remarks 14.9–14.10, pp. 374–379):
   - `RouteValuation S` attaches real nonnegative valuations `val : V → Option (List V) → ℝ`
     agreeing with `S.rank` on permitted paths (with constructor `SPP.ofValuation` from any
     next-hop-strict real valuation function).
   - `SPP.IsPolicyConsistent` and `RouteValuation.IsPolicyConsistent` (Definition 14.6,
     pp. 377–378).
   - **Lemma 14.8** (`SPP.isLocallyOptimal_of_isStable_of_isPolicyConsistent`,
     `SPP.existsUnique_isStable_locallyOptimal_of_isEmpty_disputeWheel`): under no dispute wheel,
     policy consistency, suffix-closedness, and preference-monotone extension closure (both of
     which are *proved* automatically for unrestricted simple paths and for Gao–Rexford
     valley-free paths), BGP converges to a unique stable assignment that is **locally optimal**
     (every AS receives its highest-valued permitted route) and hence globally social-welfare
     maximizing. The proof peels common prefixes to the first diverging hop so that `SPP.strict`
     suffices even when same-next-hop valuation ties occur (Footnote 6, p. 374).
   - **Remark 14.9** (`SPP.subinstance`): removing arbitrary non-destination nodes and links
     preserves dispute-wheel freeness, Gao–Rexford conditions, policy consistency, and local
     optimality.
   - **Theorem 14.7 and Remark 14.10** (`bgpPolicyMechanism`,
     `bgpPolicyMechanism_isDeviationProof`, `bgpPolicyMechanism_isCollusionProofExPostNash`):
     under Gao–Rexford + policy consistency (and more generally no dispute wheel + policy
     consistency), BGP without monetary transfers converges to the unique social-welfare-maximizing
     route allocation and is deviation-proof and collusion-proof ex-post Nash against strategic
     route-filtering and preference-misreporting coalitions.
4. **Witnesses and exercises** (Figure 14.5, p. 377; Exercises 14.6–14.7, p. 384):
   - `suboptimalGaoRexford`: 5-node Gao–Rexford family (Figure 14.5) whose unique BGP outcome
     achieves social welfare `3` while a confluent tree achieves `3 + α`, failing policy
     consistency.
   - `RouteValuation.isPolicyConsistent_of_nextHop` and
     `RouteValuation.isPolicyConsistent_of_metric` (Exercise 14.6).
   - `nonGaoRexfordInstance` (Exercise 14.7): 3-node dispute-wheel-free instance with commercial
     labels violating Gao–Rexford `PreferCustomer`.

## Main definitions

* `Cslib.GameTheory.DistributedMechanism`: distributed mechanism `d^M = (Σ, g, s^M)`
  ([FeigenbaumSchapiraShenker2007], Definition 14.4, p. 375).
* `Cslib.GameTheory.DistributedMechanism.IsExPostNash`,
  `Cslib.GameTheory.DistributedMechanism.IsCollusionProofExPostNash`,
  `Cslib.GameTheory.DistributedMechanism.IsKCollusionProofExPostNash`,
  `Cslib.GameTheory.DistributedMechanism.IsDeviationProof`: equilibrium notions for distributed
  mechanisms (Definition 14.5, pp. 375–376).
* `Cslib.GameTheory.replicatedMechanism`: two-group replicated distributed mechanism with central
  enforcer (§14.2.1, pp. 366–367).
* `Cslib.GameTheory.InterdomainRouting.SPP.SubpathRel`,
  `Cslib.GameTheory.InterdomainRouting.SPP.StrictPrefRel`,
  `Cslib.GameTheory.InterdomainRouting.SPP.DisputeRel`,
  `Cslib.GameTheory.InterdomainRouting.SPP.NoDisputeWheelRel`: relation-based dispute-wheel
  formulation (Definition 14.3, p. 374).
* `Cslib.GameTheory.InterdomainRouting.RouteValuation`,
  `Cslib.GameTheory.InterdomainRouting.SPP.ofValuation`: real-valued route valuations.
* `Cslib.GameTheory.InterdomainRouting.SPP.IsPolicyConsistent`,
  `Cslib.GameTheory.InterdomainRouting.RouteValuation.IsPolicyConsistent`: policy consistency
  (Definition 14.6, pp. 377–378).
* `Cslib.GameTheory.InterdomainRouting.SPP.subinstance`: induced subinstance after deleting nodes
  and/or links (Remark 14.9, p. 379).
* `Cslib.GameTheory.InterdomainRouting.bgpPolicyMechanism`: BGP distributed routing mechanism with
  strategic import-filtering and preference-misreporting actions (Theorem 14.7, p. 378).
* `Cslib.GameTheory.InterdomainRouting.suboptimalGaoRexford`: 5-node Gao–Rexford suboptimal
  welfare family (Figure 14.5, p. 377).
* `Cslib.GameTheory.InterdomainRouting.nonGaoRexfordInstance`: 3-node dispute-wheel-free
  non-Gao–Rexford witness (Exercise 14.7, p. 384).

## Main results

* `Cslib.GameTheory.replicatedMechanism_isExPostNash`,
  `Cslib.GameTheory.replicatedMechanism_vcg_isExPostNash`,
  `Cslib.GameTheory.not_replicatedMechanism_isDominantStrategy`: §14.2.1 distributed VCG
  replication is ex-post Nash (for VCG and any DSIC IR mechanism) but not a dominant-strategy
  equilibrium.
* `Cslib.GameTheory.InterdomainRouting.SPP.noDisputeWheelRel_iff_isEmpty_disputeWheel`:
  Definition 14.3 relation-based no-dispute-wheel condition is equivalent to
  `IsEmpty (DisputeWheel S)`.
* `Cslib.GameTheory.InterdomainRouting.GaoRexfordConditions.isExtensionMonotone_of_valleyFree`:
  Gao–Rexford valley-freeness and prefer-customer imply preference-monotone extension closure.
* `Cslib.GameTheory.InterdomainRouting.SPP.isLocallyOptimal_of_isStable_of_isPolicyConsistent`,
  `SPP.existsUnique_isStable_locallyOptimal_of_isEmpty_disputeWheel`:
  **Lemma 14.8** (local optimality and unique convergence).
* `Cslib.GameTheory.InterdomainRouting.SPP.subinstance_isEmpty_disputeWheel`,
  `Cslib.GameTheory.InterdomainRouting.GaoRexfordConditions.subinstance`,
  `Cslib.GameTheory.InterdomainRouting.SPP.subinstance_isPolicyConsistent`: **Remark 14.9**
  (hereditary preservation on subinstances).
* `GaoRexfordConditions.exists_converges_locallyOptimal_welfareMax`,
  `Cslib.GameTheory.InterdomainRouting.bgpPolicyMechanism_isDeviationProof`,
  `Cslib.GameTheory.InterdomainRouting.bgpPolicyMechanism_isCollusionProofExPostNash`:
  **Theorem 14.7** and **Remark 14.10** (Gao–Rexford + policy consistency ⇒ BGP converges to the
  unique social-welfare-maximizing route allocation in deviation-proof and collusion-proof ex-post
  Nash equilibrium without payments).
* `Cslib.GameTheory.InterdomainRouting.suboptimalGaoRexford_welfare_gap`: Figure 14.5 welfare
  suboptimality (`3` vs. `3 + α`).
* `Cslib.GameTheory.InterdomainRouting.RouteValuation.isPolicyConsistent_of_nextHop`,
  `Cslib.GameTheory.InterdomainRouting.RouteValuation.isPolicyConsistent_of_metric`:
  **Exercise 14.6** (next-hop and metric policies satisfy policy consistency).
* `Cslib.GameTheory.InterdomainRouting.nonGaoRexfordInstance_isEmpty_disputeWheel`,
  `Cslib.GameTheory.InterdomainRouting.not_preferCustomer_nonGaoRexfordInstance`:
  **Exercise 14.7**.

## References

* [J. Feigenbaum, M. Schapira, S. Shenker, *Distributed Algorithmic Mechanism
  Design*][FeigenbaumSchapiraShenker2007]
* [L. Gao, J. Rexford, *Stable Internet routing without global coordination*][GaoRexford2001]
* [T. G. Griffin, F. B. Shepherd, G. Wilfong, *The stable paths problem and interdomain
  routing*][GriffinShepherdWilfong2002]
-/

public section

namespace Cslib.GameTheory

open Function

/-! ## 1. Distributed mechanisms and collusion-proof ex-post Nash (Defs. 14.4–14.5, §14.2.1) -/

/-- A **distributed mechanism** `d^M = (Act, g, s^M)` ([FeigenbaumSchapiraShenker2007],
Definition 14.4, p. 375): nodes `ι` hold private types `Θ i`, choose computational strategies in
`Act i`, induce outcomes via `outcome : (∀ i, Act i) → Ω`, and are prescribed the strategy profile
`prescribed : ∀ i, Θ i → Act i`. -/
structure DistributedMechanism (ι : Type*) (Θ Act : ι → Type*) (Ω : Type*) where
  /-- The outcome function `g : (∀ i, Act i) → Ω` computed by the mechanism. -/
  outcome : (∀ i, Act i) → Ω
  /-- The prescribed strategy profile `s^M = (s_1^M, …, s_n^M)`, parameterized by private types. -/
  prescribed : ∀ i, Θ i → Act i

namespace DistributedMechanism

variable {ι Ω : Type*} {Θ Act : ι → Type*}

/-- The strict incomplete-information game induced by `d` under private-type utility functions
`u : ∀ i, Ω → Θ i → ℝ` ([FeigenbaumSchapiraShenker2007], §14.3.2, p. 375). -/
def toIncompleteInfoGame (d : DistributedMechanism ι Θ Act Ω) (u : ∀ i, Ω → Θ i → ℝ) :
    IncompleteInfoGame ι Θ Act where
  utility i ti σ := u i (d.outcome σ) ti

@[simp]
theorem toIncompleteInfoGame_utility (d : DistributedMechanism ι Θ Act Ω)
    (u : ∀ i, Ω → Θ i → ℝ) (i : ι) (ti : Θ i) (σ : ∀ j, Act j) :
    (d.toIncompleteInfoGame u).utility i ti σ = u i (d.outcome σ) ti := by
  rfl

section Equilibrium

variable [DecidableEq ι]

/-- Strategy profile `s` is an **ex-post Nash equilibrium** of distributed mechanism `d`
([FeigenbaumSchapiraShenker2007], Definition 14.5, p. 375): at every type profile `θ`, no node `i`
can strictly improve its utility by unilaterally deviating from `s i (θ i)`. -/
@[expose] def IsExPostNash (d : DistributedMechanism ι Θ Act Ω) (u : ∀ i, Ω → Θ i → ℝ)
    (s : ∀ i, Θ i → Act i) : Prop :=
  (d.toIncompleteInfoGame u).IsExPostNash s

/-- Strategy profile `s` is a **collusion-proof ex-post Nash equilibrium** of `d`
([FeigenbaumSchapiraShenker2007], §14.3.2, p. 376): at every type profile `θ`, no coalition `A` has
a joint deviation making at least one member of `A` strictly better off without strictly harming
another member of `A` (i.e., `fun j => s j (θ j)` is a strong Nash equilibrium of the
full-information game at every `θ`). -/
@[expose] def IsCollusionProofExPostNash (d : DistributedMechanism ι Θ Act Ω)
    (u : ∀ i, Ω → Θ i → ℝ) (s : ∀ i, Θ i → Act i) : Prop :=
  ∀ θ : ∀ i, Θ i,
    ((d.toIncompleteInfoGame u).fullInfoCostGame θ).IsStrongNash (fun j => s j (θ j))

/-- Strategy profile `s` is a **`k`-collusion-proof ex-post Nash equilibrium** of `d`: no coalition
of size at most `k` has a beneficial deviation at any type profile `θ`. -/
@[expose] def IsKCollusionProofExPostNash (d : DistributedMechanism ι Θ Act Ω)
    (u : ∀ i, Ω → Θ i → ℝ) (k : ℕ) (s : ∀ i, Θ i → Act i) : Prop :=
  ∀ (θ : ∀ i, Θ i) (A : Finset ι), A.card ≤ k → ∀ σ' : ∀ i, Act i,
    ¬ ((d.toIncompleteInfoGame u).fullInfoCostGame θ).IsBeneficialDeviation
        (fun j => s j (θ j)) A σ'

/-- Strategy profile `s` is **deviation-proof** ([FeigenbaumSchapiraShenker2007], proof of
Theorem 14.7, p. 378): at every type profile `θ`, no coalition `A` can jointly deviate to strictly
improve the utility of **any** agent `i`. -/
@[expose] def IsDeviationProof (d : DistributedMechanism ι Θ Act Ω) (u : ∀ i, Ω → Θ i → ℝ)
    (s : ∀ i, Θ i → Act i) : Prop :=
  ∀ (θ : ∀ i, Θ i) (A : Finset ι) (σ' : ∀ i, Act i) (i : ι),
    u i (d.outcome (A.piecewise σ' (fun j => s j (θ j)))) (θ i) ≤
      u i (d.outcome (fun j => s j (θ j))) (θ i)

theorem IsDeviationProof.isCollusionProofExPostNash {d : DistributedMechanism ι Θ Act Ω}
    {u : ∀ i, Ω → Θ i → ℝ} {s : ∀ i, Θ i → Act i}
    (h : d.IsDeviationProof u s) : d.IsCollusionProofExPostNash u s := by
  intro θ A σ' ⟨_, i, _, hlt⟩
  simp only [IncompleteInfoGame.fullInfoCostGame_cost, toIncompleteInfoGame_utility,
    neg_lt_neg_iff] at hlt
  exact not_lt_of_ge (h θ A σ' i) hlt

theorem IsCollusionProofExPostNash.isKCollusionProofExPostNash
    {d : DistributedMechanism ι Θ Act Ω} {u : ∀ i, Ω → Θ i → ℝ} {s : ∀ i, Θ i → Act i}
    (h : d.IsCollusionProofExPostNash u s) (k : ℕ) :
    d.IsKCollusionProofExPostNash u k s :=
  fun θ A _ σ' => h θ A σ'

theorem IsCollusionProofExPostNash.isExPostNash {d : DistributedMechanism ι Θ Act Ω}
    {u : ∀ i, Ω → Θ i → ℝ} {s : ∀ i, Θ i → Act i}
    (h : d.IsCollusionProofExPostNash u s) : d.IsExPostNash u s :=
  (d.toIncompleteInfoGame u).isExPostNash_iff_forall_isPureNash.mpr fun θ => (h θ).isPureNash

/-- `1`-collusion-proof ex-post Nash equilibrium coincides with ex-post Nash equilibrium. -/
theorem isKCollusionProofExPostNash_one_iff_isExPostNash {d : DistributedMechanism ι Θ Act Ω}
    {u : ∀ i, Ω → Θ i → ℝ} {s : ∀ i, Θ i → Act i} :
    d.IsKCollusionProofExPostNash u 1 s ↔ d.IsExPostNash u s := by
  constructor
  · intro h i θ σi'
    by_contra hlt
    push Not at hlt
    refine h θ {i} (by simp) (Function.update (fun j => s j (θ j)) i σi') ⟨?_, i, by simp, ?_⟩
    · intro j hj
      obtain rfl := Finset.mem_singleton.mp hj
      simp only [IncompleteInfoGame.fullInfoCostGame_cost, toIncompleteInfoGame_utility,
        Finset.piecewise_singleton, Function.update_self, neg_le_neg_iff]
      exact hlt.le
    · simpa only [IncompleteInfoGame.fullInfoCostGame_cost, toIncompleteInfoGame_utility,
        Finset.piecewise_singleton, Function.update_self, neg_lt_neg_iff] using hlt
  · intro h θ A hcard σ' ⟨_, i, hiA, hlt⟩
    have hA : A = {i} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hiA, fun j hj => by
      by_contra hne
      have h2 : 2 ≤ A.card := by
        calc 2 = ({i, j} : Finset ι).card := (Finset.card_pair (Ne.symm hne)).symm
          _ ≤ A.card := Finset.card_le_card
              (Finset.insert_subset hiA (Finset.singleton_subset_iff.mpr hj))
      omega⟩
    subst hA
    simp only [IncompleteInfoGame.fullInfoCostGame_cost, toIncompleteInfoGame_utility,
      Finset.piecewise_singleton, neg_lt_neg_iff] at hlt
    exact not_lt_of_ge (h i θ (σ' i)) hlt

/-- If at every type profile `θ`, `d.outcome (s(θ))` simultaneously maximizes every agent's utility
over all achievable outcomes `Set.range d.outcome`, then `s` is deviation-proof (and hence
collusion-proof ex-post Nash). -/
theorem isDeviationProof_of_forall_max {d : DistributedMechanism ι Θ Act Ω}
    {u : ∀ i, Ω → Θ i → ℝ} {s : ∀ i, Θ i → Act i}
    (hmax : ∀ (θ : ∀ i, Θ i) (σ : ∀ i, Act i) (i : ι),
      u i (d.outcome σ) (θ i) ≤ u i (d.outcome (fun j => s j (θ j))) (θ i)) :
    d.IsDeviationProof u s :=
  fun θ A σ' i => hmax θ (A.piecewise σ' (fun j => s j (θ j))) i

end Equilibrium

end DistributedMechanism

/-! ### Two-group replicated distributed VCG with a central enforcer (§14.2.1, pp. 366–367) -/

section ReplicatedVCG

variable {ι Ω : Type*}

/-- Computational strategy of agent `i` in the two-group replicated distributed mechanism of
[FeigenbaumSchapiraShenker2007], §14.2.1 (pp. 366–367): agent `i` reports a valuation
`report : V i` to the other computation group, and either executes its own group's computation
faithfully (`tamper = none`) or manipulates its group's computed outcome-payment pair
(`tamper = some (o, p)`). -/
structure ReplicatedAction (V : ι → Set (Ω → ℝ)) (i : ι) where
  /-- Reported valuation function in the admitted domain `V i`. -/
  report : V i
  /-- Computational manipulation in agent `i`'s own group (`none` = faithful execution). -/
  tamper : Option (Ω × (ι → ℝ))

/-- Result computed by computation group `g : Bool` in the two-group replicated mechanism: if every
member of group `g` executes faithfully (`tamper = none`), group `g` outputs the mechanism's true
`(outcome, payment)` on the reported profile; otherwise it outputs a tampered pair from some
manipulating member of group `g`. -/
noncomputable def replicatedGroupResult (M : Mechanism ι Ω) (V : ι → Set (Ω → ℝ))
    (group : ι → Bool) (g : Bool) (σ : ∀ i, ReplicatedAction V i) : Ω × (ι → ℝ) := by
  classical
  exact if h : ∃ i, group i = g ∧ (σ i).tamper.isSome then
    ((σ h.choose).tamper).get h.choose_spec.2
  else
    (M.outcome (fun j => (σ j).report.val), M.payment (fun j => (σ j).report.val))

open Classical in
/-- **Two-group replicated distributed mechanism with a central enforcer**
([FeigenbaumSchapiraShenker2007], §14.2.1, pp. 366–367): if the two groups agree on the computed
`(outcome, payment)` pair, the enforcer adopts it (`some (o, p)`); if they disagree, the enforcer
rejects the computation (`none`) and imposes a severe penalty `P` on every agent. -/
noncomputable def replicatedMechanism (M : Mechanism ι Ω) (V : ι → Set (Ω → ℝ))
    (group : ι → Bool) :
    DistributedMechanism ι (fun i => V i) (ReplicatedAction V) (Option (Ω × (ι → ℝ))) where
  outcome σ :=
    let r₀ := replicatedGroupResult M V group false σ
    let r₁ := replicatedGroupResult M V group true σ
    if r₀ = r₁ then some r₀ else none
  prescribed _ v := ⟨v, none⟩

/-- Utility of agent `i` under the central enforcer with disagreement penalty `P`: quasilinear
payoff `v(o) - p i` when the groups agree on `some (o, p)`, and `-P` on disagreement `none`. -/
@[expose] def enforcerUtility (V : ι → Set (Ω → ℝ)) (P : ℝ) (i : ι)
    (out : Option (Ω × (ι → ℝ))) (v : V i) : ℝ :=
  match out with
  | some (o, p) => v.val o - p i
  | none => -P

/-- **Ex-post Nash truthfulness of two-group replicated distributed mechanisms**
([FeigenbaumSchapiraShenker2007], §14.2.1, pp. 366–367): if `M` is DSIC and individually rational
on valuation domains `V`, and `0 ≤ P` (so disagreement penalty `-P ≤ 0`), then faithful execution
`prescribed` is an ex-post Nash equilibrium of `replicatedMechanism M V group`. -/
theorem replicatedMechanism_isExPostNash [DecidableEq ι]
    (M : Mechanism ι Ω) (V : ι → Set (Ω → ℝ)) (group : ι → Bool) (P : ℝ)
    (hDSIC : M.IsDSICOn V) (hIR : M.IsIROn V) (hP : 0 ≤ P) :
    (replicatedMechanism M V group).IsExPostNash (enforcerUtility V P)
      (replicatedMechanism M V group).prescribed := by
  classical
  intro i θ σi'
  let d := replicatedMechanism M V group
  let honest : ∀ j, ReplicatedAction V j := fun j => d.prescribed j (θ j)
  let σ := Function.update honest i σi'
  have hgroup_honest : ∀ g : Bool, replicatedGroupResult M V group g honest =
      (M.outcome (fun j => (θ j).val), M.payment (fun j => (θ j).val)) := by
    intro g
    unfold replicatedGroupResult
    have hno : ¬ ∃ j, group j = g ∧ (honest j).tamper.isSome := by
      rintro ⟨j, _, hj⟩
      simp [honest, d, replicatedMechanism] at hj
    simp only [hno, ↓reduceDIte]
    rfl
  have hout_honest : d.outcome honest =
      some (M.outcome (fun j => (θ j).val), M.payment (fun j => (θ j).val)) := by
    change (if replicatedGroupResult M V group false honest =
        replicatedGroupResult M V group true honest
      then some (replicatedGroupResult M V group false honest) else none) = _
    rw [hgroup_honest false, hgroup_honest true, ite_eq_left rfl]
  have hutil_honest : (d.toIncompleteInfoGame (enforcerUtility V P)).utility i (θ i) honest =
      M.utility i (θ i).val (fun j => (θ j).val) := by
    simp [DistributedMechanism.toIncompleteInfoGame, hout_honest, enforcerUtility,
      Mechanism.utility]
  have hother_no : ¬ ∃ j, group j = !group i ∧ (σ j).tamper.isSome := by
    rintro ⟨j, hjg, hjt⟩
    have hji : j ≠ i := fun h => by subst h; simp at hjg
    simp [σ, Function.update_of_ne hji, honest, d, replicatedMechanism] at hjt
  let b' : ι → Ω → ℝ := fun j => (σ j).report.val
  have hother_res : replicatedGroupResult M V group (!group i) σ =
      (M.outcome b', M.payment b') := by
    unfold replicatedGroupResult
    simp only [hother_no, ↓reduceDIte]
    rfl
  rw [hutil_honest]
  simp only [DistributedMechanism.toIncompleteInfoGame]
  change enforcerUtility V P i (if replicatedGroupResult M V group false σ =
      replicatedGroupResult M V group true σ
    then some (replicatedGroupResult M V group false σ) else none) (θ i) ≤ _
  split_ifs with heq
  · have hpair : replicatedGroupResult M V group false σ = (M.outcome b', M.payment b') := by
      cases hgi : group i
      · rw [heq]
        simpa [hgi] using hother_res
      · simpa [hgi] using hother_res
    rw [hpair]
    simp only [enforcerUtility]
    have hb'_mem : ∀ j, b' j ∈ V j := fun j => (σ j).report.property
    have hupd : Function.update b' i (θ i).val = fun j => (θ j).val := by
      funext j
      rcases eq_or_ne j i with rfl | hji
      · simp
      · simp [b', σ, Function.update_of_ne hji, honest, d, replicatedMechanism]
    simpa only [hupd, Mechanism.utility] using hDSIC i b' (θ i).val hb'_mem (θ i).property
  · simp only [enforcerUtility]
    have hir := hIR i (fun j => (θ j).val) (fun j => (θ j).property)
    linarith

/-- **Distributed VCG via two-group replication** ([FeigenbaumSchapiraShenker2007], §14.2.1,
pp. 366–367): applying `replicatedMechanism` to `Mechanism.vcg f` for any welfare-maximizing
outcome rule `f` on nonnegative valuations yields an ex-post Nash equilibrium implementing VCG. -/
theorem replicatedMechanism_vcg_isExPostNash [Fintype ι] [DecidableEq ι]
    [Fintype Ω] [Nonempty Ω] {f : (ι → Ω → ℝ) → Ω}
    (hf : Mechanism.IsWelfareMaximizingOn f (fun _ => {v | 0 ≤ v}))
    (group : ι → Bool) {P : ℝ} (hP : 0 ≤ P) :
    let V : ι → Set (Ω → ℝ) := fun _ => {v | 0 ≤ v}
    (replicatedMechanism (Mechanism.vcg f) V group).IsExPostNash
      (enforcerUtility V P)
      (replicatedMechanism (Mechanism.vcg f) V group).prescribed :=
  replicatedMechanism_isExPostNash (Mechanism.vcg f) _ group P
    (Mechanism.vcg_isDSICOn hf)
    (Mechanism.vcg_isIROn hf fun _ _ hv => hv)
    hP

/-- **Faithful execution is NOT a dominant-strategy equilibrium** ([FeigenbaumSchapiraShenker2007],
§14.2.1, p. 367): when two agents lie in opposite groups (`group j₀ = !group i₀`), `0 < P`, and
there is a profile `θ` with `0 ≤ (θ i₀).val o₀`, if the opposite group tampers to output a
suboptimal outcome `(o₀, p_bad)` (charging `i₀` zero) while `i₀`'s remaining group members execute
honestly, then `i₀` strictly prefers going along with `(o₀, p_bad)` (utility `≥ 0`) over faithful
execution (disagreement penalty `-P < 0`). -/
theorem not_replicatedMechanism_isDominantStrategy [DecidableEq ι]
    (M : Mechanism ι Ω) (V : ι → Set (Ω → ℝ)) (group : ι → Bool) {P : ℝ} (hP : 0 < P)
    {i₀ j₀ : ι} (hgrp : group j₀ = !group i₀) (θ : ∀ i, V i) (o₀ : Ω)
    (hval : 0 ≤ (θ i₀).val o₀) :
    ¬ ((replicatedMechanism M V group).toIncompleteInfoGame
        (enforcerUtility V P)).IsDominantStrategy
        i₀ ((replicatedMechanism M V group).prescribed i₀) := by
  classical
  intro hdom
  have hne : j₀ ≠ i₀ := fun h => by subst h; simp at hgrp
  let b : ι → Ω → ℝ := fun j => (θ j).val
  let p_bad : ι → ℝ := Function.update (fun _ => (0 : ℝ)) j₀ (M.payment b j₀ + 1)
  have hpair_ne : (o₀, p_bad) ≠ (M.outcome b, M.payment b) := by
    intro h
    have hp := congrFun (Prod.mk.inj h).2 j₀
    simp [p_bad] at hp
  let σ_dev : ∀ j, ReplicatedAction V j := fun j =>
    if group j = group i₀ then
      if j = i₀ then ⟨θ j, some (o₀, p_bad)⟩ else ⟨θ j, none⟩
    else ⟨θ j, some (o₀, p_bad)⟩
  have hdom_i := hdom (θ i₀) σ_dev
  have hupd_eq : Function.update σ_dev i₀ ((replicatedMechanism M V group).prescribed i₀ (θ i₀)) =
      fun j => if group j = group i₀ then ⟨θ j, none⟩ else ⟨θ j, some (o₀, p_bad)⟩ := by
    funext j
    rcases eq_or_ne j i₀ with rfl | hji
    · simp [replicatedMechanism]
    · simp [σ_dev, hji]
  have hgroup_other : ∀ σ' : ∀ j, ReplicatedAction V j,
      (∀ j, group j = !group i₀ → (σ' j).tamper = some (o₀, p_bad)) →
      replicatedGroupResult M V group (!group i₀) σ' = (o₀, p_bad) := by
    intro σ' hσ'
    unfold replicatedGroupResult
    have hex : ∃ j, group j = !group i₀ ∧ (σ' j).tamper.isSome :=
      ⟨j₀, hgrp, by rw [hσ' j₀ hgrp]; rfl⟩
    simp only [hex, ↓reduceDIte]
    have hspec := hσ' hex.choose hex.choose_spec.1
    generalize_proofs hp
    simp [hspec]
  have hgroup_own_dev : replicatedGroupResult M V group (group i₀) σ_dev = (o₀, p_bad) := by
    unfold replicatedGroupResult
    have hex : ∃ j, group j = group i₀ ∧ (σ_dev j).tamper.isSome :=
      ⟨i₀, rfl, by simp [σ_dev]⟩
    simp only [hex, ↓reduceDIte]
    have hch_eq : hex.choose = i₀ := by
      by_contra hne_c
      have ht := hex.choose_spec.2
      simp [σ_dev, hex.choose_spec.1, hne_c] at ht
    generalize_proofs hp
    simp [σ_dev, hch_eq]
  have hgroup_own_honest :
      replicatedGroupResult M V group (group i₀)
        (Function.update σ_dev i₀ ((replicatedMechanism M V group).prescribed i₀ (θ i₀))) =
      (M.outcome b, M.payment b) := by
    rw [hupd_eq]
    unfold replicatedGroupResult
    have hno : ¬ ∃ j, group j = group i₀ ∧
        ((if group j = group i₀ then (⟨θ j, none⟩ : ReplicatedAction V j)
          else ⟨θ j, some (o₀, p_bad)⟩)).tamper.isSome := by
      rintro ⟨j, hjg, hjt⟩
      simp [hjg] at hjt
    simp only [hno, ↓reduceDIte]
    have hrep : (fun j => ((if group j = group i₀ then (⟨θ j, none⟩ : ReplicatedAction V j)
        else ⟨θ j, some (o₀, p_bad)⟩)).report.val) = b := by
      funext j; dsimp [b]; split_ifs <;> rfl
    rw [hrep]
  have hout_dev : (replicatedMechanism M V group).outcome σ_dev = some (o₀, p_bad) := by
    have hother := hgroup_other σ_dev fun j hj => by
      have hne_g : group j ≠ group i₀ := by rw [hj]; cases group i₀ <;> decide
      simp [σ_dev, hne_g]
    change (if replicatedGroupResult M V group false σ_dev =
        replicatedGroupResult M V group true σ_dev
      then some (replicatedGroupResult M V group false σ_dev) else none) = _
    cases hgi : group i₀
    · rw [hgi] at hgroup_own_dev hother
      simp only [Bool.not_false] at hother
      rw [hgroup_own_dev, hother, ite_eq_left rfl]
    · rw [hgi] at hgroup_own_dev hother
      simp only [Bool.not_true] at hother
      rw [hgroup_own_dev, hother, ite_eq_left rfl]
  have hout_hon :
      (replicatedMechanism M V group).outcome
        (Function.update σ_dev i₀ ((replicatedMechanism M V group).prescribed i₀ (θ i₀))) =
      none := by
    have hother := hgroup_other
      (Function.update σ_dev i₀ ((replicatedMechanism M V group).prescribed i₀ (θ i₀)))
      fun j hj => by
        rw [hupd_eq]
        have hne_g : group j ≠ group i₀ := by rw [hj]; cases group i₀ <;> decide
        simp [hne_g]
    change (if replicatedGroupResult M V group false _ =
        replicatedGroupResult M V group true _
      then some _ else none) = none
    cases hgi : group i₀
    · rw [hgi] at hgroup_own_honest hother
      simp only [Bool.not_false] at hother
      rw [hgroup_own_honest, hother, ite_eq_right hpair_ne.symm]
    · rw [hgi] at hgroup_own_honest hother
      simp only [Bool.not_true] at hother
      rw [hgroup_own_honest, hother, ite_eq_right hpair_ne]
  simp only [DistributedMechanism.toIncompleteInfoGame_utility, hout_dev, hout_hon,
    enforcerUtility, p_bad, Function.update_of_ne hne.symm, sub_zero] at hdom_i
  linarith

end ReplicatedVCG

end Cslib.GameTheory

/-! ## 2. Relation-based dispute wheels (Definition 14.3, p. 374) -/

namespace Cslib.GameTheory.InterdomainRouting

open Function

section DisputeRelation

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace SPP

/-- Relation `⊖₁` of [FeigenbaumSchapiraShenker2007], Definition 14.3(i) (p. 374): `R₁ ⊖₁ R₂` iff
both `R₁` and `R₂` are permitted routes and `R₁` is a suffix (subpath ending at `dest`) of `R₂`. -/
@[expose] def SubpathRel (S : SPP V) (R₁ R₂ : List V) : Prop :=
  (∃ u₁, S.permitted u₁ R₁) ∧ (∃ u₂, S.permitted u₂ R₂) ∧ R₁ <:+ R₂

/-- Relation `⊖₂` of [FeigenbaumSchapiraShenker2007], Definition 14.3(ii) (p. 374): `R₁ ⊖₂ R₂` iff
both `R₁` and `R₂` are permitted at some AS `u`, and `u` strictly prefers `R₁` over `R₂`. -/
@[expose] def StrictPrefRel (S : SPP V) (R₁ R₂ : List V) : Prop :=
  ∃ u, S.permitted u R₁ ∧ S.permitted u R₂ ∧ S.rank u (some R₂) < S.rank u (some R₁)

/-- Reflexive-transitive closure `⊘ = (⊖₁ ∪ ⊖₂)*` ([FeigenbaumSchapiraShenker2007],
Definition 14.3, p. 374). -/
@[expose] def DisputeRel (S : SPP V) : List V → List V → Prop :=
  Relation.ReflTransGen fun R₁ R₂ => S.SubpathRel R₁ R₂ ∨ S.StrictPrefRel R₁ R₂

/-- Relation-based **no dispute wheel** condition ([FeigenbaumSchapiraShenker2007], Definition 14.3,
p. 374): `R₁ ⊘ R₂` and `R₂ ⊘ R₁` together imply that `R₁` and `R₂` start at the same AS. -/
@[expose] def NoDisputeWheelRel (S : SPP V) : Prop :=
  ∀ R₁ R₂, S.DisputeRel R₁ R₂ → S.DisputeRel R₂ R₁ → R₁.head? = R₂.head?

private theorem eq_of_subpathRel_head?_eq {S : SPP V} {R₁ R₂ : List V}
    (h : S.SubpathRel R₁ R₂) (hhead : R₁.head? = R₂.head?) : R₁ = R₂ := by
  rcases h with ⟨⟨u₁, hp₁⟩, ⟨u₂, hp₂⟩, Q, hQ⟩
  cases Q with
  | nil => simpa using hQ
  | cons a Q' =>
    exfalso
    have hsp₁ := S.permitted_isSimplePath u₁ R₁ hp₁
    have hsp₂ := S.permitted_isSimplePath u₂ R₂ hp₂
    have ha : a = u₂ := Option.some.inj (by simpa [← hQ] using hsp₂.1)
    have hu : u₁ = u₂ := Option.some.inj (hsp₁.1.symm.trans (hhead.trans hsp₂.1))
    have hmem : u₁ ∈ R₁ := List.mem_of_head? hsp₁.1
    have hnodup := hsp₂.2.2.2
    rw [← hQ, List.cons_append] at hnodup
    exact (List.nodup_cons.mp hnodup).1 (List.mem_append_right Q' (by rwa [ha, ← hu]))

private theorem head?_eq_of_strictPrefRel {S : SPP V} {R₁ R₂ : List V}
    (h : S.StrictPrefRel R₁ R₂) : R₁.head? = R₂.head? := by
  rcases h with ⟨u, hp₁, hp₂, _⟩
  exact (S.permitted_isSimplePath u R₁ hp₁).1.trans (S.permitted_isSimplePath u R₂ hp₂).1.symm

private theorem reflTransGen_to_list {α : Type*} {r : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen r a b) :
    ∃ l : List α, l.head? = some a ∧ l.getLast? = some b ∧ l.IsChain r := by
  induction h with
  | refl => exact ⟨[a], rfl, rfl, List.isChain_singleton a⟩
  | @tail c d _ hcd ih =>
    obtain ⟨l, hhead, hlast, hchain⟩ := ih
    refine ⟨l ++ [d], ?_, by simp, ?_⟩
    · cases l with
      | nil => simp at hhead
      | cons x xs => simpa using hhead
    · refine List.IsChain.append hchain (List.isChain_singleton d) ?_
      intro x hx y hy
      rw [Option.mem_def, hlast, Option.some.injEq] at hx
      rw [Option.mem_def, List.head?_singleton, Option.some.injEq] at hy
      rw [← hx, ← hy]
      exact hcd

private theorem cycle_from_disputeRel_symm {S : SPP V} {R₁ R₂ : List V}
    (h12 : S.DisputeRel R₁ R₂) (h21 : S.DisputeRel R₂ R₁) (hne : R₁.head? ≠ R₂.head?) :
    ∃ c : List (List V), ∃ hc_pos : 0 < c.length,
      (∀ i : Fin c.length,
        let nxt := c[(i.val + 1) % c.length]'(Nat.mod_lt _ hc_pos)
        S.SubpathRel c[i.val] nxt ∨ S.StrictPrefRel c[i.val] nxt) ∧
      ∃ i : Fin c.length,
        c[i.val].head? ≠ (c[(i.val + 1) % c.length]'(Nat.mod_lt _ hc_pos)).head? := by
  let step : List V → List V → Prop := fun a b => S.SubpathRel a b ∨ S.StrictPrefRel a b
  obtain ⟨l₁, h1h, h1l, h1c⟩ := reflTransGen_to_list h12
  obtain ⟨l₂, h2h, h2l, h2c⟩ := reflTransGen_to_list h21
  cases l₁ with
  | nil => simp at h1h
  | cons a₁ t₁ =>
    cases l₂ with
    | nil => simp at h2h
    | cons a₂ t₂ =>
      have ha₁ : a₁ = R₁ := Option.some.inj h1h
      have ha₂ : a₂ = R₂ := Option.some.inj h2h
      subst ha₁; subst ha₂
      have ht₁ : t₁ ≠ [] := by
        rintro rfl
        exact hne (by simpa using congrArg List.head? (Option.some.inj h1l))
      have ht₂ : t₂ ≠ [] := by
        rintro rfl
        exact hne.symm (by simpa using congrArg List.head? (Option.some.inj h2l))
      let p₁ := (a₁ :: t₁).dropLast
      let p₂ := (a₂ :: t₂).dropLast
      have hp₁_app : p₁ ++ [a₂] = a₁ :: t₁ := by
        have := List.dropLast_append_getLast (List.cons_ne_nil a₁ t₁)
        have hgl : (a₁ :: t₁).getLast (List.cons_ne_nil a₁ t₁) = a₂ :=
          Option.some.inj ((List.getLast?_eq_some_getLast (List.cons_ne_nil a₁ t₁)).symm.trans h1l)
        rwa [hgl] at this
      have hp₂_app : p₂ ++ [a₁] = a₂ :: t₂ := by
        have := List.dropLast_append_getLast (List.cons_ne_nil a₂ t₂)
        have hgl : (a₂ :: t₂).getLast (List.cons_ne_nil a₂ t₂) = a₁ :=
          Option.some.inj ((List.getLast?_eq_some_getLast (List.cons_ne_nil a₂ t₂)).symm.trans h2l)
        rwa [hgl] at this
      have hp₁_ne : p₁ ≠ [] := by
        intro h
        rw [h, List.nil_append] at hp₁_app
        exact ht₁ (List.cons.inj hp₁_app).2.symm
      have hp₂_ne : p₂ ≠ [] := by
        intro h
        rw [h, List.nil_append] at hp₂_app
        exact ht₂ (List.cons.inj hp₂_app).2.symm
      let c := p₁ ++ p₂
      have hc_pos : 0 < c.length := by
        have := List.length_pos_of_ne_nil hp₁_ne
        simp only [c, List.length_append]; omega
      have hchain_all : (c ++ [a₁]).IsChain step := by
        have h1 : (p₁ ++ [a₂]).IsChain step := hp₁_app ▸ h1c
        have h2 : (p₂ ++ [a₁]).IsChain step := hp₂_app ▸ h2c
        have hp₂_head : p₂.head? = some a₂ := by
          cases h : p₂ with
          | nil => exact (hp₂_ne h).elim
          | cons x xs =>
            rw [h, List.cons_append] at hp₂_app
            exact congrArg some (List.cons.inj hp₂_app).1
        have h1' := List.isChain_append.mp h1
        rw [show c ++ [a₁] = p₁ ++ (p₂ ++ [a₁]) by simp [c, List.append_assoc]]
        refine List.isChain_append.mpr ⟨h1'.1, h2, fun x hx y hy => ?_⟩
        have hy_eq : y = a₂ := by
          rw [Option.mem_def, List.head?_append_of_ne_nil _ hp₂_ne, hp₂_head,
            Option.some.injEq] at hy
          exact hy.symm
        rw [hy_eq]
        exact h1'.2.2 x hx a₂ (by simp)
      have hc0 : c[0] = a₁ := by
        cases h : p₁ with
        | nil => exact (hp₁_ne h).elim
        | cons x xs =>
          rw [h, List.cons_append] at hp₁_app
          simp [c, h, (List.cons.inj hp₁_app).1]
      have hstep_c : ∀ i : Fin c.length,
          step c[i.val] (c[(i.val + 1) % c.length]'(Nat.mod_lt _ hc_pos)) := by
        intro i
        have hidx := List.isChain_iff_getElem.mp hchain_all i.val (by simp)
        by_cases hlast : i.val + 1 < c.length
        · simp only [Nat.mod_eq_of_lt hlast]
          simpa [List.getElem_append_left i.isLt, List.getElem_append_left hlast] using hidx
        · have heq : i.val + 1 = c.length := by omega
          simp only [heq, Nat.mod_self, hc0]
          have hright : (c ++ [a₁])[i.val + 1]'(by simp) = a₁ := by
            rw [List.getElem_append_right (by omega)]
            simp [heq]
          rw [List.getElem_append_left i.isLt, hright] at hidx
          exact hidx
      have hdiff_c : ∃ i : Fin c.length,
          c[i.val].head? ≠ (c[(i.val + 1) % c.length]'(Nat.mod_lt _ hc_pos)).head? := by
        by_contra hall
        push Not at hall
        have hconst : ∀ k (hk : k < c.length), c[k].head? = c[0].head? := by
          intro k
          induction k with
          | zero => intro _; rfl
          | succ k ih =>
            intro hk
            have h1 := hall ⟨k, by omega⟩
            simp only [Nat.mod_eq_of_lt hk] at h1
            exact h1.symm.trans (ih (by omega))
        have hp₁_lt : p₁.length < c.length := by
          have := List.length_pos_of_ne_nil hp₂_ne
          simp only [c, List.length_append]; omega
        have hcp1 : c[p₁.length] = a₂ := by
          cases h : p₂ with
          | nil => exact (hp₂_ne h).elim
          | cons x xs =>
            rw [h, List.cons_append] at hp₂_app
            simp [c, h, (List.cons.inj hp₂_app).1]
        have heq := hconst p₁.length hp₁_lt
        rw [hcp1, hc0] at heq
        exact hne heq.symm
      exact ⟨c, hc_pos, hstep_c, hdiff_c⟩

/-- **Relation-based dispute-wheel characterization** ([FeigenbaumSchapiraShenker2007],
Definition 14.3, p. 374): an `SPP` instance has no dispute wheel in the relation sense
(`NoDisputeWheelRel S`) if and only if `IsEmpty (DisputeWheel S)`. -/
theorem noDisputeWheelRel_iff_isEmpty_disputeWheel (S : SPP V) :
    S.NoDisputeWheelRel ↔ IsEmpty (DisputeWheel S) := by
  constructor
  · intro hrel
    refine ⟨fun W => ?_⟩
    have hstep : ∀ i : Fin W.size, S.DisputeRel (W.pivot (W.next i)) (W.pivot i) := fun i => by
      have h1 : S.SubpathRel (W.pivot (W.next i)) (W.rim i ++ W.pivot (W.next i)) :=
        ⟨⟨W.node (W.next i), W.pivot_permitted (W.next i)⟩,
         ⟨W.node i, W.rim_pivot_permitted i⟩,
         List.suffix_append (W.rim i) (W.pivot (W.next i))⟩
      have h2 : S.StrictPrefRel (W.rim i ++ W.pivot (W.next i)) (W.pivot i) :=
        ⟨W.node i, W.rim_pivot_permitted i, W.pivot_permitted i, W.prefers i⟩
      exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (Or.inl h1))
        (Relation.ReflTransGen.single (Or.inr h2))
    have hwalk : ∀ m : ℕ, ∀ i : Fin W.size,
        S.DisputeRel (W.pivot ⟨(i.val + m) % W.size, Nat.mod_lt _ W.size_pos⟩) (W.pivot i) := by
      intro m
      induction m with
      | zero =>
        intro i
        have : (⟨(i.val + 0) % W.size, Nat.mod_lt _ W.size_pos⟩ : Fin W.size) = i :=
          Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
        rw [this]
        exact Relation.ReflTransGen.refl
      | succ m ih =>
        intro i
        have h1 := hstep ⟨(i.val + m) % W.size, Nat.mod_lt _ W.size_pos⟩
        have hidx : W.next ⟨(i.val + m) % W.size, Nat.mod_lt _ W.size_pos⟩ =
            ⟨(i.val + (m + 1)) % W.size, Nat.mod_lt _ W.size_pos⟩ :=
          Fin.ext (by simp [DisputeWheel.next, Nat.mod_add_mod, Nat.add_assoc])
        rw [hidx] at h1
        exact h1.trans (ih i)
    let i0 : Fin W.size := ⟨0, W.size_pos⟩
    have h01 : S.DisputeRel (W.pivot (W.next i0)) (W.pivot i0) := hstep i0
    have h10 : S.DisputeRel (W.pivot i0) (W.pivot (W.next i0)) := by
      have hw := hwalk (W.size - 1) (W.next i0)
      have h2 := W.two_le_size
      have hidx : (⟨((W.next i0).val + (W.size - 1)) % W.size, Nat.mod_lt _ W.size_pos⟩ :
          Fin W.size) = i0 := Fin.ext (by
        simp only [DisputeWheel.next, i0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < W.size)]
        rw [show 1 + (W.size - 1) = W.size by omega, Nat.mod_self])
      rwa [hidx] at hw
    have hhead := hrel _ _ h01 h10
    have hsp0 := (S.permitted_isSimplePath _ _ (W.pivot_permitted i0)).1
    have hsp1 := (S.permitted_isSimplePath _ _ (W.pivot_permitted (W.next i0))).1
    exact W.node_ne_next i0 (Option.some.inj (hsp0.symm.trans (hhead.symm.trans hsp1)))
  · intro hfree
    by_contra hnot
    unfold NoDisputeWheelRel at hnot
    push Not at hnot
    obtain ⟨R₁, R₂, h12, h21, hne⟩ := hnot
    let Good (m : ℕ) : Prop :=
      ∃ hm : 0 < m, ∃ c : List (List V), ∃ hc : c.length = m,
        (∀ i : Fin m,
          let a := c[i.val]'(by omega)
          let b := c[(i.val + 1) % m]'(by rw [hc]; exact Nat.mod_lt _ hm)
          S.SubpathRel a b ∨ S.StrictPrefRel a b) ∧
        ∃ i : Fin m,
          (c[i.val]'(by omega)).head? ≠
            (c[(i.val + 1) % m]'(by rw [hc]; exact Nat.mod_lt _ hm)).head?
    have hex_good : ∃ m, Good m := by
      obtain ⟨c, hc_pos, hstep, hdiff⟩ := cycle_from_disputeRel_symm h12 h21 hne
      exact ⟨c.length, hc_pos, c, rfl, hstep, hdiff⟩
    classical
    let m := Nat.find hex_good
    have hm : Good m := Nat.find_spec hex_good
    have hm_min : ∀ m', m' < m → ¬ Good m' := fun m' hlt => Nat.find_min hex_good hlt
    obtain ⟨hm_pos, c, hclen, hstep, ⟨i_diff, hi_diff⟩⟩ := hm
    have hm_ge2 : 2 ≤ m := by
      by_contra hlt
      have hm1 : m = 1 := by omega
      have h0 : i_diff.val = 0 := by omega
      have hmod : (i_diff.val + 1) % m = i_diff.val := by simp [hm1, h0]
      exact hi_diff (by simp [hmod])
    let atC (k : ℕ) : List V := c[k % m]'(by rw [hclen]; exact Nat.mod_lt k hm_pos)
    have hatC_step : ∀ k : ℕ, S.SubpathRel (atC k) (atC (k + 1)) ∨
        S.StrictPrefRel (atC k) (atC (k + 1)) := fun k => by
      have h := hstep ⟨k % m, Nat.mod_lt k hm_pos⟩
      have hmod : (k % m + 1) % m = (k + 1) % m := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      simpa only [atC, hmod] using h
    have hno_shortcut : ∀ j : ℕ,
        (S.SubpathRel (atC j) (atC (j + 2)) ∨ S.StrictPrefRel (atC j) (atC (j + 2))) →
        ((atC j).head? = (atC (j + 1)).head? ∧ (atC (j + 1)).head? = (atC (j + 2)).head? →
          ∃ k, k % m ≠ j % m ∧ k % m ≠ (j + 1) % m ∧ (atC k).head? ≠ (atC (k + 1)).head?) →
        False := fun j hbridge hkeep => by
      let m' := m - 1
      have hm'_pos : 0 < m' := by omega
      let c' : List (List V) := List.ofFn fun t : Fin m' => atC (j + 2 + t.val)
      have hc'_len : c'.length = m' := List.length_ofFn
      have hc'_get : ∀ (t : ℕ) (ht : t < m'), c'[t]'(by omega) = atC (j + 2 + t) := fun t ht => by
        simp [c']
      have hstep' : ∀ t : Fin m',
          let a := c'[t.val]'(by omega)
          let b := c'[(t.val + 1) % m']'(by rw [hc'_len]; exact Nat.mod_lt _ hm'_pos)
          S.SubpathRel a b ∨ S.StrictPrefRel a b := fun t => by
        dsimp only
        rw [hc'_get t.val t.isLt, hc'_get ((t.val + 1) % m') (Nat.mod_lt _ hm'_pos)]
        by_cases hlt : t.val + 1 < m'
        · rw [Nat.mod_eq_of_lt hlt, show j + 2 + (t.val + 1) = (j + 2 + t.val) + 1 by omega]
          exact hatC_step (j + 2 + t.val)
        · rw [show (t.val + 1) % m' = 0 by rw [show t.val + 1 = m' by omega, Nat.mod_self],
            Nat.add_zero]
          have hmod_wrap : (j + 2 + t.val) % m = j % m := by
            have : j + 2 + t.val = j + m := by omega
            rw [this, Nat.add_mod_right]
          have hmod_eq : atC (j + 2 + t.val) = atC j := by simp only [atC, hmod_wrap]
          rw [hmod_eq]
          exact hbridge
      have hdiff' : ∃ t : Fin m',
          (c'[t.val]'(by omega)).head? ≠
            (c'[(t.val + 1) % m']'(by rw [hc'_len]; exact Nat.mod_lt _ hm'_pos)).head? := by
        by_cases h02 : (atC j).head? ≠ (atC (j + 2)).head?
        · refine ⟨⟨m' - 1, by omega⟩, ?_⟩
          rw [hc'_get (m' - 1) (by omega),
            hc'_get ((m' - 1 + 1) % m') (Nat.mod_lt _ hm'_pos)]
          have hmod_wrap : (j + 2 + (m' - 1)) % m = j % m := by
            have : j + 2 + (m' - 1) = j + m := by omega
            rw [this, Nat.add_mod_right]
          have hmod_0 : (m' - 1 + 1) % m' = 0 := by
            rw [show m' - 1 + 1 = m' by omega, Nat.mod_self]
          rw [hmod_0, Nat.add_zero]
          simpa only [atC, hmod_wrap] using h02
        · push Not at h02
          by_cases h01 : (atC j).head? = (atC (j + 1)).head?
          · have h12 : (atC (j + 1)).head? = (atC (j + 2)).head? := h01.symm.trans h02
            obtain ⟨k, hkj, hkj1, hkdiff⟩ := hkeep ⟨h01, h12⟩
            let d := (k + m - (j + 2) % m) % m
            have hjd : (j + 2 + d) % m = k % m := by
              have hle : (j + 2) % m ≤ k + m := by
                have := Nat.mod_lt (j + 2) hm_pos; omega
              dsimp only [d]
              calc (j + 2 + (k + m - (j + 2) % m) % m) % m
                  = ((j + 2) % m + (k + m - (j + 2) % m) % m % m) % m := Nat.add_mod _ _ _
                _ = ((j + 2) % m + (k + m - (j + 2) % m)) % m := by
                    rw [Nat.mod_mod, Nat.add_mod_mod]
                _ = (k + m) % m := by rw [show (j + 2) % m + (k + m - (j + 2) % m) = k + m by omega]
                _ = k % m := Nat.add_mod_right k m
            have hd_lt : d < m' := by
              have hltm : d < m := Nat.mod_lt _ hm_pos
              have hd_ne : d ≠ m - 1 := by
                intro hd
                have h1 : (j + 2 + d) % m = (j + 1) % m := by
                  have : j + 2 + (m - 1) = j + 1 + m := by omega
                  rw [hd, this, Nat.add_mod_right]
                exact hkj1 (hjd.symm.trans h1)
              omega
            have hd_ne_last : d + 1 < m' := by
              by_contra hge
              have hd_eq : d = m' - 1 := by omega
              have h1 : (j + 2 + d) % m = j % m := by
                have : j + 2 + (m' - 1) = j + m := by omega
                rw [hd_eq, this, Nat.add_mod_right]
              exact hkj (hjd.symm.trans h1)
            refine ⟨⟨d, hd_lt⟩, ?_⟩
            rw [hc'_get d hd_lt, hc'_get ((d + 1) % m') (Nat.mod_lt _ hm'_pos),
              Nat.mod_eq_of_lt hd_ne_last]
            have hjd1 : (j + 2 + (d + 1)) % m = (k + 1) % m := by
              rw [show j + 2 + (d + 1) = (j + 2 + d) + 1 by omega, Nat.add_mod, hjd, ← Nat.add_mod]
            simpa only [atC, hjd, hjd1] using hkdiff
          · exfalso
            have h12_ne : (atC (j + 1)).head? ≠ (atC (j + 2)).head? :=
              fun h => h01 (h02.trans h.symm)
            have hs1 : S.SubpathRel (atC j) (atC (j + 1)) :=
              (hatC_step j).resolve_right fun h => h01 (head?_eq_of_strictPrefRel h)
            have hs2 : S.SubpathRel (atC (j + 1)) (atC (j + 2)) :=
              (hatC_step (j + 1)).resolve_right fun h => h12_ne (head?_eq_of_strictPrefRel h)
            have hs02 : S.SubpathRel (atC j) (atC (j + 2)) :=
              ⟨hs1.1, hs2.2.1, hs1.2.2.trans hs2.2.2⟩
            have heq02 := eq_of_subpathRel_head?_eq hs02 h02
            have heq02_len : (atC j).length = (atC (j + 2)).length := congrArg List.length heq02
            have hle1 : (atC j).length ≤ (atC (j + 1)).length := hs1.2.2.length_le
            have hle2 : (atC (j + 1)).length ≤ (atC (j + 2)).length := hs2.2.2.length_le
            have hlen_eq : (atC j).length = (atC (j + 1)).length := by omega
            have heq01 : atC j = atC (j + 1) := hs1.2.2.eq_of_length hlen_eq
            exact h01 (congrArg List.head? heq01)
      exact hm_min m' (by omega) ⟨hm'_pos, c', hc'_len, hstep', hdiff'⟩
    have hkeep_i : ∀ j,
        (atC j).head? = (atC (j + 1)).head? ∧ (atC (j + 1)).head? = (atC (j + 2)).head? →
        ∃ k, k % m ≠ j % m ∧ k % m ≠ (j + 1) % m ∧ (atC k).head? ≠ (atC (k + 1)).head? := by
      intro j ⟨h01, h12⟩
      have hi_at : (atC i_diff.val).head? ≠ (atC (i_diff.val + 1)).head? := by
        simpa only [atC, Nat.mod_eq_of_lt i_diff.isLt] using hi_diff
      refine ⟨i_diff.val, fun h => hi_at ?_, fun h => hi_at ?_, hi_at⟩
      · have h1' : (i_diff.val + 1) % m = (j + 1) % m := by
          rw [Nat.add_mod, h, ← Nat.add_mod]
        simpa only [atC, h, h1'] using h01
      · have h1' : (i_diff.val + 1) % m = (j + 2) % m := by
          rw [Nat.add_mod, h, ← Nat.add_mod]
        simpa only [atC, h, h1'] using h12
    -- (1) No two consecutive `SubpathRel` steps.
    have hno_sub_sub : ∀ j, ¬ (S.SubpathRel (atC j) (atC (j + 1)) ∧
        S.SubpathRel (atC (j + 1)) (atC (j + 2))) := fun j ⟨h1, h2⟩ =>
      hno_shortcut j (Or.inl ⟨h1.1, h2.2.1, h1.2.2.trans h2.2.2⟩) (hkeep_i j)
    -- (2) No two consecutive `StrictPrefRel` steps.
    have hno_pref_pref : ∀ j, ¬ (S.StrictPrefRel (atC j) (atC (j + 1)) ∧
        S.StrictPrefRel (atC (j + 1)) (atC (j + 2))) := fun j ⟨h1, h2⟩ => by
      rcases h1 with ⟨u₁, hp0, hp1, hr1⟩
      rcases h2 with ⟨u₂, hp1', hp2, hr2⟩
      have hu : u₁ = u₂ := Option.some.inj
        ((S.permitted_isSimplePath u₁ _ hp1).1.symm.trans (S.permitted_isSimplePath u₂ _ hp1').1)
      subst hu
      exact hno_shortcut j (Or.inr ⟨u₁, hp0, hp2, lt_trans hr2 hr1⟩) (hkeep_i j)
    -- (3) Every `SubpathRel` step has distinct paths (no self-loop).
    have hsub_ne : ∀ j, S.SubpathRel (atC j) (atC (j + 1)) → atC j ≠ atC (j + 1) := fun j _ heq =>
      hno_shortcut j (by rw [heq]; exact hatC_step (j + 1)) (hkeep_i j)
    -- (4) Strict alternation starting from `i_diff` (which must be a `SubpathRel` step).
    have hi_sub : S.SubpathRel (atC i_diff.val) (atC (i_diff.val + 1)) :=
      (hatC_step i_diff.val).resolve_right fun h =>
        hi_diff (by
          simpa only [atC, Nat.mod_eq_of_lt i_diff.isLt] using head?_eq_of_strictPrefRel h)
    have halt : ∀ t : ℕ,
        (Even t → S.SubpathRel (atC (i_diff.val + t)) (atC (i_diff.val + t + 1))) ∧
        (Odd t → S.StrictPrefRel (atC (i_diff.val + t)) (atC (i_diff.val + t + 1))) := by
      intro t
      induction t with
      | zero => exact ⟨fun _ => by simpa using hi_sub, fun h => absurd h (by decide)⟩
      | succ t ih =>
        refine ⟨fun hev => ?_, fun hodd => ?_⟩
        · have ht_odd : Odd t := by
            rcases Nat.even_or_odd t with h | h
            · exfalso; exact Nat.not_even_iff_odd.mpr (Even.add_one h) hev
            · exact h
          have hprev := ih.2 ht_odd
          exact (hatC_step (i_diff.val + (t + 1))).resolve_right fun hcur =>
            hno_pref_pref (i_diff.val + t) ⟨hprev, by simpa [Nat.add_assoc] using hcur⟩
        · have ht_ev : Even t := by
            rcases Nat.even_or_odd t with h | h
            · exact h
            · exfalso; exact Nat.not_odd_iff_even.mpr (Odd.add_one h) hodd
          have hprev := ih.1 ht_ev
          exact (hatC_step (i_diff.val + (t + 1))).resolve_left fun hcur =>
            hno_sub_sub (i_diff.val + t) ⟨hprev, by simpa [Nat.add_assoc] using hcur⟩
    have hm_even : Even m := by
      rcases Nat.even_or_odd m with h | h
      · exact h
      · exfalso
        have hpref := (halt m).2 h
        have hmod0 : (i_diff.val + m) % m = i_diff.val % m := Nat.add_mod_right _ _
        have hmod1 : (i_diff.val + m + 1) % m = (i_diff.val + 1) % m := by
          rw [show i_diff.val + m + 1 = (i_diff.val + 1) + m by omega, Nat.add_mod_right]
        have hpref' : S.StrictPrefRel (atC i_diff.val) (atC (i_diff.val + 1)) := by
          simpa only [atC, hmod0, hmod1] using hpref
        exact hi_diff
          (by simpa only [atC, Nat.mod_eq_of_lt i_diff.isLt] using head?_eq_of_strictPrefRel hpref')
    obtain ⟨k, hk_eq⟩ := hm_even
    have hm2k : m = 2 * k := by omega
    have hk_pos : 0 < k := by omega
    have hpair_step : ∀ j : Fin k,
        ∃ u : V, ∃ Q : List V, Q ≠ [] ∧
          S.permitted u (atC (i_diff.val + 2 * j.val + 2)) ∧
          S.permitted u (Q ++ atC (i_diff.val + 2 * j.val)) ∧
          atC (i_diff.val + 2 * j.val + 1) = Q ++ atC (i_diff.val + 2 * j.val) ∧
          S.rank u (some (atC (i_diff.val + 2 * j.val + 2))) <
            S.rank u (some (Q ++ atC (i_diff.val + 2 * j.val))) := fun j => by
      have hs := (halt (2 * j.val)).1 ⟨j.val, by omega⟩
      have hp := (halt (2 * j.val + 1)).2 ⟨j.val, rfl⟩
      rw [show i_diff.val + (2 * j.val + 1) + 1 = i_diff.val + 2 * j.val + 2 by omega,
        show i_diff.val + (2 * j.val + 1) = i_diff.val + 2 * j.val + 1 by omega] at hp
      have ⟨_, _, Q, hQ⟩ := hs
      obtain ⟨u, hperm1, hperm2, hlt⟩ := hp
      have hQ_ne : Q ≠ [] := by
        rintro rfl
        exact hsub_ne (i_diff.val + 2 * j.val) hs (by simpa using hQ)
      refine ⟨u, Q, hQ_ne, hperm2, hQ ▸ hperm1, hQ.symm, hQ ▸ hlt⟩
    choose nodeJ rimJ hrimJ_ne hpivJ_perm hrimJ_perm _ hprefJ using hpair_step
    let rev (r : Fin k) : Fin k := ⟨k - 1 - r.val, by omega⟩
    have hnext_eq : ∀ r : Fin k,
        atC (i_diff.val + 2 * (rev ⟨(r.val + 1) % k, Nat.mod_lt _ hk_pos⟩).val + 2) =
        atC (i_diff.val + 2 * (rev r).val) := fun r => by
      simp only [atC, rev]
      congr 1
      by_cases hlt : r.val + 1 < k
      · rw [Nat.mod_eq_of_lt hlt]
        congr 1; omega
      · have hr : r.val = k - 1 := by omega
        rw [show (r.val + 1) % k = 0 by rw [show r.val + 1 = k by omega, Nat.mod_self]]
        rw [show k - 1 - 0 = k - 1 by omega, show k - 1 - r.val = 0 by omega,
          show i_diff.val + 2 * (k - 1) + 2 = i_diff.val + m by omega, Nat.add_mod_right]
        simp
    exact hfree.false {
      size := k
      size_pos := hk_pos
      node := fun r => nodeJ (rev r)
      pivot := fun r => atC (i_diff.val + 2 * (rev r).val + 2)
      rim := fun r => rimJ (rev r)
      rim_nonempty := fun r => hrimJ_ne (rev r)
      pivot_permitted := fun r => hpivJ_perm (rev r)
      rim_pivot_permitted := fun r => by
        rw [hnext_eq r]
        exact hrimJ_perm (rev r)
      prefers := fun r => by
        rw [hnext_eq r]
        exact hprefJ (rev r)
    }

end SPP

end DisputeRelation

/-! ## 3. Real route valuations, policy consistency, and local optimality (Def. 14.6, Thm. 14.7,
Lem. 14.8, Rems. 14.9–14.10) -/

section PolicyConsistency

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Real-valued route valuations `val : V → Option (List V) → ℝ` compatible with an `SPP` instance
([FeigenbaumSchapiraShenker2007], §14.3.2, p. 374): `val u none = 0`, `0 ≤ val u o`, and `val`
orders permitted routes identically to `S.rank`. -/
structure RouteValuation (S : SPP V) where
  /-- Monetary valuation `v_u(R)` of route `R` (or `none` for no route) to AS `u`. -/
  val : V → Option (List V) → ℝ
  /-- Disconnection (`none`) has valuation `0`. -/
  val_none : ∀ u, val u none = 0
  /-- Valuations are nonnegative. -/
  val_nonneg : ∀ u o, 0 ≤ val u o
  /-- `val` agrees with `S.rank` on permitted routes at every AS `u`. -/
  rank_le_iff : ∀ u p q, S.permitted u p → S.permitted u q →
    (S.rank u (some p) ≤ S.rank u (some q) ↔ val u (some p) ≤ val u (some q))

namespace RouteValuation

variable {S : SPP V}

/-- Total social welfare `∑ u, v_u(π u)` of a route assignment `π`
([FeigenbaumSchapiraShenker2007], §14.3.2, p. 375). -/
def socialWelfare (rv : RouteValuation S) (π : V → Option (List V)) : ℝ :=
  ∑ u : V, rv.val u (π u)

theorem val_le_of_rank_le (rv : RouteValuation S) {u : V} {o₁ o₂ : Option (List V)}
    (h₁ : o₁ = none ∨ ∃ p, o₁ = some p ∧ S.permitted u p)
    (h₂ : o₂ = none ∨ ∃ p, o₂ = some p ∧ S.permitted u p)
    (hle : S.rank u o₁ ≤ S.rank u o₂) : rv.val u o₁ ≤ rv.val u o₂ := by
  rcases h₁ with rfl | ⟨p₁, rfl, hp₁⟩
  · rw [rv.val_none]; exact rv.val_nonneg u o₂
  · rcases h₂ with rfl | ⟨p₂, rfl, hp₂⟩
    · have hpos := S.rank_pos u p₁ hp₁
      rw [S.rank_none] at hle
      omega
    · exact (rv.rank_le_iff u p₁ p₂ hp₁ hp₂).mp hle

/-- **Policy consistency** on real route valuations ([FeigenbaumSchapiraShenker2007],
Definition 14.6, pp. 377–378): for adjacent ASes `u, w` and permitted routes `Q, R` at `w` whose
extensions `u :: Q, u :: R` are permitted at `u`, if `w` weakly prefers `Q` over `R` then `u`
weakly prefers `u :: Q` over `u :: R`. -/
@[expose] def IsPolicyConsistent (rv : RouteValuation S) : Prop :=
  ∀ u w Q R, S.graph.Adj u w → S.permitted w Q → S.permitted w R →
    S.permitted u (u :: Q) → S.permitted u (u :: R) →
    rv.val w (some R) ≤ rv.val w (some Q) →
    rv.val u (some (u :: R)) ≤ rv.val u (some (u :: Q))

end RouteValuation

namespace SPP

omit [Fintype V] [DecidableEq V] in
private theorem finite_permitted_paths [Finite V] {G : SimpleGraph V} {dest : V}
    {permitted : V → List V → Prop}
    (permitted_isSimplePath : ∀ u p, permitted u p → IsSimplePath G u dest p) (u : V) :
    {p : List V | permitted u p}.Finite := by
  let : Fintype V := Fintype.ofFinite V
  have hsub : {p : List V | permitted u p} ⊆ {p : List V | p.length ≤ Fintype.card V} :=
    fun p hp => (permitted_isSimplePath u p hp).length_le_card
  refine Set.Finite.subset ?_ hsub
  have hlists : {p : List V | p.length ≤ Fintype.card V} =
      ⋃ k ∈ Finset.range (Fintype.card V + 1),
        Set.range (List.ofFn : (Fin k → V) → List V) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Set.mem_range]
    constructor
    · intro hlen
      exact ⟨p.length, by omega, fun i => p[i.val], by simp⟩
    · rintro ⟨k, hk, f, rfl⟩
      simp only [List.length_ofFn]; omega
  rw [hlists]
  exact (Finset.finite_toSet _).biUnion fun k _ => Set.finite_range _

omit [Fintype V] [DecidableEq V] in
private noncomputable def rankOfValuation [Finite V] {G : SimpleGraph V} {dest : V}
    {permitted : V → List V → Prop}
    (permitted_isSimplePath : ∀ u p, permitted u p → IsSimplePath G u dest p)
    (val : V → Option (List V) → ℝ) (u : V) (o : Option (List V)) : ℕ := by
  classical
  exact match o with
    | none => 0
    | some p =>
      1 + ((finite_permitted_paths permitted_isSimplePath u).toFinset.filter
        fun q => val u (some q) < val u (some p)).card

omit [Fintype V] [DecidableEq V] in
private theorem rankOfValuation_le_iff [Finite V] {G : SimpleGraph V} {dest : V}
    {permitted : V → List V → Prop}
    (permitted_isSimplePath : ∀ u p, permitted u p → IsSimplePath G u dest p)
    (val : V → Option (List V) → ℝ) {u : V} {p q : List V}
    (hq : permitted u q) :
    rankOfValuation permitted_isSimplePath val u (some p) ≤
      rankOfValuation permitted_isSimplePath val u (some q) ↔
    val u (some p) ≤ val u (some q) := by
  classical
  unfold rankOfValuation
  dsimp only
  set s := (finite_permitted_paths permitted_isSimplePath u).toFinset
  constructor
  · intro hle
    by_contra hgt
    push Not at hgt
    have hss : (s.filter fun r => val u (some r) < val u (some q)) ⊂
        (s.filter fun r => val u (some r) < val u (some p)) :=
      Finset.ssubset_iff_subset_ne.mpr
        ⟨fun r hr => Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hr).1, lt_trans (Finset.mem_filter.mp hr).2 hgt⟩,
         fun heq_s => by
           have hm : q ∈ s.filter fun r => val u (some r) < val u (some p) :=
             Finset.mem_filter.mpr
               ⟨(finite_permitted_paths permitted_isSimplePath u).mem_toFinset.mpr hq, hgt⟩
           rw [← heq_s] at hm
           exact lt_irrefl _ (Finset.mem_filter.mp hm).2⟩
    have hlt := Finset.card_lt_card hss
    omega
  · intro hle
    refine Nat.add_le_add_left (Finset.card_le_card fun r hr => ?_) 1
    exact Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hr).1, lt_of_lt_of_le (Finset.mem_filter.mp hr).2 hle⟩

/-- Construct an `SPP` directly from a graph, destination, permitted simple paths, and real
nonnegative route valuations `val` satisfying next-hop strictness (distinct next hops have distinct
valuations, [FeigenbaumSchapiraShenker2007], §14.3.2 and Footnote 6, p. 374). -/
noncomputable def ofValuation (G : SimpleGraph V) (dest : V) (permitted : V → List V → Prop)
    (permitted_isSimplePath : ∀ u p, permitted u p → IsSimplePath G u dest p)
    (permitted_dest : permitted dest [dest])
    (val : V → Option (List V) → ℝ)
    (val_strict : ∀ u p₁ p₂, permitted u p₁ → permitted u p₂ →
      val u (some p₁) = val u (some p₂) → p₁.tail.head? = p₂.tail.head?) : SPP V where
  graph := G
  dest := dest
  permitted := permitted
  permitted_isSimplePath := permitted_isSimplePath
  permitted_dest := permitted_dest
  rank := rankOfValuation permitted_isSimplePath val
  rank_none _ := rfl
  rank_pos _ _ _ := Nat.add_pos_left Nat.one_pos _
  strict u p₁ p₂ hp₁ hp₂ hr :=
    val_strict u p₁ p₂ hp₁ hp₂ <|
      le_antisymm
        ((rankOfValuation_le_iff permitted_isSimplePath val hp₂).mp hr.le)
        ((rankOfValuation_le_iff permitted_isSimplePath val hp₁).mp hr.ge)

/-- Canonical `RouteValuation` accompanying `SPP.ofValuation`. -/
noncomputable def ofValuationRouteValuation (G : SimpleGraph V) (dest : V)
    (permitted : V → List V → Prop)
    (permitted_isSimplePath : ∀ u p, permitted u p → IsSimplePath G u dest p)
    (permitted_dest : permitted dest [dest])
    (val : V → Option (List V) → ℝ)
    (val_none : ∀ u, val u none = 0)
    (val_nonneg : ∀ u o, 0 ≤ val u o)
    (val_strict : ∀ u p₁ p₂, permitted u p₁ → permitted u p₂ →
      val u (some p₁) = val u (some p₂) → p₁.tail.head? = p₂.tail.head?) :
    RouteValuation
      (ofValuation G dest permitted permitted_isSimplePath permitted_dest val val_strict) where
  val := val
  val_none := val_none
  val_nonneg := val_nonneg
  rank_le_iff _ _ _ _ hq := rankOfValuation_le_iff permitted_isSimplePath val hq

/-- **Policy consistency** expressed directly on `S.rank` ([FeigenbaumSchapiraShenker2007],
Definition 14.6, pp. 377–378). -/
@[expose] def IsPolicyConsistent (S : SPP V) : Prop :=
  ∀ u w Q R, S.graph.Adj u w → S.permitted w Q → S.permitted w R →
    S.permitted u (u :: Q) → S.permitted u (u :: R) →
    S.rank w (some R) ≤ S.rank w (some Q) →
    S.rank u (some (u :: R)) ≤ S.rank u (some (u :: Q))

theorem isPolicyConsistent_iff_routeValuation {S : SPP V} (rv : RouteValuation S) :
    rv.IsPolicyConsistent ↔ S.IsPolicyConsistent := by
  refine ⟨fun h u w Q R hadj hQ hR huQ huR hle => ?_,
    fun h u w Q R hadj hQ hR huQ huR hle => ?_⟩
  · exact (rv.rank_le_iff u (u :: R) (u :: Q) huR huQ).mpr
      (h u w Q R hadj hQ hR huQ huR ((rv.rank_le_iff w R Q hR hQ).mp hle))
  · exact (rv.rank_le_iff u (u :: R) (u :: Q) huR huQ).mp
      (h u w Q R hadj hQ hR huQ huR ((rv.rank_le_iff w R Q hR hQ).mpr hle))

/-- A route assignment `π` is **permitted** if every assigned route `some p` is permitted at its
owning AS. -/
@[expose] def IsPermittedAssignment (S : SPP V) (π : V → Option (List V)) : Prop :=
  ∀ u p, π u = some p → S.permitted u p

theorem IsStable.isPermittedAssignment {S : SPP V} {π : V → Option (List V)} (hπ : S.IsStable π) :
    S.IsPermittedAssignment π :=
  fun _ _ h => hπ.permitted_of_eq_some h

/-- A route assignment `π` is **locally optimal** ([FeigenbaumSchapiraShenker2007], proof of
Theorem 14.7, p. 378) if it is permitted and every AS `u` receives a route ranked at least as high
as every permitted route from `u` to `dest`. -/
@[expose] def IsLocallyOptimal (S : SPP V) (π : V → Option (List V)) : Prop :=
  S.IsPermittedAssignment π ∧ ∀ u p, S.permitted u p → S.rank u (some p) ≤ S.rank u (π u)

/-- Any locally optimal route assignment maximizes every AS's individual valuation over all
permitted assignments, and therefore maximizes total social welfare
([FeigenbaumSchapiraShenker2007], p. 378). -/
theorem IsLocallyOptimal.val_le {S : SPP V} (rv : RouteValuation S) {π : V → Option (List V)}
    (hopt : S.IsLocallyOptimal π) {π' : V → Option (List V)}
    (hperm : S.IsPermittedAssignment π') (u : V) :
    rv.val u (π' u) ≤ rv.val u (π u) := by
  cases h' : π' u with
  | none =>
    rw [rv.val_none]
    exact rv.val_nonneg u (π u)
  | some p =>
    have hp : S.permitted u p := hperm u p h'
    have hπu : π u = none ∨ ∃ q, π u = some q ∧ S.permitted u q := by
      cases h : π u with
      | none => exact Or.inl rfl
      | some q => exact Or.inr ⟨q, rfl, hopt.1 u q h⟩
    exact rv.val_le_of_rank_le (Or.inr ⟨p, rfl, hp⟩) hπu (hopt.2 u p hp)

/-- **Local optimality implies global social-welfare maximization**
([FeigenbaumSchapiraShenker2007], p. 378). -/
theorem IsLocallyOptimal.socialWelfare_le {S : SPP V} (rv : RouteValuation S)
    {π : V → Option (List V)} (hopt : S.IsLocallyOptimal π)
    {π' : V → Option (List V)} (hperm : S.IsPermittedAssignment π') :
    rv.socialWelfare π' ≤ rv.socialWelfare π :=
  Finset.sum_le_sum fun u _ => hopt.val_le rv hperm u

/-- Permitted paths are **suffix-closed**: every suffix of a permitted path is permitted at its
starting AS. -/
@[expose] def IsSuffixClosed (S : SPP V) : Prop :=
  ∀ u w t, S.permitted u (u :: w :: t) → S.permitted w (w :: t)

/-- Permitted paths satisfy **preference-monotone extension closure**: if `u` permits `u :: R`
through neighbor `w`, and `w` weakly prefers a loop-free route `Q` (`u ∉ Q`) over `R`, then `u`
also permits `u :: Q`. This captures the feasibility step `(u_i, u_{i-1}) S_{i-1} ∈ P^{u_i}` in
Case I of Lemma 14.8 ([FeigenbaumSchapiraShenker2007], p. 379); it holds automatically both when
all simple paths are permitted and under Gao–Rexford valley-free export filtering. -/
@[expose] def IsExtensionMonotone (S : SPP V) : Prop :=
  ∀ u w Q R, S.graph.Adj u w → S.permitted w Q → S.permitted w R →
    u ∉ Q → S.permitted u (u :: R) → S.rank w (some R) ≤ S.rank w (some Q) →
    S.permitted u (u :: Q)

/-- Unrestricted simple-path routing (`permitted u p ↔ IsSimplePath graph u dest p`) is
automatically suffix-closed. -/
theorem isSuffixClosed_of_allSimplePaths {S : SPP V}
    (hall : ∀ u p, S.permitted u p ↔ IsSimplePath S.graph u S.dest p) : S.IsSuffixClosed := by
  intro u w t hp
  rcases (hall u (u :: w :: t)).mp hp with ⟨_, hlast, hchain, hnodup⟩
  exact (hall w (w :: t)).mpr
    ⟨rfl, by simpa only [List.getLast?_cons_cons] using hlast,
     (List.isChain_cons_cons.mp hchain).2, (List.nodup_cons.mp hnodup).2⟩

/-- Unrestricted simple-path routing is automatically preference-monotone under extension. -/
theorem isExtensionMonotone_of_allSimplePaths {S : SPP V}
    (hall : ∀ u p, S.permitted u p ↔ IsSimplePath S.graph u S.dest p) : S.IsExtensionMonotone := by
  intro u w Q R hadj hQ _ huQ _ _
  rcases (hall w Q).mp hQ with ⟨hhead, hlast, hchain, hnodup⟩
  cases Q with
  | nil => simp at hhead
  | cons a t =>
    obtain rfl : a = w := Option.some.inj hhead
    exact (hall u (u :: a :: t)).mpr
      ⟨rfl, by simpa only [List.getLast?_cons_cons] using hlast,
       List.isChain_cons_cons.mpr ⟨hadj, hchain⟩, List.nodup_cons.mpr ⟨huQ, hnodup⟩⟩

private theorem permitted_of_suffix {S : SPP V} (hsuf : S.IsSuffixClosed) :
    ∀ {p q : List V} {u x : V}, S.permitted u p → q <:+ p → q.head? = some x →
      S.permitted x q := by
  intro p
  induction p with
  | nil =>
    intro q u x hp hq hxh
    obtain rfl : q = [] := List.suffix_nil.mp hq
    simp at hxh
  | cons a r ih =>
    intro q u x hp hq hxh
    have hsp := S.permitted_isSimplePath u (a :: r) hp
    obtain rfl : a = u := Option.some.inj hsp.1
    obtain ⟨pref, hpref⟩ := hq
    cases pref with
    | nil =>
      simp only [List.nil_append] at hpref
      subst hpref
      obtain rfl : x = a := Option.some.inj (hxh.symm.trans hsp.1)
      exact hp
    | cons b pref' =>
      simp only [List.cons_append, List.cons.injEq] at hpref
      cases r with
      | nil =>
        have hq_nil : q = [] := by
          have := congrArg List.length hpref.2
          simp only [List.length_append, List.length_nil] at this
          exact List.eq_nil_of_length_eq_zero (by omega)
        simp [hq_nil] at hxh
      | cons w t =>
        exact ih (hsuf a w t hp) ⟨pref', hpref.2⟩ hxh

/-- **Lemma 14.8 (local optimality of stable routes under no dispute wheel and policy consistency)**
([FeigenbaumSchapiraShenker2007], pp. 378–379): if `S` has no dispute wheel, is policy-consistent,
and has suffix-closed and extension-monotone permitted paths, then any stable assignment `π` is
locally optimal (every AS receives a route ranked at least as high as every permitted route). -/
theorem isLocallyOptimal_of_isStable_of_isPolicyConsistent (S : SPP V)
    (hfree : IsEmpty (DisputeWheel S))
    (hpc : S.IsPolicyConsistent) (hsuf : S.IsSuffixClosed) (hext : S.IsExtensionMonotone)
    {π : V → Option (List V)} (hπ : S.IsStable π) :
    S.IsLocallyOptimal π := by
  refine ⟨hπ.isPermittedAssignment, ?_⟩
  suffices hlen : ∀ n (p : List V), p.length = n → ∀ u, S.permitted u p →
      S.rank u (some p) ≤ S.rank u (π u) from fun u p hp => hlen p.length p rfl u hp
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro p hplen u hp
    by_cases hud : u = S.dest
    · subst hud
      rw [S.permitted_dest_iff.mp hp, hπ.1]
    · obtain ⟨w, t, rfl, hadj⟩ := S.exists_cons_cons_of_permitted hud hp
      have hpw : S.permitted w (w :: t) := hsuf u w t hp
      have hih_w : S.rank w (some (w :: t)) ≤ S.rank w (π w) :=
        ih (w :: t).length (by simp [← hplen]) (w :: t) rfl w hpw
      obtain ⟨Sw, hπw⟩ : ∃ Sw, π w = some Sw := by
        cases h : π w with
        | some Sw => exact ⟨Sw, rfl⟩
        | none =>
          rw [h, S.rank_none] at hih_w
          have := S.rank_pos w (w :: t) hpw
          omega
      have hSw_perm : S.permitted w Sw := hπ.permitted_of_eq_some hπw
      rw [hπw] at hih_w
      by_cases huSw : u ∉ Sw
      · have huSw_perm : S.permitted u (u :: Sw) :=
          hext u w Sw (w :: t) hadj hSw_perm hpw huSw hp hih_w
        have hpc_le : S.rank u (some (u :: w :: t)) ≤ S.rank u (some (u :: Sw)) :=
          hpc u w Sw (w :: t) hadj hSw_perm hpw huSw_perm hp hih_w
        have hchoice : S.IsChoice π u (some (u :: Sw)) :=
          Or.inr ⟨u :: Sw, rfl, huSw_perm, w, Sw, hadj, hπw, rfl⟩
        exact hpc_le.trans ((hπ.2 u hud).2 _ hchoice)
      · push Not at huSw
        by_contra hlt_u
        push Not at hlt_u
        obtain ⟨q_u, t_u, hSw_split⟩ := List.append_of_mem huSw
        have hπu : π u = some (u :: t_u) := hπ.suffix_eq_some hπw hSw_split
        set Su := u :: t_u
        have hSu_perm : S.permitted u Su := hπ.permitted_of_eq_some hπu
        let P (k : ℕ) : Prop :=
          ∃ r : List V, r.length = k ∧ ∃ x, r.head? = some x ∧ r <:+ (w :: t) ∧
            ∃ Sx, π x = some Sx ∧ u ∈ Sx
        have hexP : ∃ k, P k :=
          ⟨(w :: t).length, w :: t, rfl, w, rfl, List.suffix_refl _, Sw, hπw, huSw⟩
        classical
        obtain ⟨r, hr_len, x, hr_head, hr_suf, Sx, hπx, huSx⟩ := Nat.find_spec hexP
        have hr_perm : S.permitted x r := permitted_of_suffix hsuf hpw hr_suf hr_head
        have hSx_perm : S.permitted x Sx := hπ.permitted_of_eq_some hπx
        have hu_not_r : u ∉ r := by
          have hnodup := (S.permitted_isSimplePath u (u :: w :: t) hp).2.2.2
          exact fun hur => (List.nodup_cons.mp hnodup).1 (hr_suf.subset hur)
        have hux : u ≠ x := fun h => hu_not_r (h ▸ List.mem_of_head? hr_head)
        have hxd : x ≠ S.dest := by
          intro hEq
          subst hEq
          rw [hπ.1] at hπx
          obtain rfl := Option.some.inj hπx
          exact hud (List.mem_singleton.mp huSx)
        obtain ⟨y, r'', rfl, _⟩ := S.exists_cons_cons_of_permitted hxd hr_perm
        obtain ⟨z, s'', hSx_eq, _⟩ := S.exists_cons_cons_of_permitted hxd hSx_perm
        have hzy : z ≠ y := by
          intro hEq
          subst hEq
          have hπz : π z = some (z :: s'') :=
            hπ.suffix_eq_some hπx (q := [x]) (x := z) (t := s'') (by simpa using hSx_eq)
          have hu_in_tail : u ∈ z :: s'' := by
            rw [hSx_eq] at huSx
            exact (List.mem_cons.mp huSx).resolve_left hux
          have hshorter : P (z :: r'').length :=
            ⟨z :: r'', rfl, z, rfl, (List.suffix_cons x (z :: r'')).trans hr_suf, z :: s'', hπz,
              hu_in_tail⟩
          exact Nat.find_min hexP (by simp [← hr_len]) hshorter
        have hr_lt_n : (x :: y :: r'').length < n := by
          have := hr_suf.length_le
          simp only [← hplen, List.length_cons] at this ⊢
          omega
        have hih_x : S.rank x (some (x :: y :: r'')) ≤ S.rank x (some Sx) := by
          rw [← hπx]
          exact ih (x :: y :: r'').length hr_lt_n (x :: y :: r'') rfl x hr_perm
        have hstrict_x : S.rank x (some (x :: y :: r'')) < S.rank x (some Sx) := by
          refine lt_of_le_of_ne hih_x fun heq => hzy ?_
          have hnext := S.strict x Sx (x :: y :: r'') hSx_perm hr_perm heq.symm
          rw [hSx_eq] at hnext
          exact Option.some.inj hnext
        obtain ⟨pref_r, hpref_r⟩ := hr_suf
        have hrim0_eq : (u :: pref_r) ++ (x :: y :: r'') = u :: w :: t := by
          simp [hpref_r]
        obtain ⟨rim1, t_u', hSx_split⟩ := List.append_of_mem huSx
        have hπu' : π u = some (u :: t_u') := hπ.suffix_eq_some hπx hSx_split
        have htu_eq : u :: t_u' = Su := Option.some.inj (hπu'.symm.trans hπu)
        have hrim1_eq : rim1 ++ Su = Sx := by rw [← htu_eq, ← hSx_split]
        have hrim1_ne : rim1 ≠ [] := by
          rintro rfl
          rw [List.nil_append] at hrim1_eq
          have h1 := (S.permitted_isSimplePath x Sx hSx_perm).1
          have h2 := (S.permitted_isSimplePath u Su hSu_perm).1
          exact hux (Option.some.inj (h2.symm.trans (hrim1_eq ▸ h1)))
        exact hfree.false {
          size := 2
          size_pos := by decide
          node := ![u, x]
          pivot := ![Su, x :: y :: r'']
          rim := ![u :: pref_r, rim1]
          rim_nonempty := fun i => by fin_cases i <;> [exact List.cons_ne_nil _ _; exact hrim1_ne]
          pivot_permitted := fun i => by fin_cases i <;> assumption
          rim_pivot_permitted := fun i => by
            fin_cases i
            · simpa [hrim0_eq] using hp
            · simpa [hrim1_eq] using hSx_perm
          prefers := fun i => by
            fin_cases i
            · simpa [hrim0_eq, ← hπu] using hlt_u
            · simpa [hrim1_eq] using hstrict_x
        }

/-- **Lemma 14.8 (convergence and uniqueness form)** ([FeigenbaumSchapiraShenker2007],
pp. 378–379): without a dispute wheel and under policy consistency, suffix-closedness, and
extension-monotonicity, `S` has a unique stable route assignment `π` that is locally optimal, and
asynchronous best-response BGP converges to `π` under every fair schedule. -/
theorem existsUnique_isStable_locallyOptimal_of_isEmpty_disputeWheel (S : SPP V)
    (hfree : IsEmpty (DisputeWheel S))
    (hpc : S.IsPolicyConsistent) (hsuf : S.IsSuffixClosed) (hext : S.IsExtensionMonotone) :
    ∃! π, S.IsStable π ∧ S.IsLocallyOptimal π := by
  obtain ⟨π, hπ, huniq⟩ := S.existsUnique_isStable_of_isEmpty_disputeWheel hfree
  exact ⟨π, ⟨hπ, S.isLocallyOptimal_of_isStable_of_isPolicyConsistent hfree hpc hsuf hext hπ⟩,
    fun π' hπ' => huniq π' hπ'.1⟩

end SPP

/-! ### Gao–Rexford valley-free closure and Theorem 14.7 -/

namespace GaoRexfordConditions

variable {S : SPP V}

/-- Valley-free permitted paths (`permitted u p ↔ IsSimplePath G u dest p ∧ IsValleyFree rel p`)
are automatically suffix-closed. -/
theorem isSuffixClosed_of_valleyFree (hGR : GaoRexfordConditions S)
    (hvf : ∀ u p, S.permitted u p ↔ IsSimplePath S.graph u S.dest p ∧ IsValleyFree hGR.rel p) :
    S.IsSuffixClosed := by
  intro u w t hp
  obtain ⟨⟨_, hlast, hchain, hnodup⟩, hval⟩ := (hvf u (u :: w :: t)).mp hp
  refine (hvf w (w :: t)).mpr ⟨⟨rfl, by simpa only [List.getLast?_cons_cons] using hlast,
    (List.isChain_cons_cons.mp hchain).2, (List.nodup_cons.mp hnodup).2⟩, ?_⟩
  cases t with
  | nil => trivial
  | cons c rest => exact hval.2

/-- **Gao–Rexford preference-monotone extension closure**: when permitted paths are precisely the
valley-free simple paths (`permitted u p ↔ IsSimplePath G u dest p ∧ IsValleyFree rel p`),
Gao–Rexford's `PreferCustomer` and `IsValleyFree` conditions automatically imply
`S.IsExtensionMonotone` (discharging Case I of Lemma 14.8 with zero extra assumptions). -/
theorem isExtensionMonotone_of_valleyFree (hGR : GaoRexfordConditions S)
    (hvf : ∀ u p, S.permitted u p ↔ IsSimplePath S.graph u S.dest p ∧ IsValleyFree hGR.rel p) :
    S.IsExtensionMonotone := by
  intro u w Q R hadj hQ hR huQ huR hle
  obtain ⟨hQ_sp, hQ_vf⟩ := (hvf w Q).mp hQ
  obtain ⟨hR_sp, hR_vf⟩ := (hvf w R).mp hR
  obtain ⟨_, huR_vf⟩ := (hvf u (u :: R)).mp huR
  cases Q with
  | nil => exact (hQ_sp.ne_nil rfl).elim
  | cons w' Qtail =>
    have hw' : w' = w := Option.some.inj hQ_sp.1
    subst hw'
    refine (hvf u (u :: w' :: Qtail)).mpr
      ⟨⟨rfl, by simpa only [List.getLast?_cons_cons] using hQ_sp.2.1,
        List.isChain_cons_cons.mpr ⟨hadj, hQ_sp.2.2.1⟩,
        List.nodup_cons.mpr ⟨huQ, hQ_sp.2.2.2⟩⟩, ?_⟩
    cases Qtail with
    | nil => trivial
    | cons q₁ Qrest =>
      refine ⟨fun hne_prov => ?_, hQ_vf⟩
      have hwd : w' ≠ S.dest := by
        intro hEq
        subst hEq
        have := S.permitted_dest_iff.mp hQ
        simp at this
      obtain ⟨r₁, Rrest, rfl, _⟩ := S.exists_cons_cons_of_permitted hwd hR
      have hwr₁ : hGR.rel w' r₁ = .customer := huR_vf.1 hne_prov
      by_contra hne_cust
      have hlt := hGR.preferCustomer w' r₁ q₁ Rrest Qrest hR hQ hwr₁ hne_cust
      omega

/-- **Theorem 14.7 (convergence and welfare maximization)** ([FeigenbaumSchapiraShenker2007],
p. 378): under Gao–Rexford commercial constraints (with valley-free permitted paths) and policy
consistency, BGP converges under every fair activation schedule to the unique stable route
allocation `π`, which is locally optimal and maximizes total social welfare over all permitted
route allocations. -/
theorem exists_converges_locallyOptimal_welfareMax (hGR : GaoRexfordConditions S)
    (rv : RouteValuation S)
    (hvf : ∀ u p, S.permitted u p ↔ IsSimplePath S.graph u S.dest p ∧ IsValleyFree hGR.rel p)
    (hpc : rv.IsPolicyConsistent) (sched : ℕ → V) (hfair : SPP.IsFair sched) :
    ∃ π, S.IsStable π ∧ S.IsLocallyOptimal π ∧
      (∀ π', S.IsPermittedAssignment π' → rv.socialWelfare π' ≤ rv.socialWelfare π) ∧
      (∀ π', S.IsStable π' → π' = π) ∧
      ∃ T, ∀ t ≥ T, S.run sched S.initAssignment t = π := by
  obtain ⟨π, hπ, T, hconv⟩ := hGR.exists_converges sched hfair
  have hfree := hGR.isEmpty_disputeWheel
  have hpc' := (SPP.isPolicyConsistent_iff_routeValuation rv).mp hpc
  have hopt := S.isLocallyOptimal_of_isStable_of_isPolicyConsistent hfree hpc'
    (hGR.isSuffixClosed_of_valleyFree hvf) (hGR.isExtensionMonotone_of_valleyFree hvf) hπ
  exact ⟨π, hπ, hopt, fun π' hperm => hopt.socialWelfare_le rv hperm,
    fun π' hπ' => S.subsingleton_isStable_of_isEmpty_disputeWheel hfree hπ' hπ, T, hconv⟩

end GaoRexfordConditions

/-! ### Hereditary robustness on AS subinstances (Remark 14.9, p. 379) -/

namespace SPP

/-- Induced **subinstance** of an `SPP` obtained by restricting to a subset `U : Finset V`
containing `S.dest` and a graph `H` on `{v // v ∈ U}` ([FeigenbaumSchapiraShenker2007],
Remark 14.9, p. 379). -/
def subinstance (S : SPP V) (U : Finset V) (hd : S.dest ∈ U)
    (H : SimpleGraph {v // v ∈ U}) :
    SPP {v // v ∈ U} where
  graph := H
  dest := ⟨S.dest, hd⟩
  permitted u p := IsSimplePath H u ⟨S.dest, hd⟩ p ∧ S.permitted u.val (p.map Subtype.val)
  permitted_isSimplePath _ _ h := h.1
  permitted_dest := ⟨⟨rfl, rfl, List.isChain_singleton _, List.nodup_singleton _⟩,
    by simpa using S.permitted_dest⟩
  rank u o := S.rank u.val (o.map (List.map Subtype.val))
  rank_none u := S.rank_none u.val
  rank_pos u p h := S.rank_pos u.val (p.map Subtype.val) h.2
  strict u p₁ p₂ h₁ h₂ hr := by
    have hnext := S.strict u.val (p₁.map Subtype.val) (p₂.map Subtype.val) h₁.2 h₂.2 hr
    cases p₁ with
    | nil => exact (h₁.1.ne_nil rfl).elim
    | cons a₁ t₁ =>
      cases p₂ with
      | nil => exact (h₂.1.ne_nil rfl).elim
      | cons a₂ t₂ =>
        cases t₁ with
        | nil =>
          cases t₂ with
          | nil => rfl
          | cons b₂ r₂ => simp at hnext
        | cons b₁ r₁ =>
          cases t₂ with
          | nil => simp at hnext
          | cons b₂ r₂ =>
            simp only [List.map_cons, List.tail_cons, List.head?_cons, Option.some.injEq] at hnext ⊢
            exact Subtype.ext hnext

/-- Every dispute wheel of a subinstance lifts to a dispute wheel of `S`. -/
private def liftDisputeWheel {S : SPP V} {U : Finset V} {hd : S.dest ∈ U}
    {H : SimpleGraph {v // v ∈ U}}
    (W : DisputeWheel (S.subinstance U hd H)) : DisputeWheel S where
  size := W.size
  size_pos := W.size_pos
  node i := (W.node i).val
  pivot i := (W.pivot i).map Subtype.val
  rim i := (W.rim i).map Subtype.val
  rim_nonempty i := by
    intro h
    exact W.rim_nonempty i (List.map_eq_nil_iff.mp h)
  pivot_permitted i := (W.pivot_permitted i).2
  rim_pivot_permitted i := by
    simpa only [List.map_append] using (W.rim_pivot_permitted i).2
  prefers i := by
    have h := W.prefers i
    simpa only [subinstance, Option.map_some, List.map_append] using h

/-- **Remark 14.9 (dispute-wheel freeness is hereditary)** ([FeigenbaumSchapiraShenker2007],
p. 379). -/
theorem subinstance_isEmpty_disputeWheel {S : SPP V} (hfree : IsEmpty (DisputeWheel S))
    (U : Finset V) (hd : S.dest ∈ U) (H : SimpleGraph {v // v ∈ U}) :
    IsEmpty (DisputeWheel (S.subinstance U hd H)) :=
  ⟨fun W => hfree.false (liftDisputeWheel W)⟩

/-- **Remark 14.9 (policy consistency is hereditary)** ([FeigenbaumSchapiraShenker2007],
p. 379). -/
theorem subinstance_isPolicyConsistent {S : SPP V} (hpc : S.IsPolicyConsistent)
    (U : Finset V) (hd : S.dest ∈ U)
    (H : SimpleGraph {v // v ∈ U}) (hH : ∀ u v, H.Adj u v → S.graph.Adj u.val v.val) :
    (S.subinstance U hd H).IsPolicyConsistent := by
  intro u w Q R hadj hQ hR huQ huR hle
  exact hpc u.val w.val (Q.map Subtype.val) (R.map Subtype.val) (hH u w hadj) hQ.2 hR.2
    (by simpa only [List.map_cons] using huQ.2)
    (by simpa only [List.map_cons] using huR.2) hle

/-- **Remark 14.9 (suffix-closedness is hereditary)**. -/
theorem subinstance_isSuffixClosed {S : SPP V} (hsuf : S.IsSuffixClosed)
    (U : Finset V) (hd : S.dest ∈ U) (H : SimpleGraph {v // v ∈ U}) :
    (S.subinstance U hd H).IsSuffixClosed := by
  intro u w t hp
  rcases hp with ⟨⟨_, hlast, hchain, hnodup⟩, hperm⟩
  exact ⟨⟨rfl, by simpa only [List.getLast?_cons_cons] using hlast,
      (List.isChain_cons_cons.mp hchain).2, (List.nodup_cons.mp hnodup).2⟩,
    hsuf u.val w.val (t.map Subtype.val) (by simpa only [List.map_cons] using hperm)⟩

/-- **Remark 14.9 (extension-monotonicity is hereditary)**. -/
theorem subinstance_isExtensionMonotone {S : SPP V} (hext : S.IsExtensionMonotone)
    (U : Finset V) (hd : S.dest ∈ U)
    (H : SimpleGraph {v // v ∈ U}) (hH : ∀ u v, H.Adj u v → S.graph.Adj u.val v.val) :
    (S.subinstance U hd H).IsExtensionMonotone := by
  intro u w Q R hadj hQ hR huQ huR hle
  have hspQ : IsSimplePath H u ⟨S.dest, hd⟩ (u :: Q) := by
    cases Q with
    | nil => exact (hQ.1.ne_nil rfl).elim
    | cons a t =>
      obtain rfl : a = w := Option.some.inj hQ.1.1
      exact ⟨rfl, by simpa only [List.getLast?_cons_cons] using hQ.1.2.1,
        List.isChain_cons_cons.mpr ⟨hadj, hQ.1.2.2.1⟩,
        List.nodup_cons.mpr ⟨huQ, hQ.1.2.2.2⟩⟩
  have hu_not_map : u.val ∉ Q.map Subtype.val := by
    intro hm
    obtain ⟨y, hyQ, hy_eq⟩ := List.mem_map.mp hm
    exact huQ (Subtype.ext hy_eq ▸ hyQ)
  exact ⟨hspQ, by
    simpa only [List.map_cons] using hext u.val w.val (Q.map Subtype.val) (R.map Subtype.val)
      (hH u w hadj) hQ.2 hR.2 hu_not_map (by simpa only [List.map_cons] using huR.2) hle⟩

end SPP

omit [Fintype V] [DecidableEq V] in
private theorem isValleyFree_map_subtype {U : Finset V} (rel : V → V → CommercialRel) :
    ∀ p : List {v // v ∈ U},
      IsValleyFree (fun u v : {v // v ∈ U} => rel u.val v.val) p ↔
      IsValleyFree rel (p.map Subtype.val)
  | [] => Iff.rfl
  | [_] => Iff.rfl
  | [_, _] => Iff.rfl
  | _ :: b :: c :: rest =>
    and_congr Iff.rfl (isValleyFree_map_subtype rel (b :: c :: rest))

/-- **Remark 14.9 (Gao–Rexford constraints are hereditary)** ([FeigenbaumSchapiraShenker2007],
p. 379): every subinstance of a Gao–Rexford `SPP` satisfies the Gao–Rexford constraints. -/
def GaoRexfordConditions.subinstance {S : SPP V} (hGR : GaoRexfordConditions S)
    (U : Finset V) (hd : S.dest ∈ U)
    (H : SimpleGraph {v // v ∈ U}) (hH : ∀ u v, H.Adj u v → S.graph.Adj u.val v.val) :
    GaoRexfordConditions (S.subinstance U hd H) where
  rel u v := hGR.rel u.val v.val
  rel_symm u v hadj := hGR.rel_symm u.val v.val (hH u v hadj)
  noCustomerProviderCycle := by
    have hmap : ∀ u v : {v // v ∈ U},
        Relation.TransGen (IsProviderOf H (fun a b => hGR.rel a.val b.val)) u v →
        Relation.TransGen (IsProviderOf S.graph hGR.rel) u.val v.val := by
      intro u v h
      induction h with
      | single h1 => exact .single ⟨hH _ _ h1.1, h1.2⟩
      | tail _ h2 ih => exact ih.tail ⟨hH _ _ h2.1, h2.2⟩
    intro u hcyc
    exact hGR.noCustomerProviderCycle u.val (hmap u u hcyc)
  valleyFree u p hp := (isValleyFree_map_subtype hGR.rel p).mpr (hGR.valleyFree u.val _ hp.2)
  preferCustomer u v₁ v₂ t₁ t₂ h₁ h₂ hc₁ hc₂ :=
    hGR.preferCustomer u.val v₁.val v₂.val (t₁.map Subtype.val) (t₂.map Subtype.val)
      (by simpa only [List.map_cons] using h₁.2)
      (by simpa only [List.map_cons] using h₂.2) hc₁ hc₂

/-- **Remark 14.9 (hereditary local optimality and convergence on every subinstance)**
([FeigenbaumSchapiraShenker2007], p. 379). -/
theorem GaoRexfordConditions.subinstance_exists_converges_locallyOptimal
    {S : SPP V} (hGR : GaoRexfordConditions S)
    (hvf : ∀ u p, S.permitted u p ↔ IsSimplePath S.graph u S.dest p ∧ IsValleyFree hGR.rel p)
    (hpc : S.IsPolicyConsistent)
    (U : Finset V) (hd : S.dest ∈ U)
    (H : SimpleGraph {v // v ∈ U}) (hH : ∀ u v, H.Adj u v → S.graph.Adj u.val v.val)
    (sched : ℕ → {v // v ∈ U}) (hfair : SPP.IsFair sched) :
    let S' := S.subinstance U hd H
    ∃ π, S'.IsStable π ∧ S'.IsLocallyOptimal π ∧
      ∃ T, ∀ t ≥ T, S'.run sched S'.initAssignment t = π := by
  dsimp only
  let S' := S.subinstance U hd H
  have hGR' := hGR.subinstance U hd H hH
  obtain ⟨π, hπ, T, hconv⟩ := hGR'.exists_converges sched hfair
  have hopt := S'.isLocallyOptimal_of_isStable_of_isPolicyConsistent hGR'.isEmpty_disputeWheel
    (S.subinstance_isPolicyConsistent hpc U hd H hH)
    (S.subinstance_isSuffixClosed (hGR.isSuffixClosed_of_valleyFree hvf) U hd H)
    (S.subinstance_isExtensionMonotone (hGR.isExtensionMonotone_of_valleyFree hvf) U hd H hH) hπ
  exact ⟨π, hπ, hopt, T, hconv⟩

/-! ### BGP as a distributed mechanism: Theorem 14.7 and Remark 14.10 (pp. 378–379) -/

/-- A **strategic BGP policy** chosen by AS `u` in an AS graph `G` with destination `dest` and
admitted route set `basePermitted u`: an AS may arbitrarily restrict its import/export permitted
routes to any subset `permitted ⊆ basePermitted u` (retaining `[dest]` at `dest`) and specify any
GSW-strict route-selection ranking `rank`. -/
structure BGPNodePolicy (G : SimpleGraph V) (dest : V) (basePermitted : V → List V → Prop)
    (u : V) where
  /-- Reported / filtered permitted routes for AS `u`. -/
  permitted : List V → Prop
  /-- Every strategically permitted route lies in `basePermitted u`. -/
  permitted_sub : ∀ p, permitted p → basePermitted u p
  /-- The destination always permits `[dest]`. -/
  permitted_dest : u = dest → permitted [dest]
  /-- Strategic route-selection ranking (`0` for `none`). -/
  rank : Option (List V) → ℕ
  /-- `none` has rank `0`. -/
  rank_none : rank none = 0
  /-- Every permitted route has positive rank. -/
  rank_pos : ∀ p, permitted p → 0 < rank (some p)
  /-- Distinct next hops receive distinct strategic ranks. -/
  strict : ∀ p₁ p₂, permitted p₁ → permitted p₂ →
    rank (some p₁) = rank (some p₂) → p₁.tail.head? = p₂.tail.head?

/-- Assemble a profile of strategic BGP node policies into an `SPP V`. -/
@[expose] def bgpPolicyProfileToSPP {G : SimpleGraph V} {dest : V}
    {basePermitted : V → List V → Prop}
    (hbase : ∀ u p, basePermitted u p → IsSimplePath G u dest p)
    (σ : ∀ u, BGPNodePolicy G dest basePermitted u) : SPP V where
  graph := G
  dest := dest
  permitted u p := (σ u).permitted p
  permitted_isSimplePath u p hp := hbase u p ((σ u).permitted_sub p hp)
  permitted_dest := (σ dest).permitted_dest rfl
  rank u o := (σ u).rank o
  rank_none u := (σ u).rank_none
  rank_pos u p hp := (σ u).rank_pos p hp
  strict u p₁ p₂ h₁ h₂ hr := (σ u).strict p₁ p₂ h₁ h₂ hr

/-- Outcome computed by BGP on a strategic policy profile `σ`: if the resulting `SPP` admits a
unique stable route assignment `π`, BGP outputs `π`; otherwise (divergence / multiple equilibria /
no stable assignment) it outputs the trivial disconnected assignment (utility `0` for all source
ASes). -/
noncomputable def bgpPolicyOutcome {G : SimpleGraph V} {dest : V}
    {basePermitted : V → List V → Prop}
    (hbase : ∀ u p, basePermitted u p → IsSimplePath G u dest p)
    (σ : ∀ u, BGPNodePolicy G dest basePermitted u) : V → Option (List V) := by
  classical
  let S := bgpPolicyProfileToSPP hbase σ
  exact if h : ∃! π, S.IsStable π then h.choose else S.initAssignment

theorem bgpPolicyOutcome_isPermitted {G : SimpleGraph V} {dest : V}
    {basePermitted : V → List V → Prop}
    (hbase : ∀ u p, basePermitted u p → IsSimplePath G u dest p)
    (hdest : basePermitted dest [dest])
    (σ : ∀ u, BGPNodePolicy G dest basePermitted u) (u : V) (p : List V)
    (hp : bgpPolicyOutcome hbase σ u = some p) : basePermitted u p := by
  unfold bgpPolicyOutcome at hp
  dsimp only at hp
  split_ifs at hp with h
  · exact (σ u).permitted_sub p (h.choose_spec.1.permitted_of_eq_some hp)
  · simp only [SPP.initAssignment, bgpPolicyProfileToSPP] at hp
    by_cases hu : u = dest
    · subst hu
      simp only [↓reduceIte, Option.some.injEq] at hp
      exact hp ▸ hdest
    · simp [hu] at hp

/-- **BGP as a distributed mechanism** ([FeigenbaumSchapiraShenker2007], §14.3.2–14.3.3,
Definition 14.4 and Theorem 14.7, pp. 375–378): each AS `u` has private type in `Θ u` determining
its truthful ranking `honestRank u θu`, and strategic action space `BGPNodePolicy` allowing
arbitrary import filtering and preference misreporting. -/
@[expose] noncomputable def bgpPolicyMechanism {G : SimpleGraph V} {dest : V}
    {basePermitted : V → List V → Prop}
    (hbase : ∀ u p, basePermitted u p → IsSimplePath G u dest p)
    {Θ : V → Type*}
    (honestRank : ∀ u, Θ u → Option (List V) → ℕ)
    (honestRank_none : ∀ u θu, honestRank u θu none = 0)
    (honestRank_pos : ∀ u θu p, basePermitted u p → 0 < honestRank u θu (some p))
    (honestRank_strict : ∀ u θu p₁ p₂, basePermitted u p₁ → basePermitted u p₂ →
      honestRank u θu (some p₁) = honestRank u θu (some p₂) → p₁.tail.head? = p₂.tail.head?)
    (hdest : basePermitted dest [dest]) :
    DistributedMechanism V Θ (BGPNodePolicy G dest basePermitted) (V → Option (List V)) where
  outcome := bgpPolicyOutcome hbase
  prescribed u θu :=
    { permitted := basePermitted u
      permitted_sub := fun _ h => h
      permitted_dest := fun hu => hu ▸ hdest
      rank := honestRank u θu
      rank_none := honestRank_none u θu
      rank_pos := honestRank_pos u θu
      strict := honestRank_strict u θu }

/-- **Theorem 14.7 & Remark 14.10 (deviation-proofness of BGP)** ([FeigenbaumSchapiraShenker2007],
pp. 378–379): under no dispute wheel (in particular, under Gao–Rexford constraints) and policy
consistency across all admitted type profiles `θ`, honest BGP execution is **deviation-proof**
(no coalition of ASes can jointly misreport preferences or filter routes to strictly improve any
AS's utility). -/
theorem bgpPolicyMechanism_isDeviationProof {G : SimpleGraph V} {dest : V}
    {basePermitted : V → List V → Prop}
    (hbase : ∀ u p, basePermitted u p → IsSimplePath G u dest p)
    (hdest : basePermitted dest [dest])
    {Θ : V → Type*}
    (honestRank : ∀ u, Θ u → Option (List V) → ℕ)
    (honestRank_none : ∀ u θu, honestRank u θu none = 0)
    (honestRank_pos : ∀ u θu p, basePermitted u p → 0 < honestRank u θu (some p))
    (honestRank_strict : ∀ u θu p₁ p₂, basePermitted u p₁ → basePermitted u p₂ →
      honestRank u θu (some p₁) = honestRank u θu (some p₂) → p₁.tail.head? = p₂.tail.head?)
    (val : ∀ u, Option (List V) → Θ u → ℝ)
    (hval_none : ∀ u θu, val u none θu = 0)
    (hval_nonneg : ∀ u o θu, 0 ≤ val u o θu)
    (hrank_iff : ∀ u θu p q, basePermitted u p → basePermitted u q →
      (honestRank u θu (some p) ≤ honestRank u θu (some q) ↔
        val u (some p) θu ≤ val u (some q) θu))
    (hfree : ∀ θ : ∀ u, Θ u,
      IsEmpty (DisputeWheel (bgpPolicyProfileToSPP hbase
        (fun u => (bgpPolicyMechanism hbase honestRank honestRank_none honestRank_pos
          honestRank_strict hdest).prescribed u (θ u)))))
    (hpc : ∀ θ : ∀ u, Θ u,
      (bgpPolicyProfileToSPP hbase
        (fun u => (bgpPolicyMechanism hbase honestRank honestRank_none honestRank_pos
          honestRank_strict hdest).prescribed u (θ u))).IsPolicyConsistent)
    (hsuf : ∀ θ : ∀ u, Θ u,
      (bgpPolicyProfileToSPP hbase
        (fun u => (bgpPolicyMechanism hbase honestRank honestRank_none honestRank_pos
          honestRank_strict hdest).prescribed u (θ u))).IsSuffixClosed)
    (hext : ∀ θ : ∀ u, Θ u,
      (bgpPolicyProfileToSPP hbase
        (fun u => (bgpPolicyMechanism hbase honestRank honestRank_none honestRank_pos
          honestRank_strict hdest).prescribed u (θ u))).IsExtensionMonotone) :
    (bgpPolicyMechanism hbase honestRank honestRank_none honestRank_pos
      honestRank_strict hdest).IsDeviationProof
      (fun u π θu => val u (π u) θu)
      (bgpPolicyMechanism hbase honestRank honestRank_none honestRank_pos
        honestRank_strict hdest).prescribed := by
  let d := bgpPolicyMechanism hbase honestRank honestRank_none honestRank_pos
    honestRank_strict hdest
  refine DistributedMechanism.isDeviationProof_of_forall_max fun θ σ u => ?_
  let S := bgpPolicyProfileToSPP hbase (fun j => d.prescribed j (θ j))
  have huniq : ∃! π, S.IsStable π := S.existsUnique_isStable_of_isEmpty_disputeWheel (hfree θ)
  have hout_hon : d.outcome (fun j => d.prescribed j (θ j)) = huniq.choose := by
    change bgpPolicyOutcome hbase (fun j => d.prescribed j (θ j)) = huniq.choose
    unfold bgpPolicyOutcome
    exact dite_eq_left huniq
  have hopt : S.IsLocallyOptimal huniq.choose :=
    S.isLocallyOptimal_of_isStable_of_isPolicyConsistent (hfree θ) (hpc θ) (hsuf θ) (hext θ)
      huniq.choose_spec.1
  let rv : RouteValuation S :=
    { val := fun j o => val j o (θ j)
      val_none := fun j => hval_none j (θ j)
      val_nonneg := fun j o => hval_nonneg j o (θ j)
      rank_le_iff := fun j p q hp hq => hrank_iff j (θ j) p q hp hq }
  have hperm_σ : S.IsPermittedAssignment (d.outcome σ) := fun j p hp =>
    bgpPolicyOutcome_isPermitted hbase hdest σ j p hp
  rw [hout_hon]
  exact hopt.val_le rv hperm_σ u

/-- **Theorem 14.7 & Remark 14.10 (collusion-proof ex-post Nash equilibrium of BGP)**
([FeigenbaumSchapiraShenker2007], pp. 378–379): immediate corollary of
`bgpPolicyMechanism_isDeviationProof`. -/
theorem bgpPolicyMechanism_isCollusionProofExPostNash {G : SimpleGraph V} {dest : V}
    {basePermitted : V → List V → Prop}
    (hbase : ∀ u p, basePermitted u p → IsSimplePath G u dest p)
    (hdest : basePermitted dest [dest])
    {Θ : V → Type*}
    (honestRank : ∀ u, Θ u → Option (List V) → ℕ)
    (honestRank_none : ∀ u θu, honestRank u θu none = 0)
    (honestRank_pos : ∀ u θu p, basePermitted u p → 0 < honestRank u θu (some p))
    (honestRank_strict : ∀ u θu p₁ p₂, basePermitted u p₁ → basePermitted u p₂ →
      honestRank u θu (some p₁) = honestRank u θu (some p₂) → p₁.tail.head? = p₂.tail.head?)
    (val : ∀ u, Option (List V) → Θ u → ℝ)
    (hval_none : ∀ u θu, val u none θu = 0)
    (hval_nonneg : ∀ u o θu, 0 ≤ val u o θu)
    (hrank_iff : ∀ u θu p q, basePermitted u p → basePermitted u q →
      (honestRank u θu (some p) ≤ honestRank u θu (some q) ↔
        val u (some p) θu ≤ val u (some q) θu))
    (hfree : ∀ θ : ∀ u, Θ u,
      IsEmpty (DisputeWheel (bgpPolicyProfileToSPP hbase
        (fun u => (bgpPolicyMechanism hbase honestRank honestRank_none honestRank_pos
          honestRank_strict hdest).prescribed u (θ u)))))
    (hpc : ∀ θ : ∀ u, Θ u,
      (bgpPolicyProfileToSPP hbase
        (fun u => (bgpPolicyMechanism hbase honestRank honestRank_none honestRank_pos
          honestRank_strict hdest).prescribed u (θ u))).IsPolicyConsistent)
    (hsuf : ∀ θ : ∀ u, Θ u,
      (bgpPolicyProfileToSPP hbase
        (fun u => (bgpPolicyMechanism hbase honestRank honestRank_none honestRank_pos
          honestRank_strict hdest).prescribed u (θ u))).IsSuffixClosed)
    (hext : ∀ θ : ∀ u, Θ u,
      (bgpPolicyProfileToSPP hbase
        (fun u => (bgpPolicyMechanism hbase honestRank honestRank_none honestRank_pos
          honestRank_strict hdest).prescribed u (θ u))).IsExtensionMonotone) :
    (bgpPolicyMechanism hbase honestRank honestRank_none honestRank_pos
      honestRank_strict hdest).IsCollusionProofExPostNash
      (fun u π θu => val u (π u) θu)
      (bgpPolicyMechanism hbase honestRank honestRank_none honestRank_pos
        honestRank_strict hdest).prescribed :=
  (bgpPolicyMechanism_isDeviationProof hbase hdest honestRank honestRank_none honestRank_pos
    honestRank_strict val hval_none hval_nonneg hrank_iff hfree hpc hsuf
    hext).isCollusionProofExPostNash

end PolicyConsistency

/-! ## 4. Exercise 14.6: Next-hop and metric-based policies (p. 384) -/

section NextHopAndMetric

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Total edge length of a route `p` under a link-length function `len : V → V → ℝ`. -/
@[expose] def pathLength (len : V → V → ℝ) : List V → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => len a b + pathLength len (b :: rest)

/-- **Exercise 14.6 (next-hop policies)** ([FeigenbaumSchapiraShenker2007], §14.3.3.1, p. 378, and
Exercise 14.6, p. 384): if every AS's route valuation depends solely on the route's next hop, then
policy consistency holds. -/
theorem RouteValuation.isPolicyConsistent_of_nextHop {S : SPP V} (rv : RouteValuation S)
    (hnh : ∀ u p₁ p₂, S.permitted u p₁ → S.permitted u p₂ →
      p₁.tail.head? = p₂.tail.head? → rv.val u (some p₁) = rv.val u (some p₂)) :
    rv.IsPolicyConsistent := by
  intro u w Q R _ hQ hR huQ huR _
  have hQ_hd : Q.head? = some w := (S.permitted_isSimplePath w Q hQ).1
  have hR_hd : R.head? = some w := (S.permitted_isSimplePath w R hR).1
  exact (hnh u (u :: R) (u :: Q) huR huQ (by simp [hQ_hd, hR_hd])).le

/-- **Exercise 14.6 (metric-based policies)** ([FeigenbaumSchapiraShenker2007], §14.3.3.1, p. 378,
and Exercise 14.6, p. 384): if there is an edge metric `len : V → V → ℝ` such that every AS prefers
shorter routes (weakly higher valuation iff weakly smaller total path length), then policy
consistency holds. -/
theorem RouteValuation.isPolicyConsistent_of_metric {S : SPP V} (rv : RouteValuation S)
    (len : V → V → ℝ)
    (hmet : ∀ u p₁ p₂, S.permitted u p₁ → S.permitted u p₂ →
      (rv.val u (some p₁) ≤ rv.val u (some p₂) ↔ pathLength len p₂ ≤ pathLength len p₁)) :
    rv.IsPolicyConsistent := by
  intro u w Q R _ hQ hR huQ huR hle
  have hlen : pathLength len Q ≤ pathLength len R := (hmet w R Q hR hQ).mp hle
  refine (hmet u (u :: R) (u :: Q) huR huQ).mpr ?_
  cases Q with
  | nil => exact ((S.permitted_isSimplePath w [] hQ).ne_nil rfl).elim
  | cons a₁ t₁ =>
    cases R with
    | nil => exact ((S.permitted_isSimplePath w [] hR).ne_nil rfl).elim
    | cons a₂ t₂ =>
      have ha₁ : a₁ = w := Option.some.inj (S.permitted_isSimplePath w (a₁ :: t₁) hQ).1
      have ha₂ : a₂ = w := Option.some.inj (S.permitted_isSimplePath w (a₂ :: t₂) hR).1
      subst ha₁; subst ha₂
      simp only [pathLength] at hlen ⊢
      linarith

end NextHopAndMetric

/-! ## 5. Figure 14.5 (Gao–Rexford suboptimal welfare family, p. 377) and Exercise 14.7 (p. 384) -/

section Witnesses

/-- Adjacency of the 5-node AS graph of Figure 14.5 ([FeigenbaumSchapiraShenker2007], p. 377):
`0 = d`, with edges `(0, 1), (0, 2), (1, 3), (2, 3), (3, 4)`. -/
private def fig145Adj (u v : Fin 5) : Prop :=
  (u = 0 ∧ (v = 1 ∨ v = 2)) ∨
  (u = 1 ∧ (v = 0 ∨ v = 3)) ∨
  (u = 2 ∧ (v = 0 ∨ v = 3)) ∨
  (u = 3 ∧ (v = 1 ∨ v = 2 ∨ v = 4)) ∨
  (u = 4 ∧ v = 3)

/-- The 5-node AS graph of Figure 14.5 ([FeigenbaumSchapiraShenker2007], p. 377). -/
def fig145Graph : SimpleGraph (Fin 5) where
  Adj := fig145Adj
  symm := ⟨fun u v h => by fin_cases u <;> fin_cases v <;> simp_all [fig145Adj]⟩
  loopless := ⟨fun u h => by fin_cases u <;> simp [fig145Adj] at h⟩

/-- Commercial relationships of Figure 14.5: `0` is a customer of `1, 2`; `1, 2` are customers of
`3`; `3` is a customer of `4`. -/
def fig145Rel (u v : Fin 5) : CommercialRel :=
  match u.val, v.val with
  | 1, 0 => .customer
  | 2, 0 => .customer
  | 3, 1 => .customer
  | 3, 2 => .customer
  | 4, 3 => .customer
  | 0, 1 => .provider
  | 0, 2 => .provider
  | 1, 3 => .provider
  | 2, 3 => .provider
  | 3, 4 => .provider
  | _, _ => .peer

/-- The 5-node **Figure 14.5** `SPP` ([FeigenbaumSchapiraShenker2007], p. 377):
all valley-free simple paths are permitted, with preferences `1d ≻ 132d`, `2d ≻ 231d`, `31d ≻ 32d`,
and `432d ≻ 431d`. -/
def suboptimalGaoRexford : SPP (Fin 5) where
  graph := fig145Graph
  dest := 0
  permitted u p :=
    (u = 0 ∧ p = [0]) ∨
    (u = 1 ∧ (p = [1, 0] ∨ p = [1, 3, 2, 0])) ∨
    (u = 2 ∧ (p = [2, 0] ∨ p = [2, 3, 1, 0])) ∨
    (u = 3 ∧ (p = [3, 1, 0] ∨ p = [3, 2, 0])) ∨
    (u = 4 ∧ (p = [4, 3, 2, 0] ∨ p = [4, 3, 1, 0]))
  permitted_isSimplePath := by
    intro u p hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ |
        ⟨rfl, rfl | rfl⟩ <;>
      refine ⟨rfl, rfl, ?_, by decide⟩ <;> simp [fig145Graph, fig145Adj]
  permitted_dest := Or.inl ⟨rfl, rfl⟩
  rank _ o :=
    match o with
    | none => 0
    | some p =>
      match p with
      | [0] => 1
      | [1, 0] => 2
      | [1, 3, 2, 0] => 1
      | [2, 0] => 2
      | [2, 3, 1, 0] => 1
      | [3, 1, 0] => 2
      | [3, 2, 0] => 1
      | [4, 3, 2, 0] => 2
      | [4, 3, 1, 0] => 1
      | _ => 1
  rank_none _ := rfl
  rank_pos := by
    intro u p hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ |
        ⟨rfl, rfl | rfl⟩ <;> decide
  strict := by
    intro u p₁ p₂ h₁ h₂ hr
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ |
        ⟨rfl, rfl | rfl⟩ <;>
      rcases h₂ with ⟨h, rfl⟩ | ⟨h, rfl | rfl⟩ | ⟨h, rfl | rfl⟩ | ⟨h, rfl | rfl⟩ |
        ⟨h, rfl | rfl⟩ <;> simp_all

/-- Real route valuations of Figure 14.5 parameterized by `α > 0` ([FeigenbaumSchapiraShenker2007],
p. 377): `v₁(1d) = 1`, `v₂(2d) = 1`, `v₃(31d) = 1`, `v₄(432d) = 1 + α`, and `0` on the remaining
permitted routes. -/
def suboptimalGaoRexfordVal (α : ℝ) (hα : 0 < α) : RouteValuation suboptimalGaoRexford where
  val _ o :=
    if o = some [1, 0] ∨ o = some [2, 0] ∨ o = some [3, 1, 0] then 1
    else if o = some [4, 3, 2, 0] then 1 + α
    else 0
  val_none _ := by simp
  val_nonneg _ _ := by
    split_ifs <;> linarith
  rank_le_iff := by
    intro u p q hp hq
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ |
        ⟨rfl, rfl | rfl⟩ <;>
      rcases hq with ⟨h, rfl⟩ | ⟨h, rfl | rfl⟩ | ⟨h, rfl | rfl⟩ | ⟨h, rfl | rfl⟩ |
        ⟨h, rfl | rfl⟩ <;>
      first | (exfalso; revert h; decide) |
        (simp only [suboptimalGaoRexford, Option.some.injEq, List.cons.injEq, Fin.reduceEq,
          reduceCtorEq, and_self, List.cons_ne_self, or_self, or_true, true_or, ↓reduceIte,
          and_true, and_false];
         constructor <;> intro hle <;> first | omega | linarith)

private def fig145Level : Fin 5 → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 3

/-- Figure 14.5 satisfies all Gao–Rexford commercial routing conditions. -/
def suboptimalGaoRexfordConditions : GaoRexfordConditions suboptimalGaoRexford where
  rel := fig145Rel
  rel_symm u v hadj := by
    fin_cases u <;> fin_cases v <;>
      simp_all [suboptimalGaoRexford, fig145Graph, fig145Adj, fig145Rel, CommercialRel.flip]
  noCustomerProviderCycle := by
    have hdec : ∀ u v, IsProviderOf suboptimalGaoRexford.graph fig145Rel u v →
        fig145Level v < fig145Level u := by
      intro u v ⟨hadj, hrel⟩
      fin_cases u <;> fin_cases v <;>
        simp_all [suboptimalGaoRexford, fig145Graph, fig145Adj, fig145Rel, fig145Level]
    have htrans : ∀ u v,
        Relation.TransGen (IsProviderOf suboptimalGaoRexford.graph fig145Rel) u v →
        fig145Level v < fig145Level u := by
      intro u v h
      induction h with
      | single h1 => exact hdec _ _ h1
      | tail _ h2 ih => exact lt_trans (hdec _ _ h2) ih
    intro u hcyc
    exact Nat.lt_irrefl _ (htrans u u hcyc)
  valleyFree u p hp := by
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ |
        ⟨rfl, rfl | rfl⟩ <;> decide
  preferCustomer u v₁ v₂ t₁ t₂ h₁ h₂ hc₁ hc₂ := by
    rcases h₁ with ⟨rfl, h⟩ | ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩ <;>
      cases h <;>
      rcases h₂ with ⟨hu, h'⟩ | ⟨hu, h' | h'⟩ | ⟨hu, h' | h'⟩ | ⟨hu, h' | h'⟩ | ⟨hu, h' | h'⟩ <;>
      first | contradiction | (cases h'; simp_all [suboptimalGaoRexford, fig145Rel])

/-- Unique stable assignment of Figure 14.5: `{0, 1d, 2d, 31d, 431d}`. -/
@[expose] def fig145Stable : Fin 5 → Option (List (Fin 5)) :=
  ![some [0], some [1, 0], some [2, 0], some [3, 1, 0], some [4, 3, 1, 0]]

/-- Welfare-maximizing confluent-tree assignment of Figure 14.5: `{0, 1d, 2d, 32d, 432d}`. -/
@[expose] def fig145Opt : Fin 5 → Option (List (Fin 5)) :=
  ![some [0], some [1, 0], some [2, 0], some [3, 2, 0], some [4, 3, 2, 0]]

theorem fig145Stable_isStable : suboptimalGaoRexford.IsStable fig145Stable := by
  refine ⟨rfl, fun u hu => ?_⟩
  fin_cases u
  · exact (hu rfl).elim
  · refine ⟨Or.inr ⟨[1, 0], rfl, by simp [suboptimalGaoRexford], 0, [0],
      by simp [suboptimalGaoRexford, fig145Graph, fig145Adj], rfl, rfl⟩, fun o ho => ?_⟩
    rcases ho with rfl | ⟨p, rfl, hp, _⟩
    · decide
    · rcases hp with ⟨h, _⟩ | ⟨_, rfl | rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
        first | (exfalso; revert h; decide) | decide
  · refine ⟨Or.inr ⟨[2, 0], rfl, by simp [suboptimalGaoRexford], 0, [0],
      by simp [suboptimalGaoRexford, fig145Graph, fig145Adj], rfl, rfl⟩, fun o ho => ?_⟩
    rcases ho with rfl | ⟨p, rfl, hp, _⟩
    · decide
    · rcases hp with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl | rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
        first | (exfalso; revert h; decide) | decide
  · refine ⟨Or.inr ⟨[3, 1, 0], rfl, by simp [suboptimalGaoRexford], 1, [1, 0],
      by simp [suboptimalGaoRexford, fig145Graph, fig145Adj], rfl, rfl⟩, fun o ho => ?_⟩
    rcases ho with rfl | ⟨p, rfl, hp, _⟩
    · decide
    · rcases hp with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl | rfl⟩ | ⟨h, _⟩ <;>
        first | (exfalso; revert h; decide) | decide
  · refine ⟨Or.inr ⟨[4, 3, 1, 0], rfl, by simp [suboptimalGaoRexford], 3, [3, 1, 0],
      by simp [suboptimalGaoRexford, fig145Graph, fig145Adj], rfl, rfl⟩, fun o ho => ?_⟩
    rcases ho with rfl | ⟨p, rfl, hp, w, q, hadj, hqw, hp_eq⟩
    · decide
    · have hw3 : w = 3 := by
        fin_cases w <;> simp [suboptimalGaoRexford, fig145Graph, fig145Adj] at hadj
        rfl
      subst hw3
      simp only [fig145Stable, Matrix.cons_val, Option.some.injEq] at hqw
      subst hqw; subst hp_eq; decide

/-- **Figure 14.5 welfare suboptimality and policy-consistency failure**
([FeigenbaumSchapiraShenker2007], §14.3.3.1, p. 377): `suboptimalGaoRexford` satisfies all
Gao–Rexford constraints (so `fig145Stable` is the unique stable route allocation), fails policy
consistency, and achieves social welfare `3` whereas the permitted confluent-tree allocation
`fig145Opt` achieves `3 + α` for arbitrary `α > 0`. -/
theorem suboptimalGaoRexford_welfare_gap {α : ℝ} (hα : 0 < α) :
    (∀ π, suboptimalGaoRexford.IsStable π ↔ π = fig145Stable) ∧
    (suboptimalGaoRexfordVal α hα).socialWelfare fig145Stable = 3 ∧
    (suboptimalGaoRexfordVal α hα).socialWelfare fig145Opt = 3 + α ∧
    ¬ (suboptimalGaoRexfordVal α hα).IsPolicyConsistent := by
  refine ⟨fun π => ⟨fun hπ =>
      suboptimalGaoRexford.subsingleton_isStable_of_isEmpty_disputeWheel
        suboptimalGaoRexfordConditions.isEmpty_disputeWheel hπ fig145Stable_isStable,
      fun h => h ▸ fig145Stable_isStable⟩, ?_, ?_, ?_⟩
  · simp [RouteValuation.socialWelfare, suboptimalGaoRexfordVal, fig145Stable, Fin.sum_univ_five]
    norm_num
  · simp [RouteValuation.socialWelfare, suboptimalGaoRexfordVal, fig145Opt, Fin.sum_univ_five]
    ring
  · intro hpc
    have hle := hpc 4 3 [3, 1, 0] [3, 2, 0]
      (by simp [suboptimalGaoRexford, fig145Graph, fig145Adj])
      (by simp [suboptimalGaoRexford]) (by simp [suboptimalGaoRexford])
      (by simp [suboptimalGaoRexford]) (by simp [suboptimalGaoRexford])
      (by simp [suboptimalGaoRexfordVal])
    simp [suboptimalGaoRexfordVal] at hle
    linarith

/-! ### Exercise 14.7: No dispute wheel without Gao–Rexford (p. 384) -/

/-- Commercial edge labels for Exercise 14.7 ([FeigenbaumSchapiraShenker2007], p. 384): `0` is a
customer of `1` and `2`, and `1` and `2` are peers. -/
def nonGaoRexfordRel (u v : Fin 3) : CommercialRel :=
  match u.val, v.val with
  | 1, 0 => .customer
  | 2, 0 => .customer
  | 0, 1 => .provider
  | 0, 2 => .provider
  | _, _ => .peer

/-- **Exercise 14.7 witness** ([FeigenbaumSchapiraShenker2007], p. 384): 3-node complete AS graph
with destination `0`, commercial labels `nonGaoRexfordRel` (`0` customer of `1, 2`; `1, 2` peers),
where AS `1` prefers peer detour `[1, 2, 0]` over customer route `[1, 0]` (violating Gao–Rexford
`PreferCustomer`) while AS `2` permits only `[2, 0]`. -/
def nonGaoRexfordInstance : SPP (Fin 3) where
  graph := ⊤
  dest := 0
  permitted u p :=
    (u = 0 ∧ p = [0]) ∨
    (u = 1 ∧ (p = [1, 2, 0] ∨ p = [1, 0])) ∨
    (u = 2 ∧ p = [2, 0])
  permitted_isSimplePath := by
    intro u p hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
      refine ⟨rfl, rfl, by simp, by decide⟩
  permitted_dest := Or.inl ⟨rfl, rfl⟩
  rank _ o :=
    match o with
    | none => 0
    | some p => p.length
  rank_none _ := rfl
  rank_pos := by
    intro u p hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  strict := by
    intro u p₁ p₂ h₁ h₂ hr
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h₂ with ⟨h, rfl⟩ | ⟨h, rfl | rfl⟩ | ⟨h, rfl⟩ <;> simp_all

/-- **Exercise 14.7 (no dispute wheel)** ([FeigenbaumSchapiraShenker2007], p. 384):
`nonGaoRexfordInstance` contains no dispute wheel (hence has a unique stable assignment). -/
theorem nonGaoRexfordInstance_isEmpty_disputeWheel :
    IsEmpty (DisputeWheel nonGaoRexfordInstance) := by
  refine ⟨fun W => ?_⟩
  have h1 : ∀ i : Fin W.size, W.node i = 1 := by
    intro i
    have hne0 := W.node_ne_dest i
    have hpref := W.prefers i
    have hp := W.pivot_permitted i
    have hrp := W.rim_pivot_permitted i
    rcases hp with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, hp2⟩
    · exact (hne0 h0).elim
    · exact h1
    · rw [h2] at hrp hpref
      rcases hrp with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hrp2⟩
      · exfalso; revert h; decide
      · exfalso; revert h; decide
      · rw [hp2, hrp2] at hpref
        omega
  exact W.node_ne_next ⟨0, W.size_pos⟩ ((h1 _).trans (h1 _).symm)

/-- **Exercise 14.7 (violates Gao–Rexford)** ([FeigenbaumSchapiraShenker2007], p. 384):
`nonGaoRexfordInstance` violates `PreferCustomer` under `nonGaoRexfordRel` (AS `1` prefers peer
route `[1, 2, 0]` to customer route `[1, 0]`). -/
theorem not_preferCustomer_nonGaoRexfordInstance :
    ¬ PreferCustomer nonGaoRexfordInstance nonGaoRexfordRel := by
  intro hpc
  have hlt := hpc 1 0 2 [] [0] (by simp [nonGaoRexfordInstance])
    (by simp [nonGaoRexfordInstance]) rfl (by decide)
  simp [nonGaoRexfordInstance] at hlt

end Witnesses

end Cslib.GameTheory.InterdomainRouting
