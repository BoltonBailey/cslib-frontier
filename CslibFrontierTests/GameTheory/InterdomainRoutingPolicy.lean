/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.GameTheory.InterdomainRouting.PolicyConsistency
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Policy Consistency and Distributed BGP Mechanism Design: Checked Witnesses

Kernel-checked witnesses exercising `CslibFrontier.GameTheory.InterdomainRouting.PolicyConsistency`
(zero `sorry`, zero `native_decide`):

1. **§14.2.1 Replicated VCG (`replicatedMechanism`):** 2-agent, 2-outcome VCG instantiation
   confirming ex-post Nash truthfulness and failure of dominant-strategy equilibrium.
2. **Definition 14.3 relation-based dispute wheels (`NoDisputeWheelRel`):** equivalence checked on
   `badGadget`, `disagree`, `suboptimalGaoRexford`, and `nonGaoRexfordInstance`.
3. **Exercise 14.6 (next-hop & metric policies), Lemma 14.8, Theorem 14.7, Remark 14.9, and
   Remark 14.10:** concrete 3-node commercial network with unit-hop metric valuations verifying
   policy consistency, Gao–Rexford local optimality and welfare maximization, hereditary
   subinstance robustness (removing AS `1`), and a concrete `bgpPolicyMechanism` instance proving
   deviation-proofness and collusion-proof ex-post Nash equilibrium.
4. **Figure 14.5 (`suboptimalGaoRexford`) and Exercise 14.7 (`nonGaoRexfordInstance`):** concrete
   `α = 100` welfare gap (`3` vs. `103`), policy-consistency failure, and dispute-wheel-free
   non-Gao–Rexford witness.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GameTheory.InterdomainRoutingPolicy

open Cslib.GameTheory
open Cslib.GameTheory.InterdomainRouting

/-! ### 1. §14.2.1 Replicated distributed VCG: ex-post Nash vs. dominant strategy -/

example :
    let group : Fin 2 → Bool := ![false, true]
    let V : Fin 2 → Set (Fin 2 → ℝ) := fun _ => {v | 0 ≤ v}
    let f : (Fin 2 → Fin 2 → ℝ) → Fin 2 := fun b =>
      if b 0 1 + b 1 1 ≥ b 0 0 + b 1 0 then 1 else 0
    (replicatedMechanism (Mechanism.vcg f) V group).IsExPostNash
      (enforcerUtility V 10)
      (replicatedMechanism (Mechanism.vcg f) V group).prescribed ∧
    ¬ ((replicatedMechanism (Mechanism.vcg f) V group).toIncompleteInfoGame
        (enforcerUtility V 10)).IsDominantStrategy 0
        ((replicatedMechanism (Mechanism.vcg f) V group).prescribed 0) := by
  intro group V f
  have hf : Mechanism.IsWelfareMaximizingOn f V := by
    intro b _ ω
    simp only [Mechanism.welfare, Fin.sum_univ_two, f]
    fin_cases ω <;> simp only [Fin.zero_eta, Fin.mk_one] <;> split_ifs <;> linarith
  refine ⟨replicatedMechanism_vcg_isExPostNash hf group (by norm_num), ?_⟩
  let θ : ∀ _ : Fin 2, V 0 := fun _ => ⟨fun _ => 1, fun _ => by norm_num⟩
  exact not_replicatedMechanism_isDominantStrategy
    (Mechanism.vcg f) V group (by norm_num)
    (i₀ := 0) (j₀ := 1) (by decide) θ 0 (by norm_num)

/-! ### 2. Definition 14.3 relation-based dispute wheels -/

example : ¬ badGadget.NoDisputeWheelRel := fun h =>
  (badGadget.noDisputeWheelRel_iff_isEmpty_disputeWheel.mp h).false badGadgetDisputeWheel

example : ¬ disagree.NoDisputeWheelRel := fun h =>
  (disagree.noDisputeWheelRel_iff_isEmpty_disputeWheel.mp h).false disagreeDisputeWheel

example : suboptimalGaoRexford.NoDisputeWheelRel :=
  suboptimalGaoRexford.noDisputeWheelRel_iff_isEmpty_disputeWheel.mpr
    suboptimalGaoRexfordConditions.isEmpty_disputeWheel

example : nonGaoRexfordInstance.NoDisputeWheelRel :=
  nonGaoRexfordInstance.noDisputeWheelRel_iff_isEmpty_disputeWheel.mpr
    nonGaoRexfordInstance_isEmpty_disputeWheel

/-! ### 3. Figure 14.5 (`α = 100`) and Exercise 14.7 -/

example :
    (∀ π, suboptimalGaoRexford.IsStable π ↔ π = fig145Stable) ∧
    (suboptimalGaoRexfordVal 100 (by norm_num)).socialWelfare fig145Stable = 3 ∧
    (suboptimalGaoRexfordVal 100 (by norm_num)).socialWelfare fig145Opt = 103 ∧
    ¬ (suboptimalGaoRexfordVal 100 (by norm_num)).IsPolicyConsistent := by
  have h := suboptimalGaoRexford_welfare_gap (α := 100) (by norm_num)
  refine ⟨h.1, h.2.1, ?_, h.2.2.2⟩
  linarith [h.2.2.1]

example :
    IsEmpty (DisputeWheel nonGaoRexfordInstance) ∧
    (∃! π, nonGaoRexfordInstance.IsStable π) ∧
    ¬ PreferCustomer nonGaoRexfordInstance nonGaoRexfordRel :=
  ⟨nonGaoRexfordInstance_isEmpty_disputeWheel,
   nonGaoRexfordInstance.existsUnique_isStable_of_isEmpty_disputeWheel
     nonGaoRexfordInstance_isEmpty_disputeWheel,
   not_preferCustomer_nonGaoRexfordInstance⟩

/-! ### 4. Exercise 14.6, Theorem 14.7, Remark 14.9, and `bgpPolicyMechanism` -/

private def chainRel (u v : Fin 3) : CommercialRel :=
  match u.val, v.val with
  | 1, 0 => .customer
  | 2, 0 => .customer
  | 2, 1 => .customer
  | 0, 1 => .provider
  | 0, 2 => .provider
  | 1, 2 => .provider
  | _, _ => .peer

private theorem simplePath_fin3_cases (a : Fin 3) (q : List (Fin 3))
    (hq : IsSimplePath (⊤ : SimpleGraph (Fin 3)) a 0 q) :
    (a = 0 ∧ q = [0]) ∨
    (a = 1 ∧ (q = [1, 0] ∨ q = [1, 2, 0])) ∨
    (a = 2 ∧ (q = [2, 0] ∨ q = [2, 1, 0])) := by
  rcases hq with ⟨hhead, hlast, _, hnodup⟩
  have hlen := hnodup.length_le_card
  simp only [Fintype.card_fin] at hlen
  rcases q with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩
  · simp at hhead
  · simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhead; subst hlast; exact Or.inl ⟨rfl, rfl⟩
  · simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhead; subst hlast
    have hne : x ≠ 0 := by simpa using hnodup
    fin_cases x <;> simp_all
  · simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhead; subst hlast
    fin_cases x <;> fin_cases y <;> simp_all [List.nodup_cons]
  · simp only [List.length_cons] at hlen; omega

private def chainSPP : SPP (Fin 3) where
  graph := ⊤
  dest := 0
  permitted u p := IsSimplePath (⊤ : SimpleGraph (Fin 3)) u 0 p ∧ IsValleyFree chainRel p
  permitted_isSimplePath _ _ h := h.1
  permitted_dest := ⟨⟨rfl, rfl, by simp, List.nodup_singleton _⟩, trivial⟩
  rank _ o :=
    match o with
    | none => 0
    | some p => 10 - p.length
  rank_none _ := rfl
  rank_pos _ _ hp := by
    have hlen := hp.1.length_le_card
    simp only [Fintype.card_fin] at hlen
    dsimp; omega
  strict u p₁ p₂ h₁ h₂ hr := by
    rcases simplePath_fin3_cases u p₁ h₁.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
      rcases simplePath_fin3_cases _ p₂ h₂.1 with ⟨h, rfl⟩ | ⟨h, rfl | rfl⟩ | ⟨h, rfl | rfl⟩ <;>
      simp_all

/-- Unit-edge-length metric valuation `max 0 (10 - pathLength 1 p)` on `chainSPP`, verifying
Exercise 14.6 (`RouteValuation.isPolicyConsistent_of_metric`). -/
private def chainMetricVal : RouteValuation chainSPP where
  val _ o :=
    match o with
    | none => 0
    | some p => max 0 (10 - pathLength (fun _ _ => (1 : ℝ)) p)
  val_none _ := rfl
  val_nonneg _ o := by
    cases o with
    | none => exact le_rfl
    | some _ => exact le_max_left _ _
  rank_le_iff u p q hp hq := by
    rcases simplePath_fin3_cases u p hp.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
      rcases simplePath_fin3_cases _ q hq.1 with ⟨h, rfl⟩ | ⟨h, rfl | rfl⟩ | ⟨h, rfl | rfl⟩ <;>
      first | (exfalso; revert h; decide) |
        (simp only [chainSPP, pathLength]; norm_num)

private theorem chainMetricVal_isPolicyConsistent : chainMetricVal.IsPolicyConsistent :=
  chainMetricVal.isPolicyConsistent_of_metric (fun _ _ => (1 : ℝ)) fun u p q hp hq => by
    rcases simplePath_fin3_cases u p hp.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
      rcases simplePath_fin3_cases _ q hq.1 with ⟨h, rfl⟩ | ⟨h, rfl | rfl⟩ | ⟨h, rfl | rfl⟩ <;>
      first | (exfalso; revert h; decide) |
        (simp only [chainMetricVal, pathLength]; norm_num)

/-- Next-hop policy check (Exercise 14.6): on `chainSPP`, every permitted path at any node `u` is
uniquely determined by its next hop, so `chainMetricVal` also satisfies next-hop policy consistency
via `RouteValuation.isPolicyConsistent_of_nextHop`. -/
example : chainMetricVal.IsPolicyConsistent :=
  chainMetricVal.isPolicyConsistent_of_nextHop fun u p₁ p₂ h₁ h₂ hnext => by
    rcases simplePath_fin3_cases u p₁ h₁.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
      rcases simplePath_fin3_cases _ p₂ h₂.1 with ⟨h, rfl⟩ | ⟨h, rfl | rfl⟩ | ⟨h, rfl | rfl⟩ <;>
      first | (exfalso; revert h; decide) | simp_all

private def chainGaoRexford : GaoRexfordConditions chainSPP where
  rel := chainRel
  rel_symm u v hadj := by
    fin_cases u <;> fin_cases v <;> simp_all [chainSPP, chainRel, CommercialRel.flip]
  noCustomerProviderCycle := by
    have hdec : ∀ u v, IsProviderOf chainSPP.graph chainRel u v → v.val < u.val := by
      intro u v ⟨hadj, hrel⟩
      fin_cases u <;> fin_cases v <;> simp_all [chainSPP, chainRel]
    have htrans : ∀ u v, Relation.TransGen (IsProviderOf chainSPP.graph chainRel) u v →
        v.val < u.val := by
      intro u v h
      induction h with
      | single h1 => exact hdec _ _ h1
      | tail _ h2 ih => exact lt_trans (hdec _ _ h2) ih
    intro u hcyc
    exact Nat.lt_irrefl _ (htrans u u hcyc)
  valleyFree _ _ hp := hp.2
  preferCustomer u v₁ v₂ t₁ t₂ h₁ h₂ hc₁ hc₂ := by
    rcases simplePath_fin3_cases u (u :: v₁ :: t₁) h₁.1 with
      ⟨rfl, h⟩ | ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩ <;> cases h <;>
    rcases simplePath_fin3_cases _ (_ :: v₂ :: t₂) h₂.1 with
      ⟨hu, h'⟩ | ⟨hu, h' | h'⟩ | ⟨hu, h' | h'⟩ <;>
      first | contradiction | (cases h'; simp_all [chainSPP, chainRel])

/-- Theorem 14.7 convergence + local optimality + global welfare maximization + Remark 14.9
subinstance robustness on `chainSPP` (removing AS `1` leaves `{0, 2}`). -/
example :
    (∃ π, chainSPP.IsStable π ∧ chainSPP.IsLocallyOptimal π ∧
      (∀ π', chainSPP.IsPermittedAssignment π' →
        chainMetricVal.socialWelfare π' ≤ chainMetricVal.socialWelfare π)) ∧
    (let U : Finset (Fin 3) := {0, 2}
     let hd : chainSPP.dest ∈ U := by decide
     let S' := chainSPP.subinstance U hd (⊤ : SimpleGraph {v // v ∈ U})
     ∃ π', S'.IsStable π' ∧ S'.IsLocallyOptimal π') := by
  have hfair3 : SPP.IsFair (fun n : ℕ => (⟨n % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)) := by
    intro v t
    refine ⟨3 * t + v.val, by omega, Fin.ext (by simp [Nat.add_mod, Nat.mod_eq_of_lt v.isLt])⟩
  obtain ⟨π, hπ, hopt, hwmax, _, _⟩ :=
    chainGaoRexford.exists_converges_locallyOptimal_welfareMax chainMetricVal
      (fun _ _ => Iff.rfl) chainMetricVal_isPolicyConsistent _ hfair3
  refine ⟨⟨π, hπ, hopt, hwmax⟩, ?_⟩
  let U : Finset (Fin 3) := {0, 2}
  have hd : chainSPP.dest ∈ U := by decide
  let sched2 : ℕ → {v // v ∈ U} := fun n =>
    if n % 2 = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩
  have hfair2 : SPP.IsFair sched2 := by
    intro ⟨v, hv⟩ t
    rcases (by simpa [U] using hv : v = 0 ∨ v = 2) with rfl | rfl
    · exact ⟨2 * t, by omega, by simp [sched2]⟩
    · exact ⟨2 * t + 1, by omega, by simp [sched2]⟩
  obtain ⟨π', hπ', hopt', _⟩ :=
    chainGaoRexford.subinstance_exists_converges_locallyOptimal (fun _ _ => Iff.rfl)
      ((SPP.isPolicyConsistent_iff_routeValuation chainMetricVal).mp
        chainMetricVal_isPolicyConsistent)
      U hd (⊤ : SimpleGraph {v // v ∈ U}) (fun _ _ h heq => h (Subtype.ext heq)) sched2 hfair2
  exact ⟨π', hπ', hopt'⟩

/-- Non-vacuous `bgpPolicyMechanism` check (Theorem 14.7 & Remark 14.10): with singleton type
space `Unit` instantiating `chainSPP`, honest BGP execution is deviation-proof, collusion-proof
ex-post Nash, and ex-post Nash against strategic route filtering and ranking deviations. -/
example :
    let d := bgpPolicyMechanism (G := chainSPP.graph) (dest := chainSPP.dest)
      (basePermitted := chainSPP.permitted) chainSPP.permitted_isSimplePath
      (Θ := fun _ => Unit) (fun u _ => chainSPP.rank u)
      (fun u _ => chainSPP.rank_none u)
      (fun u _ p hp => chainSPP.rank_pos u p hp)
      (fun u _ p₁ p₂ h₁ h₂ hr => chainSPP.strict u p₁ p₂ h₁ h₂ hr)
      chainSPP.permitted_dest
    d.IsDeviationProof (fun u π _ => chainMetricVal.val u (π u)) d.prescribed ∧
    d.IsCollusionProofExPostNash (fun u π _ => chainMetricVal.val u (π u)) d.prescribed ∧
    d.IsExPostNash (fun u π _ => chainMetricVal.val u (π u)) d.prescribed := by
  intro d
  have hdev : d.IsDeviationProof (fun u π _ => chainMetricVal.val u (π u)) d.prescribed :=
    bgpPolicyMechanism_isDeviationProof chainSPP.permitted_isSimplePath chainSPP.permitted_dest
      (fun u _ => chainSPP.rank u) (fun u _ => chainSPP.rank_none u)
      (fun u _ p hp => chainSPP.rank_pos u p hp)
      (fun u _ p₁ p₂ h₁ h₂ hr => chainSPP.strict u p₁ p₂ h₁ h₂ hr)
      (fun u o _ => chainMetricVal.val u o)
      (fun u _ => chainMetricVal.val_none u)
      (fun u o _ => chainMetricVal.val_nonneg u o)
      (fun u _ p q hp hq => chainMetricVal.rank_le_iff u p q hp hq)
      (fun _ => chainGaoRexford.isEmpty_disputeWheel)
      (fun _ => (SPP.isPolicyConsistent_iff_routeValuation chainMetricVal).mp
        chainMetricVal_isPolicyConsistent)
      (fun _ => chainGaoRexford.isSuffixClosed_of_valleyFree fun _ _ => Iff.rfl)
      (fun _ => chainGaoRexford.isExtensionMonotone_of_valleyFree fun _ _ => Iff.rfl)
  exact ⟨hdev, hdev.isCollusionProofExPostNash,
    hdev.isCollusionProofExPostNash.isExPostNash⟩

end CslibFrontierTests.GameTheory.InterdomainRoutingPolicy
