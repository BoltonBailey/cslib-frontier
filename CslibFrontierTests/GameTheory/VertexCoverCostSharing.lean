/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.GameTheory.Cooperative.VertexCoverCostSharing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Checked client tests for vertex cover cost sharing (NRTV Exercise 15.3)

Tests `vertexCoverCostSharingGame`, `vertexCoverGhostScheme`, `vcTightGraph`, and `vcHostGraph`
([JainMahdian2007], Exercise 15.3, p. 410):

* **Non-bipartite triangle `K₃` (`⊤ : SimpleGraph (Fin 3)`)**: optimal vertex cover cost `2`,
  exact ghost cost share `1 / 2` per edge (total `3 / 2`, matching LP optimum and `3 / 4`-BB),
  tight-dual 2-approximation bound, and Moulin GSP composition.
* **Non-submodularity boundary witness (`P₃` on `Fin 4`)**: vertex cover cost is subadditive
  (`vertexCoverCostSharingGame_isSubadditive`) but **not** submodular (`c({e₁, e₂}) = 1`,
  `c({e₂, e₃}) = 1`, `c({e₂}) = 1`, `c({e₁, e₂, e₃}) = 2`, so `1 + 1 < 2 + 1`), showing why
  `SubmodularCostShare` does not apply.
* **Explicit `O(1)`-budget-balance failure on `vcTightGraph`**:
  - `(m = 12, k = 3)`: `cost = 12` vs. ghost recovery `6` (ratio `1 / 2`, fails `2 / 3`-BB).
  - `(m = 100, k = 9)`: `cost = 100` vs. ghost recovery `19` (ratio `19 / 100`, fails `1 / 5`-BB).
* **General `Ω(1)` impossibility on `vcHostGraph`**:
  - Explicit finite bound on `vcHostGraph 20 4`: every cross-monotonic `γ`-BB scheme has
    `γ ≤ 2 / 5`.
  - Non-vacuity instantiations of `not_exists_vertexCover_crossMonotone_isBudgetBalanced` at
    `γ = 1 / 2` and `γ = 1 / 100`.
-/

public section

namespace CslibFrontierTests.GameTheory.VertexCoverCostSharing

open Cslib.GameTheory

/-! ### 1. Non-bipartite triangle `K₃`: cost, ghost shares, tight dual, and Moulin GSP -/

/-- Complete graph `K₃` on `Fin 3`, used as a non-bipartite test instance. -/
abbrev k3 : SimpleGraph (Fin 3) := ⊤

private theorem k3_deg (v : Fin 3) :
    incidentDegree (G := k3) Finset.univ v = 2 := by
  rw [incidentDegree_eq_card]
  have haux : ∀ (a b c : Fin 3), a ≠ b → a ≠ c → b ≠ c →
      (∀ x : Fin 3, x = a ∨ x = b ∨ x = c) →
      (incidentEdges (G := k3) Finset.univ a).card = 2 := by
    intro a b c hab hac hbc hall
    have heq : incidentEdges (G := k3) Finset.univ a =
        ({⟨s(a, b), hab⟩, ⟨s(a, c), hac⟩} : Finset k3.edgeSet) := by
      ext ⟨e, hmem⟩
      simp only [mem_incidentEdges, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      induction e using Sym2.ind with
      | _ u w =>
        have huw : u ≠ w := k3.ne_of_adj hmem
        constructor
        · intro h
          rw [Sym2.mem_iff] at h
          rcases h with rfl | rfl
          · rcases hall w with rfl | rfl | rfl
            · exact absurd rfl huw
            · exact Or.inl (Subtype.ext rfl)
            · exact Or.inr (Subtype.ext rfl)
          · rcases hall u with rfl | rfl | rfl
            · exact absurd rfl huw
            · exact Or.inl (Subtype.ext Sym2.eq_swap)
            · exact Or.inr (Subtype.ext Sym2.eq_swap)
        · rintro (h | h) <;>
            · have hs : s(u, w) = _ := congrArg Subtype.val h
              rw [hs]
              exact Sym2.mem_mk_left _ _
    rw [heq, Finset.card_pair]
    intro h
    have hs := congrArg Subtype.val h
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨_, h'⟩ | ⟨h', _⟩
    · exact hbc h'
    · exact hac h'
  fin_cases v
  · exact haux 0 1 2 (by decide) (by decide) (by decide) (fun x => by fin_cases x <;> simp)
  · exact haux 1 0 2 (by decide) (by decide) (by decide) (fun x => by fin_cases x <;> simp)
  · exact haux 2 0 1 (by decide) (by decide) (by decide) (fun x => by fin_cases x <;> simp)

/-- On `K₃`, the minimum vertex cover has size `2`, every edge receives ghost cost share `1 / 2`,
the total ghost recovery is `3 / 2`, and `vertexCoverGhostScheme` induces a group-strategyproof
`(1 / 2)`-budget-balanced Moulin mechanism. -/
example :
    (vertexCoverCostSharingGame k3).cost Finset.univ = 2 ∧
    (∀ e : k3.edgeSet, (vertexCoverGhostScheme k3).share Finset.univ e = 1 / 2) ∧
    (∑ e : k3.edgeSet, (vertexCoverGhostScheme k3).share Finset.univ e = 3 / 2) ∧
    (vertexCoverGhostScheme k3).moulinMechanism.IsGroupStrategyproof ∧
    (vertexCoverGhostScheme k3).moulinMechanism.IsBudgetBalanced
      (vertexCoverCostSharingGame k3) (1 / 2) ∧
    (vertexCoverGhostScheme k3).moulinMechanism.NoPositiveTransfers ∧
    (vertexCoverGhostScheme k3).moulinMechanism.VoluntaryParticipation ∧
    (vertexCoverGhostScheme k3).moulinMechanism.ConsumerSovereignty := by
  have hshare : ∀ e : k3.edgeSet, (vertexCoverGhostScheme k3).share Finset.univ e = 1 / 2 := by
    rintro ⟨e, hmem⟩
    induction e using Sym2.ind with
    | _ u w =>
      rw [vertexCoverGhostScheme_share_mk_eq_one_div_max (Finset.mem_univ _), k3_deg u, k3_deg w]
      norm_num
  have hdual : IsVertexCoverDualFeasible k3 Finset.univ
      ((vertexCoverGhostScheme k3).share Finset.univ) :=
    vertexCoverGhostScheme_isDualFeasible k3 Finset.univ
  have htight : ∀ v ∈ (Finset.univ : Finset (Fin 3)),
      ∑ e ∈ incidentEdges (G := k3) Finset.univ v,
        (vertexCoverGhostScheme k3).share Finset.univ e = 1 := fun v _ => by
    have hdeg := k3_deg v
    rw [incidentDegree_eq_card] at hdeg
    simp_rw [hshare, Finset.sum_const, hdeg, nsmul_eq_mul]
    norm_num
  have htwo_approx : ((Finset.univ : Finset (Fin 3)).card : ℝ) ≤
      2 * ∑ e : k3.edgeSet, (vertexCoverGhostScheme k3).share Finset.univ e :=
    hdual.card_le_two_mul_sum_of_tight htight
  have hcardE : (Finset.univ : Finset k3.edgeSet).card = 3 := by
    have hbij : (Finset.univ : Finset k3.edgeSet).card =
        ({⟨s(0, 1), by decide⟩, ⟨s(1, 2), by decide⟩, ⟨s(0, 2), by decide⟩} :
          Finset k3.edgeSet).card := by
      congr 1
      ext ⟨e, hmem⟩
      induction e using Sym2.ind with
      | _ u w =>
        have huw : u ≠ w := k3.ne_of_adj hmem
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
          Sym2.eq_iff, true_iff]
        fin_cases u <;> fin_cases w <;> simp_all
    rw [hbij]
    decide
  have hsum : ∑ e : k3.edgeSet, (vertexCoverGhostScheme k3).share Finset.univ e = 3 / 2 := by
    have _ := hdual.sum_le_cost
    have _ := htwo_approx
    simp_rw [hshare, Finset.sum_const, hcardE, nsmul_eq_mul]
    norm_num
  have hcost : (vertexCoverCostSharingGame k3).cost Finset.univ = 2 := by
    refine le_antisymm ?_ ?_
    · have hcov : ∀ e ∈ (Finset.univ : Finset k3.edgeSet),
          ∃ v ∈ ({0, 1} : Finset (Fin 3)), v ∈ e.val := by
        rintro ⟨e, hmem⟩ _
        induction e using Sym2.ind with
        | _ u w =>
          have huw : u ≠ w := k3.ne_of_adj hmem
          fin_cases u <;> fin_cases w <;> simp_all
      simpa using vertexCoverCostSharingGame_cost_le_card k3 hcov
    · obtain ⟨C, hC, hC_eq⟩ := exists_isVertexCover_card_eq_cost k3 Finset.univ
      rw [← hC_eq]
      have hge2 : 2 ≤ C.card := by
        by_contra hlt
        have hle1 : C.card ≤ 1 := by omega
        rcases Finset.card_le_one_iff_subset_singleton.1 hle1 with ⟨a, ha⟩
        have hdisj : ∃ u w : Fin 3, u ≠ w ∧ u ≠ a ∧ w ≠ a := by
          fin_cases a
          · exact ⟨1, 2, by decide, by decide, by decide⟩
          · exact ⟨0, 2, by decide, by decide, by decide⟩
          · exact ⟨0, 1, by decide, by decide, by decide⟩
        obtain ⟨u, w, huw, hua, hwa⟩ := hdisj
        obtain ⟨v, hvC, hve⟩ := hC ⟨s(u, w), huw⟩ (Finset.mem_univ _)
        have hva : v = a := Finset.mem_singleton.1 (ha hvC)
        rw [hva, Sym2.mem_iff] at hve
        rcases hve with rfl | rfl
        · exact hua rfl
        · exact hwa rfl
      exact_mod_cast hge2
  have hbb : (vertexCoverGhostScheme k3).IsBudgetBalanced
      (vertexCoverCostSharingGame k3) (1 / 2) := by
    have hdeg : ∀ (S : Finset k3.edgeSet) (v : Fin 3), incidentDegree S v ≤ 2 := fun S v =>
      (incidentDegree_mono (Finset.subset_univ S) v).trans_eq (k3_deg v)
    simpa using vertexCoverGhostScheme_isBudgetBalanced_of_degree_le k3 (Δ := 2) (by omega) hdeg
  exact ⟨hcost, hshare, hsum,
    (vertexCoverGhostScheme k3).moulinMechanism_isGroupStrategyproof
      (vertexCoverGhostScheme_isCrossMonotone k3),
    (vertexCoverGhostScheme k3).moulinMechanism_isBudgetBalanced hbb,
    (vertexCoverGhostScheme k3).moulinMechanism_noPositiveTransfers
      (vertexCoverGhostScheme_isNonneg k3),
    (vertexCoverGhostScheme k3).moulinMechanism_voluntaryParticipation,
    (vertexCoverGhostScheme k3).moulinMechanism_consumerSovereignty⟩

/-! ### 2. Boundary witness: subadditive yet NOT submodular (3-edge path `P₃`) -/

private def path3 : SimpleGraph (Fin 4) where
  Adj u w := (u.val + 1 = w.val) ∨ (w.val + 1 = u.val)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by omega⟩

private def p3e0 : path3.edgeSet := ⟨s(0, 1), Or.inl rfl⟩
private def p3e1 : path3.edgeSet := ⟨s(1, 2), Or.inl rfl⟩
private def p3e2 : path3.edgeSet := ⟨s(2, 3), Or.inl rfl⟩

/-- `vertexCoverCostSharingGame path3` is subadditive, yet fails submodularity on
`S = {e₀, e₁}` and `T = {e₁, e₂}`: `c(S) + c(T) = 1 + 1 = 2 < 3 = 2 + 1 = c(S ∪ T) + c(S ∩ T)`. -/
example :
    (vertexCoverCostSharingGame path3).IsSubadditive ∧
    ¬ (vertexCoverCostSharingGame path3).IsSubmodular := by
  refine ⟨vertexCoverCostSharingGame_isSubadditive path3, fun hsub => ?_⟩
  let S : Finset path3.edgeSet := {p3e0, p3e1}
  let T : Finset path3.edgeSet := {p3e1, p3e2}
  have hne02 : p3e0 ≠ p3e2 := by
    intro h; have := congrArg Subtype.val h; simp [p3e0, p3e2] at this
  have hS_le : (vertexCoverCostSharingGame path3).cost S ≤ 1 := by
    have hcov : ∀ e ∈ S, ∃ v ∈ ({1} : Finset (Fin 4)), v ∈ e.val := by
      intro e he
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact ⟨1, Finset.mem_singleton_self _, Sym2.mem_mk_right 0 1⟩
      · exact ⟨1, Finset.mem_singleton_self _, Sym2.mem_mk_left 1 2⟩
    simpa using vertexCoverCostSharingGame_cost_le_card path3 hcov
  have hT_le : (vertexCoverCostSharingGame path3).cost T ≤ 1 := by
    have hcov : ∀ e ∈ T, ∃ v ∈ ({2} : Finset (Fin 4)), v ∈ e.val := by
      intro e he
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact ⟨2, Finset.mem_singleton_self _, Sym2.mem_mk_right 1 2⟩
      · exact ⟨2, Finset.mem_singleton_self _, Sym2.mem_mk_left 2 3⟩
    simpa using vertexCoverCostSharingGame_cost_le_card path3 hcov
  have hU_ge : (2 : ℝ) ≤ (vertexCoverCostSharingGame path3).cost (S ∪ T) := by
    let M : Finset path3.edgeSet := {p3e0, p3e2}
    have hMsub : M ⊆ S ∪ T := by
      intro e he
      simp only [M, S, T, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at he ⊢
      tauto
    have hMdisj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : Fin 4, v ∈ e₁.val → v ∉ e₂.val := by
      intro e₁ he₁ e₂ he₂ hne v hv₁ hv₂
      simp only [M, Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
      rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
      · exact hne rfl
      · simp only [p3e0, p3e2, Sym2.mem_iff] at hv₁ hv₂; omega
      · simp only [p3e0, p3e2, Sym2.mem_iff] at hv₁ hv₂; omega
      · exact hne rfl
    have hMcard : M.card = 2 := Finset.card_pair hne02
    simpa only [hMcard, Nat.cast_ofNat] using
      card_le_vertexCoverCostSharingGame_cost_of_matching path3 hMsub hMdisj
  have hI_ge : (1 : ℝ) ≤ (vertexCoverCostSharingGame path3).cost (S ∩ T) := by
    have hmem : p3e1 ∈ S ∩ T := by simp [S, T]
    have hsub : ({p3e1} : Finset path3.edgeSet) ⊆ S ∩ T := Finset.singleton_subset_iff.2 hmem
    have hdisj : ∀ e₁ ∈ ({p3e1} : Finset path3.edgeSet), ∀ e₂ ∈ ({p3e1} : Finset path3.edgeSet),
        e₁ ≠ e₂ → ∀ v : Fin 4, v ∈ e₁.val → v ∉ e₂.val := by
      intro e₁ h₁ e₂ h₂ hne
      rw [Finset.mem_singleton.1 h₁, Finset.mem_singleton.1 h₂] at hne
      exact absurd rfl hne
    simpa using card_le_vertexCoverCostSharingGame_cost_of_matching path3 hsub hdisj
  have hineq := hsub S T
  linarith

/-! ### 3. Explicit `O(1)`-budget-balance failure on `vcTightGraph m k` -/

/-- On `vcTightGraph 12 3`, optimal cost is `12` while `vertexCoverGhostScheme` recovers `6`
(ratio `1 / 2`), failing `(2 / 3)`-budget balance; on `vcTightGraph 100 9`, optimal cost is `100`
while `vertexCoverGhostScheme` recovers `19` (ratio `19 / 100`), failing `(1 / 5)`-budget balance.
-/
example :
    (vertexCoverCostSharingGame (vcTightGraph 12 3)).cost Finset.univ = 12 ∧
    (∑ e : (vcTightGraph 12 3).edgeSet,
      (vertexCoverGhostScheme (vcTightGraph 12 3)).share Finset.univ e = 6) ∧
    ¬ (vertexCoverGhostScheme (vcTightGraph 12 3)).IsBudgetBalanced
      (vertexCoverCostSharingGame (vcTightGraph 12 3)) (2 / 3) ∧
    (vertexCoverCostSharingGame (vcTightGraph 100 9)).cost Finset.univ = 100 ∧
    (∑ e : (vcTightGraph 100 9).edgeSet,
      (vertexCoverGhostScheme (vcTightGraph 100 9)).share Finset.univ e = 19) ∧
    ¬ (vertexCoverGhostScheme (vcTightGraph 100 9)).IsBudgetBalanced
      (vertexCoverCostSharingGame (vcTightGraph 100 9)) (1 / 5) := by
  have hc1 := vcTightGraph_cost_univ 12 3
  have hs1 := vcTightGraph_ghostScheme_sum (m := 12) (k := 3) (by omega)
  have hc2 := vcTightGraph_cost_univ 100 9
  have hs2 := vcTightGraph_ghostScheme_sum (m := 100) (k := 9) (by omega)
  refine ⟨by norm_num [hc1], by norm_num [hs1], fun hbb => ?_,
    by norm_num [hc2], by norm_num [hs2], fun hbb => ?_⟩
  · have h := (hbb Finset.univ).1
    rw [hc1, hs1] at h
    norm_num at h
  · have h := (hbb Finset.univ).1
    rw [hc2, hs2] at h
    norm_num at h

/-! ### 4. General `Ω(1)` impossibility witnesses (`vcHostGraph`) -/

/-- Explicit finite bound on `vcHostGraph 20 4`: every cross-monotonic `γ`-budget-balanced scheme
satisfies `γ ≤ 2 / 5`. -/
example {ξ : CostSharingScheme (vcHostGraph 20 4).edgeSet} {γ : ℝ}
    (hcm : ξ.IsCrossMonotone)
    (hbb : ξ.IsBudgetBalanced (vertexCoverCostSharingGame (vcHostGraph 20 4)) γ) :
    γ ≤ 2 / 5 := by
  have h := vcHostGraph_budgetBalance_le (m := 20) (k := 4) hcm hbb
  norm_num at h
  linarith

/-- Non-vacuity instantiations of `not_exists_vertexCover_crossMonotone_isBudgetBalanced` at
`γ = 1 / 2` and `γ = 1 / 100`. -/
example :
    ∃ (m k : ℕ) (_ : NeZero m),
      ¬ ∃ ξ : CostSharingScheme (vcHostGraph m k).edgeSet,
          ξ.IsCrossMonotone ∧
            ξ.IsBudgetBalanced (vertexCoverCostSharingGame (vcHostGraph m k)) (1 / 2) :=
  not_exists_vertexCover_crossMonotone_isBudgetBalanced (by norm_num)

example :
    ∃ (m k : ℕ) (_ : NeZero m),
      ¬ ∃ ξ : CostSharingScheme (vcHostGraph m k).edgeSet,
          ξ.IsCrossMonotone ∧
            ξ.IsBudgetBalanced (vertexCoverCostSharingGame (vcHostGraph m k)) (1 / 100) :=
  not_exists_vertexCover_crossMonotone_isBudgetBalanced (by norm_num)

end CslibFrontierTests.GameTheory.VertexCoverCostSharing
