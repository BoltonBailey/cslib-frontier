/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Mobius
public import CslibFrontier.GameTheory.Cooperative.MoulinCostSharing
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Topology.Compactness.Compact
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Shapley value and the Nash bargaining solution

This module formalizes the axiomatic characterizations of the **Shapley value** and the **Nash
bargaining solution** ([TardosVazirani2007], Example 1.14; [JainMahdian2007], Section 15.6 and
Exercise 15.2; Shapley 1953; Nash 1950):

1. **Shapley value** (`shapleyValue`): both the subset-size weight formula
   `∑_{S ⊆ A \ {i}} (|S|! (n - 1 - |S|)! / n!) (c(S ∪ {i}) - c(S))` ([JainMahdian2007], Section
   15.6.1, p. 403) and the uniform permutation-average formula `permShapleyValue`
   ([TardosVazirani2007], Example 1.14, p. 22), proved equal (`shapleyValue_eq_permShapleyValue`).
2. **Example 15.24** (`example15_24_nonemptyCore`, `example15_24_shapleyValue`,
   `example15_24_not_inCore`): on `example15_2`, the core is nonempty (Example 15.4,
   pp. 387–388), while `shapleyValue` evaluates to `(23 / 6, 11 / 6, 7 / 3)` and does *not* lie in
   the core (`25 / 6 > 4 = c({b, c})`).
3. **Theorem 15.26 (Shapley's uniqueness theorem)** (`eq_shapleyValue_of_axioms`,
   `existsUnique_shapleyValue`): `shapleyValue` is the unique value operator satisfying
   **Efficiency** (`∑_i φ_i(c) = c(univ)`), **Symmetry** (or **Anonymity**, Definition 15.25),
   **Dummy**, and **Additivity**, proved over the `2^n - 1` unanimity-game basis without assuming
   homogeneity or nonnegativity.

   *Source notes on [JainMahdian2007], Definition 15.25 & Theorem 15.26 (p. 404):*
   - Efficiency (`∑_i φ_i(c) = c(A)`) is assumed implicitly on p. 403–404 ("allocating the cost
     `c(A)` among all agents"); without Efficiency, `φ = 0` also satisfies Anonymity, Dummy, and
     Additivity.
   - In the Dummy axiom on p. 404, `S ⊂ A \ {i}` is a typographical slip for `S ⊆ A \ {i}` (i.e.
     `i ∉ S`); excluding `S = A \ {i}` would treat an agent whose sole nonzero marginal cost is at
     the grand coalition as a dummy, contradicting Efficiency.
4. **Exercise 15.2 and Section 15.6.1**
   (`CostSharingGame.IsSubmodular.shapleyScheme_isCrossMonotone`,
   `CostSharingGame.IsSubmodular.shapleyValue_inCore`): for submodular cost-sharing games, the
   Shapley cost-sharing scheme `shapleyScheme` is cross-monotone (Exercise 15.2, p. 410), hence
   `shapleyValue` lies in the core (Section 15.6.1, p. 403), and `moulinMechanism` on
   `shapleyScheme` is group-strategyproof and `1`-budget-balanced by composing with
   `moulinMechanism_isGroupStrategyproof` and `moulinMechanism_isBudgetBalanced`.
5. **Nash bargaining solution** (`BargainingProblem`, `nashBargainingSolution`,
   `eq_nashBargainingSolution_of_axioms`, `existsUnique_nashBargainingSolution`,
   [JainMahdian2007], Definition 15.27 and **Theorem 15.28**; Nash 1950): on compact convex
   2-player feasible utility sets `X ⊆ ℝ × ℝ` with disagreement point `d ∈ X` and at least one
   strictly individually rational outcome `x > d`, maximizing `(x₁ - d₁)(x₂ - d₂)` over `{x ∈ X |
   x ≥ d}` is the *unique* bargaining solution satisfying Pareto optimality, symmetry, positive
   affine scale invariance, and independence of irrelevant alternatives.

## Main definitions

* `Cslib.GameTheory.shapleyWeight`, `Cslib.GameTheory.shapleyValue`: subset-size weight and Shapley
  value of a TU cost-sharing game ([JainMahdian2007], Section 15.6.1).
* `Cslib.GameTheory.orderPredecessors`, `Cslib.GameTheory.permShapleyValue`: random-ordering
  marginal-cost expectation ([TardosVazirani2007], Example 1.14).
* `Cslib.GameTheory.IsEfficientValue`, `Cslib.GameTheory.IsAnonymousValue`,
  `Cslib.GameTheory.IsSymmetricValue`, `Cslib.GameTheory.SatisfiesDummy`,
  `Cslib.GameTheory.IsAdditiveValue`: Shapley value axioms ([JainMahdian2007], Definition 15.25).
* `Cslib.GameTheory.CostSharingGame.AreSymmetric`,
  `Cslib.GameTheory.CostSharingGame.IsDummyAgent`,
  `Cslib.GameTheory.unanimityGame`: symmetry, dummy agents, and the unanimity-game basis.
* `Cslib.GameTheory.CostSharingGame.shapleyScheme`: coalition-restricted Shapley cost-sharing
  scheme ([JainMahdian2007], Exercise 15.2).
* `Cslib.GameTheory.BargainingProblem`,
  `Cslib.GameTheory.BargainingProblem.individuallyRational`,
  `Cslib.GameTheory.BargainingProblem.nashProduct`,
  `Cslib.GameTheory.nashBargainingSolution`: 2-player Nash bargaining problem and Nash product
  maximizer ([JainMahdian2007], Section 15.6.3).
* `Cslib.GameTheory.IsBargainingSolution`, `Cslib.GameTheory.IsParetoOptimal`,
  `Cslib.GameTheory.IsWeaklyParetoOptimal`, `Cslib.GameTheory.IsSymmetricBargaining`,
  `Cslib.GameTheory.IsScaleInvariant`, `Cslib.GameTheory.SatisfiesIIA`: Nash bargaining axioms
  ([JainMahdian2007], Definition 15.27).

## Main results

* `Cslib.GameTheory.shapleyValue_eq_sum_card`,
  `Cslib.GameTheory.shapleyValue_eq_permShapleyValue`: grouped-cardinality and permutation-average
  characterizations of `shapleyValue`.
* `Cslib.GameTheory.example15_24_nonemptyCore`,
  `Cslib.GameTheory.example15_24_shapleyValue`,
  `Cslib.GameTheory.example15_24_not_inCore`: **Example 15.24** (with **Example 15.4** core
  nonemptiness) of [JainMahdian2007].
* `Cslib.GameTheory.shapleyValue_isEfficient`,
  `Cslib.GameTheory.shapleyValue_isAnonymous`,
  `Cslib.GameTheory.shapleyValue_isSymmetric`,
  `Cslib.GameTheory.shapleyValue_satisfiesDummy`,
  `Cslib.GameTheory.shapleyValue_isAdditive`,
  `Cslib.GameTheory.eq_shapleyValue_of_axioms`,
  `Cslib.GameTheory.existsUnique_shapleyValue`: **Theorem 15.26 (Shapley's uniqueness theorem)** of
  [JainMahdian2007].
* `Cslib.GameTheory.CostSharingGame.IsSubmodular.shapleyScheme_isCrossMonotone`,
  `Cslib.GameTheory.CostSharingGame.IsSubmodular.shapleyValue_inCore`:
  **Exercise 15.2** (p. 410) and **Section 15.6.1** (p. 403) of [JainMahdian2007].
* `Cslib.GameTheory.isGreatest_nashBargainingSolution`,
  `Cslib.GameTheory.nashBargainingSolution_unique_maximizer`,
  `Cslib.GameTheory.eq_nashBargainingSolution_of_axioms`,
  `Cslib.GameTheory.existsUnique_nashBargainingSolution`: **Theorem 15.28 (Nash's bargaining
  theorem)** of [JainMahdian2007].

## References

* [JainMahdian2007]
* [TardosVazirani2007]
-/

public section

namespace Cslib.GameTheory

/-! ## Shapley value: subset-size and permutation-average formulas -/

/-- Combinatorial weight `s! * (n - 1 - s)! / n!` of a coalition `S ⊆ A \ {i}` of size `s` in a
game of `n` agents ([JainMahdian2007], Section 15.6.1, p. 403). -/
noncomputable def shapleyWeight (n s : ℕ) : ℝ :=
  ((s.factorial * (n - 1 - s).factorial : ℕ) : ℝ) / (n.factorial : ℝ)

theorem shapleyWeight_eq (n s : ℕ) :
    shapleyWeight n s =
      ((s.factorial * (n - 1 - s).factorial : ℕ) : ℝ) / (n.factorial : ℝ) := by
  rfl

theorem shapleyWeight_nonneg (n s : ℕ) : 0 ≤ shapleyWeight n s := by
  unfold shapleyWeight
  positivity

/-- The **Shapley value** `shapleyValue G i` of agent `i` in a TU cost-sharing game `G`
([JainMahdian2007], Section 15.6.1, p. 403). -/
noncomputable def shapleyValue {A : Type*} [Fintype A] [DecidableEq A]
    (G : CostSharingGame A) (i : A) : ℝ :=
  ∑ S ∈ (Finset.univ.erase i).powerset,
    shapleyWeight (Fintype.card A) S.card * (G.cost (insert i S) - G.cost S)

theorem shapleyValue_eq {A : Type*} [Fintype A] [DecidableEq A]
    (G : CostSharingGame A) (i : A) :
    shapleyValue G i =
      ∑ S ∈ (Finset.univ.erase i).powerset,
        shapleyWeight (Fintype.card A) S.card * (G.cost (insert i S) - G.cost S) := by
  rfl

/-- Grouped-by-cardinality formula matching the displayed equation of [JainMahdian2007], p. 403. -/
theorem shapleyValue_eq_sum_card {A : Type*} [Fintype A] [DecidableEq A]
    (G : CostSharingGame A) (i : A) :
    shapleyValue G i =
      ∑ s ∈ Finset.range (Fintype.card A),
        shapleyWeight (Fintype.card A) s *
          ∑ S ∈ (Finset.univ.erase i).powersetCard s, (G.cost (insert i S) - G.cost S) := by
  have hcard : (Finset.univ.erase i).card + 1 = Fintype.card A :=
    (Finset.card_erase_add_one (Finset.mem_univ i)).trans Finset.card_univ
  rw [shapleyValue, ← hcard, (Finset.univ.erase i).powerset_card_biUnion,
    Finset.sum_biUnion (fun _ _ _ _ hne => Finset.pairwise_disjoint_powersetCard _ hne)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_powersetCard.1 hS).2]

/-- Set of agents appearing strictly before `i` under an agent ordering `σ : Fin (card A) ≃ A`
([TardosVazirani2007], Example 1.14). -/
def orderPredecessors {A : Type*} [Fintype A] (σ : Fin (Fintype.card A) ≃ A) (i : A) :
    Finset A :=
  Finset.univ.filter (fun j => σ.symm j < σ.symm i)

@[simp]
theorem mem_orderPredecessors {A : Type*} [Fintype A] (σ : Fin (Fintype.card A) ≃ A) (i j : A) :
    j ∈ orderPredecessors σ i ↔ σ.symm j < σ.symm i := by
  simp [orderPredecessors]

theorem not_mem_orderPredecessors {A : Type*} [Fintype A] (σ : Fin (Fintype.card A) ≃ A) (i : A) :
    i ∉ orderPredecessors σ i := by
  simp

/-- Permutation-average definition of the Shapley value ([TardosVazirani2007], Example 1.14, p. 22;
[JainMahdian2007], Section 15.6.1, p. 403): average marginal cost of `i` over all `n!` orderings
`σ : Fin (card A) ≃ A`. -/
noncomputable def permShapleyValue {A : Type*} [Fintype A] [DecidableEq A]
    (G : CostSharingGame A) (i : A) : ℝ :=
  ((Fintype.card A).factorial : ℝ)⁻¹ *
    ∑ σ : Fin (Fintype.card A) ≃ A,
      (G.cost (insert i (orderPredecessors σ i)) - G.cost (orderPredecessors σ i))

theorem permShapleyValue_eq {A : Type*} [Fintype A] [DecidableEq A]
    (G : CostSharingGame A) (i : A) :
    permShapleyValue G i =
      ((Fintype.card A).factorial : ℝ)⁻¹ *
        ∑ σ : Fin (Fintype.card A) ≃ A,
          (G.cost (insert i (orderPredecessors σ i)) - G.cost (orderPredecessors σ i)) := by
  rfl

section PermEquivalence

variable {A : Type*} [Fintype A] [DecidableEq A]

private theorem card_fin_lt {n : ℕ} (m : Fin n) :
    (Finset.univ.filter (fun k : Fin n => k < m)).card = (m : ℕ) := by
  rw [Finset.filter_gt_eq_Iio, Fin.card_Iio]

omit [DecidableEq A] in
private theorem card_orderPredecessors (σ : Fin (Fintype.card A) ≃ A) (i : A) :
    (orderPredecessors σ i).card = (σ.symm i : ℕ) := by
  have heq : orderPredecessors σ i =
      (Finset.univ.filter (fun k : Fin (Fintype.card A) => k < σ.symm i)).map σ.toEmbedding := by
    ext j
    simp only [orderPredecessors, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply]
    exact ⟨fun hj => ⟨σ.symm j, hj, σ.apply_symm_apply j⟩,
      fun ⟨k, hk, hkj⟩ => hkj ▸ (σ.symm_apply_apply k).symm ▸ hk⟩
  rw [heq, Finset.card_map, card_fin_lt]

private theorem card_filter_orderPredecessors_eq (i : A) {S : Finset A}
    (hS : S ⊆ Finset.univ.erase i) :
    (Finset.univ.filter (fun σ : Fin (Fintype.card A) ≃ A => orderPredecessors σ i = S)).card =
      S.card.factorial * (Fintype.card A - 1 - S.card).factorial := by
  set n := Fintype.card A
  set s := S.card
  have hiS : i ∉ S := fun hi => (Finset.mem_erase.1 (hS hi)).1 rfl
  have hs_lt : s < n :=
    Finset.card_lt_card (ssubset_iff_subset_ne.2 ⟨Finset.subset_univ S, fun h =>
      hiS (h ▸ Finset.mem_univ i)⟩)
  let iPos : Fin n := ⟨s, hs_lt⟩
  let K := {k : Fin n // k ≠ iPos}
  let B := {x : A // x ≠ i}
  let eIdx : Option ({k : K // k.val < iPos} ⊕ {k : K // ¬ k.val < iPos}) ≃ Fin n :=
    (Equiv.sumCompl (fun k : K => k.val < iPos)).optionCongr.trans (Equiv.optionSubtypeNe iPos)
  let eVal : Option ({x : B // x.val ∈ S} ⊕ {x : B // x.val ∉ S}) ≃ A :=
    (Equiv.sumCompl (fun x : B => x.val ∈ S)).optionCongr.trans (Equiv.optionSubtypeNe i)
  let Φ (p : ({k : K // k.val < iPos} ≃ {x : B // x.val ∈ S}) ×
      ({k : K // ¬ k.val < iPos} ≃ {x : B // x.val ∉ S})) : Fin n ≃ A :=
    eIdx.symm.trans ((p.1.sumCongr p.2).optionCongr.trans eVal)
  have hΦ_inj : Function.Injective Φ := fun ⟨_, _⟩ ⟨_, _⟩ h =>
    Prod.ext
      (Equiv.ext fun k => by
        simpa [Φ] using congrArg (fun σ => eVal.symm (σ (eIdx (some (Sum.inl k))))) h)
      (Equiv.ext fun k => by
        simpa [Φ] using congrArg (fun σ => eVal.symm (σ (eIdx (some (Sum.inr k))))) h)
  have himg : Finset.univ.filter (fun σ : Fin n ≃ A => orderPredecessors σ i = S) =
      Finset.univ.image Φ := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun hσ => ?_, ?_⟩
    · have hpos : σ.symm i = iPos := Fin.ext ((card_orderPredecessors σ i).symm.trans (hσ ▸ rfl))
      let σ' : K ≃ B := σ.subtypeEquiv fun k => by
        simpa [← hpos] using (σ.injective.ne_iff (x := k) (y := σ.symm i)).symm
      have hlt (k : K) : k.val < iPos ↔ (σ' k).val ∈ S := by
        rw [← hσ, mem_orderPredecessors, hpos]
        exact (σ.symm_apply_apply k.val).symm ▸ Iff.rfl
      refine ⟨(σ'.subtypeEquiv hlt, σ'.subtypeEquiv fun k => not_congr (hlt k)),
        Equiv.ext fun k => ?_⟩
      obtain ⟨z, rfl⟩ := eIdx.surjective k
      simp only [Φ, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.optionCongr_apply]
      rcases z with _ | (a | b)
      · exact (σ.apply_symm_apply i).symm.trans (congrArg σ hpos)
      · rfl
      · rfl
    · rintro ⟨⟨eL, eG⟩, rfl⟩
      have hσi : (Φ (eL, eG)).symm i = iPos := by
        have h1 : eVal.symm i = none := eVal.symm_apply_eq.mpr rfl
        simp only [Φ, Equiv.symm_trans_apply, Equiv.symm_symm, h1]
        rfl
      ext x
      obtain ⟨z, rfl⟩ := eVal.surjective x
      rw [mem_orderPredecessors, hσi]
      simp only [Φ, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
      rcases z with _ | (a | b)
      · exact iff_of_false (lt_irrefl iPos) hiS
      · exact ⟨fun _ => a.property, fun _ => (eL.symm a).property⟩
      · exact ⟨fun h => absurd h (eG.symm b).property, fun h => absurd h b.property⟩
  have hLIdx : Fintype.card {k : K // k.val < iPos} = s :=
    (Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtype fun h => ne_of_lt h)).trans
      ((Fintype.card_subtype _).trans (card_fin_lt iPos))
  have hLVal : Fintype.card {x : B // x.val ∈ S} = s :=
    (Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtype (p := (· ≠ i)) (q := (· ∈ S))
      fun hx hxi => hiS (hxi ▸ hx))).trans (Fintype.card_coe S)
  have hGIdx : Fintype.card {k : K // ¬ k.val < iPos} = n - 1 - s := by
    have := Fintype.card_congr eIdx
    simp only [Fintype.card_option, Fintype.card_sum, hLIdx, Fintype.card_fin] at this
    omega
  have hGVal : Fintype.card {x : B // x.val ∉ S} = n - 1 - s := by
    have := Fintype.card_congr eVal
    simp only [Fintype.card_option, Fintype.card_sum, hLVal] at this
    omega
  rw [himg, Finset.card_image_of_injective _ hΦ_inj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_equiv (Fintype.equivOfCardEq (hLIdx.trans hLVal.symm)),
    Fintype.card_equiv (Fintype.equivOfCardEq (hGIdx.trans hGVal.symm)), hLIdx, hGIdx]

/-- Equivalence of the subset-size formula `shapleyValue` ([JainMahdian2007], Section 15.6.1,
p. 403) and the uniform permutation-average formula `permShapleyValue` ([TardosVazirani2007],
Example 1.14, p. 22). -/
theorem shapleyValue_eq_permShapleyValue (G : CostSharingGame A) (i : A) :
    shapleyValue G i = permShapleyValue G i := by
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Fin (Fintype.card A) ≃ A)),
      orderPredecessors σ i ∈ (Finset.univ.erase i).powerset := fun σ _ =>
    Finset.mem_powerset.2 fun j hj =>
      Finset.mem_erase.2 ⟨fun hji => not_mem_orderPredecessors σ i (hji ▸ hj), Finset.mem_univ j⟩
  rw [permShapleyValue, ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum, shapleyValue]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.1 hσ).2], Finset.sum_const,
    nsmul_eq_mul, card_filter_orderPredecessors_eq i (Finset.mem_powerset.1 hS)]
  simp only [shapleyWeight, div_eq_mul_inv, Nat.cast_mul]
  ring

end PermEquivalence

/-! ## Example 15.24: Shapley value outside a nonempty core -/

/-- **Examples 15.4 and 15.24** ([JainMahdian2007], Section 15.2, pp. 387–388, and Section 15.6.1,
p. 403): the 3-agent metric facility location game `example15_2` has a nonempty core, witnessed by
`![4, 2, 2]` (`FacilityLocationInstance.example15_2_inCore_four_two_two`). -/
theorem example15_24_nonemptyCore :
    FacilityLocationInstance.example15_2.toCostSharingGame.NonemptyCore :=
  ⟨![4, 2, 2], FacilityLocationInstance.example15_2_inCore_four_two_two⟩

/-- **Example 15.24** ([JainMahdian2007], p. 403): on the 3-agent facility location game
`example15_2`, the Shapley values are `(23 / 6, 11 / 6, 7 / 3)`. -/
theorem example15_24_shapleyValue :
    shapleyValue FacilityLocationInstance.example15_2.toCostSharingGame 0 = 23 / 6 ∧
    shapleyValue FacilityLocationInstance.example15_2.toCostSharingGame 1 = 11 / 6 ∧
    shapleyValue FacilityLocationInstance.example15_2.toCostSharingGame 2 = 7 / 3 := by
  set G := FacilityLocationInstance.example15_2.toCostSharingGame
  obtain ⟨h0, h1, h2, h01, h12, h02, huniv⟩ := FacilityLocationInstance.example15_2_cost
  have heval (i j k : Fin 3) (hjk : j ≠ k)
      (hpow : (Finset.univ.erase i).powerset = {∅, {j}, {k}, {j, k}})
      (h3 : insert i ({j, k} : Finset (Fin 3)) = Finset.univ) :
      shapleyValue G i = 1 / 3 * (G.cost {i} + G.cost Finset.univ - G.cost {j, k}) +
        1 / 6 * (G.cost {i, j} - G.cost {j} + G.cost {i, k} - G.cost {k}) := by
    rw [shapleyValue, Fintype.card_fin, hpow]
    have h12' : ({j} : Finset (Fin 3)) ≠ {k} := fun h => hjk (Finset.singleton_injective h)
    have h13 : ({j} : Finset (Fin 3)) ≠ {j, k} := fun h =>
      hjk.symm (Finset.mem_singleton.1 (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self k)))
    have h23 : ({k} : Finset (Fin 3)) ≠ {j, k} := fun h =>
      hjk (Finset.mem_singleton.1 (h ▸ Finset.mem_insert_self j {k}))
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp [h12', h13]),
      Finset.sum_insert (by simp [h23]), Finset.sum_singleton, Finset.insert_empty, h3]
    simp only [Finset.card_empty, Finset.card_singleton, Finset.card_pair hjk,
      shapleyWeight, Nat.factorial, G.cost_empty]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [heval 0 1 2 (by decide) (by decide) (by decide), h0, h1, h2, h01, h12, h02, huniv]
    norm_num
  · rw [heval 1 0 2 (by decide) (by decide) (by decide), Finset.pair_comm (1 : Fin 3) 0,
      h0, h1, h2, h01, h12, h02, huniv]
    norm_num
  · rw [heval 2 0 1 (by decide) (by decide) (by decide), Finset.pair_comm (2 : Fin 3) 0,
      Finset.pair_comm (2 : Fin 3) 1, h0, h1, h2, h01, h12, h02, huniv]
    norm_num

/-- **Example 15.24** ([JainMahdian2007], p. 403): the Shapley value `(23 / 6, 11 / 6, 7 / 3)` of
`example15_2` does *not* lie in the core (`φ_b + φ_c = 25 / 6 > 4 = c({b, c})`), even though
`example15_2` has a nonempty core (`example15_2_inCore_four_two_two`). -/
theorem example15_24_not_inCore :
    ¬ FacilityLocationInstance.example15_2.toCostSharingGame.InCore
        (shapleyValue FacilityLocationInstance.example15_2.toCostSharingGame) := by
  rintro ⟨_, hfeas⟩
  obtain ⟨_, hb, hc⟩ := example15_24_shapleyValue
  have h12 := FacilityLocationInstance.example15_2_cost.2.2.2.2.1
  have hbc := hfeas {1, 2}
  rw [Finset.sum_pair (by decide), hb, hc, h12] at hbc
  linarith

/-! ## Axiomatic characterization of the Shapley value (Theorem 15.26) -/

/-- Two agents `i, j` are **symmetric** in `G` if adding either one to any coalition avoiding both
incurs the same cost. -/
@[expose] def CostSharingGame.AreSymmetric {A : Type*} [DecidableEq A]
    (G : CostSharingGame A) (i j : A) : Prop :=
  ∀ S : Finset A, i ∉ S → j ∉ S → G.cost (insert i S) = G.cost (insert j S)

/-- Agent `i` is a **dummy agent** in `G` ([JainMahdian2007], Definition 15.25) if `c(S ∪ {i}) =
c(S)` for every coalition `S ⊆ A \ {i}`. -/
@[expose] def CostSharingGame.IsDummyAgent {A : Type*} [DecidableEq A]
    (G : CostSharingGame A) (i : A) : Prop :=
  ∀ S : Finset A, i ∉ S → G.cost (insert i S) = G.cost S

/-- **Efficiency** (budget balance): `∑_i φ_i(G) = G.cost univ`. -/
@[expose] def IsEfficientValue {A : Type*} [Fintype A]
    (φ : CostSharingGame A → A → ℝ) : Prop :=
  ∀ G : CostSharingGame A, ∑ i : A, φ G i = G.cost Finset.univ

/-- **Anonymity** ([JainMahdian2007], Definition 15.25): permuting agent names permutes their cost
shares (`φ (G.perm π) (π i) = φ G i`). -/
@[expose] def IsAnonymousValue {A : Type*}
    (φ : CostSharingGame A → A → ℝ) : Prop :=
  ∀ (π : Equiv.Perm A) (G : CostSharingGame A) (i : A), φ (G.perm π) (π i) = φ G i

/-- **Symmetry**: symmetric agents receive equal cost shares. -/
@[expose] def IsSymmetricValue {A : Type*} [DecidableEq A]
    (φ : CostSharingGame A → A → ℝ) : Prop :=
  ∀ (G : CostSharingGame A) (i j : A), G.AreSymmetric i j → φ G i = φ G j

/-- **Dummy axiom** ([JainMahdian2007], Definition 15.25): dummy agents pay `0`. -/
@[expose] def SatisfiesDummy {A : Type*} [DecidableEq A]
    (φ : CostSharingGame A → A → ℝ) : Prop :=
  ∀ (G : CostSharingGame A) (i : A), G.IsDummyAgent i → φ G i = 0

/-- **Additivity** ([JainMahdian2007], Definition 15.25): `φ(G₁ + G₂) = φ(G₁) + φ(G₂)`. -/
@[expose] def IsAdditiveValue {A : Type*}
    (φ : CostSharingGame A → A → ℝ) : Prop :=
  ∀ G₁ G₂ : CostSharingGame A, φ (G₁ + G₂) = φ G₁ + φ G₂

private theorem sum_powerset_map {α β M : Type*} [AddCommMonoid M] (f : α ↪ β) (s : Finset α)
    (g : Finset β → M) :
    ∑ t ∈ (s.map f).powerset, g t = ∑ t ∈ s.powerset, g (t.map f) := by
  classical
  have hpow : (s.map f).powerset = s.powerset.map (Finset.mapEmbedding f).toEmbedding := by
    simp only [Finset.map_eq_image, Finset.powerset_image]
    congr 1
    funext t
    exact (Finset.map_eq_image f t).symm
  rw [hpow, Finset.sum_map]
  rfl

/-- Anonymity implies Symmetry via transposition `Equiv.swap i j`. -/
theorem IsAnonymousValue.isSymmetricValue {A : Type*} [DecidableEq A]
    {φ : CostSharingGame A → A → ℝ} (hanon : IsAnonymousValue φ) : IsSymmetricValue φ := by
  intro G i j hsym
  have hperm : G.perm (Equiv.swap i j) = G := by
    ext S
    rw [CostSharingGame.perm_cost]
    exact apply_map_swap_eq hsym S
  simpa [hperm] using (hanon (Equiv.swap i j) G i).symm

section ShapleyAxiomsAndUniqueness

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- `shapleyValue` satisfies **Efficiency**: the marginal costs along each agent ordering `σ`
telescope to `G.cost univ - G.cost ∅ = G.cost univ`. -/
theorem shapleyValue_isEfficient : IsEfficientValue (shapleyValue (A := A)) := by
  intro G
  simp only [shapleyValue_eq_permShapleyValue, permShapleyValue, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have htelescope (σ : Fin (Fintype.card A) ≃ A) :
      ∑ i : A, (G.cost (insert i (orderPredecessors σ i)) - G.cost (orderPredecessors σ i)) =
        G.cost Finset.univ := by
    let pref (m : ℕ) : Finset A := Finset.univ.filter fun j : A => (σ.symm j : ℕ) < m
    rw [← Equiv.sum_comp σ]
    have hstep (k : Fin (Fintype.card A)) :
        G.cost (insert (σ k) (orderPredecessors σ (σ k))) -
          G.cost (orderPredecessors σ (σ k)) =
        G.cost (pref ((k : ℕ) + 1)) - G.cost (pref (k : ℕ)) := by
      have hpred : orderPredecessors σ (σ k) = pref (k : ℕ) := by
        ext j
        simp only [orderPredecessors, pref, Finset.mem_filter, Finset.mem_univ, true_and,
          σ.symm_apply_apply]
        exact Iff.rfl
      have hins : insert (σ k) (orderPredecessors σ (σ k)) = pref ((k : ℕ) + 1) := by
        ext j
        simp only [Finset.mem_insert, orderPredecessors, pref, Finset.mem_filter, Finset.mem_univ,
          true_and, σ.symm_apply_apply]
        change (j = σ k ∨ (σ.symm j : ℕ) < (k : ℕ)) ↔ (σ.symm j : ℕ) < (k : ℕ) + 1
        rw [Nat.lt_add_one_iff_lt_or_eq, Fin.val_inj, σ.symm_apply_eq, or_comm]
      rw [hins, hpred]
    rw [Finset.sum_congr rfl fun k _ => hstep k,
      Fin.sum_univ_eq_sum_range (fun m => G.cost (pref (m + 1)) - G.cost (pref m)),
      Finset.sum_range_sub (fun m => G.cost (pref m)),
      show pref (Fintype.card A) = Finset.univ by ext j; simp [pref],
      show pref 0 = ∅ by ext j; simp [pref], G.cost_empty, sub_zero]
  rw [Finset.sum_congr rfl fun σ _ => htelescope σ, Finset.sum_const, Finset.card_univ,
    Fintype.card_equiv (Fintype.equivFin A).symm, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ (by positivity)]

/-- `shapleyValue` satisfies **Anonymity**. -/
theorem shapleyValue_isAnonymous : IsAnonymousValue (shapleyValue (A := A)) := by
  intro π G i
  rw [shapleyValue, shapleyValue]
  have her : Finset.univ.erase (π i) = (Finset.univ.erase i).map π.toEmbedding := by
    ext x
    simp
  rw [her, sum_powerset_map]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hmap_symm : (S.map π.toEmbedding).map π.symm.toEmbedding = S := by
    ext x; simp [Finset.mem_map_equiv]
  have hins_symm : (insert (π i) (S.map π.toEmbedding)).map π.symm.toEmbedding = insert i S := by
    ext x; simp [Finset.mem_map_equiv]
  simp only [CostSharingGame.perm_cost, Finset.card_map, hmap_symm, hins_symm]

/-- `shapleyValue` satisfies **Symmetry**. -/
theorem shapleyValue_isSymmetric : IsSymmetricValue (shapleyValue (A := A)) :=
  shapleyValue_isAnonymous.isSymmetricValue

/-- `shapleyValue` satisfies the **Dummy** axiom. -/
theorem shapleyValue_satisfiesDummy : SatisfiesDummy (shapleyValue (A := A)) := by
  intro G i hdum
  rw [shapleyValue]
  refine Finset.sum_eq_zero fun S hS => ?_
  have hiS : i ∉ S := fun hi => (Finset.mem_erase.1 (Finset.mem_powerset.1 hS hi)).1 rfl
  rw [hdum S hiS, sub_self, mul_zero]

/-- `shapleyValue` satisfies **Additivity**. -/
theorem shapleyValue_isAdditive : IsAdditiveValue (shapleyValue (A := A)) := by
  intro G₁ G₂
  ext i
  simp only [Pi.add_apply, shapleyValue, CostSharingGame.add_cost, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  ring

/-- Scaled **unanimity game** `unanimityGame T hT w` for a nonempty coalition `T` and real weight
`w`: `cost S = w` if `T ⊆ S` and `0` otherwise. -/
def unanimityGame (T : Finset A) (hT : T.Nonempty) (w : ℝ) : CostSharingGame A where
  cost S := if T ⊆ S then w else 0
  cost_empty := by
    have hnot : ¬ T ⊆ ∅ := fun hsub => hT.ne_empty (Finset.subset_empty.1 hsub)
    simp only [hnot, ↓reduceIte]

omit [Fintype A] in
@[simp]
theorem unanimityGame_cost (T : Finset A) (hT : T.Nonempty) (w : ℝ) (S : Finset A) :
    (unanimityGame T hT w).cost S = if T ⊆ S then w else 0 := by
  rfl

/-- Möbius basis expansion: every TU cost-sharing game `G` is the finite sum of scaled unanimity
games over all nonempty coalitions `T`, weighted by the subset Möbius transform (Harsanyi dividend)
`Cslib.BitString.subsetMobius G.cost T`. -/
theorem eq_sum_unanimityGame (G : CostSharingGame A) :
    G = ∑ x ∈ ((Finset.univ : Finset A).powerset.filter Finset.Nonempty).attach,
      unanimityGame x.val (Finset.mem_filter.1 x.property).2
        (Cslib.BitString.subsetMobius G.cost x.val) := by
  ext S
  have hdiv0 : Cslib.BitString.subsetMobius G.cost ∅ = 0 := by
    simp [Cslib.BitString.subsetMobius]
  have hpow : (Finset.univ : Finset A).powerset.filter (· ⊆ S) = S.powerset := by
    ext T
    simp
  -- Only the coalitions `T ⊆ S` contribute; the empty coalition has dividend `0`.
  rw [CostSharingGame.sum_cost]
  simp only [unanimityGame_cost]
  rw [Finset.sum_attach _ fun T => if T ⊆ S then Cslib.BitString.subsetMobius G.cost T else 0,
    Finset.sum_filter_of_ne fun T _ h =>
      Finset.ne_empty_iff_nonempty.1 fun hT => h (by simp only [hT, Finset.empty_subset,
        ↓reduceIte, hdiv0]),
    ← Finset.sum_filter, hpow, Cslib.BitString.sum_powerset_subsetMobius]

private theorem value_unanimityGame_of_axioms {φ : CostSharingGame A → A → ℝ}
    (heff : IsEfficientValue φ) (hsym : IsSymmetricValue φ) (hdum : SatisfiesDummy φ)
    (T : Finset A) (hT : T.Nonempty) (w : ℝ) (i : A) :
    φ (unanimityGame T hT w) i = if i ∈ T then w / (T.card : ℝ) else 0 := by
  have hdum_out (j : A) (hjT : j ∉ T) : φ (unanimityGame T hT w) j = 0 :=
    hdum _ j fun S _ => by
      have hiff : T ⊆ insert j S ↔ T ⊆ S :=
        ⟨fun h x hx => (Finset.mem_insert.1 (h hx)).resolve_left fun hxj => hjT (hxj ▸ hx),
         fun h => h.trans (Finset.subset_insert j S)⟩
      simp only [unanimityGame_cost, hiff]
  have hsym_in (j : A) (hjT : j ∈ T) (k : A) (hkT : k ∈ T) :
      φ (unanimityGame T hT w) j = φ (unanimityGame T hT w) k :=
    hsym _ j k fun S hjS hkS => by
      by_cases hjk : j = k
      · subst hjk; rfl
      · have hnj : ¬ T ⊆ insert j S := fun h =>
          hkS ((Finset.mem_insert.1 (h hkT)).resolve_left (Ne.symm hjk))
        have hnk : ¬ T ⊆ insert k S := fun h =>
          hjS ((Finset.mem_insert.1 (h hjT)).resolve_left hjk)
        simp only [unanimityGame_cost, hnj, hnk, ↓reduceIte]
  by_cases hiT : i ∈ T
  · simp only [hiT, ↓reduceIte]
    have htot : ∑ j : A, φ (unanimityGame T hT w) j = w := by
      simpa [unanimityGame_cost] using heff (unanimityGame T hT w)
    have hsplit : ∑ j : A, φ (unanimityGame T hT w) j =
        (T.card : ℝ) * φ (unanimityGame T hT w) i := by
      rw [← Finset.sum_subset (Finset.subset_univ T) fun j _ hjT => hdum_out j hjT,
        Finset.sum_congr rfl fun j hj => hsym_in j hj i hiT, Finset.sum_const, nsmul_eq_mul]
    have hcard_pos : (0 : ℝ) < T.card := by exact_mod_cast Finset.card_pos.2 hT
    exact eq_div_of_mul_eq hcard_pos.ne' (by linarith)
  · simp only [hiT, ↓reduceIte, hdum_out i hiT]

omit [Fintype A] in
private theorem value_sum_of_isAdditive {φ : CostSharingGame A → A → ℝ}
    (hdum : SatisfiesDummy φ) (hadd : IsAdditiveValue φ)
    {ι : Type*} (s : Finset ι) (f : ι → CostSharingGame A) :
    φ (∑ k ∈ s, f k) = ∑ k ∈ s, φ (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext i
    simp only [Finset.sum_empty, Pi.zero_apply]
    exact hdum 0 i fun _ _ => rfl
  | insert k s hks ih =>
    rw [Finset.sum_insert hks, hadd, ih, Finset.sum_insert hks]

/-- **Theorem 15.26 (Shapley's uniqueness theorem, Symmetry form)** (Shapley 1953;
[JainMahdian2007], p. 404): any value operator `φ` satisfying Efficiency, Symmetry, Dummy, and
Additivity equals `shapleyValue`. -/
theorem eq_shapleyValue_of_axioms {φ : CostSharingGame A → A → ℝ}
    (heff : IsEfficientValue φ) (hsym : IsSymmetricValue φ)
    (hdum : SatisfiesDummy φ) (hadd : IsAdditiveValue φ) :
    φ = shapleyValue := by
  funext G
  have hbasis := eq_sum_unanimityGame G
  conv_lhs => rw [hbasis]
  conv_rhs => rw [hbasis]
  rw [value_sum_of_isAdditive hdum hadd,
    value_sum_of_isAdditive shapleyValue_satisfiesDummy shapleyValue_isAdditive]
  refine Finset.sum_congr rfl fun x _ => ?_
  ext i
  rw [value_unanimityGame_of_axioms heff hsym hdum,
    value_unanimityGame_of_axioms shapleyValue_isEfficient shapleyValue_isSymmetric
      shapleyValue_satisfiesDummy]

/-- **Theorem 15.26 (Shapley's uniqueness theorem, Anonymity form)** ([JainMahdian2007],
Definition 15.25 & Theorem 15.26, p. 404): `shapleyValue` is the unique value operator satisfying
Efficiency, Anonymity, Dummy, and Additivity.

Note: here `φ` ranges over all real-valued operators `CostSharingGame A → A → ℝ` rather than
Definition 15.25's `ℝ₊^n`-valued restriction on monotone cost functions. -/
theorem existsUnique_shapleyValue :
    ∃! φ : CostSharingGame A → A → ℝ,
      IsEfficientValue φ ∧ IsAnonymousValue φ ∧ SatisfiesDummy φ ∧ IsAdditiveValue φ :=
  ⟨shapleyValue,
    ⟨shapleyValue_isEfficient, shapleyValue_isAnonymous,
      shapleyValue_satisfiesDummy, shapleyValue_isAdditive⟩,
    fun _ ⟨heff, hanon, hdum, hadd⟩ =>
      eq_shapleyValue_of_axioms heff hanon.isSymmetricValue hdum hadd⟩

end ShapleyAxiomsAndUniqueness

/-! ## Exercise 15.2: Cross-monotonicity of the Shapley value on submodular games -/

namespace CostSharingGame

section ShapleyScheme

variable {A : Type*} [DecidableEq A]

/-- Coalition-restricted **Shapley cost-sharing scheme** `shapleyScheme G` ([JainMahdian2007],
Section 15.6.1 and Exercise 15.2): on serviced coalition `T`, each `i ∈ T` pays its Shapley value
in the restricted game `G.restrict T`, and agents outside `T` pay `0`. -/
noncomputable def shapleyScheme (G : CostSharingGame A) : CostSharingScheme A where
  share T i :=
    if i ∈ T then
      ∑ S ∈ (T.erase i).powerset,
        shapleyWeight T.card S.card * (G.cost (insert i S) - G.cost S)
    else 0
  share_eq_zero_of_not_mem {_ _} hi := by simp only [hi, ↓reduceIte]

@[simp]
theorem shapleyScheme_share (G : CostSharingGame A) (T : Finset A) (i : A) :
    G.shapleyScheme.share T i =
      if i ∈ T then
        ∑ S ∈ (T.erase i).powerset,
          shapleyWeight T.card S.card * (G.cost (insert i S) - G.cost S)
      else 0 := by
  rfl

theorem shapleyScheme_univ_eq_shapleyValue [Fintype A] (G : CostSharingGame A) :
    G.shapleyScheme.share Finset.univ = shapleyValue G := by
  ext i
  simp [shapleyScheme, shapleyValue, Finset.card_univ]

theorem shapleyScheme_eq_restrict (G : CostSharingGame A) {T : Finset A} {i : A} (hi : i ∈ T) :
    G.shapleyScheme.share T i = shapleyValue (G.restrict T) ⟨i, hi⟩ := by
  simp only [shapleyScheme, hi, ↓reduceIte, shapleyValue, Fintype.card_coe]
  have her : T.erase i =
      (Finset.univ.erase (⟨i, hi⟩ : {x // x ∈ T})).map (Function.Embedding.subtype _) := by
    ext x
    simp [Finset.mem_map]
  rw [her, sum_powerset_map]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [restrict_cost, Finset.card_map, Finset.map_insert, Function.Embedding.coe_subtype]

/-- `shapleyScheme G` is `1`-budget-balanced for every cost-sharing game `G` (by Shapley
efficiency on each subcoalition `T`). -/
theorem shapleyScheme_isBudgetBalanced (G : CostSharingGame A) :
    G.shapleyScheme.IsBudgetBalanced G 1 := by
  rw [CostSharingScheme.isBudgetBalanced_one_iff]
  intro T
  calc
    ∑ i ∈ T, G.shapleyScheme.share T i
      = ∑ x : {x // x ∈ T}, G.shapleyScheme.share T x.val := (Finset.sum_coe_sort T _).symm
    _ = ∑ x : {x // x ∈ T}, shapleyValue (G.restrict T) x :=
        Finset.sum_congr rfl fun x _ => G.shapleyScheme_eq_restrict x.property
    _ = (G.restrict T).cost Finset.univ := shapleyValue_isEfficient (G.restrict T)
    _ = G.cost T := by
        rw [restrict_cost]
        congr 1
        ext y
        simp

private theorem shapleyWeight_split {t s : ℕ} (hs : s ≤ t) :
    shapleyWeight (t + 2) s + shapleyWeight (t + 2) (s + 1) = shapleyWeight (t + 1) s := by
  have hsub₁ : t + 2 - 1 - s = (t - s) + 1 := by omega
  have hsub₂ : t + 2 - 1 - (s + 1) = t - s := by omega
  have hsub₃ : t + 1 - 1 - s = t - s := by omega
  simp only [shapleyWeight, hsub₁, hsub₂, hsub₃]
  have hf1 : ((t - s) + 1).factorial = ((t - s) + 1) * (t - s).factorial :=
    Nat.factorial_succ (t - s)
  have hf2 : (s + 1).factorial = (s + 1) * s.factorial := Nat.factorial_succ s
  have hf3 : (t + 2).factorial = (t + 2) * (t + 1).factorial := Nat.factorial_succ (t + 1)
  rw [hf1, hf2, hf3]
  push_cast
  have hne1 : ((t + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (t + 1)
  have hne2 : ((t : ℝ) + 2) ≠ 0 := by positivity
  rw [Nat.cast_sub hs]
  field_simp
  ring

/-- **Exercise 15.2** ([JainMahdian2007], p. 410): for any submodular cost-sharing game `G`, the
Shapley cost-sharing scheme `G.shapleyScheme` is **cross-monotone**. -/
theorem IsSubmodular.shapleyScheme_isCrossMonotone {G : CostSharingGame A}
    (hsub : G.IsSubmodular) : G.shapleyScheme.IsCrossMonotone := by
  refine CostSharingScheme.IsCrossMonotone.of_insert fun T j hjT i hiT => ?_
  have hji : j ≠ i := fun h => hjT (h ▸ hiT)
  set E := T.erase i
  have hjE : j ∉ E := fun h => hjT (Finset.erase_subset i T h)
  have hT_card : T.card = E.card + 1 := (Finset.card_erase_add_one hiT).symm
  have hinsT_card : (insert j T).card = E.card + 2 := by
    rw [Finset.card_insert_of_notMem hjT, hT_card]
  simp only [shapleyScheme, hiT, Finset.mem_insert_of_mem hiT, ↓reduceIte,
    Finset.erase_insert_of_ne hji, hinsT_card, hT_card]
  rw [Finset.sum_powerset_insert hjE, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun S hS => ?_
  have hSE : S ⊆ E := Finset.mem_powerset.1 hS
  have hjS : j ∉ S := fun hj => hjE (hSE hj)
  have hiS : i ∉ S := fun hi => (Finset.mem_erase.1 (hSE hi)).1 rfl
  rw [Finset.card_insert_of_notMem hjS]
  have hdim : G.cost (insert i (insert j S)) - G.cost (insert j S) ≤
      G.cost (insert i S) - G.cost S :=
    hsub.marginalGain_le i (Finset.subset_insert j S) (by simp [hji.symm, hiS])
  have hsplit := shapleyWeight_split (Finset.card_le_card hSE)
  have hw := mul_le_mul_of_nonneg_left hdim (shapleyWeight_nonneg (E.card + 2) (S.card + 1))
  rw [← hsplit, add_mul]
  linarith

/-- **Shapley (1953)** ([JainMahdian2007], Section 15.6.1, p. 403): for any submodular cost-sharing
game `G`, `shapleyValue G` lies in the **core** of `G` (immediate from Exercise 15.2 and
Proposition 15.14). -/
theorem IsSubmodular.shapleyValue_inCore [Fintype A] {G : CostSharingGame A}
    (hsub : G.IsSubmodular) : G.InCore (shapleyValue G) := by
  rw [← G.shapleyScheme_univ_eq_shapleyValue]
  exact G.shapleyScheme.inCore_univ G.shapleyScheme_isBudgetBalanced
    hsub.shapleyScheme_isCrossMonotone

end ShapleyScheme

end CostSharingGame

/-! ## The Nash bargaining solution (Definition 15.27 & Theorem 15.28) -/

/-- A 2-player **Nash bargaining problem** ([JainMahdian2007], Section 15.6.3, pp. 404–405; Nash
1950): a compact, convex feasible utility set `feasible : Set (ℝ × ℝ)` containing a disagreement
outcome `disagreement ∈ feasible` and at least one strictly individually rational outcome `x` with
`disagreement.1 < x.1` and `disagreement.2 < x.2`. -/
structure BargainingProblem where
  /-- Set of feasible utility pairs `(u₁, u₂)`. -/
  feasible : Set (ℝ × ℝ)
  /-- Disagreement outcome `(d₁, d₂)` if negotiations break down. -/
  disagreement : ℝ × ℝ
  /-- The disagreement outcome is feasible. -/
  disagreement_mem : disagreement ∈ feasible
  /-- The feasible set is convex (e.g. closed under lotteries). -/
  convex : Convex ℝ feasible
  /-- The feasible set is compact. -/
  isCompact : IsCompact feasible
  /-- Both players can strictly gain over disagreement. -/
  exists_strictlyIR : ∃ x ∈ feasible, disagreement.1 < x.1 ∧ disagreement.2 < x.2

namespace BargainingProblem

/-- Individually rational feasible subset `{x ∈ feasible | d₁ ≤ x₁ ∧ d₂ ≤ x₂}`. -/
def individuallyRational (B : BargainingProblem) : Set (ℝ × ℝ) :=
  B.feasible ∩ {x : ℝ × ℝ | B.disagreement.1 ≤ x.1 ∧ B.disagreement.2 ≤ x.2}

@[simp]
theorem mem_individuallyRational (B : BargainingProblem) {x : ℝ × ℝ} :
    x ∈ B.individuallyRational ↔
      x ∈ B.feasible ∧ B.disagreement.1 ≤ x.1 ∧ B.disagreement.2 ≤ x.2 := by
  rfl

/-- Nash product `(x₁ - d₁) * (x₂ - d₂)` ([JainMahdian2007], Theorem 15.28). -/
def nashProduct (B : BargainingProblem) (x : ℝ × ℝ) : ℝ :=
  (x.1 - B.disagreement.1) * (x.2 - B.disagreement.2)

@[simp]
theorem nashProduct_apply (B : BargainingProblem) (x : ℝ × ℝ) :
    B.nashProduct x = (x.1 - B.disagreement.1) * (x.2 - B.disagreement.2) := by
  rfl

theorem isCompact_individuallyRational (B : BargainingProblem) :
    IsCompact B.individuallyRational :=
  B.isCompact.inter_right ((isClosed_le continuous_const continuous_fst).inter
    (isClosed_le continuous_const continuous_snd))

theorem convex_individuallyRational (B : BargainingProblem) :
    Convex ℝ B.individuallyRational :=
  B.convex.inter ((convex_Ici B.disagreement.1).prod (convex_Ici B.disagreement.2))

theorem individuallyRational_nonempty (B : BargainingProblem) :
    B.individuallyRational.Nonempty :=
  ⟨B.disagreement, B.disagreement_mem, le_rfl, le_rfl⟩

/-- Apply an independent positive affine rescaling `(x₁, x₂) ↦ (a₁ x₁ + b₁, a₂ x₂ + b₂)` (`a₁, a₂
> 0`) to a bargaining problem ([JainMahdian2007], Section 15.6.3, pp. 404–405). -/
def mapAffine (B : BargainingProblem) (a₁ a₂ : ℝ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (b₁ b₂ : ℝ) : BargainingProblem where
  feasible := (fun x : ℝ × ℝ => (a₁ * x.1 + b₁, a₂ * x.2 + b₂)) '' B.feasible
  disagreement := (a₁ * B.disagreement.1 + b₁, a₂ * B.disagreement.2 + b₂)
  disagreement_mem := ⟨B.disagreement, B.disagreement_mem, rfl⟩
  convex := by
    let L : ℝ × ℝ →ᵃ[ℝ] ℝ × ℝ :=
      { toFun := fun x => (a₁ * x.1 + b₁, a₂ * x.2 + b₂)
        linear :=
          { toFun := fun x => (a₁ * x.1, a₂ * x.2)
            map_add' := fun x y => by ext <;> dsimp <;> ring
            map_smul' := fun r x => by ext <;> dsimp <;> ring }
        map_vadd' := fun p v => by
          ext <;> change _ = _ + _ <;> dsimp <;> ring }
    exact B.convex.affine_image L
  isCompact := B.isCompact.image <|
    ((continuous_const.mul continuous_fst).add continuous_const).prodMk
      ((continuous_const.mul continuous_snd).add continuous_const)
  exists_strictlyIR := by
    obtain ⟨x, hx, hx₁, hx₂⟩ := B.exists_strictlyIR
    exact ⟨(a₁ * x.1 + b₁, a₂ * x.2 + b₂), ⟨x, hx, rfl⟩,
      by linarith [mul_lt_mul_of_pos_left hx₁ ha₁],
      by linarith [mul_lt_mul_of_pos_left hx₂ ha₂]⟩

@[simp]
theorem mapAffine_feasible (B : BargainingProblem) (a₁ a₂ : ℝ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (b₁ b₂ : ℝ) :
    (B.mapAffine a₁ a₂ ha₁ ha₂ b₁ b₂).feasible =
      (fun x : ℝ × ℝ => (a₁ * x.1 + b₁, a₂ * x.2 + b₂)) '' B.feasible := by
  rfl

@[simp]
theorem mapAffine_disagreement (B : BargainingProblem) (a₁ a₂ : ℝ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (b₁ b₂ : ℝ) :
    (B.mapAffine a₁ a₂ ha₁ ha₂ b₁ b₂).disagreement =
      (a₁ * B.disagreement.1 + b₁, a₂ * B.disagreement.2 + b₂) := by
  rfl

/-- A bargaining problem is **symmetric** ([JainMahdian2007], Definition 15.27) if
`d₁ = d₂` and `(x₁, x₂) ∈ feasible ↔ (x₂, x₁) ∈ feasible`. -/
@[expose] def IsSymmetric (B : BargainingProblem) : Prop :=
  B.disagreement.1 = B.disagreement.2 ∧ ∀ x : ℝ × ℝ, x ∈ B.feasible ↔ x.swap ∈ B.feasible

end BargainingProblem

section NashBargaining

private theorem exists_nashMaximizer (B : BargainingProblem) :
    ∃ xStar ∈ B.individuallyRational,
      ∀ y ∈ B.individuallyRational, B.nashProduct y ≤ B.nashProduct xStar := by
  have hcont : ContinuousOn B.nashProduct B.individuallyRational :=
    ((continuous_fst.sub continuous_const).mul (continuous_snd.sub continuous_const)).continuousOn
  obtain ⟨xStar, hxStar, hmax⟩ :=
    B.isCompact_individuallyRational.exists_isMaxOn B.individuallyRational_nonempty hcont
  exact ⟨xStar, hxStar, fun y hy => isMaxOn_iff.1 hmax y hy⟩

/-- The **Nash bargaining solution** `nashBargainingSolution B` ([JainMahdian2007], Theorem 15.28;
Nash 1950): the unique point in `B.individuallyRational` maximizing `(x₁ - d₁)(x₂ - d₂)`. -/
noncomputable def nashBargainingSolution (B : BargainingProblem) : ℝ × ℝ :=
  (exists_nashMaximizer B).choose

theorem nashBargainingSolution_mem_individuallyRational (B : BargainingProblem) :
    nashBargainingSolution B ∈ B.individuallyRational :=
  (exists_nashMaximizer B).choose_spec.1

theorem nashBargainingSolution_mem (B : BargainingProblem) :
    nashBargainingSolution B ∈ B.feasible :=
  (nashBargainingSolution_mem_individuallyRational B).1

theorem le_nashProduct_nashBargainingSolution (B : BargainingProblem) {y : ℝ × ℝ}
    (hy : y ∈ B.individuallyRational) :
    B.nashProduct y ≤ B.nashProduct (nashBargainingSolution B) :=
  (exists_nashMaximizer B).choose_spec.2 y hy

/-- `nashBargainingSolution B` achieves the maximum of `B.nashProduct` over
`B.individuallyRational`. -/
theorem isGreatest_nashBargainingSolution (B : BargainingProblem) :
    IsGreatest (B.nashProduct '' B.individuallyRational)
      (B.nashProduct (nashBargainingSolution B)) :=
  ⟨⟨nashBargainingSolution B, nashBargainingSolution_mem_individuallyRational B, rfl⟩,
   by rintro _ ⟨y, hy, rfl⟩; exact le_nashProduct_nashBargainingSolution B hy⟩

theorem nashProduct_nashBargainingSolution_pos (B : BargainingProblem) :
    0 < B.nashProduct (nashBargainingSolution B) := by
  obtain ⟨x, hx, hx₁, hx₂⟩ := B.exists_strictlyIR
  have hxIR : x ∈ B.individuallyRational := ⟨hx, hx₁.le, hx₂.le⟩
  have hpos : 0 < B.nashProduct x := mul_pos (sub_pos.2 hx₁) (sub_pos.2 hx₂)
  exact hpos.trans_le (le_nashProduct_nashBargainingSolution B hxIR)

theorem disagreement_lt_nashBargainingSolution (B : BargainingProblem) :
    B.disagreement.1 < (nashBargainingSolution B).1 ∧
      B.disagreement.2 < (nashBargainingSolution B).2 := by
  obtain ⟨_, h₁, h₂⟩ := nashBargainingSolution_mem_individuallyRational B
  have hpos := nashProduct_nashBargainingSolution_pos B
  unfold BargainingProblem.nashProduct at hpos
  refine ⟨lt_of_le_of_ne h₁ fun heq => ?_, lt_of_le_of_ne h₂ fun heq => ?_⟩
  · rw [← heq, sub_self, zero_mul] at hpos; exact lt_irrefl 0 hpos
  · rw [← heq, sub_self, mul_zero] at hpos; exact lt_irrefl 0 hpos

/-- Strict concavity / AM-GM uniqueness: `nashBargainingSolution B` is the *unique* point in
`B.individuallyRational` attaining the maximum Nash product. -/
theorem nashBargainingSolution_unique_maximizer (B : BargainingProblem) {y : ℝ × ℝ}
    (hy : y ∈ B.individuallyRational)
    (hge : B.nashProduct (nashBargainingSolution B) ≤ B.nashProduct y) :
    y = nashBargainingSolution B := by
  set x := nashBargainingSolution B
  have hxIR := nashBargainingSolution_mem_individuallyRational B
  have hprod : (y.1 - B.disagreement.1) * (y.2 - B.disagreement.2) =
      (x.1 - B.disagreement.1) * (x.2 - B.disagreement.2) :=
    le_antisymm (le_nashProduct_nashBargainingSolution B hy) hge
  obtain ⟨hx₁, hx₂⟩ := disagreement_lt_nashBargainingSolution B
  set u₁ := x.1 - B.disagreement.1
  set u₂ := x.2 - B.disagreement.2
  set v₁ := y.1 - B.disagreement.1
  set v₂ := y.2 - B.disagreement.2
  have hu₁ : 0 < u₁ := sub_pos.2 hx₁
  have hu₂ : 0 < u₂ := sub_pos.2 hx₂
  let m : ℝ × ℝ := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hm_le : B.nashProduct m ≤ B.nashProduct x :=
    le_nashProduct_nashBargainingSolution B
      (B.convex_individuallyRational hxIR hy (by norm_num) (by norm_num) (by norm_num))
  have hm_prod : 4 * B.nashProduct m = (u₁ + v₁) * (u₂ + v₂) := by
    simp only [BargainingProblem.nashProduct, m, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, u₁, u₂, v₁, v₂]
    ring
  have hsum : u₁ * v₂ + v₁ * u₂ - 2 * (u₁ * u₂) ≤ 0 := by
    have : (u₁ + v₁) * (u₂ + v₂) - (u₁ * u₂ + v₁ * v₂) = u₁ * v₂ + v₁ * u₂ := by ring
    change B.nashProduct m ≤ u₁ * u₂ at hm_le
    linarith
  have hid : u₁ * (v₂ - u₂) ^ 2 =
      v₂ * (u₁ * v₂ + v₁ * u₂ - 2 * (u₁ * u₂)) + u₂ * (u₁ * u₂ - v₁ * v₂) := by ring
  have hsq_nonpos : u₁ * (v₂ - u₂) ^ 2 ≤ 0 := by
    rw [hid, hprod, sub_self, mul_zero, add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hy.2.2) hsum
  have hv₂_eq : v₂ = u₂ := sub_eq_zero.1 <| sq_eq_zero_iff.1 <|
    le_antisymm (nonpos_of_mul_nonpos_right hsq_nonpos hu₁) (sq_nonneg _)
  have hv₁_eq : v₁ = u₁ := mul_right_cancel₀ hu₂.ne' (hv₂_eq ▸ hprod)
  ext <;> dsimp only [u₁, u₂, v₁, v₂] at hv₁_eq hv₂_eq <;> linarith

/-- A **bargaining solution** selects a feasible outcome `φ B ∈ B.feasible` for every bargaining
problem `B` ([JainMahdian2007], Definition 15.27). -/
@[expose] def IsBargainingSolution (φ : BargainingProblem → ℝ × ℝ) : Prop :=
  ∀ B : BargainingProblem, φ B ∈ B.feasible

/-- **Strong Pareto Optimality**: no feasible outcome weakly improves both players and strictly
improves at least one. -/
@[expose] def IsParetoOptimal (φ : BargainingProblem → ℝ × ℝ) : Prop :=
  ∀ B : BargainingProblem,
    ¬ ∃ p ∈ B.feasible, (φ B).1 ≤ p.1 ∧ (φ B).2 ≤ p.2 ∧ p ≠ φ B

/-- **Weak Pareto Optimality** ([JainMahdian2007], Definition 15.27 verbatim: "there is no point
`p ∈ X` with `p > φ(X)`, coordinate-wise"): no feasible outcome strictly improves both players. -/
@[expose] def IsWeaklyParetoOptimal (φ : BargainingProblem → ℝ × ℝ) : Prop :=
  ∀ B : BargainingProblem,
    ¬ ∃ p ∈ B.feasible, (φ B).1 < p.1 ∧ (φ B).2 < p.2

theorem IsParetoOptimal.isWeaklyParetoOptimal {φ : BargainingProblem → ℝ × ℝ}
    (hpo : IsParetoOptimal φ) : IsWeaklyParetoOptimal φ :=
  fun B ⟨p, hp, h₁, h₂⟩ => hpo B ⟨p, hp, h₁.le, h₂.le, fun heq => h₁.ne' (congr_arg Prod.fst heq)⟩

/-- **Symmetry** ([JainMahdian2007], Definition 15.27): on a symmetric bargaining problem, both
players receive equal utility `(φ B).1 = (φ B).2`. -/
@[expose] def IsSymmetricBargaining (φ : BargainingProblem → ℝ × ℝ) : Prop :=
  ∀ B : BargainingProblem, B.IsSymmetric → (φ B).1 = (φ B).2

/-- **Positive Affine Scale Invariance** ([JainMahdian2007], Section 15.6.3, pp. 404–405, combining
translation to `d = (0, 0)` and Definition 15.27 Scale Independence): independently rescaling each
player's utility by `u_i ↦ a_i u_i + b_i` (`a_i > 0`) transforms the chosen outcome identically. -/
@[expose] def IsScaleInvariant (φ : BargainingProblem → ℝ × ℝ) : Prop :=
  ∀ (B : BargainingProblem) (a₁ a₂ : ℝ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (b₁ b₂ : ℝ),
    φ (B.mapAffine a₁ a₂ ha₁ ha₂ b₁ b₂) = (a₁ * (φ B).1 + b₁, a₂ * (φ B).2 + b₂)

/-- **Independence of Irrelevant Alternatives (IIA)** ([JainMahdian2007], Definition 15.27): if
`B₁` and `B₂` share the same disagreement point, `B₁.feasible ⊆ B₂.feasible`, and `φ B₂ ∈
B₁.feasible`, then `φ B₁ = φ B₂`. -/
@[expose] def SatisfiesIIA (φ : BargainingProblem → ℝ × ℝ) : Prop :=
  ∀ B₁ B₂ : BargainingProblem,
    B₁.disagreement = B₂.disagreement →
    B₁.feasible ⊆ B₂.feasible →
    φ B₂ ∈ B₁.feasible →
    φ B₁ = φ B₂

theorem nashBargainingSolution_isBargainingSolution :
    IsBargainingSolution nashBargainingSolution :=
  nashBargainingSolution_mem

theorem nashBargainingSolution_isParetoOptimal :
    IsParetoOptimal nashBargainingSolution := by
  rintro B ⟨p, hp, h₁, h₂, hne⟩
  obtain ⟨hd₁, hd₂⟩ := disagreement_lt_nashBargainingSolution B
  have hpIR : p ∈ B.individuallyRational := ⟨hp, (hd₁.le).trans h₁, (hd₂.le).trans h₂⟩
  have hge : B.nashProduct (nashBargainingSolution B) ≤ B.nashProduct p :=
    mul_le_mul (sub_le_sub_right h₁ _) (sub_le_sub_right h₂ _)
      (sub_nonneg.2 hd₂.le) (sub_nonneg.2 (hd₁.le.trans h₁))
  exact hne (nashBargainingSolution_unique_maximizer B hpIR hge)

theorem nashBargainingSolution_isSymmetric :
    IsSymmetricBargaining nashBargainingSolution := by
  intro B ⟨hd, hswap⟩
  set x := nashBargainingSolution B
  have hxIR := nashBargainingSolution_mem_individuallyRational B
  have hswapIR : x.swap ∈ B.individuallyRational :=
    ⟨(hswap x).1 hxIR.1, hd ▸ hxIR.2.2, hd.symm ▸ hxIR.2.1⟩
  have hprod_eq : B.nashProduct x ≤ B.nashProduct x.swap := by
    simp only [BargainingProblem.nashProduct, Prod.fst_swap, Prod.snd_swap, hd]
    exact (mul_comm _ _).le
  have heq := nashBargainingSolution_unique_maximizer B hswapIR hprod_eq
  exact (congr_arg Prod.fst heq).symm

theorem nashBargainingSolution_isScaleInvariant :
    IsScaleInvariant nashBargainingSolution := by
  intro B a₁ a₂ ha₁ ha₂ b₁ b₂
  set B' := B.mapAffine a₁ a₂ ha₁ ha₂ b₁ b₂
  set x := nashBargainingSolution B
  have hxIR := nashBargainingSolution_mem_individuallyRational B
  have hTxIR : (a₁ * x.1 + b₁, a₂ * x.2 + b₂) ∈ B'.individuallyRational :=
    ⟨⟨x, hxIR.1, rfl⟩,
      by simp only [B', BargainingProblem.mapAffine_disagreement]
         linarith [mul_le_mul_of_nonneg_left hxIR.2.1 ha₁.le],
      by simp only [B', BargainingProblem.mapAffine_disagreement]
         linarith [mul_le_mul_of_nonneg_left hxIR.2.2 ha₂.le]⟩
  refine (nashBargainingSolution_unique_maximizer B' hTxIR ?_).symm
  obtain ⟨⟨y, hy, hy_eq⟩, hy₁, hy₂⟩ := nashBargainingSolution_mem_individuallyRational B'
  rw [← hy_eq] at hy₁ hy₂ ⊢
  have hyIR : y ∈ B.individuallyRational :=
    ⟨hy, le_of_mul_le_mul_left (le_of_add_le_add_right hy₁) ha₁,
      le_of_mul_le_mul_left (le_of_add_le_add_right hy₂) ha₂⟩
  have hscale (z : ℝ × ℝ) :
      B'.nashProduct (a₁ * z.1 + b₁, a₂ * z.2 + b₂) = (a₁ * a₂) * B.nashProduct z := by
    simp only [BargainingProblem.nashProduct, B', BargainingProblem.mapAffine_disagreement]
    ring
  rw [hscale y, hscale x]
  exact mul_le_mul_of_nonneg_left
    (le_nashProduct_nashBargainingSolution B hyIR) (mul_pos ha₁ ha₂).le

theorem nashBargainingSolution_satisfiesIIA :
    SatisfiesIIA nashBargainingSolution := by
  intro B₁ B₂ hd hsub hmem
  have hx₂IR := nashBargainingSolution_mem_individuallyRational B₂
  have hx₁IR : nashBargainingSolution B₂ ∈ B₁.individuallyRational :=
    ⟨hmem, hd.symm ▸ hx₂IR.2.1, hd.symm ▸ hx₂IR.2.2⟩
  refine (nashBargainingSolution_unique_maximizer B₁ hx₁IR ?_).symm
  have hy₁IR := nashBargainingSolution_mem_individuallyRational B₁
  have hy₂IR : nashBargainingSolution B₁ ∈ B₂.individuallyRational :=
    ⟨hsub hy₁IR.1, hd ▸ hy₁IR.2.1, hd ▸ hy₁IR.2.2⟩
  have hle := le_nashProduct_nashBargainingSolution B₂ hy₂IR
  simpa only [BargainingProblem.nashProduct, hd] using hle

/-- Supporting-hyperplane tangent inequality at normalized `(1, 1)`: if `(1, 1)` maximizes `y₁ y₂`
on `{y ∈ X | y₁, y₂ ≥ 0}` for a convex set `X`, then `y₁ + y₂ ≤ 2` for *every* `y ∈ X`. -/
private theorem sum_le_two_of_unit_nashMax {B : BargainingProblem} (hd : B.disagreement = (0, 0))
    (hx : nashBargainingSolution B = (1, 1)) {y : ℝ × ℝ} (hy : y ∈ B.feasible) :
    y.1 + y.2 ≤ 2 := by
  by_contra hgt
  set a : ℝ := y.1 - 1
  set b : ℝ := y.2 - 1
  have hab : 0 < a + b := by dsimp only [a, b]; linarith
  set D₁ : ℝ := |a| + |b| + 1
  set D₂ : ℝ := |a * b| + 1
  have hD₁ : 1 ≤ D₁ := by dsimp only [D₁]; linarith [abs_nonneg a, abs_nonneg b]
  have hD₂ : 0 < D₂ := by positivity
  let t : ℝ := min (1 / D₁) ((a + b) / (2 * D₂))
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  have htD₁ : t * D₁ ≤ 1 := (le_div_iff₀ (by positivity)).1 (min_le_left _ _)
  have ht_le1 : t ≤ 1 := by linarith [mul_le_mul_of_nonneg_left hD₁ ht_pos.le]
  have htD₂ : t * (2 * D₂) ≤ a + b := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  let z : ℝ × ℝ := (1 - t) • ((1 : ℝ), (1 : ℝ)) + t • y
  have hz_eq : z = (1 + t * a, 1 + t * b) := by
    ext <;> simp only [z, a, b, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;> ring
  have hcoord (r : ℝ) (hr : |r| ≤ D₁) : 0 ≤ 1 + t * r := by
    have h1 := mul_le_mul_of_nonneg_left (neg_abs_le r) ht_pos.le
    have h2 := mul_le_mul_of_nonneg_left hr ht_pos.le
    linarith
  have hzIR : z ∈ B.individuallyRational :=
    ⟨B.convex (hx ▸ nashBargainingSolution_mem B) hy (by linarith) ht_pos.le (by ring),
      hd ▸ hz_eq ▸ hcoord a (by dsimp only [D₁]; linarith [abs_nonneg b]),
      hd ▸ hz_eq ▸ hcoord b (by dsimp only [D₁]; linarith [abs_nonneg a])⟩
  have hle_max : B.nashProduct z ≤ 1 := by
    simpa [hx, BargainingProblem.nashProduct, hd] using le_nashProduct_nashBargainingSolution B hzIR
  have hlin : 0 < a + b + t * (a * b) := by
    have h1 := mul_le_mul_of_nonneg_left (neg_abs_le (a * b)) ht_pos.le
    have h2 := mul_le_mul_of_nonneg_left (by dsimp only [D₂]; linarith : |a * b| ≤ D₂) ht_pos.le
    linarith
  have hz_prod : B.nashProduct z = 1 + t * (a + b + t * (a * b)) := by
    rw [BargainingProblem.nashProduct, hz_eq, hd]; ring
  linarith [mul_pos ht_pos hlin]

/-- **Theorem 15.28 (Nash's bargaining uniqueness theorem)** (Nash 1950; [JainMahdian2007],
Definition 15.27 & Theorem 15.28, pp. 404–405): any bargaining solution satisfying Weak Pareto
Optimality, Symmetry, Positive Affine Scale Invariance, and Independence of Irrelevant Alternatives
equals `nashBargainingSolution`. -/
theorem eq_nashBargainingSolution_of_axioms {φ : BargainingProblem → ℝ × ℝ}
    (hsol : IsBargainingSolution φ)
    (hwpo : IsWeaklyParetoOptimal φ)
    (hsym : IsSymmetricBargaining φ)
    (hscale : IsScaleInvariant φ)
    (hiia : SatisfiesIIA φ) :
    φ = nashBargainingSolution := by
  funext B
  set d := B.disagreement
  set x := nashBargainingSolution B
  obtain ⟨hd₁, hd₂⟩ := disagreement_lt_nashBargainingSolution B
  set u₁ : ℝ := x.1 - d.1
  set u₂ : ℝ := x.2 - d.2
  have hu₁ : 0 < u₁ := sub_pos.2 hd₁
  have hu₂ : 0 < u₂ := sub_pos.2 hd₂
  have ha₁ : 0 < u₁⁻¹ := inv_pos.2 hu₁
  have ha₂ : 0 < u₂⁻¹ := inv_pos.2 hu₂
  set B' := B.mapAffine u₁⁻¹ u₂⁻¹ ha₁ ha₂ (-(u₁⁻¹ * d.1)) (-(u₂⁻¹ * d.2))
  have hd' : B'.disagreement = (0, 0) := by
    ext <;> simp only [B', BargainingProblem.mapAffine_disagreement] <;> ring
  have hx' : nashBargainingSolution B' = (1, 1) := by
    rw [nashBargainingSolution_isScaleInvariant]
    ext
    · change u₁⁻¹ * x.1 + -(u₁⁻¹ * d.1) = 1
      rw [← sub_eq_add_neg, ← mul_sub]
      exact inv_mul_cancel₀ hu₁.ne'
    · change u₂⁻¹ * x.2 + -(u₂⁻¹ * d.2) = 1
      rw [← sub_eq_add_neg, ← mul_sub]
      exact inv_mul_cancel₀ hu₂.ne'
  obtain ⟨y₀, _, hy₀_max⟩ := B'.isCompact.exists_isMaxOn ⟨B'.disagreement, B'.disagreement_mem⟩
    ((continuous_fst.neg.max continuous_snd.neg).continuousOn :
      ContinuousOn (fun y : ℝ × ℝ => max (-y.1) (-y.2)) B'.feasible)
  let R : ℝ := max 1 (max (-y₀.1) (-y₀.2))
  have hR_one : 1 ≤ R := le_max_left _ _
  let H : Set (ℝ × ℝ) := {y : ℝ × ℝ | -R ≤ y.1 ∧ -R ≤ y.2 ∧ y.1 + y.2 ≤ 2}
  have h1_mem_H : ((1 : ℝ), (1 : ℝ)) ∈ H := ⟨by linarith, by linarith, by norm_num⟩
  have hsub_H : B'.feasible ⊆ H := fun y hy => by
    have hmax : max (-y.1) (-y.2) ≤ R := (isMaxOn_iff.1 hy₀_max y hy).trans (le_max_right 1 _)
    exact ⟨by linarith [le_max_left (-y.1) (-y.2)], by linarith [le_max_right (-y.1) (-y.2)],
      sum_le_two_of_unit_nashMax hd' hx' hy⟩
  have hH_convex : Convex ℝ H := fun p hp q hq u v hu hv huv => by
    simp only [H, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hp hq ⊢
    have hR : u * (-R) + v * (-R) = -R := by linear_combination -R * huv
    have h2 : u * 2 + v * 2 = 2 := by linear_combination 2 * huv
    exact ⟨by linarith [mul_le_mul_of_nonneg_left hp.1 hu, mul_le_mul_of_nonneg_left hq.1 hv],
      by linarith [mul_le_mul_of_nonneg_left hp.2.1 hu, mul_le_mul_of_nonneg_left hq.2.1 hv],
      by linarith [mul_le_mul_of_nonneg_left hp.2.2 hu, mul_le_mul_of_nonneg_left hq.2.2 hv]⟩
  have hH_compact : IsCompact H := by
    have hH_eq : H = (Set.Icc (-R) (2 + R) ×ˢ Set.Icc (-R) (2 + R)) ∩
        {y : ℝ × ℝ | y.1 + y.2 ≤ 2} := by
      ext y
      simp only [H, Set.mem_inter_iff, Set.mem_prod, Set.mem_Icc, Set.mem_ofPred_eq]
      exact ⟨fun ⟨h₁, h₂, hs⟩ => ⟨⟨⟨h₁, by linarith⟩, ⟨h₂, by linarith⟩⟩, hs⟩,
        fun ⟨⟨⟨h₁, _⟩, ⟨h₂, _⟩⟩, hs⟩ => ⟨h₁, h₂, hs⟩⟩
    rw [hH_eq]
    exact (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const)
  let B'' : BargainingProblem :=
    ⟨H, (0, 0), ⟨by linarith, by linarith, by norm_num⟩, hH_convex, hH_compact,
      ⟨(1, 1), h1_mem_H, by norm_num, by norm_num⟩⟩
  have hB''_sym : B''.IsSymmetric := ⟨rfl, fun y => by
    simp only [B'', H, Set.mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap]
    exact ⟨fun ⟨h₁, h₂, hs⟩ => ⟨h₂, h₁, by linarith⟩, fun ⟨h₂, h₁, hs⟩ => ⟨h₁, h₂, by linarith⟩⟩⟩
  have hφB'' : φ B'' = (1, 1) := by
    have hmem : -R ≤ (φ B'').1 ∧ -R ≤ (φ B'').2 ∧ (φ B'').1 + (φ B'').2 ≤ 2 := hsol B''
    have hsym_eq : (φ B'').1 = (φ B'').2 := hsym B'' hB''_sym
    have h1 : (φ B'').1 = 1 := le_antisymm (by linarith [hmem.2.2])
      (not_lt.1 fun hlt => hwpo B'' ⟨(1, 1), h1_mem_H, hlt, hsym_eq ▸ hlt⟩)
    exact Prod.ext h1 (hsym_eq.symm.trans h1)
  have hφB_scale : (u₁⁻¹ * (φ B).1 + -(u₁⁻¹ * d.1), u₂⁻¹ * (φ B).2 + -(u₂⁻¹ * d.2)) = (1, 1) :=
    (hscale B u₁⁻¹ u₂⁻¹ ha₁ ha₂ _ _).symm.trans <|
      (hiia B' B'' hd' hsub_H (hφB''.symm ▸ hx' ▸ nashBargainingSolution_mem B')).trans hφB''
  have h₁ := (inv_mul_eq_one₀ hu₁.ne').1 (by
    rw [mul_sub, sub_eq_add_neg]; exact congr_arg Prod.fst hφB_scale)
  have h₂ := (inv_mul_eq_one₀ hu₂.ne').1 (by
    rw [mul_sub, sub_eq_add_neg]; exact congr_arg Prod.snd hφB_scale)
  dsimp only [u₁, u₂] at h₁ h₂
  ext <;> linarith

/-- **Theorem 15.28 (Nash's bargaining theorem, existence and uniqueness)** ([JainMahdian2007],
Definition 15.27 & Theorem 15.28, pp. 404–405): `nashBargainingSolution` is the unique bargaining
solution satisfying Weak Pareto Optimality, Symmetry, Positive Affine Scale Invariance, and
Independence of Irrelevant Alternatives (and likewise under Strong Pareto Optimality). -/
theorem existsUnique_nashBargainingSolution :
    ∃! φ : BargainingProblem → ℝ × ℝ,
      IsBargainingSolution φ ∧ IsWeaklyParetoOptimal φ ∧ IsSymmetricBargaining φ ∧
        IsScaleInvariant φ ∧ SatisfiesIIA φ :=
  ⟨nashBargainingSolution,
    ⟨nashBargainingSolution_isBargainingSolution,
      nashBargainingSolution_isParetoOptimal.isWeaklyParetoOptimal,
      nashBargainingSolution_isSymmetric,
      nashBargainingSolution_isScaleInvariant,
      nashBargainingSolution_satisfiesIIA⟩,
    fun _ ⟨hsol, hwpo, hsym, hscale, hiia⟩ =>
      eq_nashBargainingSolution_of_axioms hsol hwpo hsym hscale hiia⟩

theorem existsUnique_nashBargainingSolution_paretoOptimal :
    ∃! φ : BargainingProblem → ℝ × ℝ,
      IsBargainingSolution φ ∧ IsParetoOptimal φ ∧ IsSymmetricBargaining φ ∧
        IsScaleInvariant φ ∧ SatisfiesIIA φ :=
  ⟨nashBargainingSolution,
    ⟨nashBargainingSolution_isBargainingSolution,
      nashBargainingSolution_isParetoOptimal,
      nashBargainingSolution_isSymmetric,
      nashBargainingSolution_isScaleInvariant,
      nashBargainingSolution_satisfiesIIA⟩,
    fun _ ⟨hsol, hpo, hsym, hscale, hiia⟩ =>
      eq_nashBargainingSolution_of_axioms hsol hpo.isWeaklyParetoOptimal hsym hscale hiia⟩

end NashBargaining

end Cslib.GameTheory
