/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Mobius
public import CslibFrontier.GameTheory.Cooperative.MoulinCostSharing
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Positivity

/-!
# The Shapley value

This module formalizes the axiomatic characterization and submodular core properties of the
**Shapley value** ([TardosVazirani2007], Example 1.14; [JainMahdian2007], Sections 15.6.1–15.6.2
and Exercise 15.2; Shapley 1953):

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

For the two-player **Nash bargaining solution** ([JainMahdian2007], Section 15.6.3, Definition
15.27 and Theorem 15.28; Nash 1950), see `CslibFrontier.GameTheory.Cooperative.NashBargaining`.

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
  rw [shapleyWeight_eq]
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
  have hΦ_inj : Function.Injective Φ := fun ⟨_, _⟩ ⟨_, _⟩ h => Prod.ext
    (Equiv.ext fun k =>
      by simpa [Φ] using congrArg (fun σ => eVal.symm (σ (eIdx (some (.inl k))))) h)
    (Equiv.ext fun k =>
      by simpa [Φ] using congrArg (fun σ => eVal.symm (σ (eIdx (some (.inr k))))) h)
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
      rcases z with _ | (_ | _)
      · exact (σ.apply_symm_apply i).symm.trans (congrArg σ hpos)
      all_goals rfl
    · rintro ⟨⟨eL, eG⟩, rfl⟩
      have h1 : eVal.symm i = none := eVal.symm_apply_eq.mpr rfl
      have hσi : (Φ (eL, eG)).symm i = iPos := by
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
      (h3 : insert i ({j, k} : Finset (Fin 3)) = Finset.univ)
      (hd1 : ∅ ∉ ({ {j}, {k}, {j, k} } : Finset (Finset (Fin 3))))
      (hd2 : {j} ∉ ({ {k}, {j, k} } : Finset (Finset (Fin 3))))
      (hd3 : {k} ∉ ({{j, k}} : Finset (Finset (Fin 3)))) :
      shapleyValue G i = 1 / 3 * (G.cost {i} + G.cost Finset.univ - G.cost {j, k}) +
        1 / 6 * (G.cost {i, j} - G.cost {j} + G.cost {i, k} - G.cost {k}) := by
    rw [shapleyValue, Fintype.card_fin, hpow, Finset.sum_insert hd1, Finset.sum_insert hd2,
      Finset.sum_insert hd3, Finset.sum_singleton, Finset.insert_empty, h3]
    norm_num [shapleyWeight, Finset.card_pair hjk, Nat.factorial, G.cost_empty]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [heval 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h0, h1, h2, h01, h12, h02, huniv]
    norm_num
  · rw [heval 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      Finset.pair_comm (1 : Fin 3) 0, h0, h1, h2, h01, h12, h02, huniv]
    norm_num
  · rw [heval 2 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      Finset.pair_comm (2 : Fin 3) 0, Finset.pair_comm (2 : Fin 3) 1, h0, h1, h2, h01, h12, h02,
      huniv]
    norm_num

/-- **Example 15.24** ([JainMahdian2007], p. 403): the Shapley value `(23 / 6, 11 / 6, 7 / 3)` of
`example15_2` does *not* lie in the core (`φ_b + φ_c = 25 / 6 > 4 = c({b, c})`), even though
`example15_2` has a nonempty core (`example15_2_inCore_four_two_two`). -/
theorem example15_24_not_inCore :
    ¬ FacilityLocationInstance.example15_2.toCostSharingGame.InCore
        (shapleyValue FacilityLocationInstance.example15_2.toCostSharingGame) := by
  rintro ⟨_, hfeas⟩
  obtain ⟨_, hb, hc⟩ := example15_24_shapleyValue
  obtain ⟨_, _, _, _, h12, _, _⟩ := FacilityLocationInstance.example15_2_cost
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
      Finset.sum_range_sub (fun m => G.cost (pref m))]
    dsimp only [pref]
    rw [Finset.filter_true_of_mem fun j _ => (σ.symm j).isLt,
      Finset.filter_false_of_mem fun _ _ => Nat.not_lt_zero _, G.cost_empty, sub_zero]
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
    ext x
    simp [Finset.mem_map_equiv]
  have hins_symm : (insert (π i) (S.map π.toEmbedding)).map π.symm.toEmbedding = insert i S := by
    rw [Finset.map_insert, hmap_symm]
    simp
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
      obtain rfl | hjk := eq_or_ne j k
      · rfl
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
  simp only [shapleyWeight, show t + 2 - 1 - s = (t - s) + 1 by omega,
    show t + 2 - 1 - (s + 1) = t - s by omega, show t + 1 - 1 - s = t - s by omega,
    Nat.factorial_succ (t - s), Nat.factorial_succ s, Nat.factorial_succ (t + 1)]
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

end Cslib.GameTheory
