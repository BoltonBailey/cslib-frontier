/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.GameTheory.Mechanism.CombinatorialAuction.BundlePriceAuction
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Combinatorial auctions: checks for personalized and anonymous bundle-price auctions

Nonvacuous client tests and boundary witnesses for
`CslibFrontier.GameTheory.Mechanism.CombinatorialAuction.BundlePriceAuction`:

* **Example 11.14 (`noEquilibriumVal`) contrast:** admits neither a Walrasian item-price
  equilibrium nor an *anonymous* bundle-price competitive equilibrium, yet admits a *personalized*
  competitive equilibrium (`exists_isCompetitiveEquilibrium`) and
  `iBundle noEquilibriumVal (1 / 10)` converges to the exact optimal welfare `3`;
* **Walrasian-to-competitive bridge:** `demandReductionVal_truthful_equilibrium` embeds as an
  anonymous additive competitive bundle-price equilibrium;
* **Theorem 11.36 price-bound witness (p. 294 precision note):** on a 2-bidder, 1-item market with
  value `1` and increment `ε = 3 / 4`, two valid `iBundleUpdate` steps preserve `IBundleInvariant`
  while raising a losing bidder's price to `3 / 2 > 1 = v_i({*})`, confirming the tight bound
  `max 0 (v i S - v i ∅) + ε`;
* **Exercise 11.7 positive superadditive instance:** 2-bidder, 2-item additive (hence superadditive)
  market checking the Hint (`val_le_of_isSuperadditive_of_welfare_max`), exact anonymous competitive
  equilibrium existence (`exists_anon_isCompetitiveEquilibrium_of_isSuperadditive`), `anonIBundle`
  convergence to exact optimal welfare `11` at `ε = 1 / 10`, and
  `exists_eps_anonIBundle_optimal_of_isSuperadditive`;
* **Exercise 11.7 negative non-superadditive witness:** 3-bidder, 2-item instance where the Hint
  inequality fails (`8 < 10`) and no anonymous competitive equilibrium exists;
* **Boundary cases:** negative empty-bundle valuation `v i ∅ = -5` still supported by `iBundle`,
  immediate termination via `iBundle_eq_empty_of_demand_empty`, and empty bidder/item sets.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GameTheory.BundlePriceAuction

open Finset Cslib.GameTheory.CombinatorialAuction

/-! ### 1. Example 11.14: no anonymous competitive equilibrium, yet `iBundle` succeeds -/

private def bobFullAlloc : Allocation Bool Bool where
  bundle i := if i then Finset.univ else ∅
  disjoint i₁ i₂ hne := by
    cases i₁ <;> cases i₂ <;> first | exact absurd rfl hne | exact by decide

private theorem welfare_noEquilibriumVal_bobFull :
    welfare noEquilibriumVal bobFullAlloc = 3 := by
  simp [welfare, bobFullAlloc, noEquilibriumVal]

/-- Example 11.14 (`noEquilibriumVal`) has **no** anonymous bundle-price competitive equilibrium,
even though personalized bundle prices support `bobFullAlloc` at optimal welfare `3`. -/
example :
    ¬ ∃ (p : Finset Bool → ℝ) (a : Allocation Bool Bool),
      IsCompetitiveEquilibrium noEquilibriumVal (fun _ => p) a := by
  rintro ⟨p, a, heq⟩
  -- By Proposition 11.34, `a` achieves optimal welfare `≥ 3`, forcing `a.bundle true = univ` and
  -- `a.bundle false = ∅`.
  have hopt : 3 ≤ welfare noEquilibriumVal a := by
    simpa [welfare_noEquilibriumVal_bobFull] using heq.welfare_le bobFullAlloc
  have hbob : a.bundle true = Finset.univ := by
    by_contra hne
    have hle : welfare noEquilibriumVal a ≤ 2 := by
      unfold welfare
      rw [Fintype.sum_bool]
      simp only [noEquilibriumVal, hne, ↓reduceIte, Bool.false_eq_true]
      split_ifs <;> norm_num
    linarith
  have halice : a.bundle false = ∅ := by
    simpa only [Function.onFun, hbob, Finset.disjoint_iff_inter_eq_empty, Finset.inter_univ] using
      a.disjoint (by decide : false ≠ true)
  -- Alice demands `∅`, so `p {false} ≥ 2 + p ∅` and `p {true} ≥ 2 + p ∅`.
  have ha_f := heq.demand false {false}
  have ha_t := heq.demand false {true}
  rw [halice] at ha_f ha_t
  have hvA0 : noEquilibriumVal false ∅ = 0 := noEquilibriumVal_empty false
  have hvAf : noEquilibriumVal false {false} = 2 := by simp [noEquilibriumVal]
  have hvAt : noEquilibriumVal false {true} = 2 := by simp [noEquilibriumVal]
  rw [hvA0, hvAf] at ha_f
  rw [hvA0, hvAt] at ha_t
  -- Bob demands `univ`, so `3 - p univ ≥ -p ∅`, i.e., `p univ ≤ 3 + p ∅`.
  have hb_0 := heq.demand true ∅
  rw [hbob] at hb_0
  have hvB0 : noEquilibriumVal true ∅ = 0 := noEquilibriumVal_empty true
  have hvBu : noEquilibriumVal true Finset.univ = 3 := by simp [noEquilibriumVal]
  rw [hvB0, hvBu] at hb_0
  -- Seller revenue maximization comparing `a` with `({false}, {true})` gives
  -- `p {false} + p {true} ≤ p ∅ + p univ`, contradicting `4 + 2 p ∅ ≤ 3 + 2 p ∅`.
  let splitAlloc : Allocation Bool Bool :=
    ⟨fun i => if i then {true} else {false}, fun i₁ i₂ hne => by
      cases i₁ <;> cases i₂ <;> first | exact absurd rfl hne | exact by decide⟩
  have hrev := heq.revenue_max splitAlloc
  rw [Fintype.sum_bool, Fintype.sum_bool, halice, hbob] at hrev
  simp only [splitAlloc, ↓reduceIte, Bool.false_eq_true] at hrev
  linarith

/-- On Example 11.14, personalized prices `p = noEquilibriumVal` form an exact competitive
equilibrium with `bobFullAlloc`, and `iBundle noEquilibriumVal (1 / 10)` reaches optimal welfare
`3`. -/
example :
    IsCompetitiveEquilibrium noEquilibriumVal noEquilibriumVal bobFullAlloc ∧
    IsEpsCompetitiveEquilibrium noEquilibriumVal (iBundle noEquilibriumVal (1 / 10)).price
      (1 / 10) (iBundle noEquilibriumVal (1 / 10)).alloc ∧
    welfare noEquilibriumVal (iBundle noEquilibriumVal (1 / 10)).alloc = 3 := by
  have hopt : ∀ b : Allocation Bool Bool,
      welfare noEquilibriumVal b ≤ welfare noEquilibriumVal bobFullAlloc := fun b => by
    rw [welfare_noEquilibriumVal_bobFull]
    exact welfare_noEquilibriumVal_le b
  have hce := isCompetitiveEquilibrium_self_of_welfare_le hopt
  have hε : (0 : ℝ) < 1 / 10 := by norm_num
  have hib := (iBundle_isEpsCompetitiveEquilibrium noEquilibriumVal hε).1
  have hw_ge := iBundle_welfare_le noEquilibriumVal hε bobFullAlloc
  rw [welfare_noEquilibriumVal_bobFull, Fintype.card_bool] at hw_ge
  have hw_le := welfare_noEquilibriumVal_le (iBundle noEquilibriumVal (1 / 10)).alloc
  have hbob_eq : (iBundle noEquilibriumVal (1 / 10)).alloc.bundle true = Finset.univ := by
    by_contra hne
    have hle2 : welfare noEquilibriumVal (iBundle noEquilibriumVal (1 / 10)).alloc ≤ 2 := by
      unfold welfare
      rw [Fintype.sum_bool]
      simp only [noEquilibriumVal, hne, ↓reduceIte, Bool.false_eq_true]
      split_ifs <;> norm_num
    norm_num at hw_ge
    linarith
  have halice_eq : (iBundle noEquilibriumVal (1 / 10)).alloc.bundle false = ∅ := by
    simpa only [Function.onFun, hbob_eq, Finset.disjoint_iff_inter_eq_empty, Finset.inter_univ]
      using (iBundle noEquilibriumVal (1 / 10)).alloc.disjoint (by decide : false ≠ true)
  have hw3 : welfare noEquilibriumVal (iBundle noEquilibriumVal (1 / 10)).alloc = 3 := by
    unfold welfare
    rw [Fintype.sum_bool, hbob_eq, halice_eq]
    simp [noEquilibriumVal]
  exact ⟨hce, hib, hw3⟩

/-! ### 2. Walrasian-to-competitive equilibrium bridge -/

/-- `demandReductionVal_truthful_equilibrium` embeds as an anonymous additive competitive
equilibrium. -/
example :
    IsCompetitiveEquilibrium demandReductionVal
      (fun _ S => ∑ _j ∈ S, (4 : ℝ))
      ⟨fun i => if i then Finset.univ else ∅, fun i₁ i₂ hne => by
        cases i₁ <;> cases i₂ <;> first | exact absurd rfl hne | exact by decide⟩ :=
  demandReductionVal_truthful_equilibrium.isCompetitiveEquilibrium

/-! ### 3. Theorem 11.36 precision boundary: price exceeds value by up to `ε` -/

/-- Two bidders (`Bool`) competing for one item (`Unit`), each valuing `{()}` at `1` (`∅` at `0`).
With `ε = 3 / 4`, after two valid `iBundleUpdate` steps the losing bidder's price reaches `3 / 2`,
strictly exceeding `v = 1` while staying inside `IBundleInvariant` (`3 / 2 ≤ 1 + 3 / 4`). -/
example :
    let v : Bool → Finset Unit → ℝ := fun _ S => if S.Nonempty then 1 else 0
    let p₀ : Bool → Finset Unit → ℝ := fun _ _ => 0
    let a₀ : Allocation Bool Unit :=
      ⟨fun _ => ∅, fun _ _ _ => Finset.disjoint_empty_left _⟩
    let D₀ : Bool → Finset Unit := fun _ => {()}
    let p₁ := iBundleUpdate p₀ (3 / 4) a₀ D₀
    let a₁ : Allocation Bool Unit :=
      ⟨fun i => if i then {()} else ∅, fun i₁ i₂ hne => by
        cases i₁ <;> cases i₂ <;> first | exact absurd rfl hne | exact by decide⟩
    let p₂ := iBundleUpdate p₁ (3 / 4) a₁ D₀
    IBundleInvariant v (3 / 4) p₂ ∧
      v false {()} < p₂ false {()} ∧
      p₂ false {()} = 3 / 2 := by
  intro v p₀ a₀ D₀ p₁ a₁ p₂
  have hε : (0 : ℝ) < 3 / 4 := by norm_num
  have hinv0 : IBundleInvariant v (3 / 4) p₀ := iBundleInvariant_zero v hε.le
  have hD0 : ∀ i, a₀.bundle i = ∅ → IsBundleDemand (v i) (p₀ i) (D₀ i) := fun i _ T => by
    dsimp only [v, p₀, D₀]
    simp only [Finset.singleton_nonempty, ↓reduceIte]
    split_ifs <;> norm_num
  have hinv1 : IBundleInvariant v (3 / 4) p₁ :=
    (hinv0.update hε hD0 ⟨false, rfl, by decide⟩).1
  have hp1_f : p₁ false {()} = 3 / 4 := by
    simp [p₁, iBundleUpdate, p₀, a₀, D₀]
  have hp1_f0 : p₁ false ∅ = 0 := hinv1.price_empty false
  have hD1 : ∀ i, a₁.bundle i = ∅ → IsBundleDemand (v i) (p₁ i) (D₀ i) := fun i hi T => by
    have hif : i = false := by
      cases i
      · rfl
      · simp [a₁] at hi
    subst hif
    have hT : T = ∅ ∨ T = {()} := by
      by_cases hmem : () ∈ T
      · right; ext x; cases x; simp [hmem]
      · left; ext x; cases x; simp [hmem]
    rcases hT with rfl | rfl
    · simp only [D₀, v, Finset.not_nonempty_empty, ↓reduceIte, Finset.singleton_nonempty,
        hp1_f, hp1_f0]
      norm_num
    · exact le_rfl
  have hinv2 : IBundleInvariant v (3 / 4) p₂ :=
    (hinv1.update hε hD1 ⟨false, rfl, by decide⟩).1
  have hp2_f : p₂ false {()} = 3 / 2 := by
    have hcond : a₁.bundle false = ∅ ∧ D₀ false ≠ ∅ ∧ ({()} : Finset Unit) = D₀ false :=
      ⟨rfl, by decide, rfl⟩
    have hstep : p₂ false {()} = p₁ false {()} + 3 / 4 := by
      dsimp only [p₂, iBundleUpdate]; split_ifs; rfl
    rw [hstep, hp1_f]
    norm_num
  refine ⟨hinv2, ?_, hp2_f⟩
  rw [hp2_f]
  simp only [v, Finset.singleton_nonempty, ↓reduceIte]
  norm_num

/-! ### 4. Exercise 11.7 positive superadditive instance -/

/-- Additive (hence superadditive) 2-bidder, 2-item profile: Alice values `{false}` at `5`,
`{true}` at `5`, and `{false, true}` at `10`; Bob values `{false}` at `6` and `{true}` at `0`. -/
private def superAddVal (i : Bool) : Finset Bool → ℝ :=
  if i then additiveValuation (fun j => if j then 0 else 6)
  else additiveValuation (fun _ => 5)

private theorem superAddVal_empty (i : Bool) : superAddVal i ∅ = 0 := by
  cases i <;> simp [superAddVal]

private theorem superAddVal_isSuperadditive (i : Bool) : IsSuperadditive (superAddVal i) := by
  intro S T hdisj
  cases i <;>
    simp only [superAddVal, Bool.false_eq_true, ↓reduceIte,
      Cslib.Algorithms.Lean.Submodular.modularSum, Finset.sum_union hdisj, le_refl]

private def superAddOpt : Allocation Bool Bool where
  bundle i := if i then {false} else {true}
  disjoint i₁ i₂ hne := by
    cases i₁ <;> cases i₂ <;> first | exact absurd rfl hne | exact by decide

private theorem welfare_superAddOpt : welfare superAddVal superAddOpt = 11 := by
  simp only [welfare, Fintype.sum_bool, superAddOpt, superAddVal,
    Cslib.Algorithms.Lean.Submodular.modularSum, ↓reduceIte, Bool.false_eq_true,
    Finset.sum_singleton]
  norm_num

private theorem welfare_superAddVal_le (b : Allocation Bool Bool) :
    welfare superAddVal b ≤ 11 := by
  have hsub : b.bundle false ∪ b.bundle true ⊆ Finset.univ := Finset.subset_univ _
  have hval_b : ∀ i : Bool, superAddVal i (b.bundle i) =
      ∑ j ∈ b.bundle i, (if i then (if j then (0 : ℝ) else 6) else 5) := fun i => by
    cases i <;> rfl
  have hbound : ∀ i : Bool,
      superAddVal i (b.bundle i) ≤ ∑ j ∈ b.bundle i, (if j then (5 : ℝ) else 6) := fun i => by
    rw [hval_b i]
    refine Finset.sum_le_sum fun j _ => ?_
    cases i <;> cases j <;> norm_num
  have hdisj : Disjoint (b.bundle false) (b.bundle true) := b.disjoint (by decide : false ≠ true)
  have hsum : welfare superAddVal b ≤
      ∑ j ∈ b.bundle false ∪ b.bundle true, (if j then (5 : ℝ) else 6) := by
    unfold welfare
    rw [Fintype.sum_bool, Finset.sum_union hdisj]
    linarith [hbound false, hbound true]
  have hall : ∑ j ∈ b.bundle false ∪ b.bundle true, (if j then (5 : ℝ) else 6) ≤
      ∑ j : Bool, (if j then (5 : ℝ) else 6) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => by cases j <;> norm_num
  have h11 : ∑ j : Bool, (if j then (5 : ℝ) else 6) = 11 := by
    rw [Fintype.sum_bool]; norm_num
  linarith

/-- Nonvacuous test of Exercise 11.7 on `superAddVal`: checks the Hint inequality, exact anonymous
competitive equilibrium existence, `anonIBundle` convergence to exact optimal welfare `11` at
`ε = 1 / 10`, and `exists_eps_anonIBundle_optimal_of_isSuperadditive`. -/
example :
    (∀ i j, superAddVal j (superAddOpt.bundle i) ≤ superAddVal i (superAddOpt.bundle i)) ∧
    (∃ p : Finset Bool → ℝ, IsCompetitiveEquilibrium superAddVal (fun _ => p) superAddOpt) ∧
    welfare superAddVal (anonIBundle superAddVal (1 / 10)).alloc = 11 ∧
    (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε < ε₀ →
      ∀ b, welfare superAddVal b ≤ welfare superAddVal (anonIBundle superAddVal ε).alloc) := by
  have hv0 : ∀ i, 0 ≤ superAddVal i ∅ := fun i => (superAddVal_empty i).ge
  have hopt : ∀ b, welfare superAddVal b ≤ welfare superAddVal superAddOpt := fun b =>
    (welfare_superAddVal_le b).trans_eq welfare_superAddOpt.symm
  have hhint := val_le_of_isSuperadditive_of_welfare_max hv0 superAddVal_isSuperadditive hopt
  have hanonCE := exists_anon_isCompetitiveEquilibrium_of_isSuperadditive hv0
    superAddVal_isSuperadditive hopt
  have hbound := anonIBundle_welfare_le_of_isSuperadditive hv0 superAddVal_isSuperadditive
    (by norm_num : (0 : ℝ) < 1 / 10) superAddOpt
  rw [welfare_superAddOpt, Fintype.card_bool] at hbound
  have hle11 := welfare_superAddVal_le (anonIBundle superAddVal (1 / 10)).alloc
  -- Every allocation in `superAddVal` has integer welfare (values lie in `{0, 5, 6, 10, 11}`), so
  -- `welfare ≥ 11 - 4 / 10 = 10.6` forces `welfare = 11`.
  have hw11 : welfare superAddVal (anonIBundle superAddVal (1 / 10)).alloc = 11 := by
    set a := (anonIBundle superAddVal (1 / 10)).alloc
    have hInt : ∃ k : ℕ, welfare superAddVal a = (k : ℝ) := by
      let f : Bool → Finset Bool → ℕ := fun i S =>
        if i then ∑ j ∈ S, (if j then 0 else 6) else ∑ _j ∈ S, 5
      refine ⟨f true (a.bundle true) + f false (a.bundle false), ?_⟩
      unfold welfare
      rw [Fintype.sum_bool]
      simp only [f, superAddVal, Bool.false_eq_true, ↓reduceIte,
        Cslib.Algorithms.Lean.Submodular.modularSum, Nat.cast_add, Nat.cast_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      cases j <;> simp
    obtain ⟨k, hk⟩ := hInt
    rw [hk] at hbound hle11 ⊢
    norm_num at hbound
    have hk_ge : (11 : ℕ) ≤ k := by
      by_contra hlt
      have hk10 : (k : ℝ) ≤ 10 := by exact_mod_cast (show k ≤ 10 by omega)
      linarith
    have hk_le : k ≤ 11 := by exact_mod_cast hle11
    have hkeq : k = 11 := by omega
    norm_num [hkeq]
  exact ⟨hhint, hanonCE, hw11,
    exists_eps_anonIBundle_optimal_of_isSuperadditive hv0 superAddVal_isSuperadditive⟩

/-! ### 5. Exercise 11.7 failure without superadditivity: 3 bidders, 2 items -/

/-- Three-bidder, two-item non-superadditive profile:
* bidder `0`: unit-demand valuing any nonempty bundle at `10` (not superadditive);
* bidder `1`: single-minded valuing supersets of `{false}` at `8`;
* bidder `2`: single-minded valuing `{false, true}` at `17`.

The unique optimal allocation gives `{true}` to bidder `0` and `{false}` to bidder `1` (welfare
`18`), violating the Exercise 11.7 Hint (`v_1({false}) = 8 < 10 = v_0({false})`) and admitting no
anonymous competitive bundle-price equilibrium. -/
private def nonSuperAddVal (i : Fin 3) (S : Finset Bool) : ℝ :=
  match i with
  | 0 => if S.Nonempty then 10 else 0
  | 1 => if false ∈ S then 8 else 0
  | 2 => if S = Finset.univ then 17 else 0

private def nonSuperAddOpt : Allocation (Fin 3) Bool where
  bundle := ![{true}, {false}, ∅]
  disjoint i₁ i₂ hne := by
    fin_cases i₁ <;> fin_cases i₂ <;> first | exact absurd rfl hne | exact by decide

example :
    (∀ b : Allocation (Fin 3) Bool,
      welfare nonSuperAddVal b ≤ welfare nonSuperAddVal nonSuperAddOpt) ∧
    nonSuperAddVal 1 (nonSuperAddOpt.bundle 1) < nonSuperAddVal 0 (nonSuperAddOpt.bundle 1) ∧
    ¬ ∃ (p : Finset Bool → ℝ) (a : Allocation (Fin 3) Bool),
      IsCompetitiveEquilibrium nonSuperAddVal (fun _ => p) a := by
  have hw_opt : welfare nonSuperAddVal nonSuperAddOpt = 18 := by
    simp only [welfare, Fin.sum_univ_three, nonSuperAddOpt, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, nonSuperAddVal]
    norm_num
  have hle18 : ∀ b : Allocation (Fin 3) Bool, welfare nonSuperAddVal b ≤ 18 := fun b => by
    unfold welfare
    rw [Fin.sum_univ_three]
    by_cases h2 : b.bundle 2 = Finset.univ
    · have h0 : b.bundle 0 = ∅ := by
        simpa only [Function.onFun, h2, Finset.disjoint_iff_inter_eq_empty, Finset.inter_univ]
          using b.disjoint (by decide : (0 : Fin 3) ≠ 2)
      have h1 : b.bundle 1 = ∅ := by
        simpa only [Function.onFun, h2, Finset.disjoint_iff_inter_eq_empty, Finset.inter_univ]
          using b.disjoint (by decide : (1 : Fin 3) ≠ 2)
      simp only [nonSuperAddVal, h0, h1, h2, Finset.not_nonempty_empty, Finset.notMem_empty,
        ↓reduceIte]
      norm_num
    · simp only [nonSuperAddVal, h2, ↓reduceIte]
      split_ifs <;> norm_num
  have hopt : ∀ b, welfare nonSuperAddVal b ≤ welfare nonSuperAddVal nonSuperAddOpt := fun b =>
    (hle18 b).trans_eq hw_opt.symm
  refine ⟨hopt, ?_, ?_⟩
  · simp only [nonSuperAddOpt, Matrix.cons_val_one, Matrix.cons_val_zero, nonSuperAddVal,
      Finset.mem_singleton, Finset.singleton_nonempty, ↓reduceIte]
    norm_num
  · rintro ⟨p, a, heq⟩
    have ha18 : 18 ≤ welfare nonSuperAddVal a := by
      simpa [hw_opt] using heq.welfare_le nonSuperAddOpt
    -- Welfare `≥ 18` forces `a.bundle 2 ≠ univ`, `false ∈ a.bundle 1`, and `(a.bundle 0).Nonempty`,
    -- hence `a.bundle 0 = {true}`, `a.bundle 1 = {false}`, and `a.bundle 2 = ∅`.
    have h2ne : a.bundle 2 ≠ Finset.univ := by
      intro h2
      have h0 : a.bundle 0 = ∅ := by
        simpa only [Function.onFun, h2, Finset.disjoint_iff_inter_eq_empty, Finset.inter_univ]
          using a.disjoint (by decide : (0 : Fin 3) ≠ 2)
      have h1 : a.bundle 1 = ∅ := by
        simpa only [Function.onFun, h2, Finset.disjoint_iff_inter_eq_empty, Finset.inter_univ]
          using a.disjoint (by decide : (1 : Fin 3) ≠ 2)
      unfold welfare at ha18
      rw [Fin.sum_univ_three] at ha18
      simp only [nonSuperAddVal, h0, h1, h2, Finset.not_nonempty_empty, Finset.notMem_empty,
        ↓reduceIte] at ha18
      norm_num at ha18
    have hf1 : false ∈ a.bundle 1 := by
      by_contra hnf
      unfold welfare at ha18
      rw [Fin.sum_univ_three] at ha18
      simp only [nonSuperAddVal, h2ne, hnf, ↓reduceIte] at ha18
      split_ifs at ha18 <;> norm_num at ha18
    have h0ne : (a.bundle 0).Nonempty := by
      by_contra h0e
      unfold welfare at ha18
      rw [Fin.sum_univ_three] at ha18
      simp only [nonSuperAddVal, h2ne, h0e, hf1, ↓reduceIte] at ha18
      norm_num at ha18
    have hf0 : false ∉ a.bundle 0 := fun h =>
      Finset.disjoint_left.1 (a.disjoint (by decide : (0 : Fin 3) ≠ 1)) h hf1
    have ht0 : true ∈ a.bundle 0 := by
      obtain ⟨x, hx⟩ := h0ne
      cases x
      · exact absurd hx hf0
      · exact hx
    have ha0 : a.bundle 0 = {true} := by
      ext x; cases x <;> simp [hf0, ht0]
    have ht1 : true ∉ a.bundle 1 := fun h =>
      Finset.disjoint_left.1 (a.disjoint (by decide : (0 : Fin 3) ≠ 1)) ht0 h
    have ha1 : a.bundle 1 = {false} := by
      ext x; cases x <;> simp [hf1, ht1]
    have ha2 : a.bundle 2 = ∅ := by
      ext x
      cases x
      · simp only [Finset.notMem_empty, iff_false]
        exact fun h => Finset.disjoint_left.1 (a.disjoint (by decide : (1 : Fin 3) ≠ 2)) hf1 h
      · simp only [Finset.notMem_empty, iff_false]
        exact fun h => Finset.disjoint_left.1 (a.disjoint (by decide : (0 : Fin 3) ≠ 2)) ht0 h
    -- Bidder 2 demands `∅` vs `univ`: `17 - p univ ≤ -p ∅`.
    have hd2 := heq.demand 2 Finset.univ
    rw [ha2] at hd2
    have hv20 : nonSuperAddVal 2 ∅ = 0 := by
      simp only [nonSuperAddVal]
      exact ite_eq_right (by decide)
    have hv2u : nonSuperAddVal 2 Finset.univ = 17 := by simp [nonSuperAddVal]
    rw [hv20, hv2u] at hd2
    -- Bidder 1 demands `{false}` vs `∅`: `0 - p ∅ ≤ 8 - p {false}`.
    have hd1 := heq.demand 1 ∅
    rw [ha1] at hd1
    have hv10 : nonSuperAddVal 1 ∅ = 0 := by simp [nonSuperAddVal]
    have hv1f : nonSuperAddVal 1 {false} = 8 := by simp [nonSuperAddVal]
    rw [hv10, hv1f] at hd1
    -- Bidder 0 demands `{true}` vs `{false}`: `10 - p {false} ≤ 10 - p {true}`.
    have hd0 := heq.demand 0 {false}
    rw [ha0] at hd0
    have hv0f : nonSuperAddVal 0 {false} = 10 := by simp [nonSuperAddVal]
    have hv0t : nonSuperAddVal 0 {true} = 10 := by simp [nonSuperAddVal]
    rw [hv0f, hv0t] at hd0
    -- Seller revenue maximization comparing `a` with `(∅, ∅, univ)`:
    -- `p ∅ + p ∅ + p univ ≤ p {true} + p {false} + p ∅`.
    let b2 : Allocation (Fin 3) Bool :=
      ⟨![∅, ∅, Finset.univ], fun i₁ i₂ hne => by
        fin_cases i₁ <;> fin_cases i₂ <;> first | exact absurd rfl hne | exact by decide⟩
    have hrev := heq.revenue_max b2
    rw [Fin.sum_univ_three, Fin.sum_univ_three, ha0, ha1, ha2] at hrev
    have hb20 : b2.bundle 0 = ∅ := rfl
    have hb21 : b2.bundle 1 = ∅ := rfl
    have hb22 : b2.bundle 2 = Finset.univ := rfl
    rw [hb20, hb21, hb22] at hrev
    linarith

/-! ### 6. Boundary checks: non-normalized valuations, immediate termination, empty markets -/

/-- `iBundle` works for arbitrary real valuations, including negative `v i ∅ = -5 < 0`, and
`iBundle_eq_empty_of_demand_empty` fires on nonpositive valuations. -/
example :
    let vNeg : Unit → Finset Bool → ℝ := fun _ S => (S.card : ℝ) - 5
    IsEpsCompetitiveEquilibrium vNeg (iBundle vNeg (1 / 2)).price (1 / 2)
      (iBundle vNeg (1 / 2)).alloc ∧
    (iBundle (fun (_ : Bool) (_ : Finset Bool) => (0 : ℝ)) 1).price = (fun _ _ => 0) := by
  refine ⟨(iBundle_isEpsCompetitiveEquilibrium _ (by norm_num : (0 : ℝ) < 1 / 2)).1, ?_⟩
  exact (iBundle_eq_empty_of_demand_empty (fun _ _ => by simp) 1).1

/-- Empty-bidder and empty-item boundary checks for `exists_isCompetitiveEquilibrium` and
`anonIBundle_welfare_le_of_isSuperadditive`. -/
example :
    let v0 : Bool → Finset Empty → ℝ := fun _ _ => 0
    (∃ (p : Empty → Finset Bool → ℝ) (a : Allocation Empty Bool),
      IsCompetitiveEquilibrium (fun i _ => Empty.elim i) p a) ∧
    (∀ b : Allocation Bool Empty,
      welfare v0 b - 4 * 1 ≤ welfare v0 (anonIBundle v0 1).alloc) := by
  intro v0
  refine ⟨exists_isCompetitiveEquilibrium _, fun b => ?_⟩
  have h := anonIBundle_welfare_le_of_isSuperadditive (v := v0)
    (fun _ => le_rfl) (fun _ _ _ _ => by norm_num [v0]) (by norm_num : (0 : ℝ) < 1) b
  simpa using h

end CslibFrontierTests.GameTheory.BundlePriceAuction
