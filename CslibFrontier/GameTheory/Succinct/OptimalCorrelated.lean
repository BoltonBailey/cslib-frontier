/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.IndependentSet
public import CslibFrontier.Computability.Complexity.Problems.ThreeSATThree
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.GameTheory.Congestion.PLS
public import CslibFrontier.GameTheory.Graphical.Basic
public import CslibFrontier.GameTheory.Strategic.Correlated
public import CslibFrontier.GameTheory.Strategic.Symmetric
public import Mathlib.Data.Sym.Card
import CslibFrontier.Computability.Complexity.Problems.IndependentSet.Sparse
import CslibFrontier.Computability.Complexity.Problems.ThreeSATThree.Syntax
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Logics.Propositional.CNF.ModelCount
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal correlated equilibria in succinct games: compact symmetric LP and `NP`-hardness

This module formalizes the core positive and negative results of [Papadimitriou2007], Section 2.7.2,
Theorem 2.7 (p. 49; originally Papadimitriou and Roughgarden, 2005):

1. **Compact linear-programming reduction for symmetric games** (`IsSymmetric`):
   * In any finite player-symmetric game `G : CostGame ι (fun _ => A)`, permuting players preserves
     correlated equilibria (`isCorrelatedEquilibrium_permuteDist`), so averaging over
     all permutations `Equiv.Perm ι` symmetrizes any correlated equilibrium without changing the
     expectation of any permutation-invariant linear objective such as `G.socialCost`
     (`isCorrelatedEquilibrium_symmetrizeDist`).
   * Because two pure profiles lie in the same permutation orbit iff they have the same unordered
     action multiset `profileSym s : Sym A (Fintype.card ι)` (`profileSym_eq_iff_exists_perm`),
     optimizing any permutation-invariant linear objective over all correlated equilibria of `G` is
     exact-equivalent to a compact linear program (`IsSymmetricCompactCE`) over
     `Sym A (Fintype.card ι) → ℝ` (`exists_isCorrelatedEquilibrium_obj_le_iff_compactLP`)
     with `Nat.choose (Fintype.card A + Fintype.card ι - 1) (Fintype.card ι)` variables
     (`card_sym_profiles`, cf. [Papadimitriou2007], Section 2.5.2(ii), p. 40) and
     `(Fintype.card A) ^ 2` incentive inequalities.
   * For tree graphical games, the corresponding polynomial-size local CE linear program is
     formalized in `CslibFrontier/GameTheory/Graphical/MarkovNetwork.lean`. Anonymous-game and
     general bounded-treewidth compact LPs and finite-precision Turing-machine LP solvers remain
     tracked in #7789.
2. **`NP`-hardness of optimal correlated equilibrium in atomic congestion games**
   ([Papadimitriou2007], Theorem 2.7, p. 49):
   * On the library's explicit congestion-game encoding `CongestionCode` (`encCongestion`), deciding
     whether a congestion game admits a correlated equilibrium with expected social cost at most a
     binary threshold `costBound` (`CongestionHasCorrelatedCostLe`) is `NP`-hard under a native
     multi-tape Turing-machine polynomial-time many-one reduction from `IndependentSet`
     (`CongestionHasCorrelatedCostLe_npHard`).
   * For a graph on `n` distinct vertices and `m` undirected edges, each vertex-player has two
     strategies: "in" (all incident edge resources, each with monotone latency `[0, 2]`) and "out"
     (a private opt-out resource of latency `[1]`). Every profile `s` has social cost
     `(n - |I(s)|) + 4 |E(I(s))| ≥ n - α(G)` (so every distribution has expected social cost at
     least `n - α(G)`), while any maximum independent set yields a pure Nash (hence correlated)
     equilibrium achieving social cost `n - α(G)`.
3. **`NP`-hardness of optimal correlated equilibrium in graphical games**
   ([Papadimitriou2007], Theorem 2.7, p. 49):
   * On an explicit binary-action graphical-game encoding `BinaryGraphicalGameCode`
     (`encBinaryGraphicalGame`), deciding whether a graphical game admits a correlated equilibrium
     with expected social welfare at least a binary threshold `welfareBound`
     (`BinaryGraphicalHasCorrelatedWelfareGe`) is `NP`-hard under a native multi-tape Turing-machine
     polynomial-time many-one reduction from `ThreeSATThree` via `SAT.toSparseIndependentSet`
     (`BinaryGraphicalHasCorrelatedWelfareGe_npHard`).
   * Because every `ThreeSATThree` formula maps under `SAT.toSparseIndependentSet` to a graph of
     maximum degree at most `4`, every player's complete explicit `2 ^ (1 + deg(i))`-entry `{0, 1}`
     local payoff table has length at most `32`, certifying polynomial-time encoding size. Player
     `v` earns payoff `1` iff it plays `true` and all neighbors play `false`, so every distribution
     has expected social welfare at most `α(G)`, while any maximum independent set yields a pure
     Nash (hence correlated) equilibrium achieving welfare `α(G)`.

## Main definitions

* `Cslib.GameTheory.Succinct.permuteDist`, `Cslib.GameTheory.Succinct.symmetrizeDist`,
  `Cslib.GameTheory.Succinct.profileSym`, `Cslib.GameTheory.Succinct.IsSymmetricCompactCE`:
  permutation averaging and compact multiset-variable correlated-equilibrium LP for symmetric games.
* `Cslib.GameTheory.Succinct.CongestionCorrelatedCostInstance`,
  `Cslib.GameTheory.Succinct.encCongestionCorrelatedCostInstance`,
  `Cslib.GameTheory.Succinct.CongestionHasCorrelatedCostLe`: optimal-CE social-cost decision
  problem for explicit atomic congestion games.
* `Cslib.GameTheory.Succinct.BinaryGraphicalGameCode`,
  `Cslib.GameTheory.Succinct.encBinaryGraphicalGame`,
  `Cslib.GameTheory.Succinct.BinaryGraphicalGameCode.toGraphicalGame`,
  `Cslib.GameTheory.Succinct.BinaryGraphicalCorrelatedWelfareInstance`,
  `Cslib.GameTheory.Succinct.encBinaryGraphicalCorrelatedWelfareInstance`,
  `Cslib.GameTheory.Succinct.BinaryGraphicalHasCorrelatedWelfareGe`: explicit binary-action
  graphical games and their optimal-CE social-welfare decision problem.

## Main results

* `Cslib.GameTheory.Succinct.exists_isCorrelatedEquilibrium_obj_le_iff_compactLP`,
  `Cslib.GameTheory.Succinct.card_sym_profiles`: exact compact-LP equivalence and stars-and-bars
  variable count for optimal correlated equilibrium in symmetric games.
* `Cslib.GameTheory.Succinct.polyTimeReducible_IndependentSet_CongestionHasCorrelatedCostLe`,
  `Cslib.GameTheory.Succinct.CongestionHasCorrelatedCostLe_npHard`: native `NP`-hardness of
  social-cost-optimal correlated equilibrium in atomic congestion games ([Papadimitriou2007],
  Theorem 2.7, p. 49).
* `Cslib.GameTheory.Succinct.polyTimeReducible_ThreeSATThree_BinaryGraphicalHasCorrelatedWelfareGe`,
  `Cslib.GameTheory.Succinct.BinaryGraphicalHasCorrelatedWelfareGe_npHard`: native `NP`-hardness of
  social-welfare-optimal correlated equilibrium in graphical games, realized on degree-`≤ 4`
  binary-action games with full explicit payoff tables ([Papadimitriou2007], Theorem 2.7, p. 49).

## References

* [C. H. Papadimitriou, *The Complexity of Finding Nash Equilibria*][Papadimitriou2007],
  Section 2.5.2 and Section 2.7.2, Theorem 2.7, pp. 40, 49
* [M. Kearns, *Graphical Games*, Chapter 7 of *Algorithmic Game Theory*][Kearns2007],
  Definition 7.1, p. 162
* [C. H. Papadimitriou, *Computational Complexity*][Papadimitriou94], Proposition 9.3
-/

public section

namespace Cslib.GameTheory.Succinct

open Finset Function

/-! ### 1. Symmetrization and compact LP for symmetric games -/

section SymmetricCompactLP

variable {ι A : Type*} [Fintype ι] [Fintype A]

/-- Helper equivalence `s ↦ s ∘ π` on profiles `ι → A`. -/
private def permProfileEquiv (π : Equiv.Perm ι) : (ι → A) ≃ (ι → A) where
  toFun s := s ∘ π
  invFun s := s ∘ π.symm
  left_inv s := funext fun i => by simp
  right_inv s := funext fun i => by simp

/-- Permuting players in a joint profile distribution: `(permuteDist π σ).weights s = σ (s ∘ π)`. -/
noncomputable def permuteDist [DecidableEq ι] (π : Equiv.Perm ι)
    (σ : Convexity.StdSimplex ℝ (ι → A)) :
    Convexity.StdSimplex ℝ (ι → A) where
  weights := Finsupp.equivFunOnFinite.symm fun s => σ.weights (s ∘ π)
  nonneg s := by
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_equivFunOnFinite_symm]
    exact σ.weights_nonneg (s ∘ π)
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    simpa [permProfileEquiv] using (Equiv.sum_comp (permProfileEquiv π) fun s => σ.weights s).trans
      σ.total_of_fintype

@[simp]
theorem permuteDist_weights [DecidableEq ι] (π : Equiv.Perm ι)
    (σ : Convexity.StdSimplex ℝ (ι → A)) (s : ι → A) :
    (permuteDist π σ).weights s = σ.weights (s ∘ π) := by
  simp [permuteDist]

theorem permuteDist_sum [DecidableEq ι] (π : Equiv.Perm ι) (σ : Convexity.StdSimplex ℝ (ι → A))
    (f : (ι → A) → ℝ) :
    (permuteDist π σ).weights.sum (fun s w => w * f s) =
      σ.weights.sum (fun s w => w * f (s ∘ π.symm)) := by
  rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _),
    Finsupp.sum_fintype _ _ (fun _ => zero_mul _),
    ← Equiv.sum_comp (permProfileEquiv π.symm)]
  refine sum_congr rfl fun s _ => ?_
  have hcomp : (s ∘ π.symm) ∘ π = s := funext fun i => by simp
  simp [permProfileEquiv, hcomp]

/-- In a symmetric game, permuting players preserves correlated equilibria. -/
theorem isCorrelatedEquilibrium_permuteDist [DecidableEq ι] {G : CostGame ι (fun _ => A)}
    (hG : G.IsSymmetric) {σ : Convexity.StdSimplex ℝ (ι → A)}
    (hσ : G.IsCorrelatedEquilibrium σ) (π : Equiv.Perm ι) :
    G.IsCorrelatedEquilibrium (permuteDist π σ) := by
  classical
  rw [CostGame.isCorrelatedEquilibrium_iff] at hσ ⊢
  intro i a b
  rw [permuteDist_sum, permuteDist_sum]
  have hL : σ.weights.sum (fun s w =>
        w * if (s ∘ π.symm) i = a then G.cost i (s ∘ π.symm) else 0) =
      σ.weights.sum (fun s w =>
        w * if s (π.symm i) = a then G.cost (π.symm i) s else 0) :=
    Finsupp.sum_congr fun s _ => by simp [hG π.symm s i]
  have hR : σ.weights.sum (fun s w =>
        w * if (s ∘ π.symm) i = a then G.cost i (update (s ∘ π.symm) i b) else 0) =
      σ.weights.sum (fun s w =>
        w * if s (π.symm i) = a then G.cost (π.symm i) (update s (π.symm i) b) else 0) :=
    Finsupp.sum_congr fun s _ => by
      rw [CostGame.update_comp_perm, hG π.symm (update s (π.symm i) b) i]
      rfl
  rw [hL, hR]
  exact hσ (π.symm i) a b

/-- Averaging a profile distribution uniformly over all player permutations `Equiv.Perm ι`. -/
noncomputable def symmetrizeDist [DecidableEq ι] (σ : Convexity.StdSimplex ℝ (ι → A)) :
    Convexity.StdSimplex ℝ (ι → A) where
  weights := Finsupp.equivFunOnFinite.symm fun s =>
    (Fintype.card (Equiv.Perm ι) : ℝ)⁻¹ * ∑ π : Equiv.Perm ι, σ.weights (s ∘ π)
  nonneg s := by
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_equivFunOnFinite_symm]
    exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
      (sum_nonneg fun π _ => σ.weights_nonneg (s ∘ π))
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, ← mul_sum]
    rw [sum_comm]
    have hperm : ∀ π : Equiv.Perm ι, ∑ s : ι → A, σ.weights (s ∘ π) = 1 := fun π => by
      simpa [permProfileEquiv] using
        (Equiv.sum_comp (permProfileEquiv π) fun s => σ.weights s).trans σ.total_of_fintype
    simp_rw [hperm]
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
    have hpos : (0 : ℝ) < Fintype.card (Equiv.Perm ι) := by
      exact_mod_cast Fintype.card_pos_iff.2 ⟨Equiv.refl ι⟩
    exact inv_mul_cancel₀ hpos.ne'

@[simp]
theorem symmetrizeDist_weights [DecidableEq ι] (σ : Convexity.StdSimplex ℝ (ι → A)) (s : ι → A) :
    (symmetrizeDist σ).weights s =
      (Fintype.card (Equiv.Perm ι) : ℝ)⁻¹ * ∑ π : Equiv.Perm ι, σ.weights (s ∘ π) := by
  simp [symmetrizeDist]

/-- `symmetrizeDist σ` is invariant under every player permutation. -/
theorem symmetrizeDist_perm_invariant [DecidableEq ι] (σ : Convexity.StdSimplex ℝ (ι → A))
    (τ : Equiv.Perm ι) (s : ι → A) :
    (symmetrizeDist σ).weights (s ∘ τ) = (symmetrizeDist σ).weights s := by
  simp only [symmetrizeDist_weights]
  congr 1
  have hcomp : ∀ π : Equiv.Perm ι, (s ∘ τ) ∘ π = s ∘ (τ * π) := fun _ => rfl
  simp_rw [hcomp]
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun π => σ.weights (s ∘ π))

theorem symmetrizeDist_sum [DecidableEq ι] (σ : Convexity.StdSimplex ℝ (ι → A)) (f : (ι → A) → ℝ) :
    (symmetrizeDist σ).weights.sum (fun s w => w * f s) =
      (Fintype.card (Equiv.Perm ι) : ℝ)⁻¹ *
        ∑ π : Equiv.Perm ι, (permuteDist π σ).weights.sum (fun s w => w * f s) := by
  rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
  have hrhs : ∀ π : Equiv.Perm ι,
      (permuteDist π σ).weights.sum (fun s w => w * f s) = ∑ s : ι → A, σ.weights (s ∘ π) * f s :=
    fun π => by
      rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
      exact sum_congr rfl fun s _ => by rw [permuteDist_weights]
  simp_rw [hrhs, symmetrizeDist_weights, mul_assoc, ← mul_sum]
  congr 1
  simp_rw [sum_mul]
  exact sum_comm

/-- Symmetrizing preserves the expectation of any permutation-invariant objective (such as
`G.socialCost` in a symmetric game). -/
theorem symmetrizeDist_sum_eq_of_perm_invariant [DecidableEq ι] (σ : Convexity.StdSimplex ℝ (ι → A))
    {obj : (ι → A) → ℝ} (hobj : ∀ (π : Equiv.Perm ι) (s : ι → A), obj (s ∘ π) = obj s) :
    (symmetrizeDist σ).weights.sum (fun s w => w * obj s) =
      σ.weights.sum (fun s w => w * obj s) := by
  rw [symmetrizeDist_sum]
  have hterm : ∀ π : Equiv.Perm ι,
      (permuteDist π σ).weights.sum (fun s w => w * obj s) =
        σ.weights.sum (fun s w => w * obj s) := fun π => by
    rw [permuteDist_sum]
    exact Finsupp.sum_congr fun s _ => by rw [hobj π.symm s]
  simp_rw [hterm, sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]
  have hpos : (0 : ℝ) < Fintype.card (Equiv.Perm ι) := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨Equiv.refl ι⟩
  rw [inv_mul_cancel₀ hpos.ne', one_mul]

/-- In a symmetric game, symmetrizing a correlated equilibrium yields a permutation-invariant
correlated equilibrium. -/
theorem isCorrelatedEquilibrium_symmetrizeDist [DecidableEq ι] {G : CostGame ι (fun _ => A)}
    (hG : G.IsSymmetric) {σ : Convexity.StdSimplex ℝ (ι → A)}
    (hσ : G.IsCorrelatedEquilibrium σ) :
    G.IsCorrelatedEquilibrium (symmetrizeDist σ) := by
  intro i δ
  rw [symmetrizeDist_sum, symmetrizeDist_sum]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun π _ => ?_)
    (inv_nonneg.2 (Nat.cast_nonneg _))
  exact isCorrelatedEquilibrium_permuteDist hG hσ π i δ

omit [Fintype A] in
/-- The unordered action multiset `profileSym s : Sym A (Fintype.card ι)` of a pure profile `s`. -/
def profileSym (s : ι → A) : Sym A (Fintype.card ι) :=
  ⟨Finset.univ.val.map s, by simp⟩

/-- **Stars-and-bars dimension** ([Papadimitriou2007], Section 2.5.2(ii), p. 40): the number of
unordered action histograms of `n = Fintype.card ι` players with `k = Fintype.card A` actions is
`Nat.choose (k + n - 1) n`. -/
theorem card_sym_profiles [DecidableEq A] :
    Fintype.card (Sym A (Fintype.card ι)) =
      Nat.choose (Fintype.card A + Fintype.card ι - 1) (Fintype.card ι) :=
  Sym.card_sym_eq_choose (Fintype.card ι)

omit [Fintype A] in
/-- Two profiles have the same action multiset `profileSym` iff they differ by a player
permutation. -/
theorem profileSym_eq_iff_exists_perm (s₁ s₂ : ι → A) :
    profileSym s₁ = profileSym s₂ ↔ ∃ π : Equiv.Perm ι, s₁ ∘ π = s₂ := by
  classical
  constructor
  · intro heq
    have hcount : ∀ a : A, Fintype.card {i : ι // s₂ i = a} = Fintype.card {i : ι // s₁ i = a} := by
      intro a
      have hc := congrArg (fun x : Sym A (Fintype.card ι) => Multiset.count a x.val) heq
      have hcard (s : ι → A) :
          Multiset.count a (Finset.univ.val.map s) = Fintype.card {i : ι // s i = a} := by
        rw [Multiset.count_map, Fintype.card_subtype]
        change (univ.filter fun i : ι => a = s i).card = (univ.filter fun i : ι => s i = a).card
        exact congrArg Finset.card (Finset.filter_congr fun i _ => eq_comm)
      dsimp only [profileSym] at hc
      rw [hcard s₁, hcard s₂] at hc
      exact hc.symm
    let e (a : A) : {i : ι // s₂ i = a} ≃ {i : ι // s₁ i = a} :=
      Fintype.equivOfCardEq (hcount a)
    let π : Equiv.Perm ι :=
      (Equiv.sigmaFiberEquiv s₂).symm.trans
        ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv s₁))
    refine ⟨π, funext fun i => ?_⟩
    exact (e (s₂ i) ⟨i, rfl⟩).property
  · rintro ⟨π, rfl⟩
    apply Subtype.ext
    dsimp only [profileSym]
    rw [← Multiset.map_map]
    congr 1
    ext i
    rw [Multiset.count_map, Multiset.count_univ]
    have hcard : (Multiset.filter (fun x => i = π x) Finset.univ.val).card = 1 := by
      have : Multiset.filter (fun x => i = π x) Finset.univ.val = {π.symm i} := by
        ext x
        rw [Multiset.count_filter, Multiset.count_univ, Multiset.count_singleton]
        by_cases hx : x = π.symm i
        · subst hx; simp
        · have hne : i ≠ π x := fun h => hx ((π.symm_apply_eq).2 h).symm
          simp [hx, hne]
      rw [this]
      simp
    exact hcard.symm

omit [Fintype A] in
/-- Every action multiset `h : Sym A (Fintype.card ι)` is realized by at least one pure profile. -/
private theorem exists_profileSym_eq (h : Sym A (Fintype.card ι)) :
    ∃ s : ι → A, profileSym s = h := by
  classical
  obtain ⟨l, hl⟩ := Quotient.exists_rep h.val
  have hlen : l.length = Fintype.card ι := by
    have := h.property
    rw [← hl] at this
    simpa using this
  let e := Fintype.equivFin ι
  refine ⟨fun i => l.get ⟨(e i).val, hlen.symm ▸ (e i).isLt⟩, ?_⟩
  apply Subtype.ext
  dsimp only [profileSym]
  rw [← hl]
  have hfin : (Finset.univ.val.map fun i : ι => l.get ⟨(e i).val, hlen.symm ▸ (e i).isLt⟩) =
      (Finset.univ.val.map fun k : Fin (Fintype.card ι) => l.get ⟨k.val, hlen.symm ▸ k.isLt⟩) := by
    have : (fun i : ι => l.get ⟨(e i).val, hlen.symm ▸ (e i).isLt⟩) =
        (fun k : Fin (Fintype.card ι) => l.get ⟨k.val, hlen.symm ▸ k.isLt⟩) ∘ e := rfl
    rw [this, ← Multiset.map_map]
    congr 1
    ext k
    rw [Multiset.count_map, Multiset.count_univ]
    have hfilt : Multiset.filter (fun x => k = e x) Finset.univ.val = {e.symm k} := by
      ext x
      rw [Multiset.count_filter, Multiset.count_univ, Multiset.count_singleton]
      by_cases hx : x = e.symm k
      · subst hx; simp
      · have hne : k ≠ e x := fun h => hx ((e.symm_apply_eq).2 h).symm
        simp [hx, hne]
    rw [hfilt]; simp
  rw [hfin]
  have hlist : l = (List.finRange (Fintype.card ι)).map
      fun k : Fin (Fintype.card ι) => l.get ⟨k.val, hlen.symm ▸ k.isLt⟩ := by
    apply List.ext_getElem
    · simp [hlen]
    · intro k hk1 hk2
      simp
  have huniv : (Finset.univ : Finset (Fin (Fintype.card ι))).val =
      (List.finRange (Fintype.card ι) : Multiset (Fin (Fintype.card ι))) := by
    rfl
  rw [huniv]
  conv_rhs => rw [hlist]
  rfl

omit [Fintype A] in
/-- Canonical representative profile for a given action multiset `h : Sym A (Fintype.card ι)`. -/
noncomputable def repProfile (h : Sym A (Fintype.card ι)) : ι → A :=
  Classical.choose (exists_profileSym_eq h)

omit [Fintype A] in
theorem profileSym_repProfile (h : Sym A (Fintype.card ι)) : profileSym (repProfile h) = h :=
  Classical.choose_spec (exists_profileSym_eq h)

omit [Fintype A] in
/-- Total regret of all players playing `a` deviating to `b` at the representative profile of
action multiset `h`. In a symmetric game this depends only on `h`. -/
noncomputable def symRegret [DecidableEq ι] [DecidableEq A] (G : CostGame ι (fun _ => A)) (a b : A)
    (h : Sym A (Fintype.card ι)) : ℝ :=
  ∑ i : ι, if repProfile h i = a then
    G.cost i (repProfile h) - G.cost i (update (repProfile h) i b) else 0

/-- **Compact correlated-equilibrium LP for symmetric games** ([Papadimitriou2007], Theorem 2.7,
p. 49): a probability distribution `q : Sym A (Fintype.card ι) → ℝ` over action multisets
satisfying the `(Fintype.card A) ^ 2` aggregated incentive inequalities. -/
@[expose] def IsSymmetricCompactCE [DecidableEq ι] [DecidableEq A] (G : CostGame ι (fun _ => A))
    (q : Sym A (Fintype.card ι) → ℝ) : Prop :=
  IsMixedStrategy q ∧ ∀ a b : A, ∑ h : Sym A (Fintype.card ι), q h * symRegret G a b h ≤ 0

omit [Fintype A] in
/-- In a symmetric game, the aggregated `(a → b)` regret sum is invariant on each `profileSym`
fiber. -/
private theorem sum_regret_eq_symRegret [DecidableEq ι] [DecidableEq A]
    {G : CostGame ι (fun _ => A)} (hG : G.IsSymmetric) (a b : A) (s : ι → A) :
    (∑ i : ι, if s i = a then G.cost i s - G.cost i (update s i b) else 0) =
      symRegret G a b (profileSym s) := by
  set h := profileSym s
  obtain ⟨π, hπ⟩ := (profileSym_eq_iff_exists_perm _ _).1 (profileSym_repProfile h)
  rw [symRegret]
  conv_lhs => rw [← hπ]
  conv_rhs => rw [← Equiv.sum_comp π]
  refine sum_congr rfl fun i _ => ?_
  have h1 : G.cost i (repProfile h ∘ π) = G.cost (π i) (repProfile h) :=
    hG π (repProfile h) i
  have h2 : G.cost i (update (repProfile h ∘ π) i b) =
      G.cost (π i) (update (repProfile h) (π i) b) := by
    rw [CostGame.update_comp_perm, hG π (update (repProfile h) (π i) b) i]
  simp only [Function.comp_apply, h1, h2]

omit [Fintype A] in
/-- In a symmetric game, `G.socialCost` is permutation-invariant. -/
theorem socialCost_comp_perm {G : CostGame ι (fun _ => A)} (hG : G.IsSymmetric)
    (π : Equiv.Perm ι) (s : ι → A) :
    G.socialCost (s ∘ π) = G.socialCost s := by
  simp only [CostGame.socialCost]
  calc ∑ i : ι, G.cost i (s ∘ π)
      = ∑ i : ι, G.cost (π i) s := sum_congr rfl fun i _ => hG π s i
    _ = ∑ i : ι, G.cost i s := Equiv.sum_comp π fun i => G.cost i s

/-- **Exact compact-LP characterization of optimal correlated equilibria in symmetric games**
([Papadimitriou2007], Theorem 2.7, p. 49): for any finite symmetric game `G`, any
permutation-invariant linear objective `obj` (such as `G.socialCost`), and any bound `T : ℝ`,
`G` has a correlated equilibrium with expected objective at most `T` if and only if the compact
`Sym A (Fintype.card ι)` linear program `IsSymmetricCompactCE G` has a solution `q` with
`∑ h, q h * obj (repProfile h) ≤ T`. -/
theorem exists_isCorrelatedEquilibrium_obj_le_iff_compactLP [DecidableEq ι] [DecidableEq A]
    {G : CostGame ι (fun _ => A)} (hG : G.IsSymmetric)
    {obj : (ι → A) → ℝ} (hobj : ∀ (π : Equiv.Perm ι) (s : ι → A), obj (s ∘ π) = obj s)
    (T : ℝ) :
    (∃ σ : Convexity.StdSimplex ℝ (ι → A),
      G.IsCorrelatedEquilibrium σ ∧ σ.weights.sum (fun s w => w * obj s) ≤ T) ↔
    ∃ q : Sym A (Fintype.card ι) → ℝ,
      IsSymmetricCompactCE G q ∧ ∑ h : Sym A (Fintype.card ι), q h * obj (repProfile h) ≤ T := by
  have hobj_fiber (s : ι → A) : obj s = obj (repProfile (profileSym s)) := by
    set h := profileSym s
    obtain ⟨π, hπ⟩ := (profileSym_eq_iff_exists_perm _ _).1 (profileSym_repProfile h)
    conv_lhs => rw [← hπ]
    exact hobj π (repProfile h)
  constructor
  · rintro ⟨σ, hσ, hσ_obj⟩
    let σ' := symmetrizeDist σ
    have hσ'_ce : G.IsCorrelatedEquilibrium σ' := isCorrelatedEquilibrium_symmetrizeDist hG hσ
    have hσ'_obj : σ'.weights.sum (fun s w => w * obj s) ≤ T := by
      rwa [symmetrizeDist_sum_eq_of_perm_invariant σ hobj]
    let q : Sym A (Fintype.card ι) → ℝ := fun h =>
      ∑ s ∈ univ.filter (fun s : ι → A => profileSym s = h), σ'.weights s
    have hq_mix : IsMixedStrategy q := isMixedStrategy_iff.2 ⟨
      fun h => sum_nonneg fun s _ => σ'.weights_nonneg s,
      by
        simp only [q]
        rw [sum_fiberwise_of_maps_to (g := profileSym) (fun _ _ => mem_univ _)]
        exact σ'.total_of_fintype⟩
    have hq_sum (f : Sym A (Fintype.card ι) → ℝ) :
        ∑ h, q h * f h = ∑ s : ι → A, σ'.weights s * f (profileSym s) := by
      simp only [q, sum_mul]
      rw [← sum_fiberwise_of_maps_to (g := profileSym) (fun _ _ => mem_univ _)]
      exact sum_congr rfl fun h _ => sum_congr rfl fun s hs => by rw [(mem_filter.1 hs).2]
    refine ⟨q, ⟨hq_mix, fun a b => ?_⟩, ?_⟩
    · rw [hq_sum (symRegret G a b)]
      simp_rw [← sum_regret_eq_symRegret hG a b, mul_sum]
      rw [sum_comm]
      refine sum_nonpos fun i _ => ?_
      have hi := (CostGame.isCorrelatedEquilibrium_iff.1 hσ'_ce) i a b
      rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _),
        Finsupp.sum_fintype _ _ (fun _ => zero_mul _)] at hi
      have hrew : ∑ s : ι → A, σ'.weights s *
          (if s i = a then G.cost i s - G.cost i (update s i b) else 0) =
          (∑ s : ι → A, σ'.weights s * if s i = a then G.cost i s else 0) -
          (∑ s : ι → A, σ'.weights s * if s i = a then G.cost i (update s i b) else 0) := by
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun s _ => by split_ifs <;> ring
      linarith
    · rw [hq_sum (fun h => obj (repProfile h))]
      rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _)] at hσ'_obj
      calc ∑ s : ι → A, σ'.weights s * obj (repProfile (profileSym s))
          = ∑ s : ι → A, σ'.weights s * obj s := sum_congr rfl fun s _ => by rw [hobj_fiber s]
        _ ≤ T := hσ'_obj
  · rintro ⟨q, ⟨hq_mix, hq_ce⟩, hq_obj⟩
    let fiber (h : Sym A (Fintype.card ι)) : Finset (ι → A) :=
      univ.filter fun s => profileSym s = h
    have hfiber_pos (h : Sym A (Fintype.card ι)) : (0 : ℝ) < (fiber h).card := by
      have hne : (fiber h).Nonempty :=
        ⟨repProfile h, mem_filter.2 ⟨mem_univ _, profileSym_repProfile h⟩⟩
      exact_mod_cast Finset.card_pos.2 hne
    let w : (ι → A) → ℝ := fun s => q (profileSym s) / ((fiber (profileSym s)).card : ℝ)
    have hw_nn : ∀ s, 0 ≤ w s := fun s => div_nonneg (hq_mix.nonneg _) (hfiber_pos _).le
    have hw_sum_fiber (f : Sym A (Fintype.card ι) → ℝ) :
        ∑ s : ι → A, w s * f (profileSym s) = ∑ h, q h * f h := by
      rw [← sum_fiberwise_of_maps_to (g := profileSym) (fun _ _ => mem_univ _)]
      refine sum_congr rfl fun h _ => ?_
      have heq : ∑ s ∈ fiber h, w s * f (profileSym s) =
          ∑ _s ∈ fiber h, (q h / ((fiber h).card : ℝ)) * f h :=
        sum_congr rfl fun s hs => by simp only [w, (mem_filter.1 hs).2]
      change ∑ s ∈ fiber h, w s * f (profileSym s) = q h * f h
      rw [heq, sum_const, nsmul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ (hfiber_pos h).ne']
    have hw_total : ∑ s : ι → A, w s = 1 := by
      have := hw_sum_fiber (fun _ => 1)
      simp only [mul_one] at this
      exact this.trans hq_mix.sum_eq_one
    let σ : Convexity.StdSimplex ℝ (ι → A) :=
      { weights := Finsupp.equivFunOnFinite.symm w
        nonneg := fun s => by simpa using hw_nn s
        total := by simpa [Finsupp.sum_fintype] using hw_total }
    have hw_perm (π : Equiv.Perm ι) (s : ι → A) : w (s ∘ π) = w s := by
      have heq : profileSym (s ∘ π) = profileSym s :=
        (profileSym_eq_iff_exists_perm _ _).2 ⟨π.symm, funext fun i => by simp⟩
      simp [w, heq]
    refine ⟨σ, ?_, ?_⟩
    · rw [CostGame.isCorrelatedEquilibrium_iff]
      intro i a b
      rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _),
        Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
      -- Every player `j` has the exact same `(a → b)` regret under the symmetric distribution `w`.
      let R (j : ι) : ℝ :=
        ∑ s : ι → A, w s * if s j = a then G.cost j s - G.cost j (update s j b) else 0
      have hR_eq (j : ι) : R j = R i := by
        let π := Equiv.swap i j
        dsimp only [R]
        rw [← Equiv.sum_comp (permProfileEquiv π)]
        refine sum_congr rfl fun s _ => ?_
        dsimp only [permProfileEquiv, Equiv.coe_fn_mk]
        have h1 : G.cost j (s ∘ π) = G.cost (π j) s := hG π s j
        have h2 : G.cost j (update (s ∘ π) j b) = G.cost (π j) (update s (π j) b) := by
          rw [CostGame.update_comp_perm, hG π (update s (π j) b) j]
        have hπj : π j = i := Equiv.swap_apply_right i j
        simp only [hw_perm π s, Function.comp_apply, h1, h2, hπj]
      have hsum_R : ∑ j : ι, R j ≤ 0 := by
        have hswap : ∑ j : ι, R j = ∑ h, q h * symRegret G a b h := by
          dsimp only [R]
          rw [sum_comm]
          calc ∑ s : ι → A, ∑ j : ι,
                w s * (if s j = a then G.cost j s - G.cost j (update s j b) else 0)
              = ∑ s : ι → A, w s * symRegret G a b (profileSym s) :=
                sum_congr rfl fun s _ => by rw [← mul_sum, sum_regret_eq_symRegret hG a b s]
            _ = ∑ h, q h * symRegret G a b h := hw_sum_fiber (symRegret G a b)
        rw [hswap]
        exact hq_ce a b
      have hcard_mul : (Fintype.card ι : ℝ) * R i ≤ 0 := by
        simpa [hR_eq, sum_const, card_univ, nsmul_eq_mul] using hsum_R
      have hcard_pos : (0 : ℝ) < Fintype.card ι := by
        exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
      have hRi_le : R i ≤ 0 := nonpos_of_mul_nonpos_right hcard_mul hcard_pos
      have hR_rew : R i =
          (∑ s : ι → A, σ.weights s * if s i = a then G.cost i s else 0) -
          (∑ s : ι → A, σ.weights s * if s i = a then G.cost i (update s i b) else 0) := by
        dsimp only [R]
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun s _ => by
          have : σ.weights s = w s := by simp [σ]
          rw [this]
          split_ifs <;> ring
      linarith
    · rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
      have hsum_obj : ∑ s : ι → A, σ.weights s * obj s = ∑ h, q h * obj (repProfile h) := by
        calc ∑ s : ι → A, σ.weights s * obj s
            = ∑ s : ι → A, w s * obj (repProfile (profileSym s)) :=
              sum_congr rfl fun s _ => by
                have : σ.weights s = w s := by simp [σ]
                rw [this, hobj_fiber s]
          _ = ∑ h, q h * obj (repProfile h) := hw_sum_fiber (fun h => obj (repProfile h))
      rw [hsum_obj]
      exact hq_obj

end SymmetricCompactLP

/-! ### Shared averaging and maximum-independent-set helpers -/

section HardnessHelpers

open Cslib.Complexity

/-- If the expectation of `f` under a simplex distribution `σ` is at most `T`, then some point `s`
attains `f s ≤ T`. -/
private theorem exists_le_of_sum_le {X : Type*} [Finite X] (σ : Convexity.StdSimplex ℝ X)
    (f : X → ℝ) {T : ℝ} (hle : σ.weights.sum (fun s w => w * f s) ≤ T) : ∃ s, f s ≤ T := by
  have := Fintype.ofFinite X
  by_contra! hgt
  have h1 : T < σ.weights.sum (fun s w => w * f s) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
    obtain ⟨s₀, hs₀⟩ : ∃ s₀, 0 < σ.weights s₀ := by
      by_contra! h0
      have htot := σ.total_of_fintype
      have : ∑ s, σ.weights s = 0 :=
        sum_eq_zero fun s _ => le_antisymm (h0 s) (σ.weights_nonneg s)
      linarith
    calc T = ∑ s, σ.weights s * T := by rw [← sum_mul, σ.total_of_fintype, one_mul]
      _ < ∑ s, σ.weights s * f s :=
          sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (hgt s).le (σ.weights_nonneg s))
            ⟨s₀, mem_univ s₀, mul_lt_mul_of_pos_left (hgt s₀) hs₀⟩
  linarith

/-- If the expectation of `f` under a simplex distribution `σ` is at least `T`, then some point `s`
attains `T ≤ f s`. -/
private theorem exists_ge_of_le_sum {X : Type*} [Finite X] (σ : Convexity.StdSimplex ℝ X)
    (f : X → ℝ) {T : ℝ} (hge : T ≤ σ.weights.sum (fun s w => w * f s)) : ∃ s, T ≤ f s := by
  have := Fintype.ofFinite X
  have hle : σ.weights.sum (fun s w => w * (-f s)) ≤ -T := by
    rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _)] at hge ⊢
    simp only [mul_neg, sum_neg_distrib]
    linarith
  obtain ⟨s, hs⟩ := exists_le_of_sum_le σ (fun s => -f s) hle
  exact ⟨s, by linarith⟩

/-- Indexing `G.distinctVertices` by `Fin n` (with `n = G.distinctVertices.length`) is injective
and lands in `G.vertices`. -/
private theorem distinctVertices_getD_inj {G : Graph} {n : ℕ} (hn : n = G.distinctVertices.length) :
    Function.Injective fun i : Fin n => G.distinctVertices.getD i.val 0 := by
  intro i₁ i₂ h
  dsimp only at h
  have h1 : i₁.val < G.distinctVertices.length := by have := i₁.isLt; omega
  have h2 : i₂.val < G.distinctVertices.length := by have := i₂.isLt; omega
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
    Option.getD_some, Option.getD_some] at h
  exact Fin.ext ((List.Nodup.getElem_inj_iff G.nodup_distinctVertices).1 h)

private theorem distinctVertices_getD_mem {G : Graph} {n : ℕ} (hn : n = G.distinctVertices.length)
    (i : Fin n) : G.distinctVertices.getD i.val 0 ∈ G.vertices := by
  have hi : i.val < G.distinctVertices.length := by have := i.isLt; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact Graph.mem_distinctVertices.1 (List.getElem_mem hi)

/-- Maximality of a maximum independent set: every vertex outside `S_max` has a neighbor in
`S_max`. -/
private theorem exists_adj_mem_of_isNIndepSet_indepNum {G : Graph}
    {S_max : Finset {v // v ∈ G.vertices}} (hS_max : G.induced.IsNIndepSet G.indepNum S_max)
    {u : {v // v ∈ G.vertices}} (hu : u ∉ S_max) :
    ∃ v ∈ S_max, G.induced.Adj u v := by
  classical
  by_contra! hno
  have hins : G.induced.IsNIndepSet (G.indepNum + 1) (insert u S_max) := by
    refine ⟨?_, by rw [card_insert_of_notMem hu, hS_max.card_eq]⟩
    intro x hx y hy hxy hadj
    simp only [coe_insert, Set.mem_insert_iff] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact hxy rfl
    · exact hno y hy hadj
    · exact hno x hx hadj.symm
    · exact hS_max.isIndepSet hx hy hxy hadj
  have hins_mem : (⟨G, G.indepNum + 1⟩ : IndependentSetInstance) ∈ IndependentSet :=
    ⟨insert u S_max, hins⟩
  have := Graph.le_indepNum_iff.2 hins_mem
  omega

end HardnessHelpers

/-! ### 2. `NP`-hardness of optimal correlated equilibrium in atomic congestion games -/

section CongestionHardness

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

/-- Decision instance for minimum-social-cost correlated equilibrium in an explicit atomic
congestion game (`CongestionCode`, [Papadimitriou2007], Theorem 2.7, p. 49). -/
@[ext]
structure CongestionCorrelatedCostInstance where
  /-- The explicitly encoded atomic congestion game. -/
  game : CongestionCode
  /-- Binary upper bound on expected social cost. -/
  costBound : ℕ
  deriving DecidableEq

/-- Framed `encCongestion` followed by binary threshold `encNat`. -/
enc_structure encCongestionCorrelatedCostInstance : CongestionCorrelatedCostInstance where
  game : encCongestion,
  costBound : encNat

attribute [fun_prop] encCongestionCorrelatedCostInstance_game_polyTime
  encCongestionCorrelatedCostInstance_costBound_polyTime
  encCongestionCorrelatedCostInstance_mk_polyTime

/-- **Optimal correlated equilibrium (minimum social cost) in atomic congestion games**: the
instances `(c, B)` whose congestion game `c.toGame` admits a correlated equilibrium with expected
social cost at most `B` ([Papadimitriou2007], Theorem 2.7, p. 49). -/
@[expose] def CongestionHasCorrelatedCostLe : Set CongestionCorrelatedCostInstance :=
  {x | ∃ σ : Convexity.StdSimplex ℝ
        (∀ i : Fin x.game.players, Fin (x.game.numStrategies i)),
      x.game.toGame.toCostGame.IsCorrelatedEquilibrium σ ∧
      σ.weights.sum (fun s w => w * x.game.toGame.toCostGame.socialCost s) ≤ x.costBound}

/-- Undirected simple edge list of `G` indexed by distinct-vertex positions `i < j < n`. -/
private def indepEdgePairs (G : Graph) : List (ℕ × ℕ) :=
  let vs := G.distinctVertices
  (List.range vs.length).flatMap fun i =>
    ((List.range vs.length).filter fun j =>
      decide (i < j) && G.adjBool (vs.getD i 0) (vs.getD j 0)).map fun j => (i, j)

/-- Fixed NO-instance for `CongestionHasCorrelatedCostLe`: 1 player with 1 strategy using resource
`0` of cost `1`, and threshold `0`. -/
private def congestionNoInstance : CongestionCorrelatedCostInstance :=
  ⟨⟨[[[0]]], [[1]]⟩, 0⟩

/-- Reduction from `IndependentSet` to `CongestionHasCorrelatedCostLe`:
each of the `n` distinct vertices is a player with strategy `0` ("in", taking all incident edge
resources with latency `[0, 2]`) and strategy `1` ("out", taking its private opt-out resource with
latency `[1]`), with target social cost `n - m`. -/
def indepSetToCongestionCE (x : IndependentSetInstance) : CongestionCorrelatedCostInstance :=
  let vs := x.graph.distinctVertices
  let n := vs.length
  if x.m ≤ n then
    let es := indepEdgePairs x.graph
    let eLen := es.length
    let playerStrats : List (List (List ℕ)) :=
      (List.range n).map fun i =>
        [ (List.range eLen).filter (fun e =>
              let p := es.getD e (0, 0)
              decide (p.1 = i) || decide (p.2 = i)),
          [eLen + i] ]
    let costTabs : List (List ℕ) :=
      List.replicate eLen [0, 2] ++ List.replicate n [1]
    ⟨⟨playerStrats, costTabs⟩, n - x.m⟩
  else
    congestionNoInstance

private theorem congestionNoInstance_notMem :
    congestionNoInstance ∉ CongestionHasCorrelatedCostLe := by
  rintro ⟨σ, -, hle⟩
  have hpl : congestionNoInstance.game.players = 1 := by
    simp [congestionNoInstance, CongestionCode.players_def]
  have hres_n : congestionNoInstance.game.resources = 1 := by
    simp [congestionNoInstance, CongestionCode.resources_def]
  have hns : congestionNoInstance.game.numStrategies 0 = 1 := by
    simp [congestionNoInstance, CongestionCode.numStrategies_def, CongestionCode.strategies_def]
  have hcost_one : ∀ s : (∀ i : Fin congestionNoInstance.game.players,
      Fin (congestionNoInstance.game.numStrategies i)),
      congestionNoInstance.game.toGame.toCostGame.socialCost s = 1 := by
    intro s
    let i₀ : Fin congestionNoInstance.game.players := ⟨0, by omega⟩
    let e₀ : Fin congestionNoInstance.game.resources := ⟨0, by omega⟩
    have hi_uniq : ∀ i : Fin congestionNoInstance.game.players, i = i₀ := fun i =>
      Fin.ext (by have := i.isLt; omega)
    have he_uniq : ∀ e : Fin congestionNoInstance.game.resources, e = e₀ := fun e =>
      Fin.ext (by have := e.isLt; omega)
    have hs0 : (s i₀).val = 0 := by
      have hlt := (s i₀).isLt
      change (s i₀).val < congestionNoInstance.game.numStrategies 0 at hlt
      omega
    have hres_eq : congestionNoInstance.game.toGame.resources i₀ (s i₀) = {e₀} := by
      ext e
      rw [he_uniq e, CongestionCode.toGame_resources]
      simp only [mem_filter, mem_univ, true_and, mem_singleton, iff_true]
      rw [hs0]
      change 0 ∈ congestionNoInstance.game.strategy 0 0
      simp [congestionNoInstance, CongestionCode.strategy_def, CongestionCode.strategies_def]
    have hload : congestionNoInstance.game.toGame.load s e₀ = 1 := by
      unfold CongestionGame.load
      have hfilt : (univ.filter fun i : Fin congestionNoInstance.game.players =>
          e₀ ∈ congestionNoInstance.game.toGame.resources i (s i)) = {i₀} := by
        ext i
        rw [hi_uniq i]
        simp only [mem_filter, mem_univ, true_and, mem_singleton, hres_eq]
      rw [hfilt, card_singleton]
    have hsum_i : ∑ i : Fin congestionNoInstance.game.players,
        congestionNoInstance.game.toGame.toCostGame.cost i s =
        congestionNoInstance.game.toGame.toCostGame.cost i₀ s := by
      rw [Fintype.sum_eq_single i₀ fun i hi => absurd (hi_uniq i) hi]
    rw [CostGame.socialCost, hsum_i, CongestionGame.toCostGame_cost, hres_eq, sum_singleton, hload]
    rw [CongestionCode.toGame_latency]
    change (((congestionNoInstance.game.costs 0).getD 0 0 : ℕ) : ℝ) = 1
    simp [congestionNoInstance, CongestionCode.costs_def]
  have hsum : σ.weights.sum (fun s w =>
      w * congestionNoInstance.game.toGame.toCostGame.socialCost s) = 1 := by
    simp_rw [hcost_one, mul_one]
    exact σ.total
  have hbound0 : (congestionNoInstance.costBound : ℝ) = 0 := by simp [congestionNoInstance]
  linarith

private theorem mem_indepEdgePairs_iff {G : Graph} {p : ℕ × ℕ} :
    p ∈ indepEdgePairs G ↔
      p.1 < G.distinctVertices.length ∧ p.2 < G.distinctVertices.length ∧ p.1 < p.2 ∧
        G.toSimpleGraph.Adj (G.distinctVertices.getD p.1 0) (G.distinctVertices.getD p.2 0) := by
  simp only [indepEdgePairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff]
  constructor
  · rintro ⟨i, hi, j, ⟨hj, hij, hadj⟩, rfl⟩
    exact ⟨hi, hj, hij, hadj⟩
  · rintro ⟨hi, hj, hij, hadj⟩
    exact ⟨p.1, hi, p.2, ⟨hj, hij, hadj⟩, rfl⟩

private theorem nodup_indepEdgePairs (G : Graph) : (indepEdgePairs G).Nodup := by
  unfold indepEdgePairs
  refine List.nodup_flatMap.2 ⟨fun i _ => ?_, ?_⟩
  · exact ((List.nodup_range.filter _).map fun j₁ j₂ h => (Prod.mk.inj h).2)
  · rw [List.pairwise_iff_getElem]
    intro a b ha hb hab p hp₁ hp₂
    simp only [List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq] at hp₁ hp₂
    obtain ⟨j₁, -, rfl⟩ := hp₁
    obtain ⟨j₂, -, heq⟩ := hp₂
    have h1 := (Prod.mk.inj heq).1
    simp only [List.getElem_range] at h1
    omega

/-- Correctness of `indepSetToCongestionCE`: `x ∈ IndependentSet ↔ indepSetToCongestionCE x ∈
CongestionHasCorrelatedCostLe`. -/
theorem indepSetToCongestionCE_mem_iff (x : IndependentSetInstance) :
    indepSetToCongestionCE x ∈ CongestionHasCorrelatedCostLe ↔ x ∈ IndependentSet := by
  set G := x.graph
  set vs := G.distinctVertices
  set n := vs.length
  by_cases hmn : x.m ≤ n
  · set es := indepEdgePairs G
    set eLen := es.length
    set y := indepSetToCongestionCE x
    have hy_eq : y = ⟨⟨
        (List.range n).map fun i =>
          [ (List.range eLen).filter (fun e =>
                let p := es.getD e (0, 0)
                decide (p.1 = i) || decide (p.2 = i)),
            [eLen + i] ],
        List.replicate eLen [0, 2] ++ List.replicate n [1]⟩, n - x.m⟩ := by
      simp [y, indepSetToCongestionCE, hmn, vs, n, es, eLen, G]
    have hplayers : y.game.players = n := by simp [hy_eq, CongestionCode.players_def]
    have hres_count : y.game.resources = eLen + n := by simp [hy_eq, CongestionCode.resources_def]
    have hnumStrat (i : Fin y.game.players) : y.game.numStrategies i = 2 := by
      have hi : i.val < n := by have := i.isLt; omega
      simp [hy_eq, CongestionCode.numStrategies_def, CongestionCode.strategies_def, hi]
    have hstrat0 (i : Fin y.game.players) :
        y.game.strategy i 0 =
          (List.range eLen).filter (fun e =>
            let p := es.getD e (0, 0)
            decide (p.1 = i.val) || decide (p.2 = i.val)) := by
      have hi : i.val < n := by have := i.isLt; omega
      simp [hy_eq, CongestionCode.strategy_def, CongestionCode.strategies_def, hi]
    have hstrat1 (i : Fin y.game.players) : y.game.strategy i 1 = [eLen + i.val] := by
      have hi : i.val < n := by have := i.isLt; omega
      simp [hy_eq, CongestionCode.strategy_def, CongestionCode.strategies_def, hi]
    have hcost_tabs : y.game.costTables =
        List.replicate eLen [0, 2] ++ List.replicate n [1] := by rw [hy_eq]
    have hcost_edge (e : Fin y.game.resources) (he : e.val < eLen) :
        y.game.costs e.val = [0, 2] := by
      rw [CongestionCode.costs_def, hcost_tabs, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simp [he]), List.getElem?_replicate]
      simp [he]
    have hcost_opt (e : Fin y.game.resources) (he : eLen ≤ e.val) :
        y.game.costs e.val = [1] := by
      have hlt : e.val - eLen < n := by have := e.isLt; omega
      rw [CongestionCode.costs_def, hcost_tabs, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by simp [he]), List.length_replicate, List.getElem?_replicate]
      simp [hlt]
    -- Helper: for any profile `s`, classify player choices (`s i = 0` is "IN", `s i = 1` is "OUT").
    have hchoice (s : ∀ i : Fin y.game.players, Fin (y.game.numStrategies i))
        (i : Fin y.game.players) : (s i).val = 0 ∨ (s i).val = 1 := by
      have h1 := (s i).isLt
      have h2 := hnumStrat i
      omega
    -- Load of an edge resource `e < eLen` with endpoints `(a, b) = es[e]`.
    have hload_edge (s : ∀ i : Fin y.game.players, Fin (y.game.numStrategies i))
        (e : Fin y.game.resources) (he : e.val < eLen) :
        let p := es[e.val]'he
        have hp := mem_indepEdgePairs_iff.1 (List.getElem_mem he)
        y.game.toGame.load s e =
          (if (s ⟨p.1, by rw [hplayers]; exact hp.1⟩).val = 0 then 1 else 0) +
          (if (s ⟨p.2, by rw [hplayers]; exact hp.2.1⟩).val = 0 then 1 else 0) := by
      intro p hp
      set i₁ : Fin y.game.players := ⟨p.1, by rw [hplayers]; exact hp.1⟩
      set i₂ : Fin y.game.players := ⟨p.2, by rw [hplayers]; exact hp.2.1⟩
      have hne : i₁ ≠ i₂ := fun h => by
        have hval : p.1 = p.2 := by simpa [i₁, i₂] using congrArg Fin.val h
        exact absurd hval hp.2.2.1.ne
      unfold CongestionGame.load
      rw [Finset.card_filter]
      have hmem (i : Fin y.game.players) :
          (e ∈ y.game.toGame.resources i (s i)) ↔
            (s i).val = 0 ∧ (i = i₁ ∨ i = i₂) := by
        simp only [CongestionCode.toGame_resources, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hchoice s i with hs0 | hs1
        · rw [hs0, hstrat0 i]
          simp only [List.mem_filter, List.mem_range, Bool.or_eq_true, decide_eq_true_eq, he,
            true_and, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he, Option.getD_some]
          constructor
          · rintro (h | h)
            · exact Or.inl (Fin.ext h.symm)
            · exact Or.inr (Fin.ext h.symm)
          · rintro (rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr rfl
        · rw [hs1, hstrat1 i]
          simp only [List.mem_singleton, one_ne_zero, false_and, iff_false]
          omega
      have hsum_eq : (∑ i : Fin y.game.players,
            if e ∈ y.game.toGame.resources i (s i) then 1 else 0) =
          ∑ i : Fin y.game.players,
            if i = i₁ ∨ i = i₂ then (if (s i).val = 0 then 1 else 0) else 0 :=
        sum_congr rfl fun i _ => by
          by_cases h : e ∈ y.game.toGame.resources i (s i)
          · obtain ⟨hs0, hor⟩ := (hmem i).1 h
            simp [h, hs0, hor]
          · have h' := mt (hmem i).2 h
            by_cases hor : i = i₁ ∨ i = i₂
            · have hs0 : (s i).val ≠ 0 := fun hs => h' ⟨hs, hor⟩
              simp [h, hor, hs0]
            · simp [h, hor]
      rw [hsum_eq, ← sum_filter]
      have hfilt : (univ.filter fun i : Fin y.game.players => i = i₁ ∨ i = i₂) = {i₁, i₂} := by
        ext i; simp
      rw [hfilt, sum_pair hne]
    -- Load of an opt-out resource `e = eLen + i`.
    have hload_opt (s : ∀ i : Fin y.game.players, Fin (y.game.numStrategies i))
        (i : Fin y.game.players) :
        let e : Fin y.game.resources := ⟨eLen + i.val, by have := i.isLt; omega⟩
        y.game.toGame.load s e = if (s i).val = 1 then 1 else 0 := by
      intro e
      unfold CongestionGame.load
      rw [Finset.card_filter]
      have hmem (j : Fin y.game.players) :
          (e ∈ y.game.toGame.resources j (s j)) ↔ j = i ∧ (s i).val = 1 := by
        simp only [CongestionCode.toGame_resources, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hchoice s j with hs0 | hs1
        · rw [hs0, hstrat0 j]
          simp only [List.mem_filter, List.mem_range, e]
          constructor
          · rintro ⟨hlt, -⟩; omega
          · rintro ⟨rfl, h1⟩; omega
        · rw [hs1, hstrat1 j]
          simp only [List.mem_singleton, e]
          constructor
          · intro h
            have hji : j = i := Fin.ext (by omega)
            exact ⟨hji, hji ▸ hs1⟩
          · rintro ⟨rfl, -⟩; rfl
      have hsum : (∑ j : Fin y.game.players,
            if e ∈ y.game.toGame.resources j (s j) then 1 else 0) =
          ∑ j : Fin y.game.players, if j = i then (if (s i).val = 1 then 1 else 0) else 0 :=
        sum_congr rfl fun j _ => by
          by_cases h : e ∈ y.game.toGame.resources j (s j)
          · obtain ⟨rfl, hs1⟩ := (hmem j).1 h
            simp [h, hs1]
          · by_cases hji : j = i
            · subst hji
              have hs1 : (s j).val ≠ 1 := fun hs => h ((hmem j).2 ⟨rfl, hs⟩)
              simp [h, hs1]
            · simp [h, hji]
      rw [hsum, sum_ite_eq']
      simp
    -- Exact social-cost formula for every profile `s`: `(n - |I|) + 4 * |bad|`.
    have hsocial (s : ∀ i : Fin y.game.players, Fin (y.game.numStrategies i)) :
        let I : Finset (Fin y.game.players) := univ.filter fun i => (s i).val = 0
        let bad : Finset (Fin eLen) := univ.filter fun e =>
          let p := es[e.val]'e.isLt
          have hp := mem_indepEdgePairs_iff.1 (List.getElem_mem e.isLt)
          (s ⟨p.1, by rw [hplayers]; exact hp.1⟩).val = 0 ∧
            (s ⟨p.2, by rw [hplayers]; exact hp.2.1⟩).val = 0
        y.game.toGame.toCostGame.socialCost s =
          ((n - I.card : ℕ) : ℝ) + 4 * (bad.card : ℝ) := by
      intro I bad
      rw [CongestionGame.socialCost_toCostGame]
      -- Split sum over `Fin y.game.resources` into edge (`< eLen`) and opt-out (`≥ eLen`).
      let resEquiv : Fin eLen ⊕ Fin y.game.players ≃ Fin y.game.resources :=
        (Equiv.sumCongr (Equiv.refl (Fin eLen)) (finCongr hplayers)).trans
          (finSumFinEquiv.trans (finCongr hres_count.symm))
      rw [← Equiv.sum_comp resEquiv, Fintype.sum_sum_type]
      have hedge_sum : ∑ e : Fin eLen,
            (y.game.toGame.load s (resEquiv (Sum.inl e)) : ℝ) *
              y.game.toGame.latency (resEquiv (Sum.inl e))
                (y.game.toGame.load s (resEquiv (Sum.inl e))) =
          4 * (bad.card : ℝ) := by
        have hterm (e : Fin eLen) :
            (y.game.toGame.load s (resEquiv (Sum.inl e)) : ℝ) *
              y.game.toGame.latency (resEquiv (Sum.inl e))
                (y.game.toGame.load s (resEquiv (Sum.inl e))) =
            if e ∈ bad then (4 : ℝ) else 0 := by
          have hval : (resEquiv (Sum.inl e)).val = e.val := by simp [resEquiv]
          have hlt : (resEquiv (Sum.inl e)).val < eLen := by omega
          have hld_raw := hload_edge s (resEquiv (Sum.inl e)) hlt
          set p := es[e.val]'e.isLt
          have hp := mem_indepEdgePairs_iff.1 (List.getElem_mem e.isLt)
          have hld : y.game.toGame.load s (resEquiv (Sum.inl e)) =
              (if (s ⟨p.1, by rw [hplayers]; exact hp.1⟩).val = 0 then 1 else 0) +
              (if (s ⟨p.2, by rw [hplayers]; exact hp.2.1⟩).val = 0 then 1 else 0) := by
            have hpeq1 : (⟨(es[(resEquiv (Sum.inl e)).val]'hlt).1,
                Nat.lt_of_lt_of_eq (mem_indepEdgePairs_iff.1 (List.getElem_mem hlt)).1
                  hplayers.symm⟩ :
                Fin y.game.players) = ⟨p.1, by rw [hplayers]; exact hp.1⟩ :=
              Fin.ext (by simp [p, hval])
            have hpeq2 : (⟨(es[(resEquiv (Sum.inl e)).val]'hlt).2,
                Nat.lt_of_lt_of_eq (mem_indepEdgePairs_iff.1 (List.getElem_mem hlt)).2.1
                  hplayers.symm⟩ :
                Fin y.game.players) = ⟨p.2, by rw [hplayers]; exact hp.2.1⟩ :=
              Fin.ext (by simp [p, hval])
            dsimp only at hld_raw
            have hs1 : (s ⟨(es[(resEquiv (Sum.inl e)).val]'hlt).1,
                Nat.lt_of_lt_of_eq (mem_indepEdgePairs_iff.1 (List.getElem_mem hlt)).1
                  hplayers.symm⟩).val = (s ⟨p.1, by rw [hplayers]; exact hp.1⟩).val :=
              congrArg (fun i => (s i).val) hpeq1
            have hs2 : (s ⟨(es[(resEquiv (Sum.inl e)).val]'hlt).2,
                Nat.lt_of_lt_of_eq (mem_indepEdgePairs_iff.1 (List.getElem_mem hlt)).2.1
                  hplayers.symm⟩).val = (s ⟨p.2, by rw [hplayers]; exact hp.2.1⟩).val :=
              congrArg (fun i => (s i).val) hpeq2
            rw [hs1, hs2] at hld_raw
            exact hld_raw
          have hlat (k : ℕ) :
              y.game.toGame.latency (resEquiv (Sum.inl e)) k =
                (([0, 2] : List ℕ).getD (k - 1) 0 : ℝ) := by
            simp only [CongestionCode.toGame_latency, hcost_edge _ hlt]
          rw [hlat, hld]
          by_cases h1 : (s ⟨p.1, by rw [hplayers]; exact hp.1⟩).val = 0 <;>
            by_cases h2 : (s ⟨p.2, by rw [hplayers]; exact hp.2.1⟩).val = 0
          · have hmem : e ∈ bad := mem_filter.2 ⟨mem_univ e, h1, h2⟩
            simp only [h1, h2, ↓reduceIte, hmem]
            norm_num
          · have hmem : e ∉ bad := by simp [bad, p, h1, h2]
            simp only [h1, h2, ↓reduceIte, hmem]
            norm_num
          · have hmem : e ∉ bad := by simp [bad, p, h1, h2]
            simp only [h1, h2, ↓reduceIte, hmem]
            norm_num
          · have hmem : e ∉ bad := by simp [bad, p, h1, h2]
            simp only [h1, h2, ↓reduceIte, hmem]
            norm_num
        simp_rw [hterm]
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        have : (univ.filter fun e : Fin eLen => e ∈ bad) = bad := by ext e; simp
        rw [this]; ring
      have hopt_sum : ∑ i : Fin y.game.players,
            (y.game.toGame.load s (resEquiv (Sum.inr i)) : ℝ) *
              y.game.toGame.latency (resEquiv (Sum.inr i))
                (y.game.toGame.load s (resEquiv (Sum.inr i))) =
          ((n - I.card : ℕ) : ℝ) := by
        have hterm (i : Fin y.game.players) :
            (y.game.toGame.load s (resEquiv (Sum.inr i)) : ℝ) *
              y.game.toGame.latency (resEquiv (Sum.inr i))
                (y.game.toGame.load s (resEquiv (Sum.inr i))) =
            if (s i).val = 1 then (1 : ℝ) else 0 := by
          have heq : resEquiv (Sum.inr i) =
              ⟨eLen + i.val,
                by rw [hres_count, ← hplayers]; exact Nat.add_lt_add_left i.isLt eLen⟩ := by
            ext; simp [resEquiv]
          have hge : eLen ≤ (resEquiv (Sum.inr i)).val := by
            rw [heq]; exact Nat.le_add_right eLen i.val
          have hld := hload_opt s i
          rw [← heq] at hld
          have hlat (k : ℕ) :
              y.game.toGame.latency (resEquiv (Sum.inr i)) k =
                (([1] : List ℕ).getD (k - 1) 0 : ℝ) := by
            simp only [CongestionCode.toGame_latency, hcost_opt _ hge]
          rw [hlat, hld]
          by_cases h1 : (s i).val = 1 <;> simp [h1]
        simp_rw [hterm]
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        have hcomp : (univ.filter fun i : Fin y.game.players => (s i).val = 1) = univ \ I := by
          ext i
          simp only [mem_filter, mem_univ, true_and, mem_sdiff, I]
          rcases hchoice s i with h0' | h1' <;> simp [*]
        have hcard_u : (univ : Finset (Fin y.game.players)).card = n := by
          rw [card_univ, Fintype.card_fin, hplayers]
        rw [hcomp, card_sdiff_of_subset (subset_univ I), hcard_u]
      rw [hedge_sum, hopt_sum, add_comm]
    -- Now prove both directions of `y ∈ CongestionHasCorrelatedCostLe ↔ x ∈ IndependentSet`.
    constructor
    · rintro ⟨σ, -, hle⟩
      have hbound : σ.weights.sum (fun s w => w * y.game.toGame.toCostGame.socialCost s) ≤
          ((n - x.m : ℕ) : ℝ) := by
        simpa [hy_eq] using hle
      -- By averaging, some pure profile `s` has `socialCost s ≤ n - x.m`.
      obtain ⟨s, hs_le⟩ :=
        exists_le_of_sum_le σ (fun s => y.game.toGame.toCostGame.socialCost s) hbound
      let I : Finset (Fin y.game.players) := univ.filter fun i => (s i).val = 0
      let bad : Finset (Fin eLen) := univ.filter fun e =>
        let p := es[e.val]'e.isLt
        have hp := mem_indepEdgePairs_iff.1 (List.getElem_mem e.isLt)
        (s ⟨p.1, by rw [hplayers]; exact hp.1⟩).val = 0 ∧
          (s ⟨p.2, by rw [hplayers]; exact hp.2.1⟩).val = 0
      have hs_eq := hsocial s
      dsimp only at hs_eq
      rw [hs_eq] at hs_le
      -- Delete first endpoint of each bad edge to obtain an independent set `I' ⊆ I`.
      let badLeft : Finset (Fin y.game.players) := bad.image fun e =>
        ⟨(es[e.val]'e.isLt).1, by
          rw [hplayers]; exact (mem_indepEdgePairs_iff.1 (List.getElem_mem e.isLt)).1⟩
      let I' : Finset (Fin y.game.players) := I \ badLeft
      have hI'_card : x.m ≤ I'.card := by
        have hI_le : I.card ≤ n := by
          have := I.card_le_univ
          simpa [Fintype.card_fin, hplayers] using this
        have hnat : (n - I.card) + 4 * bad.card ≤ n - x.m := by exact_mod_cast hs_le
        have hbl : badLeft.card ≤ bad.card := card_image_le
        have hsdiff : I.card - badLeft.card ≤ I'.card := le_card_sdiff badLeft I
        omega
      -- Map `I'` to declared vertices `V[i]` and verify independence.
      let S_vert : Finset ℕ := I'.image fun i => vs.getD i.val 0
      have hinj : Function.Injective fun i : Fin y.game.players => vs.getD i.val 0 :=
        distinctVertices_getD_inj hplayers
      have hS_sub : ∀ v ∈ S_vert, v ∈ G.vertices := fun v hv => by
        obtain ⟨i, -, rfl⟩ := mem_image.1 hv
        exact distinctVertices_getD_mem hplayers i
      have hbad_of_lt : ∀ {a b : Fin y.game.players}, a ∈ I' → b ∈ I' → a.val < b.val →
          G.toSimpleGraph.Adj (vs.getD a.val 0) (vs.getD b.val 0) → False := by
        intro a b ha hb hlt hadj
        have ha_lt : a.val < n := by rw [← hplayers]; exact a.isLt
        have hb_lt : b.val < n := by rw [← hplayers]; exact b.isLt
        have hmem : (a.val, b.val) ∈ es := mem_indepEdgePairs_iff.2 ⟨ha_lt, hb_lt, hlt, hadj⟩
        obtain ⟨e, he, heq⟩ := List.getElem_of_mem hmem
        have he_bad : (⟨e, he⟩ : Fin eLen) ∈ bad := by
          refine mem_filter.2 ⟨mem_univ _, ?_, ?_⟩
          · have hf1 : (⟨(es[e]'he).1, by
                rw [hplayers]; exact (mem_indepEdgePairs_iff.1 (List.getElem_mem he)).1⟩ :
                Fin y.game.players) = a := Fin.ext (by simp [heq])
            rw [hf1]; exact (mem_filter.1 (mem_sdiff.1 ha).1).2
          · have hf2 : (⟨(es[e]'he).2, by
                rw [hplayers]; exact (mem_indepEdgePairs_iff.1 (List.getElem_mem he)).2.1⟩ :
                Fin y.game.players) = b := Fin.ext (by simp [heq])
            rw [hf2]; exact (mem_filter.1 (mem_sdiff.1 hb).1).2
        exact (mem_sdiff.1 ha).2 (mem_image.2 ⟨⟨e, he⟩, he_bad, Fin.ext (by simp [heq])⟩)
      have hS_indep : G.toSimpleGraph.IsIndepSet (S_vert : Set ℕ) := by
        intro u hu v hv huv hadj
        obtain ⟨i₁, hi₁, rfl⟩ := mem_image.1 hu
        obtain ⟨i₂, hi₂, rfl⟩ := mem_image.1 hv
        have hne : i₁ ≠ i₂ := fun h =>
          huv (congrArg (fun i : Fin y.game.players => vs.getD i.val 0) h)
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
        · exact hbad_of_lt hi₁ hi₂ hlt hadj
        · exact hbad_of_lt hi₂ hi₁ hlt hadj.symm
      have hS_card : x.m ≤ S_vert.card := by
        rwa [card_image_of_injective _ hinj]
      obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hS_card
      exact mem_IndependentSet_iff.2 ⟨T, fun v hv => hS_sub v (hTS hv),
        ⟨hS_indep.mono (Finset.coe_subset.2 hTS), hTcard⟩⟩
    · intro hx
      -- Pick a maximum independent set of `G.induced` (maximal, size `G.indepNum ≥ x.m`).
      have hm_le : x.m ≤ G.indepNum := Graph.le_indepNum_iff.2 hx
      obtain ⟨S_max, hS_max⟩ := G.indepNum_mem_IndependentSet
      -- Pull `S_max : Finset {v // v ∈ G.vertices}` back to `Fin y.game.players`.
      let vOf (i : Fin y.game.players) : {v // v ∈ G.vertices} :=
        G.vertexEquiv ⟨i.val, by change i.val < n; rw [← hplayers]; exact i.isLt⟩
      let s_max : ∀ i : Fin y.game.players, Fin (y.game.numStrategies i) := fun i =>
        if vOf i ∈ S_max then ⟨0, by rw [hnumStrat i]; decide⟩
        else ⟨1, by rw [hnumStrat i]; decide⟩
      have hI_card : (univ.filter fun i : Fin y.game.players => (s_max i).val = 0).card =
          G.indepNum := by
        let e_pl : Fin y.game.players ≃ {v // v ∈ G.vertices} :=
          (finCongr hplayers).trans G.vertexEquiv
        have hfilt : (univ.filter fun i : Fin y.game.players => (s_max i).val = 0) =
            S_max.map e_pl.symm.toEmbedding := by
          ext i
          simp only [mem_filter, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding]
          have hv_eq : vOf i = e_pl i := rfl
          by_cases hm : vOf i ∈ S_max
          · simp only [s_max, hm, ↓reduceIte, true_iff]
            exact ⟨e_pl i, hv_eq ▸ hm, e_pl.symm_apply_apply i⟩
          · simp only [s_max, hm, ↓reduceIte, one_ne_zero, false_iff]
            rintro ⟨v, hv, rfl⟩
            exact hm (by simpa [hv_eq] using hv)
        rw [hfilt, card_map, hS_max.card_eq]
      have hbad_empty : ∀ e : Fin eLen,
          let p := es[e.val]'e.isLt
          have hp := mem_indepEdgePairs_iff.1 (List.getElem_mem e.isLt)
          ¬ ((s_max ⟨p.1, by rw [hplayers]; exact hp.1⟩).val = 0 ∧
             (s_max ⟨p.2, by rw [hplayers]; exact hp.2.1⟩).val = 0) := by
        intro e p hp ⟨h1, h2⟩
        have hm1 : vOf ⟨p.1, by rw [hplayers]; exact hp.1⟩ ∈ S_max := by
          by_contra hn; simp [s_max, hn] at h1
        have hm2 : vOf ⟨p.2, by rw [hplayers]; exact hp.2.1⟩ ∈ S_max := by
          by_contra hn; simp [s_max, hn] at h2
        have hadj : G.induced.Adj (vOf ⟨p.1, by rw [hplayers]; exact hp.1⟩)
            (vOf ⟨p.2, by rw [hplayers]; exact hp.2.1⟩) := by
          simpa only [Graph.induced_adj, vOf, Graph.vertexEquiv_apply] using hp.2.2.2
        exact hS_max.isIndepSet hm1 hm2 hadj.ne hadj
      -- Verify `s_max` is a pure Nash equilibrium of `y.game.toGame.toCostGame`.
      have hpure : y.game.toGame.toCostGame.IsPureNash s_max := by
        intro i a
        rcases eq_or_ne a (s_max i) with rfl | hne
        · rw [update_eq_self]
        -- Helper: cost of strategy `1` ("OUT") is always `1`.
        have hcost_out (s' : ∀ j : Fin y.game.players, Fin (y.game.numStrategies j))
            (h1 : (s' i).val = 1) : y.game.toGame.toCostGame.cost i s' = 1 := by
          simp only [CongestionGame.toCostGame_cost]
          let e_opt : Fin y.game.resources := ⟨eLen + i.val, by have := i.isLt; omega⟩
          have hres : y.game.toGame.resources i (s' i) = {e_opt} := by
            ext e
            simp only [CongestionCode.toGame_resources, mem_filter, mem_univ, true_and,
              mem_singleton, h1, hstrat1 i, List.mem_singleton, Fin.ext_iff, e_opt]
          rw [hres, sum_singleton]
          have hld : y.game.toGame.load s' e_opt = 1 := by
            have := hload_opt s' i
            simpa [e_opt, h1] using this
          have hge : eLen ≤ e_opt.val := by simp [e_opt]
          rw [hld]
          simp [CongestionCode.toGame_latency, hcost_opt e_opt hge]
        by_cases hm : vOf i ∈ S_max
        · -- `i ∈ S_max`: `s_max i = 0`, cost is `0`; deviating to `a = 1` costs `1`.
          have hsi0 : (s_max i).val = 0 := by simp [s_max, hm]
          have ha1 : a.val = 1 := by
            rcases hchoice (update s_max i a) i with h0 | h1
            · rw [update_self] at h0
              exact absurd (Fin.ext (h0.trans hsi0.symm)) hne
            · rwa [update_self] at h1
          have hcost0 : y.game.toGame.toCostGame.cost i s_max = 0 := by
            simp only [CongestionGame.toCostGame_cost]
            refine sum_eq_zero fun e he => ?_
            simp only [CongestionCode.toGame_resources, mem_filter, mem_univ, true_and, hsi0,
              hstrat0 i, List.mem_filter, List.mem_range] at he
            have hld := hload_edge s_max e he.1
            have hnb := hbad_empty ⟨e.val, he.1⟩
            have hld_le : y.game.toGame.load s_max e ≤ 1 := by
              rw [hld]
              dsimp only at hnb
              split_ifs at * <;> omega
            simp only [CongestionCode.toGame_latency, hcost_edge e he.1]
            have : y.game.toGame.load s_max e - 1 = 0 := by omega
            simp [this]
          rw [hcost0, hcost_out (update s_max i a) (by simpa using ha1)]
          norm_num
        · -- `i ∉ S_max`: `s_max i = 1`, cost is `1`; by maximality of `S_max`, `i` has a neighbor
          -- `j ∈ S_max`, so deviating to `a = 0` gives load `2` (cost `≥ 2`) on edge `{i, j}`.
          have hsi1 : (s_max i).val = 1 := by simp [s_max, hm]
          have ha0 : a.val = 0 := by
            rcases hchoice (update s_max i a) i with h0 | h1
            · rwa [update_self] at h0
            · rw [update_self] at h1
              exact absurd (Fin.ext (h1.trans hsi1.symm)) hne
          have hex_nbr : ∃ j : Fin y.game.players, vOf j ∈ S_max ∧
              G.induced.Adj (vOf i) (vOf j) := by
            obtain ⟨v, hv_mem, hadj⟩ := exists_adj_mem_of_isNIndepSet_indepNum hS_max hm
            let e_pl : Fin y.game.players ≃ {v // v ∈ G.vertices} :=
              (finCongr hplayers).trans G.vertexEquiv
            exact ⟨e_pl.symm v, by simpa [vOf, e_pl] using hv_mem, by simpa [vOf, e_pl] using hadj⟩
          obtain ⟨j, hj_mem, hij_adj⟩ := hex_nbr
          have hij_ne : i ≠ j := fun h => hij_adj.ne (congrArg vOf h)
          have h1lt : i.val < n := by have := i.isLt; omega
          have h2lt : j.val < n := by have := j.isLt; omega
          have hadj_raw : G.toSimpleGraph.Adj (vs.getD i.val 0) (vs.getD j.val 0) := by
            simpa only [Graph.induced_adj, vOf, Graph.vertexEquiv_apply] using hij_adj
          -- Find the edge resource `e_ij` joining `i` and `j`.
          have hex_edge : ∃ e : Fin y.game.resources, e.val < eLen ∧
              e ∈ y.game.toGame.resources i a ∧
              y.game.toGame.load (update s_max i a) e = 2 := by
            have hmem_pair : ∃ k : ℕ, ∃ hk : k < eLen,
                (es[k]'hk = (i.val, j.val)) ∨ (es[k]'hk = (j.val, i.val)) := by
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne) with hlt | hlt
              · have hmem : (i.val, j.val) ∈ es :=
                  mem_indepEdgePairs_iff.2 ⟨h1lt, h2lt, hlt, hadj_raw⟩
                obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hmem
                exact ⟨k, hk, Or.inl heq⟩
              · have hmem : (j.val, i.val) ∈ es :=
                  mem_indepEdgePairs_iff.2 ⟨h2lt, h1lt, hlt, hadj_raw.symm⟩
                obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hmem
                exact ⟨k, hk, Or.inr heq⟩
            obtain ⟨k, hk, hor⟩ := hmem_pair
            let e : Fin y.game.resources := ⟨k, by omega⟩
            have hsj0 : (s_max j).val = 0 := by simp [s_max, hj_mem]
            have hup_i : (update s_max i a i).val = 0 := by rw [update_self, ha0]
            have hup_j : (update s_max i a j).val = 0 := by rw [update_of_ne hij_ne.symm, hsj0]
            have hld := hload_edge (update s_max i a) e hk
            refine ⟨e, hk, ?_, ?_⟩
            · rw [CongestionCode.toGame_resources]
              simp only [mem_filter, mem_univ, true_and, ha0, hstrat0 i, List.mem_filter,
                List.mem_range, e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
                Option.getD_some, Bool.or_eq_true, decide_eq_true_eq]
              rcases hor with heq | heq
              · exact ⟨hk, Or.inl (by simp [heq])⟩
              · exact ⟨hk, Or.inr (by simp [heq])⟩
            · have hp1 : (update s_max i a ⟨(es[k]'hk).1, by
                  rw [hplayers]
                  exact (mem_indepEdgePairs_iff.1 (List.getElem_mem hk)).1⟩).val = 0 := by
                rcases hor with heq | heq
                · exact (congrArg (fun q => (update s_max i a q).val)
                    (Fin.ext (by simp [heq]) : _ = i)).trans hup_i
                · exact (congrArg (fun q => (update s_max i a q).val)
                    (Fin.ext (by simp [heq]) : _ = j)).trans hup_j
              have hp2 : (update s_max i a ⟨(es[k]'hk).2, by
                  rw [hplayers]
                  exact (mem_indepEdgePairs_iff.1 (List.getElem_mem hk)).2.1⟩).val = 0 := by
                rcases hor with heq | heq
                · exact (congrArg (fun q => (update s_max i a q).val)
                    (Fin.ext (by simp [heq]) : _ = j)).trans hup_j
                · exact (congrArg (fun q => (update s_max i a q).val)
                    (Fin.ext (by simp [heq]) : _ = i)).trans hup_i
              simpa only [e, hp1, hp2, ↓reduceIte] using hld
          obtain ⟨e_ij, he_lt, he_mem, he_load⟩ := hex_edge
          rw [hcost_out s_max hsi1, CongestionGame.toCostGame_cost, update_self]
          have hterm_ge : (2 : ℝ) ≤ y.game.toGame.latency e_ij
              (y.game.toGame.load (update s_max i a) e_ij) := by
            rw [he_load]
            simp [CongestionCode.toGame_latency, hcost_edge e_ij he_lt]
          have hnn_lat : ∀ e : Fin y.game.resources,
              0 ≤ y.game.toGame.latency e (y.game.toGame.load (update s_max i a) e) := fun e => by
            simp [CongestionCode.toGame_latency]
          calc (1 : ℝ) ≤ 2 := by norm_num
            _ ≤ y.game.toGame.latency e_ij (y.game.toGame.load (update s_max i a) e_ij) := hterm_ge
            _ ≤ ∑ e ∈ y.game.toGame.resources i a,
                  y.game.toGame.latency e (y.game.toGame.load (update s_max i a) e) :=
                single_le_sum (fun e _ => hnn_lat e) he_mem
      refine ⟨Convexity.StdSimplex.single s_max, hpure.isCorrelatedEquilibrium, ?_⟩
      rw [Convexity.StdSimplex.weights_single, Finsupp.sum_single_index (zero_mul _), one_mul]
      have hs_eq := hsocial s_max
      dsimp only at hs_eq
      have hbad0 : (univ.filter fun e : Fin eLen =>
          let p := es[e.val]'e.isLt
          have hp := mem_indepEdgePairs_iff.1 (List.getElem_mem e.isLt)
          (s_max ⟨p.1, by rw [hplayers]; exact hp.1⟩).val = 0 ∧
            (s_max ⟨p.2, by rw [hplayers]; exact hp.2.1⟩).val = 0) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun e _ => hbad_empty e
      rw [hs_eq, hI_card, hbad0, card_empty, Nat.cast_zero, mul_zero, add_zero]
      have hsub : n - G.indepNum ≤ n - x.m := Nat.sub_le_sub_left hm_le n
      simpa [hy_eq] using (Nat.cast_le (α := ℝ)).2 hsub
  · -- `x.m > n`: `x ∉ IndependentSet` and output is `congestionNoInstance`.
    have hy_no : indepSetToCongestionCE x = congestionNoInstance := by
      simp [indepSetToCongestionCE, hmn, vs, n, G]
    rw [hy_no]
    refine ⟨fun h => (congestionNoInstance_notMem h).elim, fun hx => ?_⟩
    have hle := Graph.le_card_of_mem_IndependentSet hx
    rw [← Graph.length_distinctVertices] at hle
    exact (hmn hle).elim

/-- `indepEdgePairs` is computable in polynomial time. -/
@[fun_prop]
private theorem computableInPolyTime_indepEdgePairs :
    ComputableInPolyTime indepEdgePairs encGraph (encList (encPair encUnary encUnary)) := by
  unfold indepEdgePairs
  fun_prop

/-- The reduction `indepSetToCongestionCE` is computable in polynomial time on a multi-tape Turing
machine. -/
@[fun_prop]
theorem computableInPolyTime_indepSetToCongestionCE :
    ComputableInPolyTime indepSetToCongestionCE
      encIndependentSetInstance encCongestionCorrelatedCostInstance := by
  have hvs : ComputableInPolyTime (fun x : IndependentSetInstance => x.graph.distinctVertices)
      encIndependentSetInstance (encList encNat) := by fun_prop
  have hnU :
      ComputableInPolyTime (fun x : IndependentSetInstance => x.graph.distinctVertices.length)
        encIndependentSetInstance encUnary := by fun_prop
  have hnB :
      ComputableInPolyTime (fun x : IndependentSetInstance => x.graph.distinctVertices.length)
        encIndependentSetInstance encNat := unary_to_binary.comp hnU
  have hmB : ComputableInPolyTime (fun x : IndependentSetInstance => x.m)
      encIndependentSetInstance encNat := by fun_prop
  have hcond : ComputableInPolyTime
      (fun x : IndependentSetInstance => decide (x.m ≤ x.graph.distinctVertices.length))
      encIndependentSetInstance encBool :=
    (bool_not.comp (binary_lt' hnB hmB)).of_enc_eq fun x => congrArg encBool <| by
      by_cases h : x.m ≤ x.graph.distinctVertices.length
      · simp [h]
      · simp [h]; omega
  have hsub : ComputableInPolyTime
      (fun x : IndependentSetInstance => x.graph.distinctVertices.length - x.m)
      encIndependentSetInstance encNat := binary_sub' hnB hmB
  have hes : ComputableInPolyTime (fun x : IndependentSetInstance => indepEdgePairs x.graph)
      encIndependentSetInstance (encList (encPair encUnary encUnary)) := by fun_prop
  have hstrats : ComputableInPolyTime
      (fun x : IndependentSetInstance =>
        let es := indepEdgePairs x.graph
        (List.range x.graph.distinctVertices.length).map fun i =>
          [ (List.range es.length).filter (fun e =>
                let p := es.getD e (0, 0)
                decide (p.1 = i) || decide (p.2 = i)),
            [es.length + i] ])
      encIndependentSetInstance (encList (encList (encList encUnary))) := by
    fun_prop
  have hcosts : ComputableInPolyTime
      (fun x : IndependentSetInstance =>
        List.replicate (indepEdgePairs x.graph).length [0, 2] ++
          List.replicate x.graph.distinctVertices.length [1])
      encIndependentSetInstance (encList (encList encNat)) := by
    fun_prop
  have hgame : ComputableInPolyTime
      (fun x : IndependentSetInstance =>
        (⟨let es := indepEdgePairs x.graph
          (List.range x.graph.distinctVertices.length).map fun i =>
            [ (List.range es.length).filter (fun e =>
                  let p := es.getD e (0, 0)
                  decide (p.1 = i) || decide (p.2 = i)),
              [es.length + i] ],
          List.replicate (indepEdgePairs x.graph).length [0, 2] ++
            List.replicate x.graph.distinctVertices.length [1]⟩ : CongestionCode))
      encIndependentSetInstance encCongestion :=
    encCongestion_mk_polyTime hstrats hcosts
  have hyes : ComputableInPolyTime
      (fun x : IndependentSetInstance =>
        (⟨⟨let es := indepEdgePairs x.graph
          (List.range x.graph.distinctVertices.length).map fun i =>
            [ (List.range es.length).filter (fun e =>
                  let p := es.getD e (0, 0)
                  decide (p.1 = i) || decide (p.2 = i)),
              [es.length + i] ],
          List.replicate (indepEdgePairs x.graph).length [0, 2] ++
            List.replicate x.graph.distinctVertices.length [1]⟩,
          x.graph.distinctVertices.length - x.m⟩ : CongestionCorrelatedCostInstance))
      encIndependentSetInstance encCongestionCorrelatedCostInstance :=
    encCongestionCorrelatedCostInstance_mk_polyTime hgame hsub
  exact (ite' hcond hyes (const congestionNoInstance)).of_enc_eq fun x => by
    dsimp only [indepSetToCongestionCE, Function.comp_apply]
    by_cases h : x.m ≤ x.graph.distinctVertices.length <;> simp [h]

/-- Polynomial-time many-one reduction `IndependentSet ≤ₚ CongestionHasCorrelatedCostLe`. -/
theorem polyTimeReducible_IndependentSet_CongestionHasCorrelatedCostLe :
    PolyTimeReducible encIndependentSetInstance encCongestionCorrelatedCostInstance
      IndependentSet CongestionHasCorrelatedCostLe :=
  ⟨indepSetToCongestionCE, computableInPolyTime_indepSetToCongestionCE,
    fun x => (indepSetToCongestionCE_mem_iff x).symm⟩

/-- **Finding a minimum-social-cost correlated equilibrium in atomic congestion games is
`NP`-hard** ([Papadimitriou2007], Section 2.7.2, Theorem 2.7, p. 49). -/
theorem CongestionHasCorrelatedCostLe_npHard :
    NPHard encCongestionCorrelatedCostInstance CongestionHasCorrelatedCostLe :=
  IndependentSet_npHard.trans polyTimeReducible_IndependentSet_CongestionHasCorrelatedCostLe

end CongestionHardness

/-! ### 3. `NP`-hardness of optimal correlated equilibrium in graphical games -/

section GraphicalHardness

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

/-- Little-endian binary index of a list of bits: `bitsToNat [b₀, b₁, …] = ∑ k, bₖ · 2ᵏ`. -/
def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

theorem bitsToNat_eq_one_iff (self : Bool) (nbrs : List Bool) :
    bitsToNat (self :: nbrs) = 1 ↔ self = true ∧ ∀ b ∈ nbrs, b = false := by
  have hzero (l : List Bool) : bitsToNat l = 0 ↔ ∀ b ∈ l, b = false := by
    induction l with
    | nil => simp [bitsToNat]
    | cons b bs ih =>
      cases b <;> simp [bitsToNat, ih]
  cases self
  · simp [bitsToNat]
  · simp [bitsToNat, hzero]

/-- An explicitly encoded **binary-action graphical game** ([Kearns2007], Definition 7.1, p. 162;
[Papadimitriou2007], Section 2.5.1, p. 40): each player `i < neighbors.length` has binary actions
`Bool`, a listed neighborhood `neighbors[i]`, and a local payoff table `payoffTables[i]` indexed by
`bitsToNat (selfAction :: neighborActions)` (out-of-range neighbor indices read as `false`, missing
table entries read as `0`). -/
@[ext]
structure BinaryGraphicalGameCode where
  /-- For each player `i`, its listed neighbor indices (symmetrized in `toGraphicalGame`). -/
  neighbors : List (List ℕ)
  /-- For each player `i`, its local payoff table of nonnegative integer payoffs. -/
  payoffTables : List (List ℕ)
  deriving DecidableEq

/-- Encoding of explicit binary-action graphical games: unary neighbor indices and binary natural
payoff entries. -/
enc_structure encBinaryGraphicalGame : BinaryGraphicalGameCode where
  neighbors : (encList (encList encUnary)),
  payoffTables : (encList (encList encNat))

attribute [fun_prop] encBinaryGraphicalGame_neighbors_polyTime
  encBinaryGraphicalGame_payoffTables_polyTime encBinaryGraphicalGame_mk_polyTime

namespace BinaryGraphicalGameCode

/-- Number of players in the graphical game code. -/
def numPlayers (c : BinaryGraphicalGameCode) : ℕ := c.neighbors.length

/-- The undirected interaction graph on `Fin c.numPlayers`, symmetrizing `neighbors`. -/
def interactionGraph (c : BinaryGraphicalGameCode) : SimpleGraph (Fin c.numPlayers) :=
  SimpleGraph.fromRel fun i j => j.val ∈ c.neighbors.getD i.val []

/-- The `Cslib.GameTheory.GraphicalGame` described by `c`: player `i`'s local payoff reads its own
action and the actions of its listed in-range neighbors from `ClosedNeighborhood`, indexing
`payoffTables[i]` by `bitsToNat`. -/
noncomputable def toGraphicalGame (c : BinaryGraphicalGameCode) :
    GraphicalGame (Fin c.numPlayers) (fun _ => Bool) where
  graph := c.interactionGraph
  localPayoff i u :=
    let nbrBits : List Bool := (c.neighbors.getD i.val []).map fun k =>
      if hk : k < c.numPlayers then
        if _hki : (⟨k, hk⟩ : Fin c.numPlayers) = i then u ⟨i, Or.inl rfl⟩
        else
          -- Only listed indices `k ∈ c.neighbors.getD i.val []` enter here; when `k ≠ i` they are
          -- adjacent in `c.interactionGraph`. Since `List.map` does not carry membership, look up
          -- via `dite` on `c.interactionGraph.Adj i ⟨k, hk⟩`.
          open Classical in
          if hadj : c.interactionGraph.Adj i ⟨k, hk⟩ then u ⟨⟨k, hk⟩, Or.inr hadj⟩ else false
      else false
    let idx := bitsToNat (u ⟨i, Or.inl rfl⟩ :: nbrBits)
    ((c.payoffTables.getD i.val []).getD idx 0 : ℝ)

/-- Every listed in-range neighbor `k ≠ i` of `i` is adjacent to `i` in `c.interactionGraph`, so
`toGraphicalGame` evaluates `payoff` by reading the exact global actions of `i` and its listed
neighbors. -/
theorem payoff_toGraphicalGame (c : BinaryGraphicalGameCode) (i : Fin c.numPlayers)
    (s : Fin c.numPlayers → Bool) :
    c.toGraphicalGame.payoff i s =
      ((c.payoffTables.getD i.val []).getD
        (bitsToNat (s i :: (c.neighbors.getD i.val []).map fun k =>
          if hk : k < c.numPlayers then s ⟨k, hk⟩ else false)) 0 : ℝ) := by
  classical
  simp only [GraphicalGame.payoff_eq_localPayoff, toGraphicalGame]
  refine congrArg (fun bs => ((c.payoffTables.getD i.val []).getD (bitsToNat (s i :: bs)) 0 : ℝ)) ?_
  refine List.map_congr_left fun k hk => ?_
  by_cases hlt : k < c.numPlayers
  · rw [dite_eq_left hlt, dite_eq_left hlt]
    by_cases hki : (⟨k, hlt⟩ : Fin c.numPlayers) = i
    · rw [dite_eq_left hki, hki]
    · have hadj : c.interactionGraph.Adj i ⟨k, hlt⟩ :=
        SimpleGraph.fromRel_adj _ _ _ |>.2 ⟨Ne.symm hki, Or.inl hk⟩
      rw [dite_eq_right hki, dite_eq_left hadj]
  · rw [dite_eq_right hlt, dite_eq_right hlt]

end BinaryGraphicalGameCode

/-- Decision instance for maximum-social-welfare correlated equilibrium in an explicit
binary-action graphical game ([Papadimitriou2007], Theorem 2.7, p. 49). -/
@[ext]
structure BinaryGraphicalCorrelatedWelfareInstance where
  /-- The explicitly encoded binary-action graphical game. -/
  game : BinaryGraphicalGameCode
  /-- Binary lower bound on expected social welfare `∑ i, E[payoff i]`. -/
  welfareBound : ℕ
  deriving DecidableEq

/-- Framed `encBinaryGraphicalGame` followed by binary threshold `encNat`. -/
enc_structure encBinaryGraphicalCorrelatedWelfareInstance :
    BinaryGraphicalCorrelatedWelfareInstance where
  game : encBinaryGraphicalGame,
  welfareBound : encNat

attribute [fun_prop] encBinaryGraphicalCorrelatedWelfareInstance_game_polyTime
  encBinaryGraphicalCorrelatedWelfareInstance_welfareBound_polyTime
  encBinaryGraphicalCorrelatedWelfareInstance_mk_polyTime

/-- **Optimal correlated equilibrium (maximum social welfare) in binary graphical games**:
instances `(c, W)` whose graphical game `c.toGraphicalGame` admits a correlated equilibrium with
expected social welfare at least `W` ([Papadimitriou2007], Theorem 2.7, p. 49). -/
@[expose] def BinaryGraphicalHasCorrelatedWelfareGe :
    Set BinaryGraphicalCorrelatedWelfareInstance :=
  {x | ∃ σ : Convexity.StdSimplex ℝ (Fin x.game.numPlayers → Bool),
      x.game.toGraphicalGame.toCostGame.IsCorrelatedEquilibrium σ ∧
      (x.welfareBound : ℝ) ≤
        σ.weights.sum (fun s w =>
          w * ∑ i : Fin x.game.numPlayers, x.game.toGraphicalGame.payoff i s)}

/-- Fixed NO-instance for `BinaryGraphicalHasCorrelatedWelfareGe`: 1 player with zero payoffs and
welfare threshold `1`. -/
private def graphicalNoInstance : BinaryGraphicalCorrelatedWelfareInstance :=
  ⟨⟨[[]], [[0, 0]]⟩, 1⟩

private theorem graphicalNoInstance_notMem :
    graphicalNoInstance ∉ BinaryGraphicalHasCorrelatedWelfareGe := by
  rintro ⟨σ, -, hge⟩
  have hzero : ∀ s : Fin graphicalNoInstance.game.numPlayers → Bool,
      ∑ i : Fin graphicalNoInstance.game.numPlayers,
        graphicalNoInstance.game.toGraphicalGame.payoff i s = 0 := by
    intro s
    refine sum_eq_zero fun i _ => ?_
    have hi0 : i.val = 0 := by
      have := i.isLt
      change i.val < 1 at this
      omega
    rw [BinaryGraphicalGameCode.payoff_toGraphicalGame]
    cases s i <;> simp [graphicalNoInstance, hi0, bitsToNat]
  have hsum : σ.weights.sum (fun s w =>
      w * ∑ i : Fin graphicalNoInstance.game.numPlayers,
        graphicalNoInstance.game.toGraphicalGame.payoff i s) = 0 := by
    simp only [hzero, mul_zero, Finsupp.sum, sum_const_zero]
  have h1 : (graphicalNoInstance.welfareBound : ℝ) = 1 := by simp [graphicalNoInstance]
  linarith

/-- Clamped `2 ^ (1 + d)` for `d ≤ 4`, computable in constant time and matching `2 ^ (1 + d)` on
all vertices of degree at most `4`. -/
private def tableSizeBounded (d : ℕ) : ℕ :=
  if d = 0 then 2 else if d = 1 then 4 else if d = 2 then 8 else if d = 3 then 16 else 32

private theorem tableSizeBounded_eq {d : ℕ} (hd : d ≤ 4) :
    tableSizeBounded d = 2 ^ (1 + d) := by
  interval_cases d <;> decide

private theorem two_le_tableSizeBounded (d : ℕ) : 2 ≤ tableSizeBounded d := by
  unfold tableSizeBounded; split_ifs <;> omega

/-- Polynomial-time reduction from `ThreeSATThree` to `BinaryGraphicalHasCorrelatedWelfareGe`:
guards the width-3 / occurrence-3 restriction, converts `φ` via `SAT.toSparseIndependentSet` into a
graph of maximum degree at most `4`, and builds the full explicit `{0, 1}` local payoff tables of
size `2 ^ (1 + deg(i)) ≤ 32` where player `i` earns `1` iff it plays `true` and all neighbors play
`false`. -/
def threeSATThreeToGraphicalCE (φ : CNF ℕ) : BinaryGraphicalCorrelatedWelfareInstance :=
  if ThreeSATThree.syntaxCheck φ then
    let inst := SAT.toSparseIndependentSet φ
    let G := inst.graph
    let vs := G.distinctVertices
    let n := vs.length
    let nbrs : List (List ℕ) :=
      (List.range n).map fun i =>
        (List.range n).filter fun j => G.adjBool (vs.getD i 0) (vs.getD j 0)
    let tables : List (List ℕ) :=
      nbrs.map fun l => (List.range (tableSizeBounded l.length)).map fun k =>
        if k = 1 then 1 else 0
    ⟨⟨nbrs, tables⟩, inst.m⟩
  else
    graphicalNoInstance

/-- Degree bound `≤ 4` for every vertex of `SAT.toSparseIndependentSet φ` when `φ` has clause width
at most `3` and variable occurrence count at most `3`. -/
private theorem degree_le_four_toSparseIndependentSet {φ : CNF ℕ}
    (hw : ∀ c ∈ φ, c.length ≤ 3) (ho : ∀ v, φ.vars.count v ≤ 3)
    {u : ℕ} (hu : u ∈ (SAT.toSparseIndependentSet φ).graph.vertices) :
    ((SAT.toSparseIndependentSet φ).graph.distinctVertices.filter
      fun w => (SAT.toSparseIndependentSet φ).graph.adjBool u w).length ≤ 4 := by
  classical
  set G := (SAT.toSparseIndependentSet φ).graph
  set vs := G.distinctVertices
  have hnodup : (vs.filter fun w => G.adjBool u w).Nodup :=
    G.nodup_distinctVertices.filter _
  -- Bound the filtered list length by covering all neighbors of `u` in a `Finset ℕ` of card `≤ 4`.
  suffices hcov : ∃ S : Finset ℕ, S.card ≤ 4 ∧
      ∀ w ∈ vs.filter fun w => G.adjBool u w, w ∈ S by
    obtain ⟨S, hS_card, hS_mem⟩ := hcov
    have hsub : (vs.filter fun w => G.adjBool u w).toFinset ⊆ S := fun w hw =>
      hS_mem w (List.mem_toFinset.1 hw)
    calc (vs.filter fun w => G.adjBool u w).length
        = (vs.filter fun w => G.adjBool u w).toFinset.card :=
          (List.toFinset_card_of_nodup hnodup).symm
      _ ≤ S.card := card_le_card hsub
      _ ≤ 4 := hS_card
  have hadj_edges : ∀ w, G.adjBool u w = true →
      u ≠ w ∧ ((u, w) ∈ SAT.SparseIndependentSet.edges φ ∨
        (w, u) ∈ SAT.SparseIndependentSet.edges φ) := fun w h => by
    have h1 := (Graph.adjBool_eq_true_iff G u w).1 h
    simpa only [G, SAT.toSparseIndependentSet, Graph.toSimpleGraph_adj] using h1
  rcases SAT.SparseIndependentSet.mem_vertices.1 hu with
      ⟨x, hx, b, rfl⟩ | ⟨i, hi, j, hj, rfl⟩
  · -- Case 1: literal vertex `(x, b)` has ≤ 1 literal neighbor and ≤ `φ.vars.count x ≤ 3` conflict
    -- neighbors.
    let occList : List ℕ :=
      ((occurrences φ).filter fun o => decide (o.lit.1 = x)).map
        fun o => SAT.SparseIndependentSet.occurrenceVertex o.clause o.pos
    have hocc_len : occList.length ≤ 3 := by
      have h1 : ((occurrences φ).filter fun o => decide (o.lit.1 = x)).length =
          φ.vars.count x := by
        rw [← map_occurrences φ, List.count_eq_length_filter, List.filter_map, List.length_map]
        rfl
      calc occList.length = ((occurrences φ).filter fun o => decide (o.lit.1 = x)).length :=
            List.length_map _
        _ = φ.vars.count x := h1
        _ ≤ 3 := ho x
    refine ⟨insert (SAT.SparseIndependentSet.literalVertex φ (x, !b)) occList.toFinset, ?_, ?_⟩
    · calc (insert (SAT.SparseIndependentSet.literalVertex φ (x, !b)) occList.toFinset).card
          ≤ occList.toFinset.card + 1 := card_insert_le _ _
        _ ≤ occList.length + 1 := Nat.add_le_add_right (List.toFinset_card_le _) 1
        _ ≤ 4 := by omega
    · intro w hw
      have hw_adj := (hadj_edges w (List.mem_filter.1 hw).2).2
      have hmem_case : ∀ p : ℕ × ℕ, p ∈ SAT.SparseIndependentSet.edges φ →
          (p.1 = SAT.SparseIndependentSet.literalVertex φ (x, b) ∧ p.2 = w) ∨
          (p.2 = SAT.SparseIndependentSet.literalVertex φ (x, b) ∧ p.1 = w) →
          w ∈ insert (SAT.SparseIndependentSet.literalVertex φ (x, !b)) occList.toFinset := by
        intro p hp hor
        simp only [SAT.SparseIndependentSet.edges, List.mem_append] at hp
        rcases hp with (hlit | hclq) | hconf
        · obtain ⟨x', hx', rfl⟩ := SAT.SparseIndependentSet.mem_literalEdges.1 hlit
          rcases hor with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
          · obtain ⟨rfl, hb⟩ := (SAT.SparseIndependentSet.literalVertex_inj hx').1 h1
            subst hb; simp
          · obtain ⟨rfl, hb⟩ := (SAT.SparseIndependentSet.literalVertex_inj hx').1 h1
            subst hb; simp
        · obtain ⟨c, hc, j₁, hj₁, j₂, hj₂, rfl⟩ := SAT.SparseIndependentSet.mem_cliqueEdges.1 hclq
          rcases hor with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
            exact absurd h1.symm (SAT.SparseIndependentSet.literalVertex_ne_occurrenceVertex _ _ _)
        · obtain ⟨c, hc, j₁, hj₁, rfl⟩ := SAT.SparseIndependentSet.mem_conflictEdges.1 hconf
          rcases hor with ⟨h1, _⟩ | ⟨h1, rfl⟩
          · exact absurd h1.symm (SAT.SparseIndependentSet.literalVertex_ne_occurrenceVertex _ _ _)
          · have hvar : φ[c][j₁].1 ∈ φ.vars :=
              List.mem_map.2 ⟨φ[c][j₁], List.mem_flatten.2
                ⟨φ[c], List.getElem_mem hc, List.getElem_mem hj₁⟩, rfl⟩
            obtain ⟨hx_eq, _⟩ := (SAT.SparseIndependentSet.literalVertex_inj hvar).1 h1
            refine mem_insert_of_mem (List.mem_toFinset.2 ?_)
            refine List.mem_map.2 ⟨⟨c, j₁, φ[c][j₁]⟩, List.mem_filter.2 ⟨?_, ?_⟩, rfl⟩
            · exact mem_occurrences.2 ⟨hc, hj₁, rfl⟩
            · simp [hx_eq]
      rcases hw_adj with h1 | h2
      · exact hmem_case _ h1 (Or.inl ⟨rfl, rfl⟩)
      · exact hmem_case _ h2 (Or.inr ⟨rfl, rfl⟩)
  · -- Case 2: occurrence vertex `(i, j)` has ≤ 2 clique neighbors and 1 conflict literal neighbor.
    let clqSet : Finset ℕ :=
      ((Finset.range φ[i].length).erase j).image (SAT.SparseIndependentSet.occurrenceVertex i)
    let litNbr : ℕ := SAT.SparseIndependentSet.literalVertex φ (φ[i][j].1, !φ[i][j].2)
    have hclq_card : clqSet.card ≤ 2 := by
      have hj_mem : j ∈ Finset.range φ[i].length := mem_range.2 hj
      have hlen : φ[i].length ≤ 3 := hw φ[i] (List.getElem_mem hi)
      calc clqSet.card ≤ ((Finset.range φ[i].length).erase j).card := card_image_le
        _ = φ[i].length - 1 := by rw [card_erase_of_mem hj_mem, card_range]
        _ ≤ 2 := by omega
    refine ⟨insert litNbr clqSet, (card_insert_le _ _).trans (by omega), ?_⟩
    intro w hw
    obtain ⟨hne, hw_adj⟩ := hadj_edges w (List.mem_filter.1 hw).2
    have hmem_case : ∀ p : ℕ × ℕ, p ∈ SAT.SparseIndependentSet.edges φ →
        (p.1 = SAT.SparseIndependentSet.occurrenceVertex i j ∧ p.2 = w) ∨
        (p.2 = SAT.SparseIndependentSet.occurrenceVertex i j ∧ p.1 = w) →
        w ∈ insert litNbr clqSet := by
      intro p hp hor
      simp only [SAT.SparseIndependentSet.edges, List.mem_append] at hp
      rcases hp with (hlit | hclq) | hconf
      · obtain ⟨x', -, rfl⟩ := SAT.SparseIndependentSet.mem_literalEdges.1 hlit
        rcases hor with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          exact absurd h1 (SAT.SparseIndependentSet.literalVertex_ne_occurrenceVertex _ _ _)
      · obtain ⟨c, hc, j₁, hj₁, j₂, hj₂, rfl⟩ := SAT.SparseIndependentSet.mem_cliqueEdges.1 hclq
        rcases hor with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
        · obtain ⟨rfl, rfl⟩ := SAT.SparseIndependentSet.occurrenceVertex_inj.1 h1
          have hjne : j₂ ≠ j₁ := fun h => hne (by simp [h])
          exact mem_insert_of_mem (mem_image.2 ⟨j₂, mem_erase.2 ⟨hjne, mem_range.2 hj₂⟩, rfl⟩)
        · obtain ⟨rfl, rfl⟩ := SAT.SparseIndependentSet.occurrenceVertex_inj.1 h1
          have hjne : j₁ ≠ j₂ := fun h => hne (by simp [h])
          exact mem_insert_of_mem (mem_image.2 ⟨j₁, mem_erase.2 ⟨hjne, mem_range.2 hj₁⟩, rfl⟩)
      · obtain ⟨c, hc, j₁, hj₁, rfl⟩ := SAT.SparseIndependentSet.mem_conflictEdges.1 hconf
        rcases hor with ⟨h1, rfl⟩ | ⟨h1, _⟩
        · obtain ⟨rfl, rfl⟩ := SAT.SparseIndependentSet.occurrenceVertex_inj.1 h1
          simp [litNbr]
        · exact absurd h1 (SAT.SparseIndependentSet.literalVertex_ne_occurrenceVertex _ _ _)
    rcases hw_adj with h1 | h2
    · exact hmem_case _ h1 (Or.inl ⟨rfl, rfl⟩)
    · exact hmem_case _ h2 (Or.inr ⟨rfl, rfl⟩)

/-- Every player in the graphical game produced by `threeSATThreeToGraphicalCE φ` has degree at most
`4` and a complete explicit `2 ^ (1 + deg(i))`-entry payoff table. -/
theorem threeSATThreeToGraphicalCE_full_tables (φ : CNF ℕ)
    (i : Fin (threeSATThreeToGraphicalCE φ).game.numPlayers) :
    ((threeSATThreeToGraphicalCE φ).game.neighbors.getD i.val []).length ≤ 4 ∧
    ((threeSATThreeToGraphicalCE φ).game.payoffTables.getD i.val []).length =
      2 ^ (1 + ((threeSATThreeToGraphicalCE φ).game.neighbors.getD i.val []).length) := by
  by_cases hguard : ThreeSATThree.syntaxCheck φ = true
  · obtain ⟨hw, ho⟩ := (ThreeSATThree.syntaxCheck_iff φ).1 hguard
    set inst := SAT.toSparseIndependentSet φ
    set G := inst.graph
    set vs := G.distinctVertices
    have hi : i.val < vs.length := by
      simpa [threeSATThreeToGraphicalCE, hguard, BinaryGraphicalGameCode.numPlayers, inst, G, vs]
        using i.isLt
    have hnbr_eq : (threeSATThreeToGraphicalCE φ).game.neighbors.getD i.val [] =
        (List.range vs.length).filter fun j => G.adjBool (vs.getD i.val 0) (vs.getD j 0) := by
      simp [threeSATThreeToGraphicalCE, hguard, inst, G, vs, hi]
    have htab_len : ((threeSATThreeToGraphicalCE φ).game.payoffTables.getD i.val []).length =
        tableSizeBounded ((threeSATThreeToGraphicalCE φ).game.neighbors.getD i.val []).length := by
      simp [threeSATThreeToGraphicalCE, hguard, inst, G, vs, hi]
    -- Show the index-filtered list has the exact same length as `vs.filter (G.adjBool u ·)`.
    have hlen_eq : ((List.range vs.length).filter fun j =>
          G.adjBool (vs.getD i.val 0) (vs.getD j 0)).length =
        (vs.filter fun w => G.adjBool (vs.getD i.val 0) w).length := by
      set u := vs.getD i.val 0
      have hvs_eq : vs = (List.range vs.length).map (fun j => vs.getD j 0) := by
        apply List.ext_getElem
        · simp
        · intro k hk1 hk2
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1]
      conv_rhs => rw [hvs_eq, List.filter_map, List.length_map]
      rfl
    have hu_mem : vs.getD i.val 0 ∈ G.vertices := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact Graph.mem_distinctVertices.1 (List.getElem_mem hi)
    have hdeg4 : ((threeSATThreeToGraphicalCE φ).game.neighbors.getD i.val []).length ≤ 4 := by
      rw [hnbr_eq, hlen_eq]
      exact degree_le_four_toSparseIndependentSet hw ho hu_mem
    exact ⟨hdeg4, htab_len.trans (tableSizeBounded_eq hdeg4)⟩
  · have hno : threeSATThreeToGraphicalCE φ = graphicalNoInstance := by
      simp [threeSATThreeToGraphicalCE, hguard]
    have hi0 : i.val = 0 := by
      have := i.isLt
      simp [hno, graphicalNoInstance, BinaryGraphicalGameCode.numPlayers] at this
      omega
    simp [hno, graphicalNoInstance, hi0]

/-- Correctness of `threeSATThreeToGraphicalCE`:
`φ ∈ ThreeSATThree ↔ threeSATThreeToGraphicalCE φ ∈ BinaryGraphicalHasCorrelatedWelfareGe`. -/
theorem threeSATThreeToGraphicalCE_mem_iff (φ : CNF ℕ) :
    threeSATThreeToGraphicalCE φ ∈ BinaryGraphicalHasCorrelatedWelfareGe ↔ φ ∈ ThreeSATThree := by
  classical
  by_cases hguard : ThreeSATThree.syntaxCheck φ = true
  · obtain ⟨hw, ho⟩ := (ThreeSATThree.syntaxCheck_iff φ).1 hguard
    set inst := SAT.toSparseIndependentSet φ
    set G := inst.graph
    set vs := G.distinctVertices
    set n := vs.length
    set y := threeSATThreeToGraphicalCE φ
    have hmem_3sat : φ ∈ ThreeSATThree ↔ inst ∈ IndependentSet := by
      rw [SAT.toSparseIndependentSet_mem_iff φ]
      simp only [ThreeSATThree, Set.mem_ofPred_eq, mem_SAT]
      exact ⟨fun h => h.2.2, fun h => ⟨hw, ho, h⟩⟩
    rw [hmem_3sat]
    have hplayers : y.game.numPlayers = n := by
      simp [y, threeSATThreeToGraphicalCE, hguard, BinaryGraphicalGameCode.numPlayers,
        inst, G, vs, n]
    have hbound_eq : y.welfareBound = inst.m := by
      simp [y, threeSATThreeToGraphicalCE, hguard, inst]
    have hnbrs (i : Fin y.game.numPlayers) :
        y.game.neighbors.getD i.val [] =
          (List.range n).filter fun j => G.adjBool (vs.getD i.val 0) (vs.getD j 0) := by
      have hi : i.val < n := by have := i.isLt; omega
      simp [y, threeSATThreeToGraphicalCE, hguard, inst, G, vs, n, hi]
    -- Exact payoff characterization for every player `i` and profile `s`:
    -- `payoff i s = 1` iff `s i = true` and every neighbor `j` of `i` in `G` plays `false`.
    have hpayoff (i : Fin y.game.numPlayers) (s : Fin y.game.numPlayers → Bool) :
        y.game.toGraphicalGame.payoff i s =
          if s i = true ∧ ∀ j : Fin y.game.numPlayers,
              G.toSimpleGraph.Adj (vs.getD i.val 0) (vs.getD j.val 0) → s j = false
          then 1 else 0 := by
      have hi : i.val < n := by have := i.isLt; omega
      rw [BinaryGraphicalGameCode.payoff_toGraphicalGame]
      have htab : y.game.payoffTables.getD i.val [] =
          (List.range (tableSizeBounded (y.game.neighbors.getD i.val []).length)).map
            fun k => if k = 1 then 1 else 0 := by
        simp [y, threeSATThreeToGraphicalCE, hguard, inst, G, vs, n, hi]
      have hget (idx : ℕ) :
          (y.game.payoffTables.getD i.val []).getD idx 0 = if idx = 1 then 1 else 0 := by
        rw [htab, List.getD_eq_getElem?_getD]
        by_cases h1 : idx = 1
        · subst h1
          have hlt : 1 < tableSizeBounded (y.game.neighbors.getD i.val []).length :=
            lt_of_lt_of_le (by decide) (two_le_tableSizeBounded _)
          rw [List.getElem?_map, List.getElem?_range hlt]
          simp
        · by_cases hlt : idx < tableSizeBounded (y.game.neighbors.getD i.val []).length
          · rw [List.getElem?_map, List.getElem?_range hlt]
            simp [h1]
          · rw [List.getElem?_eq_none
              (by simp only [List.length_map, List.length_range]; omega)]
            simp [h1]
      rw [hget]
      have hcond :
          (bitsToNat (s i :: (y.game.neighbors.getD i.val []).map fun k =>
            if hk : k < y.game.numPlayers then s ⟨k, hk⟩ else false) = 1) ↔
          (s i = true ∧ ∀ j : Fin y.game.numPlayers,
            G.toSimpleGraph.Adj (vs.getD i.val 0) (vs.getD j.val 0) → s j = false) := by
        rw [bitsToNat_eq_one_iff]
        refine and_congr_right fun _ => ?_
        constructor
        · intro h j hadj
          have hj : j.val < n := by rw [← hplayers]; exact j.isLt
          have hmem : j.val ∈ y.game.neighbors.getD i.val [] := by
            rw [hnbrs i, List.mem_filter, List.mem_range, Graph.adjBool_eq_true_iff]
            exact ⟨hj, hadj⟩
          have hmap : (if hk : j.val < y.game.numPlayers then s ⟨j.val, hk⟩ else false) ∈
              (y.game.neighbors.getD i.val []).map
                (fun k => if hk : k < y.game.numPlayers then s ⟨k, hk⟩ else false) :=
            List.mem_map_of_mem hmem
          have h1 := h _ hmap
          simpa only [dite_eq_left j.isLt, Fin.eta] using h1
        · intro h b hb
          obtain ⟨k, hk_mem, rfl⟩ := List.mem_map.1 hb
          rw [hnbrs i, List.mem_filter, List.mem_range, Graph.adjBool_eq_true_iff] at hk_mem
          have hk' : k < y.game.numPlayers := by rw [hplayers]; exact hk_mem.1
          rw [dite_eq_left hk']
          exact h ⟨k, hk'⟩ hk_mem.2
      by_cases h : bitsToNat (s i :: (y.game.neighbors.getD i.val []).map fun k =>
          if hk : k < y.game.numPlayers then s ⟨k, hk⟩ else false) = 1
      · rw [ite_eq_left h, ite_eq_left (hcond.1 h)]
        simp
      · rw [ite_eq_right h, ite_eq_right (mt hcond.2 h)]
        simp
    constructor
    · -- Soundness: any distribution with expected welfare ≥ `inst.m` has a profile with welfare ≥
      -- `inst.m`, whose earning vertices form an independent set of size ≥ `inst.m`.
      rintro ⟨σ, -, hge⟩
      rw [hbound_eq] at hge
      obtain ⟨s, hs_ge⟩ := exists_ge_of_le_sum σ
        (fun s => ∑ i : Fin y.game.numPlayers, y.game.toGraphicalGame.payoff i s) hge
      let W : Finset (Fin y.game.numPlayers) := univ.filter fun i =>
        s i = true ∧ ∀ j : Fin y.game.numPlayers,
          G.toSimpleGraph.Adj (vs.getD i.val 0) (vs.getD j.val 0) → s j = false
      have hsum_W : (∑ i : Fin y.game.numPlayers, y.game.toGraphicalGame.payoff i s) =
          (W.card : ℝ) := by
        simp_rw [hpayoff]
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      rw [hsum_W] at hs_ge
      have hW_card : inst.m ≤ W.card := by exact_mod_cast hs_ge
      let S_vert : Finset ℕ := W.image fun i => vs.getD i.val 0
      have hinj : Function.Injective fun i : Fin y.game.numPlayers => vs.getD i.val 0 :=
        distinctVertices_getD_inj hplayers
      have hS_sub : ∀ v ∈ S_vert, v ∈ G.vertices := fun v hv => by
        obtain ⟨i, -, rfl⟩ := mem_image.1 hv
        exact distinctVertices_getD_mem hplayers i
      have hS_indep : G.toSimpleGraph.IsIndepSet (S_vert : Set ℕ) := by
        intro u hu v hv _ hadj
        obtain ⟨i₁, hi₁, rfl⟩ := mem_image.1 hu
        obtain ⟨i₂, hi₂, rfl⟩ := mem_image.1 hv
        have h1 := (mem_filter.1 hi₁).2.2 i₂ hadj
        have h2 := (mem_filter.1 hi₂).2.1
        simp [h1] at h2
      have hS_card : inst.m ≤ S_vert.card := by rwa [card_image_of_injective _ hinj]
      obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hS_card
      exact mem_IndependentSet_iff.2 ⟨T, fun v hv => hS_sub v (hTS hv),
        ⟨hS_indep.mono (Finset.coe_subset.2 hTS), hTcard⟩⟩
    · -- Completeness: a maximum independent set yields a pure Nash equilibrium (hence CE) with
      -- welfare `G.indepNum ≥ inst.m`.
      intro hinst
      have hm_le : inst.m ≤ G.indepNum := Graph.le_indepNum_iff.2 hinst
      obtain ⟨S_max, hS_max⟩ := G.indepNum_mem_IndependentSet
      let e_pl : Fin y.game.numPlayers ≃ {v // v ∈ G.vertices} :=
        (finCongr hplayers).trans G.vertexEquiv
      have he_pl_val (k : Fin y.game.numPlayers) : (e_pl k : ℕ) = vs.getD k.val 0 := by
        simpa [e_pl, vs] using Graph.vertexEquiv_apply G (Fin.cast hplayers k)
      let s_max : Fin y.game.numPlayers → Bool := fun i => decide (e_pl i ∈ S_max)
      have hpay_smax (i : Fin y.game.numPlayers) :
          y.game.toGraphicalGame.payoff i s_max = if e_pl i ∈ S_max then 1 else 0 := by
        rw [hpayoff]
        by_cases hm : e_pl i ∈ S_max
        · have hall : ∀ j : Fin y.game.numPlayers,
              G.toSimpleGraph.Adj (vs.getD i.val 0) (vs.getD j.val 0) → s_max j = false := by
            intro j hadj
            simp only [s_max, decide_eq_false_iff_not]
            intro hj
            have hadj' : G.induced.Adj (e_pl i) (e_pl j) := by
              rwa [Graph.induced_adj, he_pl_val i, he_pl_val j]
            exact hS_max.isIndepSet hm hj hadj'.ne hadj'
          have hsi : s_max i = true := decide_eq_true hm
          rw [ite_eq_left ⟨hsi, hall⟩, ite_eq_left hm]
        · have hsi : s_max i ≠ true := by simp [s_max, hm]
          rw [ite_eq_right (fun h => hsi h.1), ite_eq_right hm]
      have hpure : y.game.toGraphicalGame.toCostGame.IsPureNash s_max := by
        intro i a
        simp only [GraphicalGame.toCostGame_cost, neg_le_neg_iff]
        rw [hpay_smax i, hpayoff]
        by_cases hm : e_pl i ∈ S_max
        · simp only [hm, ↓reduceIte]
          split_ifs <;> norm_num
        · simp only [hm, ↓reduceIte]
          -- By maximality of `S_max`, `e_pl i` has a neighbor `e_pl j ∈ S_max`, so deviating to
          -- `true` still gives payoff `0`.
          have hex_nbr : ∃ j : Fin y.game.numPlayers, e_pl j ∈ S_max ∧
              G.toSimpleGraph.Adj (vs.getD i.val 0) (vs.getD j.val 0) := by
            obtain ⟨v, hv_mem, hadj⟩ := exists_adj_mem_of_isNIndepSet_indepNum hS_max hm
            refine ⟨e_pl.symm v, by simpa using hv_mem, ?_⟩
            have hv_eq : (e_pl (e_pl.symm v) : ℕ) = (v : ℕ) := by simp
            rw [← he_pl_val i, ← he_pl_val (e_pl.symm v), hv_eq]
            exact hadj
          obtain ⟨j, hj_mem, hadj⟩ := hex_nbr
          have hij_ne : j ≠ i := fun h => hadj.ne (by simp [h])
          have hnot_all : ¬ ∀ k : Fin y.game.numPlayers,
              G.toSimpleGraph.Adj (vs.getD i.val 0) (vs.getD k.val 0) →
                update s_max i a k = false := fun h => by
            have := h j hadj
            rw [update_of_ne hij_ne] at this
            simp [s_max, hj_mem] at this
          rw [ite_eq_right (fun h => hnot_all h.2)]
      refine ⟨Convexity.StdSimplex.single s_max, hpure.isCorrelatedEquilibrium, ?_⟩
      rw [Convexity.StdSimplex.weights_single, Finsupp.sum_single_index (zero_mul _), one_mul,
        hbound_eq]
      simp_rw [hpay_smax]
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      have hfilt : (univ.filter fun i : Fin y.game.numPlayers => e_pl i ∈ S_max) =
          S_max.map e_pl.symm.toEmbedding := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding]
        exact ⟨fun h => ⟨e_pl i, h, e_pl.symm_apply_apply i⟩,
          fun ⟨v, hv, heq⟩ => heq ▸ by simpa using hv⟩
      rw [hfilt, card_map, hS_max.card_eq]
      exact_mod_cast hm_le
  · have hno : threeSATThreeToGraphicalCE φ = graphicalNoInstance := by
      simp [threeSATThreeToGraphicalCE, hguard]
    rw [hno]
    refine ⟨fun h => (graphicalNoInstance_notMem h).elim, fun h3 => ?_⟩
    exfalso
    exact hguard ((ThreeSATThree.syntaxCheck_iff φ).2 ⟨h3.1, h3.2.1⟩)

/-- `tableSizeBounded` is computable in polynomial time. -/
@[fun_prop]
private theorem computableInPolyTime_tableSizeBounded :
    ComputableInPolyTime tableSizeBounded encUnary encUnary := by
  unfold tableSizeBounded
  fun_prop

/-- The reduction `threeSATThreeToGraphicalCE` is computable in polynomial time on a multi-tape
Turing machine. -/
@[fun_prop]
theorem computableInPolyTime_threeSATThreeToGraphicalCE :
    ComputableInPolyTime threeSATThreeToGraphicalCE
      encCNF encBinaryGraphicalCorrelatedWelfareInstance := by
  have hguard : ComputableInPolyTime ThreeSATThree.syntaxCheck encCNF encBool :=
    ThreeSATThree.computableInPolyTime_syntaxCheck
  have hinst : ComputableInPolyTime SAT.toSparseIndependentSet
      encCNF encIndependentSetInstance := SAT.computableInPolyTime_toSparseIndependentSet
  have hG : ComputableInPolyTime (fun φ : CNF ℕ => (SAT.toSparseIndependentSet φ).graph)
      encCNF encGraph := by fun_prop
  have hm : ComputableInPolyTime (fun φ : CNF ℕ => (SAT.toSparseIndependentSet φ).m)
      encCNF encNat := by fun_prop
  have hvs : ComputableInPolyTime
      (fun φ : CNF ℕ => (SAT.toSparseIndependentSet φ).graph.distinctVertices)
      encCNF (encList encNat) := by fun_prop
  have hnbrs : ComputableInPolyTime
      (fun φ : CNF ℕ =>
        let G := (SAT.toSparseIndependentSet φ).graph
        let vs := G.distinctVertices
        (List.range vs.length).map fun i =>
          (List.range vs.length).filter fun j => G.adjBool (vs.getD i 0) (vs.getD j 0))
      encCNF (encList (encList encUnary)) := by
    fun_prop
  have htabs : ComputableInPolyTime
      (fun φ : CNF ℕ =>
        let G := (SAT.toSparseIndependentSet φ).graph
        let vs := G.distinctVertices
        let nbrs := (List.range vs.length).map fun i =>
          (List.range vs.length).filter fun j => G.adjBool (vs.getD i 0) (vs.getD j 0)
        nbrs.map fun l => (List.range (tableSizeBounded l.length)).map fun k =>
          if k = 1 then 1 else 0)
      encCNF (encList (encList encNat)) := by
    fun_prop
  have hgame : ComputableInPolyTime
      (fun φ : CNF ℕ =>
        let G := (SAT.toSparseIndependentSet φ).graph
        let vs := G.distinctVertices
        let nbrs := (List.range vs.length).map fun i =>
          (List.range vs.length).filter fun j => G.adjBool (vs.getD i 0) (vs.getD j 0)
        let tables := nbrs.map fun l => (List.range (tableSizeBounded l.length)).map fun k =>
          if k = 1 then 1 else 0
        (⟨nbrs, tables⟩ : BinaryGraphicalGameCode))
      encCNF encBinaryGraphicalGame :=
    encBinaryGraphicalGame_mk_polyTime hnbrs htabs
  have hyes := encBinaryGraphicalCorrelatedWelfareInstance_mk_polyTime hgame hm
  exact (ite' hguard hyes (const graphicalNoInstance)).of_enc_eq fun _ => rfl

/-- Polynomial-time many-one reduction `ThreeSATThree ≤ₚ BinaryGraphicalHasCorrelatedWelfareGe`. -/
theorem polyTimeReducible_ThreeSATThree_BinaryGraphicalHasCorrelatedWelfareGe :
    PolyTimeReducible encCNF encBinaryGraphicalCorrelatedWelfareInstance
      ThreeSATThree BinaryGraphicalHasCorrelatedWelfareGe :=
  ⟨threeSATThreeToGraphicalCE, computableInPolyTime_threeSATThreeToGraphicalCE,
    fun φ => (threeSATThreeToGraphicalCE_mem_iff φ).symm⟩

/-- **Finding a maximum-social-welfare correlated equilibrium in graphical games is `NP`-hard**
([Papadimitriou2007], Section 2.7.2, Theorem 2.7, p. 49), already for binary-action games of
maximum degree at most `4` with full explicit `{0, 1}` payoff tables. -/
theorem BinaryGraphicalHasCorrelatedWelfareGe_npHard :
    NPHard encBinaryGraphicalCorrelatedWelfareInstance BinaryGraphicalHasCorrelatedWelfareGe :=
  ThreeSATThree_npHard.trans polyTimeReducible_ThreeSATThree_BinaryGraphicalHasCorrelatedWelfareGe

end GraphicalHardness

end Cslib.GameTheory.Succinct
