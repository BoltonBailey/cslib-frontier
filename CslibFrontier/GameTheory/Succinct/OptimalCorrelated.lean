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
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Sym.Card
import CslibFrontier.Computability.Complexity.Problems.IndependentSet.Sparse
import CslibFrontier.Computability.Complexity.Problems.ThreeSATThree.Syntax
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Analysis.Convex.StdSimplex
import CslibFrontier.Foundations.Data.Fintype.FiberEquiv
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.SumRing
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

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
3. **`NP`-hardness of optimal correlated equilibrium in binary graphical games**:
   * On an explicit binary-action graphical-game encoding `BinaryGraphicalGameCode`
     (`encBinaryGraphicalGame`), well-formedness (`BinaryGraphicalGameCode.WellFormed`) requires
     one explicit payoff table per player, duplicate-free in-bounds loopless symmetric neighbor
     lists (whose lengths agree with `interactionGraph.degree` via
     `BinaryGraphicalGameCode.WellFormed.neighbors_length_eq_degree`), and complete explicit
     `2 ^ (1 + deg(i))`-entry local payoff tables (preventing exponential zero-padding compression).
   * Deciding whether a well-formed graphical game admits a correlated equilibrium with expected
     social welfare at least a binary threshold `welfareBound`
     (`BinaryGraphicalHasCorrelatedWelfareGe`), and already its restriction to maximum degree at
     most `4` with `{0, 1}` payoffs (`BinaryGraphicalDegFourZeroOneHasCorrelatedWelfareGe`), are
     `NP`-hard under a native multi-tape Turing-machine polynomial-time many-one reduction from
     `ThreeSATThree` via `SAT.toSparseIndependentSet`
     (`BinaryGraphicalHasCorrelatedWelfareGe_npHard`,
     `BinaryGraphicalDegFourZeroOneHasCorrelatedWelfareGe_npHard`).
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
  `Cslib.GameTheory.Succinct.BinaryGraphicalGameCode.WellFormed`,
  `Cslib.GameTheory.Succinct.BinaryGraphicalGameCode.toGraphicalGame`,
  `Cslib.GameTheory.Succinct.BinaryGraphicalCorrelatedWelfareInstance`,
  `Cslib.GameTheory.Succinct.encBinaryGraphicalCorrelatedWelfareInstance`,
  `Cslib.GameTheory.Succinct.BinaryGraphicalHasCorrelatedWelfareGe`,
  `Cslib.GameTheory.Succinct.BinaryGraphicalDegFourZeroOneHasCorrelatedWelfareGe`: explicit
  well-formed binary-action graphical games and their optimal-CE social-welfare decision problems.

## Main results

* `Cslib.GameTheory.Succinct.exists_isCorrelatedEquilibrium_obj_le_iff_compactLP`,
  `Cslib.GameTheory.Succinct.card_sym_profiles`: exact compact-LP equivalence and stars-and-bars
  variable count for optimal correlated equilibrium in symmetric games.
* `Cslib.GameTheory.Succinct.polyTimeReducible_IndependentSet_CongestionHasCorrelatedCostLe`,
  `Cslib.GameTheory.Succinct.CongestionHasCorrelatedCostLe_npHard`: native `NP`-hardness of
  social-cost-optimal correlated equilibrium in atomic congestion games ([Papadimitriou2007],
  Theorem 2.7, p. 49).
* `Cslib.GameTheory.Succinct.polyTimeReducible_ThreeSATThree_BinaryGraphicalHasCorrelatedWelfareGe`,
  `Cslib.GameTheory.Succinct.BinaryGraphicalHasCorrelatedWelfareGe_npHard`,
  `Cslib.GameTheory.Succinct.BinaryGraphicalDegFourZeroOneHasCorrelatedWelfareGe_npHard`: native
  `NP`-hardness of social-welfare-optimal correlated equilibrium in well-formed binary graphical
  games, already for degree-`≤ 4` binary-action games with full explicit `{0, 1}` payoff tables.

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
open Cslib.ForMathlib.Equiv (exists_apply_eq_iff_map_univ_eq)

/-! ### 1. Symmetrization and compact LP for symmetric games -/

section SymmetricCompactLP

variable {ι A : Type*}

/-- Push the distribution forward along the permutation of player coordinates. -/
noncomputable def permuteDist (π : Equiv.Perm ι) (σ : Convexity.StdSimplex ℝ (ι → A)) :
    Convexity.StdSimplex ℝ (ι → A) :=
  Convexity.StdSimplex.map (π.arrowCongr (Equiv.refl A)) σ

@[simp]
theorem permuteDist_weights (π : Equiv.Perm ι) (σ : Convexity.StdSimplex ℝ (ι → A)) (s : ι → A) :
    (permuteDist π σ).weights s = σ.weights (s ∘ π) := by
  rw [permuteDist, Convexity.StdSimplex.weights_map, Finsupp.mapDomain_equiv_apply]
  rfl

theorem permuteDist_sum (π : Equiv.Perm ι) (σ : Convexity.StdSimplex ℝ (ι → A))
    (f : (ι → A) → ℝ) :
    (permuteDist π σ).weights.sum (fun s w => w * f s) =
      σ.weights.sum (fun s w => w * f (s ∘ π.symm)) :=
  Finsupp.sum_mapDomain_index_inj (π.arrowCongr (Equiv.refl A)).injective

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

variable [Fintype ι]

/-- Averaging a profile distribution uniformly over all player permutations `Equiv.Perm ι`. -/
noncomputable def symmetrizeDist [DecidableEq ι] (σ : Convexity.StdSimplex ℝ (ι → A)) :
    Convexity.StdSimplex ℝ (ι → A) :=
  (Convexity.StdSimplex.barycenter (K := ℝ)).iConvexComb (fun π => permuteDist π σ)

@[simp]
theorem symmetrizeDist_weights [DecidableEq ι] (σ : Convexity.StdSimplex ℝ (ι → A)) (s : ι → A) :
    (symmetrizeDist σ).weights s =
      (Fintype.card (Equiv.Perm ι) : ℝ)⁻¹ * ∑ π : Equiv.Perm ι, σ.weights (s ∘ π) := by
  simp [symmetrizeDist, Convexity.StdSimplex.weights_barycenter_iConvexComb]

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
        ∑ π : Equiv.Perm ι, (permuteDist π σ).weights.sum (fun s w => w * f s) :=
  Convexity.StdSimplex.sum_barycenter_iConvexComb (fun π => permuteDist π σ) f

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

/-- The unordered action multiset `profileSym s : Sym A (Fintype.card ι)` of a pure profile `s`. -/
def profileSym (s : ι → A) : Sym A (Fintype.card ι) :=
  ⟨Finset.univ.val.map s, by simp⟩

variable [Fintype A]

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
  rw [← Sym.coe_injective.eq_iff]
  simpa only [profileSym, Sym.coe_mk, eq_comm (a := Finset.univ.val.map s₁), funext_iff,
    Function.comp_apply] using (exists_apply_eq_iff_map_univ_eq (f := s₂) (g := s₁)).symm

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
      .ofFintype w hw_nn hw_total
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
        rw [← Equiv.sum_comp (π.symm.arrowCongr (Equiv.refl A))]
        refine sum_congr rfl fun s _ => ?_
        change w (s ∘ π) * (if (s ∘ π) j = a then
          G.cost j (s ∘ π) - G.cost j (update (s ∘ π) j b) else 0) = _
        have h1 : G.cost j (s ∘ π) = G.cost (π j) s := hG π s j
        have h2 : G.cost j (update (s ∘ π) j b) = G.cost (π j) (update s (π j) b) := by
          rw [CostGame.update_comp_perm, hG π (update s (π j) b) j]
        have hπj : π j = i := Equiv.swap_apply_right i j
        simp only [hw_perm π s, Function.comp_apply, h1, h2, hπj]
      have hsum_R : ∑ j : ι, R j ≤ 0 := by
        have hswap : ∑ j : ι, R j = ∑ h, q h * symRegret G a b h := by
          rw [← hw_sum_fiber]
          sum_ring [R, ← sum_regret_eq_symRegret hG a b]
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
        have hσ (s : ι → A) : σ.weights s = w s := by simp [σ]
        have hite (p : Prop) [Decidable p] (x y : ℝ) :
            (if p then x - y else 0) = (if p then x else 0) - if p then y else 0 := by
          split_ifs <;> ring
        sum_ring [R, hσ, hite]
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

/-- At least `x.m` pairwise non-adjacent positions of `x.graph.distinctVertices` witness
`x ∈ IndependentSet`. -/
private theorem mem_IndependentSet_of_positions {x : IndependentSetInstance} {A : Finset ℕ}
    (hA : ∀ a ∈ A, a < x.graph.distinctVertices.length) (hm : x.m ≤ A.card)
    (hind : ∀ a ∈ A, ∀ b ∈ A, ¬x.graph.toSimpleGraph.Adj
      (x.graph.distinctVertices.getD a 0) (x.graph.distinctVertices.getD b 0)) :
    x ∈ IndependentSet := by
  set vs := x.graph.distinctVertices
  have hget {a} (ha : a ∈ A) : vs.getD a 0 = vs[a]'(hA a ha) := by
    simp [List.getD_eq_getElem?_getD, hA a ha]
  have hinj : Set.InjOn (vs.getD · 0) A := fun a ha b hb h => by
    simp only [hget ha, hget hb] at h
    exact (x.graph.nodup_distinctVertices.getElem_inj_iff).1 h
  obtain ⟨T, hTS, hT⟩ := exists_subset_card_eq (hm.trans (card_image_of_injOn hinj).ge)
  refine mem_IndependentSet_iff.2 ⟨T, fun v hv => ?_, ⟨fun u hu v hv _ => ?_, hT⟩⟩
  · obtain ⟨a, ha, rfl⟩ := mem_image.1 (hTS hv)
    rw [hget ha]
    exact Graph.mem_distinctVertices.1 (List.getElem_mem _)
  · obtain ⟨a, ha, rfl⟩ := mem_image.1 (hTS hu)
    obtain ⟨b, hb, rfl⟩ := mem_image.1 (hTS hv)
    exact hind a ha b hb

/-- A maximum independent set of `G` as positions of `G.distinctVertices`: `G.indepNum` pairwise
non-adjacent positions such that every other position is adjacent to one of them. -/
private theorem exists_maximum_indep_positions (G : Graph) :
    ∃ A : Finset ℕ, (∀ a ∈ A, a < G.distinctVertices.length) ∧ A.card = G.indepNum ∧
      (∀ a ∈ A, ∀ b ∈ A, ¬G.toSimpleGraph.Adj
        (G.distinctVertices.getD a 0) (G.distinctVertices.getD b 0)) ∧
      ∀ a < G.distinctVertices.length, a ∉ A → ∃ b ∈ A,
        G.toSimpleGraph.Adj (G.distinctVertices.getD a 0) (G.distinctVertices.getD b 0) := by
  obtain ⟨S, hS⟩ := G.indepNum_mem_IndependentSet
  let f : {v // v ∈ G.vertices} ↪ ℕ := G.vertexEquiv.symm.toEmbedding.trans Fin.valEmbedding
  have hf (v) : G.distinctVertices.getD (f v) 0 = v := by
    rw [show f v = G.vertexEquiv.symm v from rfl, ← Graph.vertexEquiv_apply, Equiv.apply_symm_apply]
  refine ⟨S.map f, fun a ha => ?_, by rw [card_map, hS.card_eq], ?_, fun a ha haS => ?_⟩
  · obtain ⟨v, -, rfl⟩ := mem_map.1 ha
    exact (G.vertexEquiv.symm v).isLt
  · simp only [mem_map]
    rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ hadj
    rw [hf, hf] at hadj
    exact hS.isIndepSet hv hw (fun h => hadj.ne (by rw [h])) (Graph.induced_adj.2 hadj)
  · have hu : G.vertexEquiv ⟨a, ha⟩ ∉ S := fun h => haS (mem_map.2 ⟨_, h, by simp [f]⟩)
    obtain ⟨v, hv, hadj⟩ := exists_adj_mem_of_isNIndepSet_indepNum hS hu
    refine ⟨f v, mem_map_of_mem f hv, ?_⟩
    rw [hf, ← Graph.vertexEquiv_apply G ⟨a, ha⟩]
    exact Graph.induced_adj.1 hadj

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

/-- The congestion game of `indepSetToCongestionCE` on `G`: the vertex at position `i` is player
`i`, and the private resource of player `i` is resource `|E| + i`. -/
private def indepSetCode (G : Graph) : CongestionCode :=
  let es := indepEdgePairs G
  ⟨(List.range G.distinctVertices.length).map fun i =>
      [ (List.range es.length).filter (fun e =>
            let p := es.getD e (0, 0)
            decide (p.1 = i) || decide (p.2 = i)),
        [es.length + i] ],
    List.replicate es.length [0, 2] ++ List.replicate G.distinctVertices.length [1]⟩

/-- Reduction from `IndependentSet` to `CongestionHasCorrelatedCostLe`:
each of the `n` distinct vertices is a player with strategy `0` ("in", taking all incident edge
resources with latency `[0, 2]`) and strategy `1` ("out", taking its private opt-out resource with
latency `[1]`), with target social cost `n - m`. -/
def indepSetToCongestionCE (x : IndependentSetInstance) : CongestionCorrelatedCostInstance :=
  if x.m ≤ x.graph.distinctVertices.length then
    ⟨indepSetCode x.graph, x.graph.distinctVertices.length - x.m⟩
  else
    congestionNoInstance

private theorem congestionNoInstance_notMem :
    congestionNoInstance ∉ CongestionHasCorrelatedCostLe := by
  set c := congestionNoInstance.game
  have hp : c.players = 1 := by simp [c, congestionNoInstance, CongestionCode.players_def]
  have hr : c.resources = 1 := by simp [c, congestionNoInstance, CongestionCode.resources_def]
  -- The only player uses the only resource, whose latency at load `1` is `1`.
  have hcost (s : ∀ i : Fin c.players, Fin (c.numStrategies i)) :
      c.toGame.toCostGame.socialCost s = 1 := by
    have hs (i : Fin c.players) : (s i).val = 0 := by
      have := (s i).isLt
      simp [c, congestionNoInstance, CongestionCode.numStrategies_def,
        CongestionCode.strategies_def, show i.val = 0 by omega] at this
      omega
    have hload (e : Fin c.resources) : c.toGame.load s e = 1 := by
      rw [CongestionGame.load, filter_true_of_mem fun i _ => ?_, card_univ, Fintype.card_fin, hp]
      simp only [CongestionCode.toGame_resources, mem_filter, mem_univ, true_and, hs]
      simp [c, congestionNoInstance,
        CongestionCode.strategy_def, CongestionCode.strategies_def, show i.val = 0 by omega,
        show e.val = 0 by omega]
    rw [CongestionGame.socialCost_toCostGame,
      Fintype.sum_eq_single ⟨0, by omega⟩ fun e he => (he (Fin.ext (by omega))).elim, hload,
      CongestionCode.toGame_latency]
    simp [c, congestionNoInstance, CongestionCode.costs_def]
  rintro ⟨σ, -, hle⟩
  have hsum : σ.weights.sum (fun s w => w * c.toGame.toCostGame.socialCost s) = 1 := by
    simp_rw [hcost, mul_one]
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

/-- The positions of the players that play their strategy `0` in a profile of `c.toGame`. -/
private def inSet {c : CongestionCode} (s : ∀ i : Fin c.players, Fin (c.numStrategies i)) :
    Finset ℕ :=
  (univ.filter fun i => (s i).val = 0).map Fin.valEmbedding

section InSet

variable {c : CongestionCode} {s : ∀ i : Fin c.players, Fin (c.numStrategies i)}

private theorem mem_inSet {k : ℕ} : k ∈ inSet s ↔ ∃ h : k < c.players, (s ⟨k, h⟩).val = 0 := by
  simp only [inSet, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
  exact ⟨fun ⟨i, hi, hk⟩ => hk ▸ ⟨i.isLt, hi⟩, fun ⟨h, hk⟩ => ⟨⟨k, h⟩, hk, rfl⟩⟩

private theorem val_mem_inSet (i : Fin c.players) : i.val ∈ inSet s ↔ (s i).val = 0 := by
  simp [mem_inSet]

private theorem lt_of_mem_inSet {k : ℕ} (hk : k ∈ inSet s) : k < c.players :=
  (mem_inSet.1 hk).1

private theorem mem_inSet_update {k : ℕ} {i : Fin c.players} (a : Fin (c.numStrategies i))
    (hk : k ≠ i.val) : k ∈ inSet (update s i a) ↔ k ∈ inSet s := by
  simp only [mem_inSet]
  exact exists_congr fun h => by rw [update_of_ne (fun h' => hk (by rw [← h']))]

end InSet

/-- The edges of `G` (positions in `indepEdgePairs G`) whose both endpoints lie in `A`. -/
private def badEdges (G : Graph) (A : Finset ℕ) : Finset ℕ :=
  (range (indepEdgePairs G).length).filter fun k =>
    ((indepEdgePairs G).getD k (0, 0)).1 ∈ A ∧ ((indepEdgePairs G).getD k (0, 0)).2 ∈ A

section IndepSetCode

variable {G : Graph}

private theorem getD_mem_indepEdgePairs {k : ℕ} (hk : k < (indepEdgePairs G).length) :
    (indepEdgePairs G).getD k (0, 0) ∈ indepEdgePairs G := by
  rw [List.getD_eq_getElem _ _ hk]
  exact List.getElem_mem hk

private theorem mem_badEdges {A : Finset ℕ} {k : ℕ} :
    k ∈ badEdges G A ↔ k < (indepEdgePairs G).length ∧
      ((indepEdgePairs G).getD k (0, 0)).1 ∈ A ∧ ((indepEdgePairs G).getD k (0, 0)).2 ∈ A := by
  simp [badEdges]

/-- Two adjacent positions in `A` span an edge of `badEdges G A`. -/
private theorem badEdges_nonempty {A : Finset ℕ} {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A)
    (han : a < G.distinctVertices.length) (hbn : b < G.distinctVertices.length)
    (hadj : G.toSimpleGraph.Adj (G.distinctVertices.getD a 0) (G.distinctVertices.getD b 0)) :
    (badEdges G A).Nonempty := by
  wlog hab : a < b generalizing a b
  · exact this hb ha hbn han hadj.symm
      (lt_of_le_of_ne (not_lt.1 hab) fun h => hadj.ne (by rw [h]))
  obtain ⟨k, hk, hkab⟩ :=
    List.getElem_of_mem (mem_indepEdgePairs_iff (p := (a, b)).2 ⟨han, hbn, hab, hadj⟩)
  exact ⟨k, mem_badEdges.2 ⟨hk, by rw [List.getD_eq_getElem _ _ hk, hkab]; exact ⟨ha, hb⟩⟩⟩

@[simp]
private theorem players_indepSetCode :
    (indepSetCode G).players = G.distinctVertices.length := by
  simp [indepSetCode, CongestionCode.players_def]

private theorem resources_indepSetCode :
    (indepSetCode G).resources = (indepEdgePairs G).length + G.distinctVertices.length := by
  simp [indepSetCode, CongestionCode.resources_def]

private theorem numStrategies_indepSetCode (i : Fin (indepSetCode G).players) :
    (indepSetCode G).numStrategies i = 2 := by
  have hi : i.val < G.distinctVertices.length := by simpa using i.isLt
  simp [indepSetCode, CongestionCode.numStrategies_def, CongestionCode.strategies_def, hi]

/-- Strategy `0` of player `i` uses the edges at `i`; strategy `1` uses its own resource
`|E| + i`. -/
private theorem mem_strategy_indepSetCode {i k e : ℕ} (hi : i < G.distinctVertices.length) :
    e ∈ (indepSetCode G).strategy i k ↔
      k = 0 ∧ e < (indepEdgePairs G).length ∧
          (((indepEdgePairs G).getD e (0, 0)).1 = i ∨ ((indepEdgePairs G).getD e (0, 0)).2 = i) ∨
        k = 1 ∧ e = (indepEdgePairs G).length + i := by
  rcases k with _ | _ | k <;>
    simp [indepSetCode, CongestionCode.strategy_def, CongestionCode.strategies_def, hi]

private theorem costs_indepSetCode {e : ℕ} (he : e < (indepSetCode G).resources) :
    (indepSetCode G).costs e = if e < (indepEdgePairs G).length then [0, 2] else [1] := by
  rw [resources_indepSetCode] at he
  simp only [indepSetCode, CongestionCode.costs_def, List.getD_eq_getElem?_getD]
  split_ifs with h
  · rw [List.getElem?_append_left (by simpa using h)]
    simp [h]
  · rw [List.getElem?_append_right (by simpa using h)]
    simp [show e - (indepEdgePairs G).length < G.distinctVertices.length by omega]

/-- The load of an edge resource is the number of its endpoints in `inSet s`; the load of the
private resource `|E| + i` is `1` exactly when `i ∉ inSet s`. -/
private theorem load_indepSetCode
    (s : ∀ i : Fin (indepSetCode G).players, Fin ((indepSetCode G).numStrategies i))
    (e : Fin (indepSetCode G).resources) :
    (indepSetCode G).toGame.load s e =
      if e.val < (indepEdgePairs G).length then
        (if ((indepEdgePairs G).getD e (0, 0)).1 ∈ inSet s then 1 else 0) +
          if ((indepEdgePairs G).getD e (0, 0)).2 ∈ inSet s then 1 else 0
      else if e.val - (indepEdgePairs G).length ∈ inSet s then 0 else 1 := by
  have he' := e.isLt.trans_eq resources_indepSetCode
  generalize hq : (indepEdgePairs G).getD e (0, 0) = q
  have hmem (i : Fin (indepSetCode G).players) : e ∈ (indepSetCode G).toGame.resources i (s i) ↔
      (s i).val = 0 ∧ e.val < (indepEdgePairs G).length ∧ (q.1 = i ∨ q.2 = i) ∨
        (s i).val = 1 ∧ e.val = (indepEdgePairs G).length + i := by
    simp only [CongestionCode.toGame_resources, mem_filter, mem_univ, true_and,
      mem_strategy_indepSetCode (i.isLt.trans_eq players_indepSetCode), hq]
  have hs (i : Fin (indepSetCode G).players) : (s i).val < 2 :=
    (s i).isLt.trans_eq (numStrategies_indepSetCode i)
  rw [CongestionGame.load, card_filter]
  by_cases he : e.val < (indepEdgePairs G).length
  · obtain ⟨h1, h2, h12, -⟩ := hq ▸ mem_indepEdgePairs_iff.1 (getD_mem_indepEdgePairs he)
    have hterm (i : Fin (indepSetCode G).players) :
        (if e ∈ (indepSetCode G).toGame.resources i (s i) then 1 else 0) =
          (if i.val = q.1 then if i.val ∈ inSet s then 1 else 0 else 0) +
            if i.val = q.2 then if i.val ∈ inSet s then 1 else 0 else 0 := by
      have := hs i
      simp only [hmem, val_mem_inSet]
      split_ifs <;> omega
    rw [sum_congr rfl fun i _ => hterm i, ite_eq_left he]
    refine (Fin.sum_univ_eq_sum_range (fun k => (if k = q.1 then if k ∈ inSet s then 1 else 0
      else 0) + if k = q.2 then if k ∈ inSet s then 1 else 0 else 0) _).trans ?_
    simp [sum_add_distrib, h1, h2]
  · have hterm (i : Fin (indepSetCode G).players) :
        (if e ∈ (indepSetCode G).toGame.resources i (s i) then 1 else 0) =
          if i.val = e.val - (indepEdgePairs G).length then
            if i.val ∈ inSet s then 0 else 1 else 0 := by
      have := hs i
      simp only [hmem, val_mem_inSet]
      split_ifs <;> omega
    rw [sum_congr rfl fun i _ => hterm i, ite_eq_right he]
    refine (Fin.sum_univ_eq_sum_range (fun k => if k = e.val - (indepEdgePairs G).length then
      if k ∈ inSet s then 0 else 1 else 0) _).trans ?_
    simp [show e.val - (indepEdgePairs G).length < G.distinctVertices.length by omega]

/-- A sum over the resources of a function of each resource's cost table and load: the edges
contribute through their endpoints in `inSet s`, the private resources through the players outside
`inSet s`. -/
private theorem sum_costs_load_indepSetCode
    (s : ∀ i : Fin (indepSetCode G).players, Fin ((indepSetCode G).numStrategies i))
    (F : List ℕ → ℕ → ℝ) :
    ∑ e : Fin (indepSetCode G).resources,
        F ((indepSetCode G).costs e) ((indepSetCode G).toGame.load s e) =
      ∑ k ∈ range (indepEdgePairs G).length, F [0, 2]
          ((if ((indepEdgePairs G).getD k (0, 0)).1 ∈ inSet s then 1 else 0) +
            if ((indepEdgePairs G).getD k (0, 0)).2 ∈ inSet s then 1 else 0) +
        ∑ i ∈ range G.distinctVertices.length, F [1] (if i ∈ inSet s then 0 else 1) := by
  set g : ℕ → ℝ := fun k => if k < (indepEdgePairs G).length then
      F [0, 2] ((if ((indepEdgePairs G).getD k (0, 0)).1 ∈ inSet s then 1 else 0) +
        if ((indepEdgePairs G).getD k (0, 0)).2 ∈ inSet s then 1 else 0)
    else F [1] (if k - (indepEdgePairs G).length ∈ inSet s then 0 else 1) with hg
  have h (e : Fin (indepSetCode G).resources) :
      F ((indepSetCode G).costs e) ((indepSetCode G).toGame.load s e) = g e.val := by
    rw [costs_indepSetCode e.isLt, load_indepSetCode]
    by_cases he : e.val < (indepEdgePairs G).length <;> simp only [hg, he, ↓reduceIte]
  rw [sum_congr rfl fun e _ => h e, Fin.sum_univ_eq_sum_range g, resources_indepSetCode,
    sum_range_add]
  congr 1
  · exact sum_congr rfl fun k hk => ite_eq_left (mem_range.1 hk)
  · exact sum_congr rfl fun i _ => by simp [hg]

/-- Evaluation of `sum_costs_load_indepSetCode` when an edge contributes `w` exactly when both
endpoints are in and a private resource contributes `1` exactly when its player is out. -/
private theorem sum_costs_load_indepSetCode_eq
    (s : ∀ i : Fin (indepSetCode G).players, Fin ((indepSetCode G).numStrategies i))
    (F : List ℕ → ℕ → ℝ) (w : ℕ) (h0 : F [0, 2] 0 = 0) (h1 : F [0, 2] 1 = 0)
    (h2 : F [0, 2] 2 = w) (h0' : F [1] 0 = 0) (h1' : F [1] 1 = 1) :
    ∑ e : Fin (indepSetCode G).resources,
        F ((indepSetCode G).costs e) ((indepSetCode G).toGame.load s e) =
      ((G.distinctVertices.length - (inSet s).card + w * (badEdges G (inSet s)).card : ℕ) : ℝ) := by
  have hsub : inSet s ⊆ range G.distinctVertices.length := fun k hk =>
    mem_range.2 ((lt_of_mem_inSet hk).trans_eq players_indepSetCode)
  have hout : ((range G.distinctVertices.length).filter (· ∉ inSet s)).card =
      G.distinctVertices.length - (inSet s).card := by
    rw [filter_not, filter_mem_eq_inter, inter_eq_right.2 hsub, card_sdiff_of_subset hsub,
      card_range]
  rw [sum_costs_load_indepSetCode]
  have hedge (k : ℕ) : F [0, 2] ((if ((indepEdgePairs G).getD k (0, 0)).1 ∈ inSet s then 1 else 0) +
      if ((indepEdgePairs G).getD k (0, 0)).2 ∈ inSet s then 1 else 0) =
      if ((indepEdgePairs G).getD k (0, 0)).1 ∈ inSet s ∧
        ((indepEdgePairs G).getD k (0, 0)).2 ∈ inSet s then (w : ℝ) else 0 := by
    split_ifs <;> simp_all
  have hpriv (i : ℕ) : F [1] (if i ∈ inSet s then 0 else 1) = if i ∉ inSet s then 1 else 0 := by
    split_ifs <;> simp_all
  simp only [hedge, hpriv]
  rw [← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hout]
  change (((badEdges G (inSet s)).card : ℕ) : ℝ) * w + _ = _
  push_cast
  ring

/-- **Social cost of the reduction**: `n - |I| + 4 · #(edges inside I)` for `I = inSet s`. -/
private theorem socialCost_indepSetCode
    (s : ∀ i : Fin (indepSetCode G).players, Fin ((indepSetCode G).numStrategies i)) :
    (indepSetCode G).toGame.toCostGame.socialCost s =
      ((G.distinctVertices.length - (inSet s).card + 4 * (badEdges G (inSet s)).card : ℕ) : ℝ) := by
  rw [CongestionGame.socialCost_toCostGame]
  simp only [CongestionCode.toGame_latency]
  exact sum_costs_load_indepSetCode_eq s (fun t k => (k : ℝ) * (t.getD (k - 1) 0 : ℝ)) 4
    (by simp) (by simp) (by norm_num) (by simp) (by simp)

/-- **Rosenthal potential of the reduction**: `n - |I| + 2 · #(edges inside I)` for
`I = inSet s`. -/
private theorem rosenthalPotential_indepSetCode
    (s : ∀ i : Fin (indepSetCode G).players, Fin ((indepSetCode G).numStrategies i)) :
    (indepSetCode G).toGame.rosenthalPotential s =
      ((G.distinctVertices.length - (inSet s).card + 2 * (badEdges G (inSet s)).card : ℕ) : ℝ) := by
  rw [CongestionGame.rosenthalPotential_def]
  simp only [CongestionCode.toGame_latency, Nat.add_sub_cancel]
  exact sum_costs_load_indepSetCode_eq s (fun t k => ∑ j ∈ range k, (t.getD j 0 : ℝ)) 2
    (by simp) (by simp) (by simp [sum_range_succ]) (by simp) (by simp)

end IndepSetCode

/-- Correctness of `indepSetToCongestionCE`: `x ∈ IndependentSet ↔ indepSetToCongestionCE x ∈
CongestionHasCorrelatedCostLe`. -/
theorem indepSetToCongestionCE_mem_iff (x : IndependentSetInstance) :
    indepSetToCongestionCE x ∈ CongestionHasCorrelatedCostLe ↔ x ∈ IndependentSet := by
  rw [indepSetToCongestionCE]
  set G := x.graph
  set n := G.distinctVertices.length
  split_ifs with hmn
  swap
  · refine ⟨fun h => (congestionNoInstance_notMem h).elim, fun hx => (hmn ?_).elim⟩
    have := Graph.le_card_of_mem_IndependentSet hx
    rwa [← Graph.length_distinctVertices] at this
  set c := indepSetCode G
  have hlt (i : Fin c.players) : i.val < n := i.isLt.trans_eq players_indepSetCode
  have hin (s : ∀ i : Fin c.players, Fin (c.numStrategies i)) {k} (hk : k ∈ inSet s) : k < n :=
    (lt_of_mem_inSet hk).trans_eq players_indepSetCode
  constructor
  · -- Some profile `s` costs at most `n - m`. Dropping one endpoint of each edge inside
    -- `inSet s` leaves at least `|inSet s| - #(edges inside) ≥ m` independent positions.
    rintro ⟨σ, -, hle⟩
    obtain ⟨s, hs⟩ := exists_le_of_sum_le σ (fun s => c.toGame.toCostGame.socialCost s)
      (T := ((n - x.m : ℕ) : ℝ)) hle
    have hcost : n - (inSet s).card + 4 * (badEdges G (inSet s)).card ≤ n - x.m := by
      exact_mod_cast (socialCost_indepSetCode s).symm.trans_le hs
    have hA : (inSet s).card ≤ n :=
      (card_le_card fun k hk => mem_range.2 (hin s hk)).trans_eq (card_range n)
    set first := (badEdges G (inSet s)).image fun k => ((indepEdgePairs G).getD k (0, 0)).1
    refine mem_IndependentSet_of_positions (A := inSet s \ first)
      (fun a ha => hin s (mem_sdiff.1 ha).1) ?_ fun a ha b hb hadj => ?_
    · have := le_card_sdiff first (inSet s)
      have : first.card ≤ (badEdges G (inSet s)).card := card_image_le
      omega
    · obtain ⟨k, hk⟩ := badEdges_nonempty ha hb (hin s (mem_sdiff.1 ha).1)
        (hin s (mem_sdiff.1 hb).1) hadj
      obtain ⟨hk, h1, h2⟩ := mem_badEdges.1 hk
      exact (mem_sdiff.1 h1).2 (mem_image_of_mem _
        (mem_badEdges.2 ⟨hk, (mem_sdiff.1 h1).1, (mem_sdiff.1 h2).1⟩))
  · -- A maximum independent set `A`, played as strategy `0`, is a pure Nash equilibrium of social
    -- cost `n - |A| ≤ n - m`: by maximality, a player joining `A` congests an edge.
    intro hx
    obtain ⟨A, hAn, hAcard, hind, hmax⟩ := exists_maximum_indep_positions G
    have hbad : badEdges G A = ∅ := by
      refine eq_empty_of_forall_notMem fun k hk => ?_
      obtain ⟨hk, h1, h2⟩ := mem_badEdges.1 hk
      exact hind _ h1 _ h2 (mem_indepEdgePairs_iff.1 (getD_mem_indepEdgePairs hk)).2.2.2
    let s : ∀ i : Fin c.players, Fin (c.numStrategies i) := fun i =>
      ⟨if i.val ∈ A then 0 else 1, by rw [numStrategies_indepSetCode]; split_ifs <;> omega⟩
    have hsA : inSet s = A := by
      ext k
      refine ⟨fun hk => ?_, fun hk => mem_inSet.2 ⟨(hAn k hk).trans_eq players_indepSetCode.symm,
        by simp [s, hk]⟩⟩
      obtain ⟨h, h0⟩ := mem_inSet.1 hk
      by_contra hkA
      simp [s, hkA] at h0
    have hpure : c.toGame.toCostGame.IsPureNash s := by
      rw [c.toGame.isExactPotential_rosenthalPotential.isOrdinalPotential.isPureNash_iff]
      intro i a
      rw [rosenthalPotential_indepSetCode, rosenthalPotential_indepSetCode, Nat.cast_le, hsA, hbad,
        card_empty]
      set A' := inSet (update s i a)
      have hA' (k) (hk : k ≠ i.val) : k ∈ A' ↔ k ∈ A := hsA ▸ mem_inSet_update a hk
      by_cases hi : i.val ∈ A' ∧ i.val ∉ A
      · obtain ⟨j, hj, hadj⟩ := hmax i (hlt i) hi.2
        have hji : j ≠ i.val := fun h => hadj.ne (by rw [h])
        have := (badEdges_nonempty hi.1 ((hA' j hji).2 hj) (hlt i) (hAn j hj) hadj).card_pos
        have hsub : A' ⊆ insert i.val A := fun k hk => by
          by_cases h : k = i.val
          · exact h ▸ mem_insert_self _ _
          · exact mem_insert_of_mem ((hA' k h).1 hk)
        have := (card_le_card hsub).trans (card_insert_le _ _)
        omega
      · have hsub : A' ⊆ A := fun k hk => by
          by_cases h : k = i.val
          · subst h
            by_contra hkA
            exact hi ⟨hk, hkA⟩
          · exact (hA' k h).1 hk
        have := card_le_card hsub
        omega
    refine ⟨.single s, hpure.isCorrelatedEquilibrium, ?_⟩
    rw [Convexity.StdSimplex.weights_single, Finsupp.sum_single_index (zero_mul _), one_mul]
    change c.toGame.toCostGame.socialCost s ≤ ((n - x.m : ℕ) : ℝ)
    rw [socialCost_indepSetCode, hsA, hbad, card_empty, Nat.cast_le]
    have := hAcard ▸ Graph.le_indepNum_iff.2 hx
    omega

/-- `indepEdgePairs` is computable in polynomial time. -/
@[fun_prop]
private theorem computableInPolyTime_indepEdgePairs :
    ComputableInPolyTime indepEdgePairs encGraph (encList (encProd encUnary encUnary)) := by
  unfold indepEdgePairs
  fun_prop

/-- The reduction `indepSetToCongestionCE` is computable in polynomial time on a multi-tape Turing
machine. -/
@[fun_prop]
theorem computableInPolyTime_indepSetToCongestionCE :
    ComputableInPolyTime indepSetToCongestionCE
      encIndependentSetInstance encCongestionCorrelatedCostInstance := by
  have _ : ComputableInPolyTime (fun x : IndependentSetInstance => indepSetCode x.graph)
      encIndependentSetInstance encCongestion := by
    polytime [indepSetCode]
  polytime [indepSetToCongestionCE]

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
@[expose] def numPlayers (c : BinaryGraphicalGameCode) : ℕ := c.neighbors.length

/-- The undirected interaction graph on `Fin c.numPlayers`, symmetrizing `neighbors`. -/
@[expose] def interactionGraph (c : BinaryGraphicalGameCode) : SimpleGraph (Fin c.numPlayers) :=
  SimpleGraph.fromRel fun i j => j.val ∈ c.neighbors.getD i.val []

/-- Computable decidability of adjacency in `c.interactionGraph`. -/
instance instDecidableRelInteractionGraphAdj (c : BinaryGraphicalGameCode) :
    DecidableRel c.interactionGraph.Adj := fun i j =>
  inferInstanceAs (Decidable
    (i ≠ j ∧ (j.val ∈ c.neighbors.getD i.val [] ∨ i.val ∈ c.neighbors.getD j.val [])))

/-- **Well-formedness of an explicit binary graphical game code**: `payoffTables` has one entry per
player, every listed neighborhood contains distinct in-bounds non-self player indices, adjacency
lists are symmetric, and each player's local payoff table has complete explicit length
`2 ^ (1 + (c.neighbors.getD i.val []).length)` (equivalently
`2 ^ (1 + c.interactionGraph.degree i)`), ruling out exponential zero-padding compression and
asymmetric degree blowup. -/
structure WellFormed (c : BinaryGraphicalGameCode) : Prop where
  /-- `payoffTables` has one entry per player. -/
  payoffTables_length : c.payoffTables.length = c.numPlayers
  /-- Every listed neighbor index is in bounds and distinct from the player itself. -/
  neighbors_mem_lt_ne : ∀ i : Fin c.numPlayers, ∀ k ∈ c.neighbors.getD i.val [],
    k < c.numPlayers ∧ k ≠ i.val
  /-- Each player's listed neighborhood has no duplicates. -/
  neighbors_nodup : ∀ i : Fin c.numPlayers, (c.neighbors.getD i.val []).Nodup
  /-- Listed neighborhoods are symmetric across players. -/
  neighbors_symm : ∀ i j : Fin c.numPlayers,
    j.val ∈ c.neighbors.getD i.val [] ↔ i.val ∈ c.neighbors.getD j.val []
  /-- Each player's local payoff table has exact length `2 ^ (1 + deg(i))`. -/
  payoffTable_length : ∀ i : Fin c.numPlayers,
    (c.payoffTables.getD i.val []).length = 2 ^ (1 + (c.neighbors.getD i.val []).length)

/-- On a well-formed graphical game code, player `i`'s listed neighborhood length equals its exact
degree in the undirected interaction graph `c.interactionGraph`. -/
theorem WellFormed.neighbors_length_eq_degree {c : BinaryGraphicalGameCode} (hc : c.WellFormed)
    (i : Fin c.numPlayers) :
    (c.neighbors.getD i.val []).length = c.interactionGraph.degree i := by
  have hnodup := hc.neighbors_nodup i
  have hset : (c.neighbors.getD i.val []).toFinset =
      (c.interactionGraph.neighborFinset i).map Fin.valEmbedding := by
    ext k
    simp only [List.mem_toFinset, mem_map, SimpleGraph.mem_neighborFinset, Fin.valEmbedding_apply]
    simp only [interactionGraph, SimpleGraph.fromRel_adj]
    constructor
    · intro hk
      obtain ⟨hklt, hkne⟩ := hc.neighbors_mem_lt_ne i k hk
      exact ⟨⟨k, hklt⟩, ⟨fun h => hkne (congrArg Fin.val h.symm), Or.inl hk⟩, rfl⟩
    · rintro ⟨j, ⟨-, hdir | hrev⟩, rfl⟩
      · exact hdir
      · exact (hc.neighbors_symm i j).2 hrev
  rw [← List.toFinset_card_of_nodup hnodup, hset, card_map,
    SimpleGraph.card_neighborFinset_eq_degree]

/-- On a well-formed graphical game code, player `i`'s explicit payoff table has exact length
`2 ^ (1 + c.interactionGraph.degree i)`. -/
theorem WellFormed.payoffTable_length_eq_pow_degree {c : BinaryGraphicalGameCode}
    (hc : c.WellFormed) (i : Fin c.numPlayers) :
    (c.payoffTables.getD i.val []).length = 2 ^ (1 + c.interactionGraph.degree i) := by
  rw [← hc.neighbors_length_eq_degree i]
  exact hc.payoffTable_length i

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

/-- **Optimal correlated equilibrium (maximum social welfare) in well-formed binary graphical
games**: instances `(c, W)` where `c` is well-formed (`BinaryGraphicalGameCode.WellFormed`, with
symmetric duplicate-free neighborhoods and complete `2 ^ (1 + deg(i))`-entry payoff tables) and
`c.toGraphicalGame` admits a correlated equilibrium with expected social welfare at least `W`. -/
@[expose] def BinaryGraphicalHasCorrelatedWelfareGe :
    Set BinaryGraphicalCorrelatedWelfareInstance :=
  {x | x.game.WellFormed ∧
      ∃ σ : Convexity.StdSimplex ℝ (Fin x.game.numPlayers → Bool),
        x.game.toGraphicalGame.toCostGame.IsCorrelatedEquilibrium σ ∧
        (x.welfareBound : ℝ) ≤
          σ.weights.sum (fun s w =>
            w * ∑ i : Fin x.game.numPlayers, x.game.toGraphicalGame.payoff i s)}

/-- **Optimal correlated equilibrium in degree-`≤ 4` `{0, 1}`-payoff binary graphical games**:
well-formed instances in `BinaryGraphicalHasCorrelatedWelfareGe` whose undirected interaction graph
has maximum degree at most `4` and whose explicit payoff table entries all lie in `{0, 1}`. -/
@[expose] def BinaryGraphicalDegFourZeroOneHasCorrelatedWelfareGe :
    Set BinaryGraphicalCorrelatedWelfareInstance :=
  {x | x ∈ BinaryGraphicalHasCorrelatedWelfareGe ∧
      (∀ i : Fin x.game.numPlayers, x.game.interactionGraph.degree i ≤ 4) ∧
      ∀ i : Fin x.game.numPlayers, ∀ v ∈ x.game.payoffTables.getD i.val [], v ≤ 1}

/-- Fixed NO-instance for `BinaryGraphicalHasCorrelatedWelfareGe`: 1 player with zero payoffs and
welfare threshold `1`. -/
private def graphicalNoInstance : BinaryGraphicalCorrelatedWelfareInstance :=
  ⟨⟨[[]], [[0, 0]]⟩, 1⟩

private theorem graphicalNoInstance_wellFormed : graphicalNoInstance.game.WellFormed where
  payoffTables_length := rfl
  neighbors_mem_lt_ne i _ hk := by
    simp [graphicalNoInstance, Nat.lt_one_iff.1 i.isLt] at hk
  neighbors_nodup i := by simp [graphicalNoInstance, Nat.lt_one_iff.1 i.isLt]
  neighbors_symm i j := by
    simp [graphicalNoInstance, Nat.lt_one_iff.1 i.isLt, Nat.lt_one_iff.1 j.isLt]
  payoffTable_length i := by simp [graphicalNoInstance, Nat.lt_one_iff.1 i.isLt]

private theorem graphicalNoInstance_notMem :
    graphicalNoInstance ∉ BinaryGraphicalHasCorrelatedWelfareGe := by
  rintro ⟨-, σ, -, hge⟩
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

private theorem threeSATThreeToGraphicalCE_numPlayers_eq {φ : CNF ℕ}
    (hguard : ThreeSATThree.syntaxCheck φ = true) :
    (threeSATThreeToGraphicalCE φ).game.numPlayers =
      (SAT.toSparseIndependentSet φ).graph.distinctVertices.length := by
  simp [threeSATThreeToGraphicalCE, hguard, BinaryGraphicalGameCode.numPlayers]

private theorem threeSATThreeToGraphicalCE_neighbors_getD_eq {φ : CNF ℕ}
    (hguard : ThreeSATThree.syntaxCheck φ = true)
    (i : Fin (threeSATThreeToGraphicalCE φ).game.numPlayers) :
    let G := (SAT.toSparseIndependentSet φ).graph
    let vs := G.distinctVertices
    (threeSATThreeToGraphicalCE φ).game.neighbors.getD i.val [] =
      (List.range vs.length).filter fun j => G.adjBool (vs.getD i.val 0) (vs.getD j 0) := by
  have hi : i.val < (SAT.toSparseIndependentSet φ).graph.distinctVertices.length :=
    i.isLt.trans_eq (threeSATThreeToGraphicalCE_numPlayers_eq hguard)
  simp [threeSATThreeToGraphicalCE, hguard, hi]

private theorem threeSATThreeToGraphicalCE_payoffTables_getD_eq {φ : CNF ℕ}
    (hguard : ThreeSATThree.syntaxCheck φ = true)
    (i : Fin (threeSATThreeToGraphicalCE φ).game.numPlayers) :
    (threeSATThreeToGraphicalCE φ).game.payoffTables.getD i.val [] =
      (List.range (tableSizeBounded
        ((threeSATThreeToGraphicalCE φ).game.neighbors.getD i.val []).length)).map
        fun k => if k = 1 then 1 else 0 := by
  have hi : i.val < (SAT.toSparseIndependentSet φ).graph.distinctVertices.length :=
    i.isLt.trans_eq (threeSATThreeToGraphicalCE_numPlayers_eq hguard)
  simp [threeSATThreeToGraphicalCE, hguard, hi]

/-- Every player in the graphical game produced by `threeSATThreeToGraphicalCE φ` has degree at most
`4` and a complete explicit `2 ^ (1 + deg(i))`-entry payoff table. -/
private theorem threeSATThreeToGraphicalCE_full_tables (φ : CNF ℕ)
    (i : Fin (threeSATThreeToGraphicalCE φ).game.numPlayers) :
    ((threeSATThreeToGraphicalCE φ).game.neighbors.getD i.val []).length ≤ 4 ∧
    ((threeSATThreeToGraphicalCE φ).game.payoffTables.getD i.val []).length =
      2 ^ (1 + ((threeSATThreeToGraphicalCE φ).game.neighbors.getD i.val []).length) := by
  by_cases hguard : ThreeSATThree.syntaxCheck φ = true
  · obtain ⟨hw, ho⟩ := (ThreeSATThree.syntaxCheck_iff φ).1 hguard
    set G := (SAT.toSparseIndependentSet φ).graph
    set vs := G.distinctVertices
    have hi : i.val < vs.length :=
      i.isLt.trans_eq (threeSATThreeToGraphicalCE_numPlayers_eq hguard)
    have hnbr_eq := threeSATThreeToGraphicalCE_neighbors_getD_eq hguard i
    have htab_len : ((threeSATThreeToGraphicalCE φ).game.payoffTables.getD i.val []).length =
        tableSizeBounded ((threeSATThreeToGraphicalCE φ).game.neighbors.getD i.val []).length := by
      rw [threeSATThreeToGraphicalCE_payoffTables_getD_eq hguard i, List.length_map,
        List.length_range]
    -- Show the index-filtered list has the exact same length as `vs.filter (G.adjBool u ·)`.
    have hlen_eq : ((List.range vs.length).filter fun j =>
          G.adjBool (vs.getD i.val 0) (vs.getD j 0)).length =
        (vs.filter fun w => G.adjBool (vs.getD i.val 0) w).length := by
      set u := vs.getD i.val 0
      have hvs_eq : vs = (List.range vs.length).map (fun j => vs.getD j 0) := by
        apply List.ext_getElem
        · simp
        · intro k hk1 _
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
    revert i
    rw [hno]
    intro i
    exact ⟨by simp [graphicalNoInstance, Nat.lt_one_iff.1 i.isLt],
      graphicalNoInstance_wellFormed.payoffTable_length i⟩

/-- The graphical game code emitted by `threeSATThreeToGraphicalCE φ` is always well-formed:
symmetric, duplicate-free, loopless in-bounds neighborhoods with full explicit
`2 ^ (1 + deg(i))`-entry local payoff tables. -/
theorem threeSATThreeToGraphicalCE_wellFormed (φ : CNF ℕ) :
    (threeSATThreeToGraphicalCE φ).game.WellFormed := by
  by_cases hguard : ThreeSATThree.syntaxCheck φ = true
  · have hnum := threeSATThreeToGraphicalCE_numPlayers_eq hguard
    have hnbr := threeSATThreeToGraphicalCE_neighbors_getD_eq hguard
    refine
      { payoffTables_length := by
          simp [threeSATThreeToGraphicalCE, hguard, BinaryGraphicalGameCode.numPlayers]
        neighbors_mem_lt_ne := fun i k hk => ?_
        neighbors_nodup := fun i => (hnbr i).symm ▸ List.nodup_range.filter _
        neighbors_symm := fun i j => ?_
        payoffTable_length := fun i => (threeSATThreeToGraphicalCE_full_tables φ i).2 }
    · rw [hnbr i, List.mem_filter, List.mem_range, Graph.adjBool_eq_true_iff] at hk
      refine ⟨hnum.symm ▸ hk.1, fun hki => hk.2.ne ?_⟩
      rw [hki]
    · rw [hnbr i, hnbr j, List.mem_filter, List.mem_filter, List.mem_range, List.mem_range,
        Graph.adjBool_eq_true_iff, Graph.adjBool_eq_true_iff]
      exact ⟨fun h => ⟨i.isLt.trans_eq hnum, h.2.symm⟩,
        fun h => ⟨j.isLt.trans_eq hnum, h.2.symm⟩⟩
  · have hno : threeSATThreeToGraphicalCE φ = graphicalNoInstance := by
      simp [threeSATThreeToGraphicalCE, hguard]
    exact hno ▸ graphicalNoInstance_wellFormed

/-- Every player in the undirected interaction graph of `threeSATThreeToGraphicalCE φ` has degree
at most `4`. -/
theorem threeSATThreeToGraphicalCE_degree_le_four (φ : CNF ℕ)
    (i : Fin (threeSATThreeToGraphicalCE φ).game.numPlayers) :
    (threeSATThreeToGraphicalCE φ).game.interactionGraph.degree i ≤ 4 := by
  rw [← (threeSATThreeToGraphicalCE_wellFormed φ).neighbors_length_eq_degree i]
  exact (threeSATThreeToGraphicalCE_full_tables φ i).1

/-- Every entry of every local payoff table in `threeSATThreeToGraphicalCE φ` lies in `{0, 1}`. -/
theorem threeSATThreeToGraphicalCE_payoffs_le_one (φ : CNF ℕ)
    (i : Fin (threeSATThreeToGraphicalCE φ).game.numPlayers) {v : ℕ}
    (hv : v ∈ (threeSATThreeToGraphicalCE φ).game.payoffTables.getD i.val []) :
    v ≤ 1 := by
  by_cases hguard : ThreeSATThree.syntaxCheck φ = true
  · rw [threeSATThreeToGraphicalCE_payoffTables_getD_eq hguard i, List.mem_map] at hv
    obtain ⟨k, -, rfl⟩ := hv
    split_ifs <;> omega
  · have hno : threeSATThreeToGraphicalCE φ = graphicalNoInstance := by
      simp [threeSATThreeToGraphicalCE, hguard]
    revert i hv
    rw [hno]
    intro i hv
    simp only [graphicalNoInstance, Nat.lt_one_iff.1 i.isLt, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, Option.getD_some, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> omega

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
    set y := threeSATThreeToGraphicalCE φ
    rw [show (φ ∈ ThreeSATThree) ↔ inst ∈ IndependentSet from
      ⟨fun h => (SAT.toSparseIndependentSet_mem_iff φ).2 h.2.2,
        fun h => ⟨hw, ho, (SAT.toSparseIndependentSet_mem_iff φ).1 h⟩⟩]
    have hplayers := threeSATThreeToGraphicalCE_numPlayers_eq hguard
    have hbound : y.welfareBound = inst.m := by simp [y, threeSATThreeToGraphicalCE, hguard, inst]
    -- Exact payoff characterization: `payoff i s = 1` iff `s i = true` and all neighbors play
    -- `false`.
    have hpayoff (i : Fin y.game.numPlayers) (s : Fin y.game.numPlayers → Bool) :
        y.game.toGraphicalGame.payoff i s =
          if s i = true ∧ ∀ j : Fin y.game.numPlayers,
              G.toSimpleGraph.Adj (vs.getD i.val 0) (vs.getD j.val 0) → s j = false
          then 1 else 0 := by
      have hget (idx : ℕ) :
          (y.game.payoffTables.getD i.val []).getD idx 0 = if idx = 1 then 1 else 0 := by
        rw [threeSATThreeToGraphicalCE_payoffTables_getD_eq hguard i,
          List.getD_eq_getElem?_getD (l := List.map _ _), List.getElem?_map]
        rcases lt_or_ge idx (tableSizeBounded _) with hlt | hge
        · exact congrArg (Option.getD · 0) (congrArg (Option.map _) (List.getElem?_range hlt))
        · rw [List.getElem?_eq_none (by rwa [List.length_range])]
          exact (ite_eq_right (Nat.ne_of_gt
            (lt_of_lt_of_le (by decide) ((two_le_tableSizeBounded _).trans hge)))).symm
      rw [BinaryGraphicalGameCode.payoff_toGraphicalGame, hget]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      refine if_congr (Iff.trans (bitsToNat_eq_one_iff _ _) (and_congr_right fun _ => ?_)) rfl rfl
      rw [threeSATThreeToGraphicalCE_neighbors_getD_eq hguard i]
      simp only [List.mem_map, List.mem_filter, List.mem_range, Graph.adjBool_eq_true_iff]
      constructor
      · intro h j hadj
        simpa only [dite_eq_left j.isLt, Fin.eta] using
          h _ ⟨j.val, ⟨j.isLt.trans_eq hplayers, hadj⟩, rfl⟩
      · rintro h _ ⟨k, ⟨hk, hadj⟩, rfl⟩
        have hk' : k < y.game.numPlayers := hk.trans_eq hplayers.symm
        rw [dite_eq_left hk']
        exact h ⟨k, hk'⟩ hadj
    constructor
    · -- Soundness: some profile attains welfare ≥ `inst.m`, giving an independent set of size ≥ `m`
      rintro ⟨-, σ, -, hge⟩
      obtain ⟨s, hs_ge⟩ := exists_ge_of_le_sum σ
        (fun s => ∑ i : Fin y.game.numPlayers, y.game.toGraphicalGame.payoff i s) (hbound ▸ hge)
      let W : Finset (Fin y.game.numPlayers) := univ.filter fun i =>
        s i = true ∧ ∀ j : Fin y.game.numPlayers,
          G.toSimpleGraph.Adj (vs.getD i.val 0) (vs.getD j.val 0) → s j = false
      simp_rw [hpayoff] at hs_ge
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at hs_ge
      refine mem_IndependentSet_of_positions (A := W.map Fin.valEmbedding)
        (fun _ ha => (mem_map.1 ha).elim fun i ⟨_, h⟩ => h ▸ i.isLt.trans_eq hplayers)
        ((card_map _).symm ▸ Nat.cast_le.1 hs_ge) ?_
      simp only [mem_map, Fin.valEmbedding_apply]
      rintro _ ⟨i₁, hi₁, rfl⟩ _ ⟨i₂, hi₂, rfl⟩ hadj
      exact Bool.false_ne_true (((mem_filter.1 hi₁).2.2 i₂ hadj).symm.trans (mem_filter.1 hi₂).2.1)
    · -- Completeness: a maximum independent set yields a pure Nash (hence CE) of welfare `α(G)`.
      intro hinst
      obtain ⟨A, hAn, hAcard, hind, hmax⟩ := exists_maximum_indep_positions G
      let s_max : Fin y.game.numPlayers → Bool := fun i => decide (i.val ∈ A)
      have hpay_smax (i : Fin y.game.numPlayers) :
          y.game.toGraphicalGame.payoff i s_max = if i.val ∈ A then 1 else 0 := by
        rw [hpayoff]
        refine if_congr ⟨fun h => of_decide_eq_true h.1, fun hm =>
          ⟨decide_eq_true hm, fun j hadj => decide_eq_false fun hj => hind _ hm _ hj hadj⟩⟩ rfl rfl
      have hpure : y.game.toGraphicalGame.toCostGame.IsPureNash s_max := by
        intro i a
        simp only [GraphicalGame.toCostGame_cost, neg_le_neg_iff, hpay_smax i, hpayoff]
        by_cases hm : i.val ∈ A
        · rw [ite_eq_left hm]
          split_ifs <;> norm_num
        · obtain ⟨j, hj, hadj⟩ := hmax i (i.isLt.trans_eq hplayers) hm
          rw [ite_eq_right hm, ite_eq_right fun h => by
            have h0 := h.2 ⟨j, (hAn j hj).trans_eq hplayers.symm⟩ hadj
            rw [update_of_ne fun heq => hadj.ne (by rw [← heq])] at h0
            simp [s_max, hj] at h0]
      refine ⟨threeSATThreeToGraphicalCE_wellFormed φ, Convexity.StdSimplex.single s_max,
        hpure.isCorrelatedEquilibrium, ?_⟩
      rw [Convexity.StdSimplex.weights_single, Finsupp.sum_single_index (zero_mul _), one_mul,
        hbound]
      simp_rw [hpay_smax]
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, ← card_map Fin.valEmbedding,
        show (univ.filter fun i : Fin y.game.numPlayers => i.val ∈ A).map Fin.valEmbedding = A by
          ext k
          simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
          exact ⟨fun ⟨_, hi, hk⟩ => hk ▸ hi,
            fun hk => ⟨⟨k, (hAn k hk).trans_eq hplayers.symm⟩, hk, rfl⟩⟩,
        hAcard]
      exact_mod_cast Graph.le_indepNum_iff.2 hinst
  · rw [show threeSATThreeToGraphicalCE φ = graphicalNoInstance by
      simp [threeSATThreeToGraphicalCE, hguard]]
    exact ⟨fun h => (graphicalNoInstance_notMem h).elim,
      fun h3 => absurd ((ThreeSATThree.syntaxCheck_iff φ).2 ⟨h3.1, h3.2.1⟩) hguard⟩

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
  polytime [threeSATThreeToGraphicalCE]

/-- Polynomial-time many-one reduction `ThreeSATThree ≤ₚ BinaryGraphicalHasCorrelatedWelfareGe`. -/
theorem polyTimeReducible_ThreeSATThree_BinaryGraphicalHasCorrelatedWelfareGe :
    PolyTimeReducible encCNF encBinaryGraphicalCorrelatedWelfareInstance
      ThreeSATThree BinaryGraphicalHasCorrelatedWelfareGe :=
  ⟨threeSATThreeToGraphicalCE, computableInPolyTime_threeSATThreeToGraphicalCE,
    fun φ => (threeSATThreeToGraphicalCE_mem_iff φ).symm⟩

/-- Finding a maximum-social-welfare correlated equilibrium in well-formed binary graphical games
is `NP`-hard, via a polynomial-time many-one reduction from `ThreeSATThree`. -/
theorem BinaryGraphicalHasCorrelatedWelfareGe_npHard :
    NPHard encBinaryGraphicalCorrelatedWelfareInstance BinaryGraphicalHasCorrelatedWelfareGe :=
  ThreeSATThree_npHard.trans polyTimeReducible_ThreeSATThree_BinaryGraphicalHasCorrelatedWelfareGe

/-- Correctness of `threeSATThreeToGraphicalCE` into the restricted degree-`≤ 4` `{0, 1}`-payoff
well-formed graphical-game class. -/
theorem threeSATThreeToGraphicalCE_mem_degFourZeroOne_iff (φ : CNF ℕ) :
    threeSATThreeToGraphicalCE φ ∈ BinaryGraphicalDegFourZeroOneHasCorrelatedWelfareGe ↔
      φ ∈ ThreeSATThree :=
  ⟨fun h => (threeSATThreeToGraphicalCE_mem_iff φ).1 h.1,
    fun h => ⟨(threeSATThreeToGraphicalCE_mem_iff φ).2 h,
      threeSATThreeToGraphicalCE_degree_le_four φ,
      fun i _ hv => threeSATThreeToGraphicalCE_payoffs_le_one φ i hv⟩⟩

/-- Polynomial-time many-one reduction
`ThreeSATThree ≤ₚ BinaryGraphicalDegFourZeroOneHasCorrelatedWelfareGe`. -/
theorem polyTimeReducible_ThreeSATThree_BinaryGraphicalDegFourZeroOneHasCorrelatedWelfareGe :
    PolyTimeReducible encCNF encBinaryGraphicalCorrelatedWelfareInstance
      ThreeSATThree BinaryGraphicalDegFourZeroOneHasCorrelatedWelfareGe :=
  ⟨threeSATThreeToGraphicalCE, computableInPolyTime_threeSATThreeToGraphicalCE,
    fun φ => (threeSATThreeToGraphicalCE_mem_degFourZeroOne_iff φ).symm⟩

/-- Finding a maximum-social-welfare correlated equilibrium in degree-`≤ 4` `{0, 1}`-payoff
well-formed binary graphical games is `NP`-hard, via a polynomial-time many-one reduction from
`ThreeSATThree`. -/
theorem BinaryGraphicalDegFourZeroOneHasCorrelatedWelfareGe_npHard :
    NPHard encBinaryGraphicalCorrelatedWelfareInstance
      BinaryGraphicalDegFourZeroOneHasCorrelatedWelfareGe :=
  ThreeSATThree_npHard.trans
    polyTimeReducible_ThreeSATThree_BinaryGraphicalDegFourZeroOneHasCorrelatedWelfareGe

end GraphicalHardness

end Cslib.GameTheory.Succinct
