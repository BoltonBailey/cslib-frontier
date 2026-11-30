/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.GameTheory.Reputation.Sybilproof
public import Mathlib.Data.Fintype.Prod
import CslibFrontier.Foundations.Combinatorics.WeightedCut.MinCutBetween
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transitive Trust Ranking Systems: PageRank, Monotonicity, and Sybil Variants

Completes the formalization of Section 27.5 (pp. 689–693) and Exercises 27.8–27.9 (p. 697) of
Eric Friedman, Paul Resnick, and Rahul Sami, *"Manipulation-Resistant Reputation Systems"*,
Chapter 27 of *Algorithmic Game Theory* [FriedmanResnickSami2007], building on
`CslibFrontier.GameTheory.Reputation.Sybilproof` and [ChengFriedman2005].

## Model and source mapping

* **PageRank on transitive trust graphs (`substochPageRank`, `pageRankRep`, §27.5, pp. 689–692):**
  * `TrustGraph.outNormalize` normalizes positive outgoing rows by out-weight sum (recovering
    `t(v, w) = 1 / Out(v)` on `{0, 1}` Web graphs, p. 689).
  * For any substochastic trust graph and damping parameter `0 < ε < 1`, the Neumann walk-power
    series `substochPageRank ε G` satisfies and uniquely solves the PageRank fixed-point equation
    `F v = ε + (1 - ε) * ∑ u, F u * G.weight u v` (`substochPageRank_fixedPoint`,
    `substochPageRank_unique`, p. 689).
  * `pageRankRep ε G := substochPageRank ε G.outNormalize` is symmetric (`isSymmetric_pageRankRep`)
    and nontrivial (`isNontrivial_pageRankRep`), hence neither rank-sybilproof nor
    `K`-rank-sybilproof (`not_isRankSybilproof_pageRankRep`, `not_isKRankSybilproof_pageRankRep`,
    p. 692), and not rank-strategyproof (`not_isRankStrategyproof_pageRankRep`, §27.5.1, p. 690,
    also witnessed explicitly by dropping an outgoing edge to a higher-ranked node in
    `pageRankRep_dropEdge_strict_flip`).
  * Fixed-weight substochastic PageRank is monotonic in incoming edge weights
    (`isMonotonic_substochPageRank`, §27.5, p. 690) via the first-visit decomposition of the
    discounted resolvent.
* **Max-Flow monotonicity (§27.5, p. 690):**
  * `isMonotonic_maxFlowRep`: capacity-constrained maximum-flow reputation is monotonic in incoming
    edge weights (via cut-weight submodularity `cutWeight_union_add_cutWeight_inter_le_of_nonneg`),
    confirming p. 690 ("All the reputation schemes described above are monotonic").
* **Exercise 27.8 — Fixed-incoming-edges Web model (`FixedIncomingSybilStrategy`, p. 697):**
  when external incoming trust edges from honest nodes cannot be moved onto newly created Sybils:
  * **Theorem 27.5 is unchanged** (`GlobalRepFn.not_isFixedIncomingRankSybilproof_of_isSymmetric`):
    no nontrivial symmetric reputation function is rank-sybilproof against unbounded Sybils.
  * **Theorem 27.7 changes** (`isFixedIncomingKRankSybilproof_inBidirectedClique`): for every
    `1 ≤ K`, membership in a bidirected `(K + 2)`-clique (`inBidirectedClique (K + 2)`) is
    symmetric, nontrivial, and both `K`-rank-sybilproof and `K`-value-sybilproof under fixed
    incoming edges.
  * **Theorems 27.8 and 27.9 are unchanged** (`isFixedIncomingValueSybilproof_maxFlowRep`,
    `not_isFixedIncomingRankSybilproof_maxFlowRep`, `isFixedIncomingValueSybilproof_pathrankRep`,
    `isFixedIncomingRankSybilproof_pathrankRep`).
* **Exercise 27.9 — Exact Sybil rank-flip probabilities on random 3-node trust graphs (p. 697):**
  under Erdős–Rényi loop-free directed graphs on `Fin 3` (`s = 0, a = 1, b = 2`) with independent
  edge probability `p`:
  * **Pathrank:** manipulation probability is identically `0` (`erManipProb_pathrank_fin3`).
  * **Max-Flow:** `a` can overturn `F(a) < F(b)` iff `(0→1, 0→2, 1→2)` are present and `2→1` is
    absent, giving exact probability `p ^ 3 * (1 - p)` (`1 / 16` at `p = 1 / 2`)
    (`erManipProb_maxFlow_fin3`).
  * **PageRank (`ε = 1 / 2`):** `a` can overturn `F(a) < F(b)` iff `F(a) < F(b)`, giving exact
    probability `2*p*(1-p)^5 + 6*p^2*(1-p)^4 + 8*p^3*(1-p)^3 + 6*p^4*(1-p)^2 + 3*p^5*(1-p)`
    (`25 / 64` at `p = 1 / 2`), strictly exceeding Max-Flow for all `0 < p < 1`
    (`erManipProb_pageRank_fin3`, `erManipProb_ordering_fin3`).

## Main definitions

* `Cslib.GameTheory.Reputation.TrustGraph.IsSubstochastic`, `TrustGraph.outNormalize`
* `Cslib.GameTheory.Reputation.substochPageRank`, `pageRankRep`
* `Cslib.GameTheory.Reputation.FixedIncomingSybilStrategy`, `inBidirectedClique`
* `Cslib.GameTheory.Reputation.Fin3EdgeConfig`, `erGraphFin3`, `erProbFin3`,
  `CanSybilFlipGlobal`, `CanSybilFlipSeeded`

## Main results

* `Cslib.GameTheory.Reputation.substochPageRank_fixedPoint`, `substochPageRank_unique`,
  `isMonotonic_substochPageRank`: PageRank fixed-point existence, uniqueness, and monotonicity.
* `Cslib.GameTheory.Reputation.isSymmetric_pageRankRep`, `isNontrivial_pageRankRep`,
  `not_isRankSybilproof_pageRankRep`, `not_isKRankSybilproof_pageRankRep`,
  `not_isRankStrategyproof_pageRankRep`, `pageRankRep_dropEdge_strict_flip`: PageRank
  impossibilities and explicit drop-edge manipulation witness.
* `Cslib.GameTheory.Reputation.isMonotonic_maxFlowRep`: monotonicity of Max-Flow reputation.
* `Cslib.GameTheory.Reputation.GlobalRepFn.not_isFixedIncomingRankSybilproof_of_isSymmetric` and
  `isFixedIncomingKRankSybilproof_inBidirectedClique`: Exercise 27.8 separation between unbounded
  and `K`-bounded Sybils under fixed incoming edges.
* `Cslib.GameTheory.Reputation.erManipProb_pathrank_fin3`, `erManipProb_maxFlow_fin3`,
  `erManipProb_pageRank_fin3`, `erManipProb_ordering_fin3`: Exercise 27.9 exact random
  trust-graph Sybil rank-flip probabilities.

## References

* [E. Friedman, P. Resnick, and R. Sami, *Manipulation-Resistant Reputation
  Systems*][FriedmanResnickSami2007]
* [A. Cheng and E. Friedman, *Sybilproof Reputation Mechanisms*][ChengFriedman2005]
-/

public section

open Finset

namespace Cslib.GameTheory.Reputation

open Cslib.WeightedCut

/-! ### Substochastic trust graphs and row normalization (§27.5, p. 689) -/

namespace TrustGraph

/-- A trust graph is **substochastic** if every vertex's outgoing trust weights sum to at most `1`
[FriedmanResnickSami2007, §27.5, p. 689]. -/
@[expose] def IsSubstochastic {V : Type*} [Fintype V] (G : TrustGraph V) : Prop :=
  ∀ u : V, ∑ v : V, G.weight u v ≤ 1

/-- Out-weight normalization `t(u, v) = weight u v / ∑ w, weight u w` (`0` if out-weight is `0`),
recovering Web PageRank's `1 / Out(u)` on `{0, 1}` graphs [FriedmanResnickSami2007, §27.5,
p. 689]. -/
noncomputable def outNormalize {V : Type*} [Fintype V] (G : TrustGraph V) : TrustGraph V where
  weight u v :=
    let out := ∑ w : V, G.weight u w
    if out = 0 then 0 else G.weight u v / out
  weight_nonneg u v := by
    dsimp only
    split_ifs
    · exact le_rfl
    · exact div_nonneg (G.weight_nonneg u v) (sum_nonneg fun _ _ => G.weight_nonneg u _)
  weight_diag v := by
    dsimp only
    split_ifs
    · rfl
    · simp [G.weight_diag v]

theorem outNormalize_weight {V : Type*} [Fintype V] (G : TrustGraph V) (u v : V) :
    G.outNormalize.weight u v =
      if ∑ w : V, G.weight u w = 0 then 0 else G.weight u v / ∑ w : V, G.weight u w := by
  rfl

theorem isSubstochastic_outNormalize {V : Type*} [Fintype V] (G : TrustGraph V) :
    G.outNormalize.IsSubstochastic := by
  intro u
  by_cases h0 : ∑ w : V, G.weight u w = 0
  · simp [outNormalize_weight, h0]
  · simp only [outNormalize_weight, h0, ↓reduceIte, ← Finset.sum_div, div_self h0, le_rfl]

theorem outNormalize_relabel {V V' : Type*} [Fintype V] [Fintype V'] (e : V ≃ V')
    (G : TrustGraph V) :
    (G.relabel e).outNormalize = G.outNormalize.relabel e := by
  ext u' v'
  have hsum : ∑ w' : V', (G.relabel e).weight u' w' = ∑ w : V, G.weight (e.symm u') w :=
    Fintype.sum_equiv e.symm _ (fun w => G.weight (e.symm u') w) fun w' =>
      TrustGraph.relabel_weight e G u' w'
  rw [outNormalize_weight, relabel_weight, hsum, relabel_weight, outNormalize_weight]

end TrustGraph

/-! ### PageRank fixed point, uniqueness, symmetry, and monotonicity (§27.5, pp. 689–692) -/

/-- `k`-step weighted walk transition matrix `P^k(u, v)` of trust graph `G`. -/
def walkPower {V : Type*} [Fintype V] [DecidableEq V] (G : TrustGraph V) : ℕ → V → V → ℝ
  | 0, u, v => if u = v then 1 else 0
  | k + 1, u, v => ∑ w : V, G.weight u w * walkPower G k w v

private theorem walkPower_nonneg {V : Type*} [Fintype V] [DecidableEq V] (G : TrustGraph V) :
    ∀ k u v, 0 ≤ walkPower G k u v
  | 0, u, v => by simp only [walkPower]; split_ifs <;> norm_num
  | k + 1, u, v => sum_nonneg fun w _ => mul_nonneg (G.weight_nonneg u w) (walkPower_nonneg G k w v)

private theorem sum_walkPower_le_one {V : Type*} [Fintype V] [DecidableEq V] {G : TrustGraph V}
    (hG : G.IsSubstochastic) : ∀ k u, ∑ v : V, walkPower G k u v ≤ 1
  | 0, u => by simp [walkPower]
  | k + 1, u => by
    simp only [walkPower]
    rw [sum_comm]
    calc ∑ w : V, ∑ v : V, G.weight u w * walkPower G k w v
        = ∑ w : V, G.weight u w * ∑ v : V, walkPower G k w v := by simp_rw [← mul_sum]
      _ ≤ ∑ w : V, G.weight u w * 1 :=
          sum_le_sum fun w _ =>
            mul_le_mul_of_nonneg_left (sum_walkPower_le_one hG k w) (G.weight_nonneg u w)
      _ ≤ 1 := by simpa only [mul_one] using hG u

private theorem walkPower_le_one {V : Type*} [Fintype V] [DecidableEq V] {G : TrustGraph V}
    (hG : G.IsSubstochastic) (k : ℕ) (u v : V) : walkPower G k u v ≤ 1 :=
  (single_le_sum (fun w _ => walkPower_nonneg G k u w) (mem_univ v)).trans
    (sum_walkPower_le_one hG k u)

private theorem walkPower_succ_right {V : Type*} [Fintype V] [DecidableEq V] (G : TrustGraph V) :
    ∀ k u v, walkPower G (k + 1) u v = ∑ w : V, walkPower G k u w * G.weight w v
  | 0, u, v => by simp [walkPower]
  | k + 1, u, v => by
    simp only [walkPower]
    calc ∑ x : V, G.weight u x * walkPower G (k + 1) x v
        = ∑ x : V, G.weight u x * ∑ w : V, walkPower G k x w * G.weight w v :=
          sum_congr rfl fun x _ => congrArg _ (walkPower_succ_right G k x v)
      _ = ∑ x : V, ∑ w : V, G.weight u x * walkPower G k x w * G.weight w v :=
          sum_congr rfl fun x _ => by simp only [mul_sum, mul_assoc]
      _ = ∑ w : V, ∑ x : V, G.weight u x * walkPower G k x w * G.weight w v := sum_comm
      _ = ∑ w : V, (∑ x : V, G.weight u x * walkPower G k x w) * G.weight w v :=
          sum_congr rfl fun w _ => (sum_mul _ _ _).symm

private theorem walkPower_relabel {V V' : Type*} [Fintype V] [DecidableEq V]
    [Fintype V'] [DecidableEq V'] (e : V ≃ V') (G : TrustGraph V) :
    ∀ k u v, walkPower (G.relabel e) k (e u) (e v) = walkPower G k u v
  | 0, u, v => by simp [walkPower, e.injective.eq_iff]
  | k + 1, u, v => by
    simp only [walkPower]
    refine (Fintype.sum_equiv e.symm _
      (fun w => G.weight u w * walkPower G k w v) fun w' => ?_)
    have he : e (e.symm w') = w' := e.apply_symm_apply w'
    rw [TrustGraph.relabel_weight, e.symm_apply_apply]
    conv_lhs => rw [← he, walkPower_relabel e G k (e.symm w') v]
    rw [e.symm_apply_apply]

/-- Discounted resolvent `((I - (1 - ε) P)⁻¹)(u, v) = ∑_{k=0}^∞ (1 - ε)^k P^k(u, v)`. -/
noncomputable def pageRankResolvent {V : Type*} [Fintype V] [DecidableEq V] (ε : ℝ)
    (G : TrustGraph V) (u v : V) : ℝ :=
  ∑' k : ℕ, (1 - ε) ^ k * walkPower G k u v

private theorem summable_pageRankResolvent {V : Type*} [Fintype V] [DecidableEq V]
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) {G : TrustGraph V} (hG : G.IsSubstochastic) (u v : V) :
    Summable fun k : ℕ => (1 - ε) ^ k * walkPower G k u v := by
  have h1ε : 0 ≤ 1 - ε := by linarith
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (pow_nonneg h1ε k) (walkPower_nonneg G k u v))
    (fun k => mul_le_of_le_one_right (pow_nonneg h1ε k) (walkPower_le_one hG k u v))
    (summable_geometric_of_lt_one h1ε (by linarith))

private theorem pageRankResolvent_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {ε : ℝ} (hε₁ : ε < 1) (G : TrustGraph V) (u v : V) :
    0 ≤ pageRankResolvent ε G u v :=
  tsum_nonneg fun k => mul_nonneg (pow_nonneg (by linarith) k) (walkPower_nonneg G k u v)

private theorem one_le_pageRankResolvent_self {V : Type*} [Fintype V] [DecidableEq V]
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) {G : TrustGraph V} (hG : G.IsSubstochastic) (v : V) :
    1 ≤ pageRankResolvent ε G v v := by
  have hsum := summable_pageRankResolvent hε₀ hε₁ hG v v
  rw [pageRankResolvent, hsum.tsum_eq_zero_add]
  have h0 : (1 - ε) ^ 0 * walkPower G 0 v v = 1 := by simp [walkPower]
  rw [h0]
  exact le_add_of_nonneg_right <|
    tsum_nonneg fun k => mul_nonneg (pow_nonneg (by linarith) (k + 1))
      (walkPower_nonneg G (k + 1) v v)

private theorem pageRankResolvent_eq_right {V : Type*} [Fintype V] [DecidableEq V]
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) {G : TrustGraph V} (hG : G.IsSubstochastic) (u v : V) :
    pageRankResolvent ε G u v =
      (if u = v then 1 else 0) +
        (1 - ε) * ∑ w : V, pageRankResolvent ε G u w * G.weight w v := by
  have hsum := summable_pageRankResolvent hε₀ hε₁ hG u v
  rw [pageRankResolvent, hsum.tsum_eq_zero_add]
  have h0 : (1 - ε) ^ 0 * walkPower G 0 u v = if u = v then 1 else 0 := by simp [walkPower]
  rw [h0]
  congr 1
  have hterm (w : V) :
      Summable fun k : ℕ => ((1 - ε) ^ k * walkPower G k u w) * G.weight w v :=
    (summable_pageRankResolvent hε₀ hε₁ hG u w).mul_right (G.weight w v)
  have hrew : (fun k : ℕ => (1 - ε) ^ (k + 1) * walkPower G (k + 1) u v) =
      fun k => (1 - ε) * ∑ w : V, ((1 - ε) ^ k * walkPower G k u w) * G.weight w v := by
    ext k
    rw [pow_succ', walkPower_succ_right, mul_assoc, mul_sum]
    refine congrArg _ (sum_congr rfl fun w _ => ?_)
    ring
  rw [hrew, tsum_mul_left, Summable.tsum_finsetSum (fun w _ => hterm w)]
  congr 1
  refine sum_congr rfl fun w _ => ?_
  rw [tsum_mul_right, pageRankResolvent]

/-- **Substochastic PageRank** `F_v(G) = ε * ∑_u ((I - (1 - ε) P)⁻¹)(u, v)` on a substochastic
trust graph `G` [FriedmanResnickSami2007, §27.5, p. 689]. -/
noncomputable def substochPageRank {V : Type*} [Fintype V] [DecidableEq V] (ε : ℝ)
    (G : TrustGraph V) (v : V) : ℝ :=
  ε * ∑ u : V, pageRankResolvent ε G u v

/-- **PageRank fixed-point equation** ([FriedmanResnickSami2007, §27.5, p. 689]):
`F_v(G) = ε + (1 - ε) * ∑_u F_u(G) * G.weight u v`. -/
theorem substochPageRank_fixedPoint {V : Type*} [Fintype V] [DecidableEq V]
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) {G : TrustGraph V} (hG : G.IsSubstochastic) (v : V) :
    substochPageRank ε G v =
      ε + (1 - ε) * ∑ u : V, substochPageRank ε G u * G.weight u v := by
  simp only [substochPageRank]
  calc ε * ∑ x : V, pageRankResolvent ε G x v
      = ε * ∑ x : V, ((if x = v then 1 else 0) +
          (1 - ε) * ∑ w : V, pageRankResolvent ε G x w * G.weight w v) :=
        congrArg _ (sum_congr rfl fun x _ => pageRankResolvent_eq_right hε₀ hε₁ hG x v)
    _ = ε * (1 + (1 - ε) * ∑ x : V, ∑ w : V, pageRankResolvent ε G x w * G.weight w v) := by
        rw [sum_add_distrib, ← mul_sum]; simp
    _ = ε + (1 - ε) * ∑ w : V, (ε * ∑ x : V, pageRankResolvent ε G x w) * G.weight w v := by
        rw [sum_comm]
        have : ∑ w : V, (ε * ∑ x : V, pageRankResolvent ε G x w) * G.weight w v =
            ε * ∑ w : V, ∑ x : V, pageRankResolvent ε G x w * G.weight w v := by
          rw [mul_sum]
          refine sum_congr rfl fun w _ => ?_
          rw [mul_assoc, sum_mul]
        rw [this]; ring

/-- Lower bound `ε ≤ substochPageRank ε G v` for every vertex `v`. -/
theorem le_substochPageRank {V : Type*} [Fintype V] [DecidableEq V]
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) {G : TrustGraph V} (hG : G.IsSubstochastic) (v : V) :
    ε ≤ substochPageRank ε G v := by
  have hterm : 1 ≤ ∑ u : V, pageRankResolvent ε G u v :=
    (one_le_pageRankResolvent_self hε₀ hε₁ hG v).trans
      (single_le_sum (fun u _ => pageRankResolvent_nonneg hε₁ G u v) (mem_univ v))
  rw [substochPageRank]
  nlinarith

/-- Linear-system uniqueness via `ℓ₁` contraction: for a substochastic graph `G` and `0 < ε < 1`,
any two solutions to `F v = b v + (1 - ε) * ∑ u, F u * G.weight u v` are equal. -/
private theorem substoch_linear_unique {V : Type*} [Fintype V]
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) {G : TrustGraph V} (hG : G.IsSubstochastic)
    {b F₁ F₂ : V → ℝ}
    (h₁ : ∀ v, F₁ v = b v + (1 - ε) * ∑ u : V, F₁ u * G.weight u v)
    (h₂ : ∀ v, F₂ v = b v + (1 - ε) * ∑ u : V, F₂ u * G.weight u v) :
    F₁ = F₂ := by
  have hdiff (v : V) : |F₁ v - F₂ v| ≤ (1 - ε) * ∑ u : V, |F₁ u - F₂ u| * G.weight u v := by
    have heq : F₁ v - F₂ v = (1 - ε) * ∑ u : V, (F₁ u - F₂ u) * G.weight u v := by
      rw [h₁ v, h₂ v]
      simp only [sub_mul, sum_sub_distrib]; ring
    rw [heq, abs_mul, abs_of_nonneg (by linarith)]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
    rw [abs_mul, abs_of_nonneg (G.weight_nonneg u v)]
  have hsum_le : ∑ v : V, |F₁ v - F₂ v| ≤ (1 - ε) * ∑ u : V, |F₁ u - F₂ u| := by
    calc ∑ v : V, |F₁ v - F₂ v|
        ≤ ∑ v : V, (1 - ε) * ∑ u : V, |F₁ u - F₂ u| * G.weight u v :=
          sum_le_sum fun v _ => hdiff v
      _ = (1 - ε) * ∑ u : V, |F₁ u - F₂ u| * ∑ v : V, G.weight u v := by
          rw [← mul_sum, sum_comm]
          exact congrArg _ (sum_congr rfl fun u _ => (mul_sum _ _ _).symm)
      _ ≤ (1 - ε) * ∑ u : V, |F₁ u - F₂ u| * 1 :=
          mul_le_mul_of_nonneg_left
            (sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hG u) (abs_nonneg _)) (by linarith)
      _ = (1 - ε) * ∑ u : V, |F₁ u - F₂ u| := by simp only [mul_one]
  have hsum_zero : ∑ v : V, |F₁ v - F₂ v| = 0 := by
    have hnonneg : 0 ≤ ∑ v : V, |F₁ v - F₂ v| := sum_nonneg fun _ _ => abs_nonneg _
    nlinarith
  ext v
  have hv0 : |F₁ v - F₂ v| = 0 :=
    (sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).mp hsum_zero v (mem_univ v)
  exact sub_eq_zero.mp (abs_eq_zero.mp hv0)

/-- **Uniqueness of the PageRank fixed point** ([FriedmanResnickSami2007, §27.5, p. 689]):
for `0 < ε < 1` and substochastic `G`, `substochPageRank ε G` is the unique solution to
`F v = ε + (1 - ε) * ∑ u, F u * G.weight u v`. -/
theorem substochPageRank_unique {V : Type*} [Fintype V] [DecidableEq V]
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) {G : TrustGraph V} (hG : G.IsSubstochastic)
    {F : V → ℝ} (hF : ∀ v, F v = ε + (1 - ε) * ∑ u : V, F u * G.weight u v) :
    F = substochPageRank ε G :=
  substoch_linear_unique hε₀ hε₁ hG hF (substochPageRank_fixedPoint hε₀ hε₁ hG)

/-- **Web PageRank global reputation function** ([FriedmanResnickSami2007, §27.5, pp. 689–692]):
applies `substochPageRank ε` to the out-weight normalized trust graph `G.outNormalize`. -/
noncomputable def pageRankRep (ε : ℝ) : GlobalRepFn :=
  fun G v => substochPageRank ε G.outNormalize v

theorem pageRankRep_fixedPoint {V : Type} [Fintype V] [DecidableEq V]
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (G : TrustGraph V) (v : V) :
    pageRankRep ε G v =
      ε + (1 - ε) * ∑ u : V, pageRankRep ε G u * G.outNormalize.weight u v :=
  substochPageRank_fixedPoint hε₀ hε₁ G.isSubstochastic_outNormalize v

theorem pageRankRep_unique {V : Type} [Fintype V] [DecidableEq V]
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (G : TrustGraph V) {F : V → ℝ}
    (hF : ∀ v, F v = ε + (1 - ε) * ∑ u : V, F u * G.outNormalize.weight u v) :
    F = pageRankRep ε G :=
  substochPageRank_unique hε₀ hε₁ G.isSubstochastic_outNormalize hF

/-- **Symmetry of PageRank** ([FriedmanResnickSami2007, §27.5, pp. 690, 692]). -/
theorem isSymmetric_pageRankRep (ε : ℝ) : GlobalRepFn.IsSymmetric (pageRankRep ε) := by
  intro V V' _ _ _ _ G e x
  simp only [pageRankRep, substochPageRank, TrustGraph.outNormalize_relabel]
  congr 1
  refine Fintype.sum_equiv e.symm _ (fun u => pageRankResolvent ε G.outNormalize u x) fun u' => ?_
  have he : e (e.symm u') = u' := e.apply_symm_apply u'
  simp only [pageRankResolvent]
  congr 1; ext k
  conv_lhs => rw [← he, walkPower_relabel e G.outNormalize k (e.symm u') x]

/-- **Nontriviality of PageRank** for `0 < ε < 1` ([FriedmanResnickSami2007, §27.5, pp. 689–692]).
-/
theorem isNontrivial_pageRankRep {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    GlobalRepFn.IsNontrivial (pageRankRep ε) := by
  let G : TrustGraph (Fin 2) :=
    { weight := fun i j => if i = 0 ∧ j = 1 then 1 else 0
      weight_nonneg := fun _ _ => by split_ifs <;> norm_num
      weight_diag := fun i => by fin_cases i <;> simp }
  let F : Fin 2 → ℝ := fun
    | 0 => ε
    | 1 => ε * (2 - ε)
  have hF : ∀ v : Fin 2, F v = ε + (1 - ε) * ∑ u : Fin 2, F u * G.outNormalize.weight u v := by
    intro v
    fin_cases v
    · simp [F, G, TrustGraph.outNormalize_weight]
    · simp only [F, G, TrustGraph.outNormalize_weight, Fin.sum_univ_two]
      norm_num; ring
  have heq : pageRankRep ε G = F := (pageRankRep_unique hε₀ hε₁ G hF).symm
  refine ⟨Fin 2, inferInstance, inferInstance, G, 0, 1, ?_⟩
  dsimp only
  rw [heq]
  dsimp only [F]
  nlinarith

/-- **PageRank is not `K`-rank-sybilproof** for any `1 ≤ K` and `0 < ε < 1`
([FriedmanResnickSami2007, §27.5.2, Theorem 27.7, p. 692]). -/
theorem not_isKRankSybilproof_pageRankRep {K : ℕ} (hK : 1 ≤ K) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) : ¬ GlobalRepFn.IsKRankSybilproof K (pageRankRep ε) :=
  GlobalRepFn.not_isKRankSybilproof_of_isSymmetric hK (isSymmetric_pageRankRep ε)
    (isNontrivial_pageRankRep hε₀ hε₁)

/-- **PageRank is not rank-sybilproof** for `0 < ε < 1` ([FriedmanResnickSami2007, §27.5.2,
Theorem 27.5, p. 692]). -/
theorem not_isRankSybilproof_pageRankRep {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ¬ GlobalRepFn.IsRankSybilproof (pageRankRep ε) :=
  GlobalRepFn.not_isRankSybilproof_of_isSymmetric (isSymmetric_pageRankRep ε)
    (isNontrivial_pageRankRep hε₀ hε₁)

/-- **PageRank is not rank-strategyproof** for `0 < ε < 1` ([FriedmanResnickSami2007, §27.5.1,
p. 690]). -/
theorem not_isRankStrategyproof_pageRankRep {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ¬ GlobalRepFn.IsRankStrategyproof (pageRankRep ε) :=
  GlobalRepFn.not_isRankStrategyproof_of_isSymmetric (isSymmetric_pageRankRep ε)
    (isNontrivial_pageRankRep hε₀ hε₁)

/-- Explicit 3-vertex dropping-edge witness for PageRank ([FriedmanResnickSami2007, §27.5.1,
p. 690]): on the path `2 → 0 → 1`, node `0` strictly trails node `1` (`F 0 < F 1`), yet dropping
outgoing edge `0 → 1` causes `0` to strictly overtake `1` (`F' 1 < F' 0`) for every `0 < ε < 1`.
-/
theorem pageRankRep_dropEdge_strict_flip {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    let G : TrustGraph (Fin 3) :=
      { weight := fun i j => if (i = 2 ∧ j = 0) ∨ (i = 0 ∧ j = 1) then 1 else 0
        weight_nonneg := fun _ _ => by split_ifs <;> norm_num
        weight_diag := fun i => by fin_cases i <;> simp }
    let G' : TrustGraph (Fin 3) :=
      { weight := fun i j => if i = 2 ∧ j = 0 then 1 else 0
        weight_nonneg := fun _ _ => by split_ifs <;> norm_num
        weight_diag := fun i => by fin_cases i <;> simp }
    (∀ x : Fin 3, x ≠ 0 → ∀ y : Fin 3, G'.weight x y = G.weight x y) ∧
    pageRankRep ε G 0 < pageRankRep ε G 1 ∧
    pageRankRep ε G' 1 < pageRankRep ε G' 0 := by
  intro G G'
  let F : Fin 3 → ℝ := fun
    | 0 => ε * (2 - ε)
    | 1 => ε * (1 + (1 - ε) * (2 - ε))
    | 2 => ε
  let F' : Fin 3 → ℝ := fun
    | 0 => ε * (2 - ε)
    | 1 => ε
    | 2 => ε
  have hF : ∀ v : Fin 3, F v = ε + (1 - ε) * ∑ u : Fin 3, F u * G.outNormalize.weight u v := by
    intro v
    fin_cases v
    · simp only [F, G, TrustGraph.outNormalize_weight, Fin.sum_univ_three]; norm_num; ring
    · simp only [F, G, TrustGraph.outNormalize_weight, Fin.sum_univ_three]; norm_num; ring
    · simp only [F, G, TrustGraph.outNormalize_weight, Fin.sum_univ_three]; norm_num
  have hF' : ∀ v : Fin 3, F' v = ε + (1 - ε) * ∑ u : Fin 3, F' u * G'.outNormalize.weight u v := by
    intro v
    fin_cases v
    · simp only [F', G', TrustGraph.outNormalize_weight, Fin.sum_univ_three]; norm_num; ring
    · simp only [F', G', TrustGraph.outNormalize_weight, Fin.sum_univ_three]; norm_num
    · simp only [F', G', TrustGraph.outNormalize_weight, Fin.sum_univ_three]; norm_num
  have hEq : pageRankRep ε G = F := (pageRankRep_unique hε₀ hε₁ G hF).symm
  have hEq' : pageRankRep ε G' = F' := (pageRankRep_unique hε₀ hε₁ G' hF').symm
  refine ⟨fun x hx y => by fin_cases x <;> fin_cases y <;> simp_all [G, G'], ?_, ?_⟩
  · rw [hEq]; dsimp only [F]; nlinarith [sq_pos_of_pos (sub_pos.mpr hε₁)]
  · rw [hEq']; dsimp only [F']; nlinarith

/-! #### Monotonicity of fixed-weight substochastic PageRank (§27.5, p. 690) -/

/-- `k`-step first-visit weight from `u` to `target` without visiting `target` earlier. -/
private def firstVisitPower {V : Type*} [Fintype V] [DecidableEq V] (G : TrustGraph V)
    (target : V) : ℕ → V → ℝ
  | 0, u => if u = target then 1 else 0
  | k + 1, u => if u = target then 0 else ∑ w : V, G.weight u w * firstVisitPower G target k w

private theorem firstVisitPower_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : TrustGraph V) (target : V) : ∀ k u, 0 ≤ firstVisitPower G target k u
  | 0, u => by simp only [firstVisitPower]; split_ifs <;> norm_num
  | k + 1, u => by
    simp only [firstVisitPower]
    split_ifs
    · exact le_rfl
    · exact sum_nonneg fun w _ =>
        mul_nonneg (G.weight_nonneg u w) (firstVisitPower_nonneg G target k w)

private theorem firstVisitPower_le_walkPower {V : Type*} [Fintype V] [DecidableEq V]
    (G : TrustGraph V) (target : V) : ∀ k u, firstVisitPower G target k u ≤ walkPower G k u target
  | 0, u => le_rfl
  | k + 1, u => by
    simp only [firstVisitPower, walkPower]
    split_ifs
    · exact sum_nonneg fun w _ => mul_nonneg (G.weight_nonneg u w) (walkPower_nonneg G k w target)
    · exact sum_le_sum fun w _ =>
        mul_le_mul_of_nonneg_left (firstVisitPower_le_walkPower G target k w) (G.weight_nonneg u w)

private theorem walkPower_eq_conv_firstVisit {V : Type*} [Fintype V] [DecidableEq V]
    (G : TrustGraph V) (v : V) :
    ∀ k u, walkPower G k u v =
      ∑ j ∈ range (k + 1), firstVisitPower G v j u * walkPower G (k - j) v v
  | 0, u => by simp [walkPower, firstVisitPower]
  | k + 1, u => by
    by_cases huv : u = v
    · subst huv
      rw [sum_range_succ']
      simp only [firstVisitPower, ↓reduceIte, zero_mul, sum_const_zero, zero_add, Nat.sub_zero,
        one_mul]
    · rw [sum_range_succ']
      simp only [firstVisitPower, huv, ↓reduceIte, zero_mul, add_zero, Nat.succ_sub_succ_eq_sub,
        walkPower]
      calc ∑ x : V, G.weight u x * walkPower G k x v
          = ∑ x : V, G.weight u x *
              ∑ j ∈ range (k + 1), firstVisitPower G v j x * walkPower G (k - j) v v :=
            sum_congr rfl fun x _ => congrArg _ (walkPower_eq_conv_firstVisit G v k x)
        _ = ∑ x : V, ∑ j ∈ range (k + 1),
              G.weight u x * firstVisitPower G v j x * walkPower G (k - j) v v :=
            sum_congr rfl fun x _ => by simp only [mul_sum, mul_assoc]
        _ = ∑ j ∈ range (k + 1),
              (∑ x : V, G.weight u x * firstVisitPower G v j x) * walkPower G (k - j) v v := by
            rw [sum_comm]
            exact sum_congr rfl fun j _ => (sum_mul _ _ _).symm

private theorem conv_firstVisit_le_walkPower {V : Type*} [Fintype V] [DecidableEq V]
    (G : TrustGraph V) {v w : V} (hvw : v ≠ w) :
    ∀ k u,
      ∑ j ∈ range (k + 1), firstVisitPower G v j u * walkPower G (k - j) v w ≤
        walkPower G k u w
  | 0, u => by
    by_cases huv : u = v
    · subst huv; simp [walkPower, hvw]
    · by_cases huw : u = w
      · subst huw; simp [walkPower, hvw]
      · simp [firstVisitPower, walkPower, huv, huw]
  | k + 1, u => by
    by_cases huv : u = v
    · subst huv
      rw [sum_range_succ']
      simp only [firstVisitPower, ↓reduceIte, zero_mul, sum_const_zero, zero_add, Nat.sub_zero,
        one_mul, le_rfl]
    · rw [sum_range_succ']
      simp only [firstVisitPower, huv, ↓reduceIte, zero_mul, add_zero, Nat.succ_sub_succ_eq_sub,
        walkPower]
      calc ∑ j ∈ range (k + 1),
              (∑ x : V, G.weight u x * firstVisitPower G v j x) * walkPower G (k - j) v w
          = ∑ x : V, G.weight u x *
              ∑ j ∈ range (k + 1), firstVisitPower G v j x * walkPower G (k - j) v w := by
            simp_rw [sum_mul, mul_assoc]
            rw [sum_comm]
            exact sum_congr rfl fun x _ => (mul_sum _ _ _).symm
        _ ≤ ∑ x : V, G.weight u x * walkPower G k x w :=
            sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
              (conv_firstVisit_le_walkPower G hvw k x) (G.weight_nonneg u x)

/-- First-visit ratio bound (`substochPageRank ε G v * R(v, w) < substochPageRank ε G w * R(v, v)`
for `v ≠ w`), the key spectral identity behind PageRank monotonicity. -/
private theorem substochPageRank_mul_resolvent_lt {V : Type*} [Fintype V] [DecidableEq V]
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) {G : TrustGraph V} (hG : G.IsSubstochastic)
    {v w : V} (hvw : v ≠ w) :
    substochPageRank ε G v * pageRankResolvent ε G v w <
      substochPageRank ε G w * pageRankResolvent ε G v v := by
  let H : V → ℝ := fun u => ∑' j : ℕ, (1 - ε) ^ j * firstVisitPower G v j u
  have hH_sum (u : V) : Summable fun j : ℕ => (1 - ε) ^ j * firstVisitPower G v j u :=
    Summable.of_nonneg_of_le
      (fun j => mul_nonneg (pow_nonneg (by linarith) j) (firstVisitPower_nonneg G v j u))
      (fun j => mul_le_mul_of_nonneg_left (firstVisitPower_le_walkPower G v j u)
        (pow_nonneg (by linarith) j))
      (summable_pageRankResolvent hε₀ hε₁ hG u v)
  have hH_norm (u : V) : Summable fun j : ℕ => ‖(1 - ε) ^ j * firstVisitPower G v j u‖ :=
    (hH_sum u).congr fun j => (Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by linarith) j)
      (firstVisitPower_nonneg G v j u))).symm
  have hR_norm (x y : V) : Summable fun k : ℕ => ‖(1 - ε) ^ k * walkPower G k x y‖ :=
    (summable_pageRankResolvent hε₀ hε₁ hG x y).congr fun k =>
      (Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by linarith) k)
        (walkPower_nonneg G k x y))).symm
  have hR_eq (u : V) : pageRankResolvent ε G u v = H u * pageRankResolvent ε G v v := by
    have hmul := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hH_norm u) (hR_norm v v)
    have hdiag (k : ℕ) :
        ∑ p ∈ Finset.antidiagonal k,
            ((1 - ε) ^ p.1 * firstVisitPower G v p.1 u) *
              ((1 - ε) ^ p.2 * walkPower G p.2 v v) =
          (1 - ε) ^ k * walkPower G k u v := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => ((1 - ε) ^ i * firstVisitPower G v i u) *
          ((1 - ε) ^ j * walkPower G j v v)),
        walkPower_eq_conv_firstVisit G v k u, mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hpow : (1 - ε) ^ j * (1 - ε) ^ (k - j) = (1 - ε) ^ k := by
        rw [← pow_add, Nat.add_sub_cancel' hjk]
      calc ((1 - ε) ^ j * firstVisitPower G v j u) * ((1 - ε) ^ (k - j) * walkPower G (k - j) v v)
          = ((1 - ε) ^ j * (1 - ε) ^ (k - j)) *
              (firstVisitPower G v j u * walkPower G (k - j) v v) := by ring
        _ = (1 - ε) ^ k * (firstVisitPower G v j u * walkPower G (k - j) v v) := by rw [hpow]
    simpa only [H, pageRankResolvent, hdiag] using hmul.symm
  have hdiag_le (u : V) (k : ℕ) :
      ∑ p ∈ Finset.antidiagonal k,
          ((1 - ε) ^ p.1 * firstVisitPower G v p.1 u) *
            ((1 - ε) ^ p.2 * walkPower G p.2 v w) ≤
        (1 - ε) ^ k * walkPower G k u w := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => ((1 - ε) ^ i * firstVisitPower G v i u) *
        ((1 - ε) ^ j * walkPower G j v w))]
    calc ∑ j ∈ range (k + 1),
            ((1 - ε) ^ j * firstVisitPower G v j u) *
              ((1 - ε) ^ (k - j) * walkPower G (k - j) v w)
        = (1 - ε) ^ k *
            ∑ j ∈ range (k + 1), firstVisitPower G v j u * walkPower G (k - j) v w := by
          rw [mul_sum]
          refine sum_congr rfl fun j hj => ?_
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
          have hpow : (1 - ε) ^ j * (1 - ε) ^ (k - j) = (1 - ε) ^ k := by
            rw [← pow_add, Nat.add_sub_cancel' hjk]
          calc ((1 - ε) ^ j * firstVisitPower G v j u) *
                  ((1 - ε) ^ (k - j) * walkPower G (k - j) v w)
              = ((1 - ε) ^ j * (1 - ε) ^ (k - j)) *
                  (firstVisitPower G v j u * walkPower G (k - j) v w) := by ring
            _ = (1 - ε) ^ k * (firstVisitPower G v j u * walkPower G (k - j) v w) := by rw [hpow]
      _ ≤ (1 - ε) ^ k * walkPower G k u w :=
          mul_le_mul_of_nonneg_left (conv_firstVisit_le_walkPower G hvw k u)
            (pow_nonneg (by linarith) k)
  have hsum_anti (u : V) : Summable fun k : ℕ =>
      ∑ p ∈ Finset.antidiagonal k,
        ((1 - ε) ^ p.1 * firstVisitPower G v p.1 u) * ((1 - ε) ^ p.2 * walkPower G p.2 v w) :=
    Summable.of_nonneg_of_le
      (fun k => sum_nonneg fun p _ => mul_nonneg
        (mul_nonneg (pow_nonneg (by linarith) _) (firstVisitPower_nonneg G v p.1 u))
        (mul_nonneg (pow_nonneg (by linarith) _) (walkPower_nonneg G p.2 v w)))
      (hdiag_le u) (summable_pageRankResolvent hε₀ hε₁ hG u w)
  have hR_le (u : V) : H u * pageRankResolvent ε G v w ≤ pageRankResolvent ε G u w := by
    have hmul := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hH_norm u) (hR_norm v w)
    change (∑' j, (1 - ε) ^ j * firstVisitPower G v j u) *
        (∑' k, (1 - ε) ^ k * walkPower G k v w) ≤ _
    rw [hmul, pageRankResolvent]
    exact (hsum_anti u).tsum_le_tsum (hdiag_le u) (summable_pageRankResolvent hε₀ hε₁ hG u w)
  have hR_strict : 1 + H w * pageRankResolvent ε G v w ≤ pageRankResolvent ε G w w := by
    have hmul := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hH_norm w) (hR_norm v w)
    change 1 + (∑' j, (1 - ε) ^ j * firstVisitPower G v j w) *
        (∑' k, (1 - ε) ^ k * walkPower G k v w) ≤ _
    rw [hmul, (hsum_anti w).tsum_eq_zero_add,
      pageRankResolvent, (summable_pageRankResolvent hε₀ hε₁ hG w w).tsum_eq_zero_add]
    have h0_lhs :
        ∑ p ∈ Finset.antidiagonal 0,
            ((1 - ε) ^ p.1 * firstVisitPower G v p.1 w) *
              ((1 - ε) ^ p.2 * walkPower G p.2 v w) = 0 := by
      rw [Finset.Nat.antidiagonal_zero, sum_singleton]
      dsimp only
      rw [pow_zero, one_mul, firstVisitPower, ite_eq_right hvw.symm, zero_mul]
    have h0_rhs : (1 - ε) ^ 0 * walkPower G 0 w w = 1 := by simp [walkPower]
    rw [h0_lhs, h0_rhs, zero_add]
    have htail :
        (∑' k : ℕ, ∑ p ∈ Finset.antidiagonal (k + 1),
          ((1 - ε) ^ p.1 * firstVisitPower G v p.1 w) * ((1 - ε) ^ p.2 * walkPower G p.2 v w)) ≤
        ∑' k : ℕ, (1 - ε) ^ (k + 1) * walkPower G (k + 1) w w :=
      ((hsum_anti w).comp_injective Nat.succ_injective).tsum_le_tsum
        (fun k => hdiag_le w (k + 1))
        ((summable_pageRankResolvent hε₀ hε₁ hG w w).comp_injective Nat.succ_injective)
    linarith
  have hsum_v : substochPageRank ε G v = (ε * ∑ u : V, H u) * pageRankResolvent ε G v v := by
    rw [substochPageRank, sum_congr rfl fun u _ => hR_eq u, ← sum_mul]; ring
  have hsum_w : ε + (ε * ∑ u : V, H u) * pageRankResolvent ε G v w ≤ substochPageRank ε G w := by
    have hlt_sum : 1 + ∑ u : V, H u * pageRankResolvent ε G v w ≤
        ∑ u : V, pageRankResolvent ε G u w := by
      rw [← add_sum_erase _ _ (mem_univ w), ← add_sum_erase _ _ (mem_univ w)]
      have hrest : ∑ u ∈ univ.erase w, H u * pageRankResolvent ε G v w ≤
          ∑ u ∈ univ.erase w, pageRankResolvent ε G u w :=
        sum_le_sum fun u _ => hR_le u
      linarith
    simp only [substochPageRank, ← sum_mul] at hlt_sum ⊢
    nlinarith
  have hRvv_pos : 0 < pageRankResolvent ε G v v :=
    zero_lt_one.trans_le (one_le_pageRankResolvent_self hε₀ hε₁ hG v)
  rw [hsum_v]
  nlinarith

/-- **Monotonicity of fixed-weight substochastic PageRank** ([FriedmanResnickSami2007, §27.5,
p. 690]): increasing the weight of an incoming edge `(u, v)` (`u ≠ v`) between substochastic trust
graphs `G` and `G'` never lowers `v`'s rank relative to any node `w`. -/
theorem isMonotonic_substochPageRank {V : Type*} [Fintype V] [DecidableEq V]
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) {G G' : TrustGraph V}
    (hG : G.IsSubstochastic) (hG' : G'.IsSubstochastic) {u v : V} (huv : u ≠ v)
    (hle : G.weight u v ≤ G'.weight u v)
    (hother : ∀ x y, (x, y) ≠ (u, v) → G'.weight x y = G.weight x y) (w : V) :
    (substochPageRank ε G w < substochPageRank ε G v →
      substochPageRank ε G' w < substochPageRank ε G' v) ∧
    (substochPageRank ε G w ≤ substochPageRank ε G v →
      substochPageRank ε G' w ≤ substochPageRank ε G' v) := by
  let Δ : ℝ := G'.weight u v - G.weight u v
  let c : ℝ := (1 - ε) * Δ * substochPageRank ε G' u
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hle))
    (hε₀.le.trans (le_substochPageRank hε₀ hε₁ hG' u))
  have hD_eq : (fun x => substochPageRank ε G' x - substochPageRank ε G x) =
      fun x => c * pageRankResolvent ε G v x := by
    refine substoch_linear_unique hε₀ hε₁ hG (b := fun x => if x = v then c else 0) ?_ ?_
    · intro x
      rw [substochPageRank_fixedPoint hε₀ hε₁ hG' x, substochPageRank_fixedPoint hε₀ hε₁ hG x]
      by_cases hxv : x = v
      · subst hxv
        have hdiff_sum :
            ∑ y : V, substochPageRank ε G' y * G'.weight y x -
              ∑ y : V, substochPageRank ε G y * G.weight y x =
            Δ * substochPageRank ε G' u +
              ∑ y : V, (substochPageRank ε G' y - substochPageRank ε G y) * G.weight y x := by
          rw [← sum_sub_distrib, ← add_sum_erase _ _ (mem_univ u),
            ← add_sum_erase _ _ (mem_univ u)]
          have hrest :
              ∑ y ∈ univ.erase u,
                (substochPageRank ε G' y * G'.weight y x -
                  substochPageRank ε G y * G.weight y x) =
              ∑ y ∈ univ.erase u,
                (substochPageRank ε G' y - substochPageRank ε G y) * G.weight y x :=
            sum_congr rfl fun y hy => by
              rw [hother y x fun h => (mem_erase.mp hy).1 (Prod.mk.inj h).1]; ring
          rw [hrest]; simp only [Δ]; ring
        simp only [↓reduceIte, c]
        have hmul := congrArg ((1 - ε) * ·) hdiff_sum
        linarith
      · have hdiff_sum :
            ∑ y : V, substochPageRank ε G' y * G'.weight y x -
              ∑ y : V, substochPageRank ε G y * G.weight y x =
            ∑ y : V, (substochPageRank ε G' y - substochPageRank ε G y) * G.weight y x := by
          rw [← sum_sub_distrib]
          refine sum_congr rfl fun y _ => ?_
          rw [hother y x fun h => hxv (Prod.mk.inj h).2]; ring
        simp only [hxv, ↓reduceIte, zero_add]
        have hmul := congrArg ((1 - ε) * ·) hdiff_sum
        linarith
    · intro x
      rw [pageRankResolvent_eq_right hε₀ hε₁ hG v x]
      have hcomm : (v = x) ↔ (x = v) := eq_comm
      simp only [hcomm, mul_add, mul_ite, mul_one, mul_zero]
      congr 1
      rw [mul_left_comm, mul_sum]
      exact congrArg _ (sum_congr rfl fun y _ => by ring)
  have hshift (x : V) :
      substochPageRank ε G' x = substochPageRank ε G x + c * pageRankResolvent ε G v x := by
    have := congrFun hD_eq x
    linarith
  by_cases hwv : w = v
  · subst hwv; exact ⟨fun h => absurd h (lt_irrefl _), fun _ => le_rfl⟩
  · have hratio := substochPageRank_mul_resolvent_lt hε₀ hε₁ hG (Ne.symm hwv)
    have hFv_pos : 0 < substochPageRank ε G v := hε₀.trans_le (le_substochPageRank hε₀ hε₁ hG v)
    have hRlt (hle_rank : substochPageRank ε G w ≤ substochPageRank ε G v) :
        pageRankResolvent ε G v w < pageRankResolvent ε G v v := by
      nlinarith [one_le_pageRankResolvent_self hε₀ hε₁ hG v]
    refine ⟨fun hlt => ?_, fun hle_rank => ?_⟩
    · rw [hshift w, hshift v]
      nlinarith [hRlt hlt.le]
    · rw [hshift w, hshift v]
      nlinarith [hRlt hle_rank]

/-! ### Max-Flow monotonicity (§27.5, p. 690) -/

private theorem cutWeight_edge_increase {V : Type*} [Fintype V] [DecidableEq V]
    {G G' : TrustGraph V} {u v : V}
    (hother : ∀ x y, (x, y) ≠ (u, v) → G'.weight x y = G.weight x y) (X : Finset V) :
    cutWeight G'.weight X =
      cutWeight G.weight X + if u ∈ X ∧ v ∉ X then G'.weight u v - G.weight u v else 0 := by
  have hsum : ∀ (W : V → V → ℝ), cutWeight W X =
      ∑ x : V, ∑ y : V, if x ∈ X ∧ y ∉ X then W x y else 0 := fun W => by
    have hcompl : univ.filter (fun y : V => y ∉ X) = univ \ X := Finset.ext fun _ => by simp
    have hX : univ.filter (fun x : V => x ∈ X) = X := Finset.ext fun _ => by simp
    have h1 : cutWeight W X = ∑ x : V, if x ∈ X then ∑ y ∈ univ \ X, W x y else 0 := by
      rw [cutWeight, ← sum_filter, hX]
    rw [h1]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ X
    · simp only [hx, true_and, ↓reduceIte, ← hcompl, sum_filter]
    · simp only [hx, false_and, ↓reduceIte, sum_const_zero]
  rw [hsum G'.weight, hsum G.weight]
  have hdiff :
      (∑ x : V, ∑ y : V, if x ∈ X ∧ y ∉ X then G'.weight x y else 0) -
        (∑ x : V, ∑ y : V, if x ∈ X ∧ y ∉ X then G.weight x y else 0) =
      if u ∈ X ∧ v ∉ X then G'.weight u v - G.weight u v else 0 := by
    rw [← sum_sub_distrib, sum_eq_single u]
    · rw [← sum_sub_distrib, sum_eq_single v]
      · split_ifs <;> ring
      · intro y _ hyv
        have hneq : (u, y) ≠ (u, v) := fun h => hyv (Prod.mk.inj h).2
        rw [hother u y hneq, sub_self]
      · intro hnot; exact absurd (mem_univ v) hnot
    · intro x _ hxu
      rw [← sum_sub_distrib]
      refine sum_eq_zero fun y _ => ?_
      have hneq : (x, y) ≠ (u, v) := fun h => hxu (Prod.mk.inj h).1
      rw [hother x y hneq, sub_self]
    · intro hnot; exact absurd (mem_univ u) hnot
  linarith

/-- **Monotonicity of Max-Flow reputation** ([FriedmanResnickSami2007, §27.5, p. 690]):
increasing an incoming edge weight `(u, v)` (`u ≠ v`) never reduces `v`'s max-flow rank relative
to any node `w`. -/
theorem isMonotonic_maxFlowRep : SeededRepFn.IsMonotonic maxFlowRep := by
  intro V _ _ G G' s u v _ huv hother w
  dsimp only
  simp only [maxFlowRep_eq_minRealCutBetween]
  have hle_all : ∀ x y, G.weight x y ≤ G'.weight x y := fun x y => by
    by_cases hxy : (x, y) = (u, v)
    · rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩; exact huv
    · exact (hother x y hxy).ge
  have hcut_mono (X : Finset V) : cutWeight G.weight X ≤ cutWeight G'.weight X :=
    sum_le_sum fun x _ => sum_le_sum fun y _ => hle_all x y
  have hmf_mono (t : V) : minRealCutBetween G.weight s t ≤ minRealCutBetween G'.weight s t := by
    rcases eq_or_ne s t with rfl | hst
    · simp [minRealCutBetween_self]
    · exact (le_minRealCutBetween_iff G'.weight hst _).mpr fun X hs ht =>
        (minRealCutBetween_le_cutWeight G.weight hs ht).trans (hcut_mono X)
  have hmf_nonneg (H : TrustGraph V) (t : V) : 0 ≤ minRealCutBetween H.weight s t := by
    rcases eq_or_ne s t with rfl | hst
    · simp [minRealCutBetween_self]
    · exact (le_minRealCutBetween_iff H.weight hst 0).mpr fun X _ _ =>
        sum_nonneg fun x _ => sum_nonneg fun y _ => H.weight_nonneg x y
  by_cases hws : w = s
  · subst hws
    simp only [minRealCutBetween_self]
    exact ⟨fun hlt => hlt.trans_le (hmf_mono v), fun _ => hmf_nonneg G' v⟩
  by_cases hvs : v = s
  · subst hvs
    have hweq : minRealCutBetween G'.weight v w = minRealCutBetween G.weight v w := by
      refine le_antisymm ?_ ?_
      · obtain ⟨X, hsX, hwX, hX⟩ := exists_cutWeight_eq_minRealCutBetween G.weight (Ne.symm hws)
        have hcut : cutWeight G'.weight X = cutWeight G.weight X := by
          rw [cutWeight_edge_increase hother X]; simp [hsX]
        exact (minRealCutBetween_le_cutWeight G'.weight hsX hwX).trans (hcut ▸ hX.le)
      · exact hmf_mono w
    rw [hweq]
    simp only [minRealCutBetween_self]
    exact ⟨id, id⟩
  obtain ⟨Xw, hsXw, hwXw, hXw⟩ := exists_cutWeight_eq_minRealCutBetween G.weight (Ne.symm hws)
  by_cases hvXw : v ∈ Xw
  · have hcut_eq : cutWeight G'.weight Xw = cutWeight G.weight Xw := by
      rw [cutWeight_edge_increase hother Xw]; simp [hvXw]
    have hw_le : minRealCutBetween G'.weight s w ≤ minRealCutBetween G.weight s w :=
      (minRealCutBetween_le_cutWeight G'.weight hsXw hwXw).trans (hcut_eq ▸ hXw.le)
    exact ⟨fun hlt => (hw_le.trans_lt hlt).trans_le (hmf_mono v),
      fun hle => (hw_le.trans hle).trans (hmf_mono v)⟩
  · have hv_le_w : minRealCutBetween G.weight s v ≤ minRealCutBetween G.weight s w :=
      (minRealCutBetween_le_cutWeight G.weight hsXw hvXw).trans hXw.le
    refine ⟨fun hlt => absurd hlt (not_lt.mpr hv_le_w), fun hle => ?_⟩
    have heq : minRealCutBetween G.weight s v = minRealCutBetween G.weight s w :=
      le_antisymm hv_le_w hle
    obtain ⟨Xv', hsXv', hvXv', hXv'⟩ :=
      exists_cutWeight_eq_minRealCutBetween G'.weight (Ne.symm hvs)
    have hsub := cutWeight_union_add_cutWeight_inter_le_of_nonneg G'.weight G'.weight_nonneg Xw Xv'
    have hinter : minRealCutBetween G'.weight s w ≤ cutWeight G'.weight (Xw ∩ Xv') :=
      minRealCutBetween_le_cutWeight G'.weight (mem_inter.mpr ⟨hsXw, hsXv'⟩)
        (fun h => hwXw (mem_inter.mp h).1)
    have hunion_G : cutWeight G.weight Xw ≤ cutWeight G.weight (Xw ∪ Xv') := by
      have h1 : minRealCutBetween G.weight s v ≤ cutWeight G.weight (Xw ∪ Xv') :=
        minRealCutBetween_le_cutWeight G.weight (mem_union_left Xv' hsXw)
          (fun h => (mem_union.mp h).elim hvXw hvXv')
      rw [hXw, ← heq]
      exact h1
    have hunion_G' : cutWeight G'.weight Xw ≤ cutWeight G'.weight (Xw ∪ Xv') := by
      rw [cutWeight_edge_increase hother Xw, cutWeight_edge_increase hother (Xw ∪ Xv')]
      have hnot_u : v ∉ Xw ∪ Xv' := fun h => (mem_union.mp h).elim hvXw hvXv'
      by_cases huXw : u ∈ Xw
      · simp only [huXw, hvXw, mem_union_left Xv' huXw, hnot_u, not_false_eq_true, and_self,
          ↓reduceIte]
        linarith
      · simp only [huXw, false_and, ↓reduceIte, add_zero]
        split_ifs <;> linarith
    rw [← hXv']
    linarith

/-! ### Exercise 27.8: Fixed-incoming-edges Sybil model (Web page ranking, p. 697) -/

/-- **Fixed-incoming-edges Sybil strategy** ([FriedmanResnickSami2007, Exercise 27.8, p. 697]):
a `SybilStrategy G v` with a designated primary identity `primary ∈ sybils` such that no honest
node `w ≠ v` redirects incoming trust edges onto any fake Sybil `u ∈ sybils \ {primary}` (as in
Web page ranking). -/
structure FixedIncomingSybilStrategy {V : Type} [Fintype V] [DecidableEq V]
    (G : TrustGraph V) (v : V) extends SybilStrategy G v where
  /-- The attacker's primary identity in `Vertex`. -/
  primary : Vertex
  /-- `primary` belongs to `v`'s Sybil cluster. -/
  collapse_primary : collapse primary = v
  /-- External incoming edges from honest users cannot be moved to fake Sybils `u ≠ primary`. -/
  no_incoming_to_fake : ∀ (w : V) (hw : w ≠ v) (u : Vertex),
    collapse u = v → u ≠ primary → graph.weight (honestEmbed ⟨w, hw⟩) u = 0

/-- Global rank-sybilproofness restricted to fixed-incoming-edges Sybil strategies
[FriedmanResnickSami2007, Exercise 27.8, p. 697]. -/
@[expose] def GlobalRepFn.IsFixedIncomingRankSybilproof (F : GlobalRepFn) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : TrustGraph V) (v : V)
    (S : FixedIncomingSybilStrategy G v),
    ∀ u ∈ S.sybils, ∀ (w : V) (hw : w ≠ v),
      F G v < F G w → F S.graph u < F S.graph (S.honest w hw)

/-- Global `K`-rank-sybilproofness restricted to fixed-incoming-edges Sybil strategies
[FriedmanResnickSami2007, Exercise 27.8, p. 697]. -/
@[expose] def GlobalRepFn.IsFixedIncomingKRankSybilproof (K : ℕ) (F : GlobalRepFn) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : TrustGraph V) (v : V)
    (S : FixedIncomingSybilStrategy G v), S.sybils.card ≤ K + 1 →
    ∀ u ∈ S.sybils, ∀ (w : V) (hw : w ≠ v),
      F G v < F G w → F S.graph u < F S.graph (S.honest w hw)

/-- Global `K`-value-sybilproofness restricted to fixed-incoming-edges Sybil strategies
[FriedmanResnickSami2007, Exercise 27.8, p. 697]. -/
@[expose] def GlobalRepFn.IsFixedIncomingKValueSybilproof (K : ℕ) (F : GlobalRepFn) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : TrustGraph V) (v : V)
    (S : FixedIncomingSybilStrategy G v), S.sybils.card ≤ K + 1 →
    ∀ u ∈ S.sybils, F S.graph u ≤ F G v

/-- Seeded value-sybilproofness restricted to fixed-incoming-edges Sybil strategies. -/
@[expose] def SeededRepFn.IsFixedIncomingValueSybilproof (F : SeededRepFn) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : TrustGraph V) (s v : V) (hsv : v ≠ s)
    (S : FixedIncomingSybilStrategy G v), ∀ u ∈ S.sybils,
      F S.graph (S.honest s hsv.symm) u ≤ F G s v

/-- Seeded rank-sybilproofness restricted to fixed-incoming-edges Sybil strategies. -/
@[expose] def SeededRepFn.IsFixedIncomingRankSybilproof (F : SeededRepFn) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : TrustGraph V) (s v : V) (hsv : v ≠ s)
    (S : FixedIncomingSybilStrategy G v), ∀ u ∈ S.sybils, ∀ (w : V) (hw : w ≠ v),
      F G s v < F G s w →
        F S.graph (S.honest s hsv.symm) u < F S.graph (S.honest s hsv.symm) (S.honest w hw)

/-- Shared disjoint-copy Sybil strategy `G ⊔ G` leaving all external incoming edges on `Sum.inl v`.
-/
private def disjointCopyFixedIncoming {V : Type} [Fintype V] [DecidableEq V]
    (G : TrustGraph V) (v : V) : FixedIncomingSybilStrategy G v where
  Vertex := V ⊕ V
  instFintype := inferInstance
  instDecidableEq := inferInstance
  graph := G.disjointUnion G
  collapse := Sum.elim id (fun _ => v)
  exists_collapse_eq := ⟨Sum.inl v, rfl⟩
  honestEmbed := fun x => Sum.inl x.val
  collapse_honestEmbed := fun _ => rfl
  honestEmbed_collapse := fun x hx => by
    cases x with
    | inl _ => rfl
    | inr _ => exact absurd rfl hx
  contract_eq := by
    ext a b
    by_cases hab : a = b
    · subst hab; rw [TrustGraph.weight_diag, G.weight_diag]
    · rw [TrustGraph.contract_weight_of_ne _ _ hab]
      have hflt (u : V) :
          univ.filter (fun x : V ⊕ V => Sum.elim id (fun _ => v) x = u) =
            if u = v then insert (Sum.inl v) (univ.image Sum.inr) else {Sum.inl u} := by
        ext x
        cases x with
        | inl x₁ => by_cases h : u = v <;> simp [h]
        | inr x₂ => by_cases h : u = v <;> simp [h, eq_comm]
      rw [hflt a, hflt b]
      by_cases hav : a = v <;> by_cases hbv : b = v
      · exact absurd (hav.trans hbv.symm) hab
      · simp only [hav, hbv, ↓reduceIte, sum_singleton, sum_insert, mem_image, mem_univ,
          true_and, reduceCtorEq, exists_false, not_false_eq_true, TrustGraph.disjointUnion]
        have hzero : ∑ x ∈ univ.image (Sum.inr : V → V ⊕ V),
            (G.disjointUnion G).weight x (Sum.inl b) = 0 :=
          sum_eq_zero fun x hx => by rcases mem_image.mp hx with ⟨_, _, rfl⟩; rfl
        simpa [TrustGraph.disjointUnion] using hzero
      · simp only [hav, hbv, ↓reduceIte, sum_singleton, sum_insert, mem_image, mem_univ,
          true_and, reduceCtorEq, exists_false, not_false_eq_true, TrustGraph.disjointUnion]
        have hzero : ∑ y ∈ univ.image (Sum.inr : V → V ⊕ V),
            (G.disjointUnion G).weight (Sum.inl a) y = 0 :=
          sum_eq_zero fun y hy => by rcases mem_image.mp hy with ⟨_, _, rfl⟩; rfl
        simpa [TrustGraph.disjointUnion] using hzero
      · simp [hav, hbv, TrustGraph.disjointUnion]
  primary := Sum.inl v
  collapse_primary := rfl
  no_incoming_to_fake := fun _ _ u hu hne => by
    cases u with
    | inl u₁ => exact absurd (congrArg Sum.inl hu) hne
    | inr _ => rfl

/-- **Exercise 27.8 — Theorem 27.5 is unchanged under fixed incoming edges**
([FriedmanResnickSami2007, p. 697]): the disjoint-copy Sybil strategy `G ⊔ G` leaves all external
incoming edges on `Sum.inl v`, so no nontrivial symmetric reputation function is
fixed-incoming rank-sybilproof against unbounded Sybils. -/
theorem GlobalRepFn.not_isFixedIncomingRankSybilproof_of_isSymmetric {F : GlobalRepFn}
    (hSym : F.IsSymmetric) (hNontriv : F.IsNontrivial) :
    ¬ F.IsFixedIncomingRankSybilproof := by
  intro hSP
  obtain ⟨V, instFin, instDec, G, v, w, hlt⟩ := hNontriv
  let _ := instFin
  let _ := instDec
  have hvw : w ≠ v := fun h => hlt.ne (h ▸ rfl)
  let S := disjointCopyFixedIncoming G v
  have hlt' := hSP G v S (Sum.inr w) (S.mem_sybils.mpr rfl) w hvw hlt
  have hrel : (G.disjointUnion G).relabel (Equiv.sumComm V V) = G.disjointUnion G := by
    ext x y
    rw [TrustGraph.relabel_weight]
    cases x <;> cases y <;> rfl
  have hsym := hSym (G.disjointUnion G) (Equiv.sumComm V V) (Sum.inl w)
  rw [hrel] at hsym
  change F (G.disjointUnion G) (Sum.inr w) < F (G.disjointUnion G) (Sum.inl w) at hlt'
  exact hlt'.ne hsym

/-- Bidirected `m`-clique membership reputation (`1` iff vertex `x` lies in a bidirected `m`-clique
of strictly positive trust edges, `0` otherwise). Serves as the Exercise 27.8 witness separating
bounded `K`-sybilproofness from Theorem 27.7 under fixed incoming edges. -/
noncomputable def inBidirectedClique (m : ℕ) : GlobalRepFn := by
  classical
  exact fun G x =>
    if ∃ C : Finset _, x ∈ C ∧ m ≤ C.card ∧
      ∀ a ∈ C, ∀ b ∈ C, a ≠ b → 0 < G.weight a b then 1 else 0

private theorem map_bidirectedClique_relabel {V V' : Type*}
    {G : TrustGraph V} {e : V ≃ V'} {m : ℕ} {x : V} {C : Finset V}
    (hx : x ∈ C) (hcard : m ≤ C.card)
    (hcl : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → 0 < G.weight a b) :
    ∃ C' : Finset V', e x ∈ C' ∧ m ≤ C'.card ∧
      ∀ a' ∈ C', ∀ b' ∈ C', a' ≠ b' → 0 < (G.relabel e).weight a' b' := by
  classical
  refine ⟨C.image e, mem_image.mpr ⟨x, hx, rfl⟩, ?_, ?_⟩
  · rwa [card_image_of_injective _ e.injective]
  · intro a' ha' b' hb' hab'
    rcases mem_image.mp ha' with ⟨a, ha, rfl⟩
    rcases mem_image.mp hb' with ⟨b, hb, rfl⟩
    have hne : a ≠ b := fun h => hab' (congrArg e h)
    simpa [TrustGraph.relabel_weight] using hcl a ha b hb hne

theorem isSymmetric_inBidirectedClique (m : ℕ) :
    GlobalRepFn.IsSymmetric (inBidirectedClique m) := by
  intro V V' _ _ _ _ G e x
  classical
  simp only [inBidirectedClique]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨C', hx', hcard, hcl⟩
    have hback := map_bidirectedClique_relabel (e := e.symm) hx' hcard hcl
    have hrel : (G.relabel e).relabel e.symm = G := by ext a b; simp [TrustGraph.relabel_weight]
    simpa [hrel] using hback
  · rintro ⟨C, hx, hcard, hcl⟩
    exact map_bidirectedClique_relabel (e := e) hx hcard hcl

theorem isNontrivial_inBidirectedClique {m : ℕ} (hm : 2 ≤ m) :
    GlobalRepFn.IsNontrivial (inBidirectedClique m) := by
  classical
  let G : TrustGraph (Fin (m + 1)) :=
    { weight := fun i j => if i ≠ j ∧ i.val < m ∧ j.val < m then 1 else 0
      weight_nonneg := fun _ _ => by split_ifs <;> norm_num
      weight_diag := fun _ => by simp }
  refine ⟨Fin (m + 1), inferInstance, inferInstance, G, ⟨m, by omega⟩, (0 : Fin (m + 1)), ?_⟩
  have h0 : ∃ C : Finset (Fin (m + 1)),
      (0 : Fin (m + 1)) ∈ C ∧ m ≤ C.card ∧
        ∀ a ∈ C, ∀ b ∈ C, a ≠ b → 0 < G.weight a b := by
    let C : Finset (Fin (m + 1)) := univ.filter fun i : Fin (m + 1) => i.val < m
    refine ⟨C, by simp [C]; omega, ?_, fun a ha b hb hab => ?_⟩
    · have hcard : C.card = m := by
        have hbij : C = univ.map ⟨fun i : Fin m => Fin.castSucc i, Fin.castSucc_injective m⟩ := by
          ext x
          simp only [C, mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
          exact ⟨fun hx => ⟨⟨x.val, hx⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.isLt⟩
        rw [hbij, card_map, card_univ, Fintype.card_fin]
      exact hcard.ge
    · simp only [C, mem_filter, mem_univ, true_and] at ha hb
      simp [G, hab, ha, hb]
  have hm_no : ¬ ∃ C : Finset (Fin (m + 1)),
      (⟨m, by omega⟩ : Fin (m + 1)) ∈ C ∧ m ≤ C.card ∧
        ∀ a ∈ C, ∀ b ∈ C, a ≠ b → 0 < G.weight a b := by
    rintro ⟨C, hmC, hcard, hcl⟩
    have hgt1 : 1 < C.card := by omega
    obtain ⟨b, hbC, hbm⟩ := exists_mem_ne hgt1 ⟨m, by omega⟩
    have hpos := hcl ⟨m, by omega⟩ hmC b hbC hbm.symm
    simp [G] at hpos
  simp [inBidirectedClique, h0, hm_no]

private theorem clique_pullback_of_fixedIncoming {V : Type} [Fintype V] [DecidableEq V]
    {G : TrustGraph V} {v : V} {K : ℕ} (S : FixedIncomingSybilStrategy G v)
    (hcard : S.sybils.card ≤ K + 1) {u : S.Vertex} (hu : u ∈ S.sybils)
    {C' : Finset S.Vertex} (huC' : u ∈ C') (hC'card : K + 2 ≤ C'.card)
    (hcl : ∀ a ∈ C', ∀ b ∈ C', a ≠ b → 0 < S.graph.weight a b) :
    ∃ C : Finset V, v ∈ C ∧ K + 2 ≤ C.card ∧ ∀ a ∈ C, ∀ b ∈ C, a ≠ b → 0 < G.weight a b := by
  have hhon_nonempty : (C' \ S.sybils).Nonempty := by
    rw [← card_pos]
    have hle : C'.card ≤ (C' \ S.sybils).card + S.sybils.card := by
      have hsub : C' ⊆ (C' \ S.sybils) ∪ S.sybils := fun x hx => by
        by_cases h : x ∈ S.sybils <;> simp [hx, h]
      exact (card_le_card hsub).trans (card_union_le _ _)
    omega
  obtain ⟨z₀, hz₀⟩ := hhon_nonempty
  have hz₀C' : z₀ ∈ C' := (mem_sdiff.mp hz₀).1
  have hz₀not : S.collapse z₀ ≠ v := mt S.mem_sybils.mpr (mem_sdiff.mp hz₀).2
  have hz₀_eq : z₀ = S.honest (S.collapse z₀) hz₀not := (S.honestEmbed_collapse z₀ hz₀not).symm
  have hno_fake : ∀ x ∈ C', S.collapse x = v → x = S.primary := by
    intro x hxC' hxcol
    by_contra hne
    have hzx : z₀ ≠ x := fun h => hz₀not (h ▸ hxcol)
    have hpos := hcl z₀ hz₀C' x hxC' hzx
    have hzero : S.graph.weight z₀ x = 0 := by
      rw [hz₀_eq]
      exact S.no_incoming_to_fake (S.collapse z₀) hz₀not x hxcol hne
    linarith
  have hinj : Set.InjOn S.collapse C' := by
    intro a ha b hb hab
    by_cases hav : S.collapse a = v
    · have hbv : S.collapse b = v := hab ▸ hav
      exact (hno_fake a ha hav).trans (hno_fake b hb hbv).symm
    · have hbv : S.collapse b ≠ v := hab ▸ hav
      rw [← S.honestEmbed_collapse a hav, ← S.honestEmbed_collapse b hbv]
      congr 1
      exact Subtype.ext hab
  refine ⟨C'.image S.collapse, mem_image.mpr ⟨u, huC', S.mem_sybils.mp hu⟩, ?_, ?_⟩
  · rwa [card_image_of_injOn hinj]
  · intro a ha b hb hab
    rcases mem_image.mp ha with ⟨a', ha', rfl⟩
    rcases mem_image.mp hb with ⟨b', hb', rfl⟩
    have hab' : a' ≠ b' := fun h => hab (congrArg S.collapse h)
    have hpos := hcl a' ha' b' hb' hab'
    have hcon : G.weight (S.collapse a') (S.collapse b') =
        (S.graph.contract S.collapse).weight (S.collapse a') (S.collapse b') :=
      congrArg (fun H : TrustGraph V => H.weight (S.collapse a') (S.collapse b')) S.contract_eq.symm
    rw [hcon, TrustGraph.contract_weight_of_ne _ _ hab]
    have hle_inner :
        S.graph.weight a' b' ≤
          ∑ y ∈ univ.filter (fun y => S.collapse y = S.collapse b'), S.graph.weight a' y :=
      single_le_sum (fun y _ => S.graph.weight_nonneg a' y) (by simp)
    have hle_outer :
        (∑ y ∈ univ.filter (fun y => S.collapse y = S.collapse b'), S.graph.weight a' y) ≤
          ∑ x ∈ univ.filter (fun x => S.collapse x = S.collapse a'),
            ∑ y ∈ univ.filter (fun y => S.collapse y = S.collapse b'), S.graph.weight x y :=
      single_le_sum (fun x _ => sum_nonneg fun y _ => S.graph.weight_nonneg x y) (by simp)
    linarith

/-- **Exercise 27.8 — Theorem 27.7 changes under fixed incoming edges**
([FriedmanResnickSami2007, p. 697]): for every `1 ≤ K`, the nontrivial symmetric function
`inBidirectedClique (K + 2)` is **`K`-value-sybilproof** under fixed incoming edges. -/
theorem isFixedIncomingKValueSybilproof_inBidirectedClique (K : ℕ) :
    GlobalRepFn.IsFixedIncomingKValueSybilproof K (inBidirectedClique (K + 2)) := by
  intro V _ _ G v S hcard u hu
  classical
  simp only [inBidirectedClique]
  split_ifs with h1 h2
  · exact le_rfl
  · rcases h1 with ⟨C', huC', hC'card, hcl⟩
    exact absurd (clique_pullback_of_fixedIncoming S hcard hu huC' hC'card hcl) h2
  · norm_num
  · exact le_rfl

/-- **Exercise 27.8 — Theorem 27.7 changes under fixed incoming edges**
([FriedmanResnickSami2007, p. 697]): for every `1 ≤ K`, the nontrivial symmetric function
`inBidirectedClique (K + 2)` is **`K`-rank-sybilproof** under fixed incoming edges. -/
theorem isFixedIncomingKRankSybilproof_inBidirectedClique (K : ℕ) :
    GlobalRepFn.IsFixedIncomingKRankSybilproof K (inBidirectedClique (K + 2)) := by
  intro V _ _ G v S hcard u hu w hw hlt
  classical
  simp only [inBidirectedClique] at hlt ⊢
  have hv_no : ¬ ∃ C : Finset V, v ∈ C ∧ K + 2 ≤ C.card ∧
      ∀ a ∈ C, ∀ b ∈ C, a ≠ b → 0 < G.weight a b := by
    intro hv; split_ifs at hlt <;> norm_num at hlt
  have hw_yes : ∃ C : Finset V, w ∈ C ∧ K + 2 ≤ C.card ∧
      ∀ a ∈ C, ∀ b ∈ C, a ≠ b → 0 < G.weight a b := by
    by_contra hw_no; simp [hv_no, hw_no] at hlt
  have hu_no : ¬ ∃ C' : Finset S.Vertex, u ∈ C' ∧ K + 2 ≤ C'.card ∧
      ∀ a ∈ C', ∀ b ∈ C', a ≠ b → 0 < S.graph.weight a b := by
    rintro ⟨C', huC', hC'card, hcl⟩
    exact hv_no (clique_pullback_of_fixedIncoming S hcard hu huC' hC'card hcl)
  have hw_yes' : ∃ C' : Finset S.Vertex, S.honest w hw ∈ C' ∧ K + 2 ≤ C'.card ∧
      ∀ a ∈ C', ∀ b ∈ C', a ≠ b → 0 < S.graph.weight a b := by
    rcases hw_yes with ⟨C, hwC, hCcard, hcl⟩
    have hv_not_C : v ∉ C := fun hvC => hv_no ⟨C, hvC, hCcard, hcl⟩
    let emb : {z : V // z ≠ v} → S.Vertex := fun z => S.honest z.val z.property
    let Csub : Finset {z : V // z ≠ v} := C.attach.map
      ⟨fun z : {x : V // x ∈ C} => ⟨z.val, fun h => hv_not_C (h ▸ z.property)⟩,
        fun a b h => Subtype.ext (Subtype.mk.inj h)⟩
    have hemb_inj : Function.Injective emb := fun a b h => by
      have hc := congrArg S.collapse h
      simp only [emb, SybilStrategy.collapse_honest] at hc
      exact Subtype.ext hc
    refine ⟨Csub.image emb, ?_, ?_, ?_⟩
    · exact mem_image.mpr ⟨⟨w, hw⟩,
        mem_map.mpr ⟨⟨w, hwC⟩, mem_attach _ _, rfl⟩, rfl⟩
    · rw [card_image_of_injective _ hemb_inj, card_map, card_attach]
      exact hCcard
    · intro a ha b hb hab
      rcases mem_image.mp ha with ⟨⟨a₀, ha₀⟩, haC, rfl⟩
      rcases mem_image.mp hb with ⟨⟨b₀, hb₀⟩, hbC, rfl⟩
      rcases mem_map.mp haC with ⟨⟨a₁, ha₁⟩, _, ha_eq⟩
      rcases mem_map.mp hbC with ⟨⟨b₁, hb₁⟩, _, hb_eq⟩
      have ha₀C : a₀ ∈ C := (Subtype.mk.inj ha_eq) ▸ ha₁
      have hb₀C : b₀ ∈ C := (Subtype.mk.inj hb_eq) ▸ hb₁
      have hab₀ : a₀ ≠ b₀ := fun h => hab (by subst h; rfl)
      simpa only [emb, S.weight_honest_honest ha₀ hb₀] using hcl a₀ ha₀C b₀ hb₀C hab₀
  simp [hu_no, hw_yes']

/-- **Exercise 27.8 — Theorem 27.8 is unchanged under fixed incoming edges**: Max-Flow remains
value-sybilproof and still fails rank-sybilproofness (Figure 27.2 leaves incoming edges fixed on
`a = 1`). -/
theorem isFixedIncomingValueSybilproof_maxFlowRep :
    SeededRepFn.IsFixedIncomingValueSybilproof maxFlowRep :=
  fun G s v hsv S u hu => isValueSybilproof_maxFlowRep G s v hsv S.toSybilStrategy u hu

private theorem weight_le_maxFlowRep {V : Type} [Fintype V] [DecidableEq V]
    (G : TrustGraph V) {s t : V} (hst : s ≠ t) : G.weight s t ≤ maxFlowRep G s t := by
  simp only [maxFlowRep_eq_minRealCutBetween]
  refine (le_minRealCutBetween_iff G.weight hst _).mpr fun X hs ht => ?_
  have hle := (single_le_sum (fun w _ => G.weight_nonneg s w)
    (mem_sdiff.mpr ⟨mem_univ t, ht⟩)).trans
    (single_le_sum (fun x _ => sum_nonneg fun w _ => G.weight_nonneg x w) hs)
  simpa only [cutWeight] using hle

theorem not_isFixedIncomingRankSybilproof_maxFlowRep :
    ¬ SeededRepFn.IsFixedIncomingRankSybilproof maxFlowRep := by
  intro hRSP
  let S : FixedIncomingSybilStrategy maxFlowCounterexampleGraph 1 :=
    { maxFlowCounterexampleSybil with
      primary := (1 : Fin 4)
      collapse_primary := rfl
      no_incoming_to_fake := fun w hw u hu hne => by
        fin_cases w <;> fin_cases u <;>
          simp_all [maxFlowCounterexampleSybil, maxFlowCounterexampleSybilGraph] }
  have hhon := maxFlowRep_maxFlowCounterexampleGraph
  have hsyb := maxFlowRep_maxFlowCounterexampleSybilGraph
  have hres := hRSP maxFlowCounterexampleGraph 0 1 (by decide) S (1 : Fin 4)
    (S.mem_sybils.mpr rfl) 2 (by decide) (by linarith)
  change maxFlowRep maxFlowCounterexampleSybilGraph 0 1 <
    maxFlowRep maxFlowCounterexampleSybilGraph 0 2 at hres
  linarith

/-- **Exercise 27.8 — Theorem 27.9 is unchanged under fixed incoming edges**: Pathrank remains
both value-sybilproof and rank-sybilproof. -/
theorem isFixedIncomingValueSybilproof_pathrankRep :
    SeededRepFn.IsFixedIncomingValueSybilproof fun G => pathrankRep G :=
  fun G s v hsv S u hu => isValueSybilproof_pathrankRep G s v hsv S.toSybilStrategy u hu

theorem isFixedIncomingRankSybilproof_pathrankRep :
    SeededRepFn.IsFixedIncomingRankSybilproof fun G => pathrankRep G :=
  fun G s v hsv S u hu w hw hlt =>
    isRankSybilproof_pathrankRep G s v hsv S.toSybilStrategy u hu w hw hlt

/-! ### Exercise 27.9: Random 3-node trust-graph Sybil rank-flip probabilities (p. 697) -/

/-- Whether user `v` has a Sybil strategy overturning `F G v < F G w` under a global reputation
function `F` [FriedmanResnickSami2007, Definition 27.4 & Exercise 27.9, pp. 691, 697]. -/
@[expose] def CanSybilFlipGlobal (F : GlobalRepFn) {V : Type} [Fintype V] [DecidableEq V]
    (G : TrustGraph V) (v w : V) : Prop :=
  F G v < F G w ∧ ∃ (hw : w ≠ v) (S : SybilStrategy G v) (u : S.Vertex),
    u ∈ S.sybils ∧ F S.graph (S.honest w hw) ≤ F S.graph u

/-- Whether non-seed user `v ≠ s` has a Sybil strategy overturning `F G s v < F G s w` under a
seeded reputation function `F` [FriedmanResnickSami2007, Exercise 27.9, p. 697]. -/
@[expose] def CanSybilFlipSeeded (F : SeededRepFn) {V : Type} [Fintype V] [DecidableEq V]
    (G : TrustGraph V) (s v w : V) : Prop :=
  F G s v < F G s w ∧ ∃ (hsv : v ≠ s) (hw : w ≠ v) (S : SybilStrategy G v) (u : S.Vertex),
    u ∈ S.sybils ∧
      F S.graph (S.honest s hsv.symm) (S.honest w hw) ≤ F S.graph (S.honest s hsv.symm) u

/-- For any symmetric global reputation function `F`, user `v` can overturn `F G v < F G w` via a
Sybil strategy if and only if `F G v < F G w` (using the disjoint-copy attack `G ⊔ G` of
Theorem 27.5). -/
theorem canSybilFlipGlobal_iff_lt_of_isSymmetric {F : GlobalRepFn} (hSym : F.IsSymmetric)
    {V : Type} [Fintype V] [DecidableEq V] (G : TrustGraph V) (v w : V) :
    CanSybilFlipGlobal F G v w ↔ F G v < F G w := by
  refine ⟨fun h => h.1, fun hlt => ⟨hlt, ?_⟩⟩
  have hvw : w ≠ v := fun h => hlt.ne (h ▸ rfl)
  let S := (disjointCopyFixedIncoming G v).toSybilStrategy
  have hrel : (G.disjointUnion G).relabel (Equiv.sumComm V V) = G.disjointUnion G := by
    ext x y
    rw [TrustGraph.relabel_weight]
    cases x <;> cases y <;> rfl
  have hsym := hSym (G.disjointUnion G) (Equiv.sumComm V V) (Sum.inl w)
  rw [hrel] at hsym
  exact ⟨hvw, S, Sum.inr w, S.mem_sybils.mpr rfl, hsym.ge⟩

/-- Indicator configuration of the 6 loop-free directed edges
`((0,1), (0,2), (1,0), (1,2), (2,0), (2,1))` on `Fin 3` (`0 = s`, `1 = a`, `2 = b`) for
**Exercise 27.9** [FriedmanResnickSami2007, p. 697]. -/
structure Fin3EdgeConfig where
  /-- Edge `0 → 1` (`s → a`). -/
  e01 : Bool
  /-- Edge `0 → 2` (`s → b`). -/
  e02 : Bool
  /-- Edge `1 → 0` (`a → s`). -/
  e10 : Bool
  /-- Edge `1 → 2` (`a → b`). -/
  e12 : Bool
  /-- Edge `2 → 0` (`b → s`). -/
  e20 : Bool
  /-- Edge `2 → 1` (`b → a`). -/
  e21 : Bool
  deriving DecidableEq, Repr

/-- Canonical list of all `64` loop-free directed edge configurations on `Fin 3`. -/
private def Fin3EdgeConfig.allList : List Fin3EdgeConfig :=
  [false, true].flatMap fun e01 =>
  [false, true].flatMap fun e02 =>
  [false, true].flatMap fun e10 =>
  [false, true].flatMap fun e12 =>
  [false, true].flatMap fun e20 =>
  [false, true].map fun e21 =>
    ⟨e01, e02, e10, e12, e20, e21⟩

private theorem Fin3EdgeConfig.nodup_allList : Fin3EdgeConfig.allList.Nodup := by
  decide

private theorem Fin3EdgeConfig.mem_allList (c : Fin3EdgeConfig) : c ∈ Fin3EdgeConfig.allList := by
  rcases c with ⟨b1, b2, b3, b4, b5, b6⟩
  simp only [Fin3EdgeConfig.allList, List.mem_flatMap, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false]
  exact ⟨b1, by cases b1 <;> simp, b2, by cases b2 <;> simp, b3, by cases b3 <;> simp,
    b4, by cases b4 <;> simp, b5, by cases b5 <;> simp, b6, by cases b6 <;> simp, rfl⟩

instance : Fintype Fin3EdgeConfig :=
  Fintype.ofEquiv (Bool × Bool × Bool × Bool × Bool × Bool)
    { toFun := fun (e01, e02, e10, e12, e20, e21) => ⟨e01, e02, e10, e12, e20, e21⟩
      invFun := fun c => (c.e01, c.e02, c.e10, c.e12, c.e20, c.e21)
      left_inv := fun (_, _, _, _, _, _) => rfl
      right_inv := fun _ => rfl }

/-- Number of present directed edges in a `Fin3EdgeConfig`. -/
@[expose] def Fin3EdgeConfig.edgeCount (c : Fin3EdgeConfig) : ℕ :=
  (if c.e01 then 1 else 0) + (if c.e02 then 1 else 0) + (if c.e10 then 1 else 0) +
    (if c.e12 then 1 else 0) + (if c.e20 then 1 else 0) + (if c.e21 then 1 else 0)

/-- Erdős–Rényi probability weight `∏_{e} (if e then p else 1 - p)` of a `Fin3EdgeConfig`
(equal to `p ^ |E| * (1 - p) ^ (6 - |E|)` by `erProbFin3_eq_pow`). -/
@[expose] def erProbFin3 (p : ℝ) (c : Fin3EdgeConfig) : ℝ :=
  (if c.e01 then p else 1 - p) * (if c.e02 then p else 1 - p) *
    (if c.e10 then p else 1 - p) * (if c.e12 then p else 1 - p) *
    (if c.e20 then p else 1 - p) * (if c.e21 then p else 1 - p)

private theorem bern_pow_step (p : ℝ) (b : Bool) (k n : ℕ) (hkn : k ≤ n) :
    (if b then p else 1 - p) * (p ^ k * (1 - p) ^ (n - k)) =
      p ^ ((if b then 1 else 0) + k) * (1 - p) ^ ((n + 1) - ((if b then 1 else 0) + k)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    have hsub : n + 1 - k = (n - k) + 1 := by omega
    rw [hsub, pow_succ']; ring
  · simp only [↓reduceIte]
    have hsub : n + 1 - (1 + k) = n - k := by omega
    rw [hsub, Nat.add_comm 1 k, pow_succ']; ring

theorem erProbFin3_eq_pow (p : ℝ) (c : Fin3EdgeConfig) :
    erProbFin3 p c = p ^ c.edgeCount * (1 - p) ^ (6 - c.edgeCount) := by
  rcases c with ⟨b1, b2, b3, b4, b5, b6⟩
  have h1 : (if b6 then p else 1 - p) =
      p ^ (if b6 then 1 else 0) * (1 - p) ^ (1 - if b6 then 1 else 0) := by
    cases b6 <;> simp
  have hb6 : (if b6 then 1 else 0) ≤ 1 := by cases b6 <;> decide
  have hb5 : (if b5 then 1 else 0) + (if b6 then 1 else 0) ≤ 2 := by
    cases b5 <;> cases b6 <;> decide
  have hb4 : (if b4 then 1 else 0) + ((if b5 then 1 else 0) + (if b6 then 1 else 0)) ≤ 3 := by
    cases b4 <;> cases b5 <;> cases b6 <;> decide
  have hb3 : (if b3 then 1 else 0) +
      ((if b4 then 1 else 0) + ((if b5 then 1 else 0) + (if b6 then 1 else 0))) ≤ 4 := by
    cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> decide
  have hb2 : (if b2 then 1 else 0) + ((if b3 then 1 else 0) +
      ((if b4 then 1 else 0) + ((if b5 then 1 else 0) + (if b6 then 1 else 0)))) ≤ 5 := by
    cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> decide
  have hcount :
      ((if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0) +
        (if b4 then 1 else 0) + (if b5 then 1 else 0) + (if b6 then 1 else 0)) =
      (if b1 then 1 else 0) + ((if b2 then 1 else 0) + ((if b3 then 1 else 0) +
        ((if b4 then 1 else 0) + ((if b5 then 1 else 0) + (if b6 then 1 else 0))))) := by omega
  simp only [erProbFin3, Fin3EdgeConfig.edgeCount, hcount]
  rw [mul_assoc, mul_assoc, mul_assoc, mul_assoc, h1,
    bern_pow_step p b5 _ 1 hb6, bern_pow_step p b4 _ 2 hb5,
    bern_pow_step p b3 _ 3 hb4, bern_pow_step p b2 _ 4 hb3,
    bern_pow_step p b1 _ 5 hb2]

private def fin3EdgeConfigEquiv :
    Fin3EdgeConfig ≃ Bool × Bool × Bool × Bool × Bool × Bool where
  toFun c := (c.e01, c.e02, c.e10, c.e12, c.e20, c.e21)
  invFun := fun (e01, e02, e10, e12, e20, e21) => ⟨e01, e02, e10, e12, e20, e21⟩
  left_inv c := by cases c; rfl
  right_inv t := by rcases t with ⟨_, _, _, _, _, _⟩; rfl

/-- Unit-weight loop-free directed trust graph on `Fin 3` determined by `c : Fin3EdgeConfig`. -/
@[expose] def erGraphFin3 (c : Fin3EdgeConfig) : TrustGraph (Fin 3) where
  weight
    | 0, 1 => if c.e01 then 1 else 0
    | 0, 2 => if c.e02 then 1 else 0
    | 1, 0 => if c.e10 then 1 else 0
    | 1, 2 => if c.e12 then 1 else 0
    | 2, 0 => if c.e20 then 1 else 0
    | 2, 1 => if c.e21 then 1 else 0
    | _, _ => 0
  weight_nonneg i j := by fin_cases i <;> fin_cases j <;> dsimp <;> split_ifs <;> norm_num
  weight_diag i := by fin_cases i <;> rfl

/-- Total probability mass of `erProbFin3 p` across all `64` graphs equals `1`. -/
theorem sum_erProbFin3_eq_one (p : ℝ) : ∑ c : Fin3EdgeConfig, erProbFin3 p c = 1 := by
  have hbern : ∑ b : Bool, (if b then p else 1 - p) = 1 := by simp
  rw [← fin3EdgeConfigEquiv.symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  change ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, ∑ e : Bool, ∑ f : Bool,
    (if a then p else 1 - p) * (if b then p else 1 - p) * (if c then p else 1 - p) *
      (if d then p else 1 - p) * (if e then p else 1 - p) * (if f then p else 1 - p) = 1
  simp only [← mul_sum, hbern, mul_one]

/-- **Exercise 27.9 (Pathrank)** ([FriedmanResnickSami2007, p. 697]): under Pathrank, the
probability that a Sybil strategy of `1` overturns `F(1) < F(2)` is identically `0`. -/
theorem erManipProb_pathrank_fin3 (p : ℝ) :
    ∑ c : Fin3EdgeConfig,
      (open scoped Classical in
        if CanSybilFlipSeeded (fun G => pathrankRep G) (erGraphFin3 c) 0 1 2
        then erProbFin3 p c else 0) = 0 := by
  refine sum_eq_zero fun c _ => ?_
  have hnot : ¬ CanSybilFlipSeeded (fun G => pathrankRep G) (erGraphFin3 c) 0 1 2 := by
    rintro ⟨hlt, hsv, hw, S, u, hu, hge⟩
    exact hge.not_gt (isRankSybilproof_pathrankRep (erGraphFin3 c) 0 1 hsv S u hu 2 hw hlt)
  simp [hnot]

private theorem minRealCutBetween_fin3_zero (W : Fin 3 → Fin 3 → ℝ) {t other : Fin 3}
    (ht0 : (0 : Fin 3) ≠ t) (ho0 : other ≠ 0) (hot : other ≠ t) :
    minRealCutBetween W 0 t = min (cutWeight W {0}) (cutWeight W {0, other}) := by
  refine le_antisymm
    (le_min (minRealCutBetween_le_cutWeight W (by simp) (by simpa using ht0.symm))
      (minRealCutBetween_le_cutWeight W (by simp) (by simp [ht0.symm, hot.symm])))
    ((le_minRealCutBetween_iff W ht0 _).mpr fun X hs ht => ?_)
  have hX : X = if other ∈ X then {0, other} else {0} := by
    ext z
    have htri : z = 0 ∨ z = t ∨ z = other := by
      fin_cases t <;> fin_cases other <;> fin_cases z <;> simp_all
    rcases htri with hz0 | hzt | hzo
    · subst hz0; split_ifs <;> simp [hs]
    · subst hzt; split_ifs <;> simp [ht, ht0.symm, hot.symm]
    · subst hzo; by_cases ho : z ∈ X <;> simp [ho, ho0]
  rw [hX]; split_ifs
  · exact min_le_right _ _
  · exact min_le_left _ _

private theorem maxFlowRep_erGraphFin3_values (c : Fin3EdgeConfig) :
    maxFlowRep (erGraphFin3 c) 0 1 =
      (if c.e01 then 1 else 0) + (if c.e02 && c.e21 then 1 else 0) ∧
    maxFlowRep (erGraphFin3 c) 0 2 =
      (if c.e02 then 1 else 0) + (if c.e01 && c.e12 then 1 else 0) := by
  constructor
  · rw [maxFlowRep_eq_minRealCutBetween,
      minRealCutBetween_fin3_zero (erGraphFin3 c).weight (t := 1) (other := 2)
        (by decide) (by decide) (by decide)]
    rcases c with ⟨b01, b02, b10, b12, b20, b21⟩
    cases b01 <;> cases b02 <;> cases b21 <;>
      simp [cutWeight, Fin.sum_univ_three, erGraphFin3]
  · rw [maxFlowRep_eq_minRealCutBetween,
      minRealCutBetween_fin3_zero (erGraphFin3 c).weight (t := 2) (other := 1)
        (by decide) (by decide) (by decide)]
    rcases c with ⟨b01, b02, b10, b12, b20, b21⟩
    cases b01 <;> cases b02 <;> cases b12 <;>
      simp [cutWeight, Fin.sum_univ_three, erGraphFin3]

/-- Exact characterization of when node `1` can Sybil-overtake node `2` under unit-capacity
Max-Flow on `erGraphFin3 c`: iff edges `0→1`, `0→2`, `1→2` are present and `2→1` is absent. -/
theorem canSybilFlipSeeded_maxFlow_fin3_iff (c : Fin3EdgeConfig) :
    CanSybilFlipSeeded maxFlowRep (erGraphFin3 c) 0 1 2 ↔
      c.e01 = true ∧ c.e02 = true ∧ c.e12 = true ∧ c.e21 = false := by
  have ⟨hf1, hf2⟩ := maxFlowRep_erGraphFin3_values c
  constructor
  · rintro ⟨hlt, hsv, hw, S, u, hu, hge⟩
    dsimp only at hlt hge
    have hval := isValueSybilproof_maxFlowRep (erGraphFin3 c) 0 1 hsv S u hu
    dsimp only at hval
    have h02_le : (erGraphFin3 c).weight 0 2 ≤
        maxFlowRep S.graph (S.honest 0 hsv.symm) (S.honest 2 hw) := by
      simp only [maxFlowRep_eq_minRealCutBetween]
      refine (le_minRealCutBetween_iff _ (fun h => by
        have := congrArg S.collapse h
        simp at this) _).mpr fun X hs ht => ?_
      have hle := (single_le_sum (fun w _ => S.graph.weight_nonneg _ w)
        (mem_sdiff.mpr ⟨mem_univ _, ht⟩)).trans
        (single_le_sum (fun x _ => sum_nonneg fun w _ => S.graph.weight_nonneg x w) hs)
      simpa only [S.weight_honest_honest hsv.symm hw, cutWeight] using hle
    have h02_val : (erGraphFin3 c).weight 0 2 = if c.e02 then 1 else 0 := rfl
    rw [h02_val] at h02_le
    rw [hf1] at hlt hval
    rw [hf2] at hlt
    rcases c with ⟨b01, b02, b10, b12, b20, b21⟩
    cases b01 <;> cases b02 <;> cases b12 <;> cases b21 <;>
      simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
        add_zero, zero_add] at hlt hval h02_le
    all_goals first | exact ⟨rfl, rfl, rfl, rfl⟩ | linarith
  · rintro ⟨h01, h02, h12, h21⟩
    have hlt : maxFlowRep (erGraphFin3 c) 0 1 < maxFlowRep (erGraphFin3 c) 0 2 := by
      rw [hf1, hf2, h01, h02, h12, h21]; norm_num
    let G' : TrustGraph (Fin 4) :=
      { weight := fun i j =>
          match i, j with
          | 0, 1 => 1
          | 0, 2 => 1
          | 1, 0 => if c.e10 then 1 else 0
          | 2, 0 => if c.e20 then 1 else 0
          | 3, 2 => 1
          | _, _ => 0
        weight_nonneg := fun i j => by
          fin_cases i <;> fin_cases j <;> dsimp <;> split_ifs <;> norm_num
        weight_diag := fun i => by fin_cases i <;> rfl }
    let S : SybilStrategy (erGraphFin3 c) 1 :=
      { Vertex := Fin 4
        instFintype := inferInstance
        instDecidableEq := inferInstance
        graph := G'
        collapse := fun
          | 0 => 0
          | 1 => 1
          | 2 => 2
          | 3 => 1
        exists_collapse_eq := ⟨1, rfl⟩
        honestEmbed := fun w => if w.val = 0 then 0 else 2
        collapse_honestEmbed := by
          rintro ⟨w, hw⟩; fin_cases w
          · rfl
          · exact absurd rfl hw
          · rfl
        honestEmbed_collapse := fun x hx => by
          fin_cases x
          · rfl
          · exact absurd rfl hx
          · rfl
          · exact absurd rfl hx
        contract_eq := by
          ext i j
          by_cases hij : i = j
          · subst hij; rw [TrustGraph.weight_diag, (erGraphFin3 c).weight_diag]
          · rw [TrustGraph.contract_weight_of_ne _ _ hij]
            fin_cases i <;> fin_cases j <;>
              simp_all [sum_filter, Fin.sum_univ_four, G', erGraphFin3] }
    have h1' : 1 ≤ maxFlowRep G' 0 1 := by
      simpa [G'] using weight_le_maxFlowRep G' (s := 0) (t := 1) (by decide)
    have h2' : maxFlowRep G' 0 2 ≤ 1 := by
      simp only [maxFlowRep_eq_minRealCutBetween]
      exact (minRealCutBetween_le_cutWeight G'.weight (X := {0, 1}) (by decide)
        (by decide)).trans_eq (by simp [cutWeight, Fin.sum_univ_four, G'])
    exact ⟨hlt, by decide, by decide, S, 1, S.mem_sybils.mpr rfl, by
      change maxFlowRep G' 0 2 ≤ maxFlowRep G' 0 1; linarith⟩

/-- **Exercise 27.9 (Max-Flow)** ([FriedmanResnickSami2007, p. 697]): on Erdős–Rényi random
3-node directed trust graphs with edge probability `p`, the exact probability that node `1` can
Sybil-overtake node `2` under unit-capacity Max-Flow is `p ^ 3 * (1 - p)` (`1 / 16` at `p = 1/2`).
-/
theorem erManipProb_maxFlow_fin3 (p : ℝ) :
    ∑ c : Fin3EdgeConfig,
      (open scoped Classical in
        if CanSybilFlipSeeded maxFlowRep (erGraphFin3 c) 0 1 2 then erProbFin3 p c else 0) =
      p ^ 3 * (1 - p) := by
  have hcongr :
      (∑ c : Fin3EdgeConfig,
        (open scoped Classical in
          if CanSybilFlipSeeded maxFlowRep (erGraphFin3 c) 0 1 2 then erProbFin3 p c else 0)) =
      ∑ c : Fin3EdgeConfig,
        if c.e01 = true ∧ c.e02 = true ∧ c.e12 = true ∧ c.e21 = false
        then erProbFin3 p c else 0 :=
    sum_congr rfl fun c _ => by
      classical
      exact if_congr (canSybilFlipSeeded_maxFlow_fin3_iff c) rfl rfl
  rw [hcongr, ← fin3EdgeConfigEquiv.symm.sum_comp]
  simp only [Fintype.sum_prod_type, fin3EdgeConfigEquiv, Equiv.coe_fn_symm_mk, erProbFin3]
  simp only [Fintype.sum_bool, Bool.false_eq_true, Bool.true_eq_false, and_false, and_true,
    ↓reduceIte, add_zero]
  ring

/-! #### Exact integer Cramer solver for 3-node PageRank at `ε = 1 / 2` (Exercise 27.9) -/

private def fin3AdjBool (c : Fin3EdgeConfig) : Fin 3 → Fin 3 → Bool
  | 0, 1 => c.e01
  | 0, 2 => c.e02
  | 1, 0 => c.e10
  | 1, 2 => c.e12
  | 2, 0 => c.e20
  | 2, 1 => c.e21
  | _, _ => false

private def fin3OutDeg (c : Fin3EdgeConfig) (u : Fin 3) : ℕ :=
  (if fin3AdjBool c u 0 then 1 else 0) +
    (if fin3AdjBool c u 1 then 1 else 0) +
    (if fin3AdjBool c u 2 then 1 else 0)

/-- Scaled integer matrix `4 * (I - (1/2) * P^T)` for `erGraphFin3 c`. -/
private def fin3PRMat (c : Fin3EdgeConfig) (i j : Fin 3) : ℤ :=
  (if i = j then 4 else 0) -
    if fin3AdjBool c j i then
      if fin3OutDeg c j = 1 then 2 else if fin3OutDeg c j = 2 then 1 else 0
    else 0

private def det3Int (m : Fin 3 → Fin 3 → ℤ) : ℤ :=
  m 0 0 * (m 1 1 * m 2 2 - m 1 2 * m 2 1) -
  m 0 1 * (m 1 0 * m 2 2 - m 1 2 * m 2 0) +
  m 0 2 * (m 1 0 * m 2 1 - m 1 1 * m 2 0)

private def fin3PRDet (c : Fin3EdgeConfig) : ℤ :=
  det3Int (fin3PRMat c)

private def fin3PRNum (c : Fin3EdgeConfig) (k : Fin 3) : ℤ :=
  det3Int fun i j => if j = k then 2 else fin3PRMat c i j

private theorem fin3PR_det_pos_bool :
    ∀ b1 b2 b3 b4 b5 b6 : Bool, 0 < fin3PRDet ⟨b1, b2, b3, b4, b5, b6⟩ := by
  decide

private theorem fin3PR_det_pos (c : Fin3EdgeConfig) : 0 < fin3PRDet c := by
  rcases c with ⟨b1, b2, b3, b4, b5, b6⟩
  exact fin3PR_det_pos_bool b1 b2 b3 b4 b5 b6

private theorem fin3PR_cramer_eq_bool :
    ∀ (b1 b2 b3 b4 b5 b6 : Bool) (i : Fin 3),
      let c : Fin3EdgeConfig := ⟨b1, b2, b3, b4, b5, b6⟩
      fin3PRMat c i 0 * fin3PRNum c 0 + fin3PRMat c i 1 * fin3PRNum c 1 +
        fin3PRMat c i 2 * fin3PRNum c 2 = 2 * fin3PRDet c := by
  decide

private theorem fin3PR_cramer_eq (c : Fin3EdgeConfig) (i : Fin 3) :
    fin3PRMat c i 0 * fin3PRNum c 0 + fin3PRMat c i 1 * fin3PRNum c 1 +
      fin3PRMat c i 2 * fin3PRNum c 2 = 2 * fin3PRDet c := by
  rcases c with ⟨b1, b2, b3, b4, b5, b6⟩
  exact fin3PR_cramer_eq_bool b1 b2 b3 b4 b5 b6 i

private theorem fin3PRMat_cast (c : Fin3EdgeConfig) (i j : Fin 3) :
    (fin3PRMat c i j : ℝ) =
      (if i = j then 4 else 0) - 2 * (erGraphFin3 c).outNormalize.weight j i := by
  rcases c with ⟨b01, b02, b10, b12, b20, b21⟩
  fin_cases j
  · cases b01 <;> cases b02 <;> fin_cases i <;>
      simp [fin3PRMat, fin3AdjBool, fin3OutDeg, erGraphFin3, TrustGraph.outNormalize_weight,
        Fin.sum_univ_three] <;> norm_num
  · cases b10 <;> cases b12 <;> fin_cases i <;>
      simp [fin3PRMat, fin3AdjBool, fin3OutDeg, erGraphFin3, TrustGraph.outNormalize_weight,
        Fin.sum_univ_three] <;> norm_num
  · cases b20 <;> cases b21 <;> fin_cases i <;>
      simp [fin3PRMat, fin3AdjBool, fin3OutDeg, erGraphFin3, TrustGraph.outNormalize_weight,
        Fin.sum_univ_three] <;> norm_num

private theorem pageRankRep_erGraphFin3_eq_cramer (c : Fin3EdgeConfig) (v : Fin 3) :
    pageRankRep (1 / 2) (erGraphFin3 c) v = (fin3PRNum c v : ℝ) / (fin3PRDet c : ℝ) := by
  have hdet_pos : (0 : ℝ) < (fin3PRDet c : ℝ) := Int.cast_pos.mpr (fin3PR_det_pos c)
  have hF : ∀ i : Fin 3,
      (fin3PRNum c i : ℝ) / (fin3PRDet c : ℝ) =
        1 / 2 + (1 - 1 / 2) * ∑ j : Fin 3,
          ((fin3PRNum c j : ℝ) / (fin3PRDet c : ℝ)) * (erGraphFin3 c).outNormalize.weight j i := by
    intro i
    have hcr : (fin3PRMat c i 0 : ℝ) * (fin3PRNum c 0 : ℝ) +
        (fin3PRMat c i 1 : ℝ) * (fin3PRNum c 1 : ℝ) +
        (fin3PRMat c i 2 : ℝ) * (fin3PRNum c 2 : ℝ) = 2 * (fin3PRDet c : ℝ) := by
      exact_mod_cast fin3PR_cramer_eq c i
    rw [fin3PRMat_cast c i 0, fin3PRMat_cast c i 1, fin3PRMat_cast c i 2] at hcr
    rw [Fin.sum_univ_three]
    apply mul_left_cancel₀ hdet_pos.ne'
    have hl : (fin3PRDet c : ℝ) * ((fin3PRNum c i : ℝ) / (fin3PRDet c : ℝ)) =
        (fin3PRNum c i : ℝ) := mul_div_cancel₀ _ hdet_pos.ne'
    have hr : (fin3PRDet c : ℝ) *
        (1 / 2 + (1 - 1 / 2) *
          ((fin3PRNum c 0 : ℝ) / (fin3PRDet c : ℝ) * (erGraphFin3 c).outNormalize.weight 0 i +
           (fin3PRNum c 1 : ℝ) / (fin3PRDet c : ℝ) * (erGraphFin3 c).outNormalize.weight 1 i +
           (fin3PRNum c 2 : ℝ) / (fin3PRDet c : ℝ) * (erGraphFin3 c).outNormalize.weight 2 i)) =
        (1 / 2) * (fin3PRDet c : ℝ) + (1 / 2) *
          ((fin3PRNum c 0 : ℝ) * (erGraphFin3 c).outNormalize.weight 0 i +
           (fin3PRNum c 1 : ℝ) * (erGraphFin3 c).outNormalize.weight 1 i +
           (fin3PRNum c 2 : ℝ) * (erGraphFin3 c).outNormalize.weight 2 i) := by
      have hc (k : Fin 3) :
          (fin3PRDet c : ℝ) * ((fin3PRNum c k : ℝ) / (fin3PRDet c : ℝ)) = (fin3PRNum c k : ℝ) :=
        mul_div_cancel₀ _ hdet_pos.ne'
      calc (fin3PRDet c : ℝ) *
            (1 / 2 + (1 - 1 / 2) *
              ((fin3PRNum c 0 : ℝ) / (fin3PRDet c : ℝ) * (erGraphFin3 c).outNormalize.weight 0 i +
               (fin3PRNum c 1 : ℝ) / (fin3PRDet c : ℝ) * (erGraphFin3 c).outNormalize.weight 1 i +
               (fin3PRNum c 2 : ℝ) / (fin3PRDet c : ℝ) * (erGraphFin3 c).outNormalize.weight 2 i))
          = (1 / 2) * (fin3PRDet c : ℝ) + (1 / 2) *
              (((fin3PRDet c : ℝ) * ((fin3PRNum c 0 : ℝ) / (fin3PRDet c : ℝ))) *
                  (erGraphFin3 c).outNormalize.weight 0 i +
               ((fin3PRDet c : ℝ) * ((fin3PRNum c 1 : ℝ) / (fin3PRDet c : ℝ))) *
                  (erGraphFin3 c).outNormalize.weight 1 i +
               ((fin3PRDet c : ℝ) * ((fin3PRNum c 2 : ℝ) / (fin3PRDet c : ℝ))) *
                  (erGraphFin3 c).outNormalize.weight 2 i) := by ring
        _ = _ := by rw [hc 0, hc 1, hc 2]
    rw [hl, hr]
    fin_cases i
    · have hcr0 : (4 - 2 * (erGraphFin3 c).outNormalize.weight 0 0) * (fin3PRNum c 0 : ℝ) +
          (0 - 2 * (erGraphFin3 c).outNormalize.weight 1 0) * (fin3PRNum c 1 : ℝ) +
          (0 - 2 * (erGraphFin3 c).outNormalize.weight 2 0) * (fin3PRNum c 2 : ℝ) =
          2 * (fin3PRDet c : ℝ) := by simpa using hcr
      change (fin3PRNum c 0 : ℝ) =
        1 / 2 * (fin3PRDet c : ℝ) + 1 / 2 *
          ((fin3PRNum c 0 : ℝ) * (erGraphFin3 c).outNormalize.weight 0 0 +
           (fin3PRNum c 1 : ℝ) * (erGraphFin3 c).outNormalize.weight 1 0 +
           (fin3PRNum c 2 : ℝ) * (erGraphFin3 c).outNormalize.weight 2 0)
      linarith
    · have hcr1 : (0 - 2 * (erGraphFin3 c).outNormalize.weight 0 1) * (fin3PRNum c 0 : ℝ) +
          (4 - 2 * (erGraphFin3 c).outNormalize.weight 1 1) * (fin3PRNum c 1 : ℝ) +
          (0 - 2 * (erGraphFin3 c).outNormalize.weight 2 1) * (fin3PRNum c 2 : ℝ) =
          2 * (fin3PRDet c : ℝ) := by simpa using hcr
      change (fin3PRNum c 1 : ℝ) =
        1 / 2 * (fin3PRDet c : ℝ) + 1 / 2 *
          ((fin3PRNum c 0 : ℝ) * (erGraphFin3 c).outNormalize.weight 0 1 +
           (fin3PRNum c 1 : ℝ) * (erGraphFin3 c).outNormalize.weight 1 1 +
           (fin3PRNum c 2 : ℝ) * (erGraphFin3 c).outNormalize.weight 2 1)
      linarith
    · have hcr2 : (0 - 2 * (erGraphFin3 c).outNormalize.weight 0 2) * (fin3PRNum c 0 : ℝ) +
          (0 - 2 * (erGraphFin3 c).outNormalize.weight 1 2) * (fin3PRNum c 1 : ℝ) +
          (4 - 2 * (erGraphFin3 c).outNormalize.weight 2 2) * (fin3PRNum c 2 : ℝ) =
          2 * (fin3PRDet c : ℝ) := by simpa using hcr
      change (fin3PRNum c 2 : ℝ) =
        1 / 2 * (fin3PRDet c : ℝ) + 1 / 2 *
          ((fin3PRNum c 0 : ℝ) * (erGraphFin3 c).outNormalize.weight 0 2 +
           (fin3PRNum c 1 : ℝ) * (erGraphFin3 c).outNormalize.weight 1 2 +
           (fin3PRNum c 2 : ℝ) * (erGraphFin3 c).outNormalize.weight 2 2)
      linarith
  exact (congrFun (pageRankRep_unique (by norm_num) (by norm_num) (erGraphFin3 c) hF) v).symm

/-- **Exercise 27.9 (PageRank at `ε = 1 / 2`)** ([FriedmanResnickSami2007, p. 697]):
on Erdős–Rényi random 3-node directed trust graphs with edge probability `p`, the exact
probability that node `1` can Sybil-overtake node `2` under PageRank (`ε = 1 / 2`) is
`2*p*(1-p)^5 + 6*p^2*(1-p)^4 + 8*p^3*(1-p)^3 + 6*p^4*(1-p)^2 + 3*p^5*(1-p)` (`25 / 64` at
`p = 1 / 2`). -/
theorem erManipProb_pageRank_fin3 (p : ℝ) :
    ∑ c : Fin3EdgeConfig,
      (open scoped Classical in
        if CanSybilFlipGlobal (pageRankRep (1 / 2)) (erGraphFin3 c) 1 2
        then erProbFin3 p c else 0) =
      2 * p * (1 - p) ^ 5 + 6 * p ^ 2 * (1 - p) ^ 4 + 8 * p ^ 3 * (1 - p) ^ 3 +
        6 * p ^ 4 * (1 - p) ^ 2 + 3 * p ^ 5 * (1 - p) := by
  have hiff (c : Fin3EdgeConfig) :
      CanSybilFlipGlobal (pageRankRep (1 / 2)) (erGraphFin3 c) 1 2 ↔
        fin3PRNum c 1 < fin3PRNum c 2 := by
    rw [canSybilFlipGlobal_iff_lt_of_isSymmetric (isSymmetric_pageRankRep (1 / 2)),
      pageRankRep_erGraphFin3_eq_cramer c 1, pageRankRep_erGraphFin3_eq_cramer c 2]
    have hdet_pos : (0 : ℝ) < (fin3PRDet c : ℝ) := Int.cast_pos.mpr (fin3PR_det_pos c)
    rw [div_lt_div_iff_of_pos_right hdet_pos]
    exact Int.cast_lt
  have hcongr :
      (∑ c : Fin3EdgeConfig,
        (open scoped Classical in
          if CanSybilFlipGlobal (pageRankRep (1 / 2)) (erGraphFin3 c) 1 2
          then erProbFin3 p c else 0)) =
      ∑ k ∈ range 7,
        ((univ.filter fun c : Fin3EdgeConfig =>
          c.edgeCount = k ∧ fin3PRNum c 1 < fin3PRNum c 2).card : ℝ) *
          (p ^ k * (1 - p) ^ (6 - k)) := by
    have h1 :
        (∑ c : Fin3EdgeConfig,
          (open scoped Classical in
            if CanSybilFlipGlobal (pageRankRep (1 / 2)) (erGraphFin3 c) 1 2
            then erProbFin3 p c else 0)) =
        ∑ c ∈ univ.filter (fun c : Fin3EdgeConfig => fin3PRNum c 1 < fin3PRNum c 2),
          erProbFin3 p c := by
      rw [sum_filter]
      refine sum_congr rfl fun c _ => ?_
      classical
      exact if_congr (hiff c) rfl rfl
    rw [h1, ← sum_fiberwise_of_maps_to (t := range 7) (g := Fin3EdgeConfig.edgeCount) (fun c _ => by
      have : c.edgeCount ≤ 6 := by
        rcases c with ⟨b1, b2, b3, b4, b5, b6⟩
        cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> decide
      exact mem_range.mpr (by omega))]
    refine sum_congr rfl fun k _ => ?_
    have hflt :
        (univ.filter fun c : Fin3EdgeConfig => fin3PRNum c 1 < fin3PRNum c 2).filter
          (fun c => c.edgeCount = k) =
        univ.filter fun c : Fin3EdgeConfig => c.edgeCount = k ∧ fin3PRNum c 1 < fin3PRNum c 2 := by
      ext c; simp [and_comm]
    rw [hflt, sum_congr (g := fun _ => p ^ k * (1 - p) ^ (6 - k)) rfl fun c hc => by
        rw [erProbFin3_eq_pow, (mem_filter.mp hc).2.1],
      sum_const, nsmul_eq_mul]
  have huniv_eq : (univ : Finset Fin3EdgeConfig) =
      ⟨Fin3EdgeConfig.allList, Fin3EdgeConfig.nodup_allList⟩ :=
    Finset.ext fun c => iff_of_true (mem_univ c) (Fin3EdgeConfig.mem_allList c)
  have hcard_eq (k : ℕ) :
      (univ.filter fun c : Fin3EdgeConfig =>
        c.edgeCount = k ∧ fin3PRNum c 1 < fin3PRNum c 2).card =
      Fin3EdgeConfig.allList.countP
        (fun c => decide (c.edgeCount = k ∧ fin3PRNum c 1 < fin3PRNum c 2)) := by
    rw [huniv_eq, Finset.card_filter]
    change (Fin3EdgeConfig.allList.map fun c =>
        if c.edgeCount = k ∧ fin3PRNum c 1 < fin3PRNum c 2 then 1 else 0).sum = _
    rw [List.countP_eq_length_filter]
    induction Fin3EdgeConfig.allList with
    | nil => simp
    | cons a l ih =>
      by_cases h : a.edgeCount = k ∧ fin3PRNum a 1 < fin3PRNum a 2
      · simp [h, ih, Nat.add_comm]
      · simp [h, ih]
  have hcounts_list :
      Fin3EdgeConfig.allList.countP
        (fun c => decide (c.edgeCount = 0 ∧ fin3PRNum c 1 < fin3PRNum c 2)) = 0 ∧
      Fin3EdgeConfig.allList.countP
        (fun c => decide (c.edgeCount = 1 ∧ fin3PRNum c 1 < fin3PRNum c 2)) = 2 ∧
      Fin3EdgeConfig.allList.countP
        (fun c => decide (c.edgeCount = 2 ∧ fin3PRNum c 1 < fin3PRNum c 2)) = 6 ∧
      Fin3EdgeConfig.allList.countP
        (fun c => decide (c.edgeCount = 3 ∧ fin3PRNum c 1 < fin3PRNum c 2)) = 8 ∧
      Fin3EdgeConfig.allList.countP
        (fun c => decide (c.edgeCount = 4 ∧ fin3PRNum c 1 < fin3PRNum c 2)) = 6 ∧
      Fin3EdgeConfig.allList.countP
        (fun c => decide (c.edgeCount = 5 ∧ fin3PRNum c 1 < fin3PRNum c 2)) = 3 ∧
      Fin3EdgeConfig.allList.countP
        (fun c => decide (c.edgeCount = 6 ∧ fin3PRNum c 1 < fin3PRNum c 2)) = 0 := by
    decide
  rcases hcounts_list with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6⟩
  rw [hcongr]
  have hr7 : range 7 = {0, 1, 2, 3, 4, 5, 6} := by decide
  rw [hr7]
  simp only [sum_insert, mem_insert, mem_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true,
    sum_singleton, hcard_eq, hc0, hc1, hc2, hc3, hc4, hc5, hc6]
  norm_num
  ring

/-- **Exercise 27.9 comparison**: on random 3-node directed trust graphs with `0 < p < 1`,
Pathrank (`0`) strictly beats Max-Flow (`p^3 (1 - p)`), which strictly beats PageRank (`ε = 1/2`).
-/
theorem erManipProb_ordering_fin3 {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    (∑ c : Fin3EdgeConfig,
      (open scoped Classical in
        if CanSybilFlipSeeded (fun G => pathrankRep G) (erGraphFin3 c) 0 1 2
        then erProbFin3 p c else 0)) <
    (∑ c : Fin3EdgeConfig,
      (open scoped Classical in
        if CanSybilFlipSeeded maxFlowRep (erGraphFin3 c) 0 1 2
        then erProbFin3 p c else 0)) ∧
    (∑ c : Fin3EdgeConfig,
      (open scoped Classical in
        if CanSybilFlipSeeded maxFlowRep (erGraphFin3 c) 0 1 2
        then erProbFin3 p c else 0)) <
    (∑ c : Fin3EdgeConfig,
      (open scoped Classical in
        if CanSybilFlipGlobal (pageRankRep (1 / 2)) (erGraphFin3 c) 1 2
        then erProbFin3 p c else 0)) := by
  rw [erManipProb_pathrank_fin3, erManipProb_maxFlow_fin3, erManipProb_pageRank_fin3]
  have hq : 0 < 1 - p := sub_pos.mpr hp₁
  refine ⟨by positivity, ?_⟩
  have hdiff :
      (2 * p * (1 - p) ^ 5 + 6 * p ^ 2 * (1 - p) ^ 4 + 8 * p ^ 3 * (1 - p) ^ 3 +
        6 * p ^ 4 * (1 - p) ^ 2 + 3 * p ^ 5 * (1 - p)) - p ^ 3 * (1 - p) =
      p * (1 - p) * (2 * (1 - p) ^ 4 + 6 * p * (1 - p) ^ 3 + 7 * p ^ 2 * (1 - p) ^ 2 +
        4 * p ^ 3 * (1 - p) + 2 * p ^ 4) := by ring
  have hpos :
      0 < p * (1 - p) * (2 * (1 - p) ^ 4 + 6 * p * (1 - p) ^ 3 + 7 * p ^ 2 * (1 - p) ^ 2 +
        4 * p ^ 3 * (1 - p) + 2 * p ^ 4) := by positivity
  linarith

end Cslib.GameTheory.Reputation
