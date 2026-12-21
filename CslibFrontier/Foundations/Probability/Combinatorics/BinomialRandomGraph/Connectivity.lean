/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Probability/Combinatorics/BinomialRandomGraph/`)

public import CslibFrontier.Foundations.MeasureTheory.Constructions.SimpleGraph
public import CslibFrontier.Foundations.Probability.Combinatorics.BinomialRandomGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.Connected
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import CslibFrontier.Foundations.Probability.UnionBound
import CslibFrontier.Tactic.RealLog
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Connectivity of binomial random graphs above the threshold

The binomial random graph `G(n, p)` (Mathlib's `SimpleGraph.binomialRandom`) is connected with
probability tending to `1` once `n p - log n → ∞`: this is the upper half of the Erdős–Rényi
connectivity threshold `p = log n / n`, in the `G(n, p)` form proved in the proof of
[Frieze and Karoński, Theorem 4.1][FriezeKaronski2016] and cited in their Section 4.2.

The proof is a union bound over vertex cuts. A graph on `n ≥ 1` vertices that is not connected
has a vertex set `S` with `1 ≤ |S| ≤ n / 2` and no edge between `S` and its complement
(`SimpleGraph.exists_forall_not_adj_of_not_connected`, in
`CslibFrontier/Foundations/Combinatorics/SimpleGraph/Connectivity/Connected.lean`). In `G(V, p)`
none of the edges in a fixed set `t` of non-diagonal edges is present with probability
`(1 - p) ^ |t|` (`SimpleGraph.binomialRandom_real_disjoint_edgeSet`), so a fixed cut is empty
with probability `(1 - p) ^ (|S| (n - |S|))`
(`Cslib.ForMathlib.SimpleGraph.binomialRandom_real_forall_not_adj`), and

`P(G(n, p) is not connected) ≤ ∑_{k = 1}^{⌊n / 2⌋} C(n, k) (1 - p) ^ (k (n - k))`

(`Cslib.ForMathlib.SimpleGraph.binomialRandom_real_not_connected_le_sum`). Bounding the terms by
`C(n, k) ≤ n ^ k / k!`, `k ^ k / k! ≤ e ^ k` and `1 - p ≤ exp (-p)` turns this into an explicit
bound: if `n ≥ 1` and `n exp (-(n p)) ≤ 1 / 64`, then `G(n, p)` is disconnected with probability
at most `35 n exp (-(n p))` (`Cslib.ForMathlib.SimpleGraph.binomialRandom_real_not_connected_le`).
For small `p` the quantity `n exp (-(n p))` is close to `n (1 - p) ^ (n - 1)`, the expected number
of isolated vertices. The asymptotic forms are
`Cslib.ForMathlib.SimpleGraph.tendsto_binomialRandom_real_not_connected` and
`Cslib.ForMathlib.SimpleGraph.tendsto_binomialRandom_real_connected`.

The source proof bounds the number of components of each order through their spanning trees;
the cut-based union bound used here is a standard simplification, and the constants `1 / 64` and
`35` are ours. The lower half (`n p - log n → -∞`) is in
`CslibFrontier/Foundations/Probability/Combinatorics/BinomialRandomGraph/IsolatedVertices.lean`,
and the threshold limit `e ^ (-e ^ (-c))` at `p = (log n + c) / n` is in the sibling module
`BinomialRandomGraph.ConnectivityThreshold`.

Measurability comes from `CslibFrontier/Foundations/MeasureTheory/Constructions/SimpleGraph.lean`:
for finite `V` the measurable space on `SimpleGraph V` is discrete, so every event about a random
graph on finitely many vertices is measurable.

## Main results

* `Cslib.ForMathlib.SimpleGraph.binomialRandom_real_forall_not_adj`: a fixed vertex cut is empty
  with probability `(1 - p) ^ (|S| (|V| - |S|))`.
* `Cslib.ForMathlib.SimpleGraph.binomialRandom_real_not_connected_le_sum`: the union bound over
  cuts.
* `Cslib.ForMathlib.SimpleGraph.binomialRandom_real_not_connected_le`: the explicit bound
  `35 n exp (-(n p))`.
* `Cslib.ForMathlib.SimpleGraph.tendsto_binomialRandom_real_not_connected`,
  `Cslib.ForMathlib.SimpleGraph.tendsto_binomialRandom_real_connected`: connectivity with high
  probability when `n p - log n → ∞`.

## References

* [A. Frieze, M. Karoński, *Introduction to Random Graphs*, Section 4.1][FriezeKaronski2016]
-/

public section

open MeasureTheory ProbabilityTheory unitInterval Finset Filter SimpleGraph
open scoped Finset Topology

namespace Cslib.ForMathlib.SimpleGraph

variable {V : Type*}

/-- `G(V, p)` has no edge between a vertex set `S` and its complement with probability
`(1 - p) ^ (|S| (|V| - |S|))`. -/
theorem binomialRandom_real_forall_not_adj [Fintype V] (p : I) (S : Finset V) :
    G(V, p).real {G | ∀ u ∈ S, ∀ v ∉ S, ¬G.Adj u v} =
      (1 - p : ℝ) ^ (#S * (Fintype.card V - #S)) := by
  classical
  have hset : {G : SimpleGraph V | ∀ u ∈ S, ∀ v ∉ S, ¬G.Adj u v} =
      {G | Disjoint (bipartitePairs S Sᶜ : Set (Sym2 V)) G.edgeSet} :=
    Set.ext fun G => by
      simp only [Set.mem_ofPred_eq, disjoint_bipartitePairs_edgeSet_iff, mem_compl]
  rw [hset, binomialRandom_real_disjoint_edgeSet p _
    (fun _ => not_isDiag_of_mem_bipartitePairs disjoint_compl_right),
    card_bipartitePairs disjoint_compl_right, Finset.card_compl]

/-- **Union bound over cuts**: `G(V, p)` on `n ≥ 1` vertices is disconnected with probability at
most `∑_{k = 1}^{⌊n / 2⌋} C(n, k) (1 - p) ^ (k (n - k))`. -/
theorem binomialRandom_real_not_connected_le_sum [Fintype V] [Nonempty V] (p : I) :
    G(V, p).real {G | ¬G.Connected} ≤
      ∑ k ∈ Icc 1 (Fintype.card V / 2),
        ((Fintype.card V).choose k : ℝ) * (1 - p : ℝ) ^ (k * (Fintype.card V - k)) := by
  classical
  set n := Fintype.card V
  have hsub : {G : SimpleGraph V | ¬G.Connected} ⊆
      ⋃ k ∈ Icc 1 (n / 2), ⋃ S ∈ powersetCard k (univ : Finset V),
        {G | ∀ u ∈ S, ∀ v ∉ S, ¬G.Adj u v} := fun G hG => by
    obtain ⟨S, hS1, hS2, hS⟩ := exists_forall_not_adj_of_not_connected hG
    exact Set.mem_biUnion (mem_Icc.2 ⟨hS1, by omega⟩)
      (Set.mem_biUnion (mem_powersetCard.2 ⟨subset_univ S, rfl⟩) hS)
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans <|
    (measureReal_biUnion_finset_le _ _).trans <| sum_le_sum fun k _ => ?_
  refine (measureReal_le_card_mul G(V, p) (powersetCard k univ)
    (fun S => {G | ∀ u ∈ S, ∀ v ∉ S, ¬G.Adj u v})
    (fun _ hG => by simpa only [Set.mem_iUnion, exists_prop] using hG)
    (fun S hS => by rw [binomialRandom_real_forall_not_adj, (mem_powersetCard.1 hS).2])).trans_eq ?_
  rw [card_powersetCard, card_univ]

/-! ### Explicit bound -/

/-- The `k`-th term of the union bound is at most `(n e exp (-(p (n - k))) / k) ^ k`. -/
private theorem choose_mul_pow_le {n k : ℕ} (hkn : k ≤ n) (p : I) :
    (n.choose k : ℝ) * (1 - p : ℝ) ^ (k * (n - k)) ≤
      ((n : ℝ) * Real.exp 1 * Real.exp (-(p * ((n : ℝ) - k))) / k) ^ k := by
  have hq : (1 - p : ℝ) ^ (n - k) ≤ Real.exp (-(p * ((n : ℝ) - k))) :=
    Real.one_sub_pow_le_exp (unitInterval.le_one p) (by rw [Nat.cast_sub hkn, mul_comm])
  have hp0 : (0 : ℝ) ≤ 1 - p := sub_nonneg.2 (unitInterval.le_one p)
  rw [mul_comm k (n - k), pow_mul]
  exact ((mul_le_mul (Nat.choose_le_exp_mul_div_pow n k)
    (pow_le_pow_left₀ (by positivity) hq k) (by positivity) (by positivity))).trans_eq
    (by rw [← mul_pow, div_mul_eq_mul_div, mul_comm (Real.exp 1)])

/-- The numerical inequality behind the explicit bound: for `1 ≤ K`, `2 K ≤ N` and
`log N ≤ N p`, `N e ^ 2 exp (-(p (N - 2 K))) ≤ 16 K ^ 2`. -/
private theorem mul_exp_two_mul_exp_le {N K p : ℝ} (hK : 1 ≤ K) (hNK : 2 * K ≤ N)
    (hL : Real.log N ≤ N * p) :
    N * Real.exp 2 * Real.exp (-(p * (N - 2 * K))) ≤ 16 * K ^ 2 := by
  have hK0 : 0 < K := by linarith
  have hN0 : 0 < N := by linarith
  have hE0 : 0 < Real.exp 1 := Real.exp_pos 1
  have h1 : Real.log (N / (K * Real.exp 1)) ≤ N / (K * Real.exp 1) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hN0.ne' (by positivity), Real.log_mul hK0.ne' hE0.ne', Real.log_exp] at h1
  have h2 : K * Real.exp 1 * (Real.log N - Real.log K) ≤ N := by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ K * Real.exp 1)
    have heq : K * Real.exp 1 * (N / (K * Real.exp 1) - 1) = N - K * Real.exp 1 := by field_simp
    linarith
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  have hconst : 2 + 2 * Real.exp 1 ≤ 4 * Real.log 2 * Real.exp 1 := by
    nlinarith [Real.exp_one_gt_d9, Real.log_two_gt_d9]
  have hlog_ineq : Real.log N + 2 - p * (N - 2 * K) ≤ 4 * Real.log 2 + 2 * Real.log K := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ N - K) (mul_nonneg hE0.le hlogK),
      mul_le_mul_of_nonneg_right hL (by linarith : 0 ≤ N - 2 * K),
      mul_le_mul_of_nonneg_left hconst hN0.le, mul_pos hN0 hE0]
  real_log [hlog_ineq]

/-- **Connectivity above the threshold, explicit form**: if `n ≥ 1` and
`n exp (-(n p)) ≤ 1 / 64`, then `G(n, p)` is disconnected with probability at most
`35 n exp (-(n p))`. -/
theorem binomialRandom_real_not_connected_le {n : ℕ} (hn : 0 < n) (p : I)
    (hy : n * Real.exp (-(n * p)) ≤ 1 / 64) :
    G(Fin n, p).real {G | ¬G.Connected} ≤ 35 * (n * Real.exp (-(n * p))) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set y : ℝ := n * Real.exp (-(n * p)) with hydef
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hy0 : 0 ≤ y := by positivity
  have hL : Real.log n ≤ n * p := by
    have : (n : ℝ) * Real.exp (-(n * p)) ≤ 1 := hy.trans (by norm_num)
    real_log [this]
  refine (binomialRandom_real_not_connected_le_sum p).trans ?_
  rw [Fintype.card_fin]
  set m := n / 2
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · rw [hm0, Icc_eq_empty (by norm_num), sum_empty]; positivity
  have hrest : (Icc 1 m).erase 1 = Icc 2 m := by ext k; simp only [mem_erase, mem_Icc]; omega
  rw [← add_sum_erase _ _ (mem_Icc.2 ⟨le_rfl, hm0⟩), hrest]
  have hone : (n.choose 1 : ℝ) * (1 - p : ℝ) ^ (1 * (n - 1)) ≤ Real.exp 1 * y := by
    rw [Nat.choose_one_right, one_mul]
    have hq := Real.one_sub_pow_le_exp (unitInterval.le_one p)
      (by rw [Nat.cast_sub hn, Nat.cast_one, mul_comm] : (p : ℝ) * ((n : ℝ) - 1) ≤ _)
    have hp1 : (p : ℝ) ≤ 1 := unitInterval.le_one p
    exact (mul_le_mul_of_nonneg_left hq hn0.le).trans (by rw [hydef]; real_log)
  let r : ℕ → ℝ := fun k => (n : ℝ) * Real.exp 1 * Real.exp (-(p * ((n : ℝ) - k))) / k
  have hgeom : ∀ k ∈ Icc 2 m, (n.choose k : ℝ) * (1 - p : ℝ) ^ (k * (n - k)) ≤
      64 * y * (1 / 2) ^ k := fun k hk => by
    rw [mem_Icc] at hk
    have hK : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have hNK : 2 * (k : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * k ≤ n)
    have key := mul_exp_two_mul_exp_le hK hNK hL
    have hr2 : r k ^ 2 ≤ 16 * y := by
      dsimp only [r]
      rw [hydef]
      real_log [key]
    have hhalf : r k ≤ 1 / 2 := by nlinarith [show 0 ≤ r k by dsimp only [r]; positivity]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    refine (choose_mul_pow_le (by omega) p).trans ?_
    calc r (j + 2) ^ (j + 2) = r (j + 2) ^ 2 * r (j + 2) ^ j := by ring
      _ ≤ 16 * y * (1 / 2) ^ j := by gcongr
      _ = 64 * y * (1 / 2) ^ (j + 2) := by ring
  have hsum : ∑ k ∈ Icc 2 m, 64 * y * (1 / 2 : ℝ) ^ k ≤ 32 * y := by
    rw [← mul_sum, ← Finset.Ico_add_one_right_eq_Icc]
    nlinarith [geom_sum_Ico_le_of_lt_one (x := (1 / 2 : ℝ)) (m := 2) (n := m + 1)
      (by norm_num) (by norm_num)]
  nlinarith [Real.exp_one_lt_d9, sum_le_sum hgeom]

/-- **Connectivity above the threshold**, the `G(n, p)` form from the proof of
[Frieze and Karoński, Theorem 4.1][FriezeKaronski2016]: if `n p(n) - log n → ∞`, then
`G(n, p(n))` is disconnected with probability tending to `0`. -/
theorem tendsto_binomialRandom_real_not_connected {p : ℕ → I}
    (hp : Tendsto (fun n : ℕ => n * (p n : ℝ) - Real.log n) atTop atTop) :
    Tendsto (fun n : ℕ => G(Fin n, p n).real {G | ¬G.Connected}) atTop (𝓝 0) := by
  have hy :=
    Cslib.ForMathlib.Real.tendsto_mul_exp_neg_mul_of_exp
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hp)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    (by simpa only [mul_zero] using hy.const_mul 35)
  filter_upwards [hy.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 64)),
    eventually_gt_atTop 0] with n hn hn0
  exact binomialRandom_real_not_connected_le hn0 (p n) hn

/-- **Connectivity above the threshold**, the `G(n, p)` form from the proof of
[Frieze and Karoński, Theorem 4.1][FriezeKaronski2016]: if `n p(n) - log n → ∞`, then
`G(n, p(n))` is connected with probability tending to `1`. -/
theorem tendsto_binomialRandom_real_connected {p : ℕ → I}
    (hp : Tendsto (fun n : ℕ => n * (p n : ℝ) - Real.log n) atTop atTop) :
    Tendsto (fun n : ℕ => G(Fin n, p n).real {G | G.Connected}) atTop (𝓝 1) :=
  Cslib.ForMathlib.ProbabilityTheory.tendsto_probReal_one_of_compl_zero
    (fun _ _ => not_not.symm) (fun _ => .of_discrete)
    (tendsto_binomialRandom_real_not_connected hp)

end Cslib.ForMathlib.SimpleGraph
