/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Probability/Combinatorics/BinomialRandomGraph/`)

public import CslibFrontier.Foundations.Probability.Combinatorics.BinomialRandomGraph.Connectivity
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Probability.SecondMoment
import CslibFrontier.Foundations.Probability.UnionBound
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog

/-!
# Isolated vertices of binomial random graphs and disconnection below the threshold

The binomial random graph `G(n, p)` (Mathlib's `SimpleGraph.binomialRandom`) has an isolated vertex
with probability tending to `1` when `n p - log n → -∞` and to `0` when `n p - log n → ∞`. This is
the sharp threshold for isolated vertices, in the `G(n, p)` form of
[Frieze and Karoński, Lemma 1.11][FriezeKaronski2016] (stated there for `G(n, m)`). A connected
graph on `n ≥ 2` vertices has no isolated vertex, so `G(n, p)` is disconnected with probability
tending to `1` when `n p - log n → -∞`. This is the `c_n → -∞` case of
[Frieze and Karoński, Theorem 4.1][FriezeKaronski2016] in `G(n, p)`. The `c_n → ∞` case is in
`CslibFrontier/Foundations/Probability/Combinatorics/BinomialRandomGraph/Connectivity.lean`.

Let `X` count the isolated vertices and `μ = n (1 - p) ^ (n - 1)`. A fixed vertex is isolated when
its `n - 1` possible edges are absent, and two distinct vertices are both isolated when the
`2 n - 3` possible edges at either are absent (both through
`SimpleGraph.binomialRandom_real_disjoint_edgeSet`). Hence `E[X] = μ` and
`E[X ^ 2] = μ + n (n - 1) (1 - p) ^ (2 n - 3)`. The union bound gives `P(X > 0) ≤ μ`. Chebyshev's
inequality (`ProbabilityTheory.measureReal_nonpos_le_variance_div_sq`, from
`Foundations.Probability.SecondMoment`) gives
`P(X = 0) ≤ Var[X] / μ ^ 2 ≤ 1 / μ + p / (1 - p)` for `n ≥ 1` and `p < 1`. Below the threshold,
`p ≤ log n / n` eventually, so `p / (1 - p) → 0`, and `log (1 - p) ≥ -p / (1 - p)` gives
`1 / μ ≤ exp (n p - log n + 2 (log n) ^ 2 / n) → 0`.

The source computes the second moment the same way and concludes through
`P(X > 0) ≥ (E X) ^ 2 / E[X ^ 2]`; Chebyshev's inequality gives the same conclusion here. The
Poisson limit `P(X = k) → e ^ (-λ) λ ^ k / k!` and `P(G(n, p) is connected) → e ^ (-e ^ (-c))`
at `n p - log n → c` are proved in `BinomialRandomGraph.ConnectivityThreshold`.

## Main results

* `Cslib.ForMathlib.SimpleGraph.binomialRandom_real_isIsolated`,
  `Cslib.ForMathlib.SimpleGraph.binomialRandom_real_isIsolated_and`: one vertex, respectively two
  distinct vertices, are isolated with probability `(1 - p) ^ (n - 1)`, respectively
  `(1 - p) ^ (2 n - 3)`.
* `Cslib.ForMathlib.SimpleGraph.integral_natCard_isIsolated`,
  `Cslib.ForMathlib.SimpleGraph.integral_natCard_isIsolated_sq`: the first two moments of the
  number of isolated vertices.
* `Cslib.ForMathlib.SimpleGraph.binomialRandom_real_exists_isIsolated_le`:
  `P(X > 0) ≤ n (1 - p) ^ (n - 1)`.
* `Cslib.ForMathlib.SimpleGraph.binomialRandom_real_forall_not_isIsolated_le`,
  `Cslib.ForMathlib.SimpleGraph.binomialRandom_real_connected_le`: `P(X = 0)` and `P(connected)`
  are at most `1 / μ + p / (1 - p)`.
* `Cslib.ForMathlib.SimpleGraph.tendsto_binomialRandom_real_exists_isIsolated_atTop`,
  `Cslib.ForMathlib.SimpleGraph.tendsto_binomialRandom_real_exists_isIsolated_atBot`: the sharp
  threshold for isolated vertices.
* `Cslib.ForMathlib.SimpleGraph.tendsto_binomialRandom_real_connected_atBot`: disconnection with
  high probability when `n p - log n → -∞`.

## References

* [A. Frieze, M. Karoński, *Introduction to Random Graphs*, Sections 1.2, 3.1 and
  4.1][FriezeKaronski2016]
-/

public section

open MeasureTheory ProbabilityTheory unitInterval Finset Filter SimpleGraph
open scoped Finset Topology

namespace Cslib.ForMathlib.SimpleGraph

variable {V : Type*}

/-- The `|V| - 1` possible edges at `v`. -/
theorem isIsolated_iff_disjoint_incident [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V) :
    G.IsIsolated v ↔ Disjoint (((Finset.univ.erase v).image (Sym2.mk v) : Finset (Sym2 V)) :
      Set (Sym2 V)) G.edgeSet := by
  simp only [SimpleGraph.IsIsolated, Set.disjoint_left, Finset.coe_image, Finset.coe_erase,
    Finset.coe_univ, Set.mem_image, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and]
  exact ⟨by rintro h _ ⟨w, -, rfl⟩ hw; exact h w hw,
    fun h w hw => h ⟨w, fun heq => G.irrefl (heq ▸ hw), rfl⟩ hw⟩

/-- The possible edges at `v` are not diagonal. -/
private theorem not_isDiag_of_mem_incident [Fintype V] [DecidableEq V] {v : V} {e : Sym2 V}
    (he : e ∈ (Finset.univ.erase v).image (Sym2.mk v)) : ¬e.IsDiag := by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 he
  simpa using (Finset.ne_of_mem_erase hw).symm

/-- There are `|V| - 1` possible edges at `v`. -/
private theorem card_incident [Fintype V] [DecidableEq V] (v : V) :
    #((Finset.univ.erase v).image (Sym2.mk v)) = Fintype.card V - 1 := by
  rw [Finset.card_image_of_injective _ (fun _ _ h => Sym2.congr_right.1 h),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

/-- A fixed vertex of `G(V, p)` is isolated with probability `(1 - p) ^ (|V| - 1)`. -/
theorem binomialRandom_real_isIsolated [Fintype V] (p : I) (v : V) :
    G(V, p).real {G | G.IsIsolated v} = (1 - p : ℝ) ^ (Fintype.card V - 1) := by
  classical
  simp_rw [isIsolated_iff_disjoint_incident]
  rw [binomialRandom_real_disjoint_edgeSet p _ fun _ => not_isDiag_of_mem_incident, card_incident]

/-- The possible edges at two distinct vertices share only the edge between them. -/
private theorem incidentPairs_inter [Fintype V] [DecidableEq V] {u v : V} (huv : u ≠ v) :
    (Finset.univ.erase u).image (Sym2.mk u) ∩ (Finset.univ.erase v).image (Sym2.mk v) =
      {s(u, v)} := by
  ext e
  simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
    Finset.mem_singleton]
  exact ⟨by rintro ⟨⟨w, -, rfl⟩, ⟨w', -, h⟩⟩
            rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨rfl, rfl⟩
            exacts [absurd h1 huv.symm, rfl],
    by rintro rfl; exact ⟨⟨v, huv.symm, rfl⟩, ⟨u, huv, Sym2.eq_swap⟩⟩⟩

/-- Two distinct fixed vertices of `G(V, p)` are both isolated with probability
`(1 - p) ^ (2 |V| - 3)`: the `2 (|V| - 2) + 1` possible edges at `u` or `v` are all absent. -/
theorem binomialRandom_real_isIsolated_and [Fintype V] (p : I) {u v : V} (huv : u ≠ v) :
    G(V, p).real {G | G.IsIsolated u ∧ G.IsIsolated v} =
      (1 - p : ℝ) ^ (2 * Fintype.card V - 3) := by
  classical
  let tu := (Finset.univ.erase u).image (Sym2.mk u)
  let tv := (Finset.univ.erase v).image (Sym2.mk v)
  have hset : {G : SimpleGraph V | G.IsIsolated u ∧ G.IsIsolated v} =
      {G | Disjoint ((tu ∪ tv : Finset (Sym2 V)) : Set (Sym2 V)) G.edgeSet} :=
    Set.ext fun G => by
      simp only [tu, tv, Set.mem_ofPred_eq, isIsolated_iff_disjoint_incident, Finset.coe_union,
        Set.disjoint_union_left]
  have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.2 ⟨u, v, huv⟩
  rw [hset, binomialRandom_real_disjoint_edgeSet p (tu ∪ tv) fun e he =>
    (Finset.mem_union.1 he).elim not_isDiag_of_mem_incident not_isDiag_of_mem_incident]
  have hc := Finset.card_union_add_card_inter tu tv
  rw [incidentPairs_inter huv, Finset.card_singleton, card_incident, card_incident] at hc
  congr 1
  omega

/-! ### Moments of the number of isolated vertices -/

/-- The number of isolated vertices is a sum of indicators. -/
private theorem natCard_isIsolated_eq_sum [Fintype V] (G : SimpleGraph V) :
    (Nat.card {v // G.IsIsolated v} : ℝ) =
      ∑ v, {G' : SimpleGraph V | G'.IsIsolated v}.indicator 1 G := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, natCast_card_filter]
  exact sum_congr rfl fun v _ => by by_cases h : G.IsIsolated v <;> simp [h]

/-- **First moment**: `G(V, p)` has `|V| (1 - p) ^ (|V| - 1)` isolated vertices on average. -/
theorem integral_natCard_isIsolated [Fintype V] (p : I) :
    ∫ G, (Nat.card {v // G.IsIsolated v} : ℝ) ∂G(V, p) =
      Fintype.card V * (1 - p : ℝ) ^ (Fintype.card V - 1) := by
  simp_rw [natCard_isIsolated_eq_sum]
  rw [integral_sum_indicator_one _ fun _ _ => MeasurableSet.of_discrete]
  simp [binomialRandom_real_isIsolated]

/-- **Second moment** of the number `X` of isolated vertices of `G(V, p)`:
`E[X ^ 2] = |V| (1 - p) ^ (|V| - 1) + |V| (|V| - 1) (1 - p) ^ (2 |V| - 3)`. -/
theorem integral_natCard_isIsolated_sq [Fintype V] (p : I) :
    ∫ G, (Nat.card {v // G.IsIsolated v} : ℝ) ^ 2 ∂G(V, p) =
      Fintype.card V * (1 - p : ℝ) ^ (Fintype.card V - 1) +
        Fintype.card V * (Fintype.card V - 1) * (1 - p : ℝ) ^ (2 * Fintype.card V - 3) := by
  classical
  have hmul (s t : Set (SimpleGraph V)) (G : SimpleGraph V) :
      s.indicator (1 : SimpleGraph V → ℝ) G * t.indicator 1 G = (s ∩ t).indicator 1 G := by
    rw [Set.inter_indicator_one, Pi.mul_apply]
  simp_rw [natCard_isIsolated_eq_sum, sq, sum_mul_sum, hmul]
  rw [integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => Integrable.of_finite]
  simp_rw [integral_sum_indicator_one _ fun _ _ => MeasurableSet.of_discrete]
  have hrow (u : V) : ∑ v, G(V, p).real ({G | G.IsIsolated u} ∩ {G | G.IsIsolated v}) =
      (1 - p : ℝ) ^ (Fintype.card V - 1) +
        (Fintype.card V - 1) * (1 - p : ℝ) ^ (2 * Fintype.card V - 3) := by
    rw [← add_sum_erase _ _ (mem_univ u), Set.inter_self, binomialRandom_real_isIsolated,
      sum_congr rfl fun v hv => by
        rw [← Set.ofPred_and, binomialRandom_real_isIsolated_and p (ne_of_mem_erase hv).symm],
      sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul,
      Nat.cast_sub (Fintype.card_pos_iff.2 ⟨u⟩), Nat.cast_one]
  simp_rw [hrow, sum_const, card_univ, nsmul_eq_mul]
  ring


/-! ### Explicit bounds -/

/-- **First moment method**: `G(V, p)` has an isolated vertex with probability at most
`|V| (1 - p) ^ (|V| - 1)`. -/
theorem binomialRandom_real_exists_isIsolated_le [Fintype V] (p : I) :
    G(V, p).real {G | ∃ v, G.IsIsolated v} ≤
      Fintype.card V * (1 - p : ℝ) ^ (Fintype.card V - 1) := by
  rw [Set.ofPred_exists]
  refine (measureReal_iUnion_fintype_le _).trans_eq ?_
  simp [binomialRandom_real_isIsolated]

/-- The algebra behind the second-moment bound: with `μ = n (1 - p) ^ (n - 1)`,
`(n (n - 1) (1 - p) ^ (2 n - 3) + μ - μ ^ 2) / μ ^ 2 ≤ 1 / μ + p / (1 - p)`. -/
private theorem variance_div_sq_le {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < 1) :
    (n * (n - 1) * (1 - p) ^ (2 * n - 3) + n * (1 - p) ^ (n - 1) - (n * (1 - p) ^ (n - 1)) ^ 2) /
      (n * (1 - p) ^ (n - 1)) ^ 2 ≤ 1 / (n * (1 - p) ^ (n - 1)) + p / (1 - p) := by
  have hq : 0 < 1 - p := by linarith
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases m with _ | m
  · norm_num
    positivity
  · rw [show 2 * (m + 1 + 1) - 3 = 2 * m + 1 by omega, show m + 1 + 1 - 1 = m + 1 by omega]
    push_cast
    have hN : (m + 1 + 1 : ℝ) ≠ 0 := by positivity
    have hq' : (1 - p) ≠ 0 := hq.ne'
    have hdiff : 1 / ((m + 1 + 1 : ℝ) * (1 - p) ^ (m + 1)) + p / (1 - p) -
        ((m + 1 + 1 : ℝ) * (m + 1 + 1 - 1) * (1 - p) ^ (2 * m + 1) +
          (m + 1 + 1) * (1 - p) ^ (m + 1) - ((m + 1 + 1) * (1 - p) ^ (m + 1)) ^ 2) /
          ((m + 1 + 1) * (1 - p) ^ (m + 1)) ^ 2 = 1 / ((m + 1 + 1 : ℝ) * (1 - p)) := by
      field_simp
      ring
    linarith [show (0 : ℝ) < 1 / ((m + 1 + 1 : ℝ) * (1 - p)) by positivity]

/-- **Second moment method**: if `|V| ≥ 1` and `p < 1`, then `G(V, p)` has no isolated vertex with
probability at most `1 / μ + p / (1 - p)`, where `μ = |V| (1 - p) ^ (|V| - 1)` is the expected
number of isolated vertices. -/
theorem binomialRandom_real_forall_not_isIsolated_le [Fintype V] [Nonempty V] (p : I)
    (hp : (p : ℝ) < 1) :
    G(V, p).real {G | ∀ v, ¬G.IsIsolated v} ≤
      1 / (Fintype.card V * (1 - p : ℝ) ^ (Fintype.card V - 1)) + p / (1 - p) := by
  set n := Fintype.card V
  let X : SimpleGraph V → ℝ := fun G => (Nat.card {v // G.IsIsolated v} : ℝ)
  have hq0 : (0 : ℝ) < 1 - p := by linarith
  have hE : ∫ G, X G ∂G(V, p) = n * (1 - p : ℝ) ^ (n - 1) := integral_natCard_isIsolated p
  have hμ0 : 0 < ∫ G, X G ∂G(V, p) := by
    rw [hE]
    have : (0 : ℝ) < n := Nat.cast_pos.2 Fintype.card_pos
    positivity
  have hsub : {G : SimpleGraph V | ∀ v, ¬G.IsIsolated v} ⊆ {G | X G ≤ 0} := fun G hG => by
    simp only [Set.mem_ofPred_eq, X, Nat.cast_nonpos]
    exact Nat.card_eq_zero.2 (Or.inl ⟨fun v => hG v.val v.property⟩)
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans <|
    (measureReal_nonpos_le_variance_div_sq MemLp.of_discrete hμ0).trans ?_
  rw [variance_eq_sub MemLp.of_discrete, hE]
  change (∫ G, X G ^ 2 ∂G(V, p) - _) / _ ≤ _
  rw [integral_natCard_isIsolated_sq p, add_comm ((Fintype.card V : ℝ) * _)]
  exact variance_div_sq_le Fintype.card_pos (unitInterval.nonneg p) hp

/-- A connected graph on at least two vertices has no isolated vertex. -/
theorem setOf_connected_subset [Nontrivial V] :
    {G : SimpleGraph V | G.Connected} ⊆ {G | ∀ v, ¬G.IsIsolated v} :=
  fun _ hG v => (Connected.preconnected hG).not_isIsolated v

/-- If `|V| ≥ 2` and `p < 1`, then `G(V, p)` is connected with probability at most
`1 / μ + p / (1 - p)`, where `μ = |V| (1 - p) ^ (|V| - 1)`. -/
theorem binomialRandom_real_connected_le [Fintype V] [Nontrivial V] (p : I) (hp : (p : ℝ) < 1) :
    G(V, p).real {G | G.Connected} ≤
      1 / (Fintype.card V * (1 - p : ℝ) ^ (Fintype.card V - 1)) + p / (1 - p) :=
  (measureReal_mono setOf_connected_subset (measure_ne_top _ _)).trans
    (binomialRandom_real_forall_not_isIsolated_le p hp)

/-! ### Asymptotics -/

/-- The numerical inequality behind the lower half: if `n ≥ 1`, `0 ≤ p ≤ 1 / 2` and
`n p ≤ log n`, then `1 / (n (1 - p) ^ (n - 1)) ≤ exp (n p - log n + 2 (log n) ^ 2 / n)`. -/
private theorem one_div_mul_one_sub_pow_le {n : ℕ} (hn : 0 < n) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ 1 / 2) (hL : n * p ≤ Real.log n) :
    1 / (n * (1 - p) ^ (n - 1)) ≤ Real.exp (n * p - Real.log n + 2 * (Real.log n ^ 2 / n)) := by
  have hq : 0 < 1 - p := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : -(p / (1 - p)) ≤ Real.log (1 - p) := by
    have := Real.one_sub_inv_le_log_of_pos hq
    rwa [show 1 - (1 - p)⁻¹ = -(p / (1 - p)) by
      field_simp
      ring] at this
  have h2 : p / (1 - p) ≤ p + 2 * p ^ 2 := (div_le_iff₀ hq).2 (by nlinarith [sq_nonneg p])
  have h3 : n * p ^ 2 ≤ Real.log n ^ 2 / n :=
    (le_div_iff₀ hn0).2 (by nlinarith [mul_self_le_mul_self (mul_nonneg hn0.le hp0) hL])
  have hsub : ((n - 1 : ℕ) : ℝ) * (p / (1 - p)) ≤ n * p + 2 * (Real.log n ^ 2 / n) := by
    cast_nlinarith [Nat.sub_le n 1, mul_le_mul_of_nonneg_left h2 hn0.le, div_nonneg hp0 hq.le]
  have hn1_nn : (0 : ℝ) ≤ (n - 1 : ℕ) := Nat.cast_nonneg _
  real_log [hlog]

/-- **Isolated vertices above the threshold**, the `G(n, p)` form of
[Frieze and Karoński, Lemma 1.11][FriezeKaronski2016]: if `n p(n) - log n → ∞`, then `G(n, p(n))`
has an isolated vertex with probability tending to `0`. -/
theorem tendsto_binomialRandom_real_exists_isIsolated_atTop {p : ℕ → I}
    (hp : Tendsto (fun n : ℕ => n * (p n : ℝ) - Real.log n) atTop atTop) :
    Tendsto (fun n : ℕ => G(Fin n, p n).real {G | ∃ v, G.IsIsolated v}) atTop (𝓝 0) := by
  have hy :=
    Cslib.ForMathlib.Real.tendsto_mul_exp_neg_mul_of_exp
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hp)
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_)
    (by simpa only [mul_zero] using hy.const_mul (Real.exp 1))
  refine (binomialRandom_real_exists_isIsolated_le (p n)).trans ?_
  rw [Fintype.card_fin]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h1 : (1 - p n : ℝ) ^ (n - 1) ≤ Real.exp 1 * Real.exp (-(n * p n)) := by
    rw [← Real.exp_add, show (1 : ℝ) + -(n * p n) = -((n : ℝ) * p n - 1) by ring]
    exact Real.one_sub_pow_le_exp (unitInterval.le_one (p n))
      (by rw [Nat.cast_sub hn, Nat.cast_one]; nlinarith [unitInterval.le_one (p n)])
  exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)).trans_eq (by ring)

/-- **No isolated vertex is unlikely below the threshold**: if `n p(n) - log n → -∞`, then
`G(n, p(n))` has no isolated vertex with probability tending to `0`. -/
theorem tendsto_binomialRandom_real_forall_not_isIsolated {p : ℕ → I}
    (hp : Tendsto (fun n : ℕ => n * (p n : ℝ) - Real.log n) atTop atBot) :
    Tendsto (fun n : ℕ => G(Fin n, p n).real {G | ∀ v, ¬G.IsIsolated v}) atTop (𝓝 0) := by
  have hle : ∀ᶠ n : ℕ in atTop, (n : ℝ) * p n ≤ Real.log n :=
    (hp.eventually (eventually_le_atBot 0)).mono fun _ hn => by linarith
  have hp0 : Tendsto (fun n => (p n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => unitInterval.nonneg (p n)) ?_
      (by simpa only [pow_one] using Cslib.ForMathlib.Real.tendsto_log_pow_div_natCast 1)
    filter_upwards [hle, eventually_gt_atTop 0] with n hn hn0
    exact (le_div_iff₀ (by positivity)).2 (by linarith)
  have hhalf : ∀ᶠ n in atTop, (p n : ℝ) ≤ 1 / 2 :=
    hp0.eventually (eventually_le_nhds (by norm_num))
  have hratio : Tendsto (fun n => (p n : ℝ) / (1 - p n)) atTop (𝓝 0) := by
    simpa only [sub_zero, div_one, Pi.div_def] using
      hp0.div (tendsto_const_nhds (x := (1 : ℝ)).sub hp0) (by norm_num)
  have hinv : Tendsto (fun n : ℕ => 1 / (n * (1 - p n : ℝ) ^ (n - 1))) atTop (𝓝 0) :=
    squeeze_zero'
      (hhalf.mono fun n hn => by
        have : (0 : ℝ) < 1 - p n := by linarith
        positivity)
      (by filter_upwards [hle, hhalf, eventually_gt_atTop 0] with n hn hn' hn0
          exact one_div_mul_one_sub_pow_le hn0 (unitInterval.nonneg (p n)) hn' hn)
      (Real.tendsto_exp_atBot.comp
        (by
          simpa only [mul_zero] using
            hp.atBot_add ((Cslib.ForMathlib.Real.tendsto_log_pow_div_natCast 2).const_mul 2)))
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    (by simpa only [add_zero] using hinv.add hratio)
  filter_upwards [hhalf, eventually_gt_atTop 0] with n hn hn0
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  simpa only [Fintype.card_fin] using
    binomialRandom_real_forall_not_isIsolated_le (V := Fin n) (p n) (by linarith)

/-- **Isolated vertices below the threshold**, the `G(n, p)` form of
[Frieze and Karoński, Lemma 1.11][FriezeKaronski2016]: if `n p(n) - log n → -∞`, then
`G(n, p(n))` has an isolated vertex with probability tending to `1`. -/
theorem tendsto_binomialRandom_real_exists_isIsolated_atBot {p : ℕ → I}
    (hp : Tendsto (fun n : ℕ => n * (p n : ℝ) - Real.log n) atTop atBot) :
    Tendsto (fun n : ℕ => G(Fin n, p n).real {G | ∃ v, G.IsIsolated v}) atTop (𝓝 1) :=
  Cslib.ForMathlib.ProbabilityTheory.tendsto_probReal_one_of_compl_zero
    (fun _ _ => by simp) (fun _ => .of_discrete)
    (tendsto_binomialRandom_real_forall_not_isIsolated hp)

/-- **Disconnection below the threshold**, the `G(n, p)` form of the case `c_n → -∞` of
[Frieze and Karoński, Theorem 4.1][FriezeKaronski2016]: if `n p(n) - log n → -∞`, then
`G(n, p(n))` is connected with probability tending to `0`. -/
theorem tendsto_binomialRandom_real_connected_atBot {p : ℕ → I}
    (hp : Tendsto (fun n : ℕ => n * (p n : ℝ) - Real.log n) atTop atBot) :
    Tendsto (fun n : ℕ => G(Fin n, p n).real {G | G.Connected}) atTop (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    ((eventually_ge_atTop 2).mono fun n hn =>
      have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
      measureReal_mono setOf_connected_subset (measure_ne_top _ _))
    (tendsto_binomialRandom_real_forall_not_isIsolated hp)

end Cslib.ForMathlib.SimpleGraph
