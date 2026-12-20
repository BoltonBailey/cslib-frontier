/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Congestion.Affine
public import CslibFrontier.GameTheory.Congestion.Weighted
public import CslibFrontier.GameTheory.Strategic.Nash
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Tactic.SumRing
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The price of anarchy of weighted affine congestion games

For weighted atomic congestion games (`Cslib.GameTheory.WeightedCongestionGame`) with nonnegative
weights and nonnegative affine latencies `latency e x = a e * x + b e`, Awerbuch, Azar, and
Epstein [AwerbuchAzarEpstein2005] proved that the price of anarchy of pure and mixed Nash
equilibria is `(3 + √5) / 2 = φ² ≈ 2.618`, strictly larger than the unweighted bound `5 / 2` of
`CslibFrontier.GameTheory.Congestion.Affine` (see also [Roughgarden2007Routing], §18.2.2 Example
18.6 and Figure 18.3, pp. 466–467; §18.4.2 Theorem 18.23 and Lemmas 18.24–18.25, pp. 476–477; and
Exercise 18.2, pp. 484–485).

We organize the theory around smoothness (`Cslib.GameTheory.CostGame.IsSmooth`):

1. **Equilibrium condition and inequality (Lemmas 18.24–18.25):**
   `sum_cost_update_le_socialCost_add` proves
   `∑ i, cost i (update s i (s' i)) ≤ socialCost s' + ∑ e, a e * load s e * load s' e`,
   yielding `socialCost_le_add_sum_mul_load_of_isPureNash` at any pure Nash equilibrium `s`.
2. **`((5 + √5) / 4, (√5 - 1) / 4)`-smoothness and `(3 + √5) / 2` Price of Anarchy
   (Theorem 18.23):** combining Lemma 18.25 with `x² + x y ≤ (5 + √5) / 4 * x² + (√5 - 1) / 4 * y²`
   (`sq_add_mul_le_golden_smooth`) establishes `isSmooth_of_hasAffineLatencies`, giving
   `(3 + √5) / 2` upper bounds simultaneously for pure Nash equilibria
   (`socialCost_le_of_isPureNash`), coarse correlated equilibria (`expected_socialCost_le`), and
   mixed Nash equilibria (`expected_socialCost_le_of_isMixedNash`).
3. **Network and player-count tightness witnesses (Example 18.6 & Exercise 18.2(a, b)):**
   - `aaeTriangleGame wHeavy wLight`: four-player routing on a three-vertex bidirected triangle
     with four latency-`x` edges and two latency-`0` edges. At `(1, 1)` it realizes Example 18.6
     (`10 = 5 / 2 * 4`); at `((1 + √5) / 2, 1)` it attains `(3 + √5) / 2` on the same network
     (Exercise 18.2(a)).
   - `exists_three_player_socialCost_eq_golden_mul`: a three-player weighted game with weights
     `(1, φ, φ)` attaining `(3 + √5) / 2` (Exercise 18.2(b)).
4. **Exact two-player affine Price of Anarchy (Exercise 18.2(c)):**
   - Unweighted two-player affine congestion games (`Fintype.card ι ≤ 2`) are `(2, 0)`-smooth
     (`CongestionGame.isSmooth_two_zero_of_card_le_two`), giving `PoA = 2` for pure, mixed, and
     coarse correlated equilibria, attained by
     `CongestionGame.exists_two_player_socialCost_eq_two_mul`.
   - Weighted two-player affine congestion games on `Fin 2` with `0 ≤ w₀ ≤ w₁` (`0 < w₁`) have
     exact pure Nash ratio
     `twoPlayerRatio w₀ w₁ = (w₀ + w₁) (w₀² + w₀ w₁ + w₁²) / (w₀³ + w₀² w₁ + w₁³)`
     (`socialCost_le_twoPlayerRatio_mul_of_isPureNash` and
     `exists_two_player_socialCost_eq_twoPlayerRatio_mul`), strictly exceeding `2` at `(4, 5)`
     while staying bounded by `21 / 10 < 5 / 2` across all weights.

## Main definitions

* `Cslib.GameTheory.WeightedCongestionGame.aaeTriangleGame`: the four-player bidirected-triangle
  network of Awerbuch–Azar–Epstein parameterized by heavy and light demand weights.
* `Cslib.GameTheory.WeightedCongestionGame.twoPlayerRatio`: exact worst-case pure-Nash ratio
  `(w₀ + w₁) (w₀² + w₀ w₁ + w₁²) / (w₀³ + w₀² w₁ + w₁³)` for two weighted players `0 ≤ w₀ ≤ w₁`.
* `Cslib.GameTheory.WeightedCongestionGame.twoPlayerTightGame`: three-resource two-player affine
  congestion game attaining `twoPlayerRatio w₀ w₁`.

## Main results

* `WeightedCongestionGame.sq_add_mul_le_golden_smooth`:
  `x² + x y ≤ (5 + √5) / 4 * x² + (√5 - 1) / 4 * y²` for all `x, y : ℝ`.
* `WeightedCongestionGame.unitCost_le_of_isPureNash`: equilibrium condition (Lemma 18.24).
* `WeightedCongestionGame.socialCost_le_add_sum_mul_load_of_isPureNash`: equilibrium inequality
  `socialCost s ≤ socialCost s' + ∑ e, a e * load s e * load s' e` (Lemma 18.25).
* `WeightedCongestionGame.isSmooth_of_hasAffineLatencies`: weighted affine congestion games with
  nonnegative weights are `((5 + √5) / 4, (√5 - 1) / 4)`-smooth.
* `WeightedCongestionGame.socialCost_le_of_isPureNash`,
  `WeightedCongestionGame.expected_socialCost_le`,
  `WeightedCongestionGame.expected_socialCost_le_of_isMixedNash`: pure, coarse correlated, and
  mixed price of anarchy at most `(3 + √5) / 2` (Theorem 18.23).
* `WeightedCongestionGame.aaeTriangleGame_unweighted_five_halves`: unweighted `10 = 5 / 2 * 4`
  pure Nash equilibria on the bidirected triangle (Example 18.6).
* `WeightedCongestionGame.aaeTriangleGame_weighted_golden`: weighted `(3 + √5) / 2` tightness on
  the bidirected triangle (Exercise 18.2(a)).
* `WeightedCongestionGame.exists_three_player_socialCost_eq_golden_mul`: three-player weighted
  tightness of `(3 + √5) / 2` (Exercise 18.2(b)).
* `CongestionGame.isSmooth_two_zero_of_card_le_two`,
  `CongestionGame.socialCost_le_two_mul_of_card_le_two`,
  `CongestionGame.expected_socialCost_le_two_mul_of_card_le_two`,
  `CongestionGame.exists_two_player_socialCost_eq_two_mul`: exact unweighted two-player `PoA = 2`
  (Exercise 18.2(c)).
* `WeightedCongestionGame.socialCost_le_twoPlayerRatio_mul_of_isPureNash`,
  `WeightedCongestionGame.exists_two_player_socialCost_eq_twoPlayerRatio_mul`,
  `WeightedCongestionGame.twoPlayerRatio_le_twenty_one_tenths`: exact two-player weighted pure
  `PoA` and `< 5 / 2` global bound.

## References

* [AwerbuchAzarEpstein2005]
* [ChristodoulouKoutsoupias2005]
* [NisanRoughgardenTardosVazirani2007]
* [Roughgarden2007Routing]
* [Roughgarden2015]
-/

public section

namespace Cslib.GameTheory

namespace WeightedCongestionGame

/-! ### Golden-ratio smoothness algebra -/

/-- Real smoothness inequality underlying Awerbuch–Azar–Epstein's `(3 + √5) / 2` bound:
`x² + x y ≤ (5 + √5) / 4 * x² + (√5 - 1) / 4 * y²` for all real numbers `x` and `y`, with equality
when `y = (1 + √5) / 2 * x`. -/
theorem sq_add_mul_le_golden_smooth (x y : ℝ) :
    x ^ 2 + x * y ≤ (5 + Real.sqrt 5) / 4 * x ^ 2 + (Real.sqrt 5 - 1) / 4 * y ^ 2 := by
  have h1 : (1 : ℝ) < Real.sqrt 5 := by
    linarith [show 1 < (1 + Real.sqrt 5) / 2 from Real.one_lt_goldenRatio]
  have hsq : 0 ≤ (Real.sqrt 5 - 1) / 4 * ((Real.sqrt 5 + 1) / 2 * x - y) ^ 2 := by positivity
  have hid : (Real.sqrt 5 - 1) / 4 * ((Real.sqrt 5 + 1) / 2 * x - y) ^ 2 =
      (1 + Real.sqrt 5) / 4 * x ^ 2 - x * y + (Real.sqrt 5 - 1) / 4 * y ^ 2 := by
    grind [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  linarith

private lemma golden_smooth_ratio :
    ((5 + Real.sqrt 5) / 4) / (1 - (Real.sqrt 5 - 1) / 4) = (3 + Real.sqrt 5) / 2 := by
  rw [div_eq_iff (by linarith [show (1 + Real.sqrt 5) / 2 < 2 from Real.goldenRatio_lt_two])]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

/-! ### Equilibrium inequalities, smoothness, and `(3 + √5) / 2` Price of Anarchy -/

section SmoothAndPoA

variable {ι : Type*} {S : ι → Type*} {E : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq E]
  (W : WeightedCongestionGame ι S E)

/-- **Deviation bound for weighted affine latencies**: when player `i` with `0 ≤ weight i`
deviates from `s` to `a'`, its per-unit latency on `a'` is at most
`∑ e ∈ resources i a', (a e * (load s e + weight i) + b e)`. -/
theorem unitCost_update_le {a b : E → ℝ} (ha : ∀ e, 0 ≤ a e)
    (hl : ∀ e x, W.latency e x = a e * x + b e) {s : ∀ j, S j} {i : ι}
    (hi : 0 ≤ W.weight i) (a' : S i) :
    W.unitCost i (Function.update s i a') ≤
      ∑ e ∈ W.resources i a', (a e * (W.load s e + W.weight i) + b e) := by
  simp only [unitCost, Function.update_self]
  exact Finset.sum_le_sum fun e _ => by
    rw [hl]
    nlinarith [ha e, W.load_update_le (s := s) hi a' e]

/-- **Equilibrium condition for weighted affine congestion games** ([Roughgarden2007Routing],
§18.4.2, Lemma 18.24, Eq. (18.8), p. 476): at any pure Nash equilibrium `s` with `0 < weight i`,
`∑ e ∈ resources i (s i), (a e * load s e + b e) ≤
  ∑ e ∈ resources i a', (a e * (load s e + weight i) + b e)`. -/
theorem unitCost_le_of_isPureNash {a b : E → ℝ} (ha : ∀ e, 0 ≤ a e)
    (hl : ∀ e x, W.latency e x = a e * x + b e) {s : ∀ j, S j}
    (hs : W.toCostGame.IsPureNash s) {i : ι} (hi : 0 < W.weight i) (a' : S i) :
    ∑ e ∈ W.resources i (s i), (a e * W.load s e + b e) ≤
      ∑ e ∈ W.resources i a', (a e * (W.load s e + W.weight i) + b e) := by
  have hcost := (mul_le_mul_iff_right₀ hi).mp (hs i a')
  simpa only [unitCost, hl] using hcost.trans (W.unitCost_update_le ha hl hi.le a')

omit [DecidableEq ι] in
private lemma sum_mul_sum_resources_of_subset {U : Finset E} (t : ∀ i, S i)
    (ht : ∀ i, W.resources i (t i) ⊆ U) (w : ι → ℝ) (f : E → ℝ) :
    ∑ i, w i * ∑ e ∈ W.resources i (t i), f e =
      ∑ e ∈ U, (∑ i with e ∈ W.resources i (t i), w i) * f e := by
  simp only [Finset.sum_mul, Finset.sum_filter, ite_mul, zero_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (ht i)]

private theorem sum_cost_update_le_finset {U : Finset E} {a b : E → ℝ} (ha : ∀ e, 0 ≤ a e)
    (hl : ∀ e x, W.latency e x = a e * x + b e) (hw : ∀ i, 0 ≤ W.weight i)
    {s s' : ∀ i, S i} (hU : ∀ i, W.resources i (s' i) ⊆ U) :
    ∑ i, W.toCostGame.cost i (Function.update s i (s' i)) ≤
      ∑ e ∈ U, (W.load s' e * W.latency e (W.load s' e) + a e * W.load s e * W.load s' e) := by
  calc ∑ i, W.toCostGame.cost i (Function.update s i (s' i))
      ≤ ∑ i, (W.weight i * ∑ e ∈ W.resources i (s' i), (a e * W.load s e + b e) +
          W.weight i ^ 2 * ∑ e ∈ W.resources i (s' i), a e) :=
        Finset.sum_le_sum fun i _ =>
          (mul_le_mul_of_nonneg_left (W.unitCost_update_le ha hl (hw i) (s' i)) (hw i)).trans_eq
            (by sum_ring)
    _ = ∑ e ∈ U, (W.load s' e * (a e * W.load s e + b e) +
          (∑ i with e ∈ W.resources i (s' i), W.weight i ^ 2) * a e) := by
        rw [Finset.sum_add_distrib, W.sum_mul_sum_resources_of_subset s' hU W.weight,
          W.sum_mul_sum_resources_of_subset s' hU (fun i => W.weight i ^ 2),
          ← Finset.sum_add_distrib]
        rfl
    _ ≤ ∑ e ∈ U, (W.load s' e * W.latency e (W.load s' e) + a e * W.load s e * W.load s' e) :=
        Finset.sum_le_sum fun e _ => by
          have hsq : ∑ i with e ∈ W.resources i (s' i), W.weight i ^ 2 ≤ W.load s' e ^ 2 :=
            Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => hw i
          rw [hl]
          nlinarith [mul_le_mul_of_nonneg_left hsq (ha e)]

/-- **Deviation-sum inequality** underlying Lemma 18.25: for arbitrary profiles `s` and `s'`,
`∑ i, cost i (update s i (s' i)) ≤ socialCost s' + ∑ e, a e * load s e * load s' e`. -/
theorem sum_cost_update_le_socialCost_add [Fintype E] {a b : E → ℝ} (ha : ∀ e, 0 ≤ a e)
    (hl : ∀ e x, W.latency e x = a e * x + b e) (hw : ∀ i, 0 ≤ W.weight i)
    (s s' : ∀ i, S i) :
    ∑ i, W.toCostGame.cost i (Function.update s i (s' i)) ≤
      W.toCostGame.socialCost s' + ∑ e, a e * W.load s e * W.load s' e :=
  (W.sum_cost_update_le_finset ha hl hw fun _ => Finset.subset_univ _).trans_eq
    (by rw [Finset.sum_add_distrib, W.socialCost_toCostGame])

/-- **Equilibrium inequality for weighted affine congestion games** ([Roughgarden2007Routing],
§18.4.2, Lemma 18.25, Eq. (18.9), pp. 476–477): at any pure Nash equilibrium `s`,
`socialCost s ≤ socialCost s' + ∑ e, a e * load s e * load s' e`. -/
theorem socialCost_le_add_sum_mul_load_of_isPureNash [Fintype E] {a b : E → ℝ}
    (ha : ∀ e, 0 ≤ a e) (hl : ∀ e x, W.latency e x = a e * x + b e) (hw : ∀ i, 0 ≤ W.weight i)
    {s : ∀ i, S i} (hs : W.toCostGame.IsPureNash s) (s' : ∀ i, S i) :
    W.toCostGame.socialCost s ≤
      W.toCostGame.socialCost s' + ∑ e, a e * W.load s e * W.load s' e :=
  (Finset.sum_le_sum fun i _ => hs i (s' i)).trans
    (W.sum_cost_update_le_socialCost_add ha hl hw s s')

/-- Weighted atomic congestion games with nonnegative weights and nonnegative affine latencies are
**`((5 + √5) / 4, (√5 - 1) / 4)`-smooth**. -/
theorem isSmooth_of_hasAffineLatencies (h : W.HasAffineLatencies) (hw : ∀ i, 0 ≤ W.weight i) :
    W.toCostGame.IsSmooth ((5 + Real.sqrt 5) / 4) ((Real.sqrt 5 - 1) / 4) := by
  obtain ⟨a, b, ha, hb, hl⟩ := h
  have h1 : (1 : ℝ) < Real.sqrt 5 := by
    linarith [show 1 < (1 + Real.sqrt 5) / 2 from Real.one_lt_goldenRatio]
  intro s s'
  let U := Finset.univ.biUnion fun i => W.resources i (s i) ∪ W.resources i (s' i)
  have hsU (i) : W.resources i (s i) ⊆ U := fun _ h =>
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_union_left _ h⟩
  have hs'U (i) : W.resources i (s' i) ⊆ U := fun _ h =>
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_union_right _ h⟩
  calc ∑ i, W.toCostGame.cost i (Function.update s i (s' i))
      ≤ ∑ e ∈ U, (W.load s' e * W.latency e (W.load s' e) + a e * W.load s e * W.load s' e) :=
        W.sum_cost_update_le_finset ha hl hw hs'U
    _ ≤ ∑ e ∈ U, ((5 + Real.sqrt 5) / 4 * (W.load s' e * W.latency e (W.load s' e)) +
          (Real.sqrt 5 - 1) / 4 * (W.load s e * W.latency e (W.load s e))) :=
        Finset.sum_le_sum fun e _ => by
          rw [hl, hl]
          nlinarith [mul_le_mul_of_nonneg_left
            (sq_add_mul_le_golden_smooth (W.load s' e) (W.load s e)) (ha e),
            mul_nonneg (hb e) (W.load_nonneg hw s' e), mul_nonneg (hb e) (W.load_nonneg hw s e)]
    _ = (5 + Real.sqrt 5) / 4 * W.toCostGame.socialCost s' +
          (Real.sqrt 5 - 1) / 4 * W.toCostGame.socialCost s := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        simpa only [CostGame.socialCost, toCostGame_cost, unitCost, load] using congrArg₂ (· + ·)
          (congrArg _ (W.sum_mul_sum_resources_of_subset s' hs'U W.weight _).symm)
          (congrArg _ (W.sum_mul_sum_resources_of_subset s hsU W.weight _).symm)

/-- **Awerbuch–Azar–Epstein theorem: pure Price of Anarchy at most `(3 + √5) / 2`**
([AwerbuchAzarEpstein2005]; [Roughgarden2007Routing], §18.4.2, Theorem 18.23, pp. 476–477). -/
theorem socialCost_le_of_isPureNash (h : W.HasAffineLatencies) (hw : ∀ i, 0 ≤ W.weight i)
    {s : ∀ i, S i} (hs : W.toCostGame.IsPureNash s) (s' : ∀ i, S i) :
    W.toCostGame.socialCost s ≤ (3 + Real.sqrt 5) / 2 * W.toCostGame.socialCost s' := by
  simpa only [golden_smooth_ratio] using
    (W.isSmooth_of_hasAffineLatencies h hw).socialCost_le_of_isPureNash
      (by linarith [show (1 + Real.sqrt 5) / 2 < 2 from Real.goldenRatio_lt_two]) hs s'

/-- **Robust Price of Anarchy at most `(3 + √5) / 2` for coarse correlated equilibria**
([AwerbuchAzarEpstein2005]; [Roughgarden2015], Theorem 3.2). -/
theorem expected_socialCost_le (h : W.HasAffineLatencies) (hw : ∀ i, 0 ≤ W.weight i)
    {σ : Convexity.StdSimplex ℝ (∀ i, S i)} (hσ : W.toCostGame.IsCoarseCorrelatedEquilibrium σ)
    (s' : ∀ i, S i) :
    σ.weights.sum (fun s w => w * W.toCostGame.socialCost s) ≤
      (3 + Real.sqrt 5) / 2 * W.toCostGame.socialCost s' := by
  simpa only [golden_smooth_ratio] using
    (W.isSmooth_of_hasAffineLatencies h hw).expected_socialCost_le
      (by linarith [show (1 + Real.sqrt 5) / 2 < 2 from Real.goldenRatio_lt_two]) hσ s'

/-- **Mixed Nash Price of Anarchy at most `(3 + √5) / 2`** ([AwerbuchAzarEpstein2005]). -/
theorem expected_socialCost_le_of_isMixedNash [∀ i, Fintype (S i)] (h : W.HasAffineLatencies)
    (hw : ∀ i, 0 ≤ W.weight i) {p : ∀ i, S i → ℝ} (hp : W.toCostGame.IsMixedNash p)
    (s' : ∀ i, S i) :
    ∑ s, productWeight p s * W.toCostGame.socialCost s ≤
      (3 + Real.sqrt 5) / 2 * W.toCostGame.socialCost s' := by
  rw [← productDist_sum (fun i => (hp.1 i).nonneg) (fun i => (hp.1 i).sum_eq_one)]
  exact W.expected_socialCost_le h hw hp.isCoarseCorrelatedEquilibrium s'

end SmoothAndPoA

/-! ### Tightness witnesses: AAE bidirected triangle and 3-player weighted game -/

section TightnessWitnesses

/-- Simple paths of the four players on Awerbuch–Azar–Epstein's three-vertex bidirected triangle
`{u, v, w}` ([Roughgarden2007Routing], §18.2.2, Example 18.6 and Figure 18.3, pp. 466–467, and
Exercise 18.2(a), p. 484). The six directed arcs are
`0 : u → w`, `1 : v → w`, `2 : u → v`, `3 : v → u` (each of latency `x`) and
`4 : w → v`, `5 : w → u` (each of latency `0`). Strategy `true` is the direct `1`-hop edge and
strategy `false` is the unique `2`-hop simple path. -/
@[expose] def aaeTrianglePaths : Fin 4 → Bool → Finset (Fin 6)
  | 0, true => {0}
  | 0, false => {2, 1}
  | 1, true => {1}
  | 1, false => {3, 0}
  | 2, true => {2}
  | 2, false => {0, 4}
  | 3, true => {3}
  | 3, false => {1, 5}

/-- The **Awerbuch–Azar–Epstein four-player bidirected-triangle network**, with heavy demand
`wHeavy` for players `0, 1` (`u → w`, `v → w`) and light demand `wLight` for players `2, 3`
(`u → v`, `v → u`). -/
@[expose] def aaeTriangleGame (wHeavy wLight : ℝ) :
    WeightedCongestionGame (Fin 4) (fun _ => Bool) (Fin 6) where
  resources := aaeTrianglePaths
  weight i := if i.val < 2 then wHeavy else wLight
  latency e x := if e.val < 4 then x else 0

theorem hasAffineLatencies_aaeTriangleGame (wHeavy wLight : ℝ) :
    (aaeTriangleGame wHeavy wLight).HasAffineLatencies :=
  ⟨fun e => if e.val < 4 then 1 else 0, fun _ => 0,
    fun e => by by_cases h : e.val < 4 <;> simp [h], fun _ => le_rfl,
    fun e x => by by_cases h : e.val < 4 <;> simp [aaeTriangleGame, h]⟩

private lemma aaeTriangleLoad_eq (wH wL : ℝ) (s : Fin 4 → Bool) (e : Fin 6) :
    (aaeTriangleGame wH wL).load s e =
      (if e ∈ aaeTrianglePaths 0 (s 0) then wH else 0) +
      (if e ∈ aaeTrianglePaths 1 (s 1) then wH else 0) +
      (if e ∈ aaeTrianglePaths 2 (s 2) then wL else 0) +
      (if e ∈ aaeTrianglePaths 3 (s 3) then wL else 0) := by
  rw [load, Finset.sum_filter, Fin.sum_univ_four]
  norm_num [aaeTriangleGame, Fin.isValue]

/-- **Unweighted bidirected-triangle `5 / 2` witness** ([Roughgarden2007Routing], §18.2.2,
Example 18.6, pp. 466–467): at unit weights `(1, 1)`, both the `1`-hop profile (social cost `4`)
and the `2`-hop profile (social cost `10`) are pure Nash equilibria, achieving `10 = 5 / 2 * 4`. -/
theorem aaeTriangleGame_unweighted_five_halves :
    (aaeTriangleGame 1 1).toCostGame.IsPureNash (fun _ => true) ∧
      (aaeTriangleGame 1 1).toCostGame.IsPureNash (fun _ => false) ∧
      (aaeTriangleGame 1 1).toCostGame.socialCost (fun _ => true) = 4 ∧
      (aaeTriangleGame 1 1).toCostGame.socialCost (fun _ => false) = 10 := by
  have hnash (b : Bool) : (aaeTriangleGame 1 1).toCostGame.IsPureNash (fun _ => b) := fun i a => by
    cases b <;> fin_cases i <;> cases a <;>
      simp only [toCostGame_cost, unitCost, aaeTriangleLoad_eq] <;>
      norm_num [aaeTriangleGame, aaeTrianglePaths, Function.update, Fin.isValue]
  refine ⟨hnash true, hnash false, ?_, ?_⟩ <;>
    simp only [CostGame.socialCost, Fin.sum_univ_four, toCostGame_cost, unitCost,
      aaeTriangleLoad_eq] <;>
    norm_num [aaeTriangleGame, aaeTrianglePaths, Fin.isValue]

/-- **Weighted bidirected-triangle `(3 + √5) / 2` tightness** ([AwerbuchAzarEpstein2005];
[Roughgarden2007Routing], Exercise 18.2(a), p. 484): with heavy weight `φ = (1 + √5) / 2` and light
weight `1`, the `2`-hop profile is a pure Nash equilibrium whose social cost equals `(3 + √5) / 2`
times the `1`-hop social cost. -/
theorem aaeTriangleGame_weighted_golden :
    let φ := (1 + Real.sqrt 5) / 2
    (aaeTriangleGame φ 1).toCostGame.IsPureNash (fun _ => false) ∧
      0 < (aaeTriangleGame φ 1).toCostGame.socialCost (fun _ => true) ∧
      (aaeTriangleGame φ 1).toCostGame.socialCost (fun _ => false) =
        (3 + Real.sqrt 5) / 2 * (aaeTriangleGame φ 1).toCostGame.socialCost (fun _ => true) := by
  intro φ
  have hsc (b : Bool) : (aaeTriangleGame φ 1).toCostGame.socialCost (fun _ => b) =
      if b then 2 * φ ^ 2 + 2 else 4 * φ ^ 2 + 4 * φ + 2 := by
    cases b <;>
      simp only [CostGame.socialCost, Fin.sum_univ_four, toCostGame_cost, unitCost,
        aaeTriangleLoad_eq] <;>
      norm_num [aaeTriangleGame, aaeTrianglePaths, Fin.isValue] <;> ring
  refine ⟨fun i a => ?_, by simp only [hsc, ↓reduceIte]; positivity,
    by simp only [hsc, ↓reduceIte]; grind [Real.goldenRatio_sq]⟩
  fin_cases i <;> cases a <;> simp only [toCostGame_cost, unitCost, aaeTriangleLoad_eq] <;>
    norm_num [aaeTriangleGame, aaeTrianglePaths, Function.update, Fin.isValue] <;>
    nlinarith [Real.goldenRatio_pos, Real.goldenRatio_sq]

/-- Resource sets of a **three-player** weighted game attaining `(3 + √5) / 2`
([Roughgarden2007Routing], Exercise 18.2(b), p. 484). -/
private def threePlayerGoldenPaths : Fin 3 → Bool → Finset (Fin 4)
  | 0, true => {0, 1}
  | 0, false => {2, 3}
  | 1, true => {2}
  | 1, false => {0, 3}
  | 2, true => {3}
  | 2, false => {1, 2}

/-- **Three-player weighted tightness of `(3 + √5) / 2`** ([Roughgarden2007Routing],
Exercise 18.2(b), p. 484): there is a three-player weighted congestion game with strictly positive
weights `(1, φ, φ)` and identity latencies `latency e x = x` admitting a pure Nash equilibrium `s`
and a profile `s'` with `0 < socialCost s'` and
`socialCost s = (3 + √5) / 2 * socialCost s'`. -/
theorem exists_three_player_socialCost_eq_golden_mul :
    ∃ (W : WeightedCongestionGame (Fin 3) (fun _ => Bool) (Fin 4)) (s s' : Fin 3 → Bool),
      W.HasAffineLatencies ∧ (∀ i, 0 < W.weight i) ∧ W.toCostGame.IsPureNash s ∧
        0 < W.toCostGame.socialCost s' ∧
        W.toCostGame.socialCost s = (3 + Real.sqrt 5) / 2 * W.toCostGame.socialCost s' := by
  let φ := Real.goldenRatio
  let W : WeightedCongestionGame (Fin 3) (fun _ => Bool) (Fin 4) :=
    ⟨threePlayerGoldenPaths, fun i => if i = 0 then 1 else φ, fun _ x => x⟩
  have hload (t : Fin 3 → Bool) (e : Fin 4) :
      W.load t e = (if e ∈ threePlayerGoldenPaths 0 (t 0) then 1 else 0) +
        (if e ∈ threePlayerGoldenPaths 1 (t 1) then φ else 0) +
        (if e ∈ threePlayerGoldenPaths 2 (t 2) then φ else 0) := by
    rw [load, Finset.sum_filter, Fin.sum_univ_three]
    norm_num [W, Fin.isValue]
  have hsc (b : Bool) : W.toCostGame.socialCost (fun _ => b) =
      if b then 2 + 2 * φ ^ 2 else 4 * φ ^ 2 + 4 * φ + 2 := by
    cases b <;>
      simp only [CostGame.socialCost, Fin.sum_univ_three, toCostGame_cost, unitCost, hload] <;>
      norm_num [W, threePlayerGoldenPaths, Fin.isValue] <;> ring
  refine ⟨W, fun _ => false, fun _ => true,
    ⟨fun _ => 1, fun _ => 0, fun _ => zero_le_one, fun _ => le_rfl, fun _ x => by simp [W]⟩,
    fun i => by
      fin_cases i <;> dsimp [W, φ] <;> first | exact zero_lt_one | exact Real.goldenRatio_pos,
    fun i a => ?_, by simp only [hsc, ↓reduceIte]; positivity,
    by simp only [hsc, ↓reduceIte]; grind [Real.goldenRatio_sq]⟩
  fin_cases i <;> cases a <;> simp only [toCostGame_cost, unitCost, hload] <;>
    norm_num [W, threePlayerGoldenPaths, Function.update, Fin.isValue] <;>
    nlinarith [Real.goldenRatio_pos, Real.goldenRatio_sq]

end TightnessWitnesses

/-! ### Exact two-player weighted affine Price of Anarchy -/

section TwoPlayersWeighted

/-- Exact worst-case pure-Nash social-cost ratio for two players with demand weights
`0 ≤ w₀ ≤ w₁` (`0 < w₁`). -/
@[expose] noncomputable def twoPlayerRatio (w₀ w₁ : ℝ) : ℝ :=
  (w₀ + w₁) * (w₀ ^ 2 + w₀ * w₁ + w₁ ^ 2) / (w₀ ^ 3 + w₀ ^ 2 * w₁ + w₁ ^ 3)

@[simp]
theorem twoPlayerRatio_self {w : ℝ} (hw : w ≠ 0) : twoPlayerRatio w w = 2 := by
  have hden : w ^ 3 + w ^ 2 * w + w ^ 3 = 3 * w ^ 3 := by ring
  rw [twoPlayerRatio, hden, div_eq_iff (mul_ne_zero three_ne_zero (pow_ne_zero 3 hw))]; ring

/-- Across all nonnegative weight pairs `(w₀, w₁)` with `0 < w₁`, `twoPlayerRatio w₀ w₁` is at most
`21 / 10` (strictly below `5 / 2` and `(3 + √5) / 2`). -/
theorem twoPlayerRatio_le_twenty_one_tenths {w₀ w₁ : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 < w₁) :
    twoPlayerRatio w₀ w₁ ≤ 21 / 10 := by
  unfold twoPlayerRatio
  rw [div_le_iff₀ (by positivity), ← sub_nonneg]
  have hid : 21 / 10 * (w₀ ^ 3 + w₀ ^ 2 * w₁ + w₁ ^ 3) -
      (w₀ + w₁) * (w₀ ^ 2 + w₀ * w₁ + w₁ ^ 2) =
      11 / 160 * w₁ * (4 * w₁ - 5 * w₀) ^ 2 +
        3 / 4 * w₀ * (w₁ - 259 / 240 * w₀) ^ 2 + 17399 / 76800 * w₀ ^ 3 := by ring
  rw [hid]; positivity

/-- **Exact two-player weighted affine Price of Anarchy upper bound**: for any two-player weighted
congestion game on `Fin 2` with `0 ≤ weight 0 ≤ weight 1` and `0 < weight 1`, every pure Nash
equilibrium `s` satisfies
`socialCost s ≤ twoPlayerRatio (weight 0) (weight 1) * socialCost s'`. -/
theorem socialCost_le_twoPlayerRatio_mul_of_isPureNash {S : Fin 2 → Type*} {E : Type*}
    [DecidableEq E] (W : WeightedCongestionGame (Fin 2) S E)
    (h : W.HasAffineLatencies) (hw₀ : 0 ≤ W.weight 0) (hw₀₁ : W.weight 0 ≤ W.weight 1)
    (hw₁ : 0 < W.weight 1) {s : ∀ i, S i} (hs : W.toCostGame.IsPureNash s) (s' : ∀ i, S i) :
    W.toCostGame.socialCost s ≤ twoPlayerRatio (W.weight 0) (W.weight 1) *
      W.toCostGame.socialCost s' := by
  obtain ⟨a, b, ha, hb, hl⟩ := h
  set w₀ := W.weight 0
  set w₁ := W.weight 1
  set D := w₀ ^ 3 + w₀ ^ 2 * w₁ + w₁ ^ 3
  set N := (w₀ + w₁) * (w₀ ^ 2 + w₀ * w₁ + w₁ ^ 2)
  set Y₁ := w₁ * (w₀ ^ 2 + w₀ * w₁ + w₁ ^ 2)
  rw [twoPlayerRatio, div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < D)]
  suffices hsum : D * W.toCostGame.cost 0 (Function.update s 0 (s' 0)) +
      Y₁ * W.toCostGame.cost 1 (Function.update s 1 (s' 1)) ≤
      N * (W.toCostGame.cost 0 s' + W.toCostGame.cost 1 s') +
        (Y₁ - D) * W.toCostGame.cost 1 s by
    simp only [CostGame.socialCost, Fin.sum_univ_two]
    linarith [mul_le_mul_of_nonneg_left (hs 0 (s' 0)) (by positivity : 0 ≤ D),
      mul_le_mul_of_nonneg_left (hs 1 (s' 1)) (by positivity : 0 ≤ Y₁)]
  let U := Finset.univ.biUnion fun i => W.resources i (s i) ∪ W.resources i (s' i)
  have hcost (i : Fin 2) (t : ∀ j, S j) (ht : W.resources i (t i) ⊆ U) :
      W.toCostGame.cost i t = ∑ e ∈ U, if decide (e ∈ W.resources i (t i)) then
        (if i = 0 then w₀ else w₁) * W.latency e (W.load t e) else 0 := by
    have hw_eq : W.weight i = if i = 0 then w₀ else w₁ := by fin_cases i <;> rfl
    simp only [toCostGame_cost, unitCost, hw_eq, Finset.mul_sum, decide_eq_true_eq,
      Finset.sum_ite_mem, Finset.inter_eq_right.2 ht]
  have hsU (i) : W.resources i (s i) ⊆ U := fun _ h =>
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_union_left _ h⟩
  have hs'U (i) : W.resources i (s' i) ⊆ U := fun _ h =>
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_union_right _ h⟩
  rw [hcost 0 _ (by simpa using hs'U 0), hcost 1 _ (by simpa using hs'U 1),
    hcost 0 s' (hs'U 0), hcost 1 s' (hs'U 1), hcost 1 s (hsU 1)]
  simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  have hload2 (t : ∀ i, S i) : W.load t e = (if decide (e ∈ W.resources 0 (t 0)) then w₀ else 0) +
      (if decide (e ∈ W.resources 1 (t 1)) then w₁ else 0) := by
    simp [load, Finset.sum_filter, Fin.sum_univ_two, w₀, w₁]
  simp only [hl, hload2, Function.update_self, one_ne_zero, ↓reduceIte,
    Function.update_of_ne (one_ne_zero : (1 : Fin 2) ≠ 0),
    Function.update_of_ne (zero_ne_one : (0 : Fin 2) ≠ 1)]
  have ⟨_, _⟩ : 0 ≤ a e ∧ 0 ≤ b e := ⟨ha e, hb e⟩
  obtain ⟨d, hd, hw1⟩ : ∃ d ≥ 0, w₁ = w₀ + d := ⟨w₁ - w₀, sub_nonneg.mpr hw₀₁, by ring⟩
  generalize a e = ae, b e = be at *
  generalize decide (e ∈ W.resources 0 (s' 0)) = b'_0, decide (e ∈ W.resources 1 (s' 1)) = b'_1,
    decide (e ∈ W.resources 0 (s 0)) = b_0, decide (e ∈ W.resources 1 (s 1)) = b_1
  cases b'_0 <;> cases b'_1 <;> cases b_0 <;> cases b_1
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero, zero_add]
    rw [← sub_nonneg]
    try dsimp only [D, N, Y₁]
    try rw [hw1]
    ring_nf
    positivity

/-- Resource sets of `twoPlayerTightGame`: player `0` chooses between `{0}` and `{1, 2}`, while
player `1` chooses between `{1}` and `{0}`. -/
private def twoPlayerTightPaths : Fin 2 → Bool → Finset (Fin 3)
  | 0, true => {0}
  | 0, false => {1, 2}
  | 1, true => {1}
  | 1, false => {0}

/-- Three-resource two-player affine congestion game with demand weights `(w₀, w₁)` and latencies
`(w₀ + w₁) x`, `w₁ x`, and `w₀² + w₀ w₁ + w₁²`, attaining `twoPlayerRatio w₀ w₁` for all
`0 < w₀` and `0 < w₁` ([Roughgarden2007Routing], Exercise 18.2(c), p. 485). -/
def twoPlayerTightGame (w₀ w₁ : ℝ) :
    WeightedCongestionGame (Fin 2) (fun _ => Bool) (Fin 3) where
  resources := twoPlayerTightPaths
  weight i := if i = 0 then w₀ else w₁
  latency e x := match e with
    | 0 => (w₀ + w₁) * x
    | 1 => w₁ * x
    | 2 => w₀ ^ 2 + w₀ * w₁ + w₁ ^ 2

theorem hasAffineLatencies_twoPlayerTightGame {w₀ w₁ : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) :
    (twoPlayerTightGame w₀ w₁).HasAffineLatencies :=
  ⟨fun | 0 => w₀ + w₁ | 1 => w₁ | 2 => 0,
   fun | 0 => 0 | 1 => 0 | 2 => w₀ ^ 2 + w₀ * w₁ + w₁ ^ 2,
   fun e => by fin_cases e <;> dsimp <;> positivity,
   fun e => by fin_cases e <;> dsimp <;> positivity,
   fun e _ => by fin_cases e <;> simp [twoPlayerTightGame]⟩

private lemma twoPlayerTightLoad_eq (w₀ w₁ : ℝ) (s : Fin 2 → Bool) (e : Fin 3) :
    (twoPlayerTightGame w₀ w₁).load s e =
      (if e ∈ twoPlayerTightPaths 0 (s 0) then w₀ else 0) +
      (if e ∈ twoPlayerTightPaths 1 (s 1) then w₁ else 0) := by
  rw [load, Finset.sum_filter, Fin.sum_univ_two]
  simp [twoPlayerTightGame]

/-- **Tightness of `twoPlayerRatio w₀ w₁`**: for all `0 < w₀` and `0 < w₁`,
`twoPlayerTightGame w₀ w₁` has a pure Nash equilibrium `(false, false)` whose social cost equals
`twoPlayerRatio w₀ w₁` times the `(true, true)` social cost. -/
theorem exists_two_player_socialCost_eq_twoPlayerRatio_mul {w₀ w₁ : ℝ}
    (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) :
    (twoPlayerTightGame w₀ w₁).toCostGame.IsPureNash (fun _ => false) ∧
      0 < (twoPlayerTightGame w₀ w₁).toCostGame.socialCost (fun _ => true) ∧
      (twoPlayerTightGame w₀ w₁).toCostGame.socialCost (fun _ => false) =
        twoPlayerRatio w₀ w₁ *
          (twoPlayerTightGame w₀ w₁).toCostGame.socialCost (fun _ => true) := by
  have hsc (b : Bool) : (twoPlayerTightGame w₀ w₁).toCostGame.socialCost (fun _ => b) =
      if b then w₀ ^ 3 + w₀ ^ 2 * w₁ + w₁ ^ 3
      else (w₀ + w₁) * (w₀ ^ 2 + w₀ * w₁ + w₁ ^ 2) := by
    cases b <;>
      simp only [CostGame.socialCost, Fin.sum_univ_two, toCostGame_cost, unitCost,
        twoPlayerTightLoad_eq] <;>
      norm_num [twoPlayerTightGame, twoPlayerTightPaths, Fin.isValue] <;> ring
  refine ⟨fun i a => ?_, by simp only [hsc, ↓reduceIte]; positivity, ?_⟩
  · fin_cases i <;> cases a <;> simp only [toCostGame_cost, unitCost, twoPlayerTightLoad_eq] <;>
      norm_num [twoPlayerTightGame, twoPlayerTightPaths, Function.update, Fin.isValue] <;> nlinarith
  · simp only [hsc, Bool.false_eq_true, ↓reduceIte, twoPlayerRatio,
      div_mul_cancel₀ _ (by positivity : w₀ ^ 3 + w₀ ^ 2 * w₁ + w₁ ^ 3 ≠ 0)]

end TwoPlayersWeighted

end WeightedCongestionGame

/-! ### Exact unweighted two-player affine Price of Anarchy (`PoA = 2`) -/

namespace CongestionGame

section TwoPlayersUnweighted

variable {ι : Type*} {S : ι → Type*} {E : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq E]
  (C : CongestionGame ι S E)

/-- Every unweighted affine congestion game with at most two players is **`(2, 0)`-smooth**
([Roughgarden2007Routing], Exercise 18.2(c), p. 485). -/
theorem isSmooth_two_zero_of_card_le_two (hcard : Fintype.card ι ≤ 2) (h : C.HasAffineLatencies) :
    C.toCostGame.IsSmooth 2 0 := by
  have hmono := HasAffineLatencies.monotone_latency h
  obtain ⟨a, b, ha, hb, hl⟩ := h
  intro s s'
  rw [zero_mul, add_zero, CostGame.socialCost, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [toCostGame_cost, toCostGame_cost, Function.update_self, Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  have h1 : (1 : ℝ) ≤ C.load s' e := by
    exact_mod_cast Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, he⟩⟩
  have h2 : C.latency e (C.load (Function.update s i (s' i)) e) ≤ C.latency e 2 :=
    hmono e ((Finset.card_le_univ _).trans hcard)
  simp only [hl, Nat.cast_ofNat] at h2 ⊢
  nlinarith [ha e, hb e]

/-- **Unweighted two-player affine Price of Anarchy is at most `2`** ([Roughgarden2007Routing],
Exercise 18.2(c), p. 485). -/
theorem socialCost_le_two_mul_of_card_le_two (hcard : Fintype.card ι ≤ 2)
    (h : C.HasAffineLatencies) {s : ∀ i, S i} (hs : C.toCostGame.IsPureNash s) (s' : ∀ i, S i) :
    C.toCostGame.socialCost s ≤ 2 * C.toCostGame.socialCost s' := by
  simpa only [sub_zero, div_one] using
    (C.isSmooth_two_zero_of_card_le_two hcard h).socialCost_le_of_isPureNash zero_lt_one hs s'

/-- **Robust unweighted two-player affine Price of Anarchy is at most `2`** for coarse correlated
equilibria. -/
theorem expected_socialCost_le_two_mul_of_card_le_two (hcard : Fintype.card ι ≤ 2)
    (h : C.HasAffineLatencies) {σ : Convexity.StdSimplex ℝ (∀ i, S i)}
    (hσ : C.toCostGame.IsCoarseCorrelatedEquilibrium σ) (s' : ∀ i, S i) :
    σ.weights.sum (fun s w => w * C.toCostGame.socialCost s) ≤
      2 * C.toCostGame.socialCost s' := by
  simpa only [sub_zero, div_one] using
    (C.isSmooth_two_zero_of_card_le_two hcard h).expected_socialCost_le zero_lt_one hσ s'

/-- **Tightness of the unweighted two-player bound `2`** ([Roughgarden2007Routing],
Exercise 18.2(c), p. 485): derived directly from `WeightedCongestionGame.twoPlayerTightGame 1 1`
via `toUniformCongestionGame`. -/
theorem exists_two_player_socialCost_eq_two_mul :
    ∃ (C : CongestionGame (Fin 2) (fun _ => Bool) (Fin 3)) (s s' : Fin 2 → Bool),
      C.HasAffineLatencies ∧ C.toCostGame.IsPureNash s ∧ 0 < C.toCostGame.socialCost s' ∧
        C.toCostGame.socialCost s = 2 * C.toCostGame.socialCost s' := by
  let W := WeightedCongestionGame.twoPlayerTightGame 1 1
  have hto : (W.toUniformCongestionGame 1).toCostGame = W.toCostGame :=
    W.toCostGame_toUniformCongestionGame 1 fun i => by
      fin_cases i <;> simp [W, WeightedCongestionGame.twoPlayerTightGame]
  obtain ⟨hne, hpos, heq⟩ :=
    WeightedCongestionGame.exists_two_player_socialCost_eq_twoPlayerRatio_mul
      zero_lt_one zero_lt_one
  obtain ⟨a, b, ha, hb, hl⟩ :=
    WeightedCongestionGame.hasAffineLatencies_twoPlayerTightGame zero_le_one zero_le_one
  exact ⟨W.toUniformCongestionGame 1, fun _ => false, fun _ => true,
    ⟨a, b, ha, hb, fun e k => by simp [W, WeightedCongestionGame.toUniformCongestionGame, hl]⟩,
    hto ▸ hne, hto ▸ hpos, by rw [hto, heq, WeightedCongestionGame.twoPlayerRatio_self one_ne_zero]⟩

end TwoPlayersUnweighted

end CongestionGame

end Cslib.GameTheory
