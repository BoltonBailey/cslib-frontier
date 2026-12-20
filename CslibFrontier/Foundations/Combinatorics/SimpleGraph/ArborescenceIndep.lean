/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/SimpleGraph/Clique.lean`)

public import CslibFrontier.Foundations.Combinatorics.Digraph.Branching
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.IndepCount
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Independent-set bounds on directed out-forests

A branching `B : Digraph V` (`hB : B.IsBranching`: at most one incoming arc per vertex and no
directed cycles) forms a directed out-forest whose underlying undirected graph
`SimpleGraph.fromRel B.Adj` is acyclic (`Digraph.IsBranching.toSimpleGraph_isAcyclic`).

On a finite vertex type `V`, every branching admits a strict root-distance ranking
(`Digraph.IsBranching.exists_rank`). In the degree-capped forest, every non-root vertex `u` has at
most two children. The fraction `p(T_u) = i₀(T_u) / i(T_u)` of independent sets of its subtree
that omit `u` lies in `[1 / 2, 4 / 5]`. The induction uses the quadratic potential
`f(p) = (2 / 5) * (p - 1 / 2) + (3 / 10) * (p - 1 / 2) ^ 2`. At a component root the proof
combines the ratios of up to three children and subtracts the active-root penalty whenever there
is a child. The resulting entropy bound is

`Real.logb 2 i(G) ≤ |V| - (53 / 200) * cappedEdges(B) - (33 / 1000) * |activeRoots(B)|`

for arbitrary out-degrees (`Cslib.ForMathlib.SimpleGraph.logb_indepSetCount_fromRel_le_capped`),
reducing to `(SimpleGraph.fromRel B.Adj).edgeSet.ncard` whenever internal vertices have out-degree
at most `2` and roots have out-degree at most `3`
(`Cslib.ForMathlib.SimpleGraph.logb_indepSetCount_fromRel_le`). These results are original to this
library.

## Main definitions

* `Cslib.ForMathlib.SimpleGraph.arborescenceActiveRoots`: roots (`¬∃ u, B.Adj u r`) with at least
  one outgoing arc.
* `Cslib.ForMathlib.SimpleGraph.arborescenceCappedEdges`: total outgoing arcs on a finite vertex
  type after capping internal vertices at `2` and roots at `3`.

## Main results

* `Cslib.ForMathlib.SimpleGraph.indepSetCount_anti`: adding edges never increases `indepSetCount`.
* `Cslib.ForMathlib.SimpleGraph.arborescenceCappedEdges_eq_ncard_edgeSet`: when non-roots have
  out-degree `≤ 2` and roots have out-degree `≤ 3`, `arborescenceCappedEdges B` equals
  `(fromRel B.Adj).edgeSet.ncard`.
* `Cslib.ForMathlib.SimpleGraph.logb_indepSetCount_fromRel_le_capped`: universal `(53 / 200)` edge
  and `(33 / 1000)` active-root upper bound on `Real.logb 2 (fromRel B.Adj).indepSetCount`.
* `Cslib.ForMathlib.SimpleGraph.logb_indepSetCount_fromRel_le`,
  `Cslib.ForMathlib.SimpleGraph.indepSetCount_fromRel_le_rpow`: bounded-out-degree
  specializations in logarithmic and exponential (`2 ^ ·`) forms.
-/

public section

open Set SimpleGraph

namespace Cslib.ForMathlib.SimpleGraph

variable {V : Type*}

/-- Adding edges to a finite simple graph can only shrink its family of independent sets. -/
theorem indepSetCount_anti [Finite V] {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    G₂.indepSetCount ≤ G₁.indepSetCount := by
  refine ncard_le_ncard (fun s hs u hu w hw hne hadj => ?_) (toFinite _)
  exact hs hu hw hne (h hadj)

/-! ### Rational logarithm and polynomial certificates -/

private noncomputable def treePot (p : ℝ) : ℝ :=
  (2 / 5 : ℝ) * (p - 1 / 2) + (3 / 10 : ℝ) * (p - 1 / 2) ^ 2

/-- Universal cubic upper bound `Real.log (1 + t) ≤ t - t ^ 2 / 2 + t ^ 3 / 3` for all `t > -1`,
derived from `Real.one_add_le_exp_sub_sq_div_two_add_cube_div_three`. -/
private theorem log_one_add_le_cubic {t : ℝ} (ht : -1 < t) :
    Real.log (1 + t) ≤ t - t ^ 2 / 2 + t ^ 3 / 3 :=
  (Real.log_le_iff_le_exp (by linarith)).mpr
    (Real.one_add_le_exp_sub_sq_div_two_add_cube_div_three t)

private theorem log_two_steps (a b U : ℝ) (ha : -1 < a := by norm_num) (hb : -1 < b := by norm_num)
    (h : (a - a ^ 2 / 2 + a ^ 3 / 3) + (b - b ^ 2 / 2 + b ^ 3 / 3) ≤ U := by norm_num) :
    Real.log ((1 + a) * (1 + b)) ≤ U := by
  rw [Real.log_mul (by linarith) (by linarith)]
  linarith [log_one_add_le_cubic ha, log_one_add_le_cubic hb]

private theorem log_three_div_two_le : Real.log (3 / 2) ≤ 40561 / 100000 := by
  rw [show (3 / 2 : ℝ) = ((1 + 1 / 8) * (1 + 1 / 9)) * ((1 + 1 / 10) * (1 + 1 / 11)) by norm_num,
    Real.log_mul (by norm_num) (by norm_num)]
  linarith [log_two_steps (1 / 8) (1 / 9) (22324 / 100000),
    log_two_steps (1 / 10) (1 / 11) (18237 / 100000)]

private theorem log_nine_div_five_le : Real.log (9 / 5) ≤ 58798 / 100000 := by
  rw [show (9 / 5 : ℝ) = (3 / 2) * ((1 + 1 / 10) * (1 + 1 / 11)) by norm_num,
    Real.log_mul (by norm_num) (by norm_num)]
  linarith [log_three_div_two_le, log_two_steps (1 / 10) (1 / 11) (18237 / 100000)]

/-- Helper converting a natural-log upper bound into a base-2 log upper bound when `1 ≤ x`. -/
private theorem logb_two_le_of_log_le {x B U : ℝ} (hx : 1 ≤ x)
    (hlog : Real.log x ≤ U) (hrat : U ≤ (69313 / 100000 : ℝ) * B) :
    Real.logb 2 x ≤ B := by
  have hln2_ge : (69313 / 100000 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  real_log [Real.logb, show 0 ≤ B by linarith [Real.log_nonneg hx]]

/-- Tangent-line base-2 log upper bound at `c > 0` for `1 ≤ x`. -/
private theorem logb_two_le_of_linear {x c U B : ℝ} (hc : 0 < c) (hx : 1 ≤ x)
    (hlogc : Real.log c ≤ U) (hrat : U + (x - c) / c ≤ (69313 / 100000 : ℝ) * B) :
    Real.logb 2 x ≤ B := by
  refine logb_two_le_of_log_le hx ?_ hrat
  have hdiv : x = c * (x / c) := by field_simp
  have hlog_mul : Real.log x = Real.log c + Real.log (x / c) := by
    conv_lhs => rw [hdiv]
    exact Real.log_mul hc.ne' (by positivity)
  linarith [Real.log_le_sub_one_of_pos (show 0 < x / c by positivity),
    show x / c - 1 = (x - c) / c by field_simp]

/-- Reduces a two-variable bound on `[1 / 2, 4 / 5]²` to its diagonal via `q = √(p₁ * p₂)`. -/
private theorem reduce_two_children {p₁ p₂ A B : ℝ} (h1lo : 1 / 2 ≤ p₁) (h1hi : p₁ ≤ 4 / 5)
    (h2lo : 1 / 2 ≤ p₂) (h2hi : p₂ ≤ 4 / 5)
    (h1d : ∀ q : ℝ, 1 / 2 ≤ q → q ≤ 4 / 5 →
      Real.logb 2 (1 + q ^ 2) + A * treePot (1 / (1 + q ^ 2)) - 2 * treePot q ≤ B) :
    Real.logb 2 (1 + p₁ * p₂) + A * treePot (1 / (1 + p₁ * p₂)) - treePot p₁ - treePot p₂ ≤ B := by
  set s₁ := Real.sqrt p₁
  set s₂ := Real.sqrt p₂
  set q := s₁ * s₂
  have hq_sq : q ^ 2 = p₁ * p₂ := by
    rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
  have hq_lo : 1 / 2 ≤ q := le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by nlinarith)
  have hq_hi : q ≤ 4 / 5 := le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) (by nlinarith)
  have hamgm : treePot p₁ + treePot p₂ - 2 * treePot q =
      (1 / 10 : ℝ) * (s₁ - s₂) ^ 2 + (3 / 10 : ℝ) * (p₁ - p₂) ^ 2 := by
    unfold treePot
    rw [← Real.sq_sqrt (by linarith : 0 ≤ p₁), ← Real.sq_sqrt (by linarith : 0 ≤ p₂)]
    ring
  have := h1d q hq_lo hq_hi
  rw [hq_sq] at this
  nlinarith [sq_nonneg (s₁ - s₂), sq_nonneg (p₁ - p₂)]

/-- `1`-child inductive step on `[1 / 2, 4 / 5]`. -/
private theorem step_one_child {p : ℝ} (hp1 : 1 / 2 ≤ p) (hp2 : p ≤ 4 / 5) :
    Real.logb 2 (1 + p) + treePot (1 / (1 + p)) - treePot p ≤ 1 - 53 / 200 := by
  suffices h : Real.logb 2 (1 + p) ≤ (1 - 53 / 200) + treePot p - treePot (1 / (1 + p)) by linarith
  refine logb_two_le_of_linear (by norm_num : (0 : ℝ) < 9 / 5) (by linarith) log_nine_div_five_le ?_
  set v : ℝ := 4 / 5 - p
  have hv0 : 0 ≤ v := sub_nonneg.mpr hp2
  have hne : 1 + p ≠ 0 := by linarith
  have hpoly : 0 ≤ (1 + p) ^ 2 * ((69313 / 100000 : ℝ) *
      ((1 - 53 / 200) + treePot p - treePot (1 / (1 + p))) -
      (58798 / 100000 + (1 + p - 9 / 5) / (9 / 5))) - v ^ 2 * (1 / 5 - 3 / 5 * v) := by
    dsimp only [treePot]
    field_simp [hne]
    rw [show p = 4 / 5 - v by ring]
    ring_nf
    positivity
  have hpos : 0 ≤ v ^ 2 * (1 / 5 - 3 / 5 * v) :=
    mul_nonneg (sq_nonneg v) (by dsimp only [v]; linarith)
  have hprod : 0 ≤ (1 + p) ^ 2 * ((69313 / 100000 : ℝ) *
      ((1 - 53 / 200) + treePot p - treePot (1 / (1 + p))) -
      (58798 / 100000 + (1 + p - 9 / 5) / (9 / 5))) := by linarith
  linarith [nonneg_of_mul_nonneg_right hprod (by positivity : 0 < (1 + p) ^ 2)]

/-- `2`-child inductive step on `[1 / 2, 4 / 5]²`. -/
private theorem step_two_children {p₁ p₂ : ℝ} (h1lo : 1 / 2 ≤ p₁) (h1hi : p₁ ≤ 4 / 5)
    (h2lo : 1 / 2 ≤ p₂) (h2hi : p₂ ≤ 4 / 5) :
    Real.logb 2 (1 + p₁ * p₂) + treePot (1 / (1 + p₁ * p₂)) - treePot p₁ - treePot p₂ ≤
      1 - 2 * (53 / 200) := by
  simpa only [one_mul] using reduce_two_children (A := 1) h1lo h1hi h2lo h2hi fun q hq1 hq2 => by
    set t : ℝ := (2 * q ^ 2 - 1) / 3
    set s : ℝ := q - 1 / 2
    set B : ℝ := (1 - 2 * (53 / 200)) + 2 * treePot q - treePot (1 / (1 + q ^ 2))
    suffices hle : Real.logb 2 (1 + q ^ 2) ≤ B by dsimp only [B] at hle; linarith
    have hs0 : 0 ≤ s := sub_nonneg.mpr hq1
    have hs1 : s ≤ 3 / 10 := by dsimp only [s]; linarith
    have hlog : Real.log (1 + q ^ 2) ≤ 40561 / 100000 + (t - t ^ 2 / 2 + t ^ 3 / 3) := by
      have hsplit : 1 + q ^ 2 = (3 / 2) * (1 + t) := by dsimp only [t]; ring
      rw [hsplit, Real.log_mul (by norm_num) (by dsimp only [t]; nlinarith)]
      linarith [log_three_div_two_le, log_one_add_le_cubic (t := t) (by dsimp only [t]; nlinarith)]
    have hrem : 0 ≤ (1 + q ^ 2) ^ 2 * ((69313 / 100000 : ℝ) * B -
        (40561 / 100000 + (t - t ^ 2 / 2 + t ^ 3 / 3))) -
        s * (s - 1 / 4) ^ 2 * (16 / 25 * s + 2 / 5) -
        s ^ 5 * (4 / 5 - s ^ 2 * (4 / 5 + s + s ^ 2 / 2 + s ^ 3 / 10)) := by
      have hne : 1 + q ^ 2 ≠ 0 := by positivity
      dsimp only [B, treePot, t]
      field_simp [hne]
      rw [show q = 1 / 2 + s by ring]
      ring_nf
      positivity
    have htail : 0 ≤ s ^ 5 * (4 / 5 - s ^ 2 * (4 / 5 + s + s ^ 2 / 2 + s ^ 3 / 10)) := by
      have hsq : s ^ 2 ≤ 9 / 100 := by nlinarith
      have hcb : s ^ 3 ≤ 27 / 1000 := by nlinarith
      exact mul_nonneg (by positivity) (by nlinarith)
    have hmid : 0 ≤ s * (s - 1 / 4) ^ 2 * (16 / 25 * s + 2 / 5) := by positivity
    have hprod : 0 ≤ (1 + q ^ 2) ^ 2 * ((69313 / 100000 : ℝ) * B -
        (40561 / 100000 + (t - t ^ 2 / 2 + t ^ 3 / 3))) := by linarith
    refine logb_two_le_of_log_le (by nlinarith) hlog ?_
    linarith [nonneg_of_mul_nonneg_right hprod (by positivity : 0 < (1 + q ^ 2) ^ 2)]

/-- `1`-child active-root bound on `[1 / 2, 4 / 5]`. -/
private theorem root_one_child {p : ℝ} (hp1 : 1 / 2 ≤ p) (hp2 : p ≤ 4 / 5) :
    Real.logb 2 (1 + p) - treePot p ≤ 1 - 53 / 200 - 33 / 1000 := by
  suffices h : Real.logb 2 (1 + p) ≤ (1 - 53 / 200 - 33 / 1000) + treePot p by linarith
  refine logb_two_le_of_linear (by norm_num : (0 : ℝ) < 9 / 5) (by linarith) log_nine_div_five_le ?_
  dsimp only [treePot]
  nlinarith [sq_nonneg (p - 4 / 5)]

/-- `2`-child active-root bound on `[1 / 2, 4 / 5]²`. -/
private theorem root_two_children {p₁ p₂ : ℝ} (h1lo : 1 / 2 ≤ p₁) (h1hi : p₁ ≤ 4 / 5)
    (h2lo : 1 / 2 ≤ p₂) (h2hi : p₂ ≤ 4 / 5) :
    Real.logb 2 (1 + p₁ * p₂) - treePot p₁ - treePot p₂ ≤ 1 - 2 * (53 / 200) - 33 / 1000 := by
  simpa only [zero_mul, add_zero] using
    reduce_two_children (A := 0) h1lo h1hi h2lo h2hi fun q hq1 hq2 => by
      suffices h : Real.logb 2 (1 + q ^ 2) ≤ (1 - 2 * (53 / 200) - 33 / 1000) + 2 * treePot q by
        linarith
      refine logb_two_le_of_linear (by norm_num : (0 : ℝ) < 3 / 2) (by nlinarith)
        log_three_div_two_le ?_
      dsimp only [treePot]
      nlinarith [mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr hq2)]

/-- `3`-child active-root bound on `[1 / 2, 4 / 5]³` via `q = exp((log p₁ + log p₂ + log p₃)/3)`. -/
private theorem root_three_children {p₁ p₂ p₃ : ℝ} (h1lo : 1 / 2 ≤ p₁) (h1hi : p₁ ≤ 4 / 5)
    (h2lo : 1 / 2 ≤ p₂) (h2hi : p₂ ≤ 4 / 5) (h3lo : 1 / 2 ≤ p₃) (h3hi : p₃ ≤ 4 / 5) :
    Real.logb 2 (1 + p₁ * p₂ * p₃) - treePot p₁ - treePot p₂ - treePot p₃ ≤
      1 - 3 * (53 / 200) - 33 / 1000 := by
  let cbrt : ℝ → ℝ := fun p => Real.exp (Real.log p / 3)
  have hcbrt : ∀ {p : ℝ}, 0 < p → 0 < cbrt p ∧ cbrt p ^ 3 = p := fun _ =>
    ⟨Real.exp_pos _, by real_log [cbrt]⟩
  obtain ⟨hx1_pos, hx1⟩ := hcbrt (show 0 < p₁ by linarith)
  obtain ⟨hx2_pos, hx2⟩ := hcbrt (show 0 < p₂ by linarith)
  obtain ⟨hx3_pos, hx3⟩ := hcbrt (show 0 < p₃ by linarith)
  set x₁ := cbrt p₁
  set x₂ := cbrt p₂
  set x₃ := cbrt p₃
  set q : ℝ := x₁ * x₂ * x₃
  have hq_cb : q ^ 3 = p₁ * p₂ * p₃ := by
    calc q ^ 3 = x₁ ^ 3 * x₂ ^ 3 * x₃ ^ 3 := by dsimp only [q]; ring
      _ = p₁ * p₂ * p₃ := by rw [hx1, hx2, hx3]
  have hq_lo : 1 / 2 ≤ q := le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
    (by rw [hq_cb]; nlinarith [mul_le_mul h1lo h2lo (by norm_num) (by linarith)])
  have hq_hi : q ≤ 4 / 5 := le_of_pow_le_pow_left₀ (n := 3) (by decide) (by norm_num)
    (by rw [hq_cb]; nlinarith [mul_le_mul h1hi h2hi (by linarith) (by norm_num)])
  have hamgm : 3 * treePot q ≤ treePot p₁ + treePot p₂ + treePot p₃ := by
    have hid : treePot p₁ + treePot p₂ + treePot p₃ - 3 * treePot q =
        (1 / 20 : ℝ) * (x₁ + x₂ + x₃) * ((x₁ - x₂) ^ 2 + (x₂ - x₃) ^ 2 + (x₃ - x₁) ^ 2) +
        (3 / 20 : ℝ) * (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) *
          ((x₁ ^ 2 - x₂ ^ 2) ^ 2 + (x₂ ^ 2 - x₃ ^ 2) ^ 2 + (x₃ ^ 2 - x₁ ^ 2) ^ 2) := by
      unfold treePot
      dsimp only [q]
      rw [← hx1, ← hx2, ← hx3]
      ring
    linarith [show 0 ≤ treePot p₁ + treePot p₂ + treePot p₃ - 3 * treePot q by rw [hid]; positivity]
  suffices h1d : Real.logb 2 (1 + q ^ 3) ≤ (1 - 3 * (53 / 200) - 33 / 1000) + 3 * treePot q by
    rw [hq_cb] at h1d
    linarith
  have h1q : 1 ≤ 1 + q ^ 3 := le_add_of_nonneg_right (by positivity)
  rcases le_total q (2 / 3) with hqm | hqm
  · have hlog98 : Real.log (9 / 8) ≤ 181 / 1536 := by
      have := log_one_add_le_cubic (t := 1 / 8) (by norm_num)
      norm_num at this
      linarith
    refine logb_two_le_of_linear (by norm_num : (0 : ℝ) < 9 / 8) h1q hlog98 ?_
    dsimp only [treePot]
    have hfac : 0 ≤ (q - 1 / 2) * (2 / 3 - q) * ((q + 1 / 2 + 2 / 3) / (9 / 8) -
        (9 / 10) * (69313 / 100000)) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith
  · refine logb_two_le_of_linear (by norm_num : (0 : ℝ) < 3 / 2) h1q
      log_three_div_two_le ?_
    dsimp only [treePot]
    have hfac : 0 ≤ (q - 2 / 3) * (4 / 5 - q) * ((q + 2 / 3 + 4 / 5) / (3 / 2) -
        (9 / 10) * (69313 / 100000)) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith

/-! ### Independent-set factorization and Tree-DP on finite out-forests -/

/-- Active roots of `B`: vertices with in-degree `0` and out-degree at least `1`. -/
@[expose] def arborescenceActiveRoots (B : Digraph V) : Set V :=
  {r | (¬∃ u, B.Adj u r) ∧ ∃ v, B.Adj r v}

open Classical in
/-- Total outgoing arcs of a digraph on a finite vertex type `V` after capping internal vertices
(`∃ u, B.Adj u w`) at `2` and roots at `3`. The `[Finite V]` guard ensures that `Set.ncard` and
`finsum` do not collapse infinite out-degrees or infinite supports to `0`. -/
-- Finiteness restricts the public domain; `ncard` and `finsum` do not require it.
@[expose, nolint unusedArguments]
noncomputable def arborescenceCappedEdges [Finite V] (B : Digraph V) : ℕ :=
  ∑ᶠ w : V, min {v | B.Adj w v}.ncard (if ∃ u, B.Adj u w then 2 else 3)

section TreeDP

private def indepPowerset (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    Finset (Finset V) :=
  S.powerset.filter fun I => ∀ x ∈ I, ∀ y ∈ I, ¬G.Adj x y

@[local simp]
private theorem mem_indepPowerset {G : SimpleGraph V} [DecidableRel G.Adj] {S I : Finset V} :
    I ∈ indepPowerset G S ↔ I ⊆ S ∧ ∀ x ∈ I, ∀ y ∈ I, ¬G.Adj x y := by
  simp only [indepPowerset, Finset.mem_filter, Finset.mem_powerset]

private theorem card_indepPowerset_univ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (indepPowerset G Finset.univ).card = G.indepSetCount := by
  classical
  have himg : (fun I : Finset V => (I : Set V)) '' (indepPowerset G Finset.univ : Set (Finset V)) =
      {s : Set V | G.IsIndepSet s} := by
    ext s
    refine ⟨?_, fun hs => ⟨s.toFinset, ?_, s.coe_toFinset⟩⟩
    · rintro ⟨I, hI, rfl⟩ u hu w hw _ hadj
      exact ((mem_indepPowerset.mp hI).2 u hu w hw hadj)
    · simp only [Finset.mem_coe, mem_indepPowerset, Finset.subset_univ, true_and, mem_toFinset]
      exact fun x hx y hy hadj => hs hx hy (G.ne_of_adj hadj) hadj
  rw [indepSetCount, ← himg, ncard_image_of_injective _ Finset.coe_injective, ncard_coe_finset]

private theorem card_indepPowerset_union [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Finset V} (hdisj : Disjoint A B) (hcross : ∀ x ∈ A, ∀ y ∈ B, ¬G.Adj x y) :
    (indepPowerset G (A ∪ B)).card = (indepPowerset G A).card * (indepPowerset G B).card := by
  rw [← Finset.card_product]
  refine (Finset.card_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_).symm
  · rintro ⟨I₁, I₂⟩ hp
    obtain ⟨⟨h1s, h1i⟩, ⟨h2s, h2i⟩⟩ := by
      simpa only [Finset.mem_product, mem_indepPowerset] using hp
    refine mem_indepPowerset.mpr ⟨Finset.union_subset_union h1s h2s, fun x hx y hy hadj => ?_⟩
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact h1i x hx y hy hadj
    · exact hcross x (h1s hx) y (h2s hy) hadj
    · exact hcross y (h1s hy) x (h2s hx) hadj.symm
    · exact h2i x hx y hy hadj
  · rintro ⟨I₁, I₂⟩ hp ⟨J₁, J₂⟩ hq heq
    obtain ⟨⟨h1s, _⟩, ⟨h2s, _⟩⟩ := by simpa only [Finset.mem_product, mem_indepPowerset] using hp
    obtain ⟨⟨h3s, _⟩, ⟨h4s, _⟩⟩ := by simpa only [Finset.mem_product, mem_indepPowerset] using hq
    have hproj : ∀ {X Y K₁ K₂ : Finset V}, Disjoint X Y → K₁ ⊆ X → K₂ ⊆ Y → (K₁ ∪ K₂) ∩ X = K₁ :=
      fun hd h1 h2 => by
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr h1,
          Finset.disjoint_iff_inter_eq_empty.mp (hd.mono_right h2).symm, Finset.union_empty]
    refine Prod.ext ?_ ?_
    · rw [← hproj hdisj h1s h2s, heq, hproj hdisj h3s h4s]
    · rw [← hproj hdisj.symm h2s h1s, Finset.union_comm I₂, heq, Finset.union_comm J₁,
        hproj hdisj.symm h4s h3s]
  · intro I hI
    obtain ⟨hIsub, hIind⟩ := mem_indepPowerset.mp hI
    refine ⟨(I ∩ A, I ∩ B), Finset.mem_product.mpr ⟨?_, ?_⟩,
      by rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hIsub]⟩ <;>
      exact mem_indepPowerset.mpr ⟨Finset.inter_subset_right, fun x hx y hy =>
        hIind x (Finset.mem_of_mem_inter_left hx) y (Finset.mem_of_mem_inter_left hy)⟩

private theorem card_indepPowerset_biUnion {ι : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (s : Finset ι) (f : ι → Finset V)
    (hdisj : (s : Set ι).PairwiseDisjoint f)
    (hcross : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x ∈ f i, ∀ y ∈ f j, ¬G.Adj x y) :
    (indepPowerset G (s.biUnion f)).card = ∏ i ∈ s, (indepPowerset G (f i)).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [indepPowerset, Finset.filter_singleton]
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.prod_insert ha, card_indepPowerset_union,
      ih (hdisj.subset (Finset.subset_insert a s)) fun i hi j hj hij =>
        hcross i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij]
    · rw [Finset.disjoint_biUnion_right]
      exact fun b hb =>
        hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb) fun h => ha (h ▸ hb)
    · intro x hx y hy
      obtain ⟨b, hb, hyb⟩ := Finset.mem_biUnion.mp hy
      exact hcross a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
        (fun h => ha (h ▸ hb)) x hx y hyb

/-! #### Directed reachability and subtree decomposition -/

private theorem rk_le_of_reflTransGen {arc : V → V → Prop} {rk : V → ℕ}
    (hrank : ∀ ⦃u w⦄, arc u w → rk u < rk w)
    {u w : V} (h : Relation.ReflTransGen arc u w) : rk u ≤ rk w :=
  Relation.reflTransGen_le_of_le (r := fun x y => rk x ≤ rk y)
    (fun _ _ hxy => (hrank hxy).le) u w h

private theorem reaches_comparable {arc : V → V → Prop} {rk : V → ℕ}
    (hrank : ∀ ⦃u w⦄, arc u w → rk u < rk w)
    (hin : ∀ w, {u | arc u w}.Subsingleton) {u v z : V}
    (hu : Relation.ReflTransGen arc u z) (hv : Relation.ReflTransGen arc v z) :
    Relation.ReflTransGen arc u v ∨ Relation.ReflTransGen arc v u := by
  induction z using (_root_.measure rk).wf.induction
  rename_i z ih
  rcases hu.cases_tail with rfl | ⟨w₁, huw₁, hw₁z⟩
  · exact Or.inr hv
  · rcases hv.cases_tail with rfl | ⟨w₂, hvw₂, hw₂z⟩
    · exact Or.inl hu
    · cases hin z hw₁z hw₂z
      exact ih w₁ (hrank hw₁z) huw₁ hvw₂

private theorem exists_root_reaches {arc : V → V → Prop} {rk : V → ℕ}
    (hrank : ∀ ⦃u w⦄, arc u w → rk u < rk w)
    (z : V) : ∃ r : V, (¬∃ u, arc u r) ∧ Relation.ReflTransGen arc r z := by
  induction z using (_root_.measure rk).wf.induction
  rename_i z ih
  by_cases hz : ∃ u, arc u z
  · obtain ⟨u, huz⟩ := hz
    obtain ⟨r, hr, hru⟩ := ih u (hrank huz)
    exact ⟨r, hr, hru.tail huz⟩
  · exact ⟨z, hz, .refl⟩

section ArcSubtree

open Classical in
/-- Out-neighbors of `u` along `arc` as a `Finset`. -/
private noncomputable def arcKids [Fintype V] (arc : V → V → Prop) (u : V) : Finset V :=
  Finset.univ.filter (arc u ·)

open Classical in
/-- Vertices reachable from `u` along zero or more `arc`-steps as a `Finset`. -/
private noncomputable def arcSubtree [Fintype V] (arc : V → V → Prop) (u : V) : Finset V :=
  Finset.univ.filter (Relation.ReflTransGen arc u ·)

@[local simp]
private theorem mem_arcKids [Fintype V] {arc : V → V → Prop} {u v : V} :
    v ∈ arcKids arc u ↔ arc u v := by
  classical
  simp only [arcKids, Finset.mem_filter, Finset.mem_univ, true_and]

@[local simp]
private theorem mem_arcSubtree [Fintype V] {arc : V → V → Prop} {u z : V} :
    z ∈ arcSubtree arc u ↔ Relation.ReflTransGen arc u z := by
  classical
  simp only [arcSubtree, Finset.mem_filter, Finset.mem_univ, true_and]

open Classical in
/-- Number of independent sets in the subtree rooted at `u`. -/
private noncomputable def subIndepCount [Fintype V] (arc : V → V → Prop) (u : V) : ℕ :=
  (indepPowerset (SimpleGraph.fromRel arc) (arcSubtree arc u)).card

open Classical in
/-- Number of independent sets on the vertices reachable from a child of `u`.
When a rank strictly increases along each arc, these are exactly the independent sets on the
subtree of `u` that omit `u`. -/
private noncomputable def subUnchosenCount [Fintype V] (arc : V → V → Prop) (u : V) : ℕ :=
  (indepPowerset (SimpleGraph.fromRel arc) ((arcKids arc u).biUnion (arcSubtree arc))).card

/-- Total outgoing `arc`-edges summed over the subtree rooted at `u`. -/
private noncomputable def subEdges [Fintype V] (arc : V → V → Prop) (u : V) : ℕ :=
  ∑ w ∈ arcSubtree arc u, (arcKids arc w).card

/-- Ratio of the independent-set count on the union of the child subtrees to the count on
the subtree of `u`. Under a strictly increasing rank it is the fraction of sets omitting `u`. -/
private noncomputable def subRootRatio [Fintype V] (arc : V → V → Prop) (u : V) : ℝ :=
  (subUnchosenCount arc u : ℝ) / (subIndepCount arc u : ℝ)

/-- Pairwise disjointness of `arcSubtree`s whenever distinct elements of `s` cannot reach one
another along `arc`. -/
private theorem arcSubtree_pairwiseDisjoint [Fintype V] {arc : V → V → Prop} {rk : V → ℕ}
    (hrank : ∀ ⦃u w⦄, arc u w → rk u < rk w) (hin : ∀ w, {u | arc u w}.Subsingleton)
    {s : Finset V} (hno : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬Relation.ReflTransGen arc a b) :
    (s : Set V).PairwiseDisjoint (arcSubtree arc) := fun a ha b hb hne =>
  Finset.disjoint_left.mpr fun _ hza hzb =>
    (reaches_comparable hrank hin (mem_arcSubtree.mp hza) (mem_arcSubtree.mp hzb)).elim
      (hno a ha b hb hne) (hno b hb a ha hne.symm)

/-- Distinct children of `u` have pairwise disjoint subtrees. -/
private theorem arcSubtree_pairwiseDisjoint_kids [Fintype V] {arc : V → V → Prop} {rk : V → ℕ}
    (hrank : ∀ ⦃u w⦄, arc u w → rk u < rk w) (hin : ∀ w, {u | arc u w}.Subsingleton) (u : V) :
    (arcKids arc u : Set V).PairwiseDisjoint (arcSubtree arc) :=
  arcSubtree_pairwiseDisjoint hrank hin fun _ hv₁ _ hv₂ hne h => by
    rcases h.cases_tail with rfl | ⟨w, hvw, hwv⟩
    · exact hne rfl
    · cases hin _ hwv (mem_arcKids.mp hv₂)
      exact absurd (rk_le_of_reflTransGen hrank hvw) (not_le_of_gt (hrank (mem_arcKids.mp hv₁)))

/-- Disjoint subtrees carry no undirected `SimpleGraph.fromRel arc` edge between them. -/
private theorem no_adj_of_disjoint_arcSubtree [Fintype V] {arc : V → V → Prop} {v₁ v₂ : V}
    (hd : Disjoint (arcSubtree arc v₁) (arcSubtree arc v₂))
    {x y : V} (hx : x ∈ arcSubtree arc v₁) (hy : y ∈ arcSubtree arc v₂) :
    ¬(SimpleGraph.fromRel arc).Adj x y := fun hadj => by
  rcases (fromRel_adj ..).mp hadj with ⟨-, hxy | hyx⟩
  · exact Finset.disjoint_left.mp hd (mem_arcSubtree.mpr ((mem_arcSubtree.mp hx).tail hxy)) hy
  · exact Finset.disjoint_left.mp hd hx (mem_arcSubtree.mpr ((mem_arcSubtree.mp hy).tail hyx))

/-- Independent-set count factors over any family of subsets of pairwise disjoint `arcSubtree`s. -/
private theorem card_indepPowerset_biUnion_sub_arcSubtree [Fintype V] [DecidableEq V]
    {arc : V → V → Prop} [DecidableRel (SimpleGraph.fromRel arc).Adj]
    (s : Finset V) (f : V → Finset V) (hsub : ∀ v ∈ s, f v ⊆ arcSubtree arc v)
    (hdisj : (s : Set V).PairwiseDisjoint (arcSubtree arc)) :
    (indepPowerset (SimpleGraph.fromRel arc) (s.biUnion f)).card =
      ∏ v ∈ s, (indepPowerset (SimpleGraph.fromRel arc) (f v)).card :=
  card_indepPowerset_biUnion s f
    (fun v₁ hv₁ v₂ hv₂ hne => Disjoint.mono (hsub v₁ hv₁) (hsub v₂ hv₂) (hdisj hv₁ hv₂ hne))
    fun v₁ hv₁ v₂ hv₂ hne _ hx _ hy =>
      no_adj_of_disjoint_arcSubtree (hdisj hv₁ hv₂ hne) (hsub v₁ hv₁ hx) (hsub v₂ hv₂ hy)

open Classical in
/-- No vertex lies inside the union of its own children's subtrees. -/
private theorem notMem_biUnion_arcSubtree_kids [Fintype V] {arc : V → V → Prop} {rk : V → ℕ}
    (hrank : ∀ ⦃u w⦄, arc u w → rk u < rk w) (u : V) :
    u ∉ (arcKids arc u).biUnion (arcSubtree arc) := fun hmem => by
  obtain ⟨v, hv, huv⟩ := Finset.mem_biUnion.mp hmem
  exact absurd (rk_le_of_reflTransGen hrank (mem_arcSubtree.mp huv))
    (not_le_of_gt (hrank (mem_arcKids.mp hv)))

open Classical in
/-- Subtree decomposition: `arcSubtree arc u` is `u` inserted into the union of child subtrees. -/
private theorem arcSubtree_eq_insert_biUnion [Fintype V] (arc : V → V → Prop) (u : V) :
    arcSubtree arc u = insert u ((arcKids arc u).biUnion (arcSubtree arc)) := by
  ext z
  rw [mem_arcSubtree, Finset.mem_insert, Finset.mem_biUnion,
    Relation.reflTransGen_iff_eq_or_transGen, Relation.TransGen.head'_iff]
  simp only [mem_arcKids, mem_arcSubtree, eq_comm]

open Classical in
/-- No vertex is adjacent in `SimpleGraph.fromRel arc` to a proper descendant of a child. -/
private theorem not_adj_grandchild [Fintype V] {arc : V → V → Prop} {rk : V → ℕ}
    (hrank : ∀ ⦃u w⦄, arc u w → rk u < rk w) (hin : ∀ w, {u | arc u w}.Subsingleton)
    {u v z : V} (hv : v ∈ arcKids arc u)
    (hz : z ∈ (arcKids arc v).biUnion (arcSubtree arc)) :
    ¬(SimpleGraph.fromRel arc).Adj u z := fun hadj => by
  obtain ⟨w, hw, hwz⟩ := Finset.mem_biUnion.mp hz
  have hlt : rk v < rk z := (hrank (mem_arcKids.mp hw)).trans_le
    (rk_le_of_reflTransGen hrank (mem_arcSubtree.mp hwz))
  rcases (fromRel_adj ..).mp hadj with ⟨-, huz | hzu⟩
  · exact Finset.disjoint_left.mp
      (arcSubtree_pairwiseDisjoint_kids hrank hin u hv (mem_arcKids.mpr huz)
        fun h => hlt.ne (congrArg rk h))
      (mem_arcSubtree.mpr ((mem_arcSubtree.mp hwz).head (mem_arcKids.mp hw)))
      (mem_arcSubtree.mpr .refl)
  · exact absurd (hrank hzu) (not_lt_of_gt ((hrank (mem_arcKids.mp hv)).trans hlt))

/-- Independent sets omitting `u` factor as the product of child subtree counts. -/
private theorem subUnchosenCount_eq_prod [Fintype V] {arc : V → V → Prop} {rk : V → ℕ}
    (hrank : ∀ ⦃u w⦄, arc u w → rk u < rk w) (hin : ∀ w, {u | arc u w}.Subsingleton) (u : V) :
    subUnchosenCount arc u = ∏ v ∈ arcKids arc u, subIndepCount arc v := by
  classical
  exact card_indepPowerset_biUnion_sub_arcSubtree (arcKids arc u) (arcSubtree arc)
    (fun _ _ => Finset.Subset.refl _) (arcSubtree_pairwiseDisjoint_kids hrank hin u)

open Classical in
/-- Independent sets in `arcSubtree arc u` containing `u` biject with independent sets in the
grandchild forest `⋃_{v ∈ kids u} (kids v).biUnion sub`. -/
private theorem card_indepPowerset_mem_root [Fintype V] {arc : V → V → Prop} {rk : V → ℕ}
    (hrank : ∀ ⦃u w⦄, arc u w → rk u < rk w) (hin : ∀ w, {u | arc u w}.Subsingleton) (u : V) :
    ((indepPowerset (SimpleGraph.fromRel arc)
        (insert u ((arcKids arc u).biUnion (arcSubtree arc)))).filter fun I => u ∈ I).card =
      ∏ v ∈ arcKids arc u, subUnchosenCount arc v := by
  let grand (v : V) : Finset V := (arcKids arc v).biUnion (arcSubtree arc)
  have hgrand_sub (v : V) : grand v ⊆ arcSubtree arc v := fun _ hz =>
    (arcSubtree_eq_insert_biUnion arc v).symm ▸ Finset.mem_insert_of_mem hz
  have hGsub_B : (arcKids arc u).biUnion grand ⊆ (arcKids arc u).biUnion (arcSubtree arc) :=
    Finset.biUnion_mono fun v _ => hgrand_sub v
  change _ = ∏ v ∈ arcKids arc u, (indepPowerset (SimpleGraph.fromRel arc) (grand v)).card
  rw [← card_indepPowerset_biUnion_sub_arcSubtree (arcKids arc u) grand (fun v _ => hgrand_sub v)
    (arcSubtree_pairwiseDisjoint_kids hrank hin u)]
  refine Finset.card_bij (fun I _ => I.erase u) ?_ ?_ ?_
  · intro I hI
    obtain ⟨⟨hIsub, hIind⟩, huI⟩ := by
      simpa only [Finset.mem_filter, mem_indepPowerset] using hI
    refine mem_indepPowerset.mpr ⟨fun z hz => ?_, fun x hx y hy =>
      hIind x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)⟩
    obtain ⟨v, hv, hzv⟩ := Finset.mem_biUnion.mp ((Finset.subset_insert_iff.mp hIsub) hz)
    rw [arcSubtree_eq_insert_biUnion] at hzv
    rcases Finset.mem_insert.mp hzv with rfl | hz_grand
    · have hvk : arc u z := mem_arcKids.mp hv
      exact absurd ((fromRel_adj ..).mpr ⟨fun h => (hrank hvk).ne (congrArg rk h), Or.inl hvk⟩)
        (hIind u huI z (Finset.mem_of_mem_erase hz))
    · exact Finset.mem_biUnion.mpr ⟨v, hv, hz_grand⟩
  · intro I₁ h1 I₂ h2 heq
    rw [← Finset.insert_erase (Finset.mem_filter.mp h1).2,
      ← Finset.insert_erase (Finset.mem_filter.mp h2).2, heq]
  · intro J hJ
    obtain ⟨hJsub, hJind⟩ := mem_indepPowerset.mp hJ
    have huJ : u ∉ J := fun huJ => notMem_biUnion_arcSubtree_kids hrank u (hGsub_B (hJsub huJ))
    refine ⟨insert u J, Finset.mem_filter.mpr ⟨mem_indepPowerset.mpr
      ⟨Finset.insert_subset_insert u (hJsub.trans hGsub_B), fun x hx y hy hadj => ?_⟩,
      Finset.mem_insert_self u J⟩, Finset.erase_insert huJ⟩
    rcases Finset.mem_insert.mp hx with rfl | hxJ <;>
      rcases Finset.mem_insert.mp hy with rfl | hyJ
    · exact (SimpleGraph.fromRel arc).ne_of_adj hadj rfl
    · obtain ⟨v, hv, hyv⟩ := Finset.mem_biUnion.mp (hJsub hyJ)
      exact not_adj_grandchild hrank hin hv hyv hadj
    · obtain ⟨v, hv, hxv⟩ := Finset.mem_biUnion.mp (hJsub hxJ)
      exact not_adj_grandchild hrank hin hv hxv hadj.symm
    · exact hJind x hxJ y hyJ hadj

/-- Tree-DP recurrence: `subIndepCount arc u = subUnchosenCount arc u + ∏ v ∈ kids u, i₀(v)`. -/
private theorem subIndepCount_eq [Fintype V] {arc : V → V → Prop} {rk : V → ℕ}
    (hrank : ∀ ⦃u w⦄, arc u w → rk u < rk w) (hin : ∀ w, {u | arc u w}.Subsingleton) (u : V) :
    subIndepCount arc u =
      subUnchosenCount arc u + ∏ v ∈ arcKids arc u, subUnchosenCount arc v := by
  classical
  rw [subIndepCount, arcSubtree_eq_insert_biUnion,
    ← Finset.card_filter_add_card_filter_not (p := fun I => u ∉ I)]
  congr 1
  · refine congrArg Finset.card (Finset.ext fun I => ?_)
    simp only [Finset.mem_filter, mem_indepPowerset, Finset.subset_insert_iff]
    refine ⟨fun ⟨⟨hsub, hind⟩, hnu⟩ => ⟨Finset.erase_eq_of_notMem hnu ▸ hsub, hind⟩,
      fun ⟨hsub, hind⟩ => ⟨⟨(Finset.erase_subset u I).trans hsub, hind⟩,
        fun huI => notMem_biUnion_arcSubtree_kids hrank u (hsub huI)⟩⟩
  · simpa only [not_not] using card_indepPowerset_mem_root hrank hin u

/-- Every subtree has at least one independent set (`∅`). -/
private theorem subIndepCount_pos [Fintype V] (arc : V → V → Prop) (u : V) :
    0 < subIndepCount arc u := by
  classical
  exact Finset.card_pos.mpr ⟨∅, by simp⟩

/-- Vertex-count recurrence for subtrees: `|sub u| = 1 + ∑ v ∈ kids u, |sub v|`. -/
private theorem card_arcSubtree_eq [Fintype V] {arc : V → V → Prop} {rk : V → ℕ}
    (hrank : ∀ ⦃u w⦄, arc u w → rk u < rk w) (hin : ∀ w, {u | arc u w}.Subsingleton) (u : V) :
    (arcSubtree arc u).card = 1 + ∑ v ∈ arcKids arc u, (arcSubtree arc v).card := by
  classical
  rw [arcSubtree_eq_insert_biUnion,
    Finset.card_insert_of_notMem (notMem_biUnion_arcSubtree_kids hrank u),
    Finset.card_biUnion (arcSubtree_pairwiseDisjoint_kids hrank hin u), Nat.add_comm]

/-- Edge-count recurrence for subtrees: `subEdges u = |kids u| + ∑ v ∈ kids u, subEdges v`. -/
private theorem subEdges_eq [Fintype V] {arc : V → V → Prop} {rk : V → ℕ}
    (hrank : ∀ ⦃u w⦄, arc u w → rk u < rk w) (hin : ∀ w, {u | arc u w}.Subsingleton) (u : V) :
    subEdges arc u = (arcKids arc u).card + ∑ v ∈ arcKids arc u, subEdges arc v := by
  classical
  dsimp only [subEdges]
  conv_lhs => rw [arcSubtree_eq_insert_biUnion]
  rw [Finset.sum_insert (notMem_biUnion_arcSubtree_kids hrank u),
    Finset.sum_biUnion (arcSubtree_pairwiseDisjoint_kids hrank hin u)]

/-- Real-valued factorization of `subIndepCount` via child ratios `subRootRatio`. -/
private theorem subIndepCount_cast_eq [Fintype V] {arc : V → V → Prop} {rk : V → ℕ}
    (hrank : ∀ ⦃u w⦄, arc u w → rk u < rk w) (hin : ∀ w, {u | arc u w}.Subsingleton) (u : V) :
    (subIndepCount arc u : ℝ) =
      (∏ v ∈ arcKids arc u, (subIndepCount arc v : ℝ)) *
        (1 + ∏ v ∈ arcKids arc u, subRootRatio arc v) := by
  have h1 : (subUnchosenCount arc u : ℝ) = ∏ v ∈ arcKids arc u, (subIndepCount arc v : ℝ) := by
    exact_mod_cast subUnchosenCount_eq_prod hrank hin u
  have h2 : (∏ v ∈ arcKids arc u, (subUnchosenCount arc v : ℝ)) =
      (∏ v ∈ arcKids arc u, (subIndepCount arc v : ℝ)) *
        (∏ v ∈ arcKids arc u, subRootRatio arc v) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ =>
      (mul_div_cancel₀ _ (Nat.cast_pos.mpr (subIndepCount_pos arc v)).ne').symm
  have hcast : (subIndepCount arc u : ℝ) =
      (subUnchosenCount arc u : ℝ) + ∏ v ∈ arcKids arc u, (subUnchosenCount arc v : ℝ) := by
    exact_mod_cast subIndepCount_eq hrank hin u
  rw [hcast, h1, h2]
  ring

/-- Ratio recurrence `p(u) = 1 / (1 + ∏_{v ∈ kids u} p(v))`. -/
private theorem subRootRatio_eq [Fintype V] {arc : V → V → Prop} {rk : V → ℕ}
    (hrank : ∀ ⦃u w⦄, arc u w → rk u < rk w) (hin : ∀ w, {u | arc u w}.Subsingleton) (u : V) :
    subRootRatio arc u = 1 / (1 + ∏ v ∈ arcKids arc u, subRootRatio arc v) := by
  have h1 : (subUnchosenCount arc u : ℝ) = ∏ v ∈ arcKids arc u, (subIndepCount arc v : ℝ) := by
    exact_mod_cast subUnchosenCount_eq_prod hrank hin u
  have hne : (∏ v ∈ arcKids arc u, (subIndepCount arc v : ℝ)) ≠ 0 :=
    (Finset.prod_pos fun v _ => Nat.cast_pos.mpr (subIndepCount_pos arc v)).ne'
  rw [subRootRatio, h1, subIndepCount_cast_eq hrank hin u, div_mul_eq_div_div, div_self hne]

/-- Log-count recurrence `log₂ i(T_u) = ∑_{v ∈ kids u} log₂ i(T_v) + log₂ (1 + ∏ p(v))`. -/
private theorem logb_subIndepCount_eq [Fintype V] {arc : V → V → Prop} {rk : V → ℕ}
    (hrank : ∀ ⦃u w⦄, arc u w → rk u < rk w) (hin : ∀ w, {u | arc u w}.Subsingleton) (u : V) :
    Real.logb 2 (subIndepCount arc u : ℝ) =
      (∑ v ∈ arcKids arc u, Real.logb 2 (subIndepCount arc v : ℝ)) +
        Real.logb 2 (1 + ∏ v ∈ arcKids arc u, subRootRatio arc v) := by
  have hprod_ne : (∏ v ∈ arcKids arc u, (subIndepCount arc v : ℝ)) ≠ 0 :=
    (Finset.prod_pos fun v _ => Nat.cast_pos.mpr (subIndepCount_pos arc v)).ne'
  have h1p_ne : (1 + ∏ v ∈ arcKids arc u, subRootRatio arc v) ≠ 0 := by
    have : 0 ≤ ∏ v ∈ arcKids arc u, subRootRatio arc v :=
      Finset.prod_nonneg fun v _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    linarith
  rw [subIndepCount_cast_eq hrank hin u, Real.logb_mul hprod_ne h1p_ne,
    Real.logb_prod _ _ fun v _ => (Nat.cast_pos.mpr (subIndepCount_pos arc v)).ne']

/-- When `s` has at most `2` elements with `p v ∈ [1 / 2, 4 / 5]`, the updated ratio
`1 / (1 + ∏ v ∈ s, p v)` remains in `[1 / 2, 4 / 5]`. -/
private theorem one_div_one_add_prod_mem_Icc {s : Finset V} {p : V → ℝ}
    (hs : s.card ≤ 2) (hp : ∀ v ∈ s, 1 / 2 ≤ p v ∧ p v ≤ 4 / 5) :
    1 / 2 ≤ 1 / (1 + ∏ v ∈ s, p v) ∧ 1 / (1 + ∏ v ∈ s, p v) ≤ 4 / 5 := by
  have hlo : (1 / 2 : ℝ) ^ s.card ≤ ∏ v ∈ s, p v := by
    simpa only [Finset.prod_const] using
      Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun v hv => (hp v hv).1
  have hhi : ∏ v ∈ s, p v ≤ 1 :=
    Finset.prod_le_one₀ (fun v hv => by linarith [(hp v hv).1])
      fun v hv => by linarith [(hp v hv).2]
  have hpow : (1 / 2 : ℝ) ^ 2 ≤ (1 / 2 : ℝ) ^ s.card :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
  have hpos : 0 < 1 + ∏ v ∈ s, p v := by linarith
  exact ⟨(le_div_iff₀ hpos).mpr (by linarith), (div_le_iff₀ hpos).mpr (by linarith)⟩

/-- `Finset`-indexed internal-vertex potential step for `s.card ≤ 2`. -/
private theorem step_finset_le_two {s : Finset V} {p : V → ℝ}
    (hs : s.card ≤ 2) (hp : ∀ v ∈ s, 1 / 2 ≤ p v ∧ p v ≤ 4 / 5) :
    Real.logb 2 (1 + ∏ v ∈ s, p v) + treePot (1 / (1 + ∏ v ∈ s, p v)) -
        ∑ v ∈ s, treePot (p v) ≤
      1 - (53 / 200 : ℝ) * (s.card : ℝ) := by
  classical
  rcases show s.card = 0 ∨ s.card = 1 ∨ s.card = 2 by omega with h | h | h
  · obtain rfl := Finset.card_eq_zero.mp h
    norm_num [treePot]
  · obtain ⟨v₁, rfl⟩ := Finset.card_eq_one.mp h
    simpa using step_one_child (hp v₁ (by simp)).1 (hp v₁ (by simp)).2
  · obtain ⟨v₁, v₂, hne, rfl⟩ := Finset.card_eq_two.mp h
    have := step_two_children (hp v₁ (by simp)).1 (hp v₁ (by simp)).2
      (hp v₂ (by simp)).1 (hp v₂ (by simp)).2
    rw [Finset.prod_pair hne, Finset.sum_pair hne, Finset.card_pair hne]
    cast_linarith

/-- `Finset`-indexed root potential step for `s.card ≤ 3`. -/
private theorem root_finset_le_three {s : Finset V} {p : V → ℝ}
    (hs : s.card ≤ 3) (hp : ∀ v ∈ s, 1 / 2 ≤ p v ∧ p v ≤ 4 / 5) :
    Real.logb 2 (1 + ∏ v ∈ s, p v) + (if s.Nonempty then (33 / 1000 : ℝ) else 0) -
        ∑ v ∈ s, treePot (p v) ≤
      1 - (53 / 200 : ℝ) * (s.card : ℝ) := by
  classical
  rcases show s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3 by omega with h | h | h | h
  · obtain rfl := Finset.card_eq_zero.mp h
    norm_num
  · obtain ⟨v₁, rfl⟩ := Finset.card_eq_one.mp h
    have := root_one_child (hp v₁ (by simp)).1 (hp v₁ (by simp)).2
    simp only [Finset.prod_singleton, Finset.sum_singleton, Finset.card_singleton,
      Finset.singleton_nonempty, ↓reduceIte, Nat.cast_one]
    linarith
  · obtain ⟨v₁, v₂, hne, rfl⟩ := Finset.card_eq_two.mp h
    have := root_two_children (hp v₁ (by simp)).1 (hp v₁ (by simp)).2
      (hp v₂ (by simp)).1 (hp v₂ (by simp)).2
    simp only [Finset.prod_pair hne, Finset.sum_pair hne, Finset.card_pair hne,
      Finset.insert_nonempty, ↓reduceIte]
    cast_linarith
  · obtain ⟨v₁, v₂, v₃, hne12, hne13, hne23, rfl⟩ := Finset.card_eq_three.mp h
    have hnot1 : v₁ ∉ ({v₂, v₃} : Finset V) := by simp [hne12, hne13]
    have := root_three_children (hp v₁ (by simp)).1 (hp v₁ (by simp)).2
      (hp v₂ (by simp)).1 (hp v₂ (by simp)).2 (hp v₃ (by simp)).1 (hp v₃ (by simp)).2
    simp only [Finset.prod_insert hnot1, Finset.prod_pair hne23, Finset.sum_insert hnot1,
      Finset.sum_pair hne23, Finset.card_insert_of_notMem hnot1, Finset.card_pair hne23,
      Finset.insert_nonempty, ↓reduceIte, ← mul_assoc]
    cast_linarith

/-- Propagates the subtree entropy bound from children `arcKids arc u` to `u` given a local
potential step `hstep`. Shared between internal vertices and roots. -/
private theorem logb_subIndepCount_le_of_step [Fintype V] {arc : V → V → Prop} {rk : V → ℕ}
    (hrank : ∀ ⦃u w⦄, arc u w → rk u < rk w) (hin : ∀ w, {u | arc u w}.Subsingleton)
    {u : V} {δ : ℝ}
    (hchild : ∀ v ∈ arcKids arc u,
      Real.logb 2 (subIndepCount arc v : ℝ) ≤
        ((arcSubtree arc v).card : ℝ) - (53 / 200 : ℝ) * (subEdges arc v : ℝ) -
          treePot (subRootRatio arc v))
    (hstep : Real.logb 2 (1 + ∏ v ∈ arcKids arc u, subRootRatio arc v) + δ -
        ∑ v ∈ arcKids arc u, treePot (subRootRatio arc v) ≤
      1 - (53 / 200 : ℝ) * ((arcKids arc u).card : ℝ)) :
    Real.logb 2 (subIndepCount arc u : ℝ) ≤
      ((arcSubtree arc u).card : ℝ) - (53 / 200 : ℝ) * (subEdges arc u : ℝ) - δ := by
  have hsum := Finset.sum_le_sum hchild
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  rw [logb_subIndepCount_eq hrank hin u]
  cast_linarith [card_arcSubtree_eq hrank hin u, subEdges_eq hrank hin u]

/-- Bottom-up Tree-DP invariant: every internal vertex `u` satisfies `p(T_u) ∈ [1 / 2, 4 / 5]`
and the quadratic-potential entropy bound. -/
private theorem treeDP_internal_bound [Fintype V] {arc : V → V → Prop} {rk : V → ℕ}
    (hrank : ∀ ⦃u w⦄, arc u w → rk u < rk w) (hin : ∀ w, {u | arc u w}.Subsingleton)
    (hout_int : ∀ w, (∃ u, arc u w) → (arcKids arc w).card ≤ 2)
    (u : V) (hin_u : ∃ w, arc w u) :
    (1 / 2 ≤ subRootRatio arc u ∧ subRootRatio arc u ≤ 4 / 5) ∧
      Real.logb 2 (subIndepCount arc u : ℝ) ≤
        ((arcSubtree arc u).card : ℝ) - (53 / 200 : ℝ) * (subEdges arc u : ℝ) -
          treePot (subRootRatio arc u) := by
  let M_rk : ℕ := Finset.univ.sup rk
  induction u using (_root_.measure fun v => M_rk - rk v).wf.induction
  rename_i u ih
  have hchild (v : V) (hv : v ∈ arcKids arc u) :=
    ih v (show M_rk - rk v < M_rk - rk u by
      have := hrank (mem_arcKids.mp hv)
      have := Finset.le_sup (f := rk) (Finset.mem_univ v)
      dsimp only [M_rk]
      omega) ⟨u, mem_arcKids.mp hv⟩
  have hrat := subRootRatio_eq hrank hin u
  refine ⟨hrat ▸ one_div_one_add_prod_mem_Icc (hout_int u hin_u) (fun v hv => (hchild v hv).1),
    logb_subIndepCount_le_of_step hrank hin (fun v hv => (hchild v hv).2)
      (hrat ▸ step_finset_le_two (hout_int u hin_u) fun v hv => (hchild v hv).1)⟩

/-- Active-root entropy bound discharging the `33 / 1000` penalty at each root `r` of
out-degree at most `3`. -/
private theorem treeDP_root_bound [Fintype V] {arc : V → V → Prop} {rk : V → ℕ}
    (hrank : ∀ ⦃u w⦄, arc u w → rk u < rk w) (hin : ∀ w, {u | arc u w}.Subsingleton)
    (hout_int : ∀ w, (∃ u, arc u w) → (arcKids arc w).card ≤ 2)
    (hout_root : ∀ r, (¬∃ u, arc u r) → (arcKids arc r).card ≤ 3)
    (r : V) (hr : ¬∃ u, arc u r) :
    Real.logb 2 (subIndepCount arc r : ℝ) ≤
      ((arcSubtree arc r).card : ℝ) - (53 / 200 : ℝ) * (subEdges arc r : ℝ) -
        if (arcKids arc r).Nonempty then (33 / 1000 : ℝ) else 0 := by
  have hchild (v : V) (hv : v ∈ arcKids arc r) :=
    treeDP_internal_bound hrank hin hout_int v ⟨r, mem_arcKids.mp hv⟩
  exact logb_subIndepCount_le_of_step hrank hin (fun v hv => (hchild v hv).2)
    (root_finset_le_three (hout_root r hr) fun v hv => (hchild v hv).1)

/-- Core bounded-degree Tree-DP theorem on `SimpleGraph.fromRel arc`. -/
private theorem logb_indepSetCount_fromRel_le_core [Fintype V] {arc : V → V → Prop}
    [DecidableRel arc] {rk : V → ℕ}
    (hrank : ∀ ⦃u w⦄, arc u w → rk u < rk w) (hin : ∀ w, {u | arc u w}.Subsingleton)
    (hout_int : ∀ w, (∃ u, arc u w) → (Finset.univ.filter (arc w ·)).card ≤ 2)
    (hout_root : ∀ r, (¬∃ u, arc u r) → (Finset.univ.filter (arc r ·)).card ≤ 3) :
    Real.logb 2 ((SimpleGraph.fromRel arc).indepSetCount : ℝ) ≤
      (Fintype.card V : ℝ) -
        (53 / 200 : ℝ) * ∑ w : V, ((Finset.univ.filter (arc w ·)).card : ℝ) -
        (33 / 1000 : ℝ) *
          ((Finset.univ.filter fun r => (¬∃ u, arc u r) ∧ ∃ v, arc r v).card : ℝ) := by
  classical
  have hkids_eq (w : V) : Finset.univ.filter (arc w ·) = arcKids arc w := by ext v; simp
  simp_rw [hkids_eq] at hout_int hout_root ⊢
  let roots : Finset V := Finset.univ.filter fun r => ¬∃ u, arc u r
  have hroots_disj : (roots : Set V).PairwiseDisjoint (arcSubtree arc) :=
    arcSubtree_pairwiseDisjoint hrank hin fun _ _ _ hr₂ hne h =>
      h.cases_tail.elim (fun heq => hne heq.symm)
        fun ⟨w, _, hwr⟩ => (Finset.mem_filter.mp hr₂).2 ⟨w, hwr⟩
  have huniv_eq : (Finset.univ : Finset V) = roots.biUnion (arcSubtree arc) := by
    ext z
    simpa [roots] using exists_root_reaches hrank z
  have hindep_prod :
      (SimpleGraph.fromRel arc).indepSetCount = ∏ r ∈ roots, subIndepCount arc r := by
    rw [← card_indepPowerset_univ (SimpleGraph.fromRel arc), huniv_eq,
      card_indepPowerset_biUnion_sub_arcSubtree roots (arcSubtree arc)
        (fun _ _ => Finset.Subset.refl _) hroots_disj]
    exact Finset.prod_congr rfl fun r _ => congrArg Finset.card (Finset.ext fun _ => by simp)
  have hlog_G : Real.logb 2 ((SimpleGraph.fromRel arc).indepSetCount : ℝ) =
      ∑ r ∈ roots, Real.logb 2 (subIndepCount arc r : ℝ) := by
    rw [hindep_prod, Nat.cast_prod,
      Real.logb_prod _ _ fun v _ => (Nat.cast_pos.mpr (subIndepCount_pos arc v)).ne']
  have hsum_V : (Fintype.card V : ℝ) = ∑ r ∈ roots, ((arcSubtree arc r).card : ℝ) := by
    rw [← Nat.cast_sum, ← Finset.card_univ, huniv_eq, Finset.card_biUnion hroots_disj]
  have hsum_E : (∑ w : V, ((arcKids arc w).card : ℝ)) = ∑ r ∈ roots, (subEdges arc r : ℝ) := by
    rw [← Nat.cast_sum, ← Nat.cast_sum,
      show ∑ w : V, (arcKids arc w).card = ∑ r ∈ roots, subEdges arc r by
        conv_lhs => rw [huniv_eq]
        exact Finset.sum_biUnion hroots_disj]
  have hsum_R :
      ((Finset.univ.filter fun r => (¬∃ u, arc u r) ∧ ∃ v, arc r v).card : ℝ) =
        ∑ r ∈ roots, (if (arcKids arc r).Nonempty then (1 : ℝ) else 0) := by
    rw [Finset.sum_boole]
    congr 2
    ext r
    simp [roots, Finset.Nonempty]
  have hle := Finset.sum_le_sum (s := roots) fun r hr =>
    treeDP_root_bound hrank hin hout_int hout_root r (Finset.mem_filter.mp hr).2
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hlog_G, ← hsum_V, ← hsum_E] at hle
  rw [hsum_R]
  simpa only [Finset.mul_sum, mul_ite, mul_one, mul_zero] using hle

end ArcSubtree

end TreeDP

/-! ### Public out-forest independent-set bounds -/

/-- When `arc` is asymmetric (`rk u < rk w`), the edges of `SimpleGraph.fromRel arc` biject with
the directed pairs `(u, w)` satisfying `arc u w`. -/
private theorem sum_outDeg_eq_ncard_edgeSet [Fintype V] {arc : V → V → Prop} {rk : V → ℕ}
    (hrank : ∀ ⦃u w⦄, arc u w → rk u < rk w) :
    (∑ w : V, {v | arc w v}.ncard) = (SimpleGraph.fromRel arc).edgeSet.ncard := by
  classical
  simp_rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · rintro ⟨u, w⟩ hp
    have huw : arc u w := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
    rw [Set.mem_toFinset, mem_edgeSet, fromRel_adj]
    exact ⟨fun h => (hrank huw).ne (congrArg rk h), Or.inl huw⟩
  · rintro ⟨u₁, w₁⟩ hp₁ ⟨u₂, w₂⟩ hp₂ heq
    have h1 : arc u₁ w₁ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).2
    have h2 : arc u₂ w₂ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).2
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd (hrank h1) (not_lt_of_gt (hrank h2))
  · intro e he
    rw [Set.mem_toFinset] at he
    induction e using Sym2.ind with | _ u w =>
    rw [mem_edgeSet, fromRel_adj] at he
    rcases he.2 with huw | hwu
    · exact ⟨⟨u, w⟩, by simp [huw], rfl⟩
    · exact ⟨⟨w, u⟩, by simp [hwu], Sym2.eq_swap⟩

/-- When every non-root has out-degree at most `2` and every root has out-degree at most `3`,
`arborescenceCappedEdges B` equals `(SimpleGraph.fromRel B.Adj).edgeSet.ncard`. -/
theorem arborescenceCappedEdges_eq_ncard_edgeSet [Finite V] {B : Digraph V} (hB : B.IsBranching)
    (hout_int : ∀ w, (∃ u, B.Adj u w) → {v | B.Adj w v}.ncard ≤ 2)
    (hout_root : ∀ r, (¬∃ u, B.Adj u r) → {v | B.Adj r v}.ncard ≤ 3) :
    arborescenceCappedEdges B = (SimpleGraph.fromRel B.Adj).edgeSet.ncard := by
  classical
  cases nonempty_fintype V
  obtain ⟨rk, hrank⟩ := hB.exists_rank
  rw [arborescenceCappedEdges, finsum_eq_sum_of_fintype, ← sum_outDeg_eq_ncard_edgeSet hrank]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs with hw
  · exact Nat.min_eq_left (hout_int w hw)
  · exact Nat.min_eq_left (hout_root w hw)

/-- **Universal out-forest independent-set bound (arbitrary out-degrees).** For any branching
`B : Digraph V` on a finite vertex type `V`, capping outgoing arcs at `2` on internal vertices and
`3` on roots yields:
`Real.logb 2 i(fromRel B.Adj) ≤ |V| - (53 / 200) * cappedEdges - (33 / 1000) * |activeRoots|`. -/
theorem logb_indepSetCount_fromRel_le_capped [Finite V] {B : Digraph V} (hB : B.IsBranching) :
    Real.logb 2 ((SimpleGraph.fromRel B.Adj).indepSetCount : ℝ) ≤
      (Nat.card V : ℝ) - (53 / 200 : ℝ) * (arborescenceCappedEdges B : ℝ) -
        (33 / 1000 : ℝ) * ((arborescenceActiveRoots B).ncard : ℝ) := by
  classical
  cases nonempty_fintype V
  obtain ⟨rk, hrank⟩ := hB.exists_rank
  let cap (w : V) : ℕ := min {v | B.Adj w v}.ncard (if ∃ u, B.Adj u w then 2 else 3)
  choose chosen hchosen_sub hchosen_card using fun w : V =>
    Finset.exists_subset_card_eq
      (by simp [cap, Set.ncard_eq_toFinset_card'] :
        cap w ≤ (Finset.univ.filter (B.Adj w ·)).card)
  let arc' (u w : V) : Prop := w ∈ chosen u
  have harc'_imp : ∀ ⦃u w⦄, arc' u w → B.Adj u w := fun u _ hw =>
    (Finset.mem_filter.mp (hchosen_sub u hw)).2
  have hkids' (w : V) : Finset.univ.filter (arc' w ·) = chosen w := by ext v; simp [arc']
  have hcore := logb_indepSetCount_fromRel_le_core (arc := arc') (rk := rk)
    (fun _ _ h => hrank (harc'_imp h))
    (fun _ _ hu₁ _ hu₂ => hB.in_unique (harc'_imp hu₁) (harc'_imp hu₂))
    (fun w ⟨u, huw⟩ => by
      rw [hkids', hchosen_card]
      dsimp only [cap]
      rw [ite_eq_left ⟨u, harc'_imp huw⟩]
      exact Nat.min_le_right _ _)
    (fun r _ => by rw [hkids', hchosen_card]; dsimp only [cap]; split_ifs <;> omega)
  have hG_le : SimpleGraph.fromRel arc' ≤ SimpleGraph.fromRel B.Adj := fun _ _ h =>
    let ⟨hne, hadj⟩ := (fromRel_adj ..).mp h
    (fromRel_adj ..).mpr ⟨hne, hadj.imp (harc'_imp ·) (harc'_imp ·)⟩
  have hlog_mono : Real.logb 2 ((SimpleGraph.fromRel B.Adj).indepSetCount : ℝ) ≤
      Real.logb 2 ((SimpleGraph.fromRel arc').indepSetCount : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num)
      (Nat.cast_pos.mpr (SimpleGraph.fromRel B.Adj).indepSetCount_pos)
      (by exact_mod_cast indepSetCount_anti hG_le)
  have hE : (∑ w : V, ((Finset.univ.filter (arc' w ·)).card : ℝ)) =
      (arborescenceCappedEdges B : ℝ) := by
    simp_rw [hkids', hchosen_card]
    rw [arborescenceCappedEdges, finsum_eq_sum_of_fintype, Nat.cast_sum]
    exact Finset.sum_congr rfl fun _ _ => by dsimp only [cap]; split_ifs <;> rfl
  have hR : (arborescenceActiveRoots B).ncard ≤
      (Finset.univ.filter fun r => (¬∃ u, arc' u r) ∧ ∃ v, arc' r v).card := by
    rw [← ncard_coe_finset]
    refine ncard_le_ncard (fun r ⟨hno_in, v, hrv⟩ => Finset.mem_filter.mpr
      ⟨Finset.mem_univ r, fun ⟨u, hur⟩ => hno_in ⟨u, harc'_imp hur⟩, Finset.card_pos.mp ?_⟩)
      (toFinite _)
    rw [hchosen_card]
    have h1 : 1 ≤ {v | B.Adj r v}.ncard := (ncard_pos (toFinite _)).mpr ⟨v, hrv⟩
    dsimp only [cap]
    rw [ite_eq_right hno_in]
    omega
  rw [Nat.card_eq_fintype_card]
  rw [hE] at hcore
  cast_linarith

/-- **Bounded-out-degree out-forest independent-set bound.** When internal vertices have out-degree
at most `2` and roots have out-degree at most `3`,
`Real.logb 2 i(fromRel B.Adj) ≤ |V| - (53 / 200) * |E| - (33 / 1000) * |activeRoots|`. -/
theorem logb_indepSetCount_fromRel_le [Finite V] {B : Digraph V} (hB : B.IsBranching)
    (hout_int : ∀ w, (∃ u, B.Adj u w) → {v | B.Adj w v}.ncard ≤ 2)
    (hout_root : ∀ r, (¬∃ u, B.Adj u r) → {v | B.Adj r v}.ncard ≤ 3) :
    Real.logb 2 ((SimpleGraph.fromRel B.Adj).indepSetCount : ℝ) ≤
      (Nat.card V : ℝ) - (53 / 200 : ℝ) * ((SimpleGraph.fromRel B.Adj).edgeSet.ncard : ℝ) -
        (33 / 1000 : ℝ) * ((arborescenceActiveRoots B).ncard : ℝ) := by
  rw [← arborescenceCappedEdges_eq_ncard_edgeSet hB hout_int hout_root]
  exact logb_indepSetCount_fromRel_le_capped hB

/-- Exponential (`2 ^ ·`) form of `logb_indepSetCount_fromRel_le`. -/
theorem indepSetCount_fromRel_le_rpow [Finite V] {B : Digraph V} (hB : B.IsBranching)
    (hout_int : ∀ w, (∃ u, B.Adj u w) → {v | B.Adj w v}.ncard ≤ 2)
    (hout_root : ∀ r, (¬∃ u, B.Adj u r) → {v | B.Adj r v}.ncard ≤ 3) :
    ((SimpleGraph.fromRel B.Adj).indepSetCount : ℝ) ≤
      (2 : ℝ) ^ ((Nat.card V : ℝ) -
        (53 / 200 : ℝ) * ((SimpleGraph.fromRel B.Adj).edgeSet.ncard : ℝ) -
        (33 / 1000 : ℝ) * ((arborescenceActiveRoots B).ncard : ℝ)) := by
  have hpos : (0 : ℝ) < ((SimpleGraph.fromRel B.Adj).indepSetCount : ℝ) :=
    Nat.cast_pos.mpr (SimpleGraph.fromRel B.Adj).indepSetCount_pos
  real_log [Real.logb, logb_indepSetCount_fromRel_le hB hout_int hout_root]

end Cslib.ForMathlib.SimpleGraph
