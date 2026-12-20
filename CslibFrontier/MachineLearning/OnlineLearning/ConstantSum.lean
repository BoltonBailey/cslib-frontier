/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Minimax.Value
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import CslibFrontier.Foundations.Analysis.Convex.StdSimplex
import CslibFrontier.MachineLearning.OnlineLearning.ZeroSum
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Linarith

/-!
# External regret in constant-sum games and the online-learning minimax proof

This module formalizes [BlumMansour2007AGT, §4.4.1–§4.4.2, pp. 88–90], reusing
`Cslib.Probability.IsMinimaxValue` and `Cslib.MachineLearning.OnlineLearning.Experts.averageProb`
from `ZeroSum.lean`:

* **Value duality in constant-sum games** (`isMinimaxValue_swap_of_add_eq` —
  [BlumMansour2007AGT, §4.4.2, p. 89]):
  If two players' loss matrices `s₁, s₂ : I → J → ℝ` satisfy `∀ i j, s₁ i j + s₂ i j = c` and `s₁`
  has minimax value `v₁`, then player 2's transposed loss matrix `Function.swap s₂` has minimax
  value `c - v₁`.
* **Theorem 4.9 — Average loss against an arbitrary opponent**
  (`average_loss_le_of_isMinimaxValue`, `constantSum_col_average_loss_le`,
  `constantSum_average_loss_mem_Icc` — [BlumMansour2007AGT, §4.4.2, Theorem 4.9, p. 89]):
  In any finite matrix game `M` with minimax value `v`, a row learner achieving external regret at
  most `R` over `T > 0` rounds incurs average expected loss at most `v + R / T` against *every*
  sequence `q` of mixed opponent strategies (not only best-response play). Symmetrically, in a
  constant-sum game `s₁ + s₂ = c`, a column learner with external regret at most `R` incurs average
  expected loss at most `(c - v₁) + R / T`, and when both players achieve external regrets `R₁` and
  `R₂` simultaneously, player 1's average expected loss lies in `[v₁ - R₂ / T, v₁ + R₁ / T]`.
* **§4.4.2 — Coupled no-regret proof of von Neumann's minimax theorem**
  (`ciSup_ciInf_eq_ciInf_ciSup`, `isMinimaxValue_ciInf_ciSup` — [BlumMansour2007AGT, §4.4.2,
  pp. 89–90]):
  Running two horizon-`T` multiplicative-weights learners (`mw_regret_le_sqrt_of_mem_Icc`)
  simultaneously against each other on `M` affine-rescaled into `[0, 1]` bounds the gap between
  `v_max^1 = ⨅ p : StdSimplex ℝ I, ⨆ j : J, ∑ i, p.weights i * M i j` and
  `v_min^1 = ⨆ q : StdSimplex ℝ J, ⨅ i : I, ∑ j, q.weights j * M i j` by `O(1 / √T)` for every
  `T ≥ 1`, proving `v_min^1 = v_max^1` (`ciSup_ciInf_eq_ciInf_ciSup`) and, via compactness of
  `StdSimplex ℝ`, `IsMinimaxValue M v_max^1` (`isMinimaxValue_ciInf_ciSup`) without invoking
  `exists_isMinimaxValue` or Sion's theorem.
  *(Source note: the displayed formulas on [BlumMansour2007AGT, p. 89] transpose the outer and
  inner `min`/`max` operators in both `v_min^1` and `v_max^1`, writing `min_{x_1} max_z` and
  `max_{x_2} min_z`; the prose definitions immediately following on p. 89 and the proof on p. 90 use
  `v_min^1 = max_{z ∈ Δ(X_2)} min_{x_1 ∈ X_1} E_{x_2 ~ z}[s_1(x_1, x_2)]` and
  `v_max^1 = min_{z ∈ Δ(X_1)} max_{x_2 ∈ X_2} E_{x_1 ~ z}[s_1(x_1, x_2)]`.)*

## Main results

* `Cslib.MachineLearning.OnlineLearning.Experts.isMinimaxValue_swap_of_add_eq`: player 2's minimax
  value `c - v₁` in a constant-sum game `s₁ + s₂ = c`.
* `Cslib.MachineLearning.OnlineLearning.Experts.average_loss_le_of_isMinimaxValue`,
  `Cslib.MachineLearning.OnlineLearning.Experts.constantSum_col_average_loss_le`,
  `Cslib.MachineLearning.OnlineLearning.Experts.constantSum_average_loss_mem_Icc`:
  [BlumMansour2007AGT, Theorem 4.9 and §4.4.2].
* `Cslib.MachineLearning.OnlineLearning.Experts.ciSup_ciInf_eq_ciInf_ciSup`,
  `Cslib.MachineLearning.OnlineLearning.Experts.isMinimaxValue_ciInf_ciSup`: online-learning proof
  of von Neumann's minimax theorem [BlumMansour2007AGT, §4.4.2].

## References

* [A. Blum and Y. Mansour, *Learning, Regret Minimization, and Equilibria*][BlumMansour2007AGT]
* [J. von Neumann, *Zur Theorie der Gesellschaftsspiele*][vonNeumann1928]
-/

public section

namespace Cslib.MachineLearning.OnlineLearning.Experts

open Finset Function Real Convexity Cslib.Probability

variable {I J : Type*} [Fintype I] [Fintype J]

private theorem sum_mul_sum_comm (p : I → ℝ) (q : J → ℝ) (M : I → J → ℝ) :
    ∑ j, q j * ∑ i, p i * M i j = ∑ i, p i * ∑ j, q j * M i j := by
  sum_ring

private theorem sum_mul_mem_Icc {K : Type*} [Fintype K] {w f : K → ℝ} (hw0 : ∀ k, 0 ≤ w k)
    (hw1 : ∑ k, w k = 1) (hf : ∀ k, f k ∈ Set.Icc (0 : ℝ) 1) :
    ∑ k, w k * f k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sum_nonneg fun k _ => mul_nonneg (hw0 k) (hf k).1,
    (sum_le_sum fun k _ => mul_le_of_le_one_right (hw0 k) (hf k).2).trans_eq hw1⟩

/-! ### Constant-sum value duality and Theorem 4.9 -/

/-- If `s₁` and `s₂` sum to `c` on every outcome and `s₁` has minimax value `v₁`, then player 2's
transposed loss matrix `Function.swap s₂` has minimax value `c - v₁`
[BlumMansour2007AGT, §4.4.2, p. 89]. -/
theorem isMinimaxValue_swap_of_add_eq {s₁ s₂ : I → J → ℝ} {c v₁ : ℝ}
    (hcs : ∀ i j, s₁ i j + s₂ i j = c) (hv₁ : IsMinimaxValue s₁ v₁) :
    IsMinimaxValue (swap s₂) (c - v₁) := by
  have hsub (i : I) (j : J) : s₂ i j = c - s₁ i j := eq_sub_of_add_eq' (hcs i j)
  obtain ⟨⟨p, hp⟩, q, hq⟩ := hv₁
  refine ⟨⟨q, fun i => ?_⟩, p, fun j => ?_⟩ <;>
    simp only [swap, hsub, mul_sub, sum_sub_distrib, ← sum_mul,
      StdSimplex.total_of_fintype, one_mul]
  · exact sub_le_sub_left (hq i) c
  · exact sub_le_sub_left (hp j) c

/-- **Average loss of an external-regret row learner against an arbitrary opponent**
[BlumMansour2007AGT, §4.4.2, Theorem 4.9, p. 89]: if `M` has minimax value `v`, `q` is any sequence
of mixed column strategies over `T > 0` rounds, and `p` achieves external regret at most `R`
against the induced stage loss vectors `i ↦ ∑ j, q t j * M i j`, then the row learner's average
expected loss is at most `v + R / T`. -/
theorem average_loss_le_of_isMinimaxValue {M : I → J → ℝ} {v R : ℝ} (hv : IsMinimaxValue M v)
    {p : ℕ → I → ℝ} {q : ℕ → J → ℝ} {T : ℕ} (hT : 0 < T)
    (hq0 : ∀ t < T, ∀ j, 0 ≤ q t j) (hq1 : ∀ t < T, ∑ j, q t j = 1)
    (hreg : ∀ i : I, ∑ t ∈ range T, ∑ i', p t i' * ∑ j, q t j * M i' j ≤
      (∑ t ∈ range T, ∑ j, q t j * M i j) + R) :
    (∑ t ∈ range T, ∑ i, p t i * ∑ j, q t j * M i j) / T ≤ v + R / T := by
  obtain ⟨i_star, hi_star⟩ := hv.exists_ge (averageProb_nonneg hq0) (sum_averageProb hT hq1)
  have hdiv := div_le_div_of_nonneg_right (hreg i_star) (Nat.cast_nonneg T)
  rw [add_div, ← sum_averageProb_mul] at hdiv
  linarith

/-- **Average loss of an external-regret column learner in a constant-sum game**
[BlumMansour2007AGT, §4.4.2, Theorem 4.9, p. 89]: if `∀ i j, s₁ i j + s₂ i j = c` and `s₁` has
minimax value `v₁`, then any column learner `q` achieving external regret at most `R` over `T > 0`
rounds against `j ↦ ∑ i, p t i * s₂ i j` incurs average expected loss at most `(c - v₁) + R / T`
against *every* sequence `p` of mixed row strategies. -/
theorem constantSum_col_average_loss_le {s₁ s₂ : I → J → ℝ} {c v₁ R : ℝ}
    (hcs : ∀ i j, s₁ i j + s₂ i j = c) (hv₁ : IsMinimaxValue s₁ v₁)
    {p : ℕ → I → ℝ} {q : ℕ → J → ℝ} {T : ℕ} (hT : 0 < T)
    (hp0 : ∀ t < T, ∀ i, 0 ≤ p t i) (hp1 : ∀ t < T, ∑ i, p t i = 1)
    (hreg : ∀ j : J, ∑ t ∈ range T, ∑ j', q t j' * ∑ i, p t i * s₂ i j' ≤
      (∑ t ∈ range T, ∑ i, p t i * s₂ i j) + R) :
    (∑ t ∈ range T, ∑ j, q t j * ∑ i, p t i * s₂ i j) / T ≤ (c - v₁) + R / T :=
  average_loss_le_of_isMinimaxValue (M := swap s₂) (isMinimaxValue_swap_of_add_eq hcs hv₁)
    hT hp0 hp1 hreg

/-- **Simultaneous external-regret bounds in a constant-sum game**
[BlumMansour2007AGT, §4.4.2, pp. 89–90]: when player 1 achieves external regret at most `R₁` and
player 2 achieves external regret at most `R₂` over `T > 0` rounds of a constant-sum game
`s₁ + s₂ = c` with player-1 value `v₁`, player 1's average expected loss lies in
`[v₁ - R₂ / T, v₁ + R₁ / T]`. -/
theorem constantSum_average_loss_mem_Icc {s₁ s₂ : I → J → ℝ} {c v₁ R₁ R₂ : ℝ}
    (hcs : ∀ i j, s₁ i j + s₂ i j = c) (hv₁ : IsMinimaxValue s₁ v₁)
    {p : ℕ → I → ℝ} {q : ℕ → J → ℝ} {T : ℕ} (hT : 0 < T)
    (hp0 : ∀ t < T, ∀ i, 0 ≤ p t i) (hp1 : ∀ t < T, ∑ i, p t i = 1)
    (hq0 : ∀ t < T, ∀ j, 0 ≤ q t j) (hq1 : ∀ t < T, ∑ j, q t j = 1)
    (hreg₁ : ∀ i : I, ∑ t ∈ range T, ∑ i', p t i' * ∑ j, q t j * s₁ i' j ≤
      (∑ t ∈ range T, ∑ j, q t j * s₁ i j) + R₁)
    (hreg₂ : ∀ j : J, ∑ t ∈ range T, ∑ j', q t j' * ∑ i, p t i * s₂ i j' ≤
      (∑ t ∈ range T, ∑ i, p t i * s₂ i j) + R₂) :
    (∑ t ∈ range T, ∑ i, p t i * ∑ j, q t j * s₁ i j) / T ∈
      Set.Icc (v₁ - R₂ / T) (v₁ + R₁ / T) := by
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have havg_sum :
      (∑ t ∈ range T, ∑ i, p t i * ∑ j, q t j * s₁ i j) / T +
      (∑ t ∈ range T, ∑ j, q t j * ∑ i, p t i * s₂ i j) / T = c := by
    rw [← add_div, ← sum_add_distrib, sum_congr rfl (g := fun _ => c) fun t ht => by
      rw [show (∑ i, p t i * ∑ j, q t j * s₁ i j) + (∑ j, q t j * ∑ i, p t i * s₂ i j) =
        ∑ i, p t i * ∑ j, q t j * (s₁ i j + s₂ i j) by sum_ring]
      simp only [hcs, ← sum_mul, hq1 t (mem_range.mp ht), hp1 t (mem_range.mp ht), one_mul],
      sum_const, card_range, nsmul_eq_mul, mul_div_cancel_left₀ c hT'.ne']
  exact ⟨by linarith [constantSum_col_average_loss_le hcs hv₁ hT hp0 hp1 hreg₂],
    average_loss_le_of_isMinimaxValue hv₁ hT hq0 hq1 hreg₁⟩

/-! ### §4.4.2: Coupled no-regret proof of von Neumann's minimax theorem -/

section OnlineMinimax

variable [Nonempty I] [Nonempty J]

private theorem abs_sum_weights_mul_le {K : Type*} [Fintype K]
    (p : StdSimplex ℝ K) (f : K → ℝ) : |∑ k, p.weights k * f k| ≤ ∑ k, |f k| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [abs_mul, abs_of_nonneg (p.weights_nonneg k)]
  exact mul_le_of_le_one_left (abs_nonneg _) (p.weights_apply_le_one k)

omit [Fintype J] [Nonempty I] in
private theorem bddBelow_range_ciSup_loss [Finite J] (M : I → J → ℝ) :
    BddBelow (Set.range fun p : StdSimplex ℝ I => ⨆ j : J, ∑ i, p.weights i * M i j) := by
  obtain ⟨j₀⟩ := ‹Nonempty J›
  exact ⟨-(∑ i : I, |M i j₀|), Set.forall_mem_range.mpr fun p =>
    (neg_le_of_abs_le (abs_sum_weights_mul_le p (fun i => M i j₀))).trans
      (le_ciSup (f := fun j => ∑ i, p.weights i * M i j) (Set.finite_range _).bddAbove j₀)⟩

omit [Fintype I] [Nonempty J] in
private theorem bddAbove_range_ciInf_loss [Finite I] (M : I → J → ℝ) :
    BddAbove (Set.range fun q : StdSimplex ℝ J => ⨅ i : I, ∑ j, q.weights j * M i j) := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  exact ⟨∑ j : J, |M i₀ j|, Set.forall_mem_range.mpr fun q =>
    (ciInf_le (f := fun i => ∑ j, q.weights j * M i j) (Set.finite_range _).bddBelow i₀).trans
      (le_of_abs_le (abs_sum_weights_mul_le q (M i₀)))⟩

/-- Step size `min √(log K / T) (1 / 2)` for horizon-`T` multiplicative weights on `K` actions. -/
private noncomputable def coupledMWEta (K T : ℕ) : ℝ :=
  min √(log K / T) (1 / 2)

/-- One step of coupled horizon-`T` multiplicative-weights self-play on a `[0, 1]` matrix `M₀`. -/
private noncomputable def coupledMWStep (M₀ : I → J → ℝ) (T : ℕ) (t : ℕ)
    (prev : ∀ s < t, (I → ℝ) × (J → ℝ)) : (I → ℝ) × (J → ℝ) :=
  let ℓ₁_pre : ℕ → I → ℝ := fun s => if hs : s < t then (prev s hs).1 else 0
  let ℓ₂_pre : ℕ → J → ℝ := fun s => if hs : s < t then (prev s hs).2 else 0
  (fun i => ∑ j, prob (mwFactor (coupledMWEta (Fintype.card J) T)) ℓ₂_pre t j * M₀ i j,
    fun j => 1 - ∑ i, prob (mwFactor (coupledMWEta (Fintype.card I) T)) ℓ₁_pre t i * M₀ i j)

/-- Coupled horizon-`T` multiplicative-weights self-play loss sequence on a `[0, 1]` matrix `M₀`. -/
private noncomputable def coupledMWRun (M₀ : I → J → ℝ) (T : ℕ) : ℕ → (I → ℝ) × (J → ℝ) :=
  WellFounded.fix Nat.lt_wfRel.wf (coupledMWStep M₀ T)

omit [Nonempty I] [Nonempty J] in
private theorem coupledMWRun_eq (M₀ : I → J → ℝ) (T t : ℕ) :
    coupledMWRun M₀ T t =
      (fun i => ∑ j, prob (mwFactor (coupledMWEta (Fintype.card J) T))
          (fun s => (coupledMWRun M₀ T s).2) t j * M₀ i j,
       fun j => 1 - ∑ i, prob (mwFactor (coupledMWEta (Fintype.card I) T))
          (fun s => (coupledMWRun M₀ T s).1) t i * M₀ i j) := by
  have hfix : coupledMWRun M₀ T t = coupledMWStep M₀ T t (fun s _ => coupledMWRun M₀ T s) :=
    WellFounded.fix_eq Nat.lt_wfRel.wf (coupledMWStep M₀ T) t
  dsimp only [coupledMWStep] at hfix
  rw [hfix, prob_congr (ℓ' := fun s => (coupledMWRun M₀ T s).1) fun s hs => dite_eq_left hs,
    prob_congr (ℓ' := fun s => (coupledMWRun M₀ T s).2) fun s hs => dite_eq_left hs]

private theorem mwFactor_coupledMWEta_pos (K T : ℕ) {x : ℝ} (hx : x ≤ 1) :
    0 < mwFactor (coupledMWEta K T) x := by
  rw [mwFactor_apply, coupledMWEta]
  linarith [mul_le_of_le_one_right
      (le_min (sqrt_nonneg (log K / T)) (by norm_num : (0 : ℝ) ≤ 1 / 2)) hx,
    min_le_right √(log K / T) (1 / 2)]

private theorem coupledMWRun_mem_Icc {M₀ : I → J → ℝ} (hM₀ : ∀ i j, M₀ i j ∈ Set.Icc (0 : ℝ) 1)
    (T t : ℕ) :
    (∀ i, (coupledMWRun M₀ T t).1 i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ j, (coupledMWRun M₀ T t).2 j ∈ Set.Icc (0 : ℝ) 1) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    have hφ₁ : ∀ s < t, ∀ i,
        0 < mwFactor (coupledMWEta (Fintype.card I) T) ((coupledMWRun M₀ T s).1 i) :=
      fun s hs i => mwFactor_coupledMWEta_pos _ T ((ih s hs).1 i).2
    have hφ₂ : ∀ s < t, ∀ j,
        0 < mwFactor (coupledMWEta (Fintype.card J) T) ((coupledMWRun M₀ T s).2 j) :=
      fun s hs j => mwFactor_coupledMWEta_pos _ T ((ih s hs).2 j).2
    have h2 (j : J) := sum_mul_mem_Icc (prob_nonneg hφ₁) (sum_prob hφ₁) fun i => hM₀ i j
    exact ⟨fun i => (congrFun (congrArg Prod.fst (coupledMWRun_eq M₀ T t)) i) ▸
        sum_mul_mem_Icc (prob_nonneg hφ₂) (sum_prob hφ₂) fun j => hM₀ i j,
      fun j => (congrFun (congrArg Prod.snd (coupledMWRun_eq M₀ T t)) j) ▸
        ⟨sub_nonneg.mpr (h2 j).2, sub_le_self _ (h2 j).1⟩⟩

/-- Coupled horizon-`T` multiplicative-weights self-play on `[0, 1]` matrices: running
`prob (mwFactor η₁)` against `prob (mwFactor η₂)` produces empirical mixed strategies whose
expected losses are within `2 * (√(ln |I|) + √(ln |J|)) / √T` for every pair `(i, j)`. -/
private theorem coupledMW_gap_le {M₀ : I → J → ℝ} (hM₀ : ∀ i j, M₀ i j ∈ Set.Icc (0 : ℝ) 1)
    {T : ℕ} (hT : 0 < T) :
    ∃ (p_bar : I → ℝ) (q_bar : J → ℝ),
      (∀ i, 0 ≤ p_bar i) ∧ ∑ i, p_bar i = 1 ∧
      (∀ j, 0 ≤ q_bar j) ∧ ∑ j, q_bar j = 1 ∧
      ∀ (i : I) (j : J),
        ∑ i', p_bar i' * M₀ i' j ≤
          ∑ j', q_bar j' * M₀ i j' +
            2 * (√(log (Fintype.card I)) + √(log (Fintype.card J))) / √(T : ℝ) := by
  let ℓ₁ (t : ℕ) := (coupledMWRun M₀ T t).1
  let ℓ₂ (t : ℕ) := (coupledMWRun M₀ T t).2
  let p := prob (mwFactor (coupledMWEta (Fintype.card I) T)) ℓ₁
  let q := prob (mwFactor (coupledMWEta (Fintype.card J) T)) ℓ₂
  have hℓ₁_eq (t : ℕ) (i : I) : ℓ₁ t i = ∑ j, q t j * M₀ i j :=
    congrFun (congrArg Prod.fst (coupledMWRun_eq M₀ T t)) i
  have hℓ₂_eq (t : ℕ) (j : J) : ℓ₂ t j = 1 - ∑ i, p t i * M₀ i j :=
    congrFun (congrArg Prod.snd (coupledMWRun_eq M₀ T t)) j
  have hφ₁ (t : ℕ) : ∀ s < t, ∀ i, 0 < mwFactor (coupledMWEta (Fintype.card I) T) (ℓ₁ s i) :=
    fun s _ i => mwFactor_coupledMWEta_pos _ T ((coupledMWRun_mem_Icc hM₀ T s).1 i).2
  have hφ₂ (t : ℕ) : ∀ s < t, ∀ j, 0 < mwFactor (coupledMWEta (Fintype.card J) T) (ℓ₂ s j) :=
    fun s _ j => mwFactor_coupledMWEta_pos _ T ((coupledMWRun_mem_Icc hM₀ T s).2 j).2
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  refine ⟨averageProb p T, averageProb q T,
    averageProb_nonneg fun t _ => prob_nonneg (hφ₁ t),
    sum_averageProb hT fun t _ => sum_prob (hφ₁ t),
    averageProb_nonneg fun t _ => prob_nonneg (hφ₂ t),
    sum_averageProb hT fun t _ => sum_prob (hφ₂ t), fun i j => ?_⟩
  have hr₁ := mw_regret_le_sqrt_of_mem_Icc (ℓ := ℓ₁) (T := T)
    (fun s _ => (coupledMWRun_mem_Icc hM₀ T s).1) i
  have hr₂ := mw_regret_le_sqrt_of_mem_Icc (ℓ := ℓ₂) (T := T)
    (fun s _ => (coupledMWRun_mem_Icc hM₀ T s).2) j
  have htot : (∑ t ∈ range T, ∑ i', p t i' * ℓ₁ t i') +
      (∑ t ∈ range T, ∑ j', q t j' * ℓ₂ t j') = T := by
    rw [← sum_add_distrib, sum_congr rfl (g := fun _ => (1 : ℝ)) fun t _ => by
      simp only [hℓ₁_eq, hℓ₂_eq, mul_sub, mul_one, sum_sub_distrib]
      linarith [sum_mul_sum_comm (p t) (q t) M₀, sum_prob (hφ₂ t)]]
    simp
  rw [show 2 * (√(log (Fintype.card I)) + √(log (Fintype.card J))) / √(T : ℝ) =
      (2 * √(T * log (Fintype.card I)) + 2 * √(T * log (Fintype.card J))) / T by
        rw [sqrt_mul hT_pos.le, sqrt_mul hT_pos.le,
          div_eq_div_iff (sqrt_pos.mpr hT_pos).ne' hT_pos.ne']
        linear_combination -2 * (√(log (Fintype.card I)) + √(log (Fintype.card J))) *
          mul_self_sqrt hT_pos.le,
    ← mul_le_mul_iff_right₀ hT_pos, mul_add, mul_div_cancel₀ _ hT_pos.ne',
    sum_averageProb_mul, sum_averageProb_mul, mul_div_cancel₀ _ hT_pos.ne',
    mul_div_cancel₀ _ hT_pos.ne']
  change ∑ t ∈ range T, ∑ i', p t i' * ℓ₁ t i' ≤ _ at hr₁
  change ∑ t ∈ range T, ∑ j', q t j' * ℓ₂ t j' ≤ _ at hr₂
  rw [sum_congr rfl fun t _ => hℓ₁_eq t i] at hr₁
  rw [sum_congr rfl fun t _ => hℓ₂_eq t j, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    mul_one] at hr₂
  linarith

/-- Weak minimax inequality `max_q min_i ⟨q, M i⟩ ≤ min_p max_j ⟨p, M · j⟩`. -/
private theorem ciSup_ciInf_le_ciInf_ciSup (M : I → J → ℝ) :
    (⨆ q : StdSimplex ℝ J, ⨅ i : I, ∑ j, q.weights j * M i j) ≤
      ⨅ p : StdSimplex ℝ I, ⨆ j : J, ∑ i, p.weights i * M i j := by
  have : Nonempty (StdSimplex ℝ I) := ‹Nonempty I›.map StdSimplex.single
  have : Nonempty (StdSimplex ℝ J) := ‹Nonempty J›.map StdSimplex.single
  refine ciSup_le fun q => le_ciInf fun p => ?_
  have h1 : (⨅ i : I, ∑ j, q.weights j * M i j) ≤ ∑ i, p.weights i * ∑ j, q.weights j * M i j :=
    (by rw [← sum_mul, p.total_of_fintype, one_mul] : _ = ∑ i, p.weights i * _).trans_le
      (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (ciInf_le (Set.finite_range _).bddBelow i) (p.weights_nonneg i))
  have h2 : ∑ j, q.weights j * ∑ i, p.weights i * M i j ≤ ⨆ j : J, ∑ i, p.weights i * M i j :=
    (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (le_ciSup (Set.finite_range _).bddAbove j) (q.weights_nonneg j)).trans_eq
      (by rw [← sum_mul, q.total_of_fintype, one_mul])
  exact (h1.trans_eq (sum_mul_sum_comm p.weights q.weights M).symm).trans h2

/-- Quantitative `O(1 / √T)` minimax duality gap from coupled multiplicative-weights play on the
affine rescaling of `M` into `[0, 1]`. -/
private theorem exists_ciInf_ciSup_le_add_div_sqrt (M : I → J → ℝ) :
    ∃ C : ℝ, ∀ {T : ℕ}, 0 < T →
      (⨅ p : StdSimplex ℝ I, ⨆ j : J, ∑ i, p.weights i * M i j) ≤
        (⨆ q : StdSimplex ℝ J, ⨅ i : I, ∑ j, q.weights j * M i j) + C / √(T : ℝ) := by
  set B := (∑ i : I, ∑ j : J, |M i j|) + 1
  have hB : 0 < B := add_pos_of_nonneg_of_pos
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) zero_lt_one
  let M₀ : I → J → ℝ := fun i j => (M i j + B) / (2 * B)
  have hM₀ (i : I) (j : J) : M₀ i j ∈ Set.Icc (0 : ℝ) 1 := by
    have habs : |M i j| ≤ ∑ i' : I, ∑ j' : J, |M i' j'| :=
      (single_le_sum (fun _ _ => abs_nonneg _) (mem_univ j)).trans
        (single_le_sum (f := fun i' : I => ∑ j' : J, |M i' j'|)
          (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i))
    exact ⟨div_nonneg (by linarith [neg_le_of_abs_le habs]) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith [le_of_abs_le habs])⟩
  refine ⟨2 * B * (2 * (√(log (Fintype.card I)) + √(log (Fintype.card J)))), fun {T} hT => ?_⟩
  obtain ⟨p_bar, q_bar, hp0, hp1, hq0, hq1, hle₀⟩ := coupledMW_gap_le hM₀ hT
  have hpair (i : I) (j : J) :
      ∑ i', p_bar i' * M i' j ≤
        ∑ j', q_bar j' * M i j' +
          2 * B * (2 * (√(log (Fintype.card I)) + √(log (Fintype.card J)))) / √(T : ℝ) := by
    simp only [show ∀ i' j', M i' j' = 2 * B * M₀ i' j' - B from fun i' j' => by
        simp only [M₀, mul_div_cancel₀ _ (mul_pos zero_lt_two hB).ne', add_sub_cancel_right],
      mul_sub, mul_left_comm _ (2 * B), sum_sub_distrib, ← mul_sum, ← sum_mul, hp1, hq1, one_mul]
    linarith [(mul_le_mul_of_nonneg_left (hle₀ i j) (mul_nonneg zero_le_two hB.le)).trans_eq
      (by rw [mul_add, ← mul_div_assoc])]
  let sp := StdSimplex.ofFintype p_bar hp0 hp1
  let sq := StdSimplex.ofFintype q_bar hq0 hq1
  have hsup_inf : (⨆ j : J, ∑ i, sp.weights i * M i j) ≤ (⨅ i : I, ∑ j, sq.weights j * M i j) +
      2 * B * (2 * (√(log (Fintype.card I)) + √(log (Fintype.card J)))) / √(T : ℝ) :=
    ciSup_le fun j => sub_le_iff_le_add.mp (le_ciInf fun i => sub_le_iff_le_add.mpr (hpair i j))
  linarith [ciInf_le (bddBelow_range_ciSup_loss M) sp, le_ciSup (bddAbove_range_ciInf_loss M) sq]

/-- **Online-learning proof of von Neumann's minimax identity**
[BlumMansour2007AGT, §4.4.2, pp. 89–90]:
`(⨆ q : StdSimplex ℝ J, ⨅ i : I, ∑ j, q.weights j * M i j)` equals
`⨅ p : StdSimplex ℝ I, ⨆ j : J, ∑ i, p.weights i * M i j` for every finite real matrix game `M`,
proved via coupled `mwFactor` self-play and `T → ∞` without LP duality or Sion's theorem. -/
theorem ciSup_ciInf_eq_ciInf_ciSup (M : I → J → ℝ) :
    (⨆ q : StdSimplex ℝ J, ⨅ i : I, ∑ j, q.weights j * M i j) =
      ⨅ p : StdSimplex ℝ I, ⨆ j : J, ∑ i, p.weights i * M i j := by
  refine le_antisymm (ciSup_ciInf_le_ciInf_ciSup M) ?_
  by_contra! hlt
  set δ := (⨅ p : StdSimplex ℝ I, ⨆ j : J, ∑ i, p.weights i * M i j) -
    ⨆ q : StdSimplex ℝ J, ⨅ i : I, ∑ j, q.weights j * M i j
  obtain ⟨C, hgap⟩ := exists_ciInf_ciSup_le_add_div_sqrt M
  obtain ⟨T, hT_gt⟩ := exists_nat_gt ((C / δ) ^ 2 + 1)
  have hT_pos : 0 < T := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hT_gt)
  have hC_lt : C / √(T : ℝ) < δ := (div_lt_iff₀ (sqrt_pos.mpr (Nat.cast_pos.mpr hT_pos))).mpr <| by
    linarith [(div_lt_iff₀ (sub_pos.mpr hlt)).mp
      ((le_sqrt_of_sq_le (le_refl ((C / δ) ^ 2))).trans_lt
        (sqrt_lt_sqrt (sq_nonneg _) (by linarith : (C / δ) ^ 2 < T)))]
  linarith [hgap hT_pos]

private theorem continuous_stdSimplex_sum {K : Type*} [Fintype K] (a : K → ℝ) :
    Continuous fun p : StdSimplex ℝ K => ∑ k, p.weights k * a k :=
  continuous_finsetSum univ fun k _ =>
    ((continuous_apply k).comp
      (StdSimplex.isEmbedding_toFun_comp_weights ℝ K).continuous).mul continuous_const

/-- **Attained minimax value via coupled no-regret learning**
[BlumMansour2007AGT, §4.4.2, pp. 89–90]: combining `ciSup_ciInf_eq_ciInf_ciSup` with compactness of
`StdSimplex ℝ` yields optimal mixed strategies witnessing
`IsMinimaxValue M (⨅ p : StdSimplex ℝ I, ⨆ j : J, ∑ i, p.weights i * M i j)` without invoking
`exists_isMinimaxValue` or Sion's theorem. -/
theorem isMinimaxValue_ciInf_ciSup (M : I → J → ℝ) :
    IsMinimaxValue M (⨅ p : StdSimplex ℝ I, ⨆ j : J, ∑ i, p.weights i * M i j) := by
  have : Nonempty (StdSimplex ℝ I) := ‹Nonempty I›.map StdSimplex.single
  have : Nonempty (StdSimplex ℝ J) := ‹Nonempty J›.map StdSimplex.single
  obtain ⟨p_opt, -, hp_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (show Continuous fun p : StdSimplex ℝ I => ⨆ j : J, ∑ i, p.weights i * M i j by
      simp_rw [← sup'_univ_eq_ciSup]
      exact Continuous.finset_sup'_apply univ_nonempty fun j _ =>
        continuous_stdSimplex_sum fun i => M i j).continuousOn
  obtain ⟨q_opt, -, hq_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (show Continuous fun q : StdSimplex ℝ J => ⨅ i : I, ∑ j, q.weights j * M i j by
      simp_rw [← inf'_univ_eq_ciInf]
      exact Continuous.finset_inf'_apply univ_nonempty fun i _ =>
        continuous_stdSimplex_sum (M i)).continuousOn
  refine ⟨⟨p_opt, fun j => (le_ciSup (Set.finite_range _).bddAbove j).trans
      (le_ciInf fun p => hp_min (Set.mem_univ p))⟩,
    q_opt, fun i => ((ciSup_ciInf_eq_ciInf_ciSup M).symm.trans_le <|
      ciSup_le fun q => hq_max (Set.mem_univ q)).trans (ciInf_le (Set.finite_range _).bddBelow i)⟩

end OnlineMinimax

end Cslib.MachineLearning.OnlineLearning.Experts
