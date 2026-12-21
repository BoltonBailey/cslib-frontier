/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: submitted #1070 @833a3b94f940982cc7374c5d76fe6558b031accc

public import CslibFrontier.Crypto.Game
import CslibFrontier.Probability.PMF.Bind

/-!
# Polynomially many semantic game hops

The concrete hybrid inequality adds the advantages of adjacent games. The asymptotic theorem
requires a single negligible bound that works for every hop at each security parameter. Merely
assuming negligibility separately for each fixed hop does not suffice when the number of hops
grows with the parameter. The common bound may depend on the distinguisher.

The signed telescoping identities are stated over the reals, where subtraction is exact; the
advantage bounds that follow from them are stated in the nonnegative reals.

## Main definitions

* `Game.hybridFamily`: the `k`-th hybrid between two (possibly dependent) families.

## Main results

* `Game.advantage_hybrid_average`: exact loss for a uniformly sampled, padded hybrid hop.
* `Game.advantage_hybrid_reduction`, `Game.advantage_bind_hybrid_reduction`: unsigned and
  setup-averaged multi-hop hybrid reductions.
* `Game.advantage_hybrid_le_sum`: the endpoint advantage is bounded by adjacent advantages.
* `Game.advantage_coord_hybrid_le`: coordinate-wise hybrid telescope bound `m * ε`.
* `Game.advantage_four_le`: four-game triangle inequality across a middle game pair.
* `Game.Indistinguishable.hybrid`: polynomially many hops preserve indistinguishability.
* `Game.succProbability_bind_sub`, `Game.succProbability_bind_sub_congr`,
  `Game.mul_succProbability_bind_sub_le_affine`, `Game.mul_succProbability_hybrid_sub_le_sum`:
  signed success-probability gaps and scaled hybrid telescoping across `PMF.bind`.
* `Game.sum_succProbability_le_mul_uniform`, `Game.succProbability_le_mul_uniform`:
  uniform-index sum and single-index success-probability bounds.
* `Game.coe_advantage_le_of_xor_sub_le`: XOR-polarity bound on real distinguishing advantage.
* `Game.advantage_bind_mapM_le_sum`, `Game.advantage_bind_mapM_le`: list-traversal `List.mapM`
  hybrid telescoping inequalities.
* `Game.bind_apply_le_add_bind_apply_of_support`,
  `Game.advantage_bind_le_succProbability_bind_of_support`, `Game.apply_true_le_add_ite_pure_true`:
  support-restricted pointwise error averaging across `PMF.bind`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Section 9.3.
-/

public section

namespace Cslib.Crypto.Game

open Probability
open scoped NNReal

/-- A uniformly selected experiment succeeds with the average of its success probabilities. -/
theorem succProbability_uniform {α : Type*} [Fintype α] [Nonempty α] (games : α → Game) :
    succProbability ((PMF.uniformOfFintype α).bind games) =
      (∑ a, succProbability (games a)) / Fintype.card α := by
  apply NNReal.eq
  simp only [succProbability, ENNReal.coe_toNNReal_eq_toReal, Probability.PMF.bind_apply_toReal]
  simp [ENNReal.coe_toNNReal_eq_toReal, inv_mul_eq_div, Finset.sum_div]

/-- Randomly choosing an adjacent hybrid telescopes signed gaps.
Unused indices run the same rejecting game on both sides. This gives one reduction for every
security parameter, with loss `capacity`, without selecting a parameter-dependent best hop. -/
theorem succProbability_hybrid_average (games : ℕ → Game) (hops capacity : ℕ) [NeZero capacity]
    (hle : hops ≤ capacity) :
    (succProbability (games 0) : ℝ) - succProbability (games hops) = (capacity : ℝ) *
      (succProbability
        ((PMF.uniformOfFintype (Fin capacity)).bind
          (fun i => if i.val < hops then games i.val else PMF.pure false)) - succProbability
        ((PMF.uniformOfFintype (Fin capacity)).bind
          (fun i => if i.val < hops then games (i.val + 1) else PMF.pure false))) := by
  have hsum : (∑ i : Fin capacity, if i.val < hops then
      (succProbability (games i.val) : ℝ) - succProbability (games (i.val + 1)) else 0) =
      (succProbability (games 0) : ℝ) - succProbability (games hops) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < hops then
      (succProbability (games i) : ℝ) - succProbability (games (i + 1)) else 0),
      ← Finset.sum_range_sub' (fun i => (succProbability (games i) : ℝ)),
      ← Finset.sum_range_add_sum_Ico _ hle]
    simp +contextual [Finset.sum_ite_of_true, Finset.sum_ite_of_false]
  have hdiff (i : Fin capacity) :
      (succProbability (if i.val < hops then games i.val else PMF.pure false) : ℝ) -
        succProbability (if i.val < hops then games (i.val + 1) else PMF.pure false) =
      if i.val < hops then
        (succProbability (games i.val) : ℝ) - succProbability (games (i.val + 1)) else 0 := by
    split_ifs <;> simp [succProbability]
  have hcapacity : (capacity : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne capacity
  rw [succProbability_uniform, succProbability_uniform]
  simp only [NNReal.coe_div, NNReal.coe_sum, NNReal.coe_natCast, Fintype.card_fin, ← sub_div,
    ← Finset.sum_sub_distrib, hdiff, hsum, mul_div_cancel₀ _ hcapacity]

/-- Averaging adjacent hybrids also preserves distinguishing advantage, with the
sampling-range loss and no parameter-dependent choice of the best hop. -/
theorem advantage_hybrid_average (games : ℕ → Game) (hops capacity : ℕ) [NeZero capacity]
    (hle : hops ≤ capacity) :
    advantage (games 0) (games hops) = capacity *
      advantage
        ((PMF.uniformOfFintype (Fin capacity)).bind
          (fun i => if i.val < hops then games i.val else PMF.pure false))
        ((PMF.uniformOfFintype (Fin capacity)).bind
          (fun i => if i.val < hops then games (i.val + 1) else PMF.pure false)) := by
  apply NNReal.eq
  rw [NNReal.coe_mul, coe_advantage, coe_advantage, NNReal.coe_natCast,
    succProbability_hybrid_average games hops capacity hle, abs_mul, Nat.abs_cast]

/-- Local reductions with a common signed loss combine into one uniformly selected reduction.
The proof needs no choice of a best hop depending on the security parameter. -/
theorem succProbability_hybrid_reduction (games game1 game2 : ℕ → Game)
    (hops capacity : ℕ) [NeZero capacity] (hle : hops ≤ capacity) (loss : ℝ)
    (hstep : ∀ i < hops, (succProbability (games i) : ℝ) - succProbability (games (i + 1)) =
      loss * (succProbability (game1 i) - succProbability (game2 i))) :
    (succProbability (games 0) : ℝ) - succProbability (games hops) = (capacity : ℝ) * loss *
      (succProbability ((PMF.uniformOfFintype (Fin capacity)).bind
        (fun i => if i.val < hops then game1 i.val else PMF.pure false)) -
      succProbability ((PMF.uniformOfFintype (Fin capacity)).bind
        (fun i => if i.val < hops then game2 i.val else PMF.pure false))) := by
  have hterm (i : Fin capacity) :
      (succProbability (if i.val < hops then games i.val else PMF.pure false) : ℝ) -
        succProbability (if i.val < hops then games (i.val + 1) else PMF.pure false) =
      loss * (succProbability (if i.val < hops then game1 i.val else PMF.pure false) -
        succProbability (if i.val < hops then game2 i.val else PMF.pure false)) := by
    split_ifs with hi
    · exact hstep i.val hi
    · simp [succProbability]
  rw [succProbability_hybrid_average games hops capacity hle]
  simp only [succProbability_uniform, NNReal.coe_div, NNReal.coe_sum, NNReal.coe_natCast,
    Fintype.card_fin, ← sub_div, ← Finset.sum_sub_distrib, hterm, ← Finset.mul_sum]
  ring

/-- The advantage between the endpoints is at most the sum of all adjacent advantages. -/
theorem advantage_hybrid_le_sum (games : ℕ → Game) (hops : ℕ) :
    advantage (games 0) (games hops) ≤
      ∑ i ∈ Finset.range hops, advantage (games i) (games (i + 1)) := by
  rw [← NNReal.coe_le_coe, NNReal.coe_sum]
  simpa only [advantage, coe_nnDist] using
    dist_le_range_sum_dist (fun i => succProbability (games i)) hops

/-- A common bound on each hop gives the usual linear loss in the number of hops. -/
theorem advantage_hybrid_le (games : ℕ → Game) (hops : ℕ) (ε : ℝ≥0)
    (hstep : ∀ i < hops, advantage (games i) (games (i + 1)) ≤ ε) :
    advantage (games 0) (games hops) ≤ hops * ε :=
  (advantage_hybrid_le_sum games hops).trans <| by
    simpa using Finset.sum_le_sum fun i hi => hstep i (Finset.mem_range.mp hi)

/-- The `k`-th hybrid between two (possibly dependent) coordinate families: coordinates below `k`
take `ideal` and the others take `real`. -/
@[expose] def hybridFamily {m : ℕ} {β : Fin m → Type*} (real ideal : (j : Fin m) → β j)
    (k : ℕ) : (j : Fin m) → β j :=
  fun j => if j.val < k then ideal j else real j

/-- At index `0`, `hybridFamily` is the `real` family. -/
@[simp, scoped grind =] theorem hybridFamily_zero {m : ℕ} {β : Fin m → Type*}
    (real ideal : (j : Fin m) → β j) :
    hybridFamily real ideal 0 = real :=
  funext fun _ => ite_eq_right (Nat.not_lt_zero _)

/-- At index `m`, `hybridFamily` is the `ideal` family. -/
@[simp, scoped grind =] theorem hybridFamily_self {m : ℕ} {β : Fin m → Type*}
    (real ideal : (j : Fin m) → β j) :
    hybridFamily real ideal m = ideal :=
  funext fun j => ite_eq_left j.isLt

/-- Updating slot `j₀` of the `j₀`-th hybrid back to `real j₀` leaves it unchanged. -/
@[scoped grind =] theorem update_hybridFamily_real {m : ℕ} {β : Fin m → Type*}
    (real ideal : (j : Fin m) → β j) (j₀ : Fin m) :
    Function.update (hybridFamily real ideal j₀.val) j₀ (real j₀) =
      hybridFamily real ideal j₀.val := by
  funext j
  rcases eq_or_ne j j₀ with rfl | h
  · simp [hybridFamily]
  · rw [Function.update_of_ne h]

/-- Updating slot `j₀` of the `j₀`-th hybrid to `ideal j₀` advances it to the `(j₀ + 1)`-th
hybrid. -/
@[scoped grind =] theorem update_hybridFamily_ideal {m : ℕ} {β : Fin m → Type*}
    (real ideal : (j : Fin m) → β j) (j₀ : Fin m) :
    Function.update (hybridFamily real ideal j₀.val) j₀ (ideal j₀) =
      hybridFamily real ideal (j₀.val + 1) := by
  funext j
  rcases eq_or_ne j j₀ with rfl | h
  · simp [hybridFamily]
  · have hv : j.val ≠ j₀.val := Fin.val_ne_of_ne h
    rw [Function.update_of_ne h]
    simp only [hybridFamily]
    split_ifs <;> first | rfl | omega

/-- Coordinate-wise hybrid telescope: if `run : (Fin m → PMF R) → Game` factors at every
coordinate `j₀` through a residual `g : R → Game`, and switching `d₁` to `d₂` under every `g` costs
advantage at most `ε`, then switching `d₁` to `d₂` across all `m` coordinates costs at most
`m * ε`. -/
theorem advantage_coord_hybrid_le {R : Type*} {m : ℕ}
    (run : (Fin m → PMF R) → Game) (d₁ d₂ : PMF R) (ε : ℝ≥0)
    (hpresample : ∀ (j₀ : Fin m) (ds : Fin m → PMF R),
      ∃ g : R → Game, ∀ d : PMF R, run (Function.update ds j₀ d) = d.bind g)
    (hstep : ∀ g : R → Game, advantage (d₁.bind g) (d₂.bind g) ≤ ε) :
    advantage (run (fun _ => d₁)) (run (fun _ => d₂)) ≤ m * ε := by
  let games (k : ℕ) : Game := run (hybridFamily (fun _ => d₁) (fun _ => d₂) k)
  have h := advantage_hybrid_le games m ε fun k hk => by
    let j₀ : Fin m := ⟨k, hk⟩
    obtain ⟨g, hg⟩ := hpresample j₀ (hybridFamily (fun _ => d₁) (fun _ => d₂) j₀.val)
    have hL : games k = d₁.bind g := by grind
    have hR : games (k + 1) = d₂.bind g := by grind
    rw [hL, hR]
    exact hstep g
  grind

/-- Polynomially many hops with a common negligible bound have negligible total advantage. -/
theorem negligible_hybrid {games : ℕ → ℕ → Game} {hops : ℕ → ℕ} {ε : ℕ → ℝ≥0}
    (hpoly : PolynomiallyBounded hops) (hε : Negligible ε)
    (hstep : ∀ n i, i < hops n → advantage (games n i) (games n (i + 1)) ≤ ε n) :
    Negligible (fun n => advantage (games n 0) (games n (hops n))) :=
  negligible_of_le (hε.polynomiallyBounded_mul hpoly) fun n =>
    advantage_hybrid_le _ _ _ (hstep n)

/-- A hybrid argument with a common hop bound for each admissible adversary. -/
theorem Indistinguishable.hybrid {Adversary : Type*} {games : Adversary → ℕ → ℕ → Game}
    {Admissible : Adversary → Prop} {hops : ℕ → ℕ} (hpoly : PolynomiallyBounded hops)
    (hstep : ∀ adversary, Admissible adversary →
      ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ n i, i < hops n →
        advantage (games adversary n i) (games adversary n (i + 1)) ≤ ε n) :
    Indistinguishable (fun adversary n => games adversary n 0)
      (fun adversary n => games adversary n (hops n)) Admissible := by
  intro adversary ha
  obtain ⟨ε, hε, hstep⟩ := hstep adversary ha
  exact negligible_hybrid hpoly hε hstep

/-- Four-game triangle inequality bounding `advantage (g₀ false) (g₀ true)` via a middle game pair
`(g₁ false, g₁ true)`. -/
theorem advantage_four_le (g₀ g₁ : Bool → Game) {ε₀ εsim ε₁ : ℝ}
    (h₀ : (advantage (g₀ false) (g₁ false) : ℝ) ≤ ε₀)
    (hsim : (advantage (g₁ false) (g₁ true) : ℝ) ≤ εsim)
    (h₁ : (advantage (g₀ true) (g₁ true) : ℝ) ≤ ε₁) :
    (advantage (g₀ false) (g₀ true) : ℝ) ≤ ε₀ + εsim + ε₁ := by
  have htri : (advantage (g₀ false) (g₀ true) : ℝ) ≤
      advantage (g₀ false) (g₁ false) +
        advantage (g₁ false) (g₁ true) +
        advantage (g₀ true) (g₁ true) := by
    rw [advantage_comm (g₀ true)]
    have h := (advantage_triangle (g₀ false) (g₁ false) (g₀ true)).trans
      (add_le_add le_rfl (advantage_triangle (g₁ false) (g₁ true) (g₀ true)))
    rw [← add_assoc] at h
    exact_mod_cast h
  exact htri.trans (add_le_add (add_le_add h₀ hsim) h₁)

-- upstream: candidate

/-- Signed difference of success probabilities of two games sharing a first stage `p`, written as
a weighted sum over outcomes of `p`. -/
theorem succProbability_bind_sub {α : Type*} (p : PMF α) (f₁ f₂ : α → Game) :
    (succProbability (p.bind f₁) : ℝ) - succProbability (p.bind f₂) =
      ∑' x, (p x).toReal * ((succProbability (f₁ x) : ℝ) - succProbability (f₂ x)) := by
  have hsum (f : α → Game) : Summable fun x => (p x).toReal * (f x true).toReal :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (fun x => mul_le_of_le_one_right ENNReal.toReal_nonneg
        (ENNReal.toReal_one ▸ ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)))
      (Probability.PMF.summable_toReal p)
  simp only [coe_succProbability, Probability.PMF.bind_apply_toReal_tsum]
  rw [← (hsum f₁).tsum_sub (hsum f₂)]
  exact tsum_congr fun _ => (mul_sub _ _ _).symm

/-- Signed difference of success probabilities across a shared first stage `p` depends only on the
pointwise signed differences on `p.support`. -/
theorem succProbability_bind_sub_congr {α : Type*} (p : PMF α) (f₁ f₂ g₁ g₂ : α → Game)
    (h : ∀ x ∈ p.support,
      (succProbability (f₁ x) : ℝ) - succProbability (f₂ x) =
        (succProbability (g₁ x) : ℝ) - succProbability (g₂ x)) :
    (succProbability (p.bind f₁) : ℝ) - succProbability (p.bind f₂) =
      (succProbability (p.bind g₁) : ℝ) - succProbability (p.bind g₂) := by
  rw [succProbability_bind_sub, succProbability_bind_sub]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ p.support
  · rw [h x hx]
  · simp [(p.apply_eq_zero_iff x).mpr hx]

/-- A pointwise scaled affine upper bound `s * (Pr[p₁ a] - Pr[p₂ a]) ≤ C + W * G a` on `μ.support`
survives averaging over any finite first-stage distribution `μ`. -/
theorem mul_succProbability_bind_sub_le_affine {α : Type*} [Fintype α]
    (μ : PMF α) (p₁ p₂ : α → Game) (s C W : ℝ) (G : α → ℝ)
    (hpoint : ∀ a ∈ μ.support,
      s * ((succProbability (p₁ a) : ℝ) - succProbability (p₂ a)) ≤ C + W * G a) :
    s * ((succProbability (μ.bind p₁) : ℝ) - succProbability (μ.bind p₂)) ≤
      C + W * ∑ a : α, (μ a).toReal * G a := by
  rw [succProbability_bind_sub, tsum_fintype, Finset.mul_sum]
  refine (Finset.sum_le_sum (g := fun a => (μ a).toReal * (C + W * G a)) fun a _ => ?_).trans_eq
    (by simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Probability.PMF.sum_toReal,
      one_mul, ← Finset.mul_sum, mul_left_comm _ W])
  by_cases ha : a ∈ μ.support
  · exact mul_left_comm s (μ a).toReal _ ▸
      mul_le_mul_of_nonneg_left (hpoint a ha) ENNReal.toReal_nonneg
  · simp [(μ.apply_eq_zero_iff a).mpr ha]

/-- Scaled signed hybrid telescoping: if each adjacent hop `j < hops` satisfies
`s * (Pr[games (j + 1)] - Pr[games j]) ≤ stepBound j`, then the endpoint signed gap satisfies
`s * (Pr[games hops] - Pr[games 0]) ≤ ∑ j ∈ Finset.range hops, stepBound j`. -/
theorem mul_succProbability_hybrid_sub_le_sum (games : ℕ → Game) (hops : ℕ) (s : ℝ)
    (stepBound : ℕ → ℝ)
    (hstep : ∀ j < hops,
      s * ((succProbability (games (j + 1)) : ℝ) - succProbability (games j)) ≤ stepBound j) :
    s * ((succProbability (games hops) : ℝ) - succProbability (games 0)) ≤
      ∑ j ∈ Finset.range hops, stepBound j := by
  rw [← Finset.sum_range_sub (fun j => (succProbability (games j) : ℝ)), Finset.mul_sum]
  exact Finset.sum_le_sum fun j hj => hstep j (Finset.mem_range.mp hj)

/-- Unsigned counterpart of `succProbability_hybrid_reduction`: local reductions with a common
signed loss `loss` combine into one uniformly selected reduction with factor
`capacity * |loss|`. -/
theorem advantage_hybrid_reduction (games game1 game2 : ℕ → Game)
    (hops capacity : ℕ) [NeZero capacity] (hle : hops ≤ capacity) (loss : ℝ)
    (hstep : ∀ i < hops, (succProbability (games i) : ℝ) - succProbability (games (i + 1)) =
      loss * (succProbability (game1 i) - succProbability (game2 i))) :
    (advantage (games 0) (games hops) : ℝ) = (capacity : ℝ) * |loss| *
      advantage
        ((PMF.uniformOfFintype (Fin capacity)).bind
          (fun i => if i.val < hops then game1 i.val else PMF.pure false))
        ((PMF.uniformOfFintype (Fin capacity)).bind
          (fun i => if i.val < hops then game2 i.val else PMF.pure false)) := by
  rw [coe_advantage, coe_advantage,
    succProbability_hybrid_reduction games game1 game2 hops capacity hle loss hstep,
    abs_mul, abs_mul, Nat.abs_cast]

/-- Setup-averaged hybrid reduction: if for every `a ∈ μ.support` and `i < hops` the signed hop gap
`Pr[games a i] - Pr[games a (i + 1)]` equals `Pr[game1 a i] - Pr[game2 a i]`, then the endpoint
advantage under `μ.bind` equals `hops` times the uniformly indexed reduction advantage under
`μ.bind`. -/
theorem advantage_bind_hybrid_reduction {α : Type*} (μ : PMF α)
    (games game1 game2 : α → ℕ → Game) (hops : ℕ) [NeZero hops]
    (hstep : ∀ a ∈ μ.support, ∀ i < hops,
      (succProbability (games a i) : ℝ) - succProbability (games a (i + 1)) =
        (succProbability (game1 a i) : ℝ) - succProbability (game2 a i)) :
    advantage (μ.bind fun a => games a 0) (μ.bind fun a => games a hops) =
      (hops : ℝ≥0) * advantage
        (μ.bind fun a => (PMF.uniformOfFintype (Fin hops)).bind fun i => game1 a i.val)
        (μ.bind fun a => (PMF.uniformOfFintype (Fin hops)).bind fun i => game2 a i.val) := by
  have h := advantage_hybrid_reduction (fun k => μ.bind fun a => games a k)
    (fun i => μ.bind fun a => game1 a i) (fun i => μ.bind fun a => game2 a i) hops hops le_rfl 1
    fun i hi => by
      rw [one_mul]
      exact succProbability_bind_sub_congr μ _ _ _ _ fun a ha => hstep a ha i hi
  simp only [Fin.is_lt, ↓reduceIte, abs_one, mul_one,
    PMF.bind_comm (PMF.uniformOfFintype (Fin hops)) μ] at h
  exact NNReal.eq (by simpa only [NNReal.coe_mul, NNReal.coe_natCast] using h)

/-- Summing success probabilities of `g` over any subset `s ⊆ Finset.range N` is bounded by `N`
times the success probability of running `g` at a uniform index in `Fin N`. -/
theorem sum_succProbability_le_mul_uniform {N : ℕ} [NeZero N] (s : Finset ℕ)
    (hs : s ⊆ Finset.range N) (g : ℕ → Game) :
    ∑ j ∈ s, succProbability (g j) ≤
      N * succProbability ((PMF.uniformOfFintype (Fin N)).bind fun i => g i.val) := by
  have hN : (N : ℝ≥0) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [succProbability_uniform, Fintype.card_fin, mul_div_cancel₀ _ hN,
    Fin.sum_univ_eq_sum_range (fun i => succProbability (g i))]
  exact Finset.sum_le_sum_of_subset hs

/-- The success probability of `g i` for any `i < N` is bounded by `N` times the success
probability of running `g` at a uniform index in `Fin N`. -/
theorem succProbability_le_mul_uniform {N : ℕ} [NeZero N] {i : ℕ} (hi : i < N) (g : ℕ → Game) :
    succProbability (g i) ≤
      N * succProbability ((PMF.uniformOfFintype (Fin N)).bind fun j => g j.val) := by
  simpa only [Finset.sum_singleton] using sum_succProbability_le_mul_uniform {i}
    (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr hi)) g

/-- Real distinguishing advantage between two Boolean games is bounded by `B` whenever the signed
success-probability gap after XORing with either polarity `pol : Bool` is at most `B`. -/
theorem coe_advantage_le_of_xor_sub_le (g₁ g₂ : Game) {B : ℝ}
    (h : ∀ pol : Bool,
      (succProbability (g₁.map (· ^^ pol)) : ℝ) - succProbability (g₂.map (· ^^ pol)) ≤ B) :
    (advantage g₁ g₂ : ℝ) ≤ B := by
  rw [coe_advantage, abs_sub_le_iff]
  exact ⟨by simpa only [Bool.xor_false, show (· : Bool → Bool) = id from rfl, PMF.map_id]
      using h false,
    by simpa only [Bool.xor_true, show (fun b : Bool => !b) = Bool.not from rfl,
      succProbability_not, failProbability_eq, NNReal.coe_sub (succProbability_le_one _),
      NNReal.coe_one, sub_sub_sub_cancel_left] using h true⟩

/-- **List-traversal hybrid telescope:** replacing per-element distributions `f y` by `g y` across
`ys.mapM` before any continuation `k` incurs advantage at most `(ys.map ε).sum`. -/
theorem advantage_bind_mapM_le_sum {α : Type*} {β : Type} (ys : List α) (f g : α → PMF β)
    (k : List β → Game) (ε : α → ℝ≥0)
    (hstep : ∀ y ∈ ys, ∀ k' : β → Game, advantage ((f y).bind k') ((g y).bind k') ≤ ε y) :
    advantage ((ys.mapM f).bind k) ((ys.mapM g).bind k) ≤ (ys.map ε).sum := by
  induction ys generalizing k with
  | nil => simp [PMF.pure_bind]
  | cons y ys ih =>
    simp only [List.mapM_cons, List.map_cons, List.sum_cons, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
    exact (advantage_triangle _ ((g y).bind fun a => (ys.mapM f).bind fun as => k (a :: as))
      _).trans (add_le_add (hstep y List.mem_cons_self _) (advantage_bind_le_nnreal _ _ _ fun a =>
        ih (fun as => k (a :: as)) fun z hz => hstep z (List.mem_cons_of_mem _ hz)))

/-- Constant-error list-traversal hybrid telescope: replacing `f` by `g` across `ys.mapM` before
any continuation `k` incurs advantage at most `ys.length * ε`. -/
theorem advantage_bind_mapM_le {α : Type*} {β : Type} (ys : List α) (f g : α → PMF β)
    (k : List β → Game) {ε : ℝ≥0}
    (hstep : ∀ y ∈ ys, ∀ k' : β → Game, advantage ((f y).bind k') ((g y).bind k') ≤ ε) :
    advantage ((ys.mapM f).bind k) ((ys.mapM g).bind k) ≤ ys.length * ε := by
  simpa only [List.map_const', List.sum_replicate, nsmul_eq_mul] using
    advantage_bind_mapM_le_sum ys f g k (fun _ => ε) hstep

/-- Support-restricted mutual acceptance-probability bounds lift across `PMF.bind`. -/
theorem bind_apply_le_add_bind_apply_of_support {α : Type*} (μ : PMF α)
    (game1 game2 err : α → Game) (b : Bool)
    (h : ∀ a ∈ μ.support,
      game1 a b ≤ game2 a b + err a b ∧ game2 a b ≤ game1 a b + err a b) :
    (μ.bind game1) b ≤ (μ.bind game2) b + (μ.bind err) b ∧
      (μ.bind game2) b ≤ (μ.bind game1) b + (μ.bind err) b :=
  ⟨Probability.PMF.bind_apply_le_add_on_support μ b fun a ha => (h a ha).1,
    Probability.PMF.bind_apply_le_add_on_support μ b fun a ha => (h a ha).2⟩

/-- Support-restricted version of `Game.advantage_bind_le_succProbability_bind`: mutual pointwise
acceptance bounds on `μ.support` bound `advantage (μ.bind game1) (μ.bind game2)` by
`succProbability (μ.bind err)`. -/
theorem advantage_bind_le_succProbability_bind_of_support {α : Type*} (μ : PMF α)
    (game1 game2 err : α → Game)
    (h : ∀ a ∈ μ.support,
      game1 a true ≤ game2 a true + err a true ∧ game2 a true ≤ game1 a true + err a true) :
    advantage (μ.bind game1) (μ.bind game2) ≤ succProbability (μ.bind err) :=
  let ⟨h1, h2⟩ := bind_apply_le_add_bind_apply_of_support μ game1 game2 err true h
  NNReal.coe_le_coe.mp (advantage_le_of_apply_le (PMF.apply_ne_top _ true) h1 h2)

/-- When an error game returns `PMF.pure true` under a bad condition `p`, mutual acceptance bounds
only need to be established under `¬p`. -/
theorem apply_true_le_add_ite_pure_true {p : Prop} [Decidable p] (g₁ g₂ err : Game)
    (h : ¬p → g₁ true ≤ g₂ true + err true ∧ g₂ true ≤ g₁ true + err true) :
    g₁ true ≤ g₂ true + (if p then PMF.pure true else err) true ∧
      g₂ true ≤ g₁ true + (if p then PMF.pure true else err) true := by
  by_cases hp : p
  · exact ⟨by simp [hp, (PMF.coe_le_one _ true).trans le_add_self],
      by simp [hp, (PMF.coe_le_one _ true).trans le_add_self]⟩
  · simpa only [hp, ↓reduceIte] using h hp

end Cslib.Crypto.Game
