/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.NayakWuConsequences.Base
public import CslibFrontier.Computability.QueryComplexity.Quantum.NayakWuConsequences.KthSmallest
import CslibFrontier.Computability.QueryComplexity.Quantum.AmbainisAdversary.WeightLayers
import CslibFrontier.Foundations.Quantum.Measurement.Overlap

/-!
# Lower bounds of Nayak and Wu for approximate counting, median, and selection

This module derives the statistical query lower bounds of [Nayak and Wu][NayakWu1999] from the
adversary weight-layer promise bound
`Cslib.Quantum.one_sub_mul_add_le_four_mul_mul_abs_sub_of_weight`
and the value-query simulation results in
`CslibFrontier/Computability/QueryComplexity/Quantum/ValueQuery.lean`.

Let `T` be the query count of a quantum algorithm whose failure probability on every valid input is
at most `ε` (`2 * ε ≤ 1`), measured through a multi-outcome classical readout of its final basis
state (`measureProb ... (univ.filter ...)`, connected to `Cslib.Quantum.measureOut` via
`Cslib.Quantum.le_measureProb_of_le_measureOut`):

* **Approximate counting** ([NayakWu1999], Theorem 1.11): in the fixed-query-count (`T`) model,
  for a target weight `t ≤ n` and `d = ⌈2Δ⌉₊` (`1 / 2 ≤ Δ`, `4 * Δ ≤ n`), any `T`-query bit-query
  algorithm outputting `y : ℝ` with `|y - weight x| < Δ` (failure probability at most `ε`,
  `2 * ε ≤ 1`) on inputs of weight `t` and adjacent weight layer(s) at distance `d`
  (`weight x = t ∨ weight x = t + d ∨ weight x + d = t`) satisfies
  `(1 - 2√(ε(1-ε))) (√(n / Δ) + √(t (n - t)) / Δ) ≤ 16 T`, and at error `1 / 3` gives
  `√(n / Δ) + √(t (n - t)) / Δ ≤ 288 T` (`Cslib.Quantum.one_sub_mul_approxCount_le`,
  `Cslib.Quantum.approxCount_lower_bound`). For `0 < Δ ≤ 1 / 2` and `1 ≤ n`, exact-precision
  counting on inputs of weight `t` and adjacent layer(s) `t ± 1` still requires
  `(1 - 2√(ε(1-ε))) (√n + √(t (n - t))) ≤ 4 T` (`Cslib.Quantum.one_sub_mul_exactCount_le`). Unlike
  [NayakWu1999]'s proof of Theorem 1.11, which truncates an algorithm that can return earlier,
  these statements bound a fixed query count `T` directly on those adjacent layers.
* **Approximate `k`-th smallest element** ([NayakWu1999], Theorem 1.5): in the value-query model
  on an ordered sequence `X : ι → α` of length `n = |ι|` (`1 ≤ k ≤ n`, `1 ≤ Δ`, `4 * Δ ≤ n`),
  outputting an element `y` of `X` whose rank lies strictly in `(k - Δ, k + Δ)` (or even any `y`
  satisfying `Cslib.Quantum.IsApproxKthSmallestRelaxed`) requires
  `(1 - 2√(ε(1-ε))) (√(n / Δ) + √(k (n - k)) / Δ) ≤ 32 T` for general unitary value oracles
  (`≤ 576 T` at error `1 / 3`), and `≤ 16 T` (`≤ 288 T` at error `1 / 3`) when the two-value oracle
  step has an involutive difference such as an XOR oracle
  (`Cslib.Quantum.one_sub_mul_kthSmallest_le`,
  `Cslib.Quantum.one_sub_mul_kthSmallest_le_of_involution`,
  `Cslib.Quantum.kthSmallest_lower_bound`).
  An algorithm returning only an index `i : ι` rather than the value `X i` satisfies the same
  bound on `T + 1` (`Cslib.Quantum.one_sub_mul_kthSmallest_index_le`,
  `Cslib.Quantum.kthSmallest_index_lower_bound`).
* **Approximate median** ([NayakWu1999], Corollary 1.6): for `0 < δ < 1` and `1 ≤ n`, outputting a
  `δ`-approximate median (`Cslib.Quantum.IsApproxMedian`) of `X : ι → α` requires
  `(1 - 2√(ε(1-ε))) min (1 / δ) n ≤ 24 T` (`≤ 12 T` for involutive-difference oracles, and
  `min (1 / δ) n ≤ 432 T`, in particular `1 / δ ≤ 432 T` when `1 ≤ δ n`, at error `1 / 3`;
  `Cslib.Quantum.one_sub_mul_median_le`, `Cslib.Quantum.median_lower_bound`), with the
  corresponding `T + 1` bound for index-returning algorithms.

Notice the `T + 1` shift for index-returning algorithms: at `n = 3` and `δ = 1 / 3`, returning a
uniformly random index `i : Fin 3` in `0` queries already yields an exact median with probability at
least `2 / 3` on every `0/1` input, whereas outputting the value `x_i` itself cannot avoid at least
one query.

## Module layout

* `CslibFrontier.Computability.QueryComplexity.Quantum.NayakWuConsequences.Base`: problem
  predicates, scaling helpers, and the Boolean-simulation adversary bridge.
* `CslibFrontier.Computability.QueryComplexity.Quantum.NayakWuConsequences.KthSmallest`: Theorem 1.5
  (`Δ`-approximate `k`-th smallest lower bounds).
* `CslibFrontier.Computability.QueryComplexity.Quantum.NayakWuConsequences`: re-exports `Base` and
  `KthSmallest` and proves Theorem 1.11 (approximate counting) and Corollary 1.6 (approximate
  median).

## Main definitions

* `Cslib.Quantum.IsApproxMedian`: `δ`-approximate median predicate on `ι → α`.
* `Cslib.Quantum.IsKthSmallest`, `Cslib.Quantum.IsApproxKthSmallest`,
  `Cslib.Quantum.IsApproxKthSmallestRelaxed`: `j`-th smallest and `Δ`-approximate `k`-th smallest
  predicates on `ι → α`.

## Main results

* `Cslib.Quantum.one_sub_mul_exactCount_le`, `Cslib.Quantum.one_sub_mul_approxCount_le`,
  `Cslib.Quantum.approxCount_lower_bound`: Theorem 1.11 of [NayakWu1999].
* `Cslib.Quantum.one_sub_mul_kthSmallest_le`,
  `Cslib.Quantum.one_sub_mul_kthSmallest_le_of_involution`,
  `Cslib.Quantum.kthSmallest_lower_bound`, `Cslib.Quantum.one_sub_mul_kthSmallest_index_le`:
  Theorem 1.5 of [NayakWu1999].
* `Cslib.Quantum.one_sub_mul_median_le`, `Cslib.Quantum.one_sub_mul_median_le_of_involution`,
  `Cslib.Quantum.median_lower_bound`, `Cslib.Quantum.one_sub_mul_median_index_le`: Corollary 1.6 of
  [NayakWu1999].

## References

* [A. Nayak, F. Wu, *The quantum query complexity of approximating the median and related
  statistics*][NayakWu1999], Theorem 1.5, Corollary 1.6, Theorem 1.11 (arXiv:quant-ph/9804066v2).
-/

public section

namespace Cslib.Quantum

open Finset BitString

/-! ### Theorem 1.11: Δ-approximate counting -/

section ApproxCount

private theorem approxCount_disjoint_step {n : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → State n W →ₗᵢ[ℂ] State n W) {ψ₀ : State n W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (out : Fin n × Bool × W → ℝ) {t k' : ℕ} {Δ ε : ℝ} (ht : t ≤ n) (hk' : k' ≤ n)
    (hk'ne : t ≠ k') (hgap : 2 * Δ ≤ |(t : ℝ) - k'|)
    (ht_good : ∀ x : BitString n, weight x = t →
      1 - ε ≤ measureProb (run U ψ₀ x T) (univ.filter fun p => |out p - t| < Δ))
    (hk'_good : ∀ y : BitString n, weight y = k' →
      1 - ε ≤ measureProb (run U ψ₀ y T) (univ.filter fun p => |out p - k'| < Δ))
    (hε : 2 * ε ≤ 1) :
    (1 - 2 * √(ε * (1 - ε))) * (√(n * |(t : ℝ) - k'|) + √(t * (n - t))) ≤
      4 * T * |(t : ℝ) - k'| := by
  classical
  set S : Finset (Fin n × Bool × W) := univ.filter fun p => |out p - t| < Δ
  refine one_sub_mul_add_le_four_mul_mul_abs_sub_of_weight U hψ₀ T S hk'ne ht hk'
    ht_good (fun y hy => ?_) hε (min_le_left t k') (le_max_left t k')
  set S' : Finset (Fin n × Bool × W) := univ.filter fun p => |out p - k'| < Δ
  have hdisj : S ⊆ S'ᶜ := fun p hp => mem_compl.mpr fun hp' => by
    have htri : |(t : ℝ) - k'| ≤ |out p - t| + |out p - k'| :=
      abs_sub_comm (out p) (t : ℝ) ▸ abs_sub_le (t : ℝ) (out p) k'
    linarith [(mem_filter.mp hp).2, (mem_filter.mp hp').2]
  have hmono := measureProb_mono (run U ψ₀ y T) hdisj
  rw [measureProb_compl, norm_run, hψ₀, one_pow] at hmono
  linarith [hk'_good y hy]

/-- **Core step of Theorem 1.11** ([NayakWu1999]): in the fixed-query-count (`T`) model, for
`0 < Δ` and `d = ⌈2Δ⌉₊` with either `t + d ≤ n` or `d ≤ t`, any `T`-query algorithm approximating
`weight x` within `< Δ` with error `ε ≤ 1 / 2` on inputs of weight `t` and adjacent layer(s) at
distance `d` (`weight x = t ∨ weight x = t + d ∨ weight x + d = t`) satisfies
`(1 - 2√(ε(1-ε))) (√(n d) + √(t (n - t))) ≤ 4 T d`. -/
theorem one_sub_mul_add_le_of_approxCount_aux {n : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → State n W →ₗᵢ[ℂ] State n W) {ψ₀ : State n W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (out : Fin n × Bool × W → ℝ) {t : ℕ} {Δ ε : ℝ} (ht : t ≤ n) (hΔ : 0 < Δ)
    (hstep : t + Nat.ceil (2 * Δ) ≤ n ∨ Nat.ceil (2 * Δ) ≤ t)
    (h : ∀ x : BitString n,
      weight x = t ∨ weight x = t + Nat.ceil (2 * Δ) ∨ weight x + Nat.ceil (2 * Δ) = t →
      1 - ε ≤ measureProb (run U ψ₀ x T) (univ.filter fun p => |out p - weight x| < Δ))
    (hε : 2 * ε ≤ 1) :
    (1 - 2 * √(ε * (1 - ε))) * (√(n * Nat.ceil (2 * Δ)) + √(t * (n - t))) ≤
      4 * T * Nat.ceil (2 * Δ) := by
  set d := Nat.ceil (2 * Δ)
  have hd_pos : 0 < d := Nat.ceil_pos.mpr (by linarith)
  have hd_ge : 2 * Δ ≤ d := Nat.le_ceil (2 * Δ)
  have ht_good : ∀ x : BitString n, weight x = t →
      1 - ε ≤ measureProb (run U ψ₀ x T) (univ.filter fun p => |out p - t| < Δ) :=
    fun x hx => hx ▸ h x (Or.inl hx)
  rcases hstep with hup | hdn
  · have habs : |(t : ℝ) - (t + d : ℕ)| = d := by
      rw [Nat.cast_add, sub_add_cancel_left, abs_neg, abs_of_nonneg (Nat.cast_nonneg d)]
    simpa only [habs] using approxCount_disjoint_step U hψ₀ T out ht hup (by omega : t ≠ t + d)
      (by linarith) ht_good (fun y hy => hy ▸ h y (Or.inr (Or.inl hy))) hε
  · have habs : |(t : ℝ) - ((t - d : ℕ) : ℝ)| = d := by
      rw [Nat.cast_sub hdn, sub_sub_cancel, abs_of_nonneg (Nat.cast_nonneg d)]
    simpa only [habs] using approxCount_disjoint_step U hψ₀ T out ht (by omega : t - d ≤ n)
      (by omega : t ≠ t - d) (by linarith) ht_good
      (fun y hy => hy ▸ h y (Or.inr (Or.inr (by omega)))) hε

/-- **Exact-precision counting (`0 < Δ ≤ 1 / 2`)** ([NayakWu1999], Theorem 1.11): in the
fixed-query-count (`T`) model, for `1 ≤ n`, `t ≤ n`, and `0 < Δ ≤ 1 / 2`, approximating the
Hamming weight within `< Δ` with failure probability at most `ε ≤ 1 / 2` on inputs of weight `t`
and adjacent layer(s) `t ± 1` (`weight x = t ∨ weight x = t + 1 ∨ weight x + 1 = t`) requires
`(1 - 2√(ε(1-ε))) (√n + √(t (n - t))) ≤ 4 T` queries. -/
theorem one_sub_mul_exactCount_le {n : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → State n W →ₗᵢ[ℂ] State n W) {ψ₀ : State n W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (out : Fin n × Bool × W → ℝ) {t : ℕ} {Δ ε : ℝ} (hn : 1 ≤ n) (ht : t ≤ n)
    (hΔ_pos : 0 < Δ) (hΔ_le : Δ ≤ 1 / 2)
    (h : ∀ x : BitString n,
      weight x = t ∨ weight x = t + 1 ∨ weight x + 1 = t →
      1 - ε ≤ measureProb (run U ψ₀ x T) (univ.filter fun p => |out p - weight x| < Δ))
    (hε : 2 * ε ≤ 1) :
    (1 - 2 * √(ε * (1 - ε))) * (√n + √(t * (n - t))) ≤ 4 * T := by
  have hd : Nat.ceil (2 * Δ) = 1 :=
    le_antisymm (Nat.ceil_le.mpr ((Nat.cast_one (R := ℝ)).symm ▸ by linarith))
      (Nat.ceil_pos.mpr (by linarith))
  simpa [hd, mul_one] using
    one_sub_mul_add_le_of_approxCount_aux U hψ₀ T out ht hΔ_pos (by omega)
      (fun x hx => h x (hd ▸ hx)) hε

/-- **Theorem 1.11** ([NayakWu1999]): in the fixed-query-count (`T`) model, for a target weight
`t ≤ n`, tolerance `Δ` (`1 / 2 ≤ Δ`, `4 * Δ ≤ n`), and `d = ⌈2Δ⌉₊`, any `T`-query algorithm
approximating the Hamming weight within additive error `< Δ` with failure probability at most
`ε ≤ 1 / 2` on inputs of weight `t` and adjacent layer(s) at distance `d`
(`weight x = t ∨ weight x = t + d ∨ weight x + d = t`) satisfies
`(1 - 2√(ε(1-ε))) (√(n / Δ) + √(t (n - t)) / Δ) ≤ 16 T`. -/
theorem one_sub_mul_approxCount_le {n : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → State n W →ₗᵢ[ℂ] State n W) {ψ₀ : State n W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (out : Fin n × Bool × W → ℝ) {t : ℕ} {Δ ε : ℝ} (ht : t ≤ n)
    (hΔ_lo : 1 / 2 ≤ Δ) (hΔ_hi : 4 * Δ ≤ n)
    (h : ∀ x : BitString n,
      weight x = t ∨ weight x = t + Nat.ceil (2 * Δ) ∨ weight x + Nat.ceil (2 * Δ) = t →
      1 - ε ≤ measureProb (run U ψ₀ x T) (univ.filter fun p => |out p - weight x| < Δ))
    (hε : 2 * ε ≤ 1) :
    (1 - 2 * √(ε * (1 - ε))) * (√(n / Δ) + √(t * (n - t)) / Δ) ≤ 16 * T := by
  set d := Nat.ceil (2 * Δ)
  have hΔ : 0 < Δ := by linarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by linarith))
  have hd_lt : (d : ℝ) < 2 * Δ + 1 := Nat.ceil_lt_add_one (by linarith)
  have h2d : 2 * d ≤ n + 1 := Nat.lt_succ_iff.mp (mod_cast (by linarith : (2 * d : ℝ) < n + 2))
  have hcore := one_sub_mul_add_le_of_approxCount_aux U hψ₀ T out ht hΔ (by omega) h hε
  exact (approx_scale_le (one_sub_two_mul_sqrt_nonneg ε) (Nat.cast_nonneg n) hΔ hd_pos
    (by linarith only [hd_lt, hΔ_lo]) hcore).trans_eq
    (by ring)

/-- Bounded-error (`ε = 1 / 3`) form of Theorem 1.11 ([NayakWu1999]) in the fixed-`T` model for
inputs of weight `t` and adjacent layer(s) at distance `⌈2Δ⌉₊`:
`√(n / Δ) + √(t (n - t)) / Δ ≤ 288 T`. -/
theorem approxCount_lower_bound {n : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → State n W →ₗᵢ[ℂ] State n W) {ψ₀ : State n W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (out : Fin n × Bool × W → ℝ) {t : ℕ} {Δ : ℝ} (ht : t ≤ n)
    (hΔ_lo : 1 / 2 ≤ Δ) (hΔ_hi : 4 * Δ ≤ n)
    (h : ∀ x : BitString n,
      weight x = t ∨ weight x = t + Nat.ceil (2 * Δ) ∨ weight x + Nat.ceil (2 * Δ) = t →
      1 - (1 / 3 : ℝ) ≤ measureProb (run U ψ₀ x T) (univ.filter fun p => |out p - weight x| < Δ)) :
    √(n / Δ) + √(t * (n - t)) / Δ ≤ 288 * T :=
  (le_eighteen_mul_of_one_sub_mul_le (by positivity)
    (one_sub_mul_approxCount_le U hψ₀ T out ht hΔ_lo hΔ_hi h (by norm_num))).trans_eq (by ring)

end ApproxCount

/-! ### Corollary 1.6: δ-approximate median -/

section Median

private theorem one_sub_mul_median_le_of_sim {ι V W α : Type*}
    [Fintype ι] [Fintype V] [Fintype W] [LinearOrder α]
    {n : ℕ} (e : ι ≃ Fin n) (hn : Fintype.card ι = n) (hn1 : 1 ≤ n)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1)
    (T : ℕ) (out : ι × V × W → α) {a₀ a₁ : α} (ha : a₀ < a₁) {δ ε : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (Vsim : ℕ → State n (V × W) →ₗᵢ[ℂ] State n (V × W)) (φ₀ : State n (V × W)) (T_bool : ℕ)
    (hφ₀ : ‖φ₀‖ = 1)
    (hsim : ∀ (b : BitString n) (S : Finset (ι × V × W)),
      measureProb (run Vsim φ₀ b T_bool) (S.map (embedOutcome e)) =
        measureProb (runValue step U ψ₀ (embedSeq e a₀ a₁ b) T) S)
    (hgood : ∀ X : ι → α, (∀ i, X i = a₀ ∨ X i = a₁) → 1 - ε ≤ (open Classical in
      measureProb (runValue step U ψ₀ X T) (univ.filter fun p => IsApproxMedian X δ (out p))))
    (hε : 2 * ε ≤ 1) :
    (1 - 2 * √(ε * (1 - ε))) * min (1 / δ) n ≤ 12 * T_bool := by
  classical
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hδn₀ : 0 < δ * n := mul_pos hδ₀ hn_pos
  have hδn₁ : δ * n < n := by simpa only [one_mul] using mul_lt_mul_of_pos_right hδ₁ hn_pos
  have hsub : (1 - δ) * n = n - δ * n := by ring
  have hadd : (1 + δ) * n = n + δ * n := by ring
  set t₁ := Nat.floor ((1 - δ) * n / 2)
  set t₂ := Nat.ceil ((1 + δ) * n / 2)
  have ht₁_le : (t₁ : ℝ) ≤ (1 - δ) * n / 2 := Nat.floor_le (by linarith only [hsub, hδn₁])
  have ht₁_lt : (1 - δ) * n / 2 < t₁ + 1 := Nat.lt_floor_add_one _
  have ht₂_ge : (1 + δ) * n / 2 ≤ t₂ := Nat.le_ceil _
  have ht₂_lt : (t₂ : ℝ) < (1 + δ) * n / 2 + 1 :=
    Nat.ceil_lt_add_one (by linarith only [hadd, hn_pos, hδn₀])
  have h2t₁ : 2 * t₁ ≤ n := by exact_mod_cast (by nlinarith only [ht₁_le, hδn₀] : (2 * t₁ : ℝ) ≤ n)
  have hn_le_2t₂ : n ≤ 2 * t₂ := mod_cast (by nlinarith only [ht₂_ge, hδn₀] : (n : ℝ) ≤ 2 * t₂)
  have ht₂_le_n : t₂ ≤ n := Nat.ceil_le.mpr (by linarith only [hadd, hδn₁])
  have ht₁_le_n : t₁ ≤ n := by omega
  have ht₁_lt_t₂ : t₁ < t₂ := mod_cast (by nlinarith only [ht₁_le, ht₂_ge, hδn₀] : (t₁ : ℝ) < t₂)
  have hsep := measureProb_sim_sep (t₁ := t₁) (t₂ := t₂) e step U hψ₀ T out
    (fun X y => IsApproxMedian X δ y) Vsim φ₀ T_bool hsim hgood
    (fun b hb _ hm => le_of_card_embedSeq_lt e a₀ a₁ b (by
      have h := hn ▸ hm.1
      rw [hb]
      linarith only [h, hadd, hsub, ht₁_le]))
    (fun b hb _ hm => lt_of_card_lt_embedSeq e ha b (by
      have h := hn ▸ hm.2
      rw [hb]
      linarith only [h, hadd, ht₂_ge]))
  have hcard := one_sub_mul_card_le_four_mul_mul_abs_sub_of_weight Vsim hφ₀ T_bool
    ((univ.filter fun p => out p ≤ a₀).map (embedOutcome e)) ht₁_lt_t₂.ne
    (le_trans (Nat.mul_le_mul_left 2 (min_le_left t₁ t₂)) h2t₁)
    (le_trans hn_le_2t₂ (Nat.mul_le_mul_left 2 (le_max_right t₁ t₂)))
    ht₁_le_n ht₂_le_n hsep.1 hsep.2 hε
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr ht₁_lt_t₂.le))] at hcard
  have hfac := one_sub_two_mul_sqrt_nonneg ε
  have hdiff : (t₂ : ℝ) - t₁ < δ * n + 2 := by linarith only [hsub, hadd, ht₁_lt, ht₂_lt]
  have hT : (0 : ℝ) ≤ T_bool := Nat.cast_nonneg _
  by_cases hbig : 2 ≤ δ * n
  · refine (mul_le_mul_of_nonneg_left (min_le_left _ _) hfac).trans ?_
    rw [mul_one_div, div_le_iff₀ hδ₀]
    exact le_of_mul_le_mul_right (by nlinarith) hn_pos
  · have hle3 : (t₂ : ℝ) - t₁ ≤ 3 := by
      have hlt4 : t₂ - t₁ < 4 := Nat.lt_of_not_ge fun h4 => by
        have : (4 : ℝ) ≤ ((t₂ - t₁ : ℕ) : ℝ) := mod_cast h4
        rw [Nat.cast_sub ht₁_lt_t₂.le] at this
        linarith only [this, hdiff, hbig]
      rw [← Nat.cast_sub ht₁_lt_t₂.le]
      exact_mod_cast Nat.le_of_lt_succ hlt4
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hfac).trans
      (by nlinarith [mul_le_mul_of_nonneg_left hle3 hT])

/-- **Corollary 1.6 (arbitrary unitary oracle, two-valued domain)** ([NayakWu1999]): any
`T`-query value-query algorithm computing a `δ`-approximate median (`0 < δ < 1`, `1 ≤ |ι|`) on
all `{a₀, a₁}`-valued inputs (`a₀ < a₁`) with failure probability `ε ≤ 1 / 2` satisfies
`(1 - 2√(ε(1-ε))) min (1 / δ) |ι| ≤ 24 T`. -/
theorem one_sub_mul_median_twoValues_le {ι V W α : Type*}
    [Fintype ι] [Fintype V] [Fintype W] [LinearOrder α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1)
    (T : ℕ) (out : ι × V × W → α) (a₀ a₁ : α) (ha : a₀ < a₁) {δ ε : ℝ}
    (hn1 : 1 ≤ Fintype.card ι) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hgood : ∀ X : ι → α, (∀ i, X i = a₀ ∨ X i = a₁) → 1 - ε ≤ (open Classical in
      measureProb (runValue step U ψ₀ X T) (univ.filter fun p => IsApproxMedian X δ (out p))))
    (hε : 2 * ε ≤ 1) :
    (1 - 2 * √(ε * (1 - ε))) * min (1 / δ) (Fintype.card ι) ≤ 24 * T := by
  let e := Fintype.equivFin ι
  obtain ⟨Vsim, φ₀, hφ₀, hsim⟩ := exists_sim_value e step a₀ a₁ U ψ₀ T
  have hbound := one_sub_mul_median_le_of_sim e rfl hn1 step U hψ₀ T out ha hδ₀ hδ₁ Vsim φ₀
    (2 * T) (hφ₀.trans hψ₀) hsim hgood hε
  push_cast at hbound
  exact hbound.trans_eq (by ring)

/-- **Corollary 1.6 (arbitrary unitary oracle)** ([NayakWu1999]): over any nontrivial linear order
`α`, a `T`-query value-query algorithm computing a `δ`-approximate median (`0 < δ < 1`, `1 ≤ |ι|`)
with failure probability `ε ≤ 1 / 2` satisfies `(1 - 2√(ε(1-ε))) min (1 / δ) |ι| ≤ 24 T`. -/
theorem one_sub_mul_median_le {ι V W α : Type*}
    [Fintype ι] [Fintype V] [Fintype W] [LinearOrder α] [Nontrivial α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1)
    (T : ℕ) (out : ι × V × W → α) {δ ε : ℝ}
    (hn1 : 1 ≤ Fintype.card ι) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hgood : ∀ X : ι → α, 1 - ε ≤ (open Classical in
      measureProb (runValue step U ψ₀ X T) (univ.filter fun p => IsApproxMedian X δ (out p))))
    (hε : 2 * ε ≤ 1) :
    (1 - 2 * √(ε * (1 - ε))) * min (1 / δ) (Fintype.card ι) ≤ 24 * T := by
  obtain ⟨a₀, a₁, ha⟩ := exists_pair_lt α
  exact one_sub_mul_median_twoValues_le step U hψ₀ T out a₀ a₁ ha hn1 hδ₀ hδ₁
    (fun X _ => hgood X) hε

/-- **Corollary 1.6 (involutive-difference oracle)** ([NayakWu1999]): when
`(step a₀).symm.trans (step a₁)` is an involution (for instance an XOR oracle), the constant
tightens from `24` to `12`: `(1 - 2√(ε(1-ε))) min (1 / δ) |ι| ≤ 12 T`. -/
theorem one_sub_mul_median_le_of_involution {ι V W α : Type*}
    [Fintype ι] [Fintype V] [Fintype W] [LinearOrder α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1)
    (T : ℕ) (out : ι × V × W → α) (a₀ a₁ : α) (ha : a₀ < a₁)
    (hR : ∀ φ, ((step a₀).symm.trans (step a₁)) (((step a₀).symm.trans (step a₁)) φ) = φ)
    {δ ε : ℝ} (hn1 : 1 ≤ Fintype.card ι) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hgood : ∀ X : ι → α, (∀ i, X i = a₀ ∨ X i = a₁) → 1 - ε ≤ (open Classical in
      measureProb (runValue step U ψ₀ X T) (univ.filter fun p => IsApproxMedian X δ (out p))))
    (hε : 2 * ε ≤ 1) :
    (1 - 2 * √(ε * (1 - ε))) * min (1 / δ) (Fintype.card ι) ≤ 12 * T := by
  let e := Fintype.equivFin ι
  obtain ⟨Vsim, φ₀, hφ₀, hsim⟩ := exists_sim_involution e step a₀ a₁ hR U ψ₀ T
  exact one_sub_mul_median_le_of_sim e rfl hn1 step U hψ₀ T out ha hδ₀ hδ₁ Vsim φ₀ T
    (hφ₀.trans hψ₀) hsim hgood hε

/-- Bounded-error (`ε = 1 / 3`) form of Corollary 1.6 ([NayakWu1999]):
`min (1 / δ) |ι| ≤ 432 T`. -/
theorem median_lower_bound {ι V W α : Type*}
    [Fintype ι] [Fintype V] [Fintype W] [LinearOrder α] [Nontrivial α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1)
    (T : ℕ) (out : ι × V × W → α) {δ : ℝ}
    (hn1 : 1 ≤ Fintype.card ι) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hgood : ∀ X : ι → α, 1 - (1 / 3 : ℝ) ≤ (open Classical in
      measureProb (runValue step U ψ₀ X T) (univ.filter fun p => IsApproxMedian X δ (out p)))) :
    min (1 / δ) (Fintype.card ι) ≤ 432 * T :=
  (le_eighteen_mul_of_one_sub_mul_le (by positivity)
    (one_sub_mul_median_le step U hψ₀ T out hn1 hδ₀ hδ₁ hgood (by norm_num))).trans_eq (by ring)

/-- When `1 ≤ δ * |ι|`, `min (1 / δ) |ι| = 1 / δ`, so Corollary 1.6 gives `1 / δ ≤ 432 T`. -/
theorem median_inv_delta_lower_bound {ι V W α : Type*}
    [Fintype ι] [Fintype V] [Fintype W] [LinearOrder α] [Nontrivial α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1)
    (T : ℕ) (out : ι × V × W → α) {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hδn : 1 ≤ δ * Fintype.card ι)
    (hgood : ∀ X : ι → α, 1 - (1 / 3 : ℝ) ≤ (open Classical in
      measureProb (runValue step U ψ₀ X T) (univ.filter fun p => IsApproxMedian X δ (out p)))) :
    1 / δ ≤ 432 * T := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hn1
  · simp only [h0, Nat.cast_zero, mul_zero] at hδn
    linarith
  simpa only [min_eq_left ((div_le_iff₀' hδ₀).2 hδn)] using
    median_lower_bound step U hψ₀ T out hn1 hδ₀ hδ₁ hgood

/-- Bounded-error (`ε = 1 / 3`) form of Corollary 1.6 ([NayakWu1999]) for involutive-difference
oracles: `min (1 / δ) |ι| ≤ 216 T`. -/
theorem median_involution_lower_bound {ι V W α : Type*}
    [Fintype ι] [Fintype V] [Fintype W] [LinearOrder α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1)
    (T : ℕ) (out : ι × V × W → α) (a₀ a₁ : α) (ha : a₀ < a₁)
    (hR : ∀ φ, ((step a₀).symm.trans (step a₁)) (((step a₀).symm.trans (step a₁)) φ) = φ)
    {δ : ℝ} (hn1 : 1 ≤ Fintype.card ι) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hgood : ∀ X : ι → α, (∀ i, X i = a₀ ∨ X i = a₁) → 1 - (1 / 3 : ℝ) ≤ (open Classical in
      measureProb (runValue step U ψ₀ X T) (univ.filter fun p => IsApproxMedian X δ (out p)))) :
    min (1 / δ) (Fintype.card ι) ≤ 216 * T :=
  (le_eighteen_mul_of_one_sub_mul_le (by positivity)
    (one_sub_mul_median_le_of_involution step U hψ₀ T out a₀ a₁ ha hR hn1 hδ₀ hδ₁ hgood
      (by norm_num))).trans_eq (by ring)

/-- **Corollary 1.6 (index-returning value-query algorithm)** ([NayakWu1999]): a `T`-query
algorithm returning an index `idx p : ι` whose value `X (idx p)` is a `δ`-approximate median
satisfies `(1 - 2√(ε(1-ε))) min (1 / δ) |ι| ≤ 24 (T + 1)`. -/
theorem one_sub_mul_median_index_le {ι V W α : Type*}
    [Fintype ι] [Fintype V] [Fintype W] [LinearOrder α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (v₀ : V) (read : V → α) (a₀ a₁ : α) (ha : a₀ < a₁)
    (hread₀ : (open Classical in
      measureProb (step a₀ (ket v₀)) (univ.filter fun v => read v = a₀)) = 1)
    (hread₁ : (open Classical in
      measureProb (step a₁ (ket v₀)) (univ.filter fun v => read v = a₁)) = 1)
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1)
    (T : ℕ) (idx : ι × V × W → ι) {δ ε : ℝ}
    (hn1 : 1 ≤ Fintype.card ι) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hgood : ∀ X : ι → α, (∀ i, X i = a₀ ∨ X i = a₁) → 1 - ε ≤ (open Classical in
      measureProb (runValue step U ψ₀ X T)
        (univ.filter fun p => IsApproxMedian X δ (X (idx p)))))
    (hε : 2 * ε ≤ 1) :
    (1 - 2 * √(ε * (1 - ε))) * min (1 / δ) (Fintype.card ι) ≤ 24 * ((T : ℝ) + 1) := by
  classical
  exact index_to_value_bound_of_twoValues step v₀ read a₀ a₁
    hread₀ hread₁ U hψ₀ T idx
    (fun X y => IsApproxMedian X δ y) hgood
    fun U' _ hnorm' out' hgood' =>
      one_sub_mul_median_twoValues_le step U' hnorm' (T + 1) out' a₀ a₁ ha hn1 hδ₀ hδ₁ hgood' hε

/-- Bounded-error (`ε = 1 / 3`) form of Corollary 1.6 for index-returning algorithms:
`min (1 / δ) |ι| ≤ 432 (T + 1)`. -/
theorem median_index_lower_bound {ι V W α : Type*}
    [Fintype ι] [Fintype V] [Fintype W] [LinearOrder α]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (v₀ : V) (read : V → α) (a₀ a₁ : α) (ha : a₀ < a₁)
    (hread₀ : (open Classical in
      measureProb (step a₀ (ket v₀)) (univ.filter fun v => read v = a₀)) = 1)
    (hread₁ : (open Classical in
      measureProb (step a₁ (ket v₀)) (univ.filter fun v => read v = a₁)) = 1)
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1)
    (T : ℕ) (idx : ι × V × W → ι) {δ : ℝ}
    (hn1 : 1 ≤ Fintype.card ι) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hgood : ∀ X : ι → α, (∀ i, X i = a₀ ∨ X i = a₁) → 1 - (1 / 3 : ℝ) ≤ (open Classical in
      measureProb (runValue step U ψ₀ X T)
        (univ.filter fun p => IsApproxMedian X δ (X (idx p))))) :
    min (1 / δ) (Fintype.card ι) ≤ 432 * ((T : ℝ) + 1) :=
  (le_eighteen_mul_of_one_sub_mul_le (by positivity)
    (one_sub_mul_median_index_le step v₀ read a₀ a₁ ha hread₀ hread₁ U hψ₀ T idx
      hn1 hδ₀ hδ₁ hgood (by norm_num))).trans_eq (by ring)

/-- Specialization of `one_sub_mul_median_index_le` to permutation oracles `permStep π`. -/
theorem one_sub_mul_median_perm_index_le {ι V W α : Type*}
    [Fintype ι] [Fintype V] [Fintype W] [LinearOrder α]
    (π : α → Equiv.Perm V) (v₀ : V) (a₀ a₁ : α) (ha : a₀ < a₁) (hne : π a₀ v₀ ≠ π a₁ v₀)
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1)
    (T : ℕ) (idx : ι × V × W → ι) {δ ε : ℝ}
    (hn1 : 1 ≤ Fintype.card ι) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hgood : ∀ X : ι → α, (∀ i, X i = a₀ ∨ X i = a₁) → 1 - ε ≤ (open Classical in
      measureProb (runValue (permStep π) U ψ₀ X T)
        (univ.filter fun p => IsApproxMedian X δ (X (idx p)))))
    (hε : 2 * ε ≤ 1) :
    (1 - 2 * √(ε * (1 - ε))) * min (1 / δ) (Fintype.card ι) ≤ 24 * ((T : ℝ) + 1) := by
  classical
  exact perm_index_to_value_bound_of_twoValues π v₀ a₀ a₁ hne U hψ₀ T idx
    (fun X y => IsApproxMedian X δ y) hgood
    fun U' _ hnorm' out' hgood' =>
      one_sub_mul_median_twoValues_le (permStep π) U' hnorm' (T + 1) out' a₀ a₁ ha hn1 hδ₀ hδ₁
        hgood' hε

end Median

end Cslib.Quantum
