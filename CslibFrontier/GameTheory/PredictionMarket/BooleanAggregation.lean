/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.PredictionMarket.BooleanAggregation.Defs
import CslibFrontier.GameTheory.PredictionMarket.BooleanAggregation.Internal.CarryChain
import CslibFrontier.GameTheory.PredictionMarket.BooleanAggregation.Internal.Equilibrium
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distributed computation through Boolean prediction markets

Formalizes the synchronous Shapley–Shubik Boolean prediction market model and its
information-aggregation characterization from [PennockSami2007, §26.5, pp. 665–669]. Core model
definitions and `carryChain` live in `BooleanAggregation.Defs`.

## Main definitions

* `Cslib.GameTheory.PredictionMarket.priorSupport`,
  `Cslib.GameTheory.PredictionMarket.agentKnowledge`,
  `Cslib.GameTheory.PredictionMarket.condExpect`, `Cslib.GameTheory.PredictionMarket.agentBid`,
  `Cslib.GameTheory.PredictionMarket.roundPrice`,
  `Cslib.GameTheory.PredictionMarket.commonKnowledge`,
  `Cslib.GameTheory.PredictionMarket.eqSet`, `Cslib.GameTheory.PredictionMarket.eqPrice`:
  Shapley–Shubik Boolean market model [PennockSami2007, §26.5.2–26.5.4, pp. 666–668].
* `Cslib.GameTheory.PredictionMarket.IsWeightedThreshold`: weighted threshold functions
  `f x = true ↔ 1 ≤ w₀ + ∑ i, w i * x_i` [PennockSami2007, Definition 26.11, p. 669].
* `Cslib.GameTheory.PredictionMarket.carryChain`, `Cslib.GameTheory.PredictionMarket.carryPrior`,
  `Cslib.GameTheory.PredictionMarket.carryInputFalse`,
  `Cslib.GameTheory.PredictionMarket.carryInputTrue`: `2n`-input carry-chain lower-bound family
  [PennockSami2007, Theorem 26.15, p. 669].

## Main results

* `Cslib.GameTheory.PredictionMarket.orMarket_bids_and_eqPrice`: two-agent OR market
  [PennockSami2007, Example 26.8, p. 667].
* `Cslib.GameTheory.PredictionMarket.eq_condExpect_and_agentBid_of_roundPrice_const`,
  `Cslib.GameTheory.PredictionMarket.equilibrium_commonKnowledge_of_aggregates`: common knowledge
  of aggregates at equilibrium [PennockSami2007, Theorem 26.9, Eqs. (26.1)–(26.2), p. 668].
* `Cslib.GameTheory.PredictionMarket.xorMarket_bids_and_eqPrice`,
  `Cslib.GameTheory.PredictionMarket.not_isWeightedThreshold_xor`: two-agent XOR non-revelation
  [PennockSami2007, Example 26.10, pp. 668–669].
* `Cslib.GameTheory.PredictionMarket.eqPrice_eq_of_isWeightedThreshold`: sufficiency of weighted
  threshold functions [PennockSami2007, Theorem 26.12, p. 669].
* `Cslib.GameTheory.PredictionMarket.exists_prior_eqPrice_eq_half_of_not_isWeightedThreshold`:
  necessity via Hahn–Banach separation [PennockSami2007, Theorem 26.13, p. 669].
* `Cslib.GameTheory.PredictionMarket.isWeightedThreshold_iff_forall_eqPrice_eq`: necessary and
  sufficient characterization combining Theorems 26.12 and 26.13.
* `Cslib.GameTheory.PredictionMarket.commonKnowledge_succ_eq_self_at_n`,
  `Cslib.GameTheory.PredictionMarket.convergence_in_n_rounds_of_isWeightedThreshold`: convergence
  in at most `n` rounds [PennockSami2007, Theorem 26.14, p. 669].
* `Cslib.GameTheory.PredictionMarket.isWeightedThreshold_carryChain`,
  `Cslib.GameTheory.PredictionMarket.carryChain_convergence_rounds`,
  `Cslib.GameTheory.PredictionMarket.exists_n_round_lower_bound`: `n`-round lower bound on `2n`
  inputs [PennockSami2007, Theorem 26.15, p. 669].

## References

* [D. M. Pennock, R. Sami, *Computational Aspects of Prediction Markets*, Chapter 26 of
  *Algorithmic Game Theory*, §26.5, pp. 665–669][PennockSami2007]
-/

public section

open Finset

namespace Cslib.GameTheory.PredictionMarket

open Internal

section StabilizationAndEquilibrium

variable {n : ℕ}

/-- **Affine-dimension stabilization bound** (generalizes [PennockSami2007, Theorem 26.14, p. 669]
to every Boolean function `f`): for any `f`, `P`, and `x` with `0 < P x`, `Sⁿ⁺¹ = Sⁿ`. -/
theorem commonKnowledge_succ_eq_self_at_n {f : (Fin n → Bool) → Bool} {P : (Fin n → Bool) → ℝ}
    {x : Fin n → Bool} (hx : 0 < P x) :
    commonKnowledge f P x (n + 1) = commonKnowledge f P x n := by
  by_contra hneq
  let d : ℕ → ℕ := fun k =>
    Module.finrank ℝ (vectorSpan ℝ (boolEmbed '' (commonKnowledge f P x k : Set (Fin n → Bool))))
  have hstep : ∀ k ≤ n, d (k + 1) < d k := fun k hk =>
    finrank_vectorSpan_succ_lt (mem_commonKnowledge_self hx k) fun heq =>
      hneq ((commonKnowledge_eq_of_eq_succ heq (n + 1) (by omega)).trans
        (commonKnowledge_eq_of_eq_succ heq n hk).symm)
  have hbound : ∀ k ≤ n + 1, d k + k ≤ d 0 := fun k => by
    induction k with
    | zero => exact fun _ => le_rfl
    | succ k ih =>
      intro hk
      have := ih (by omega)
      have := hstep k (by omega)
      omega
  have hd0 : d 0 ≤ n := (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ)
  have := hbound (n + 1) le_rfl
  omega

theorem commonKnowledge_eq_eqSet_of_le {f : (Fin n → Bool) → Bool} {P : (Fin n → Bool) → ℝ}
    {x : Fin n → Bool} (hx : 0 < P x) {r : ℕ} (hr : n ≤ r) :
    commonKnowledge f P x r = eqSet f P x :=
  commonKnowledge_eq_of_eq_succ (commonKnowledge_succ_eq_self_at_n hx) r hr

theorem commonKnowledge_eq_eqSet_of_eq_succ {f : (Fin n → Bool) → Bool} {P : (Fin n → Bool) → ℝ}
    {x : Fin n → Bool} (hx : 0 < P x) {r : ℕ}
    (hstab : commonKnowledge f P x (r + 1) = commonKnowledge f P x r) :
    commonKnowledge f P x r = eqSet f P x :=
  (le_total r n).elim (fun h => (commonKnowledge_eq_of_eq_succ hstab n h).symm)
    (commonKnowledge_eq_eqSet_of_le hx)

theorem roundPrice_eq_eqPrice_of_mem_eqSet {f : (Fin n → Bool) → Bool} {P : (Fin n → Bool) → ℝ}
    {x y : Fin n → Bool} (hx : 0 < P x) (hy : y ∈ eqSet f P x) :
    roundPrice f P (eqSet f P x) y = eqPrice f P x :=
  (mem_commonKnowledge_succ.mp (commonKnowledge_succ_eq_self_at_n hx ▸ hy)).2

/-- **Common knowledge of aggregates at any fixed-point set** ([PennockSami2007, Theorem 26.9,
Eqs. (26.1)–(26.2), p. 668]). -/
theorem eq_condExpect_and_agentBid_of_roundPrice_const (hn : 0 < n)
    {f : (Fin n → Bool) → Bool} {P : (Fin n → Bool) → ℝ} {S : Finset (Fin n → Bool)}
    (hS : S ⊆ priorSupport P) (hne : S.Nonempty) {p : ℝ}
    (hconst : ∀ y ∈ S, roundPrice f P S y = p) :
    condExpect f P S = p ∧ ∀ i : Fin n, ∀ y ∈ S, agentBid f P S i y = p := by
  have hbid := agentBid_eq_of_roundPrice_const hS hconst
  exact ⟨condExpect_eq_of_agentBid_const hS hne (hbid ⟨0, hn⟩), hbid⟩

/-- **Theorem 26.9** ([PennockSami2007, p. 668, Eqs. (26.1)–(26.2)]): at equilibrium, the
common-knowledge expectation and every agent's conditional expectation equal `p^∞`. -/
theorem equilibrium_commonKnowledge_of_aggregates (hn : 0 < n) {f : (Fin n → Bool) → Bool}
    {P : (Fin n → Bool) → ℝ} {x : Fin n → Bool} (hx : 0 < P x) :
    condExpect f P (eqSet f P x) = eqPrice f P x ∧
      ∀ i : Fin n, ∀ y ∈ eqSet f P x, agentBid f P (eqSet f P x) i y = eqPrice f P x :=
  eq_condExpect_and_agentBid_of_roundPrice_const hn
    (commonKnowledge_subset_priorSupport f P x n) ⟨x, mem_commonKnowledge_self hx n⟩
    fun _ hy => roundPrice_eq_eqPrice_of_mem_eqSet hx hy

end StabilizationAndEquilibrium

section WeightedThreshold

variable {n : ℕ}

/-- At equilibrium for a weighted threshold function `f`, every `y ∈ eqSet f P x` has
`f y = f x`. -/
theorem eq_of_mem_eqSet_of_isWeightedThreshold (hn : 0 < n) {f : (Fin n → Bool) → Bool}
    (hf : IsWeightedThreshold f) {P : (Fin n → Bool) → ℝ} {x : Fin n → Bool} (hx : 0 < P x) :
    ∀ y ∈ eqSet f P x, f y = f x := by
  have hbid := (equilibrium_commonKnowledge_of_aggregates hn (f := f) hx).2
  have hsub := commonKnowledge_subset_priorSupport f P x n
  have hxS : x ∈ eqSet f P x := mem_commonKnowledge_self hx n
  intro y hy
  cases hfy : f y <;> cases hfx : f x
  · rfl
  · exact (not_exists_true_false_of_isWeightedThreshold_eq_bids hf hsub hbid hxS hy hfx hfy).elim
  · exact (not_exists_true_false_of_isWeightedThreshold_eq_bids hf hsub hbid hy hxS hfy hfx).elim
  · rfl

/-- **Theorem 26.12** ([PennockSami2007, p. 669]): for any weighted threshold function `f`
(`0 < n`), prior `P`, and state `x` with `0 < P x`, `eqPrice f P x = if f x then 1 else 0`. -/
theorem eqPrice_eq_of_isWeightedThreshold (hn : 0 < n) {f : (Fin n → Bool) → Bool}
    (hf : IsWeightedThreshold f) {P : (Fin n → Bool) → ℝ} {x : Fin n → Bool} (hx : 0 < P x) :
    eqPrice f P x = if f x then 1 else 0 :=
  (equilibrium_commonKnowledge_of_aggregates hn (f := f) hx).1.symm.trans <|
    condExpect_eq_const (commonKnowledge_subset_priorSupport f P x n)
      ⟨x, mem_commonKnowledge_self hx n⟩ (eq_of_mem_eqSet_of_isWeightedThreshold hn hf hx)

private theorem eqPrice_eq_of_roundPrice_priorSupport_const {f : (Fin n → Bool) → Bool}
    {P : (Fin n → Bool) → ℝ} {c : ℝ}
    (hprice : ∀ y ∈ priorSupport P, roundPrice f P (priorSupport P) y = c)
    {x : Fin n → Bool} (hx : 0 < P x) : eqPrice f P x = c := by
  have hstab : commonKnowledge f P x 1 = commonKnowledge f P x 0 := by
    ext y
    simp only [mem_commonKnowledge_succ, commonKnowledge_zero, and_iff_left_iff_imp]
    exact fun hy => (hprice y hy).trans (hprice x (mem_priorSupport.mpr hx)).symm
  rw [eqPrice, ← commonKnowledge_eq_eqSet_of_eq_succ hx hstab, commonKnowledge_zero,
    hprice x (mem_priorSupport.mpr hx)]

/-- **Theorem 26.13** ([PennockSami2007, p. 669]): every non-threshold Boolean function admits a
prior `P` (`IsMixedStrategy P`) stuck at `eqPrice f P x = 1 / 2` on all positive-mass states. -/
theorem exists_prior_eqPrice_eq_half_of_not_isWeightedThreshold
    {f : (Fin n → Bool) → Bool} (hf : ¬ IsWeightedThreshold f) :
    ∃ P : (Fin n → Bool) → ℝ, IsMixedStrategy P ∧ ∀ x, 0 < P x → eqPrice f P x = 1 / 2 := by
  obtain ⟨hn, hnot_disj⟩ := not_disjoint_convexHull_boolEmbed_of_not_isWeightedThreshold hf
  obtain ⟨u, huA, huB⟩ := Set.not_disjoint_iff.mp hnot_disj
  obtain ⟨α, hα, hα_supp, hα_mean⟩ := exists_mixedStrategy_of_mem_convexHull_boolEmbed huA
  obtain ⟨β, hβ, hβ_supp, hβ_mean⟩ := exists_mixedStrategy_of_mem_convexHull_boolEmbed huB
  let P : (Fin n → Bool) → ℝ := fun y => (1 / 2) * α y + (1 / 2) * β y
  have hP : IsMixedStrategy P := isMixedStrategy_iff.mpr
    ⟨fun y => add_nonneg (mul_nonneg (by norm_num) (hα.nonneg y))
        (mul_nonneg (by norm_num) (hβ.nonneg y)), by
      simp only [P, sum_add_distrib, ← mul_sum, hα.sum_eq_one, hβ.sum_eq_one]
      norm_num⟩
  refine ⟨P, hP, fun x hx => eqPrice_eq_of_roundPrice_priorSupport_const (fun y hy =>
    roundPrice_eq_const hn fun i => agentBid_half_mixture_eq_half hα hβ hα_supp hβ_supp
      i ((hα_mean i).trans (hβ_mean i).symm) hy) hx⟩

/-- **Weighted threshold characterization** ([PennockSami2007, Theorems 26.12–26.13, p. 669]):
for `0 < n`, `f` is a weighted threshold function iff `eqPrice f P x = f x` for every prior `P`. -/
theorem isWeightedThreshold_iff_forall_eqPrice_eq (hn : 0 < n) (f : (Fin n → Bool) → Bool) :
    IsWeightedThreshold f ↔
      ∀ P : (Fin n → Bool) → ℝ, IsMixedStrategy P → ∀ x, 0 < P x →
        eqPrice f P x = if f x then 1 else 0 := by
  refine ⟨fun hf _ _ _ hx => eqPrice_eq_of_isWeightedThreshold hn hf hx, fun hall => ?_⟩
  by_contra hf
  obtain ⟨P, hP, hhalf⟩ := exists_prior_eqPrice_eq_half_of_not_isWeightedThreshold hf
  obtain ⟨x, hx⟩ := hP.exists_pos
  have h1 := hall P hP x hx
  have h2 := hhalf x hx
  cases hfx : f x <;> norm_num [hfx] at h1 <;> linarith

end WeightedThreshold

section Examples

private theorem agentBid_uniform_fin2 (f : (Fin 2 → Bool) → Bool) (i : Fin 2)
    (x : Fin 2 → Bool) :
    agentBid f (fun _ => (1 / 4 : ℝ)) (priorSupport (fun _ => (1 / 4 : ℝ))) i x =
      (∑ z : Fin 2 → Bool, if z i = x i then (if f z then (1 : ℝ) else 0) else 0) /
        ∑ z : Fin 2 → Bool, if z i = x i then (1 : ℝ) else 0 := by
  rw [Finset.eq_univ_iff_forall.mpr fun _ => mem_priorSupport.mpr (by norm_num),
    show (fun _ : Fin 2 → Bool => (1 / 4 : ℝ)) = fun _ => (1 / 4 : ℝ) * 1 from
      funext fun _ => by norm_num,
    agentBid_apply, condExpect_const_mul (by norm_num : (1 / 4 : ℝ) ≠ 0), condExpect_apply,
    agentKnowledge, sum_filter, sum_filter]

/-- **Example 26.8** ([PennockSami2007, p. 667]): two-agent OR market under the uniform prior at
`(false, true)` (`b₁ = 1/2`, `b₂ = 1`, `p¹ = 3/4`, `p^∞ = 1`). -/
theorem orMarket_bids_and_eqPrice :
    let f : (Fin 2 → Bool) → Bool := fun y => y 0 || y 1
    let P : (Fin 2 → Bool) → ℝ := fun _ => 1 / 4
    let x : Fin 2 → Bool := ![false, true]
    agentBid f P (priorSupport P) 0 x = 1 / 2 ∧
      agentBid f P (priorSupport P) 1 x = 1 ∧
      roundPrice f P (priorSupport P) x = 3 / 4 ∧
      eqPrice f P x = 1 := by
  intro f P x
  have hf_wt : IsWeightedThreshold f := isWeightedThreshold_iff.mpr ⟨0, fun _ => 1, fun y => by
    simp only [f, Fin.sum_univ_two, zero_add, one_mul]
    cases y 0 <;> cases y 1 <;> norm_num⟩
  have hbid0 : agentBid f P (priorSupport P) 0 x = 1 / 2 := by
    rw [agentBid_uniform_fin2, sum_fin_two_bool, sum_fin_two_bool]
    norm_num [f, x, consPair]
  have hbid1 : agentBid f P (priorSupport P) 1 x = 1 := by
    rw [agentBid_uniform_fin2, sum_fin_two_bool, sum_fin_two_bool]
    norm_num [f, x, consPair]
  refine ⟨hbid0, hbid1, ?_, ?_⟩
  · rw [roundPrice_apply, Fin.sum_univ_two, hbid0, hbid1]
    norm_num
  · simpa [f, x] using eqPrice_eq_of_isWeightedThreshold (by decide) hf_wt (P := P) (x := x)
      (by norm_num [P])

/-- **Example 26.10** ([PennockSami2007, pp. 668–669]): two-agent XOR market under the uniform
prior stays at `p¹ = p^∞ = 1/2 ≠ f x`. -/
theorem xorMarket_bids_and_eqPrice :
    let f : (Fin 2 → Bool) → Bool := fun y => xor (y 0) (y 1)
    let P : (Fin 2 → Bool) → ℝ := fun _ => 1 / 4
    (∀ x i, agentBid f P (priorSupport P) i x = 1 / 2) ∧
      (∀ x, roundPrice f P (priorSupport P) x = 1 / 2) ∧
      (∀ x, eqPrice f P x = 1 / 2 ∧ eqPrice f P x ≠ if f x then 1 else 0) := by
  intro f P
  have hbid (x : Fin 2 → Bool) (i : Fin 2) : agentBid f P (priorSupport P) i x = 1 / 2 := by
    rw [agentBid_uniform_fin2, sum_fin_two_bool, sum_fin_two_bool]
    fin_cases i <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;> norm_num [f, hx0, hx1, consPair]
  have hprice (x : Fin 2 → Bool) : roundPrice f P (priorSupport P) x = 1 / 2 :=
    roundPrice_eq_const (by decide) (hbid x)
  refine ⟨hbid, hprice, fun x => ?_⟩
  have heq : eqPrice f P x = 1 / 2 :=
    eqPrice_eq_of_roundPrice_priorSupport_const (fun y _ => hprice y) (by norm_num [P])
  refine ⟨heq, ?_⟩
  rw [heq]
  cases f x <;> norm_num

/-- Two-bit XOR is not a weighted threshold function. -/
theorem not_isWeightedThreshold_xor :
    ¬ IsWeightedThreshold (fun y : Fin 2 → Bool => xor (y 0) (y 1)) := fun hf =>
  (xorMarket_bids_and_eqPrice.2.2 ![false, false]).2 <|
    eqPrice_eq_of_isWeightedThreshold (by decide) hf
      (P := fun _ : Fin 2 → Bool => (1 / 4 : ℝ)) (x := ![false, false]) (by norm_num)

end Examples

section Theorem26_14

variable {n : ℕ}

/-- **Theorem 26.14** ([PennockSami2007, p. 669]): for any weighted threshold function `f` on `n`
inputs (`0 < n`), prior `P`, and state `x` with `0 < P x`, equilibrium holds for all `r ≥ n`. -/
theorem convergence_in_n_rounds_of_isWeightedThreshold (hn : 0 < n)
    {f : (Fin n → Bool) → Bool} (hf : IsWeightedThreshold f) {P : (Fin n → Bool) → ℝ}
    {x : Fin n → Bool} (hx : 0 < P x) {r : ℕ} (hr : n ≤ r) :
    commonKnowledge f P x r = eqSet f P x ∧
      roundPrice f P (commonKnowledge f P x r) x = (if f x then 1 else 0) ∧
      condExpect f P (commonKnowledge f P x r) = (if f x then 1 else 0) := by
  have hS := commonKnowledge_eq_eqSet_of_le (f := f) hx hr
  have hp := eqPrice_eq_of_isWeightedThreshold hn hf hx
  have hce := (equilibrium_commonKnowledge_of_aggregates hn (f := f) hx).1
  exact ⟨hS, hS ▸ hp, by rw [hS, hce, hp]⟩

end Theorem26_14

section Theorem26_15

/-- `carryChain n` is a weighted threshold function with exponentially decaying pair weights
`w(2j) = w(2j + 1) = 2^(n - 1 - j)` and threshold `2^n`. -/
theorem isWeightedThreshold_carryChain (n : ℕ) : IsWeightedThreshold (carryChain n) := by
  let S : ∀ m, (Fin (2 * m) → Bool) → ℝ := fun m x =>
    ∑ i : Fin (2 * m), (2 : ℝ) ^ (m - 1 - i.val / 2) * (if x i then 1 else 0)
  have hmain : ∀ m (x : Fin (2 * m) → Bool),
      0 ≤ S m x ∧ S m x ≤ 2 * (2 : ℝ) ^ m - 2 ∧ (carryChain m x = true ↔ (2 : ℝ) ^ m ≤ S m x) := by
    intro m
    induction m with
    | zero =>
      intro x
      simp [S, carryChain]
    | succ m ih =>
      intro x
      have hstep : S (m + 1) x = (2 : ℝ) ^ m * ((if x ⟨0, by omega⟩ then 1 else 0) +
          (if x ⟨1, by omega⟩ then 1 else 0)) + S m (fun i => x ⟨i.val + 2, by omega⟩) := by
        rw [show S (m + 1) x = _ from sum_fin_two_mul_succ _,
          show ∑ j : Fin (2 * m), (2 : ℝ) ^ (m + 1 - 1 - (j.val + 2) / 2) *
              (if x ⟨j.val + 2, by omega⟩ then 1 else 0) = S m (fun i => x ⟨i.val + 2, by omega⟩)
            from sum_congr rfl fun j _ => by
              simp only [show m + 1 - 1 - (j.val + 2) / 2 = m - 1 - j.val / 2 by omega]]
        simp only [Nat.add_sub_cancel, Nat.sub_zero, show (1 : ℕ) / 2 = 0 by decide]
        ring
      obtain ⟨hlo, hhi, hiff⟩ := ih (fun i => x ⟨i.val + 2, by omega⟩)
      have hpow : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by ring
      have hpos : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos (by norm_num) m
      rw [hstep]
      cases hx0 : x ⟨0, by omega⟩ <;> cases hx1 : x ⟨1, by omega⟩ <;>
        simp only [carryChain, hx0, hx1, Bool.false_and, Bool.and_false, Bool.false_or,
          Bool.true_or, Bool.true_and, Bool.and_self, Bool.or_self, Bool.false_eq_true,
          ↓reduceIte, add_zero, zero_add, mul_zero, mul_one, hiff, false_iff, true_iff, not_le] <;>
        refine ⟨by linarith, by linarith, ?_⟩ <;>
        first | linarith | (constructor <;> intro h <;> linarith)
  refine isWeightedThreshold_iff.mpr ⟨1 - (2 : ℝ) ^ n, fun i => (2 : ℝ) ^ (n - 1 - i.val / 2),
    fun x => ?_⟩
  rw [(hmain n x).2.2]
  change (2 : ℝ) ^ n ≤ S n x ↔ 1 ≤ 1 - (2 : ℝ) ^ n + S n x
  constructor <;> intro h <;> linarith

/-- The explicit prior distribution `Pₙ` on `{0, 1}^{2n}` achieving the `n`-round worst-case lower
bound for `carryChain n` [PennockSami2007, Theorem 26.15, p. 669]. -/
noncomputable def carryPrior (n : ℕ) (x : Fin (2 * n) → Bool) : ℝ :=
  if n = 0 then 1 else carryWeight n x / (2 * n + 2)

/-- `carryPrior n` is a valid probability distribution (`IsMixedStrategy`) on `{0, 1}^{2n}`. -/
theorem isMixedStrategy_carryPrior (n : ℕ) : IsMixedStrategy (carryPrior n) := by
  cases n with
  | zero => exact isMixedStrategy_iff.mpr ⟨fun _ => by norm_num [carryPrior], by simp [carryPrior]⟩
  | succ m =>
    have hden : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) + 2 := by positivity
    refine isMixedStrategy_iff.mpr ⟨fun x => ?_, ?_⟩
    · simp only [carryPrior, Nat.succ_ne_zero, ↓reduceIte]
      exact div_nonneg (carryWeight_nonneg (m + 1) x) hden.le
    · simp only [carryPrior, Nat.succ_ne_zero, ↓reduceIte, div_eq_mul_inv, ← sum_mul]
      rw [sum_carryWeight_total m, mul_inv_cancel₀ hden.ne']

/-- Explicit round-by-round convergence profile for `(carryChain n, carryPrior n)` (`0 < n`). -/
theorem carryChain_convergence_rounds {n : ℕ} (hn : 0 < n) :
    0 < carryPrior n (carryInputFalse n) ∧
    0 < carryPrior n (carryInputTrue n) ∧
    carryChain n (carryInputFalse n) = false ∧
    carryChain n (carryInputTrue n) = true ∧
    (∀ r < n,
      commonKnowledge (carryChain n) (carryPrior n) (carryInputFalse n) r =
        commonKnowledge (carryChain n) (carryPrior n) (carryInputTrue n) r ∧
      condExpect (carryChain n) (carryPrior n)
        (commonKnowledge (carryChain n) (carryPrior n) (carryInputFalse n) r) = 1 / 2 ∧
      roundPrice (carryChain n) (carryPrior n)
        (commonKnowledge (carryChain n) (carryPrior n) (carryInputFalse n) r)
        (carryInputFalse n) =
        (if r + 1 < n then 1 / 2 else (3 * (n : ℝ) - 1) / (6 * (n : ℝ))) ∧
      roundPrice (carryChain n) (carryPrior n)
        (commonKnowledge (carryChain n) (carryPrior n) (carryInputTrue n) r)
        (carryInputTrue n) =
        (if r + 1 < n then 1 / 2 else (3 * (n : ℝ) + 1) / (6 * (n : ℝ)))) ∧
    ((∀ y ∈ commonKnowledge (carryChain n) (carryPrior n) (carryInputFalse n) n,
        carryChain n y = false) ∧
      roundPrice (carryChain n) (carryPrior n)
        (commonKnowledge (carryChain n) (carryPrior n) (carryInputFalse n) n)
        (carryInputFalse n) = 0) ∧
    ((∀ y ∈ commonKnowledge (carryChain n) (carryPrior n) (carryInputTrue n) n,
        carryChain n y = true) ∧
      roundPrice (carryChain n) (carryPrior n)
        (commonKnowledge (carryChain n) (carryPrior n) (carryInputTrue n) n)
        (carryInputTrue n) = 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hc_pos : (0 : ℝ) < (2 * ((m + 1 : ℕ) : ℝ) + 2)⁻¹ := by positivity
  have hP_eq : carryPrior (m + 1) =
      fun z => (2 * ((m + 1 : ℕ) : ℝ) + 2)⁻¹ * carryWeight (m + 1) z := by
    funext z
    simp [carryPrior, div_eq_inv_mul]
  obtain ⟨hlt, hf_done, ht_done⟩ := carryWeight_rounds_core m
  have hfpos : 0 < carryPrior (m + 1) (carryInputFalse (m + 1)) :=
    hP_eq ▸ mul_pos hc_pos (carryWeight_carryInputFalse_pos m)
  have htpos : 0 < carryPrior (m + 1) (carryInputTrue (m + 1)) :=
    hP_eq ▸ mul_pos hc_pos (carryWeight_carryInputTrue_pos m)
  let f := carryChain (m + 1)
  let P := carryPrior (m + 1)
  let W := carryWeight (m + 1)
  have hdone_of (x : Fin (2 * (m + 1)) → Bool) (c : Bool) (hxpos : 0 < P x)
      (hw_done : ∀ y ∈ commonKnowledge f W x (m + 1), f y = c) :
      (∀ y ∈ commonKnowledge f P x (m + 1), f y = c) ∧
        roundPrice f P (commonKnowledge f P x (m + 1)) x = if c then 1 else 0 := by
    have hconst : ∀ y ∈ commonKnowledge f P x (m + 1), f y = c := fun y hy =>
      hw_done y (by rwa [show P = _ from hP_eq, commonKnowledge_const_mul hc_pos] at hy)
    refine ⟨hconst, roundPrice_eq_const (by omega) fun i => (agentBid_apply _ _ _ _ _).trans <|
      condExpect_eq_const
        ((filter_subset _ _).trans (commonKnowledge_subset_priorSupport _ _ _ _))
        ⟨x, mem_agentKnowledge.mpr ⟨mem_commonKnowledge_self hxpos (m + 1), rfl⟩⟩
        fun z hz => hconst z (mem_agentKnowledge.mp hz).1⟩
  refine ⟨hfpos, htpos, carryChain_carryInputFalse (m + 1), carryChain_carryInputTrue m,
    fun r hr => ?_,
    by simpa only [Bool.false_eq_true, ↓reduceIte] using
      hdone_of (carryInputFalse (m + 1)) false hfpos hf_done,
    by simpa only [↓reduceIte] using
      hdone_of (carryInputTrue (m + 1)) true htpos ht_done⟩
  rw [hP_eq]
  simp only [commonKnowledge_const_mul hc_pos, condExpect_const_mul hc_pos.ne',
    roundPrice_const_mul hc_pos.ne']
  exact hlt r hr

/-- **Theorem 26.15** ([PennockSami2007, p. 669]): for every `n > 0`, there exist a `2n`-input
weighted threshold function `Cₙ`, prior `Pₙ`, and positive-mass states `x₀, x₁` with `Cₙ x₀ = false`
and `Cₙ x₁ = true` that stay indistinguishable through all rounds `r < n` and separate at
round `n`. -/
theorem exists_n_round_lower_bound {n : ℕ} (hn : 0 < n) :
    ∃ (f : (Fin (2 * n) → Bool) → Bool) (P : (Fin (2 * n) → Bool) → ℝ)
      (x₀ x₁ : Fin (2 * n) → Bool),
      IsWeightedThreshold f ∧ IsMixedStrategy P ∧
      0 < P x₀ ∧ 0 < P x₁ ∧ f x₀ = false ∧ f x₁ = true ∧
      (∀ r < n,
        commonKnowledge f P x₀ r = commonKnowledge f P x₁ r ∧
        condExpect f P (commonKnowledge f P x₀ r) = 1 / 2 ∧
        roundPrice f P (commonKnowledge f P x₀ r) x₀ ≠ 0 ∧
        roundPrice f P (commonKnowledge f P x₁ r) x₁ ≠ 1) ∧
      ((∀ y ∈ commonKnowledge f P x₀ n, f y = false) ∧
        roundPrice f P (commonKnowledge f P x₀ n) x₀ = 0) ∧
      ((∀ y ∈ commonKnowledge f P x₁ n, f y = true) ∧
        roundPrice f P (commonKnowledge f P x₁ n) x₁ = 1) := by
  obtain ⟨hfpos, htpos, hff, hft, hlt, hf_done, ht_done⟩ := carryChain_convergence_rounds hn
  refine ⟨carryChain n, carryPrior n, carryInputFalse n, carryInputTrue n,
    isWeightedThreshold_carryChain n, isMixedStrategy_carryPrior n,
    hfpos, htpos, hff, hft, fun r hr => ?_, hf_done, ht_done⟩
  obtain ⟨hSeq, hce, hpf, hpt⟩ := hlt r hr
  have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  refine ⟨hSeq, hce, ?_, ?_⟩
  · rw [hpf]
    split_ifs
    · norm_num
    · exact (div_pos (by linarith) (by linarith)).ne'
  · rw [hpt]
    split_ifs
    · norm_num
    · exact (div_lt_one (by linarith)).mpr (by linarith) |>.ne

end Theorem26_15

end Cslib.GameTheory.PredictionMarket
