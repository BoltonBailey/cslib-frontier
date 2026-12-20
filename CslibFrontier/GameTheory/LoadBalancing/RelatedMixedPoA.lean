/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.LoadBalancing.MixedNash
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogDivLogLog
import CslibFrontier.GameTheory.LoadBalancing.MixedPoA
import CslibFrontier.GameTheory.LoadBalancing.PurePoA
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mixed Nash price of anarchy upper bound on uniformly related machines

This module formalizes the Czumaj–Vöcking `O(log m / log log log m)` upper bound on the mixed
Nash price of anarchy for selfish load balancing on `m ≥ 16` uniformly related machines
([CzumajVocking2002]; [Vocking2007], §20.5, Theorem 20.15, Lemma 20.16, and Lemma 20.17,
pp. 533–536), matching the `Ω(log m / log log log m)` lower bound in
`CslibFrontier.GameTheory.LoadBalancing.RelatedMixedLower`.

## Proof overview

Let `G` be a uniformly related load-balancing game on `m = |M|` machines and let `p` be any mixed
Nash equilibrium of `G`. When `optMakespan = 0`, `expectedMakespan p = 0`. Otherwise
`0 < OPT = G.optMakespan`, and:

1. **Expected-load speed prefixes and `O(log m / log log m)` maximum expected load**
   (`expectedSpeedPrefix`, `card_expectedSpeedPrefix_ge`, `expectedLoad_le_log_div_log_log`):
   define `L_k = {j : M | ∀ j', speed j ≤ speed j' → k * OPT ≤ E[ℓ_{j'}]}`. If `0 < p i j` and
   `E[ℓ_j] ≥ (k + 1) * OPT`, the mixed Nash inequality forces `Aopt i ∈ L_k` for any optimal pure
   assignment `Aopt`, giving `(k + 1) * #(L_{k+1}) ≤ #(L_k)` and hence `c! ≤ m` whenever some
   machine has `E[ℓ_j] ≥ (c + 1) * OPT`. Consequently, for `m ≥ 3`,
   `E[ℓ_j] ≤ (4 * log m / log (log m) + 3) * OPT ≤ (6 * log m / log (log m)) * OPT`.
2. **Speed doubling across expected-load groups** (`speed_doubling_expectedGroup`, [Vocking2007],
   Lemma 20.16): if machine `b` has `E[ℓ_b] < (k + 1) * OPT` and `L_{k+3}` is nonempty, then every
   job placing positive probability on `L_{k+3}` has `weight i > 2 * speed b * OPT` and
   `Aopt i ∈ L_{k+2}`. Comparing speed sums forces some machine in `G_{k+2} = L_{k+2} \ L_{k+3}` to
   have speed strictly greater than `2 * speed b` (hence `2 * s(k) < s(k + 2)`), and therefore a
   machine `j'` with `2 * speed b < speed j'` and `E[ℓ_{j'}] < (k + 3) * OPT`.
3. **Job-size cap for small-probability assignments** (`weight_le_twelve_mul_speed_mul_optMakespan`,
   [Vocking2007], Lemma 20.17): for every machine `j` and job `i` with `0 < p i j < 1 / 4`,
   setting `k = ⌊E[ℓ_j] / OPT⌋₊` and comparing `j` either with the speed-doubled machine `j'` from
   step 2 (when `L_{k+3}` is nonempty) or with `Aopt i` (when `L_{k+3}` is empty, so
   `E[ℓ_{Aopt i}] < (k + 4) * OPT`) yields `weight i ≤ 12 * speed j * OPT`.
4. **Heavy/light split, weighted Chernoff, and geometric tail integration**
   (`expectedMakespan_le_log_div_log_log_log`, [CzumajVocking2002]; [Vocking2007],
   Theorem 20.15): split each machine's load into `T_j^{(1)} = {i | 1 / 4 ≤ p i j}`
   (deterministically at most `4 * E[ℓ_j] ≤ (24 * log m / log log log m) * OPT`) and
   `T_j^{(2)} = {i | p i j < 1 / 4}` (per-job load at most `12 * OPT` whenever `0 < p i j`).
   Setting `T = 48 * log m / log (log (log m))` (`m ≥ 16`), the weighted Chernoff bound
   (`prob_subset_load_ge_le_one_div_pow`) gives
   `Pr[load_2 A j ≥ (r + 1) * T * OPT] ≤ 1 / m ^ (2 * (r + 1))` for every `r : ℕ`, so the union
   bound and a finite layer-cake sum (`sum_mul_le_two_mul_of_coord_tail`) give
   `E[max_j load_2 A j] ≤ 2 * T * OPT` and hence
   `expectedMakespan p ≤ (120 * log m / log (log (log m))) * OPT`.

## Main definitions

* `Cslib.GameTheory.LoadBalancingGame.expectedSpeedPrefix`: the speed-sorted prefix `L_k` of
  machines all of whose at-least-as-fast peers have expected load at least `k * optMakespan`.

## Main results

* `Cslib.GameTheory.LoadBalancingGame.card_expectedSpeedPrefix_ge`,
  `Cslib.GameTheory.LoadBalancingGame.expectedLoad_le_log_div_log_log`: mixed-Nash speed-prefix
  cardinality growth `(k + 1) * #(L_{k+1}) ≤ #(L_k)` and `O(log m / log log m)` expected-load
  upper bound.
* `Cslib.GameTheory.LoadBalancingGame.speed_doubling_expectedGroup` ([Vocking2007], Lemma 20.16):
  speed doubling `2 * s(k) < s(k + 2)` between expected-load groups `G_k = L_k \ L_{k+1}`.
* `Cslib.GameTheory.LoadBalancingGame.weight_le_twelve_mul_speed_mul_optMakespan`
  ([Vocking2007], Lemma 20.17): every machine `j` and job `i` with `0 < p i j < 1 / 4` satisfies
  `weight i ≤ 12 * speed j * optMakespan`.
* `Cslib.GameTheory.LoadBalancingGame.expectedMakespan_le_log_div_log_log_log`
  ([CzumajVocking2002]; [Vocking2007], Theorem 20.15): for every load-balancing game on
  `m = |M| ≥ 16` uniformly related machines and every mixed Nash equilibrium `p`,
  `expectedMakespan p ≤ (120 * log m / log (log (log m))) * optMakespan`.

## References

* [CzumajVocking2002]
* [Vocking2007]
-/

public section

namespace Cslib.GameTheory.LoadBalancingGame

open Finset
open Cslib.ForMathlib.Real

section ExpectedSpeedPrefix

variable {ι M : Type*} [Fintype ι] [DecidableEq ι] [Fintype M] [DecidableEq M] [Nonempty M]

/-- The **expected-load speed-sorted prefix** `L_k` of machines all of whose at-least-as-fast peers
have expected load at least `k * optMakespan` under mixed profile `p` ([CzumajVocking2002];
[Vocking2007], §20.5, pp. 533–534). -/
@[expose] noncomputable def expectedSpeedPrefix (G : LoadBalancingGame ι M) (p : ι → M → ℝ)
    (k : ℕ) : Finset M :=
  open scoped Classical in
  univ.filter fun j =>
    ∀ j' : M, G.speed j ≤ G.speed j' → (k : ℝ) * G.optMakespan ≤ G.expectedLoad p j'

@[simp]
private theorem mem_expectedSpeedPrefix_iff (G : LoadBalancingGame ι M) (p : ι → M → ℝ)
    (k : ℕ) (j : M) :
    j ∈ G.expectedSpeedPrefix p k ↔
      ∀ j' : M, G.speed j ≤ G.speed j' → (k : ℝ) * G.optMakespan ≤ G.expectedLoad p j' := by
  classical
  simp only [expectedSpeedPrefix, mem_filter, mem_univ, true_and]

private theorem mul_optMakespan_le_expectedLoad_of_mem_prefix (G : LoadBalancingGame ι M)
    (p : ι → M → ℝ) (k : ℕ) {j : M} (hj : j ∈ G.expectedSpeedPrefix p k) :
    (k : ℝ) * G.optMakespan ≤ G.expectedLoad p j :=
  (G.mem_expectedSpeedPrefix_iff p k j).mp hj j le_rfl

omit [Nonempty M] in
/-- Unconditional mixed-Nash expected-load inequality: if `0 < p i j`, then for every machine `k`,
`expectedLoad p j ≤ expectedLoad p k + weight i / speed k`. -/
private theorem expectedLoad_le_of_isMixedNash_pos (G : LoadBalancingGame ι M) {p : ι → M → ℝ}
    (hp : G.toCostGame.IsMixedNash p) {i : ι} {j : M} (hij : 0 < p i j) (k : M) :
    G.expectedLoad p j ≤ G.expectedLoad p k + G.weight i / G.speed k := by
  have hNE := ((G.isMixedNash_iff p).mp hp).2 i j hij k
  have hpij_le1 : p i j ≤ 1 := (hp.1 i).le_one j
  have h1 : 0 ≤ (1 - p i j) * (G.weight i / G.speed j) :=
    mul_nonneg (sub_nonneg.mpr hpij_le1) (div_nonneg (G.weight_nonneg i) (G.speed_pos j).le)
  have h2 : (1 - p i k) * (G.weight i / G.speed k) ≤ G.weight i / G.speed k := by
    have hdiv_nn : 0 ≤ G.weight i / G.speed k := div_nonneg (G.weight_nonneg i) (G.speed_pos k).le
    nlinarith [(hp.1 i).nonneg k]
  linarith

/-- Mixed-Nash prefix-list inclusion: if `0 < p i j` and `expectedLoad p j ≥ (k + 1) * optMakespan`,
then any optimal assignment `Aopt` places `i` on a machine in `expectedSpeedPrefix G p k`. -/
private theorem mem_expectedSpeedPrefix_of_expectedLoad_ge (G : LoadBalancingGame ι M)
    {p : ι → M → ℝ} {Aopt : ι → M} (hp : G.toCostGame.IsMixedNash p)
    (hAopt : G.makespan Aopt = G.optMakespan) {k : ℕ} {i : ι} {j : M} (hij : 0 < p i j)
    (hge : ((k + 1 : ℕ) : ℝ) * G.optMakespan ≤ G.expectedLoad p j) :
    Aopt i ∈ G.expectedSpeedPrefix p k :=
  G.mem_prefix_of_nash_load_ge hAopt (G.mem_expectedSpeedPrefix_iff p k) hge
    (G.expectedLoad_le_of_isMixedNash_pos hp hij)

omit [DecidableEq ι] [Fintype M] [DecidableEq M] [Nonempty M] in
/-- Speed-weighted expected load over a subset `S` of machines equals the probability-weighted
sum of job weights assigned to `S`. -/
private theorem sum_speed_mul_expectedLoad_subset (G : LoadBalancingGame ι M) (p : ι → M → ℝ)
    (S : Finset M) :
    ∑ j ∈ S, G.speed j * G.expectedLoad p j =
      ∑ i : ι, (∑ j ∈ S, p i j) * G.weight i := by
  simp only [expectedLoad, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun j _ => ?_
  have hs := (G.speed_pos j).ne'
  field_simp

/-- Speed-sum comparison across any two machine subsets `S₁, S₂` under a mixed Nash equilibrium:
if every machine in `S₁` has `expectedLoad p j ≥ c * optMakespan` and every job placing positive
probability on `S₁` is assigned by `Aopt` into `S₂`, then `c * ∑_{S₁} speed ≤ ∑_{S₂} speed`. -/
private theorem speed_sum_mul_le_of_expectedLoad_ge (G : LoadBalancingGame ι M)
    {p : ι → M → ℝ} {Aopt : ι → M} (hp : G.toCostGame.IsMixedNash p)
    (hopt : 0 < G.optMakespan) (hAopt : G.makespan Aopt = G.optMakespan)
    {c : ℝ} (S₁ S₂ : Finset M)
    (hle : ∀ j ∈ S₁, c * G.optMakespan ≤ G.expectedLoad p j)
    (hmap : ∀ i : ι, ∀ j ∈ S₁, 0 < p i j → Aopt i ∈ S₂) :
    c * ∑ j ∈ S₁, G.speed j ≤ ∑ j ∈ S₂, G.speed j := by
  classical
  have h1 : c * G.optMakespan * ∑ j ∈ S₁, G.speed j ≤
      ∑ j ∈ S₁, G.speed j * G.expectedLoad p j := by
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    have hl := hle j hj
    nlinarith [(G.speed_pos j).le]
  have h2 : ∑ j ∈ S₁, G.speed j * G.expectedLoad p j ≤ ∑ i with Aopt i ∈ S₂, G.weight i := by
    rw [G.sum_speed_mul_expectedLoad_subset p S₁, sum_filter]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : Aopt i ∈ S₂
    · rw [ite_eq_left hi]
      have hple1 : ∑ j ∈ S₁, p i j ≤ 1 := by
        rw [← (hp.1 i).sum_eq_one]
        exact sum_le_univ_sum_of_nonneg fun j => (hp.1 i).nonneg j
      nlinarith [G.weight_nonneg i]
    · have hzero : ∑ j ∈ S₁, p i j = 0 := by
        refine sum_eq_zero fun j hj => ?_
        rcases ((hp.1 i).nonneg j).eq_or_lt with h | hpos
        · exact h.symm
        · exact absurd (hmap i j hj hpos) hi
      rw [ite_eq_right hi, hzero, zero_mul]
  have h3 := G.sum_weight_Aopt_mem_le hAopt S₂
  exact le_of_mul_le_mul_left (a := G.optMakespan) (by linarith) hopt

/-- **Mixed-Nash speed-prefix cardinality growth**: for every mixed Nash equilibrium `p` with
`0 < optMakespan` and every `k : ℕ`,
`(k + 1) * #(expectedSpeedPrefix G p (k + 1)) ≤ #(expectedSpeedPrefix G p k)`. -/
theorem card_expectedSpeedPrefix_ge (G : LoadBalancingGame ι M) {p : ι → M → ℝ}
    (hp : G.toCostGame.IsMixedNash p) (hopt : 0 < G.optMakespan) (k : ℕ) :
    (k + 1) * #(G.expectedSpeedPrefix p (k + 1)) ≤ #(G.expectedSpeedPrefix p k) := by
  classical
  refine G.card_speedPrefix_step_of_sum_speed_le (G.expectedLoad p) (G.expectedSpeedPrefix p)
    (fun r j => G.mem_expectedSpeedPrefix_iff p r j) G.optMakespan_nonneg k fun _ => ?_
  obtain ⟨Aopt, hAopt⟩ := G.exists_makespan_eq_optMakespan
  exact G.speed_sum_mul_le_of_expectedLoad_ge hp hopt hAopt
    (G.expectedSpeedPrefix p (k + 1)) (G.expectedSpeedPrefix p k)
    (fun j hj => G.mul_optMakespan_le_expectedLoad_of_mem_prefix p (k + 1) hj)
    fun i j hj hpos => G.mem_expectedSpeedPrefix_of_expectedLoad_ge hp hAopt hpos
      (G.mul_optMakespan_le_expectedLoad_of_mem_prefix p (k + 1) hj)

/-- A machine with expected load at least `(c + 1) * optMakespan > 0` receives some job with
positive probability. -/
private theorem exists_pos_of_expectedLoad_ge (G : LoadBalancingGame ι M) {p : ι → M → ℝ}
    (hp : G.toCostGame.IsMixedNash p) (hopt : 0 < G.optMakespan) {j : M} {c : ℕ}
    (hge : ((c + 1 : ℕ) : ℝ) * G.optMakespan ≤ G.expectedLoad p j) : ∃ i, 0 < p i j := by
  by_contra! hnone
  have h0 : G.expectedLoad p j = 0 :=
    sum_eq_zero fun i _ => by rw [le_antisymm (hnone i) ((hp.1 i).nonneg j), zero_mul]
  have : (0 : ℝ) < ((c + 1 : ℕ) : ℝ) := by positivity
  nlinarith

/-- Factorial bound on machine count from a large expected load: if `0 < optMakespan` and some
machine `j` has `expectedLoad p j ≥ (c + 1) * optMakespan`, then `c! ≤ |M|`. -/
private theorem factorial_le_card_of_expectedLoad_ge (G : LoadBalancingGame ι M) {p : ι → M → ℝ}
    (hp : G.toCostGame.IsMixedNash p) (hopt : 0 < G.optMakespan) (j : M) {c : ℕ}
    (hge : ((c + 1 : ℕ) : ℝ) * G.optMakespan ≤ G.expectedLoad p j) :
    c.factorial ≤ Fintype.card M := by
  classical
  obtain ⟨Aopt, hAopt⟩ := G.exists_makespan_eq_optMakespan
  obtain ⟨i₀, hi₀⟩ := G.exists_pos_of_expectedLoad_ge hp hopt hge
  exact factorial_le_card_of_prefix_step (G.expectedSpeedPrefix p)
    (G.card_expectedSpeedPrefix_ge hp hopt)
    (card_pos.mpr ⟨Aopt i₀, G.mem_expectedSpeedPrefix_of_expectedLoad_ge hp hAopt hi₀ hge⟩)

/-- **Maximum expected load in uniformly related mixed Nash equilibria**: on `m = |M| ≥ 3`
uniformly related machines, every machine `j` has expected load at most
`(4 * log m / log (log m) + 3) * optMakespan = O(log m / log log m) * OPT`. -/
theorem expectedLoad_le_log_div_log_log (G : LoadBalancingGame ι M) (hm : 3 ≤ Fintype.card M)
    {p : ι → M → ℝ} (hp : G.toCostGame.IsMixedNash p) (j : M) :
    G.expectedLoad p j ≤
      (4 * Real.log (Fintype.card M) / Real.log (Real.log (Fintype.card M)) + 3) *
        G.optMakespan := by
  rcases G.optMakespan_nonneg.eq_or_lt with hopt0 | hopt_pos
  · have hw0 : ∀ i, G.weight i = 0 := G.weight_eq_zero_of_optMakespan_eq_zero hopt0.symm
    have hE0 : G.expectedLoad p j = 0 := by simp [expectedLoad, hw0]
    rw [hE0, ← hopt0, mul_zero]
  · exact le_log_div_log_log_add_three_mul_of_factorial_le hm hopt_pos
      (G.expectedLoad_nonneg j fun i => (hp.1 i).nonneg j) fun _ =>
        G.factorial_le_card_of_expectedLoad_ge hp hopt_pos j

end ExpectedSpeedPrefix

section SpeedDoublingAndJobCap

variable {ι M : Type*} [Fintype ι] [DecidableEq ι] [Fintype M] [DecidableEq M] [Nonempty M]

/-- Core speed-doubling step ([Vocking2007], §20.5, Lemma 20.16, pp. 534–535): if
`0 < optMakespan`, machine `b` has `expectedLoad p b < (k + 1) * optMakespan`, and
`expectedSpeedPrefix G p (k + 3)` is nonempty, then `G_{k + 2} = L_{k + 2} \ L_{k + 3}` contains a
machine strictly faster than `2 * speed b`. -/
private theorem exists_mem_expectedGroup_speed_gt_two_mul (G : LoadBalancingGame ι M)
    {p : ι → M → ℝ} (hp : G.toCostGame.IsMixedNash p) (hopt : 0 < G.optMakespan)
    {k : ℕ} {b : M} (hb : G.expectedLoad p b < ((k + 1 : ℕ) : ℝ) * G.optMakespan)
    (hne : (G.expectedSpeedPrefix p (k + 3)).Nonempty) :
    ∃ j ∈ G.expectedSpeedPrefix p (k + 2) \ G.expectedSpeedPrefix p (k + 3),
      2 * G.speed b < G.speed j := by
  classical
  obtain ⟨Aopt, hAopt⟩ := G.exists_makespan_eq_optMakespan
  let H : Finset M := (G.expectedSpeedPrefix p (k + 2)).filter fun j => 2 * G.speed b < G.speed j
  -- Every job `i` placing positive probability on `L_{k+3}` has `Aopt i ∈ H`.
  have hmap : ∀ i : ι, ∀ a ∈ G.expectedSpeedPrefix p (k + 3), 0 < p i a → Aopt i ∈ H := by
    intro i a ha hpos
    have ha_ge : ((k + 3 : ℕ) : ℝ) * G.optMakespan ≤ G.expectedLoad p a :=
      G.mul_optMakespan_le_expectedLoad_of_mem_prefix p (k + 3) ha
    have hmem : Aopt i ∈ G.expectedSpeedPrefix p (k + 2) :=
      G.mem_expectedSpeedPrefix_of_expectedLoad_ge hp hAopt hpos ha_ge
    have hNE_b := G.expectedLoad_le_of_isMixedNash_pos hp hpos b
    have hdiv_gt : 2 * G.optMakespan < G.weight i / G.speed b := by
      cast_linarith
    have hw_gt : 2 * G.speed b * G.optMakespan < G.weight i := by
      have := (lt_div_iff₀ (G.speed_pos b)).mp hdiv_gt
      linarith
    have hopt_i : G.weight i / G.speed (Aopt i) ≤ G.optMakespan := by
      rw [← hAopt]
      exact G.weight_div_speed_le_makespan Aopt i
    have hw_le : G.weight i ≤ G.speed (Aopt i) * G.optMakespan := by
      have := (div_le_iff₀ (G.speed_pos (Aopt i))).mp hopt_i
      linarith
    have hsp_gt : 2 * G.speed b < G.speed (Aopt i) := by nlinarith
    exact mem_filter.mpr ⟨hmem, hsp_gt⟩
  -- Speed-sum comparison: `(k + 3) * ∑_{L_{k+3}} speed ≤ ∑_H speed`.
  have hspeed_le :
      ((k + 3 : ℕ) : ℝ) * ∑ a ∈ G.expectedSpeedPrefix p (k + 3), G.speed a ≤
        ∑ j ∈ H, G.speed j :=
    G.speed_sum_mul_le_of_expectedLoad_ge hp hopt hAopt (G.expectedSpeedPrefix p (k + 3)) H
      (fun a ha => G.mul_optMakespan_le_expectedLoad_of_mem_prefix p (k + 3) ha) hmap
  -- If no machine in `L_{k+2} \ L_{k+3}` has speed `> 2 * speed b`, then `H ⊆ L_{k+3}`.
  by_contra hnone
  push Not at hnone
  have hH_sub : H ⊆ G.expectedSpeedPrefix p (k + 3) := by
    intro j hj
    obtain ⟨hj2, hsp⟩ := mem_filter.mp hj
    by_contra hj3
    have := hnone j (mem_sdiff.mpr ⟨hj2, hj3⟩)
    linarith
  have hsum_H : ∑ j ∈ H, G.speed j ≤ ∑ a ∈ G.expectedSpeedPrefix p (k + 3), G.speed a :=
    sum_le_sum_of_subset_of_nonneg hH_sub fun j _ _ => (G.speed_pos j).le
  have hsum_pos : 0 < ∑ a ∈ G.expectedSpeedPrefix p (k + 3), G.speed a :=
    sum_pos (fun a _ => G.speed_pos a) hne
  cast_nlinarith

/-- **Speed doubling across expected-load groups** ([CzumajVocking2002]; [Vocking2007], §20.5,
Lemma 20.16, pp. 534–535): for `G_r = L_r \ L_{r + 1}`, if `0 < optMakespan`, `G_k` is nonempty,
and `L_{k + 3}` is nonempty, then `G_{k + 2}` is nonempty and its maximum machine speed strictly
exceeds twice the maximum machine speed of `G_k`. -/
theorem speed_doubling_expectedGroup (G : LoadBalancingGame ι M) {p : ι → M → ℝ}
    (hp : G.toCostGame.IsMixedNash p) (hopt : 0 < G.optMakespan) {k : ℕ}
    (hGk : (G.expectedSpeedPrefix p k \ G.expectedSpeedPrefix p (k + 1)).Nonempty)
    (hLk3 : (G.expectedSpeedPrefix p (k + 3)).Nonempty) :
    ∃ (hGk2 : (G.expectedSpeedPrefix p (k + 2) \ G.expectedSpeedPrefix p (k + 3)).Nonempty),
      2 * (G.expectedSpeedPrefix p k \ G.expectedSpeedPrefix p (k + 1)).sup' hGk G.speed <
        (G.expectedSpeedPrefix p (k + 2) \ G.expectedSpeedPrefix p (k + 3)).sup' hGk2 G.speed := by
  classical
  obtain ⟨jmax, hjmax, hmax⟩ := exists_mem_eq_sup' hGk G.speed
  have hjmax_not : jmax ∉ G.expectedSpeedPrefix p (k + 1) := (mem_sdiff.mp hjmax).2
  simp only [mem_expectedSpeedPrefix_iff, not_forall, not_le] at hjmax_not
  obtain ⟨b, hsb, hEb⟩ := hjmax_not
  obtain ⟨j₂, hj₂, hsp₂⟩ := G.exists_mem_expectedGroup_speed_gt_two_mul hp hopt hEb hLk3
  refine ⟨⟨j₂, hj₂⟩, ?_⟩
  have hle_sup : G.speed j₂ ≤
      (G.expectedSpeedPrefix p (k + 2) \ G.expectedSpeedPrefix p (k + 3)).sup' ⟨j₂, hj₂⟩ G.speed :=
    le_sup' G.speed hj₂
  linarith

/-- Speed-doubling witness with an explicit expected-load ceiling: if `0 < optMakespan`,
`expectedLoad p b < (k + 1) * optMakespan`, and `L_{k + 3}` is nonempty, then there exists a
machine `j'` with `2 * speed b < speed j'` and `expectedLoad p j' < (k + 3) * optMakespan`. -/
private theorem exists_faster_expectedLoad_lt (G : LoadBalancingGame ι M) {p : ι → M → ℝ}
    (hp : G.toCostGame.IsMixedNash p) (hopt : 0 < G.optMakespan) {k : ℕ} {b : M}
    (hb : G.expectedLoad p b < ((k + 1 : ℕ) : ℝ) * G.optMakespan)
    (hLk3 : (G.expectedSpeedPrefix p (k + 3)).Nonempty) :
    ∃ j' : M,
      2 * G.speed b < G.speed j' ∧
        G.expectedLoad p j' < ((k + 3 : ℕ) : ℝ) * G.optMakespan := by
  classical
  obtain ⟨j₂, hj₂, hsp₂⟩ := G.exists_mem_expectedGroup_speed_gt_two_mul hp hopt hb hLk3
  have hj₂_not : j₂ ∉ G.expectedSpeedPrefix p (k + 3) := (mem_sdiff.mp hj₂).2
  simp only [mem_expectedSpeedPrefix_iff, not_forall, not_le] at hj₂_not
  obtain ⟨j', hsj', hEj'⟩ := hj₂_not
  exact ⟨j', hsp₂.trans_le hsj', hEj'⟩

/-- **Small-probability job-size cap** ([CzumajVocking2002]; [Vocking2007], §20.5, Lemma 20.17,
p. 535): in any mixed Nash equilibrium `p` on uniformly related machines, every machine `j` and
job `i` with `0 < p i j < 1 / 4` satisfies `weight i ≤ 12 * speed j * optMakespan`. -/
theorem weight_le_twelve_mul_speed_mul_optMakespan (G : LoadBalancingGame ι M) {p : ι → M → ℝ}
    (hp : G.toCostGame.IsMixedNash p) (j : M) (i : ι) (hpos : 0 < p i j)
    (hlt : p i j < 1 / 4) :
    G.weight i ≤ 12 * G.speed j * G.optMakespan := by
  classical
  rcases G.optMakespan_nonneg.eq_or_lt with hopt0 | hopt_pos
  · rw [G.weight_eq_zero_of_optMakespan_eq_zero hopt0.symm i, ← hopt0, mul_zero]
  · set k : ℕ := ⌊G.expectedLoad p j / G.optMakespan⌋₊
    have hk_le : (k : ℝ) * G.optMakespan ≤ G.expectedLoad p j := (le_div_iff₀ hopt_pos).mp
      (Nat.floor_le (div_nonneg (G.expectedLoad_nonneg j fun i => (hp.1 i).nonneg j) hopt_pos.le))
    have hEj_lt : G.expectedLoad p j < ((k + 1 : ℕ) : ℝ) * G.optMakespan := by
      push_cast
      exact (div_lt_iff₀ hopt_pos).mp (Nat.lt_floor_add_one _)
    have hws_nn : 0 ≤ G.weight i / G.speed j :=
      div_nonneg (G.weight_nonneg i) (G.speed_pos j).le
    have hlhs_ge : (3 / 4 : ℝ) * (G.weight i / G.speed j) ≤
        (1 - p i j) * (G.weight i / G.speed j) := by
      nlinarith
    suffices hdiv_le : G.weight i / G.speed j ≤ 12 * G.optMakespan by
      linarith [(div_le_iff₀ (G.speed_pos j)).mp hdiv_le]
    by_cases hLk3 : (G.expectedSpeedPrefix p (k + 3)).Nonempty
    · -- Compare `j` against `j'` with `speed j' > 2 * speed j` and `E[ℓ_{j'}] < (k + 3) * OPT`.
      obtain ⟨j', hsp', hEj'⟩ := G.exists_faster_expectedLoad_lt hp hopt_pos hEj_lt hLk3
      have hNE := ((G.isMixedNash_iff p).mp hp).2 i j hpos j'
      have hhalf : G.weight i / G.speed j' ≤ (1 / 2 : ℝ) * (G.weight i / G.speed j) := by
        have h1 : G.weight i / G.speed j' ≤ G.weight i / (2 * G.speed j) :=
          div_le_div_of_nonneg_left (G.weight_nonneg i) (by linarith [G.speed_pos j]) hsp'.le
        have h2 : G.weight i / (2 * G.speed j) = (1 / 2 : ℝ) * (G.weight i / G.speed j) := by
          field_simp [(G.speed_pos j).ne']
        linarith
      have hrhs_le : (1 - p i j') * (G.weight i / G.speed j') ≤ G.weight i / G.speed j' := by
        have : 0 ≤ G.weight i / G.speed j' := div_nonneg (G.weight_nonneg i) (G.speed_pos j').le
        nlinarith [(hp.1 i).nonneg j']
      cast_linarith
    · -- `L_{k+3}` is empty, so every machine (including `Aopt i`) has `E[ℓ] < (k + 4) * OPT`.
      obtain ⟨Aopt, hAopt⟩ := G.exists_makespan_eq_optMakespan
      have hEAopt_lt : G.expectedLoad p (Aopt i) < ((k + 4 : ℕ) : ℝ) * G.optMakespan := by
        by_contra! hge
        replace hge : ((k + 3 + 1 : ℕ) : ℝ) * G.optMakespan ≤ G.expectedLoad p (Aopt i) := hge
        obtain ⟨r, hr⟩ := G.exists_pos_of_expectedLoad_ge hp hopt_pos hge
        exact hLk3 ⟨_, G.mem_expectedSpeedPrefix_of_expectedLoad_ge hp hAopt hr hge⟩
      have hNE := ((G.isMixedNash_iff p).mp hp).2 i j hpos (Aopt i)
      have hopt_i : G.weight i / G.speed (Aopt i) ≤ G.optMakespan := by
        rw [← hAopt]
        exact G.weight_div_speed_le_makespan Aopt i
      have hrhs_le : (1 - p i (Aopt i)) * (G.weight i / G.speed (Aopt i)) ≤ G.optMakespan := by
        have : 0 ≤ G.weight i / G.speed (Aopt i) :=
          div_nonneg (G.weight_nonneg i) (G.speed_pos (Aopt i)).le
        nlinarith [(hp.1 i).nonneg (Aopt i)]
      cast_linarith

end SpeedDoublingAndJobCap

section RelatedMixedPoAUpper

variable {ι M : Type*} [Fintype ι] [DecidableEq ι] [Fintype M] [DecidableEq M] [Nonempty M]

omit [DecidableEq ι] in
/-- Heavy/light load split: splitting each machine's load into jobs with `p i j ≥ 1 / 4` (bounded
deterministically by `4 * E[ℓ_j] ≤ 4 * B`) and light jobs (`p i j < 1 / 4`) gives
`makespan A ≤ 4 * B + max_j lightLoad A j`. -/
private theorem makespan_le_heavy_add_lightMax (G : LoadBalancingGame ι M) {p : ι → M → ℝ}
    (hp : ∀ i, IsMixedStrategy (p i)) {B : ℝ} (hE_le : ∀ j : M, G.expectedLoad p j ≤ B)
    (A : ι → M) :
    open scoped Classical in
    G.makespan A ≤
      4 * B + univ.sup' univ_nonempty fun j : M =>
        ∑ i ∈ (univ.filter fun i => p i j < 1 / 4) with A i = j, G.weight i / G.speed j := by
  classical
  refine (G.makespan_le_iff A).mpr fun j => ?_
  have hheavy : (∑ i with A i = j ∧ ¬p i j < 1 / 4, G.weight i / G.speed j) ≤
      4 * G.expectedLoad p j := by
    rw [expectedLoad, mul_sum]
    calc (∑ i with A i = j ∧ ¬p i j < 1 / 4, G.weight i / G.speed j)
        ≤ ∑ i with A i = j ∧ ¬p i j < 1 / 4, 4 * (p i j * (G.weight i / G.speed j)) :=
          sum_le_sum fun i hi => by
            nlinarith [not_lt.mp (mem_filter.mp hi).2.2,
              div_nonneg (G.weight_nonneg i) (G.speed_pos j).le]
      _ ≤ ∑ i : ι, 4 * (p i j * (G.weight i / G.speed j)) :=
          sum_le_univ_sum_of_nonneg fun i =>
            mul_nonneg (by norm_num) (mul_nonneg ((hp i).nonneg j)
              (div_nonneg (G.weight_nonneg i) (G.speed_pos j).le))
  rw [show G.load A j = ∑ i with A i = j, G.weight i / G.speed j from rfl,
    ← sum_filter_add_sum_filter_not _ (fun i => p i j < 1 / 4), filter_filter, filter_filter,
    show (∑ i with A i = j ∧ p i j < 1 / 4, G.weight i / G.speed j) =
      ∑ i ∈ (univ.filter fun i => p i j < 1 / 4) with A i = j, G.weight i / G.speed j by
      simp only [filter_filter, and_comm]]
  linarith [hE_le j, le_sup' (fun k : M =>
    ∑ i ∈ (univ.filter fun i => p i k < 1 / 4) with A i = k, G.weight i / G.speed k) (mem_univ j)]

/-- Weighted Chernoff tail for the light-job load (`p i j < 1 / 4`) on machine `j` at thresholds
`(r + 1) * (T * OPT)`, given `E[ℓ_j] ≤ M₀ * OPT`, `M₀ ≤ T`, and
`2 * log |M| ≤ (T / 12) * (log (T / M₀) - 1)`. -/
private theorem lightLoad_tail_le (G : LoadBalancingGame ι M)
    {p : ι → M → ℝ} (hp : G.toCostGame.IsMixedNash p) {M₀ T : ℝ}
    (hopt_pos : 0 < G.optMakespan) (hM₀_pos : 0 < M₀) (hT_ge : M₀ ≤ T)
    (hE_le : ∀ j : M, G.expectedLoad p j ≤ M₀ * G.optMakespan)
    (hch : 2 * Real.log (Fintype.card M) ≤ (T / 12) * (Real.log (T / M₀) - 1))
    (r : ℕ) (j : M) :
    open scoped Classical in
    (∑ A : ι → M,
        if ((r + 1 : ℕ) : ℝ) * (T * G.optMakespan) ≤
            ∑ i ∈ (univ.filter fun i => p i j < 1 / 4) with A i = j,
              G.weight i / G.speed j then
          productWeight p A else 0) ≤
      1 / (Fintype.card M : ℝ) ^ (2 * (r + 1)) := by
  classical
  have hm_pos : (0 : ℝ) < (Fintype.card M : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hT_pos : 0 < T := hM₀_pos.trans_le hT_ge
  let tr : ℝ := ((r + 1 : ℕ) : ℝ) * (T * G.optMakespan)
  have hr1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
  have htr_ge : M₀ * G.optMakespan ≤ tr :=
    (mul_le_mul_of_nonneg_right hT_ge hopt_pos.le).trans
      (le_mul_of_one_le_left (mul_pos hT_pos hopt_pos).le hr1)
  have hcap : ∀ i ∈ (univ.filter fun i => p i j < 1 / 4), 0 < p i j →
      G.weight i / G.speed j ≤ 12 * G.optMakespan := fun i hi hpos =>
    (div_le_iff₀ (G.speed_pos j)).mpr <| by
      linarith [G.weight_le_twelve_mul_speed_mul_optMakespan hp j i hpos (mem_filter.mp hi).2]
  have hmean :
      ∑ i ∈ (univ.filter fun i => p i j < 1 / 4), p i j * (G.weight i / G.speed j) ≤
        M₀ * G.optMakespan :=
    (sum_le_univ_sum_of_nonneg fun i =>
      mul_nonneg ((hp.1 i).nonneg j) (div_nonneg (G.weight_nonneg i) (G.speed_pos j).le)).trans
      (hE_le j)
  have hlog_tr : Real.log (T / M₀) ≤ Real.log (tr / (M₀ * G.optMakespan)) := by
    rw [show tr / (M₀ * G.optMakespan) = ((r + 1 : ℕ) : ℝ) * (T / M₀) from by
      dsimp only [tr]
      field_simp]
    exact Real.log_le_log (div_pos hT_pos hM₀_pos)
      (le_mul_of_one_le_left (div_pos hT_pos hM₀_pos).le hr1)
  refine G.prob_subset_load_ge_le_one_div_pow hp.1 j (univ.filter fun i => p i j < 1 / 4)
    (2 * (r + 1)) (by positivity) (by positivity) htr_ge hcap hmean hm_pos ?_
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 12 * G.optMakespan)]
  have hch_r := mul_le_mul_of_nonneg_left hch
    (by positivity : 0 ≤ ((r + 1 : ℕ) : ℝ) * (12 * G.optMakespan))
  have hmul : ((2 * (r + 1) : ℕ) : ℝ) * Real.log (Fintype.card M) * (12 * G.optMakespan) ≤
      tr * (Real.log (T / M₀) - 1) := by
    dsimp only [tr]
    cast_nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hlog_tr (by positivity : 0 ≤ tr), mul_pos hM₀_pos hopt_pos]

/-- **Uniformly related mixed price of anarchy upper bound** ([CzumajVocking2002]; [Vocking2007],
§20.5, Theorem 20.15, pp. 533–536): for every load-balancing game on `m = |M| ≥ 16` uniformly
related machines and every mixed Nash equilibrium `p`,
`expectedMakespan p ≤ (120 * log m / log (log (log m))) * optMakespan`. -/
theorem expectedMakespan_le_log_div_log_log_log (G : LoadBalancingGame ι M)
    (hm : 16 ≤ Fintype.card M) {p : ι → M → ℝ} (hp : G.toCostGame.IsMixedNash p) :
    G.expectedMakespan p ≤
      (120 * Real.log (Fintype.card M) / Real.log (Real.log (Real.log (Fintype.card M)))) *
        G.optMakespan := by
  classical
  set m : ℕ := Fintype.card M
  obtain ⟨hx_gt_e, hy_gt1⟩ :=
    exp_one_lt_log_of_sixteen_le (by exact_mod_cast hm : (16 : ℝ) ≤ m)
  set x : ℝ := Real.log (m : ℝ)
  set y : ℝ := Real.log x
  set z : ℝ := Real.log y
  have hx_pos : 0 < x := (Real.exp_pos 1).trans hx_gt_e
  have hy_pos : 0 < y := zero_lt_one.trans hy_gt1
  have hz_pos : 0 < z := Real.log_pos hy_gt1
  rcases G.optMakespan_nonneg.eq_or_lt with hopt0 | hopt_pos
  · rw [G.expectedMakespan_eq_zero_of_optMakespan_eq_zero hopt0.symm p, ← hopt0, mul_zero]
  · let M₀ : ℝ := 6 * x / y
    let T : ℝ := 48 * x / z
    have hcoef : 4 * x / y + 3 ≤ M₀ := by
      have h3 : (3 : ℝ) ≤ 2 * x / y := (le_div_iff₀ hy_pos).mpr (by
        linarith [log_le_half_of_pos hx_pos])
      linarith [show M₀ = 4 * x / y + 2 * x / y by ring]
    have hE_le : ∀ j : M, G.expectedLoad p j ≤ M₀ * G.optMakespan := fun j =>
      (G.expectedLoad_le_log_div_log_log (by omega) hp j).trans
        (mul_le_mul_of_nonneg_right hcoef hopt_pos.le)
    have hT_ratio : T / M₀ = 8 * (y / z) := by
      dsimp only [T, M₀]
      field_simp
      ring
    have hz_le_y : z ≤ y := by linarith [Real.log_le_sub_one_of_pos hy_pos]
    have hT_ge : M₀ ≤ T := (one_le_div (by positivity : 0 < M₀)).mp <| by
      rw [hT_ratio]
      linarith [(one_le_div hz_pos).mpr hz_le_y]
    have hlog_TM₀ : z / 2 ≤ Real.log (T / M₀) - 1 := by
      have hlog8_gt1 : 1 < Real.log 8 :=
        (Real.lt_log_iff_exp_lt (by norm_num)).mpr (Real.exp_one_lt_d9.trans (by norm_num))
      have hz_sub_logz : z / 2 ≤ z - Real.log z := by linarith [log_le_half_of_pos hz_pos]
      real_log [hT_ratio, show Real.log y = z from rfl]
    have hch : 2 * x ≤ (T / 12) * (Real.log (T / M₀) - 1) := by
      have hT12 : T / 12 * (z / 2) = 2 * x := by
        dsimp only [T]
        field_simp
        ring
      nlinarith [show 0 ≤ T / 12 by positivity]
    let lightLoad (A : ι → M) (j : M) : ℝ :=
      ∑ i ∈ (univ.filter fun i => p i j < 1 / 4) with A i = j, G.weight i / G.speed j
    let lightMax (A : ι → M) : ℝ := univ.sup' univ_nonempty (lightLoad A)
    have hp1 : ∀ i, ∑ j, p i j = 1 := fun i => (hp.1 i).sum_eq_one
    have hE_lightMax :
        ∑ A : ι → M, productWeight p A * lightMax A ≤ 2 * (T * G.optMakespan) := by
      refine sum_mul_le_two_mul_of_coord_tail (productWeight_nonneg fun i => (hp.1 i).nonneg)
        (sum_productWeight hp1) (by omega) (fun A => ?_) (by positivity)
        (G.lightLoad_tail_le hp hopt_pos (by positivity) hT_ge hE_le hch)
      obtain ⟨j, -, hj⟩ := exists_mem_eq_sup' (univ_nonempty (α := M)) (lightLoad A)
      exact ⟨j, hj.le⟩
    have hE_total : G.expectedMakespan p ≤ (4 * M₀ + 2 * T) * G.optMakespan := calc
      G.expectedMakespan p = ∑ A : ι → M, productWeight p A * G.makespan A := rfl
      _ ≤ ∑ A : ι → M, productWeight p A * (4 * (M₀ * G.optMakespan) + lightMax A) :=
          sum_le_sum fun A _ => mul_le_mul_of_nonneg_left
            (G.makespan_le_heavy_add_lightMax hp.1 hE_le A)
            (productWeight_nonneg (fun i => (hp.1 i).nonneg) A)
      _ = 4 * (M₀ * G.optMakespan) + ∑ A : ι → M, productWeight p A * lightMax A := by
          simp only [mul_add, sum_add_distrib, ← sum_mul, sum_productWeight hp1, one_mul]
      _ ≤ (4 * M₀ + 2 * T) * G.optMakespan := by linarith
    have hcoef_le : 4 * M₀ + 2 * T ≤ 120 * x / z := by
      have hdiv : x / y ≤ x / z := div_le_div_of_nonneg_left hx_pos.le hz_pos hz_le_y
      linarith [show 4 * M₀ + 2 * T = 24 * (x / y) + 96 * (x / z) by ring,
        show 120 * x / z = 120 * (x / z) by ring]
    exact hE_total.trans (mul_le_mul_of_nonneg_right hcoef_le hopt_pos.le)

end RelatedMixedPoAUpper

end Cslib.GameTheory.LoadBalancingGame
