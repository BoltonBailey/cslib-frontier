/-
Copyright (c) 2026 Olivia Daniels, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.Bipartite
public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.Analysis.Asymptotics.GrowthDominance
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Random sparse boundary expanders for the weak pigeonhole principle

Lemma 7.4 of the ECCC preprint TR26-316 [AlekseevGryaznovItsyksonPitassiRobereTzameret2026]
constructs sparse bipartite boundary expanders between `2 n` pigeons and `n` holes by sampling
each edge independently with probability `p = Δ / n`, where `Δ = ⌈24 ln (2 n)⌉`
(`Cslib.Logic.PL.SemanticPC.bipartiteRandomGraph`). With probability at least `1 - 1 / (2 n)`
(tending to `1` as `n → ∞`), the sampled graph satisfies `IsSparseBoundaryExpander G Δ`:

* every set `J` of at most `s = n / (4 Δ)` pigeons has at least `(Δ / 4) |J|` unique neighbours
  (`Cslib.Bipartite.uniqueNeighbors`);
* every pigeon has degree at most `2 Δ`;
* every hole has degree at most `4 Δ`.

For a fixed set `J` of `j` pigeons (`1 ≤ j ≤ n / (4 Δ)`), the events that distinct holes lie in
the boundary `∂(J)` depend on disjoint columns of the edge matrix and are therefore mutually
independent, each occurring with probability `j p (1 - p) ^ (j - 1) ≥ (3 / 4) j Δ / n` by
Bernoulli's inequality. The lower-tail multiplicative Chernoff bound (`pi_sum_le_one_sub_mul`)
with `δ = 2 / 3` bounds the probability that `|∂(J)| ≤ (Δ / 4) j` by `exp (-j Δ / 6) ≤ (2 n) ^
(-4 j)`, beating `C(2 n, j) ≤ (2 n) ^ j` by `(2 n) ^ (-3 j)`. The upper-tail multiplicative
Chernoff bound (`pi_sum_ge_one_add_mul_of_le_one`) with `δ = 1` bounds each pigeon degree above
`2 Δ` by `(2 n) ^ (-8)` and each hole degree above `4 Δ` by `(2 n) ^ (-16)`.

This module also provides the exact probability `p ^ |S|` that a random bipartite graph contains a
fixed set `S` of edges (`prob_forall_edge_of_finset`), used in the sparsification lemma (Lemma
7.13).

## Main definitions

* `Cslib.Logic.PL.SemanticPC.bipartiteRandomGraph`: the Erdős–Rényi bipartite graph distribution
  on `Fin m` and `Fin n` with edge probability `p`.
* `Cslib.Logic.PL.SemanticPC.IsSparseBoundaryExpander`: the boundary-expansion and degree bounds
  of Lemma 7.4.

## Main results

* `Cslib.Logic.PL.SemanticPC.prob_forall_edge_of_finset`: a fixed set `S` of edges is present
  with probability `p ^ |S|`.
* `Cslib.Logic.PL.SemanticPC.prob_not_isSparseBoundaryExpander_le`: explicit failure probability
  bound `≤ 1 / (2 n)` for Lemma 7.4.
* `Cslib.Logic.PL.SemanticPC.tendsto_prob_isSparseBoundaryExpander`: asymptotic form of Lemma 7.4.

## References

* [Y. Alekseev, S. Gryaznov, D. Itsykson, T. Pitassi, R. Robere, I. Tzameret, *Hard instances for
  strong semantic proof systems: CNFs for depth-four PC and deep instances for
  AC⁰[2]-Frege*][AlekseevGryaznovItsyksonPitassiRobereTzameret2026], Lemma 7.4 (p. 52, proof p. 73)
-/

public section

namespace Cslib.Logic.PL.SemanticPC

open Finset Filter Cslib.Bipartite Cslib.Probability.PMF
open scoped unitInterval Topology

/-! ### Random bipartite graphs and edge-pattern probabilities -/

/-- The random bipartite graph on `m` left vertices and `n` right vertices in which each pair
`(u, v)` is an edge independently with probability `p`. -/
@[expose] noncomputable def bipartiteRandomGraph (m n : ℕ) (p : I) :
    PMF (Fin m → Fin n → Bool) :=
  pi fun _ : Fin m => pi fun _ : Fin n => coin p

/-- The three conclusions of Lemma 7.4 of [AlekseevGryaznovItsyksonPitassiRobereTzameret2026]
for a bipartite graph `G` with `2 n` pigeons, `n` holes, and sparsity parameter `Δ`. -/
@[expose] def IsSparseBoundaryExpander {n : ℕ} (G : Fin (2 * n) → Fin n → Bool) (Δ : ℕ) : Prop :=
  (∀ J : Finset (Fin (2 * n)), (#J : ℝ) ≤ (n : ℝ) / (4 * Δ) →
      ((Δ : ℝ) / 4) * #J ≤ #(uniqueNeighbors (fun u v => G u v = true) J)) ∧
    (∀ u : Fin (2 * n), #{v : Fin n | G u v = true} ≤ 2 * Δ) ∧
    (∀ v : Fin n, #{u : Fin (2 * n) | G u v = true} ≤ 4 * Δ)

/-- Transposing a random bipartite graph swaps the numbers of left and right vertices. -/
private theorem map_flip_bipartiteRandomGraph (m n : ℕ) (p : I) :
    (bipartiteRandomGraph m n p).map (fun G v u => G u v) = bipartiteRandomGraph n m p := by
  ext H
  rw [PMF.map_apply, tsum_eq_single (fun u v => H v u)]
  · simp only [bipartiteRandomGraph, pi_apply, ite_true]
    exact Finset.prod_comm
  · intro G hG
    rw [ite_eq_right]
    intro heq
    exact hG (funext fun u => funext fun v => (congrFun (congrFun heq v) u).symm)

/-- Currying identifies the product of coins on `Fin m × Fin n` with `bipartiteRandomGraph`. -/
private theorem map_curry_pi_coin (m n : ℕ) (p : I) :
    (pi fun _ : Fin m × Fin n => coin p).map Function.curry = bipartiteRandomGraph m n p := by
  ext G
  rw [PMF.map_apply, tsum_eq_single (Function.uncurry G)]
  · simp only [bipartiteRandomGraph, pi_apply, Fintype.prod_prod_type, Function.curry_uncurry,
      ↓reduceIte, Function.uncurry_apply_pair]
  · intro f hf
    rw [ite_eq_right]
    intro heq
    exact hf (funext fun e => (congrFun (congrFun heq e.1) e.2).symm)

/-- Under an independent product of `p`-biased coins, a prescribed pattern `b₀` on a subset `S`
occurs with probability `∏ i ∈ S, (if b₀ i then p else 1 - p)`. -/
private theorem pi_coin_pattern_toReal {α : Type*} [Fintype α] (p : I)
    (S : Finset α) (b₀ : α → Bool) :
    ((pi fun _ : α => coin p).toOuterMeasure {f | ∀ i ∈ S, f i = b₀ i}).toReal =
      ∏ i ∈ S, if b₀ i then (p : ℝ) else 1 - p := by
  classical
  rw [toOuterMeasure_apply_toReal]
  have hterm (f : α → Bool) :
      (if ∀ i ∈ S, f i = b₀ i then ((pi fun _ : α => coin p) f).toReal else 0) =
        ∏ i : α, if i ∈ S → f i = b₀ i then (coin p (f i)).toReal else 0 := by
    by_cases hf : ∀ i ∈ S, f i = b₀ i
    · rw [ite_eq_left hf, pi_apply, ENNReal.toReal_prod]
      exact Finset.prod_congr rfl fun i _ => (ite_eq_left fun hi => hf i hi).symm
    · rw [ite_eq_right hf]
      push Not at hf
      obtain ⟨i, hiS, hfi⟩ := hf
      exact (Finset.prod_eq_zero (mem_univ i) (ite_eq_right fun h => hfi (h hiS))).symm
  refine (Finset.sum_congr rfl fun f _ => by convert hterm f).trans ?_
  rw [← Fintype.prod_sum (fun i b => if i ∈ S → b = b₀ i then (coin p b).toReal else 0)]
  rw [← Finset.prod_subset (subset_univ S)]
  · refine Finset.prod_congr rfl fun i hi => ?_
    cases b₀ i <;> simp [coin_apply_toReal, hi]
  · intro i _ hi
    simp [coin_apply_toReal, hi]

/-- **Subgraph edge-set probability**: in `bipartiteRandomGraph m n p`, a fixed set `S` of
pigeon–hole pairs is simultaneously present with probability `p ^ |S|`. -/
theorem prob_forall_edge_of_finset {m n : ℕ} (p : I) (S : Finset (Fin m × Fin n)) :
    ((bipartiteRandomGraph m n p).toOuterMeasure {G | ∀ e ∈ S, G e.1 e.2 = true}).toReal =
      (p : ℝ) ^ #S := by
  rw [← map_curry_pi_coin, PMF.toOuterMeasure_map_apply]
  have hpre : Function.curry ⁻¹' {G : Fin m → Fin n → Bool | ∀ e ∈ S, G e.1 e.2 = true} =
      {f : Fin m × Fin n → Bool | ∀ e ∈ S, f e = true} := rfl
  rw [hpre, pi_coin_pattern_toReal]
  simp

/-! ### Single-vertex degree and unique-neighbour tail bounds -/

/-- In a column of independent `p`-biased coins, the probability that `J` has a unique `true`
entry is `#J * p * (1 - p) ^ (#J - 1)`. -/
private theorem prob_card_filter_eq_one {m : ℕ} (p : I) (J : Finset (Fin m)) :
    ((pi fun _ : Fin m => coin p).toOuterMeasure
        {col | #{u ∈ J | col u = true} = 1}).toReal =
      (#J : ℝ) * p * (1 - p) ^ (#J - 1) := by
  classical
  have hpart : {col : Fin m → Bool | #{u ∈ J | col u = true} = 1} =
      ⋃ u₀ ∈ J, {col | ∀ u ∈ J, col u = decide (u = u₀)} := by
    ext col
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, card_eq_one]
    constructor
    · rintro ⟨u₀, hu₀⟩
      have hu₀mem : u₀ ∈ {u ∈ J | col u = true} := hu₀.symm ▸ mem_singleton_self u₀
      refine ⟨u₀, (mem_filter.1 hu₀mem).1, fun u hu => ?_⟩
      by_cases h : u = u₀
      · simp [h, (mem_filter.1 hu₀mem).2]
      · simp only [h, decide_false, Bool.eq_false_iff]
        intro htrue
        exact h (mem_singleton.1 (hu₀ ▸ mem_filter.2 ⟨hu, htrue⟩))
    · rintro ⟨u₀, hu₀J, hcol⟩
      refine ⟨u₀, Finset.ext fun u => ?_⟩
      simp only [mem_filter, mem_singleton]
      exact ⟨fun ⟨huJ, hct⟩ => by simpa [hcol u huJ] using hct,
        fun h => h ▸ ⟨hu₀J, by simpa using hcol u₀ hu₀J⟩⟩
  have hsum : ((pi fun _ : Fin m => coin p).toOuterMeasure
        (⋃ u₀ ∈ J, {col | ∀ u ∈ J, col u = decide (u = u₀)})).toReal =
      ∑ u₀ ∈ J, ((pi fun _ : Fin m => coin p).toOuterMeasure
        {col | ∀ u ∈ J, col u = decide (u = u₀)}).toReal := by
    simp_rw [toOuterMeasure_apply_toReal]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun col _ => ?_
    by_cases h : ∃ u₀ ∈ J, ∀ u ∈ J, col u = decide (u = u₀)
    · obtain ⟨u₀, hu₀, hcol⟩ := h
      rw [ite_eq_left (Set.mem_iUnion₂.2 ⟨u₀, hu₀, hcol⟩), Finset.sum_eq_single u₀]
      · exact (ite_eq_left hcol).symm
      · intro u₁ _ hne
        refine ite_eq_right fun hcol₁ => ?_
        have h1 := hcol u₀ hu₀
        have h2 := hcol₁ u₀ hu₀
        simp only [decide_true, hne.symm, decide_false] at h1 h2
        exact Bool.noConfusion (h1.symm.trans h2)
      · exact fun hno => (hno hu₀).elim
    · rw [ite_eq_right (by simpa using h)]
      exact (Finset.sum_eq_zero fun u₀ hu₀ => ite_eq_right fun hcol => h ⟨u₀, hu₀, hcol⟩).symm
  rw [hpart, hsum]
  have heach (u₀ : Fin m) (hu₀ : u₀ ∈ J) :
      ((pi fun _ : Fin m => coin p).toOuterMeasure
          {col | ∀ u ∈ J, col u = decide (u = u₀)}).toReal =
        (p : ℝ) * (1 - p) ^ (#J - 1) := by
    rw [pi_coin_pattern_toReal, ← Finset.mul_prod_erase _ _ hu₀]
    simp only [decide_true, ↓reduceIte]
    have hprod : (∏ u ∈ J.erase u₀, if decide (u = u₀) = true then (p : ℝ) else 1 - p) =
        ∏ _u ∈ J.erase u₀, (1 - (p : ℝ)) :=
      Finset.prod_congr rfl fun u hu => by simp [(mem_erase.1 hu).1]
    rw [hprod, Finset.prod_const, card_erase_of_mem hu₀]
  rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Shared upper-tail row-degree bound: in `bipartiteRandomGraph m n p`, if the expected row
degree `n * p` is at most `μ`, the probability that some row has degree exceeding `2 μ` is at most
`m * exp (-μ / 3)`. -/
private theorem prob_exists_row_deg_gt_le {m n : ℕ} (p : I) {μ : ℝ}
    (hμ : (n : ℝ) * (p : ℝ) ≤ μ) :
    ((bipartiteRandomGraph m n p).toOuterMeasure
        {G | ∃ u : Fin m, 2 * μ < (#{v : Fin n | G u v = true} : ℝ)}).toReal ≤
      (m : ℝ) * Real.exp (-(μ / 3)) := by
  refine (toOuterMeasure_toReal_le_card_mul (bipartiteRandomGraph m n p) (univ : Finset (Fin m))
    (E := {G | ∃ u : Fin m, 2 * μ < (#{v : Fin n | G u v = true} : ℝ)})
    (c := Real.exp (-(μ / 3)))
    (fun u => {G | 2 * μ < (#{v : Fin n | G u v = true} : ℝ)})
    (fun G ⟨u, hu⟩ => ⟨u, mem_univ u, hu⟩) fun u _ => ?_).trans_eq
    (by simp only [card_univ, Fintype.card_fin])
  let score : Fin n → Bool → ℝ := fun _ b => if b then 1 else 0
  have hmean : ∑ _v : Fin n, ∑ b : Bool, (coin p b).toReal * score _v b ≤ μ := by
    simpa only [score, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero,
      add_zero, coin_apply_toReal, Finset.sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul] using hμ
  have hchern := pi_sum_ge_one_add_mul_of_le_one (fun _ : Fin n => coin p) score
    (fun _ b _ => by cases b <;> simp [score]) hmean zero_le_one le_rfl
  have hmap : (bipartiteRandomGraph m n p).map (fun G => G u) = pi fun _ : Fin n => coin p :=
    pi_map_eval _ u
  have hmono : ((bipartiteRandomGraph m n p).toOuterMeasure
      {G | 2 * μ < (#{v : Fin n | G u v = true} : ℝ)}).toReal ≤
      ((pi fun _ : Fin n => coin p).toOuterMeasure
        {row | (1 + 1) * μ ≤ ∑ v : Fin n, score v (row v)}).toReal := by
    rw [← hmap, PMF.toOuterMeasure_map_apply]
    refine ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono fun G hG => ?_)
    change (1 + 1) * μ ≤ ∑ v : Fin n, score v (G u v)
    have hcard : (∑ v : Fin n, score v (G u v)) = (#{v : Fin n | G u v = true} : ℝ) := by
      simp [score, Finset.sum_boole]
    rw [hcard]
    have hlt : 2 * μ < (#{v : Fin n | G u v = true} : ℝ) := hG
    linarith
  exact hmono.trans (hchern.trans_eq (by ring_nf))

/-- Failure bound for the left-degree condition of Lemma 7.4: the probability that some pigeon has
degree exceeding `2 Δ` is at most `2 n * exp (-Δ / 3)`. -/
private theorem prob_exists_left_deg_gt_le {n Δ : ℕ} (hΔn : Δ ≤ n) :
    let p : I := ⟨(Δ : ℝ) / n, by positivity, div_le_one_of_le₀ (by exact_mod_cast hΔn)
      (by positivity)⟩
    ((bipartiteRandomGraph (2 * n) n p).toOuterMeasure
        {G | ∃ u : Fin (2 * n), 2 * Δ < #{v : Fin n | G u v = true}}).toReal ≤
      (2 * n : ℝ) * Real.exp (-((Δ : ℝ) / 3)) := by
  intro p
  have hμ : (n : ℝ) * (p : ℝ) ≤ (Δ : ℝ) := by
    by_cases hn0 : n = 0
    · simp [hn0]
    · have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn0
      simp only [p]
      field_simp [this]
      exact le_rfl
  have heq : {G : Fin (2 * n) → Fin n → Bool | ∃ u, 2 * Δ < #{v | G u v = true}} =
      {G | ∃ u, 2 * (Δ : ℝ) < (#{v | G u v = true} : ℝ)} := by
    ext G
    simp only [Set.mem_ofPred_eq]
    exact exists_congr fun _ => by exact_mod_cast Iff.rfl
  rw [heq]
  exact (prob_exists_row_deg_gt_le (m := 2 * n) p hμ).trans_eq (by push_cast; rfl)

/-- Failure bound for the right-degree condition of Lemma 7.4: the probability that some hole has
degree exceeding `4 Δ` is at most `n * exp (-2 Δ / 3)`. -/
private theorem prob_exists_right_deg_gt_le {n Δ : ℕ} (hΔn : Δ ≤ n) :
    let p : I := ⟨(Δ : ℝ) / n, by positivity, div_le_one_of_le₀ (by exact_mod_cast hΔn)
      (by positivity)⟩
    ((bipartiteRandomGraph (2 * n) n p).toOuterMeasure
        {G | ∃ v : Fin n, 4 * Δ < #{u : Fin (2 * n) | G u v = true}}).toReal ≤
      (n : ℝ) * Real.exp (-(2 * (Δ : ℝ) / 3)) := by
  intro p
  have hμ : ((2 * n : ℕ) : ℝ) * (p : ℝ) ≤ 2 * (Δ : ℝ) := by
    by_cases hn0 : n = 0
    · simp [hn0]
    · have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn0
      simp only [p, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [this]
      exact le_rfl
  have hpre : {G : Fin (2 * n) → Fin n → Bool | ∃ v, 4 * Δ < #{u | G u v = true}} =
      (fun G v u => G u v) ⁻¹'
        {H : Fin n → Fin (2 * n) → Bool |
          ∃ v, 2 * (2 * (Δ : ℝ)) < (#{u | H v u = true} : ℝ)} := by
    ext G
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    exact exists_congr fun _ => by
      rw [show (2 : ℝ) * (2 * (Δ : ℝ)) = ((4 * Δ : ℕ) : ℝ) by push_cast; ring]
      exact_mod_cast Iff.rfl
  rw [hpre, ← PMF.toOuterMeasure_map_apply, map_flip_bipartiteRandomGraph]
  exact prob_exists_row_deg_gt_le (m := n) (n := 2 * n) p hμ

/-- Shared conversion `exp (-c) ≤ ((2 n) ^ k)⁻¹` whenever `k ln (2 n) ≤ c`. -/
private theorem exp_neg_le_two_mul_pow_inv {n k : ℕ} {c : ℝ} (hn : 0 < n)
    (hk : (k : ℝ) * Real.log (2 * (n : ℝ)) ≤ c) :
    Real.exp (-c) ≤ ((2 * (n : ℝ)) ^ k)⁻¹ := by
  have h2n_pos : (0 : ℝ) < 2 * n := by positivity
  refine (Real.exp_le_exp.2 (show -c ≤ -((k : ℝ) * Real.log (2 * n)) by linarith)).trans_eq ?_
  rw [Real.exp_neg, Real.exp_natCast_mul, Real.exp_log h2n_pos]

/-- For a fixed nonempty set `J` of at most `n / (4 Δ)` pigeons, the probability that `J` has fewer
than `(Δ / 4) |J|` unique neighbours is at most `exp (-|J| Δ / 6)`. -/
private theorem prob_uniqueNeighbors_lt_le {n Δ : ℕ} (hΔn : Δ ≤ n) (hΔ : 0 < Δ)
    {J : Finset (Fin (2 * n))} (hJ : (#J : ℝ) ≤ (n : ℝ) / (4 * Δ)) :
    let p : I := ⟨(Δ : ℝ) / n, by positivity, div_le_one_of_le₀ (by exact_mod_cast hΔn)
      (by positivity)⟩
    ((bipartiteRandomGraph (2 * n) n p).toOuterMeasure
        {G | (#(uniqueNeighbors (fun u v => G u v = true) J) : ℝ) < ((Δ : ℝ) / 4) * #J}).toReal ≤
      Real.exp (-((#J : ℝ) * Δ / 6)) := by
  intro p
  have hn : 0 < n := lt_of_lt_of_le hΔ hΔn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hΔ0 : (Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hΔ.ne'
  let score : Fin n → (Fin (2 * n) → Bool) → ℝ :=
    fun _ col => if #{u ∈ J | col u = true} = 1 then 1 else 0
  have hbern : (3 / 4 : ℝ) ≤ (1 - (p : ℝ)) ^ (#J - 1) := by
    have hp1 : (-2 : ℝ) ≤ -(p : ℝ) := by
      have := p.property.2
      linarith
    have h1 := one_add_mul_le_pow hp1 (#J - 1)
    rw [← sub_eq_add_neg] at h1
    have hjp : ((#J - 1 : ℕ) : ℝ) * p ≤ 1 / 4 := by
      have hle : ((#J - 1 : ℕ) : ℝ) ≤ #J := Nat.cast_le.2 (Nat.sub_le _ _)
      have hmul : (#J : ℝ) * p ≤ 1 / 4 := by
        have h' : (#J : ℝ) * ((Δ : ℝ) / n) ≤ ((n : ℝ) / (4 * Δ)) * ((Δ : ℝ) / n) :=
          mul_le_mul_of_nonneg_right hJ (by positivity)
        have heq : ((n : ℝ) / (4 * Δ)) * ((Δ : ℝ) / n) = 1 / 4 := by field_simp [hn0, hΔ0]
        linarith
      exact (mul_le_mul_of_nonneg_right hle p.property.1).trans hmul
    linarith
  have hcolMean (v : Fin n) :
      ∑ col : Fin (2 * n) → Bool, ((pi fun _ : Fin (2 * n) => coin p) col).toReal * score v col =
        (#J : ℝ) * p * (1 - p) ^ (#J - 1) := by
    rw [← prob_card_filter_eq_one p J, toOuterMeasure_toReal_eq_sum_ite]
    rfl
  have hmean : (3 / 4 : ℝ) * #J * Δ ≤
      ∑ v : Fin n, ∑ col : Fin (2 * n) → Bool,
        ((pi fun _ : Fin (2 * n) => coin p) col).toReal * score v col := by
    simp_rw [hcolMean]
    rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hnp : (n : ℝ) * ((#J : ℝ) * p * (1 - p) ^ (#J - 1)) =
        (#J : ℝ) * Δ * (1 - p) ^ (#J - 1) := by
      simp only [p]
      field_simp [hn0]
    rw [hnp]
    have hJΔ : (0 : ℝ) ≤ (#J : ℝ) * Δ := by positivity
    nlinarith [hbern, hJΔ]
  have hchern := pi_sum_le_one_sub_mul (fun _ : Fin n => pi fun _ : Fin (2 * n) => coin p) score
    (fun _ col _ => by simp only [score]; split_ifs <;> norm_num) hmean
    (show (0 : ℝ) ≤ 2 / 3 by norm_num)
  have hmono : ((bipartiteRandomGraph (2 * n) n p).toOuterMeasure
      {G | (#(uniqueNeighbors (fun u v => G u v = true) J) : ℝ) < ((Δ : ℝ) / 4) * #J}).toReal ≤
      ((bipartiteRandomGraph n (2 * n) p).toOuterMeasure
        {H | ∑ v : Fin n, score v (H v) ≤ (1 - 2 / 3) * ((3 / 4 : ℝ) * #J * Δ)}).toReal := by
    rw [← map_flip_bipartiteRandomGraph (2 * n) n p, PMF.toOuterMeasure_map_apply]
    refine ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono fun G hG => ?_)
    change ∑ v : Fin n, score v (fun u => G u v) ≤ (1 - 2 / 3) * ((3 / 4 : ℝ) * #J * Δ)
    have hcard : (∑ v : Fin n, score v (fun u => G u v)) =
        (#(uniqueNeighbors (fun u v => G u v = true) J) : ℝ) := by
      simp only [score, uniqueNeighbors, Finset.sum_boole, Finset.bipartiteBelow]
    rw [hcard]
    have hlt : (#(uniqueNeighbors (fun u v => G u v = true) J) : ℝ) < ((Δ : ℝ) / 4) * #J := hG
    linarith
  refine hmono.trans (hchern.trans_eq ?_)
  ring_nf

/-- Union bound for boundary expansion: when `24 ln (2 n) ≤ Δ ≤ n` and `n ≥ 2`, the probability
that `G` fails `(n / (4 Δ), Δ / 4)`-boundary expansion is at most `1 / (4 n ^ 3)`. -/
private theorem prob_not_boundary_expander_le {n Δ : ℕ} (hn : 2 ≤ n) (hΔn : Δ ≤ n)
    (hΔlog : 24 * Real.log (2 * n) ≤ Δ) :
    let p : I := ⟨(Δ : ℝ) / n, by positivity, div_le_one_of_le₀ (by exact_mod_cast hΔn)
      (by positivity)⟩
    ((bipartiteRandomGraph (2 * n) n p).toOuterMeasure
        {G | ¬ ∀ J : Finset (Fin (2 * n)), (#J : ℝ) ≤ (n : ℝ) / (4 * Δ) →
          ((Δ : ℝ) / 4) * #J ≤ #(uniqueNeighbors (fun u v => G u v = true) J)}).toReal ≤
      1 / (4 * (n : ℝ) ^ 3) := by
  intro p
  have hΔpos : 0 < Δ := Nat.cast_pos.1 <|
    lt_of_lt_of_le (mul_pos (by norm_num) (Real.log_pos (by cast_linarith [hn]))) hΔlog
  have h2n_pos : (0 : ℝ) < 2 * n := by positivity
  let 𝒥 : Finset (Finset (Fin (2 * n))) :=
    univ.filter fun J => J.Nonempty ∧ (#J : ℝ) ≤ (n : ℝ) / (4 * Δ)
  have hcov : {G : Fin (2 * n) → Fin n → Bool | ¬ ∀ J : Finset (Fin (2 * n)),
        (#J : ℝ) ≤ (n : ℝ) / (4 * Δ) →
        ((Δ : ℝ) / 4) * #J ≤ #(uniqueNeighbors (fun u v => G u v = true) J)} ⊆
      ⋃ J ∈ 𝒥, {G | (#(uniqueNeighbors (fun u v => G u v = true) J) : ℝ) <
        ((Δ : ℝ) / 4) * #J} := by
    intro G hG
    simp only [Set.mem_ofPred_eq, not_forall, not_le] at hG
    obtain ⟨J, hJs, hJlt⟩ := hG
    have hJne : J.Nonempty := Finset.ne_empty_iff_nonempty.1 fun h => by simp [h] at hJlt
    exact Set.mem_iUnion₂.2 ⟨J, mem_filter.2 ⟨mem_univ _, hJne, hJs⟩, hJlt⟩
  have heach (J : Finset (Fin (2 * n))) (hJ : J ∈ 𝒥) :
      ((bipartiteRandomGraph (2 * n) n p).toOuterMeasure
          {G | (#(uniqueNeighbors (fun u v => G u v = true) J) : ℝ) <
            ((Δ : ℝ) / 4) * #J}).toReal ≤ ((2 * n : ℝ) ^ (4 * #J))⁻¹ :=
    (prob_uniqueNeighbors_lt_le hΔn hΔpos (mem_filter.1 hJ).2.2).trans
      (exp_neg_le_two_mul_pow_inv (by omega)
        (by cast_nlinarith [hΔlog, Nat.cast_nonneg (α := ℝ) #J]))
  set r : ℝ := ((2 * n : ℝ) ^ 3)⁻¹ with hr_def
  have hr_half : r ≤ 1 / 2 := by
    rw [hr_def, inv_le_comm₀ (by positivity) (by norm_num)]
    have : (4 : ℝ) ≤ 2 * n := by cast_linarith [hn]
    nlinarith [sq_nonneg (2 * (n : ℝ))]
  have hfib (j : ℕ) : ∑ J ∈ 𝒥 with #J = j, ((2 * n : ℝ) ^ (4 * #J))⁻¹ ≤ r ^ j := by
    have hcard : #{J ∈ 𝒥 | #J = j} ≤ (2 * n).choose j :=
      (card_le_card fun J hJ => mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 hJ).2⟩).trans
        (by rw [card_powersetCard, card_univ, Fintype.card_fin])
    calc ∑ J ∈ 𝒥 with #J = j, ((2 * n : ℝ) ^ (4 * #J))⁻¹
        = (#{J ∈ 𝒥 | #J = j} : ℝ) * ((2 * n : ℝ) ^ (4 * j))⁻¹ := by
          rw [Finset.sum_congr rfl fun J hJ => by rw [(mem_filter.1 hJ).2], Finset.sum_const,
            nsmul_eq_mul]
      _ ≤ (2 * n : ℝ) ^ j * ((2 * n : ℝ) ^ (4 * j))⁻¹ := by
          gcongr
          exact_mod_cast hcard.trans (Nat.choose_le_pow (2 * n) j)
      _ = r ^ j := by
          rw [hr_def, inv_pow, ← pow_mul, show 4 * j = j + 3 * j by omega, pow_add, mul_inv,
            ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero j h2n_pos.ne'), one_mul, mul_comm 3 j]
  have h0 : ({J ∈ 𝒥 | #J = 0} : Finset (Finset (Fin (2 * n)))) = ∅ :=
    filter_eq_empty_iff.2 fun J hJ h => (mem_filter.1 hJ).2.1.ne_empty (card_eq_zero.1 h)
  have hgeom : ∑ i ∈ range (2 * n), r ^ (i + 1) ≤ 2 * r := by
    have hr0 : 0 ≤ r := by positivity
    have hg := geom_sum_Ico_le_of_lt_one (m := 0) (n := 2 * n) hr0 (by linarith)
    rw [← range_eq_Ico, pow_zero] at hg
    have hinv : 1 / (1 - r) ≤ 2 := (div_le_iff₀ (by linarith)).2 (by linarith)
    calc ∑ i ∈ range (2 * n), r ^ (i + 1) = r * ∑ i ∈ range (2 * n), r ^ i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [pow_succ']
      _ ≤ r * 2 := mul_le_mul_of_nonneg_left (hg.trans hinv) (by positivity)
      _ = 2 * r := mul_comm _ _
  calc ((bipartiteRandomGraph (2 * n) n p).toOuterMeasure _).toReal
      ≤ ((bipartiteRandomGraph (2 * n) n p).toOuterMeasure
          (⋃ J ∈ 𝒥, {G | (#(uniqueNeighbors (fun u v => G u v = true) J) : ℝ) <
            ((Δ : ℝ) / 4) * #J})).toReal :=
        ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono hcov)
    _ ≤ ∑ J ∈ 𝒥, ((2 * n : ℝ) ^ (4 * #J))⁻¹ :=
        (toOuterMeasure_toReal_biUnion_finset_le _ _ _).trans (Finset.sum_le_sum heach)
    _ = ∑ j ∈ range (2 * n + 1), ∑ J ∈ 𝒥 with #J = j, ((2 * n : ℝ) ^ (4 * #J))⁻¹ :=
        (Finset.sum_fiberwise_of_maps_to
          (fun J _ => mem_range.2 (Nat.lt_succ_of_le (by simpa using card_le_univ J))) _).symm
    _ = ∑ i ∈ range (2 * n), ∑ J ∈ 𝒥 with #J = i + 1, ((2 * n : ℝ) ^ (4 * #J))⁻¹ := by
        rw [Finset.sum_range_succ', h0, Finset.sum_empty, add_zero]
    _ ≤ 2 * r := (Finset.sum_le_sum fun i _ => hfib (i + 1)).trans hgeom
    _ = 1 / (4 * (n : ℝ) ^ 3) := by
        rw [hr_def]
        field_simp [h2n_pos.ne']
        ring

/-! ### Lemma 7.4 -/

/-- **Lemma 7.4** of [AlekseevGryaznovItsyksonPitassiRobereTzameret2026] (explicit failure bound).
For `n ≥ 2` and `24 ln (2 n) ≤ Δ ≤ n`, a random bipartite graph between `2 n` pigeons and `n` holes
with edge probability `Δ / n` fails `IsSparseBoundaryExpander G Δ` with probability at most
`1 / (2 n)`. -/
theorem prob_not_isSparseBoundaryExpander_le {n Δ : ℕ} (hn : 2 ≤ n) (hΔn : Δ ≤ n)
    (hΔlog : 24 * Real.log (2 * n) ≤ Δ) :
    let p : I := ⟨(Δ : ℝ) / n, by positivity, div_le_one_of_le₀ (by exact_mod_cast hΔn)
      (by positivity)⟩
    ((bipartiteRandomGraph (2 * n) n p).toOuterMeasure
        {G | ¬ IsSparseBoundaryExpander G Δ}).toReal ≤ 1 / (2 * (n : ℝ)) := by
  intro p
  have hn0 : 0 < n := by omega
  have h2n_pos : (0 : ℝ) < 2 * n := by positivity
  let μ := bipartiteRandomGraph (2 * n) n p
  let E₁ : Set (Fin (2 * n) → Fin n → Bool) :=
    {G | ¬ ∀ J : Finset (Fin (2 * n)), (#J : ℝ) ≤ (n : ℝ) / (4 * Δ) →
      ((Δ : ℝ) / 4) * #J ≤ #(uniqueNeighbors (fun u v => G u v = true) J)}
  let E₂ : Set (Fin (2 * n) → Fin n → Bool) :=
    {G | ∃ u : Fin (2 * n), 2 * Δ < #{v : Fin n | G u v = true}}
  let E₃ : Set (Fin (2 * n) → Fin n → Bool) :=
    {G | ∃ v : Fin n, 4 * Δ < #{u : Fin (2 * n) | G u v = true}}
  have hmeas : (μ.toOuterMeasure {G | ¬ IsSparseBoundaryExpander G Δ}).toReal ≤
      (μ.toOuterMeasure E₁).toReal + (μ.toOuterMeasure E₂).toReal +
        (μ.toOuterMeasure E₃).toReal := by
    have h12 := toOuterMeasure_toReal_le_add μ (E := E₁ ∪ E₂) (s := E₁) (t := E₂) fun _ h => h
    have hcov := toOuterMeasure_toReal_le_add μ
      (E := {G | ¬ IsSparseBoundaryExpander G Δ}) (s := E₁ ∪ E₂) (t := E₃) fun G hG => by
      simp only [Set.mem_ofPred_eq, IsSparseBoundaryExpander, not_and_or, not_forall, not_le] at hG
      rcases hG with h1 | h2 | h3
      · exact Or.inl (Or.inl (by simpa [E₁] using h1))
      · exact Or.inl (Or.inr h2)
      · exact Or.inr h3
    linarith
  have hE : (μ.toOuterMeasure E₁).toReal ≤ 1 / (4 * (n : ℝ)) :=
    (prob_not_boundary_expander_le hn hΔn hΔlog).trans
      (one_div_le_one_div_of_le (by positivity)
        (by nlinarith [sq_nonneg (n : ℝ), show (2 : ℝ) ≤ n by exact_mod_cast hn]))
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : (μ.toOuterMeasure E₂).toReal ≤ 1 / (8 * (n : ℝ)) := by
    refine (prob_exists_left_deg_gt_le hΔn).trans <|
      (mul_le_mul_of_nonneg_left
        (exp_neg_le_two_mul_pow_inv (k := 8) hn0 (by cast_linarith [hΔlog]))
        (by positivity)).trans ?_
    rw [show (2 * (n : ℝ)) * ((2 * n : ℝ) ^ 8)⁻¹ = 1 / (2 * (n : ℝ)) ^ 7 by
      field_simp [h2n_pos.ne']]
    exact one_div_le_one_div_of_le (by positivity)
      ((by nlinarith : (8 : ℝ) * n ≤ (2 * (n : ℝ)) ^ 2).trans
        (pow_le_pow_right₀ (by linarith) (by norm_num)))
  have hR : (μ.toOuterMeasure E₃).toReal ≤ 1 / (8 * (n : ℝ)) := by
    refine (prob_exists_right_deg_gt_le hΔn).trans <|
      (mul_le_mul_of_nonneg_left
        (exp_neg_le_two_mul_pow_inv (k := 16) hn0 (by cast_linarith [hΔlog]))
        (by positivity)).trans ?_
    rw [show (n : ℝ) * ((2 * n : ℝ) ^ 16)⁻¹ = (n : ℝ) / (2 * (n : ℝ)) ^ 16 by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (2 * (n : ℝ)) ^ 3 ≤ (2 * (n : ℝ)) ^ 16 :=
      pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith [sq_nonneg (n : ℝ)]
  have hsum : 1 / (4 * (n : ℝ)) + 1 / (8 * (n : ℝ)) + 1 / (8 * (n : ℝ)) = 1 / (2 * (n : ℝ)) := by
    field_simp [h2n_pos.ne']
    ring
  linarith

/-- For every fixed constant `C`, eventually `C * ⌈24 ln (2 n)⌉ ≤ n`. -/
theorem eventually_mul_ceil_log_le (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * ⌈24 * Real.log (2 * (n : ℝ))⌉₊ ≤ n := by
  have hnat : ∀ᶠ n : ℕ in atTop,
      Real.log (2 * (n : ℝ)) ≤ 1 / (96 * ((C : ℝ) + 1)) * (2 * (n : ℝ)) ^ (1 : ℝ) :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).eventually
      (Real.eventually_log_le_mul_rpow zero_lt_one (by positivity))
  filter_upwards [hnat, eventually_ge_atTop (2 * (C + 1))] with n hn hge
  have h2n : (1 : ℝ) ≤ 2 * (n : ℝ) := by cast_linarith [hge]
  rw [Real.rpow_one] at hn
  have h24 : 24 * Real.log (2 * (n : ℝ)) ≤ (n : ℝ) / (2 * ((C : ℝ) + 1)) := by
    have : 24 * Real.log (2 * (n : ℝ)) ≤ 24 * (1 / (96 * ((C : ℝ) + 1)) * (2 * (n : ℝ))) :=
      mul_le_mul_of_nonneg_left hn (by norm_num)
    have heq : 24 * (1 / (96 * ((C : ℝ) + 1)) * (2 * (n : ℝ))) = (n : ℝ) / (2 * ((C : ℝ) + 1)) := by
      have : (C : ℝ) + 1 ≠ 0 := by positivity
      field_simp [this]
      ring
    linarith
  have hceil : (⌈24 * Real.log (2 * (n : ℝ))⌉₊ : ℝ) ≤ (n : ℝ) / ((C : ℝ) + 1) := by
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 24 * Real.log (2 * (n : ℝ)) by
      exact mul_nonneg (by norm_num) (Real.log_nonneg h2n))
    have hhalf : (1 : ℝ) ≤ (n : ℝ) / (2 * ((C : ℝ) + 1)) := by
      rw [one_le_div (by positivity)]
      cast_linarith [hge]
    have hsum : (n : ℝ) / (2 * ((C : ℝ) + 1)) + (n : ℝ) / (2 * ((C : ℝ) + 1)) =
        (n : ℝ) / ((C : ℝ) + 1) := by
      have hc : (C : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hc]
      ring
    linarith
  have hmul : (C : ℝ) * (⌈24 * Real.log (2 * (n : ℝ))⌉₊ : ℝ) ≤ n := by
    have h1 := mul_le_mul_of_nonneg_left hceil (Nat.cast_nonneg C)
    have h2 : (C : ℝ) * ((n : ℝ) / ((C : ℝ) + 1)) ≤ n := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    exact h1.trans h2
  exact_mod_cast hmul

/-- **Lemma 7.4** of [AlekseevGryaznovItsyksonPitassiRobereTzameret2026] (asymptotic form):
with `Δ = ⌈24 ln (2 n)⌉` and edge probability `min 1 (Δ / n)`, `bipartiteRandomGraph (2 n) n`
satisfies `IsSparseBoundaryExpander G Δ` with probability tending to `1`. -/
theorem tendsto_prob_isSparseBoundaryExpander :
    Tendsto (fun n : ℕ =>
      let Δ := ⌈24 * Real.log (2 * (n : ℝ))⌉₊
      let p : I := ⟨min 1 ((Δ : ℝ) / n), le_min zero_le_one (by positivity), min_le_left _ _⟩
      ((bipartiteRandomGraph (2 * n) n p).toOuterMeasure
        {G | IsSparseBoundaryExpander G Δ}).toReal) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n : ℕ => (1 : ℝ) - 1 / (2 * (n : ℝ))) (h := fun _ => (1 : ℝ)) ?_ tendsto_const_nhds
    ?_ (Eventually.of_forall fun _ => by
      exact (ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one _ _)).trans_eq
        ENNReal.toReal_one)
  · have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (2 * (n : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two)
    simpa using tendsto_const_nhds.sub h0
  · filter_upwards [eventually_mul_ceil_log_le 1, eventually_ge_atTop 2] with n hΔn hn
    rw [one_mul] at hΔn
    set Δ := ⌈24 * Real.log (2 * (n : ℝ))⌉₊
    have hp_eq : min (1 : ℝ) ((Δ : ℝ) / n) = (Δ : ℝ) / n :=
      min_eq_right (div_le_one_of_le₀ (by exact_mod_cast hΔn) (by positivity))
    have hfail := prob_not_isSparseBoundaryExpander_le hn hΔn (Nat.le_ceil _)
    have hcomp := toOuterMeasure_toReal_add_compl
      (bipartiteRandomGraph (2 * n) n ⟨(Δ : ℝ) / n, by positivity,
        div_le_one_of_le₀ (by exact_mod_cast hΔn) (by positivity)⟩)
      {G | IsSparseBoundaryExpander G Δ}
    have heq : (⟨min 1 ((Δ : ℝ) / n), le_min zero_le_one (by positivity), min_le_left _ _⟩ : I) =
        ⟨(Δ : ℝ) / n, by positivity, div_le_one_of_le₀ (by exact_mod_cast hΔn) (by positivity)⟩ :=
      Subtype.ext hp_eq
    dsimp only at hfail ⊢
    rw [heq]
    have hcompl : {G : Fin (2 * n) → Fin n → Bool | IsSparseBoundaryExpander G Δ}ᶜ =
        {G | ¬ IsSparseBoundaryExpander G Δ} := rfl
    rw [hcompl] at hcomp
    linarith [hcomp, hfail]

/-! ### Non-vacuity witness -/

/-- Non-vacuity of `IsSparseBoundaryExpander`: on `8` pigeons and `4` holes with `Δ = 1`,
assigning pigeon `u` exclusively to hole `u % 4` satisfies boundary expansion on all sets of size
at most `n / (4 Δ) = 1`, left degree `≤ 2`, and right degree `≤ 4`. -/
private example : IsSparseBoundaryExpander (n := 4) (fun u v => decide (u.val % 4 = v.val)) 1 := by
  refine ⟨fun J hJ => ?_, fun u => ?_, fun v => ?_⟩
  · have hJ1 : #J ≤ 1 := by
      have : (#J : ℝ) ≤ 1 := hJ.trans (by norm_num)
      exact_mod_cast this
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hJ1 with h0 | h1
    · simp [h0]
    · obtain ⟨u, rfl⟩ := Finset.card_eq_one.1 h1
      have hmem : (⟨u.val % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) ∈
          uniqueNeighbors
            (fun (u : Fin 8) (v : Fin 4) => decide (u.val % 4 = v.val) = true) {u} := by
        simp [mem_uniqueNeighbors, Finset.bipartiteBelow, Finset.filter_singleton]
      have hpos : (1 : ℝ) ≤ #(uniqueNeighbors
          (fun (u : Fin 8) (v : Fin 4) => decide (u.val % 4 = v.val) = true) {u}) := by
        exact_mod_cast Finset.card_pos.2 ⟨_, hmem⟩
      simp only [card_singleton, Nat.cast_one, mul_one]
      linarith
  · fin_cases u <;> decide
  · fin_cases v <;> decide

end Cslib.Logic.PL.SemanticPC
