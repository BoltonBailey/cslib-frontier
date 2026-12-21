/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Theory.Basic
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Theory.MarkovChain
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Discounted `λ`-SSGs, Positional Determinacy, and Bellman Optimality

This module proves positional determinacy for arbitrary (possibly non-stopping) finite Simple
Stochastic Games (`SimpleStochasticGame.exists_gameValue`) via discounted `λ`-SSGs (`0 ≤ λ < 1`)
and an algebraic `λ → 1⁻` limit, and proves that every game value satisfies the Bellman optimality
equations (`SimpleStochasticGame.isGameValue_bellmanOp`).

## Main results

* `SimpleStochasticGame.exists_gameValue`: every finite SSG admits a positional saddle-point
  game value `v : Fin G.n → ℚ`.
* `SimpleStochasticGame.isGameValue_mem_Icc`: every game value lies in `[0, 1]`.
* `SimpleStochasticGame.exists_argmax_diff_pos` and
  `SimpleStochasticGame.chainVal_le_of_argmax_step_le`: argmax comparison principles for
  `chainVal`.
* `SimpleStochasticGame.isGameValue_bellmanOp`: every game value is a Bellman fixed point.

## Implementation notes

* The internal `IsDiscSaddlePair` is a `Prop`-valued structure with named fields (`isMax`, `isMin`,
  `le_min`, `max_le`), eliminating nested positional projections across the discounted induction.
* `discMMatrix_mulVec_apply` serves as the coordinate normal form for discounted M-matrix systems.
* The discounted determinacy induction on `excessEdges G` is factored via signed player-polarity
  helpers (`playerDiscVal`, `playerDiscVal_bellman_of_saddle`, `exists_disc_saddle_of_split`)
  covering both MAX and MIN edge splits uniformly, plus the outdegree-`1` base case
  (`discVal_eq_of_outdeg_one`).

## References

* A. Condon, *The Complexity of Stochastic Games*, Information and Computation 96(2),
  pp. 203–224, 1992.
* H. Gimbert and F. Horn, *Solving Simple Stochastic Games with Few Random Vertices*,
  Logical Methods in Computer Science 5(2:9), 2009.
-/

public section

namespace Cslib.Algorithms.WordRAM.StochasticGame

open Finset Matrix
open scoped BigOperators Matrix

namespace SimpleStochasticGame

/-! ## Discounted `λ`-SSGs (`0 ≤ λ < 1`) and algebraic `λ → 1⁻` limit -/

section DiscountedSSG

private def discMMatrix (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n) (lam : ℚ) :
    Matrix (Fin G.n) (Fin G.n) ℚ :=
  (2 : ℚ) • (1 : Matrix (Fin G.n) (Fin G.n) ℚ) -
    lam • (G.chainMatrix σ ρ).map (Int.cast : ℤ → ℚ)

private def discRhs (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n) (lam : ℚ)
    (u : Fin G.n) : ℚ :=
  if G.vtype u = .sink1 then 2 else lam * (G.chainRhs σ ρ u : ℚ)

private theorem discMMatrix_mulVec_apply (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n)
    (lam : ℚ) (x : Fin G.n → ℚ) (u : Fin G.n) :
    (G.discMMatrix σ ρ lam *ᵥ x) u =
      2 * x u - lam * ∑ v : Fin G.n, (G.chainMatrix σ ρ u v : ℚ) * x v := by
  simp [discMMatrix, mulVec, dotProduct, Matrix.one_apply, sub_mul, Finset.sum_sub_distrib,
    Finset.mul_sum, mul_assoc, mul_ite]

private theorem discMMatrix_nonneg_of_mulVec_nonneg {G : SimpleStochasticGame}
    {σ ρ : Fin G.n → Fin G.n} {lam : ℚ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    {x : Fin G.n → ℚ} (hx : ∀ u, 0 ≤ (G.discMMatrix σ ρ lam *ᵥ x) u) : ∀ u, 0 ≤ x u := by
  by_contra hnot
  push Not at hnot
  obtain ⟨u₀, hu₀⟩ := hnot
  obtain ⟨u, -, hu_min⟩ := Finset.exists_min_image univ x ⟨u₀, mem_univ u₀⟩
  have hu_neg : x u < 0 := lt_of_le_of_lt (hu_min u₀ (mem_univ _)) hu₀
  have hA := (G.chainMatrix_isHalfAvgSystem σ ρ).absorbing
  have hsum : (∑ v, (G.chainMatrix σ ρ u v : ℚ)) * x u ≤
      ∑ v, (G.chainMatrix σ ρ u v : ℚ) * x v := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (hu_min v (mem_univ _)) (by exact_mod_cast hA.nonneg u v)
  have hA_le : ∑ v, (G.chainMatrix σ ρ u v : ℚ) ≤ 2 := by exact_mod_cast hA.rowSum_le u
  have hrow := G.discMMatrix_mulVec_apply σ ρ lam x u ▸ hx u
  nlinarith [mul_le_mul_of_nonpos_right hA_le hu_neg.le]

private theorem discMMatrix_det_ne_zero (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n)
    {lam : ℚ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) : (G.discMMatrix σ ρ lam).det ≠ 0 := by
  intro hdet
  obtain ⟨x, hx0, hMx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have h1 := G.discMMatrix_nonneg_of_mulVec_nonneg (σ := σ) (ρ := ρ) hlam0 hlam1
    (x := x) fun u => by simp [hMx]
  have h2 := G.discMMatrix_nonneg_of_mulVec_nonneg (σ := σ) (ρ := ρ) hlam0 hlam1
    (x := -x) fun u => by simp [Matrix.mulVec_neg, hMx]
  exact hx0 <| funext fun u => le_antisymm (neg_nonneg.mp (h2 u)) (h1 u)

private noncomputable def discVal (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n) (lam : ℚ) :
    Fin G.n → ℚ :=
  (G.discMMatrix σ ρ lam)⁻¹ *ᵥ G.discRhs σ ρ lam

private theorem discVal_mulVec {G : SimpleStochasticGame} {σ ρ : Fin G.n → Fin G.n}
    {lam : ℚ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    G.discMMatrix σ ρ lam *ᵥ G.discVal σ ρ lam = G.discRhs σ ρ lam := by
  rw [discVal, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (G.discMMatrix_det_ne_zero σ ρ hlam0 hlam1)),
    Matrix.one_mulVec]

private theorem discVal_mem_Icc {G : SimpleStochasticGame} {σ ρ : Fin G.n → Fin G.n}
    {lam : ℚ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (u : Fin G.n) :
    0 ≤ G.discVal σ ρ lam u ∧ G.discVal σ ρ lam u ≤ 1 := by
  have hsys := G.chainMatrix_isHalfAvgSystem σ ρ
  have hmul := G.discVal_mulVec (σ := σ) (ρ := ρ) hlam0 hlam1
  refine ⟨G.discMMatrix_nonneg_of_mulVec_nonneg (σ := σ) (ρ := ρ) hlam0 hlam1 (fun i => ?_) u,
    sub_nonneg.mp (G.discMMatrix_nonneg_of_mulVec_nonneg (σ := σ) (ρ := ρ) hlam0 hlam1
      (x := (fun _ => 1) - G.discVal σ ρ lam) (fun i => ?_) u)⟩
  · rw [hmul, discRhs]
    split_ifs
    · norm_num
    · exact mul_nonneg hlam0 (by exact_mod_cast hsys.rhs_nonneg i)
  · rw [Matrix.mulVec_sub, Pi.sub_apply, hmul, discMMatrix_mulVec_apply]
    simp only [mul_one, discRhs]
    split_ifs with ht1
    · simp [chainMatrix, ht1]
    · have hQ : ∑ j, (G.chainMatrix σ ρ i j : ℚ) + (G.chainRhs σ ρ i : ℚ) ≤ 2 := by
        exact_mod_cast hsys.rowSum_add_rhs_le i
      nlinarith

private theorem discVal_eq_zero_of_notMem {G : SimpleStochasticGame} {σ ρ : Fin G.n → Fin G.n}
    {lam : ℚ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) {u : Fin G.n} (hu : u ∉ G.chainReach1 σ ρ) :
    G.discVal σ ρ lam u = 0 := by
  have h := G.discMMatrix_mulVec_apply σ ρ lam (G.discVal σ ρ lam) u ▸
    congrFun (G.discVal_mulVec (σ := σ) (ρ := ρ) hlam0 hlam1) u
  have hne1 : G.vtype u ≠ .sink1 := fun ht => hu (G.sink1_mem_chainReach1 σ ρ ht)
  simp only [chainMatrix, discRhs, chainRhs, hu, hne1, Matrix.of_apply, false_and, ↓reduceIte,
    Int.cast_zero, zero_mul, Finset.sum_const_zero, mul_zero, sub_zero] at h
  linarith

private theorem discVal_sink1 {G : SimpleStochasticGame} {σ ρ : Fin G.n → Fin G.n}
    {lam : ℚ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) {u : Fin G.n} (hu : G.vtype u = .sink1) :
    G.discVal σ ρ lam u = 1 := by
  have h := G.discMMatrix_mulVec_apply σ ρ lam (G.discVal σ ρ lam) u ▸
    congrFun (G.discVal_mulVec (σ := σ) (ρ := ρ) hlam0 hlam1) u
  simp only [chainMatrix, discRhs, hu, Matrix.of_apply, ne_eq, not_true_eq_false, false_and,
    and_false, ↓reduceIte, Int.cast_zero, zero_mul, Finset.sum_const_zero, mul_zero, sub_zero] at h
  linarith

private theorem discVal_evalStep (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n)
    {lam : ℚ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (u : Fin G.n) :
    G.discVal σ ρ lam u =
      match G.vtype u with
      | .sink0 => 0
      | .sink1 => 1
      | .max => lam * G.discVal σ ρ lam (σ u)
      | .min => lam * G.discVal σ ρ lam (ρ u)
      | .avg =>
        lam * ((G.discVal σ ρ lam (G.avgLeft u) + G.discVal σ ρ lam (G.avgRight u)) / 2) := by
  by_cases hR : u ∈ G.chainReach1 σ ρ
  · by_cases ht1 : G.vtype u = .sink1
    · simp [ht1, G.discVal_sink1 hlam0 hlam1 ht1]
    · have hrow := congrFun (G.discVal_mulVec (σ := σ) (ρ := ρ) hlam0 hlam1) u
      rw [discMMatrix_mulVec_apply] at hrow
      have htot := congrArg (lam * ·) (G.sum_chainMatrix_add_rhs_eq σ ρ
        (fun _ => G.discVal_eq_zero_of_notMem hlam0 hlam1)
        (fun _ => G.discVal_sink1 hlam0 hlam1) hR ht1)
      have hlam_eq : G.discVal σ ρ lam u = lam * G.evalStep σ ρ (G.discVal σ ρ lam) u := by
        simp only [discRhs, ht1, ↓reduceIte] at hrow
        linarith
      cases ht : G.vtype u with
      | sink0 => exact absurd hR (G.sink0_notMem_chainReach1 σ ρ ht)
      | sink1 => exact absurd ht ht1
      | max | min | avg => simpa [evalStep, ht] using hlam_eq
  · have hnot : u ∉ G.chainReachStep σ ρ (G.chainReach1 σ ρ) := by
      rwa [G.chainReachStep_chainReach1]
    rw [mem_chainReachStep_iff, not_or] at hnot
    have hnot2 := hnot.2
    rw [G.discVal_eq_zero_of_notMem hlam0 hlam1 hR]
    cases ht : G.vtype u <;> simp only [ht, not_or] at hnot2 ⊢ <;>
      simp_all [G.discVal_eq_zero_of_notMem hlam0 hlam1]

/-- Algebraic `λ → 1⁻` error bound: `0 ≤ chainVal G σ ρ u - discVal G σ ρ lam u ≤ (1 - lam) * C`. -/
private theorem chainVal_sub_discVal_bound (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n) :
    ∃ C : ℚ, 0 ≤ C ∧ ∀ lam : ℚ, 0 ≤ lam → lam < 1 → ∀ u : Fin G.n,
      0 ≤ G.chainVal σ ρ u - G.discVal σ ρ lam u ∧
        G.chainVal σ ρ u - G.discVal σ ρ lam u ≤ (1 - lam) * C := by
  have hsys := G.chainMatrix_isHalfAvgSystem σ ρ
  have hA := hsys.absorbing
  let M₁ := halfAvgMMatrixQ (G.chainMatrix σ ρ)
  let C : ℚ := 2 * ∑ u : Fin G.n, ∑ v : Fin G.n, M₁⁻¹ u v
  refine ⟨C, mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => hA.inv_apply_nonneg u v), ?_⟩
  intro lam hlam0 hlam1 u
  let diff := G.chainVal σ ρ - G.discVal σ ρ lam
  have hMdiff_bounds : ∀ i, 0 ≤ (M₁ *ᵥ diff) i ∧ (M₁ *ᵥ diff) i ≤ 2 * (1 - lam) := fun i => by
    have h1 := congrFun (G.chainVal_mulVec σ ρ) i
    have h2 := congrFun (G.discVal_mulVec (σ := σ) (ρ := ρ) hlam0 hlam1) i
    rw [Matrix.mulVec_sub, Pi.sub_apply, h1, halfAvgMMatrixQ_mulVec_apply]
    rw [discMMatrix_mulVec_apply] at h2
    by_cases ht1 : G.vtype i = .sink1
    · simp only [discRhs, chainRhs, chainMatrix, ht1, Matrix.of_apply, ne_eq, not_true_eq_false,
        false_and, and_false, ↓reduceIte, Int.cast_zero, zero_mul, Finset.sum_const_zero,
        mul_zero, sub_zero, Int.cast_ofNat] at h2 ⊢
      constructor <;> linarith
    · simp only [discRhs, ht1, ↓reduceIte] at h2
      have hS0 : 0 ≤ ∑ j, (G.chainMatrix σ ρ i j : ℚ) * G.discVal σ ρ lam j +
          (G.chainRhs σ ρ i : ℚ) :=
        add_nonneg (Finset.sum_nonneg fun j _ =>
            mul_nonneg (by exact_mod_cast hA.nonneg i j) (G.discVal_mem_Icc hlam0 hlam1 j).1)
          (by exact_mod_cast hsys.rhs_nonneg i)
      have hAx : ∑ j, (G.chainMatrix σ ρ i j : ℚ) * G.discVal σ ρ lam j ≤
          ∑ j, (G.chainMatrix σ ρ i j : ℚ) :=
        Finset.sum_le_sum fun j _ => mul_le_of_le_one_right
          (by exact_mod_cast hA.nonneg i j) (G.discVal_mem_Icc hlam0 hlam1 j).2
      have hrow : ∑ j, (G.chainMatrix σ ρ i j : ℚ) + (G.chainRhs σ ρ i : ℚ) ≤ 2 := by
        exact_mod_cast hsys.rowSum_add_rhs_le i
      constructor <;> nlinarith
  have hdiff_eq : diff = M₁⁻¹ *ᵥ (M₁ *ᵥ diff) := by
    rw [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA.det_ne_zero_rat), Matrix.one_mulVec]
  have hle : diff u ≤ (∑ v, M₁⁻¹ u v) * (2 * (1 - lam)) := by
    rw [congrFun hdiff_eq u, Finset.sum_mul]
    exact Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (hMdiff_bounds v).2 (hA.inv_apply_nonneg u v)
  have hrow_le : ∑ v, M₁⁻¹ u v ≤ ∑ i, ∑ v, M₁⁻¹ i v :=
    Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hA.inv_apply_nonneg i j)
      (mem_univ u)
  refine ⟨hA.nonneg_of_mulVec_nonneg (fun i => (hMdiff_bounds i).1) u, ?_⟩
  change diff u ≤ (1 - lam) * (2 * ∑ i, ∑ v, M₁⁻¹ i v)
  nlinarith

/-- A positional saddle-point strategy pair `(σ, ρ)` for the `lam`-discounted SSG. -/
private structure IsDiscSaddlePair (G : SimpleStochasticGame) (lam : ℚ)
    (σ ρ : Fin G.n → Fin G.n) : Prop where
  isMax : G.IsMaxStrategy σ
  isMin : G.IsMinStrategy ρ
  le_min : ∀ ρ', G.IsMinStrategy ρ' → ∀ u, G.discVal σ ρ lam u ≤ G.discVal σ ρ' lam u
  max_le : ∀ σ', G.IsMaxStrategy σ' → ∀ u, G.discVal σ' ρ lam u ≤ G.discVal σ ρ lam u

private def excessEdges (G : SimpleStochasticGame) : ℕ :=
  ∑ u : Fin G.n,
    if G.vtype u = .max ∨ G.vtype u = .min then (G.adj u).length - 1 else 0

private def replaceAdj (G : SimpleStochasticGame) (u₀ : Fin G.n) (l : List (Fin G.n))
    (hl : l ≠ []) (hnotavg : G.vtype u₀ ≠ .avg) : SimpleStochasticGame where
  n := G.n
  vtype := G.vtype
  adj := fun u => if u = u₀ then l else G.adj u
  avgLeft := G.avgLeft
  avgRight := G.avgRight
  adj_ne_nil := fun u => by by_cases h : u = u₀ <;> simp [h, hl, G.adj_ne_nil]
  avg_adj := fun u hu => by
    have hne : u ≠ u₀ := fun heq => hnotavg (heq ▸ hu)
    simp [hne, G.avg_adj u hu]

@[local simp]
private theorem mem_replaceAdj_iff {G : SimpleStochasticGame} {u₀ : Fin G.n} {l : List (Fin G.n)}
    {hl : l ≠ []} {hnotavg : G.vtype u₀ ≠ .avg} {u w : Fin G.n} :
    Membership.mem (α := Fin (G.replaceAdj u₀ l hl hnotavg).n)
      ((G.replaceAdj u₀ l hl hnotavg).adj u) w ↔
      w ∈ if u = u₀ then l else G.adj u :=
  Iff.rfl

private theorem replaceAdj_excessEdges_lt (G : SimpleStochasticGame) (u₀ : Fin G.n)
    (l : List (Fin G.n)) (hl : l ≠ []) (hnotavg : G.vtype u₀ ≠ .avg)
    (htype₀ : G.vtype u₀ = .max ∨ G.vtype u₀ = .min) (hlen : l.length < (G.adj u₀).length) :
    (G.replaceAdj u₀ l hl hnotavg).excessEdges < G.excessEdges := by
  unfold excessEdges
  refine Finset.sum_lt_sum (fun (u : Fin G.n) _ => ?_) ⟨u₀, mem_univ u₀, ?_⟩
  · dsimp only [replaceAdj]
    by_cases h : u = u₀
    · subst h
      simp only [htype₀, ↓reduceIte]
      omega
    · rw [ite_eq_right h]
      exact le_rfl
  · simp only [replaceAdj, htype₀, ↓reduceIte]
    have := List.length_pos_of_ne_nil hl
    omega

private def playerType (isMax : Bool) : SSGVertexType :=
  if isMax then .max else .min

private def IsPlayerStrategy (G : SimpleStochasticGame) (isMax : Bool)
    (p : Fin G.n → Fin G.n) : Prop :=
  ∀ u, G.vtype u = playerType isMax → p u ∈ G.adj u

private noncomputable def playerDiscVal (G : SimpleStochasticGame) (isMax : Bool)
    (p q : Fin G.n → Fin G.n) (lam : ℚ) (u : Fin G.n) : ℚ :=
  if isMax then G.discVal p q lam u else -G.discVal q p lam u

private def IsPlayerSaddle (G : SimpleStochasticGame) (isMax : Bool) (lam : ℚ)
    (p q : Fin G.n → Fin G.n) : Prop :=
  if isMax then G.IsDiscSaddlePair lam p q else G.IsDiscSaddlePair lam q p

private theorem playerDiscVal_neg_opp (G : SimpleStochasticGame) (isMax : Bool)
    (p q : Fin G.n → Fin G.n) (lam : ℚ) (u : Fin G.n) :
    G.playerDiscVal (!isMax) q p lam u = -G.playerDiscVal isMax p q lam u := by
  cases isMax <;> simp [playerDiscVal]

private theorem isPlayerSaddle_iff_opp (G : SimpleStochasticGame) (isMax : Bool) (lam : ℚ)
    (p q : Fin G.n → Fin G.n) :
    G.IsPlayerSaddle (!isMax) lam q p ↔ G.IsPlayerSaddle isMax lam p q := by
  cases isMax <;> simp [IsPlayerSaddle]

private theorem IsPlayerSaddle.isPlayer {G : SimpleStochasticGame} {isMax : Bool} {lam : ℚ}
    {p q : Fin G.n → Fin G.n} (h : G.IsPlayerSaddle isMax lam p q) :
    G.IsPlayerStrategy isMax p := by
  cases isMax <;> [exact h.isMin; exact h.isMax]

private theorem IsPlayerSaddle.isOpp {G : SimpleStochasticGame} {isMax : Bool} {lam : ℚ}
    {p q : Fin G.n → Fin G.n} (h : G.IsPlayerSaddle isMax lam p q) :
    G.IsPlayerStrategy (!isMax) q := by
  cases isMax <;> [exact h.isMax; exact h.isMin]

private theorem IsPlayerSaddle.self_le {G : SimpleStochasticGame} {isMax : Bool} {lam : ℚ}
    {p q : Fin G.n → Fin G.n} (h : G.IsPlayerSaddle isMax lam p q)
    {p' : Fin G.n → Fin G.n} (hp' : G.IsPlayerStrategy isMax p') (u : Fin G.n) :
    G.playerDiscVal isMax p' q lam u ≤ G.playerDiscVal isMax p q lam u := by
  cases isMax <;> [exact neg_le_neg (h.le_min p' hp' u); exact h.max_le p' hp' u]

private theorem IsPlayerSaddle.le_opp {G : SimpleStochasticGame} {isMax : Bool} {lam : ℚ}
    {p q : Fin G.n → Fin G.n} (h : G.IsPlayerSaddle isMax lam p q)
    {q' : Fin G.n → Fin G.n} (hq' : G.IsPlayerStrategy (!isMax) q') (u : Fin G.n) :
    G.playerDiscVal isMax p q lam u ≤ G.playerDiscVal isMax p q' lam u := by
  cases isMax <;> [exact neg_le_neg (h.max_le q' hq' u); exact h.le_min q' hq' u]

private theorem isPlayerSaddle_mk {G : SimpleStochasticGame} {isMax : Bool} {lam : ℚ}
    {p q : Fin G.n → Fin G.n}
    (hp : G.IsPlayerStrategy isMax p) (hq : G.IsPlayerStrategy (!isMax) q)
    (hle : ∀ q', G.IsPlayerStrategy (!isMax) q' → ∀ u,
      G.playerDiscVal isMax p q lam u ≤ G.playerDiscVal isMax p q' lam u)
    (hge : ∀ p', G.IsPlayerStrategy isMax p' → ∀ u,
      G.playerDiscVal isMax p' q lam u ≤ G.playerDiscVal isMax p q lam u) :
    G.IsPlayerSaddle isMax lam p q := by
  cases isMax
  · exact ⟨hq, hp, fun p' hp' u => neg_le_neg_iff.mp (hge p' hp' u),
      fun q' hq' u => neg_le_neg_iff.mp (hle q' hq' u)⟩
  · exact ⟨hp, hq, hle, hge⟩

private def playerDiscStep (G : SimpleStochasticGame) (isMax : Bool) (p q : Fin G.n → Fin G.n)
    (lam : ℚ) (v : Fin G.n → ℚ) (u : Fin G.n) : ℚ :=
  if G.vtype u = playerType isMax then lam * v (p u)
  else if G.vtype u = playerType (!isMax) then lam * v (q u)
  else match G.vtype u with
  | .sink0 => 0
  | .sink1 => if isMax then 1 else -1
  | .avg => lam * ((v (G.avgLeft u) + v (G.avgRight u)) / 2)
  | .max | .min => 0

private theorem playerDiscVal_evalStep (G : SimpleStochasticGame) (isMax : Bool)
    (p q : Fin G.n → Fin G.n) {lam : ℚ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (u : Fin G.n) :
    G.playerDiscVal isMax p q lam u =
      G.playerDiscStep isMax p q lam (G.playerDiscVal isMax p q lam) u := by
  cases isMax <;> [have h := G.discVal_evalStep q p hlam0 hlam1 u;
    have h := G.discVal_evalStep p q hlam0 hlam1 u] <;>
    cases ht : G.vtype u <;>
    simp only [playerDiscVal, playerDiscStep, playerType, ht, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h ⊢ <;>
    linarith

private theorem playerDiscVal_le_of_super {G : SimpleStochasticGame} {isMax : Bool}
    {p q : Fin G.n → Fin G.n} {lam : ℚ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) {v : Fin G.n → ℚ}
    (hv : ∀ u, G.playerDiscStep isMax p q lam v u ≤ v u) :
    ∀ u, G.playerDiscVal isMax p q lam u ≤ v u := by
  by_contra hnot
  push Not at hnot
  obtain ⟨u₀, hu₀⟩ := hnot
  let diff : Fin G.n → ℚ := fun u => G.playerDiscVal isMax p q lam u - v u
  obtain ⟨u, -, hu_max⟩ := Finset.exists_max_image univ diff ⟨u₀, mem_univ u₀⟩
  have hMpos : 0 < diff u := lt_of_lt_of_le (sub_pos.mpr hu₀) (hu_max u₀ (mem_univ _))
  have hdu := G.playerDiscVal_evalStep isMax p q hlam0 hlam1 u
  have hvu := hv u
  have hstep : diff u ≤ lam * diff u := by
    dsimp only [diff, playerDiscStep] at hdu hvu ⊢
    split_ifs at hdu hvu
    · nlinarith [hu_max (p u) (mem_univ _)]
    · nlinarith [hu_max (q u) (mem_univ _)]
    all_goals
      cases ht : G.vtype u <;> simp only [ht] at hdu hvu <;>
        nlinarith [hu_max (G.avgLeft u) (mem_univ _), hu_max (G.avgRight u) (mem_univ _)]
  nlinarith

private theorem le_playerDiscVal_of_sub {G : SimpleStochasticGame} {isMax : Bool}
    {p q : Fin G.n → Fin G.n} {lam : ℚ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) {v : Fin G.n → ℚ}
    (hv : ∀ u, v u ≤ G.playerDiscStep isMax p q lam v u) :
    ∀ u, v u ≤ G.playerDiscVal isMax p q lam u := by
  have h := G.playerDiscVal_le_of_super (isMax := !isMax) (p := q) (q := p) hlam0 hlam1
    (v := fun u => -v u) fun u => by
      have hvu := hv u
      cases isMax <;> cases ht : G.vtype u <;>
        simp only [Bool.not_false, Bool.not_true, playerDiscStep, playerType, ht, ↓reduceIte,
          reduceCtorEq] at hvu ⊢ <;>
        linarith
  exact fun u => neg_le_neg_iff.mp (by simpa [playerDiscVal_neg_opp] using h u)

private theorem playerDiscVal_bellman_of_saddle {H : SimpleStochasticGame} {isMax : Bool}
    {lam : ℚ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) {p q : Fin H.n → Fin H.n}
    (hsad : H.IsPlayerSaddle isMax lam p q) {u : Fin H.n} (htu : H.vtype u = playerType isMax)
    {b : Fin H.n} (hb : b ∈ H.adj u) :
    lam * H.playerDiscVal isMax p q lam b ≤ H.playerDiscVal isMax p q lam u := by
  let p' := Function.update p u b
  have hp' : H.IsPlayerStrategy isMax p' := fun x htx => by
    by_cases hx : x = u <;> simp [p', hx, hb, hsad.isPlayer x htx]
  by_contra hlt
  push Not at hlt
  have hsub : ∀ x, H.playerDiscVal isMax p q lam x ≤ H.playerDiscVal isMax p' q lam x :=
    H.le_playerDiscVal_of_sub hlam0 hlam1 fun x => by
      have hx := H.playerDiscVal_evalStep isMax p q hlam0 hlam1 x
      by_cases hxu : x = u
      · subst hxu
        simp only [playerDiscStep, htu, ↓reduceIte, p', Function.update_self]
        linarith
      · have hupd : p' x = p x := Function.update_of_ne hxu b p
        simp only [playerDiscStep, hupd] at hx ⊢
        exact hx.le
  have hstep := H.playerDiscVal_evalStep isMax p' q hlam0 hlam1 u
  simp only [playerDiscStep, htu, ↓reduceIte, p', Function.update_self] at hstep
  linarith [mul_le_mul_of_nonneg_left (hsub b) hlam0, hsad.self_le hp' u]

private theorem split_dom_edge_le {G : SimpleStochasticGame} (isMax : Bool) {lam : ℚ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) {u₀ : Fin G.n}
    (htype₀ : G.vtype u₀ = playerType isMax) (hnotavg : G.vtype u₀ ≠ .avg)
    {A B : List (Fin G.n)} (hA : A ≠ []) (hB : B ≠ [])
    {pA qA pB qB : Fin G.n → Fin G.n}
    (hpAG : G.IsPlayerStrategy isMax pA)
    (hqBG : G.IsPlayerStrategy (!isMax) qB)
    (hsadA : (G.replaceAdj u₀ A hA hnotavg).IsPlayerSaddle isMax lam pA qA)
    (hsadB : (G.replaceAdj u₀ B hB hnotavg).IsPlayerSaddle isMax lam pB qB)
    (hcmp : G.playerDiscVal isMax pB qB lam u₀ ≤ G.playerDiscVal isMax pA qA lam u₀)
    {b : Fin G.n} (hb : b ∈ B) :
    lam * G.playerDiscVal isMax pA qA lam b ≤ G.playerDiscVal isMax pA qA lam u₀ := by
  let GA := G.replaceAdj u₀ A hA hnotavg
  let GB := G.replaceAdj u₀ B hB hnotavg
  by_contra hlt
  push Not at hlt
  let p' := Function.update pA u₀ b
  have hp' : GB.IsPlayerStrategy isMax p' := fun (x : Fin G.n) hx => by
    by_cases hxu : x = u₀ <;> simp [GB, p', hxu, hb, hpAG x hx]
  have hsub : ∀ x, G.playerDiscVal isMax pA qA lam x ≤ G.playerDiscVal isMax p' qB lam x :=
    G.le_playerDiscVal_of_sub hlam0 hlam1 fun x => by
      have hx := G.playerDiscVal_evalStep isMax pA qA hlam0 hlam1 x
      by_cases hxu : x = u₀
      · subst hxu
        simp only [playerDiscStep, htype₀, ↓reduceIte, p', Function.update_self]
        linarith
      · have hupd : p' x = pA x := Function.update_of_ne hxu b pA
        by_cases hopp : G.vtype x = playerType (!isMax)
        · have hne : G.vtype x ≠ playerType isMax := by cases isMax <;> simp [playerType, hopp]
          have hbell : lam * G.playerDiscVal (!isMax) qA pA lam (qB x) ≤
              G.playerDiscVal (!isMax) qA pA lam x :=
            playerDiscVal_bellman_of_saddle hlam0 hlam1
              ((isPlayerSaddle_iff_opp GA isMax lam pA qA).mpr hsadA) hopp
              (by simpa [GA, hxu] using hqBG x hopp)
          rw [playerDiscStep, ite_eq_right hne, ite_eq_left hopp]
          rw [playerDiscVal_neg_opp, playerDiscVal_neg_opp] at hbell
          linarith
        · simp only [playerDiscStep, hupd, hopp, ↓reduceIte] at hx ⊢
          exact hx.le
  have hstep := G.playerDiscVal_evalStep isMax p' qB hlam0 hlam1 u₀
  simp only [playerDiscStep, htype₀, ↓reduceIte, p', Function.update_self] at hstep
  have hmaxB : G.playerDiscVal isMax p' qB lam u₀ ≤ G.playerDiscVal isMax pB qB lam u₀ :=
    hsadB.self_le hp' u₀
  linarith [mul_le_mul_of_nonneg_left (hsub b) hlam0, hmaxB]

private theorem exists_disc_saddle_of_split {G : SimpleStochasticGame} (isMax : Bool) {lam : ℚ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) {u₀ : Fin G.n}
    (htype₀ : G.vtype u₀ = playerType isMax) (hnotavg : G.vtype u₀ ≠ .avg)
    {A B : List (Fin G.n)} (hA : A ≠ []) (hB : B ≠ [])
    (hAsub : ∀ x ∈ A, x ∈ G.adj u₀) (hcov : ∀ x ∈ G.adj u₀, x ∈ A ∨ x ∈ B)
    {pA qA pB qB : Fin G.n → Fin G.n}
    (hsadA : (G.replaceAdj u₀ A hA hnotavg).IsPlayerSaddle isMax lam pA qA)
    (hsadB : (G.replaceAdj u₀ B hB hnotavg).IsPlayerSaddle isMax lam pB qB)
    (hcmp : G.playerDiscVal isMax pB qB lam u₀ ≤ G.playerDiscVal isMax pA qA lam u₀) :
    ∃ σ ρ, G.IsDiscSaddlePair lam σ ρ := by
  let GA := G.replaceAdj u₀ A hA hnotavg
  let GB := G.replaceAdj u₀ B hB hnotavg
  have hne_opp : ∀ {x : Fin G.n}, G.vtype x = playerType (!isMax) → x ≠ u₀ := fun hx h => by
    rw [h, htype₀] at hx
    cases isMax <;> simp [playerType] at hx
  have hpAG : G.IsPlayerStrategy isMax pA := fun u hu => by
    have h1 := hsadA.isPlayer u hu
    by_cases h : u = u₀
    · subst h
      exact hAsub _ (by simpa [GA] using h1)
    · simpa [GA, h] using h1
  have hqAG : G.IsPlayerStrategy (!isMax) qA := fun u hu => by
    simpa [GA, hne_opp hu] using hsadA.isOpp u hu
  have hqBG : G.IsPlayerStrategy (!isMax) qB := fun u hu => by
    simpa [GB, hne_opp hu] using hsadB.isOpp u hu
  have hsadG : G.IsPlayerSaddle isMax lam pA qA := by
    refine isPlayerSaddle_mk hpAG hqAG
      (fun q' hq' u => hsadA.le_opp
        (fun (x : Fin G.n) hx => by simpa [GA, hne_opp hx] using hq' x hx) u)
      (fun p' hp' => G.playerDiscVal_le_of_super hlam0 hlam1 fun x => ?_)
    have hx := G.playerDiscVal_evalStep isMax pA qA hlam0 hlam1 x
    by_cases hact : G.vtype x = playerType isMax
    · simp only [playerDiscStep, hact, ↓reduceIte]
      by_cases hxu : x = u₀
      · subst hxu
        rcases hcov (p' x) (hp' x hact) with hA' | hB'
        · exact playerDiscVal_bellman_of_saddle hlam0 hlam1 hsadA hact (by simpa [GA] using hA')
        · exact split_dom_edge_le isMax hlam0 hlam1 htype₀ hnotavg hA hB hpAG hqBG
            hsadA hsadB hcmp hB'
      · exact playerDiscVal_bellman_of_saddle hlam0 hlam1 hsadA hact
          (by simpa [GA, hxu] using hp' x hact)
    · simp only [playerDiscStep, hact, ↓reduceIte] at hx ⊢
      exact hx.ge
  cases isMax <;> [exact ⟨qA, pA, hsadG⟩; exact ⟨pA, qA, hsadG⟩]

private theorem discVal_eq_of_outdeg_one {G : SimpleStochasticGame} {lam : ℚ}
    (hctrl : ∀ u : Fin G.n, G.vtype u = .max ∨ G.vtype u = .min → (G.adj u).length < 2)
    {σ' ρ' : Fin G.n → Fin G.n} (hσ' : G.IsMaxStrategy σ') (hρ' : G.IsMinStrategy ρ') :
    G.discVal σ' ρ' lam =
      G.discVal (fun u => (G.adj u).head (G.adj_ne_nil u))
        (fun u => (G.adj u).head (G.adj_ne_nil u)) lam := by
  let σ : Fin G.n → Fin G.n := fun u => (G.adj u).head (G.adj_ne_nil u)
  have huniq : ∀ u, (G.vtype u = .max ∨ G.vtype u = .min) → ∀ w ∈ G.adj u, w = σ u :=
    fun u htu w hw => by
      obtain ⟨a, as, hadj⟩ := List.exists_cons_of_ne_nil (G.adj_ne_nil u)
      cases as with
      | nil => simpa [σ, hadj] using hw
      | cons _ _ =>
        have := hctrl u htu
        simp [hadj] at this
  have hσeq : ∀ u, G.vtype u = .max → σ' u = σ u := fun u ht => huniq u (.inl ht) _ (hσ' u ht)
  have hρeq : ∀ u, G.vtype u = .min → ρ' u = σ u := fun u ht => huniq u (.inr ht) _ (hρ' u ht)
  have hr : G.chainReach1 σ' ρ' = G.chainReach1 σ σ := by
    have hstep : G.chainReachStep σ' ρ' = G.chainReachStep σ σ :=
      funext fun S => Finset.ext fun u => by
        rw [mem_chainReachStep_iff, mem_chainReachStep_iff]
        cases ht : G.vtype u <;> simp [ht, hσeq u, hρeq u]
    simp [chainReach1, hstep]
  have hmat : G.chainMatrix σ' ρ' = G.chainMatrix σ σ := by
    ext u v
    cases ht : G.vtype u <;> simp [chainMatrix, hr, ht, hσeq u, hρeq u]
  have hrhs : G.chainRhs σ' ρ' = G.chainRhs σ σ := funext fun u => by
    cases ht : G.vtype u <;> simp [chainRhs, hr, ht, hσeq u, hρeq u]
  have hdiscRhs : G.discRhs σ' ρ' lam = G.discRhs σ σ lam := funext fun u => by simp [discRhs, hrhs]
  rw [discVal, discVal, discMMatrix, discMMatrix, hmat, hdiscRhs]

/-- **Positional determinacy for every discounted `λ`-SSG (`0 ≤ λ < 1`)**, proved by induction on
`excessEdges G`. -/
private theorem exists_disc_saddle (G : SimpleStochasticGame) {lam : ℚ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    ∃ σ ρ, G.IsDiscSaddlePair lam σ ρ := by
  induction hk : G.excessEdges using Nat.strong_induction_on generalizing G with
  | ind k ih =>
    by_cases hctrl : ∃ u₀ : Fin G.n,
        (G.vtype u₀ = .max ∨ G.vtype u₀ = .min) ∧ 2 ≤ (G.adj u₀).length
    · obtain ⟨u₀, htype₀, hlen₀⟩ := hctrl
      have hnotavg : G.vtype u₀ ≠ .avg := by rcases htype₀ with h | h <;> simp [h]
      cases hadj : G.adj u₀ with
      | nil => simp [hadj] at hlen₀
      | cons w ws =>
        have hws_ne : ws ≠ [] := fun h => by simp [hadj, h] at hlen₀
        let G₁ := G.replaceAdj u₀ [w] (List.cons_ne_nil _ _) hnotavg
        let G₂ := G.replaceAdj u₀ ws hws_ne hnotavg
        obtain ⟨σ₁, ρ₁, hsad₁⟩ := ih G₁.excessEdges
          (hk ▸ G.replaceAdj_excessEdges_lt u₀ [w] _ hnotavg htype₀
            (by simp [hadj, List.length_pos_of_ne_nil hws_ne])) G₁ rfl
        obtain ⟨σ₂, ρ₂, hsad₂⟩ := ih G₂.excessEdges
          (hk ▸ G.replaceAdj_excessEdges_lt u₀ ws _ hnotavg htype₀ (by simp [hadj])) G₂ rfl
        have hcov12 : ∀ x ∈ G.adj u₀, x ∈ [w] ∨ x ∈ ws := by simp [hadj]
        obtain ⟨isMax, hty⟩ : ∃ b : Bool, G.vtype u₀ = playerType b :=
          htype₀.elim (fun h => ⟨true, h⟩) (fun h => ⟨false, h⟩)
        obtain ⟨p₁, q₁, hsad₁'⟩ : ∃ p q, G₁.IsPlayerSaddle isMax lam p q := by
          cases isMax <;> [exact ⟨ρ₁, σ₁, hsad₁⟩; exact ⟨σ₁, ρ₁, hsad₁⟩]
        obtain ⟨p₂, q₂, hsad₂'⟩ : ∃ p q, G₂.IsPlayerSaddle isMax lam p q := by
          cases isMax <;> [exact ⟨ρ₂, σ₂, hsad₂⟩; exact ⟨σ₂, ρ₂, hsad₂⟩]
        by_cases hcmp : G.playerDiscVal isMax p₂ q₂ lam u₀ ≤ G.playerDiscVal isMax p₁ q₁ lam u₀
        · exact exists_disc_saddle_of_split isMax hlam0 hlam1 hty hnotavg
            (List.cons_ne_nil _ _) hws_ne (by simp [hadj]) hcov12 hsad₁' hsad₂' hcmp
        · exact exists_disc_saddle_of_split isMax hlam0 hlam1 hty hnotavg
            hws_ne (List.cons_ne_nil _ _) (fun x hx => by simp [hadj, hx])
            (fun x hx => (hcov12 x hx).symm) hsad₂' hsad₁' (le_of_not_ge hcmp)
    · push Not at hctrl
      let σ : Fin G.n → Fin G.n := fun u => (G.adj u).head (G.adj_ne_nil u)
      have hσ : G.IsMaxStrategy σ := fun u _ => List.head_mem (G.adj_ne_nil u)
      have hρ : G.IsMinStrategy σ := fun u _ => List.head_mem (G.adj_ne_nil u)
      exact ⟨σ, σ,
        { isMax := hσ
          isMin := hρ
          le_min := fun ρ' hρ' u => by rw [discVal_eq_of_outdeg_one hctrl hσ hρ']
          max_le := fun σ' hσ' u => by rw [discVal_eq_of_outdeg_one hctrl hσ' hρ] }⟩

end DiscountedSSG

/-- **Positional determinacy of general (possibly non-stopping) Simple Stochastic Games**:
every finite SSG admits a positional saddle-point value `v : Fin G.n → ℚ`. -/
theorem exists_gameValue (G : SimpleStochasticGame) :
    ∃ v : Fin G.n → ℚ, G.IsGameValue v := by
  classical
  -- Phase 1: for each `k : ℕ`, choose a discounted saddle pair at `lam k = 1 - 1 / (k + 2)`.
  let lam : ℕ → ℚ := fun k => 1 - 1 / ((k : ℚ) + 2)
  have hlam : ∀ k : ℕ, 0 ≤ lam k ∧ lam k < 1 := fun k => by
    have hpos : (0 : ℚ) < (k : ℚ) + 2 := by positivity
    exact ⟨sub_nonneg.mpr ((div_le_one hpos).mpr (by linarith)), sub_lt_self _ (by positivity)⟩
  let stratPair : ℕ → (Fin G.n → Fin G.n) × (Fin G.n → Fin G.n) := fun k =>
    let h := G.exists_disc_saddle (hlam k).1 (hlam k).2
    (Classical.choose h, Classical.choose (Classical.choose_spec h))
  -- Phase 2: by Pigeonhole on finite strategy pairs, one pair `(σ, ρ)` occurs infinitely often.
  have hinf : ∃ p, ∀ N : ℕ, ∃ k ≥ N, stratPair k = p := by
    by_contra hnot
    push Not at hnot
    let M : ℕ := Finset.univ.sup fun p => Classical.choose (hnot p)
    exact Classical.choose_spec (hnot (stratPair M)) M
      (Finset.le_sup (f := fun p => Classical.choose (hnot p)) (mem_univ _)) rfl
  obtain ⟨⟨σ, ρ⟩, hfreq⟩ := hinf
  have hspec : ∀ k, stratPair k = (σ, ρ) → G.IsDiscSaddlePair (lam k) σ ρ := fun k hk => by
    dsimp only [stratPair] at hk
    obtain ⟨hσeq, hρeq⟩ := Prod.mk.inj hk
    exact hρeq ▸ hσeq ▸
      Classical.choose_spec (Classical.choose_spec (G.exists_disc_saddle (hlam k).1 (hlam k).2))
  obtain ⟨k₀, _, hk₀⟩ := hfreq 0
  have h0 := hspec k₀ hk₀
  -- Phase 3: pass to the algebraic `λ → 1⁻` limit along the subsequence where `(σ, ρ)` recurs.
  have hlim : ∀ σ₁ ρ₁ σ₂ ρ₂ u,
      (∀ k, stratPair k = (σ, ρ) → G.discVal σ₁ ρ₁ (lam k) u ≤ G.discVal σ₂ ρ₂ (lam k) u) →
      G.chainVal σ₁ ρ₁ u ≤ G.chainVal σ₂ ρ₂ u := fun σ₁ ρ₁ σ₂ ρ₂ u hdisc => by
    obtain ⟨C₁, _, hC₁b⟩ := G.chainVal_sub_discVal_bound σ₁ ρ₁
    obtain ⟨_, _, hC₂b⟩ := G.chainVal_sub_discVal_bound σ₂ ρ₂
    by_contra hlt
    push Not at hlt
    set δ : ℚ := G.chainVal σ₁ ρ₁ u - G.chainVal σ₂ ρ₂ u
    obtain ⟨N, hN⟩ := exists_nat_gt (C₁ / δ)
    obtain ⟨k, hkN, hk⟩ := hfreq N
    have hle : δ ≤ C₁ / ((k : ℚ) + 2) := by
      rw [← mul_one_div, ← show 1 - lam k = 1 / ((k : ℚ) + 2) by simp [lam]]
      linarith [hdisc k hk, (hC₁b _ (hlam k).1 (hlam k).2 u).2,
        (hC₂b _ (hlam k).1 (hlam k).2 u).1]
    have := (le_div_iff₀ (by positivity : (0 : ℚ) < (k : ℚ) + 2)).mp hle
    nlinarith [(div_lt_iff₀ (sub_pos.mpr hlt)).mp hN, show (N : ℚ) ≤ k by exact_mod_cast hkN]
  exact ⟨G.chainVal σ ρ, σ, ρ,
    { isMax := h0.isMax
      isMin := h0.isMin
      le_min := fun ρ' hρ' u => hlim σ ρ σ ρ' u fun k hk => (hspec k hk).le_min ρ' hρ' u
      max_le := fun σ' hσ' u => hlim σ' ρ σ ρ u fun k hk => (hspec k hk).max_le σ' hσ' u }⟩

/-! ## Bellman optimality of `IsGameValue` -/

/-- Every coordinate of a game value lies in `[0, 1]`. -/
theorem isGameValue_mem_Icc {G : SimpleStochasticGame} {v : Fin G.n → ℚ}
    (hv : G.IsGameValue v) (u : Fin G.n) : 0 ≤ v u ∧ v u ≤ 1 := by
  obtain ⟨σ, ρ, hsad⟩ := hv
  rw [le_antisymm (hsad.le_min ρ hsad.isMin u) (hsad.max_le σ hsad.isMax u)]
  exact G.chainVal_mem_Icc σ ρ u

/-- If `a` is not pointwise `≤ b` on `Fin n`, the positive maximum gap `M = max (a - b)` is
attained on a nonempty argmax set. -/
theorem exists_argmax_diff_pos {n : ℕ} {a b : Fin n → ℚ} (hnot : ¬∀ x, a x ≤ b x) :
    ∃ M : ℚ, 0 < M ∧
      (Finset.univ.filter fun x => a x - b x = M).Nonempty ∧
      ∀ x, a x - b x ≤ M := by
  push Not at hnot
  obtain ⟨x₀, hx₀⟩ := hnot
  obtain ⟨x₁, -, hx₁⟩ := Finset.exists_max_image univ (fun x => a x - b x) ⟨x₀, mem_univ x₀⟩
  exact ⟨a x₁ - b x₁, lt_of_lt_of_le (sub_pos.mpr hx₀) (hx₁ x₀ (mem_univ _)),
    ⟨x₁, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩, fun x => hx₁ x (mem_univ _)⟩

/-- Comparison principle for `chainVal`: if `b ≥ 0`, `b = 1` on `sink1`, and `b` is superharmonic
under `(σ, ρ)` on every positive argmax layer of `chainVal - b`, then `chainVal G σ ρ ≤ b`. -/
theorem chainVal_le_of_argmax_step_le {G : SimpleStochasticGame}
    {σ ρ : Fin G.n → Fin G.n} {b : Fin G.n → ℚ}
    (hb0 : ∀ x, 0 ≤ b x) (hb1 : ∀ x, G.vtype x = .sink1 → b x = 1)
    (hstep : ∀ (M : ℚ), 0 < M → (∀ t, G.chainVal σ ρ t - b t ≤ M) →
      ∀ x, G.chainVal σ ρ x - b x = M → G.evalStep σ ρ b x ≤ b x) :
    ∀ x, G.chainVal σ ρ x ≤ b x := by
  by_contra hnot
  obtain ⟨M, hMpos, ⟨x₁, hx₁⟩, hleM⟩ := exists_argmax_diff_pos hnot
  let S := Finset.univ.filter fun x => G.chainVal σ ρ x - b x = M
  have hns : ∀ x ∈ S, G.vtype x ≠ .sink1 := fun x hx ht1 => by
    have hdiff := (mem_filter.mp hx).2
    rw [G.chainVal_sink1 σ ρ ht1, hb1 x ht1] at hdiff
    linarith
  have hclosed : ∀ x ∈ S, match G.vtype x with
      | .sink0 | .sink1 => True
      | .max => σ x ∈ S
      | .min => ρ x ∈ S
      | .avg => G.avgLeft x ∈ S ∧ G.avgRight x ∈ S := fun x hx => by
    have hdiff := (mem_filter.mp hx).2
    have hax := G.chainVal_evalStep σ ρ x
    have hbx := hstep M hMpos hleM x hdiff
    cases htx : G.vtype x <;> simp only [evalStep, htx] at hax hbx
    · trivial
    · trivial
    · exact mem_filter.mpr ⟨mem_univ _, by linarith [hleM (σ x)]⟩
    · exact mem_filter.mpr ⟨mem_univ _, by linarith [hleM (ρ x)]⟩
    · exact ⟨mem_filter.mpr ⟨mem_univ _, by linarith [hleM (G.avgLeft x), hleM (G.avgRight x)]⟩,
        mem_filter.mpr ⟨mem_univ _, by linarith [hleM (G.avgLeft x), hleM (G.avgRight x)]⟩⟩
  have ha0 := G.chainVal_eq_zero_of_notMem σ ρ
    (G.chainVal_eq_zero_of_closed_avoid_sink1 hns hclosed x₁ hx₁)
  linarith [(mem_filter.mp hx₁).2, hb0 x₁]

/-- Every positional saddle-point game value is a fixed point of the Bellman operator
`bellmanOp`. -/
theorem isGameValue_bellmanOp {G : SimpleStochasticGame} {v : Fin G.n → ℚ}
    (hv : G.IsGameValue v) : G.bellmanOp v = v := by
  obtain ⟨σ, ρ, hsad⟩ := hv
  have hveq : v = G.chainVal σ ρ :=
    funext fun u => le_antisymm (hsad.le_min ρ hsad.isMin u) (hsad.max_le σ hsad.isMax u)
  subst hveq
  have hcmp : ∀ σ₁ ρ₁ σ₂ ρ₂ u w,
      (∀ x ≠ u, G.evalStep σ₁ ρ₁ (G.chainVal σ₂ ρ₂) x = G.chainVal σ₂ ρ₂ x) →
      G.chainVal σ₁ ρ₁ u - G.chainVal σ₂ ρ₂ u < G.chainVal σ₁ ρ₁ w - G.chainVal σ₂ ρ₂ w →
      ∀ x, G.chainVal σ₁ ρ₁ x ≤ G.chainVal σ₂ ρ₂ x :=
    fun σ₁ ρ₁ σ₂ ρ₂ u w hagree hgap =>
      G.chainVal_le_of_argmax_step_le (fun x => (G.chainVal_mem_Icc σ₂ ρ₂ x).1)
        (fun x ht1 => G.chainVal_sink1 σ₂ ρ₂ ht1) fun _ _ hleM x hdiff => by
          have hne : x ≠ u := fun h => by
            subst h
            linarith [hleM w]
          exact (hagree x hne).le
  have hmax_le : ∀ u, G.vtype u = .max → ∀ w ∈ G.adj u, G.chainVal σ ρ w ≤ G.chainVal σ ρ u :=
    fun u htu w hw => by_contra fun hlt => by
      let σ' := Function.update σ u w
      have hσ' : G.IsMaxStrategy σ' := fun x htx => by
        by_cases hx : x = u <;> simp [σ', hx, hw, hsad.isMax x htx]
      have hzu : G.chainVal σ' ρ u = G.chainVal σ' ρ w := by
        simpa [evalStep, htu, σ'] using G.chainVal_evalStep σ' ρ u
      have hvz := hcmp σ ρ σ' ρ u w (fun x hne => by
          have hzx := G.chainVal_evalStep σ' ρ x
          cases htx : G.vtype x <;>
            simp only [evalStep, htx, σ', Function.update_of_ne hne] at hzx ⊢ <;> exact hzx.symm)
        (by linarith) w
      linarith [hsad.max_le σ' hσ' u]
  have hmin_ge : ∀ u, G.vtype u = .min → ∀ w ∈ G.adj u, G.chainVal σ ρ u ≤ G.chainVal σ ρ w :=
    fun u htu w hw => by_contra fun hlt => by
      let ρ' := Function.update ρ u w
      have hρ' : G.IsMinStrategy ρ' := fun x htx => by
        by_cases hx : x = u <;> simp [ρ', hx, hw, hsad.isMin x htx]
      have hzu : G.chainVal σ ρ' u = G.chainVal σ ρ' w := by
        simpa [evalStep, htu, ρ'] using G.chainVal_evalStep σ ρ' u
      have hzv := hcmp σ ρ' σ ρ u w (fun x hne => by
          have hvx := G.chainVal_evalStep σ ρ x
          cases htx : G.vtype x <;>
            simp only [evalStep, htx, ρ', Function.update_of_ne hne] at hvx ⊢ <;> exact hvx.symm)
        (by linarith) w
      linarith [hsad.le_min ρ' hρ' u]
  funext u
  have hev := G.chainVal_evalStep σ ρ u
  cases ht : G.vtype u with
  | max =>
    simp only [bellmanOp, evalStep, ht] at hev ⊢
    exact le_antisymm (Finset.sup'_le _ _ fun w hw => hmax_le u ht w (List.mem_toFinset.mp hw))
      (hev ▸ Finset.le_sup' (G.chainVal σ ρ) (List.mem_toFinset.mpr (hsad.isMax u ht)))
  | min =>
    simp only [bellmanOp, evalStep, ht] at hev ⊢
    exact le_antisymm
      (hev ▸ Finset.inf'_le (G.chainVal σ ρ) (List.mem_toFinset.mpr (hsad.isMin u ht)))
      (Finset.le_inf' _ _ fun w hw => hmin_ge u ht w (List.mem_toFinset.mp hw))
  | sink0 | sink1 | avg =>
    simp only [bellmanOp, evalStep, ht] at hev ⊢
    exact hev.symm

end SimpleStochasticGame

end Cslib.Algorithms.WordRAM.StochasticGame
