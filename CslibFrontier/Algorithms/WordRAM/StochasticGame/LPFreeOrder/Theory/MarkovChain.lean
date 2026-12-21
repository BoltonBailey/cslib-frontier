/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Theory.Basic
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Theory.BareissMMatrix

/-!
# Markov-Chain Valuations and Saddle-Point Game Values for Simple Stochastic Games

This module defines the exact rational Markov-chain valuation `SimpleStochasticGame.chainVal` for
arbitrary (possibly non-stopping) finite Simple Stochastic Games under a fixed positional strategy
pair `(σ, ρ)`, establishes its unique harmonic characterization (`chainVal_eq_of_harmonic`), and
introduces the positional saddle-point game value predicate (`IsSaddlePair`, `IsGameValue`) along
with uniqueness (`gameValue_unique`).

## Main definitions and results

* `SimpleStochasticGame.evalStep`, `SimpleStochasticGame.chainReachStep`,
  `SimpleStochasticGame.chainReach1`.
* `SimpleStochasticGame.chainMatrix`, `SimpleStochasticGame.chainRhs`,
  `SimpleStochasticGame.chainMatrix_isHalfAvgSystem`.
* `SimpleStochasticGame.chainVal`, `SimpleStochasticGame.chainVal_mem_Icc`,
  `SimpleStochasticGame.chainVal_evalStep`, `SimpleStochasticGame.chainVal_eq_of_harmonic`.
* `SimpleStochasticGame.IsSaddlePair`, `SimpleStochasticGame.IsGameValue`,
  `SimpleStochasticGame.gameValue_unique`.

## Implementation notes

* `IsSaddlePair` is modeled as a `Prop`-valued structure with named fields (`isMax`, `isMin`,
  `le_min`, `max_le`), avoiding nested positional projections.
* `chainMatrix` and `chainRhs` are exposed for the discounted `λ`-SSG construction in
  `Theory.Determinacy`, while `halfAvgMMatrixQ_mulVec_apply` serves as the shared matrix-vector
  normal form.

## References

* A. Condon, *The Complexity of Stochastic Games*, Information and Computation 96(2),
  pp. 203–224, 1992.
-/

public section

namespace Cslib.Algorithms.WordRAM.StochasticGame

open Finset Matrix
open scoped BigOperators Matrix

namespace SimpleStochasticGame

/-! ## Exact Markov-chain value `chainVal G σ ρ` -/

/-- One-step evaluation operator of a fixed strategy pair `(σ, ρ)`. -/
@[expose] def evalStep (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n)
    (x : Fin G.n → ℚ) (u : Fin G.n) : ℚ :=
  match G.vtype u with
  | .sink0 => 0
  | .sink1 => 1
  | .max => x (σ u)
  | .min => x (ρ u)
  | .avg => (x (G.avgLeft u) + x (G.avgRight u)) / 2

/-- One backward reachability step toward `sink1` under strategy pair `(σ, ρ)`. -/
@[expose] def chainReachStep (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n)
    (S : Finset (Fin G.n)) : Finset (Fin G.n) :=
  Finset.univ.filter fun u =>
    decide (u ∈ S) ||
    match G.vtype u with
    | .sink0 => false
    | .sink1 => true
    | .max => decide (σ u ∈ S)
    | .min => decide (ρ u ∈ S)
    | .avg => decide (G.avgLeft u ∈ S) || decide (G.avgRight u ∈ S)

/-- Vertices that can reach `sink1` with positive probability under `(σ, ρ)`. -/
@[expose] def chainReach1 (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n) :
    Finset (Fin G.n) :=
  (G.chainReachStep σ ρ)^[G.n] (Finset.univ.filter fun u => G.vtype u = .sink1)

/-- Half-average transition matrix restricted to active vertices in `chainReach1 \ {sink1}`. -/
@[expose] def chainMatrix (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n) :
    Matrix (Fin G.n) (Fin G.n) ℤ :=
  Matrix.of fun u v =>
    if u ∈ G.chainReach1 σ ρ ∧ G.vtype u ≠ .sink1 ∧
        v ∈ G.chainReach1 σ ρ ∧ G.vtype v ≠ .sink1 then
      match G.vtype u with
      | .sink0 | .sink1 => 0
      | .max => if σ u = v then 2 else 0
      | .min => if ρ u = v then 2 else 0
      | .avg => (if G.avgLeft u = v then 1 else 0) + (if G.avgRight u = v then 1 else 0)
    else 0

/-- Right-hand side vector for the active Markov-chain system under `(σ, ρ)`. -/
@[expose] def chainRhs (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n) (u : Fin G.n) : ℤ :=
  if G.vtype u = .sink1 then 2
  else if u ∈ G.chainReach1 σ ρ then
    match G.vtype u with
    | .sink0 | .sink1 => 0
    | .max => if G.vtype (σ u) = .sink1 then 2 else 0
    | .min => if G.vtype (ρ u) = .sink1 then 2 else 0
    | .avg =>
      (if G.vtype (G.avgLeft u) = .sink1 then 1 else 0) +
      (if G.vtype (G.avgRight u) = .sink1 then 1 else 0)
  else 0

/-- Exact rational Markov-chain valuation `chainVal G σ ρ u ∈ [0, 1]` (probability of reaching
`sink1` from `u` under positional strategies `(σ, ρ)`). -/
noncomputable def chainVal (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n) : Fin G.n → ℚ :=
  (halfAvgMMatrixQ (G.chainMatrix σ ρ))⁻¹ *ᵥ fun u => (G.chainRhs σ ρ u : ℚ)

/-- Membership characterization of one backward reachability step `chainReachStep G σ ρ S`. -/
theorem mem_chainReachStep_iff (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n)
    (S : Finset (Fin G.n)) (u : Fin G.n) :
    u ∈ G.chainReachStep σ ρ S ↔
      u ∈ S ∨
      match G.vtype u with
      | .sink0 => False
      | .sink1 => True
      | .max => σ u ∈ S
      | .min => ρ u ∈ S
      | .avg => G.avgLeft u ∈ S ∨ G.avgRight u ∈ S := by
  simp only [chainReachStep, Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true,
    decide_eq_true_eq]
  cases G.vtype u <;> simp

/-- Any `sink1`-free set closed under `(σ, ρ)` is disjoint from `chainReach1 G σ ρ`. -/
theorem chainVal_eq_zero_of_closed_avoid_sink1
    {G : SimpleStochasticGame} {σ ρ : Fin G.n → Fin G.n}
    {S : Finset (Fin G.n)} (hns : ∀ u ∈ S, G.vtype u ≠ .sink1)
    (hclosed : ∀ u ∈ S, match G.vtype u with
      | .sink0 | .sink1 => True
      | .max => σ u ∈ S
      | .min => ρ u ∈ S
      | .avg => G.avgLeft u ∈ S ∧ G.avgRight u ∈ S) :
    ∀ u ∈ S, u ∉ G.chainReach1 σ ρ :=
  Nat.rec (motive := fun k => ∀ u ∈ S,
      u ∉ (G.chainReachStep σ ρ)^[k] (Finset.univ.filter fun w => G.vtype w = .sink1))
    (fun u hu => by simp [hns u hu])
    (fun _ ih u hu => by
      rw [Function.iterate_succ_apply', mem_chainReachStep_iff]
      have hc := hclosed u hu
      have h1 := hns u hu
      cases ht : G.vtype u <;> simp_all) G.n

section MarkovChain

variable (G : SimpleStochasticGame) (σ ρ : Fin G.n → Fin G.n)

private theorem chainReachStep_inc (S : Finset (Fin G.n)) : S ⊆ G.chainReachStep σ ρ S :=
  fun u hu => (G.mem_chainReachStep_iff σ ρ S u).mpr (Or.inl hu)

/-- `chainReach1 G σ ρ` is a fixed point of `chainReachStep G σ ρ`. -/
theorem chainReachStep_chainReach1 :
    G.chainReachStep σ ρ (G.chainReach1 σ ρ) = G.chainReach1 σ ρ := by
  simpa [chainReach1, Fintype.card_fin] using
    iterate_fixed_of_card (G.chainReachStep_inc σ ρ)
      (Finset.univ.filter fun u => G.vtype u = .sink1)

/-- Every `sink1` vertex belongs to `chainReach1 G σ ρ`. -/
theorem sink1_mem_chainReach1 {u : Fin G.n} (hu : G.vtype u = .sink1) :
    u ∈ G.chainReach1 σ ρ :=
  iterate_mono_subset (G.chainReachStep_inc σ ρ) _ G.n
    (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)

/-- No `sink0` vertex belongs to `chainReach1 G σ ρ`. -/
theorem sink0_notMem_chainReach1 {u : Fin G.n} (hu : G.vtype u = .sink0) :
    u ∉ G.chainReach1 σ ρ :=
  chainVal_eq_zero_of_closed_avoid_sink1 (S := {u})
    (by simp [hu]) (by simp [hu]) u (Finset.mem_singleton_self u)

/-- Combining `chainMatrix` and `chainRhs` at an active vertex recovers `2 * evalStep`. -/
theorem sum_chainMatrix_add_rhs_eq
    {x : Fin G.n → ℚ} (hzero : ∀ w, w ∉ G.chainReach1 σ ρ → x w = 0)
    (hsink1 : ∀ w, G.vtype w = .sink1 → x w = 1)
    {u : Fin G.n} (hR : u ∈ G.chainReach1 σ ρ) (ht1 : G.vtype u ≠ .sink1) :
    ∑ v : Fin G.n, (G.chainMatrix σ ρ u v : ℚ) * x v + (G.chainRhs σ ρ u : ℚ) =
      2 * G.evalStep σ ρ x u := by
  let w₁ := match G.vtype u with | .max => σ u | .min => ρ u | .avg => G.avgLeft u | _ => u
  let w₂ := match G.vtype u with | .max => σ u | .min => ρ u | .avg => G.avgRight u | _ => u
  have hval (w : Fin G.n) :
      (if w ∈ G.chainReach1 σ ρ ∧ G.vtype w ≠ .sink1 then x w else 0) +
      (if G.vtype w = .sink1 then (1 : ℚ) else 0) = x w := by
    by_cases h1 : G.vtype w = .sink1 <;> by_cases hwR : w ∈ G.chainReach1 σ ρ <;>
      simp [h1, hwR, hsink1 w, hzero w]
  cases ht : G.vtype u with
  | sink0 => exact absurd hR (G.sink0_notMem_chainReach1 σ ρ ht)
  | sink1 => exact absurd ht ht1
  | max | min | avg =>
    have hsum : ∑ v : Fin G.n, (G.chainMatrix σ ρ u v : ℚ) * x v =
        (if w₁ ∈ G.chainReach1 σ ρ ∧ G.vtype w₁ ≠ .sink1 then x w₁ else 0) +
        (if w₂ ∈ G.chainReach1 σ ρ ∧ G.vtype w₂ ≠ .sink1 then x w₂ else 0) := by
      simpa [Finset.sum_add_distrib] using Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) =>
        show (G.chainMatrix σ ρ u v : ℚ) * x v =
            (if w₁ = v then if v ∈ G.chainReach1 σ ρ ∧ G.vtype v ≠ .sink1 then x v else 0 else 0) +
            (if w₂ = v then if v ∈ G.chainReach1 σ ρ ∧ G.vtype v ≠ .sink1 then x v else 0 else 0) by
          simp only [chainMatrix, Matrix.of_apply, hR, ht, ne_eq, reduceCtorEq, not_false_eq_true,
            true_and, w₁, w₂]
          split_ifs <;> push_cast <;> ring
    have hrhs : (G.chainRhs σ ρ u : ℚ) =
        (if G.vtype w₁ = .sink1 then 1 else 0) + (if G.vtype w₂ = .sink1 then 1 else 0) := by
      simp only [chainRhs, hR, ht, reduceCtorEq, ↓reduceIte, w₁, w₂]
      split_ifs <;> push_cast <;> ring
    have hev : 2 * G.evalStep σ ρ x u = x w₁ + x w₂ := by
      simp only [evalStep, ht, w₁, w₂]
      ring
    linarith [hsum, hrhs, hev, hval w₁, hval w₂]

/-- The active Markov-chain system `(chainMatrix G σ ρ, chainRhs G σ ρ)` is always absorbing
half-average (`IsHalfAvgSystem`). -/
theorem chainMatrix_isHalfAvgSystem :
    IsHalfAvgSystem (G.chainMatrix σ ρ) (G.chainRhs σ ρ) := by
  have hrhs_nn (u : Fin G.n) : 0 ≤ G.chainRhs σ ρ u := by
    cases ht : G.vtype u <;> simp only [chainRhs, ht] <;> split_ifs <;> omega
  have hsum_rhs (u : Fin G.n) : ∑ v : Fin G.n, G.chainMatrix σ ρ u v + G.chainRhs σ ρ u ≤ 2 := by
    by_cases hact : u ∈ G.chainReach1 σ ρ ∧ G.vtype u ≠ .sink1
    · let x : Fin G.n → ℚ := fun w => if w ∈ G.chainReach1 σ ρ then 1 else 0
      have htot := G.sum_chainMatrix_add_rhs_eq σ ρ (x := x)
        (fun _ h => by simp [x, h])
        (fun _ h => by simp [x, G.sink1_mem_chainReach1 σ ρ h]) hact.1 hact.2
      have hmul (v : Fin G.n) : (G.chainMatrix σ ρ u v : ℚ) * x v = G.chainMatrix σ ρ u v := by
        by_cases hv : v ∈ G.chainReach1 σ ρ <;> simp [x, chainMatrix, hv]
      have hev : G.evalStep σ ρ x u ≤ 1 := by
        cases ht : G.vtype u <;> simp only [evalStep, ht, x] <;> (try split_ifs) <;> linarith
      simp only [hmul] at htot
      exact_mod_cast (by linarith : ∑ v, (G.chainMatrix σ ρ u v : ℚ) + G.chainRhs σ ρ u ≤ 2)
    · by_cases ht1 : G.vtype u = .sink1 <;> simp_all [chainMatrix, chainRhs]
  refine ⟨⟨fun u v => by cases ht : G.vtype u <;> simp only [chainMatrix, Matrix.of_apply, ht] <;>
      split_ifs <;> omega,
    fun u => by linarith [hsum_rhs u, hrhs_nn u], ?_⟩, hrhs_nn, hsum_rhs⟩
  -- Absorbing property: pick a vertex of `S` at minimal reachability distance to `sink1`.
  intro S hS
  by_cases hbad : ∃ u ∈ S, ¬(u ∈ G.chainReach1 σ ρ ∧ G.vtype u ≠ .sink1)
  · obtain ⟨u, huS, hnot⟩ := hbad
    exact ⟨u, huS, by by_cases hR : u ∈ G.chainReach1 σ ρ <;> simp_all [chainMatrix]⟩
  · push Not at hbad
    classical
    let base := Finset.univ.filter fun w => G.vtype w = .sink1
    have hex : ∃ k, ∃ u ∈ S, u ∈ (G.chainReachStep σ ρ)^[k] base :=
      match hS with | ⟨u, hu⟩ => ⟨G.n, u, hu, (hbad u hu).1⟩
    obtain ⟨u, huS, hu_mem⟩ := Nat.find_spec hex
    cases hk : Nat.find hex with
    | zero => simp [hk, base, (hbad u huS).2] at hu_mem
    | succ t =>
      have hdisj (w : Fin G.n) (hw : w ∈ (G.chainReachStep σ ρ)^[t] base) : w ∉ S :=
        fun hwS => Nat.find_min hex (hk ▸ Nat.lt_succ_self t) ⟨w, hwS, hw⟩
      rw [hk, Function.iterate_succ_apply', mem_chainReachStep_iff] at hu_mem
      have hu_step := hu_mem.resolve_left fun h => hdisj u h huS
      refine ⟨u, huS, ?_⟩
      let w₁ := match G.vtype u with | .max => σ u | .min => ρ u | .avg => G.avgLeft u | _ => u
      let w₂ := match G.vtype u with | .max => σ u | .min => ρ u | .avg => G.avgRight u | _ => u
      cases ht : G.vtype u with
      | sink0 => simp [ht] at hu_step
      | sink1 => exact absurd ht (hbad u huS).2
      | max | min | avg =>
        have hle : ∑ v ∈ S, G.chainMatrix σ ρ u v ≤
            (if w₁ ∈ S then (1 : ℤ) else 0) + (if w₂ ∈ S then 1 else 0) := by
          simpa [Finset.sum_add_distrib] using Finset.sum_le_sum (s := S) fun v _ =>
            show G.chainMatrix σ ρ u v ≤ (if w₁ = v then 1 else 0) + (if w₂ = v then 1 else 0) by
              simp only [chainMatrix, Matrix.of_apply, ht, w₁, w₂]
              split_ifs <;> omega
        simp only [ht] at hu_step
        have hnot : w₁ ∉ S ∨ w₂ ∉ S := by
          simp only [w₁, w₂, ht]
          first | exact Or.inl (hdisj _ hu_step) | exact hu_step.imp (hdisj _) (hdisj _)
        rcases hnot with h | h <;> simp only [h, ↓reduceIte] at hle <;> split_ifs at hle <;> omega

/-- Every coordinate of `chainVal G σ ρ` lies in `[0, 1]`. -/
theorem chainVal_mem_Icc (u : Fin G.n) :
    0 ≤ G.chainVal σ ρ u ∧ G.chainVal σ ρ u ≤ 1 := by
  have hsys := G.chainMatrix_isHalfAvgSystem σ ρ
  exact hsys.absorbing.inv_mulVec_mem_Icc (fun i => by exact_mod_cast hsys.rhs_nonneg i)
    (fun i => le_sub_iff_add_le'.mpr (by exact_mod_cast hsys.rowSum_add_rhs_le i)) u

/-- Linear system satisfied by `chainVal G σ ρ`. -/
theorem chainVal_mulVec :
    halfAvgMMatrixQ (G.chainMatrix σ ρ) *ᵥ G.chainVal σ ρ =
      fun i => (G.chainRhs σ ρ i : ℚ) := by
  have hA := (G.chainMatrix_isHalfAvgSystem σ ρ).absorbing
  rw [chainVal, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_ne_zero_rat), Matrix.one_mulVec]

/-- Outside `chainReach1 G σ ρ`, the Markov-chain valuation vanishes. -/
theorem chainVal_eq_zero_of_notMem {u : Fin G.n} (hu : u ∉ G.chainReach1 σ ρ) :
    G.chainVal σ ρ u = 0 := by
  have h := congrFun (G.chainVal_mulVec σ ρ) u
  have hne1 : G.vtype u ≠ .sink1 := fun h => hu (G.sink1_mem_chainReach1 σ ρ h)
  simp only [halfAvgMMatrixQ_mulVec_apply, chainMatrix, Matrix.of_apply, chainRhs, hu, hne1,
    false_and, ↓reduceIte, Int.cast_zero, zero_mul, Finset.sum_const_zero, sub_zero] at h
  linarith

/-- At every `sink1` vertex, `chainVal G σ ρ` equals `1`. -/
theorem chainVal_sink1 {u : Fin G.n} (hu : G.vtype u = .sink1) :
    G.chainVal σ ρ u = 1 := by
  have h := congrFun (G.chainVal_mulVec σ ρ) u
  simp only [halfAvgMMatrixQ_mulVec_apply, chainMatrix, Matrix.of_apply, chainRhs, hu, ne_eq,
    not_true_eq_false, false_and, and_false, ↓reduceIte, Int.cast_zero, Int.cast_ofNat, zero_mul,
    Finset.sum_const_zero, sub_zero] at h
  linarith

/-- `chainVal G σ ρ` is harmonic with respect to `evalStep G σ ρ`. -/
theorem chainVal_evalStep (u : Fin G.n) :
    G.chainVal σ ρ u = G.evalStep σ ρ (G.chainVal σ ρ) u := by
  by_cases hR : u ∈ G.chainReach1 σ ρ
  · by_cases ht1 : G.vtype u = .sink1
    · simp [G.chainVal_sink1 σ ρ ht1, evalStep, ht1]
    · linarith [halfAvgMMatrixQ_mulVec_apply (G.chainMatrix σ ρ) (G.chainVal σ ρ) u ▸
        congrFun (G.chainVal_mulVec σ ρ) u,
        G.sum_chainMatrix_add_rhs_eq σ ρ (fun _ => G.chainVal_eq_zero_of_notMem σ ρ)
          (fun _ => G.chainVal_sink1 σ ρ) hR ht1]
  · have hnot := (G.mem_chainReachStep_iff σ ρ _ u).not.mp
      ((G.chainReachStep_chainReach1 σ ρ).symm ▸ hR)
    cases ht : G.vtype u <;> simp_all [evalStep, G.chainVal_eq_zero_of_notMem σ ρ]

end MarkovChain

/-- Uniqueness characterization of `chainVal G σ ρ`: any valuation vanishing outside
`chainReach1 G σ ρ` and harmonic (`x u = evalStep G σ ρ x u`) on `chainReach1 G σ ρ` equals
`chainVal G σ ρ`. -/
theorem chainVal_eq_of_harmonic {G : SimpleStochasticGame} {σ ρ : Fin G.n → Fin G.n}
    {x : Fin G.n → ℚ}
    (hzero : ∀ u, u ∉ G.chainReach1 σ ρ → x u = 0)
    (heval : ∀ u, u ∈ G.chainReach1 σ ρ → x u = G.evalStep σ ρ x u) :
    x = G.chainVal σ ρ := by
  have hmul : halfAvgMMatrixQ (G.chainMatrix σ ρ) *ᵥ x = fun i => (G.chainRhs σ ρ i : ℚ) := by
    funext u
    rw [halfAvgMMatrixQ_mulVec_apply]
    by_cases hR : u ∈ G.chainReach1 σ ρ
    · by_cases ht1 : G.vtype u = .sink1
      · simp [chainMatrix, chainRhs, ht1, by simpa [evalStep, ht1] using heval u hR]
      · linarith [heval u hR, G.sum_chainMatrix_add_rhs_eq σ ρ hzero
          (fun w hw1 => by simpa [evalStep, hw1] using heval w (G.sink1_mem_chainReach1 σ ρ hw1))
          hR ht1]
    · have hne1 : G.vtype u ≠ .sink1 := fun h => hR (G.sink1_mem_chainReach1 σ ρ h)
      simp [chainMatrix, chainRhs, hR, hne1, hzero u hR]
  rw [chainVal, ← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (G.chainMatrix_isHalfAvgSystem σ ρ).absorbing.det_ne_zero_rat),
    Matrix.one_mulVec]

/-! ## Positional saddle-point game values -/

/-- A positional strategy pair `(σ, ρ)` certifying that `v` is the saddle-point game value of
`G`. -/
structure IsSaddlePair (G : SimpleStochasticGame) (v : Fin G.n → ℚ)
    (σ ρ : Fin G.n → Fin G.n) : Prop where
  /-- `σ` is a valid positional MAX strategy. -/
  isMax : G.IsMaxStrategy σ
  /-- `ρ` is a valid positional MIN strategy. -/
  isMin : G.IsMinStrategy ρ
  /-- `σ` guarantees at least `v` against every positional MIN strategy. -/
  le_min : ∀ ρ', G.IsMinStrategy ρ' → ∀ u, v u ≤ G.chainVal σ ρ' u
  /-- `ρ` holds every positional MAX strategy to at most `v`. -/
  max_le : ∀ σ', G.IsMaxStrategy σ' → ∀ u, G.chainVal σ' ρ u ≤ v u

/-- Positional saddle-point game value predicate for general (possibly non-stopping) SSGs. -/
@[expose] def IsGameValue (G : SimpleStochasticGame) (v : Fin G.n → ℚ) : Prop :=
  ∃ σ ρ, G.IsSaddlePair v σ ρ

/-- Uniqueness of the positional saddle-point game value on any SSG. -/
theorem gameValue_unique {G : SimpleStochasticGame} {v w : Fin G.n → ℚ}
    (hv : G.IsGameValue v) (hw : G.IsGameValue w) : v = w :=
  let ⟨σ₁, ρ₁, h₁⟩ := hv
  let ⟨σ₂, ρ₂, h₂⟩ := hw
  funext fun u => le_antisymm ((h₁.le_min ρ₂ h₂.isMin u).trans (h₂.max_le σ₁ h₁.isMax u))
    ((h₂.le_min ρ₁ h₁.isMin u).trans (h₁.max_le σ₂ h₂.isMax u))

end SimpleStochasticGame

end Cslib.Algorithms.WordRAM.StochasticGame
