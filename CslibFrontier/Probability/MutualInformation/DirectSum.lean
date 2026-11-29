/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Probability.MutualInformation
public import CslibFrontier.Probability.Product
public import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.Divergence.Pi
import CslibFrontier.Probability.MutualInformation.DataProcessing
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Direct Sum for Mutual Information and Binary Statistical Distance Bound

This module establishes two finite information-theoretic inequalities for discrete probability
distributions (`PMF`):

1. **Direct sum for mutual information**: if `(W₁, …, Wₙ)` follows an independent product
   distribution `PMF.pi p`, then the mutual information with any correlated variable `T` satisfies
   `∑ i, I(W i; T) ≤ I(W; T)`.
2. **Binary mutual information vs. statistical distance**: for a uniform bit `B` indexing two
   output distributions `P₀, P₁`, the mutual information between `B` and the channel output `T`
   satisfies `dist(P₀, P₁)² / 2 ≤ I(B; T)`.

## Main results

* `Cslib.Probability.MutualInformation.condMutualInfo_eq_sum_mutualInfo`: conditional
  mutual information as the expectation of conditionalized mutual informations.
* `Cslib.Probability.MutualInformation.mutualInfo_add_le_of_indep`: superadditivity
  `I(A; T) + I(B; T) ≤ I((A, B); T)` whenever `I(A; B) = 0`.
* `Cslib.Probability.MutualInformation.mutualInfo_pi_ge_sum`: direct sum
  `∑ i, I(W i; T) ≤ I(W; T)` for independent product laws.
* `Cslib.Probability.MutualInformation.dist_sq_div_two_le_mutualInfo_bool`:
  `dist(P₀, P₁)² / 2 ≤ I(B; T)` via Pinsker's inequality.
-/

public section

namespace Cslib.Probability.MutualInformation

open Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

variable {Ω α β γ τ : Type*}

/-- Conditional mutual information `I(A; B | C)` equals the expectation over `c ~ C` of the
mutual information of `(A, B)` conditioned on `C = c`. -/
theorem condMutualInfo_eq_sum_mutualInfo [Fintype γ] [Finite α] [Finite β]
    (ν : PMF Ω) (C : Ω → γ) (A : Ω → α) (B : Ω → β) :
    condMutualInfo (ν.map fun ω => (C ω, A ω, B ω)) =
      ∑ c : γ, ((ν.map C) c).toReal *
        mutualInfo ((conditionalSnd (ν.map fun ω => (C ω, ω)) c).map fun ω => (A ω, B ω)) := by
  rw [condMutualInfo_map,
    entropy_map_prodMk_eq_add_sum ν C A,
    entropy_map_prodMk_eq_add_sum ν C B,
    entropy_map_prodMk_eq_add_sum ν C (fun ω => (A ω, B ω))]
  simp only [mutualInfo_map, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- Superadditivity of mutual information for independent sources: if `I(A; B) = 0`, then
`I(A; T) + I(B; T) ≤ I((A, B); T)`. -/
theorem mutualInfo_add_le_of_indep [Finite α] [Finite β] [Finite τ]
    (ν : PMF Ω) (A : Ω → α) (B : Ω → β) (T : Ω → τ)
    (hind : mutualInfo (ν.map fun ω => (A ω, B ω)) = 0) :
    mutualInfo (ν.map fun ω => (A ω, T ω)) + mutualInfo (ν.map fun ω => (B ω, T ω)) ≤
      mutualInfo (ν.map fun ω => ((A ω, B ω), T ω)) := by
  have hcm := condMutualInfo_nonneg (ν.map fun ω => (T ω, A ω, B ω))
  rw [mutualInfo_map] at hind ⊢
  rw [mutualInfo_map, mutualInfo_map]
  rw [condMutualInfo_map] at hcm
  have eAT : entropy (ν.map fun ω => (T ω, A ω)) = entropy (ν.map fun ω => (A ω, T ω)) :=
    entropy_map_eq_of_comp ν (e := Prod.swap) Prod.swap_injective (fun _ _ => rfl)
  have eBT : entropy (ν.map fun ω => (T ω, B ω)) = entropy (ν.map fun ω => (B ω, T ω)) :=
    entropy_map_eq_of_comp ν (e := Prod.swap) Prod.swap_injective (fun _ _ => rfl)
  have eABT : entropy (ν.map fun ω => (T ω, A ω, B ω)) =
      entropy (ν.map fun ω => ((A ω, B ω), T ω)) :=
    entropy_map_eq_of_comp ν (e := fun x : (α × β) × τ => (x.2, x.1.1, x.1.2))
      (fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h => by cases h; rfl) (fun _ _ => rfl)
  rw [eAT, eBT, eABT] at hcm
  linarith

private theorem map_head_tail_pi {n : ℕ} {δ : Fin (n + 1) → Type*} [∀ i, Finite (δ i)]
    (p : ∀ i, PMF (δ i)) :
    (PMF.pi p).map (fun w => (w 0, Fin.tail w)) =
      (p 0).bind fun a => (PMF.pi fun j : Fin n => p j.succ).map (a, ·) := by
  rw [PMF.pi_fin_succ_dep p, PMF.map_bind]
  refine congrArg (p 0).bind (funext fun a => ?_)
  rw [PMF.map_comp]
  rfl

/-- Direct sum for mutual information: if the law of `W : Ω → ∀ i : Fin n, δ i` is an independent
product `PMF.pi p`, then `∑ i, I(W i; T) ≤ I(W; T)`. -/
theorem mutualInfo_pi_ge_sum {n : ℕ} {δ : Fin n → Type*} [∀ i, Finite (δ i)] [Finite τ]
    (ν : PMF Ω) (W : Ω → ∀ i, δ i) (T : Ω → τ) (p : ∀ i, PMF (δ i))
    (hW : ν.map W = PMF.pi p) :
    ∑ i : Fin n, mutualInfo (ν.map fun ω => (W ω i, T ω)) ≤
      mutualInfo (ν.map fun ω => (W ω, T ω)) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact mutualInfo_nonneg _
  | succ n ih =>
    let W₀ : Ω → δ 0 := fun ω => W ω 0
    let Wtail : Ω → ∀ j : Fin n, δ j.succ := fun ω => Fin.tail (W ω)
    have hind_law : (ν.map fun ω => (W₀ ω, Wtail ω)) =
        (p 0).bind fun a => (PMF.pi fun j : Fin n => p j.succ).map (a, ·) := by
      have hcomp : (ν.map fun ω => (W₀ ω, Wtail ω)) =
          (ν.map W).map (fun w => (w 0, Fin.tail w)) := by
        rw [PMF.map_comp]
        rfl
      rw [hcomp, hW, map_head_tail_pi]
    have hind : mutualInfo (ν.map fun ω => (W₀ ω, Wtail ω)) = 0 := by
      rw [hind_law]
      exact mutualInfo_bind_map_prodMk _ _
    have htail_law : ν.map Wtail = PMF.pi (fun j : Fin n => p j.succ) := by
      have hcomp : ν.map Wtail = (ν.map fun ω => (W₀ ω, Wtail ω)).map Prod.snd := by
        rw [PMF.map_comp]; rfl
      rw [hcomp, hind_law, PMF.map_bind]
      have hconst : (fun a : δ 0 =>
          ((PMF.pi fun j : Fin n => p j.succ).map (a, ·)).map Prod.snd) =
          fun _ => PMF.pi fun j : Fin n => p j.succ := by
        funext a
        exact (PMF.map_comp _ _ _).trans (PMF.map_id _)
      rw [hconst, PMF.bind_const]
    have hih := ih Wtail (fun j => p j.succ) htail_law
    have hsplit := mutualInfo_add_le_of_indep ν W₀ Wtail T hind
    have hreenc : mutualInfo (ν.map fun ω => ((W₀ ω, Wtail ω), T ω)) =
        mutualInfo (ν.map fun ω => (W ω, T ω)) := by
      let e : (∀ i : Fin (n + 1), δ i) ≃ δ 0 × (∀ j : Fin n, δ j.succ) :=
        { toFun := fun w => (w 0, Fin.tail w)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun w => Fin.cons_self_tail w
          right_inv := fun ⟨a, v⟩ => Prod.ext (Fin.cons_zero a v) (Fin.tail_cons a v) }
      rw [mutualInfo_map, mutualInfo_map,
        entropy_map_eq_of_comp ν (F := W) (G := fun ω => (W₀ ω, Wtail ω))
          (e := e) e.injective (fun _ _ => rfl),
        entropy_map_eq_of_comp ν (F := fun ω => (W ω, T ω))
          (G := fun ω => ((W₀ ω, Wtail ω), T ω))
          (e := Prod.map e id) (e.injective.prodMap Function.injective_id) (fun _ _ => rfl)]
    rw [Fin.sum_univ_succ]
    change mutualInfo (ν.map fun ω => (W₀ ω, T ω)) +
        ∑ j : Fin n, mutualInfo (ν.map fun ω => (Wtail ω j, T ω)) ≤ _
    linarith

private theorem dist_left_midpoint [Fintype τ] (P₀ P₁ : PMF τ) :
    let Q := (PMF.uniformOfFintype Bool).bind fun b => if b then P₁ else P₀
    dist P₀ Q = dist P₀ P₁ / 2 := by
  intro Q
  have hQ (t : τ) : (Q t).toReal = ((P₀ t).toReal + (P₁ t).toReal) / 2 := by
    simp only [Q, PMF.bind_apply, tsum_fintype, Fintype.sum_bool, PMF.uniformOfFintype_apply,
      Fintype.card_bool, Nat.cast_ofNat, ↓reduceIte, Bool.false_eq_true]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _))
      (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    ring
  rw [dist_eq, dist_eq]
  have hsum : ∑ t : τ, |(P₀ t).toReal - (Q t).toReal| =
      (∑ t : τ, |(P₀ t).toReal - (P₁ t).toReal|) / 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hQ t, show (P₀ t).toReal - ((P₀ t).toReal + (P₁ t).toReal) / 2 =
      ((P₀ t).toReal - (P₁ t).toReal) / 2 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hsum]

private theorem dist_right_midpoint [Fintype τ] (P₀ P₁ : PMF τ) :
    let Q := (PMF.uniformOfFintype Bool).bind fun b => if b then P₁ else P₀
    dist P₁ Q = dist P₀ P₁ / 2 := by
  intro Q
  have hswap : Q = (PMF.uniformOfFintype Bool).bind fun b => if b then P₀ else P₁ := by
    ext t
    simp only [Q, PMF.bind_apply, tsum_fintype, Fintype.sum_bool, PMF.uniformOfFintype_apply,
      ↓reduceIte, Bool.false_eq_true]
    ring
  rw [hswap, dist_left_midpoint, dist_comm]

/-- Binary mutual information vs. statistical distance: for a uniform bit `B` and output channel
`false ↦ P₀`, `true ↦ P₁`, `dist(P₀, P₁)² / 2 ≤ I(B; T)`. -/
theorem dist_sq_div_two_le_mutualInfo_bool [Fintype τ] (P₀ P₁ : PMF τ) :
    dist P₀ P₁ ^ 2 / 2 ≤
      mutualInfo ((PMF.uniformOfFintype Bool).bind fun b => (if b then P₁ else P₀).map (b, ·)) := by
  let : MeasurableSpace τ := ⊤
  let μ : PMF Bool := PMF.uniformOfFintype Bool
  let P : Bool → PMF τ := fun b => if b then P₁ else P₀
  let Q : PMF τ := μ.bind P
  have hQ : ∀ b ∈ μ.support, (P b).support ⊆ Q.support := fun b hb t ht =>
    (PMF.mem_support_bind_iff μ P t).mpr ⟨b, hb, ht⟩
  have hswap :
      ((μ.bind fun b => (P b).map (b, ·)).map Prod.swap) = (μ.bind fun b => (P b).map (·, b)) := by
    simp only [PMF.map_bind, PMF.map_comp]
    rfl
  have hgold := mutualInfo_bind_mul_log_two_eq_sum_klDiv_sub μ P (Q := Q) hQ
  rw [← hswap, mutualInfo_map_swap, InformationTheory.klDiv_self, ENNReal.toReal_zero, sub_zero,
    Fintype.sum_bool] at hgold
  have hμb (b : Bool) : (μ b).toReal = 1 / 2 := by
    simp [μ, PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
  have hpin (b : Bool) :
      2 * dist (P b) Q ^ 2 ≤ (InformationTheory.klDiv (P b).toMeasure Q.toMeasure).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal
      (klDiv_toMeasure_ne_top_iff.mpr (hQ b (by simp [μ, PMF.mem_support_iff])))).mp
      (ofReal_two_mul_dist_sq_le_klDiv (P b) Q)
  have hpin0 : 2 * dist P₀ Q ^ 2 ≤ (InformationTheory.klDiv P₀.toMeasure Q.toMeasure).toReal :=
    hpin false
  have hpin1 : 2 * dist P₁ Q ^ 2 ≤ (InformationTheory.klDiv P₁.toMeasure Q.toMeasure).toReal :=
    hpin true
  rw [dist_left_midpoint] at hpin0
  rw [dist_right_midpoint] at hpin1
  have hmi_log : dist P₀ P₁ ^ 2 / 2 ≤
      mutualInfo (μ.bind fun b => (P b).map (b, ·)) * Real.log 2 := by
    rw [hgold, hμb true, hμb false]
    dsimp only [P]
    simp only [↓reduceIte, Bool.false_eq_true]
    linarith
  have hlog_le_one : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hmi_nonneg : 0 ≤ mutualInfo (μ.bind fun b => (P b).map (b, ·)) := mutualInfo_nonneg _
  have hmul_le : mutualInfo (μ.bind fun b => (P b).map (b, ·)) * Real.log 2 ≤
      mutualInfo (μ.bind fun b => (P b).map (b, ·)) := by
    nlinarith
  linarith

end Cslib.Probability.MutualInformation
