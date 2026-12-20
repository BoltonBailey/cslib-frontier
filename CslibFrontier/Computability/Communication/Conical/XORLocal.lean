/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Conical.Tensor
public import CslibFrontier.Computability.Communication.Conical.XORBoundary
public import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Computability.Communication.Conical.SheraliAdams
import CslibFrontier.Foundations.Data.Finset.SymmDiff
import Mathlib.Algebra.BigOperators.Field

/-!
# Local probabilities for expanding XOR instances

For each equation set of size at most `5*d`, put its required sign on the Walsh
character indexed by its boundary. Small-set expansion makes these boundaries unique.
Inside any set of fewer than `d` variables the eligible equation sets are closed under
symmetric difference. Summing their signs against a local assignment gives a nonnegative
number by character cancellation.

## Main results

* `totalDegree_score_le` bounds the degree of the fraction of satisfied equations.
* `exists_xor_functional` gives a normalized local functional attaining score one.
-/

public section

namespace Cslib.Communication.Conical

open Finset Cslib.BitString
open scoped BigOperators symmDiff

variable {N M d : ℕ}

/-- Parities of the equations on one assignment, in equation order. -/
@[expose] def predictedParity (T : Fin M → Finset (Fin N)) (z : Fin N → Bool) (i : Fin M) : Bool :=
  parityOn (T i) z

/-- The fraction of equations satisfied by the assignment `z`. -/
@[expose] noncomputable def score (T : Fin M → Finset (Fin N)) (b : Fin M → Bool)
    (z : Fin N → Bool) : ℝ :=
  𝔼 i, if predictedParity T z i = b i then (1 : ℝ) else 0

private theorem score_eq_sum (T : Fin M → Finset (Fin N)) (b : Fin M → Bool) :
    score T b = ((M : ℝ)⁻¹ / 2) • ∑ i, (1 + signVal (b i) • chi ℝ (T i)) := by
  ext z
  rw [score, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.add_apply, Pi.one_apply,
    div_eq_mul_inv, Finset.mul_sum]
  rw [Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [predictedParity, chi_eq_signVal_parityOn]
  cases b i <;> cases parityOn (T i) z <;> norm_num [signVal] <;> ring

/-- A Max 3-XOR score is a real polynomial of degree at most three. -/
theorem totalDegree_score_le (T : Fin M → Finset (Fin N)) (b : Fin M → Bool)
    (hT : ∀ i, (T i).card = 3) : totalDegree (score T b) ≤ 3 := by
  rw [score_eq_sum, totalDegree_le_iff_mem_lowDegree]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => ?_)
  refine Submodule.add_mem _ (one_mem_lowDegree _) (Submodule.smul_mem _ _ ?_)
  exact lowDegree_mono (hT i).le (chi_mem_lowDegree _)

-- Each small set of equations specifies one moment.
private noncomputable def localLaw (T : Fin M → Finset (Fin N)) (b : Fin M → Bool)
    (d : ℕ) : ((Fin N → Bool) → ℝ) →ₗ[ℝ] ℝ :=
  ∑ S with S.card ≤ 5 * d, chi ℝ S b • fourierCoeffₗ (parityBoundary T S)

private theorem symmDiff_bound {S U : Finset (Fin M)}
    (hS : #S ≤ 5 * d) (hU : #U ≤ 5 * d) : #(S ∆ U) ≤ 10 * d :=
  (card_symmDiff_le S U).trans (by omega)

private theorem localLaw_moment (T : Fin M → Finset (Fin N)) (b : Fin M → Bool)
    (h : ∀ S : Finset (Fin M), 0 < S.card → S.card ≤ 10 * d →
      S.card < 5 * (parityBoundary T S).card)
    {S : Finset (Fin M)} (hS : #S ≤ 5 * d) :
    localLaw T b d (chi ℝ (parityBoundary T S)) = chi ℝ S b := by
  simp only [localLaw, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    fourierCoeffₗ_apply, fourierCoeff_chi]
  rw [sum_eq_single_of_mem S (mem_filter.mpr ⟨mem_univ _, hS⟩)]
  · simp
  intro U hU hne
  have hdiff : 0 < #(S ∆ U) := card_pos.mpr (symmDiff_nonempty.mpr (Ne.symm hne))
  have hn : parityBoundary T S ≠ parityBoundary T U := by
    intro he
    have hsize := h _ hdiff (symmDiff_bound hS (mem_filter.mp hU).2)
    rw [parityBoundary_symmDiff, he, symmDiff_self] at hsize
    simp at hsize
  simp [hn]

-- Translation by an element of the family permutes the terms. If the sum does not
-- vanish, every element must have sign one.
private theorem character_sum_nonneg (E : Finset (Finset (Fin M)))
    (hc : ∀ S ∈ E, ∀ U ∈ E, S ∆ U ∈ E)
    (f : Finset (Fin M) → ℝ) (hf : ∀ S U, f (S ∆ U) = f S * f U) :
    0 ≤ ∑ S ∈ E, f S := by
  by_cases hz : ∑ S ∈ E, f S = 0
  · exact hz.ge
  refine sum_nonneg fun S hS => ?_
  have he : f S * (∑ U ∈ E, f U) = ∑ U ∈ E, f U := by
    rw [mul_sum]
    exact sum_nbij' (S ∆ ·) (S ∆ ·) (hc S hS) (hc S hS)
      (fun U _ => symmDiff_symmDiff_cancel_left _ _)
      (fun U _ => symmDiff_symmDiff_cancel_left _ _) (fun U _ => (hf S U).symm)
  exact zero_le_one.trans_eq ((mul_eq_right₀ hz).mp he).symm

private theorem localLaw_subcube (T : Fin M → Finset (Fin N)) (b : Fin M → Bool)
    (h : ∀ S : Finset (Fin M), 0 < S.card → S.card ≤ 10 * d →
      S.card < 5 * (parityBoundary T S).card)
    {τ : Fin N → Option Bool} (hτ : width τ < d) :
    0 ≤ localLaw T b d (subcube τ) := by
  let K := univ.filter (fun i => (τ i).isSome)
  let E := (univ.filter fun S : Finset (Fin M) => #S ≤ 5 * d).filter
    (fun S => parityBoundary T S ⊆ K)
  have hc : ∀ S ∈ E, ∀ U ∈ E, S ∆ U ∈ E := by
    intro S hS U hU
    obtain ⟨hs, hb⟩ := mem_filter.mp hS
    obtain ⟨hu, he⟩ := mem_filter.mp hU
    have hsub : parityBoundary T (S ∆ U) ⊆ K := by
      rw [parityBoundary_symmDiff]
      exact symmDiff_subset_union.trans (union_subset hb he)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, hsub⟩
    rcases Nat.eq_zero_or_pos #(S ∆ U) with hzero | hpos
    · exact hzero.le.trans (Nat.zero_le _)
    have hsize := h _ hpos (symmDiff_bound (mem_filter.mp hs).2 (mem_filter.mp hu).2)
    have hcard : (parityBoundary T (S ∆ U)).card ≤ width τ := card_le_card hsub
    omega
  let z := fun i => (τ i).getD false
  let f := fun S => chi ℝ S b * chi ℝ (parityBoundary T S) z
  have hf (S U) : f (S ∆ U) = f S * f U := by
    simp only [f, parityBoundary_symmDiff, ← chi_mul_chi, mul_mul_mul_comm]
  simp only [localLaw, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    fourierCoeffₗ_apply, fourierCoeff_subcube, mul_ite, mul_zero, ← mul_div_assoc]
  rw [← sum_filter, ← sum_div]
  exact div_nonneg (character_sum_nonneg E hc f hf) (by positivity)

/-- Boundary expansion gives a normalized linear functional nonnegative on every
subcube of width below `d`. It assigns probability one to every equation, even when
no global assignment simultaneously satisfies them all. -/
theorem exists_xor_functional [NeZero M] (T : Fin M → Finset (Fin N)) (b : Fin M → Bool)
    (hd : 0 < d)
    (h : ∀ S : Finset (Fin M), 0 < S.card → S.card ≤ 10 * d →
      S.card < 5 * (parityBoundary T S).card) :
    ∃ Λ : ((Fin N → Bool) → ℝ) →ₗ[ℝ] ℝ, Λ 1 = 1 ∧
      (∀ τ, width τ < d → 0 ≤ Λ (subcube τ)) ∧ Λ (score T b) = 1 := by
  have h1 : localLaw T b d 1 = 1 := by
    have hz := localLaw_moment T b h (S := ∅) (by simp)
    have hconst : chi ℝ (∅ : Finset (Fin N)) = 1 := by ext x; simp
    rwa [parityBoundary_empty, hconst, chi_empty] at hz
  refine ⟨localLaw T b d, h1, fun _ hτ => localLaw_subcube T b h hτ, ?_⟩
  have hi (i : Fin M) : localLaw T b d (1 + signVal (b i) • chi ℝ (T i)) = 2 := by
    have he := localLaw_moment T b h (S := {i}) (by rw [card_singleton]; omega)
    rw [parityBoundary_singleton, chi_singleton] at he
    rw [map_add, map_smul, h1, he, smul_eq_mul]
    cases b i <;> norm_num [signVal]
  rw [score_eq_sum, map_smul, map_sum]
  simp only [hi, smul_eq_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  field_simp

end Cslib.Communication.Conical
